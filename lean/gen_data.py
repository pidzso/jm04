"""gen_data.py : writes the Lean data files of R/jm04 from the sheet lists of the enumeration.

usage: python gen_data.py <tri.txt> <quad.txt> [cache]

[cache]: optional file of record lines; written if absent, read and re-checked line by line (faces
equal to the sheet lists, certificate valid in the complement) if present.

<tri.txt>, <quad.txt>: one sphere complex per line, faces "a,b,c;a,b,c;..." (the quadrilateral, if
any, is "x1,y,x2,z"), vertices 0..14, part k = {5k,...,5k+4}; these are the outputs of the generator
(`enumerate_complexes 5 5 5 tri`, `enumerate_complexes 5 5 5 quad`, see k555/), all labelled complexes it emits, in the order it emits them.

For every sheet the script takes the complement of its edge set in K5,5,5, finds a Kuratowski
subgraph with networkx (check_planarity with counterexample=True), reduces it to branch vertices
and internally disjoint paths, and checks the result with its own checker. It then writes

  CertTri.lean    (the 2522 sheets with 39 edges)
  CertQuadA.lean  (the 9508 sheets with 38 edges whose quadrilateral has root type 1-3 of the generator)
  CertQuadB.lean  (the 10232 sheets with 38 edges whose quadrilateral has root type 4-6)
  Upper.lean      (Yang's three sheets for n = 5 with rotation systems and their faces)
  Search.lean     (only its COMMON part and its DATA part, the certificate table sorted by edge mask;
                   the rest of that file is written by hand)

Each file is the common part of Defs.lean (between the BEGIN COMMON / END COMMON markers), copied
verbatim, followed by the data and the theorems. Record format (one line per sheet):
  faces|kind branch|paths
faces separated by ',', each face a string of vertex letters (a = 0, ..., o = 14); kind '5' (K5) or
'3' (K3,3); branch: 5 or 6 letters; paths separated by ',', path k joins the branch vertices of the
k-th pattern edge (patK5 / patK33 in Defs.lean), written from the first to the second end.
"""
import sys, os, itertools
import networkx as nx

HERE = os.path.dirname(os.path.abspath(__file__))
PART = [v // 5 for v in range(15)]
KEDGES = [(u, v) for u in range(15) for v in range(u + 1, 15) if PART[u] != PART[v]]
PAT5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
PAT33 = [(i, j) for i in range(3) for j in range(3, 6)]
L = lambda v: chr(97 + v)


def parse(path):
    out = []
    with open(path) as fh:
        for line in fh:
            line = line.strip()
            if line:
                out.append([tuple(int(x) for x in f.split(",")) for f in line.split(";")])
    return out


def edges_of(faces):
    es = set()
    for f in faces:
        for i in range(len(f)):
            es.add(frozenset((f[i], f[(i + 1) % len(f)])))
    return es


def trace(sub):
    """branch vertices and paths of a graph that is a subdivision of K5 or K3,3, or None"""
    deg = dict(sub.degree())
    br = sorted(v for v in sub.nodes if deg[v] >= 3)
    if any(deg[v] not in (0, 2) for v in sub.nodes if v not in br):
        return None
    brs = set(br)
    paths = {}
    for b in br:
        for nb in sub.neighbors(b):
            p, prev, cur = [b, nb], b, nb
            while cur not in brs:
                nxt = [w for w in sub.neighbors(cur) if w != prev]
                if len(nxt) != 1:
                    return None
                prev, cur = cur, nxt[0]
                p.append(cur)
            key = (b, cur)
            if b == cur or key in paths:
                return None
            paths[key] = p
    if len(br) == 5 and all(deg[v] == 4 for v in br):
        order, pat, kind = br, PAT5, "5"
    elif len(br) == 6 and all(deg[v] == 3 for v in br):
        b0 = br[0]
        side_b = sorted(e for (s, e) in paths if s == b0)
        side_a = sorted(v for v in br if v not in side_b)
        if len(side_a) != 3 or len(side_b) != 3:
            return None
        order, pat, kind = side_a + side_b, PAT33, "3"
    else:
        return None
    ps = []
    for (i, j) in pat:
        key = (order[i], order[j])
        if key not in paths:
            return None
        ps.append(paths[key])
    return kind, order, ps


def check_cert(kind, b, ps, host):
    """own checker, the same conditions as Cert.Valid in Defs.lean"""
    pat = PAT5 if kind == "5" else PAT33
    assert len(b) == (5 if kind == "5" else 6) and len(set(b)) == len(b) and len(ps) == len(pat)
    inner = []
    for (i, j), p in zip(pat, ps):
        assert len(p) >= 2 and p[0] == b[i] and p[-1] == b[j]
        for x, y in zip(p, p[1:]):
            assert frozenset((x, y)) in host
        inner += p[1:-1]
    assert len(set(inner + b)) == len(inner) + len(b)


def certificate(comp):
    G = nx.Graph()
    G.add_nodes_from(range(15))
    G.add_edges_from(tuple(e) for e in comp)
    ok, sub = nx.check_planarity(G, counterexample=True)
    assert not ok
    sub = nx.Graph(sub)
    t = trace(sub)
    if t is None:  # reduce to a minimal non-planar subgraph
        for e in list(sub.edges()):
            sub.remove_edge(*e)
            if nx.check_planarity(sub)[0]:
                sub.add_edge(*e)
        t = trace(sub)
    assert t is not None
    check_cert(*t, comp)
    return t


def record(faces):
    es = edges_of(faces)
    assert len(es) in (38, 39) and all(PART[u] != PART[v] for u, v in map(tuple, es))
    comp = set(frozenset(e) for e in KEDGES) - es
    kind, b, ps = certificate(comp)
    return ("".join(",".join("".join(L(v) for v in f) for f in faces)) + "|" + kind + "".join(L(v) for v in b)
            + "|" + ",".join("".join(L(v) for v in p) for p in ps)), kind


CONTROLS = '''
/-! ### Controls: the same checks reject altered data -/

/-- control: the first listed sheet with one face removed is not a sheet complex -/
theorem control_drop_face : ¬ SheetComplex (recordsTri.headD default).faces.tail := by native_decide

/-- control: the certificate of the first listed sheet is not a subdivision inside the sheet
itself (so the host graph of the check matters) -/
theorem control_host :
    ¬ (recordsTri.headD default).cert.Valid (IsEdge (recordsTri.headD default).faces) := by
  native_decide

/-- control: the first listed sheet with its first triangle replaced by a non-rainbow triple is
not certified -/
theorem control_non_rainbow :
    ¬ Certified ⟨[0, 1, 10] :: (recordsTri.headD default).faces.tail,
      (recordsTri.headD default).cert⟩ := by native_decide
'''


PAIRS = [(u, v) for u in range(15) for v in range(u + 1, 15)]


def mask_of_line(line):
    """the edgeMask of Defs.lean: bit i set iff pair number i of upairs is an edge"""
    faces = [[ord(ch) - 97 for ch in f] for f in line.split("|")[0].split(",")]
    es = edges_of(faces)
    return sum(1 << i for i, (u, v) in enumerate(PAIRS) if frozenset((u, v)) in es)


def between(txt, begin, end, new):
    a = txt.index(begin)
    z = txt.index(end) + len(end)
    return txt[:a] + new + txt[z:]


def write_search(recs):
    """fill the COMMON and DATA parts of the hand-written Search.lean"""
    entries = sorted((mask_of_line(r), r.split("|", 1)[1]) for r in recs)
    assert len(set(m for m, _ in entries)) == len(entries) == 22262
    body = "\n".join(f"{m}|{c}" for m, c in entries)
    data = f'''-- BEGIN DATA
/-- The certificate table: one line `mask|kind branch|paths` per listed sheet, sorted by `mask`,
the `edgeMask` of the sheet (written by `gen_data.py`). -/
def rawTable : String := "
{body}
"
-- END DATA'''
    path = os.path.join(HERE, "Search.lean")
    txt = open(path, encoding="utf-8").read()
    txt = between(txt, "-- BEGIN COMMON", "-- END COMMON", common())
    txt = between(txt, "-- BEGIN DATA", "-- END DATA", data)
    with open(path, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(txt)
    return len(txt)


def common():
    txt = open(os.path.join(HERE, "Defs.lean"), encoding="utf-8").read()
    a = txt.index("-- BEGIN COMMON")
    z = txt.index("-- END COMMON") + len("-- END COMMON")
    return txt[a:z]


def write_cert(name, title, doc, recs, tag, count, controls=""):
    body = "\n".join(recs)
    out = f'''import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# JM04: {title}

{doc}
See README.md in this folder. The definitions (between the BEGIN COMMON / END COMMON markers) are
copied unchanged from `Defs.lean`. Generated by `gen_data.py`; do not edit by hand.
Uses `native_decide`; in this Lean version each use adds its own auxiliary axiom
`<theorem>._native.native_decide.ax_1_1` (the trusted result of the compiled evaluation), which
the `#print axioms` lines show. No `sorry`.
-/

namespace JM04

{common()}

/-- The records, one line per sheet (format: see `parseRecord`). -/
def raw{tag} : String := "
{body}
"

/-- The parsed records; `none` if a line does not parse. -/
def records{tag}? : Option (List Record) := parseRecords raw{tag}

/-- The listed sheets with their certificates (empty if the data does not parse,
which `records{tag}_parse` excludes). -/
def records{tag} : List Record := records{tag}?.getD []

theorem records{tag}_parse : records{tag}?.isSome = true := by native_decide

theorem records{tag}_count : records{tag}.length = {count} := by native_decide

/-- The listed sheets have pairwise different edge sets. -/
theorem records{tag}_distinct : (records{tag}.map fun r => edgeMask r.faces).Nodup :=
  nodup_of_strictSorted _ (by native_decide)

/-- Main statement of this file: every listed face list is a sheet complex (rainbow triangles and
at most one quadrilateral of the allowed colour pattern, every edge on exactly two faces, every
vertex link one cycle, connected, all 15 vertices used, `V - E + F = 2`, 38 or 39 edges), all its
edges join different parts, and the complement of its edge set in `K5,5,5` contains the listed
subdivision of `K5` or `K3,3`. -/
theorem certificates_{tag} : ∀ r ∈ records{tag}, Certified r := by native_decide
{controls}
end JM04

#print axioms JM04.records{tag}_parse
#print axioms JM04.records{tag}_count
#print axioms JM04.records{tag}_distinct
#print axioms JM04.certificates_{tag}
'''
    if controls:
        out += "".join(f"#print axioms JM04.{c}\n" for c in ("control_drop_face", "control_host", "control_non_rainbow"))
    with open(os.path.join(HERE, name), "w", encoding="utf-8", newline="\n") as fh:
        fh.write(out)
    return len(out)


# ---------------------------------------------------------------- upper bound (Yang, Theorem 2.3, n = 5)

def yang():
    n = 5
    a = lambda i: i % n
    b = lambda i: n + i % n
    c = lambda i: 2 * n + i % n
    E = lambda u, v: frozenset((u, v))
    G1 = set()
    for i in range(1, n - 1):
        G1 |= {E(a(i), b(i - 1)), E(a(i), b(i)), E(a(i), b(i + 1)), E(a(i), c(i - 1)), E(a(i), c(i)), E(a(i), c(i + 1))}
        G1 |= {E(b(i), c(i - 1)), E(b(i), c(i)), E(b(i), c(i + 1))}
    G1 |= {E(a(0), b(0)), E(a(0), b(1)), E(a(n - 1), b(n - 2)), E(a(n - 1), b(n - 1))}
    G1 |= {E(a(0), c(0)), E(a(0), c(1)), E(a(n - 1), c(n - 2)), E(a(n - 1), c(n - 1))}
    G1 |= {E(b(0), c(0)), E(b(0), c(1)), E(b(n - 1), c(n - 2)), E(b(n - 1), c(n - 1))}
    G2 = set()
    for i in range(n):
        G2 |= {E(a(i), b(i - 3)), E(a(i), b(i - 2)), E(b(i), c(i + 2)), E(b(i), c(i + 3))}
    G3 = {E(a(0), b(-1)), E(a(0), c(-1)), E(a(n - 1), b(0)), E(a(n - 1), c(0)), E(b(0), c(-1)), E(b(-1), c(0))}
    for i in range(n):
        G3 |= {E(a(i), c(i - 3)), E(a(i), c(i - 2))}
    return [G1, G2, G3]


def faces_of(rot):
    """faces of a rotation system: phi(u,v) = (v, successor of u in rot[v])"""
    darts = [(u, v) for u in rot for v in rot[u]]
    seen, faces = set(), []
    for d in darts:
        if d in seen:
            continue
        f, cur = [], d
        while cur not in seen:
            seen.add(cur)
            f.append(cur[0])
            u, v = cur
            r = rot[v]
            cur = (v, r[(r.index(u) + 1) % len(r)])
        assert cur == d
        faces.append(f)
    return faces


def upper():
    sheets = yang()
    assert [len(s) for s in sheets] == [39, 20, 16]
    assert set().union(*sheets) == set(frozenset(e) for e in KEDGES) and sum(map(len, sheets)) == 75
    lean_sheets, lean_rots, lean_faces, lean_comps = [], [], [], []
    for S in sheets:
        G = nx.Graph()
        G.add_nodes_from(range(15))
        G.add_edges_from(tuple(e) for e in S)
        ok, emb = nx.check_planarity(G)
        assert ok
        rot = {v: list(emb.neighbors_cw_order(v)) for v in range(15)}
        faces = faces_of(rot)
        comps = [sorted(c) for c in nx.connected_components(G)]
        comps.sort()
        for cpt in comps:
            if len(cpt) == 1:
                continue
            cs = set(cpt)
            ec = sum(1 for e in S if set(e) <= cs)
            fc = sum(1 for f in faces if f[0] in cs)
            assert len(cpt) - ec + fc == 2
        lean_sheets.append(sorted(tuple(sorted(e)) for e in S))
        lean_rots.append([rot[v] for v in range(15)])
        lean_faces.append(faces)
        lean_comps.append(comps)
    return lean_sheets, lean_rots, lean_faces, lean_comps


def lst(xs, f=str):
    return "[" + ", ".join(f(x) for x in xs) + "]"


def write_upper():
    sh, rots, fcs, cps = upper()
    k33 = [(u, v) for u in range(3) for v in range(5, 8)]
    krot = {v: sorted([b for a, b in k33 if a == v] + [a for a, b in k33 if b == v]) for v in range(15)}
    kfaces = faces_of(krot)
    kcomps = [list(range(3)) + list(range(5, 8))] + [[v] for v in list(range(3, 5)) + list(range(8, 15))]
    pair = lambda e: f"({e[0]}, {e[1]})"
    il = lambda xs: lst(xs)
    out = f'''import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# JM04: the upper bound, Yang's three planar sheets of `K5,5,5`

The three edge sets of Y. Yang, Ars Math. Contemp. 12 (2017), Theorem 2.3 with `p = 1` (`n = 5`),
each with a rotation system (the cyclic order of the neighbours at each vertex), the faces traced
from it, and the connected components. Proved here by computation: the three edge sets partition
the 75 edges of `K5,5,5`; each rotation lists exactly the neighbours of its vertex, without
repetition; the listed faces are exactly the orbits of the face permutation on darts; the listed
components partition the vertices, are connected and have no edge between them; and every
component with an edge satisfies `V - E + F = 2`.

Not proved here: that a graph with a rotation system satisfying `V - E + F = 2` on every component
is planar (the standard correspondence between rotation systems and cellular embeddings; it enters
the paper as an ordinary proof or citation).
See README.md in this folder. The definitions (between the BEGIN COMMON / END COMMON markers) are
copied unchanged from `Defs.lean`. Generated by `gen_data.py`; do not edit by hand.
All theorems are proved by `decide` or `decide +kernel` (no `native_decide`). No `sorry`.
-/

namespace JM04

{common()}

/-- Yang's sheets `G1` (39 edges), `G2` (20 edges), `G3` (16 edges), as pairs `(u, v)` with `u < v`. -/
def yangEdges : List (List (ℕ × ℕ)) :=
  [{lst(sh[0], pair)},
   {lst(sh[1], pair)},
   {lst(sh[2], pair)}]

/-- rotation system of each sheet: entry `v` is the cyclic order of the neighbours of `v` -/
def yangRot : List (List (List ℕ)) :=
  [{lst(rots[0], il)},
   {lst(rots[1], il)},
   {lst(rots[2], il)}]

/-- the faces of each sheet: a face `[v₀,…,v_(k-1)]` is the orbit of the dart `(v₀, v₁)` -/
def yangFaces : List (List (List ℕ)) :=
  [{lst(fcs[0], il)},
   {lst(fcs[1], il)},
   {lst(fcs[2], il)}]

/-- the connected components of each sheet -/
def yangComps : List (List (List ℕ)) :=
  [{lst(cps[0], il)},
   {lst(cps[1], il)},
   {lst(cps[2], il)}]

/-- The three sheets partition the edge set of `K5,5,5`: every edge of every sheet is an edge of
`K5,5,5` with `u < v`, and each of the 75 edges of `K5,5,5` lies in exactly one sheet. -/
theorem yang_partition :
    (∀ s ∈ yangEdges, ∀ e ∈ s, e.1 < e.2 ∧ e.2 < 15 ∧ e.1 / 5 ≠ e.2 / 5) ∧
    ∀ p ∈ upairs, K555.Adj p.1 p.2 →
      (yangEdges.map fun s => s.count (p.1.val, p.2.val)).sum = 1 := by
  decide +kernel

/-- Every sheet carries a planar rotation system (`RotationPlanar`, defined in the common part). -/
theorem yang_planar_rotations :
    ∀ i < 3, RotationPlanar (yangEdges.getD i []) (yangRot.getD i []) (yangFaces.getD i [])
      (yangComps.getD i []) := by
  decide +kernel

/-- the sizes 39, 20, 16 -/
theorem yang_sizes : yangEdges.map List.length = [39, 20, 16] := by decide

/-- control: K3,3 on {{0,1,2}} × {{5,6,7}} with a rotation system (neighbours in increasing order)
and its correctly traced faces is rejected by the Euler condition -/
theorem control_K33_rotation :
    ¬ RotationPlanar {lst(k33, pair)}
      {lst([krot[v] for v in range(15)], il)}
      {lst(kfaces, il)}
      {lst(kcomps, il)} := by
  decide +kernel

end JM04

#print axioms JM04.yang_partition
#print axioms JM04.yang_planar_rotations
#print axioms JM04.yang_sizes
#print axioms JM04.control_K33_rotation
'''
    with open(os.path.join(HERE, "Upper.lean"), "w", encoding="utf-8", newline="\n") as fh:
        fh.write(out)


def main():
    tri, quad = parse(sys.argv[1]), parse(sys.argv[2])
    assert len(tri) == 2522 and len(quad) == 19740
    cache = sys.argv[3] if len(sys.argv) > 3 else None
    if cache and os.path.exists(cache):
        # record lines of an earlier run; every line is re-checked against the sheet lists
        recs = [l for l in open(cache).read().split("\n") if l]
        assert len(recs) == len(tri) + len(quad)
        for faces, r in zip(tri + quad, recs):
            fs, c, ps = r.split("|")
            assert fs == ",".join("".join(L(v) for v in f) for f in faces)
            comp = set(frozenset(e) for e in KEDGES) - edges_of(faces)
            check_cert(c[0], [ord(ch) - 97 for ch in c[1:]], [[ord(ch) - 97 for ch in p] for p in ps.split(",")], comp)
        kinds = {k: sum(1 for r in recs if r.split("|")[1][0] == k) for k in "53"}
    else:
        kinds = {"5": 0, "3": 0}
        recs = []
        for faces in tri + quad:
            r, k = record(faces)
            recs.append(r)
            kinds[k] += 1
        if cache:
            with open(cache, "w", newline="\n") as fh:
                fh.write("\n".join(recs) + "\n")
    print("certificates", kinds)
    rt, ra, rb = recs[:2522], recs[2522:2522 + 9508], recs[2522 + 9508:]
    s1 = write_cert("CertTri.lean", "certificates for the 2522 sheets with 39 edges",
                    "All 2522 labelled sheet complexes with 39 edges emitted by the generator (root face 0 5 10).",
                    rt, "Tri", 2522, CONTROLS)
    s2 = write_cert("CertQuadA.lean", "certificates for the sheets with 38 edges, part A",
                    "The 9508 labelled sheet complexes with 38 edges emitted by the generator for the quadrilateral root\n"
                    "types (X,Y,Z) = (0,1,1), (0,1,2), (0,2,2).", ra, "QuadA", 9508)
    s3 = write_cert("CertQuadB.lean", "certificates for the sheets with 38 edges, part B",
                    "The 10232 labelled sheet complexes with 38 edges emitted by the generator for the quadrilateral root\n"
                    "types (X,Y,Z) = (1,0,2), (1,2,2), (2,0,1).", rb, "QuadB", 10232)
    print("sizes", s1, s2, s3)
    write_upper()
    print("upper written")
    print("search size", write_search(recs))


if __name__ == "__main__":
    main()
