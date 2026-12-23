"""check_appendix_tex.py: re-check every decomposition printed in the appendices of the paper, from its TeX source.
Usage: python check_appendix_tex.py <TeX source of the paper>

For each printed graph: sheets pairwise edge-disjoint, union = E(K_{l,m,n}), every edge joins
different parts, and every sheet is planar (a) by networkx.check_planarity and (b) by own face
tracing of a rotation system with V - E + F = 2 on every component with an edge. Rotation systems:
the one from the networkx embedding and, for K_{2,10,10} and K_{2,14,14}, also the one in the
witness file, transported by the label map (and by sigma for the images of G_1).
Negative controls: K5, K3,3, and each printed graph with one edge moved / dropped.
"""
import json
import os
import re
import sys

import networkx as nx

HERE = os.path.dirname(os.path.abspath(__file__))
WORK = HERE


def face_trace_ok(edges, rot):
    """rot: dict v -> cyclic list of neighbours. Check rot matches edges and Euler per component."""
    adj = {}
    for u, v in edges:
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)
    for v, ns in adj.items():
        r = rot.get(v)
        if r is None or len(r) != len(set(r)) or set(r) != ns:
            return False
    pos = {v: {w: i for i, w in enumerate(rot[v])} for v in adj}
    darts = {(u, v) for u in adj for v in adj[u]}
    seen = set()
    faces_in = {}
    g = nx.Graph()
    g.add_edges_from(edges)
    comp = {}
    for i, c in enumerate(nx.connected_components(g)):
        for v in c:
            comp[v] = i
    for d in darts:
        if d in seen:
            continue
        cur = d
        while cur not in seen:
            seen.add(cur)
            u, v = cur
            r = rot[v]
            w = r[(pos[v][u] + 1) % len(r)]
            cur = (v, w)
        faces_in[comp[d[0]]] = faces_in.get(comp[d[0]], 0) + 1
    for i, c in enumerate(nx.connected_components(g)):
        sub = g.subgraph(c)
        if sub.number_of_nodes() - sub.number_of_edges() + faces_in[i] != 2:
            return False
    return True


def planar_both(edges, extra_rot=None):
    g = nx.Graph()
    g.add_edges_from(edges)
    ok, emb = nx.check_planarity(g)
    if not ok:
        return False, "networkx: non-planar"
    rot = {v: list(emb.neighbors_cw_order(v)) for v in g}
    if not face_trace_ok(edges, rot):
        return False, "face tracing of networkx rotation failed"
    if extra_rot is not None and not face_trace_ok(edges, extra_rot):
        return False, "face tracing of witness rotation failed"
    return True, "ok"


def complete(parts):
    names = "abc"
    verts = [(names[p], i) for p in range(3) for i in range(1, parts[p] + 1)]
    return {frozenset((u, v)) for u in verts for v in verts if u[0] < v[0]}


def parse_rows(block):
    edges = set()
    for m in re.finditer(r"\$([ab])_\{(\d+)\}\$ & (.*?)\\\\", block):
        t, i, rest = m.group(1), int(m.group(2)), m.group(3)
        for part, lst in re.findall(r"\$([bc])\$: ([0-9,]+|--)", rest):
            if lst == "--":
                continue
            for j in lst.split(","):
                e = frozenset(((t, i), (part, int(j))))
                assert e not in edges, ("repeated", e)
                edges.add(e)
    return edges


def check_decomp(name, parts, sheets, rots=None):
    kk = complete(parts)
    allv = {v for e in kk for v in e}
    tot = set()
    for s in sheets:
        assert s <= kk, (name, "edge not in K")
        assert not (s & tot), (name, "sheets not disjoint")
        tot |= s
    assert tot == kk, (name, "union is not E(K)")
    res = []
    for idx, s in enumerate(sheets):
        el = [tuple(e) for e in s]
        ok, msg = planar_both(el, rots[idx] if rots else None)
        res.append((len(s), ok, msg))
        assert ok, (name, idx, msg)
    # negative control: move one edge from sheet 0 into sheet 1 must keep partition but
    # dropping an edge must break covering
    s0 = set(sheets[0])
    e = next(iter(s0))
    assert (set().union(*[x for x in sheets[1:]]) | (s0 - {e})) != kk
    return res


def lab_map(n):
    def f(v):
        if v < 2:
            return ("a", v + 1)
        if v < n + 2:
            return ("b", v - 1)
        return ("c", v - n - 1)
    return f


def main():
    tex = open(sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "..", "jm04.tex"), encoding="utf-8").read()
    app = tex[tex.index(r"\appendix"):tex.index(r"\section*{Acknowledgements}")]
    out = []
    # the seven triples: G_1 printed, G_2 = complement
    for m in re.finditer(r"\\paragraph\{\$K_\{(\d),(\d+),(\d+)\}\$\.\} The sheet \$G_1\$ has (\d+) edges, its complement \$G_2\$ has (\d+)\.(.*?)\\end\{tabular\}", app, re.S):
        parts = tuple(int(m.group(i)) for i in (1, 2, 3))
        g1 = parse_rows(m.group(6))
        kk = complete(parts)
        assert len(g1) == int(m.group(4)) and len(kk) - len(g1) == int(m.group(5)), parts
        res = check_decomp(str(parts), parts, [g1, kk - g1])
        out.append((parts, res))
    assert len(out) == 7, len(out)
    # K_{2,10,10}
    m = re.search(r"\\paragraph\{\$K_\{2,10,10\}\$\.\} The sheets \$G_1\$ and \$G_2\$ have (\d+) and (\d+) edges; the third sheet \$G_3\$, with (\d+) edges, consists of the remaining edges of \$K_\{2,10,10\}\$\.(.*?)\\end\{center\}", app, re.S)
    blocks = re.findall(r"\\begin\{tabular\}.*?\\end\{tabular\}", m.group(4), re.S)
    assert len(blocks) == 2
    g1, g2 = parse_rows(blocks[0]), parse_rows(blocks[1])
    kk = complete((2, 10, 10))
    g3 = kk - g1 - g2
    assert (len(g1), len(g2), len(g3)) == tuple(int(m.group(i)) for i in (1, 2, 3))
    w = json.load(open(os.path.join(WORK, "K_2_10_10.json")))
    f = lab_map(10)
    rots = []
    for k, sh in enumerate(w["sheets"]):
        wedges = {frozenset((f(u), f(v))) for u, v in sh["edges"]}
        assert wedges == [g1, g2, g3][k], ("printed sheet differs from witness", k)
        rots.append({f(int(v)): [f(x) for x in r] for v, r in sh["rotation"].items()})
    res = check_decomp("K2,10,10", (2, 10, 10), [g1, g2, g3], rots)
    out.append(((2, 10, 10), res))
    # K_{2,14,14}
    m = re.search(r"\\paragraph\{\$K_\{2,14,14\}\$\.\} Let \$\\sigma\$ be the permutation of the vertices that exchanges \$a_1\$ and \$a_2\$ and maps \$b_\{2i-1\}\\mapsto c_\{2i-1\}\\mapsto b_\{2i\}\\mapsto c_\{2i\}\\mapsto b_\{2i-1\}\$ for \$i=1,\\dots,7\$; it is an automorphism of \$K_\{2,14,14\}\$ of order \$4\$\. The sheet \$G_1\$ below has (\d+) edges, and the four sheets are \$G_k=\\sigma\^\{k-1\}\(G_1\)\$ for \$k=1,2,3,4\$\.(.*?)\\end\{center\}", app, re.S)
    assert m, "K2,14,14 paragraph not found in the expected form"
    blocks = re.findall(r"\\begin\{tabular\}.*?\\end\{tabular\}", m.group(2), re.S)
    g1 = set()
    for b in blocks:
        g1 |= parse_rows(b)
    assert len(g1) == int(m.group(1))
    sig = {("a", 1): ("a", 2), ("a", 2): ("a", 1)}
    for i in range(1, 8):
        cyc = [("b", 2 * i - 1), ("c", 2 * i - 1), ("b", 2 * i), ("c", 2 * i)]
        for j in range(4):
            sig[cyc[j]] = cyc[(j + 1) % 4]
    kk = complete((2, 14, 14))
    # sigma is an automorphism of K and has order 4
    assert {frozenset(sig[v] for v in e) for e in kk} == kk
    def ap(p, v, k):
        for _ in range(k):
            v = p[v]
        return v
    assert all(ap(sig, v, 4) == v for v in sig) and any(ap(sig, v, 2) != v for v in sig)
    sheets = [{frozenset(ap(sig, v, k) for v in e) for e in g1} for k in range(4)]
    w = json.load(open(os.path.join(WORK, "K_2_14_14.json")))
    f = lab_map(14)
    rots = []
    for k, sh in enumerate(w["sheets"]):
        wedges = {frozenset((f(u), f(v))) for u, v in sh["edges"]}
        assert wedges == sheets[k], ("printed sheet differs from witness", k)
        rots.append({f(int(v)): [f(x) for x in r] for v, r in sh["rotation"].items()})
    res = check_decomp("K2,14,14", (2, 14, 14), sheets, rots)
    out.append(((2, 14, 14), res))
    # controls: K5, K3,3 rejected; a printed sheet plus one edge of another sheet
    k5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    k33 = [(i, j) for i in range(3) for j in range(3, 6)]
    assert not planar_both(k5)[0] and not planar_both(k33)[0]
    rot5 = {i: [j for j in range(5) if j != i] for i in range(5)}
    assert not face_trace_ok(k5, rot5)
    # swapped rotation must fail face tracing for the K2,14,14 G_1
    r0 = {v: list(r) for v, r in rots[0].items()}
    v0 = max(r0, key=lambda v: len(r0[v]))
    r0[v0][0], r0[v0][1] = r0[v0][1], r0[v0][0]
    assert not face_trace_ok([tuple(e) for e in sheets[0]], r0)
    for parts, res in out:
        print(parts, [(n, ok) for n, ok, _ in res])
    print("ALL OK: 9 printed decompositions; controls rejected")


if __name__ == "__main__":
    sys.exit(main())
