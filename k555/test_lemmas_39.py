"""test_lemmas_39.py: test the statements of Section 7 of the paper (the case of 39 edges) on the labelled list
data/complexes_tri.txt, and repeat the counts of Section 8 (the case of 38 edges) on data/complexes_quad.txt; own code only.
Labels in the output: "L7.1(a) ...", "L7.1(b) ...", "L7.1(c) ...", "L7.1(d) ..." = Lemma 7.1(a) to (d); "L7.2" = Lemma 7.2;
"L7.3 ..." = Lemma 7.3; "L7.4" = Lemma 7.4; "P7.5 count" = the count of bad vertices in the proof of Proposition 7.5;
in the 38-edge part: "L8.3 ..." = Lemma 8.3, "L8.4" = Lemma 8.4, "L6.2 ..." = Lemma 6.2 (also with the visible reasons
for badness), "L8.5 ..." = Lemma 8.5, "L8.6" = Lemma 8.6(b),(c); kind "red" = the reducible sheets of Lemma 8.2.
A vertex isolated in U is bad by Definition 6.1; such vertices are listed apart from the other bad vertices ("#isolated")."""
import os, sys, time, collections
import networkx as nx
sys.path.insert(0, os.path.dirname(__file__))
from importlib import import_module
C = import_module("lemmas39_common")
part = C.part
KE = C.K555()
t0 = time.time()

# controls for the Hamiltonian test
def g(edges, vs):
    adj = collections.defaultdict(set)
    for a, b in edges:
        adj[a].add(b); adj[b].add(a)
    return C.ham_cycle(adj, vs)
assert g([(0, 1), (1, 2), (0, 2)], [0, 1, 2])
assert not g([(0, 1)], [0, 1])
assert g([(0, 1), (1, 2), (2, 3), (3, 0)], [0, 1, 2, 3])
assert not g([(0, 1), (0, 2), (0, 3)], [0, 1, 2, 3])
assert not g([(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)], range(6))
assert g([(a, b) for a in range(3) for b in range(3, 6) if (a, b) not in [(0, 3), (1, 4), (2, 5)]], range(6))
print("ham controls ok", flush=True)

out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); out.append(s)

def cross(S, v, P):
    return sum(1 for u in S[v] if part(u) == P)

def others(P):
    return [Q for Q in range(3) if Q != P]

def ecount(S, P1, P2):
    return sum(1 for a, b in S.edges() if {part(a), part(b)} == {P1, P2})

# ---------------- 39-edge sheets ----------------
tri = C.read_faces(os.path.join(C.W, "data", "complexes_tri.txt"))
Ts = []
viol = collections.Counter()
for faces in tri:
    E = C.edges_of_faces(faces)
    assert len(E) == 39 and E <= KE and len(faces) == 26 and all(len(f) == 3 for f in faces)
    T = nx.Graph(); T.add_nodes_from(range(15)); T.add_edges_from(E)
    Ts.append(T)
reps, rep_of = C.classes(Ts)
say("39: labelled", len(Ts), "classes", len(reps))
goodpattern = collections.Counter()
for T in Ts:
    assert nx.check_planarity(T)[0]
    U = nx.Graph(); U.add_nodes_from(range(15)); U.add_edges_from(KE - set(map(lambda e: (min(e), max(e)), T.edges())))
    assert U.number_of_edges() == 36
    k = {}
    for v in range(15):
        a, b = [cross(T, v, Q) for Q in others(part(v))]
        if a != b: viol["L7.1(a) unbalanced"] += 1
        k[v] = a
        if k[v] < 2: viol["L7.1(a) k<2"] += 1
        if U.degree(v) != 10 - 2 * k[v]: viol["L7.1(d) dU"] += 1
    for P in range(3):
        ms = tuple(sorted(k[v] for v in range(5 * P, 5 * P + 5)))
        if ms not in [(2, 2, 2, 2, 5), (2, 2, 2, 3, 4), (2, 2, 3, 3, 3)]: viol["L7.1(b) multiset"] += 1
        a, b = others(P)
        if ecount(T, a, b) != 13: viol["L7.1(c) 13 edges"] += 1
    bad, good, und = C.bad_vertices(U)
    for v in good:
        if k[v] in (3, 4): viol["L7.2"] += 1
        if k[v] == 2:
            # Lemma 7.3
            P = part(v); Pb, Pc = others(P)
            L = set(T[v])
            Lb = {u for u in L if part(u) == Pb}; Lc = L - Lb
            RB = set(range(5 * Pb, 5 * Pb + 5)) - Lb; RC = set(range(5 * Pc, 5 * Pc + 5)) - Lc
            M = [(a, b) for a in RB for b in RC if T.has_edge(a, b)]
            deg = collections.Counter([a for a, b in M] + [b for a, b in M])
            if len(M) != 3 or any(deg[x] != 1 for x in RB | RC): viol["L7.3 matching"] += 1
            if any(k[x] != 2 for x in RB | RC): viol["L7.3 k=2"] += 1
            if sum(k[x] for x in Lb) != 7 or sum(k[x] for x in Lc) != 7: viol["L7.3 sum7"] += 1
            if 5 not in k.values():
                if Lb != {x for x in range(5 * Pb, 5 * Pb + 5) if k[x] >= 3} or Lc != {x for x in range(5 * Pc, 5 * Pc + 5) if k[x] >= 3}:
                    viol["L7.3 last"] += 1
    per = tuple(sorted(sum(1 for v in good if part(v) == P) for P in range(3)))
    has5 = sum(1 for v in range(15) if k[v] == 5)
    goodpattern[(has5, per, len(bad), len(und))] += 1
    if has5 == 0:
        if max(per) > 1 or min(per) > 0: viol["L7.4"] += 1
        if len(bad) < 13: viol["P7.5 count"] += 1
    if nx.check_planarity(U)[0]: viol["U planar!"] += 1
say("39: (#k=5, good per part, #bad, #isolated) -> labelled count:", dict(goodpattern))
# class-level summary
cl = collections.Counter()
for r in reps:
    T = Ts[r]
    U = nx.complement(T)
    for a in range(15):
        for b in range(a + 1, 15):
            if part(a) == part(b) and U.has_edge(a, b): U.remove_edge(a, b)
    bad, good, und = C.bad_vertices(U)
    cl[(len(bad), len(good), len(und))] += 1
say("39 classes: (#bad,#good,#isolated) ->", dict(cl))

# ---------------- 38-edge sheets ----------------
quad = C.read_faces(os.path.join(C.W, "data", "complexes_quad.txt"))
Ss, info = [], []
for faces in quad:
    E = C.edges_of_faces(faces)
    qs = [f for f in faces if len(f) == 4]
    assert len(E) == 38 and E <= KE and len(faces) == 25 and len(qs) == 1 and sum(len(f) == 3 for f in faces) == 24
    q = qs[0]
    assert len(set(q)) == 4
    S = nx.Graph(); S.add_nodes_from(range(15)); S.add_edges_from(E)
    # name x1,x2 = opposite pair in same part
    if part(q[0]) == part(q[2]):
        x1, y, x2, z = q
    else:
        assert part(q[1]) == part(q[3]); y, x1, z, x2 = q
    if part(y) != part(z):
        kind = "R1" if S.has_edge(y, z) else "red"
    else:
        kind = "R2"
    Ss.append(S); info.append((kind, x1, y, x2, z))
reps38, rep38 = C.classes(Ss)
kc = collections.Counter(info[r][0] for r in reps38)
say("38: labelled", len(Ss), "classes", len(reps38), "kinds", dict(kc))
# kind must be iso-invariant
for i, r in enumerate(rep38):
    if info[i][0] != info[r][0]: viol["kind not invariant"] += 1
    if kc and info[i][0] == "R2" and part(info[i][1]) == part(info[i][2]): pass

resid_bad = collections.Counter(); resid_minvis = {}
lem10 = collections.Counter(); nonvis_total = 0; deg10 = 0; deg2where = collections.Counter()
lem12 = collections.Counter(); lem11 = collections.Counter(); maxgood = collections.Counter(); iso_classes = 0
for idx in reps38:
    S = Ss[idx]; kind, x1, y, x2, z = info[idx]
    quadv = {x1, y, x2, z}
    X = part(x1); Y = part(y); Z = part(z) if kind == "R1" else 3 - X - Y
    U = nx.Graph(); U.add_nodes_from(range(15))
    U.add_edges_from(KE - {(min(a, b), max(a, b)) for a, b in S.edges()})
    assert U.number_of_edges() == 37
    if nx.check_planarity(U)[0]: viol["U38 planar!"] += 1
    if max(d for _, d in S.degree()) == 10: deg10 += 1
    c = {v: {Q: cross(S, v, Q) for Q in others(part(v))} for v in range(15)}
    for v in range(15):
        if S.degree(v) == 2: deg2where[(kind, "x" if v in (x1, x2) else ("yz" if v in (y, z) else "inner"))] += 1
    # Lemma 8.3
    for v in range(15):
        if v not in quadv:
            a, b = c[v].values()
            if a != b or a < 2: viol["L8.3 inner"] += 1
    if kind == "R1":
        for xi in (x1, x2):
            if not (c[xi][Y] == c[xi][Z] >= 1): viol["L8.3 R1 x"] += 1
        if not (c[y][X] == c[y][Z] + 1 and c[y][Z] >= 1): viol["L8.3 R1 y"] += 1
        if not (c[z][X] == c[z][Y] + 1 and c[z][Y] >= 1): viol["L8.3 R1 z"] += 1
    if kind == "R2":
        for xi in (x1, x2):
            if not (c[xi][Y] == c[xi][Z] + 1 and c[xi][Z] >= 1): viol["L8.3 R2 x"] += 1
        for w in (y, z):
            if not (c[w][X] == c[w][Z] + 1 and c[w][Z] >= 1): viol["L8.3 R2 w"] += 1
    # Lemma 8.4
    if kind in ("R1", "R2"):
        got = (ecount(S, X, Y), ecount(S, X, Z), ecount(S, Y, Z))
        want = (13, 13, 12) if kind == "R1" else (14, 12, 12)
        if got != want: viol["L8.4"] += 1
    bad, good, und = C.bad_vertices(U)
    if und: iso_classes += 1
    # Lemma 6.2
    if kind in ("R1", "R2"):
        forced = {y, z} | ({x1, x2} if kind == "R2" else set())
        if forced & set(good): viol["L6.2 quad"] += 1
    if any(S.degree(v) >= 8 for v in good): viol["L6.2 deg8"] += 1
    # Lemma 6.2 with the visible reasons
    vis = set()
    for v in range(15):
        vals = list(c[v].values())
        if U.degree(v) == 0: continue
        if vals[0] != vals[1] or U.degree(v) <= 2:
            vis.add(v); continue
        Nv = set(U[v])
        if any(sum(1 for u in U[w] if u in Nv) <= 1 for w in Nv):
            vis.add(v)
        kv = vals[0]
        if kv >= 2:
            pred_bad = kv >= 4 or v in vis
            if pred_bad != (v in bad): lem10["L6.2 mismatch"] += 1
            else: lem10["ok"] += 1
    if not vis <= set(bad): viol["visible but good"] += 1
    nonvis = set(bad) - vis
    nonvis_total += len(nonvis)
    for v in nonvis:
        if not (kind == "R1" and v in (x1, x2) and S.degree(v) == 2): viol["nonvis not R1 x deg2"] += 1
    if kind in ("R1", "R2"):
        resid_bad[(kind, len(bad))] += 1
        resid_minvis[kind] = min(resid_minvis.get(kind, 99), len(vis))
        maxgood[kind] = max(maxgood[kind], len(good))
    # Lemma 8.5 identity for every vertex; inequalities for good inner k=2,3
    if kind in ("R1", "R2"):
        for P in range(3):
            P1, P2 = others(P)
            eP = ecount(S, P1, P2)
            delta = {w: cross(S, w, 3 - P - part(w)) for w in range(15) if part(w) != P}
            if sum(delta.values()) != 2 * eP: viol["L8.5 2eP"] += 1
            D = {"R1": {X: {y, z}, Y: {x1, x2}, Z: {x1, x2}}, "R2": {X: {y, z}, Y: {x1, x2}, Z: set()}}[kind][P]
            for w, d in delta.items():
                if d < 1 or (d == 1 and w not in D): viol["L8.5 delta"] += 1
            for p in range(5 * P, 5 * P + 5):
                L = set(S[p]); Wn = set(U[p])
                eL = sum(1 for a, b in S.edges() if a in L and b in L)
                eW = sum(1 for a, b in S.edges() if a in Wn and b in Wn)
                if sum(delta[w] for w in L) != eP + eL - eW: viol["L8.5 identity"] += 1
                if p in good and p not in quadv:
                    kp = c[p][P1]
                    if kp == 3:
                        lem11["good inner k3"] += 1
                        if sum(delta[w] for w in Wn) > eP - 6: viol["L8.5 k3"] += 1
                    if kp == 2:
                        lem11["good inner k2"] += 1
                        if sum(delta[w] for w in L) < eP + 1 or sum(delta[w] for w in Wn) > eP - 1: viol["L8.5 k2"] += 1
            g2 = [p for p in range(5 * P, 5 * P + 5) if p in good and p not in quadv and c[p][P1] == 2]
            for a_ in range(len(g2)):
                for b_ in range(a_ + 1, len(g2)):
                    t = len(set(S[g2[a_]]) & set(S[g2[b_]]))
                    lem12[t] += 1
                    if t not in (2, 3): viol["L8.6"] += 1
say("38 residual (kind,#bad)->classes:", dict(sorted(resid_bad.items())))
say("38 residual min #visible-bad:", resid_minvis, " max #good:", dict(maxgood))
say("38 all classes: bad without visible reason total:", nonvis_total, " classes with S-degree 10 vertex:", deg10)
say("38 degree-2 vertices (kind,role)->count:", dict(deg2where))
say("38 classes with a vertex isolated in U (bad by Definition 6.1):", iso_classes)
say("Lemma 6.2 checks:", dict(lem10), " Lemma 8.5 cases:", dict(lem11), " Lemma 8.6 t-values:", dict(lem12))
say("VIOLATIONS:", dict(viol) if viol else "none")
say("time", round(time.time() - t0, 1))
