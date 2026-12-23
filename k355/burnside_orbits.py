"""burnside_orbits.py: Burnside orbit counts for the sets Z of edges between the two parts B, C (mode "burnside");
any other first argument verifies decompositions given as text files "m q r" / sheet 1 / sheet 2 (edges "u-v")."""
import sys, itertools
import networkx as nx

def burnside(q, r):
    E = [(b, c) for b in range(q) for c in range(r)]
    idx = {e: i for i, e in enumerate(E)}
    total = 0; order = 0
    swaps = [False, True] if q == r else [False]
    for sw in swaps:
        for pi in itertools.permutations(range(q)):
            for sg in itertools.permutations(range(r)):
                perm = []
                for (b, c) in E:
                    nb, nc = pi[b], sg[c]
                    if sw: nb, nc = nc, nb  # swap after permuting (q==r)
                    perm.append(idx[(nb, nc)])
                seen = [False]*len(E); lens = []
                for s in range(len(E)):
                    if not seen[s]:
                        L = 0; x = s
                        while not seen[x]:
                            seen[x] = True; x = perm[x]; L += 1
                        lens.append(L)
                total += 2**len(lens)                       # g alone
                total += 2**len(lens) if all(L % 2 == 0 for L in lens) else 0  # g with complementation
                order += 2
    assert total % order == 0
    return total // order, order

def verify(fn):
    with open(fn) as f:
        m, q, r = map(int, f.readline().split())
        s1 = [tuple(map(int, t.split('-'))) for t in f.readline().split()]
        s2 = [tuple(map(int, t.split('-'))) for t in f.readline().split()]
    n = m + q + r
    part = [0]*q + [1]*r + [2]*m
    allE = {frozenset((a, b)) for a in range(n) for b in range(a+1, n) if part[a] != part[b]}
    e1 = {frozenset(e) for e in s1}; e2 = {frozenset(e) for e in s2}
    assert len(e1) == len(s1) and len(e2) == len(s2), "repeated edge"
    assert not (e1 & e2), "sheets overlap"
    assert e1 | e2 == allE, "sheets do not cover"
    out = [f"{fn}: K{m},{q},{r} |E|={len(allE)} sheet sizes {len(e1)}+{len(e2)}, disjoint and covering"]
    for name, es in (("sheet1", s1), ("sheet2", s2)):
        G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(es)
        ok, emb = nx.check_planarity(G)
        assert ok, name + " not planar"
        rot = {v: list(emb.neighbors_cw_order(v)) for v in G}
        for v in G:
            assert sorted(rot[v]) == sorted(G[v]), "rotation is not a permutation of the neighbours"
        succ = {v: {rot[v][i]: rot[v][(i+1) % len(rot[v])] for i in range(len(rot[v]))} for v in G}
        used = set(); faces = []
        for u in G:
            for v in G[u]:
                if (u, v) in used: continue
                face = []; a, b = u, v
                while (a, b) not in used:
                    used.add((a, b)); face.append(a)
                    a, b = b, succ[b][a]
                faces.append(face)
        comp_of = {}
        for k, C in enumerate(nx.connected_components(G)):
            for v in C: comp_of[v] = k
        chis = []
        for k, C in enumerate(nx.connected_components(G)):
            V = len(C); Ec = G.subgraph(C).number_of_edges()
            F = sum(1 for fc in faces if comp_of[fc[0]] == k) if Ec else 1
            chis.append(V - Ec + F)
        assert all(c == 2 for c in chis), (name, chis)
        out.append(f"  {name}: {G.number_of_edges()} edges, {len(chis)} components, Euler characteristics {chis} (all 2)")
    return "\n".join(out)

if __name__ == "__main__":
    if sys.argv[1] == "burnside":
        for q, r in [(5, 5), (3, 5), (4, 5), (4, 4), (3, 3), (2, 3), (2, 2)]:
            print(f"K{q},{r}: orbits under Aut x complement = %d (group order %d)" % burnside(q, r))
    else:
        for fn in sys.argv[2:]:
            print(verify(fn))
