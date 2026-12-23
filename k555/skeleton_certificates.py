"""Independent check of the stored sheets: for each stored large sheet S (39 or 38 edges)
verify S is a subgraph of K5,5,5 with the stated size and S is planar, and that the
complement H = K5,5,5 - S is NOT planar via an explicit Kuratowski subgraph, checked
here by own code (subgraph of H; after deleting isolated vertices and smoothing
degree-2 vertices it is exactly K5 or K3,3). Usage: skeleton_certificates.py FILE.pkl [FILE.pkl ...]"""
import sys, pickle, itertools
import networkx as nx

def parts(v):
    return v // 5

def is_kuratowski(edges):
    adj = {}
    for u, v in edges:
        adj.setdefault(u, set()).add(v); adj.setdefault(v, set()).add(u)
    # all vertex degrees must be 2 (subdivision) or branch degrees 3 / 4
    branch = [v for v in adj if len(adj[v]) != 2]
    degs = sorted(len(adj[v]) for v in branch)
    if degs not in ([4] * 5, [3] * 6):
        return False
    # trace paths between branch vertices
    bset = set(branch); paths = []
    used = set()
    for b in branch:
        for n in adj[b]:
            if (b, n) in used:
                continue
            prev, cur = b, n; used.add((b, n))
            while cur not in bset:
                nxt = [w for w in adj[cur] if w != prev]
                if len(nxt) != 1:
                    return False
                prev, cur = cur, nxt[0]
            used.add((cur, prev))
            paths.append(frozenset((b, cur)) if b != cur else None)
    if None in paths or len(paths) != len(set(paths)):
        return False   # loops or multi-paths
    pairs = set(paths)
    if degs == [4] * 5:
        return len(pairs) == 10
    # K3,3: 9 pairs forming a complete bipartite graph 3+3
    if len(pairs) != 9:
        return False
    B = nx.Graph(); B.add_edges_from(tuple(p) for p in pairs)
    if not nx.is_bipartite(B):
        return False
    X, Y = nx.bipartite.sets(B)
    return len(X) == 3 and len(Y) == 3
    # (a connected subdivision is also required implicitly: all degree-2 vertices lie on traced paths)

K = nx.complete_multipartite_graph(5, 5, 5)
Kset = {frozenset(e) for e in K.edges()}
total = 0; bad = 0
for fn in sys.argv[1:]:
    data = pickle.load(open(fn, "rb"))
    for S_edges, claimed in data:
        total += 1
        Sset = {frozenset(e) for e in S_edges}
        assert Sset <= Kset and len(Sset) == len(S_edges) and len(Sset) in (38, 39)
        S = nx.Graph(); S.add_nodes_from(range(15)); S.add_edges_from(S_edges)
        assert nx.check_planarity(S)[0]
        H = nx.Graph(); H.add_nodes_from(range(15)); H.add_edges_from(tuple(e) for e in Kset - Sset)
        planar, cert = nx.check_planarity(H, counterexample=True)
        if planar:
            print("PLANAR complement found in", fn, sorted(S_edges)); bad += 1; continue
        ce = [tuple(e) for e in cert.edges()]
        assert all(frozenset(e) in Kset - Sset for e in ce), "certificate not inside H"
        if not is_kuratowski(ce):
            print("certificate check FAILED", fn); bad += 1
    print(fn, "checked so far", total)
print("total", total, "failures", bad)
