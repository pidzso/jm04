"""links_brute.py: brute force over ALL edge subsets of K_{a,b,c} with 3V-7 or 3V-6 edges: planar ones, iso classes, complement planarity.
Usage: python links_brute.py a b c"""
import sys, itertools, time
import networkx as nx
from collections import Counter
try:
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x4000)
except Exception:
    pass
na, nb, nc = map(int, sys.argv[1:4])
V = na + nb + nc
part = [0] * na + [1] * nb + [2] * nc
K = [(u, v) for u, v in itertools.combinations(range(V), 2) if part[u] != part[v]]
TMAX = 3 * V - 6
t0 = time.time()
buckets = {}
raw = 0
for k in (TMAX - 1, TMAX):
    if k > len(K):
        continue
    for rem in itertools.combinations(range(len(K)), len(K) - k):
        rs = set(rem)
        S = nx.Graph(); S.add_nodes_from(range(V))
        S.add_edges_from(K[i] for i in range(len(K)) if i not in rs)
        if not nx.check_planarity(S)[0]:
            continue
        raw += 1
        h = nx.weisfeiler_lehman_graph_hash(S, iterations=4)
        L = buckets.setdefault(h, [])
        if any(nx.is_isomorphic(G, S) for G, _ in L):
            continue
        comp = nx.Graph(); comp.add_nodes_from(range(V)); comp.add_edges_from(K[i] for i in rem)
        L.append((S, nx.check_planarity(comp)[0]))
res = Counter((S.number_of_edges(), len(K) - S.number_of_edges(), p) for L in buckets.values() for S, p in L)
print(f'K{na},{nb},{nc}: raw planar={raw}; summary (|S|,|comp|,comp planar): {dict(res)}  {time.time()-t0:.1f}s')
