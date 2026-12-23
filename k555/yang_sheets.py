"""yang_sheets.py : re-derive the upper bound theta(K5,5,5) <= 3 from Yang 2017 (Theorem 2.3, p = 1, n = 5),
edge sets read off the paper's formulas; planarity of each sheet checked by an embedding whose Euler
characteristic is recomputed by own face tracing (check_complexes.own_planar_proof)."""
import os, itertools, importlib.util
import networkx as nx
spec = importlib.util.spec_from_file_location("check_complexes", os.path.join(os.path.dirname(os.path.abspath(__file__)), "check_complexes.py"))
fc = importlib.util.module_from_spec(spec); spec.loader.exec_module(fc)

n = 5
a = lambda i: i % n
b = lambda i: n + i % n
c = lambda i: 2 * n + i % n
E = lambda u, v: frozenset((u, v))
# G1 = G[a_i b_i c_i] (j = k = 0), the edge-set form on page 136
G1 = set()
for i in range(1, n - 1):
    G1 |= {E(a(i), b(i - 1)), E(a(i), b(i)), E(a(i), b(i + 1)), E(a(i), c(i - 1)), E(a(i), c(i)), E(a(i), c(i + 1))}
    G1 |= {E(b(i), c(i - 1)), E(b(i), c(i)), E(b(i), c(i + 1))}
G1 |= {E(a(0), b(0)), E(a(0), b(1)), E(a(n - 1), b(n - 2)), E(a(n - 1), b(n - 1))}
G1 |= {E(a(0), c(0)), E(a(0), c(1)), E(a(n - 1), c(n - 2)), E(a(n - 1), c(n - 1))}
G1 |= {E(b(0), c(0)), E(b(0), c(1)), E(b(n - 1), c(n - 2)), E(b(n - 1), c(n - 1))}
# G2 = edges (3) and (5) with t = 2; G3 = edges (1), (2), (4), (6) with t = 1
G2 = set()
for i in range(n):
    G2 |= {E(a(i), b(i - 3)), E(a(i), b(i - 2)), E(b(i), c(i + 2)), E(b(i), c(i + 3))}
G3 = {E(a(0), b(-1)), E(a(0), c(-1)), E(a(n - 1), b(0)), E(a(n - 1), c(0)), E(b(0), c(-1)), E(b(-1), c(0))}
for i in range(n):
    G3 |= {E(a(i), c(i - 3)), E(a(i), c(i - 2))}
K = fc.complement(frozenset(), (5, 5, 5))
print("sizes", len(G1), len(G2), len(G3), "disjoint", not (G1 & G2 or G1 & G3 or G2 & G3), "union is K5,5,5", (G1 | G2 | G3) == set(K))
for name, G in (("G1", G1), ("G2", G2), ("G3", G3)):
    H = nx.Graph(); H.add_nodes_from(range(15)); H.add_edges_from(tuple(e) for e in G)
    ok, emb = nx.check_planarity(H)
    print(name, "planar", ok, "own Euler check of the embedding", ok and fc.own_planar_proof(15, G, emb))
