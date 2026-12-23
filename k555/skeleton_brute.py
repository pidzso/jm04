"""Brute-force cross-check of skeleton_quad.py at 9 vertices: all planar graphs with 3V-6 edges
made of one monochromatic edge (fixed as (m,0)-(m,1) by symmetry, one per class m with
size >= 2) plus 3V-7 bichromatic edges; store S = T - e up to isomorphism and compare
with the generator. Usage: skeleton_brute.py s0 s1 s2"""
import sys, time, itertools
import networkx as nx
from importlib.machinery import SourceFileLoader
import os
here = os.path.dirname(os.path.abspath(__file__))
mono = SourceFileLoader("skeleton_quad", os.path.join(here, "skeleton_quad.py")).load_module()

mono.eul.lowprio()
t0 = time.time()
sizes = tuple(map(int, sys.argv[1:4]))
nodes = [(k, i) for k in range(3) for i in range(sizes[k])]
V = len(nodes)
bi = [(u, v) for u, v in itertools.combinations(nodes, 2) if u[0] != v[0]]
drop = len(bi) - (3 * V - 7)
out = []
n = 0
base = {v: sum(1 for x in bi if v in x) for v in nodes}
classes = [0] if len(set(sizes)) == 1 else range(3)   # equal sizes: classes symmetric
for m in classes:
    if sizes[m] < 2:
        continue
    e = ((m, 0), (m, 1))
    for D in itertools.combinations(bi, drop):
        n += 1
        deg = dict(base); deg[e[0]] += 1; deg[e[1]] += 1
        for x, y in D:
            deg[x] -= 1; deg[y] -= 1
        if min(deg.values()) < 3:
            continue
        Ds = set(D)
        G = nx.Graph(); G.add_nodes_from(nodes)
        G.add_edges_from(x for x in bi if x not in Ds); G.add_edge(*e)
        if nx.check_planarity(G)[0]:
            G.remove_edge(*e)
            out.append(G)
b = mono.isoset(out)
g = mono.isoset(mono.gen_all(sizes, "first"))
print(f"sizes={sizes} tested={n} brute_classes={b.n} gen_classes={g.n} agree={mono.same(g, b)} {time.time()-t0:.1f}s")
