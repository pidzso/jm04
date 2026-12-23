# test_link_lemma.py : Lemma 6.7 (link lemma) on EVERY connected planar graph with 4..8 vertices.
# n <= 7: the networkx graph atlas (all graphs).  n = 8: every connected graph on 8 vertices has a
# non-cut vertex, so it is a connected 7-vertex graph plus one vertex with a non-empty neighbourhood;
# all 853 x 127 such extensions are generated and reduced to isomorphism classes; the number of
# connected planar classes is compared with OEIS A003094 (1, 1, 2, 6, 20, 99, 646, 5974 for n = 1..8).
# For each graph: s = 3n - 6 - m, bad = number of vertices v such that G[N(v)] has no Hamiltonian
# cycle (degree < 3 included); the lemma claims bad <= 4s.  The conclusion does not depend on the
# embedding, so no embedding is needed.  Also recorded: tight cases, graphs with cut vertices,
# with pendant vertices, with degree-2 vertices.
import sys, itertools, time
import networkx as nx
from networkx.generators.atlas import graph_atlas_g

def ham(G, vs):
    n = len(vs)
    if n < 3: return False
    idx = {v: i for i, v in enumerate(vs)}
    nb = [0] * n
    for v in vs:
        for u in G[v]:
            if u in idx: nb[idx[v]] |= 1 << idx[u]
    reach = [0] * (1 << n); reach[1] = 1
    for mask in range(1, 1 << n, 2):
        r = reach[mask]
        if not r: continue
        for j in range(n):
            if (r >> j) & 1:
                ext = nb[j] & ~mask
                while ext:
                    b = ext & -ext; ext ^= b
                    reach[mask | b] |= b
    return bool(reach[(1 << n) - 1] & nb[0])

def bad_count(G):
    return sum(1 for v in G if not ham(G, sorted(G[v])))

res = {}
def record(G):
    n = G.number_of_nodes(); m = G.number_of_edges()
    s = 3 * n - 6 - m
    b = bad_count(G)
    r = res.setdefault(n, {"graphs": 0, "viol": 0, "tight": 0, "cutv": 0, "pend": 0, "deg2": 0, "maxratio": 0.0, "s0bad": 0})
    r["graphs"] += 1
    if b > 4 * s: r["viol"] += 1; print("VIOLATION", n, m, sorted(G.edges()))
    if b == 4 * s: r["tight"] += 1
    if s == 0 and b: r["s0bad"] += 1
    if s > 0: r["maxratio"] = max(r["maxratio"], b / s)
    if any(True for _ in nx.articulation_points(G)): r["cutv"] += 1
    degs = [d for _, d in G.degree()]
    if 1 in degs: r["pend"] += 1
    if 2 in degs: r["deg2"] += 1

t0 = time.time()
atlas = graph_atlas_g()
seven = []
for G in atlas:
    n = G.number_of_nodes()
    if n < 4 or not nx.is_connected(G): continue
    if n == 7: seven.append(G)
    if nx.check_planarity(G)[0]: record(G)
print("atlas done %.1fs" % (time.time() - t0)); sys.stdout.flush()

# n = 8 by extension, classes by (degree sequence, WL hash) buckets + isomorphism test
buckets = {}
ngen = 0
for G in seven:
    for mask in range(1, 128):
        H = G.copy(); H.add_node(7)
        for i in range(7):
            if (mask >> i) & 1: H.add_edge(i, 7)
        ngen += 1
        if H.number_of_edges() > 18: continue          # 3n-6 = 18
        if not nx.check_planarity(H)[0]: continue
        key = (tuple(sorted(d for _, d in H.degree())), nx.weisfeiler_lehman_graph_hash(H, iterations=3))
        lst = buckets.setdefault(key, [])
        if any(nx.is_isomorphic(H, J) for J in lst): continue
        lst.append(H)
        record(H)
print("extensions generated", ngen, "time %.1fs" % (time.time() - t0))
expect = {4: 6, 5: 20, 6: 99, 7: 646, 8: 5974}
ok = True
for n in sorted(res):
    r = res[n]
    print(n, r, "A003094:", expect[n], "MATCH" if r["graphs"] == expect[n] else "MISMATCH")
    ok &= (r["graphs"] == expect[n] and r["viol"] == 0)
print("LEMMA 6.7 HOLDS ON ALL" if ok else "PROBLEM")
sys.exit(0 if ok else 1)
