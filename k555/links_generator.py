"""links_generator.py (second method): all planar subgraphs S of K_{n,n,n} with 3V-7 or 3V-6 edges, up to isomorphism (equal part sizes only).
Structure used (Lemmas 6.3 and 8.1 of the paper): S is a triangulation (all faces rainbow triangles), or S has rainbow triangles
plus one 4-cycle face Q. Each pair of parts has (#triangles + #Q-edges of that pair)/2 edges.
Naming of the parts (WLOG, parts are interchangeable):
  - S triangulation: any; every pair has V-2 edges; every C-vertex link is a cycle of H = S[A u B].
  - Q uses two parts: call them A,B; e_AB = V-1; C misses Q, so all C links are cycles.
  - Q = x1 y x2 z uses three parts (x1,x2 same part X): call X,Z = A,B and Y = C; e_AB = V-2;
    links of C-vertices are cycles except y, whose link is an x1..x2 path of H (even length >= 2).
Hence H has V-2 or V-1 edges, at most one C-vertex has a path link, and each AB edge lies on <= 2 links.
Final acceptance only: S planar and |S| in {3V-7, 3V-6}.
Usage: links_generator.py n   (writes out/links_nnn.pkl next to this script)"""
import sys, itertools, time, pickle
import networkx as nx
from collections import Counter

try:
    import ctypes
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x4000)
except Exception:
    pass

n = int(sys.argv[1]) if len(sys.argv) > 1 else 5
na = nb = nc = n
V = 3 * n
A = list(range(n)); B = list(range(n, 2 * n)); C = list(range(2 * n, 3 * n))
TMAX = 3 * V - 6
TARGETS = (TMAX - 1, TMAX)
t0 = time.time()
popcount = lambda x: bin(x).count('1')

masks = list(range(1 << nb))
colperms = list(itertools.permutations(range(nb)))
pm = [[sum(((m >> i) & 1) << p[i] for i in range(nb)) for m in masks] for p in colperms]
seen = set()
Hs = []
for rows in itertools.combinations_with_replacement(masks, na):
    e = sum(popcount(r) for r in rows)
    if e not in (V - 2, V - 1):
        continue
    key = min(tuple(sorted(t[r] for r in rows)) for t in pm)
    if key in seen:
        continue
    seen.add(key)
    H = nx.Graph()
    H.add_nodes_from(A + B)
    for i, r in enumerate(rows):
        for j in range(nb):
            if (r >> j) & 1:
                H.add_edge(A[i], B[j])
    plH, certH = nx.check_planarity(H, counterexample=True)
    if plH:
        Hs.append(H)
    else:
        Hc = nx.Graph(certH.edges())
        assert all(H.has_edge(*e) for e in Hc.edges())
        while any(Hc.degree(v) == 2 for v in Hc):
            v = next(v for v in Hc if Hc.degree(v) == 2)
            a, b = list(Hc[v]); assert not Hc.has_edge(a, b)
            Hc.remove_node(v); Hc.add_edge(a, b)
        assert nx.is_isomorphic(Hc, nx.complete_graph(5)) or nx.is_isomorphic(Hc, nx.complete_bipartite_graph(3, 3)), 'H cert'
print(f'H classes with {V-2}..{V-1} edges, planar: {len(Hs)}  {time.time()-t0:.1f}s', flush=True)


def cycles(H):
    cyc = set()
    adj = {v: sorted(H[v]) for v in H}

    def dfs(start, path, pset):
        v = path[-1]
        for w in adj[v]:
            if w == start and len(path) >= 3:
                cyc.add((frozenset(path), frozenset(frozenset((path[i], path[(i + 1) % len(path)])) for i in range(len(path)))))
            if w in pset or w < start:
                continue
            path.append(w); pset.add(w)
            dfs(start, path, pset)
            path.pop(); pset.discard(w)
    for s in sorted(H):
        dfs(s, [s], {s})
    return sorted(cyc, key=lambda x: (len(x[0]), sorted(x[0])))


def paths_in(edges, part_of):
    """simple paths with even #edges >= 2 whose endpoints are in the same part, inside the given edge set"""
    G = nx.Graph(); G.add_edges_from(tuple(e) for e in edges)
    out = set()
    adj = {v: list(G[v]) for v in G}

    def dfs(path, pset, es):
        v = path[-1]
        if len(path) >= 3 and (len(path) - 1) % 2 == 0 and path[0] < v:
            out.add((frozenset(path), frozenset(es)))
        for w in adj[v]:
            if w in pset:
                continue
            path.append(w); pset.add(w); es.append(frozenset((v, w)))
            dfs(path, pset, es)
            path.pop(); pset.discard(w); es.pop()
    for s in G:
        dfs([s], {s}, [])
    return out


buckets = {}
nraw = 0
REJ = [0, 0]  # rejected as non-planar, of which certified


def add_S(S):
    global nraw
    nraw += 1
    h = nx.weisfeiler_lehman_graph_hash(S, iterations=4)
    L = buckets.setdefault(h, [])
    for G in L:
        if nx.is_isomorphic(G, S):
            return
    L.append(S)


def build(H, sets):
    S = H.copy(); S.add_nodes_from(C)
    for ci, vs in zip(C, sets):
        for v in vs:
            S.add_edge(ci, v)
    if S.number_of_edges() not in TARGETS:
        return
    pl, cert = nx.check_planarity(S, counterexample=True)
    if pl:
        add_S(S)
    else:  # certify every rejection: Kuratowski subdivision inside S
        REJ[0] += 1
        Hc = nx.Graph(cert.edges())
        assert all(S.has_edge(*e) for e in Hc.edges())
        changed = True
        while changed:
            changed = False
            for v in list(Hc):
                if Hc.degree(v) == 2:
                    a, b = list(Hc[v])
                    if not Hc.has_edge(a, b):
                        Hc.remove_node(v); Hc.add_edge(a, b); changed = True
                        break
        if nx.is_isomorphic(Hc, nx.complete_graph(5)) or nx.is_isomorphic(Hc, nx.complete_bipartite_graph(3, 3)):
            REJ[1] += 1


part_of = {v: 0 if v in A else 1 for v in A + B}
for hi, H in enumerate(Hs):
    eAB = H.number_of_edges()
    if min(dict(H.degree()).values()) < 1:
        continue  # every A/B vertex has a B/A neighbour: its link alternates the other two parts
    cyc = cycles(H)
    cover = {frozenset(e): 0 for e in H.edges()}
    budget = TMAX - eAB          # max number of C-edges
    chosen = []

    def rec(start, k, csum, want_path):
        ncyc = nc - (1 if want_path else 0)
        if k == ncyc:
            deficit = 2 * eAB - sum(cover.values())
            if not want_path:
                if deficit in (0, 4):
                    build(H, chosen)
            else:
                # the path covers edges of cover<=1; afterwards exactly 2 AB edges (x1z, zx2) have cover 1
                avail = [e for e, c in cover.items() if c <= 1]
                for vs, es in paths_in(avail, part_of):
                    if csum + len(vs) > budget:
                        continue
                    if deficit - len(es) == 2:
                        build(H, chosen + [vs])
            return
        rem = nc - k
        for idx in range(start, len(cyc)):
            vs, es = cyc[idx]
            if csum + len(vs) + 3 * (rem - 1) > budget:
                continue
            if any(cover[e] >= 2 for e in es):
                continue
            for e in es:
                cover[e] += 1
            deficit = 2 * eAB - sum(cover.values())
            if deficit - (budget - csum - len(vs)) <= 4:
                chosen.append(vs)
                rec(idx, k + 1, csum + len(vs), want_path)
                chosen.pop()
            for e in es:
                cover[e] -= 1

    rec(0, 0, 0, False)
    if eAB == V - 2:
        rec(0, 0, 0, True)
    if hi % 100 == 0:
        print(f'H {hi}/{len(Hs)} raw={nraw} classes={sum(len(x) for x in buckets.values())} {time.time()-t0:.1f}s', flush=True)

sheets = [G for L in buckets.values() for G in L]
print(f'done: raw={nraw} classes={len(sheets)} rejected-nonplanar={REJ[0]} certified={REJ[1]} {time.time()-t0:.1f}s', flush=True)
part = {v: (0 if v in A else 1 if v in B else 2) for v in range(V)}
Kall = [(u, v) for u, v in itertools.combinations(range(V), 2) if part[u] != part[v]]
res = Counter()
for S in sheets:
    comp = nx.Graph(); comp.add_nodes_from(range(V))
    comp.add_edges_from(e for e in Kall if not S.has_edge(*e))
    res[(S.number_of_edges(), comp.number_of_edges(), nx.check_planarity(comp)[0])] += 1
print('summary (|S|, |comp|, comp planar): count', dict(res))
with open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'out', f'links_{n}{n}{n}.pkl'), 'wb') as f:
    pickle.dump([sorted(S.edges()) for S in sheets], f)
print(f'total {time.time()-t0:.1f}s', flush=True)
