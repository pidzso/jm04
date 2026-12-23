"""Enumerate 3-coloured (Eulerian) triangulations via the bipartite skeleton Q.

A 3-coloured triangulation T with classes A,B,C (|A|=p<=|B|=q<=|C|=r): T-C is a
2-connected plane bipartite graph Q on A u B with p+q+r-2 edges whose r faces are
cycles; each c in C is joined to the vertices of one face. Conversely Q plus r
cycles covering every edge of Q exactly twice, each joined to a new vertex, gives
a graph with 3V-6 edges; it is a 3-coloured triangulation iff it is planar.
Usage: skeleton_tri.py validate VMAX   |   skeleton_tri.py kpqr p q r   |   skeleton_tri.py k555 OUT.pkl
"""
import sys, time, ctypes, itertools, pickle
import networkx as nx

def lowprio():
    try:
        k = ctypes.windll.kernel32
        k.SetPriorityClass(k.GetCurrentProcess(), 0x4000)  # BELOW_NORMAL
    except Exception:
        pass

pc = lambda x: bin(x).count("1")

def gen_Q(p, q, E):
    vals = sorted(v for v in range(1 << q) if pc(v) >= 2)
    for rows in itertools.combinations_with_replacement(vals, p):
        if sum(pc(r) for r in rows) != E:
            continue
        cd = [sum((r >> j) & 1 for r in rows) for j in range(q)]
        if min(cd) < 2 or any(cd[j] < cd[j + 1] for j in range(q - 1)):
            continue
        yield rows

def two_covers(edges, cycles, r):
    """all sets of r cycles covering every edge exactly twice"""
    cov = {e: 0 for e in edges}
    bye = {e: [] for e in edges}
    for i, c in enumerate(cycles):
        for e in c[1]:
            bye[e].append(i)
    chosen = []
    def rec(start_ok):
        if len(chosen) == r:
            if all(v == 2 for v in cov.values()):
                yield list(chosen)
            return
        # edge with fewest coverage, most constrained
        e = min((e for e in edges if cov[e] < 2), key=lambda e: (len(bye[e]), cov[e]), default=None)
        if e is None:
            return
        # choose ALL the missing cycles through e at once, as a multiset, so each
        # solution is reached once (a cycle may be used twice: both sides of Q = one
        # cycle; other duplicates collapse edges and fail the edge-count test later)
        need = 2 - cov[e]
        if len(chosen) + need > r:
            return
        for combo in itertools.combinations_with_replacement(bye[e], need):
            for i in combo:
                for f in cycles[i][1]:
                    cov[f] += 1
            if all(cov[f] <= 2 for i in combo for f in cycles[i][1]):
                chosen.extend(combo)
                yield from rec(True)
                del chosen[len(chosen) - need:]
            for i in combo:
                for f in cycles[i][1]:
                    cov[f] -= 1
    seen = set()
    for sol in rec(True):
        key = tuple(sorted(sol))
        if key not in seen:
            seen.add(key)
            yield key

def triangulations(p, q, r):
    E = p + q + r - 2
    if E > p * q:
        return
    for rows in gen_Q(p, q, E):
        Q = nx.Graph()
        Q.add_nodes_from([("a", i) for i in range(p)] + [("b", j) for j in range(q)])
        for i, row in enumerate(rows):
            for j in range(q):
                if (row >> j) & 1:
                    Q.add_edge(("a", i), ("b", j))
        if not nx.is_biconnected(Q):
            continue
        if not nx.check_planarity(Q)[0]:
            continue
        edges = [frozenset(e) for e in Q.edges()]
        cycles = []
        for cyc in nx.simple_cycles(Q):
            if len(cyc) < 4:
                continue
            es = frozenset(frozenset((cyc[k], cyc[(k + 1) % len(cyc)])) for k in range(len(cyc)))
            cycles.append((tuple(cyc), es))
        for sol in two_covers(edges, cycles, r):
            T = Q.copy()
            for k, i in enumerate(sol):
                for v in cycles[i][0]:
                    T.add_edge(("c", k), v)
            if T.number_of_edges() != 3 * (p + q + r) - 6:
                continue
            if nx.check_planarity(T)[0]:
                yield T

class IsoStore:
    def __init__(self):
        self.buckets = {}
        self.n = 0
    def add(self, G):
        h = nx.weisfeiler_lehman_graph_hash(G, iterations=4)
        for H in self.buckets.get(h, []):
            if nx.is_isomorphic(G, H):
                return False
        self.buckets.setdefault(h, []).append(G)
        self.n += 1
        return True
    def all(self):
        for b in self.buckets.values():
            yield from b

def all_eulerian(V):
    st = IsoStore()
    for p in range(2, V):
        for q in range(p, V):
            r = V - p - q
            if r < q:
                continue
            for T in triangulations(p, q, r):
                st.add(T)
    return st

if __name__ == "__main__":
    lowprio()
    t0 = time.time()
    if sys.argv[1] == "validate":
        expect = {6: 1, 7: 0, 8: 1, 9: 1, 10: 2, 11: 2, 12: 8, 13: 8, 14: 32, 15: 57, 16: 185, 17: 466}
        for V in range(6, int(sys.argv[2]) + 1):
            st = all_eulerian(V)
            print(V, st.n, "expected", expect.get(V), "ok" if st.n == expect.get(V) else "MISMATCH", f"{time.time()-t0:.1f}s", flush=True)
    elif sys.argv[1] == "kpqr":
        p, q, r = map(int, sys.argv[2:5])
        st = IsoStore()
        for T in triangulations(p, q, r):
            st.add(T)
        K = nx.complete_multipartite_graph(p, q, r)
        off = {"a": 0, "b": p, "c": p + q}
        nok = 0
        for T in st.all():
            T2 = nx.relabel_nodes(T, {v: off[v[0]] + v[1] for v in T})
            H = nx.Graph(); H.add_nodes_from(range(p + q + r))
            H.add_edges_from(e for e in K.edges() if not T2.has_edge(*e))
            if nx.check_planarity(H)[0]:
                nok += 1
                if nok == 1:
                    print("PLANAR complement; T edges:", sorted(T2.edges()))
        print(f"K{p},{q},{r}: Eulerian triangulations with these classes: {st.n}; planar complements: {nok}; {time.time()-t0:.1f}s")
    elif sys.argv[1] == "k555":
        st = IsoStore()
        for T in triangulations(5, 5, 5):
            st.add(T)
        print("Eulerian triangulations with classes 5,5,5:", st.n, f"{time.time()-t0:.1f}s")
        K = nx.complete_multipartite_graph(5, 5, 5)
        lab = {}
        res = []
        for T in st.all():
            # relabel to integers 0..14: a->0..4, b->5..9, c->10..14
            m = {v: {"a": 0, "b": 5, "c": 10}[v[0]] + v[1] for v in T}
            T2 = nx.relabel_nodes(T, m)
            H = nx.Graph()
            H.add_nodes_from(range(15))
            H.add_edges_from(e for e in K.edges() if not T2.has_edge(*e))
            ok = nx.check_planarity(H)[0]
            degs = sorted(d for _, d in T2.degree())
            res.append((sorted(T2.edges()), ok))
            print("T degs", degs, "H edges", H.number_of_edges(), "H planar", ok)
        with open(sys.argv[2], "wb") as f:
            pickle.dump(res, f)
        print("done", f"{time.time()-t0:.1f}s")
