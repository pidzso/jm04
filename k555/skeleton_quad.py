"""Triangulations T with one monochromatic edge e such that T-e is properly
3-coloured with classes A (contains e, |A|=p), B (|B|=q), C (|C|=r).

T-C = Q+ : plane graph on A u B with the A-B edges of T plus e=a0a1, E = p+q+r-2+t
edges, whose faces are r C-faces (link cycles of the C vertices) plus t triangles
a0 a1 b (t = number of B vertices among the two apexes of e, 0..2).
Usage:
  skeleton_quad.py validate VMAX     cross-check: generator (delete B vs delete C) and brute force
  skeleton_quad.py k555 OUT.pkl      test K5,5,5 - (T-e) for planarity for every T
"""
import sys, time, itertools, pickle
import networkx as nx
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from importlib.machinery import SourceFileLoader
eul = SourceFileLoader("skeleton_tri", __import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "skeleton_tri.py")).load_module()

pc = eul.pc

def gen_Qplus(p, q, nb):
    """rows a0..a_{p-1} as q-bit masks; (a0,a1) unordered, a2.. multiset; nb bipartite edges"""
    vals0 = list(range(1, 1 << q))                      # a0,a1 have the mono edge too: >=1 B-neighbour
    vals = [v for v in range(1 << q) if pc(v) >= 2]
    rest_iter = list(itertools.combinations_with_replacement(vals, p - 2))
    for r01 in itertools.combinations_with_replacement(vals0, 2):
        s01 = pc(r01[0]) + pc(r01[1])
        for rest in rest_iter:
            if s01 + sum(pc(x) for x in rest) != nb:
                continue
            rows = r01 + rest
            cd = [sum((x >> j) & 1 for x in rows) for j in range(q)]
            if min(cd) < 2 or any(cd[j] < cd[j + 1] for j in range(q - 1)):
                continue
            yield rows

def two_covers_multi(edges, cycles, k):
    cov = {e: 0 for e in edges}
    bye = {e: [] for e in edges}
    for i, c in enumerate(cycles):
        for e in c[1]:
            bye[e].append(i)
    chosen = []
    seen = set()
    def rec():
        if len(chosen) == k:
            if all(v == 2 for v in cov.values()):
                key = tuple(sorted(chosen))
                if key not in seen:
                    seen.add(key)
                    yield key
            return
        open_e = [e for e in edges if cov[e] < 2]
        if not open_e:
            return
        e = min(open_e, key=lambda e: len(bye[e]))
        for i in bye[e]:
            if any(cov[f] >= 2 for f in cycles[i][1]):
                continue
            for f in cycles[i][1]:
                cov[f] += 1
            chosen.append(i)
            yield from rec()
            chosen.pop()
            for f in cycles[i][1]:
                cov[f] -= 1
    yield from rec()

def mono_triangulations(p, q, r):
    V = p + q + r
    for t in range(0, 3):
        EQ = p + q + r - 2 + t
        nb = EQ - 1
        if nb > p * q:
            continue
        for rows in gen_Qplus(p, q, nb):
            Q = nx.Graph()
            Q.add_nodes_from([("a", i) for i in range(p)] + [("b", j) for j in range(q)])
            Q.add_edge(("a", 0), ("a", 1))
            for i, row in enumerate(rows):
                for j in range(q):
                    if (row >> j) & 1:
                        Q.add_edge(("a", i), ("b", j))
            if not nx.is_biconnected(Q) or not nx.check_planarity(Q)[0]:
                continue
            edges = [frozenset(e) for e in Q.edges()]
            cycles = []
            for cyc in nx.simple_cycles(Q):
                es = frozenset(frozenset((cyc[k], cyc[(k + 1) % len(cyc)])) for k in range(len(cyc)))
                cycles.append((tuple(cyc), es))
            for sol in two_covers_multi(edges, cycles, r + t):
                tri = [i for i in sol if len(cycles[i][0]) == 3]
                for nonC in set(itertools.combinations(tri, t)):
                    rest = list(sol)
                    for i in nonC:
                        rest.remove(i)
                    T = Q.copy()
                    for kk, i in enumerate(rest):
                        for v in cycles[i][0]:
                            T.add_edge(("c", kk), v)
                    if T.number_of_edges() != 3 * V - 6:
                        continue
                    if nx.check_planarity(T)[0]:
                        T.remove_edge(("a", 0), ("a", 1))   # yield S = T - e
                        yield T

def relabel_std(T, roles):
    """roles maps generator class letter -> output class index; output nodes (cls, i)"""
    return nx.relabel_nodes(T, {v: (roles[v[0]], v[1]) for v in T})

def gen_all(sizes, mode):
    """all T for class sizes (s0,s1,s2) (output classes 0,1,2); mono class m, deleted class d.
    mode 'first': d = smallest-index non-mono class; 'second': the other one."""
    out = []
    for m in range(3):
        others = [k for k in range(3) if k != m]
        d = others[0] if mode == "first" else others[1]
        b = [k for k in others if k != d][0]
        if sizes[m] < 2:
            continue
        for T in mono_triangulations(sizes[m], sizes[b], sizes[d]):
            out.append(relabel_std(T, {"a": m, "b": b, "c": d}))
    return out

def brute(sizes):
    nodes = [(k, i) for k in range(3) for i in range(sizes[k])]
    bi = [(u, v) for u, v in itertools.combinations(nodes, 2) if u[0] != v[0]]
    mo = [(u, v) for u, v in itertools.combinations(nodes, 2) if u[0] == v[0]]
    V = len(nodes)
    out = []
    for e in mo:
        for S in itertools.combinations(bi, 3 * V - 7):
            G = nx.Graph(); G.add_nodes_from(nodes); G.add_edges_from(S); G.add_edge(*e)
            if nx.check_planarity(G)[0]:
                G.remove_edge(*e)
                out.append(G)
    return out

def isoset(graphs):
    st = eul.IsoStore()
    for G in graphs:
        st.add(G)
    return st

def same(st1, st2):
    if st1.n != st2.n:
        return False
    for G in st1.all():
        if st2.add(G):
            return False
    return True

if __name__ == "__main__":
    eul.lowprio()
    t0 = time.time()
    if sys.argv[1] == "validate":
        for V in range(5, int(sys.argv[2]) + 1):
            for sizes in sorted({tuple(sorted(s)) for s in itertools.product(range(1, V), repeat=3) if sum(s) == V}):
                a = isoset(gen_all(sizes, "first")); b = isoset(gen_all(sizes, "second"))
                line = f"V={V} sizes={sizes} gen_first={a.n} gen_second={b.n} agree={same(a, b)}"
                nbi = sum(sizes[i] * sizes[j] for i, j in [(0, 1), (0, 2), (1, 2)])
                if len(sys.argv) > 3 and nbi <= int(sys.argv[3]):
                    c = isoset(brute(sizes))
                    line += f" brute={c.n} agree_brute={same(a, c)}"
                print(line, f"{time.time()-t0:.1f}s", flush=True)
    elif sys.argv[1] == "k555":
        K = nx.complete_multipartite_graph(5, 5, 5)
        st = eul.IsoStore()
        nraw = 0
        for T in mono_triangulations(5, 5, 5):
            nraw += 1
            st.add(T)
        print("raw", nraw, "iso classes of S=T-e, classes 5,5,5:", st.n, f"{time.time()-t0:.1f}s", flush=True)
        res = []
        nplanar = 0
        for T in st.all():
            m = {v: {"a": 0, "b": 5, "c": 10}[v[0]] + v[1] for v in T}
            T2 = nx.relabel_nodes(T, m)
            S = T2
            H = nx.Graph(); H.add_nodes_from(range(15))
            H.add_edges_from(e for e in K.edges() if not S.has_edge(*e))
            assert S.number_of_edges() == 38 and H.number_of_edges() == 37
            assert all(S.has_edge(*e) for e in S.edges() if True) and all(K.has_edge(*e) for e in S.edges())
            ok = nx.check_planarity(H)[0]
            nplanar += ok
            res.append((sorted(S.edges()), ok))
        print("complements planar:", nplanar, "of", st.n, f"{time.time()-t0:.1f}s")
        with open(sys.argv[2], "wb") as f:
            pickle.dump(res, f)
