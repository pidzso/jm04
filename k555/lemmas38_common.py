# lemmas38_common.py : helpers of test_lemmas_38.py and test_lemmas_other_sizes.py (no code shared with the other programs).
import ctypes, itertools
from collections import defaultdict, Counter


def lower_priority():
    try:
        k = ctypes.windll.kernel32
        k.GetCurrentProcess.restype = ctypes.c_void_p
        k.SetPriorityClass.argtypes = [ctypes.c_void_p, ctypes.c_uint]
        k.SetPriorityClass(k.GetCurrentProcess(), 0x4000)  # BELOW_NORMAL
    except Exception:
        pass


def ham_cycle(vs, adj):
    """Held-Karp: does the graph induced on list vs (adj: dict v->set) have a Hamiltonian cycle (>= 3 vertices)?"""
    n = len(vs)
    if n < 3:
        return False
    idx = {v: i for i, v in enumerate(vs)}
    nb = [0] * n
    for v in vs:
        for u in adj[v]:
            if u in idx:
                nb[idx[v]] |= 1 << idx[u]
    full = (1 << n) - 1
    # dp[mask] = bitmask of end vertices reachable by a path from 0 visiting exactly mask
    dp = [0] * (1 << n)
    dp[1] = 1
    for mask in range(1, 1 << n):
        if not (mask & 1):
            continue
        ends = dp[mask]
        if not ends:
            continue
        e = ends
        while e:
            b = e & -e
            v = b.bit_length() - 1
            e ^= b
            ext = nb[v] & ~mask
            while ext:
                c = ext & -ext
                u = c.bit_length() - 1
                ext ^= c
                dp[mask | c] |= c
    ends = dp[full]
    return bool(ends & nb[0])


def selftest_ham():
    def g(n, edges):
        a = {i: set() for i in range(n)}
        for u, v in edges:
            a[u].add(v); a[v].add(u)
        return list(range(n)), a
    tests = [
        (g(3, [(0, 1), (1, 2), (0, 2)]), True),
        (g(2, [(0, 1)]), False),
        (g(4, [(0, 1), (1, 2), (2, 3), (3, 0)]), True),
        (g(4, [(0, 1), (0, 2), (0, 3)]), False),
        (g(6, [(0, 1), (1, 2), (0, 2), (3, 4), (4, 5), (3, 5)]), False),
    ]
    k33 = [(i, j) for i in range(3) for j in range(3, 6)]
    pm = [(0, 3), (1, 4), (2, 5)]
    tests.append((g(6, [e for e in k33 if e not in pm]), True))
    tests.append((g(6, [e for e in k33 if e not in pm + [(0, 4)]]), False))
    tests.append((g(0, []), False))
    tests.append((g(1, []), False))
    for (vs, a), want in tests:
        assert ham_cycle(vs, a) == want, (vs, a, want)


class Sheet:
    def __init__(self, line, sizes):
        self.sizes = sizes
        n = sum(sizes)
        self.n = n
        base = [0, sizes[0], sizes[0] + sizes[1]]
        self.part = [0] * n
        for p in range(3):
            for i in range(sizes[p]):
                self.part[base[p] + i] = p
        self.parts = [[v for v in range(n) if self.part[v] == p] for p in range(3)]
        fs = [tuple(int(x) for x in f.split(',')) for f in line.strip().split(';')]
        self.quad = [f for f in fs if len(f) == 4]
        self.tris = [f for f in fs if len(f) == 3]
        assert len(self.quad) <= 1
        self.quad = self.quad[0] if self.quad else None
        self.adj = {v: set() for v in range(n)}
        self.efaces = defaultdict(list)
        for f in fs:
            m = len(f)
            for i in range(m):
                a, b = f[i], f[(i + 1) % m]
                self.adj[a].add(b); self.adj[b].add(a)
                self.efaces[frozenset((a, b))].append(f)
        self.E = sum(len(s) for s in self.adj.values()) // 2
        for e, l in self.efaces.items():
            assert len(l) == 2, (e, l)
        for t in self.tris:
            assert len({self.part[v] for v in t}) == 3
        # U = K - S
        self.uadj = {v: {u for u in range(n) if self.part[u] != self.part[v] and u not in self.adj[v]} for v in range(n)}
        self.qset = set(self.quad) if self.quad else set()
        self.inner = [v for v in range(n) if v not in self.qset]
        self._good = {}

    def c(self, v, p):
        return sum(1 for u in self.adj[v] if self.part[u] == p)

    def others(self, p):
        return [q for q in range(3) if q != p]

    def balanced(self, v):
        a, b = self.others(self.part[v])
        return self.c(v, a) == self.c(v, b)

    def k(self, v):
        a, b = self.others(self.part[v])
        return self.c(v, a) if self.c(v, a) == self.c(v, b) else None

    def good(self, v):
        if v not in self._good:
            W = sorted(self.uadj[v])
            self._good[v] = ham_cycle(W, self.uadj)
        return self._good[v]

    def eS(self, T):
        T = set(T)
        return sum(1 for a in T for b in self.adj[a] if b in T) // 2

    def delta(self, P, u):
        # S-neighbours of u in the part that is neither P nor part(u)
        q = 3 - P - self.part[u]
        return self.c(u, q)

    def eP(self, P):
        a, b = self.others(P)
        return sum(1 for u in self.parts[a] for w in self.adj[u] if self.part[w] == b)

    def link_cycle(self, v):
        """for a vertex all of whose faces are triangles: return the link as cyclic list, or None"""
        ed = []
        for t in self.tris:
            if v in t:
                ed.append(tuple(x for x in t if x != v))
        if any(v in q for q in ([self.quad] if self.quad else [])):
            return None
        nbr = defaultdict(list)
        for a, b in ed:
            nbr[a].append(b); nbr[b].append(a)
        if set(nbr) != self.adj[v] or any(len(x) != 2 for x in nbr.values()):
            return None
        start = next(iter(nbr))
        cyc = [start]; prev = None; cur = start
        while True:
            nx = [w for w in nbr[cur] if w != prev]
            nxt = nx[0] if prev is not None else nbr[cur][0]
            if nxt == start:
                break
            cyc.append(nxt); prev, cur = cur, nxt
            if len(cyc) > len(nbr):
                return None
        return cyc if len(cyc) == len(nbr) else None


def wl_class_key(adj):
    import networkx as nx
    G = nx.Graph()
    for v, s in adj.items():
        G.add_node(v)
        for u in s:
            if u > v:
                G.add_edge(v, u)
    return G, nx.weisfeiler_lehman_graph_hash(G, iterations=4)


class Classifier:
    def __init__(self):
        self.buckets = defaultdict(list)  # hash -> list of (graph, id)
        self.n = 0

    def cls(self, adj):
        import networkx as nx
        G, h = wl_class_key(adj)
        for H, i in self.buckets[h]:
            if nx.is_isomorphic(G, H):
                return i
        i = self.n
        self.n += 1
        self.buckets[h].append((G, i))
        return i
