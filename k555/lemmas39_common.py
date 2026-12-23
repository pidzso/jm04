"""lemmas39_common.py: shared helpers of test_lemmas_39.py."""
import itertools, os
import networkx as nx

W = os.path.dirname(os.path.abspath(__file__))


def part(v):
    return v // 5


def ham_cycle(adj, verts):
    """True iff the graph induced on verts (adj: dict v->set) has a Hamiltonian cycle.
    A Hamiltonian cycle needs at least 3 vertices (a single edge is not a cycle)."""
    verts = list(verts)
    n = len(verts)
    if n < 3:
        return False
    idx = {v: i for i, v in enumerate(verts)}
    nb = [0] * n
    for v in verts:
        for u in adj[v]:
            if u in idx:
                nb[idx[v]] |= 1 << idx[u]
    for i in range(n):
        if bin(nb[i]).count("1") < 2:
            return False
    full = (1 << n) - 1
    # Held-Karp from vertex 0
    reach = [0] * (1 << n)  # reach[mask] = bitset of end vertices of paths 0..end covering mask
    reach[1] = 1
    for mask in range(1, 1 << n):
        if not (mask & 1):
            continue
        r = reach[mask]
        if not r:
            continue
        rr = r
        while rr:
            low = rr & -rr
            e = low.bit_length() - 1
            rr ^= low
            ext = nb[e] & ~mask
            while ext:
                lb = ext & -ext
                f = lb.bit_length() - 1
                ext ^= lb
                reach[mask | lb] |= lb
    return bool(reach[full] & nb[0])


def bad_vertices(G):
    """Return (bad, good, isolated) lists. Isolated (degree-0) vertices are bad by Definition 6.1 of the paper;
    they are returned apart from the other bad vertices."""
    adj = {v: set(G[v]) for v in G}
    bad, good, und = [], [], []
    for v in G:
        if len(adj[v]) == 0:
            und.append(v)
        elif ham_cycle(adj, adj[v]):
            good.append(v)
        else:
            bad.append(v)
    return bad, good, und


def read_faces(path):
    out = []
    with open(path) as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            out.append([tuple(int(x) for x in f.split(",")) for f in line.split(";")])
    return out


def edges_of_faces(faces):
    E = set()
    for f in faces:
        L = len(f)
        for i in range(L):
            a, b = f[i], f[(i + 1) % L]
            E.add((min(a, b), max(a, b)))
    return E


def K555():
    return {(a, b) for a in range(15) for b in range(a + 1, 15) if part(a) != part(b)}


def classes(graphs):
    """Return list of class representative indices (isomorphism classes of plain graphs)."""
    buckets = {}
    reps = []
    rep_of = [None] * len(graphs)
    for i, G in enumerate(graphs):
        h = nx.weisfeiler_lehman_graph_hash(G, iterations=4)
        lst = buckets.setdefault(h, [])
        for j in lst:
            if nx.is_isomorphic(graphs[j], G):
                rep_of[i] = j
                break
        else:
            lst.append(i)
            reps.append(i)
            rep_of[i] = i
    return reps, rep_of
