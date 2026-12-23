"""check_complexes.py : checker for the sphere complexes of K5,5,5 (third method). Uses none of the skeleton_*/links_* code.

  check_complexes.py k555          verify the lists data/complexes_tri.txt / data/complexes_quad.txt, test every complement,
                                   compare with the class lists of the first and second methods (out/*.pkl)
  check_complexes.py validate VMAX count Eulerian triangulations on 6..VMAX vertices with out/enumerate_complexes.exe (compare with OEIS A007083)
  check_complexes.py brute p q r   brute force all planar subgraphs of K_{p,q,r} with 3V-7 / 3V-6 edges, compare with out/enumerate_complexes.exe
  check_complexes.py control p q r sheets of K_{p,q,r} with 3V-6 edges whose complement is planar (positive control)
"""
import sys, os, itertools, pickle, time, ctypes, subprocess
from collections import Counter
import networkx as nx

HERE = os.path.dirname(os.path.abspath(__file__))
GEN = os.path.join(HERE, "out", "enumerate_complexes.exe")
try:  # BELOW_NORMAL_PRIORITY_CLASS; the handle types must be declared or the pseudo-handle is truncated
    _k = ctypes.windll.kernel32
    _k.GetCurrentProcess.restype = ctypes.c_void_p
    _k.SetPriorityClass.argtypes = [ctypes.c_void_p, ctypes.c_uint32]
    _k.SetPriorityClass(_k.GetCurrentProcess(), 0x4000)
except Exception:
    pass
T0 = time.time()


def partmap(sizes):
    part = []
    for k, s in enumerate(sizes):
        part += [k] * s
    return part


def parse(text):
    out = []
    for line in text.splitlines():
        line = line.strip()
        if line:
            out.append([tuple(int(x) for x in f.split(",")) for f in line.split(";")])
    return out


def verify_complex(faces, sizes):
    """From the definition: the faces form a closed connected surface of Euler characteristic 2 whose
    1-skeleton is a spanning subgraph of K_{sizes}. Returns the edge set. Raises AssertionError otherwise."""
    part = partmap(sizes)
    V = len(part)
    nquad = sum(1 for f in faces if len(f) == 4)
    assert nquad <= 1
    ecount = Counter()
    link = {v: [] for v in range(V)}
    for f in faces:
        assert len(set(f)) == len(f) and len(f) in (3, 4)
        if len(f) == 3:
            assert sorted(part[v] for v in f) == [0, 1, 2]
        k = len(f)
        for i in range(k):
            u, x, y = f[i], f[i - 1], f[(i + 1) % k]
            assert part[u] != part[y]
            ecount[frozenset((u, y))] += 1
            link[u].append((x, y))
    assert all(c == 2 for c in ecount.values())
    edges = frozenset(ecount)
    E, F = len(edges), len(faces)
    assert E == 3 * V - 6 - nquad and F == 2 * V - 4 - nquad and V - E + F == 2
    nb = {v: set() for v in range(V)}
    for e in edges:
        u, v = tuple(e)
        nb[u].add(v); nb[v].add(u)
    for u in range(V):
        assert len(nb[u]) >= 2
        ld = Counter()
        la = {x: [] for x in nb[u]}
        for x, y in link[u]:
            assert x in nb[u] and y in nb[u]
            ld[x] += 1; ld[y] += 1
            la[x].append(y); la[y].append(x)
        assert len(link[u]) == len(nb[u]) and all(ld[x] == 2 for x in nb[u])
        start = next(iter(nb[u])); seen = {start}; st = [start]
        while st:
            x = st.pop()
            for y in la[x]:
                if y not in seen:
                    seen.add(y); st.append(y)
        assert seen == nb[u]          # the link of u is one cycle through all neighbours
    seen = {0}; st = [0]
    while st:
        x = st.pop()
        for y in nb[x]:
            if y not in seen:
                seen.add(y); st.append(y)
    assert len(seen) == V             # connected
    return edges


def canon(n, edges):
    """exact canonical form of an uncoloured graph: colour refinement + individualisation, all branches"""
    adj = [[] for _ in range(n)]
    el = [tuple(e) for e in edges]
    for u, v in el:
        adj[u].append(v); adj[v].append(u)
    best = [None]

    def refine(colors):
        while True:
            sig = [(colors[v], tuple(sorted(colors[w] for w in adj[v]))) for v in range(n)]
            keys = sorted(set(sig))
            idx = {k: i for i, k in enumerate(keys)}
            new = [idx[s] for s in sig]
            if len(keys) == len(set(colors)):
                return new
            colors = new

    def rec(colors):
        colors = refine(colors)
        if max(colors) + 1 == n:
            code = tuple(sorted((min(colors[u], colors[v]), max(colors[u], colors[v])) for u, v in el))
            if best[0] is None or code < best[0]:
                best[0] = code
            return
        cnt = Counter(colors)
        c = min(x for x in cnt if cnt[x] > 1)
        for v in range(n):
            if colors[v] == c:
                new = [2 * x for x in colors]
                new[v] = 2 * c - 1
                rec(new)
    rec([0] * n)
    return best[0]


def is_kuratowski_subdivision(sub_edges, host_edges):
    """own check: sub_edges is a subset of host_edges and forms a subdivision of K5 or K3,3. Returns 'K5', 'K33' or None"""
    sub = {frozenset(e) for e in sub_edges}
    if not sub or not sub <= host_edges:
        return None
    nb = {}
    for e in sub:
        u, v = tuple(e)
        nb.setdefault(u, set()).add(v); nb.setdefault(v, set()).add(u)
    branch = [v for v in nb if len(nb[v]) >= 3]
    if any(len(nb[v]) < 2 for v in nb):
        return None
    bset = set(branch)
    pairs = []
    used_inner = set()
    for b in branch:
        for first in nb[b]:
            prev, cur = b, first
            inner = []
            while cur not in bset:
                inner.append(cur)
                nxt = [w for w in nb[cur] if w != prev]
                if len(nxt) != 1:
                    return None
                prev, cur = cur, nxt[0]
            if cur == b:
                return None
            pairs.append((b, cur, tuple(inner)))
            used_inner.update(inner)
    if used_inner | bset != set(nb):          # a cycle of degree-2 vertices outside the paths
        return None
    und = Counter(frozenset((a, b)) for a, b, _ in pairs)
    if any(c != 2 for c in und.values()):     # each path is seen from both ends; a parallel pair gives 4
        return None
    k = len(und)
    deg = Counter()
    for e in und:
        for v in e:
            deg[v] += 1
    if len(branch) == 5 and k == 10 and all(deg[v] == 4 for v in branch):
        return "K5"
    if len(branch) == 6 and k == 9 and all(deg[v] == 3 for v in branch):
        # complement of K3,3 on 6 vertices = two disjoint triangles
        non = {v: {w for w in branch if w != v and frozenset((v, w)) not in und} for v in branch}
        if all(len(non[v]) == 2 and all(non[w] == (non[v] | {v}) - {w} for w in non[v]) for v in branch):
            return "K33"
    return None


def selftest():
    K5 = {frozenset(e) for e in itertools.combinations(range(5), 2)}
    K33 = {frozenset((a, b)) for a in range(3) for b in range(3, 6)}
    assert is_kuratowski_subdivision(K5, K5) == "K5" and is_kuratowski_subdivision(K33, K33) == "K33"
    sub = (K5 - {frozenset((0, 1))}) | {frozenset((0, 9)), frozenset((9, 1))}
    assert is_kuratowski_subdivision(sub, sub) == "K5"
    assert is_kuratowski_subdivision(K5 - {frozenset((0, 1))}, K5) is None
    assert is_kuratowski_subdivision(K33 - {frozenset((0, 3))}, K33) is None
    prism = {frozenset(e) for e in [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)]}
    assert is_kuratowski_subdivision(prism, prism) is None          # cubic on 6 vertices, planar
    K4 = {frozenset(e) for e in itertools.combinations(range(4), 2)}
    assert is_kuratowski_subdivision(K4, K4) is None
    assert is_kuratowski_subdivision(K5, K5 - {frozenset((0, 1))}) is None  # not inside the host
    W = {frozenset((0, i)) for i in range(1, 6)} | {frozenset((i, i % 5 + 1)) for i in range(1, 6)}
    assert is_kuratowski_subdivision(W, W) is None
    two = K33 | {frozenset((10, 11)), frozenset((11, 12)), frozenset((12, 10))}
    assert is_kuratowski_subdivision(two, two) is None
    pet = {frozenset(e) for e in nx.petersen_graph().edges()}
    assert is_kuratowski_subdivision(pet, pet) is None
    a = canon(6, [frozenset(e) for e in [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]])
    b = canon(6, [frozenset(e) for e in [(0, 2), (2, 4), (4, 1), (1, 3), (3, 5), (5, 0)]])
    c = canon(6, [frozenset(e) for e in [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)]])
    assert a == b and a != c
    # canon against networkx on random graphs
    import random
    rnd = random.Random(5)
    for _ in range(300):
        n = 9
        e1 = [frozenset(e) for e in itertools.combinations(range(n), 2) if rnd.random() < 0.45]
        p = list(range(n)); rnd.shuffle(p)
        e2 = [frozenset((p[u], p[v])) for u, v in map(tuple, e1)]
        e3 = list(e1)
        if e3:
            e3.pop(rnd.randrange(len(e3)))
            x = frozenset(rnd.sample(range(n), 2))
            if x not in e3:
                e3.append(x)
        assert canon(n, e1) == canon(n, e2)
        G1 = nx.Graph(); G1.add_nodes_from(range(n)); G1.add_edges_from(map(tuple, e1))
        G3 = nx.Graph(); G3.add_nodes_from(range(n)); G3.add_edges_from(map(tuple, e3))
        assert (canon(n, e1) == canon(n, e3)) == nx.is_isomorphic(G1, G3)


def complement(edges, sizes):
    part = partmap(sizes)
    V = len(part)
    return frozenset(frozenset((u, v)) for u, v in itertools.combinations(range(V), 2) if part[u] != part[v]) - edges


def own_planar_proof(n, edges, emb):
    """own check of a planarity witness: the rotation system has V - E + F = 1 + (number of components)"""
    rot = {v: list(emb.neighbors_cw_order(v)) for v in emb.nodes()}
    es = {frozenset((u, v)) for u in rot for v in rot[u]}
    if es != set(edges):
        return False
    pos = {(u, v): i for u in rot for i, v in enumerate(rot[u])}
    darts = set(pos); F = 0
    while darts:
        d = darts.pop(); F += 1
        u, v = d
        while True:
            w = rot[v][(pos[(v, u)] + 1) % len(rot[v])]
            u, v = v, w
            if (u, v) == d:
                break
            darts.discard((u, v))
    G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(tuple(e) for e in edges)
    comps = [c for c in nx.connected_components(G)]
    iso = sum(1 for c in comps if len(c) == 1)
    Vn = n - iso
    # faces are traced per component, so each non-trivial component contributes Euler characteristic 2
    return Vn - len(edges) + F == 2 * (len(comps) - iso)


def nonplanar_certificate(n, comp):
    """returns ('planar', embedding) or ('K5'|'K33', None); raises if the certificate cannot be verified"""
    G = nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(tuple(e) for e in comp)
    ok, cert = nx.check_planarity(G, counterexample=True)
    if ok:
        return "planar", cert
    kind = is_kuratowski_subdivision([frozenset(e) for e in cert.edges()], comp)
    if kind is None:      # fall back: own greedy minimisation, then the same own check
        cur = set(comp)
        for e in sorted(comp, key=sorted):
            H = nx.Graph(); H.add_edges_from(tuple(x) for x in cur - {e})
            if not nx.check_planarity(H)[0]:
                cur.discard(e)
        kind = is_kuratowski_subdivision(cur, comp)
        assert kind is not None, "no verified Kuratowski subgraph"
    return kind, None


def count_colourings(n, edges):
    """number of proper 3-colourings divided by 6 (colour classes up to renaming)"""
    adj = [[] for _ in range(n)]
    for e in edges:
        u, v = tuple(e); adj[u].append(v); adj[v].append(u)
    order = [0]; inq = {0}
    while len(order) < n:                    # BFS-like order with most coloured neighbours first
        v = max((x for x in range(n) if x not in inq), key=lambda x: sum(1 for w in adj[x] if w in inq))
        order.append(v); inq.add(v)
    colr = [-1] * n
    def rec(i):
        if i == n:
            return 1
        v = order[i]; tot = 0
        for c in range(3):
            if all(colr[w] != c for w in adj[v]):
                colr[v] = c; tot += rec(i + 1); colr[v] = -1
        return tot
    tot = rec(0)
    assert tot % 6 == 0
    return tot // 6


def gen(sizes, mode):
    r = subprocess.run([GEN, *map(str, sizes), mode], capture_output=True, text=True, check=True)
    return parse(r.stdout), r.stderr.strip()


def classes_of(faces_list, sizes):
    V = sum(sizes)
    labelled = {verify_complex(f, sizes) for f in faces_list}
    cl = {}
    for S in labelled:
        cl.setdefault(canon(V, S), S)
    return labelled, cl


def main():
    selftest()
    cmd = sys.argv[1]
    if cmd == "validate":
        for V in range(6, int(sys.argv[2]) + 1):
            tot = 0; parts = []
            for p in range(1, V):
                for q in range(p, V):
                    r = V - p - q
                    if r < q:
                        continue
                    fl, _ = gen((p, q, r), "tri")
                    if fl:
                        _, cl = classes_of(fl, (p, q, r))
                        tot += len(cl); parts.append(f"{(p, q, r)}:{len(cl)}")
            print(f"V={V} Eulerian triangulations={tot}  {' '.join(parts)}  {time.time()-T0:.1f}s", flush=True)
    elif cmd == "brute":
        sizes = tuple(map(int, sys.argv[2:5])); V = sum(sizes)
        Kall = sorted(tuple(sorted(e)) for e in complement(frozenset(), sizes))
        got = {}
        for m in (3 * V - 7, 3 * V - 6):
            cls = set(); nlab = 0
            for S in itertools.combinations(Kall, m):
                G = nx.Graph(); G.add_nodes_from(range(V)); G.add_edges_from(S)
                if nx.check_planarity(G)[0]:
                    nlab += 1
                    cls.add(canon(V, [frozenset(e) for e in S]))
            got[m] = cls
            print(f"brute K{sizes} m={m}: labelled planar={nlab} classes={len(cls)} {time.time()-T0:.1f}s", flush=True)
        for m, mode in ((3 * V - 7, "quad"), (3 * V - 6, "tri")):
            fl, log = gen(sizes, mode)
            lab, cl = classes_of(fl, sizes)
            print(f"gen {mode}: leaves={len(fl)} labelled={len(lab)} classes={len(cl)} equal_to_brute={set(cl) == got[m]}", flush=True)
    elif cmd == "control":
        sizes = tuple(map(int, sys.argv[2:5])); V = sum(sizes)
        fl, log = gen(sizes, "tri")
        lab, cl = classes_of(fl, sizes)
        npl = 0
        for S in lab:
            comp = complement(S, sizes)
            kind, emb = nonplanar_certificate(V, comp)
            if kind == "planar":
                assert own_planar_proof(V, comp, emb)
                npl += 1
        print(f"control K{sizes}: Eulerian sheets labelled={len(lab)} classes={len(cl)}; labelled sheets with planar complement (own Euler check of the embedding)={npl}  {time.time()-T0:.1f}s")
    elif cmd == "k555":
        sizes = (5, 5, 5); V = 15
        res = {}
        for mode, m in (("tri", 39), ("quad", 38)):
            fl = parse(open(os.path.join(HERE, "data", f"complexes_{mode}.txt")).read())
            lab, cl = classes_of(fl, sizes)
            assert all(len(S) == m for S in lab)
            kinds = Counter()
            for S in lab:                       # every labelled sheet, no reliance on isomorphism
                comp = complement(S, sizes)
                assert len(comp) == 75 - m and not (comp & S)
                kind, _ = nonplanar_certificate(V, comp)
                kinds[kind] += 1
            ncol = Counter(count_colourings(V, S) for S in cl.values())
            res[m] = cl
            print(f"own {mode}: complexes={len(fl)} labelled sheets={len(lab)} iso classes={len(cl)} complement verdicts={dict(kinds)} "
                  f"3-colourings up to renaming per class={dict(ncol)}  {time.time()-T0:.1f}s", flush=True)
        part = partmap(sizes)
        def load(name, pick):
            with open(os.path.join(HERE, "out", name), "rb") as f:
                data = pickle.load(f)
            return [frozenset(frozenset(e) for e in pick(x)) for x in data]
        theirs = {"skeleton-39": load("skeleton_tri_555.pkl", lambda x: x[0]), "skeleton-38": load("skeleton_quad_555.pkl", lambda x: x[0]),
                  "links-all": load("links_555.pkl", lambda x: x)}
        for name, L in theirs.items():
            assert all(part[u] != part[v] for S in L for u, v in map(tuple, S)), name
            sz = Counter(len(S) for S in L)
            cs = [canon(V, S) for S in L]
            distinct = len(set(cs)) == len(cs)
            mine = set(res[38]) | set(res[39])
            sub = set(cs) <= mine
            eq = {m: {c for c, S in zip(cs, L) if len(S) == m} == set(res[m]) for m in sz}
            print(f"{name}: n={len(L)} sizes={dict(sz)} proper wrt parts=True pairwise non-isomorphic={distinct} all in own list={sub} equal to own list by size={eq}", flush=True)
        # 38-edge sheets not contained in a 39-edge sheet: quad whose diagonals are both non-K-edges or present
        print(f"done {time.time()-T0:.1f}s")


if __name__ == "__main__":
    main()
