"""witness_from_search.py: certificate tools for two-sheet decompositions of K_{l,m,n}.

  embed FILE OUT.json  take the WITNESS line of an output of search_lr, attach a rotation system to each
                       sheet (rotation found by networkx; it is only data for the checker)
  check FILE.json      verify by the definition only (no networkx): parts 0..l-1 | l..l+m-1 | l+m..;
                       each sheet's edges are distinct edges of K, the two sheets are disjoint and cover
                       E(K); each rotation at v is a cyclic order of exactly v's sheet neighbours; faces
                       traced by (u,v) -> (v, successor of u in the rotation at v); every connected
                       component with an edge has V - E + F = 2 (a cellular embedding in the sphere).
  negctl FILE.json     three corrupted copies (rotation swap, edge moved, edge dropped) must all fail.
"""
import sys, json, copy


def check(W):
    l, m, n = W["lmn"]
    V = l + m + n
    part = [0] * l + [1] * m + [2] * n
    K = {frozenset((u, v)) for u in range(V) for v in range(u + 1, V) if part[u] != part[v]}
    seen = set()
    msgs = []
    for si, S in enumerate(W["sheets"]):
        E = [tuple(e) for e in S["edges"]]
        Es = {frozenset(e) for e in E}
        if len(Es) != len(E) or not Es <= K or (Es & seen) or any(u == v for u, v in E):
            return False, f"sheet {si}: edge set error"
        seen |= Es
        adj = {v: set() for v in range(V)}
        for u, v in E:
            adj[u].add(v); adj[v].add(u)
        rot = {int(k): list(x) for k, x in S["rotation"].items()}
        for v in range(V):
            r = rot.get(v, [])
            if len(r) != len(set(r)) or set(r) != adj[v]:
                return False, f"sheet {si}: rotation at {v} is not a cyclic order of its neighbours"
        pos = {v: {w: i for i, w in enumerate(rot.get(v, []))} for v in range(V)}
        face = {}
        nf = 0
        for d0 in [(u, v) for u, v in E] + [(v, u) for u, v in E]:
            if d0 in face:
                continue
            nf += 1
            d = d0
            while d not in face:
                face[d] = nf
                a, b = d
                d = (b, rot[b][(pos[b][a] + 1) % len(rot[b])])
        par = list(range(V))
        def f(x):
            while par[x] != x:
                par[x] = par[par[x]]; x = par[x]
            return x
        for u, v in E:
            par[f(u)] = f(v)
        comp = {}
        for v in range(V):
            if adj[v]:
                comp.setdefault(f(v), [0, 0, set()])[0] += 1
        for u, v in E:
            c = comp[f(u)]
            c[1] += 1; c[2].add(face[(u, v)]); c[2].add(face[(v, u)])
        for r, (cv, ce, cf) in comp.items():
            if cv - ce + len(cf) != 2:
                return False, f"sheet {si}: component of {r} has V-E+F = {cv - ce + len(cf)}"
        msgs.append(f"sheet{si}: E={len(E)} F={nf} comps={len(comp)}")
    if seen != K:
        return False, f"union has {len(seen)} of {len(K)} edges"
    return True, f"K{l},{m},{n} |E|={len(K)} " + "; ".join(msgs)


def embed(fn, out):
    import networkx as nx
    line = [x for x in open(fn) if x.startswith("WITNESS ")][0]
    W = json.loads(line[len("WITNESS "):])
    for S in W["sheets"]:
        G = nx.Graph(); G.add_edges_from(map(tuple, S["edges"]))
        ok, emb = nx.check_planarity(G)
        assert ok
        S["rotation"] = {str(v): list(emb.neighbors_cw_order(v)) for v in emb.nodes()}
    json.dump(W, open(out, "w"))
    print("wrote", out)


def negctl(fn):
    W = json.load(open(fn))
    bad = []
    A = copy.deepcopy(W)  # swap two neighbours in a rotation of degree >= 4
    S = A["sheets"][0]
    v = next(k for k, r in S["rotation"].items() if len(r) >= 4)
    r = S["rotation"][v]; r[0], r[2] = r[2], r[0]
    bad.append(("rotation swap", A))
    B = copy.deepcopy(W)  # move one edge from sheet 1 to sheet 0 (rotation of sheet 0 not updated)
    e = B["sheets"][1]["edges"].pop(0); B["sheets"][0]["edges"].append(e)
    bad.append(("edge moved", B))
    C = copy.deepcopy(W)  # drop one edge (and its rotation entries)
    u, w = C["sheets"][1]["edges"].pop(0)
    C["sheets"][1]["rotation"][str(u)].remove(w); C["sheets"][1]["rotation"][str(w)].remove(u)
    bad.append(("edge dropped", C))
    allfail = True
    for name, X in bad:
        ok, msg = check(X)
        print(f"  negctl {name}: {'VALID (CHECKER FAILED)' if ok else 'INVALID'} :: {msg}")
        allfail = allfail and not ok
    return allfail


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "embed":
        embed(sys.argv[2], sys.argv[3])
    elif cmd == "check":
        allok = True
        for fn in sys.argv[2:]:
            ok, msg = check(json.load(open(fn)))
            print(f"{fn}: {'VALID' if ok else 'INVALID'} :: {msg}")
            allok = allok and ok
        sys.exit(0 if allok else 1)
    elif cmd == "negctl":
        sys.exit(0 if all(negctl(fn) for fn in sys.argv[2:]) else 1)
