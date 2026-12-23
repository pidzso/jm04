"""check_decomposition.py: independent checker of a decomposition of K_{l,m,n} into planar sheets (any number of sheets). No networkx.

Witness JSON: {"lmn":[l,m,n], "sheets":[S1,S2]}; parts are 0..l-1, l..l+m-1, l+m..l+m+n-1.
Each sheet has "edges" and either
  "rotation": {v: [neighbours in cyclic order]}  -> faces traced from the rotation system,
              each connected component with an edge must satisfy V_i - E_i + F_i = 2;
or
  "faces": [[v1,...,vk], ...]  -> each face is a closed walk on sheet edges with distinct vertices,
              every sheet edge lies on exactly two face sides, every vertex link (pairs of face
              neighbours) is one cycle, the sheet is connected and V - E + F = 2 (a closed surface
              of Euler characteristic 2, i.e. a sphere, with the sheet as 1-skeleton).
Also checks: sheets edge-disjoint, union = E(K_{l,m,n}).
Usage: python check_decomposition.py witness.json [...]   (exit status 0 iff every file is VALID)
"""
import sys, json


def comps(vs, edges):
    par = {v: v for v in vs}

    def f(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    for u, v in edges:
        par[f(u)] = f(v)
    return f


def check_rotation(V, edges, rot):
    adj = {v: set() for v in range(V)}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    for v in range(V):
        r = rot.get(str(v), rot.get(v, []))
        if sorted(r) != sorted(adj[v]) or len(set(r)) != len(r):
            return False, f"rotation at {v} is not a permutation of its neighbours"
    R = {v: list(rot.get(str(v), rot.get(v, []))) for v in range(V)}
    pos = {v: {w: i for i, w in enumerate(R[v])} for v in range(V)}
    seen = set()
    face_of = {}
    nf = 0
    for u, v in [(a, b) for a, b in edges] + [(b, a) for a, b in edges]:
        if (u, v) in seen:
            continue
        nf += 1
        d = (u, v)
        while d not in seen:
            seen.add(d)
            face_of[d] = nf
            a, b = d
            i = pos[b][a]
            c = R[b][(i + 1) % len(R[b])]
            d = (b, c)
    find = comps(range(V), edges)
    stats = {}
    for v in range(V):
        if adj[v]:
            s = stats.setdefault(find(v), [0, 0, set()])
            s[0] += 1
    for u, v in edges:
        s = stats[find(u)]
        s[1] += 1
        s[2].add(face_of[(u, v)])
        s[2].add(face_of[(v, u)])
    for r, (vi, ei, fs) in stats.items():
        if vi - ei + len(fs) != 2:
            return False, f"component of {r}: V-E+F = {vi - ei + len(fs)}"
    return True, f"rotation ok, faces={nf}, components={len(stats)}"


def check_faces(V, edges, faces):
    es = set(frozenset(e) for e in edges)
    side = {}
    link = {v: [] for v in range(V)}
    for f in faces:
        k = len(f)
        if k < 3 or len(set(f)) != k:
            return False, f"bad face {f}"
        for i in range(k):
            a, b = f[i], f[(i + 1) % k]
            e = frozenset((a, b))
            if e not in es:
                return False, f"face side {a}-{b} not a sheet edge"
            side[e] = side.get(e, 0) + 1
            link[b].append((a, f[(i + 2) % k]))
    if set(side) != es or any(c != 2 for c in side.values()):
        return False, "some edge not on exactly two face sides"
    for v in range(V):
        L = link[v]
        if not L:
            return False, f"vertex {v} isolated"
        # link multigraph: every node degree 2, connected, |edges| = |nodes|  <=> one cycle
        deg = {}
        for a, b in L:
            if a == b:
                return False, f"loop in link of {v}"
            deg[a] = deg.get(a, 0) + 1
            deg[b] = deg.get(b, 0) + 1
        if any(d != 2 for d in deg.values()) or len(L) != len(deg):
            return False, f"link of {v} not 2-regular"
        fl = comps(list(deg), L)
        if len({fl(x) for x in deg}) != 1:
            return False, f"link of {v} is not a single cycle"
    find = comps(range(V), edges)
    if len({find(v) for v in range(V)}) != 1:
        return False, "sheet disconnected"
    chi = V - len(es) + len(faces)
    if chi != 2:
        return False, f"V-E+F = {chi}"
    return True, f"faces ok, F={len(faces)}"


def main():
    allok = True
    for fn in sys.argv[1:]:
        W = json.load(open(fn))
        l, m, n = W["lmn"]
        V = l + m + n
        part = [0] * l + [1] * m + [2] * n
        K = set(frozenset((u, v)) for u in range(V) for v in range(u + 1, V) if part[u] != part[v])
        seen = set()
        msgs = []
        ok = True
        for S in W["sheets"]:
            ed = [tuple(e) for e in S["edges"]]
            fs = set(frozenset(e) for e in ed)
            if len(fs) != len(ed) or not fs <= K or fs & seen:
                ok = False
                msgs.append("edge set error")
            seen |= fs
            if "rotation" in S:
                r, msg = check_rotation(V, ed, S["rotation"])
            else:
                r, msg = check_faces(V, ed, S["faces"])
            ok = ok and r
            msgs.append(f"|E|={len(ed)} {msg}")
        if seen != K:
            ok = False
            msgs.append("union is not K")
        allok = allok and ok
        print(f"{fn}: K{l},{m},{n} |E(K)|={len(K)} {'VALID' if ok else 'INVALID'} :: " + " | ".join(msgs))
    sys.exit(0 if allok else 1)


if __name__ == "__main__":
    main()
