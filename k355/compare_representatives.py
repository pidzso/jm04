"""compare_representatives.py: match the K3,5,5 representatives of search_dmp (data/search_dmp_355_L.txt) and search_lr
(data/search_lr_355_L.txt) by canonical form under Aut(K5,5) x complement; compare orbit sizes and |L|."""
import itertools, os, re, numpy as np
W = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data")
E = [(b, c) for b in range(5) for c in range(5)]
idx = {e: i for i, e in enumerate(E)}
perms = []
for sw in (False, True):
    for pi in itertools.permutations(range(5)):
        for sg in itertools.permutations(range(5)):
            p = np.empty(25, dtype=np.int64)
            for (b, c) in E:
                nb, nc = pi[b], sg[c]
                if sw: nb, nc = nc, nb
                p[idx[(nb, nc)]] = idx[(b, c)]  # image bit j comes from source bit p[j]
            perms.append(p)
w = (1 << np.arange(25, dtype=np.int64))

def canon(zs):
    B = ((np.array(zs, dtype=np.int64)[:, None] >> np.arange(25)) & 1)
    best = np.full(len(zs), 1 << 30, dtype=np.int64)
    for p in perms:
        for X in (B[:, p], 1 - B[:, p]):
            best = np.minimum(best, X @ w)
    return best

dmp = [tuple(map(int, l.split())) for l in open(os.path.join(W, "search_dmp_355_L.txt"))]
lr = []
for l in open(os.path.join(W, "search_lr_355_L.txt")):
    m = re.match(r"rep \d+ z=(\d+) .*orbit=(\d+) L=(\d+) pairs=(\d+) count=(\d+)", l)
    if m: lr.append(tuple(map(int, m.groups())))
cm = canon([r[0] for r in dmp]); ct = canon([r[0] for r in lr])
dm = {int(c): (r[1], r[2]) for c, r in zip(cm, dmp)}
dt = {int(c): (r[1], r[2], r[3], r[4]) for c, r in zip(ct, lr)}
print("search_dmp reps", len(dmp), "distinct canon", len(dm), "| search_lr reps", len(lr), "distinct canon", len(dt))
print("same canonical set:", set(dm) == set(dt))
bad = [c for c in dm if c in dt and (dm[c][0] != dt[c][0] or dm[c][1] != dt[c][1])]
print("orbit-size or |L| mismatches:", len(bad), bad[:5])
print("sum|L| search_dmp", sum(v[1] for v in dm.values()), "search_lr", sum(v[1] for v in dt.values()))
print("search_lr: reps with pairs>0", sum(1 for v in dt.values() if v[2] > 0), "sum count", sum(v[3] for v in dt.values()))
