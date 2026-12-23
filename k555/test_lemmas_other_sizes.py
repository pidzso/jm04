# test_lemmas_other_sizes.py : test the statements of Section 8 of the paper that do not depend on the part sizes
# on near-triangulations (one 4-face) inside other complete tripartite graphs K_{a,b,c}.
# Labels in the output: "L6.2g ..." = Lemma 6.2 in its general form (W_v with sides of any size), "L8.3 ..." = Lemma 8.3,
# "L8.4 ..." = Lemma 8.4 with the edge counts for V vertices, "L8.5 identity" = the identity of Lemma 8.5,
# "L8.6(a)" to "L8.6(c)" = Lemma 8.6, "L8.7" = Lemma 8.7, "L8.8 ..." = Lemma 8.8, "T* step" = the step of part (B) of the
# proof of Proposition 8.9 that deletes x1 and y; E1 and E2 are the additional consistency checks of test_lemmas_38.py.
import sys, os, time, itertools
from collections import Counter, defaultdict
import importlib.util
spec = importlib.util.spec_from_file_location("lemmas38_common", os.path.join(os.path.dirname(os.path.abspath(__file__)), "lemmas38_common.py"))
cm = importlib.util.module_from_spec(spec); spec.loader.exec_module(cm)
cm.lower_priority(); cm.selftest_ham()
sizes = tuple(int(x) for x in sys.argv[1:4]); FN = sys.argv[4]
CNT = Counter(); FAIL = Counter(); EX = {}


def ok(name, cond, info=None):
    CNT['chk:' + name] += 1
    if not cond:
        FAIL[name] += 1
        EX.setdefault(name, info)


V = sum(sizes)
for li, line in enumerate(open(FN)):
    if not line.strip():
        continue
    S = cm.Sheet(line, sizes)
    assert S.E == 3 * V - 7
    q = S.quad; P = S.part
    if P[q[0]] == P[q[2]] and P[q[1]] == P[q[3]]:
        kind = 'R2'; x1, y, x2, z = q
    elif P[q[0]] == P[q[2]]:
        x1, y, x2, z = q; kind = 'R1' if z in S.adj[y] else 'RED'
    else:
        x1, y, x2, z = q[1], q[0], q[3], q[2]; kind = 'R1' if z in S.adj[y] else 'RED'
    CNT['lab:' + kind] += 1
    X = P[x1]; Y = P[y]; Z = 3 - X - Y if kind != 'R2' else 3 - X - Y
    if kind == 'R1':
        Z = P[z]
    inner = S.inner
    # Lemma 8.3 (all kinds incl. RED for inner vertices)
    for v in inner:
        cyc = S.link_cycle(v); kv = S.k(v)
        ok('L8.3 inner', cyc is not None and kv is not None and kv >= 2 and len(cyc) == 2 * kv)
    if kind == 'R1':
        ok('L8.3 R1', all(S.k(xi) is not None and S.k(xi) >= 1 for xi in (x1, x2)) and S.c(y, X) == S.c(y, Z) + 1 >= 2 and S.c(z, X) == S.c(z, Y) + 1 >= 2)
        ok('L8.4 R1', (S.eP(X), S.eP(Y), S.eP(Z)) == (V - 3, V - 2, V - 2))
    if kind == 'R2':
        ok('L8.3 R2', all(S.c(xi, Y) == S.c(xi, Z) + 1 >= 2 for xi in (x1, x2)) and all(S.c(w, X) == S.c(w, Z) + 1 >= 2 for w in (y, z)))
        ok('L8.4 R2', (S.eP(Z), S.eP(X), S.eP(Y)) == (V - 1, V - 3, V - 3) and sum(S.k(v) for v in S.parts[Z]) == V - 3)
    # Lemma 6.2 general form: sides of W_v
    for v in range(V):
        a, b = S.others(P[v])
        W = S.uadj[v]
        A = [u for u in W if P[u] == a]; B = [u for u in W if P[u] == b]
        if len(A) != len(B) or len(A) <= 1:
            ok('L6.2g unequal/small bad', not S.good(v))
        elif len(A) == 2:
            ok('L6.2g K22', S.good(v) == (S.eS(W) == 0))
        elif len(A) == 3:
            deg = Counter()
            for u in W:
                for w in S.adj[u]:
                    if w in W:
                        deg[u] += 1
            ok('L6.2g K33', S.good(v) == (max(deg.values(), default=0) <= 1))
        # Lemma 8.5 identity
        sW = sum(S.delta(P[v], u) for u in W)
        ok('L8.5 identity', sW == S.eP(P[v]) - S.eS(S.adj[v]) + S.eS(W))
    # Lemmas 8.6 and 8.7 (pure planarity statements)
    for p in range(3):
        k2 = [v for v in inner if P[v] == p and S.k(v) == 2]
        for u, v in itertools.combinations(k2, 2):
            A, B = S.adj[u], S.adj[v]; I = A & B
            ok('L8.6(a)', A != B, (li, u, v))
            if len(I) == 3:
                pc = Counter(P[w] for w in I); lone = [w for w in I if pc[P[w]] == 1][0]
                ok('L8.6(b)', len(S.adj[lone]) == 4 and all(S.c(lone, r) == 2 for r in S.others(P[lone])), (li, u, v))
            if len(I) == 2:
                a, b = sorted(I)
                if P[a] != P[b]:
                    fa = S.efaces[frozenset((a, b))]
                    third = [w for w in k2 if w not in (u, v) and a in S.adj[w] and b in S.adj[w]]
                    ok('L8.6(c)', sorted(map(sorted, fa)) == sorted(map(sorted, [(u, a, b), (v, a, b)])) and not third, (li, u, v))
        for g in inner:
            if P[g] == p and S.k(g) == 3 and S.eS(S.adj[g]) == 6:
                Wg = set(u for u in range(V) if P[u] != p and u not in S.adj[g])
                if S.eS(Wg) == 0:
                    for f in k2:
                        Lf, Lg = S.adj[f], S.adj[g]; D = Lf - Lg
                        shape = False
                        if len(D) == 1:
                            r = next(iter(D)); pp = [w for w in Lf if P[w] == P[r] and w != r][0]
                            shape = len(S.adj[pp]) == 4
                        elif len(D) == 2:
                            shape = len({P[w] for w in D}) == 1
                        ok('L8.7', not Lf <= Lg and shape, (li, f, g))
    if kind == 'R2':
        adjT = {v: set(S.adj[v]) for v in range(V)}; adjT[V] = {x1, y, x2, z}
        for v in (x1, y, x2, z):
            adjT[v].add(V)
        partT = P + [Z]; E = sum(len(s) for s in adjT.values()) // 2
        bal = all(Counter(partT[u] for u in adjT[v])[r1] == Counter(partT[u] for u in adjT[v])[r2] for v in range(V + 1) for r1, r2 in [tuple(r for r in range(3) if r != partT[v])])
        ok('E1', E == 3 * (V + 1) - 6 and bal)
        # T* step of Proposition 8.9(B): s in {x1,x2}, t in {y,z}, c_Z(s) = c_Z(t) = 1
        for s in (x1, x2):
            for t in (y, z):
                if S.c(s, Z) == 1 and S.c(t, Z) == 1:
                    zs = [u for u in S.adj[s] if P[u] == Z]; zt = [u for u in S.adj[t] if P[u] == Z]
                    rest = [v for v in range(V) if v not in (s, t)]
                    E = sum(len(S.adj[v] - {s, t}) for v in rest) // 2
                    ok('T* step', len(S.adj[s]) == 3 and len(S.adj[t]) == 3 and zs == zt and E == 3 * (V - 2) - 6, (li, s, t))
                    CNT['T* instances'] += 1
    if kind == 'R1':
        fyz = S.efaces[frozenset((y, z))]
        a_s = [[w for w in f if w not in (y, z)][0] for f in fyz]
        ok('L8.8', all(len(f) == 3 for f in fyz) and a_s[0] != a_s[1] and all(P[a] == X for a in a_s))
        if x1 in a_s or x2 in a_s:
            xa = x1 if x1 in a_s else x2
            CNT['R1a'] += 1
            ok('L8.8(R1a)', len(S.adj[xa]) == 2 and not (x1 in a_s and x2 in a_s))
        else:
            CNT['R1b'] += 1
            ok('L8.8(R1b)', all(S.k(xi) is not None and S.k(xi) >= 2 for xi in (x1, x2)))
            seen = {x1}; st = [x1]
            while st:
                u = st.pop()
                for w in S.adj[u]:
                    if w not in seen and w not in (y, z):
                        seen.add(w); st.append(w)
            ok('E2', x2 not in seen)
print('sizes', sizes)
for k in sorted(CNT):
    print('%-40s %d' % (k, CNT[k]))
print('FAILURES', dict(FAIL))
for k, v in EX.items():
    print('example', k, v)
sys.exit(1 if FAIL else 0)
