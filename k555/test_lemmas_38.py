# test_lemmas_38.py : test every statement of Section 8 of the paper (the case of 38 edges) on the labelled 38-edge sheets of K5,5,5.
# Labels in the output: "L6.2 ..." = Lemma 6.2, "L8.3 ..." = Lemma 8.3, "L8.4 ..." = Lemma 8.4, "L8.5 ..." = Lemma 8.5,
# "L8.6 ..." = Lemma 8.6, "L8.7 ..." = Lemma 8.7, "L8.8 ..." = Lemma 8.8 (with its cases (R1a) and (R1b)),
# "P8.9A", "P8.9B" = parts (A) and (B) of the proof of Proposition 8.9, "P8.10 ..." = Proposition 8.10 (Y1 to Y4 are the
# steps of its proof), "P8.11 ..." = Proposition 8.11; "P8.9-8.11: <=5 good" = the bound of Propositions 8.9 to 8.11 used in
# Proposition 8.12. E1 and E2 are additional consistency checks: E1, adding a vertex inside Q to a sheet of kind (R2)
# gives a balanced Eulerian triangulation; E2, in kind (R1b) the vertices x1 and x2 lie in different components of S - {y, z}.
import sys, os, time, itertools
from collections import Counter, defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import importlib.util
spec = importlib.util.spec_from_file_location("lemmas38_common", os.path.join(os.path.dirname(os.path.abspath(__file__)), "lemmas38_common.py"))
cm = importlib.util.module_from_spec(spec); spec.loader.exec_module(cm)

cm.lower_priority()
cm.selftest_ham()
SIZES = (5, 5, 5)
FN = sys.argv[1]
CNT = Counter()          # named counters (instances, cases)
FAIL = Counter()         # named failures
EX = {}                  # first failing example


def ok(name, cond, info=None):
    CNT['chk:' + name] += 1
    if not cond:
        FAIL[name] += 1
        if name not in EX:
            EX[name] = info


def tsum(vals):
    return tuple(sorted(vals))


clsr = cm.Classifier()
kind_classes = defaultdict(set)
class_maxgood = {}
t0 = time.time()
lines = open(FN).read().split('\n')
lines = [l for l in lines if l.strip()]
CNT['labelled'] = len(lines)
for li, line in enumerate(lines):
    S = cm.Sheet(line, SIZES)
    assert S.E == 38, S.E
    q = S.quad
    P = S.part
    # --- kinds (Lemma 8.2 and the kinds (R1), (R2) of Section 8) ---
    if P[q[0]] == P[q[2]] and P[q[1]] == P[q[3]]:
        kind = 'R2'; x1, y, x2, z = q[0], q[1], q[2], q[3]
    elif P[q[0]] == P[q[2]]:
        x1, y, x2, z = q[0], q[1], q[2], q[3]
        kind = 'R1' if z in S.adj[y] else 'RED'
    elif P[q[1]] == P[q[3]]:
        x1, y, x2, z = q[1], q[0], q[3], q[2]
        kind = 'R1' if z in S.adj[y] else 'RED'
    else:
        raise AssertionError('quad with no monochromatic opposite pair')
    cid = S and clsr.cls(S.adj)
    CNT['lab:' + kind] += 1
    kind_classes[kind].add(cid)
    if kind == 'RED':
        continue
    X = P[x1]; Y = P[y]; Z = 3 - X - Y if kind == 'R1' or True else None
    if kind == 'R1':
        assert P[z] == Z
    goodv = [v for v in range(15) if S.good(v)]
    inner = S.inner
    # --- Lemma 8.3 ---
    for v in inner:
        cyc = S.link_cycle(v)
        kv = S.k(v)
        ok('L8.3 inner balanced k>=2 link alternating 2k-cycle', cyc is not None and kv is not None and kv >= 2 and len(cyc) == 2 * kv
           and all(P[cyc[i]] != P[cyc[(i + 1) % len(cyc)]] for i in range(len(cyc))), (li, v))
    if kind == 'R1':
        for xi in (x1, x2):
            ok('L8.3 R1 x_i balanced k>=1', S.k(xi) is not None and S.k(xi) >= 1)
        ok('L8.3 R1 y', S.c(y, X) == S.c(y, Z) + 1 and S.c(y, Z) >= 1)
        ok('L8.3 R1 z', S.c(z, X) == S.c(z, Y) + 1 and S.c(z, Y) >= 1)
    else:
        for xi in (x1, x2):
            ok('L8.3 R2 x_i', S.c(xi, Y) == S.c(xi, Z) + 1 and S.c(xi, Z) >= 1)
        for w in (y, z):
            ok('L8.3 R2 y,z', S.c(w, X) == S.c(w, Z) + 1 and S.c(w, Z) >= 1)
    # --- Lemma 8.4 ---
    if kind == 'R1':
        ok('L8.4 R1', (S.eP(X), S.eP(Y), S.eP(Z)) == (12, 13, 13))
    else:
        ok('L8.4 R2', (S.eP(Z), S.eP(X), S.eP(Y)) == (14, 12, 12) and sum(S.k(v) for v in S.parts[Z]) == 12)
    # --- Lemma 6.2 (test) ---
    for v in range(15):
        kv = S.k(v)
        W = S.uadj[v]
        if kv is None:
            ok('L6.2 unbalanced bad', not S.good(v)); CNT['L6.2 case unbalanced'] += 1
        elif kv >= 4:
            ok('L6.2 k>=4 bad', not S.good(v)); CNT['L6.2 case k>=4 (k=%d)' % kv] += 1
        elif kv == 3:
            ok('L6.2 k=3 good iff e(W)=0', S.good(v) == (S.eS(W) == 0)); CNT['L6.2 case k=3'] += 1
        elif kv == 2:
            deg = Counter()
            for a in W:
                for b in S.adj[a]:
                    if b in W:
                        deg[a] += 1
            ok('L6.2 k=2 good iff matching', S.good(v) == (max(deg.values(), default=0) <= 1)); CNT['L6.2 case k=2'] += 1
        else:
            CNT['L6.2 case k=%d (not covered, allowed)' % kv] += 1
    # --- Lemma 8.5 ---
    for v in range(15):
        Pv = P[v]; L = S.adj[v]; W = S.uadj[v]
        sW = sum(S.delta(Pv, u) for u in W)
        ok('L8.5 identity', sW == S.eP(Pv) - S.eS(L) + S.eS(W))
        if S.good(v) and S.k(v) == 2:
            ok('L8.5(i)', S.eS(L) == 4 and sW <= S.eP(Pv) - 1); CNT['L8.5(i) instances'] += 1
        if S.good(v) and S.k(v) == 3:
            ok('L8.5(ii) e(L)>=6', S.eS(L) >= 6); CNT['L8.5(ii) instances'] += 1
    # --- Lemma 8.6 (goodness not assumed) ---
    for p in range(3):
        k2 = [v for v in inner if P[v] == p and S.k(v) == 2]
        for u, v in itertools.combinations(k2, 2):
            A, B = S.adj[u], S.adj[v]
            I = A & B
            ok('L8.6(a)', A != B)
            if len(I) == 3:
                CNT['L8.6(b) instances'] += 1
                pc = Counter(P[w] for w in I)
                lone = [w for w in I if pc[P[w]] == 1][0]
                ok('L8.6(b)', len(S.adj[lone]) == 4 and all(S.c(lone, r) == 2 for r in S.others(P[lone])))
            if len(I) == 2:
                a, b = sorted(I)
                if P[a] != P[b]:
                    CNT['L8.6(c) instances'] += 1
                    fa = S.efaces[frozenset((a, b))]
                    third = [w for w in k2 if w not in (u, v) and a in S.adj[w] and b in S.adj[w]]
                    ok('L8.6(c)', b in S.adj[a] and sorted(map(sorted, fa)) == sorted(map(sorted, [(u, a, b), (v, a, b)])) and not third)
                else:
                    CNT['L8.6 share 2 same part (no claim)'] += 1
            CNT['L8.6 |A^B|=%d' % len(I)] += 1
    # --- Lemma 8.7 (g: k=3, e(L_g)=6, S[W_g] edgeless; f: inner k=2 same part; goodness of f not assumed) ---
    for g in inner:
        if S.k(g) == 3 and S.eS(S.adj[g]) == 6 and S.eS(S.uadj[g]) == 0:
            for f in inner:
                if P[f] == P[g] and S.k(f) == 2:
                    CNT['L8.7 instances%s' % (' (f good)' if S.good(f) else '')] += 1
                    Lf, Lg = S.adj[f], S.adj[g]
                    D = Lf - Lg
                    good_shape = False
                    if len(D) == 1:
                        r = next(iter(D)); pp = [w for w in Lf if P[w] == P[r] and w != r][0]
                        good_shape = len(S.adj[pp]) == 4
                        CNT['L8.7 single r'] += 1
                    elif len(D) == 2:
                        a, b = list(D)
                        good_shape = P[a] == P[b]
                        CNT['L8.7 opposite pair'] += 1
                    ok('L8.7', not Lf <= Lg and good_shape, (li, f, g))
    ngood = len(goodv)
    CNT['good total %s=%d' % (kind, ngood)] += 1
    ok('P8.9-8.11: <=5 good', ngood <= 5)
    # ================= R2 =================
    if kind == 'R2':
        # check E1: add a vertex w inside Q
        adjT = {v: set(S.adj[v]) for v in range(15)}
        adjT[15] = {x1, y, x2, z}
        for v in (x1, y, x2, z):
            adjT[v].add(15)
        partT = P + [Z]
        E = sum(len(s) for s in adjT.values()) // 2
        bal = True; kk = {}
        for v in range(16):
            cs = Counter(partT[u] for u in adjT[v])
            o = [r for r in range(3) if r != partT[v]]
            bal &= cs[o[0]] == cs[o[1]] and cs[o[0]] >= 2
            kk[v] = cs[o[0]]
        sums = [sum(kk[v] for v in range(16) if partT[v] == r) for r in range(3)]
        ok('E1', E == 42 and bal and sums == [14, 14, 14] and kk[15] == 2
           and all(kk[v] == S.k(v) for v in inner) and kk[x1] == S.c(x1, Y) and kk[y] == S.c(y, X))
        # ---- Proposition 8.9 (A) ----
        dZ = {u: S.delta(Z, u) for u in S.parts[X] + S.parts[Y]}
        ok('P8.9A delta_Z in 2..5', all(2 <= d <= 5 for d in dZ.values()))
        tX = tsum(dZ[u] for u in S.parts[X]); tY = tsum(dZ[u] for u in S.parts[Y])
        ok('P8.9A types', tX in [(2, 2, 2, 3, 5), (2, 2, 2, 4, 4), (2, 2, 3, 3, 4), (2, 3, 3, 3, 3)] and tY in [(2, 2, 2, 3, 5), (2, 2, 2, 4, 4), (2, 2, 3, 3, 4), (2, 3, 3, 3, 3)])
        tZ = tsum(S.k(v) for v in S.parts[Z])
        ok('P8.9A Z types', tZ in [(2, 2, 2, 2, 4), (2, 2, 2, 3, 3)])
        ts = {tX, tY}
        if (2, 3, 3, 3, 3) in ts:
            case = 'A4 (2,3,3,3,3)'
        elif (2, 2, 2, 4, 4) in ts:
            case = 'A1 (2,2,2,4,4)'
        elif (2, 2, 3, 3, 4) in ts:
            case = 'A2 (2,2,3,3,4)'
        else:
            case = 'A3 both (2,2,2,3,5)'
            ok('P8.9A case3 types', tX == tY == (2, 2, 2, 3, 5))
        # candidates: Z vertices with k=2 and s_X + s_Y >= 15 (goodness not assumed)
        cand = []
        gz2 = [v for v in S.parts[Z] if S.k(v) == 2 and S.good(v)]
        gz3 = [v for v in S.parts[Z] if S.k(v) == 3 and S.good(v)]
        for v in S.parts[Z]:
            if S.k(v) == 2:
                L = S.adj[v]
                sX = sum(dZ[u] for u in L if P[u] == X); sY = sum(dZ[u] for u in L if P[u] == Y)
                if S.good(v):
                    W = S.uadj[v]
                    ok('P8.9A good k2 sums', sum(dZ[u] for u in W) == 10 + S.eS(W) <= 13 and sX in (7, 8) and sY in (7, 8) and sX + sY >= 15)
                if sX + sY >= 15:
                    cand.append(v)
        CNT['P8.9A case %s sheets' % case] += 1
        CNT['P8.9A case %s: good Z k=2 = %d' % (case, len(gz2))] += 1
        CNT['P8.9A case %s: cand Z k=2 = %d' % (case, len(cand))] += 1
        ok('P8.9A <=2 candidate k=2 links (goodness not used)', len(cand) <= 2, (li, cand))
        # pairs of candidates: structure claimed in the bullets
        for a, b in itertools.combinations(cand, 2):
            I = S.adj[a] & S.adj[b]
            CNT['P8.9A cand pair share %d (%s)' % (len(I), case)] += 1
        for g in gz3:
            W = S.uadj[g]
            ok('P8.9A good k3: W deltas 2, e(L)=6', all(dZ[u] == 2 for u in W) and S.eS(S.adj[g]) == 6)
        ok('P8.9A k2 and k3 good not coexist', not (gz2 and gz3))
        # k=2 candidate with good k=3 (stronger: f not assumed good)
        if gz3 and cand:
            FAIL['P8.9A cand k2 with good k3'] += 1
        if gz3:
            CNT['P8.9A good k=3 Z = %d' % len(gz3)] += 1
        gZ = [v for v in S.parts[Z] if S.good(v)]
        ok('P8.9A <=2 good Z', len(gZ) <= 2)
        # quad vertices bad
        ok('P8.9 quad bad', not any(S.good(v) for v in (x1, x2, y, z)))
        # ---- Proposition 8.9 (B), both orientations ----
        for (a1, b1, a2, b2) in ((x1, y, x2, z), (y, x1, z, x2)):
            XX, YY = P[a1], P[b1]
            innerX = [v for v in S.parts[XX] if v not in (a1, a2)]
            innerY = [v for v in S.parts[YY] if v not in (b1, b2)]
            gX = [v for v in innerX if S.good(v)]
            gY = [v for v in innerY if S.good(v)]
            ok('P8.9B e_X=12', S.eP(XX) == 12)
            if gX:
                CNT['P8.9B good inner X (orientation-sheets)'] += 1
                ok('P8.9B claim c_Z(y)=1 or c_Z(z)=1', S.c(b1, Z) == 1 or S.c(b2, Z) == 1)
            if gY:
                ok('P8.9B claim c_Z(x1)=1 or c_Z(x2)=1', S.c(a1, Z) == 1 or S.c(a2, Z) == 1)
            ok('P8.9B not both', not (gX and gY), li)
            # T* configurations
            for s in (a1, a2):
                for t in (b1, b2):
                    if S.c(s, Z) == 1 and S.c(t, Z) == 1:
                        CNT['P8.9B T* config'] += 1
                        zs = [u for u in S.adj[s] if P[u] == Z]; zt = [u for u in S.adj[t] if P[u] == Z]
                        zeta = zs[0]
                        rest = [v for v in range(15) if v not in (s, t)]
                        adjR = {v: S.adj[v] - {s, t} for v in rest}
                        E = sum(len(x) for x in adjR.values()) // 2
                        ok('P8.9B T* degrees 3, same zeta', len(S.adj[s]) == 3 and len(S.adj[t]) == 3 and zs == zt)
                        hh = {}
                        bal = True
                        for v in rest:
                            cs = Counter(P[u] for u in adjR[v]); o = [r for r in range(3) if r != P[v]]
                            bal &= cs[o[0]] == cs[o[1]] and cs[o[0]] >= 2
                            hh[v] = cs[o[0]]
                        sums = [sum(hh[v] for v in rest if P[v] == r) for r in range(3)]
                        other_s = a2 if s == a1 else a1; other_t = b2 if t == b1 else b1
                        ok('P8.9B T* triangulation balanced sums 11', E == 33 and bal and sums == [11, 11, 11]
                           and other_s in S.adj[zeta] and zeta in S.adj[other_t] and other_t in S.adj[other_s])
                        # counting identity in T* for every inner X vertex (part of s), any k
                        for v in innerX if P[s] == XX else innerY:
                            YYs = P[t]
                            L = S.adj[v]; Ws = [u for u in S.uadj[v] if u != t]
                            cross = sum(1 for u in rest for w in adjR[u] if P[u] == YYs and P[w] == Z)
                            ok('P8.9B T* count identity', cross == 11 and 11 == S.eS(L) + sum(hh[u] for u in Ws) - S.eS(Ws) and t in S.uadj[v])
                            if S.good(v):
                                FAIL['P8.9B good v in T* config'] += 1
    # ================= R1 =================
    if kind == 'R1':
        fyz = S.efaces[frozenset((y, z))]
        ok('L8.8 yz not on Q, two triangles', all(len(f) == 3 for f in fyz))
        a_s = [[w for w in f if w not in (y, z)][0] for f in fyz]
        ok('L8.8 a1!=a2 in X', a_s[0] != a_s[1] and all(P[a] == X for a in a_s))
        if x1 in a_s or x2 in a_s:
            sub = 'R1a'
            if x2 in a_s and x1 not in a_s:
                x1, x2 = x2, x1
            ok('L8.8(R1a) not both', not (x1 in a_s and x2 in a_s))
            ok('L8.8(R1a) deg x1 = 2', len(S.adj[x1]) == 2)
            rest = [v for v in range(15) if v != x1]
            adjR = {v: S.adj[v] - {x1} for v in rest}
            E = sum(len(s) for s in adjR.values()) // 2
            hh = {}; bal = True
            for v in rest:
                cs = Counter(P[u] for u in adjR[v]); o = [r for r in range(3) if r != P[v]]
                bal &= cs[o[0]] == cs[o[1]] and cs[o[0]] >= 2
                hh[v] = cs[o[0]]
            sums = [sum(hh[v] for v in rest if P[v] == r) for r in range(3)]
            ok('L8.8(R1a) T2', E == 36 and bal and sums == [12, 12, 12] and all(hh[v] == S.k(v) for v in rest if v not in (y, z)))
            # Proposition 8.10
            ok('P8.10 y,z bad', not S.good(y) and not S.good(z))
            gXr = [v for v in S.parts[X] if v != x1 and S.good(v)]
            ok('P8.10 X: only x1', not gXr)
            if S.good(x1):
                CNT['P8.10 x1 good'] += 1
            Xp = [v for v in S.parts[X] if v != x1]
            for (YY, yy, ZZ, zz) in ((Y, y, Z, z), (Z, z, Y, y)):
                tXp = tsum(hh[v] for v in Xp); tZZ = tsum(hh[v] for v in S.parts[ZZ])
                good2 = []; good3 = []; cand2 = []
                for v in S.parts[YY]:
                    if v == yy:
                        continue
                    kv = S.k(v)
                    Wst = [u for u in S.uadj[v] if u != x1]
                    ok('P8.10 x1 in W_v', x1 in S.uadj[v])
                    if kv == 2:
                        L = S.adj[v]
                        sXp = sum(hh[u] for u in L if P[u] == X); sZ = sum(hh[u] for u in L if P[u] == ZZ)
                        if all(hh[u] == 2 for u in Wst) and sXp == 8 and sZ == 6:
                            cand2.append(v)
                        if S.good(v):
                            good2.append(v)
                            eW = S.eS(Wst)
                            ok('P8.10 Y1', eW == 2 and all(hh[u] == 2 for u in Wst) and sXp == 8 and sZ == 6
                               and tXp in [(2, 2, 4, 4), (2, 2, 3, 5)] and tZZ in [(2, 2, 2, 3, 3), (2, 2, 2, 2, 4)], (li, v))
                            CNT['P8.10 Y1 instances (types %s,%s)' % (tXp, tZZ)] += 1
                    if kv == 3 and S.good(v):
                        good3.append(v)
                        ok('P8.10 Y3', S.eS(S.adj[v]) == 6 and all(hh[u] == 2 for u in Wst))
                        CNT['P8.10 Y3 instances'] += 1
                ok('P8.10 Y2 <=1 good k2', len(good2) <= 1)
                ok('P8.10 Y2 <=1 candidate k2 (goodness not used)', len(cand2) <= 1, (li, cand2))
                ok('P8.10 Y4 not coexist', not (good2 and good3))
                if good3 and cand2:
                    FAIL['P8.10 Y4 candidate k2 with good k3'] += 1
                ok('P8.10 <=2 good', len(good2) + len(good3) <= 2)
                CNT['P8.10 part good=%d' % (len(good2) + len(good3))] += 1
        else:
            sub = 'R1b'
            ok('L8.8(R1b) a inner, x balanced k>=2', all(a not in S.qset for a in a_s) and all(S.k(xi) is not None and S.k(xi) >= 2 for xi in (x1, x2)))
            # (c) S - {y,z} disconnected, x1 and x2 in different components
            seen = {x1}; st = [x1]
            while st:
                u = st.pop()
                for w in S.adj[u]:
                    if w not in seen and w not in (y, z):
                        seen.add(w); st.append(w)
            ok('E2', x2 not in seen)
            ok('P8.11 y,z bad', not S.good(y) and not S.good(z))
            ok('P8.11 x1,x2,a1,a2 bad', not any(S.good(v) for v in (x1, x2) + tuple(a_s)))
            for (YY, yy) in ((Y, y), (Z, z)):
                ok('P8.11 delta>=2', all(S.delta(YY, u) >= 2 for u in range(15) if P[u] != YY))
                good = [v for v in S.parts[YY] if S.good(v)]
                cand = []
                for v in S.parts[YY]:
                    if v != yy and S.k(v) == 2:
                        W = S.uadj[v]; L = S.adj[v]
                        if all(S.delta(YY, u) == 2 for u in W):
                            cand.append(v)
                for v in good:
                    W = S.uadj[v]
                    ok('P8.11 good Y: k=2, e(W)=3, deltas 2', S.k(v) == 2 and S.eS(W) == 3 and all(S.delta(YY, u) == 2 for u in W))
                ok('P8.11 <=2 good', len(good) <= 2)
                ok('P8.11 <=2 candidates', len(cand) <= 2)
                CNT['P8.11 part good=%d cand=%d' % (len(good), len(cand))] += 1
        kind = sub
        CNT['lab:' + sub] += 1
        kind_classes[sub].add(cid)
    class_maxgood[(kind, cid)] = max(class_maxgood.get((kind, cid), 0), ngood)
    CNT['good total by sub %s=%d' % (kind, ngood)] += 1

print('time %.1f s' % (time.time() - t0))
for k in sorted(kind_classes):
    print('classes', k, len(kind_classes[k]))
print('total classes', clsr.n)
mg = Counter()
for (k, c), g in class_maxgood.items():
    mg[(k, g)] += 1
print('classes by (kind, #good):', sorted(mg.items()))
for k in sorted(CNT):
    print('%-70s %d' % (k, CNT[k]))
print('FAILURES:', dict(FAIL))
for k, v in EX.items():
    print('example', k, v)
sys.exit(1 if FAIL else 0)
