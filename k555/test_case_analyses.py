# test_case_analyses.py : test of the branches of Propositions 8.9(A), 8.10(Y) and 8.11 (the part Y) that have no
# instance among the sheets of K5,5,5. The settings R2/Z, R1a/Y and R1b/Y are those of Propositions 8.9, 8.10 and 8.11.
#
# Idea: work on the bipartite graph B of S-edges between the two parts
# other than P.  Every statement the three hand-only analyses use is a statement about B plus the
# face lemmas 8.6 and 8.7:
#   - Lemma 6.2 (test): a k=2 vertex of P with link vertex set (A2, C2) is good iff the link is the
#     4-cycle on it and the B-edges inside the complement form a matching; a k=3 vertex with link
#     set (A3, C3) is good iff B[A3+C3] has a Hamiltonian 6-cycle (its link) and B has no edge
#     inside the complement.
#   - Lemma 8.6(a): two k=2 links are different sets; (b): if they share exactly 3 vertices, the
#     lone shared vertex has exactly 2 neighbours on the other side of B; (c): if two links share
#     exactly one vertex on each side, no third link contains both.
#   - Lemma 8.7: good f (k=2), good g (k=3) with e(L_g)=6: L_f not inside L_g; if exactly one
#     vertex r of L_f is outside L_g, the vertex of L_f on the side of r has B-degree 2.
#   - at most two vertices of the part have k=3 (half-degree types), and the part has `cap`
#     candidates for good vertices.
# The script enumerates EVERY bipartite graph B in the domain the proof establishes (edge count,
# minimum degrees) - planar or not, a superset of the real ones - derives the candidate links
# from Lemma 6.2 directly (no use of the delta-sum inequalities, the type lists or the bullets of
# the proof), and computes the largest family of good vertices that Lemmas 8.6, 8.7 allow.
# If the proofs are right the maximum is <= 2 in all three settings.
#
# Settings:  R2/Z : X x Y, 14 edges, all degrees >= 2, cap 5.
#            R1b/Y: X x Z, 13 edges, all degrees >= 2, cap 4.
#            R1a/Y: X x Z, 13 edges, row x1 = {z} only, the other four rows (X') have degree >= 2
#                   and sum 12, every column has >= 2 neighbours in X', cap 4.
# Negative controls: the same computation with Lemma 8.6(b), 8.6(c) or 8.7 left out. Some of them leave the
# maximum at 2; leaving out both 8.6(b) and 8.6(c) in R2/Z, or 8.6(c) in R1b/Y, raises it to 3 and 4, which
# shows that the computation depends on these lemmas.
import sys, itertools, time
from itertools import combinations

def popc(x): return bin(x).count("1")

PAIRS5 = list(combinations(range(5), 2))
TRIP5 = list(combinations(range(5), 3))

def has6cycle(rows, RA, RC):
    a0, a1, a2 = RA
    for perm in itertools.permutations(RC):
        c0, c1, c2 = perm
        # cycle a0 c0 a1 c1 a2 c2 a0
        if (rows[a0] >> c0) & 1 and (rows[a1] >> c0) & 1 and (rows[a1] >> c1) & 1 and \
           (rows[a2] >> c1) & 1 and (rows[a2] >> c2) & 1 and (rows[a0] >> c2) & 1:
            return True
    return False

def cands(rows, nA, nC, forbid_rows=()):
    """candidate links by Lemma 6.2. rows: list of nA bitmasks over nC columns."""
    C2 = []
    for A2 in combinations(range(nA), 2):
        if A2[0] in forbid_rows or A2[1] in forbid_rows: continue
        for Cc in combinations(range(nC), 2):
            m = (1 << Cc[0]) | (1 << Cc[1])
            if rows[A2[0]] & m != m or rows[A2[1]] & m != m: continue
            compA = [a for a in range(nA) if a not in A2]
            cm = ((1 << nC) - 1) & ~m
            ok = True; seen = 0
            for a in compA:
                r = rows[a] & cm
                if popc(r) > 1 or (r & seen): ok = False; break
                seen |= r
            if ok: C2.append((frozenset(A2), frozenset(Cc)))
    C3 = []
    for A3 in combinations(range(nA), 3):
        if any(a in forbid_rows for a in A3): continue
        compA = [a for a in range(nA) if a not in A3]
        for C3c in combinations(range(nC), 3):
            m = sum(1 << c for c in C3c)
            cm = ((1 << nC) - 1) & ~m
            if any(rows[a] & cm for a in compA): continue
            if not has6cycle(rows, A3, C3c): continue
            eL = sum(popc(rows[a] & m) for a in A3)
            C3.append((frozenset(A3), frozenset(C3c), eL))
    return C2, C3

def pair_ok(f1, f2, rdeg, cdeg, use_86b=True):
    ia = f1[0] & f2[0]; ic = f1[1] & f2[1]
    t = len(ia) + len(ic)
    if t == 4: return False                       # Lemma 8.6(a)
    if t == 3 and use_86b:                         # Lemma 8.6(b)
        if len(ia) == 1:
            if rdeg[next(iter(ia))] != 2: return False
        else:
            if cdeg[next(iter(ic))] != 2: return False
    return True

def family_ok(fam, rdeg, cdeg, use_86b=True, use_86c=True):
    for i in range(len(fam)):
        for j in range(i + 1, len(fam)):
            if not pair_ok(fam[i], fam[j], rdeg, cdeg, use_86b): return False
    if use_86c:
        for i in range(len(fam)):
            for j in range(i + 1, len(fam)):
                ia = fam[i][0] & fam[j][0]; ic = fam[i][1] & fam[j][1]
                if len(ia) == 1 and len(ic) == 1:
                    for k in range(len(fam)):
                        if k != i and k != j and ia <= fam[k][0] and ic <= fam[k][1]:
                            return False
    return True

def g_ok(f, g, rdeg, cdeg, use_87=True):
    """Lemma 8.7 for good f (k=2) and good g (k=3)."""
    if g[2] != 6: return True          # lemma needs e(L_g)=6 (never happens otherwise, counted)
    da = f[0] - g[0]; dc = f[1] - g[1]
    d = len(da) + len(dc)
    if d == 0: return False            # 4-cycle inside a 6-cycle
    if len(da) >= 1 and len(dc) >= 1: return False   # adjacent vertices of F inside W_g
    if not use_87: return True
    if d == 1:
        if len(da) == 1:
            p = next(iter(f[0] - da))
            return rdeg[p] == 2
        p = next(iter(f[1] - dc))
        return cdeg[p] == 2
    return True

def best(rows, nA, nC, cap, forbid_rows=(), use_86b=True, use_86c=True, use_87=True):
    C2, C3 = cands(rows, nA, nC, forbid_rows)
    rdeg = [popc(r) for r in rows]
    cdeg = [sum((r >> c) & 1 for r in rows) for c in range(nC)]
    bestv = 0; best2 = 0; coex = False
    for size in range(0, min(cap, len(C2)) + 1):
        any_fam = False
        for fam in combinations(C2, size):
            if not family_ok(fam, rdeg, cdeg, use_86b, use_86c): continue
            any_fam = True
            best2 = max(best2, size)
            gs = [g for g in C3 if all(g_ok(f, g, rdeg, cdeg, use_87) for f in fam)]
            tot = size + (min(2, cap - size) if gs else 0)
            if gs and size >= 1: coex = True
            bestv = max(bestv, tot)
        if not any_fam: break
    return bestv, best2, coex, len(C2), len(C3), any(g[2] != 6 for g in C3)

def gen_square(nedges):
    """5x5 bipartite graphs, all degrees >= 2, rows sorted (one per row-permutation class)."""
    masks = [m for m in range(32) if popc(m) >= 2]
    for rows in itertools.combinations_with_replacement(masks, 5):
        if sum(popc(r) for r in rows) != nedges: continue
        if any(sum((r >> c) & 1 for r in rows) < 2 for c in range(5)): continue
        yield list(rows)

def gen_r1a():
    """row 0 = x1 = {z}, z = column 0; rows 1..4 = X' sorted, degree >= 2, sum 12, column sums over X' >= 2."""
    masks = [m for m in range(32) if popc(m) >= 2]
    for rows in itertools.combinations_with_replacement(masks, 4):
        if sum(popc(r) for r in rows) != 12: continue
        if any(sum((r >> c) & 1 for r in rows) < 2 for c in range(5)): continue
        yield [1] + list(rows)

def run(name, gen, cap, forbid_rows=(), **kw):
    t0 = time.time()
    n = 0; gmax = 0; g2 = 0; ncoex = 0; nC2 = 0; nC3 = 0; nboth = 0; maxC2 = 0; nbadE = 0
    nneed = 0; hist = {}
    worst = None
    for rows in gen:
        n += 1
        b, b2, coex, c2, c3, badE = best(rows, 5, 5, cap, forbid_rows, **kw)
        hist[b] = hist.get(b, 0) + 1
        if b > gmax: gmax = b; worst = list(rows)
        g2 = max(g2, b2)
        ncoex += coex; nC2 += (c2 > 0); nC3 += (c3 > 0); nboth += (c2 > 0 and c3 > 0)
        maxC2 = max(maxC2, c2); nbadE += badE
        if c2 > b2: nneed += 1
    print("%-34s graphs %6d | max good %d | max k=2 family %d | graphs with k=2 cand %d, k=3 cand %d, both %d, coexistence allowed %d | max #k=2 cand %d | graphs where Lemma 8.6 removes a k=2 cand %d | k=3 cand with e(L)!=6: %d | hist %s | %.1fs"
          % (name, n, gmax, g2, nC2, nC3, nboth, ncoex, maxC2, nneed, nbadE, sorted(hist.items()), time.time() - t0))
    if worst is not None: print("    a maximiser (rows as bitmasks):", worst)
    sys.stdout.flush()
    return gmax, g2, ncoex

if __name__ == "__main__":
    ok = True
    m, m2, c = run("R2 / Z   (14 edges)", gen_square(14), 5)
    ok &= (m <= 2 and m2 <= 2 and c == 0)
    m, m2, c = run("R1b / Y  (13 edges)", gen_square(13), 4)
    ok &= (m <= 2 and m2 <= 2)
    m, m2, c = run("R1a / Y  (12+1 edges)", gen_r1a(), 4, forbid_rows=(0,))
    ok &= (m <= 2 and m2 <= 1 and c == 0)
    print("PROOF-LEVEL BOUNDS HOLD" if ok else "PROOF-LEVEL BOUNDS FAIL")
    print("--- negative controls (a lemma left out; the maximum rises above 2 in some of them) ---")
    ctl = []
    ctl.append(run("R2 / Z   no 8.6(b)", gen_square(14), 5, use_86b=False)[0])
    ctl.append(run("R2 / Z   no 8.6(c)", gen_square(14), 5, use_86c=False)[0])
    ctl.append(run("R2 / Z   no 8.6(b), no 8.6(c)", gen_square(14), 5, use_86b=False, use_86c=False)[0])
    ctl.append(run("R2 / Z   no 8.7", gen_square(14), 5, use_87=False)[0])
    ctl.append(run("R1b / Y  no 8.6(b)", gen_square(13), 4, use_86b=False)[0])
    ctl.append(run("R1b / Y  no 8.6(c)", gen_square(13), 4, use_86c=False)[0])
    ctl.append(run("R1a / Y  no 8.6(b)", gen_r1a(), 4, forbid_rows=(0,), use_86b=False)[0])
    ctl.append(run("R1a / Y  no 8.7", gen_r1a(), 4, forbid_rows=(0,), use_87=False)[0])
    print("controls max:", ctl)
    sys.exit(0 if ok else 1)
