"""classification.py: check the combinatorial statements of Theorem 1.1, Corollary 1.4 and Theorem 1.5(b) for n <= 60."""
import itertools
import math

SEVEN = [(1, 4, 12), (2, 3, 12), (1, 5, 8), (2, 4, 8), (3, 3, 8), (2, 6, 6), (4, 4, 6)]
NINE = [(1, 4, 13), (2, 3, 13), (1, 5, 9), (2, 4, 9), (3, 3, 9), (1, 6, 7), (2, 5, 7), (3, 4, 7), (3, 5, 5)]
N = 60


def le(a, b):
    return all(x <= y for x, y in zip(a, b))


def P(t):
    l, m, n = t
    return l + m <= 4 or any(le(t, s) for s in SEVEN)


def N1(t):
    l, m, n = t
    return (l + m - 4) * (n - 4) > 8


def Nn(t):
    l, m, n = t
    return N1(t) or (l >= 3 and m >= 5)


def above9(t):
    return any(le(s, t) for s in NINE)


triples = [(l, m, n) for n in range(1, N + 1) for m in range(1, n + 1) for l in range(1, m + 1)]
for t in triples:
    assert P(t) != Nn(t), t
    assert Nn(t) == above9(t), t
    if N1(t):
        assert t[0] + t[1] >= 5 and t[2] >= 5
small = [t for t in triples if t[0] + t[1] >= 5 and not N1(t)]
below = [t for t in small if any(le(t, s) for s in SEVEN)]
rest = sorted(set(small) - set(below))
print("l+m>=5, not N1:", len(small), "below seven:", len(below), "rest:", rest)
assert all(t[2] <= 12 for t in small)
# N2 and not N1: exactly four
four = sorted(t for t in triples if t[0] >= 3 and t[1] >= 5 and not N1(t))
print("N2 and not N1:", four)


def srt(t):
    return tuple(sorted(t))


# seven maximal, nine minimal
for s in SEVEN:
    for i in range(3):
        u = list(s); u[i] += 1
        assert N1(srt(u)), (s, u)
for s in NINE:
    for i in range(3):
        u = list(s); u[i] -= 1
        if u[i] >= 1:
            assert P(srt(u)), (s, u)
print("seven maximal (each increment N1), nine minimal: ok")
# vertex counts
print("vertices of nine:", [sum(s) for s in NINE])
# n=5 description, n<=4 below (4,4,6)
assert all(le(t, (4, 4, 6)) for t in small if t[2] <= 4)
print("n=5 not below seven:", [t for t in small if t[2] == 5 and t in rest])
# hand description of 'small'
def desc(t):
    l, m, n = t
    s = l + m
    return s >= 5 and ((n <= 5) or (n == 6 and s <= 8) or (n in (7, 8) and s <= 6) or (9 <= n <= 12 and s == 5))
assert set(small) == {t for t in triples if desc(t)}
# Theorem 1.5(b) arithmetic and lower bound identity
for n in range(2, 200):
    assert -(-n * n // (4 * n - 4)) == math.ceil((n + 2) / 4), n
for n in range(1, 15):
    q = math.ceil((n + 2) / 4)
    assert 1 <= q <= 4 and n <= 4 * q - 2 <= 14
# GY formula vs ours
for n in range(1, 100):
    a, b = math.ceil((n + 3) / 4), math.ceil((n + 2) / 4)
    assert (a == b) == (n % 4 != 2)
# BHM values used
def bhm(m, n):
    return math.ceil(m * n / (2 * (m + n - 2)))
print("K8,5 K8,6 K9,5 K10,5:", bhm(5, 8), bhm(6, 8), bhm(5, 9), bhm(5, 10), " K16,8:", bhm(8, 16), " K(4p+2,4p+4):", [bhm(4*p+2, 4*p+4) for p in range(6)])
print("slack K3,5,5:", 2 * (3 * 13 - 6) - 55, " K5,5,5:", 2 * (3 * 15 - 6) - 75)
print("ALL OK")
