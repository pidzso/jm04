"""compare_certified.py: compare the certified run with the two other searches for K3,5,5.

  data/certified_355_L.txt        lines "z orbit |L| pairs tuples" of certified_search (647 representatives)
  data/certified_355_summary.txt  the totals printed by certified_search
  data/search_dmp_355_L.txt       lines "z orbit |L| tuples" of search_dmp (647 representatives)
  data/search_lr_355_L.txt        lines "rep i z=.. orbit=.. L=.. pairs=.. count=.." of search_lr

Checks: (1) the triples (representative, orbit size, |L|) of certified_search and search_dmp are equal
(both take the smallest element of each orbit as representative); (2) the multiset of (|L|, number of
pairs) over the representatives is the same for certified_search and search_lr (search_lr uses another
representative per orbit, so only the multiset is compared). Exit status 0 if both hold.
"""
import os
import re
import sys
from collections import Counter

W = os.path.join(os.path.dirname(os.path.abspath(__file__)), "data")
cert = [tuple(map(int, l.split())) for l in open(os.path.join(W, "certified_355_L.txt")) if l.strip()]
dmp = [tuple(map(int, l.split())) for l in open(os.path.join(W, "search_dmp_355_L.txt")) if l.strip()]
lr = []
for l in open(os.path.join(W, "search_lr_355_L.txt")):
    m = re.match(r"rep \d+ z=(\d+) .*orbit=(\d+) L=(\d+) pairs=(\d+) count=(\d+)", l)
    if m:
        lr.append(tuple(map(int, m.groups())))
same3 = sorted(r[:3] for r in cert) == sorted(r[:3] for r in dmp)
ms_cert = Counter((r[2], r[3]) for r in cert)
ms_lr = Counter((r[2], r[3]) for r in lr)
print(f"certified_search: {len(cert)} representatives, sum|L|={sum(r[2] for r in cert)}, pairs={sum(r[3] for r in cert)}")
print(f"search_dmp:       {len(dmp)} representatives, sum|L|={sum(r[2] for r in dmp)}")
print(f"search_lr:        {len(lr)} representatives, sum|L|={sum(r[2] for r in lr)}, pairs={sum(r[3] for r in lr)}")
print("(representative, orbit size, |L|) equal for certified_search and search_dmp:", same3)
print("multiset of (|L|, pairs) equal for certified_search and search_lr:", ms_cert == ms_lr)
# Number of Kuratowski certificates verified by the certified run. certified_search discards an object (a base Z,
# a single S, a pair, a triple) only after one certificate has been verified for it, and it tests every base, all
# 2^10 sets S for a surviving base, every sorted pair S <= T of L(Z), and the triples it prints as tested.
summary = open(os.path.join(W, "certified_355_summary.txt")).read()
orbits = int(re.search(r"orbits=(\d+)", summary).group(1))
tested3 = int(re.search(r"tuples of size>=3 tested=(\d+)", summary).group(1))
cand3 = int(re.search(r"\(candidates\)=(\d+)", summary).group(1))
bases = orbits - len(cert)
singles = sum(1024 - r[2] for r in cert)
pairs = sum(r[2] * (r[2] + 1) // 2 - r[3] for r in cert)
triples = tested3 - cand3
print(f"certificates verified: bases {bases} + singles {singles} + pairs {pairs} + triples {triples} = {bases + singles + pairs + triples}")
sys.exit(0 if same3 and ms_cert == ms_lr else 1)
