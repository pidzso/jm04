"""appendix_tables_k2nn.py: generate the tables of Appendix B for K_{2,10,10} and K_{2,14,14} from the witness files.

Labels: witness vertices 0,1 -> a_1,a_2; 2..n+1 -> b_1..b_n; n+2..2n+1 -> c_1..c_n.
Usage: python appendix_tables_k2nn.py <output .tex>
"""
import json
import os
import sys

WORK = os.path.dirname(os.path.abspath(__file__))
OUT = sys.argv[1] if len(sys.argv) > 1 else "appendix_k2nn.tex"


def label(v, n):
    if v < 2:
        return ("a", v + 1)
    if v < n + 2:
        return ("b", v - 1)
    return ("c", v - n - 1)


def rows(edges, n):
    """Return list of (rowlabel, bs, cs) for a_1, a_2, b_1..b_n."""
    nb = {}
    for u, v in edges:
        lu, lv = label(u, n), label(v, n)
        if lu[0] > lv[0]:
            lu, lv = lv, lu
        assert lu[0] != lv[0]
        nb.setdefault(lu, []).append(lv)
    out = []
    for i in (1, 2):
        ns = nb.get(("a", i), [])
        out.append((f"a_{{{i}}}", sorted(j for t, j in ns if t == "b"), sorted(j for t, j in ns if t == "c")))
    for i in range(1, n + 1):
        ns = nb.get(("b", i), [])
        assert all(t == "c" for t, _ in ns)
        out.append((f"b_{{{i}}}", None, sorted(j for _, j in ns)))
    return out


def fmt(lst):
    return ",".join(map(str, lst)) if lst else "--"


def table(rs):
    lines = [r"\begin{tabular}[t]{@{}ll@{}}"]
    for lab, bs, cs in rs:
        if bs is None:
            lines.append(f"${lab}$ & $c$: {fmt(cs)} \\\\")
        else:
            lines.append(f"${lab}$ & $b$: {fmt(bs)}\\quad $c$: {fmt(cs)} \\\\")
    lines.append(r"\end{tabular}")
    return "\n".join(lines)


def main():
    w10 = json.load(open(os.path.join(WORK, "K_2_10_10.json")))
    w14 = json.load(open(os.path.join(WORK, "K_2_14_14.json")))
    assert w10["lmn"] == [2, 10, 10] and w14["lmn"] == [2, 14, 14]
    s = []
    e1, e2, e3 = (len(sh["edges"]) for sh in w10["sheets"])
    s.append(r"\paragraph{$K_{2,10,10}$.} The sheets $G_1$ and $G_2$ have %d and %d edges; the third sheet $G_3$, with %d edges, consists of the remaining edges of $K_{2,10,10}$." % (e1, e2, e3))
    s.append(r"\begin{center}\small")
    s.append(r"$G_1$:\enspace" + table(rows(w10["sheets"][0]["edges"], 10)))
    s.append(r"\qquad")
    s.append(r"$G_2$:\enspace" + table(rows(w10["sheets"][1]["edges"], 10)))
    s.append(r"\end{center}")
    # K_{2,14,14}: sheet 0 and the permutation sigma
    sig = w14["sigma"]
    # describe sigma in labels: check its form
    n = 14
    assert sig[0] == 1 and sig[1] == 0
    for i in range(7):
        b1, b2 = 2 + 2 * i, 3 + 2 * i
        c1, c2 = n + 2 + 2 * i, n + 3 + 2 * i
        assert sig[b1] == c1 and sig[c1] == b2 and sig[b2] == c2 and sig[c2] == b1, i
    e0 = len(w14["sheets"][0]["edges"])
    s.append(r"\paragraph{$K_{2,14,14}$.} Let $\sigma$ be the permutation of the vertices that exchanges $a_1$ and $a_2$ and maps $b_{2i-1}\mapsto c_{2i-1}\mapsto b_{2i}\mapsto c_{2i}\mapsto b_{2i-1}$ for $i=1,\dots,7$; it is an automorphism of $K_{2,14,14}$ of order $4$. The sheet $G_1$ below has %d edges, and the four sheets are $G_k=\sigma^{k-1}(G_1)$ for $k=1,2,3,4$." % e0)
    rs = rows(w14["sheets"][0]["edges"], 14)
    s.append(r"\begin{center}\small")
    s.append(table(rs[:8]))
    s.append(r"\qquad")
    s.append(table(rs[8:]))
    s.append(r"\end{center}")
    os.makedirs(os.path.dirname(OUT) or ".", exist_ok=True)
    open(OUT, "w", encoding="ascii", newline="\n").write("\n".join(s) + "\n")
    print("wrote", OUT)


if __name__ == "__main__":
    sys.exit(main())
