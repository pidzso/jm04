"""appendix_tables_seven.py: build the table of Appendix A of the seven maximal biplanar K_{l,m,n} and check it.

For each maximal triple it reads the witness file K_l_m_n.json in the given folder (two sheets),
takes the sheet with fewer edges, relabels the parts as a_1..a_l, b_1..b_m, c_1..c_n and writes
one LaTeX row per vertex of A and B: its sheet neighbours in B and C (for a_i) or in C (for b_j).
The rows are then parsed back from the written LaTeX text alone, the first sheet is rebuilt from
them, the second sheet is taken as the complement in K_{l,m,n}, and both are tested:
  - the first sheet is a set of edges of K_{l,m,n}, the second is its complement;
  - each sheet is planar (networkx check_planarity), and the embedding it returns is re-checked
    by tracing its faces and verifying V - E + F = 1 + (number of components) (Euler's formula).
Usage: python appendix_tables_seven.py <folder of the witness files> <output .tex>
"""
import json
import os
import re
import sys

import networkx as nx

MAX7 = [(1, 4, 12), (2, 3, 12), (1, 5, 8), (2, 4, 8), (3, 3, 8), (2, 6, 6), (4, 4, 6)]


def names(l, m, n):
    return [f"a{i}" for i in range(1, l + 1)] + [f"b{i}" for i in range(1, m + 1)] + [f"c{i}" for i in range(1, n + 1)]


def full_graph(l, m, n):
    nm = names(l, m, n)
    part = {v: v[0] for v in nm}
    return {frozenset((u, v)) for i, u in enumerate(nm) for v in nm[i + 1:] if part[u] != part[v]}


def euler_ok(G):
    ok, emb = nx.check_planarity(G)
    if not ok:
        return False, "not planar"
    emb.check_structure()
    # own face tracing on the returned rotation system
    seen = set()
    faces = 0
    for u, v in emb.edges():
        if (u, v) in seen:
            continue
        faces += 1
        a, b = u, v
        while (a, b) not in seen:
            seen.add((a, b))
            c = emb[b][a]["cw"]  # successor of a in the rotation at b
            a, b = b, c
    Vn = G.number_of_nodes()
    En = G.number_of_edges()
    comps = nx.number_connected_components(G)
    # isolated vertices are components without faces of their own; count faces per component
    iso = sum(1 for x in G.nodes if G.degree(x) == 0)
    nonzero = comps - iso
    # Euler: for each non-trivial component V_i - E_i + F_i = 2, faces of different components
    # are traced separately here, so the total traced count is sum F_i.
    lhs = (Vn - iso) - En + faces
    return lhs == 2 * nonzero, f"V={Vn} E={En} traced F={faces} components={comps}"


def rows_for(l, m, n, sheet):
    nm = names(l, m, n)
    rows = []
    for x in nm:
        if x[0] == "c":
            continue
        nb = sorted((y for y in nm if frozenset((x, y)) in sheet and y[0] > x[0]), key=lambda y: (y[0], int(y[1:])))
        bs = [y[1:] for y in nb if y[0] == "b"]
        cs = [y[1:] for y in nb if y[0] == "c"]
        rows.append((x, bs, cs))
    return rows


def latex_block(l, m, n, rows, ne, ne2):
    out = [f"\\paragraph{{$K_{{{l},{m},{n}}}$.}} The sheet $G_1$ has {ne} edges, its complement $G_2$ has {ne2}.",
           "\\begin{center}\\small\\begin{tabular}{@{}ll@{}}"]
    for x, bs, cs in rows:
        parts = []
        if x[0] == "a":
            parts.append("$b$: " + (",".join(bs) if bs else "--"))
        parts.append("$c$: " + (",".join(cs) if cs else "--"))
        out.append(f"${x[0]}_{{{x[1:]}}}$ & " + "\\quad ".join(parts) + " \\\\")
    out.append("\\end{tabular}\\end{center}")
    return "\n".join(out)


def parse_block(text, l, m, n):
    sheet = set()
    for line in text.splitlines():
        mo = re.match(r"^\$([ab])_\{(\d+)\}\$ & (.*) \\\\$", line)
        if not mo:
            continue
        x = mo.group(1) + mo.group(2)
        for fld in mo.group(3).split("\\quad "):
            f2 = re.match(r"^\$([bc])\$: (.*)$", fld.strip())
            assert f2, fld
            if f2.group(2) == "--":
                continue
            for j in f2.group(2).split(","):
                sheet.add(frozenset((x, f2.group(1) + j)))
    return sheet


def main():
    work, outfn = sys.argv[1], sys.argv[2]
    blocks = []
    allok = True
    for (l, m, n) in MAX7:
        W = json.load(open(f"{work}/K_{l}_{m}_{n}.json"))
        assert W["lmn"] == [l, m, n]
        nm = names(l, m, n)
        sheets = []
        for S in W["sheets"]:
            sheets.append({frozenset((nm[u], nm[v])) for u, v in S["edges"]})
        sheets.sort(key=len)
        s1 = sheets[0]
        K = full_graph(l, m, n)
        rows = rows_for(l, m, n, s1)
        block = latex_block(l, m, n, rows, len(s1), len(K) - len(s1))
        # check from the printed text alone
        r1 = parse_block(block, l, m, n)
        ok = r1 == s1 and r1 <= K
        r2 = K - r1
        ok = ok and r2 == sheets[1]  # the witness's other sheet is exactly the complement
        msgs = []
        for S in (r1, r2):
            G = nx.Graph()
            G.add_nodes_from(nm)
            G.add_edges_from(tuple(e) for e in S)
            r, msg = euler_ok(G)
            ok = ok and r
            msgs.append(msg)
        print(f"K{l},{m},{n}: |E(K)|={len(K)} |G1|={len(r1)} |G2|={len(r2)} {'OK' if ok else 'FAIL'} :: {' | '.join(msgs)}")
        allok = allok and ok
        blocks.append(block)
    os.makedirs(os.path.dirname(outfn) or ".", exist_ok=True)
    with open(outfn, "w", encoding="ascii") as f:
        f.write("% generated by appendix_tables_seven.py from K_l_m_n.json; checked before writing\n")
        f.write("\n\n".join(blocks) + "\n")
    sys.exit(0 if allok else 1)


if __name__ == "__main__":
    main()
