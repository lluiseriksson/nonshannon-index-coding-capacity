#!/usr/bin/env python3
"""Layer 3: Independent unsymmetrized LP cross-check on full polymatroids (SJ6-GC, SJ11 2048-mask, SJ-Fig8)."""
import itertools
import json
from fractions import Fraction
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

ROOT = Path(__file__).resolve().parent.parent
CERTS = ROOT / "certs"

def cmi4(x, y, z):
    v = [0] * 16
    v[x | z] += 1; v[y | z] += 1; v[x | y | z] -= 1
    if z: v[z] -= 1
    return v[1:]

def ing4():
    a, b, c, d = cmi4(1,2,4), cmi4(1,2,8), cmi4(4,8,0), cmi4(1,2,0)
    return [a[i]+b[i]+c[i]-d[i] for i in range(15)]

CS_BASIS = [ing4(), cmi4(1,2,4), cmi4(1,2,8), cmi4(1,4,2), cmi4(2,4,1), cmi4(1,8,2), cmi4(2,8,1), cmi4(4,8,1), cmi4(4,8,2)]
def cs9_to_h15(c): return [sum(c[k]*CS_BASIS[k][m] for k in range(9)) for m in range(15)]
def perm_h15(v, p):
    out = [0]*15
    for m in range(1, 16):
        nm = 0
        for i in range(4):
            if (m >> i) & 1: nm |= (1 << p[i])
        out[nm - 1] = v[m - 1]
    return out
def all_24(vs):
    seen, out = set(), []
    for v in vs:
        for p in itertools.permutations(range(4)):
            t = tuple(perm_h15(v, p))
            if t not in seen: seen.add(t); out.append(t)
    return out
def mask_of(s):
    m = 0
    for x in s: m |= (1 << x)
    return m

def solve_full_ic_lp(m, rx, ineqs, tup):
    N = 1 << m; full = N - 1
    pop = [bin(s).count("1") for s in range(N)]
    rows, cols, vals, b_ub = [], [], [], []
    r = 0
    for i in range(m):
        rows += [r, r]; cols += [full ^ (1<<i), full]; vals += [1.0, -1.0]; b_ub.append(0.0); r += 1
        rows += [r, r]; cols += [1<<i, 0]; vals += [1.0, -1.0]; b_ub.append(1.0); r += 1
    for i in range(m):
        bi = 1 << i
        for j in range(i+1, m):
            bj = 1 << j; bij = bi | bj
            for s in range(N):
                if (s & bij) == 0:
                    rows += [r, r, r, r]; cols += [s, s|bij, s|bi, s|bj]; vals += [1.0, 1.0, -1.0, -1.0]; b_ub.append(0.0); r += 1
    inter = [0]*16
    for t in range(1, 16):
        cur = full
        for k in range(4):
            if (t >> k) & 1: cur &= tup[k]
        inter[t] = cur
    for v in ineqs:
        acc, rhs = {}, 0
        for t in range(1, 16):
            c = v[t-1]
            if c: acc[inter[t]] = acc.get(inter[t], 0) - c; rhs += c * (m - pop[inter[t]])
        for k, val in acc.items():
            if val: rows.append(r); cols.append(k); vals.append(float(val))
        b_ub.append(float(rhs)); r += 1
    eq_r, eq_c, eq_v, b_eq = [], [], [], []
    for er, (d, I) in enumerate(rx):
        im = mask_of(I)
        eq_r += [er, er]; eq_c += [im|(1<<d), im]; eq_v += [1.0, -1.0]; b_eq.append(1.0)
    c = np.zeros(N); c[full] = 1.0
    res = linprog(c, A_ub=csc_matrix((vals,(rows,cols)), shape=(r, N)), b_ub=b_ub,
                  A_eq=csc_matrix((eq_v,(eq_r,eq_c)), shape=(len(rx), N)), b_eq=b_eq,
                  bounds=[(0.0, None)]*N, method="highs-ipm")
    assert res.success
    return Fraction(res.fun).limit_denominator(100000)

def main():
    STAR = cs9_to_h15([5,1,3,2,2,3,3,0,0])
    C163 = cs9_to_h15([8,9,0,9,5,0,0,0,0])
    SJ6_RX = [(0,{1,3}),(0,{3,4}),(1,{4}),(2,set()),(3,set()),(4,{1}),(5,{0,2}),(5,{1,2}),(5,{2,3}),(5,{2,4})]
    SJ11_RX = [(0,{3,4}),(1,{4}),(2,set()),(3,set()),(4,{1}),(5,{1,2}),(6,{0,2}),(7,{1,3}),(8,{2,3}),(9,{2,4}),(10,{3,5})]
    TUP = (mask_of({2,3,4}), mask_of({1,3,4}), mask_of({1,2,4}), mask_of({1,2,3}))

    v_sj6 = solve_full_ic_lp(6, SJ6_RX, all_24([STAR]), TUP)
    assert v_sj6 == Fraction(135, 53), f"SJ6 mismatch: {v_sj6}"
    print(f"[PASS] Unsymmetrized FULL 64-mask SJ6-GC LP with (*): H(X) >= {v_sj6} (C_sym <= 53/135)")

    v_sj11_s = solve_full_ic_lp(11, SJ11_RX, all_24([STAR]), TUP)
    assert v_sj11_s == Fraction(28, 11), f"SJ11 (*) alone mismatch: {v_sj11_s}"
    v_sj11_c = solve_full_ic_lp(11, SJ11_RX, all_24([C163]), TUP)
    assert v_sj11_c == Fraction(219, 86), f"SJ11 C163 alone mismatch: {v_sj11_c}"
    v_sj11_syn = solve_full_ic_lp(11, SJ11_RX, all_24([STAR, C163]), TUP)
    assert v_sj11_syn == Fraction(759, 298), f"SJ11 (*)+C163 mismatch: {v_sj11_syn}"
    print(f"[PASS] Unsymmetrized FULL 2048-mask SJ11 LP: (*)={v_sj11_s}, C163={v_sj11_c}, (*)+C163={v_sj11_syn} (C_sym <= 298/759)")

if __name__ == "__main__":
    main()
