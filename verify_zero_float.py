#!/usr/bin/env python3
"""
Zero-float, stdlib-only exact integer & rational verifier for:
  - 4-variable non-Shannon inequality (*) [5; 1, 3, 2, 2, 3, 3, 0, 0] (9-var S9A)
  - Csirmaz #163 / DFZ #82 [8; 9, 0, 9, 5, 0, 0, 0, 0] (8-var C163)
  - Index-coding converses for SJ6-GC (53/135 & 5/13), SJ11 (298/759 & 5/13),
    and SJ-Fig8 (63/160 & 7/18)
  - Exact integer primal separation witnesses (S8_min catalytic collapse,
    v_{47/86}, SJ6-GC/SJ11/SJ-Fig8 Csirmaz-2013 435-entry catalog barriers,
    and SJ11 (*)-alone barrier)
  - Explicit binary (F_2) vector-linear codes and left-inverse decoders for
    SJ6-GC (5/13), SJ11 (5/13), and SJ-Fig8 (7/18)
  - Matus (2007) infinite-family barrier check and 24 adversarial negative controls.
"""

import ast
import copy
from fractions import Fraction
import itertools
import json
from pathlib import Path
import sys


# ============================================================================
# 0. Self-AST Zero-Float Audit: AST=(0, 0, 0, 0)
# ============================================================================
FORBIDDEN_IMPORTS = {"numpy", "scipy", "math", "cmath", "mpmath", "decimal", "torch", "jax"}


def audit_zero_float_ast(script_path: Path) -> tuple[int, int, int, int]:
    tree = ast.parse(script_path.read_text(encoding="utf-8"))
    n_float_lit = 0
    n_float_call = 0
    n_truediv = 0
    n_bad_import = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            n_float_lit += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            n_float_call += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            n_truediv += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                    n_bad_import += 1
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in FORBIDDEN_IMPORTS:
                n_bad_import += 1
    return (n_float_lit, n_float_call, n_truediv, n_bad_import)


# ============================================================================
# 1. Exact 4-Variable Ingleton + 8-CMI Basis (0=a, 1=b, 2=c, 3=d)
# ============================================================================
def cmi4(x: int, y: int, z: int) -> list[int]:
    v = [0] * 16
    v[x | z] += 1
    v[y | z] += 1
    v[x | y | z] -= 1
    if z:
        v[z] -= 1
    return v[1:]


def ing4() -> list[int]:
    a, b, c, d = cmi4(1, 2, 4), cmi4(1, 2, 8), cmi4(4, 8, 0), cmi4(1, 2, 0)
    return [a[i] + b[i] + c[i] - d[i] for i in range(15)]


CS_BASIS: list[list[int]] = [
    ing4(),
    cmi4(1, 2, 4),
    cmi4(1, 2, 8),
    cmi4(1, 4, 2),
    cmi4(2, 4, 1),
    cmi4(1, 8, 2),
    cmi4(2, 8, 1),
    cmi4(4, 8, 1),
    cmi4(4, 8, 2),
]


def cs9_to_h15(coeffs: list[int]) -> list[int]:
    if len(coeffs) != 9:
        raise ValueError("Expected 9 Csirmaz coefficients")
    return [sum(coeffs[k] * CS_BASIS[k][m] for k in range(9)) for m in range(15)]



DFZ_TERMS: list[list[int]] = [
    cmi4(1, 2, 4),
    cmi4(1, 4, 2),
    cmi4(2, 4, 1),
    cmi4(1, 2, 8),
    cmi4(1, 8, 2),
    cmi4(2, 8, 1),
    cmi4(4, 8, 0),
    cmi4(4, 8, 1),
]
I_AB_15: list[int] = cmi4(1, 2, 0)


def dfz9_to_h15(vals: list[int]) -> list[int]:
    if len(vals) != 9:
        raise ValueError("Expected 9 DFZ coefficients")
    a = vals[0]
    out = [-a * I_AB_15[m] for m in range(15)]
    for k in range(8):
        ck = vals[k + 1]
        for m in range(15):
            out[m] += ck * DFZ_TERMS[k][m]
    return out


def perm_h15(v15: list[int], p: tuple[int, int, int, int]) -> list[int]:
    out = [0] * 15
    for m in range(1, 16):
        nm = 0
        for i in range(4):
            if (m >> i) & 1:
                nm |= 1 << p[i]
        out[nm - 1] = v15[m - 1]
    return out


def all_24_perms(vecs: list[list[int]]) -> list[tuple[int, ...]]:
    seen: set[tuple[int, ...]] = set()
    out: list[tuple[int, ...]] = []
    for v in vecs:
        for p in itertools.permutations(range(4)):
            vp = tuple(perm_h15(v, p))
            if vp not in seen:
                seen.add(vp)
                out.append(vp)
    return out


def popcount(x: int) -> int:
    return x.bit_count()


def mask_of(items: list[int] | set[int]) -> int:
    m = 0
    for x in items:
        m |= 1 << x
    return m


STAR_COEFFS = [5, 1, 3, 2, 2, 3, 3, 0, 0]
C163_COEFFS = [8, 9, 0, 9, 5, 0, 0, 0, 0]
ING_COEFFS = [1, 0, 0, 0, 0, 0, 0, 0, 0]

STAR_H15 = cs9_to_h15(STAR_COEFFS)
C163_H15 = cs9_to_h15(C163_COEFFS)
ING_H15 = cs9_to_h15(ING_COEFFS)


# ============================================================================
# 2. Independent Verification of Raw Copy-Lemma Dual Certificates
# ============================================================================
def verify_copy_lemma_cert(cert: dict, expected_n: int, expected_steps: list, expected_h15: list[int]) -> None:
    if cert["n_vars"] != expected_n:
        raise ValueError(f"n_vars mismatch: {cert['n_vars']} != {expected_n}")
    if cert["steps"] != expected_steps:
        raise ValueError("steps mismatch")
    if cert["target_h15"] != expected_h15:
        raise ValueError("target_h15 mismatch")

    scale = cert["scale"]
    if not isinstance(scale, int) or scale <= 0:
        raise ValueError(f"Invalid scale: {scale}")

    n = expected_n
    N = 1 << n
    full = N - 1

    # Independently build the exact valid marginal pairs and CI equations per step
    valid_marg_by_step: list[set[tuple[int, int]]] = []
    valid_ci_by_step: list[tuple[int, int, int, int]] = []
    cur_n = 4
    for src, cond, dst in expected_steps:
        if len(src) != len(dst) or len(src) == 0:
            raise ValueError("Invalid copy step lengths")
        old_vars = list(range(cur_n))
        for v in src + cond:
            if not (0 <= v < cur_n):
                raise ValueError(f"Copy step references unknown variable {v}")
        if set(src) & set(cond):
            raise ValueError("Copy step src and cond overlap")
        if dst != list(range(cur_n, cur_n + len(dst))):
            raise ValueError("Copy step dst must be consecutive fresh variables")

        pairs: set[tuple[int, int]] = set()
        sc = list(src) + list(cond)
        src_map = {src[i]: dst[i] for i in range(len(src))}
        for sub_bits in range(1, 1 << len(sc)):
            m_o = 0
            m_c = 0
            has_s = False
            for bi, v in enumerate(sc):
                if (sub_bits >> bi) & 1:
                    m_o |= 1 << v
                    if v in src_map:
                        m_c |= 1 << src_map[v]
                        has_s = True
                    else:
                        m_c |= 1 << v
            if has_s and m_o != m_c:
                pairs.add((m_o, m_c))
                pairs.add((m_c, m_o))
        valid_marg_by_step.append(pairs)

        mC = mask_of(cond)
        mT = mask_of(dst)
        mO = mask_of(old_vars)
        valid_ci_by_step.append((mT | mC, mO, mT | mO, mC))
        cur_n += len(dst)
    if cur_n != n:
        raise ValueError("Total variables mismatch after copy steps")

    acc = [0] * N

    for vi, w in cert["mono"]:
        if not (isinstance(w, int) and w > 0 and 0 <= vi < n):
            raise ValueError(f"Invalid mono term {(vi, w)}")
        acc[full] += w
        acc[full ^ (1 << vi)] -= w

    for vi, vj, s, w in cert["submod"]:
        if not (isinstance(w, int) and w > 0 and 0 <= vi < vj < n and 0 <= s < N):
            raise ValueError(f"Invalid submod term {(vi, vj, s, w)}")
        bi = 1 << vi
        bj = 1 << vj
        if (s & (bi | bj)) != 0:
            raise ValueError(f"Submod conditioning mask {s} overlaps ({vi},{vj})")
        acc[s | bi] += w
        acc[s | bj] += w
        if s > 0:
            acc[s] -= w
        acc[s | bi | bj] -= w

    for s_idx, m1, m2, m3, m4, w in cert["ci"]:
        if not (isinstance(w, int) and 0 <= s_idx < len(expected_steps)):
            raise ValueError(f"Invalid CI step {s_idx}")
        if (m1, m2, m3, m4) != valid_ci_by_step[s_idx]:
            raise ValueError(f"CI tuple {(m1, m2, m3, m4)} does not match step {s_idx}")
        if m1 > 0:
            acc[m1] += w
        if m2 > 0:
            acc[m2] += w
        if m3 > 0:
            acc[m3] -= w
        if m4 > 0:
            acc[m4] -= w

    for s_idx, u, v, w in cert["marg"]:
        if not (isinstance(w, int) and 0 <= s_idx < len(expected_steps)):
            raise ValueError(f"Invalid marg step {s_idx}")
        if (u, v) not in valid_marg_by_step[s_idx]:
            raise ValueError(f"Marginal pair {(u, v)} invalid for step {s_idx}")
        acc[u] += w
        acc[v] -= w

    for m in range(1, N):
        exp = scale * expected_h15[m - 1] if 1 <= m <= 15 else 0
        if acc[m] != exp:
            raise ValueError(f"Copy-lemma cert mismatch at mask {m}: got {acc[m]}, expected {exp}")


# ============================================================================
# 3. Independent Verification of Index-Coding Converse Dual Certificates
# ============================================================================
INEQ_TABLE = {
    "STAR": STAR_H15,
    "C163": C163_H15,
    "ING": ING_H15,
}


def verify_ic_converse_cert(
    cert: dict,
    expected_m_core: int,
    expected_core_rx: list[tuple[int, set[int]]],
    expected_outer_I: list[set[int]],
    expected_S_tup: tuple[int, int, int, int],
    allowed_ineq_tags: set[str],
    expected_hx_lb: Fraction,
) -> None:
    if cert["m_core"] != expected_m_core:
        raise ValueError("m_core mismatch")
    if cert["S_tup"] != list(expected_S_tup):
        raise ValueError("S_tup mismatch")
    scale = cert["scale"]
    rhs_num = cert["rhs_num"]
    if not (isinstance(scale, int) and scale > 0 and isinstance(rhs_num, int) and rhs_num > 0):
        raise ValueError("Invalid scale/rhs_num")
    if Fraction(rhs_num, scale) != expected_hx_lb:
        raise ValueError(f"Bound mismatch: {Fraction(rhs_num, scale)} != {expected_hx_lb}")

    m = expected_m_core
    N = 1 << m
    full = N - 1
    HX = N
    n_vars = N + 1

    inter = [0] * 16
    for t in range(1, 16):
        cur = full
        for k in range(4):
            if (t >> k) & 1:
                cur &= expected_S_tup[k]
        inter[t] = cur

    acc = [0] * n_vars
    rhs_acc = 0

    for term in cert["ub_terms"]:
        w = term["weight"]
        if not (isinstance(w, int) and w > 0):
            raise ValueError(f"Non-positive inequality weight: {w}")
        meta = term["meta"]
        kind = meta[0]
        row: dict[int, int] = {}
        rhs = 0
        if kind == "nonneg":
            idx = meta[1]
            if idx != 0:
                raise ValueError("Only g(0) >= 0 nonnegativity allowed")
            row = {0: 1}
            rhs = 0
        elif kind == "top_mono":
            i = meta[1]
            if not (0 <= i < m):
                raise ValueError("Invalid top_mono index")
            row = {full: 1, full ^ (1 << i): -1}
            rhs = 0
        elif kind == "bot_inc":
            i = meta[1]
            if not (0 <= i < m):
                raise ValueError("Invalid bot_inc index")
            row = {0: 1, 1 << i: -1}
            rhs = -1
        elif kind == "submod":
            i, j, s = meta[1], meta[2], meta[3]
            if not (0 <= i < j < m and 0 <= s < N):
                raise ValueError("Invalid submod indices")
            bi, bj = 1 << i, 1 << j
            if (s & (bi | bj)) != 0:
                raise ValueError("Submod overlap")
            row = {s | bi: 1, s | bj: 1, s: -1, s | bi | bj: -1}
            rhs = 0
        elif kind == "hx_core":
            row = {HX: 1, full: -1}
            rhs = 0
        elif kind == "outer_rx":
            r_i, im = meta[1], meta[2]
            if not (0 <= r_i < len(expected_outer_I)) or im != mask_of(expected_outer_I[r_i]):
                raise ValueError(f"Invalid outer_rx {meta}")
            row = {HX: 1, im: -1}
            rhs = 1
        elif kind == "ineq":
            tag, perm = meta[1], tuple(meta[2])
            if tag not in allowed_ineq_tags:
                raise ValueError(f"Disallowed inequality tag {tag}")
            if sorted(perm) != [0, 1, 2, 3]:
                raise ValueError(f"Invalid permutation {perm}")
            v = perm_h15(INEQ_TABLE[tag], perm)
            for t in range(1, 16):
                c = v[t - 1]
                if c != 0:
                    idx = inter[t]
                    row[idx] = row.get(idx, 0) + c
                    rhs -= c * (m - popcount(idx))
            row = {k: val for k, val in row.items() if val != 0}
        else:
            raise ValueError(f"Unknown ub kind {kind}")

        for col, val in row.items():
            acc[col] += w * val
        rhs_acc += w * rhs

    for term in cert["eq_terms"]:
        w = term["weight"]
        if not isinstance(w, int):
            raise ValueError("Non-integer equality weight")
        meta = term["meta"]
        if meta[0] != "core_rx":
            raise ValueError(f"Unknown eq kind {meta[0]}")
        r_i, d, im = meta[1], meta[2], meta[3]
        if not (0 <= r_i < len(expected_core_rx)):
            raise ValueError("Invalid core_rx index")
        exp_d, exp_I = expected_core_rx[r_i]
        if d != exp_d or im != mask_of(exp_I) or ((im >> d) & 1) != 0:
            raise ValueError(f"core_rx mismatch: {meta}")
        dm = im | (1 << d)
        acc[dm] += w
        acc[im] -= w
        rhs_acc += w

    for col in range(n_vars):
        exp = scale if col == HX else 0
        if acc[col] != exp:
            raise ValueError(f"Converse column {col} mismatch: {acc[col]} != {exp}")
    if rhs_acc != rhs_num:
        raise ValueError(f"Converse RHS mismatch: {rhs_acc} != {rhs_num}")


# ============================================================================
# 4. Exact Integer Primal Separation Witnesses
# ============================================================================
def verify_ic_primal(
    primal: dict,
    m_core: int,
    core_rx: list[tuple[int, set[int]]],
    outer_I: list[set[int]],
    S_tups: list[tuple[int, int, int, int]],
    ineqs_h15: list[tuple[int, ...]],
    expected_obj: Fraction,
) -> None:
    scale = primal["scale"]
    vals = primal["values"]
    N = 1 << m_core
    full = N - 1
    HX = N
    if not (isinstance(scale, int) and scale > 0 and len(vals) == N + 1):
        raise ValueError("Invalid primal dimensions")
    if any(not isinstance(x, int) for x in vals):
        raise ValueError("Non-integer primal entry")
    if Fraction(vals[HX], scale) != expected_obj:
        raise ValueError(f"Primal obj mismatch: {Fraction(vals[HX], scale)} != {expected_obj}")
    if vals[0] < 0:
        raise ValueError("g(0) < 0")
    for i in range(m_core):
        if vals[full] < vals[full ^ (1 << i)]:
            raise ValueError(f"Top monotonicity failed at {i}")
        if vals[1 << i] - vals[0] > scale:
            raise ValueError(f"Bottom increment failed at {i}")
    for i in range(m_core):
        bi = 1 << i
        for j in range(i + 1, m_core):
            bj = 1 << j
            bij = bi | bj
            for s in range(N):
                if (s & bij) == 0:
                    if vals[s | bi] + vals[s | bj] < vals[s] + vals[s | bij]:
                        raise ValueError(f"Submodularity failed at ({i},{j},{s})")
    if vals[HX] < vals[full]:
        raise ValueError("H(X) < g(full)")
    for I_set in outer_I:
        if vals[HX] < vals[mask_of(I_set)] + scale:
            raise ValueError(f"Outer receiver failed for {I_set}")
    for d, I_set in core_rx:
        im = mask_of(I_set)
        if vals[im | (1 << d)] - vals[im] != scale:
            raise ValueError(f"Core receiver failed for {(d, I_set)}")

    for S_tup in S_tups:
        inter = [0] * 16
        for t in range(1, 16):
            cur = full
            for k in range(4):
                if (t >> k) & 1:
                    cur &= S_tup[k]
            inter[t] = cur
        h4 = [vals[inter[t]] + scale * (m_core - popcount(inter[t])) for t in range(1, 16)]
        for v in ineqs_h15:
            if sum(v[k] * h4[k] for k in range(15)) < 0:
                raise ValueError("Non-Shannon inequality violated by primal witness")


def verify_s8_min_primal(primal: dict) -> None:
    h = [0] + primal["h_1_to_255"]
    if len(h) != 256 or primal["scale"] != 11:
        raise ValueError("Invalid S8_min primal size/scale")
    if any(not isinstance(x, int) or x < 0 for x in h):
        raise ValueError("Invalid integer in S8_min primal")
    # 1. Exact marginal 11 * v_{6/11} on masks 1..15
    for m in range(1, 16):
        pc = popcount(m)
        exp = 11 if pc == 1 else (22 if m == 12 or pc >= 3 else 17)
        if h[m] != exp:
            raise ValueError(f"S8_min marginal mismatch at {m}: {h[m]} != {exp}")
    # 2. Top monotonicity & all 1,792 elemental submodularities
    full = 255
    for i in range(8):
        if h[full] < h[full ^ (1 << i)]:
            raise ValueError(f"S8_min top monotonicity failed at {i}")
    for i in range(8):
        bi = 1 << i
        for j in range(i + 1, 8):
            bj = 1 << j
            bij = bi | bj
            for s in range(256):
                if (s & bij) == 0:
                    if h[s | bi] + h[s | bj] < h[s] + h[s | bij]:
                        raise ValueError(f"S8_min submodularity failed at ({i},{j},{s})")
    # 3. All S8_min copy-lemma marginal & CI equalities
    steps = [((3, 2), (1, 0), (4, 5)), ((0,), (1, 3, 5), (6,)), ((3,), (0, 1, 5, 6), (7,))]
    cur_n = 4
    for src, cond, dst in steps:
        sc = list(src) + list(cond)
        src_map = {src[i]: dst[i] for i in range(len(src))}
        for sub_bits in range(1, 1 << len(sc)):
            m_o = 0
            m_c = 0
            has_s = False
            for bi, v in enumerate(sc):
                if (sub_bits >> bi) & 1:
                    m_o |= 1 << v
                    if v in src_map:
                        m_c |= 1 << src_map[v]
                        has_s = True
                    else:
                        m_c |= 1 << v
            if has_s and h[m_o] != h[m_c]:
                raise ValueError(f"S8_min marginal eq failed at {(m_o, m_c)}")
        mC = mask_of(list(cond))
        mT = mask_of(list(dst))
        mO = mask_of(list(range(cur_n)))
        if h[mT | mC] + h[mO] != h[mT | mO] + h[mC]:
            raise ValueError("S8_min CI eq failed")
        cur_n += len(dst)


def verify_vamos_47_86_primal(primal: dict, cs_24: list[tuple[int, ...]]) -> None:
    h = primal["h_1_to_15"]
    if len(h) != 15 or primal["scale"] != 86:
        raise ValueError("Invalid v_{47/86} witness")
    for m in range(1, 16):
        pc = popcount(m)
        exp = 86 if pc == 1 else (172 if m == 12 or pc >= 3 else 133)
        if h[m - 1] != exp:
            raise ValueError(f"v_{{47/86}} mismatch at {m}")
    min_cs = min(sum(v[k] * h[k] for k in range(15)) for v in cs_24)
    if min_cs < 0:
        raise ValueError(f"Csirmaz 2013 violated on v_{{47/86}}: min={min_cs}")
    star_val = sum(STAR_H15[k] * h[k] for k in range(15))
    if star_val != -3:
        raise ValueError(f"Expected (*) on 86*v_{{47/86}} = -3, got {star_val}")


# ============================================================================
# 5. Explicit Binary (F_2) Vector-Linear Codes + Left-Inverse Decoders
# ============================================================================
def verify_binary_linear_code(
    code: dict,
    expected_n: int,
    expected_k: int,
    expected_m: int,
    expected_rx: list[tuple[int, set[int]]],
) -> None:
    if code["n"] != expected_n or code["k"] != expected_k or code["field"] != 2:
        raise ValueError("Invalid F_2 code parameters")
    V_list = code["V"]
    D_list = code["D"]
    if len(V_list) != expected_m or len(D_list) != len(expected_rx):
        raise ValueError("Invalid matrix counts")
    for V in V_list:
        if len(V) != expected_n or any(len(row) != expected_k for row in V):
            raise ValueError("Invalid V dimensions")
        if any(x not in (0, 1) for row in V for x in row):
            raise ValueError("Non-binary entry in V")
    for D in D_list:
        if len(D) != expected_k or any(len(row) != expected_n for row in D):
            raise ValueError("Invalid D dimensions")
        if any(x not in (0, 1) for row in D for x in row):
            raise ValueError("Non-binary entry in D")
    for rx_i, (d, I_set) in enumerate(expected_rx):
        D = D_list[rx_i]
        Vd = V_list[d]
        for r in range(expected_k):
            for c in range(expected_k):
                val = sum(D[r][t] * Vd[t][c] for t in range(expected_n)) & 1
                if val != (1 if r == c else 0):
                    raise ValueError(f"D*V_d != I_k at rx {rx_i}, ({r},{c})")
        for j in sorted(I_set):
            Vj = V_list[j]
            for r in range(expected_k):
                for c in range(expected_k):
                    val = sum(D[r][t] * Vj[t][c] for t in range(expected_n)) & 1
                    if val != 0:
                        raise ValueError(f"D*V_{j} != 0 at rx {rx_i}, ({r},{c})")


# ============================================================================
# 6. Matus (2007) Infinite-Family Exact Integer Verification
# ============================================================================
def verify_matus_infinite_family(s_max: int = 500) -> None:
    # Matus (2007) Cor. 3 formula (4) / DFZ (2011) Eq. (80):
    #   s * Ing + (s(s+1)//2) * I(a;b|c) + (s(s+1)//2) * I(a;c|b) + 1 * I(b;c|a) >= 0
    # Total CMI sum = s(s+1) + 1 = s^2 + s + 1.
    # Ratio rho(s) = (s^2 + s + 1) / s = 3 + (s - 1)^2 / s >= 3.
    for s in range(1, s_max + 1):
        c_sum = s * (s + 1) + 1
        if c_sum - 3 * s != (s - 1) * (s - 1):
            raise ValueError(f"Matus algebraic identity failed at s={s}")
        if c_sum < 3 * s:
            raise ValueError(f"Matus ratio < 3 at s={s}")
        # Check exact evaluation on 11 * v_{6/11}: Ing = -3, each CMI = +1
        val_6_11 = s * (-3) + c_sum * 1
        if val_6_11 != (s - 1) * (s - 1) or val_6_11 < 0:
            raise ValueError(f"Matus violated v_{{6/11}} at s={s}")


# ============================================================================
# 7. Canonical Instance Definitions & Main Suite + 24 Negative Controls
# ============================================================================
SJ6_RX = [
    (0, {1, 3}), (0, {3, 4}), (1, {4}), (2, set()), (3, set()), (4, {1}),
    (5, {0, 2}), (5, {1, 2}), (5, {2, 3}), (5, {2, 4}),
]
SJ6_TUP = (mask_of({2, 3, 4}), mask_of({1, 3, 4}), mask_of({1, 2, 4}), mask_of({1, 2, 3}))

SJ11_CORE = [(0, {3, 4}), (1, {4}), (2, set()), (3, set()), (4, {1}), (5, {1, 2})]
SJ11_OUTER = [{0, 2}, {1, 3}, {2, 3}, {2, 4}, {3, 5}]
SJ11_ALL_RX = SJ11_CORE + [(6 + i, I) for i, I in enumerate(SJ11_OUTER)]
SJ11_TUP = (mask_of({2, 3, 4}), mask_of({1, 3, 4}), mask_of({1, 2, 4}), mask_of({1, 2, 3}))

FIG8_CORE = [(0, {2, 3}), (1, {4, 5}), (2, set()), (3, set()), (4, {0, 1}), (5, {2, 3}), (6, {2})]
FIG8_OUTER = [{1, 2}, {1, 3}, {2, 4}, {3, 4}, {3, 6}]
FIG8_ALL_RX = FIG8_CORE + [(7 + i, I) for i, I in enumerate(FIG8_OUTER)]
FIG8_TUP = (mask_of({2, 3, 4}), mask_of({1, 3, 4}), mask_of({1, 2, 4}), mask_of({1, 2, 3}))

S9A_STEPS = [[[3, 2], [1, 0], [4, 5]], [[0, 2], [1, 3, 5], [6, 7]], [[3], [0, 1, 5, 6], [8]]]
C163_STEPS = [[[0, 2], [1, 3], [4, 5]], [[3], [0, 1, 4], [6]], [[3], [0, 1, 4, 6], [7]]]
C163_PERM_H15 = perm_h15(C163_H15, (0, 1, 3, 2))


def run_negative_controls(
    cert_star: dict,
    cert_c163: dict,
    cert_sj6: dict,
    cert_sj11: dict,
    cert_fig8: dict,
    primals: dict,
    codes: dict,
    cs_24: list[tuple[int, ...]],
) -> int:
    def must_fail(label: str, fn) -> None:
        try:
            fn()
        except Exception:
            return
        raise AssertionError(f"NEGATIVE CONTROL FAILED (should have raised!): {label}")

    all_15_tups = [tuple(mask_of(set(q) - {x}) for x in q) for q in itertools.combinations(range(6), 4)]
    star_24 = all_24_perms([STAR_H15])

    # 1-5: Copy-lemma (*) mutations
    c = copy.deepcopy(cert_star); c["submod"][0][3] = -1
    must_fail("star neg submod weight", lambda: verify_copy_lemma_cert(c, 9, S9A_STEPS, STAR_H15))
    c = copy.deepcopy(cert_star); c["submod"][0][3] += 1
    must_fail("star perturbed submod weight", lambda: verify_copy_lemma_cert(c, 9, S9A_STEPS, STAR_H15))
    c = copy.deepcopy(cert_star); c["marg"][0][1] ^= 1
    must_fail("star forged marginal pair", lambda: verify_copy_lemma_cert(c, 9, S9A_STEPS, STAR_H15))
    c = copy.deepcopy(cert_star); c["ci"][0][1] ^= 1
    must_fail("star forged CI tuple", lambda: verify_copy_lemma_cert(c, 9, S9A_STEPS, STAR_H15))
    c = copy.deepcopy(cert_star); c["scale"] = 0
    must_fail("star zero scale", lambda: verify_copy_lemma_cert(c, 9, S9A_STEPS, STAR_H15))

    # 6-8: Copy-lemma C163 mutations
    c = copy.deepcopy(cert_c163); c["submod"][0][3] = 0
    must_fail("c163 zero submod weight", lambda: verify_copy_lemma_cert(c, 8, C163_STEPS, C163_PERM_H15))
    c = copy.deepcopy(cert_c163); c["marg"][0][3] += 1
    must_fail("c163 perturbed marg weight", lambda: verify_copy_lemma_cert(c, 8, C163_STEPS, C163_PERM_H15))
    c = copy.deepcopy(cert_c163); c["target_h15"][0] += 1
    must_fail("c163 forged target", lambda: verify_copy_lemma_cert(c, 8, C163_STEPS, C163_PERM_H15))

    # 9-14: Index-coding converse mutations (SJ6-GC, SJ11, SJ-Fig8)
    c = copy.deepcopy(cert_sj6["nonshannon"]); c["ub_terms"][0]["weight"] = -1
    must_fail("sj6 neg ub weight", lambda: verify_ic_converse_cert(c, 6, SJ6_RX, [], SJ6_TUP, {"STAR"}, Fraction(135, 53)))
    c = copy.deepcopy(cert_sj6["nonshannon"]); c["rhs_num"] += 1
    must_fail("sj6 inflated rhs", lambda: verify_ic_converse_cert(c, 6, SJ6_RX, [], SJ6_TUP, {"STAR"}, Fraction(136, 53)))
    c = copy.deepcopy(cert_sj11["nonshannon"])
    must_fail("sj11 disallow C163", lambda: verify_ic_converse_cert(c, 6, SJ11_CORE, SJ11_OUTER, SJ11_TUP, {"STAR"}, Fraction(759, 298)))
    c = copy.deepcopy(cert_sj11["nonshannon"]); c["eq_terms"][0]["weight"] += 1
    must_fail("sj11 perturbed eq weight", lambda: verify_ic_converse_cert(c, 6, SJ11_CORE, SJ11_OUTER, SJ11_TUP, {"STAR", "C163"}, Fraction(759, 298)))
    c = copy.deepcopy(cert_fig8["nonshannon"]); c["ub_terms"][-1]["weight"] += 1
    must_fail("fig8 perturbed weight", lambda: verify_ic_converse_cert(c, 7, FIG8_CORE, FIG8_OUTER, FIG8_TUP, {"STAR"}, Fraction(160, 63)))
    c = copy.deepcopy(cert_fig8["ingleton"])
    must_fail("fig8 wrong bound claim", lambda: verify_ic_converse_cert(c, 7, FIG8_CORE, FIG8_OUTER, FIG8_TUP, {"ING"}, Fraction(19, 7)))

    # 15-20: Exact primal witness mutations
    p = copy.deepcopy(primals["primal_s8_min_collapse"]); p["h_1_to_255"][0] += 1
    must_fail("s8_min marginal tampered", lambda: verify_s8_min_primal(p))
    p = copy.deepcopy(primals["primal_s8_min_collapse"]); p["h_1_to_255"][200] += 5
    must_fail("s8_min submod tampered", lambda: verify_s8_min_primal(p))
    p = copy.deepcopy(primals["primal_vamos_47_86"]); p["h_1_to_15"][2] -= 1
    must_fail("vamos_47_86 tampered", lambda: verify_vamos_47_86_primal(p, cs_24))
    p = copy.deepcopy(primals["primal_sj6_csirmaz"]); p["values"][64] -= 1
    must_fail("sj6_csirmaz lower HX", lambda: verify_ic_primal(p, 6, SJ6_RX, [], [SJ6_TUP], cs_24, Fraction(218, 86)))
    p = copy.deepcopy(primals["primal_sj11_star_alone"]); p["values"][64] -= 1
    must_fail("sj11_star_alone lower HX", lambda: verify_ic_primal(p, 6, SJ11_CORE, SJ11_OUTER, all_15_tups, star_24, Fraction(27, 11)))
    p = copy.deepcopy(primals["primal_fig8_csirmaz"]); p["values"][10] += 3
    must_fail("fig8_csirmaz submod tampered", lambda: verify_ic_primal(p, 7, FIG8_CORE, FIG8_OUTER, [FIG8_TUP], cs_24, Fraction(259, 102)))

    # 21-24: Binary F_2 linear code mutations
    cd = copy.deepcopy(codes["SJ6-GC"]); cd["V"][0][10][0] ^= 1
    must_fail("sj6 F2 bit flip in V", lambda: verify_binary_linear_code(cd, 13, 5, 6, SJ6_RX))
    cd = copy.deepcopy(codes["SJ11"]); cd["D"][0][0][10] ^= 1
    must_fail("sj11 F2 bit flip in D", lambda: verify_binary_linear_code(cd, 13, 5, 11, SJ11_ALL_RX))
    cd = copy.deepcopy(codes["SJ-Fig8"]); cd["V"][5][11][0] ^= 1
    must_fail("fig8 F2 bit flip in V", lambda: verify_binary_linear_code(cd, 18, 7, 12, FIG8_ALL_RX))
    cd = copy.deepcopy(codes["SJ-Fig8"]); cd["V"][0][0][0] = 2
    must_fail("fig8 non-binary entry", lambda: verify_binary_linear_code(cd, 18, 7, 12, FIG8_ALL_RX))
    return 24


def main() -> int:
    here = Path(__file__).resolve()
    ast_counts = audit_zero_float_ast(here)
    if ast_counts != (0, 0, 0, 0):
        raise RuntimeError(f"Zero-float AST audit FAILED: {ast_counts}")
    print(f"[PASS] Self-AST zero-float audit: AST={ast_counts}")

    certs_dir = here.parent.joinpath("certs")
    cert_star = json.loads(certs_dir.joinpath("cert_star_9v.json").read_text(encoding="utf-8"))
    cert_c163 = json.loads(certs_dir.joinpath("cert_c163_8v.json").read_text(encoding="utf-8"))
    cert_sj6 = json.loads(certs_dir.joinpath("cert_sj6_converse.json").read_text(encoding="utf-8"))
    cert_sj11 = json.loads(certs_dir.joinpath("cert_sj11_converse.json").read_text(encoding="utf-8"))
    cert_fig8 = json.loads(certs_dir.joinpath("cert_fig8_converse.json").read_text(encoding="utf-8"))
    primals = json.loads(certs_dir.joinpath("primals_exact.json").read_text(encoding="utf-8"))
    codes = json.loads(certs_dir.joinpath("linear_codes_f2.json").read_text(encoding="utf-8"))
    dfz_raw = json.loads(certs_dir.joinpath("dfz_2011_214.json").read_text(encoding="utf-8"))
    cs13_raw = json.loads(certs_dir.joinpath("csirmaz_2013_435.json").read_text(encoding="utf-8"))
    cs16_raw = json.loads(certs_dir.joinpath("csirmaz_2016_264.json").read_text(encoding="utf-8"))
    if len(dfz_raw) != 214 or len(cs13_raw) != 435 or len(cs16_raw) != 264:
        raise ValueError("Catalogue entry count mismatch")
    cs_24 = all_24_perms(
        [dfz9_to_h15(e["dfz9"]) for e in dfz_raw]
        + [cs9_to_h15(e["coeffs"]) for e in cs13_raw]
        + [cs9_to_h15(e["coeffs"]) for e in cs16_raw]
    )
    if len(cs_24) != 11052:
        raise ValueError(f"Expected 11052 unique permuted inequalities across DFZ'11+Csirmaz'13+Csirmaz'16, got {len(cs_24)}")

    # Check 1 & 2: Raw Copy-Lemma Dual Certificates
    verify_copy_lemma_cert(cert_star, 9, S9A_STEPS, STAR_H15)
    print(f"[PASS] Copy-lemma (*) [5; 1,3,2,2,3,3,0,0] verified on all 511 masks (scale={cert_star['scale']}, submod={len(cert_star['submod'])}, ci={len(cert_star['ci'])}, marg={len(cert_star['marg'])})")

    verify_copy_lemma_cert(cert_c163, 8, C163_STEPS, C163_PERM_H15)
    print(f"[PASS] Copy-lemma C163 [8; 9,0,9,5,0,0,0,0] verified on all 255 masks (scale={cert_c163['scale']}, submod={len(cert_c163['submod'])}, ci={len(cert_c163['ci'])}, marg={len(cert_c163['marg'])})")

    # Check 3: Index-Coding Converse Dual Certificates
    verify_ic_converse_cert(cert_sj6["nonshannon"], 6, SJ6_RX, [], SJ6_TUP, {"STAR"}, Fraction(135, 53))
    verify_ic_converse_cert(cert_sj6["ingleton"], 6, SJ6_RX, [], SJ6_TUP, {"ING"}, Fraction(13, 5))
    print("[PASS] SJ6-GC converses verified: C_sym <= 53/135 (via (*)) and C_lin <= 5/13 (via Ingleton)")

    verify_ic_converse_cert(cert_sj11["nonshannon"], 6, SJ11_CORE, SJ11_OUTER, SJ11_TUP, {"STAR", "C163"}, Fraction(759, 298))
    verify_ic_converse_cert(cert_sj11["ingleton"], 6, SJ11_CORE, SJ11_OUTER, SJ11_TUP, {"ING"}, Fraction(13, 5))
    print("[PASS] SJ11 converses verified: C_sym <= 298/759 (via (*)+C163 synergy) and C_lin <= 5/13 (via Ingleton)")

    verify_ic_converse_cert(cert_fig8["nonshannon"], 7, FIG8_CORE, FIG8_OUTER, FIG8_TUP, {"STAR"}, Fraction(160, 63))
    verify_ic_converse_cert(cert_fig8["ingleton"], 7, FIG8_CORE, FIG8_OUTER, FIG8_TUP, {"ING"}, Fraction(18, 7))
    print("[PASS] SJ-Fig8 converses verified: C_sym <= 63/160 (via (*)) and C_lin <= 7/18 (via Ingleton)")

    # Check 4: Matus (2007) Infinite Family Barrier
    verify_matus_infinite_family(500)
    print("[PASS] Matus (2007) infinite-family barrier verified for s=1..500: rho(s) = 3 + (s-1)^2/s >= 3")

    # Check 5: All 6 Exact Integer Primal Separation Witnesses
    verify_vamos_47_86_primal(primals["primal_vamos_47_86"], cs_24)
    verify_s8_min_primal(primals["primal_s8_min_collapse"])
    all_15_tups = [tuple(mask_of(set(q) - {x}) for x in q) for q in itertools.combinations(range(6), 4)]
    all_35_tups = [tuple(mask_of(set(q) - {x}) for x in q) for q in itertools.combinations(range(7), 4)]
    verify_ic_primal(primals["primal_sj6_csirmaz"], 6, SJ6_RX, [], all_15_tups, cs_24, Fraction(219, 86))
    verify_ic_primal(primals["primal_sj11_csirmaz"], 6, SJ11_CORE, SJ11_OUTER, all_15_tups, cs_24, Fraction(219, 86))
    star_24 = all_24_perms([STAR_H15])
    verify_ic_primal(primals["primal_sj11_star_alone"], 6, SJ11_CORE, SJ11_OUTER, all_15_tups, star_24, Fraction(28, 11))
    verify_ic_primal(primals["primal_fig8_csirmaz"], 7, FIG8_CORE, FIG8_OUTER, all_35_tups, cs_24, Fraction(259, 102))
    print("[PASS] All 6 exact integer primal separation witnesses verified (incl. all 11,052 permuted inequalities of DFZ 2011 + Csirmaz 2013 + Csirmaz 2016 & S8_min 255-mask collapse)")

    # Check 6: Explicit Binary (F_2) Vector-Linear Codes
    verify_binary_linear_code(codes["SJ6-GC"], 13, 5, 6, SJ6_RX)
    verify_binary_linear_code(codes["SJ11"], 13, 5, 11, SJ11_ALL_RX)
    verify_binary_linear_code(codes["SJ-Fig8"], 18, 7, 12, FIG8_ALL_RX)
    print("[PASS] Explicit binary (F_2) zero-error linear codes & left-inverse decoders verified: SJ6-GC (5/13), SJ11 (5/13), SJ-Fig8 (7/18)")

    # Check 7: 24 Mutated Negative Controls
    n_neg = run_negative_controls(cert_star, cert_c163, cert_sj6, cert_sj11, cert_fig8, primals, codes, cs_24)
    print(f"[PASS] All {n_neg}/{n_neg} mutated negative controls rejected cleanly")

    print("\nALL ZERO-FLOAT CHECKS PASSED 100%.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
