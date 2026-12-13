#!/usr/bin/env python3
"""Layer 1b: pytest -W error + SymPy exact checks + cross-consistency across certs, Lean, and paper/main.tex."""
import json
import subprocess
import sys
from itertools import permutations
from pathlib import Path
import sympy as sp

ROOT = Path(__file__).resolve().parent.parent
CERTS = ROOT / "certs"
LEAN = ROOT / "lean"
PAPER = ROOT / "paper" / "main.tex"
sys.path.insert(0, str(ROOT))
import verify_zero_float as vzf


def test_zero_float_verifier_passes():
    res = subprocess.run([sys.executable, str(ROOT / "verify_zero_float.py")], capture_output=True, text=True, check=True)
    assert "AST=(0, 0, 0, 0)" in res.stdout
    assert "11,052 permuted inequalities of DFZ 2011 + Csirmaz 2013 + Csirmaz 2016" in res.stdout
    assert "All 24/24 mutated negative controls rejected cleanly" in res.stdout
    assert "ALL ZERO-FLOAT CHECKS PASSED 100%." in res.stdout


def test_sympy_star_and_vamos_ray():
    a = sp.Symbol("alpha")
    ing = 5 * a - 3
    cmi = 2 * a - 1
    star_expr = sp.simplify(5 * ing + (1 + 3 + 2 + 2 + 3 + 3) * cmi)
    assert star_expr == 53 * a - 29
    assert sp.solve(star_expr, a) == [sp.Rational(29, 53)]
    c163_expr = sp.simplify(8 * ing + (9 + 9 + 5) * cmi)
    assert c163_expr == 86 * a - 47
    assert sp.solve(c163_expr, a) == [sp.Rational(47, 86)]
    assert sp.Rational(1, 2 + sp.Rational(29, 53)) == sp.Rational(53, 135)
    assert sp.Rational(1, 2 + sp.Rational(47, 86)) == sp.Rational(86, 219)
    assert sp.Rational(1, 2 + sp.Rational(6, 11)) == sp.Rational(11, 28)
    assert sp.Rational(1, 2 + sp.Rational(3, 5)) == sp.Rational(5, 13)


def test_sympy_matus_infinite_family():
    s = sp.Symbol("s", integer=True, positive=True)
    poly = sp.expand(s * (s + 1) + 1 - 3 * s)
    assert sp.factor(poly) == (s - 1) ** 2
    assert sp.factor(s * (-3) + (s * s + s + 1) * 1) == (s - 1) ** 2


def test_all_three_catalogues_and_matus_on_sj_primals():
    dfz = json.loads((CERTS / "dfz_2011_214.json").read_text(encoding="utf-8"))
    cs13 = json.loads((CERTS / "csirmaz_2013_435.json").read_text(encoding="utf-8"))
    cs16 = json.loads((CERTS / "csirmaz_2016_264.json").read_text(encoding="utf-8"))
    assert len(dfz) == 214 and len(cs13) == 435 and len(cs16) == 264
    all_perms = vzf.all_24_perms(
        [vzf.dfz9_to_h15(e["dfz9"]) for e in dfz]
        + [vzf.cs9_to_h15(e["coeffs"]) for e in cs13]
        + [vzf.cs9_to_h15(e["coeffs"]) for e in cs16]
    )
    assert len(all_perms) == 11052

    primals = json.loads((CERTS / "primals_exact.json").read_text(encoding="utf-8"))
    ing_v = vzf.ING_H15
    c1_v = vzf.cmi4(1, 2, 4)
    c2_v = vzf.cmi4(1, 4, 2)
    c3_v = vzf.cmi4(2, 4, 1)
    s_core = [28, 26, 22, 14]
    for key, m_core in [("primal_sj6_csirmaz", 6), ("primal_sj11_csirmaz", 6), ("primal_fig8_csirmaz", 7)]:
        pr = primals[key]
        full = (1 << m_core) - 1
        h15 = []
        for t in range(1, 16):
            inter = full
            for b in range(4):
                if t & (1 << b):
                    inter &= s_core[b]
            h15.append(pr["values"][inter] + (m_core - bin(inter).count("1")) * pr["scale"])
        for p in permutations(range(4)):
            ing = sum(h15[i] * vzf.perm_h15(ing_v, p)[i] for i in range(15))
            c1 = sum(h15[i] * vzf.perm_h15(c1_v, p)[i] for i in range(15))
            c2 = sum(h15[i] * vzf.perm_h15(c2_v, p)[i] for i in range(15))
            c3 = sum(h15[i] * vzf.perm_h15(c3_v, p)[i] for i in range(15))
            assert c1 >= 0 and c2 >= 0 and c3 >= 0
            assert ing + c1 + c2 + c3 >= 1
            assert ing + 2 * (c1 + c2) >= 9


def test_randomized_encoders_nonneg0_and_s8_monotonicities():
    for fn, exp_ns, exp_ing in [
        ("cert_sj6_converse.json", 53, 5),
        ("cert_sj11_converse.json", 4172, 5),
        ("cert_fig8_converse.json", 63, 7),
    ]:
        d = json.loads((CERTS / fn).read_text(encoding="utf-8"))
        nn_ns = [t["weight"] for t in d["nonshannon"]["ub_terms"] if t["meta"] == ["nonneg", 0]]
        nn_ing = [t["weight"] for t in d["ingleton"]["ub_terms"] if t["meta"] == ["nonneg", 0]]
        assert nn_ns == [exp_ns] and nn_ing == [exp_ing]

    primals = json.loads((CERTS / "primals_exact.json").read_text(encoding="utf-8"))
    h_s8 = [0] + primals["primal_s8_min_collapse"]["h_1_to_255"]
    slacks = [h_s8[255] - h_s8[255 ^ (1 << i)] for i in range(8)]
    assert slacks == [0, 0, 0, 0, 0, 0, 4, 4]


def test_sympy_strict_ordering_all_three_benchmarks():
    assert sp.Rational(5, 13) < sp.Rational(53, 135) < sp.Rational(86, 219) < sp.Rational(11, 28) < sp.Rational(2, 5)
    assert sp.Rational(5, 13) < sp.Rational(298, 759) < sp.Rational(86, 219) < sp.Rational(97, 247) < sp.Rational(11, 28) < sp.Rational(2, 5)
    assert sp.Rational(7, 18) < sp.Rational(63, 160) < sp.Rational(102, 259) < sp.Rational(13, 33) < sp.Rational(2, 5)


def test_cross_consistency_certs_lean_and_paper():
    tex = PAPER.read_text(encoding="utf-8")
    for token in ["53/135", "298/759", "63/160", "29/53", "47/86", "86/219", "102/259", "5/13", "7/18", "14/5", "23/8", "11{,}052", "913"]:
        assert token in tex, f"Missing exact bound {token} in paper/main.tex"
    head = tex.split(r"\section{Introduction}")[0]
    assert "—" not in head, "Unicode em-dash found in title/abstract"
    assert "vamos_47_86_separates_all_three_catalogues" in tex

    c_star = json.loads((CERTS / "cert_star_9v.json").read_text(encoding="utf-8"))
    assert c_star["scale"] == 2 and len(c_star["submod"]) == 107 and len(c_star["ci"]) == 3 and len(c_star["marg"]) == 32
    c_c163 = json.loads((CERTS / "cert_c163_8v.json").read_text(encoding="utf-8"))
    assert c_c163["scale"] == 2 and len(c_c163["submod"]) == 83 and len(c_c163["ci"]) == 3 and len(c_c163["marg"]) == 25
    c_sj6 = json.loads((CERTS / "cert_sj6_converse.json").read_text(encoding="utf-8"))
    assert c_sj6["nonshannon"]["scale"] == 53 and c_sj6["nonshannon"]["rhs_num"] == 135
    c_sj11 = json.loads((CERTS / "cert_sj11_converse.json").read_text(encoding="utf-8"))
    assert sp.Rational(c_sj11["nonshannon"]["scale"], c_sj11["nonshannon"]["rhs_num"]) == sp.Rational(298, 759)
    c_fig8 = json.loads((CERTS / "cert_fig8_converse.json").read_text(encoding="utf-8"))
    assert c_fig8["nonshannon"]["scale"] == 63 and c_fig8["nonshannon"]["rhs_num"] == 160

    audit_src = (LEAN / "AuditAxioms.lean").read_text(encoding="utf-8")
    assert audit_src.count("#print axioms") == 16
    assert "vamos_47_86_separates_all_three_catalogues" in audit_src


def test_ratio_domination_all_core_quads():
    from itertools import combinations
    primals = json.loads((CERTS / "primals_exact.json").read_text(encoding="utf-8"))
    ing_v = vzf.ING_H15
    cmis = [
        vzf.cmi4(1, 2, 4), vzf.cmi4(1, 2, 8), vzf.cmi4(1, 4, 2), vzf.cmi4(2, 4, 1),
        vzf.cmi4(1, 8, 2), vzf.cmi4(2, 8, 1), vzf.cmi4(4, 8, 1), vzf.cmi4(4, 8, 2),
    ]
    for key, m_core in [("primal_sj6_csirmaz", 6), ("primal_sj11_csirmaz", 6), ("primal_fig8_csirmaz", 7)]:
        pr = primals[key]
        vals, sc, full = pr["values"], pr["scale"], (1 << m_core) - 1
        min_slack = 10**9
        for q in combinations(range(m_core), 4):
            s_tup = [sum(1 << x for x in q if x != q[k]) for k in range(4)]
            h15 = []
            for t in range(1, 16):
                inter = full
                for b in range(4):
                    if t & (1 << b):
                        inter &= s_tup[b]
                h15.append(vals[inter] + (m_core - bin(inter).count("1")) * sc)
            for p_perm in permutations(range(4)):
                ing = sum(h15[i] * vzf.perm_h15(ing_v, p_perm)[i] for i in range(15))
                if ing < 0:
                    min_cmi = min(sum(h15[i] * vzf.perm_h15(cm, p_perm)[i] for i in range(15)) for cm in cmis)
                    min_slack = min(min_slack, 23 * min_cmi + 8 * ing)
        assert min_slack == 0
