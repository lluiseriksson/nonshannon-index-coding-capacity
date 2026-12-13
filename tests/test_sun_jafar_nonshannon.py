#!/usr/bin/env python3
"""Layer 1b: pytest -W error + SymPy exact checks + cross-consistency across certs, Lean, and paper/main.tex."""
import json
import subprocess
import sys
from pathlib import Path
import sympy as sp

ROOT = Path(__file__).resolve().parent.parent
CERTS = ROOT / "certs"
LEAN = ROOT / "lean"
PAPER = ROOT / "paper" / "main.tex"


def test_zero_float_verifier_passes():
    res = subprocess.run([sys.executable, str(ROOT / "verify_zero_float.py")], capture_output=True, text=True, check=True)
    assert "AST=(0, 0, 0, 0)" in res.stdout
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
    # Check SJ6-GC formula C = 1 / (2 + alpha)
    assert sp.Rational(1, 2 + sp.Rational(29, 53)) == sp.Rational(53, 135)
    assert sp.Rational(1, 2 + sp.Rational(47, 86)) == sp.Rational(86, 219)
    assert sp.Rational(1, 2 + sp.Rational(6, 11)) == sp.Rational(11, 28)
    assert sp.Rational(1, 2 + sp.Rational(3, 5)) == sp.Rational(5, 13)


def test_sympy_matus_infinite_family():
    s = sp.Symbol("s", integer=True, positive=True)
    poly = sp.expand(s * (s + 1) + 1 - 3 * s)
    assert sp.factor(poly) == (s - 1) ** 2
    assert sp.factor(s * (-3) + (s * s + s + 1) * 1) == (s - 1) ** 2


def test_sympy_strict_ordering_all_three_benchmarks():
    assert sp.Rational(5, 13) < sp.Rational(53, 135) < sp.Rational(86, 219) < sp.Rational(11, 28) < sp.Rational(2, 5)
    assert sp.Rational(5, 13) < sp.Rational(298, 759) < sp.Rational(86, 219) < sp.Rational(97, 247) < sp.Rational(11, 28) < sp.Rational(2, 5)
    assert sp.Rational(7, 18) < sp.Rational(63, 160) < sp.Rational(102, 259) < sp.Rational(13, 33) < sp.Rational(2, 5)


def test_cross_consistency_certs_lean_and_paper():
    tex = PAPER.read_text(encoding="utf-8")
    for token in ["53/135", "298/759", "63/160", "29/53", "47/86", "86/219", "102/259", "5/13", "7/18", "14/5", "23/8"]:
        assert token in tex, f"Missing exact bound {token} in paper/main.tex"
    # Verify no Unicode em-dash in public title or abstract
    head = tex.split("\\section{Introduction}")[0]
    assert "\u2014" not in head, "Unicode em-dash found in title/abstract"

    # Verify JSON certificates match exact scales reported in paper & Lean
    c_star = json.loads((CERTS / "cert_star_9v.json").read_text())
    assert c_star["scale"] == 2 and len(c_star["submod"]) == 107 and len(c_star["ci"]) == 3 and len(c_star["marg"]) == 32
    c_c163 = json.loads((CERTS / "cert_c163_8v.json").read_text())
    assert c_c163["scale"] == 2 and len(c_c163["submod"]) == 83 and len(c_c163["ci"]) == 3 and len(c_c163["marg"]) == 25
    c_sj6 = json.loads((CERTS / "cert_sj6_converse.json").read_text())
    assert c_sj6["nonshannon"]["scale"] == 53 and c_sj6["nonshannon"]["rhs_num"] == 135
    c_sj11 = json.loads((CERTS / "cert_sj11_converse.json").read_text())
    assert sp.Rational(c_sj11["nonshannon"]["scale"], c_sj11["nonshannon"]["rhs_num"]) == sp.Rational(298, 759)
    c_fig8 = json.loads((CERTS / "cert_fig8_converse.json").read_text())
    assert c_fig8["nonshannon"]["scale"] == 63 and c_fig8["nonshannon"]["rhs_num"] == 160

    # Verify Lean AuditAxioms mentions all 16 theorems
    audit_src = (LEAN / "AuditAxioms.lean").read_text(encoding="utf-8")
    assert audit_src.count("#print axioms") == 16
