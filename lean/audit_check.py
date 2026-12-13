#!/usr/bin/env python3
"""Fail-closed Lean 4.36.0 axiom and source-hygiene checker."""
import re
import subprocess
import sys
from pathlib import Path

LEAN_DIR = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_THEOREMS = [
    "NonShannonIndexCoding.star_from_copy_lemma",
    "NonShannonIndexCoding.c163_from_copy_lemma",
    "NonShannonIndexCoding.vamos_ray_star_bound",
    "NonShannonIndexCoding.sj6_gc_nonshannon_converse",
    "NonShannonIndexCoding.sj6_gc_linear_converse",
    "NonShannonIndexCoding.sj11_nonshannon_converse",
    "NonShannonIndexCoding.sj11_linear_converse",
    "NonShannonIndexCoding.fig8_nonshannon_converse",
    "NonShannonIndexCoding.fig8_linear_converse",
    "NonShannonIndexCoding.sj6_gc_f2_achievability",
    "NonShannonIndexCoding.sj11_f2_achievability",
    "NonShannonIndexCoding.fig8_f2_achievability",
    "NonShannonIndexCoding.matus_infinite_family_barrier",
    "NonShannonIndexCoding.vamos_47_86_separates_all_three_catalogues",
    "NonShannonIndexCoding.s8_min_catalytic_collapse",
    "NonShannonIndexCoding.sj11_star_alone_barrier",
]
FORBIDDEN_PATTERNS = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\bnative_decide\b", "native_decide"),
    (r"(?m)^\s*axiom\b", "custom axiom"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bimplemented_by\b", "implemented_by"),
]

def strip_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src = re.sub(r"--[^\n]*", "", src)
    return src

def main() -> int:
    lean_files = sorted(LEAN_DIR.rglob("*.lean"))
    lean_files = [p for p in lean_files if ".lake" not in p.parts]
    assert lean_files, "No .lean files found"
    for p in lean_files:
        clean = strip_comments(p.read_text(encoding="utf-8"))
        for pat, label in FORBIDDEN_PATTERNS:
            if re.search(pat, clean):
                raise RuntimeError(f"Forbidden token '{label}' found in {p}")
    print(f"[PASS] Source hygiene clean across {len(lean_files)} Lean files (0 sorry, 0 native_decide, 0 custom axioms)")

    out = subprocess.check_output(["lake", "env", "lean", "AuditAxioms.lean"], cwd=LEAN_DIR, text=True)
    found = {}
    for line in out.splitlines():
        m = re.match(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line.strip())
        if m:
            thm = m.group(1)
            axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
            found[thm] = axs
        elif "does not depend on any axioms" in line:
            m2 = re.match(r"'([^']+)' does not depend on any axioms", line.strip())
            if m2:
                found[m2.group(1)] = set()

    for thm in EXPECTED_THEOREMS:
        if thm not in found:
            raise RuntimeError(f"Missing theorem in AuditAxioms output: {thm}")
        bad = found[thm] - ALLOWED_AXIOMS
        if bad:
            raise RuntimeError(f"Theorem {thm} uses disallowed axioms: {bad}")
    print(f"[PASS] All {len(EXPECTED_THEOREMS)}/{len(EXPECTED_THEOREMS)} Lean 4.36.0 theorems depend ONLY on standard axioms {sorted(ALLOWED_AXIOMS)}")
    return 0

if __name__ == "__main__":
    sys.exit(main())
