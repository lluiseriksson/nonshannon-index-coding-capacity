# Non-Shannon Index Coding Capacity (`SJ6-GC`, `SJ11`, `SJ-Fig8`)

Machine-certified non-Shannon outer bounds, catalogue separation proofs, catalytic auxiliary-variable collapse, and explicit binary ($\mathbb{F}_2$) vector-linear achievability codes for the three Sun--Jafar (2015) index-coding benchmarks, including the two featured Capacity Atlas (2026) open problems **`SJ6-GC`** and **`SJ11`**.

## Key Results

| Benchmark | Shannon | ZY / Matus ($s\ge 1$) | All 3 Catalogues (913 entries / 11,052 perms) | **This Work** | Linear ($\mathbb{F}_2$) |
| :--- | :---: | :---: | :---: | :---: | :---: |
| Vamos ray $v_\alpha$ ($\alpha \ge$) | `1/2` | `6/11` | `47/86` | **`29/53`** | `3/5` |
| Ratio $\rho = (\sum c_j)/k$ ($\le$) | $\infty$ | `3` | `23/8` | **`14/5`** | `0` |
| **`SJ6-GC`** ($C_{\mathrm{sym}} \le$) | `2/5` | `11/28` | `86/219` | **`53/135`** | **`5/13`** |
| **`SJ11`** ($C_{\mathrm{sym}} \le$) | `2/5` | `11/28` | `86/219` | **`298/759`** | **`5/13`** |
| **`SJ-Fig8`** ($C_{\mathrm{sym}} \le$) | `2/5` | `13/33` | `102/259` | **`63/160`** | **`7/18`** |

- **New 4-variable inequality `(*)`:** `[5; 1, 3, 2, 2, 3, 3, 0, 0]` (`rho = 14/5 = 2.80`), proved from the 9-variable copy program `S9A` (`scale=2`, `107` elemental submodularities, `3` CIs, `32` copy marginals) and strictly separating all `11,052` permuted inequalities of DFZ (2011, 214), Csirmaz (2013, 435), and Csirmaz (2016, 264) as well as all $s \ge 1$ of Matus's (2007) first infinite family on $v_\alpha$.
- **Catalytic auxiliary-variable collapse:** deleting the single unconditioned variable $C''$ from `S9A` yields `S8_min`, whose optimal bound on $v_\alpha$ collapses from `29/53` back to `6/11`, witnessed by an exact 255-integer polymatroid satisfying all 8 top monotonicities and all 1,792 elemental submodularities.
- **Strict two-block synergy on `SJ11`:** `(*)` alone on all 15 core quads stops at `11/28` (65-integer witness); all `11,052` catalogue inequalities on $Y_{\mathrm{core}}$ stop at `86/219`; coupling `(*) + C163` yields `298/759`.
- **Binary ($\mathbb{F}_2$) achievability:** explicit `13x5` (`SJ6-GC`, `SJ11`) and `18x7` (`SJ-Fig8`) binary precoding matrices and 33 exact left-inverse decoders over $\mathbb{F}_2$.
- **Valid for randomized encoders:** all six converse certificates keep $g(\emptyset) = H(X \mid W_M) \ge 0$ free with strictly positive dual weights.

## Four-Layer Verification

```bash
# Layer 1a: Stdlib-only zero-float exact rational verifier (AST=(0,0,0,0) + 24/24 negative controls)
python3 verify_zero_float.py

# Layer 1b: Pytest + SymPy cross-consistency suite
pytest -W error tests/test_sun_jafar_nonshannon.py

# Layer 2: Pure-Init Lean 4.36.0 algebraic formalization (0 external deps, 0 sorry, 0 native_decide, 16 audited theorems)
cd lean && lake build && python3 audit_check.py

# Layer 3: Independent unsymmetrized HiGHS LP sanity cross-check (64-mask SJ6-GC & 2048-mask SJ11)
python3 scripts/verify_explicit_unsymmetrized.py
```

## License

MIT License (see `LICENSE`).
