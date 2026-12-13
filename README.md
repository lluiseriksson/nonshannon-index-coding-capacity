# Non-Shannon Inequality (*), Binary Vector-Linear Codes, and Tighter Capacity Bounds for Sun-Jafar Index Coding

[![CI](https://github.com/lluiseriksson/nonshannon-index-coding-capacity/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/nonshannon-index-coding-capacity/actions/workflows/ci.yml)

Machine-certified non-Shannon capacity converses, catalytic copy-lemma collapse witnesses, and explicit binary ($\mathbb{F}_2$) vector-linear achievability codes for the three canonical Sun-Jafar (2015) index-coding benchmarks (`SJ6-GC`, `SJ11`, and `SJ-Fig8`), two of which are featured open problems in the Capacity Atlas (2026).

## Main Results

| Benchmark | Shannon | ZY / Matúš ($\forall s \ge 1$) | All 435 Csirmaz (2013) | **This Work** | Linear ($\mathbb{F}_2$ exact) |
|---|---:|---:|---:|---:|---:|
| Symmetric Vámos ray $v_\alpha$ ($\alpha \ge$) | $1/2$ | $6/11$ | $47/86$ | **$29/53$** ($\rho = 14/5$) | $3/5$ |
| `SJ6-GC` (6-msg 10-rx groupcast, $C_{\mathrm{sym}} \le$) | $2/5$ | $11/28$ | $86/219$ | **$53/135$** (via $(\star)$) | **$5/13$** (over $\mathbb{F}_2$) |
| `SJ11` (11-msg multiple unicast, $C_{\mathrm{sym}} \le$) | $2/5$ | $11/28$ | $86/219$ | **$298/759$** ($(\star)+\mathrm{C163}$ synergy) | **$5/13$** (over $\mathbb{F}_2$) |
| `SJ-Fig8` (12-msg multiple unicast, $C_{\mathrm{sym}} \le$) | $2/5$ | $13/33$ | $102/259$ | **$63/160$** (via $(\star)$) | **$7/18$** (over $\mathbb{F}_2$) |

- **New 4-variable inequality $(\star)$:** $5\,\mathrm{Ing}(A,B;C,D) + I(A;B\mid C) + 3\,I(A;B\mid D) + 2\,I(A;C\mid B) + 2\,I(B;C\mid A) + 3\,I(A;D\mid B) + 3\,I(B;D\mid A) \ge 0$, certified from the 9-variable copy program `S9A` (`scale=2`, `107` submodularities, `3` CIs, `32` copy marginals).
- **Catalytic auxiliary-variable collapse:** Deleting the unconditioned variable $C''$ from `S9A` (`S8_min`, 8 variables) collapses $\alpha$ discontinuously from $29/53$ back to $6/11$ (certified by an explicit 255-integer polymatroid with entries in $[11,35]$).
- **Strict two-block synergy on `SJ11`:** Neither $(\star)$ alone (all 24 perms on all 15 quads stop at $11/28$; full `S9A` stops at $97/247$) nor all $10{,}188$ permuted Csirmaz (2013) inequalities ($86/219$) can reach $298/759$; coupling $(\star)$ with `C163` breaks both barriers simultaneously.
- **Binary ($\mathbb{F}_2$) vector-linear achievability:** Explicit $13\times 5$ (`SJ6-GC`, `SJ11`) and $18\times 7$ (`SJ-Fig8`) binary precoding matrices $V_i$ and exact left-inverse decoding matrices $D_r$ over $\mathbb{F}_2$.

## Four-Layer Verification

```bash
# Layer 1a: Zero-float stdlib-only exact verifier (AST=(0,0,0,0) + 24 negative controls)
python3 verify_zero_float.py

# Layer 1b: pytest -W error + SymPy + cross-consistency
pytest -W error -v

# Layer 2: Pure-Init Lean 4.36.0 formalization (0 external deps, 0 sorry, 16 audited theorems)
cd lean && lake build && python3 audit_check.py

# Layer 3: Independent unsymmetrized LP cross-check (incl. full 2048-mask SJ11)
python3 scripts/verify_explicit_unsymmetrized.py
```

## License

MIT License — see [LICENSE](LICENSE).
