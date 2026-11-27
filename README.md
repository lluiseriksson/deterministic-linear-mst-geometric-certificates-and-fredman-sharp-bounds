# Sharp Geometric-Horizon Parameterization, Exact Pairwise Fredman Extremality, and Zero-$O(\cdot)$ Comparison Certificates for Deterministic Linear-Time Minimum Spanning Trees

**Author:** Lluis Eriksson (Independent Researcher; formal verification, exact rational certificate computation, adversarial testing, and manuscript typesetting conducted with transparent assistance from Google Antigravity)  
**License:** Code under MIT; manuscript and figures under CC-BY-4.0  
**Release:** `v1.0.0` (November 27, 2026)

## Overview

Grounded in Khanna, Putterman, and Song's November 2026 deterministic linear-time MST breakthrough (ECCC TR26-339), this repository delivers three sharp, zero-$O(\cdot)$ structural theorems with full constructive Lean 4.36.0 and zero-float Python verification:

1. **Exact Portal-Spoke Combinatorics & Pairwise Fredman Extremality (Theorem 1):**
   - Sharp $2t - 1$ bad-round ceiling (attained for all $t \ge 1$) improving KPS's $2t$ bound.
   - Sharpened greedy portal bound $\frac{2r^2 - 2r + 1}{r^3} n < \frac{2n}{r}$.
   - Exact pairwise Fredman count $|\mathcal{X}(S_1, S_2)| = |S_1||S_2| - c(c-1)$ and exact maximum $M(n, 2) = \lfloor(n^2 + n + 2)/3\rfloor$ ($n \ge 3$), strictly below Fredman's $\binom{n+1}{2}$ by an asymptotic factor of $2/3$.
2. **Polylogarithmic Factorial Blowup vs. Optimal Geometric-Horizon Parameterization (Theorem 2):**
   - Certifies the $10^{17}$--$10^{22}$ factorial blowup of polynomial schedules $t_d = \gamma d^3$.
   - Proves the sharp stability domain $1 < \rho < \kappa^{1/13}$ for geometric schedules $t_d = \lceil \gamma \rho^{d-1} \rceil$, $r_d = 2\kappa t_d^3$, yielding closed-form rational bounds for all five recursion sums.
3. **Zero-$O(\cdot)$ Borůvka Compression & Explicit Bound $T^*(m, n) \le 944\,m$ (Theorem 3):**
   - Slashes $C_\varepsilon$ by $> 4.779 \times 10^{16}\times$ ($> 7.882 \times 10^{33} \to < 1.650 \times 10^{17}$).
   - Saves $106$ Borůvka preprocessing phases ($230 \to 124$) at $(\theta, \varepsilon, \kappa, \rho, \gamma) = (1/2, 7/16, 32, 13/10, 80)$.
   - Certifies an explicit linear comparison bound $T^*(m, n) \le 944\,m$ (including a complete base-case-free $T_{\mathrm{PICK}}(N) \le 23\,N$ selection proof for all $N \ge 1$, unconditional Claim 3.12 estimation, admissibility, and Komlós's non-asymptotic directed verification theorem) and end-to-end Borůvka, portal-spoke, and cycle-support filtering certificates on canonical graphs.

## Verification Quickstart

```bash
lean -DwarningAsError=true lean/DeterministicLinearMst.lean
python verification/verify_deterministic_linear_mst.py
pytest -q
python scripts/generate_figures.py
tectonic paper/main.tex
```

## Artifact Summary

- `lean/DeterministicLinearMst.lean`: 20 constructive Lean 4.36.0 theorems (`0 sorry`, `0 Classical.choice`, `0 warnings`, zero external imports).
- `verification/verify_deterministic_linear_mst.py`: AST-audited pure `int`/`Fraction` verifier emitting 16 SHA-256 certificates in `certificates/MANIFEST.json`.
- `tests/test_adversarial.py`: 56 adversarial tests (`pytest -q`).
- `paper/main.pdf`: Typeset manuscript with 3 300-DPI figures.
