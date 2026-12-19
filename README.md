# Minimal Counterexample (|V|=8) and Exact Minimality (|C u D|<=7) for ABKZ Conjecture 3.5

**Author:** Lluis Eriksson  
**License:** MIT  
**Target conjecture:** Conjecture 3.5 of R. Aharoni, E. Berger, D. Kotlar, and R. Ziv, *Fair representation in the intersection of two matroids*, *Electron. J. Combin.* **24(4)** (2017), #P4.10, p. 8 (arXiv:1612.07652, Conjecture 4.2, `doi:10.37236/6946`).

> *If $\mathcal{D}$ is a dimatroid and $C, D \in \mathcal{D}$, then there exist $C', D' \in \mathcal{D}$ such that $\bigl||C'| - |D'|\bigr| \le 1$ and $C' \cup D' = C \cup D$.*

## Positioning and Prior Art

An earlier unrefereed, machine-generated online note (ProbXiv, August 17, 2026) reported a 10-element rank-6 ternary counterexample to this conjecture (covering sizes `(6, 4)`), and Akrami, Liu, Raj, and Vegh (*Combinatorica* 2026, Example 4.3, `doi:10.1007/s00493-026-00217-y`) identified the $K_4$ obstruction to simultaneously splitting two specified perfect matchings. This repository establishes:

1. **Strictly smaller counterexample at $|V| = 8$ (graphic by partition, regular, binary, field-independent):** Let $V = \{p_1, p_2, q_1, a, q_2, b, c, d\}$, $\mathcal{P} = U_{2,2}(\{p_1, p_2\}) \oplus M(K_4)(\{q_1, a, q_2, b, c, d\})$, and $\mathcal{Q}$ the unit-capacity partition matroid with parts $\{p_1, c\}, \{p_2, d\}, \{a, b\}, \{q_1\}, \{q_2\}$. Out of all $85^2 = 7{,}225$ ordered pairs in $\mathcal{D} \times \mathcal{D}$, exactly four ordered pairs (two unordered pairs: $(\{p_1, p_2, q_1, q_2, a\}, \{b, c, d\})$ and $(\{p_1, p_2, q_1, q_2, b\}, \{a, c, d\})$) cover $V$, all of sizes $(5, 3)$ and imbalance $2$. A secondary graphic-by-graphic realization $\mathcal{D}_H = \mathcal{P} \cap \mathcal{Q}_H$ ($H$ obtained from $K_4 - e$ by doubling an edge adjacent to $e$) forces the exact same four ordered covering pairs.
2. **Exact minimality ($|C \cup D| \le 7$):** For *all* pairs of finite matroids (no representability assumptions) and all $C, D \in \mathcal{P} \cap \mathcal{Q}$ with $|C \cup D| \le 7$, a balanced cover with $\bigl||C'| - |D'|\bigr| \le 1$ always exists.
3. **Exact invariants, controls, and positive classes:** $r_{\mathcal{P}}(V) = r_{\mathcal{Q}}(V) = 5$, $\zeta(\mathcal{P}) = \zeta(\mathcal{Q}) = \beta(\mathcal{P}) = \beta(\mathcal{Q}) = \beta(\mathcal{D}) = \beta^*(\mathcal{D}) = 2$. Splitting any nontrivial part of $\mathcal{Q}$ into two singletons restores a balanced $(4, 4)$ cover. Conjecture 3.5 holds unconditionally for (i) matroid intersected with uniform and (ii) two arbitrary-capacity partition matroids.

## Repository Structure

- `paper/main.tex`, `paper/main.pdf`, `paper/fig_counterexample.pdf`, `paper/fig_distribution.pdf` (self-contained paper with Referee Appendix A).
- `lean/DimatroidBalancing.lean`, `lean/AuditAxioms.lean` (Pure-`Init` Lean 4.36.0 formalization, zero Mathlib, zero `sorry`, zero `native_decide`, 29 audited declarations, axioms strictly within `{propext, Classical.choice, Quot.sound}`).
- `scripts/verify_zero_float.py` (exact integer/bitmask/`fractions.Fraction` verifier, AST audit `(0, 0, 0)`).
- `scripts/ast_check.py`, `scripts/hp_check.py` (50-digit arbitrary-precision floating-point `mpmath` cross-check), `scripts/gen_figures.py`, `scripts/check_tex_parity.py`.
- `tests/test_dimatroid.py` (11 unit tests, `pytest -v -W error`).
- `verification_summary.json`, `SHA256SUMS` (LF-normalized).

## Reproduction

```bash
sha256sum -c SHA256SUMS
python scripts/ast_check.py scripts/verify_zero_float.py
python scripts/verify_zero_float.py
python scripts/hp_check.py
pytest -v -W error -p no:cacheprovider
python scripts/check_tex_parity.py
cd lean && lake build --wfail && lake env lean AuditAxioms.lean
lake env leanchecker --fresh DimatroidBalancing
lake env leanchecker --fresh AuditAxioms
```
