# Disproof and Exact Minimality of ABKZ Conjecture 3.5 (Dimatroid Balancing)

**Author:** Lluis Eriksson  
**License:** MIT  
**Target conjecture:** Conjecture 3.5 of R. Aharoni, E. Berger, D. Kotlar, and R. Ziv, *Fair representation in the intersection of two matroids*, *Electron. J. Combin.* **24(4)** (2017), #P4.10 (`arXiv:1612.07652`, `doi:10.37236/6946`).

> *If $\mathcal{D}$ is a dimatroid and $C, D \in \mathcal{D}$, then there exist $C', D' \in \mathcal{D}$ such that $\bigl||C'| - |D'|\bigr| \le 1$ and $C' \cup D' = C \cup D$.*

## Main Results

1. **Unconditional Disproof at $|V| = 8$:** Let $V = \{p_1, p_2, q_1, a, q_2, b, c, d\}$, $\mathcal{P} = U_{2,2}(\{p_1, p_2\}) \oplus M(K_4)(\{q_1, a, q_2, b, c, d\})$, and $\mathcal{Q}$ the partition matroid with parts $\{p_1, c\}, \{p_2, d\}, \{a, b\}, \{q_1\}, \{q_2\}$. Both $\mathcal{P}$ and $\mathcal{Q}$ are graphic (hence regular, totally unimodular, binary, and representable over every field). Out of all $85^2 = 7{,}225$ ordered pairs in $\mathcal{D} \times \mathcal{D}$, the only covering pairs of $V$ are the two unordered pairs $(\{p_1, p_2, q_1, q_2, a\}, \{b, c, d\})$ and $(\{p_1, p_2, q_1, q_2, b\}, \{a, c, d\})$, both of sizes $(5, 3)$ and imbalance $2$. A secondary graphic-by-graphic realization $\mathcal{D}_H = \mathcal{P} \cap \mathcal{Q}_H$ forces the exact same two unordered covering pairs.
2. **Exact Minimality ($|C \cup D| \le 7$):** For *all* pairs of finite matroids (no representability assumptions) and all $C, D \in \mathcal{P} \cap \mathcal{Q}$ with $|C \cup D| \le 7$, a balanced cover with $\bigl||C'| - |D'|\bigr| \le 1$ always exists.
3. **Exact Invariants & Positive Classes:** $r_{\mathcal{P}}(V) = r_{\mathcal{Q}}(V) = 5$, $\zeta(\mathcal{P}) = \zeta(\mathcal{Q}) = \beta(\mathcal{P}) = \beta(\mathcal{Q}) = \beta(\mathcal{D}) = \beta^*(\mathcal{D}) = 2$. Conjecture 3.5 holds unconditionally for (i) matroid intersected with uniform and (ii) two partition matroids.

## Repository Structure

- `paper/main.tex`, `paper/main.pdf`, `paper/fig_counterexample.pdf`, `paper/fig_distribution.pdf` — self-contained paper with Referee Appendix A.
- `lean/DimatroidBalancing.lean`, `lean/AuditAxioms.lean` — Pure-`Init` Lean 4.36.0 formalization (zero Mathlib, zero `sorry`, zero `native_decide`, 29 audited declarations, axioms strictly within `{propext, Classical.choice, Quot.sound}`).
- `scripts/verify_zero_float.py` — exact integer/bitmask/`Fraction` verifier (AST zero-float audit `(0, 0, 0)`).
- `scripts/ast_check.py`, `scripts/hp_check.py` (50-digit `mpmath`), `scripts/gen_figures.py`, `scripts/check_tex_parity.py`.
- `tests/test_dimatroid.py` — 11 unit tests (`pytest -v -W error`).
- `verification_summary.json`, `SHA256SUMS` (LF-normalized).

## Verification Scope

- **Analytical proofs by hand:** Theorem 1 (both $\mathcal{D}$ and $\mathcal{D}_H$), Theorem 2, Proposition 3 (both positive classes), exact invariants, negative controls.
- **Exact Python scripts:** All finite matroid axioms, $\mathbb{Q}$-linear incidence representations, pair enumerations ($\mathcal{D}$ and $\mathcal{D}_H$), negative controls, $\mathbb{Z}_2$ automorphism, 15 tight $(4,2)$ cases, 163 ABKZ Conjecture 2.2 checks, 24 bijective partition-by-partition $n=8$ checks, and 50-digit `mpmath` cross-check.
- **Lean 4.36.0 (Pure-`Init`):** General finite matroid minimality (`minimality_le_7`), `positive_matroid_uniform`, primary $n=8$ counterexample (`P8`, `Q8`, `isP8_eq_graph_k4`, `isQ8_eq_graph`, `witness_valid`, `counterexample_exact_covers`, `counterexample_imbalance_two`, `disproof_abkz_conj35`, `counterexample_counts`, `counterexample_invariants`). Not formalized in Lean: $\mathcal{Q}_H$, $\beta(\mathcal{D}) = 2$, $\beta^*(\mathcal{D}) = 2$, exact equality `maskRank isQ8 s = rankQ8Fast s`, and the partition-by-partition positive class.

## Reproduction

```bash
sha256sum -c SHA256SUMS
python scripts/ast_check.py scripts/verify_zero_float.py
python scripts/verify_zero_float.py
python scripts/hp_check.py
pytest -v -W error -p no:cacheprovider
python scripts/check_tex_parity.py
cd lean && lake build --wfail && lake env lean AuditAxioms.lean
lake env leanchecker --fresh DimatroidBalancing && lake env leanchecker --fresh AuditAxioms
```
