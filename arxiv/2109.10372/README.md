# Formalization of `arXiv:2109.10372v1`

Lean 4 formalization of Xenia Fisenko, Sotiris Konstantinou-Rizos, and Pavlos Xenitidis,
*A discrete Darboux--Lax scheme for integrable difference equations* (`arXiv:2109.10372v1`).

## Formalization Notes

Source: Xenia Fisenko, Sotiris Konstantinou-Rizos, and Pavlos Xenitidis, *A discrete Darboux--Lax scheme for integrable difference equations*, `arXiv:2109.10372v1` (`FKX_2021.tex`).

1. **Printed `+` signs in the first two Darboux-matrix determining equations `\eqref{eq:det-B-3a}`**
   - **Source location**: `FKX_2021.tex`, Subsection 4.1 (``), `\eqref{eq:det-B-3a}`, lines 337–338:
     ```latex
     c_1 (p_{10} + p_{00} (\alpha + p_{00} q_{10})) - c_2 (\tilde{p}_{10} + \tilde{p}_{00} (\alpha + \tilde{p}_{00} \tilde{q}_{10})) = g^{(4)}_{00} \tilde{p}_{00} - g^{(1)}_{00} p_{00},
     c_1 (p_{01} + p_{00} (\beta  + p_{00} q_{01})) - c_2 (\tilde{p}_{01} + \tilde{p}_{00} (\beta  + \tilde{p}_{00} \tilde{q}_{01})) = g^{(4)}_{00} \tilde{p}_{00} - g^{(1)}_{00} p_{00}.
     ```
   - **Note**: Expanding the `(1, 2)`-entry of the `\lambda^0` determining equation `\eqref{eq:lambda-0}` and substituting `g^{(2)} = c_1 p - c_2 \tilde{p}` from `\eqref{eq:det-B-2a}` and `(\mathcal{S} - 1)(g^{(1)}), (\mathcal{T} - 1)(g^{(1)})` from `\eqref{eq:det-B-2b}` yields `-` signs before `p_{00}(\alpha + p_{00} q_{10})`, `\tilde{p}_{00}(\alpha + \tilde{p}_{00} \tilde{q}_{10})`, `p_{00}(\beta + p_{00} q_{01})`, and `\tilde{p}_{00}(\beta + \tilde{p}_{00} \tilde{q}_{01})` rather than the printed `+` signs:
     ```latex
     c_1 (p_{10} - p_{00} (\alpha + p_{00} q_{10})) - c_2 (\tilde{p}_{10} - \tilde{p}_{00} (\alpha + \tilde{p}_{00} \tilde{q}_{10})) = g^{(4)}_{00} \tilde{p}_{00} - g^{(1)}_{00} p_{00},
     c_1 (p_{01} - p_{00} (\beta  + p_{00} q_{01})) - c_2 (\tilde{p}_{01} - \tilde{p}_{00} (\beta  + \tilde{p}_{00} \tilde{q}_{01})) = g^{(4)}_{00} \tilde{p}_{00} - g^{(1)}_{00} p_{00}.
     ```
     Note that the specialized Case 1 and Case 2 formulas `\eqref{BT-1}` and `\eqref{BT-1-inv}` in lines 387–408 match the corrected `-` signs (`-c_2(\tilde{p}_{10} - \tilde{p}_{00}(\alpha + \tilde{p}_{00}\tilde{q}_{10})) = g^{(4)}_{00}\tilde{p}_{00} - g^{(1)}_{00}p_{00}` simplifies directly to `\tilde{p}_{10} = p_{00} + \frac{\alpha-\varepsilon}{1+\tilde{p}_{00}q_{10}}\tilde{p}_{00}`).
   - **Counterexample & formal verification**: `Papers.arxiv_2109_10372.ay_det_B_3a_printed_sign_counterexample` (`Papers/arxiv_2109_10372/AdlerYamilov.lean`) exhibits explicit Adler-Yamilov solutions `(p, q) = (0, 0)` and `(\tilde{p}, \tilde{q}) = (2^m, 0)` with parameters `(\alpha, \beta, \varepsilon) = (2, 3, 1)` over `\mathbb{R}` satisfying all determining equations `\eqref{det-eqs-DB-1}` (`c_1 = 0, c_2 = 1, g^{(1)} = 1, g^{(4)} = 1`) for which both printed `+`-sign equations fail at `(0, 0)`, while `Papers.arxiv_2109_10372.ay_linear_darboux_coeff_equations` proves the corrected `-`-sign identities over any field `\mathbb{k}` with `2 \ne 0`.

## Source & Attribution

- **Title**: *A discrete Darboux--Lax scheme for integrable difference equations*
- **Author(s)**: Xenia Fisenko, Sotiris Konstantinou-Rizos, Pavlos Xenitidis
- **Copyright**: Copyright © 2021 Xenia Fisenko, Sotiris Konstantinou-Rizos, Pavlos Xenitidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.10372 (`arXiv:2109.10372v1`); DOI: https://doi.org/10.1016/j.chaos.2022.112059; arXiv nlin.SI (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, and derivations in Sections 1–4 of `FKX_2021.tex` (up to `\end{document}`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) over arbitrary fields `𝕜` (with `[NeZero (2 : 𝕜)]` where quadratic spectral-parameter coefficients are separated, and instantiated concretely on `ℝ` for the non-singular one-soliton parameter regime).

## Module Map

- `Papers/arxiv_2109_10372.lean`: top-level umbrella re-exporting all modules in `namespace Papers.arxiv_2109_10372`.
- `Papers/arxiv_2109_10372/DiscreteDarbouxLax.lean`: lattice shift operators `𝒮` and `𝒯` on `ℤ × ℤ`, quad-graph systems `\eqref{quad-graph1}`–`\eqref{quad-graph}`, discrete matrix Lax pairs and zero-curvature compatibility `\eqref{linear-sys}`–`\eqref{compatibility}`, Bäcklund transformations (Definition 2.1, `\eqref{BT-def}`), discrete Darboux transformations (Definition 3.1, `\eqref{Darboux-def}`), fundamental-solution transport (Proposition after Definition 3.1, `\eqref{linear-sys-1}`), preservation of zero-curvature compatibility, constancy of determinant, linear Darboux ansatz `\eqref{def-B}`, and Bianchi four-matrix permutability `\eqref{BT-Bianchi}` (Figure `\ref{fig:Bianchicomd}`).
- `Papers/arxiv_2109_10372/AdlerYamilov.lean`: the Adler-Yamilov system `\eqref{Adler-Yamilov}`, its `2 × 2` spectral Lax pair `\eqref{Lax-pair-AY}`, equivalence between zero-curvature compatibility and `\eqref{Adler-Yamilov}`, and spectral-parameter polynomial expansion of the linear Darboux determining equations `\eqref{det-eqs-DB-1}`–`\eqref{eq:det-B-5}`.
- `Papers/arxiv_2109_10372/AdlerYamilovBacklund.lean`: Case 1 (`c₁ = 0, c₂ = 1`) Darboux matrix `\eqref{Darboux-matrix-AY-1}`, auto-Bäcklund transformation `\eqref{BT-1}`, rearranged inverse form `\eqref{BT-1-inv}`, forward and converse preservation of Adler-Yamilov solutions, nonlinear Bianchi superposition principle `\eqref{BT-1-Bianchi}`, and Case 2 (`c₁ = 1, c₂ = 0`) Darboux matrix `\eqref{Darboux-matrix-AY-2}`.
- `Papers/arxiv_2109_10372/AdlerYamilovSolitons.lean`: seed solution `\eqref{eq:sol-0}` and its derivation from `(0, 0)`, Riccati linearization `\eqref{eq:sol-1}`–`\eqref{eq:sol-2}`, two-parameter one-soliton family `\eqref{eq:sol-3}`, four-parameter two-soliton family `\eqref{eq:sol-5}`–`\eqref{eq:sol-6}` via Bianchi superposition, and non-singular real realization for Figure `\ref{fig:kink}`.
- `## Formalization Notes`: source discrepancy record for `\eqref{eq:det-B-3a}` (Subsection 4.1, lines 337–338).
