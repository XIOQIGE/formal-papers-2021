# Lie symmetries of a third order PDE system (`arXiv:2104.11989v1`)

Lean 4 formalization of Reza Dastranj, *"Lie symmetries of a third order PDE system"* (`arXiv:2104.11989v1`, `LieSymm.tex`, 2021-04-24).

## Source & Attribution

- **Title**: *Lie symmetries of a third order PDE system*
- **Author(s)**: Reza Dastranj
- **Copyright**: Copyright © 2021 Reza Dastranj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.11989 (`arXiv:2104.11989`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, determining equations, derivative reductions, global uniqueness (**Theorem 1**, ``), the ten-dimensional symmetry algebra upper bound (**Abstract**), and the exact ten-dimensional sharpness example `(S_m)` in `LieSymm.tex` are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external `megatheorem` dependencies.

Two minor typographical discrepancies in `LieSymm.tex` (eqs. `(25)` and `(271)`) are documented with compiling counterexamples and repaired forms in [Formalization Notes](#formalization-notes). In addition, while Section 2 of the preprint assumes analyticity / power-series expansions in `u₁`, the formalized Pfaffian propagation theorem `ThirdOrderCRSystem.uniqueness_of_initialTaylorCoeffs_eq` and the 10-dimensional upper bounds (`finrank_symmRestrictSubmodule_le_ten`, `finrank_symmetrySubmodule_le_ten`) hold for all `C^∞` systems `(S)` and all `C^∞` infinitesimal symmetries on connected open domains `Ω`; `analytic_initialTaylorCoeffs_eq_zero_on` additionally formalizes the paper's real-analytic power-series proof.

## Mathematical Summary & Module Map

Built on canonical jet-bundle and PDE vector-field carriers from `PaperLib.Geometry.Manifold.JetBundle.PdeSymmetry` (`Manifold.ScalarPdeVectorField 2`, `Manifold.ScalarJet3 2`, `prolong1`/`prolong2`/`prolong3`, `prolong3Action`, `lieBracket`), all declarations live in `namespace Papers.arxiv_2104_11989`:

- [`Papers/arxiv_2104_11989.lean`](Papers/arxiv_2104_11989/): root module re-exporting all seven modules below.
- [`SystemDef.lean`](Papers/arxiv_2104_11989/SystemDef.lean): Base space `BasePt = (Fin 2 → ℝ) × ℝ`, coordinate partial operators `partialX`, `partialY`, `partialU`, `partialU1`, `ThirdOrderCRSystem` `(S)` (`u₂ = F₁ u₁ + F₂ u₁² + F₃ u₁³`, `u₁₁₁ = G`, `F₂ ≠ 0` on open `Ω`), differential consequences `rhsU12` (`(24)`) and `rhsU112` (`(25)`), prolonged 3-jet `prolongedJet`, coordinate prolongation identities matching `(26)`, infinitesimal symmetry predicate `IsInfinitesimalSymmetryOn` (`(27)`–`(28)`), `symmetrySubmodule`, and linear 10-jet Taylor vector `initialTaylorCoeffs` (`(22)`).
- [`DeterminingEqs.lean`](Papers/arxiv_2104_11989/DeterminingEqs.lean): Polynomial determining equations `detEq29`–`detEq212` (`(29)`–`(212)`) and `u₁`-Taylor coefficient extractions (`(214)`–`(219)`, `(226)`–`(227)`, `(236)`, `(240)`–`(243)`, `(253)`–`(256)`).
- [`SecondOrderPartials.lean`](Papers/arxiv_2104_11989/SecondOrderPartials.lean): Linear weight calculus `evalCoeff`/`stepWeight` and smooth determination of all 9 first-order derivatives (`(215)`–`(219)`) and all 18 second-order derivatives (`(220)`–`(234)`) from `initialTaylorCoeffs V p`.
- [`ThirdOrderXPartials.lean`](Papers/arxiv_2104_11989/ThirdOrderXPartials.lean): Explicit linear weights and determination of `φ_xxx`, `τ_xxx`, `φ_xxu`, and `ξ_xxx` (`(236)`, `(243)`, `(255)`, `(256)`), assembling the `x`-derivative matrix `derivX`.
- [`ThirdOrderPartials.lean`](Papers/arxiv_2104_11989/ThirdOrderPartials.lean): Remaining 26 third-order derivatives (`(237)`–`(270)`), derivative matrices `derivU` and `derivY`, closed 10-component Pfaffian differential `pfaffianFDeriv`, and `fderiv_initialTaylorCoeffs_eq_pfaffian`.
- [`MaximalSystem.lean`](Papers/arxiv_2104_11989/MaximalSystem.lean): Sharpness system `maximalSystem` `(S_m)` (`u₂ = u₁²`, `u₁₁₁ = 0`), repaired determining equations `(271)` (`maximalParamField_determining_eqs`), 10-parameter solution `maximalParamField` (`(272)`), 10 real and complex holomorphic generators `maximalBasis` / `complexMaximalBasis` (`(273)`), linear independence, exact Lie bracket tables (`maximalParamField_lieBracket`, `maximalBasis_lieBracket`, `complexMaximalBasis_cLieBracket`), and counterexamples `erratum25_rhsU112_ne_printed` and `erratum271_counterexample`.
- [`UniquenessAndBound.lean`](Papers/arxiv_2104_11989/UniquenessAndBound.lean): Inductive higher Pfaffian operators `higherPfaffian`, all-order derivative determination (`iteratedFDeriv_initialTaylorCoeffs_eq`), **Theorem 1** (`uniqueness_of_initialTaylorCoeffs_eq`, `eq_of_initialTaylorCoeffs_eq_univ`, `analytic_initialTaylorCoeffs_eq_zero_on`), ten-dimensional upper bounds (`finrank_symmRestrictSubmodule_le_ten`, `finrank_symmetrySubmodule_le_ten`), exact sharpness (`finrank_maximalSymmetrySubmodule`), full classification (`isInfinitesimalSymmetryOn_maximal_iff`, `mem_symmetrySubmodule_maximal_iff_mem_span`), Lie algebra closure (`lieBracket_mem_symmetrySubmodule_maximal`), and `finrank_complexMaximalBasis_span = 10`.

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2104_11989'
lake exe axioms --module 'Papers.arxiv_2104_11989'
```

## Formalization Notes

Notes on typographical discrepancies observed while formalizing Reza Dastranj, *"Lie symmetries of a third order PDE system"* (`LieSymm.tex`, `arXiv:2104.11989v1`, 2021-04-24). Both items are small factor-of-`2` typos that do not affect the paper's downstream derivations or main theorems.

### 1. Missing Factor of `2` on `F₁_{xu} u₁²` in Eq. `(25)` (`LieSymm.tex:219`)

- **Compiled source**: In eq. `(25)` (``, `LieSymm.tex:216–221`), the differential consequence `u₁₁₂ = D_x(u₁₂) = D_x²(F)|_{u₁₁₁ = G}` prints `+ F1_{xu} u_1^2` at `LieSymm.tex:219`.
- **Mathematical note**: Expanding `D_x(F₁_x u₁ + F₁_u u₁²)` via the chain rule `D_x = ∂_x + u₁ ∂_u + u₁₁ ∂_{u₁}` produces `F₁_{xu} u₁²` both from `∂_u(F₁_x) u₁` and from `∂_x(F₁_u) u₁²`, giving `+ 2 F₁_{xu} u₁²` (by Clairaut symmetry for smooth `F₁`). Notably, the paper's own downstream determining equation `(212)` (``, `LieSymm.tex:277`) already carries the exact coefficient `-6 F1_{xu} \tau_x u_1^2` resulting from `-3 \tau_x u_{112}` (`(-3) · 2 = -6`).
- **Lean witness & repair** (all under standard Lean axioms in `Papers/arxiv_2104_11989/MaximalSystem.lean` and `SystemDef.lean`):
  - `Papers.arxiv_2104_11989.ThirdOrderCRSystem.rhsU112` uses the exact total-derivative coefficient `2 * partialX (partialU S.F1) p * u₁ ^ 2` (and `Papers.arxiv_2104_11989.ThirdOrderCRSystem.prolongedJet_u3_zero_zero_one` / `Papers.arxiv_2104_11989.detEq212` match `(212)`).
  - `Papers.arxiv_2104_11989.erratum25System` (`u₂ = (x u) u₁ + u₁²`, `u₁₁₁ = 0`, satisfying `F₂ = 1 ≠ 0` everywhere) and `Papers.arxiv_2104_11989.printedRhsU112` capture the printed formula; `Papers.arxiv_2104_11989.rhsU112_sub_printedRhsU112` shows the difference equals `partialX (partialU S.F1) p * u₁ ^ 2`, and `Papers.arxiv_2104_11989.erratum25_rhsU112_ne_printed` proves that at `(0, 0, 0)` with `u₁ = 1`, `u₁₁ = 0`, the true value is `2` while the printed formula yields `1` (`2 ≠ 1`).

### 2. Missing Factor of `2` on `φ_x` in Eq. `(271)` (`LieSymm.tex:566`)

- **Compiled source**: For the maximal-symmetry example `(S_m)` (`u₂ = u₁²`, `u₁₁₁ = 0`), the second determining equation in `(271)` (``, `LieSymm.tex:566`) is printed as `\phi_x + \xi_y = 0`.
- **Mathematical note**: In `(29)` (`LieSymm.tex:261`) with `F₁ = F₃ = 0`, `F₂ = 1`, the `u₁` coefficient is `-ξ_y - 2 F₂ φ_x = -(ξ_y + 2 φ_x) = 0`, so the true determining equation is `2 φ_x + ξ_y = 0`. Both the general solution `(272)` (`LieSymm.tex:572–574`) and the generator `-2 y ∂_x + x ∂_u` in `(273)` (`LieSymm.tex:580`) satisfy `2 φ_x + ξ_y = 0` rather than `φ_x + ξ_y = 0`.
- **Lean witness & repair** (all under standard Lean axioms in `Papers/arxiv_2104_11989/MaximalSystem.lean`):
  - `Papers.arxiv_2104_11989.maximalParamField_determining_eqs` proves that the 10-parameter family `(272)` satisfies all 13 distinct determining equations of `(271)` with `2 * partialX φ p + partialY ξ p = 0`.
  - `Papers.arxiv_2104_11989.erratum271_counterexample` proves that `maximalBasis 4 = -2 y ∂_x + x ∂_u` is an infinitesimal symmetry of `maximalSystem` satisfying `2 * partialX φ p + partialY ξ p = 0`, whereas `partialX φ p + partialY ξ p = -1 ≠ 0`.

### 3. Minor TeX Source Notes

- `LieSymm.tex:456`: Equation `(251)` for `\xi_{uuu}` reuses `` (same label as `\xi_{xuu}` at `LieSymm.tex:452`); in the formalization it is represented distinctly by `wXiUUU` / `partialUUU_xi_eq_evalCoeff` in `Papers/arxiv_2104_11989/ThirdOrderPartials.lean`.
- `LieSymm.tex:524`: Eq. `(266)` for `\tau_{yyu}` omits the coefficient symbol `r` before `\xi_{xu}` (included cleanly in `wTauYYU` / `partialYYU_tau_eq_evalCoeff`).
- `LieSymm.tex:566,568`: Eq. `(271)` lists `\tau_u = 0` twice (first and last equation in the display).
