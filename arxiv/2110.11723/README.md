# A Simple Boosting Framework for Transshipment (`arXiv:2110.11723`)

Lean 4 formalization of Goran Zuzic, *A Simple Boosting Framework for Transshipment* (`arXiv:2110.11723`). Every mathematical definition, algorithm, fact, lemma, theorem, and corollary in the compiled source (`main.tex`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2110_11723`, with two clarified hypotheses documented and accompanied by compiling counterexamples in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *A Simple Boosting Framework for Transshipment*
- **Author(s)**: Goran Zuzic
- **Copyright**: Copyright © 2021 Goran Zuzic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.11723 (`arXiv:2110.11723`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2110_11723` and are exported by `Papers/arxiv_2110_11723.lean`:

- `Papers/arxiv_2110_11723/SmoothMax.lean`: `ℓ₁` norm, coordinate maximum `vecMax`, smooth maximum `smax` and gradient `smaxGrad` (built on `Cslib.GameTheory.PredictionMarket.lmsrCost`, `lmsrPrice`, `probSimplex`, and `TauCeti.Analysis.SpecialFunctions.Log.SumExp`), and all four properties of Fact A.2 including sharp `(β / 2)`-smoothness with respect to `‖·‖_∞`.
- `Papers/arxiv_2110_11723/MultiplicativeWeights.lean`: Algorithm 1 (`algo:smooth-MW-strategy`), Theorem A.1 (`theorem:canonical-MW`), counterexamples to the one-sided `‖A x‖_max` width phrasing (`main.tex:506`), Algorithm 2 (`algo:MW-strategy-feasibility`), and Theorem 2.1 (`theorem:MW-feasibility`).
- `Papers/arxiv_2110_11723/Transshipment.lean`: connected positively weighted graphs via `SimpleGraph.WeightedGraph`, oriented edges `DirectedEdge`, matrices `B`, `W`, `W⁻¹`, proper demands, walk flows, compactness proof of optimal flow attainment `exists_optFlow`, weak LP duality, and Definition 3.1 (`Preconditioner`, `DualOnlyPreconditioner`).
- `Papers/arxiv_2110_11723/Boosting.lean`: TS feasibility task reduction, Algorithm 3 (`dualOnlyBoostDecision`, `primalDualBoostDecision`), rescaling witness `algo3_unscaled_not_dualFeasible`, Lemmas 3.2 and 3.4, geometric binary search Corollaries 3.3 and 3.5, and Appendix B residual error reduction (`reducing_residual_error`, `repair_residual_flow`).
- `Papers/arxiv_2110_11723/Applications.lean`: Section 4.1 emulators and spanners (`IsEmulator`, `IsSpanner`, Theorem 4.1, and both Remark extensions), Section 4.2 linear cost approximators (Definition 4.2, column-norm subclaim, Theorem 4.3, Corollary 4.4), and concrete non-degenerate joint non-vacuity witness `joint_nonvacuity_witness` on a non-uniform weighted triangle `K₃`.

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2110_11723.*`) |
| :--- | :--- |
| Theorem 2.1 (`theorem:MW-feasibility`, L303–305) | `mw_feasibility_theorem`, `feasibilityMW_sharp` |
| Definition 3.1 (`def:preconditioner`, L311–319) | `Preconditioner`, `DualOnlyPreconditioner`, `Preconditioner.approx_chain`, `DualOnlyPreconditioner.approx_chain` |
| Lemma 3.2 (`lemma:primal-dual-boosting-to-eps`, L331–365) | `primalDualBoostDecision`, `primalDual_boosting_to_eps` |
| Corollary 3.3 (`corollary:primal-dual-ts-booster`, L368–371) | `primalDualBoost`, `primalDualBoostQueries`, `primalDual_ts_booster` |
| Lemma 3.4 (`lemma:dual-only-boosting-to-eps`, L379–390) | `dualOnlyBoostDecision`, `dualOnly_boosting_to_eps` |
| Corollary 3.5 (`corollary:dual-only-algorithm`, L395–397) | `dualOnlyBoost`, `dualOnlyBoostQueries`, `dualOnly_ts_booster` |
| Section 4.1 Emulators & Spanners (L406) | `IsEmulator`, `IsSpanner` |
| Theorem 4.1 (`theorem:preconditioning-by-spanners`, L410–422) | `DualOnlyPreconditioner.ofEmulator` |
| Section 4.1 Remark (L423) | `Preconditioner.ofSpanner`, `Preconditioner.ofEmulatorWithEmbedding` |
| Definition 4.2 (`def:linear-cost-approximator`, L437–439) | `IsLinearCostApproximator` |
| Section 4.2 Subclaim (L450) | `dualNorm_transpose_mulVec_le_of_linearCostApproximator` |
| Theorem 4.3 (L446–458) | `dualOnlyPreconditionerOfLinearCostApproximator` |
| Corollary 4.4 (`corollary:linear-cost-approximator-gives-algorithms`, L461–463) | `linearCostApproximator_ts_booster` |
| Theorem A.1 (`theorem:canonical-MW`, L510–512) | `canonicalMW_theorem`, `canonicalMW_sharp` |
| Fact A.2 (`def:smax`, L519–534) | `smax`, `smaxGrad`, `vecMax_le_smax`, `smax_le_vecMax_add`, `hasFDerivAt_smax`, `smaxGrad_mem_probSimplex`, `convexOn_smax`, `smax_add_le_half`, `smax_add_le`, `smax_zero` |
| Algorithm 1 (`algo:smooth-MW-strategy`, L549–564) | `canonicalMWRounds`, `canonicalMWAccum`, `canonicalMWOutput` |
| Algorithm 2 (`algo:MW-strategy-feasibility`, L591–608) | `feasibilityMWRounds`, `feasibilityMWQuery`, `feasibilityMWQuery_apply`, `feasibilityMWRun` |
| Algorithm 3 (`algo:boosting-strategy`, L625–647) | `primalDualBoostDecision`, `dualOnlyBoostDecision` |
| Appendix B Corollary (`sec:reducing-residual-error`, L653–674) | `residualRounds`, `residualBoost`, `reducing_residual_error` |
| Appendix B Repair Remark (L676) | `repair_residual_flow` |

## Formalization Notes

1. **Oracle width in the canonical optimization task (`arXiv:2110.11723`, `main.tex:506` vs. `main.tex:572`).**
   Section A.1 (`main.tex:506`) defines the oracle width for the canonical optimization task by the one-sided maximum `ρ ≥ ‖A x‖_max`, whereas the smoothness step in the proof (`main.tex:572–575`) bounds `β ‖A x_t‖_∞² ≤ ε / 2` using the symmetric `ℓ_∞` norm `‖A x_t‖_∞ ≤ ρ` (matching Section 2, `main.tex:299`). Under the one-sided condition `‖A x_t‖_max ≤ ρ` alone, negative coordinates of `A x_t` are unconstrained and no `T`-round online strategy can guarantee `‖A x_*‖_max + ⟨b, x_*⟩ ≤ max_t μ_t + ε` on arbitrary convex sets `K`, even for `m = 2`, `A = I₂`, and `b = 0`. This is verified under standard Lean axioms by `Papers.arxiv_2110_11723.canonicalMW_impossible_under_vecMax_width` (for arbitrary online strategies) and `Papers.arxiv_2110_11723.algorithm1_fails_under_vecMax_width` (for Algorithm 1). Theorem A.1 (`canonicalMW_theorem`) is proved under the symmetric width bound `‖A x_t‖_∞ ≤ ρ` used in the paper's proof, from which Theorem 2.1 (`mw_feasibility_theorem`) follows directly since `‖[A; -A] x‖_∞ = ‖A x‖_∞`.

2. **Potential rescaling in Algorithm 3 Step 4 (`arXiv:2110.11723`, `main.tex:645` vs. `main.tex:339`).**
   The proof of Lemma 3.2 (`main.tex:339`) rescales the MW output potential so that `⟨d, φ⟩ = g` and `‖W⁻¹ Bᵀ φ‖_∞ ≤ 1`, whereas Step 4 of the summary pseudocode in Algorithm 3 (`main.tex:645`) outputs the unscaled average `(1 / T) • φ_*`. Without rescaling, an `α`-approximate preconditioner with `α > 1` can cause the unscaled average to violate dual feasibility `‖W⁻¹ Bᵀ φ‖_∞ ≤ 1`, as witnessed under standard Lean axioms on a single unit-weight edge (`α = 2`) by `Papers.arxiv_2110_11723.algo3_unscaled_not_dualFeasible`. Using the sharp `(β / 2)`-smoothness margin (`feasibilityMW_sharp`), our formalization guarantees `⟨d, φ_avg⟩ ≥ (ε / 4) g > 0` whenever the MW loop completes, so the rescaled output `(g / ⟨d, φ_avg⟩) • φ_avg` in `primalDualBoostDecision` and `dualOnlyBoostDecision` unconditionally satisfies both `‖W⁻¹ Bᵀ φ‖_∞ ≤ 1` and `⟨d, φ⟩ = g`.

## Scope & Generalizations

- Positive edge weights are generalized from `w(e) ≥ 1` (`main.tex:255`) to arbitrary `w(e) > 0` via `SimpleGraph.WeightedGraph`.
- Geometric binary search (`primalDualBoost`, `dualOnlyBoost`) initializes directly from `[⟨d, φ₀⟩ / α, ⟨d, φ₀⟩]` (obtained by a single preconditioner query), eliminating the paper's polynomial-boundedness assumption on weights and demands, and Appendix B (`reducing_residual_error`) holds for arbitrary real `C : ℝ`.
- Theorem 4.1 (`DualOnlyPreconditioner.ofEmulator`) formalizes the proved statement on `G` (`main.tex:416–421`; `main.tex:411` has a typographical "on `H`"), and `Preconditioner.ofEmulatorWithEmbedding` formalizes the Remark extension embedding edges of `H` into walks of `G` matching the proof at `main.tex:416`.
