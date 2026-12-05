module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goran Zuzic, "A Simple Boosting Framework
   for Transshipment", arXiv:2110.11723, https://arxiv.org/abs/2110.11723. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11723.MultiplicativeWeights
public import Papers.arxiv_2110_11723.Transshipment
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Transshipment Boosting Framework and Residual Error Reduction

This module formalizes Section 3 (`sec:boosting-framework`: Lemmas 3.2 and 3.4, Corollaries 3.3
and 3.5), Algorithm 3 (`algo:boosting-strategy`), and Appendix B (`sec:reducing-residual-error`:
Corollary B.1 and the MST/primal-repair corollary on line 676) from Goran Zuzic,
*A Simple Boosting Framework for Transshipment* (`arXiv:2110.11723`).

## Main definitions

* `Papers.arxiv_2110_11723.tsMatrix`, `tsResidualDemand`, `dualOnlyTSOracle`: the TS feasibility
  task (`table:ts-feasibility-task`) and oracle reduction.
* `Papers.arxiv_2110_11723.dualOnlyBoostDecision`, `primalDualBoostDecision`: Algorithm 3
  (`algo:boosting-strategy`) with the potential rescaling of Lemma 3.2 (`main.tex:339`).
* `Papers.arxiv_2110_11723.primalDualBoost`, `dualOnlyBoost`: geometric binary-search boosters
  for Corollaries 3.3 and 3.5.
* `Papers.arxiv_2110_11723.residualBoost`: iterative residual-demand booster for Appendix B
  Corollary B.1 (`main.tex:653-674`).

## Main results

* `Papers.arxiv_2110_11723.primalDual_boosting_to_eps` (Lemma 3.2,
  `lemma:primal-dual-boosting-to-eps`).
* `Papers.arxiv_2110_11723.primalDual_ts_booster` (Corollary 3.3,
  `corollary:primal-dual-ts-booster`).
* `Papers.arxiv_2110_11723.dualOnly_boosting_to_eps` (Lemma 3.4,
  `lemma:dual-only-boosting-to-eps`).
* `Papers.arxiv_2110_11723.dualOnly_ts_booster` (Corollary 3.5, `corollary:dual-only-algorithm`).
* `Papers.arxiv_2110_11723.reducing_residual_error` (Appendix B Corollary, `main.tex:653-674`).
* `Papers.arxiv_2110_11723.repair_residual_flow` (Appendix B repair remark, `main.tex:676`).
* `Papers.arxiv_2110_11723.algo3_unscaled_not_dualFeasible`: witness showing that the rescaling
  step of Lemma 3.2 (`main.tex:339`), omitted in Step 4 of Algorithm 3 (`main.tex:645`), is
  required for dual feasibility `‖W⁻¹ Bᵀ φ‖_∞ ≤ 1`.
-/

public section

open Finset Matrix Real
open SimpleGraph

namespace Papers.arxiv_2110_11723

section DecisionBoosting

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : WeightedGraph V) [DecidableRel G.graph.Adj]

/-- The matrix `A = W⁻¹ Bᵀ` of the transshipment feasibility task (`table:ts-feasibility-task`). -/
noncomputable def tsMatrix : Matrix (DirectedEdge G) V ℝ :=
  invWeightMatrix G * (incidenceMatrix G)ᵀ

/-- `tsMatrix G *ᵥ φ = W⁻¹ *ᵥ (Bᵀ *ᵥ φ)`. -/
theorem tsMatrix_mulVec (φ : V → ℝ) :
    tsMatrix G *ᵥ φ = invWeightMatrix G *ᵥ ((incidenceMatrix G)ᵀ *ᵥ φ) := by
  rw [tsMatrix, Matrix.mulVec_mulVec]

/-- `‖tsMatrix G *ᵥ φ‖ = dualNorm G φ`. -/
theorem norm_tsMatrix_mulVec (φ : V → ℝ) :
    ‖tsMatrix G *ᵥ φ‖ = dualNorm G φ := by
  rw [tsMatrix_mulVec, dualNorm_eq]

/-- Residual demand `d_residual = d - B (g · W⁻¹ p)` (`main.tex:349, 360`). -/
noncomputable def tsResidualDemand (d : V → ℝ) (g : ℝ) (p : DirectedEdge G → ℝ) : V → ℝ :=
  d - incidenceMatrix G *ᵥ (g • (invWeightMatrix G *ᵥ p))

/-- If `d` is proper, then the residual demand `d - B (g · W⁻¹ p)` is also proper. -/
theorem isProperDemand_tsResidualDemand {d : V → ℝ} (hd : IsProperDemand d) (g : ℝ)
    (p : DirectedEdge G → ℝ) :
    IsProperDemand (tsResidualDemand G d g p) :=
  hd.sub (isProperDemand_incidenceMatrix_mulVec G _)

/-- Algebraic equivalence of the linearized TS task (`table:ts-feasibility-task`,
`main.tex:347-349`): for `g ≠ 0`, `⟨p, W⁻¹ Bᵀ φ⟩ + ⟨-(g⁻¹) d, φ⟩ = -(g⁻¹) ⟨d_residual, φ⟩`. -/
theorem ts_linearized_identity (d : V → ℝ) {g : ℝ} (hg : g ≠ 0)
    (p : DirectedEdge G → ℝ) (φ : V → ℝ) :
    p ⬝ᵥ (tsMatrix G *ᵥ φ) + (-(g⁻¹ • d)) ⬝ᵥ φ =
      -(g⁻¹) * (tsResidualDemand G d g p ⬝ᵥ φ) := by
  have h1 : p ⬝ᵥ (tsMatrix G *ᵥ φ) = (incidenceMatrix G *ᵥ (invWeightMatrix G *ᵥ p)) ⬝ᵥ φ := by
    rw [tsMatrix_mulVec]
    have hdiag : p ⬝ᵥ (invWeightMatrix G *ᵥ ((incidenceMatrix G)ᵀ *ᵥ φ)) =
        (invWeightMatrix G *ᵥ p) ⬝ᵥ ((incidenceMatrix G)ᵀ *ᵥ φ) := by
      simp only [dotProduct, invWeightMatrix_mulVec_apply]
      refine sum_congr rfl fun e _ ↦ ?_
      ring
    rw [hdiag, Matrix.mulVec_transpose, dotProduct_comm (invWeightMatrix G *ᵥ p),
      ← Matrix.dotProduct_mulVec, dotProduct_comm]
  have h2 : tsResidualDemand G d g p ⬝ᵥ φ =
      d ⬝ᵥ φ - g * ((incidenceMatrix G *ᵥ (invWeightMatrix G *ᵥ p)) ⬝ᵥ φ) := by
    rw [tsResidualDemand, sub_dotProduct, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul]
  rw [h1, h2, neg_dotProduct, smul_dotProduct, smul_eq_mul]
  field_simp [hg]
  ring

/-- The oracle for the linearized TS task (`main.tex:360-364`): given `p`, query the dual-only
preconditioner on `d_residual = d - B (g · W⁻¹ p)` and return `some φ_res` if
`⟨d_residual, φ_res⟩ ≥ ε · g`, otherwise `none`. -/
noncomputable def dualOnlyTSOracle {α : ℝ} (P : DualOnlyPreconditioner G α)
    (d : V → ℝ) (g ε : ℝ) (p : DirectedEdge G → ℝ) : Option (V → ℝ) :=
  let dRes := tsResidualDemand G d g p
  let φRes := P.potential dRes
  if ε * g ≤ dRes ⬝ᵥ φRes then some φRes else none

/-- Dual-only boosting decision algorithm (`algo:boosting-strategy`, Lemma 3.4):
given a guess `g ≥ 0` and accuracy `ε > 0`, runs `feasibilityMWRun` for
`T = ⌈4 ε⁻² α² ln (2 m)⌉` rounds and returns either a rescaled dual-feasible potential `Sum.inl φ`
certifying `⟨d, φ⟩ ≥ g`, or an infeasible flow `Sum.inr f` with `‖W f‖₁ ≤ g` and
`‖d - B f‖_OPT ≤ ε · g`. -/
noncomputable def dualOnlyBoostDecision {α : ℝ} (P : DualOnlyPreconditioner G α)
    (d : V → ℝ) (g ε : ℝ) : (V → ℝ) ⊕ (DirectedEdge G → ℝ) :=
  if g ≤ 0 then
    Sum.inl 0
  else
    let T := feasibilityMWRounds (Fintype.card (DirectedEdge G)) ε α
    let β := ε / (2 * α ^ 2)
    match feasibilityMWRun (tsMatrix G) β (fun _ ↦ dualOnlyTSOracle G P d g ε) T with
    | Sum.inl (_, p) => Sum.inr (g • (invWeightMatrix G *ᵥ p))
    | Sum.inr φAvg => Sum.inl ((g / (d ⬝ᵥ φAvg)) • φAvg)

/-- Primal-dual boosting decision algorithm (`algo:boosting-strategy`, Lemma 3.2):
same MW loop as `dualOnlyBoostDecision`, adding `f_residual = P.flow d_residual` on oracle failure
to return a feasible flow `f_* = g · W⁻¹ p + f_residual` routing `d`. -/
noncomputable def primalDualBoostDecision {α : ℝ} (P : Preconditioner G α)
    (d : V → ℝ) (g ε : ℝ) : (V → ℝ) ⊕ (DirectedEdge G → ℝ) :=
  if g ≤ 0 then
    Sum.inl 0
  else
    let T := feasibilityMWRounds (Fintype.card (DirectedEdge G)) ε α
    let β := ε / (2 * α ^ 2)
    match feasibilityMWRun (tsMatrix G) β
        (fun _ ↦ dualOnlyTSOracle G (P.toDualOnly G) d g ε) T with
    | Sum.inl (_, p) =>
      let fBase := g • (invWeightMatrix G *ᵥ p)
      Sum.inr (fBase + P.flow (d - incidenceMatrix G *ᵥ fBase))
    | Sum.inr φAvg => Sum.inl ((g / (d ⬝ᵥ φAvg)) • φAvg)

/-- Core analysis shared by Lemma 3.2 and Lemma 3.4: running `feasibilityMWRun` with
`dualOnlyTSOracle` yields either a failing query `p` with `‖p‖₁ ≤ 1` and
`⟨d_residual, φ_residual⟩ < ε · g`, or an average potential `φAvg` whose rescaling
`(g / ⟨d, φAvg⟩) • φAvg` satisfies `IsDualFeasible G φ` and `⟨d, φ⟩ = g`. -/
private theorem ts_mw_decision_core [Nontrivial V] {α : ℝ} (P : DualOnlyPreconditioner G α)
    {d : V → ℝ} (hd : IsProperDemand d) {g ε : ℝ} (hg : 0 < g) (hε : 0 < ε) :
    match feasibilityMWRun (tsMatrix G) (ε / (2 * α ^ 2))
        (fun _ ↦ dualOnlyTSOracle G P d g ε)
        (feasibilityMWRounds (Fintype.card (DirectedEdge G)) ε α) with
    | Sum.inl (_, p) =>
      l1Norm p ≤ 1 ∧ tsResidualDemand G d g p ⬝ᵥ P.potential (tsResidualDemand G d g p) < ε * g
    | Sum.inr φAvg =>
      0 < d ⬝ᵥ φAvg ∧
        IsDualFeasible G ((g / (d ⬝ᵥ φAvg)) • φAvg) ∧
        d ⬝ᵥ ((g / (d ⬝ᵥ φAvg)) • φAvg) = g := by
  have : Nonempty (DirectedEdge G) := nonempty_directedEdge G
  have hα : 0 < α := lt_of_lt_of_le zero_lt_one (P.one_le_alpha G)
  have hspec : ∀ (t : ℕ) p φ, l1Norm p ≤ 1 → dualOnlyTSOracle G P d g ε p = some φ →
      p ⬝ᵥ (tsMatrix G *ᵥ φ) + (-(g⁻¹ • d)) ⬝ᵥ φ ≤ 0 - ε ∧ ‖tsMatrix G *ᵥ φ‖ ≤ α := by
    intro _ p φ _ hsome
    simp only [dualOnlyTSOracle] at hsome
    split_ifs at hsome with hge
    simp only [Option.some.injEq] at hsome
    subst hsome
    refine ⟨?_, ?_⟩
    · rw [ts_linearized_identity G d hg.ne', zero_sub]
      have hmul : g⁻¹ * (ε * g) ≤ g⁻¹ *
          (tsResidualDemand G d g p ⬝ᵥ P.potential (tsResidualDemand G d g p)) :=
        mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr hg.le)
      have hcancel : g⁻¹ * (ε * g) = ε := by
        rw [mul_comm ε g, ← mul_assoc, inv_mul_cancel₀ hg.ne', one_mul]
      linarith
    · rw [norm_tsMatrix_mulVec]
      exact P.dual_feas _ (isProperDemand_tsResidualDemand G hd g p)
  have hsharp := feasibilityMW_sharp (tsMatrix G) (-(g⁻¹ • d)) 0 hε hα
    (fun _ ↦ dualOnlyTSOracle G P d g ε) hspec
  cases hrun : feasibilityMWRun (tsMatrix G) (ε / (2 * α ^ 2))
      (fun _ ↦ dualOnlyTSOracle G P d g ε)
      (feasibilityMWRounds (Fintype.card (DirectedEdge G)) ε α) with
  | inl fail =>
    rcases fail with ⟨k, p⟩
    rw [hrun] at hsharp
    dsimp only at hsharp ⊢
    rcases hsharp with ⟨_, hp1, hnone⟩
    refine ⟨hp1, ?_⟩
    simp only [dualOnlyTSOracle] at hnone
    split_ifs at hnone with hge
    exact lt_of_not_ge hge
  | inr φAvg =>
    rw [hrun] at hsharp
    dsimp only at hsharp ⊢
    rw [norm_tsMatrix_mulVec, neg_dotProduct, smul_dotProduct, smul_eq_mul] at hsharp
    have hdot_pos : 0 < d ⬝ᵥ φAvg := by
      have h1 : ε / 4 ≤ g⁻¹ * (d ⬝ᵥ φAvg) := by linarith [dualNorm_nonneg G φAvg]
      have h2 : 0 < g⁻¹ * (d ⬝ᵥ φAvg) := by linarith
      have h3 : 0 < g * (g⁻¹ * (d ⬝ᵥ φAvg)) := mul_pos hg h2
      have h4 : g * (g⁻¹ * (d ⬝ᵥ φAvg)) = d ⬝ᵥ φAvg := by field_simp [hg.ne']
      linarith
    have hlam_pos : 0 < g / (d ⬝ᵥ φAvg) := div_pos hg hdot_pos
    refine ⟨hdot_pos, ?_, ?_⟩
    · rw [isDualFeasible_iff, dualNorm_smul, abs_of_pos hlam_pos]
      have hdn : dualNorm G φAvg ≤ g⁻¹ * (d ⬝ᵥ φAvg) := by linarith
      calc
        g / (d ⬝ᵥ φAvg) * dualNorm G φAvg
            ≤ g / (d ⬝ᵥ φAvg) * (g⁻¹ * (d ⬝ᵥ φAvg)) :=
              mul_le_mul_of_nonneg_left hdn hlam_pos.le
        _ = 1 := by field_simp [hg.ne', hdot_pos.ne']
    · rw [dotProduct_smul, smul_eq_mul]
      field_simp [hdot_pos.ne']

/-- **Lemma 3.2 (`lemma:primal-dual-boosting-to-eps`)**: Given a transshipment instance `(G, d)`,
guess `g ≥ 0`, accuracy `ε > 0`, and an `α`-approximate primal-dual preconditioner `P`,
`primalDualBoostDecision` queries `P` at most `⌈4 ε⁻² α² ln (2 m)⌉` times (plus one final query
for `f_residual` on oracle failure) and outputs either:
* `Sum.inl φ`: dual-feasible potentials (`‖W⁻¹ Bᵀ φ‖_∞ ≤ 1`) with `⟨d, φ⟩ ≥ g`, or
* `Sum.inr f`: a primal-feasible flow (`B f = d`) with `‖W f‖₁ ≤ (1 + ε) g`. -/
theorem primalDual_boosting_to_eps [Nontrivial V] {α : ℝ} (P : Preconditioner G α)
    {d : V → ℝ} (hd : IsProperDemand d) {g ε : ℝ} (hg : 0 ≤ g) (hε : 0 < ε) :
    match primalDualBoostDecision G P d g ε with
    | Sum.inl φ => IsDualFeasible G φ ∧ g ≤ d ⬝ᵥ φ
    | Sum.inr f => Routes G f d ∧ flowCost G f ≤ (1 + ε) * g := by
  unfold primalDualBoostDecision
  split_ifs with hg0
  · have hgeq : g = 0 := le_antisymm hg0 hg
    subst hgeq
    exact ⟨isDualFeasible_zero G, by simp⟩
  · push Not at hg0
    have hcore := ts_mw_decision_core G (P.toDualOnly G) hd hg0 hε
    dsimp only
    cases hrun : feasibilityMWRun (tsMatrix G) (ε / (2 * α ^ 2))
        (fun _ ↦ dualOnlyTSOracle G (P.toDualOnly G) d g ε)
        (feasibilityMWRounds (Fintype.card (DirectedEdge G)) ε α) with
    | inl fail =>
      rcases fail with ⟨k, p⟩
      rw [hrun] at hcore
      rcases hcore with ⟨hp1, hlt⟩
      let fBase := g • (invWeightMatrix G *ᵥ p)
      let dRes := tsResidualDemand G d g p
      have hdRes : IsProperDemand dRes := isProperDemand_tsResidualDemand G hd g p
      have hfRes_route : Routes G (P.flow dRes) dRes := P.routes dRes hdRes
      have hfRes_cost : flowCost G (P.flow dRes) ≤ ε * g := by
        have hsd := P.strong_duality dRes hdRes
        rw [Preconditioner.toDualOnly_potential] at hlt
        exact hsd.trans hlt.le
      refine ⟨?_, ?_⟩
      · change Routes G (fBase + P.flow dRes) d
        rw [routes_iff, Matrix.mulVec_add, (routes_iff G).mp hfRes_route]
        simp only [dRes, tsResidualDemand, fBase, add_sub_cancel]
      · change flowCost G (fBase + P.flow dRes) ≤ (1 + ε) * g
        have hbase : flowCost G fBase ≤ g := by
          rw [flowCost_smul, abs_of_pos hg0, flowCost_invWeight_mulVec]
          calc
            g * l1Norm p ≤ g * 1 := mul_le_mul_of_nonneg_left hp1 hg0.le
            _ = g := mul_one g
        have htri := flowCost_add_le G fBase (P.flow dRes)
        linarith
    | inr φAvg =>
      rw [hrun] at hcore
      exact ⟨hcore.2.1, hcore.2.2.ge⟩

/-- **Lemma 3.4 (`lemma:dual-only-boosting-to-eps`)**: Given a transshipment instance `(G, d)`,
guess `g ≥ 0`, accuracy `ε > 0`, and an `α`-approximate dual-only preconditioner `P`,
`dualOnlyBoostDecision` runs `⌈4 ε⁻² α² ln (2 m)⌉` rounds (one preconditioner query per round)
and outputs either:
* `Sum.inl φ`: dual-feasible potentials (`‖W⁻¹ Bᵀ φ‖_∞ ≤ 1`) with `⟨d, φ⟩ ≥ g`, or
* `Sum.inr f`: a flow `f` with `‖W f‖₁ ≤ g` and residual cost `‖d - B f‖_OPT ≤ ε · g`. -/
theorem dualOnly_boosting_to_eps [Nontrivial V] {α : ℝ} (P : DualOnlyPreconditioner G α)
    {d : V → ℝ} (hd : IsProperDemand d) {g ε : ℝ} (hg : 0 ≤ g) (hε : 0 < ε) :
    match dualOnlyBoostDecision G P d g ε with
    | Sum.inl φ => IsDualFeasible G φ ∧ g ≤ d ⬝ᵥ φ
    | Sum.inr f => flowCost G f ≤ g ∧ optCost G (d - incidenceMatrix G *ᵥ f) ≤ ε * g := by
  unfold dualOnlyBoostDecision
  split_ifs with hg0
  · have hgeq : g = 0 := le_antisymm hg0 hg
    subst hgeq
    exact ⟨isDualFeasible_zero G, by simp⟩
  · push Not at hg0
    have hcore := ts_mw_decision_core G P hd hg0 hε
    dsimp only
    cases hrun : feasibilityMWRun (tsMatrix G) (ε / (2 * α ^ 2))
        (fun _ ↦ dualOnlyTSOracle G P d g ε)
        (feasibilityMWRounds (Fintype.card (DirectedEdge G)) ε α) with
    | inl fail =>
      rcases fail with ⟨k, p⟩
      rw [hrun] at hcore
      rcases hcore with ⟨hp1, hlt⟩
      let fStar := g • (invWeightMatrix G *ᵥ p)
      let dRes := tsResidualDemand G d g p
      have hdRes : IsProperDemand dRes := isProperDemand_tsResidualDemand G hd g p
      obtain ⟨fRes, hfRes_route, hfRes_sd⟩ := P.exists_primal dRes hdRes
      refine ⟨?_, ?_⟩
      · change flowCost G fStar ≤ g
        rw [flowCost_smul, abs_of_pos hg0, flowCost_invWeight_mulVec]
        calc
          g * l1Norm p ≤ g * 1 := mul_le_mul_of_nonneg_left hp1 hg0.le
          _ = g := mul_one g
      · change optCost G dRes ≤ ε * g
        exact (optCost_le_flowCost G hfRes_route).trans (hfRes_sd.trans hlt.le)
    | inr φAvg =>
      rw [hrun] at hcore
      exact ⟨hcore.2.1, hcore.2.2.ge⟩

end DecisionBoosting

section Algo3RescalingNote

/-! ### Formalization Note Witness for Algorithm 3 Step 4 (`main.tex:645`)

Step 4 of Algorithm 3 (`main.tex:645`) outputs the unscaled average `(1 / T) • φ_*`, omitting the
rescaling step from the proof of Lemma 3.2 (`main.tex:339`). On the single unit-weight edge on
`Fin 2` with `d = ![1, -1]`, `g = 1/2`, `ε = 1/4`, and a valid `2`-approximate preconditioner
returning `φ(d') = ![2 * sign (d' 0), 0]`, every MW round returns `![2, 0]`, so the unscaled
average `![2, 0]` has dual norm `2 > 1` (not dual feasible). Rescaling by `g / ⟨d, φ_avg⟩` (as in
`primalDualBoostDecision` and `dualOnlyBoostDecision`) restores dual feasibility.
-/

/-- The single unit-weight edge on two vertices `Fin 2`. -/
private def singleEdgeGraph : WeightedGraph (Fin 2) where
  graph := ⊤
  weight := fun _ ↦ 1
  weight_pos _ _ _ := zero_lt_one
  connected := SimpleGraph.connected_top

private local instance instDecidableRelSingleEdge : DecidableRel singleEdgeGraph.graph.Adj :=
  fun u v ↦ show Decidable (u ≠ v) from inferInstance

/-- The unique directed edge `(0, 1)` of `singleEdgeGraph`. -/
private def singleEdge : DirectedEdge singleEdgeGraph :=
  ⟨0, 1, by decide, by decide⟩

/-- Every directed edge of `singleEdgeGraph` equals `singleEdge`. -/
private theorem eq_singleEdge (e : DirectedEdge singleEdgeGraph) : e = singleEdge := by
  ext
  · have hlt : e.src.1 < e.dst.1 := e.lt
    have h1 : e.dst.1 < 2 := e.dst.2
    change e.src.1 = 0
    omega
  · have hlt : e.src.1 < e.dst.1 := e.lt
    have h1 : e.dst.1 < 2 := e.dst.2
    change e.dst.1 = 1
    omega

/-- A valid `2`-approximate primal-dual preconditioner on `singleEdgeGraph` whose potentials have
dual norm `2` on every nonzero proper demand. -/
private noncomputable def scaledSingleEdgePreconditioner : Preconditioner singleEdgeGraph 2 where
  flow d := fun _ ↦ d 0
  potential d := ![2 * Real.sign (d 0), 0]
  routes d hd := by
    rw [routes_iff]
    funext v
    have hsum : d 0 + d 1 = 0 := by
      simpa only [isProperDemand_iff, Fin.sum_univ_two] using hd
    have huniq : (univ : Finset (DirectedEdge singleEdgeGraph)) = {singleEdge} := by
      ext e
      simp [eq_singleEdge e]
    simp only [Matrix.mulVec, dotProduct, huniq, sum_singleton, incidenceMatrix_apply, singleEdge]
    fin_cases v
    · simp
    · change ((if (1 : Fin 2) = 0 then (1 : ℝ) else 0) - if (1 : Fin 2) = 1 then 1 else 0) *
          d 0 = d 1
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [hne, ↓reduceIte, zero_sub, neg_one_mul]
      linarith
  dual_feas d _ := by
    rw [dualNorm_le_iff singleEdgeGraph (by norm_num : (0 : ℝ) ≤ 2)]
    intro e
    rw [eq_singleEdge e, DirectedEdge.weight_eq]
    have hw : singleEdgeGraph.weight s(singleEdge.src, singleEdge.dst) = 1 := rfl
    rw [hw, mul_one]
    simp only [singleEdge, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hsign : |Real.sign (d 0)| ≤ 1 := by
      rcases lt_trichotomy (d 0) 0 with h | h | h
      · simp [Real.sign_of_neg h]
      · simp [h]
      · simp [Real.sign_of_pos h]
    linarith
  strong_duality d _ := by
    have huniq : (univ : Finset (DirectedEdge singleEdgeGraph)) = {singleEdge} := by
      ext e
      simp [eq_singleEdge e]
    rw [flowCost_eq, huniq, sum_singleton, DirectedEdge.weight_eq]
    have hw : singleEdgeGraph.weight s(singleEdge.src, singleEdge.dst) = 1 := rfl
    rw [hw, one_mul]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
      add_zero]
    have hsign : d 0 * Real.sign (d 0) = |d 0| := by
      rcases lt_trichotomy (d 0) 0 with h | h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · simp [h]
      · rw [Real.sign_of_pos h, abs_of_pos h]; ring
    have habs : 0 ≤ |d 0| := abs_nonneg _
    linarith [hsign]

/-- **Formalization Note Witness (Algorithm 3 Step 4 rescaling, `main.tex:645`)**:
There exist a connected unit-weight graph `G` on `Fin 2`, a valid `2`-approximate primal-dual
preconditioner `P`, and a proper demand `d` such that with `g = 1/2` and `ε = 1/4`, Algorithm 3's
MW loop succeeds and returns an unscaled average potential `φAvg` that fails dual feasibility
(`¬ IsDualFeasible G φAvg`). -/
theorem algo3_unscaled_not_dualFeasible :
    ∃ (G : WeightedGraph (Fin 2)) (_ : DecidableRel G.graph.Adj)
      (P : Preconditioner G 2) (d : Fin 2 → ℝ) (φAvg : Fin 2 → ℝ),
      IsProperDemand d ∧
      feasibilityMWRun (tsMatrix G) ((1 / 4 : ℝ) / (2 * (2 : ℝ) ^ 2))
        (fun _ ↦ dualOnlyTSOracle G (P.toDualOnly G) d (1 / 2) (1 / 4))
        (feasibilityMWRounds (Fintype.card (DirectedEdge G)) (1 / 4) 2) = Sum.inr φAvg ∧
      ¬ IsDualFeasible G φAvg := by
  let G := singleEdgeGraph
  let P := scaledSingleEdgePreconditioner
  let d : Fin 2 → ℝ := ![1, -1]
  let g : ℝ := 1 / 2
  let ε : ℝ := 1 / 4
  let T := feasibilityMWRounds (Fintype.card (DirectedEdge G)) ε 2
  let β := ε / (2 * (2 : ℝ) ^ 2)
  have huniq : (univ : Finset (DirectedEdge G)) = {singleEdge} := by
    ext e
    simp [G, eq_singleEdge e]
  have hw : singleEdge.weight = 1 := DirectedEdge.weight_eq singleEdge
  have horacle : ∀ p : DirectedEdge G → ℝ, l1Norm p ≤ 1 →
      dualOnlyTSOracle G (P.toDualOnly G) d g ε p = some ![2, 0] := by
    intro p hp1
    have hp_abs : |p singleEdge| ≤ 1 := by
      rw [l1Norm_eq, huniq, sum_singleton] at hp1
      exact hp1
    have hdres0 : tsResidualDemand G d g p 0 = 1 - (1 / 2) * p singleEdge := by
      rw [tsResidualDemand]
      simp only [d, g, Pi.sub_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero]
      rw [Matrix.mulVec, dotProduct, huniq, sum_singleton, incidenceMatrix_apply,
        invWeightMatrix_mulVec_apply, hw, inv_one, one_mul]
      have hsrc : singleEdge.src = 0 := rfl
      have hdst : singleEdge.dst = 1 := rfl
      have hne : (0 : Fin 2) ≠ 1 := by decide
      simp only [hsrc, hdst, ↓reduceIte, hne]
      ring
    have hdres0_pos : 0 < tsResidualDemand G d g p 0 := by
      rw [hdres0]
      linarith [(abs_le.mp hp_abs).2]
    have hpot : (P.toDualOnly G).potential (tsResidualDemand G d g p) = ![2, 0] := by
      rw [Preconditioner.toDualOnly_potential]
      change ![2 * Real.sign (tsResidualDemand G d g p 0), 0] = ![2, 0]
      rw [Real.sign_of_pos hdres0_pos, mul_one]
    have hdot : ε * g ≤ tsResidualDemand G d g p ⬝ᵥ ![2, 0] := by
      simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, add_zero, hdres0, ε, g]
      linarith [(abs_le.mp hp_abs).2]
    simp only [dualOnlyTSOracle, hpot, hdot, ↓reduceIte]
  have hloop : ∀ k : ℕ,
      feasibilityMWLoop (tsMatrix G) β (fun _ ↦ dualOnlyTSOracle G (P.toDualOnly G) d g ε) k =
        Sum.inr ((k : ℝ) • (![2, 0] : Fin 2 → ℝ)) := by
    intro k
    induction k with
    | zero => simp [feasibilityMWLoop_zero]
    | succ k ih =>
      rw [feasibilityMWLoop_succ, ih]
      dsimp only
      have : Nonempty (DirectedEdge G) := ⟨singleEdge⟩
      rw [horacle _ (l1Norm_feasibilityMWQuery_le_one _ _ _)]
      dsimp only
      congr 1
      ext i
      push_cast
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hT1 : 1 ≤ T :=
    one_le_feasibilityMWRounds (Fintype.card_pos_iff.mpr ⟨singleEdge⟩) (by norm_num) (by norm_num)
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  refine ⟨G, inferInstance, P, d, ![2, 0], ?_, ?_, ?_⟩
  · rw [isProperDemand_iff, Fin.sum_univ_two]
    simp [d]
  · change feasibilityMWRun (tsMatrix G) β
        (fun _ ↦ dualOnlyTSOracle G (P.toDualOnly G) d g ε) T = Sum.inr ![2, 0]
    rw [feasibilityMWRun_eq, hloop T]
    dsimp only
    congr 1
    rw [smul_smul, inv_mul_cancel₀ hTpos.ne', one_smul]
  · intro hfeas
    have hle := (dualNorm_le_iff G zero_le_one).mp ((isDualFeasible_iff G).mp hfeas) singleEdge
    rw [hw, one_mul] at hle
    have hsrc : singleEdge.src = 0 := rfl
    have hdst : singleEdge.dst = 1 := rfl
    rw [hsrc, hdst] at hle
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero] at hle
    norm_num at hle

end Algo3RescalingNote

section GeometricBinarySearch

/-- Number of geometric-midpoint binary search steps `K = clog₂ ⌈ln R / ln (1 + δ)⌉` sufficient
to reduce an initial multiplicative ratio `R ≥ 1` below `1 + δ` (for `δ > 0`). -/
noncomputable def geomSearchSteps (R δ : ℝ) : ℕ :=
  Nat.clog 2 ⌈Real.log R / Real.log (1 + δ)⌉₊

/-- After `K = geomSearchSteps R δ` halvings of the log-ratio, `R ≤ (1 + δ) ^ (2 ^ K)`. -/
theorem le_pow_two_pow_geomSearchSteps {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) :
    R ≤ (1 + δ) ^ (2 ^ geomSearchSteps R δ) := by
  have h1δ : 1 < 1 + δ := by linarith
  have hlog_pos : 0 < Real.log (1 + δ) := Real.log_pos h1δ
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hceil : Real.log R / Real.log (1 + δ) ≤ (⌈Real.log R / Real.log (1 + δ)⌉₊ : ℝ) :=
    Nat.le_ceil _
  have hclog : (⌈Real.log R / Real.log (1 + δ)⌉₊ : ℝ) ≤
      ((2 ^ geomSearchSteps R δ : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) _
  have hmul : Real.log R ≤ ((2 ^ geomSearchSteps R δ : ℕ) : ℝ) * Real.log (1 + δ) := by
    have h1 := hceil.trans hclog
    rw [div_le_iff₀ hlog_pos] at h1
    exact h1
  rw [← Real.log_pow] at hmul
  have hexp := Real.exp_le_exp.mpr hmul
  rwa [Real.exp_log hR_pos, Real.exp_log (by positivity)] at hexp

/-- If `r ^ (2 ^ K) ≤ (1 + δ) ^ (2 ^ K)` with `0 < δ`, then `r ≤ 1 + δ`. -/
theorem le_of_pow_two_pow_le {r δ : ℝ} {K : ℕ} (hδ : 0 < δ)
    (hpow : r ^ (2 ^ K) ≤ (1 + δ) ^ (2 ^ K)) : r ≤ 1 + δ :=
  le_of_pow_le_pow_left₀ (by positivity : 2 ^ K ≠ 0) (by linarith) hpow

end GeometricBinarySearch

section PrimalDualBooster

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : WeightedGraph V) [DecidableRel G.graph.Adj]

/-- One step of the primal-dual geometric binary search: queries `primalDualBoostDecision` at
`g = √(lo * hi)` and updates either the lower bound `(lo, φ)` or the upper bound `(hi, f)`. -/
private noncomputable def primalDualSearchStep {α : ℝ} (P : Preconditioner G α)
    (d : V → ℝ) (δ : ℝ)
    (st : (ℝ × ℝ) × ((V → ℝ) × (DirectedEdge G → ℝ))) :
    (ℝ × ℝ) × ((V → ℝ) × (DirectedEdge G → ℝ)) :=
  let lo := st.1.1
  let hi := st.1.2
  let φ := st.2.1
  let f := st.2.2
  let g := Real.sqrt (lo * hi)
  match primalDualBoostDecision G P d g δ with
  | Sum.inl φ' => ((g, hi), (φ', f))
  | Sum.inr f' => ((lo, g), (φ, f'))

/-- `K` iterations of the primal-dual geometric binary search. -/
private noncomputable def primalDualSearchLoop {α : ℝ} (P : Preconditioner G α)
    (d : V → ℝ) (δ : ℝ)
    (st₀ : (ℝ × ℝ) × ((V → ℝ) × (DirectedEdge G → ℝ))) :
    ℕ → (ℝ × ℝ) × ((V → ℝ) × (DirectedEdge G → ℝ))
  | 0 => st₀
  | k + 1 => primalDualSearchStep G P d δ (primalDualSearchLoop P d δ st₀ k)

/-- **Corollary 3.3 algorithm (`corollary:primal-dual-ts-booster`)**: boosts an `α`-approximate
primal-dual preconditioner `P` to a `(1 + ε)`-approximate primal-dual pair `(f, φ)` by binary
searching on `g ∈ [M₀ / α, M₀]` where `M₀ = ⟨d, P.potential d⟩`. -/
noncomputable def primalDualBoost {α : ℝ} (P : Preconditioner G α)
    (d : V → ℝ) (ε : ℝ) : (DirectedEdge G → ℝ) × (V → ℝ) :=
  let M₀ := d ⬝ᵥ P.potential d
  if M₀ ≤ 0 then
    (P.flow d, 0)
  else
    let δ := min (ε / 3) (1 / 3)
    let K := geomSearchSteps α δ
    let st₀ := ((M₀ / α, M₀), (α⁻¹ • P.potential d, P.flow d))
    let stK := primalDualSearchLoop G P d δ st₀ K
    (stK.2.2, stK.2.1)

/-- Query count of `primalDualBoost`: at most `1` initial preconditioner query plus
`K = geomSearchSteps α (min (ε/3) (1/3))` calls to `primalDualBoostDecision`, each using
`⌈4 δ⁻² α² ln (2 m)⌉ + 1` preconditioner queries. -/
noncomputable def primalDualBoostQueries (α ε : ℝ) : ℕ :=
  let δ := min (ε / 3) (1 / 3)
  1 + geomSearchSteps α δ * (feasibilityMWRounds (Fintype.card (DirectedEdge G)) δ α + 1)

/-- **Corollary 3.3 (`corollary:primal-dual-ts-booster`)**: Given any transshipment instance
`(G, d)` on a nontrivial graph, `ε > 0`, and an `α`-approximate primal-dual preconditioner `P`,
`primalDualBoost` computes a feasible primal-dual pair `(f, φ)` satisfying
`(1 + ε)⁻¹ ‖d‖_OPT ≤ ⟨d, φ⟩ ≤ ‖d‖_OPT ≤ ‖W f‖₁ ≤ (1 + ε) ‖d‖_OPT`. -/
theorem primalDual_ts_booster [Nontrivial V] {α : ℝ} (P : Preconditioner G α)
    {d : V → ℝ} (hd : IsProperDemand d) {ε : ℝ} (hε : 0 < ε) :
    Routes G (primalDualBoost G P d ε).1 d ∧
      IsDualFeasible G (primalDualBoost G P d ε).2 ∧
      (1 + ε)⁻¹ * optCost G d ≤ d ⬝ᵥ (primalDualBoost G P d ε).2 ∧
      d ⬝ᵥ (primalDualBoost G P d ε).2 ≤ optCost G d ∧
      optCost G d ≤ flowCost G (primalDualBoost G P d ε).1 ∧
      flowCost G (primalDualBoost G P d ε).1 ≤ (1 + ε) * optCost G d := by
  have hα1 : 1 ≤ α := (P.toDualOnly G).one_le_alpha G
  have hα : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  have hchain := P.approx_chain G hα hd
  dsimp only [primalDualBoost]
  split_ifs with hM₀
  · have hopt0 : optCost G d = 0 := le_antisymm (hchain.1.trans (hchain.2.1.trans hM₀))
      (optCost_nonneg G d)
    have hfc0 : flowCost G (P.flow d) = 0 :=
      le_antisymm (hchain.2.1.trans hM₀) (flowCost_nonneg G _)
    refine ⟨P.routes d hd, isDualFeasible_zero G, ?_, ?_, ?_, ?_⟩ <;> simp [hopt0, hfc0]
  · push Not at hM₀
    let M₀ := d ⬝ᵥ P.potential d
    let δ := min (ε / 3) (1 / 3)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ_sq : (1 + δ) ^ 2 ≤ 1 + ε := by
      have h1 : δ ≤ ε / 3 := min_le_left _ _
      have h2 : δ ≤ 1 / 3 := min_le_right _ _
      nlinarith
    let K := geomSearchSteps α δ
    let st₀ := ((M₀ / α, M₀), (α⁻¹ • P.potential d, P.flow d))
    have hinv : ∀ k : ℕ,
        let st := primalDualSearchLoop G P d δ st₀ k
        0 < st.1.1 ∧ st.1.1 ≤ st.1.2 ∧
          (st.1.2 / st.1.1) ^ (2 ^ k) = α ∧
          IsDualFeasible G st.2.1 ∧ st.1.1 ≤ d ⬝ᵥ st.2.1 ∧
          Routes G st.2.2 d ∧ flowCost G st.2.2 ≤ (1 + δ) * st.1.2 := by
      intro k
      induction k with
      | zero =>
        simp only [primalDualSearchLoop, st₀]
        refine ⟨div_pos hM₀ hα, ?_, ?_, ?_, ?_, P.routes d hd, ?_⟩
        · rw [div_le_iff₀ hα]
          nlinarith
        · simp only [pow_zero, pow_one]
          rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hM₀.ne']
        · simpa only [Preconditioner.toDualOnly_potential] using
            (P.toDualOnly G).isDualFeasible_inv_smul G hα hd
        · rw [dotProduct_smul, smul_eq_mul, div_eq_inv_mul]
        · nlinarith [hchain.2.1, hM₀]
      | succ k ih =>
        rcases ih with ⟨hlo_pos, hlo_hi, hrat, hφ_feas, hφ_val, hf_route, hf_cost⟩
        let st := primalDualSearchLoop G P d δ st₀ k
        have hlo_pos' : 0 < st.1.1 := hlo_pos
        let g := Real.sqrt (st.1.1 * st.1.2)
        have hhi_pos : 0 < st.1.2 := lt_of_lt_of_le hlo_pos' hlo_hi
        have hg_pos : 0 < g := Real.sqrt_pos.mpr (mul_pos hlo_pos' hhi_pos)
        have hlo_le_g : st.1.1 ≤ g := by
          rw [← Real.sqrt_sq hlo_pos'.le]
          exact Real.sqrt_le_sqrt (by nlinarith)
        have hg_le_hi : g ≤ st.1.2 := by
          rw [← Real.sqrt_sq hhi_pos.le]
          exact Real.sqrt_le_sqrt (by nlinarith)
        have hdec := primalDual_boosting_to_eps G P hd hg_pos.le hδ
        dsimp only
        rw [primalDualSearchLoop]
        change let st' := primalDualSearchStep G P d δ st; _
        simp only [primalDualSearchStep]
        cases hres : primalDualBoostDecision G P d g δ with
        | inl φ' =>
          rw [hres] at hdec
          dsimp only at hdec
          refine ⟨hg_pos, hg_le_hi, ?_, hdec.1, hdec.2, hf_route, hf_cost⟩
          have hsq : (st.1.2 / g) ^ 2 = st.1.2 / st.1.1 := by
            rw [div_pow, Real.sq_sqrt (mul_pos hlo_pos' hhi_pos).le]
            field_simp [hlo_pos'.ne', hhi_pos.ne']
          rw [pow_succ', pow_mul, hsq, hrat]
        | inr f' =>
          rw [hres] at hdec
          dsimp only at hdec
          refine ⟨hlo_pos', hlo_le_g, ?_, hφ_feas, hφ_val, hdec.1, hdec.2⟩
          have hsq : (g / st.1.1) ^ 2 = st.1.2 / st.1.1 := by
            rw [div_pow, Real.sq_sqrt (mul_pos hlo_pos' hhi_pos).le]
            field_simp [hlo_pos'.ne', hhi_pos.ne']
          rw [pow_succ', pow_mul, hsq, hrat]
    rcases hinv K with ⟨hlo_pos, hlo_hi, hrat, hφ_feas, hφ_val, hf_route, hf_cost⟩
    let stK := primalDualSearchLoop G P d δ st₀ K
    have hrat_le : stK.1.2 / stK.1.1 ≤ 1 + δ := by
      apply le_of_pow_two_pow_le hδ
      rw [hrat]
      exact le_pow_two_pow_geomSearchSteps hα1 hδ
    have hhi_le : stK.1.2 ≤ (1 + δ) * stK.1.1 := (div_le_iff₀ hlo_pos).mp hrat_le
    have hopt_lb : stK.1.1 ≤ optCost G d :=
      hφ_val.trans (dotProduct_le_optCost G hd hφ_feas)
    have hopt_ub : optCost G d ≤ (1 + δ) * stK.1.2 :=
      (optCost_le_flowCost G hf_route).trans hf_cost
    have h1ε_pos : 0 < 1 + ε := by linarith
    refine ⟨hf_route, hφ_feas, ?_, dotProduct_le_optCost G hd hφ_feas,
      optCost_le_flowCost G hf_route, ?_⟩
    · calc
        (1 + ε)⁻¹ * optCost G d ≤ (1 + ε)⁻¹ * ((1 + δ) ^ 2 * stK.1.1) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h1ε_pos.le)
          calc
            optCost G d ≤ (1 + δ) * stK.1.2 := hopt_ub
            _ ≤ (1 + δ) * ((1 + δ) * stK.1.1) :=
              mul_le_mul_of_nonneg_left hhi_le (by linarith)
            _ = (1 + δ) ^ 2 * stK.1.1 := by ring
        _ ≤ (1 + ε)⁻¹ * ((1 + ε) * stK.1.1) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h1ε_pos.le)
          exact mul_le_mul_of_nonneg_right hδ_sq hlo_pos.le
        _ = stK.1.1 := by field_simp [h1ε_pos.ne']
        _ ≤ d ⬝ᵥ stK.2.1 := hφ_val
    · calc
        flowCost G stK.2.2 ≤ (1 + δ) * stK.1.2 := hf_cost
        _ ≤ (1 + δ) * ((1 + δ) * stK.1.1) := mul_le_mul_of_nonneg_left hhi_le (by linarith)
        _ = (1 + δ) ^ 2 * stK.1.1 := by ring
        _ ≤ (1 + ε) * stK.1.1 := mul_le_mul_of_nonneg_right hδ_sq hlo_pos.le
        _ ≤ (1 + ε) * optCost G d := mul_le_mul_of_nonneg_left hopt_lb h1ε_pos.le

end PrimalDualBooster

section DualOnlyBooster

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : WeightedGraph V) [DecidableRel G.graph.Adj]

/-- One step of the dual-only geometric binary search: queries `dualOnlyBoostDecision` at
`g = √(lo * hi)` and updates either the lower bound `(lo, φ)` or the upper bound `(hi, f)`. -/
private noncomputable def dualOnlySearchStep {α : ℝ} (P : DualOnlyPreconditioner G α)
    (d : V → ℝ) (δ : ℝ)
    (st : (ℝ × ℝ) × ((V → ℝ) × (DirectedEdge G → ℝ))) :
    (ℝ × ℝ) × ((V → ℝ) × (DirectedEdge G → ℝ)) :=
  let lo := st.1.1
  let hi := st.1.2
  let φ := st.2.1
  let f := st.2.2
  let g := Real.sqrt (lo * hi)
  match dualOnlyBoostDecision G P d g δ with
  | Sum.inl φ' => ((g, hi), (φ', f))
  | Sum.inr f' => ((lo, g), (φ, f'))

/-- `K` iterations of the dual-only geometric binary search. -/
private noncomputable def dualOnlySearchLoop {α : ℝ} (P : DualOnlyPreconditioner G α)
    (d : V → ℝ) (δ : ℝ)
    (st₀ : (ℝ × ℝ) × ((V → ℝ) × (DirectedEdge G → ℝ))) :
    ℕ → (ℝ × ℝ) × ((V → ℝ) × (DirectedEdge G → ℝ))
  | 0 => st₀
  | k + 1 => dualOnlySearchStep G P d δ (dualOnlySearchLoop P d δ st₀ k)

/-- **Corollary 3.5 algorithm (`corollary:dual-only-algorithm`)**: boosts an `α`-approximate
dual-only preconditioner `P` to an infeasible primal `f` and feasible dual `φ` satisfying
`(1 + ε)⁻¹ ‖d‖_OPT ≤ ⟨d, φ⟩ ≤ ‖W f‖₁ ≤ ‖d‖_OPT` and `‖d - B f‖_OPT ≤ ε ‖d‖_OPT`. -/
noncomputable def dualOnlyBoost {α : ℝ} (P : DualOnlyPreconditioner G α)
    (d : V → ℝ) (ε : ℝ) : (DirectedEdge G → ℝ) × (V → ℝ) :=
  let M₀ := d ⬝ᵥ P.potential d
  if M₀ ≤ 0 then
    (0, 0)
  else
    let δ := ε / (4 * (1 + ε))
    let f₀ :=
      match dualOnlyBoostDecision G P d (2 * M₀) δ with
      | Sum.inl _ => 0
      | Sum.inr f => f
    let K := geomSearchSteps (2 * α) δ
    let st₀ := ((M₀ / α, 2 * M₀), (α⁻¹ • P.potential d, f₀))
    let stK := dualOnlySearchLoop G P d δ st₀ K
    let fOut := (stK.1.1 / stK.1.2) • stK.2.2
    let φRaw := stK.2.1
    let c := min 1 (flowCost G fOut / (d ⬝ᵥ φRaw))
    (fOut, c • φRaw)

/-- Query count of `dualOnlyBoost`: `1` initial preconditioner query plus
`1 + geomSearchSteps (2 α) (ε / (4 (1 + ε)))` calls to `dualOnlyBoostDecision`. -/
noncomputable def dualOnlyBoostQueries (α ε : ℝ) : ℕ :=
  let δ := ε / (4 * (1 + ε))
  1 + (1 + geomSearchSteps (2 * α) δ) *
    feasibilityMWRounds (Fintype.card (DirectedEdge G)) δ α

/-- **Corollary 3.5 (`corollary:dual-only-algorithm`)**: Given any transshipment instance `(G, d)`
on a nontrivial graph, `ε > 0`, and an `α`-approximate dual-only preconditioner `P`,
`dualOnlyBoost` computes an (infeasible) primal flow `f` and a feasible dual `φ` such that
`(1 + ε)⁻¹ ‖d‖_OPT ≤ ⟨d, φ⟩ ≤ ‖W f‖₁ ≤ ‖d‖_OPT` and `‖d - B f‖_OPT ≤ ε ‖d‖_OPT`. -/
theorem dualOnly_ts_booster [Nontrivial V] {α : ℝ} (P : DualOnlyPreconditioner G α)
    {d : V → ℝ} (hd : IsProperDemand d) {ε : ℝ} (hε : 0 < ε) :
    IsDualFeasible G (dualOnlyBoost G P d ε).2 ∧
      (1 + ε)⁻¹ * optCost G d ≤ d ⬝ᵥ (dualOnlyBoost G P d ε).2 ∧
      d ⬝ᵥ (dualOnlyBoost G P d ε).2 ≤ flowCost G (dualOnlyBoost G P d ε).1 ∧
      flowCost G (dualOnlyBoost G P d ε).1 ≤ optCost G d ∧
      optCost G (d - incidenceMatrix G *ᵥ (dualOnlyBoost G P d ε).1) ≤ ε * optCost G d := by
  have hα1 : 1 ≤ α := P.one_le_alpha G
  have hα : 0 < α := lt_of_lt_of_le zero_lt_one hα1
  have hchain := P.approx_chain G hα hd
  dsimp only [dualOnlyBoost]
  split_ifs with hM₀
  · have hopt0 : optCost G d = 0 := le_antisymm (hchain.1.trans hM₀) (optCost_nonneg G d)
    refine ⟨isDualFeasible_zero G, ?_, ?_, ?_, ?_⟩ <;> simp [hopt0]
  · push Not at hM₀
    let M₀ := d ⬝ᵥ P.potential d
    let δ := ε / (4 * (1 + ε))
    have h1ε : 0 < 1 + ε := by linarith
    have hδ : 0 < δ := by positivity
    let f₀ :=
      match dualOnlyBoostDecision G P d (2 * M₀) δ with
      | Sum.inl _ => 0
      | Sum.inr f => f
    have hf₀_spec : flowCost G f₀ ≤ 2 * M₀ ∧
        optCost G (d - incidenceMatrix G *ᵥ f₀) ≤ δ * (2 * M₀) := by
      have hdec := dualOnly_boosting_to_eps G P hd (by linarith : 0 ≤ 2 * M₀) hδ
      simp only [f₀]
      cases hres : dualOnlyBoostDecision G P d (2 * M₀) δ with
      | inl φ =>
        rw [hres] at hdec
        have hdual := dotProduct_le_optCost G hd hdec.1
        linarith [hchain.1, hdec.2]
      | inr f =>
        rw [hres] at hdec
        exact hdec
    let K := geomSearchSteps (2 * α) δ
    let st₀ := ((M₀ / α, 2 * M₀), (α⁻¹ • P.potential d, f₀))
    have hinv : ∀ k : ℕ,
        let st := dualOnlySearchLoop G P d δ st₀ k
        0 < st.1.1 ∧ st.1.1 ≤ st.1.2 ∧
          (st.1.2 / st.1.1) ^ (2 ^ k) = 2 * α ∧
          IsDualFeasible G st.2.1 ∧ st.1.1 ≤ d ⬝ᵥ st.2.1 ∧
          flowCost G st.2.2 ≤ st.1.2 ∧
          optCost G (d - incidenceMatrix G *ᵥ st.2.2) ≤ δ * st.1.2 := by
      intro k
      induction k with
      | zero =>
        simp only [dualOnlySearchLoop, st₀]
        refine ⟨div_pos hM₀ hα, ?_, ?_, ?_, ?_, hf₀_spec.1, hf₀_spec.2⟩
        · rw [div_le_iff₀ hα]
          nlinarith
        · simp only [pow_zero, pow_one]
          rw [div_div_eq_mul_div, mul_assoc, mul_comm M₀ α, ← mul_assoc,
            mul_div_cancel_right₀ _ hM₀.ne']
        · exact P.isDualFeasible_inv_smul G hα hd
        · rw [dotProduct_smul, smul_eq_mul, div_eq_inv_mul]
      | succ k ih =>
        rcases ih with ⟨hlo_pos, hlo_hi, hrat, hφ_feas, hφ_val, hf_cost, hf_res⟩
        let st := dualOnlySearchLoop G P d δ st₀ k
        have hlo_pos' : 0 < st.1.1 := hlo_pos
        let g := Real.sqrt (st.1.1 * st.1.2)
        have hhi_pos : 0 < st.1.2 := lt_of_lt_of_le hlo_pos' hlo_hi
        have hg_pos : 0 < g := Real.sqrt_pos.mpr (mul_pos hlo_pos' hhi_pos)
        have hlo_le_g : st.1.1 ≤ g := by
          rw [← Real.sqrt_sq hlo_pos'.le]
          exact Real.sqrt_le_sqrt (by nlinarith)
        have hg_le_hi : g ≤ st.1.2 := by
          rw [← Real.sqrt_sq hhi_pos.le]
          exact Real.sqrt_le_sqrt (by nlinarith)
        have hdec := dualOnly_boosting_to_eps G P hd hg_pos.le hδ
        dsimp only
        rw [dualOnlySearchLoop]
        change let st' := dualOnlySearchStep G P d δ st; _
        simp only [dualOnlySearchStep]
        cases hres : dualOnlyBoostDecision G P d g δ with
        | inl φ' =>
          rw [hres] at hdec
          dsimp only at hdec
          refine ⟨hg_pos, hg_le_hi, ?_, hdec.1, hdec.2, hf_cost, hf_res⟩
          have hsq : (st.1.2 / g) ^ 2 = st.1.2 / st.1.1 := by
            rw [div_pow, Real.sq_sqrt (mul_pos hlo_pos' hhi_pos).le]
            field_simp [hlo_pos'.ne', hhi_pos.ne']
          rw [pow_succ', pow_mul, hsq, hrat]
        | inr f' =>
          rw [hres] at hdec
          dsimp only at hdec
          refine ⟨hlo_pos', hlo_le_g, ?_, hφ_feas, hφ_val, hdec.1, hdec.2⟩
          have hsq : (g / st.1.1) ^ 2 = st.1.2 / st.1.1 := by
            rw [div_pow, Real.sq_sqrt (mul_pos hlo_pos' hhi_pos).le]
            field_simp [hlo_pos'.ne', hhi_pos.ne']
          rw [pow_succ', pow_mul, hsq, hrat]
    rcases hinv K with ⟨hlo_pos, hlo_hi, hrat, hφ_feas, hφ_val, hf_cost, hf_res⟩
    let stK := dualOnlySearchLoop G P d δ st₀ K
    let fOut := (stK.1.1 / stK.1.2) • stK.2.2
    let φRaw := stK.2.1
    let c := min 1 (flowCost G fOut / (d ⬝ᵥ φRaw))
    have hhi_pos : 0 < stK.1.2 := lt_of_lt_of_le hlo_pos hlo_hi
    have h2α : 1 ≤ 2 * α := by linarith
    have hrat_le : stK.1.2 / stK.1.1 ≤ 1 + δ := by
      apply le_of_pow_two_pow_le hδ
      rw [hrat]
      exact le_pow_two_pow_geomSearchSteps h2α hδ
    have hhi_le : stK.1.2 ≤ (1 + δ) * stK.1.1 := (div_le_iff₀ hlo_pos).mp hrat_le
    have hlo_le_opt : stK.1.1 ≤ optCost G d :=
      hφ_val.trans (dotProduct_le_optCost G hd hφ_feas)
    have hopt_pos : 0 < optCost G d := lt_of_lt_of_le hlo_pos hlo_le_opt
    have hφRaw_pos : 0 < d ⬝ᵥ φRaw := lt_of_lt_of_le hlo_pos hφ_val
    have hratio_pos : 0 < stK.1.1 / stK.1.2 := div_pos hlo_pos hhi_pos
    have hratio_le1 : stK.1.1 / stK.1.2 ≤ 1 := (div_le_one hhi_pos).mpr hlo_hi
    have hfOut_le_opt : flowCost G fOut ≤ optCost G d := by
      calc
        flowCost G fOut = (stK.1.1 / stK.1.2) * flowCost G stK.2.2 := by
          rw [flowCost_smul, abs_of_pos hratio_pos]
        _ ≤ (stK.1.1 / stK.1.2) * stK.1.2 := mul_le_mul_of_nonneg_left hf_cost hratio_pos.le
        _ = stK.1.1 := div_mul_cancel₀ _ hhi_pos.ne'
        _ ≤ optCost G d := hlo_le_opt
    have hres_fOut : optCost G (d - incidenceMatrix G *ᵥ fOut) ≤ (2 * δ) * optCost G d := by
      have hdecomp : d - incidenceMatrix G *ᵥ fOut =
          (1 - stK.1.1 / stK.1.2) • d +
            (stK.1.1 / stK.1.2) • (d - incidenceMatrix G *ᵥ stK.2.2) := by
        ext v
        simp only [fOut, Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hdRes : IsProperDemand (d - incidenceMatrix G *ᵥ stK.2.2) :=
        hd.sub (isProperDemand_incidenceMatrix_mulVec G _)
      have h1sub_nonneg : 0 ≤ 1 - stK.1.1 / stK.1.2 := by linarith
      have h1sub_le_δ : 1 - stK.1.1 / stK.1.2 ≤ δ := by
        have h1 : stK.1.2 - stK.1.1 ≤ δ * stK.1.1 := by linarith
        have h2 : stK.1.2 - stK.1.1 ≤ δ * stK.1.2 := by nlinarith
        have h3 : (stK.1.2 - stK.1.1) / stK.1.2 ≤ δ := (div_le_iff₀ hhi_pos).mpr h2
        rw [sub_div, div_self hhi_pos.ne'] at h3
        exact h3
      rw [hdecomp]
      calc
        optCost G ((1 - stK.1.1 / stK.1.2) • d +
            (stK.1.1 / stK.1.2) • (d - incidenceMatrix G *ᵥ stK.2.2))
            ≤ optCost G ((1 - stK.1.1 / stK.1.2) • d) +
              optCost G ((stK.1.1 / stK.1.2) • (d - incidenceMatrix G *ᵥ stK.2.2)) :=
              optCost_add_le G (hd.smul _) (hdRes.smul _)
        _ = (1 - stK.1.1 / stK.1.2) * optCost G d +
            (stK.1.1 / stK.1.2) * optCost G (d - incidenceMatrix G *ᵥ stK.2.2) := by
            rw [optCost_smul G _ hd, optCost_smul G _ hdRes, abs_of_nonneg h1sub_nonneg,
              abs_of_pos hratio_pos]
        _ ≤ δ * optCost G d + (stK.1.1 / stK.1.2) * (δ * stK.1.2) := by
            have hA := mul_le_mul_of_nonneg_right h1sub_le_δ (optCost_nonneg G d)
            have hB := mul_le_mul_of_nonneg_left hf_res hratio_pos.le
            linarith
        _ = δ * optCost G d + δ * stK.1.1 := by
            congr 1
            field_simp [hhi_pos.ne']
        _ ≤ δ * optCost G d + δ * optCost G d := by
            linarith [mul_le_mul_of_nonneg_left hlo_le_opt hδ.le]
        _ = (2 * δ) * optCost G d := by ring
    have h2δ_le_eps : 2 * δ ≤ ε := by
      simp only [δ]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    have hopt_le_fOut_add : optCost G d ≤ flowCost G fOut + (2 * δ) * optCost G d := by
      have hdecomp : d = incidenceMatrix G *ᵥ fOut + (d - incidenceMatrix G *ᵥ fOut) := by
        ext v; simp
      have htri := optCost_add_le G (isProperDemand_incidenceMatrix_mulVec G fOut)
        (hd.sub (isProperDemand_incidenceMatrix_mulVec G fOut))
      rw [← hdecomp] at htri
      have hbf : optCost G (incidenceMatrix G *ᵥ fOut) ≤ flowCost G fOut :=
        optCost_le_flowCost G (routes_self G fOut)
      linarith
    have hinv_le_1sub : (1 + ε)⁻¹ ≤ 1 - 2 * δ := by
      simp only [δ]
      rw [inv_eq_one_div, div_le_iff₀ h1ε]
      have hval : (1 - 2 * (ε / (4 * (1 + ε)))) * (1 + ε) = 1 + ε / 2 := by
        field_simp [h1ε.ne']
        ring
      linarith
    have hfOut_lb : (1 + ε)⁻¹ * optCost G d ≤ flowCost G fOut := by
      have h1 : (1 - 2 * δ) * optCost G d ≤ flowCost G fOut := by linarith
      calc
        (1 + ε)⁻¹ * optCost G d ≤ (1 - 2 * δ) * optCost G d :=
          mul_le_mul_of_nonneg_right hinv_le_1sub hopt_pos.le
        _ ≤ flowCost G fOut := h1
    have hopt_le_lo : optCost G d ≤ (1 + δ) ^ 2 * stK.1.1 := by
      have hdecomp : d = incidenceMatrix G *ᵥ stK.2.2 + (d - incidenceMatrix G *ᵥ stK.2.2) := by
        ext v; simp
      have htri := optCost_add_le G (isProperDemand_incidenceMatrix_mulVec G stK.2.2)
        (hd.sub (isProperDemand_incidenceMatrix_mulVec G stK.2.2))
      rw [← hdecomp] at htri
      have hbf : optCost G (incidenceMatrix G *ᵥ stK.2.2) ≤ flowCost G stK.2.2 :=
        optCost_le_flowCost G (routes_self G stK.2.2)
      calc
        optCost G d ≤ stK.1.2 + δ * stK.1.2 := by linarith
        _ = (1 + δ) * stK.1.2 := by ring
        _ ≤ (1 + δ) * ((1 + δ) * stK.1.1) := mul_le_mul_of_nonneg_left hhi_le (by linarith)
        _ = (1 + δ) ^ 2 * stK.1.1 := by ring
    have hδ_sq_le : (1 + δ) ^ 2 ≤ 1 + ε := by
      have hδ_le_eps4 : δ ≤ ε / 4 := by
        simp only [δ]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hδ_le_quarter : δ ≤ 1 / 4 := by
        simp only [δ]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      nlinarith
    have hφRaw_lb : (1 + ε)⁻¹ * optCost G d ≤ d ⬝ᵥ φRaw := by
      calc
        (1 + ε)⁻¹ * optCost G d ≤ (1 + ε)⁻¹ * ((1 + δ) ^ 2 * stK.1.1) :=
          mul_le_mul_of_nonneg_left hopt_le_lo (inv_nonneg.mpr h1ε.le)
        _ ≤ (1 + ε)⁻¹ * ((1 + ε) * stK.1.1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδ_sq_le hlo_pos.le)
            (inv_nonneg.mpr h1ε.le)
        _ = stK.1.1 := by field_simp [h1ε.ne']
        _ ≤ d ⬝ᵥ φRaw := hφ_val
    have hc_nonneg : 0 ≤ c :=
      le_min zero_le_one (div_nonneg (flowCost_nonneg G fOut) hφRaw_pos.le)
    have hc_le1 : c ≤ 1 := min_le_left _ _
    have hdot_c : d ⬝ᵥ (c • φRaw) = min (d ⬝ᵥ φRaw) (flowCost G fOut) := by
      rw [dotProduct_smul, smul_eq_mul]
      simp only [c, min_mul_of_nonneg _ _ hφRaw_pos.le, one_mul,
        div_mul_cancel₀ _ hφRaw_pos.ne']
    refine ⟨?_, ?_, ?_, hfOut_le_opt, ?_⟩
    · rw [isDualFeasible_iff, dualNorm_smul, abs_of_nonneg hc_nonneg]
      calc
        c * dualNorm G φRaw ≤ 1 * 1 :=
          mul_le_mul hc_le1 ((isDualFeasible_iff G).mp hφ_feas) (dualNorm_nonneg G φRaw) zero_le_one
        _ = 1 := one_mul 1
    · rw [hdot_c]
      exact le_min hφRaw_lb hfOut_lb
    · rw [hdot_c]
      exact min_le_right _ _
    · exact hres_fOut.trans (mul_le_mul_of_nonneg_right h2δ_le_eps (optCost_nonneg G d))

end DualOnlyBooster

section ResidualErrorReduction

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : WeightedGraph V) [DecidableRel G.graph.Adj]

/-- Number of residual-routing iterations `T = ⌈C ln n / ln 4⌉` for Appendix B Corollary B.1. -/
noncomputable def residualRounds (n : ℕ) (C : ℝ) : ℕ :=
  ⌈C * Real.log n / Real.log 4⌉₊

/-- Iterative residual-demand routing loop (`main.tex:664`): maintains `(d_i, ∑_{j < i} f_j)` by
calling `dualOnlyBoost` with accuracy `ε / 2` on the current residual demand `d_i`. -/
private noncomputable def residualLoop {α : ℝ} (P : DualOnlyPreconditioner G α)
    (ε : ℝ) (d : V → ℝ) : ℕ → (V → ℝ) × (DirectedEdge G → ℝ)
  | 0 => (d, 0)
  | k + 1 =>
    let st := residualLoop P ε d k
    let step := dualOnlyBoost G P st.1 (ε / 2)
    (st.1 - incidenceMatrix G *ᵥ step.1, st.2 + step.1)

/-- **Appendix B algorithm (`sec:reducing-residual-error`, `main.tex:653-674`)**:
applies `dualOnlyBoost` with accuracy `ε / 2` iteratively `T + 1` times (`T = ⌈C ln n / ln 4⌉`)
to reduce the residual transshipment cost to at most `n⁻ᶜ ‖d‖_OPT` while keeping `‖W f_*‖₁ ≤
(1 + ε) ‖d‖_OPT` and retaining the initial dual `φ_* = φ₀`. -/
noncomputable def residualBoost {α : ℝ} (P : DualOnlyPreconditioner G α)
    (d : V → ℝ) (ε C : ℝ) : (DirectedEdge G → ℝ) × (V → ℝ) :=
  let T := residualRounds (Fintype.card V) C
  let fStar := (residualLoop G P ε d (T + 1)).2
  let φStar := (dualOnlyBoost G P d (ε / 2)).2
  (fStar, φStar)

/-- **Appendix B Corollary (`sec:reducing-residual-error`, `main.tex:653-674`)**:
Given a transshipment instance `(G, d)` on a nontrivial graph, `0 < ε ≤ 1 / 2`, any `C : ℝ`
(generalizing `C > 0`), and an `α`-approximate dual-only preconditioner `P`, `residualBoost` runs
`T + 1 = ⌈C ln n / ln 4⌉ + 1` iterations of `dualOnlyBoost` and outputs `(f_*, φ_*)` satisfying:
* `IsDualFeasible G φ_*` and `(1 + ε)⁻¹ ‖d‖_OPT ≤ ⟨d, φ_*⟩ ≤ ‖d‖_OPT`,
* `‖W f_*‖₁ ≤ (1 + ε) ‖d‖_OPT`, and
* `‖d - B f_*‖_OPT ≤ n⁻ᶜ ‖d‖_OPT`. -/
theorem reducing_residual_error [Nontrivial V] {α : ℝ} (P : DualOnlyPreconditioner G α)
    {d : V → ℝ} (hd : IsProperDemand d) {ε : ℝ} (C : ℝ) (hε : 0 < ε) (hε_le : ε ≤ 1 / 2) :
    IsDualFeasible G (residualBoost G P d ε C).2 ∧
      (1 + ε)⁻¹ * optCost G d ≤ d ⬝ᵥ (residualBoost G P d ε C).2 ∧
      d ⬝ᵥ (residualBoost G P d ε C).2 ≤ optCost G d ∧
      flowCost G (residualBoost G P d ε C).1 ≤ (1 + ε) * optCost G d ∧
      optCost G (d - incidenceMatrix G *ᵥ (residualBoost G P d ε C).1) ≤
        ((Fintype.card V : ℝ) ^ (-C)) * optCost G d := by
  have hε2 : 0 < ε / 2 := by positivity
  have hε2_lt1 : ε / 2 < 1 := by linarith
  have h1sub_pos : 0 < 1 - ε / 2 := by linarith
  have hloop_inv : ∀ k : ℕ,
      let st := residualLoop G P ε d k
      IsProperDemand st.1 ∧
        st.1 = d - incidenceMatrix G *ᵥ st.2 ∧
        optCost G st.1 ≤ (ε / 2) ^ k * optCost G d ∧
        flowCost G st.2 ≤ (∑ i ∈ range k, (ε / 2) ^ i) * optCost G d := by
    intro k
    induction k with
    | zero =>
      simp [residualLoop, hd]
    | succ k ih =>
      rcases ih with ⟨hproper, hdiff, hopt_k, hcost_k⟩
      let st := residualLoop G P ε d k
      let step := dualOnlyBoost G P st.1 (ε / 2)
      have hstep := dualOnly_ts_booster G P hproper hε2
      refine ⟨hproper.sub (isProperDemand_incidenceMatrix_mulVec G _), ?_, ?_, ?_⟩
      · change st.1 - incidenceMatrix G *ᵥ step.1 = d - incidenceMatrix G *ᵥ (st.2 + step.1)
        rw [Matrix.mulVec_add, hdiff]
        ext v
        simp only [Pi.sub_apply, Pi.add_apply]
        ring
      · change optCost G (st.1 - incidenceMatrix G *ᵥ step.1) ≤ (ε / 2) ^ (k + 1) * optCost G d
        calc
          optCost G (st.1 - incidenceMatrix G *ᵥ step.1)
              ≤ (ε / 2) * optCost G st.1 := hstep.2.2.2.2
          _ ≤ (ε / 2) * ((ε / 2) ^ k * optCost G d) :=
              mul_le_mul_of_nonneg_left hopt_k hε2.le
          _ = (ε / 2) ^ (k + 1) * optCost G d := by rw [pow_succ']; ring
      · change flowCost G (st.2 + step.1) ≤ (∑ i ∈ range (k + 1), (ε / 2) ^ i) * optCost G d
        rw [sum_range_succ, add_mul]
        calc
          flowCost G (st.2 + step.1) ≤ flowCost G st.2 + flowCost G step.1 :=
            flowCost_add_le G _ _
          _ ≤ (∑ i ∈ range k, (ε / 2) ^ i) * optCost G d + optCost G st.1 :=
            add_le_add hcost_k hstep.2.2.2.1
          _ ≤ (∑ i ∈ range k, (ε / 2) ^ i) * optCost G d + (ε / 2) ^ k * optCost G d :=
            add_le_add le_rfl hopt_k
  let T := residualRounds (Fintype.card V) C
  rcases hloop_inv (T + 1) with ⟨_, hdiff, hopt_T, hcost_T⟩
  have hfirst := dualOnly_ts_booster G P hd hε2
  dsimp only [residualBoost]
  refine ⟨hfirst.1, ?_, hfirst.2.2.1.trans hfirst.2.2.2.1, ?_, ?_⟩
  · have hinv_le : (1 + ε)⁻¹ ≤ (1 + ε / 2)⁻¹ :=
      inv_anti₀ (by linarith) (by linarith)
    exact (mul_le_mul_of_nonneg_right hinv_le (optCost_nonneg G d)).trans hfirst.2.1
  · have hgeom : ∑ i ∈ range (T + 1), (ε / 2) ^ i ≤ 1 + ε := by
      have hsum : ∑ i ∈ range (T + 1), (ε / 2) ^ i = (1 - (ε / 2) ^ (T + 1)) / (1 - ε / 2) := by
        rw [geom_sum_eq hε2_lt1.ne, ← neg_div_neg_eq]
        congr 1 <;> ring
      rw [hsum, div_le_iff₀ h1sub_pos]
      have hpow_nonneg : 0 ≤ (ε / 2) ^ (T + 1) := by positivity
      nlinarith
    exact hcost_T.trans (mul_le_mul_of_nonneg_right hgeom (optCost_nonneg G d))
  · rw [← hdiff]
    have hcard_ge2 : (2 : ℝ) ≤ Fintype.card V := by
      exact_mod_cast Fintype.one_lt_card
    have hcard_pos : (0 : ℝ) < Fintype.card V := by linarith
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hT_ge : C * Real.log (Fintype.card V) / Real.log 4 ≤ (T : ℝ) := Nat.le_ceil _
    have hT1_mul : C * Real.log (Fintype.card V) ≤ ((T + 1 : ℕ) : ℝ) * Real.log 4 := by
      have h1 : C * Real.log (Fintype.card V) ≤ (T : ℝ) * Real.log 4 :=
        (div_le_iff₀ hlog4_pos).mp hT_ge
      push_cast
      nlinarith
    have hpow_le : (ε / 2) ^ (T + 1) ≤ (Fintype.card V : ℝ) ^ (-C) := by
      have h1 : (ε / 2) ^ (T + 1) ≤ (4⁻¹ : ℝ) ^ (T + 1) :=
        pow_le_pow_left₀ hε2.le (by linarith) _
      have h2 : (4⁻¹ : ℝ) ^ (T + 1) = Real.exp (-(((T + 1 : ℕ) : ℝ) * Real.log 4)) := by
        rw [inv_pow, Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
      have h3 : (Fintype.card V : ℝ) ^ (-C) =
          Real.exp (-(C * Real.log (Fintype.card V))) := by
        rw [Real.rpow_def_of_pos hcard_pos]
        ring_nf
      rw [h2] at h1
      rw [h3]
      exact h1.trans (Real.exp_le_exp.mpr (by linarith))
    exact hopt_T.trans (mul_le_mul_of_nonneg_right hpow_le (optCost_nonneg G d))

/-- **Appendix B Repair Corollary (`main.tex:676`)**: Given any `γ`-approximate primal routing
scheme (for example, MST routing with `γ = n`), combining `residualBoost` with routing the
residual demand yields a **feasible** primal flow `f` routing `d` with
`‖W f‖₁ ≤ (1 + 2 ε) ‖d‖_OPT`. -/
theorem repair_residual_flow [Nontrivial V] {α γ : ℝ} (P : DualOnlyPreconditioner G α)
    {d : V → ℝ} (hd : IsProperDemand d) {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hγ : 0 < γ)
    (repair : (V → ℝ) → (DirectedEdge G → ℝ))
    (hrepair : ∀ d', IsProperDemand d' →
      Routes G (repair d') d' ∧ flowCost G (repair d') ≤ γ * optCost G d') :
    ∃ (f : DirectedEdge G → ℝ),
      Routes G f d ∧ flowCost G f ≤ (1 + 2 * ε) * optCost G d := by
  have hcard_ge2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.one_lt_card
  have hcard_pos : (0 : ℝ) < Fintype.card V := by linarith
  have hlogn_pos : 0 < Real.log (Fintype.card V) := Real.log_pos (by linarith)
  let C : ℝ := max 1 (Real.log (γ / ε) / Real.log (Fintype.card V))
  have hpow_le : (Fintype.card V : ℝ) ^ (-C) ≤ ε / γ := by
    have hC_ge : Real.log (γ / ε) / Real.log (Fintype.card V) ≤ C := le_max_right _ _
    have hmul : Real.log (γ / ε) ≤ C * Real.log (Fintype.card V) :=
      (div_le_iff₀ hlogn_pos).mp hC_ge
    rw [Real.rpow_def_of_pos hcard_pos]
    have hinv : ε / γ = Real.exp (-Real.log (γ / ε)) := by
      rw [Real.exp_neg, Real.exp_log (div_pos hγ hε), inv_div]
    rw [hinv]
    apply Real.exp_le_exp.mpr
    linarith
  let res := residualBoost G P d ε C
  have hres := reducing_residual_error G P hd C hε hε_le
  let dRes := d - incidenceMatrix G *ᵥ res.1
  have hdRes : IsProperDemand dRes := hd.sub (isProperDemand_incidenceMatrix_mulVec G res.1)
  obtain ⟨hrep_route, hrep_cost⟩ := hrepair dRes hdRes
  refine ⟨res.1 + repair dRes, ?_, ?_⟩
  · rw [routes_iff, Matrix.mulVec_add, (routes_iff G).mp hrep_route]
    simp only [dRes, add_sub_cancel]
  · calc
      flowCost G (res.1 + repair dRes)
          ≤ flowCost G res.1 + flowCost G (repair dRes) := flowCost_add_le G _ _
      _ ≤ (1 + ε) * optCost G d + γ * optCost G dRes := add_le_add hres.2.2.2.1 hrep_cost
      _ ≤ (1 + ε) * optCost G d + γ * (((Fintype.card V : ℝ) ^ (-C)) * optCost G d) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hres.2.2.2.2 hγ.le)
      _ ≤ (1 + ε) * optCost G d + γ * ((ε / γ) * optCost G d) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow_le (optCost_nonneg G d)) hγ.le)
      _ = (1 + 2 * ε) * optCost G d := by field_simp [hγ.ne']; ring

end ResidualErrorReduction

end Papers.arxiv_2110_11723
