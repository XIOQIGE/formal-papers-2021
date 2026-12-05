module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duy Anh Nguyen, "Workload Balancing Among
   Heathcare Workers Under Uncertain Service Time Using Distributionally Robust Optimization",
   arXiv:2103.04166 (v1), https://arxiv.org/abs/2103.04166. Original paper copyright (c) 2021
   Duy Anh Nguyen, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Analysis.Convex.StdSimplex
public import Papers.arxiv_2103_04166.Approximation

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Generic Sequential Alternating Optimization Algorithm and Convergence

This module formalizes the generic sequential alternating algorithm for distributionally robust
fairness-constrained task allocation, its linear and mixed-binary linear programming subproblems,
objective monotonicity and convergence, finite-horizon stopping rule, and zero-slack feasibility
and lower-bound guarantees from `arXiv:2103.04166v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `scalingSimplexSet`, `uniformScalingMatrix`, `scalingSimplexSet_nonempty_iff`,
  `isPosScaling_of_mem_scalingSimplexSet`, `mem_stdSimplex_of_mem_scalingSimplexSet`,
  `convex_scalingSimplexSet`, `isClosed_scalingSimplexSet`, `isCompact_scalingSimplexSet`,
  `cvarFairAllocationSet_sum_inv_smul`
* `continuous_worstCaseWorkloadCVaR_scaling`, `IsScalingSubproblemOptimal`,
  `exists_isScalingSubproblemOptimal`, `IsExplicitScalingLPFeasible`, `IsExplicitScalingLPOptimal`,
  `exists_isExplicitScalingLPFeasible_iff`,
  `isExplicitScalingLPOptimal_iff_isScalingSubproblemOptimal`, `exists_isExplicitScalingLPOptimal`,
  `sInf_explicitScalingLP_eq`
* `penalizedAllocationObj`, `IsRelaxedAllocationFeasible`, `IsRelaxedAllocationOptimal`,
  `isRelaxedAllocationFeasible_max_zero`, `exists_isRelaxedAllocationOptimal`,
  `eq_max_zero_of_isRelaxedAllocationOptimal`, `IsRelaxedApproxReforFeasible`,
  `IsRelaxedApproxReforOptimal`, `exists_isRelaxedApproxReforFeasible_iff`,
  `isRelaxedApproxReforOptimal_iff_isRelaxedAllocationOptimal`, `exists_isRelaxedApproxReforOptimal`
* `IsGenericSeqTrajectory`, `seqObjVal`, `exists_isGenericSeqTrajectory`,
  `mem_scalingSimplexSet_of_isGenericSeqTrajectory`,
  `isRelaxedAllocationFeasible_succ_of_isGenericSeqTrajectory`,
  `monotone_seqObjVal_of_isGenericSeqTrajectory`,
  `bddAbove_range_seqObjVal_of_isGenericSeqTrajectory`,
  `tendsto_seqObjVal_of_isGenericSeqTrajectory`, `genericSeqStopStep`, `genericSeqStopStep_lt`,
  `genericSeqStopStep_spec_of_exists`, `eventually_genericSeqStopStep_lt_tol`,
  `isDRFairFeasible_and_le_of_isGenericSeqTrajectory_zero_slack`

## Source correspondence

* `Fair.tex` (`arXiv:2103.04166v1`, lines 333–393):
  ``, ``, ``, ``,
  ``.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2103_04166/Errata.lean`: in
`Fair.tex:365` (`arXiv:2103.04166v1`), the relative stopping test `|g_t - g_{t-1}| / g_t < θ`
requires `0 < g_t` when `g_t < 0` (guarded explicitly in `genericSeqStopStep`).
-/

public section

namespace Papers.arxiv_2103_04166

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

/-! ### 1. Normalized `δ`-bounded scaling simplex set `𝒮` -/

section ScalingSimplexSet

/-- Compact `δ`-bounded normalized scaling set `𝒮` of matrix pairs `(α, β)` with entries `≥ δ`
and unit sum over `J × J`. -/
def scalingSimplexSet (J : Type*) [Fintype J] (δ : ℝ) : Set (Matrix J J ℝ × Matrix J J ℝ) :=
  {p | (∑ j : J, ∑ j' : J, p.1 j j' = 1) ∧ (∑ j : J, ∑ j' : J, p.2 j j' = 1) ∧
    (∀ j j' : J, δ ≤ p.1 j j') ∧ ∀ j j' : J, δ ≤ p.2 j j'}
theorem scalingSimplexSet_def (J : Type*) [Fintype J] (δ : ℝ) :
    scalingSimplexSet J δ = {p | (∑ j : J, ∑ j' : J, p.1 j j' = 1) ∧
      (∑ j : J, ∑ j' : J, p.2 j j' = 1) ∧ (∀ j j' : J, δ ≤ p.1 j j') ∧
      ∀ j j' : J, δ ≤ p.2 j j'} := by rfl
@[simp, grind =]
theorem mem_scalingSimplexSet_iff {J : Type*} [Fintype J] {δ : ℝ}
    {p : Matrix J J ℝ × Matrix J J ℝ} :
    p ∈ scalingSimplexSet J δ ↔ (∑ j : J, ∑ j' : J, p.1 j j' = 1) ∧
      (∑ j : J, ∑ j' : J, p.2 j j' = 1) ∧ (∀ j j' : J, δ ≤ p.1 j j') ∧
      ∀ j j' : J, δ ≤ p.2 j j' := by exact Iff.rfl

/-- Uniform scaling matrix assigning constant weight `(|J|^2)⁻¹` to every worker pair `(j, j')`. -/
noncomputable def uniformScalingMatrix (J : Type*) [Fintype J] : Matrix J J ℝ :=
  Matrix.of fun _ _ ↦ ((Fintype.card J : ℝ) ^ 2)⁻¹
theorem uniformScalingMatrix_def (J : Type*) [Fintype J] :
    uniformScalingMatrix J = Matrix.of fun _ _ ↦ ((Fintype.card J : ℝ) ^ 2)⁻¹ := by rfl
@[simp, grind =]
theorem uniformScalingMatrix_apply (J : Type*) [Fintype J] (j j' : J) :
    uniformScalingMatrix J j j' = ((Fintype.card J : ℝ) ^ 2)⁻¹ := by rfl

/-- On `[Nonempty J]`, the entries of `uniformScalingMatrix J` sum to `1`. -/
theorem sum_uniformScalingMatrix (J : Type*) [Fintype J] [Nonempty J] :
    ∑ j : J, ∑ j' : J, uniformScalingMatrix J j j' = 1 := by
  have hcard : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  simp only [uniformScalingMatrix_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, ← sq, mul_inv_cancel₀ (pow_ne_zero 2 hcard.ne')]

/-- On `[Nonempty J]`, `(uniformScalingMatrix J, uniformScalingMatrix J)` is strictly positive. -/
theorem isPosScaling_uniformScalingMatrix (J : Type*) [Fintype J] [Nonempty J] :
    IsPosScaling (uniformScalingMatrix J) (uniformScalingMatrix J) := by
  have hcard : (0 : ℝ) < Fintype.card J := Nat.cast_pos.mpr Fintype.card_pos
  exact isPosScaling_iff.mpr ⟨fun _ _ ↦ by simp [hcard], fun _ _ ↦ by simp [hcard]⟩

/-- Membership of `(uniformScalingMatrix J, uniformScalingMatrix J)` in `scalingSimplexSet J δ`. -/
theorem uniformScalingPair_mem_scalingSimplexSet_iff {J : Type*} [Fintype J] [Nonempty J] {δ : ℝ} :
    (uniformScalingMatrix J, uniformScalingMatrix J) ∈ scalingSimplexSet J δ ↔
      δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹ := by
  rw [mem_scalingSimplexSet_iff]; dsimp only; rw [sum_uniformScalingMatrix]
  simp only [uniformScalingMatrix_apply, true_and]; obtain ⟨j₀⟩ := ‹Nonempty J›
  exact ⟨fun h ↦ h.1 j₀ j₀, fun h ↦ ⟨fun _ _ ↦ h, fun _ _ ↦ h⟩⟩

/-- On `[Nonempty J]`, `scalingSimplexSet J δ` is nonempty iff
`δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹`. -/
theorem scalingSimplexSet_nonempty_iff {J : Type*} [Fintype J] [Nonempty J] {δ : ℝ} :
    (scalingSimplexSet J δ).Nonempty ↔ δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹ := by
  refine ⟨?_, fun hδ ↦ ⟨(uniformScalingMatrix J, uniformScalingMatrix J),
    uniformScalingPair_mem_scalingSimplexSet_iff.mpr hδ⟩⟩
  rintro ⟨p, hp⟩; rw [mem_scalingSimplexSet_iff] at hp
  have hcard : (0 : ℝ) < (Fintype.card J : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2
  have hsum : (Fintype.card J : ℝ) ^ 2 * δ ≤ 1 := by
    calc (Fintype.card J : ℝ) ^ 2 * δ = ∑ _j : J, ∑ _j' : J, δ := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq, mul_assoc]
      _ ≤ ∑ j : J, ∑ j' : J, p.1 j j' :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun j' _ ↦ hp.2.2.1 j j'
      _ = 1 := hp.1
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hcard.le)
  rwa [inv_mul_cancel_left₀ hcard.ne', mul_one] at hmul

/-- Whenever `0 < δ`, every pair `p ∈ scalingSimplexSet J δ` satisfies `IsPosScaling p.1 p.2`. -/
theorem isPosScaling_of_mem_scalingSimplexSet {J : Type*} [Fintype J] {δ : ℝ} (hδ : 0 < δ)
    {p : Matrix J J ℝ × Matrix J J ℝ} (hp : p ∈ scalingSimplexSet J δ) : IsPosScaling p.1 p.2 := by
  rw [mem_scalingSimplexSet_iff] at hp
  exact isPosScaling_iff.mpr
    ⟨fun j j' ↦ hδ.trans_le (hp.2.2.1 j j'), fun j j' ↦ hδ.trans_le (hp.2.2.2 j j')⟩

/-- Whenever `0 ≤ δ`, every pair `p ∈ scalingSimplexSet J δ` induces standard-simplex weights. -/
theorem mem_stdSimplex_of_mem_scalingSimplexSet {J : Type*} [Fintype J] {δ : ℝ} (hδ : 0 ≤ δ)
    {p : Matrix J J ℝ × Matrix J J ℝ} (hp : p ∈ scalingSimplexSet J δ) :
    (fun q : J × J ↦ p.1 q.1 q.2) ∈
        Set.range (fun s : Convexity.StdSimplex ℝ (J × J) ↦ (s.weights : J × J → ℝ)) ∧
      (fun q : J × J ↦ p.2 q.1 q.2) ∈
        Set.range (fun s : Convexity.StdSimplex ℝ (J × J) ↦ (s.weights : J × J → ℝ)) := by
  rw [mem_scalingSimplexSet_iff] at hp; rw [Convexity.StdSimplex.range_toFun_comp_weights]
  refine ⟨?_, ?_⟩ <;>
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Fintype.sum_prod_type]
  · exact ⟨fun q ↦ hδ.trans (hp.2.2.1 q.1 q.2), hp.1⟩
  · exact ⟨fun q ↦ hδ.trans (hp.2.2.2 q.1 q.2), hp.2.1⟩

private lemma smul_add_sum_and_ge {J : Type*} [Fintype J] {δ a b : ℝ} {A B : Matrix J J ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hA : ∑ j : J, ∑ j' : J, A j j' = 1)
    (hB : ∑ j : J, ∑ j' : J, B j j' = 1) (hgA : ∀ j j', δ ≤ A j j') (hgB : ∀ j j', δ ≤ B j j') :
    (∑ j : J, ∑ j' : J, (a • A + b • B) j j' = 1) ∧ ∀ j j', δ ≤ (a • A + b • B) j j' := by
  refine ⟨by simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hA, hB, mul_one, hab], fun j j' ↦ ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hgA j j') ha, mul_le_mul_of_nonneg_left (hgB j j') hb,
    show a * δ + b * δ = δ by rw [← add_mul, hab, one_mul]]

/-- `scalingSimplexSet J δ` is convex in `Matrix J J ℝ × Matrix J J ℝ`. -/
theorem convex_scalingSimplexSet (J : Type*) [Fintype J] (δ : ℝ) :
    Convex ℝ (scalingSimplexSet J δ) := by
  rintro p hp q hq a b ha hb hab; rw [mem_scalingSimplexSet_iff] at hp hq ⊢
  obtain ⟨hs₁, hg₁⟩ := smul_add_sum_and_ge ha hb hab hp.1 hq.1 hp.2.2.1 hq.2.2.1
  obtain ⟨hs₂, hg₂⟩ := smul_add_sum_and_ge ha hb hab hp.2.1 hq.2.1 hp.2.2.2 hq.2.2.2
  exact ⟨hs₁, hs₂, hg₁, hg₂⟩

private lemma matrix_entry_le_of_sum_eq_one_of_forall_ge {J : Type*} [Fintype J] {δ : ℝ}
    {A : Matrix J J ℝ} (hsum : ∑ j : J, ∑ j' : J, A j j' = 1) (hge : ∀ j j' : J, δ ≤ A j j')
    (j₀ j₀' : J) : A j₀ j₀' ≤ 1 - ((Fintype.card J : ℝ) ^ 2 - 1) * δ := by
  classical
  let f : J × J → ℝ := fun q ↦ A q.1 q.2
  have hf_sum : ∑ q : J × J, f q = 1 := by simpa [f, Fintype.sum_prod_type] using hsum
  have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (j₀, j₀'))
  have hcard_pos : 1 ≤ (Finset.univ : Finset (J × J)).card :=
    Finset.card_pos.mpr ⟨(j₀, j₀'), Finset.mem_univ _⟩
  have herase : ((Finset.univ.erase (j₀, j₀')).card : ℝ) = (Fintype.card J : ℝ) ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (j₀, j₀')), Nat.cast_sub hcard_pos,
      Finset.card_univ, Fintype.card_prod, Nat.cast_mul, Nat.cast_one, sq]
  have hge_sum : ((Fintype.card J : ℝ) ^ 2 - 1) * δ ≤ ∑ q ∈ Finset.univ.erase (j₀, j₀'), f q := by
    rw [← herase, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun q _ ↦ hge q.1 q.2
  change f (j₀, j₀') ≤ _; linarith

/-- `scalingSimplexSet J δ` is closed in `Matrix J J ℝ × Matrix J J ℝ`. -/
theorem isClosed_scalingSimplexSet (J : Type*) [Fintype J] (δ : ℝ) :
    IsClosed (scalingSimplexSet J δ) := by
  have hEq : scalingSimplexSet J δ =
      ({p : Matrix J J ℝ × Matrix J J ℝ | ∑ j : J, ∑ j' : J, p.1 j j' = 1} ∩
        {p : Matrix J J ℝ × Matrix J J ℝ | ∑ j : J, ∑ j' : J, p.2 j j' = 1}) ∩
      ((⋂ j : J, ⋂ j' : J, {p : Matrix J J ℝ × Matrix J J ℝ | δ ≤ p.1 j j'}) ∩
        ⋂ j : J, ⋂ j' : J, {p : Matrix J J ℝ × Matrix J J ℝ | δ ≤ p.2 j j'}) := by
    ext p; simp [mem_scalingSimplexSet_iff, and_assoc]
  rw [hEq]
  refine ((isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const)).inter ?_
  exact (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const
    (by fun_prop)).inter (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (by fun_prop))

/-- `scalingSimplexSet J δ` is compact in `Matrix J J ℝ × Matrix J J ℝ`. -/
theorem isCompact_scalingSimplexSet (J : Type*) [Fintype J] (δ : ℝ) :
    IsCompact (scalingSimplexSet J δ) := by
  let box : Set (J → J → ℝ) := Set.univ.pi fun _ : J ↦ Set.univ.pi fun _ : J ↦
    Set.Icc δ (1 - ((Fintype.card J : ℝ) ^ 2 - 1) * δ)
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  let toMat : (J → J → ℝ) × (J → J → ℝ) → Matrix J J ℝ × Matrix J J ℝ :=
    fun f ↦ (Matrix.of f.1, Matrix.of f.2)
  refine IsCompact.of_isClosed_subset ((hbox.prod hbox).image (f := toMat) (by fun_prop))
    (isClosed_scalingSimplexSet J δ) fun p hp ↦ ?_
  rw [mem_scalingSimplexSet_iff] at hp
  exact ⟨(p.1, p.2), ⟨fun j _ j' _ ↦ ⟨hp.2.2.1 j j',
      matrix_entry_le_of_sum_eq_one_of_forall_ge hp.1 hp.2.2.1 j j'⟩,
    fun j _ j' _ ↦ ⟨hp.2.2.2 j j',
      matrix_entry_le_of_sum_eq_one_of_forall_ge hp.2.1 hp.2.2.2 j j'⟩⟩, rfl⟩

/-- **Scale-normalization invariance**: if `IsPosScaling α β` has common total mass
`s := ∑ j, ∑ j', α j j' = ∑ j, ∑ j', β j j'` on `[Nonempty J]`, normalizing `(α, β)` by `s⁻¹`
places it in `scalingSimplexSet J δ` for some `δ > 0` and preserves `cvarFairAllocationSet`. -/
theorem cvarFairAllocationSet_sum_inv_smul {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    {Ξ : Set (I → ℝ)} {μ : I → ℝ} {ε Δ : ℝ} (hΞ : IsCompact Ξ)
    (hne : (meanSupportAmbiguitySet Ξ μ).Nonempty) (hε : ε ∈ Set.Ioo 0 1)
    {α β : Matrix J J ℝ} (hpos : IsPosScaling α β)
    (hsum_eq : ∑ j : J, ∑ j' : J, α j j' = ∑ j : J, ∑ j' : J, β j j') :
    let s : ℝ := ∑ j : J, ∑ j' : J, α j j'
    0 < s ∧ (∃ δ > 0, (s⁻¹ • α, s⁻¹ • β) ∈ scalingSimplexSet J δ) ∧
      cvarFairAllocationSet Ξ μ ε Δ (s⁻¹ • α) (s⁻¹ • β) = cvarFairAllocationSet Ξ μ ε Δ α β := by
  intro s; obtain ⟨hα_pos, hβ_pos⟩ := isPosScaling_iff.mp hpos
  have hs_pos : 0 < s := Finset.sum_pos
    (fun j _ ↦ Finset.sum_pos (fun j' _ ↦ hα_pos j j') Finset.univ_nonempty) Finset.univ_nonempty
  have hinv_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
  let entryFn : (J × J) ⊕ (J × J) → ℝ :=
    Sum.elim (fun q ↦ s⁻¹ * α q.1 q.2) (fun q ↦ s⁻¹ * β q.1 q.2)
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty entryFn
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]; rintro (q | q) _
    · exact mul_pos hinv_pos (hα_pos q.1 q.2)
    · exact mul_pos hinv_pos (hβ_pos q.1 q.2)
  refine ⟨hs_pos, ⟨δ, hδ_pos, mem_scalingSimplexSet_iff.mpr ⟨?_, ?_, fun j j' ↦ ?_,
    fun j j' ↦ ?_⟩⟩, cvarFairAllocationSet_pos_smul hΞ hne hε hinv_pos α β⟩
  · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact inv_mul_cancel₀ hs_pos.ne'
  · simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hsum_eq]
    exact inv_mul_cancel₀ hs_pos.ne'
  · change δ ≤ entryFn (.inl (j, j')); exact Finset.inf'_le entryFn (Finset.mem_univ _)
  · change δ ≤ entryFn (.inr (j, j')); exact Finset.inf'_le entryFn (Finset.mem_univ _)

end ScalingSimplexSet

/-! ### 2. Scaling subproblem and explicit linear program -/

section ScalingSubproblem

/-- **Continuity of `worstCaseWorkloadCVaR` in the scaling matrices** on a compact support `Ξ`. -/
theorem continuous_worstCaseWorkloadCVaR_scaling {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty J] {Ξ : Set (I → ℝ)} {μ : I → ℝ} {ε : ℝ} (hΞ : IsCompact Ξ)
    (hne : (meanSupportAmbiguitySet Ξ μ).Nonempty) (hε : ε ∈ Set.Ioo 0 1)
    (Δ : ℝ) (x : Matrix I J ℝ) :
    Continuous fun p : Matrix J J ℝ × Matrix J J ℝ ↦ worstCaseWorkloadCVaR Ξ μ ε Δ p.1 p.2 x := by
  let coeff (p : Matrix J J ℝ × Matrix J J ℝ) : (J × J) ⊕ (J × J) → ℝ :=
    Sum.elim (fun r ↦ p.1 r.1 r.2) (fun r ↦ p.2 r.1 r.2)
  let raw (ξ : I → ℝ) : (J × J) ⊕ (J × J) → ℝ :=
    Sum.elim (fun r ↦ workloadDiff ξ x r.1 r.2 - Δ) (fun r ↦ -workloadDiff ξ x r.1 r.2 - Δ)
  have hbranch (p : Matrix J J ℝ × Matrix J J ℝ) (ξ : I → ℝ) (k : (J × J) ⊕ (J × J)) :
      scaledWorkloadVec p.1 p.2 x k ⬝ᵥ ξ + scaledWorkloadConst p.1 p.2 Δ k =
        coeff p k * raw ξ k := by rcases k with ⟨j, j'⟩ | ⟨j, j'⟩ <;> simp [coeff, raw] <;> ring
  let φ : (I → ℝ) → ℝ := fun ξ ↦ ∑ k : (J × J) ⊕ (J × J), |raw ξ k|
  have hφ_cont : Continuous φ := by
    simp only [φ, raw, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, workloadDiff_apply]
    fun_prop
  obtain ⟨C₀, hC₀⟩ := (hΞ.image hφ_cont).bddAbove
  set C : ℝ := max 0 C₀
  have hC : ∀ ξ ∈ Ξ, ∀ k, |raw ξ k| ≤ C := fun ξ hξ k ↦
    (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)).trans
      ((hC₀ ⟨ξ, hξ, rfl⟩).trans (le_max_right 0 C₀))
  rw [continuous_iff_continuousAt]; intro q; rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let maj : Matrix J J ℝ × Matrix J J ℝ → ℝ :=
    fun p ↦ ε⁻¹ * (C * ∑ k : (J × J) ⊕ (J × J), |coeff p k - coeff q k|)
  have hmaj_cont : Continuous maj := by
    simp only [maj, coeff, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]; fun_prop
  have hmaj_zero : maj q = 0 := by simp [maj]
  have hmaj_tend : Tendsto maj (𝓝 q) (𝓝 0) := hmaj_zero ▸ hmaj_cont.continuousAt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj_tend
    (fun _ ↦ norm_nonneg _) fun p ↦ ?_
  rw [Real.norm_eq_abs, worstCaseWorkloadCVaR_def, worstCaseWorkloadCVaR_def]
  set D : ℝ := ∑ k : (J × J) ⊕ (J × J), |coeff p k - coeff q k|
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hstep : ∀ (a b : Matrix J J ℝ × Matrix J J ℝ), (∀ k, |coeff a k - coeff b k| ≤ D) →
      ∀ ξ ∈ Ξ, maxAffineLoss (scaledWorkloadVec a.1 a.2 x) (scaledWorkloadConst a.1 a.2 Δ) ξ ≤
        maxAffineLoss (scaledWorkloadVec b.1 b.2 x) (scaledWorkloadConst b.1 b.2 Δ) ξ + C * D := by
    intro a b hd ξ hξ; rw [maxAffineLoss_le_iff]; intro k
    have hle := le_maxAffineLoss (scaledWorkloadVec b.1 b.2 x) (scaledWorkloadConst b.1 b.2 Δ) ξ k
    rw [hbranch a ξ k]; rw [hbranch b ξ k] at hle
    have habs : |(coeff a k - coeff b k) * raw ξ k| ≤ C * D := by
      rw [abs_mul, mul_comm C D]; exact mul_le_mul (hd k) (hC ξ hξ k) (abs_nonneg _) hD_nn
    linarith [le_abs_self ((coeff a k - coeff b k) * raw ξ k),
      show coeff a k * raw ξ k - coeff b k * raw ξ k = (coeff a k - coeff b k) * raw ξ k by ring]
  have hd : ∀ k, |coeff p k - coeff q k| ≤ D := fun k ↦
    Finset.single_le_sum (f := fun k' ↦ |coeff p k' - coeff q k'|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
  exact abs_worstCaseLinearCVaR_sub_le hΞ hne hε (mul_nonneg (le_max_left 0 C₀) hD_nn) fun ξ hξ ↦
    abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (hstep p q hd ξ hξ),
      sub_le_iff_le_add'.mpr (hstep q p (fun k ↦ by rw [abs_sub_comm]; exact hd k) ξ hξ)⟩

variable {I J M : Type*} [Fintype J] [Fintype M]

/-- Feasibility predicate for the explicit linear program of the scaling subproblem at fixed `x`. -/
def IsExplicitScalingLPFeasible (G : Matrix M I ℝ) (h : M → ℝ) (ε Δ δ : ℝ) (x : Matrix I J ℝ)
    (α β : Matrix J J ℝ) (γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ)
    (η : (J × J) ⊕ (J × J) → M → ℝ) : Prop :=
  (α, β) ∈ scalingSimplexSet J δ ∧
    IsCVaRReforDualFeasible G h ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ) γ τ lam η₀ η
theorem isExplicitScalingLPFeasible_def (G : Matrix M I ℝ) (h : M → ℝ) (ε Δ δ : ℝ)
    (x : Matrix I J ℝ) (α β : Matrix J J ℝ) (γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ)
    (η : (J × J) ⊕ (J × J) → M → ℝ) :
    IsExplicitScalingLPFeasible G h ε Δ δ x α β γ τ lam η₀ η = ((α, β) ∈ scalingSimplexSet J δ ∧
      IsCVaRReforDualFeasible G h ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
        γ τ lam η₀ η) := by rfl
@[simp, grind =]
theorem isExplicitScalingLPFeasible_iff {G : Matrix M I ℝ} {h : M → ℝ} {ε Δ δ : ℝ}
    {x : Matrix I J ℝ} {α β : Matrix J J ℝ} {γ τ : ℝ} {lam : I → ℝ} {η₀ : M → ℝ}
    {η : (J × J) ⊕ (J × J) → M → ℝ} :
    IsExplicitScalingLPFeasible G h ε Δ δ x α β γ τ lam η₀ η ↔ (α, β) ∈ scalingSimplexSet J δ ∧
      IsCVaRReforDualFeasible G h ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
        γ τ lam η₀ η := by exact Iff.rfl

variable [Fintype I]

/-- Optimality predicate for the explicit scaling linear program minimizing `momentDualObj μ γ lam`
jointly over `(α, β) ∈ scalingSimplexSet J δ` and `(γ, τ, lam, η₀, η)`. -/
def IsExplicitScalingLPOptimal (G : Matrix M I ℝ) (h : M → ℝ) (μ : I → ℝ) (ε Δ δ : ℝ)
    (x : Matrix I J ℝ) (α β : Matrix J J ℝ) (γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ)
    (η : (J × J) ⊕ (J × J) → M → ℝ) : Prop :=
  IsExplicitScalingLPFeasible G h ε Δ δ x α β γ τ lam η₀ η ∧
    ∀ α' β' γ' τ' lam' η₀' η', IsExplicitScalingLPFeasible G h ε Δ δ x α' β' γ' τ' lam' η₀' η' →
      momentDualObj μ γ lam ≤ momentDualObj μ γ' lam'
theorem isExplicitScalingLPOptimal_def (G : Matrix M I ℝ) (h : M → ℝ) (μ : I → ℝ) (ε Δ δ : ℝ)
    (x : Matrix I J ℝ) (α β : Matrix J J ℝ) (γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ)
    (η : (J × J) ⊕ (J × J) → M → ℝ) :
    IsExplicitScalingLPOptimal G h μ ε Δ δ x α β γ τ lam η₀ η =
      (IsExplicitScalingLPFeasible G h ε Δ δ x α β γ τ lam η₀ η ∧ ∀ α' β' γ' τ' lam' η₀' η',
        IsExplicitScalingLPFeasible G h ε Δ δ x α' β' γ' τ' lam' η₀' η' →
          momentDualObj μ γ lam ≤ momentDualObj μ γ' lam') := by rfl
@[simp, grind =]
theorem isExplicitScalingLPOptimal_iff {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {ε Δ δ : ℝ}
    {x : Matrix I J ℝ} {α β : Matrix J J ℝ} {γ τ : ℝ} {lam : I → ℝ} {η₀ : M → ℝ}
    {η : (J × J) ⊕ (J × J) → M → ℝ} :
    IsExplicitScalingLPOptimal G h μ ε Δ δ x α β γ τ lam η₀ η ↔
      IsExplicitScalingLPFeasible G h ε Δ δ x α β γ τ lam η₀ η ∧ ∀ α' β' γ' τ' lam' η₀' η',
        IsExplicitScalingLPFeasible G h ε Δ δ x α' β' γ' τ' lam' η₀' η' →
          momentDualObj μ γ lam ≤ momentDualObj μ γ' lam' := by exact Iff.rfl

variable [Nonempty J]

/-- Optimality predicate for the scaling subproblem minimizing `worstCaseWorkloadCVaR` over
`scalingSimplexSet J δ` at fixed allocation `x`. -/
def IsScalingSubproblemOptimal (Ξ : Set (I → ℝ)) (μ : I → ℝ) (ε Δ δ : ℝ) (x : Matrix I J ℝ)
    (α β : Matrix J J ℝ) : Prop :=
  (α, β) ∈ scalingSimplexSet J δ ∧ ∀ p ∈ scalingSimplexSet J δ,
    worstCaseWorkloadCVaR Ξ μ ε Δ α β x ≤ worstCaseWorkloadCVaR Ξ μ ε Δ p.1 p.2 x
theorem isScalingSubproblemOptimal_def (Ξ : Set (I → ℝ)) (μ : I → ℝ) (ε Δ δ : ℝ)
    (x : Matrix I J ℝ) (α β : Matrix J J ℝ) :
    IsScalingSubproblemOptimal Ξ μ ε Δ δ x α β = ((α, β) ∈ scalingSimplexSet J δ ∧
      ∀ p ∈ scalingSimplexSet J δ,
        worstCaseWorkloadCVaR Ξ μ ε Δ α β x ≤ worstCaseWorkloadCVaR Ξ μ ε Δ p.1 p.2 x) := by rfl
@[simp, grind =]
theorem isScalingSubproblemOptimal_iff {Ξ : Set (I → ℝ)} {μ : I → ℝ} {ε Δ δ : ℝ}
    {x : Matrix I J ℝ} {α β : Matrix J J ℝ} :
    IsScalingSubproblemOptimal Ξ μ ε Δ δ x α β ↔ (α, β) ∈ scalingSimplexSet J δ ∧
      ∀ p ∈ scalingSimplexSet J δ,
        worstCaseWorkloadCVaR Ξ μ ε Δ α β x ≤ worstCaseWorkloadCVaR Ξ μ ε Δ p.1 p.2 x := by
  exact Iff.rfl

/-- **Attainment of the scaling subproblem** when `δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹`. -/
theorem exists_isScalingSubproblemOptimal {Ξ : Set (I → ℝ)} {μ : I → ℝ} {ε δ : ℝ}
    (hΞ : IsCompact Ξ) (hne : (meanSupportAmbiguitySet Ξ μ).Nonempty) (hε : ε ∈ Set.Ioo 0 1)
    (hδ : δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹) (Δ : ℝ) (x : Matrix I J ℝ) :
    ∃ α_star β_star : Matrix J J ℝ, IsScalingSubproblemOptimal Ξ μ ε Δ δ x α_star β_star := by
  obtain ⟨⟨α_star, β_star⟩, hmem, hmin⟩ :=
    (isCompact_scalingSimplexSet J δ).exists_isMinOn (scalingSimplexSet_nonempty_iff.mpr hδ)
      (continuous_worstCaseWorkloadCVaR_scaling hΞ hne hε Δ x).continuousOn
  exact ⟨α_star, β_star, isScalingSubproblemOptimal_iff.mpr ⟨hmem, fun p hp ↦ hmin hp⟩⟩

private lemma worstCaseWorkloadCVaR_le_momentDualObj {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ}
    {ε Δ : ℝ} (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hμ : μ ∈ Matrix.matrixPolyhedron G h) (hε : ε ∈ Set.Ioo 0 1) {α β : Matrix J J ℝ}
    {x : Matrix I J ℝ} {γ τ : ℝ} {lam : I → ℝ} {η₀ : M → ℝ} {η : (J × J) ⊕ (J × J) → M → ℝ}
    (hdual : IsCVaRReforDualFeasible G h ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
      γ τ lam η₀ η) :
    worstCaseWorkloadCVaR (Matrix.matrixPolyhedron G h) μ ε Δ α β x ≤ momentDualObj μ γ lam := by
  have hne : (meanSupportAmbiguitySet (Matrix.matrixPolyhedron G h) μ).Nonempty :=
    ⟨Measure.dirac μ, dirac_mem_meanSupportAmbiguitySet hμ⟩
  rw [worstCaseWorkloadCVaR_def, worstCaseLinearCVaR_def]
  refine csSup_le (hne.image _) ?_; rintro _ ⟨Q, hQ, rfl⟩
  exact cvar_maxAffineLoss_le_momentDualObj_of_isCompact hΞ hQ hε hdual

/-- Projection equivalence for `IsExplicitScalingLPFeasible` onto `scalingSimplexSet J δ`. -/
theorem exists_isExplicitScalingLPFeasible_iff {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ}
    {ε δ : ℝ} (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hμ : μ ∈ Matrix.matrixPolyhedron G h) (hε : ε ∈ Set.Ioo 0 1)
    (Δ : ℝ) (x : Matrix I J ℝ) (α β : Matrix J J ℝ) :
    (∃ γ τ lam η₀ η, IsExplicitScalingLPFeasible G h ε Δ δ x α β γ τ lam η₀ η) ↔
      (α, β) ∈ scalingSimplexSet J δ := by
  refine ⟨fun ⟨_, _, _, _, _, hfeas⟩ ↦ (isExplicitScalingLPFeasible_iff.mp hfeas).1, fun hmem ↦ ?_⟩
  obtain ⟨_, γ, τ, lam, η₀, η, _, hdual, _, _, _⟩ :=
    exists_worstCaseWorkloadCVaR_primal_max_and_lp_min hΞ hμ hε Δ α β x
  exact ⟨γ, τ, lam, η₀, η, isExplicitScalingLPFeasible_iff.mpr ⟨hmem, hdual⟩⟩

/-- Exact equivalence between `IsExplicitScalingLPOptimal` and `IsScalingSubproblemOptimal` with
zero duality gap. -/
theorem isExplicitScalingLPOptimal_iff_isScalingSubproblemOptimal {G : Matrix M I ℝ} {h : M → ℝ}
    {μ : I → ℝ} {ε Δ δ : ℝ} (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hμ : μ ∈ Matrix.matrixPolyhedron G h) (hε : ε ∈ Set.Ioo 0 1)
    {x : Matrix I J ℝ} {α β : Matrix J J ℝ} {γ τ : ℝ} {lam : I → ℝ} {η₀ : M → ℝ}
    {η : (J × J) ⊕ (J × J) → M → ℝ} :
    IsExplicitScalingLPOptimal G h μ ε Δ δ x α β γ τ lam η₀ η ↔
      IsExplicitScalingLPFeasible G h ε Δ δ x α β γ τ lam η₀ η ∧
        worstCaseWorkloadCVaR (Matrix.matrixPolyhedron G h) μ ε Δ α β x = momentDualObj μ γ lam ∧
        IsScalingSubproblemOptimal (Matrix.matrixPolyhedron G h) μ ε Δ δ x α β := by
  rw [isExplicitScalingLPOptimal_iff, isScalingSubproblemOptimal_iff]
  refine ⟨fun ⟨hfeas, hmin⟩ ↦ ⟨hfeas, ?_⟩, fun ⟨hfeas, hEq, _, hmin⟩ ↦ ⟨hfeas, ?_⟩⟩
  · obtain ⟨hmem, hdual⟩ := isExplicitScalingLPFeasible_iff.mp hfeas
    obtain ⟨_, γ₀, τ₀, lam₀, η₀', η', _, hdual₀, _, _, hEq₀⟩ :=
      exists_worstCaseWorkloadCVaR_primal_max_and_lp_min hΞ hμ hε Δ α β x
    have hEq := le_antisymm (worstCaseWorkloadCVaR_le_momentDualObj hΞ hμ hε hdual)
      (hEq₀.symm ▸ hmin α β γ₀ τ₀ lam₀ η₀' η' (isExplicitScalingLPFeasible_iff.mpr ⟨hmem, hdual₀⟩))
    refine ⟨hEq, hmem, fun p hp ↦ ?_⟩
    obtain ⟨_, γp, τp, lamp, η₀p, ηp, _, hdualp, _, _, hEqp⟩ :=
      exists_worstCaseWorkloadCVaR_primal_max_and_lp_min hΞ hμ hε Δ p.1 p.2 x
    rw [hEq, hEqp]
    exact hmin p.1 p.2 γp τp lamp η₀p ηp (isExplicitScalingLPFeasible_iff.mpr ⟨hp, hdualp⟩)
  · intro α' β' γ' τ' lam' η₀' η' hfeas'
    obtain ⟨hmem', hdual'⟩ := isExplicitScalingLPFeasible_iff.mp hfeas'
    exact hEq ▸ (hmin (α', β') hmem').trans (worstCaseWorkloadCVaR_le_momentDualObj hΞ hμ hε hdual')

/-- **Attainment of the explicit scaling linear program** over a compact polyhedron containing
`μ`. -/
theorem exists_isExplicitScalingLPOptimal {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {ε δ : ℝ}
    (hΞ : IsCompact (Matrix.matrixPolyhedron G h)) (hμ : μ ∈ Matrix.matrixPolyhedron G h)
    (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹) (Δ : ℝ) (x : Matrix I J ℝ) :
    ∃ α β γ τ lam η₀ η, IsExplicitScalingLPOptimal G h μ ε Δ δ x α β γ τ lam η₀ η := by
  obtain ⟨α, β, hopt⟩ := exists_isScalingSubproblemOptimal hΞ
    ⟨Measure.dirac μ, dirac_mem_meanSupportAmbiguitySet hμ⟩ hε hδ Δ x
  obtain ⟨_, γ, τ, lam, η₀, η, _, hdual, _, _, hEq⟩ :=
    exists_worstCaseWorkloadCVaR_primal_max_and_lp_min hΞ hμ hε Δ α β x
  exact ⟨α, β, γ, τ, lam, η₀, η,
    (isExplicitScalingLPOptimal_iff_isScalingSubproblemOptimal hΞ hμ hε).mpr
      ⟨isExplicitScalingLPFeasible_iff.mpr ⟨(isScalingSubproblemOptimal_iff.mp hopt).1, hdual⟩,
        hEq, hopt⟩⟩

/-- **Optimal-value equality for the explicit scaling linear program**: its infimum equals the
minimum of `worstCaseWorkloadCVaR` over `scalingSimplexSet J δ`. -/
theorem sInf_explicitScalingLP_eq {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {ε δ : ℝ}
    (hΞ : IsCompact (Matrix.matrixPolyhedron G h)) (hμ : μ ∈ Matrix.matrixPolyhedron G h)
    (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹) (Δ : ℝ) (x : Matrix I J ℝ) :
    sInf {v : ℝ | ∃ α β γ τ lam η₀ η,
        IsExplicitScalingLPFeasible G h ε Δ δ x α β γ τ lam η₀ η ∧ v = momentDualObj μ γ lam} =
      sInf ((fun p : Matrix J J ℝ × Matrix J J ℝ ↦
          worstCaseWorkloadCVaR (Matrix.matrixPolyhedron G h) μ ε Δ p.1 p.2 x) ''
        scalingSimplexSet J δ) := by
  obtain ⟨α, β, γ, τ, lam, η₀, η, hlp⟩ := exists_isExplicitScalingLPOptimal hΞ hμ hε hδ Δ x
  obtain ⟨hfeas, hEq, hsub⟩ :=
    (isExplicitScalingLPOptimal_iff_isScalingSubproblemOptimal hΞ hμ hε).mp hlp
  obtain ⟨_, hlp_min⟩ := isExplicitScalingLPOptimal_iff.mp hlp
  obtain ⟨hsub_mem, hsub_min⟩ := isScalingSubproblemOptimal_iff.mp hsub
  have hL₁ : IsLeast {v : ℝ | ∃ α' β' γ' τ' lam' η₀' η',
      IsExplicitScalingLPFeasible G h ε Δ δ x α' β' γ' τ' lam' η₀' η' ∧
      v = momentDualObj μ γ' lam'} (momentDualObj μ γ lam) :=
    ⟨⟨α, β, γ, τ, lam, η₀, η, hfeas, rfl⟩,
      by rintro _ ⟨_, _, _, _, _, _, _, hf', rfl⟩; exact hlp_min _ _ _ _ _ _ _ hf'⟩
  have hL₂ : IsLeast ((fun p : Matrix J J ℝ × Matrix J J ℝ ↦
      worstCaseWorkloadCVaR (Matrix.matrixPolyhedron G h) μ ε Δ p.1 p.2 x) ''
      scalingSimplexSet J δ) (worstCaseWorkloadCVaR (Matrix.matrixPolyhedron G h) μ ε Δ α β x) :=
    ⟨⟨(α, β), hsub_mem, rfl⟩, by rintro _ ⟨p, hp, rfl⟩; exact hsub_min p hp⟩
  rw [hL₁.csInf_eq, hL₂.csInf_eq, hEq]

end ScalingSubproblem

/-! ### 3. Big-`𝕄` relaxed allocation subproblem and mixed-binary linear program -/

section RelaxedAllocationSubproblem

variable {I J M : Type*} [Fintype I] [Fintype J]

/-- Penalized reward objective `allocationReward r x - bigM * v` of the relaxed subproblem. -/
def penalizedAllocationObj (r : Matrix I J ℝ) (bigM : ℝ) (x : Matrix I J ℝ) (v : ℝ) : ℝ :=
  allocationReward r x - bigM * v
theorem penalizedAllocationObj_def (r : Matrix I J ℝ) (bigM : ℝ) (x : Matrix I J ℝ) (v : ℝ) :
    penalizedAllocationObj r bigM x v = allocationReward r x - bigM * v := by rfl
@[simp, grind =]
theorem penalizedAllocationObj_apply (r : Matrix I J ℝ) (bigM : ℝ) (x : Matrix I J ℝ) (v : ℝ) :
    penalizedAllocationObj r bigM x v = allocationReward r x - bigM * v := by rfl

variable [Fintype M]

/-- Feasibility predicate for the explicit mixed-binary linear programming reformulation of the
relaxed allocation subproblem at fixed scaling `(α, β)`. -/
def IsRelaxedApproxReforFeasible (G : Matrix M I ℝ) (h : M → ℝ) (μ : I → ℝ) (ε Δ : ℝ)
    (α β : Matrix J J ℝ) (x : Matrix I J ℝ) (v γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ)
    (η : (J × J) ⊕ (J × J) → M → ℝ) : Prop :=
  x ∈ taskAssignmentSet I J ∧ 0 ≤ v ∧
    IsCVaRReforDualFeasible G h ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
      γ τ lam η₀ η ∧ momentDualObj μ γ lam ≤ v
theorem isRelaxedApproxReforFeasible_def (G : Matrix M I ℝ) (h : M → ℝ) (μ : I → ℝ) (ε Δ : ℝ)
    (α β : Matrix J J ℝ) (x : Matrix I J ℝ) (v γ τ : ℝ) (lam : I → ℝ) (η₀ : M → ℝ)
    (η : (J × J) ⊕ (J × J) → M → ℝ) :
    IsRelaxedApproxReforFeasible G h μ ε Δ α β x v γ τ lam η₀ η = (x ∈ taskAssignmentSet I J ∧
      0 ≤ v ∧ IsCVaRReforDualFeasible G h ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
        γ τ lam η₀ η ∧ momentDualObj μ γ lam ≤ v) := by rfl
@[simp, grind =]
theorem isRelaxedApproxReforFeasible_iff {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ} {ε Δ : ℝ}
    {α β : Matrix J J ℝ} {x : Matrix I J ℝ} {v γ τ : ℝ} {lam : I → ℝ} {η₀ : M → ℝ}
    {η : (J × J) ⊕ (J × J) → M → ℝ} :
    IsRelaxedApproxReforFeasible G h μ ε Δ α β x v γ τ lam η₀ η ↔ x ∈ taskAssignmentSet I J ∧
      0 ≤ v ∧ IsCVaRReforDualFeasible G h ε (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)
        γ τ lam η₀ η ∧ momentDualObj μ γ lam ≤ v := by exact Iff.rfl

/-- Optimality predicate for the explicit mixed-binary linear programming reformulation of the
relaxed allocation subproblem maximizing `penalizedAllocationObj r bigM x v`. -/
def IsRelaxedApproxReforOptimal (G : Matrix M I ℝ) (h : M → ℝ) (μ : I → ℝ) (r : Matrix I J ℝ)
    (ε Δ bigM : ℝ) (α β : Matrix J J ℝ) (x : Matrix I J ℝ) (v γ τ : ℝ) (lam : I → ℝ)
    (η₀ : M → ℝ) (η : (J × J) ⊕ (J × J) → M → ℝ) : Prop :=
  IsRelaxedApproxReforFeasible G h μ ε Δ α β x v γ τ lam η₀ η ∧
    ∀ x' v' γ' τ' lam' η₀' η', IsRelaxedApproxReforFeasible G h μ ε Δ α β x' v' γ' τ' lam' η₀' η' →
      penalizedAllocationObj r bigM x' v' ≤ penalizedAllocationObj r bigM x v
theorem isRelaxedApproxReforOptimal_def (G : Matrix M I ℝ) (h : M → ℝ) (μ : I → ℝ)
    (r : Matrix I J ℝ) (ε Δ bigM : ℝ) (α β : Matrix J J ℝ) (x : Matrix I J ℝ) (v γ τ : ℝ)
    (lam : I → ℝ) (η₀ : M → ℝ) (η : (J × J) ⊕ (J × J) → M → ℝ) :
    IsRelaxedApproxReforOptimal G h μ r ε Δ bigM α β x v γ τ lam η₀ η =
      (IsRelaxedApproxReforFeasible G h μ ε Δ α β x v γ τ lam η₀ η ∧ ∀ x' v' γ' τ' lam' η₀' η',
        IsRelaxedApproxReforFeasible G h μ ε Δ α β x' v' γ' τ' lam' η₀' η' →
          penalizedAllocationObj r bigM x' v' ≤ penalizedAllocationObj r bigM x v) := by rfl
@[simp, grind =]
theorem isRelaxedApproxReforOptimal_iff {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ}
    {r : Matrix I J ℝ} {ε Δ bigM : ℝ} {α β : Matrix J J ℝ} {x : Matrix I J ℝ} {v γ τ : ℝ}
    {lam : I → ℝ} {η₀ : M → ℝ} {η : (J × J) ⊕ (J × J) → M → ℝ} :
    IsRelaxedApproxReforOptimal G h μ r ε Δ bigM α β x v γ τ lam η₀ η ↔
      IsRelaxedApproxReforFeasible G h μ ε Δ α β x v γ τ lam η₀ η ∧ ∀ x' v' γ' τ' lam' η₀' η',
        IsRelaxedApproxReforFeasible G h μ ε Δ α β x' v' γ' τ' lam' η₀' η' →
          penalizedAllocationObj r bigM x' v' ≤ penalizedAllocationObj r bigM x v := by
  exact Iff.rfl

variable [Nonempty J]

/-- Feasibility predicate for the relaxed allocation subproblem at fixed scaling `(α, β)`. -/
def IsRelaxedAllocationFeasible (Ξ : Set (I → ℝ)) (μ : I → ℝ) (ε Δ : ℝ) (α β : Matrix J J ℝ)
    (x : Matrix I J ℝ) (v : ℝ) : Prop :=
  x ∈ taskAssignmentSet I J ∧ 0 ≤ v ∧ worstCaseWorkloadCVaR Ξ μ ε Δ α β x ≤ v
theorem isRelaxedAllocationFeasible_def (Ξ : Set (I → ℝ)) (μ : I → ℝ) (ε Δ : ℝ)
    (α β : Matrix J J ℝ) (x : Matrix I J ℝ) (v : ℝ) :
    IsRelaxedAllocationFeasible Ξ μ ε Δ α β x v =
      (x ∈ taskAssignmentSet I J ∧ 0 ≤ v ∧ worstCaseWorkloadCVaR Ξ μ ε Δ α β x ≤ v) := by rfl
@[simp, grind =]
theorem isRelaxedAllocationFeasible_iff {Ξ : Set (I → ℝ)} {μ : I → ℝ} {ε Δ : ℝ}
    {α β : Matrix J J ℝ} {x : Matrix I J ℝ} {v : ℝ} :
    IsRelaxedAllocationFeasible Ξ μ ε Δ α β x v ↔
      x ∈ taskAssignmentSet I J ∧ 0 ≤ v ∧ worstCaseWorkloadCVaR Ξ μ ε Δ α β x ≤ v := by
  exact Iff.rfl

/-- Optimality predicate for the relaxed allocation subproblem maximizing
`penalizedAllocationObj r bigM x v` over `IsRelaxedAllocationFeasible Ξ μ ε Δ α β`. -/
def IsRelaxedAllocationOptimal (Ξ : Set (I → ℝ)) (μ : I → ℝ) (r : Matrix I J ℝ) (ε Δ bigM : ℝ)
    (α β : Matrix J J ℝ) (x : Matrix I J ℝ) (v : ℝ) : Prop :=
  IsRelaxedAllocationFeasible Ξ μ ε Δ α β x v ∧
    ∀ x' v', IsRelaxedAllocationFeasible Ξ μ ε Δ α β x' v' →
      penalizedAllocationObj r bigM x' v' ≤ penalizedAllocationObj r bigM x v
theorem isRelaxedAllocationOptimal_def (Ξ : Set (I → ℝ)) (μ : I → ℝ) (r : Matrix I J ℝ)
    (ε Δ bigM : ℝ) (α β : Matrix J J ℝ) (x : Matrix I J ℝ) (v : ℝ) :
    IsRelaxedAllocationOptimal Ξ μ r ε Δ bigM α β x v =
      (IsRelaxedAllocationFeasible Ξ μ ε Δ α β x v ∧ ∀ x' v',
        IsRelaxedAllocationFeasible Ξ μ ε Δ α β x' v' →
          penalizedAllocationObj r bigM x' v' ≤ penalizedAllocationObj r bigM x v) := by rfl
@[simp, grind =]
theorem isRelaxedAllocationOptimal_iff {Ξ : Set (I → ℝ)} {μ : I → ℝ} {r : Matrix I J ℝ}
    {ε Δ bigM : ℝ} {α β : Matrix J J ℝ} {x : Matrix I J ℝ} {v : ℝ} :
    IsRelaxedAllocationOptimal Ξ μ r ε Δ bigM α β x v ↔
      IsRelaxedAllocationFeasible Ξ μ ε Δ α β x v ∧ ∀ x' v',
        IsRelaxedAllocationFeasible Ξ μ ε Δ α β x' v' →
          penalizedAllocationObj r bigM x' v' ≤ penalizedAllocationObj r bigM x v := by
  exact Iff.rfl

/-- **Unconditional slack feasibility**: for arbitrary `(α, β)` and `x ∈ taskAssignmentSet I J`,
`v = max 0 (worstCaseWorkloadCVaR Ξ μ ε Δ α β x)` satisfies `IsRelaxedAllocationFeasible`. -/
theorem isRelaxedAllocationFeasible_max_zero (Ξ : Set (I → ℝ)) (μ : I → ℝ) (ε Δ : ℝ)
    (α β : Matrix J J ℝ) {x : Matrix I J ℝ} (hx : x ∈ taskAssignmentSet I J) :
    IsRelaxedAllocationFeasible Ξ μ ε Δ α β x (max 0 (worstCaseWorkloadCVaR Ξ μ ε Δ α β x)) :=
  isRelaxedAllocationFeasible_iff.mpr ⟨hx, le_max_left _ _, le_max_right _ _⟩

/-- **Unconditional attainment of the relaxed allocation subproblem** whenever `0 ≤ bigM`. -/
theorem exists_isRelaxedAllocationOptimal (Ξ : Set (I → ℝ)) (μ : I → ℝ) (r : Matrix I J ℝ)
    (ε Δ : ℝ) {bigM : ℝ} (hM : 0 ≤ bigM) (α β : Matrix J J ℝ) :
    ∃ x_star v_star, IsRelaxedAllocationOptimal Ξ μ r ε Δ bigM α β x_star v_star := by
  classical
  have hfin : (taskAssignmentSet I J).Finite := finite_taskAssignmentSet
  obtain ⟨x₀, hx₀⟩ := taskAssignmentSet_nonempty (I := I) (J := J)
  let bestObj : Matrix I J ℝ → ℝ := fun x ↦
    penalizedAllocationObj r bigM x (max 0 (worstCaseWorkloadCVaR Ξ μ ε Δ α β x))
  obtain ⟨x_star, hx_mem, hx_max⟩ :=
    hfin.toFinset.exists_max_image bestObj ⟨x₀, (Set.Finite.mem_toFinset hfin).mpr hx₀⟩
  have hx_task : x_star ∈ taskAssignmentSet I J := (Set.Finite.mem_toFinset hfin).mp hx_mem
  refine ⟨x_star, max 0 (worstCaseWorkloadCVaR Ξ μ ε Δ α β x_star),
    isRelaxedAllocationOptimal_iff.mpr
      ⟨isRelaxedAllocationFeasible_max_zero Ξ μ ε Δ α β hx_task, fun x' v' hfeas' ↦ ?_⟩⟩
  obtain ⟨hx'_task, hv'_nn, hv'_ge⟩ := isRelaxedAllocationFeasible_iff.mp hfeas'
  have hpen : penalizedAllocationObj r bigM x' v' ≤ bestObj x' := by
    simp only [bestObj, penalizedAllocationObj_apply]
    linarith [mul_le_mul_of_nonneg_left (max_le hv'_nn hv'_ge) hM]
  exact hpen.trans (hx_max x' ((Set.Finite.mem_toFinset hfin).mpr hx'_task))

/-- When `0 < bigM`, every optimal pair `(x, v)` satisfies
`v = max 0 (worstCaseWorkloadCVaR Ξ μ ε Δ α β x)`. -/
theorem eq_max_zero_of_isRelaxedAllocationOptimal {Ξ : Set (I → ℝ)} {μ : I → ℝ} {r : Matrix I J ℝ}
    {ε Δ bigM : ℝ} (hM : 0 < bigM) {α β : Matrix J J ℝ} {x : Matrix I J ℝ} {v : ℝ}
    (hopt : IsRelaxedAllocationOptimal Ξ μ r ε Δ bigM α β x v) :
    v = max 0 (worstCaseWorkloadCVaR Ξ μ ε Δ α β x) := by
  obtain ⟨hfeas, hmax⟩ := isRelaxedAllocationOptimal_iff.mp hopt
  obtain ⟨hx_task, hv_nn, hv_ge⟩ := isRelaxedAllocationFeasible_iff.mp hfeas
  refine le_antisymm ?_ (max_le hv_nn hv_ge)
  by_contra hlt; push Not at hlt
  have hbetter := hmax x (max 0 (worstCaseWorkloadCVaR Ξ μ ε Δ α β x))
    (isRelaxedAllocationFeasible_max_zero Ξ μ ε Δ α β hx_task)
  simp only [penalizedAllocationObj_apply] at hbetter; linarith [mul_lt_mul_of_pos_left hlt hM]

/-- **Exact projection equivalence for `IsRelaxedApproxReforFeasible`** onto `(x, v)`. -/
theorem exists_isRelaxedApproxReforFeasible_iff {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ}
    {ε Δ : ℝ} (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hμ : μ ∈ Matrix.matrixPolyhedron G h) (hε : ε ∈ Set.Ioo 0 1)
    (α β : Matrix J J ℝ) (x : Matrix I J ℝ) (v : ℝ) :
    (∃ γ τ lam η₀ η, IsRelaxedApproxReforFeasible G h μ ε Δ α β x v γ τ lam η₀ η) ↔
      IsRelaxedAllocationFeasible (Matrix.matrixPolyhedron G h) μ ε Δ α β x v := by
  rw [isRelaxedAllocationFeasible_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨γ, τ, lam, η₀, η, hfeas⟩
    obtain ⟨hx_task, hv_nn, hdual, hobj⟩ := isRelaxedApproxReforFeasible_iff.mp hfeas
    exact ⟨hx_task, hv_nn, (worstCaseWorkloadCVaR_le_momentDualObj hΞ hμ hε hdual).trans hobj⟩
  · rintro ⟨hx_task, hv_nn, hv_ge⟩
    obtain ⟨_, γ, τ, lam, η₀, η, _, hdual, _, _, hEq⟩ :=
      exists_worstCaseWorkloadCVaR_primal_max_and_lp_min hΞ hμ hε Δ α β x
    exact ⟨γ, τ, lam, η₀, η,
      isRelaxedApproxReforFeasible_iff.mpr ⟨hx_task, hv_nn, hdual, hEq ▸ hv_ge⟩⟩

/-- Equivalence between `IsRelaxedApproxReforOptimal` and `IsRelaxedAllocationOptimal`. -/
theorem isRelaxedApproxReforOptimal_iff_isRelaxedAllocationOptimal {G : Matrix M I ℝ} {h : M → ℝ}
    {μ : I → ℝ} {r : Matrix I J ℝ} {ε Δ bigM : ℝ} (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hμ : μ ∈ Matrix.matrixPolyhedron G h) (hε : ε ∈ Set.Ioo 0 1)
    {α β : Matrix J J ℝ} {x : Matrix I J ℝ} {v γ τ : ℝ} {lam : I → ℝ} {η₀ : M → ℝ}
    {η : (J × J) ⊕ (J × J) → M → ℝ} :
    IsRelaxedApproxReforOptimal G h μ r ε Δ bigM α β x v γ τ lam η₀ η ↔
      IsRelaxedApproxReforFeasible G h μ ε Δ α β x v γ τ lam η₀ η ∧
        IsRelaxedAllocationOptimal (Matrix.matrixPolyhedron G h) μ r ε Δ bigM α β x v := by
  rw [isRelaxedApproxReforOptimal_iff, isRelaxedAllocationOptimal_iff]
  refine ⟨fun ⟨hfeas, hmax⟩ ↦ ⟨hfeas, ?_⟩, fun ⟨hfeas, _, hmax⟩ ↦ ⟨hfeas, ?_⟩⟩
  · refine ⟨(exists_isRelaxedApproxReforFeasible_iff hΞ hμ hε α β x v).mp
      ⟨γ, τ, lam, η₀, η, hfeas⟩, fun x' v' hfeas' ↦ ?_⟩
    obtain ⟨γ', τ', lam', η₀', η', hlp'⟩ :=
      (exists_isRelaxedApproxReforFeasible_iff hΞ hμ hε α β x' v').mpr hfeas'
    exact hmax x' v' γ' τ' lam' η₀' η' hlp'
  · intro x' v' γ' τ' lam' η₀' η' hlp'
    exact hmax x' v' ((exists_isRelaxedApproxReforFeasible_iff hΞ hμ hε α β x' v').mp
      ⟨γ', τ', lam', η₀', η', hlp'⟩)

/-- **Unconditional attainment of the explicit mixed-binary relaxed reformulation** for any
`(α, β)` and `0 ≤ bigM` over a compact polyhedron containing `μ`. -/
theorem exists_isRelaxedApproxReforOptimal {G : Matrix M I ℝ} {h : M → ℝ} {μ : I → ℝ}
    (r : Matrix I J ℝ) {ε Δ bigM : ℝ} (hΞ : IsCompact (Matrix.matrixPolyhedron G h))
    (hμ : μ ∈ Matrix.matrixPolyhedron G h) (hε : ε ∈ Set.Ioo 0 1) (hM : 0 ≤ bigM)
    (α β : Matrix J J ℝ) :
    ∃ x v γ τ lam η₀ η, IsRelaxedApproxReforOptimal G h μ r ε Δ bigM α β x v γ τ lam η₀ η := by
  obtain ⟨x, v, hopt⟩ :=
    exists_isRelaxedAllocationOptimal (Matrix.matrixPolyhedron G h) μ r ε Δ hM α β
  obtain ⟨γ, τ, lam, η₀, η, hfeas⟩ :=
    (exists_isRelaxedApproxReforFeasible_iff hΞ hμ hε α β x v).mpr
      (isRelaxedAllocationOptimal_iff.mp hopt).1
  exact ⟨x, v, γ, τ, lam, η₀, η,
    (isRelaxedApproxReforOptimal_iff_isRelaxedAllocationOptimal hΞ hμ hε).mpr ⟨hfeas, hopt⟩⟩

end RelaxedAllocationSubproblem

/-! ### 4. Generic sequential algorithm, convergence, and zero-slack guarantee -/

section GenericSequentialAlgorithm

/-- Sequence `g_n = penalizedAllocationObj r bigM (xSeq n) (vSeq n)` of relaxed objective values. -/
def seqObjVal {I J : Type*} [Fintype I] [Fintype J]
    (r : Matrix I J ℝ) (bigM : ℝ) (xSeq : ℕ → Matrix I J ℝ) (vSeq : ℕ → ℝ) (n : ℕ) : ℝ :=
  penalizedAllocationObj r bigM (xSeq n) (vSeq n)
theorem seqObjVal_def {I J : Type*} [Fintype I] [Fintype J]
    (r : Matrix I J ℝ) (bigM : ℝ) (xSeq : ℕ → Matrix I J ℝ) (vSeq : ℕ → ℝ) (n : ℕ) :
    seqObjVal r bigM xSeq vSeq n = penalizedAllocationObj r bigM (xSeq n) (vSeq n) := by rfl
@[simp, grind =]
theorem seqObjVal_apply {I J : Type*} [Fintype I] [Fintype J]
    (r : Matrix I J ℝ) (bigM : ℝ) (xSeq : ℕ → Matrix I J ℝ) (vSeq : ℕ → ℝ) (n : ℕ) :
    seqObjVal r bigM xSeq vSeq n = penalizedAllocationObj r bigM (xSeq n) (vSeq n) := by rfl

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]

/-- Trajectory predicate for the generic sequential alternating algorithm initialized at
`(uniformScalingMatrix J, uniformScalingMatrix J)`. -/
def IsGenericSeqTrajectory (Ξ : Set (I → ℝ)) (μ : I → ℝ) (r : Matrix I J ℝ) (ε Δ δ bigM : ℝ)
    (αSeq βSeq : ℕ → Matrix J J ℝ) (xSeq : ℕ → Matrix I J ℝ) (vSeq : ℕ → ℝ) : Prop :=
  αSeq 0 = uniformScalingMatrix J ∧ βSeq 0 = uniformScalingMatrix J ∧
    (∀ n : ℕ, IsRelaxedAllocationOptimal Ξ μ r ε Δ bigM (αSeq n) (βSeq n) (xSeq n) (vSeq n)) ∧
    ∀ n : ℕ, IsScalingSubproblemOptimal Ξ μ ε Δ δ (xSeq n) (αSeq (n + 1)) (βSeq (n + 1))
theorem isGenericSeqTrajectory_def (Ξ : Set (I → ℝ)) (μ : I → ℝ) (r : Matrix I J ℝ)
    (ε Δ δ bigM : ℝ) (αSeq βSeq : ℕ → Matrix J J ℝ) (xSeq : ℕ → Matrix I J ℝ) (vSeq : ℕ → ℝ) :
    IsGenericSeqTrajectory Ξ μ r ε Δ δ bigM αSeq βSeq xSeq vSeq =
      (αSeq 0 = uniformScalingMatrix J ∧ βSeq 0 = uniformScalingMatrix J ∧
        (∀ n : ℕ, IsRelaxedAllocationOptimal Ξ μ r ε Δ bigM (αSeq n) (βSeq n) (xSeq n) (vSeq n)) ∧
        ∀ n : ℕ, IsScalingSubproblemOptimal Ξ μ ε Δ δ (xSeq n) (αSeq (n + 1)) (βSeq (n + 1))) := by
  rfl
@[simp, grind =]
theorem isGenericSeqTrajectory_iff {Ξ : Set (I → ℝ)} {μ : I → ℝ} {r : Matrix I J ℝ}
    {ε Δ δ bigM : ℝ} {αSeq βSeq : ℕ → Matrix J J ℝ} {xSeq : ℕ → Matrix I J ℝ} {vSeq : ℕ → ℝ} :
    IsGenericSeqTrajectory Ξ μ r ε Δ δ bigM αSeq βSeq xSeq vSeq ↔
      αSeq 0 = uniformScalingMatrix J ∧ βSeq 0 = uniformScalingMatrix J ∧
        (∀ n : ℕ, IsRelaxedAllocationOptimal Ξ μ r ε Δ bigM (αSeq n) (βSeq n) (xSeq n) (vSeq n)) ∧
        ∀ n : ℕ, IsScalingSubproblemOptimal Ξ μ ε Δ δ (xSeq n) (αSeq (n + 1)) (βSeq (n + 1)) := by
  exact Iff.rfl

/-- **Existence of a generic sequential trajectory** via inductive subproblem attainment. -/
theorem exists_isGenericSeqTrajectory {Ξ : Set (I → ℝ)} {μ : I → ℝ} (r : Matrix I J ℝ)
    {ε Δ δ bigM : ℝ} (hΞ : IsCompact Ξ) (hne : (meanSupportAmbiguitySet Ξ μ).Nonempty)
    (hε : ε ∈ Set.Ioo 0 1) (hδ : δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹) (hM : 0 ≤ bigM) :
    ∃ αSeq βSeq xSeq vSeq, IsGenericSeqTrajectory Ξ μ r ε Δ δ bigM αSeq βSeq xSeq vSeq := by
  classical
  let xvStep : Matrix J J ℝ → Matrix J J ℝ → Matrix I J ℝ × ℝ := fun α β ↦
    let hex := exists_isRelaxedAllocationOptimal Ξ μ r ε Δ hM α β
    (hex.choose, hex.choose_spec.choose)
  have hxvStep : ∀ α β,
      IsRelaxedAllocationOptimal Ξ μ r ε Δ bigM α β (xvStep α β).1 (xvStep α β).2 :=
    fun α β ↦ (exists_isRelaxedAllocationOptimal Ξ μ r ε Δ hM α β).choose_spec.choose_spec
  let abStep : Matrix I J ℝ → Matrix J J ℝ × Matrix J J ℝ := fun x ↦
    let hex := exists_isScalingSubproblemOptimal hΞ hne hε hδ Δ x
    (hex.choose, hex.choose_spec.choose)
  have habStep : ∀ x, IsScalingSubproblemOptimal Ξ μ ε Δ δ x (abStep x).1 (abStep x).2 :=
    fun x ↦ (exists_isScalingSubproblemOptimal hΞ hne hε hδ Δ x).choose_spec.choose_spec
  let abSeq : ℕ → Matrix J J ℝ × Matrix J J ℝ :=
    Nat.rec (uniformScalingMatrix J, uniformScalingMatrix J) fun _ p ↦ abStep (xvStep p.1 p.2).1
  exact ⟨fun n ↦ (abSeq n).1, fun n ↦ (abSeq n).2,
    fun n ↦ (xvStep (abSeq n).1 (abSeq n).2).1, fun n ↦ (xvStep (abSeq n).1 (abSeq n).2).2,
    isGenericSeqTrajectory_iff.mpr ⟨rfl, rfl, fun n ↦ hxvStep (abSeq n).1 (abSeq n).2,
      fun n ↦ habStep (xvStep (abSeq n).1 (abSeq n).2).1⟩⟩

/-- Every scaling pair `(αSeq n, βSeq n)` along an `IsGenericSeqTrajectory` belongs to
`scalingSimplexSet J δ` when `δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹`. -/
theorem mem_scalingSimplexSet_of_isGenericSeqTrajectory {Ξ : Set (I → ℝ)} {μ : I → ℝ}
    {r : Matrix I J ℝ} {ε Δ δ bigM : ℝ} (hδ : δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹)
    {αSeq βSeq : ℕ → Matrix J J ℝ} {xSeq : ℕ → Matrix I J ℝ} {vSeq : ℕ → ℝ}
    (htraj : IsGenericSeqTrajectory Ξ μ r ε Δ δ bigM αSeq βSeq xSeq vSeq) (n : ℕ) :
    (αSeq n, βSeq n) ∈ scalingSimplexSet J δ := by
  obtain ⟨hα0, hβ0, _, hscale⟩ := isGenericSeqTrajectory_iff.mp htraj
  cases n with
  | zero => rw [hα0, hβ0]; exact uniformScalingPair_mem_scalingSimplexSet_iff.mpr hδ
  | succ m => exact (isScalingSubproblemOptimal_iff.mp (hscale m)).1

/-- Cross-step feasibility: `(xSeq n, vSeq n)` remains feasible at
`(αSeq (n + 1), βSeq (n + 1))`. -/
theorem isRelaxedAllocationFeasible_succ_of_isGenericSeqTrajectory {Ξ : Set (I → ℝ)} {μ : I → ℝ}
    {r : Matrix I J ℝ} {ε Δ δ bigM : ℝ} (hδ : δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹)
    {αSeq βSeq : ℕ → Matrix J J ℝ} {xSeq : ℕ → Matrix I J ℝ} {vSeq : ℕ → ℝ}
    (htraj : IsGenericSeqTrajectory Ξ μ r ε Δ δ bigM αSeq βSeq xSeq vSeq) (n : ℕ) :
    IsRelaxedAllocationFeasible Ξ μ ε Δ (αSeq (n + 1)) (βSeq (n + 1)) (xSeq n) (vSeq n) := by
  have hmem := mem_scalingSimplexSet_of_isGenericSeqTrajectory hδ htraj n
  obtain ⟨_, _, hrel, hscale⟩ := isGenericSeqTrajectory_iff.mp htraj
  obtain ⟨hx_task, hv_nn, hv_ge⟩ :=
    isRelaxedAllocationFeasible_iff.mp (isRelaxedAllocationOptimal_iff.mp (hrel n)).1
  exact isRelaxedAllocationFeasible_iff.mpr ⟨hx_task, hv_nn,
    ((isScalingSubproblemOptimal_iff.mp (hscale n)).2 (αSeq n, βSeq n) hmem).trans hv_ge⟩

/-- **Monotonicity of the sequential objective values** along any `IsGenericSeqTrajectory`. -/
theorem monotone_seqObjVal_of_isGenericSeqTrajectory {Ξ : Set (I → ℝ)} {μ : I → ℝ}
    {r : Matrix I J ℝ} {ε Δ δ bigM : ℝ} (hδ : δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹)
    {αSeq βSeq : ℕ → Matrix J J ℝ} {xSeq : ℕ → Matrix I J ℝ} {vSeq : ℕ → ℝ}
    (htraj : IsGenericSeqTrajectory Ξ μ r ε Δ δ bigM αSeq βSeq xSeq vSeq) :
    Monotone (seqObjVal r bigM xSeq vSeq) :=
  monotone_nat_of_le_succ fun n ↦
    (isRelaxedAllocationOptimal_iff.mp ((isGenericSeqTrajectory_iff.mp htraj).2.2.1 (n + 1))).2
      (xSeq n) (vSeq n) (isRelaxedAllocationFeasible_succ_of_isGenericSeqTrajectory hδ htraj n)

/-- **Upper boundedness of the sequential objective values** when `0 ≤ bigM`. -/
theorem bddAbove_range_seqObjVal_of_isGenericSeqTrajectory {Ξ : Set (I → ℝ)} {μ : I → ℝ}
    {r : Matrix I J ℝ} {ε Δ δ bigM : ℝ} (hM : 0 ≤ bigM)
    {αSeq βSeq : ℕ → Matrix J J ℝ} {xSeq : ℕ → Matrix I J ℝ} {vSeq : ℕ → ℝ}
    (htraj : IsGenericSeqTrajectory Ξ μ r ε Δ δ bigM αSeq βSeq xSeq vSeq) :
    BddAbove (Set.range (seqObjVal r bigM xSeq vSeq)) := by
  obtain ⟨_, _, hrel, _⟩ := isGenericSeqTrajectory_iff.mp htraj
  refine ⟨∑ i : I, ∑ j : J, |r i j|, ?_⟩; rintro _ ⟨n, rfl⟩
  obtain ⟨hx_task, hv_nn, _⟩ :=
    isRelaxedAllocationFeasible_iff.mp (isRelaxedAllocationOptimal_iff.mp (hrel n)).1
  have hrew : allocationReward r (xSeq n) ≤ ∑ i : I, ∑ j : J, |r i j| := by
    rw [allocationReward_apply]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rcases hx_task.1 i j with h0 | h1
    · rw [h0, mul_zero]; exact abs_nonneg _
    · rw [h1, mul_one]; exact le_abs_self _
  rw [seqObjVal_apply, penalizedAllocationObj_apply]; linarith [mul_nonneg hM hv_nn]

/-- **Convergence of the sequential objective values** to a finite limit `g_lim`. -/
theorem tendsto_seqObjVal_of_isGenericSeqTrajectory {Ξ : Set (I → ℝ)} {μ : I → ℝ}
    {r : Matrix I J ℝ} {ε Δ δ bigM : ℝ} (hδ : δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹) (hM : 0 ≤ bigM)
    {αSeq βSeq : ℕ → Matrix J J ℝ} {xSeq : ℕ → Matrix I J ℝ} {vSeq : ℕ → ℝ}
    (htraj : IsGenericSeqTrajectory Ξ μ r ε Δ δ bigM αSeq βSeq xSeq vSeq) :
    ∃ g_lim : ℝ, Tendsto (seqObjVal r bigM xSeq vSeq) atTop (𝓝 g_lim) ∧
      (∀ n : ℕ, seqObjVal r bigM xSeq vSeq n ≤ g_lim) ∧
      Tendsto (fun n : ℕ ↦ |seqObjVal r bigM xSeq vSeq (n + 1) - seqObjVal r bigM xSeq vSeq n|)
        atTop (𝓝 0) := by
  have hbdd := bddAbove_range_seqObjVal_of_isGenericSeqTrajectory hM htraj
  have htend := tendsto_atTop_ciSup (monotone_seqObjVal_of_isGenericSeqTrajectory hδ htraj) hbdd
  have hsucc := (tendsto_add_atTop_iff_nat 1).mpr htend
  exact ⟨⨆ n, seqObjVal r bigM xSeq vSeq n, htend, fun n ↦ le_ciSup hbdd n,
    by simpa using (hsucc.sub htend).abs⟩

/-- Zero-indexed terminal step `n < T` (corresponding to loop index `t = n + 1 ≤ T`) of the
finite-horizon sequential loop: never breaks at `n = 0` (`g_0 = +∞`), stops at the least
`1 ≤ n < T` with `0 < g n` and `|g n - g (n - 1)| / g n < θ` if one exists, and otherwise returns
`T - 1`. Requiring `0 < g n` guards the relative-gap quotient against division by zero or sign
inversion when `g n ≤ 0`. -/
noncomputable def genericSeqStopStep (T : ℕ) (θ : ℝ) (g : ℕ → ℝ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, 1 ≤ n ∧ n < T ∧ 0 < g n ∧ |g n - g (n - 1)| / g n < θ then
    Nat.find h
  else
    T - 1

/-- Definitional unfolding of `genericSeqStopStep`. -/
theorem genericSeqStopStep_def (T : ℕ) (θ : ℝ) (g : ℕ → ℝ) :
    genericSeqStopStep T θ g =
      @dite ℕ (∃ n : ℕ, 1 ≤ n ∧ n < T ∧ 0 < g n ∧ |g n - g (n - 1)| / g n < θ)
        (Classical.propDecidable _) (fun h ↦ @Nat.find _ (Classical.decPred _) h)
        (fun _ ↦ T - 1) := by
  classical
  dsimp [genericSeqStopStep]
  split_ifs with h
  · congr 1
  · rfl

/-- When no positive iterate `1 ≤ n < T` satisfies `|g n - g (n - 1)| / g n < θ`,
`genericSeqStopStep T θ g` falls back to `T - 1`. -/
theorem genericSeqStopStep_eq_sub_one_of_not {T : ℕ} {θ : ℝ} {g : ℕ → ℝ}
    (h : ¬ ∃ n : ℕ, 1 ≤ n ∧ n < T ∧ 0 < g n ∧ |g n - g (n - 1)| / g n < θ) :
    genericSeqStopStep T θ g = T - 1 := by
  classical
  dsimp [genericSeqStopStep]
  split_ifs
  rfl

/-- For any positive iteration budget `0 < T`, `genericSeqStopStep T θ g < T`. -/
theorem genericSeqStopStep_lt {T : ℕ} (hT : 0 < T) (θ : ℝ) (g : ℕ → ℝ) :
    genericSeqStopStep T θ g < T := by
  classical
  dsimp [genericSeqStopStep]; split_ifs with h
  · exact (Nat.find_spec h).2.1
  · exact Nat.sub_lt hT zero_lt_one

/-- When a tolerance-satisfying positive iterate `1 ≤ n < T` exists, `genericSeqStopStep T θ g` is
the least such iterate. -/
theorem genericSeqStopStep_spec_of_exists {T : ℕ} {θ : ℝ} {g : ℕ → ℝ}
    (h : ∃ n : ℕ, 1 ≤ n ∧ n < T ∧ 0 < g n ∧ |g n - g (n - 1)| / g n < θ) :
    1 ≤ genericSeqStopStep T θ g ∧ genericSeqStopStep T θ g < T ∧
      0 < g (genericSeqStopStep T θ g) ∧
      |g (genericSeqStopStep T θ g) - g (genericSeqStopStep T θ g - 1)| /
          g (genericSeqStopStep T θ g) < θ ∧
      ∀ m : ℕ, 1 ≤ m → m < genericSeqStopStep T θ g → 0 < g m →
        θ ≤ |g m - g (m - 1)| / g m := by
  classical
  have heq : genericSeqStopStep T θ g = Nat.find h := by dsimp [genericSeqStopStep]; split_ifs; rfl
  rw [heq]; obtain ⟨h1, hlt, hpos, hgap⟩ := Nat.find_spec h
  refine ⟨h1, hlt, hpos, hgap, fun m hm₁ hmlt hmpos ↦ ?_⟩
  have hnot := Nat.find_min h hmlt; push Not at hnot; exact hnot hm₁ (hmlt.trans hlt) hmpos

/-- If `g` converges to `0 < g_lim`, then for every tolerance `0 < θ` there exists `N ≥ 1` such
that for every horizon `T > N`, `genericSeqStopStep T θ g` stops via the guarded relative-gap
criterion at or before step `N` with `0 < g (genericSeqStopStep T θ g)`. -/
theorem eventually_genericSeqStopStep_lt_tol {g : ℕ → ℝ} {g_lim θ : ℝ}
    (hg : Tendsto g atTop (𝓝 g_lim)) (hg_pos : 0 < g_lim) (hθ : 0 < θ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ T : ℕ, N < T →
      1 ≤ genericSeqStopStep T θ g ∧ genericSeqStopStep T θ g ≤ N ∧
        0 < g (genericSeqStopStep T θ g) ∧
        |g (genericSeqStopStep T θ g) - g (genericSeqStopStep T θ g - 1)| /
          g (genericSeqStopStep T θ g) < θ := by
  have hsucc : Tendsto (fun n : ℕ ↦ g (n + 1)) atTop (𝓝 g_lim) :=
    (tendsto_add_atTop_iff_nat 1).mpr hg
  have hdiff : Tendsto (fun n : ℕ ↦ |g (n + 1) - g n|) atTop (𝓝 0) := by
    simpa using (hsucc.sub hg).abs
  have hratio : Tendsto (fun n : ℕ ↦ |g (n + 1) - g n| / g (n + 1)) atTop (𝓝 0) := by
    have hdiv := Filter.Tendsto.div hdiff hsucc hg_pos.ne'; rwa [zero_div] at hdiv
  have hev : ∀ᶠ n : ℕ in atTop, 0 < g (n + 1) ∧ |g (n + 1) - g n| / g (n + 1) < θ :=
    (hsucc.eventually (Ioi_mem_nhds hg_pos)).and (hratio.eventually (Iio_mem_nhds hθ))
  obtain ⟨m, hm_pos, hm_gap⟩ := hev.exists
  refine ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), fun T hT ↦ ?_⟩
  obtain ⟨h1, _, hpos, hgap, hmin⟩ := genericSeqStopStep_spec_of_exists
    ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), hT, hm_pos, by simpa using hm_gap⟩
  refine ⟨h1, ?_, hpos, hgap⟩; by_contra hgt; push Not at hgt
  have hge := hmin (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) hgt hm_pos
  rw [Nat.add_sub_cancel] at hge
  linarith

/-- **Zero-slack feasibility and lower-bound guarantee**: when `vSeq n = 0` under `0 < δ`,
`xSeq n` is feasible for the distributionally robust fairness problem and `seqObjVal` at step `n`
lower-bounds every optimal distributionally robust reward `allocationReward r x_dro`. -/
theorem isDRFairFeasible_and_le_of_isGenericSeqTrajectory_zero_slack {Ξ : Set (I → ℝ)} {μ : I → ℝ}
    {r : Matrix I J ℝ} {ε Δ δ bigM : ℝ} (hΞ : IsCompact Ξ) (hε : ε ∈ Set.Ioo 0 1)
    (hδ_pos : 0 < δ) (hδ : δ ≤ ((Fintype.card J : ℝ) ^ 2)⁻¹)
    {αSeq βSeq : ℕ → Matrix J J ℝ} {xSeq : ℕ → Matrix I J ℝ} {vSeq : ℕ → ℝ}
    (htraj : IsGenericSeqTrajectory Ξ μ r ε Δ δ bigM αSeq βSeq xSeq vSeq)
    {n : ℕ} (hv : vSeq n = 0) :
    xSeq n ∈ taskAssignmentSet I J ∧ xSeq n ∈ drFairAllocationSet Ξ μ Δ ε ∧
      seqObjVal r bigM xSeq vSeq n = allocationReward r (xSeq n) ∧
      (∃ x_dro : Matrix I J ℝ, IsDRFairOptimal Ξ μ r Δ ε x_dro) ∧
      ∀ x_dro : Matrix I J ℝ, IsDRFairOptimal Ξ μ r Δ ε x_dro →
        seqObjVal r bigM xSeq vSeq n ≤ allocationReward r x_dro := by
  have hpos := isPosScaling_of_mem_scalingSimplexSet hδ_pos
    (mem_scalingSimplexSet_of_isGenericSeqTrajectory hδ htraj n)
  obtain ⟨hx_task, _, hv_ge⟩ := isRelaxedAllocationFeasible_iff.mp
    (isRelaxedAllocationOptimal_iff.mp ((isGenericSeqTrajectory_iff.mp htraj).2.2.1 n)).1
  have hx_dr : xSeq n ∈ drFairAllocationSet Ξ μ Δ ε :=
    cvarFairAllocationSet_subset_drFairAllocationSet hΞ hε hpos
      (mem_cvarFairAllocationSet_iff.mpr (hv ▸ hv_ge))
  have hobj : seqObjVal r bigM xSeq vSeq n = allocationReward r (xSeq n) := by
    simp [seqObjVal_apply, penalizedAllocationObj_apply, hv]
  exact ⟨hx_task, hx_dr, hobj, exists_isDRFairOptimal r ⟨xSeq n, hx_task, hx_dr⟩,
    fun x_dro hdro ↦ hobj ▸ (isDRFairOptimal_iff.mp hdro).2.2 (xSeq n) hx_task hx_dr⟩

end GenericSequentialAlgorithm

end Papers.arxiv_2103_04166
