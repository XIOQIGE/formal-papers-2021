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

public import Papers.arxiv_2103_04166.BoxAlgorithm

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2103.04166v1`

This module formalizes compiling counterexamples on genuine paper carriers for the two
statement-level discrepancies documented in `README.md#formalization-notes` for
`Fair.tex` (`arXiv:2103.04166v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Redundant zero row in `μ ∈ int(Ξ) ↔ G μ < h` (`Fair.tex:145`)**:
   `counterexample_interior_matrixPolyhedron_not_strict_lt` exhibits a compact nonempty polyhedron
   `Ξ = Matrix.matrixPolyhedron G h = [0, 1]` in `Fin 1 → ℝ` with an interior mean `μ = ![1 / 2]`
   for which `(G *ᵥ μ) 2 = h 2 = 0`, disproving the backward implication `μ ∈ interior Ξ → G μ < h`.
2. **Unguarded stopping quotient `|g_t - g_{t-1}| / g_t < θ` when `g_t < 0`
   (`Fair.tex:365, 519`)**:
   `counterexample_unguarded_stopping_ratio_nonpos` constructs a single connected Algorithm 2
   trajectory (`IsHyperBoxSeqTrajectory`) on 2 tasks and 2 workers with `l = ![1, 1]`,
   `u = ![3, 3]`, `μ = ![2, 2] ∈ interior (Convex.piBox l u)`, `Δ = 1 / 2`, `ε = 1 / 2`,
   `δ = 1 / 100`, `bigM = 100`, and `r i j = -1` whose own monotone sequence
   `g = seqObjVal r 100 xSeq vSeq` satisfies `g 0 ≤ -79 / 2 < -15 / 2 ≤ g 1 ≤ -2 < 0`, giving a
   relative jump `|g 1 - g 0| / |g 1| ≥ 4` (`> 400%`) while the unguarded quotient satisfies
   `|g 1 - g 0| / g 1 < 0 < θ` for every `θ > 0` and the guarded rule `genericSeqStopStep` does
   not trigger prematurely on nonpositive iterates.

## Main declarations

* `counterexample_interior_matrixPolyhedron_not_strict_lt`
* `counterexample_unguarded_stopping_ratio_nonpos`

## Source correspondence

* `Fair.tex` (`arXiv:2103.04166v1`):
  * Line 145 (`μ ∈ int(Ξ)` vs `G μ < h`):
    `counterexample_interior_matrixPolyhedron_not_strict_lt`.
  * Lines 365, 519 (`|g_t - g_{t-1}| / g_t < θ` for `g_t < 0`):
    `counterexample_unguarded_stopping_ratio_nonpos`.

## Formalization Notes

Both theorems in this module serve as the formal counterexamples for
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_04166

open MeasureTheory Set
open scoped BigOperators Matrix

/-- **Counterexample to `μ ∈ interior (G.matrixPolyhedron h) → ∀ m, (G *ᵥ μ) m < h m`**
(`Fair.tex:145`, `arXiv:2103.04166v1`): adding a redundant zero row `0ᵀ ξ ≤ 0` to the compact
polyhedron `[0, 1] ⊆ Fin 1 → ℝ` preserves compactness and interiority of `μ = ![1 / 2]`, while
violating strict inequality `(G *ᵥ μ) 2 < h 2`. -/
theorem counterexample_interior_matrixPolyhedron_not_strict_lt :
    ∃ (G : Matrix (Fin 3) (Fin 1) ℝ) (h : Fin 3 → ℝ) (μ : Fin 1 → ℝ),
      IsCompact (Matrix.matrixPolyhedron G h) ∧
      μ ∈ interior (Matrix.matrixPolyhedron G h) ∧
      ¬ ∀ m : Fin 3, (G *ᵥ μ) m < h m := by
  let G : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun m _ ↦ ![1, -1, 0] m
  let h : Fin 3 → ℝ := ![1, 0, 0]
  let μ : Fin 1 → ℝ := ![1 / 2]
  have hpoly : Matrix.matrixPolyhedron G h = Convex.piBox ![0] ![1] := by
    ext ξ
    rw [Matrix.mem_matrixPolyhedron_iff, Convex.mem_piBox_iff]
    constructor
    · intro hle i
      have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      have h0 : ξ 0 ≤ 1 := by
        simpa [G, h, Matrix.mulVec, dotProduct] using hle 0
      have h1 : -ξ 0 ≤ 0 := by
        simpa [G, h, Matrix.mulVec, dotProduct] using hle 1
      exact ⟨by change (0 : ℝ) ≤ ξ 0; linarith, h0⟩
    · intro hbox m
      have h0 := hbox 0
      fin_cases m
      · simpa [G, h, Matrix.mulVec, dotProduct] using h0.2
      · simpa [G, h, Matrix.mulVec, dotProduct] using neg_le_neg h0.1
      · simp [G, h, Matrix.mulVec, dotProduct]
  refine ⟨G, h, μ, hpoly ▸ isCompact_piBox ![0] ![1], ?_, ?_⟩
  · rw [hpoly, Convex.interior_piBox]
    intro i
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    norm_num
  · intro hlt
    have h2 : (G *ᵥ μ) 2 < h 2 := hlt 2
    simp [G, h, μ, Matrix.mulVec, dotProduct] at h2

private lemma cvar_ge_const_of_discreteAmbiguityMeasure {I κ : Type*} [Countable I] [Fintype κ]
    {p : κ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k : κ, p k = 1) (ξ_k : κ → I → ℝ)
    {ε C : ℝ} (hε : ε ∈ Set.Ioo 0 1) {ℓ : (I → ℝ) → ℝ} (hC : ∀ k, C ≤ ℓ (ξ_k k)) :
    C ≤ cvar (discreteAmbiguityMeasure p ξ_k) ε ℓ := by
  rw [cvar_apply]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨τ, rfl⟩
  rw [cvarObj_apply, integral_discreteAmbiguityMeasure hp0]
  have hsum_le : max 0 (C - τ) ≤ ∑ k : κ, p k * max 0 (ℓ (ξ_k k) - τ) := by
    calc
      max 0 (C - τ) = (∑ k : κ, p k) * max 0 (C - τ) := by rw [hp1, one_mul]
      _ = ∑ k : κ, p k * max 0 (C - τ) := Finset.sum_mul _ _ _
      _ ≤ ∑ k : κ, p k * max 0 (ℓ (ξ_k k) - τ) := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hp0 k)
        exact max_le_max_left 0 (sub_le_sub_right (hC k) τ)
  have hε_inv_ge : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε.1).mpr hε.2.le
  have hmax_nn : 0 ≤ max 0 (C - τ) := le_max_left _ _
  have hmul_ge : max 0 (C - τ) ≤ ε⁻¹ * ∑ k : κ, p k * max 0 (ℓ (ξ_k k) - τ) := by
    calc
      max 0 (C - τ) = 1 * max 0 (C - τ) := (one_mul _).symm
      _ ≤ ε⁻¹ * max 0 (C - τ) := mul_le_mul_of_nonneg_right hε_inv_ge hmax_nn
      _ ≤ ε⁻¹ * ∑ k : κ, p k * max 0 (ℓ (ξ_k k) - τ) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hε.1.le)
  have hct : C - τ ≤ max 0 (C - τ) := le_max_right _ _
  linarith

private lemma cvar_ge_const_of_dirac {I : Type*} [Countable I] (μ : I → ℝ)
    {ε C : ℝ} (hε : ε ∈ Set.Ioo 0 1) {ℓ : (I → ℝ) → ℝ} (hC : C ≤ ℓ μ) :
    C ≤ cvar (Measure.dirac μ) ε ℓ := by
  rw [cvar_apply]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨τ, rfl⟩
  rw [cvarObj_apply, integral_dirac]
  have hε_inv_ge : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε.1).mpr hε.2.le
  have hmax_nn : 0 ≤ max 0 (ℓ μ - τ) := le_max_left _ _
  have h1 : ℓ μ - τ ≤ max 0 (ℓ μ - τ) := le_max_right _ _
  have h2 : max 0 (ℓ μ - τ) ≤ ε⁻¹ * max 0 (ℓ μ - τ) := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hε_inv_ge hmax_nn
  linarith

private lemma worstCaseWorkloadCVaR_le_const_of_forall {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty J] {Ξ : Set (I → ℝ)} {μ : I → ℝ} {ε Δ C : ℝ}
    (hΞ : IsCompact Ξ) (hQne : (meanSupportAmbiguitySet Ξ μ).Nonempty)
    (hε : ε ∈ Set.Ioo 0 1) (α β : Matrix J J ℝ) (x : Matrix I J ℝ)
    (hbound : ∀ ξ ∈ Ξ, maxAffineLoss (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ) ξ ≤ C) :
    worstCaseWorkloadCVaR Ξ μ ε Δ α β x ≤ C := by
  rw [worstCaseWorkloadCVaR_apply, worstCaseLinearCVaR_def]
  refine csSup_le (hQne.image _) ?_
  rintro _ ⟨Q, hQ, rfl⟩
  have : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_meanSupportAmbiguitySet hQ
  have hint : Integrable (maxAffineLoss (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)) Q :=
    integrable_of_continuous_of_mem_meanSupportAmbiguitySet_of_isCompact hΞ hQ
      (continuous_maxAffineLoss _ _)
  have hae : ∀ᵐ ξ ∂Q,
      max 0 (maxAffineLoss (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ) ξ - C) = 0 := by
    filter_upwards [ae_mem_of_mem_meanSupportAmbiguitySet hQ] with ξ hξ
    exact max_eq_left (sub_nonpos.mpr (hbound ξ hξ))
  calc
    cvar Q ε (maxAffineLoss (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ))
        ≤ cvarObj Q ε (maxAffineLoss (scaledWorkloadVec α β x) (scaledWorkloadConst α β Δ)) C :=
      cvar_le_cvarObj hε hint C
    _ = C := by
      rw [cvarObj_apply, integral_eq_zero_of_ae hae, mul_zero, add_zero]

/-- **Counterexample to the unguarded stopping test `|g_t - g_{t-1}| / g_t < θ` when `g_t < 0`**
(`Fair.tex:365, 519`, `arXiv:2103.04166v1`): on the 2-task, 2-worker hyperrectangular instance
`l = ![1, 1]`, `u = ![3, 3]`, `μ = ![2, 2] ∈ interior (Convex.piBox l u)`, `Δ = 1 / 2`,
`ε = 1 / 2`, `δ = 1 / 100`, `bigM = 100`, and `r i j = -1` (all standing assumptions satisfied),
there exists a genuine Algorithm 2 trajectory `IsHyperBoxSeqTrajectory` whose own monotone
objective sequence `g = seqObjVal r 100 xSeq vSeq` satisfies:
- `g 0 ≤ -79 / 2 < -15 / 2 ≤ g 1 ≤ -2 < 0` (zero-indexed, corresponding to `t = 1, 2`),
- a true relative change `|g 1 - g 0| / |g 1| ≥ 4` (`> 400%`),
- yet for every tolerance `θ > 0`, the unguarded ratio `|g 1 - g 0| / g 1` is strictly negative
  and hence `< θ` (triggering premature termination at `t = 2`),
- while the repaired stopping criterion `genericSeqStopStep` requires `0 < g n` and never triggers
  prematurely on any negative iterate. -/
theorem counterexample_unguarded_stopping_ratio_nonpos :
    let l : Fin 2 → ℝ := ![1, 1]
    let u : Fin 2 → ℝ := ![3, 3]
    let μ : Fin 2 → ℝ := ![2, 2]
    let r : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (-1 : ℝ)
    μ ∈ interior (Convex.piBox l u) ∧
    ∃ (αSeq βSeq : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (xSeq : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
        (vSeq : ℕ → ℝ),
      IsHyperBoxSeqTrajectory l u μ r (1 / 2) (1 / 2) (1 / 100) 100 αSeq βSeq xSeq vSeq ∧
      let g : ℕ → ℝ := seqObjVal r 100 xSeq vSeq
      Monotone g ∧
      g 0 ≤ -79 / 2 ∧
      -15 / 2 ≤ g 1 ∧
      g 1 ≤ -2 ∧
      4 ≤ |g 1 - g 0| / |g 1| ∧
      (∀ θ : ℝ, 0 < θ → |g 1 - g 0| / g 1 < 0 ∧ |g 1 - g 0| / g 1 < θ) ∧
      ∀ (T : ℕ) (θ : ℝ), 1 ≤ T → 0 < θ → genericSeqStopStep T θ g = T - 1 := by
  let l : Fin 2 → ℝ := ![1, 1]
  let u : Fin 2 → ℝ := ![3, 3]
  let μ : Fin 2 → ℝ := ![2, 2]
  let r : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (-1 : ℝ)
  have hμ_int : μ ∈ interior (Convex.piBox l u) := by
    rw [Convex.interior_piBox]
    intro i
    fin_cases i <;> (change (1 : ℝ) < 2 ∧ (2 : ℝ) < 3; norm_num)
  have hμ : μ ∈ Convex.piBox l u := interior_subset hμ_int
  have hε : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by rw [Set.mem_Ioo]; norm_num
  have hδ : (1 / 100 : ℝ) ≤ ((Fintype.card (Fin 2) : ℝ) ^ 2)⁻¹ := by
    simp only [Fintype.card_fin]; norm_num
  have hM_nn : (0 : ℝ) ≤ 100 := by norm_num
  have hΞ : IsCompact (Convex.piBox l u) := isCompact_piBox l u
  have hQne : (meanSupportAmbiguitySet (Convex.piBox l u) μ).Nonempty :=
    ⟨Measure.dirac μ, dirac_mem_meanSupportAmbiguitySet hμ⟩
  obtain ⟨αSeq, βSeq, xSeq, vSeq, htraj⟩ :=
    exists_isHyperBoxSeqTrajectory (I := Fin 2) (J := Fin 2) (Δ := 1 / 2) r hμ hε hδ hM_nn
  have hgen := htraj.toGenericSeqTrajectory hμ hε
  have hmono : Monotone (seqObjVal r 100 xSeq vSeq) :=
    monotone_seqObjVal_of_isHyperBoxSeqTrajectory hμ hε hδ htraj
  have hrew : ∀ x ∈ taskAssignmentSet (Fin 2) (Fin 2), allocationReward r x = -2 := by
    intro x hx
    rw [allocationReward_apply]
    calc
      ∑ i : Fin 2, ∑ j : Fin 2, r i j * x i j
          = ∑ i : Fin 2, -(∑ j : Fin 2, x i j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [r, Finset.sum_neg_distrib]
      _ = ∑ _i : Fin 2, (-1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by rw [hx.2 i]
      _ = -2 := by norm_num
  have hgn_le : ∀ n : ℕ, seqObjVal r 100 xSeq vSeq n ≤ -2 := by
    intro n
    have hopt_n := (isGenericSeqTrajectory_iff.mp hgen).2.2.1 n
    have hfeas_n := (isRelaxedAllocationOptimal_iff.mp hopt_n).1
    have hx_n := (isRelaxedAllocationFeasible_iff.mp hfeas_n).1
    have hv_nn := (isRelaxedAllocationFeasible_iff.mp hfeas_n).2.1
    rw [seqObjVal_apply, penalizedAllocationObj_apply, hrew _ hx_n]
    linarith
  have hα0 : αSeq 0 = uniformScalingMatrix (Fin 2) := (isGenericSeqTrajectory_iff.mp hgen).1
  have hβ0 : βSeq 0 = uniformScalingMatrix (Fin 2) := (isGenericSeqTrajectory_iff.mp hgen).2.1
  have hopt0 := (isGenericSeqTrajectory_iff.mp hgen).2.2.1 0
  have hfeas0 := (isRelaxedAllocationOptimal_iff.mp hopt0).1
  have hx0_task : xSeq 0 ∈ taskAssignmentSet (Fin 2) (Fin 2) :=
    (isRelaxedAllocationFeasible_iff.mp hfeas0).1
  have hv0_ge : worstCaseWorkloadCVaR (Convex.piBox l u) μ (1 / 2) (1 / 2)
      (αSeq 0) (βSeq 0) (xSeq 0) ≤ vSeq 0 :=
    (isRelaxedAllocationFeasible_iff.mp hfeas0).2.2
  have hunif_val : ∀ j j' : Fin 2, uniformScalingMatrix (Fin 2) j j' = 1 / 4 := by
    intro j j'
    simp [uniformScalingMatrix_apply]
    norm_num
  have hrow0 : xSeq 0 0 0 + xSeq 0 0 1 = 1 := by
    simpa [Fin.sum_univ_two] using hx0_task.2 0
  have hrow1 : xSeq 0 1 0 + xSeq 0 1 1 = 1 := by
    simpa [Fin.sum_univ_two] using hx0_task.2 1
  have h00_bin : xSeq 0 0 0 = 0 ∨ xSeq 0 0 0 = 1 := hx0_task.1 0 0
  have h10_bin : xSeq 0 1 0 = 0 ∨ xSeq 0 1 0 = 1 := hx0_task.1 1 0
  have hcvar0_ge : (3 / 8 : ℝ) ≤ worstCaseWorkloadCVaR (Convex.piBox l u) μ (1 / 2) (1 / 2)
      (αSeq 0) (βSeq 0) (xSeq 0) := by
    rw [hα0, hβ0, worstCaseWorkloadCVaR_apply]
    have hbranch : ∀ (ξ : Fin 2 → ℝ) (j j' : Fin 2),
        (1 / 4 : ℝ) * ((∑ i : Fin 2, ξ i * (xSeq 0 i j - xSeq 0 i j')) - 1 / 2) ≤
          maxAffineLoss
            (scaledWorkloadVec (uniformScalingMatrix (Fin 2)) (uniformScalingMatrix (Fin 2))
              (xSeq 0))
            (scaledWorkloadConst (uniformScalingMatrix (Fin 2)) (uniformScalingMatrix (Fin 2))
              (1 / 2)) ξ := by
      intro ξ j j'
      have hle := le_maxAffineLoss
        (scaledWorkloadVec (uniformScalingMatrix (Fin 2)) (uniformScalingMatrix (Fin 2)) (xSeq 0))
        (scaledWorkloadConst (uniformScalingMatrix (Fin 2)) (uniformScalingMatrix (Fin 2))
          (1 / 2))
        ξ (Sum.inl (j, j'))
      have hdot :
          scaledWorkloadVec (uniformScalingMatrix (Fin 2)) (uniformScalingMatrix (Fin 2))
              (xSeq 0) (Sum.inl (j, j')) ⬝ᵥ ξ +
            scaledWorkloadConst (uniformScalingMatrix (Fin 2)) (uniformScalingMatrix (Fin 2))
              (1 / 2) (Sum.inl (j, j')) =
          (1 / 4 : ℝ) * ((∑ i : Fin 2, ξ i * (xSeq 0 i j - xSeq 0 i j')) - 1 / 2) := by
        simp only [scaledWorkloadVec_inl_apply, scaledWorkloadConst_inl, dotProduct,
          Fin.sum_univ_two, hunif_val]
        ring
      linarith
    rcases h00_bin with h00 | h00 <;> rcases h10_bin with h10 | h10
    · -- Both tasks assigned to worker 1: Dirac at μ gives 7/8 ≥ 3/8.
      have hdirac := dirac_mem_meanSupportAmbiguitySet hμ
      refine le_trans ?_ (cvar_le_worstCaseLinearCVaR hΞ hdirac hε _ _)
      refine cvar_ge_const_of_dirac μ hε ?_
      have h10_br := hbranch μ 1 0
      have hsum : (∑ i : Fin 2, μ i * (xSeq 0 i 1 - xSeq 0 i 0)) = 4 := by
        simp only [Fin.sum_univ_two, μ, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
      linarith
    · -- Task 0 to worker 1, task 1 to worker 0: 2-point measure on {(1,3), (3,1)} gives 3/8.
      let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
      let ξk : Fin 2 → Fin 2 → ℝ := ![![1, 3], ![3, 1]]
      have hp0 : ∀ k, 0 ≤ p k := by intro k; fin_cases k <;> (change (0 : ℝ) ≤ 1 / 2; norm_num)
      have hp1 : ∑ k : Fin 2, p k = 1 := by
        simp [p, Fin.sum_univ_two]; norm_num
      have hξk : ∀ k, ξk k ∈ Convex.piBox l u := by
        intro k
        rw [Convex.mem_piBox_iff]
        intro i
        fin_cases k <;> fin_cases i <;> simp [ξk, l, u]
      have hmean : ∑ k : Fin 2, p k • ξk k = μ := by
        ext i
        fin_cases i <;> (simp [p, ξk, μ, Fin.sum_univ_two]; norm_num)
      have hQ := discreteAmbiguityMeasure_mem_meanSupportAmbiguitySet hp0 hp1 hξk hmean
      refine le_trans ?_ (cvar_le_worstCaseLinearCVaR hΞ hQ hε _ _)
      refine cvar_ge_const_of_discreteAmbiguityMeasure hp0 hp1 ξk hε fun k ↦ ?_
      fin_cases k
      · refine le_trans ?_ (hbranch (ξk 0) 0 1)
        have hsum : (∑ i : Fin 2, ξk 0 i * (xSeq 0 i 0 - xSeq 0 i 1)) = 2 := by
          simp only [Fin.sum_univ_two, ξk, Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith
        linarith
      · refine le_trans ?_ (hbranch (ξk 1) 1 0)
        have hsum : (∑ i : Fin 2, ξk 1 i * (xSeq 0 i 1 - xSeq 0 i 0)) = 2 := by
          simp only [Fin.sum_univ_two, ξk, Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith
        linarith
    · -- Task 0 to worker 0, task 1 to worker 1: 2-point measure on {(1,3), (3,1)} gives 3/8.
      let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
      let ξk : Fin 2 → Fin 2 → ℝ := ![![1, 3], ![3, 1]]
      have hp0 : ∀ k, 0 ≤ p k := by intro k; fin_cases k <;> (change (0 : ℝ) ≤ 1 / 2; norm_num)
      have hp1 : ∑ k : Fin 2, p k = 1 := by
        simp [p, Fin.sum_univ_two]; norm_num
      have hξk : ∀ k, ξk k ∈ Convex.piBox l u := by
        intro k
        rw [Convex.mem_piBox_iff]
        intro i
        fin_cases k <;> fin_cases i <;> simp [ξk, l, u]
      have hmean : ∑ k : Fin 2, p k • ξk k = μ := by
        ext i
        fin_cases i <;> (simp [p, ξk, μ, Fin.sum_univ_two]; norm_num)
      have hQ := discreteAmbiguityMeasure_mem_meanSupportAmbiguitySet hp0 hp1 hξk hmean
      refine le_trans ?_ (cvar_le_worstCaseLinearCVaR hΞ hQ hε _ _)
      refine cvar_ge_const_of_discreteAmbiguityMeasure hp0 hp1 ξk hε fun k ↦ ?_
      fin_cases k
      · refine le_trans ?_ (hbranch (ξk 0) 1 0)
        have hsum : (∑ i : Fin 2, ξk 0 i * (xSeq 0 i 1 - xSeq 0 i 0)) = 2 := by
          simp only [Fin.sum_univ_two, ξk, Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith
        linarith
      · refine le_trans ?_ (hbranch (ξk 1) 0 1)
        have hsum : (∑ i : Fin 2, ξk 1 i * (xSeq 0 i 0 - xSeq 0 i 1)) = 2 := by
          simp only [Fin.sum_univ_two, ξk, Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith
        linarith
    · -- Both tasks assigned to worker 0: Dirac at μ gives 7/8 ≥ 3/8.
      have hdirac := dirac_mem_meanSupportAmbiguitySet hμ
      refine le_trans ?_ (cvar_le_worstCaseLinearCVaR hΞ hdirac hε _ _)
      refine cvar_ge_const_of_dirac μ hε ?_
      have h01_br := hbranch μ 0 1
      have hsum : (∑ i : Fin 2, μ i * (xSeq 0 i 0 - xSeq 0 i 1)) = 4 := by
        simp only [Fin.sum_univ_two, μ, Matrix.cons_val_zero, Matrix.cons_val_one]
        linarith
      linarith
  have hg0_le : seqObjVal r 100 xSeq vSeq 0 ≤ -79 / 2 := by
    rw [seqObjVal_apply, penalizedAllocationObj_apply, hrew _ hx0_task]
    linarith
  -- Step 1: concentrating weight 97/100 on diagonal entry (0, 0) yields CVaR ≤ 11/200.
  let αDiag : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun j j' ↦ if j = 0 ∧ j' = 0 then (97 / 100 : ℝ) else 1 / 100
  have hαDiag_mem : (αDiag, αDiag) ∈ scalingSimplexSet (Fin 2) (1 / 100) := by
    rw [mem_scalingSimplexSet_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Fin.sum_univ_two, αDiag, Matrix.of_apply]
      norm_num
    · simp only [Fin.sum_univ_two, αDiag, Matrix.of_apply]
      norm_num
    · intro j j'
      fin_cases j <;> fin_cases j' <;> (dsimp [αDiag]; norm_num)
    · intro j j'
      fin_cases j <;> fin_cases j' <;> (dsimp [αDiag]; norm_num)
  have hcvar_diag_le :
      worstCaseWorkloadCVaR (Convex.piBox l u) μ (1 / 2) (1 / 2) αDiag αDiag (xSeq 0) ≤
        11 / 200 := by
    refine worstCaseWorkloadCVaR_le_const_of_forall hΞ hQne hε αDiag αDiag (xSeq 0) fun ξ hξ ↦ ?_
    rw [Convex.mem_piBox_iff] at hξ
    have hξ0_lo : (1 : ℝ) ≤ ξ 0 := (hξ 0).1
    have hξ0_hi : ξ 0 ≤ 3 := (hξ 0).2
    have hξ1_lo : (1 : ℝ) ≤ ξ 1 := (hξ 1).1
    have hξ1_hi : ξ 1 ≤ 3 := (hξ 1).2
    have hx_diff_bound : ∀ (i j j' : Fin 2), -1 ≤ xSeq 0 i j - xSeq 0 i j' ∧
        xSeq 0 i j - xSeq 0 i j' ≤ 1 := by
      intro i j j'
      rcases hx0_task.1 i j with hij | hij <;> rcases hx0_task.1 i j' with hij' | hij' <;>
        constructor <;> linarith
    refine maxAffineLoss_le_iff.mpr fun k ↦ ?_
    rcases k with ⟨j, j'⟩ | ⟨j, j'⟩
    · fin_cases j <;> fin_cases j'
      · simp [scaledWorkloadVec_inl_apply, scaledWorkloadConst_inl, dotProduct, αDiag]
        norm_num
      · have h0 := hx_diff_bound 0 0 1
        have h1 := hx_diff_bound 1 0 1
        simp only [scaledWorkloadVec_inl_apply, scaledWorkloadConst_inl, dotProduct,
          Fin.sum_univ_two, αDiag, Matrix.of_apply]
        norm_num
        nlinarith
      · have h0 := hx_diff_bound 0 1 0
        have h1 := hx_diff_bound 1 1 0
        simp only [scaledWorkloadVec_inl_apply, scaledWorkloadConst_inl, dotProduct,
          Fin.sum_univ_two, αDiag, Matrix.of_apply]
        norm_num
        nlinarith
      · simp [scaledWorkloadVec_inl_apply, scaledWorkloadConst_inl, dotProduct, αDiag]
        norm_num
    · fin_cases j <;> fin_cases j'
      · simp [scaledWorkloadVec_inr_apply, scaledWorkloadConst_inr, dotProduct, αDiag]
        norm_num
      · have h0 := hx_diff_bound 0 1 0
        have h1 := hx_diff_bound 1 1 0
        simp only [scaledWorkloadVec_inr_apply, scaledWorkloadConst_inr, dotProduct,
          Fin.sum_univ_two, αDiag, Matrix.of_apply]
        norm_num
        nlinarith
      · have h0 := hx_diff_bound 0 0 1
        have h1 := hx_diff_bound 1 0 1
        simp only [scaledWorkloadVec_inr_apply, scaledWorkloadConst_inr, dotProduct,
          Fin.sum_univ_two, αDiag, Matrix.of_apply]
        norm_num
        nlinarith
      · simp [scaledWorkloadVec_inr_apply, scaledWorkloadConst_inr, dotProduct, αDiag]
        norm_num
  have hscale0 := (isGenericSeqTrajectory_iff.mp hgen).2.2.2 0
  have hcvar1_le :
      worstCaseWorkloadCVaR (Convex.piBox l u) μ (1 / 2) (1 / 2)
          (αSeq 1) (βSeq 1) (xSeq 0) ≤ 11 / 200 :=
    le_trans ((isScalingSubproblemOptimal_iff.mp hscale0).2 (αDiag, αDiag) hαDiag_mem) hcvar_diag_le
  have hfeas1 : IsRelaxedAllocationFeasible (Convex.piBox l u) μ (1 / 2) (1 / 2)
      (αSeq 1) (βSeq 1) (xSeq 0) (11 / 200) :=
    isRelaxedAllocationFeasible_iff.mpr ⟨hx0_task, by norm_num, hcvar1_le⟩
  have hopt1 := (isGenericSeqTrajectory_iff.mp hgen).2.2.1 1
  have hg1_ge : -15 / 2 ≤ seqObjVal r 100 xSeq vSeq 1 := by
    have hle := (isRelaxedAllocationOptimal_iff.mp hopt1).2 (xSeq 0) (11 / 200) hfeas1
    rw [seqObjVal_apply]
    rw [penalizedAllocationObj_apply, hrew _ hx0_task] at hle
    linarith
  have hg1_le : seqObjVal r 100 xSeq vSeq 1 ≤ -2 := hgn_le 1
  have hdiff_pos : 32 ≤ seqObjVal r 100 xSeq vSeq 1 - seqObjVal r 100 xSeq vSeq 0 := by linarith
  have habs_diff : |seqObjVal r 100 xSeq vSeq 1 - seqObjVal r 100 xSeq vSeq 0| =
      seqObjVal r 100 xSeq vSeq 1 - seqObjVal r 100 xSeq vSeq 0 :=
    abs_of_nonneg (by linarith)
  have habs_g1 : |seqObjVal r 100 xSeq vSeq 1| = -seqObjVal r 100 xSeq vSeq 1 :=
    abs_of_neg (by linarith)
  have hrel_ge : 4 ≤ |seqObjVal r 100 xSeq vSeq 1 - seqObjVal r 100 xSeq vSeq 0| /
      |seqObjVal r 100 xSeq vSeq 1| := by
    rw [habs_diff, habs_g1, le_div_iff₀ (by linarith)]
    linarith
  have hratio_neg : ∀ θ : ℝ, 0 < θ →
      |seqObjVal r 100 xSeq vSeq 1 - seqObjVal r 100 xSeq vSeq 0| /
          seqObjVal r 100 xSeq vSeq 1 < 0 ∧
      |seqObjVal r 100 xSeq vSeq 1 - seqObjVal r 100 xSeq vSeq 0| /
          seqObjVal r 100 xSeq vSeq 1 < θ := by
    intro θ hθ
    have hneg :
        |seqObjVal r 100 xSeq vSeq 1 - seqObjVal r 100 xSeq vSeq 0| /
          seqObjVal r 100 xSeq vSeq 1 < 0 :=
      div_neg_of_pos_of_neg (by rw [habs_diff]; linarith) (by linarith)
    exact ⟨hneg, hneg.trans hθ⟩
  have hstop : ∀ (T : ℕ) (θ : ℝ), 1 ≤ T → 0 < θ →
      genericSeqStopStep T θ (seqObjVal r 100 xSeq vSeq) = T - 1 := by
    intro T θ _ _
    refine genericSeqStopStep_eq_sub_one_of_not ?_
    rintro ⟨n, _, _, hpos, _⟩
    linarith [hgn_le n]
  exact ⟨hμ_int, αSeq, βSeq, xSeq, vSeq, htraj, hmono, hg0_le, hg1_ge, hg1_le,
    hrel_ge, hratio_neg, hstop⟩

end Papers.arxiv_2103_04166
