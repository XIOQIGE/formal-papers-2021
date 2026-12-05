module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Lexing Ying, Yuhua Zhu, "Operator
   Shifting for Model-based Policy Evaluation", arXiv:2110.12658 (v3),
   https://arxiv.org/abs/2110.12658. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12658.ResolventBounds
public import Papers.arxiv_2110_12658.SecondOrder
public import Mathlib.Data.ZMod.Basic
import PaperLib.Probability.Concentration.EmpiricalL1
import TauCeti.Probability.Distributions.Multinomial.Sampling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Algorithm Equivalence, Sample-Complexity Concentration, and Concrete MDPs (`arXiv:2110.12658v3`)

This module formalizes plug-in estimator equivalence and bounds, the high-probability spectral
radius concentration lemma (Appendix A), the concrete MDP benchmark constructions (weighted
directed graphs, 1D circle, and 2D torus), and a joint nontrivial pipeline witness under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Plug-in equivalence and bounds (`algoPlugIn_eq_epsApprox`, `algoPlugIn_pos_of_theorem_upper_bd`,
  `algoPlugIn_bounds_of_theorem_upper_bd`, `algoPlugIn_le_of_theorem_upper_bd_sharp`).
* Spectral radius concentration (`prob_matrixSpectralRadius_Yhat_lt`,
  `prob_matrixSpectralRadius_Yhat_lt_one`).
* Weighted graph random walk (`adjWeightTransition`, `isStochasticMatrix_adjWeightTransition`).
* 1D Circle MDP (`circle1DPolicy`, `circle1DKernel`, `circle1DTransition`, `circle1DReward`,
  `isStochasticMatrix_circle1DKernel`, `isStochasticMatrix_circle1DPolicy`,
  `isStochasticMatrix_circle1DTransition`).
* 2D Torus MDP (`torus2DPolicy`, `torus2DKernel`, `torus2DTransition`, `torus2DReward`,
  `isStochasticMatrix_torus2DKernel`, `isStochasticMatrix_torus2DPolicy`,
  `isStochasticMatrix_torus2DTransition`).
* Joint nontrivial pipeline witness (`exists_nontrivial_theorem_upper_bd_witness`).

## Source correspondence

* `doc_cms.tex` (`arXiv:2110.12658v3`):
  * Section 3.1 (`alg:operator shifting with multinomial estimation MDP`, lines 840–897;
    Theorem 2.2 `thm: upper bd`, lines 727–736, 853–854): `algoPlugIn_eq_epsApprox`,
    `algoPlugIn_pos_of_theorem_upper_bd`, `algoPlugIn_bounds_of_theorem_upper_bd`,
    `algoPlugIn_le_of_theorem_upper_bd_sharp`.
  * Section 3.2 (lines 927–1083): `circle1DPolicy`, `circle1DKernel`, `circle1DTransition`,
    `circle1DReward`, `adjWeightTransition`, `torus2DPolicy`, `torus2DKernel`,
    `torus2DTransition`, `torus2DReward`.
  * Appendix A Lemma A.1 (`lemma: sample number`, lines 2267–2306) and Remark A.1 (`rmk: kappa`,
    lines 2309–2321): `prob_matrixSpectralRadius_Yhat_lt`, `prob_matrixSpectralRadius_Yhat_lt_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_12658

open scoped BigOperators ENNReal NNReal Matrix
open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Algorithm 1 Plug-In Equivalence and Bounds -/

section AlgorithmPlugIn

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The repaired plug-in estimator (`algoPlugIn`) agrees unconditionally with the closed-form
second-order estimator `epsApprox` for any transition estimate `Phat`, reward estimate `bhat`,
discount `γ`, weighting matrix `M`, covariance estimate `covBEst`, and sample count `n`. -/
theorem algoPlugIn_eq_epsApprox (Phat : Matrix S S ℝ) (bhat : S → ℝ) (γ : ℝ)
    (M covBEst : Matrix S S ℝ) (n : ℕ) :
    algoPlugIn Phat bhat γ M covBEst n = epsApprox Phat bhat γ M covBEst n := by
  rw [algoPlugIn_def, epsApprox_def]
  set Ainv := (bellmanOp Phat γ)⁻¹
  set Bhat : S → Matrix S S ℝ := fun i ↦ multinomialRowCov (Phat i) n
  have hG : γ ^ 2 • (Ainvᵀ * (∑ i : S, M i i • Bhat i) * Ainv) = GMat Phat γ M n := by
    rw [GMat_def, GMatOfCov_def]
  have hChat : γ ^ 2 • (Ainvᵀ * ∑ i : S, Bhat i * Ainv * stateDiag i) =
      γ ^ 2 • ∑ i : S, Ainvᵀ * Bhat i * Ainv * stateDiag i := by
    congr 1; rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [Matrix.mul_assoc]
  have hChatT : (γ ^ 2 • (Ainvᵀ * ∑ i : S, Bhat i * Ainv * stateDiag i))ᵀ =
      γ ^ 2 • ∑ i : S, stateDiag i * Ainvᵀ * Bhat i * Ainv := by
    rw [hChat, Matrix.transpose_smul, Matrix.transpose_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsd : (stateDiag i : Matrix S S ℝ)ᵀ = stateDiag i := by
      rw [stateDiag_def, Matrix.diagonal_transpose]
    have hBsym : (Bhat i)ᵀ = Bhat i := (isSymm_multinomialRowCov (Phat i) n).eq
    simp only [Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_transpose, hsd, hBsym]
  have hH : (γ ^ 2 • (Ainvᵀ * ∑ i : S, Bhat i * Ainv * stateDiag i)) * M +
      M * (γ ^ 2 • (Ainvᵀ * ∑ i : S, Bhat i * Ainv * stateDiag i))ᵀ = HMat Phat γ M n := by
    rw [hChatT, hChat, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, HMat_def, HMatOfCov_def]
  dsimp only; rw [hG, hH]

/-- Spread-dependent positivity bound of `v3` Theorem 2.2 (`thm: upper bd`) for `algoPlugIn` in
the residual norm (`M = 1`): when `0 < γ < 1` and
`(p_M / n) * (γ² / (1 - γ)²) * ((1 - γ) / γ + √|S| b_M / ‖b‖₂)² ≤ 1 / 2`, we have
`0 < algoPlugIn Phat bhat γ 1 covBEst n`. -/
theorem algoPlugIn_pos_of_theorem_upper_bd [Nonempty S] {Phat : Matrix S S ℝ}
    (hPhat : IsStochasticMatrix Phat) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {n : ℕ} (hn : 0 < n)
    {bhat : S → ℝ} (hbhat : bhat ≠ 0) {covBEst : Matrix S S ℝ} (hcov : covBEst.PosSemidef)
    (hbound : (maxTransEntry Phat / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
      ((1 - γ) / γ + Real.sqrt (Fintype.card S) * maxAbsReward bhat /
        Real.sqrt (∑ s : S, bhat s ^ 2)) ^ 2 ≤ 1 / 2) :
    0 < algoPlugIn Phat bhat γ 1 covBEst n := by
  rw [algoPlugIn_eq_epsApprox]
  exact epsApprox_pos_of_theorem_upper_bd hPhat hγ₀ hγ₁ hn hbhat hcov hbound

/-- Combined spread-dependent lower and upper bounds of `v3` Theorem 2.2 (`thm: upper bd`) for
`algoPlugIn` in the residual norm (`M = 1`): when `0 < γ < 1` and
`(p_M / n) * (γ² / (1 - γ)²) * ((1 - γ) / γ + √|S| b_M / ‖b‖₂)² ≤ 1 / 2`, we have
`0 < algoPlugIn ≤ 1 + (p_M / n) * (γ² / (1 - γ)²) * ((1 - γ) + γ √|S| b_M / ‖b‖₂)²`. -/
theorem algoPlugIn_bounds_of_theorem_upper_bd [Nonempty S] {Phat : Matrix S S ℝ}
    (hPhat : IsStochasticMatrix Phat) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {n : ℕ} (hn : 0 < n)
    {bhat : S → ℝ} (hbhat : bhat ≠ 0) {covBEst : Matrix S S ℝ} (hcov : covBEst.PosSemidef)
    (hbound : (maxTransEntry Phat / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
      ((1 - γ) / γ + Real.sqrt (Fintype.card S) * maxAbsReward bhat /
        Real.sqrt (∑ s : S, bhat s ^ 2)) ^ 2 ≤ 1 / 2) :
    0 < algoPlugIn Phat bhat γ 1 covBEst n ∧
      algoPlugIn Phat bhat γ 1 covBEst n ≤
        1 + (maxTransEntry Phat / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
          ((1 - γ) + γ * (Real.sqrt (Fintype.card S) * maxAbsReward bhat /
            Real.sqrt (∑ s : S, bhat s ^ 2))) ^ 2 := by
  rw [algoPlugIn_eq_epsApprox]
  exact epsApprox_bounds_of_theorem_upper_bd hPhat hγ₀ hγ₁ hn hbhat hcov hbound

/-- Spread-dependent upper bound of `v3` Theorem 2.2 (`thm: upper bd`) for `algoPlugIn` in the
residual norm (`M = 1`) under the sharper unscaled `((1 - γ) + γ √|S| b_M / ‖b‖₂)²` condition. -/
theorem algoPlugIn_le_of_theorem_upper_bd_sharp [Nonempty S] {Phat : Matrix S S ℝ}
    (hPhat : IsStochasticMatrix Phat) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {n : ℕ} (hn : 0 < n)
    {bhat : S → ℝ} (hbhat : bhat ≠ 0) {covBEst : Matrix S S ℝ} (hcov : covBEst.PosSemidef)
    (hbound : (maxTransEntry Phat / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
      ((1 - γ) + γ * (Real.sqrt (Fintype.card S) * maxAbsReward bhat /
        Real.sqrt (∑ s : S, bhat s ^ 2))) ^ 2 ≤ 1 / 2) :
    algoPlugIn Phat bhat γ 1 covBEst n ≤
      1 + (maxTransEntry Phat / (n : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
        ((1 - γ) + γ * (Real.sqrt (Fintype.card S) * maxAbsReward bhat /
          Real.sqrt (∑ s : S, bhat s ^ 2))) ^ 2 := by
  rw [algoPlugIn_eq_epsApprox]
  exact epsApprox_le_of_theorem_upper_bd_sharp hPhat hγ₀ hγ₁ hn hbhat hcov hbound

end AlgorithmPlugIn

/-! ### 2. High-Probability Spectral Radius Concentration -/

section SpectralRadiusConcentration

private lemma measurable_of_finite_ms {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (g : α → β) : Measurable g :=
  fun t _ ↦ (Set.toFinite (g ⁻¹' t)).measurableSet

private lemma row_l1_tail_le_of_multinomial {S Ω : Type*} [Fintype S]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {n₀ : ℕ} (hn₀ : 0 < n₀)
    {Phat : Ω → Matrix S S ℝ} (i : S)
    (hrow : ∃ X : Ω → S → ℕ, HasLaw X (multinomialMeasure n₀ (rowSimplex P hP i)) μ ∧
      ∀ ω j, Phat ω i j = (X ω j : ℝ) / (n₀ : ℝ))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ j : S, |Phat ω i j - P i j|} ≤
      Real.exp (-(n₀ : ℝ) * ε ^ 2 / 2 + ((rowSupport P i).card : ℝ) * Real.log 2) := by
  classical
  obtain ⟨X, hX_law, hX_eq⟩ := hrow
  let S_i := {j : S // j ∈ rowSupport P i}
  have hS_i_ne : Nonempty S_i := by
    by_contra hemp
    have hzero : ∀ j : S, P i j = 0 := fun j ↦ by_contradiction fun hj ↦
      hemp ⟨⟨j, (mem_rowSupport P i j).mpr hj⟩⟩
    simpa [hzero] using hP.row_sum i
  let _ : MeasurableSpace S_i := ⊤
  have _ : MeasurableSingletonClass S_i := ⟨fun _ ↦ trivial⟩
  let p_i : StdSimplex NNReal S_i :=
    { weights := Finsupp.equivFunOnFinite.symm fun j ↦ ⟨P i j.1, hP.nonneg i j.1⟩
      nonneg := fun _ ↦ by simp
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        apply NNReal.coe_injective
        rw [NNReal.coe_sum, NNReal.coe_one]
        change ∑ j : S_i, P i j.1 = 1
        rw [← Finset.sum_subtype (rowSupport P i) (fun _ ↦ Iff.rfl) (fun j ↦ P i j)]
        have hsub : ∑ j ∈ rowSupport P i, P i j = ∑ j : S, P i j :=
          Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
            by_contradiction fun hnz ↦ hj ((mem_rowSupport P i j).mpr hnz)
        exact hsub.trans (hP.row_sum i) }
  have hp_val : ∀ s' : S_i, (p_i.weights s' : ℝ) = P i s'.1 := fun _ ↦ rfl
  let ν_i : Measure (Fin n₀ → S_i) := Measure.pi fun _ : Fin n₀ ↦ categoricalMeasure p_i
  let count : (Fin n₀ → S_i) → S_i → ℕ :=
    fun y s' ↦ (Finset.univ.filter fun m : Fin n₀ ↦ y m = s').card
  let liftCount : (Fin n₀ → S_i) → S → ℕ :=
    fun y j ↦ if hj : j ∈ rowSupport P i then count y ⟨j, hj⟩ else 0
  have h_lift_mem : ∀ y (s' : S_i), liftCount y s'.1 = count y s' := fun y s' ↦ by
    have hs := s'.2; simp only [liftCount]; split_ifs; rfl
  have h_lift_not : ∀ y {j : S}, j ∉ rowSupport P i → liftCount y j = 0 := fun y j hj ↦ by
    simp only [liftCount]; split_ifs; rfl
  have hcount_law : ν_i.map count = multinomialMeasure n₀ p_i := by
    simp [ν_i, count, map_card_filter_pi_categoricalMeasure]
  have h_lift_meas : Measurable liftCount := measurable_of_finite_ms liftCount
  have h_lift_law : ν_i.map liftCount = multinomialMeasure n₀ (rowSimplex P hP i) := by
    rw [Measure.ext_iff_singleton]
    intro k
    by_cases hsupp : ∀ j : S, j ∉ rowSupport P i → k j = 0
    · let k' : S_i → ℕ := fun s' ↦ k s'.1
      have hpre : liftCount ⁻¹' {k} = count ⁻¹' {k'} := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
        refine ⟨fun hy s' ↦ (h_lift_mem y s').symm.trans (hy s'.1), fun hy j ↦ ?_⟩
        by_cases hj : j ∈ rowSupport P i
        · exact (h_lift_mem y ⟨j, hj⟩).trans (hy ⟨j, hj⟩)
        · exact (h_lift_not y hj).trans (hsupp j hj).symm
      rw [Measure.map_apply h_lift_meas (measurableSet_singleton k), hpre,
        ← Measure.map_apply (measurable_of_finite_ms count) (measurableSet_singleton k'),
        hcount_law, multinomialMeasure_singleton, multinomialMeasure_singleton]
      have hsum_k : ∑ j : S, k j = ∑ s' : S_i, k' s' := by
        have hsub : ∑ j ∈ rowSupport P i, k j = ∑ j : S, k j :=
          Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hsupp j hj
        rw [← hsub, Finset.sum_subtype (rowSupport P i) (fun _ ↦ Iff.rfl) k]
      rw [hsum_k]
      split_ifs with hk
      · simp only [multinomialWeight_def]
        have hfac : ∏ j : S, (k j).factorial = ∏ s' : S_i, (k' s').factorial := by
          have hsub : ∏ j ∈ rowSupport P i, (k j).factorial = ∏ j : S, (k j).factorial :=
            Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ by simp [hsupp j hj]
          rw [← hsub, Finset.prod_subtype (rowSupport P i) (fun _ ↦ Iff.rfl)
            (fun j ↦ (k j).factorial)]
        have hfac_ne : ∏ s' : S_i, (k' s').factorial ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.factorial_ne_zero _
        have hspec1 := Nat.multinomial_spec (Finset.univ : Finset S_i) k'
        have hspec2 := Nat.multinomial_spec (Finset.univ : Finset S) k
        rw [← hfac, ← hsum_k] at hspec1
        have hmult_eq : Nat.multinomial Finset.univ k' = Nat.multinomial Finset.univ k :=
          Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (hfac ▸ hfac_ne))
            (hspec1.trans hspec2.symm)
        have hprod_w :
            ∏ s' : S_i, (p_i.weights s' : ℝ≥0∞) ^ k' s' =
              ∏ j : S, ((rowSimplex P hP i).weights j : ℝ≥0∞) ^ k j := by
          have hsub :
              ∏ j ∈ rowSupport P i, ((rowSimplex P hP i).weights j : ℝ≥0∞) ^ k j =
                ∏ j : S, ((rowSimplex P hP i).weights j : ℝ≥0∞) ^ k j :=
            Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ by simp [hsupp j hj]
          rw [← hsub, Finset.prod_subtype (rowSupport P i) (fun _ ↦ Iff.rfl)
            (fun j ↦ ((rowSimplex P hP i).weights j : ℝ≥0∞) ^ k j)]
          refine Finset.prod_congr rfl fun s' _ ↦ ?_
          rw [NNReal.coe_injective ((hp_val s').trans (coe_rowSimplex_weights P hP i s'.1).symm)]
        rw [hmult_eq, hprod_w]
      · rfl
    · push Not at hsupp
      obtain ⟨j₀, hj₀_not, hj₀_ne⟩ := hsupp
      have hpre_empty : liftCount ⁻¹' {k} = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro hy; have hyj := congr_fun hy j₀; rw [h_lift_not y hj₀_not] at hyj
        exact hj₀_ne hyj.symm
      rw [Measure.map_apply h_lift_meas (measurableSet_singleton k), hpre_empty, measure_empty]
      symm; by_contra hne
      have hcond := (multinomialMeasure_singleton_ne_zero_iff n₀ (rowSimplex P hP i) k).mp hne
      refine hcond.2 j₀ hj₀_ne (NNReal.coe_injective ?_)
      rw [coe_rowSimplex_weights]
      exact by_contradiction fun hp0 ↦ hj₀_not ((mem_rowSupport P i j₀).mpr hp0)
  let A_S : Set (S → ℕ) := {k : S → ℕ | ε ≤ ∑ j : S, |(k j : ℝ) / (n₀ : ℝ) - P i j|}
  have hA_meas : MeasurableSet A_S := (Set.to_countable A_S).measurableSet
  have hpre_eq : {ω | ε ≤ ∑ j : S, |Phat ω i j - P i j|} = X ⁻¹' A_S := by
    ext ω; simp [A_S, hX_eq ω]
  have hpre_lift : liftCount ⁻¹' A_S =
      {y | ε ≤ empiricalL1Dist (fun m y ↦ y m) (fun s' : S_i ↦ (p_i.weights s' : ℝ)) y} := by
    ext y
    simp only [Set.mem_preimage, A_S, Set.mem_ofPred_eq, empiricalL1Dist_def]
    have hsub : ∑ j ∈ rowSupport P i, |(liftCount y j : ℝ) / (n₀ : ℝ) - P i j| =
        ∑ j : S, |(liftCount y j : ℝ) / (n₀ : ℝ) - P i j| := by
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have hp0 : P i j = 0 := by_contradiction fun hnz ↦ hj ((mem_rowSupport P i j).mpr hnz)
      rw [h_lift_not y hj, hp0]; simp
    have hst : ∑ j ∈ rowSupport P i, |(liftCount y j : ℝ) / (n₀ : ℝ) - P i j| =
        ∑ s' : S_i, |(liftCount y s'.1 : ℝ) / (n₀ : ℝ) - P i s'.1| :=
      Finset.sum_subtype (rowSupport P i) (fun _ ↦ Iff.rfl)
        (fun j ↦ |(liftCount y j : ℝ) / (n₀ : ℝ) - P i j|)
    have hsum_eq : ∑ s' : S_i, |(liftCount y s'.1 : ℝ) / (n₀ : ℝ) - P i s'.1| =
        ∑ s' : S_i, |empiricalFreq (fun m y ↦ y m) y s' - (p_i.weights s' : ℝ)| := by
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      have hfreq : empiricalFreq (fun m y ↦ y m) y s' = (count y s' : ℝ) / (n₀ : ℝ) := by
        rw [empiricalFreq_def, div_eq_inv_mul]; congr 1; simp only [count, Finset.sum_boole]
      rw [h_lift_mem y s', hfreq, hp_val s']
    rw [← hsub, hst, hsum_eq]
  have hmeas_eq : μ.real {ω | ε ≤ ∑ j : S, |Phat ω i j - P i j|} =
      ν_i.real {y | ε ≤ empiricalL1Dist (fun m y ↦ y m)
        (fun s' : S_i ↦ (p_i.weights s' : ℝ)) y} := by
    rw [measureReal_def, measureReal_def, hpre_eq,
      ← Measure.map_apply_of_aemeasurable hX_law.aemeasurable hA_meas, hX_law.map_eq,
      ← h_lift_law, Measure.map_apply h_lift_meas hA_meas, hpre_lift]
  rw [hmeas_eq]
  have hZ_indep : iIndepFun (fun m (y : Fin n₀ → S_i) ↦ y m) ν_i :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hZ_law : ∀ (k : Fin n₀) (s' : S_i),
      ν_i.real {y | y k = s'} = (p_i.weights s' : ℝ) := fun k s' ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n₀ ↦ categoricalMeasure p_i) k
    have hpre : {y : Fin n₀ → S_i | y k = s'} = (fun y : Fin n₀ → S_i ↦ y k) ⁻¹' {s'} := rfl
    rw [measureReal_def, hpre,
      hmp.measure_preimage (measurableSet_singleton s').nullMeasurableSet,
      ← measureReal_def, categoricalMeasure_real_singleton]
  have htail := weissman_l1_tail_le hn₀ (fun k ↦ (measurable_pi_apply k).aemeasurable)
    hZ_indep hZ_law hε
  rw [← Fintype.card_coe (rowSupport P i)]
  exact htail

/-- High-probability spectral radius concentration bound for `Yhat P (Phat ω) γ` under
`IsMultinomialModel`: when `n₀ ≥ 2 C² γ² κ / (1 - γ)² * log(2 |S|^q)` with `C > 0` and `q > 1`,
`ρ(Yhat) < 1 / C` holds with probability at least `1 - |S|^{-(q - 1)}`. -/
theorem prob_matrixSpectralRadius_Yhat_lt {S Ω : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace Ω] {μ : Measure Ω} {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {b : S → ℝ} {n₀ : ℕ} {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsMultinomialModel hP b (fun _ ↦ n₀) Phat bhat μ)
    {γ C : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hC : 0 < C) {q : ℕ} (hq : 1 < q)
    (hn : 2 * C ^ 2 * γ ^ 2 * (maxRowSupportSize P : ℝ) / (1 - γ) ^ 2 *
      Real.log (2 * (Fintype.card S : ℝ) ^ q) ≤ (n₀ : ℝ)) :
    1 - ((Fintype.card S : ℝ) ^ (q - 1))⁻¹ ≤
      μ.real {ω | matrixSpectralRadius (Yhat P (Phat ω) γ) < 1 / C} := by
  obtain ⟨hprob, hn_pos, _, _, _, _, _, _, hmult⟩ :=
    (isMultinomialModel_iff hP b (fun _ ↦ n₀) Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  have hn₀_pos : 0 < n₀ := hn_pos (Classical.arbitrary S)
  rcases hγ₀.eq_or_lt with rfl | hγ_pos
  · have huniv : {ω : Ω | matrixSpectralRadius (Yhat P (Phat ω) 0) < 1 / C} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hY0 : Yhat P (Phat ω) 0 = 0 := by ext i j; simp [Yhat_apply, Zhat_apply]
      have hspec0 : matrixSpectralRadius (Yhat P (Phat ω) 0) ≤ 0 := by
        rw [hY0]
        exact (matrixSpectralRadius_le_matrixLinftyNorm 0).trans_eq
          (by simp [matrixLinftyNorm_def])
      exact lt_of_le_of_lt hspec0 (one_div_pos.mpr hC)
    rw [huniv, probReal_univ]
    have hnn : 0 ≤ ((Fintype.card S : ℝ) ^ (q - 1))⁻¹ := by positivity
    linarith
  · have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
    let ε : ℝ := (1 - γ) / (C * γ)
    have hε_pos : 0 < ε := div_pos h1γ (mul_pos hC hγ_pos)
    have hκ_ge : (1 : ℝ) ≤ (maxRowSupportSize P : ℝ) := by
      exact_mod_cast one_le_maxRowSupportSize hP
    have hS_ge : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
    have hS_ne : (Fintype.card S : ℝ) ≠ 0 := by linarith
    have hlogSq_nn : 0 ≤ Real.log ((Fintype.card S : ℝ) ^ q) :=
      Real.log_nonneg (one_le_pow₀ hS_ge)
    have hlog_split : Real.log (2 * (Fintype.card S : ℝ) ^ q) =
        Real.log 2 + Real.log ((Fintype.card S : ℝ) ^ q) :=
      Real.log_mul (by norm_num) (by positivity)
    have hrow_tail : ∀ i : S,
        μ.real {ω | ε ≤ ∑ j : S, |Phat ω i j - P i j|} ≤
          ((Fintype.card S : ℝ) ^ q)⁻¹ := fun i ↦ by
      have h1 := row_l1_tail_le_of_multinomial hP hn₀_pos i (hmult i) hε_pos.le
      have hcard_le : ((rowSupport P i).card : ℝ) ≤ (maxRowSupportSize P : ℝ) := by
        exact_mod_cast card_rowSupport_le_maxRowSupportSize P i
      have hmul_n : (maxRowSupportSize P : ℝ) * Real.log (2 * (Fintype.card S : ℝ) ^ q) ≤
          (n₀ : ℝ) * ε ^ 2 / 2 := by
        have hscaled := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ ε ^ 2 / 2)
        have heq : (2 * C ^ 2 * γ ^ 2 * (maxRowSupportSize P : ℝ) / (1 - γ) ^ 2 *
            Real.log (2 * (Fintype.card S : ℝ) ^ q)) * (ε ^ 2 / 2) =
            (maxRowSupportSize P : ℝ) * Real.log (2 * (Fintype.card S : ℝ) ^ q) := by
          simp only [ε]; field_simp [hC.ne', hγ_pos.ne', h1γ.ne']
        linarith
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hexp_le : -(n₀ : ℝ) * ε ^ 2 / 2 + ((rowSupport P i).card : ℝ) * Real.log 2 ≤
          Real.log (((Fintype.card S : ℝ) ^ q)⁻¹) := by
        rw [Real.log_inv]
        have hle1 := mul_le_mul_of_nonneg_right hcard_le hlog2_nn
        have hle2 := mul_le_mul_of_nonneg_right hκ_ge hlogSq_nn
        rw [hlog_split, mul_add] at hmul_n
        linarith
      exact h1.trans ((Real.exp_le_exp.mpr hexp_le).trans_eq (Real.exp_log (by positivity)))
    let B : Set Ω := ⋃ i : S, {ω | ε ≤ ∑ j : S, |Phat ω i j - P i j|}
    let G : Set Ω := ⋂ i : S, {ω | ∑ j : S, |Phat ω i j - P i j| < ε}
    have hB_le : μ.real B ≤ ((Fintype.card S : ℝ) ^ (q - 1))⁻¹ := by
      have hsum_le : μ.real B ≤ ∑ _i : S, ((Fintype.card S : ℝ) ^ q)⁻¹ :=
        (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ ↦ hrow_tail i)
      have hcard_eq :
          ∑ _i : S, ((Fintype.card S : ℝ) ^ q)⁻¹ = ((Fintype.card S : ℝ) ^ (q - 1))⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hq_eq : q = (q - 1) + 1 := (Nat.sub_add_cancel (Nat.le_of_lt hq)).symm
        conv_lhs => rhs; rw [hq_eq, pow_succ]
        field_simp [hS_ne]
      exact hsum_le.trans_eq hcard_eq
    have hG_ge : 1 - ((Fintype.card S : ℝ) ^ (q - 1))⁻¹ ≤ μ.real G := by
      have huniv : (1 : ℝ) ≤ μ.real G + μ.real Gᶜ := by
        rw [← probReal_univ (μ := μ), ← Set.union_compl_self G]
        exact measureReal_union_le G Gᶜ
      have hGc : Gᶜ = B := by ext ω; simp [G, B]
      rw [hGc] at huniv
      linarith
    have hG_sub : G ⊆ {ω | matrixSpectralRadius (Yhat P (Phat ω) γ) < 1 / C} := fun ω hω ↦ by
      simp only [G, Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
      have hlinf : matrixLinftyNorm (P - Phat ω) < ε := by
        rw [matrixLinftyNorm_def, Finset.sup'_lt_iff]
        intro i _
        have heq : ∑ j : S, |(P - Phat ω) i j| = ∑ j : S, |Phat ω i j - P i j| :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.sub_apply, abs_sub_comm]
        rw [heq]; exact hω i
      have hprod_eq : (γ / (1 - γ)) * ε = 1 / C := by
        simp only [ε]; field_simp [h1γ.ne', hC.ne', hγ_pos.ne']
      calc
        matrixSpectralRadius (Yhat P (Phat ω) γ)
            ≤ matrixLinftyNorm (Yhat P (Phat ω) γ) := matrixSpectralRadius_le_matrixLinftyNorm _
        _ ≤ (γ / (1 - γ)) * matrixLinftyNorm (P - Phat ω) :=
              matrixLinftyNorm_Yhat_le hP (Phat ω) hγ₀ hγ₁
        _ < (γ / (1 - γ)) * ε := mul_lt_mul_of_pos_left hlinf (div_pos hγ_pos h1γ)
        _ = 1 / C := hprod_eq
    exact hG_ge.trans (measureReal_mono hG_sub)

/-- Specialization of `prob_matrixSpectralRadius_Yhat_lt` at `C = 1`, ensuring `ρ(Yhat) < 1`
with probability at least `1 - |S|^{-(q - 1)}`. -/
theorem prob_matrixSpectralRadius_Yhat_lt_one {S Ω : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace Ω] {μ : Measure Ω} {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {b : S → ℝ} {n₀ : ℕ} {Phat : Ω → Matrix S S ℝ}
    {bhat : Ω → S → ℝ} (hmodel : IsMultinomialModel hP b (fun _ ↦ n₀) Phat bhat μ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {q : ℕ} (hq : 1 < q)
    (hn : 2 * γ ^ 2 * (maxRowSupportSize P : ℝ) / (1 - γ) ^ 2 *
      Real.log (2 * (Fintype.card S : ℝ) ^ q) ≤ (n₀ : ℝ)) :
    1 - ((Fintype.card S : ℝ) ^ (q - 1))⁻¹ ≤
      μ.real {ω | matrixSpectralRadius (Yhat P (Phat ω) γ) < 1} := by
  have h1 := prob_matrixSpectralRadius_Yhat_lt hP hmodel hγ₀ hγ₁ one_pos hq (by simpa using hn)
  simpa using h1

end SpectralRadiusConcentration

/-! ### 3. Concrete MDP Benchmarks and Joint Nontrivial Pipeline Witness -/

section ConcreteMDPs

/-- Row-normalized adjacency transition matrix `P(i, j) = w(i, j) / ∑_k w(i, k)` for a weighted
directed graph. -/
def adjWeightTransition {S : Type*} [Fintype S] (w : S → S → ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j ↦ w i j / ∑ k : S, w i k

/-- Definitional formula for `adjWeightTransition`. -/
lemma adjWeightTransition_def {S : Type*} [Fintype S] (w : S → S → ℝ) :
    adjWeightTransition w = Matrix.of fun i j ↦ w i j / ∑ k : S, w i k := (rfl)

/-- Entrywise evaluation of `adjWeightTransition`. -/
@[simp, grind =]
lemma adjWeightTransition_apply {S : Type*} [Fintype S] (w : S → S → ℝ) (i j : S) :
    adjWeightTransition w i j = w i j / ∑ k : S, w i k := (rfl)

/-- Any nonnegative edge-weight function with strictly positive out-weight at every vertex defines
a row-stochastic transition matrix `adjWeightTransition w`. -/
theorem isStochasticMatrix_adjWeightTransition {S : Type*} [Fintype S] {w : S → S → ℝ}
    (hw_nn : ∀ i j, 0 ≤ w i j) (hw_pos : ∀ i, 0 < ∑ k : S, w i k) :
    IsStochasticMatrix (adjWeightTransition w) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun i j ↦ div_nonneg (hw_nn i j) (hw_pos i).le, fun i ↦ ?_⟩
  simp only [adjWeightTransition_apply, ← Finset.sum_div]
  exact div_self (hw_pos i).ne'

/-- Randomized stationary policy `π(a | s) = 1/2 + (±1)/5 * sin(2π s / N)` on the 1D circle
`ZMod N` with actions `true ↦ +1`, `false ↦ -1`. -/
def circle1DPolicy (N : ℕ) : Matrix (ZMod N) Bool ℝ :=
  Matrix.of fun s a ↦
    1 / 2 + (if a then (1 : ℝ) else -1) * (1 / 5) *
      Real.sin (2 * Real.pi * (s.val : ℝ) / (N : ℝ))

/-- Definitional formula for `circle1DPolicy`. -/
lemma circle1DPolicy_def (N : ℕ) :
    circle1DPolicy N = Matrix.of fun s a ↦
      1 / 2 + (if a then (1 : ℝ) else -1) * (1 / 5) *
        Real.sin (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) := (rfl)

/-- Entrywise evaluation of `circle1DPolicy`. -/
@[simp, grind =]
lemma circle1DPolicy_apply (N : ℕ) (s : ZMod N) (a : Bool) :
    circle1DPolicy N s a =
      1 / 2 + (if a then (1 : ℝ) else -1) * (1 / 5) *
        Real.sin (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) := (rfl)

/-- 1D Circle MDP transition kernel `s' = s + (1 + Z) * a` with `Z` uniform on `{-σ, ..., σ}`. -/
def circle1DKernel (N σ : ℕ) (s : ZMod N) (a : Bool) (s' : ZMod N) : ℝ :=
  ((Finset.Icc (-(σ : ℤ)) (σ : ℤ)).card : ℝ)⁻¹ *
    ∑ z ∈ Finset.Icc (-(σ : ℤ)) (σ : ℤ),
      if s' = s + (((1 + z) * (if a then (1 : ℤ) else -1) : ℤ) : ZMod N) then (1 : ℝ) else 0

/-- Definitional formula for `circle1DKernel`. -/
lemma circle1DKernel_def (N σ : ℕ) :
    circle1DKernel N σ = fun s a s' ↦
      ((Finset.Icc (-(σ : ℤ)) (σ : ℤ)).card : ℝ)⁻¹ *
        ∑ z ∈ Finset.Icc (-(σ : ℤ)) (σ : ℤ),
          if s' = s + (((1 + z) * (if a then (1 : ℤ) else -1) : ℤ) : ZMod N) then
            (1 : ℝ)
          else 0 :=
  (rfl)

/-- Entrywise evaluation of `circle1DKernel`. -/
@[simp, grind =]
lemma circle1DKernel_apply (N σ : ℕ) (s : ZMod N) (a : Bool) (s' : ZMod N) :
    circle1DKernel N σ s a s' =
      ((Finset.Icc (-(σ : ℤ)) (σ : ℤ)).card : ℝ)⁻¹ *
        ∑ z ∈ Finset.Icc (-(σ : ℤ)) (σ : ℤ),
          if s' = s + (((1 + z) * (if a then (1 : ℤ) else -1) : ℤ) : ZMod N) then
            (1 : ℝ)
          else 0 :=
  (rfl)

/-- Induced transition matrix of the 1D Circle MDP under `circle1DPolicy`. -/
def circle1DTransition (N σ : ℕ) : Matrix (ZMod N) (ZMod N) ℝ :=
  mdpPolicyTransitionMatrix (circle1DKernel N σ) (circle1DPolicy N)

/-- Definitional formula for `circle1DTransition`. -/
lemma circle1DTransition_def (N σ : ℕ) :
    circle1DTransition N σ =
      mdpPolicyTransitionMatrix (circle1DKernel N σ) (circle1DPolicy N) := (rfl)

/-- Entrywise evaluation of `circle1DTransition`. -/
@[simp, grind =]
lemma circle1DTransition_apply (N σ : ℕ) (s s' : ZMod N) :
    circle1DTransition N σ s s' =
      ∑ a : Bool, circle1DKernel N σ s a s' * circle1DPolicy N s a := (rfl)

/-- Expected policy stage reward vector `b^π` of the 1D Circle MDP. -/
def circle1DReward (N : ℕ) : ZMod N → ℝ :=
  mdpPolicyCost (fun s a ↦
    Real.sin (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) +
      (if a then (1 : ℝ) else -1) * Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) / 10)
    (circle1DPolicy N)

/-- Definitional formula for `circle1DReward`. -/
lemma circle1DReward_def (N : ℕ) :
    circle1DReward N =
      mdpPolicyCost (fun s a ↦
        Real.sin (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) +
          (if a then (1 : ℝ) else -1) * Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) / 10)
        (circle1DPolicy N) := (rfl)

/-- Pointwise evaluation of `circle1DReward`. -/
@[simp, grind =]
lemma circle1DReward_apply (N : ℕ) (s : ZMod N) :
    circle1DReward N s =
      ∑ a : Bool,
        (Real.sin (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) +
          (if a then (1 : ℝ) else -1) * Real.cos (2 * Real.pi * (s.val : ℝ) / (N : ℝ)) / 10) *
          circle1DPolicy N s a := (rfl)

/-- For any positive modulus `[NeZero N]`, `circle1DKernel N σ` is a valid MDP transition
kernel. -/
theorem isStochasticMatrix_circle1DKernel (N σ : ℕ) [NeZero N] :
    IsMDPTransitionKernel (circle1DKernel N σ) := by
  rw [isMDPTransitionKernel_iff]
  intro a
  refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · rw [circle1DKernel_apply]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ ↦ by split_ifs <;> norm_num)
  · simp only [circle1DKernel_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcard_pos : (0 : ℝ) < (Finset.Icc (-(σ : ℤ)) (σ : ℤ)).card := by
      have hne : (Finset.Icc (-(σ : ℤ)) (σ : ℤ)).Nonempty :=
        ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      exact_mod_cast Finset.card_pos.mpr hne
    have hinner : ∑ z ∈ Finset.Icc (-(σ : ℤ)) (σ : ℤ), ∑ s' : ZMod N,
        (if s' = s + (((1 + z) * (if a then (1 : ℤ) else -1) : ℤ) : ZMod N) then (1 : ℝ) else 0) =
        ((Finset.Icc (-(σ : ℤ)) (σ : ℤ)).card : ℝ) := by
      simp
    rw [hinner, inv_mul_cancel₀ hcard_pos.ne']

/-- For any positive modulus `[NeZero N]`, `circle1DPolicy N` is a row-stochastic policy
matrix. -/
theorem isStochasticMatrix_circle1DPolicy (N : ℕ) [NeZero N] :
    IsStochasticMatrix (circle1DPolicy N) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s a ↦ ?_, fun s ↦ ?_⟩
  · rw [circle1DPolicy_apply]
    set x := Real.sin (2 * Real.pi * (s.val : ℝ) / (N : ℝ))
    have hx : -1 ≤ x ∧ x ≤ 1 := ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    cases a <;> norm_num <;> linarith
  · simp [circle1DPolicy_apply]; ring

/-- For any positive modulus `[NeZero N]`, `circle1DTransition N σ` is row-stochastic. -/
theorem isStochasticMatrix_circle1DTransition (N σ : ℕ) [NeZero N] :
    IsStochasticMatrix (circle1DTransition N σ) :=
  isStochasticMatrix_mdpPolicyTransitionMatrix (isStochasticMatrix_circle1DKernel N σ)
    (isStochasticMatrix_circle1DPolicy N)

/-- Randomized stationary policy on the 2D torus `ZMod N × ZMod N` over the four cardinal moves
`0 ↦ (1, 0)`, `1 ↦ (-1, 0)`, `2 ↦ (0, 1)`, `3 ↦ (0, -1)`. -/
def torus2DPolicy (N : ℕ) : Matrix (ZMod N × ZMod N) (Fin 4) ℝ :=
  Matrix.of fun s a ↦
    let a₁ : ℝ := if a = 0 then 1 else if a = 1 then -1 else 0
    let a₂ : ℝ := if a = 2 then 1 else if a = 3 then -1 else 0
    1 / 4 + (1 / 20) * (a₁ * Real.cos (2 * Real.pi * (s.1.val : ℝ) / (N : ℝ)) +
      a₂ * Real.sin (2 * Real.pi * (s.2.val : ℝ) / (N : ℝ)))

/-- Definitional formula for `torus2DPolicy`. -/
lemma torus2DPolicy_def (N : ℕ) :
    torus2DPolicy N = Matrix.of fun s a ↦
      let a₁ : ℝ := if a = 0 then 1 else if a = 1 then -1 else 0
      let a₂ : ℝ := if a = 2 then 1 else if a = 3 then -1 else 0
      1 / 4 + (1 / 20) * (a₁ * Real.cos (2 * Real.pi * (s.1.val : ℝ) / (N : ℝ)) +
        a₂ * Real.sin (2 * Real.pi * (s.2.val : ℝ) / (N : ℝ))) := (rfl)

/-- Entrywise evaluation of `torus2DPolicy`. -/
@[simp, grind =]
lemma torus2DPolicy_apply (N : ℕ) (s : ZMod N × ZMod N) (a : Fin 4) :
    torus2DPolicy N s a =
      let a₁ : ℝ := if a = 0 then 1 else if a = 1 then -1 else 0
      let a₂ : ℝ := if a = 2 then 1 else if a = 3 then -1 else 0
      1 / 4 + (1 / 20) * (a₁ * Real.cos (2 * Real.pi * (s.1.val : ℝ) / (N : ℝ)) +
        a₂ * Real.sin (2 * Real.pi * (s.2.val : ℝ) / (N : ℝ))) := (rfl)

/-- 2D Torus MDP transition kernel `s' = s + (1 + Z) * a` with `Z` uniform on `{-σ, ..., σ}`. -/
def torus2DKernel (N σ : ℕ) (s : ZMod N × ZMod N) (a : Fin 4) (s' : ZMod N × ZMod N) : ℝ :=
  let d₁ : ℤ := if a = 0 then 1 else if a = 1 then -1 else 0
  let d₂ : ℤ := if a = 2 then 1 else if a = 3 then -1 else 0
  ((Finset.Icc (-(σ : ℤ)) (σ : ℤ)).card : ℝ)⁻¹ *
    ∑ z ∈ Finset.Icc (-(σ : ℤ)) (σ : ℤ),
      if s' = (s.1 + (((1 + z) * d₁ : ℤ) : ZMod N), s.2 + (((1 + z) * d₂ : ℤ) : ZMod N)) then
        (1 : ℝ)
      else 0

/-- Definitional formula for `torus2DKernel`. -/
lemma torus2DKernel_def (N σ : ℕ) :
    torus2DKernel N σ = fun s a s' ↦
      let d₁ : ℤ := if a = 0 then 1 else if a = 1 then -1 else 0
      let d₂ : ℤ := if a = 2 then 1 else if a = 3 then -1 else 0
      ((Finset.Icc (-(σ : ℤ)) (σ : ℤ)).card : ℝ)⁻¹ *
        ∑ z ∈ Finset.Icc (-(σ : ℤ)) (σ : ℤ),
          if s' = (s.1 + (((1 + z) * d₁ : ℤ) : ZMod N), s.2 + (((1 + z) * d₂ : ℤ) : ZMod N)) then
            (1 : ℝ)
          else 0 := (rfl)

/-- Entrywise evaluation of `torus2DKernel`. -/
@[simp, grind =]
lemma torus2DKernel_apply (N σ : ℕ) (s : ZMod N × ZMod N) (a : Fin 4) (s' : ZMod N × ZMod N) :
    torus2DKernel N σ s a s' =
      let d₁ : ℤ := if a = 0 then 1 else if a = 1 then -1 else 0
      let d₂ : ℤ := if a = 2 then 1 else if a = 3 then -1 else 0
      ((Finset.Icc (-(σ : ℤ)) (σ : ℤ)).card : ℝ)⁻¹ *
        ∑ z ∈ Finset.Icc (-(σ : ℤ)) (σ : ℤ),
          if s' = (s.1 + (((1 + z) * d₁ : ℤ) : ZMod N), s.2 + (((1 + z) * d₂ : ℤ) : ZMod N)) then
            (1 : ℝ)
          else 0 := (rfl)

/-- Induced transition matrix of the 2D Torus MDP under `torus2DPolicy`. -/
def torus2DTransition (N σ : ℕ) : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℝ :=
  mdpPolicyTransitionMatrix (torus2DKernel N σ) (torus2DPolicy N)

/-- Definitional formula for `torus2DTransition`. -/
lemma torus2DTransition_def (N σ : ℕ) :
    torus2DTransition N σ =
      mdpPolicyTransitionMatrix (torus2DKernel N σ) (torus2DPolicy N) := (rfl)

/-- Entrywise evaluation of `torus2DTransition`. -/
@[simp, grind =]
lemma torus2DTransition_apply (N σ : ℕ) (s s' : ZMod N × ZMod N) :
    torus2DTransition N σ s s' =
      ∑ a : Fin 4, torus2DKernel N σ s a s' * torus2DPolicy N s a := (rfl)

/-- Expected policy stage reward vector `b^π` of the 2D Torus MDP. -/
def torus2DReward (N : ℕ) : ZMod N × ZMod N → ℝ :=
  mdpPolicyCost (fun s _ ↦
    2 + Real.sin (2 * Real.pi * (s.1.val : ℝ) / (N : ℝ)) +
      Real.cos (2 * Real.pi * (s.2.val : ℝ) / (N : ℝ)))
    (torus2DPolicy N)

/-- Definitional formula for `torus2DReward`. -/
lemma torus2DReward_def (N : ℕ) :
    torus2DReward N =
      mdpPolicyCost (fun s _ ↦
        2 + Real.sin (2 * Real.pi * (s.1.val : ℝ) / (N : ℝ)) +
          Real.cos (2 * Real.pi * (s.2.val : ℝ) / (N : ℝ)))
        (torus2DPolicy N) := (rfl)

/-- Pointwise evaluation of `torus2DReward`. -/
@[simp, grind =]
lemma torus2DReward_apply (N : ℕ) (s : ZMod N × ZMod N) :
    torus2DReward N s =
      ∑ a : Fin 4,
        (2 + Real.sin (2 * Real.pi * (s.1.val : ℝ) / (N : ℝ)) +
          Real.cos (2 * Real.pi * (s.2.val : ℝ) / (N : ℝ))) *
          torus2DPolicy N s a := (rfl)

/-- For any positive modulus `[NeZero N]`, `torus2DKernel N σ` is a valid MDP transition
kernel. -/
theorem isStochasticMatrix_torus2DKernel (N σ : ℕ) [NeZero N] :
    IsMDPTransitionKernel (torus2DKernel N σ) := by
  rw [isMDPTransitionKernel_iff]
  intro a
  refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · rw [torus2DKernel_apply]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  · simp only [torus2DKernel_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcard_pos : (0 : ℝ) < (Finset.Icc (-(σ : ℤ)) (σ : ℤ)).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hinner : ∑ z ∈ Finset.Icc (-(σ : ℤ)) (σ : ℤ), ∑ s' : ZMod N × ZMod N,
        (if s' = (s.1 + (((1 + z) * (if a = 0 then (1 : ℤ) else if a = 1 then -1 else 0) : ℤ) :
            ZMod N),
          s.2 + (((1 + z) * (if a = 2 then (1 : ℤ) else if a = 3 then -1 else 0) : ℤ) :
            ZMod N))
          then (1 : ℝ) else 0) =
        ((Finset.Icc (-(σ : ℤ)) (σ : ℤ)).card : ℝ) := by simp
    rw [hinner, inv_mul_cancel₀ hcard_pos.ne']

/-- For any positive modulus `[NeZero N]`, `torus2DPolicy N` is a row-stochastic policy matrix. -/
theorem isStochasticMatrix_torus2DPolicy (N : ℕ) [NeZero N] :
    IsStochasticMatrix (torus2DPolicy N) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s a ↦ ?_, fun s ↦ ?_⟩
  · rw [torus2DPolicy_apply]
    set c := Real.cos (2 * Real.pi * (s.1.val : ℝ) / (N : ℝ))
    set sn := Real.sin (2 * Real.pi * (s.2.val : ℝ) / (N : ℝ))
    have hc : -1 ≤ c ∧ c ≤ 1 := ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have hsn : -1 ≤ sn ∧ sn ≤ 1 := ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
    fin_cases a <;> simp <;> linarith
  · simp [torus2DPolicy_apply, Fin.sum_univ_four]; ring

/-- For any positive modulus `[NeZero N]`, `torus2DTransition N σ` is row-stochastic. -/
theorem isStochasticMatrix_torus2DTransition (N σ : ℕ) [NeZero N] :
    IsStochasticMatrix (torus2DTransition N σ) :=
  isStochasticMatrix_mdpPolicyTransitionMatrix (isStochasticMatrix_torus2DKernel N σ)
    (isStochasticMatrix_torus2DPolicy N)

private lemma log_two_lt_three_quarters : Real.log 2 < 3 / 4 := by
  have hexp : (2 : ℝ) < Real.exp (3 / 4) := by
    have h3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two] at h3
    linarith
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp

private lemma circle1DReward_four_zero : circle1DReward 4 0 = 0 := by
  simp only [circle1DReward_apply, circle1DPolicy_apply, Fintype.sum_bool, ZMod.val_zero,
    Nat.cast_zero, mul_zero, zero_div, Real.sin_zero, Real.cos_zero, ↓reduceIte,
    Bool.false_eq_true]
  norm_num

private lemma circle1DReward_four_one : circle1DReward 4 1 = 1 := by
  have hval : (1 : ZMod 4).val = 1 := by decide
  have hang : 2 * Real.pi * ((1 : ZMod 4).val : ℝ) / (4 : ℝ) = Real.pi / 2 := by
    rw [hval]; norm_num; ring
  simp only [circle1DReward_apply, circle1DPolicy_apply, Fintype.sum_bool, Nat.cast_ofNat,
    hang, Real.sin_pi_div_two, Real.cos_pi_div_two]
  norm_num

private lemma circle1DReward_four_two : circle1DReward 4 2 = 0 := by
  have hval : (2 : ZMod 4).val = 2 := by decide
  have hang : 2 * Real.pi * ((2 : ZMod 4).val : ℝ) / (4 : ℝ) = Real.pi := by
    rw [hval]; norm_num; ring
  simp only [circle1DReward_apply, circle1DPolicy_apply, Fintype.sum_bool, Nat.cast_ofNat,
    hang, Real.sin_pi, Real.cos_pi]
  norm_num

private lemma circle1DReward_four_three : circle1DReward 4 3 = -1 := by
  have hval : (3 : ZMod 4).val = 3 := by decide
  have hang : 2 * Real.pi * ((3 : ZMod 4).val : ℝ) / (4 : ℝ) = Real.pi / 2 + Real.pi := by
    rw [hval]; norm_num; ring
  simp only [circle1DReward_apply, circle1DPolicy_apply, Fintype.sum_bool, Nat.cast_ofNat,
    hang, Real.sin_add_pi, Real.sin_pi_div_two, Real.cos_add_pi, Real.cos_pi_div_two]
  norm_num

private lemma circle1DReward_four_ne_zero : circle1DReward 4 ≠ 0 := fun h ↦ by
  have h1 := congr_fun h 1
  rw [circle1DReward_four_one] at h1
  norm_num at h1

private lemma circle1DReward_four_nonconst :
    ∃ s₁ s₂ : ZMod 4, circle1DReward 4 s₁ ≠ circle1DReward 4 s₂ :=
  ⟨0, 1, by rw [circle1DReward_four_zero, circle1DReward_four_one]; norm_num⟩

private lemma exists_circle1D_pipeline_base :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (Phat : Ω → Matrix (ZMod 4) (ZMod 4) ℝ) (bhat : Ω → ZMod 4 → ℝ),
      IsMultinomialModel (isStochasticMatrix_circle1DTransition 4 1) (circle1DReward 4)
        (fun _ ↦ (150 : ℕ)) Phat bhat μ ∧
      covMatrixRV bhat μ ≠ 0 ∧
      (covMatrixRV bhat μ).PosSemidef ∧
      epsSecondOrder (circle1DTransition 4 1) (circle1DReward 4) (1 / 2) 1 Phat
          (covMatrixRV bhat μ) μ =
        epsApprox (circle1DTransition 4 1) (circle1DReward 4) (1 / 2) 1
          (covMatrixRV bhat μ) 150 ∧
      algoPlugIn (circle1DTransition 4 1) (circle1DReward 4) (1 / 2) 1
          (covMatrixRV bhat μ) 150 =
        epsApprox (circle1DTransition 4 1) (circle1DReward 4) (1 / 2) 1
          (covMatrixRV bhat μ) 150 ∧
      1 - ((Fintype.card (ZMod 4) : ℝ) ^ (2 - 1))⁻¹ ≤
        μ.real {ω | matrixSpectralRadius
          (Yhat (circle1DTransition 4 1) (Phat ω) (1 / 2)) < 1 / 2} := by
  let P : Matrix (ZMod 4) (ZMod 4) ℝ := circle1DTransition 4 1
  have hP : IsStochasticMatrix P := isStochasticMatrix_circle1DTransition 4 1
  let b : ZMod 4 → ℝ := circle1DReward 4
  let γ : ℝ := 1 / 2
  let n₀ : ℕ := 150
  obtain ⟨Ω₀, _, μ₀, Phat₀, bhat₀, hmodel₀⟩ :=
    exists_isMultinomialModel_pi (S := ZMod 4) hP b (n := fun _ ↦ n₀) (fun _ ↦ by norm_num)
  obtain ⟨hprob₀, _, hPhat₀, hPhat₀_meas, _, _, hrow_ind₀, _, hmult₀⟩ :=
    (isMultinomialModel_iff hP b (fun _ ↦ n₀) Phat₀ bhat₀ μ₀).mp hmodel₀
  let νB : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true +
    (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hνB_prob : IsProbabilityMeasure νB := ⟨by
    simp only [νB, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    exact ENNReal.add_halves 1⟩
  let Ω := Ω₀ × Bool
  let μ : Measure Ω := μ₀.prod νB
  let Phat : Ω → Matrix (ZMod 4) (ZMod 4) ℝ := fun ω ↦ Phat₀ ω.1
  let bhat : Ω → ZMod 4 → ℝ := fun ω s ↦ b s + (if ω.2 then (1 : ℝ) else -1)
  have hPhat_meas : ∀ i : ZMod 4, Measurable (fun ω : Ω ↦ Phat ω i) :=
    fun i ↦ (hPhat₀_meas i).comp measurable_fst
  have hbhat_memLp : ∀ s : ZMod 4, MemLp (fun ω : Ω ↦ bhat ω s) 2 μ := fun s ↦
    MemLp.of_bound ((Measurable.of_discrete (f := fun x : Bool ↦ b s +
        if x then (1 : ℝ) else -1)).comp measurable_snd).aestronglyMeasurable (|b s| + 1)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; refine (abs_add_le _ _).trans ?_; by_cases h : ω.2 <;> simp [h])
  have hbhat_mean : ∀ s : ZMod 4, ∫ ω : Ω, bhat ω s ∂μ = b s := fun s ↦ by
    rw [integral_prod _ ((hbhat_memLp s).integrable one_le_two)]
    have hinner : ∀ x : Ω₀, (∫ y : Bool, bhat (x, y) s ∂νB) = b s := fun _ ↦ by
      rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
      have ht : νB.real {true} = 1 / 2 := by simp [measureReal_def, νB]
      have hf : νB.real {false} = 1 / 2 := by simp [measureReal_def, νB]
      rw [ht, hf]; dsimp only [bhat]
      simp only [↓reduceIte, Bool.false_eq_true, smul_eq_mul]; ring
    simp_rw [hinner]; rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hrow_ind : iIndepFun (fun i (ω : Ω) ↦ Phat ω i) μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hrow_ind₀ ⊢
    intro S' sets hsets
    have hmp := measurePreserving_fst (μ := μ₀) (ν := νB)
    have hinter_meas : MeasurableSet (⋂ i ∈ S', (fun ω₀ : Ω₀ ↦ Phat₀ ω₀ i) ⁻¹' sets i) :=
      Finset.measurableSet_biInter S' fun i hi ↦ (hPhat₀_meas i) (hsets i hi)
    have hinter_pre : (⋂ i ∈ S', (fun ω : Ω ↦ Phat ω i) ⁻¹' sets i) =
        Prod.fst ⁻¹' (⋂ i ∈ S', (fun ω₀ : Ω₀ ↦ Phat₀ ω₀ i) ⁻¹' sets i) := by ext ω; simp [Phat]
    rw [hinter_pre, hmp.measure_preimage hinter_meas.nullMeasurableSet, hrow_ind₀ S' hsets]
    exact Finset.prod_congr rfl fun i hi ↦
      (hmp.measure_preimage ((hPhat₀_meas i) (hsets i hi)).nullMeasurableSet).symm
  have hind : IndepFun (fun (ω : Ω) (ij : ZMod 4 × ZMod 4) ↦ Phat ω ij.1 ij.2) bhat μ := by
    let f₂ : Bool → ZMod 4 → ℝ := fun x s ↦ b s + (if x then (1 : ℝ) else -1)
    exact indepFun_prod (measurable_pi_iff.mpr fun ij : ZMod 4 × ZMod 4 ↦
      (measurable_pi_apply ij.2).comp (hPhat₀_meas ij.1)) (Measurable.of_discrete : Measurable f₂)
  have hmult : ∀ i : ZMod 4, ∃ X : Ω → ZMod 4 → ℕ,
      HasLaw X (multinomialMeasure n₀ (rowSimplex P hP i)) μ ∧
      ∀ ω j, Phat ω i j = (X ω j : ℝ) / (n₀ : ℝ) := fun i ↦ by
    obtain ⟨X₀, hX₀_law, hX₀_eq⟩ := hmult₀ i
    exact ⟨fun ω ↦ X₀ ω.1, hX₀_law.comp (measurePreserving_fst (μ := μ₀) (ν := νB)).hasLaw,
      fun ω j ↦ hX₀_eq ω.1 j⟩
  have hmodel : IsMultinomialModel hP b (fun _ ↦ n₀) Phat bhat μ :=
    (isMultinomialModel_iff hP b (fun _ ↦ n₀) Phat bhat μ).mpr
      ⟨inferInstance, fun _ ↦ by norm_num, fun ω ↦ hPhat₀ ω.1, hPhat_meas, hbhat_memLp,
        hbhat_mean, hrow_ind, hind, hmult⟩
  have hcov_ne : covMatrixRV bhat μ ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0
    rw [covMatrixRV_apply, covariance_self (hbhat_memLp 0).aemeasurable,
      variance_eq_integral (hbhat_memLp 0).aemeasurable, hbhat_mean 0] at h00
    have hsq1 : (fun ω : Ω ↦ (bhat ω 0 - b 0) ^ 2) = fun _ ↦ (1 : ℝ) := funext fun ω ↦ by
      simp only [bhat, add_sub_cancel_left]; by_cases h : ω.2 <;> simp [h]
    rw [hsq1, integral_const, probReal_univ, smul_eq_mul, one_mul, Matrix.zero_apply] at h00
    norm_num at h00
  have hcov_psd : (covMatrixRV bhat μ).PosSemidef := posSemidef_covMatrixRV hbhat_memLp
  have heps_sec :=
    epsSecondOrder_eq_epsApprox hP b (γ := γ) (by norm_num) (by norm_num) 1 hmodel
  have halgo := algoPlugIn_eq_epsApprox P b γ 1 (covMatrixRV bhat μ) n₀
  have hconc : 1 - ((Fintype.card (ZMod 4) : ℝ) ^ (2 - 1))⁻¹ ≤
      μ.real {ω | matrixSpectralRadius (Yhat P (Phat ω) γ) < 1 / 2} := by
    have hκ_le : (maxRowSupportSize P : ℝ) ≤ 4 := by
      rw [maxRowSupportSize_def]
      exact_mod_cast Finset.sup_le fun i _ ↦ (Finset.card_le_univ _).trans_eq (ZMod.card 4)
    have hlog_eq : Real.log (2 * (Fintype.card (ZMod 4) : ℝ) ^ 2) = 5 * Real.log 2 := by
      rw [ZMod.card 4, show (2 : ℝ) * ((4 : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ 5 by norm_num,
        Real.log_pow]; norm_num
    have hn_conc : 2 * (2 : ℝ) ^ 2 * γ ^ 2 * (maxRowSupportSize P : ℝ) / (1 - γ) ^ 2 *
        Real.log (2 * (Fintype.card (ZMod 4) : ℝ) ^ 2) ≤ (n₀ : ℝ) := by
      have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hstep : 2 * (2 : ℝ) ^ 2 * γ ^ 2 * (maxRowSupportSize P : ℝ) / (1 - γ) ^ 2 *
          (5 * Real.log 2) ≤ 160 * Real.log 2 := by
        calc _ ≤ 2 * (2 : ℝ) ^ 2 * γ ^ 2 * 4 / (1 - γ) ^ 2 * (5 * Real.log 2) := by gcongr
          _ = 160 * Real.log 2 := by norm_num [γ]; ring
      rw [hlog_eq]
      linarith [log_two_lt_three_quarters, show (n₀ : ℝ) = 150 by norm_num [n₀]]
    simpa using prob_matrixSpectralRadius_Yhat_lt hP hmodel (by norm_num) (by norm_num)
      (by norm_num : (0 : ℝ) < 2) (by norm_num : 1 < 2) hn_conc
  exact ⟨Ω, inferInstance, μ, Phat, bhat, hmodel, hcov_ne, hcov_psd, heps_sec, halgo, hconc⟩

private lemma circle1D_upper_bd_side_cond :
    (maxTransEntry (circle1DTransition 4 1) / ((150 : ℕ) : ℝ)) *
        ((1 / 2 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ)) ^ 2) *
      ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) +
        Real.sqrt (Fintype.card (ZMod 4)) * maxAbsReward (circle1DReward 4) /
          Real.sqrt (∑ s : ZMod 4, circle1DReward 4 s ^ 2)) ^ 2 ≤ 1 / 2 := by
  have hP := isStochasticMatrix_circle1DTransition 4 1
  have hpM_nn := maxTransEntry_nonneg hP
  have hpM_le := maxTransEntry_le_one hP
  have hb_max_le : maxAbsReward (circle1DReward 4) ≤ 1 := by
    rw [maxAbsReward_def, Finset.sup'_le_iff]
    intro s _
    rcases (by decide : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) s with
      rfl | rfl | rfl | rfl
    · rw [circle1DReward_four_zero]; norm_num
    · rw [circle1DReward_four_one]; norm_num
    · rw [circle1DReward_four_two]; norm_num
    · rw [circle1DReward_four_three]; norm_num
  have hL2_ge : 1 ≤ Real.sqrt (∑ s : ZMod 4, circle1DReward 4 s ^ 2) := by
    have h1_le : (1 : ℝ) ≤ ∑ s : ZMod 4, circle1DReward 4 s ^ 2 := by
      have hle := Finset.single_le_sum (fun s _ ↦ sq_nonneg (circle1DReward 4 s))
        (Finset.mem_univ (1 : ZMod 4))
      have hsq1 : circle1DReward 4 1 ^ 2 = 1 := by rw [circle1DReward_four_one]; norm_num
      linarith [hle, hsq1]
    simpa using Real.sqrt_le_sqrt h1_le
  have hR_le :
      Real.sqrt (Fintype.card (ZMod 4)) * maxAbsReward (circle1DReward 4) /
        Real.sqrt (∑ s : ZMod 4, circle1DReward 4 s ^ 2) ≤ 2 := by
    have hsq4 : Real.sqrt (Fintype.card (ZMod 4) : ℝ) = 2 := by
      rw [ZMod.card 4, show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hnum_le : Real.sqrt (Fintype.card (ZMod 4)) * maxAbsReward (circle1DReward 4) ≤ 2 := by
      rw [hsq4]
      nlinarith [maxAbsReward_nonneg (circle1DReward 4)]
    rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hL2_ge)]
    nlinarith
  have hR_nn :
      0 ≤ Real.sqrt (Fintype.card (ZMod 4)) * maxAbsReward (circle1DReward 4) /
        Real.sqrt (∑ s : ZMod 4, circle1DReward 4 s ^ 2) :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (maxAbsReward_nonneg _)) (Real.sqrt_nonneg _)
  have hγ_ratio : (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) = 1 := by norm_num
  have hbase_le :
      (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) +
        Real.sqrt (Fintype.card (ZMod 4)) * maxAbsReward (circle1DReward 4) /
          Real.sqrt (∑ s : ZMod 4, circle1DReward 4 s ^ 2) ≤ 3 := by
    rw [hγ_ratio]; linarith
  have hbase_nn :
      0 ≤ (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) +
        Real.sqrt (Fintype.card (ZMod 4)) * maxAbsReward (circle1DReward 4) /
          Real.sqrt (∑ s : ZMod 4, circle1DReward 4 s ^ 2) := by
    rw [hγ_ratio]; linarith
  have hsq_le :
      ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) +
        Real.sqrt (Fintype.card (ZMod 4)) * maxAbsReward (circle1DReward 4) /
          Real.sqrt (∑ s : ZMod 4, circle1DReward 4 s ^ 2)) ^ 2 ≤ 9 := by
    nlinarith
  have hcoef_le :
      (maxTransEntry (circle1DTransition 4 1) / ((150 : ℕ) : ℝ)) *
        ((1 / 2 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ)) ^ 2) ≤ 1 / 150 := by
    norm_num; linarith
  have hcoef_nn :
      0 ≤ (maxTransEntry (circle1DTransition 4 1) / ((150 : ℕ) : ℝ)) *
        ((1 / 2 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ)) ^ 2) := by
    positivity
  calc
    (maxTransEntry (circle1DTransition 4 1) / ((150 : ℕ) : ℝ)) *
        ((1 / 2 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ)) ^ 2) *
      ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) +
        Real.sqrt (Fintype.card (ZMod 4)) * maxAbsReward (circle1DReward 4) /
          Real.sqrt (∑ s : ZMod 4, circle1DReward 4 s ^ 2)) ^ 2
        ≤ (1 / 150 : ℝ) * 9 := mul_le_mul hcoef_le hsq_le (sq_nonneg _) (by norm_num)
    _ ≤ 1 / 2 := by norm_num

/-- Joint nontrivial pipeline witness for `v3` Theorem 2.2 (`thm: upper bd`) on the 1D Circle MDP
(`S = ZMod 4`, `P = circle1DTransition 4 1`, `b = circle1DReward 4`, `γ = 1 / 2`, `n₀ = 150`)
with a product-measure multinomial model carrying nondegenerate Rademacher reward noise
(`covMatrixRV ≠ 0`). -/
theorem exists_nontrivial_theorem_upper_bd_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (P : Matrix (ZMod 4) (ZMod 4) ℝ) (b : ZMod 4 → ℝ) (γ : ℝ) (n₀ : ℕ)
      (Phat : Ω → Matrix (ZMod 4) (ZMod 4) ℝ) (bhat : Ω → ZMod 4 → ℝ)
      (hP : IsStochasticMatrix P),
      b ≠ 0 ∧ (∃ s₁ s₂ : ZMod 4, b s₁ ≠ b s₂) ∧ 0 < γ ∧ γ < 1 ∧ 0 < n₀ ∧
      IsMultinomialModel hP b (fun _ ↦ n₀) Phat bhat μ ∧
      covMatrixRV bhat μ ≠ 0 ∧
      epsSecondOrder P b γ 1 Phat (covMatrixRV bhat μ) μ =
        epsApprox P b γ 1 (covMatrixRV bhat μ) n₀ ∧
      algoPlugIn P b γ 1 (covMatrixRV bhat μ) n₀ =
        epsApprox P b γ 1 (covMatrixRV bhat μ) n₀ ∧
      (maxTransEntry P / (n₀ : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
        ((1 - γ) / γ + Real.sqrt (Fintype.card (ZMod 4)) * maxAbsReward b /
          Real.sqrt (∑ s : ZMod 4, b s ^ 2)) ^ 2 ≤ 1 / 2 ∧
      0 < algoPlugIn P b γ 1 (covMatrixRV bhat μ) n₀ ∧
      algoPlugIn P b γ 1 (covMatrixRV bhat μ) n₀ ≤
        1 + (maxTransEntry P / (n₀ : ℝ)) * (γ ^ 2 / (1 - γ) ^ 2) *
          ((1 - γ) + γ * (Real.sqrt (Fintype.card (ZMod 4)) * maxAbsReward b /
            Real.sqrt (∑ s : ZMod 4, b s ^ 2))) ^ 2 ∧
      1 - ((Fintype.card (ZMod 4) : ℝ) ^ (2 - 1))⁻¹ ≤
        μ.real {ω | matrixSpectralRadius (Yhat P (Phat ω) γ) < 1 / 2} := by
  obtain ⟨Ω, instΩ, μ, Phat, bhat, hmodel, hcov_ne, hcov_psd, heps_sec, halgo, hconc⟩ :=
    exists_circle1D_pipeline_base
  have ⟨hpos, hle_ub⟩ := algoPlugIn_bounds_of_theorem_upper_bd
    (isStochasticMatrix_circle1DTransition 4 1) (γ := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num : 0 < (150 : ℕ)) circle1DReward_four_ne_zero hcov_psd
    circle1D_upper_bd_side_cond
  refine ⟨Ω, instΩ, μ, circle1DTransition 4 1, circle1DReward 4, 1 / 2, 150, Phat, bhat,
    isStochasticMatrix_circle1DTransition 4 1, circle1DReward_four_ne_zero,
    circle1DReward_four_nonconst, by norm_num, by norm_num, by norm_num, hmodel, hcov_ne,
    heps_sec, halgo, circle1D_upper_bd_side_cond, hpos, hle_ub, hconc⟩

end ConcreteMDPs

end Papers.arxiv_2110_12658
