module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Haishan Ye, Tong Zhang,
   "Eigencurve: Optimal Learning Rate Schedule for SGD on Quadratic Objectives with Skewed
   Hessian Spectrums", arXiv:2110.14109 (v1), https://arxiv.org/abs/2110.14109. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14109.StochasticDecomposition
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

import PaperLib.Algebra.BigOperators.Weierstrass
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2110_14109.ScheduleProps

/-!
# Step Decay Lower Bound for Diagonal Quadratic SGD

Formalizes `thm:step_lower_bound` (`main.tex:700-706`, Appendix proof `main.tex:3432-3718`),
the remark dropping initial-bias assumptions (`main.tex:3720-3722`), and a joint
non-degenerate `2 × 2` Rademacher SGD witness (`lam = ![1, 4]`, `σ = 1`, `m = 32`).

All declarations reside in `namespace Papers.arxiv_2110_14109` and require only standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `stepDecay_groupA_variance_lower`: variance lower bound `(1 / 512) * (log_2 T / T) * λ_j⁻²`
  for large eigenvalues `λ_j > log_2 T / (8 η₁ T)`.
* `stepDecay_groupB_bias_lower`: bias lower bound `(1 / 2) * λ_j (w_{0,j} - w_{*,j})²` for
  small eigenvalues `λ_j ≤ log_2 T / (8 η₁ T)`.
* `stepDecay_lower_bound`: `Ω((d σ² / T) log_2 T)` excess risk lower bound for step decay
  under `noiseCov = σ² • H`.
* `stepDecay_lower_bound_remark`: remark variant replacing bias lower bounds by
  `1 / (8 η₁ μ) < B`.
* `stepDecay_lower_bound_witness`: concrete `2 × 2` Rademacher SGD space jointly satisfying all
  hypotheses of `stepDecay_lower_bound` and `stepDecay_lower_bound_remark`.

## Source correspondence

* Section 3 (`main.tex:700-706`): `thm:step_lower_bound`.
* Appendix E (`main.tex:3432-3722`): proof of `thm:step_lower_bound` and remark.
-/

public section

namespace Papers.arxiv_2110_14109

open MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### Arithmetic, geometric-sum, and Weierstrass helpers -/

section PrivateStepHelpers

private lemma m_pos_of_mul_eq_pow {m T B : ℕ} (hT : T = 2 ^ m) (hBm : B * m = T) :
    0 < m ∧ 0 < B := by
  have hm : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, mul_zero] at hBm
    rw [hm_eq, pow_zero] at hT
    omega
  have hT_pos : 0 < T := by rw [hT]; positivity
  have hB : 0 < B := by
    by_contra hB0
    have hB_eq : B = 0 := by omega
    rw [hB_eq, zero_mul] at hBm
    omega
  exact ⟨hm, hB⟩

private lemma seventeen_le_m {m T B : ℕ} (hT : T = 2 ^ m) (hBm : B * m = T)
    (hB_ge : 2 ^ 16 ≤ B) : 17 ≤ m := by
  obtain ⟨hm_pos, _⟩ := m_pos_of_mul_eq_pow hT hBm
  by_contra hlt
  have hm_le : m ≤ 16 := by omega
  have hmul : 2 ^ 16 * m ≤ 2 ^ m := by
    calc 2 ^ 16 * m ≤ B * m := Nat.mul_le_mul_right m hB_ge
      _ = 2 ^ m := hBm.trans hT
  rcases eq_or_lt_of_le hm_le with rfl | hm_lt
  · omega
  · have hpow_lt : 2 ^ m < 2 ^ 16 := Nat.pow_lt_pow_right (by norm_num) hm_lt
    have h16_le : 2 ^ 16 ≤ 2 ^ 16 * m := Nat.le_mul_of_pos_right _ hm_pos
    omega

private lemma logb_two_pow_cast {m T : ℕ} (hT : T = 2 ^ m) :
    Real.logb 2 (T : ℝ) = (m : ℝ) := by
  rw [hT]
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private lemma logb_div_T_eq_inv_B {m T B : ℕ} (hT : T = 2 ^ m) (hBm : B * m = T) :
    Real.logb 2 (T : ℝ) / (T : ℝ) = 1 / (B : ℝ) := by
  obtain ⟨hm_pos, hB_pos⟩ := m_pos_of_mul_eq_pow hT hBm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
  have hT_real : (T : ℝ) = (B : ℝ) * (m : ℝ) := by exact_mod_cast hBm.symm
  rw [logb_two_pow_cast hT, hT_real]
  field_simp

private lemma logb_div_eight_T_eq {η₁ : ℝ} {m T B : ℕ} (hη₁ : η₁ ≠ 0)
    (hT : T = 2 ^ m) (hBm : B * m = T) :
    Real.logb 2 (T : ℝ) / (8 * η₁ * (T : ℝ)) = 1 / (8 * η₁ * (B : ℝ)) := by
  obtain ⟨hm_pos, hB_pos⟩ := m_pos_of_mul_eq_pow hT hBm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
  have hT_real : (T : ℝ) = (B : ℝ) * (m : ℝ) := by exact_mod_cast hBm.symm
  rw [logb_two_pow_cast hT, hT_real]
  field_simp

private lemma geStepDecaySchedule_nonneg {η₁ : ℝ} (hη₁ : 0 ≤ η₁) (B k : ℕ) :
    0 ≤ geStepDecaySchedule η₁ B k := by
  rw [geStepDecaySchedule_def]
  split_ifs <;> positivity

private lemma geStepDecaySchedule_le {η₁ : ℝ} (hη₁ : 0 ≤ η₁) (B k : ℕ) :
    geStepDecaySchedule η₁ B k ≤ η₁ := by
  rw [geStepDecaySchedule_def]
  split_ifs
  · exact hη₁
  · exact div_le_self hη₁ (one_le_pow₀ (by norm_num))

private lemma geStepDecaySchedule_le_half {η₁ : ℝ} (hη₁ : 0 ≤ η₁) {B k : ℕ}
    (hB : 0 < B) (hk : 1 + B ≤ k) :
    geStepDecaySchedule η₁ B k ≤ η₁ / 2 := by
  have hk0 : k ≠ 0 := by omega
  have hdiv : 1 ≤ (k - 1) / B := Nat.div_pos (by omega) hB
  rw [geStepDecaySchedule_def]
  simp only [hk0, ↓reduceIte]
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ ((k - 1) / B) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hdiv
  exact div_le_div_of_nonneg_left hη₁ (by positivity) hpow

private lemma sum_one_half_pow_range_eq (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma sum_one_half_pow_range_le_two (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i ≤ 2 := by
  rw [sum_one_half_pow_range_eq]
  linarith [show (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ n by positivity]

private lemma sum_geStepDecaySchedule_Ico (η₁ : ℝ) {B ℓ m : ℕ} (hB : 0 < B) (hℓm : ℓ ≤ m) :
    ∑ k ∈ Finset.Ico (1 + B * ℓ) (1 + B * m), geStepDecaySchedule η₁ B k =
      (B : ℝ) * η₁ * ∑ i ∈ Finset.Ico ℓ m, (1 / 2 : ℝ) ^ i := by
  induction m, hℓm using Nat.le_induction with
  | base => simp
  | succ m hℓm ih =>
    have h1 : 1 + B * ℓ ≤ 1 + B * m := Nat.add_le_add_left (Nat.mul_le_mul_left B hℓm) 1
    have h2 : 1 + B * m ≤ 1 + B * (m + 1) := by
      rw [Nat.mul_succ]; omega
    rw [← Finset.sum_Ico_consecutive _ h1 h2, ih, Finset.sum_Ico_succ_top hℓm]
    conv_rhs => rw [mul_add]
    congr 1
    have hblock : ∑ k ∈ Finset.Ico (1 + B * m) (1 + B * (m + 1)), geStepDecaySchedule η₁ B k =
        ∑ _k ∈ Finset.Ico (1 + B * m) (1 + B * (m + 1)), (η₁ / (2 : ℝ) ^ m) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      exact geStepDecaySchedule_of_stage η₁ hk.1 (by omega)
    rw [hblock, Finset.sum_const, Nat.card_Ico, show 1 + B * (m + 1) - (1 + B * m) = B by
      rw [Nat.mul_succ]; omega, nsmul_eq_mul]
    rw [one_div, inv_pow]
    ring

private lemma sum_geStepDecaySchedule_Ico_le {η₁ : ℝ} (hη₁ : 0 ≤ η₁) {B ℓ m : ℕ}
    (hB : 0 < B) (hℓ_pos : 1 ≤ ℓ) (hℓm : ℓ ≤ m) :
    ∑ k ∈ Finset.Ico (1 + B * ℓ) (1 + B * m), geStepDecaySchedule η₁ B k ≤
      (B : ℝ) * η₁ / (2 : ℝ) ^ (ℓ - 1) := by
  rw [sum_geStepDecaySchedule_Ico η₁ hB hℓm, Finset.sum_Ico_eq_sum_range]
  have hshift : ∑ k ∈ Finset.range (m - ℓ), (1 / 2 : ℝ) ^ (ℓ + k) =
      (1 / 2 : ℝ) ^ ℓ * ∑ k ∈ Finset.range (m - ℓ), (1 / 2 : ℝ) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]
  rw [hshift]
  have hle : ∑ k ∈ Finset.range (m - ℓ), (1 / 2 : ℝ) ^ k ≤ 2 :=
    sum_one_half_pow_range_le_two (m - ℓ)
  have hbound : (B : ℝ) * η₁ * ((1 / 2 : ℝ) ^ ℓ * ∑ k ∈ Finset.range (m - ℓ), (1 / 2 : ℝ) ^ k) ≤
      (B : ℝ) * η₁ * ((1 / 2 : ℝ) ^ ℓ * 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)
  refine hbound.trans_eq ?_
  have hpow : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hℓ_pos]
  rw [one_div, inv_pow, hpow]
  field_simp

private lemma sum_geStepDecaySchedule_Ico_zero_le {η₁ : ℝ} (hη₁ : 0 ≤ η₁) {B m : ℕ}
    (hB : 0 < B) :
    ∑ k ∈ Finset.Ico 0 (1 + B * m), geStepDecaySchedule η₁ B k ≤ 2 * (B : ℝ) * η₁ := by
  have hpos : 0 < 1 + B * m := by omega
  rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hpos]
  have h0 : ∑ k ∈ Finset.Ico 0 1, geStepDecaySchedule η₁ B k = 0 := by simp
  have h1 : ∑ k ∈ Finset.Ico 1 (1 + B * m), geStepDecaySchedule η₁ B k =
      ∑ k ∈ Finset.Ico (1 + B * 0) (1 + B * m), geStepDecaySchedule η₁ B k := by
    simp
  rw [h0, zero_add, h1, sum_geStepDecaySchedule_Ico η₁ hB (Nat.zero_le m),
    Finset.sum_Ico_eq_sum_range]
  simp only [zero_add, Nat.sub_zero]
  have hle := sum_one_half_pow_range_le_two m
  have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ (B : ℝ) * η₁ by positivity)
  linarith

private lemma one_sub_two_mul_le_sq (a : ℝ) : 1 - 2 * a ≤ (1 - a) ^ 2 := by
  have h : (1 - a) ^ 2 - (1 - 2 * a) = a ^ 2 := by ring
  linarith [sq_nonneg a]

private lemma prod_one_sub_sq_ge_one_sub_two_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, 2 * a i ≤ 1) :
    1 - ∑ i ∈ s, 2 * a i ≤ (∏ i ∈ s, (1 - a i)) ^ 2 := by
  rw [← Finset.prod_pow]
  refine (Finset.one_sub_sum_le_prod_one_sub
    (fun i hi ↦ mul_nonneg (by norm_num) (ha0 i hi)) ha1).trans ?_
  exact Finset.prod_le_prod₀ (fun i hi ↦ sub_nonneg.mpr (ha1 i hi))
    (fun i _ ↦ one_sub_two_mul_le_sq (a i))

private lemma integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  have hf_sum : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) P) →
      Integrable (fun ω ↦ ∑ i ∈ t, f i ω) P := fun t ht ↦ by
    rw [show (fun ω ↦ ∑ i ∈ t, f i ω) = ∑ i ∈ t, f i from funext fun _ ↦ by simp]
    exact Finset.sum_induction f (fun g ↦ Integrable g P) (fun _ _ ha hb ↦ ha.add hb)
      (integrable_zero _ _ _) ht
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (by simp))
        (hf_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end PrivateStepHelpers

/-! ### Group A variance lower bound and Group B bias lower bound -/

section GroupAB

/-- Group A tail variance lower bound (`main.tex:3514-3613`): for eigenvalues
`λ_j > log_2 T / (8 η₁ T)`, the step-decay variance factor satisfies
`(1 / 512) * (log_2 T / T) * λ_j⁻² ≤ v_j`. -/
theorem stepDecay_groupA_variance_lower {d : ℕ} {lam : Fin d → ℝ} {L η₁ : ℝ}
    {m T B : ℕ} {j : Fin d}
    (hlam_hi : lam j ≤ L) (hη₁_pos : 0 < η₁) (hη₁_le : η₁ ≤ 1 / L)
    (hT : T = 2 ^ m) (hBm : B * m = T) (hB_ge : 2 ^ 16 ≤ B)
    (hjA : Real.logb 2 (T : ℝ) / (8 * η₁ * (T : ℝ)) < lam j) :
    (1 / 512 : ℝ) * (Real.logb 2 (T : ℝ) / (T : ℝ)) * (lam j)⁻¹ ^ 2 ≤
      ∑ τ ∈ Finset.range (T + 1), geStepDecaySchedule η₁ B τ ^ 2 *
        (∏ k ∈ Finset.Ico (τ + 1) (T + 1),
          (1 - geStepDecaySchedule η₁ B k * lam j)) ^ 2 := by
  classical
  obtain ⟨hm_pos, hB_pos⟩ := m_pos_of_mul_eq_pow hT hBm
  have hm17 : 17 ≤ m := seventeen_le_m hT hBm hB_ge
  have hL_pos : 0 < L := one_div_pos.mp (lt_of_lt_of_le hη₁_pos hη₁_le)
  have hlog_eq := logb_two_pow_cast hT
  have hinvB := logb_div_T_eq_inv_B hT hBm
  have hjA' : 1 / (8 * η₁ * (B : ℝ)) < lam j := by
    rwa [← logb_div_eight_T_eq hη₁_pos.ne' hT hBm]
  have hlam_pos : 0 < lam j := lt_trans (by positivity) hjA'
  have hη_lam_le : η₁ * lam j ≤ 1 := by
    calc η₁ * lam j ≤ (1 / L) * L :=
          mul_le_mul hη₁_le hlam_hi hlam_pos.le (by positivity)
      _ = 1 := one_div_mul_cancel hL_pos.ne'
  have hgt1 : 1 < lam j * η₁ * (8 * (B : ℝ)) := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * η₁ * (B : ℝ))] at hjA'
    linarith
  have hupper_top : lam j * η₁ * (8 * (B : ℝ)) ≤ (2 : ℝ) ^ (m - 1) := by
    have hm16 : (16 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 16 ≤ m)
    have hB_le : 8 * (B : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
      have hBm_real : (B : ℝ) * (m : ℝ) = (2 : ℝ) ^ m := by
        exact_mod_cast hBm.trans hT
      have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm_pos]
      rw [h2m] at hBm_real
      have h8Bm : 8 * (B : ℝ) * (m : ℝ) = 16 * (2 : ℝ) ^ (m - 1) := by linarith
      have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      have hstep : 8 * (B : ℝ) * 16 ≤ 8 * (B : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hm16 (by positivity)
      linarith
    have hmul_le1 : lam j * η₁ ≤ 1 := by linarith
    calc lam j * η₁ * (8 * (B : ℝ))
        ≤ 1 * (8 * (B : ℝ)) := mul_le_mul_of_nonneg_right hmul_le1 (by positivity)
      _ = 8 * (B : ℝ) := one_mul _
      _ ≤ (2 : ℝ) ^ (m - 1) := hB_le
  have hex : ∃ ℓ : ℕ, lam j * η₁ * (8 * (B : ℝ)) ≤ (2 : ℝ) ^ ℓ :=
    ⟨m - 1, hupper_top⟩
  let ℓ := Nat.find hex
  have hℓ_spec : lam j * η₁ * (8 * (B : ℝ)) ≤ (2 : ℝ) ^ ℓ := Nat.find_spec hex
  have hℓ_le : ℓ ≤ m - 1 := Nat.find_min' hex hupper_top
  have hℓ_pos : 1 ≤ ℓ := by
    by_contra h0
    have hℓ0 : ℓ = 0 := by omega
    rw [hℓ0, pow_zero] at hℓ_spec
    linarith
  have hℓ_lt : (2 : ℝ) ^ ℓ < lam j * η₁ * (16 * (B : ℝ)) := by
    have hprev := Nat.find_min hex (Nat.sub_lt hℓ_pos Nat.zero_lt_one)
    rw [not_le] at hprev
    have h2 : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hℓ_pos]
    linarith
  have hℓm : ℓ + 1 ≤ m := by omega
  let S := Finset.Icc (1 + B * ℓ) (B * (ℓ + 1))
  have hS_sub : S ⊆ Finset.range (T + 1) := by
    intro τ hτ
    rw [Finset.mem_Icc] at hτ
    rw [Finset.mem_range]
    have htop : B * (ℓ + 1) ≤ T := by
      calc B * (ℓ + 1) ≤ B * m := Nat.mul_le_mul_left B hℓm
        _ = T := hBm
    omega
  have hterm_nn : ∀ τ, 0 ≤ geStepDecaySchedule η₁ B τ ^ 2 *
      (∏ k ∈ Finset.Ico (τ + 1) (T + 1),
        (1 - geStepDecaySchedule η₁ B k * lam j)) ^ 2 := fun _ ↦ by positivity
  have hv_ge : ∑ τ ∈ S, geStepDecaySchedule η₁ B τ ^ 2 *
      (∏ k ∈ Finset.Ico (τ + 1) (T + 1),
        (1 - geStepDecaySchedule η₁ B k * lam j)) ^ 2 ≤
      ∑ τ ∈ Finset.range (T + 1), geStepDecaySchedule η₁ B τ ^ 2 *
        (∏ k ∈ Finset.Ico (τ + 1) (T + 1),
          (1 - geStepDecaySchedule η₁ B k * lam j)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun τ _ _ ↦ hterm_nn τ
  let I := Finset.Ico (1 + B * ℓ) (T + 1)
  have hI_prod_le : ∀ τ ∈ S,
      (∏ k ∈ I, (1 - geStepDecaySchedule η₁ B k * lam j)) ^ 2 ≤
      (∏ k ∈ Finset.Ico (τ + 1) (T + 1),
        (1 - geStepDecaySchedule η₁ B k * lam j)) ^ 2 := by
    intro τ hτ
    rw [Finset.mem_Icc] at hτ
    have hτ_le_T : τ + 1 ≤ T + 1 := by
      have : τ < T + 1 := Finset.mem_range.mp (hS_sub (Finset.mem_Icc.mpr hτ))
      omega
    have hsplit : ∏ k ∈ I, (1 - geStepDecaySchedule η₁ B k * lam j) =
        (∏ k ∈ Finset.Ico (1 + B * ℓ) (τ + 1),
          (1 - geStepDecaySchedule η₁ B k * lam j)) *
        (∏ k ∈ Finset.Ico (τ + 1) (T + 1),
          (1 - geStepDecaySchedule η₁ B k * lam j)) := by
      dsimp only [I]
      exact (Finset.prod_Ico_consecutive _ (by omega) hτ_le_T).symm
    have hfac_bounds : ∀ k, 0 ≤ 1 - geStepDecaySchedule η₁ B k * lam j ∧
        1 - geStepDecaySchedule η₁ B k * lam j ≤ 1 := by
      intro k
      have hηk0 := geStepDecaySchedule_nonneg hη₁_pos.le B k
      have hηk1 := geStepDecaySchedule_le hη₁_pos.le B k
      constructor
      · have hmul : geStepDecaySchedule η₁ B k * lam j ≤ η₁ * lam j :=
          mul_le_mul_of_nonneg_right hηk1 hlam_pos.le
        linarith
      · have hmul : 0 ≤ geStepDecaySchedule η₁ B k * lam j :=
          mul_nonneg hηk0 hlam_pos.le
        linarith
    have hP1_nn : 0 ≤ ∏ k ∈ Finset.Ico (1 + B * ℓ) (τ + 1),
        (1 - geStepDecaySchedule η₁ B k * lam j) :=
      Finset.prod_nonneg fun k _ ↦ (hfac_bounds k).1
    have hP1_le : ∏ k ∈ Finset.Ico (1 + B * ℓ) (τ + 1),
        (1 - geStepDecaySchedule η₁ B k * lam j) ≤ 1 :=
      (Finset.prod_le_prod₀ (fun k _ ↦ (hfac_bounds k).1)
        (fun k _ ↦ (hfac_bounds k).2)).trans_eq (by simp)
    have hP2_nn : 0 ≤ ∏ k ∈ Finset.Ico (τ + 1) (T + 1),
        (1 - geStepDecaySchedule η₁ B k * lam j) :=
      Finset.prod_nonneg fun k _ ↦ (hfac_bounds k).1
    rw [hsplit, mul_pow]
    have hP1_sq_le : (∏ k ∈ Finset.Ico (1 + B * ℓ) (τ + 1),
        (1 - geStepDecaySchedule η₁ B k * lam j)) ^ 2 ≤ 1 := by
      nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) hP1_sq_le
  have hS_sum_ge :
      ∑ _τ ∈ S, (η₁ / (2 : ℝ) ^ ℓ) ^ 2 *
        (∏ k ∈ I, (1 - geStepDecaySchedule η₁ B k * lam j)) ^ 2 ≤
      ∑ τ ∈ S, geStepDecaySchedule η₁ B τ ^ 2 *
        (∏ k ∈ Finset.Ico (τ + 1) (T + 1),
          (1 - geStepDecaySchedule η₁ B k * lam j)) ^ 2 := by
    refine Finset.sum_le_sum fun τ hτ ↦ ?_
    rw [Finset.mem_Icc] at hτ
    rw [geStepDecaySchedule_of_stage η₁ hτ.1 hτ.2]
    exact mul_le_mul_of_nonneg_left (hI_prod_le τ (Finset.mem_Icc.mpr hτ)) (sq_nonneg _)
  have hI_prod_half :
      (1 / 2 : ℝ) ≤ (∏ k ∈ I, (1 - geStepDecaySchedule η₁ B k * lam j)) ^ 2 := by
    have ha0 : ∀ k ∈ I, 0 ≤ geStepDecaySchedule η₁ B k * lam j := fun k _ ↦
      mul_nonneg (geStepDecaySchedule_nonneg hη₁_pos.le B k) hlam_pos.le
    have ha1 : ∀ k ∈ I, 2 * (geStepDecaySchedule η₁ B k * lam j) ≤ 1 := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hk_ge : 1 + B ≤ k := by nlinarith
      have hηk_half := geStepDecaySchedule_le_half hη₁_pos.le hB_pos hk_ge
      have hmul : 2 * (geStepDecaySchedule η₁ B k * lam j) ≤ 2 * ((η₁ / 2) * lam j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hηk_half hlam_pos.le) (by norm_num)
      linarith
    have hweier := prod_one_sub_sq_ge_one_sub_two_sum I
      (fun k ↦ geStepDecaySchedule η₁ B k * lam j) ha0 ha1
    have hT_eq : T + 1 = 1 + B * m := by omega
    have hsum_I : ∑ k ∈ I, 2 * (geStepDecaySchedule η₁ B k * lam j) =
        2 * lam j * ∑ k ∈ Finset.Ico (1 + B * ℓ) (1 + B * m),
          geStepDecaySchedule η₁ B k := by
      dsimp only [I]
      rw [hT_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hsum_sched := sum_geStepDecaySchedule_Ico_le hη₁_pos.le hB_pos hℓ_pos (m := m) (by omega)
    have hsum_le_half : ∑ k ∈ I, 2 * (geStepDecaySchedule η₁ B k * lam j) ≤ 1 / 2 := by
      rw [hsum_I]
      have h1 : 2 * lam j * ∑ k ∈ Finset.Ico (1 + B * ℓ) (1 + B * m),
          geStepDecaySchedule η₁ B k ≤
          2 * lam j * ((B : ℝ) * η₁ / (2 : ℝ) ^ (ℓ - 1)) :=
        mul_le_mul_of_nonneg_left hsum_sched (by positivity)
      have h2pow : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hℓ_pos]
      have h2 : 2 * lam j * ((B : ℝ) * η₁ / (2 : ℝ) ^ (ℓ - 1)) =
          (4 * lam j * (B : ℝ) * η₁) / (2 : ℝ) ^ ℓ := by
        rw [h2pow]; ring
      have h3 : (4 * lam j * (B : ℝ) * η₁) / (2 : ℝ) ^ ℓ ≤
          (4 * lam j * (B : ℝ) * η₁) / (lam j * η₁ * (8 * (B : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hℓ_spec
      have h4 : (4 * lam j * (B : ℝ) * η₁) / (lam j * η₁ * (8 * (B : ℝ))) = 1 / 2 := by
        have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
        field_simp [hlam_pos.ne', hη₁_pos.ne', hBne]
        norm_num
      linarith
    linarith
  have hS_card : S.card = B := by
    dsimp only [S]
    rw [Nat.card_Icc, Nat.mul_succ]
    omega
  have hconst_le : (1 / 512 : ℝ) * (Real.logb 2 (T : ℝ) / (T : ℝ)) * (lam j)⁻¹ ^ 2 ≤
      ∑ _τ ∈ S, (η₁ / (2 : ℝ) ^ ℓ) ^ 2 *
        (∏ k ∈ I, (1 - geStepDecaySchedule η₁ B k * lam j)) ^ 2 := by
    rw [Finset.sum_const, hS_card, nsmul_eq_mul, hinvB]
    have hstep_sq : (1 / (16 * (B : ℝ) * lam j)) ^ 2 ≤ (η₁ / (2 : ℝ) ^ ℓ) ^ 2 := by
      have hinv : 1 / (16 * (B : ℝ) * lam j) ≤ η₁ / (2 : ℝ) ^ ℓ := by
        have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact pow_le_pow_left₀ (by positivity) hinv 2
    have hmul1 : (B : ℝ) * (1 / (16 * (B : ℝ) * lam j)) ^ 2 * (1 / 2 : ℝ) ≤
        (B : ℝ) * ((η₁ / (2 : ℝ) ^ ℓ) ^ 2 *
          (∏ k ∈ I, (1 - geStepDecaySchedule η₁ B k * lam j)) ^ 2) :=
      (mul_le_mul_of_nonneg_left
        (mul_le_mul hstep_sq hI_prod_half (by norm_num) (by positivity))
        (by positivity : 0 ≤ (B : ℝ))).trans_eq' (by ring)
    have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
    have hEq : (1 / 512 : ℝ) * (1 / (B : ℝ)) * (lam j)⁻¹ ^ 2 =
        (B : ℝ) * (1 / (16 * (B : ℝ) * lam j)) ^ 2 * (1 / 2 : ℝ) := by
      field_simp [hBne, hlam_pos.ne']
      norm_num
    linarith
  exact hconst_le.trans (hS_sum_ge.trans hv_ge)

/-- Group B bias lower bound (`main.tex:3614-3655`): for eigenvalues
`λ_j ≤ log_2 T / (8 η₁ T)`, the step-decay bias factor satisfies
`(1 / 2) * λ_j (w_{0,j} - w_{*,j})² ≤ b_j`. -/
theorem stepDecay_groupB_bias_lower {d : ℕ} {lam : Fin d → ℝ} {η₁ : ℝ}
    {m T B : ℕ} (w₀ w_star : Fin d → ℝ) {j : Fin d}
    (hη₁_pos : 0 < η₁) (hT : T = 2 ^ m) (hBm : B * m = T) (hB_ge : 16 ≤ B)
    (hlam_pos : 0 < lam j)
    (hjB : lam j ≤ Real.logb 2 (T : ℝ) / (8 * η₁ * (T : ℝ))) :
    (1 / 2 : ℝ) * (lam j * (w₀ j - w_star j) ^ 2) ≤
      lam j * (w₀ j - w_star j) ^ 2 *
        (∏ k ∈ Finset.Ico 0 (T + 1),
          (1 - geStepDecaySchedule η₁ B k * lam j)) ^ 2 := by
  obtain ⟨_, hB_pos⟩ := m_pos_of_mul_eq_pow hT hBm
  have hjB' : lam j ≤ 1 / (8 * η₁ * (B : ℝ)) := by
    rwa [← logb_div_eight_T_eq hη₁_pos.ne' hT hBm]
  have h8 : 8 * η₁ * lam j * (B : ℝ) ≤ 1 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * η₁ * (B : ℝ))] at hjB'
    linarith
  have hB16 : (16 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_ge
  let I := Finset.Ico 0 (T + 1)
  have ha0 : ∀ k ∈ I, 0 ≤ geStepDecaySchedule η₁ B k * lam j := fun k _ ↦
    mul_nonneg (geStepDecaySchedule_nonneg hη₁_pos.le B k) hlam_pos.le
  have ha1 : ∀ k ∈ I, 2 * (geStepDecaySchedule η₁ B k * lam j) ≤ 1 := by
    intro k _
    have hηk_le := geStepDecaySchedule_le hη₁_pos.le B k
    have hmul : 2 * (geStepDecaySchedule η₁ B k * lam j) ≤ 2 * (η₁ * lam j) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hηk_le hlam_pos.le) (by norm_num)
    have h1 : 2 * (η₁ * lam j) * (4 * (B : ℝ)) = 8 * η₁ * lam j * (B : ℝ) := by ring
    nlinarith
  have hweier := prod_one_sub_sq_ge_one_sub_two_sum I
    (fun k ↦ geStepDecaySchedule η₁ B k * lam j) ha0 ha1
  have hT_eq : T + 1 = 1 + B * m := by omega
  have hsum_le : ∑ k ∈ I, 2 * (geStepDecaySchedule η₁ B k * lam j) ≤ 1 / 2 := by
    have hsum_eq : ∑ k ∈ I, 2 * (geStepDecaySchedule η₁ B k * lam j) =
        2 * lam j * ∑ k ∈ Finset.Ico 0 (1 + B * m), geStepDecaySchedule η₁ B k := by
      dsimp only [I]
      rw [hT_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_eq]
    have hsched := sum_geStepDecaySchedule_Ico_zero_le hη₁_pos.le hB_pos (m := m)
    have hmul : 2 * lam j * ∑ k ∈ Finset.Ico 0 (1 + B * m), geStepDecaySchedule η₁ B k ≤
        2 * lam j * (2 * (B : ℝ) * η₁) :=
      mul_le_mul_of_nonneg_left hsched (by positivity)
    linarith
  have hprod_half : (1 / 2 : ℝ) ≤
      (∏ k ∈ I, (1 - geStepDecaySchedule η₁ B k * lam j)) ^ 2 := by
    linarith
  exact (mul_le_mul_of_nonneg_left hprod_half (mul_nonneg hlam_pos.le (sq_nonneg _))).trans_eq'
    (by ring)

end GroupAB

/-! ### Diagonal decomposition and `thm:step_lower_bound` -/

section StepLowerBound

private lemma expected_quadraticError_diagonal_eq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ) (b_samp : Ω → ℕ → Fin d → ℝ)
    {H : Matrix (Fin d) (Fin d) ℝ} {lam : Fin d → ℝ}
    (hH_diag : H = Matrix.diagonal lam) {b w_star : Fin d → ℝ} (hw : H *ᵥ w_star = b)
    (η : ℕ → ℝ) (w₀ : Fin d → ℝ) (σ : ℝ) (T : ℕ)
    (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P)
    (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
    (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i)
    (hvar : ∀ τ ≤ T, noiseCov P H b (fun ω ↦ H_samp ω τ) (fun ω ↦ b_samp ω τ)
      (fun ω ↦ sgdIterate (H_samp ω) (b_samp ω) η w₀ τ) = σ ^ 2 • H) :
    ∫ ω, (expectedQuadraticObj H b (sgdIterate (H_samp ω) (b_samp ω) η w₀ (T + 1)) -
        expectedQuadraticObj H b w_star) ∂P =
      (1 / 2 : ℝ) *
        (∑ j : Fin d, lam j * (w₀ j - w_star j) ^ 2 *
            (∏ k ∈ Finset.Ico 0 (T + 1), (1 - η k * lam j)) ^ 2 +
          σ ^ 2 * ∑ j : Fin d, lam j ^ 2 *
            ∑ τ ∈ Finset.range (T + 1), η τ ^ 2 *
              (∏ k ∈ Finset.Ico (τ + 1) (T + 1), (1 - η k * lam j)) ^ 2) := by
  subst hH_diag
  have hH : (Matrix.diagonal lam).IsHermitian := Matrix.isHermitian_diagonal lam
  have hsub (ω : Ω) :
      expectedQuadraticObj (Matrix.diagonal lam) b
          (sgdIterate (H_samp ω) (b_samp ω) η w₀ (T + 1)) -
        expectedQuadraticObj (Matrix.diagonal lam) b w_star =
      (1 / 2 : ℝ) *
        ((sgdIterate (H_samp ω) (b_samp ω) η w₀ (T + 1) - w_star) ⬝ᵥ
          (Matrix.diagonal lam *ᵥ
            (sgdIterate (H_samp ω) (b_samp ω) η w₀ (T + 1) - w_star))) :=
    expectedQuadraticObj_sub_eq hH hw _
  simp_rw [hsub, integral_const_mul]
  rw [expected_quadraticError_decomp P hH hw H_samp b_samp η w₀
    hindep hHm hbm hHL2 hbL2 hH_mean hb_mean T,
    quadForm_stepContraction_diagonal]
  congr 1
  congr 1
  have hnL2 := noiseVec_memLp_two P H_samp b_samp (Matrix.diagonal lam) b η w₀
    hindep hHm hbm hHL2 hbL2
  have hvar_term : ∀ τ ∈ Finset.range (T + 1),
      ∫ ω, (stepContraction (Matrix.diagonal lam) η (τ + 1) (T + 1) *ᵥ
          noiseVec (Matrix.diagonal lam) b (H_samp ω τ) (b_samp ω τ)
            (sgdIterate (H_samp ω) (b_samp ω) η w₀ τ)) ⬝ᵥ
        (Matrix.diagonal lam *ᵥ
          (stepContraction (Matrix.diagonal lam) η (τ + 1) (T + 1) *ᵥ
            noiseVec (Matrix.diagonal lam) b (H_samp ω τ) (b_samp ω τ)
              (sgdIterate (H_samp ω) (b_samp ω) η w₀ τ))) ∂P =
      σ ^ 2 * ∑ j : Fin d, lam j ^ 2 *
        (∏ k ∈ Finset.Ico (τ + 1) (T + 1), (1 - η k * lam j)) ^ 2 := by
    intro τ hτ
    have hτle : τ ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hτ)
    simp_rw [quadForm_stepContraction_diagonal]
    have hint : ∀ j : Fin d, Integrable (fun ω ↦
        lam j * noiseVec (Matrix.diagonal lam) b (H_samp ω τ) (b_samp ω τ)
            (sgdIterate (H_samp ω) (b_samp ω) η w₀ τ) j ^ 2 *
          (∏ k ∈ Finset.Ico (τ + 1) (T + 1), (1 - η k * lam j)) ^ 2) P := by
      intro j
      have hsq : Integrable (fun ω ↦
          noiseVec (Matrix.diagonal lam) b (H_samp ω τ) (b_samp ω τ)
            (sgdIterate (H_samp ω) (b_samp ω) η w₀ τ) j ^ 2) P :=
        (memLp_two_iff_integrable_sq (hnL2 τ j).aestronglyMeasurable).mp (hnL2 τ j)
      simpa [mul_assoc] using (hsq.const_mul (lam j)).mul_const _
    rw [integral_finset_sum' P Finset.univ _ fun j _ ↦ hint j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcov_jj : ∫ ω, noiseVec (Matrix.diagonal lam) b (H_samp ω τ) (b_samp ω τ)
          (sgdIterate (H_samp ω) (b_samp ω) η w₀ τ) j ^ 2 ∂P =
        σ ^ 2 * lam j := by
      have hmat := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M j j) (hvar τ hτle)
      simp only [noiseCov_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.diagonal_apply_eq, ← sq] at hmat
      exact hmat
    have hpull : ∫ ω, lam j *
          noiseVec (Matrix.diagonal lam) b (H_samp ω τ) (b_samp ω τ)
            (sgdIterate (H_samp ω) (b_samp ω) η w₀ τ) j ^ 2 *
          (∏ k ∈ Finset.Ico (τ + 1) (T + 1), (1 - η k * lam j)) ^ 2 ∂P =
        lam j * (∫ ω, noiseVec (Matrix.diagonal lam) b (H_samp ω τ) (b_samp ω τ)
            (sgdIterate (H_samp ω) (b_samp ω) η w₀ τ) j ^ 2 ∂P) *
          (∏ k ∈ Finset.Ico (τ + 1) (T + 1), (1 - η k * lam j)) ^ 2 := by
      rw [integral_mul_const, integral_const_mul]
    rw [hpull, hcov_jj]
    ring
  calc ∑ τ ∈ Finset.range (T + 1), η τ ^ 2 *
        ∫ ω, (stepContraction (Matrix.diagonal lam) η (τ + 1) (T + 1) *ᵥ
            noiseVec (Matrix.diagonal lam) b (H_samp ω τ) (b_samp ω τ)
              (sgdIterate (H_samp ω) (b_samp ω) η w₀ τ)) ⬝ᵥ
          (Matrix.diagonal lam *ᵥ
            (stepContraction (Matrix.diagonal lam) η (τ + 1) (T + 1) *ᵥ
              noiseVec (Matrix.diagonal lam) b (H_samp ω τ) (b_samp ω τ)
                (sgdIterate (H_samp ω) (b_samp ω) η w₀ τ))) ∂P
      = ∑ τ ∈ Finset.range (T + 1), η τ ^ 2 *
          (σ ^ 2 * ∑ j : Fin d, lam j ^ 2 *
            (∏ k ∈ Finset.Ico (τ + 1) (T + 1), (1 - η k * lam j)) ^ 2) :=
          Finset.sum_congr rfl fun τ hτ ↦ by rw [hvar_term τ hτ]
    _ = σ ^ 2 * ∑ j : Fin d, lam j ^ 2 * ∑ τ ∈ Finset.range (T + 1), η τ ^ 2 *
          (∏ k ∈ Finset.Ico (τ + 1) (T + 1), (1 - η k * lam j)) ^ 2 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring

/-- **Theorem (`thm:step_lower_bound`, `main.tex:700-706`, `3432-3718`)**:
Under a diagonal Hessian `H = Matrix.diagonal lam` with `0 < μ ≤ λ_j ≤ L`, `η₁ ≤ 1 / L`,
`T = 2^m`, `B * m = T`, `2^16 ≤ B`, exact noise covariance `noiseCov = σ² • H`, nonzero
initial bias `λ_j (w_{0,j} - w_{*,j})² ≠ 0`, and `(1 / 256) σ² / (λ_j (w_{0,j} - w_{*,j})²) ≤ B`,
step-decay SGD satisfies
`𝔼[f(w_{T+1}) - f(w_*)] ≥ d * (1 / 1024) * (σ² / T) * log_2 T`. -/
theorem stepDecay_lower_bound {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ) (b_samp : Ω → ℕ → Fin d → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ)
    (hH_diag : H = Matrix.diagonal lam) (b w₀ w_star : Fin d → ℝ)
    (μ L σ η₁ : ℝ) (m T B : ℕ)
    (hμ_pos : 0 < μ) (hlam : ∀ j, μ ≤ lam j ∧ lam j ≤ L) (hw : H *ᵥ w_star = b)
    (hη₁_pos : 0 < η₁) (hη₁_le : η₁ ≤ 1 / L)
    (hT : T = 2 ^ m) (hBm : B * m = T) (hB_ge : 2 ^ 16 ≤ B)
    (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P)
    (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
    (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i)
    (hvar : ∀ τ ≤ T, noiseCov P H b (fun ω ↦ H_samp ω τ) (fun ω ↦ b_samp ω τ)
      (fun ω ↦ sgdIterate (H_samp ω) (b_samp ω) (geStepDecaySchedule η₁ B) w₀ τ) =
      σ ^ 2 • H)
    (hbias : ∀ j, lam j * (w₀ j - w_star j) ^ 2 ≠ 0)
    (hB_bias : ∀ j,
      (1 / 256 : ℝ) * (σ ^ 2 / (lam j * (w₀ j - w_star j) ^ 2)) ≤ (B : ℝ)) :
    (d : ℝ) * (1 / 1024 : ℝ) * (σ ^ 2 / (T : ℝ)) * Real.logb 2 (T : ℝ) ≤
      ∫ ω, (expectedQuadraticObj H b
          (sgdIterate (H_samp ω) (b_samp ω) (geStepDecaySchedule η₁ B) w₀ (T + 1)) -
        expectedQuadraticObj H b w_star) ∂P := by
  classical
  let η := geStepDecaySchedule η₁ B
  rw [expected_quadraticError_diagonal_eq P H_samp b_samp hH_diag hw η w₀ σ T
    hindep hHm hbm hHL2 hbL2 hH_mean hb_mean hvar]
  let p : Fin d → Prop := fun j ↦ Real.logb 2 (T : ℝ) / (8 * η₁ * (T : ℝ)) < lam j
  let A := Finset.univ.filter p
  let Bset := Finset.univ.filter (fun j ↦ ¬ p j)
  let bj : Fin d → ℝ := fun j ↦
    lam j * (w₀ j - w_star j) ^ 2 * (∏ k ∈ Finset.Ico 0 (T + 1), (1 - η k * lam j)) ^ 2
  let vj : Fin d → ℝ := fun j ↦
    ∑ τ ∈ Finset.range (T + 1), η τ ^ 2 *
      (∏ k ∈ Finset.Ico (τ + 1) (T + 1), (1 - η k * lam j)) ^ 2
  have hlam_pos : ∀ j, 0 < lam j := fun j ↦ lt_of_lt_of_le hμ_pos (hlam j).1
  have hbj_nn : ∀ j, 0 ≤ bj j := fun j ↦
    mul_nonneg (mul_nonneg (hlam_pos j).le (sq_nonneg _)) (sq_nonneg _)
  have hvj_nn : ∀ j, 0 ≤ σ ^ 2 * (lam j ^ 2 * vj j) := fun j ↦
    mul_nonneg (sq_nonneg σ) (mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun τ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hB_sum : ∑ j ∈ Bset, bj j ≤ ∑ j : Fin d, bj j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦ hbj_nn j
  have hA_sum : ∑ j ∈ A, σ ^ 2 * lam j ^ 2 * vj j ≤
      σ ^ 2 * ∑ j : Fin d, lam j ^ 2 * vj j := by
    simp_rw [mul_assoc]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset p Finset.univ)
      fun j _ _ ↦ hvj_nn j
  obtain ⟨_, hB_pos⟩ := m_pos_of_mul_eq_pow hT hBm
  have hinvB := logb_div_T_eq_inv_B hT hBm
  let c : ℝ := (1 / 512 : ℝ) * (σ ^ 2 / (T : ℝ)) * Real.logb 2 (T : ℝ)
  have hB_each : ∀ j ∈ Bset, c ≤ bj j := by
    intro j hj
    have hnotp : lam j ≤ Real.logb 2 (T : ℝ) / (8 * η₁ * (T : ℝ)) := by
      simpa [Bset, p] using hj
    have hB16 : 16 ≤ B := le_trans (by norm_num) hB_ge
    have hgb := stepDecay_groupB_bias_lower w₀ w_star hη₁_pos hT hBm hB16 (hlam_pos j) hnotp
    have hbias_pos : 0 < lam j * (w₀ j - w_star j) ^ 2 :=
      lt_of_le_of_ne (mul_nonneg (hlam_pos j).le (sq_nonneg _)) (Ne.symm (hbias j))
    have hBb := hB_bias j
    have hstep1 : (1 / 256 : ℝ) * σ ^ 2 ≤ (B : ℝ) * (lam j * (w₀ j - w_star j) ^ 2) := by
      have h1 := mul_le_mul_of_nonneg_right hBb hbias_pos.le
      rw [mul_assoc, div_mul_cancel₀ _ hbias_pos.ne'] at h1
      linarith
    have hstep2 : (1 / 512 : ℝ) * (σ ^ 2 / (B : ℝ)) ≤
        (1 / 2 : ℝ) * (lam j * (w₀ j - w_star j) ^ 2) := by
      have hB_rpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
      rw [show (1 / 512 : ℝ) * (σ ^ 2 / (B : ℝ)) = ((1 / 256 : ℝ) * σ ^ 2) / (2 * (B : ℝ)) by
          ring,
        div_le_iff₀ (by positivity)]
      linarith
    have hc_eq : c = (1 / 512 : ℝ) * (σ ^ 2 / (B : ℝ)) := by
      calc c = (1 / 512 : ℝ) * σ ^ 2 * (Real.logb 2 (T : ℝ) / (T : ℝ)) := by
              dsimp only [c]; ring
        _ = (1 / 512 : ℝ) * (σ ^ 2 / (B : ℝ)) := by rw [hinvB]; ring
    linarith
  have hA_each : ∀ j ∈ A, c ≤ σ ^ 2 * lam j ^ 2 * vj j := by
    intro j hj
    have hp : Real.logb 2 (T : ℝ) / (8 * η₁ * (T : ℝ)) < lam j := by
      simpa [A, p] using hj
    have hga := stepDecay_groupA_variance_lower (hlam j).2 hη₁_pos hη₁_le hT hBm hB_ge hp
    have hmul := mul_le_mul_of_nonneg_left hga
      (show 0 ≤ σ ^ 2 * lam j ^ 2 by positivity)
    have hcancel : σ ^ 2 * lam j ^ 2 *
        ((1 / 512 : ℝ) * (Real.logb 2 (T : ℝ) / (T : ℝ)) * (lam j)⁻¹ ^ 2) = c := by
      have hne : lam j ≠ 0 := (hlam_pos j).ne'
      dsimp only [c]
      field_simp [hne]
    linarith
  have hB_total : (Bset.card : ℝ) * c ≤ ∑ j ∈ Bset, bj j := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum hB_each
  have hA_total : (A.card : ℝ) * c ≤ ∑ j ∈ A, σ ^ 2 * lam j ^ 2 * vj j := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum hA_each
  have hcard : A.card + Bset.card = d := by
    have hdisj : Disjoint A Bset := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁
    have hunion : A ∪ Bset = Finset.univ := by
      ext j
      simp [A, Bset, em]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hcard_r : (A.card : ℝ) + (Bset.card : ℝ) = (d : ℝ) := by exact_mod_cast hcard
  have hcomb : (d : ℝ) * c ≤ ∑ j : Fin d, bj j + σ ^ 2 * ∑ j : Fin d, lam j ^ 2 * vj j := by
    calc (d : ℝ) * c = (A.card : ℝ) * c + (Bset.card : ℝ) * c := by rw [← add_mul, hcard_r]
      _ ≤ ∑ j ∈ A, σ ^ 2 * lam j ^ 2 * vj j + ∑ j ∈ Bset, bj j := add_le_add hA_total hB_total
      _ ≤ σ ^ 2 * ∑ j : Fin d, lam j ^ 2 * vj j + ∑ j : Fin d, bj j := add_le_add hA_sum hB_sum
      _ = ∑ j : Fin d, bj j + σ ^ 2 * ∑ j : Fin d, lam j ^ 2 * vj j := add_comm _ _
  have hhalf := mul_le_mul_of_nonneg_left hcomb (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hlhs : (1 / 2 : ℝ) * ((d : ℝ) * c) =
      (d : ℝ) * (1 / 1024 : ℝ) * (σ ^ 2 / (T : ℝ)) * Real.logb 2 (T : ℝ) := by
    dsimp only [c]; ring
  have hrhs_eq : ∑ j : Fin d, lam j * (w₀ j - w_star j) ^ 2 *
        (∏ k ∈ Finset.Ico 0 (T + 1), (1 - η k * lam j)) ^ 2 +
      σ ^ 2 * ∑ j : Fin d, lam j ^ 2 *
        ∑ τ ∈ Finset.range (T + 1), η τ ^ 2 *
          (∏ k ∈ Finset.Ico (τ + 1) (T + 1), (1 - η k * lam j)) ^ 2 =
      ∑ j : Fin d, bj j + σ ^ 2 * ∑ j : Fin d, lam j ^ 2 * vj j := rfl
  linarith

/-- **Remark (`main.tex:3720-3722`)**: replacing the initial-bias assumptions `hbias` and
`hB_bias` with `1 / (8 η₁ μ) < B` puts every eigenvalue into Group A (`B = ∅`) and yields the
same `(d / 1024) * (σ² / T) * log_2 T` lower bound. -/
theorem stepDecay_lower_bound_remark {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ) (b_samp : Ω → ℕ → Fin d → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ)
    (hH_diag : H = Matrix.diagonal lam) (b w₀ w_star : Fin d → ℝ)
    (μ L σ η₁ : ℝ) (m T B : ℕ)
    (hμ_pos : 0 < μ) (hlam : ∀ j, μ ≤ lam j ∧ lam j ≤ L) (hw : H *ᵥ w_star = b)
    (hη₁_pos : 0 < η₁) (hη₁_le : η₁ ≤ 1 / L)
    (hT : T = 2 ^ m) (hBm : B * m = T) (hB_ge : 2 ^ 16 ≤ B)
    (hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P)
    (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
    (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i)
    (hvar : ∀ τ ≤ T, noiseCov P H b (fun ω ↦ H_samp ω τ) (fun ω ↦ b_samp ω τ)
      (fun ω ↦ sgdIterate (H_samp ω) (b_samp ω) (geStepDecaySchedule η₁ B) w₀ τ) =
      σ ^ 2 • H)
    (hB_rem : 1 / (8 * η₁ * μ) < (B : ℝ)) :
    (d : ℝ) * (1 / 1024 : ℝ) * (σ ^ 2 / (T : ℝ)) * Real.logb 2 (T : ℝ) ≤
      ∫ ω, (expectedQuadraticObj H b
          (sgdIterate (H_samp ω) (b_samp ω) (geStepDecaySchedule η₁ B) w₀ (T + 1)) -
        expectedQuadraticObj H b w_star) ∂P := by
  let η := geStepDecaySchedule η₁ B
  rw [expected_quadraticError_diagonal_eq P H_samp b_samp hH_diag hw η w₀ σ T
    hindep hHm hbm hHL2 hbL2 hH_mean hb_mean hvar]
  obtain ⟨_, hB_pos⟩ := m_pos_of_mul_eq_pow hT hBm
  have hB_rpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
  have hlam_pos : ∀ j, 0 < lam j := fun j ↦ lt_of_lt_of_le hμ_pos (hlam j).1
  have hbias_nn : 0 ≤ ∑ j : Fin d, lam j * (w₀ j - w_star j) ^ 2 *
      (∏ k ∈ Finset.Ico 0 (T + 1), (1 - η k * lam j)) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (hlam_pos j).le (sq_nonneg _)) (sq_nonneg _)
  have hthresh : Real.logb 2 (T : ℝ) / (8 * η₁ * (T : ℝ)) < μ := by
    rw [logb_div_eight_T_eq hη₁_pos.ne' hT hBm]
    rw [div_lt_iff₀ (by positivity)] at hB_rem ⊢
    linarith
  let c : ℝ := (1 / 512 : ℝ) * (σ ^ 2 / (T : ℝ)) * Real.logb 2 (T : ℝ)
  have hA_each : ∀ j : Fin d, c ≤ σ ^ 2 * (lam j ^ 2 *
      ∑ τ ∈ Finset.range (T + 1), η τ ^ 2 *
        (∏ k ∈ Finset.Ico (τ + 1) (T + 1), (1 - η k * lam j)) ^ 2) := by
    intro j
    have hp : Real.logb 2 (T : ℝ) / (8 * η₁ * (T : ℝ)) < lam j :=
      lt_of_lt_of_le hthresh (hlam j).1
    have hga := stepDecay_groupA_variance_lower (hlam j).2 hη₁_pos hη₁_le hT hBm hB_ge hp
    have hmul := mul_le_mul_of_nonneg_left hga
      (show 0 ≤ σ ^ 2 * lam j ^ 2 by positivity)
    have hcancel : σ ^ 2 * lam j ^ 2 *
        ((1 / 512 : ℝ) * (Real.logb 2 (T : ℝ) / (T : ℝ)) * (lam j)⁻¹ ^ 2) = c := by
      have hne : lam j ≠ 0 := (hlam_pos j).ne'
      dsimp only [c]
      field_simp [hne]
    linarith
  have hvar_sum : (d : ℝ) * c ≤ σ ^ 2 * ∑ j : Fin d, lam j ^ 2 *
      ∑ τ ∈ Finset.range (T + 1), η τ ^ 2 *
        (∏ k ∈ Finset.Ico (τ + 1) (T + 1), (1 - η k * lam j)) ^ 2 := by
    rw [Finset.mul_sum]
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hA_each j
    simpa [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
  have hhalf := mul_le_mul_of_nonneg_left (add_le_add hbias_nn hvar_sum)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hlhs : (1 / 2 : ℝ) * (0 + (d : ℝ) * c) =
      (d : ℝ) * (1 / 1024 : ℝ) * (σ ^ 2 / (T : ℝ)) * Real.logb 2 (T : ℝ) := by
    dsimp only [c]; ring
  linarith

end StepLowerBound

/-! ### Joint non-degenerate `2 × 2` Rademacher SGD witness -/

section Witness

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hmp : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : StronglyMeasurable g) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]

/-- Concrete `2 × 2` skewed-spectrum (`lam = ![1, 4]`, `σ = 1`, `m = 32`, `T = 2^32`,
`B = 2^27`, `η₁ = 1 / 4`, `w₀ = ![1, 1]`, `w_* = 0`, `b = 0`) Rademacher SGD space jointly
satisfying every hypothesis of `stepDecay_lower_bound` and `stepDecay_lower_bound_remark`,
together with the resulting excess-risk lower bound. -/
theorem stepDecay_lower_bound_witness :
    let Ω := ℕ → Fin 2 → ℝ
    let rad : Measure ℝ := bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩
    let P : Measure Ω := Measure.infinitePi fun _ ↦ Measure.pi fun _ ↦ rad
    let lam : Fin 2 → ℝ := ![1, 4]
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal lam
    let H_samp : Ω → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ _ ↦ H
    let b_samp : Ω → ℕ → Fin 2 → ℝ := fun ω τ j ↦ ![1, 2] j * ω τ j
    let b : Fin 2 → ℝ := 0
    let w₀ : Fin 2 → ℝ := ![1, 1]
    let w_star : Fin 2 → ℝ := 0
    let μ : ℝ := 1
    let L : ℝ := 4
    let σ : ℝ := 1
    let η₁ : ℝ := 1 / 4
    let m : ℕ := 32
    let T : ℕ := 2 ^ 32
    let B : ℕ := 2 ^ 27
    let η := geStepDecaySchedule η₁ B
    let w : Ω → ℕ → Fin 2 → ℝ := fun ω ↦ sgdIterate (H_samp ω) (b_samp ω) η w₀
    IsProbabilityMeasure P ∧
      H = Matrix.diagonal lam ∧
      0 < μ ∧
      (∀ j, μ ≤ lam j ∧ lam j ≤ L) ∧
      H *ᵥ w_star = b ∧
      0 < η₁ ∧ η₁ ≤ 1 / L ∧
      0 < m ∧ T = 2 ^ m ∧ B * m = T ∧ 2 ^ 16 ≤ B ∧
      iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P ∧
      (∀ t i j, Measurable (fun ω ↦ H_samp ω t i j)) ∧
      (∀ t i, Measurable (fun ω ↦ b_samp ω t i)) ∧
      (∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P) ∧
      (∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P) ∧
      (∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j) ∧
      (∀ t i, ∫ ω, b_samp ω t i ∂P = b i) ∧
      (∀ τ ≤ T, noiseCov P H b (fun ω ↦ H_samp ω τ) (fun ω ↦ b_samp ω τ)
        (fun ω ↦ w ω τ) = σ ^ 2 • H) ∧
      (∀ j, lam j * (w₀ j - w_star j) ^ 2 ≠ 0) ∧
      (∀ j, (1 / 256 : ℝ) * (σ ^ 2 / (lam j * (w₀ j - w_star j) ^ 2)) ≤ (B : ℝ)) ∧
      1 / (8 * η₁ * μ) < (B : ℝ) ∧
      (2 : ℝ) * (1 / 1024 : ℝ) * (σ ^ 2 / (T : ℝ)) * Real.logb 2 (T : ℝ) ≤
        ∫ ω, (expectedQuadraticObj H b (w ω (T + 1)) -
          expectedQuadraticObj H b w_star) ∂P := by
  intro Ω rad P lam H H_samp b_samp b w₀ w_star μ L σ η₁ m T B η w
  have hP : IsProbabilityMeasure P := inferInstance
  let p_half : unitInterval := ⟨1 / 2, by norm_num⟩
  have hrad_mean : ∫ x : ℝ, x ∂rad = 0 := by
    rw [show rad = bernoulliMeasure (1 : ℝ) (-1) p_half from rfl, integral_bernoulliMeasure]
    norm_num [p_half]
  have hrad_sq : ∫ x : ℝ, x ^ 2 ∂rad = 1 := by
    rw [show rad = bernoulliMeasure (1 : ℝ) (-1) p_half from rfl, integral_bernoulliMeasure]
    norm_num [p_half]
  have hrad_memLp : MemLp (id : ℝ → ℝ) 2 rad := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
    exact integrable_bernoulliMeasure (1 : ℝ) (-1) p_half (fun x ↦ x ^ 2)
  have hmp_coord : ∀ t (j : Fin 2), MeasurePreserving (fun ω : Ω ↦ ω t j) P rad :=
    fun t j ↦ (measurePreserving_eval (fun _ : Fin 2 ↦ rad) j).comp
      (_root_.measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Measure.pi fun _ : Fin 2 ↦ rad) t)
  have hindep : iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P := by
    have hmX : ∀ _t : ℕ, Measurable (fun x : Fin 2 → ℝ ↦
        (H, fun j ↦ (![1, 2] : Fin 2 → ℝ) j * x j)) :=
      fun _ ↦ measurable_const.prodMk
        (measurable_pi_iff.mpr fun j ↦ measurable_const.mul (measurable_pi_apply j))
    simpa [H_samp, b_samp] using
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ Measure.pi fun _ : Fin 2 ↦ rad) hmX
  have hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j) :=
    fun _ _ _ ↦ measurable_const
  have hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i) :=
    fun t i ↦ measurable_const.mul ((measurable_pi_apply i).comp (measurable_pi_apply t))
  have hHL2 : ∀ t i j, MemLp (fun ω ↦ H_samp ω t i j) 2 P :=
    fun _ _ _ ↦ memLp_const _
  have hbL2 : ∀ t i, MemLp (fun ω ↦ b_samp ω t i) 2 P := fun t i ↦
    (hrad_memLp.comp_measurePreserving (hmp_coord t i)).const_mul _
  have hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j := fun _ i j ↦ by
    simp [H_samp]
  have hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i := fun t i ↦ by
    change ∫ ω, (![1, 2] : Fin 2 → ℝ) i * ω t i ∂P = 0
    rw [integral_const_mul]
    have hint : ∫ ω : Ω, ω t i ∂P = ∫ x : ℝ, x ∂rad :=
      integral_comp_measurePreserving (hmp_coord t i) (g := id) stronglyMeasurable_id
    rw [hint, hrad_mean, mul_zero]
  have hlam_bnd : ∀ j : Fin 2, μ ≤ lam j ∧ lam j ≤ L := by
    intro j
    fin_cases j <;> norm_num [μ, L, lam]
  have hw_eq : H *ᵥ w_star = b := by simp [w_star, b]
  have hbias_ne : ∀ j : Fin 2, lam j * (w₀ j - w_star j) ^ 2 ≠ 0 := by
    intro j
    fin_cases j <;> norm_num [lam, w₀, w_star]
  have hB_bias : ∀ j : Fin 2,
      (1 / 256 : ℝ) * (σ ^ 2 / (lam j * (w₀ j - w_star j) ^ 2)) ≤ (B : ℝ) := by
    intro j
    fin_cases j <;> norm_num [lam, w₀, w_star, σ, B]
  have hvar : ∀ τ ≤ T, noiseCov P H b (fun ω ↦ H_samp ω τ) (fun ω ↦ b_samp ω τ)
      (fun ω ↦ w ω τ) = σ ^ 2 • H := by
    intro τ _
    ext i j
    have hnv : ∀ ω, noiseVec H b (H_samp ω τ) (b_samp ω τ) (w ω τ) = b_samp ω τ := by
      intro ω
      ext k
      simp [H_samp, b]
    simp only [noiseCov_apply, hnv, Matrix.smul_apply, smul_eq_mul, σ, one_pow, one_mul]
    by_cases hij : i = j
    · subst hij
      have hsq : ∫ ω, b_samp ω τ i * b_samp ω τ i ∂P =
          (![1, 2] i) ^ 2 * ∫ ω : Ω, (ω τ i) ^ 2 ∂P := by
        rw [show (fun ω : Ω ↦ b_samp ω τ i * b_samp ω τ i) =
            fun ω ↦ (![1, 2] i) ^ 2 * (ω τ i) ^ 2 from funext fun ω ↦ by
              simp only [b_samp]; ring,
          integral_const_mul]
      have hint_sq : ∫ ω : Ω, (ω τ i) ^ 2 ∂P = ∫ x : ℝ, x ^ 2 ∂rad :=
        integral_comp_measurePreserving (hmp_coord τ i) (g := fun x : ℝ ↦ x ^ 2)
          (continuous_pow 2).stronglyMeasurable
      rw [hsq, hint_sq, hrad_sq, mul_one]
      have hlam_sq : (![1, 2] i) ^ 2 = H i i := by
        fin_cases i <;> norm_num [H, lam]
      exact hlam_sq
    · have hprod : ∫ ω, b_samp ω τ i * b_samp ω τ j ∂P =
          (![1, 2] i * ![1, 2] j) * ∫ ω : Ω, ω τ i * ω τ j ∂P := by
        rw [show (fun ω : Ω ↦ b_samp ω τ i * b_samp ω τ j) =
            fun ω ↦ (![1, 2] i * ![1, 2] j) * (ω τ i * ω τ j) from funext fun ω ↦ by
              simp only [b_samp]; ring,
          integral_const_mul]
      have hmp_tau : MeasurePreserving (fun ω : Ω ↦ ω τ) P (Measure.pi fun _ : Fin 2 ↦ rad) :=
        _root_.measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Measure.pi fun _ : Fin 2 ↦ rad) τ
      have hint_pi : ∫ ω : Ω, ω τ i * ω τ j ∂P =
          ∫ v : Fin 2 → ℝ, v i * v j ∂(Measure.pi fun _ : Fin 2 ↦ rad) :=
        integral_comp_measurePreserving hmp_tau (g := fun v : Fin 2 → ℝ ↦ v i * v j)
          ((continuous_apply i).mul (continuous_apply j)).stronglyMeasurable
      have hind_pi : iIndepFun (fun k (v : Fin 2 → ℝ) ↦ v k)
          (Measure.pi fun _ : Fin 2 ↦ rad) :=
        iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
      have hij_ind : (fun v : Fin 2 → ℝ ↦ v i) ⟂ᵢ[Measure.pi fun _ : Fin 2 ↦ rad]
          (fun v : Fin 2 → ℝ ↦ v j) := hind_pi.indepFun hij
      have hint_ind := hij_ind.integral_fun_mul_eq_mul_integral
        (measurable_pi_apply i).aestronglyMeasurable
        (measurable_pi_apply j).aestronglyMeasurable
      have hcoord_mean : ∀ k : Fin 2,
          ∫ v : Fin 2 → ℝ, v k ∂(Measure.pi fun _ : Fin 2 ↦ rad) = 0 := fun k ↦ by
        have hmp_k : MeasurePreserving (fun v : Fin 2 → ℝ ↦ v k)
            (Measure.pi fun _ : Fin 2 ↦ rad) rad :=
          measurePreserving_eval (fun _ : Fin 2 ↦ rad) k
        simpa [id] using
          (integral_comp_measurePreserving hmp_k (g := id) stronglyMeasurable_id).trans hrad_mean
      rw [hprod, hint_pi, hint_ind, hcoord_mean i, zero_mul, mul_zero]
      simp [H, Matrix.diagonal_apply_ne _ hij]
  have hlower := stepDecay_lower_bound P H_samp b_samp H lam rfl b w₀ w_star μ L σ η₁ m T B
    (by norm_num [μ]) hlam_bnd hw_eq (by norm_num [η₁]) (by norm_num [η₁, L])
    rfl (by norm_num [B, m, T]) (by norm_num [B])
    hindep hHm hbm hHL2 hbL2 hH_mean hb_mean hvar hbias_ne hB_bias
  exact ⟨hP, rfl, by norm_num [μ], hlam_bnd, hw_eq, by norm_num [η₁], by norm_num [η₁, L],
    by norm_num [m], rfl, by norm_num [B, m, T], by norm_num [B],
    hindep, hHm, hbm, hHL2, hbL2, hH_mean, hb_mean, hvar, hbias_ne, hB_bias,
    by norm_num [η₁, μ, B], hlower⟩

end Witness

end Papers.arxiv_2110_14109
