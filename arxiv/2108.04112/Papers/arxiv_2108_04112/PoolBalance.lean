module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04112.MatchingTrace

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Compartment Pool Concentration and Stopped Directional Score Bounds

This module formalizes the supermartingale pool-balance potential `compPot`, bad-pool tail bound
`prob_hasBadPool_le`, and stopped directional score bound `prob_stoppedScore_ge_le` along
`sequentialMatchingTracePMF` for *Giant component in the configuration model under geometric
constraints* (`arXiv:2108.04112`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_04112.cosh2`, `Papers.arxiv_2108_04112.sinh2`,
  `Papers.arxiv_2108_04112.compPot`, `Papers.arxiv_2108_04112.compPot_le_two_mul_card_exp`
- `Papers.arxiv_2108_04112.BadPool`, `Papers.arxiv_2108_04112.HasBadPool`,
  `Papers.arxiv_2108_04112.prob_hasBadPool_le`
- `Papers.arxiv_2108_04112.stoppedScore`, `Papers.arxiv_2108_04112.prob_stoppedScore_ge_le`,
  `Papers.arxiv_2108_04112.stoppedScore_ge_of_not_hasBadPool`

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Section 4, supporting Sections 4.1–4.4).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_04112

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset NNReal Sym2

/-! ### 1. Hyperbolic potential helpers and pool-balance potential -/

/-- Twice the hyperbolic cosine `exp (α * t) + exp (-α * t)`. -/
noncomputable def cosh2 (α t : ℝ) : ℝ := Real.exp (α * t) + Real.exp (-α * t)

/-- Definitional equation for `cosh2`. -/
theorem cosh2_def (α t : ℝ) : cosh2 α t = Real.exp (α * t) + Real.exp (-α * t) := by rfl

/-- Twice the hyperbolic sine `exp (α * t) - exp (-α * t)`. -/
noncomputable def sinh2 (α t : ℝ) : ℝ := Real.exp (α * t) - Real.exp (-α * t)

/-- Definitional equation for `sinh2`. -/
theorem sinh2_def (α t : ℝ) : sinh2 α t = Real.exp (α * t) - Real.exp (-α * t) := by rfl

/-- Nonnegativity of `cosh2 α t`. -/
theorem cosh2_nonneg (α t : ℝ) : 0 ≤ cosh2 α t := by rw [cosh2_def]; positivity

private lemma abs_sinh2_le_cosh2 (α t : ℝ) : |sinh2 α t| ≤ cosh2 α t := by
  rw [sinh2_def, cosh2_def, abs_le]
  constructor <;> linarith [(Real.exp_pos (α * t)).le, (Real.exp_pos (-α * t)).le]

private lemma sinh2_neg (α t : ℝ) : sinh2 α (-t) = -sinh2 α t := by
  rw [sinh2_def, sinh2_def, neg_mul_neg, mul_neg, neg_mul]; ring

private lemma sinh2_monotone {α : ℝ} (hα : 0 ≤ α) : Monotone (sinh2 α) := fun x y hxy ↦
  sub_le_sub (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hα))
    (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hxy hα]))

private lemma sinh2_mul_nonneg {α : ℝ} (hα : 0 ≤ α) (t : ℝ) : 0 ≤ sinh2 α t * t := by
  have h0 : sinh2 α 0 = 0 := by simp [sinh2_def]
  rcases le_total 0 t with ht | ht
  · exact mul_nonneg (h0 ▸ sinh2_monotone hα ht) ht
  · exact mul_nonneg_of_nonpos_of_nonpos ((sinh2_monotone hα ht).trans_eq h0) ht

private lemma sinh2_add_mul_add_nonneg {α : ℝ} (hα : 0 ≤ α) (x y : ℝ) :
    0 ≤ (sinh2 α x + sinh2 α y) * (x + y) := by
  rcases le_total 0 (x + y) with hxy | hxy
  · have hmon := sinh2_monotone hα (by linarith : -y ≤ x); rw [sinh2_neg] at hmon
    exact mul_nonneg (by linarith) hxy
  · have hmon := sinh2_monotone hα (by linarith : x ≤ -y); rw [sinh2_neg] at hmon
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hxy

private lemma cosh2_add_le {α t δ : ℝ} (hδ : |α * δ| ≤ 1) :
    cosh2 α (t + δ) ≤ cosh2 α t + α * δ * sinh2 α t + α ^ 2 * δ ^ 2 * cosh2 α t := by
  have h1 := exp_le_one_add_add_sq' hδ
  have h2 := exp_le_one_add_add_sq' (show |-(α * δ)| ≤ 1 by rwa [abs_neg])
  rw [cosh2_def, show Real.exp (α * (t + δ)) = Real.exp (α * t) * Real.exp (α * δ) by
      rw [mul_add, Real.exp_add],
    show Real.exp (-α * (t + δ)) = Real.exp (-α * t) * Real.exp (-(α * δ)) by
      rw [show -α * (t + δ) = -α * t + -(α * δ) by ring, Real.exp_add],
    cosh2_def, sinh2_def]
  nlinarith [(Real.exp_pos (α * t)).le, (Real.exp_pos (-α * t)).le]

/-- Exponential compartment-pool deviation potential `∑ c, cosh2 α (poolCount U c - #U / k^d)`. -/
noncomputable def compPot {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (α : ℝ) (U : Finset (SimpleGraph.HalfEdge deg)) : ℝ :=
  ∑ c : CompartmentIdx d k, cosh2 α ((poolCount U c : ℝ) - (#U : ℝ) / ((k ^ d : ℕ) : ℝ))

/-- Definitional equation for `compPot`. -/
theorem compPot_def {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (α : ℝ) (U : Finset (SimpleGraph.HalfEdge deg)) :
    compPot α U =
      ∑ c : CompartmentIdx d k, cosh2 α ((poolCount U c : ℝ) - (#U : ℝ) / ((k ^ d : ℕ) : ℝ)) := by
  rfl

/-- Initial/uniform upper bound on `compPot α U` when every compartment pool deviates from
`#U / k^d` by at most `M`. -/
theorem compPot_le_two_mul_card_exp {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {α M : ℝ} (hα : 0 ≤ α)
    (U : Finset (SimpleGraph.HalfEdge deg))
    (hdev : ∀ c : CompartmentIdx d k,
      |(poolCount U c : ℝ) - (#U : ℝ) / ((k ^ d : ℕ) : ℝ)| ≤ M) :
    compPot α U ≤ 2 * ((k ^ d : ℕ) : ℝ) * Real.exp (α * M) := by
  rw [compPot_def]
  calc _ ≤ ∑ _c : CompartmentIdx d k, 2 * Real.exp (α * M) :=
        Finset.sum_le_sum fun c _ ↦ by
          rw [cosh2_def]; have hc := abs_le.mp (hdev c)
          have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc.2 hα)
          have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le.mpr hc.1) hα)
          rw [mul_neg, ← neg_mul] at h2; linarith
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, card_compartmentIdx, nsmul_eq_mul]; ring

private lemma sum_torusBall_symm_eq {d k : ℕ} [NeZero k]
    (f : CompartmentIdx d k → CompartmentIdx d k → ℝ) :
    ∑ c : CompartmentIdx d k, ∑ r ∈ ProbabilityTheory.torusBall c 1, f c r =
      ∑ r : CompartmentIdx d k, ∑ c ∈ ProbabilityTheory.torusBall r 1, f c r := by
  have hball : ∀ c : CompartmentIdx d k, ProbabilityTheory.torusBall c 1 =
      Finset.univ.filter (AreAllowedCompartments c) := fun c ↦ by ext r; simp
  simp_rw [hball, Finset.sum_filter]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by
    simp_rw [areAllowedCompartments_comm]

private lemma compPot_coercive_le {d k : ℕ} [NeZero k] (hk : 3 ≤ k) {α : ℝ} (hα : 0 ≤ α)
    (Δ : CompartmentIdx d k → ℝ) : 2 * ∑ c : CompartmentIdx d k, sinh2 α (Δ c) * Δ c ≤
      ∑ c : CompartmentIdx d k, sinh2 α (Δ c) *
        ((2 * (d : ℝ) + 1) * Δ c + ∑ r ∈ ProbabilityTheory.torusBall c 1, Δ r) := by
  have h1 : ∑ c : CompartmentIdx d k, ∑ r ∈ ProbabilityTheory.torusBall c 1,
        (sinh2 α (Δ c) + sinh2 α (Δ r)) * (Δ c + Δ r) =
      ∑ c : CompartmentIdx d k, ∑ r ∈ ProbabilityTheory.torusBall c 1,
          (sinh2 α (Δ c) * Δ c + sinh2 α (Δ c) * Δ r) +
        ∑ c : CompartmentIdx d k, ∑ r ∈ ProbabilityTheory.torusBall c 1,
          (sinh2 α (Δ r) * Δ r + sinh2 α (Δ r) * Δ c) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  have hsym := sum_torusBall_symm_eq
    (fun c r : CompartmentIdx d k ↦ sinh2 α (Δ r) * Δ r + sinh2 α (Δ r) * Δ c)
  have hdouble : ∑ c : CompartmentIdx d k, ∑ r ∈ ProbabilityTheory.torusBall c 1,
        (sinh2 α (Δ c) + sinh2 α (Δ r)) * (Δ c + Δ r) =
      2 * ∑ c : CompartmentIdx d k, sinh2 α (Δ c) *
        ((2 * (d : ℝ) + 1) * Δ c + ∑ r ∈ ProbabilityTheory.torusBall c 1, Δ r) := by
    rw [h1, hsym, ← two_mul]; congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hcard : (#(ProbabilityTheory.torusBall c 1) : ℝ) = 2 * (d : ℝ) + 1 := by
      exact_mod_cast torusBall_one_card_eq hk c
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]; ring
  have hdiag : 4 * ∑ c : CompartmentIdx d k, sinh2 α (Δ c) * Δ c ≤
      ∑ c : CompartmentIdx d k, ∑ r ∈ ProbabilityTheory.torusBall c 1,
        (sinh2 α (Δ c) + sinh2 α (Δ r)) * (Δ c + Δ r) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun c _ ↦ ?_
    exact (Finset.single_le_sum (fun r _ ↦ sinh2_add_mul_add_nonneg hα (Δ c) (Δ r))
      (mem_torusBall_one_iff_areAllowedCompartments.mpr (areAllowedCompartments_refl c))).trans_eq'
      (by ring)
  linarith

private lemma compPot_step_sq_bound {d k m : ℕ} [NeZero k] (hk : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (U : Finset (SimpleGraph.HalfEdge deg)) {M0 : ℝ}
    (hu4 : 4 ≤ (#U : ℝ) / ((k ^ d : ℕ) : ℝ))
    (hW_low : ((k ^ d : ℕ) : ℝ) * (2 * (d : ℝ) + 1) *
      ((#U : ℝ) / ((k ^ d : ℕ) : ℝ)) ^ 2 / 8 ≤ (#(allowedPairFinset U) : ℝ))
    (hdev : ∀ c : CompartmentIdx d k, |(poolCount U c : ℝ) - (#U : ℝ) / ((k ^ d : ℕ) : ℝ)| ≤ M0)
    (hM0_u4 : M0 ≤ ((#U : ℝ) / ((k ^ d : ℕ) : ℝ)) / 4) (c : CompartmentIdx d k) :
    ∑ e ∈ allowedPairFinset U, (2 / ((k ^ d : ℕ) : ℝ) - (pairCompCount e c : ℝ)) ^ 2 ≤
      (29 / ((k ^ d : ℕ) : ℝ)) * (#(allowedPairFinset U) : ℝ) := by
  let K : ℝ := ((k ^ d : ℕ) : ℝ); let B : ℝ := 2 * (d : ℝ) + 1
  let ubar : ℝ := (#U : ℝ) / K; let W : ℝ := (#(allowedPairFinset U) : ℝ)
  have hK1 : 1 ≤ K := by simp only [K]; exact_mod_cast Nat.succ_le_of_lt (pow_pos (NeZero.pos k) d)
  have hK_pos : 0 < K := by linarith
  have hpt : ∀ e ∈ allowedPairFinset U, (2 / K - (pairCompCount e c : ℝ)) ^ 2 ≤
      4 / K ^ 2 + 2 * (pairCompCount e c : ℝ) := fun e _ ↦ by
    have hp : (pairCompCount e c : ℝ) ≤ 2 := by
      induction e using Sym2.ind with | _ a b =>
        rw [pairCompCount_mk]; push_cast; split_ifs <;> norm_num
    have hp0 : 0 ≤ (pairCompCount e c : ℝ) := Nat.cast_nonneg _
    nlinarith [show (pairCompCount e c : ℝ) ^ 2 ≤ 2 * (pairCompCount e c : ℝ) by nlinarith,
      show 0 ≤ 4 / K * (pairCompCount e c : ℝ) by positivity,
      show (2 / K - (pairCompCount e c : ℝ)) ^ 2 =
        4 / K ^ 2 - 4 / K * (pairCompCount e c : ℝ) + (pairCompCount e c : ℝ) ^ 2 by ring]
  have hcard : (#(ProbabilityTheory.torusBall c 1) : ℝ) = B := by
    simp only [B]; exact_mod_cast torusBall_one_card_eq hk c
  have hball_le : (∑ r ∈ ProbabilityTheory.torusBall c 1, (poolCount U r : ℝ)) - 1 ≤
      (5 / 4 : ℝ) * B * ubar := by
    have : ∑ r ∈ ProbabilityTheory.torusBall c 1, (poolCount U r : ℝ) ≤ (5 / 4 : ℝ) * B * ubar :=
      (Finset.sum_le_sum (g := fun _ ↦ (5 / 4 : ℝ) * ubar)
        fun r _ ↦ by linarith [(abs_le.mp (hdev r)).2]).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring)
    linarith
  have hpc_le : ∑ e ∈ allowedPairFinset U, (pairCompCount e c : ℝ) ≤
      (25 / 16 : ℝ) * B * ubar ^ 2 := by
    rw [sum_pairCompCount_allowedPairFinset U c]
    have hle := Finset.single_le_sum (f := fun r ↦ (poolCount U r : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _)
      (mem_torusBall_one_iff_areAllowedCompartments.mpr (areAllowedCompartments_refl c))
    have h0 : 1 ≤ (poolCount U c : ℝ) := by linarith [(abs_le.mp (hdev c)).1, hu4, hM0_u4]
    have hc_le : (poolCount U c : ℝ) ≤ 5 / 4 * ubar := by linarith [(abs_le.mp (hdev c)).2]
    nlinarith [mul_le_mul hc_le hball_le (by linarith) (by positivity)]
  have hBu2 : B * ubar ^ 2 ≤ 8 * W / K := by rw [le_div_iff₀ hK_pos]; linarith
  have hK2 : 4 / K ^ 2 ≤ 4 / K :=
    div_le_div_of_nonneg_left (by norm_num) hK_pos (le_self_pow₀ hK1 (by decide))
  calc _ ≤ ∑ e ∈ allowedPairFinset U, (4 / K ^ 2 + 2 * (pairCompCount e c : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = 4 / K ^ 2 * W + 2 * ∑ e ∈ allowedPairFinset U, (pairCompCount e c : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
    _ ≤ 4 / K * W + 2 * ((25 / 16 : ℝ) * (8 * W / K)) := by nlinarith
    _ = (29 / K) * W := by ring

private lemma compPot_step_drift_bound {d k m : ℕ} [NeZero k] (hk : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (U : Finset (SimpleGraph.HalfEdge deg))
    {α M0 uMin : ℝ} (hα0 : 0 < α) (hu_min_pos : 0 < uMin)
    (hu_ge : uMin ≤ (#U : ℝ) / ((k ^ d : ℕ) : ℝ))
    (hu4 : 4 ≤ (#U : ℝ) / ((k ^ d : ℕ) : ℝ)) (hM0_pos : 0 < M0)
    (hM0 : (2 * (d : ℝ) + 1) * M0 ≤ ((#U : ℝ) / ((k ^ d : ℕ) : ℝ)) / 4)
    (hW_low : ((k ^ d : ℕ) : ℝ) * (2 * (d : ℝ) + 1) *
      ((#U : ℝ) / ((k ^ d : ℕ) : ℝ)) ^ 2 / 8 ≤ (#(allowedPairFinset U) : ℝ))
    (hdev : ∀ c : CompartmentIdx d k,
      |(poolCount U c : ℝ) - (#U : ℝ) / ((k ^ d : ℕ) : ℝ)| ≤ M0) :
    let K : ℝ := ((k ^ d : ℕ) : ℝ)
    let Δ : CompartmentIdx d k → ℝ := fun c ↦ (poolCount U c : ℝ) - (#U : ℝ) / K
    ∑ c : CompartmentIdx d k, sinh2 α (Δ c) *
        ∑ e ∈ allowedPairFinset U, (2 / K - (pairCompCount e c : ℝ)) ≤
      (8 / K) * (M0 / uMin) ^ 2 * (#(allowedPairFinset U) : ℝ) * compPot α U := by
  intro K Δ; let B : ℝ := 2 * (d : ℝ) + 1; let ubar : ℝ := (#U : ℝ) / K
  let W : ℝ := (#(allowedPairFinset U) : ℝ)
  let S_ball : CompartmentIdx d k → ℝ := fun c ↦ ∑ r ∈ ProbabilityTheory.torusBall c 1, Δ r
  have hK_pos : 0 < K := Nat.cast_pos.mpr (pow_pos (NeZero.pos k) d)
  have hcardB : ∀ c : CompartmentIdx d k, (#(ProbabilityTheory.torusBall c 1) : ℝ) = B :=
    fun c ↦ by simp only [B]; exact_mod_cast torusBall_one_card_eq hk c
  have hsum_Δ : ∑ c : CompartmentIdx d k, Δ c = 0 := by
    simp only [Δ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      card_compartmentIdx, nsmul_eq_mul]
    rw [(by exact_mod_cast sum_poolCount U : ∑ c : CompartmentIdx d k, (poolCount U c : ℝ) = #U)]
    change (#U : ℝ) - K * ((#U : ℝ) / K) = 0; field_simp [hK_pos.ne']; ring
  let D_comp : CompartmentIdx d k → ℝ := fun c ↦
    (poolCount U c : ℝ) * ((∑ r ∈ ProbabilityTheory.torusBall c 1, (poolCount U r : ℝ)) - 1)
  have hD_expand : ∀ c : CompartmentIdx d k, D_comp c = ubar * (B * ubar - 1) +
      (B * ubar - 1) * Δ c + ubar * S_ball c + Δ c * S_ball c := fun c ↦ by
    have hball : ∑ r ∈ ProbabilityTheory.torusBall c 1, (poolCount U r : ℝ) =
        B * ubar + S_ball c := by
      simp_rw [show ∀ r, (poolCount U r : ℝ) = ubar + Δ r from fun r ↦ by simp [Δ, ubar],
        Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcardB c]; rfl
    simp only [D_comp]; rw [show (poolCount U c : ℝ) = ubar + Δ c by simp [Δ, ubar], hball]; ring
  have hsum_ball_Δ : ∑ c : CompartmentIdx d k, S_ball c = 0 := by
    change ∑ c : CompartmentIdx d k, ∑ r ∈ ProbabilityTheory.torusBall c 1, Δ r = 0
    rw [sum_torusBall_symm_eq (fun _ r ↦ Δ r)]
    simp_rw [Finset.sum_const, nsmul_eq_mul, hcardB, ← Finset.mul_sum, hsum_Δ, mul_zero]
  let Q : ℝ := (1 / K) * ∑ c' : CompartmentIdx d k, Δ c' * S_ball c'
  have hW_expand : 2 * W / K = ubar * (B * ubar - 1) + Q := by
    have h2W : 2 * W = ∑ c' : CompartmentIdx d k, D_comp c' := two_mul_card_allowedPairFinset U
    simp_rw [hD_expand, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      card_compartmentIdx, nsmul_eq_mul, ← Finset.mul_sum, hsum_Δ, mul_zero, add_zero,
      hsum_ball_Δ, mul_zero, add_zero] at h2W
    rw [h2W]; simp only [Q]
    change (K * (ubar * (B * ubar - 1)) + ∑ c', Δ c' * S_ball c') / K = _; field_simp [hK_pos.ne']
  have hsum_δ : ∀ c : CompartmentIdx d k,
      ∑ e ∈ allowedPairFinset U, (2 / K - (pairCompCount e c : ℝ)) =
        -ubar * (B * Δ c + S_ball c) + Δ c - Δ c * S_ball c + Q := fun c ↦ by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      sum_pairCompCount_allowedPairFinset]
    change W * (2 / K) - D_comp c = _
    rw [show W * (2 / K) = 2 * W / K by ring, hW_expand, hD_expand c]; ring
  have hball_M0 : ∀ c : CompartmentIdx d k, |S_ball c| ≤ B * M0 := fun c ↦
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ ↦ hdev r).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, hcardB c]))
  have hsplit : ∑ c : CompartmentIdx d k, sinh2 α (Δ c) *
        ∑ e ∈ allowedPairFinset U, (2 / K - (pairCompCount e c : ℝ)) =
      -ubar * ∑ c : CompartmentIdx d k, sinh2 α (Δ c) * (B * Δ c + S_ball c) +
        ∑ c : CompartmentIdx d k, sinh2 α (Δ c) * Δ c -
        ∑ c : CompartmentIdx d k, (sinh2 α (Δ c) * Δ c) * S_ball c +
        (∑ c : CompartmentIdx d k, sinh2 α (Δ c)) * Q := by
    rw [Finset.sum_congr rfl fun c _ ↦ show sinh2 α (Δ c) *
        ∑ e ∈ allowedPairFinset U, (2 / K - (pairCompCount e c : ℝ)) =
      -(ubar * (sinh2 α (Δ c) * (B * Δ c + S_ball c))) + sinh2 α (Δ c) * Δ c -
        (sinh2 α (Δ c) * Δ c) * S_ball c + sinh2 α (Δ c) * Q by rw [hsum_δ c]; ring]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul]; ring
  have hneg_damp : -ubar * ∑ c : CompartmentIdx d k, sinh2 α (Δ c) * (B * Δ c + S_ball c) +
      ∑ c : CompartmentIdx d k, sinh2 α (Δ c) * Δ c -
      ∑ c : CompartmentIdx d k, (sinh2 α (Δ c) * Δ c) * S_ball c ≤ 0 := by
    have h1 : -ubar * ∑ c : CompartmentIdx d k, sinh2 α (Δ c) * (B * Δ c + S_ball c) ≤
        -(2 * ubar) * ∑ c : CompartmentIdx d k, sinh2 α (Δ c) * Δ c := by
      have hm : _ ≤ ubar * ∑ c : CompartmentIdx d k, sinh2 α (Δ c) * (B * Δ c + S_ball c) :=
        mul_le_mul_of_nonneg_left (compPot_coercive_le hk hα0.le Δ) (show 0 ≤ ubar by positivity)
      linarith
    have h2 : -(∑ c : CompartmentIdx d k, (sinh2 α (Δ c) * Δ c) * S_ball c) ≤
        B * M0 * ∑ c : CompartmentIdx d k, sinh2 α (Δ c) * Δ c := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun c _ ↦ ?_
      have hs0 := sinh2_mul_nonneg hα0.le (Δ c); nlinarith [(abs_le.mp (hball_M0 c)).1]
    have hsum_nn : 0 ≤ ∑ c : CompartmentIdx d k, sinh2 α (Δ c) * Δ c :=
      Finset.sum_nonneg fun c _ ↦ sinh2_mul_nonneg hα0.le (Δ c)
    nlinarith [show -2 * ubar + 1 + B * M0 ≤ 0 by linarith [hM0, hu4]]
  have hS_abs : |∑ c : CompartmentIdx d k, sinh2 α (Δ c)| ≤ compPot α U :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ abs_sinh2_le_cosh2 α _)
  have hQ_abs : |Q| ≤ B * M0 ^ 2 := by
    simp only [Q]; rw [abs_mul, abs_of_pos (by positivity)]; calc
      _ ≤ (1 / K) * ∑ c' : CompartmentIdx d k, |Δ c' * S_ball c'| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / K) * ∑ _c' : CompartmentIdx d k, M0 * (B * M0) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c' _ ↦ by
            rw [abs_mul]; exact mul_le_mul (hdev c') (hball_M0 c') (abs_nonneg _) hM0_pos.le)
            (by positivity)
      _ = B * M0 ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, card_compartmentIdx, nsmul_eq_mul]
          change (1 / K) * (K * (M0 * (B * M0))) = _; field_simp [hK_pos.ne']
  have hcomp_nn : 0 ≤ compPot α U := Finset.sum_nonneg fun c _ ↦ cosh2_nonneg α (Δ c)
  have hBM_le : B * M0 ^ 2 ≤ (8 / K) * (M0 / uMin) ^ 2 * W := by
    have hu_sq : uMin ^ 2 ≤ ubar ^ 2 := by nlinarith [hu_ge, hu_min_pos]
    have h1 : B * uMin ^ 2 ≤ 8 * W / K := by
      rw [le_div_iff₀ hK_pos]
      linarith [mul_le_mul_of_nonneg_left hu_sq (show 0 ≤ K * B by positivity)]
    exact ((mul_le_mul_of_nonneg_right h1 (sq_nonneg (M0 / uMin))).trans_eq'
      (by field_simp [hu_min_pos.ne'])).trans_eq (by ring)
  have hprod_le : (∑ c : CompartmentIdx d k, sinh2 α (Δ c)) * Q ≤
      (8 / K) * (M0 / uMin) ^ 2 * W * compPot α U :=
    (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
      ((mul_le_mul hS_abs hQ_abs (abs_nonneg _) hcomp_nn).trans
        (mul_le_mul_of_nonneg_left hBM_le hcomp_nn)).trans_eq (by ring)
  linarith

private lemma compPot_step_le {d k m : ℕ} [NeZero k] (hk : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (U : Finset (SimpleGraph.HalfEdge deg))
    {α M0 uMin : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 2)
    (hu_min_pos : 0 < uMin) (hu_ge : uMin ≤ (#U : ℝ) / ((k ^ d : ℕ) : ℝ))
    (hu4 : 4 ≤ (#U : ℝ) / ((k ^ d : ℕ) : ℝ)) (hM0_pos : 0 < M0)
    (hM0 : (2 * (d : ℝ) + 1) * M0 ≤ ((#U : ℝ) / ((k ^ d : ℕ) : ℝ)) / 4)
    (hdev : ∀ c : CompartmentIdx d k, |(poolCount U c : ℝ) - (#U : ℝ) / ((k ^ d : ℕ) : ℝ)| ≤ M0) :
    ∑ e ∈ allowedPairFinset U, compPot α (U.filter (· ∉ e)) ≤ (#(allowedPairFinset U) : ℝ) *
      Real.exp ((8 * α * (M0 / uMin) ^ 2 + 29 * α ^ 2) / ((k ^ d : ℕ) : ℝ)) * compPot α U := by
  let K : ℝ := ((k ^ d : ℕ) : ℝ); let ubar : ℝ := (#U : ℝ) / K
  let Δ : CompartmentIdx d k → ℝ := fun c ↦ (poolCount U c : ℝ) - ubar
  let W : ℝ := (#(allowedPairFinset U) : ℝ)
  let δ : CompartmentIdx d k → Sym2 (SimpleGraph.HalfEdge deg) → ℝ :=
    fun c e ↦ 2 / K - (pairCompCount e c : ℝ)
  have hK1 : 1 ≤ K := by simp only [K]; exact_mod_cast Nat.succ_le_of_lt (pow_pos (NeZero.pos k) d)
  have hM0_u4 : M0 ≤ ubar / 4 :=
    (le_mul_of_one_le_left hM0_pos.le (by linarith [show (0 : ℝ) ≤ d by positivity])).trans hM0
  obtain ⟨hW_low, hW_ne⟩ := allowedPairFinset_lower_bound hk U M0 hu4 hM0_u4 hdev
  have hW_pos : 0 < W := Nat.cast_pos.mpr (Finset.card_pos.mpr hW_ne)
  have hstep_pt : ∀ e ∈ allowedPairFinset U, ∀ c : CompartmentIdx d k,
      cosh2 α ((poolCount (U.filter (· ∉ e)) c : ℝ) - (#(U.filter (· ∉ e)) : ℝ) / K) ≤
        cosh2 α (Δ c) + α * δ c e * sinh2 α (Δ c) + α ^ 2 * δ c e ^ 2 * cosh2 α (Δ c) := by
    intro e he c
    have h1 : (poolCount (U.filter (· ∉ e)) c : ℝ) =
        (poolCount U c : ℝ) - (pairCompCount e c : ℝ) :=
      eq_sub_of_add_eq (by exact_mod_cast (poolCount_eq_add_pairCompCount he c).symm)
    have h2 : (#(U.filter (· ∉ e)) : ℝ) = (#U : ℝ) - 2 :=
      eq_sub_of_add_eq (by exact_mod_cast card_filter_notMem_eq_sub_two he)
    rw [show (poolCount (U.filter (· ∉ e)) c : ℝ) - (#(U.filter (· ∉ e)) : ℝ) / K =
      Δ c + δ c e by rw [h1, h2]; simp only [Δ, ubar, δ]; ring]
    have hp : (pairCompCount e c : ℝ) ≤ 2 := by
      induction e using Sym2.ind with | _ a b =>
        rw [pairCompCount_mk]; push_cast; split_ifs <;> norm_num
    have hδ_abs : |δ c e| ≤ 2 := by
      rw [abs_le]; have h2K : 2 / K ≤ 2 := div_le_self (by norm_num) hK1
      have : 0 ≤ (pairCompCount e c : ℝ) := Nat.cast_nonneg _; have : 0 ≤ 2 / K := by positivity
      constructor <;> simp only [δ] <;> linarith
    exact cosh2_add_le (by rw [abs_mul, abs_of_pos hα0]; nlinarith [abs_le.mp hδ_abs])
  have hsum_step : ∑ e ∈ allowedPairFinset U, compPot α (U.filter (· ∉ e)) ≤ W * compPot α U +
      α * ∑ c : CompartmentIdx d k, sinh2 α (Δ c) * ∑ e ∈ allowedPairFinset U, δ c e +
      α ^ 2 * ∑ c : CompartmentIdx d k, cosh2 α (Δ c) * ∑ e ∈ allowedPairFinset U, δ c e ^ 2 := by
    calc _ ≤ ∑ e ∈ allowedPairFinset U, ∑ c : CompartmentIdx d k, (cosh2 α (Δ c) +
            α * δ c e * sinh2 α (Δ c) + α ^ 2 * δ c e ^ 2 * cosh2 α (Δ c)) :=
          Finset.sum_le_sum fun e he ↦ Finset.sum_le_sum fun c _ ↦ hstep_pt e he c
      _ = ∑ c : CompartmentIdx d k, ∑ e ∈ allowedPairFinset U, (cosh2 α (Δ c) +
            α * δ c e * sinh2 α (Δ c) + α ^ 2 * δ c e ^ 2 * cosh2 α (Δ c)) := Finset.sum_comm
      _ = _ := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, compPot_def]
          simp_rw [show ∀ c e, α * δ c e * sinh2 α (Δ c) =
            α * (sinh2 α (Δ c) * δ c e) from fun _ _ ↦ by ring]
          simp_rw [show ∀ c e, α ^ 2 * δ c e ^ 2 * cosh2 α (Δ c) =
            α ^ 2 * (cosh2 α (Δ c) * δ c e ^ 2) from fun _ _ ↦ by ring]
          simp_rw [← Finset.mul_sum]; ring
  have hdrift' : α * ∑ c : CompartmentIdx d k, sinh2 α (Δ c) *
      ∑ e ∈ allowedPairFinset U, δ c e ≤ (8 * α * (M0 / uMin) ^ 2 / K) * W * compPot α U := by
    have h0 := compPot_step_drift_bound hk U hα0 hu_min_pos hu_ge hu4 hM0_pos hM0 hW_low hdev
    dsimp only at h0; exact (mul_le_mul_of_nonneg_left h0 hα0.le).trans_eq (by ring)
  have hsq_term :
      α ^ 2 * ∑ c : CompartmentIdx d k, cosh2 α (Δ c) * ∑ e ∈ allowedPairFinset U, δ c e ^ 2 ≤
        (29 * α ^ 2 / K) * W * compPot α U := by
    have hsum_le : ∑ c : CompartmentIdx d k, cosh2 α (Δ c) * ∑ e ∈ allowedPairFinset U, δ c e ^ 2 ≤
        (29 / K) * W * compPot α U := calc
      _ ≤ ∑ c : CompartmentIdx d k, cosh2 α (Δ c) * ((29 / K) * W) :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
            (compPot_step_sq_bound hk U hu4 hW_low hdev hM0_u4 c) (cosh2_nonneg α _)
      _ = _ := by rw [← Finset.sum_mul, compPot_def]; ring
    exact (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg α)).trans_eq (by ring)
  have hcomp_nn : 0 ≤ compPot α U := Finset.sum_nonneg fun c _ ↦ cosh2_nonneg α (Δ c)
  have hexp := Real.add_one_le_exp ((8 * α * (M0 / uMin) ^ 2 + 29 * α ^ 2) / K)
  have hlin : W * compPot α U + (8 * α * (M0 / uMin) ^ 2 / K) * W * compPot α U +
      (29 * α ^ 2 / K) * W * compPot α U =
      W * (1 + (8 * α * (M0 / uMin) ^ 2 + 29 * α ^ 2) / K) * compPot α U := by ring
  exact (show ∑ e ∈ allowedPairFinset U, compPot α (U.filter (· ∉ e)) ≤
    W * (1 + (8 * α * (M0 / uMin) ^ 2 + 29 * α ^ 2) / K) * compPot α U by linarith).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hW_pos.le) hcomp_nn)

/-! ### 2. Bad-pool events and stopped directional-balance scores -/

/-- Sequence of remaining half-edge pools visited along matching trace `L` starting from `U`. -/
def poolsAlong {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} :
    Finset (SimpleGraph.HalfEdge deg) → List (Sym2 (SimpleGraph.HalfEdge deg)) →
      List (Finset (SimpleGraph.HalfEdge deg))
  | U, [] => [U]
  | U, e :: L => U :: poolsAlong (U.filter (· ∉ e)) L

/-- Every pool visited along `poolsAlong U L` has cardinality at most `#U`. -/
theorem mem_poolsAlong_card_le {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} :
    ∀ (L : List (Sym2 (SimpleGraph.HalfEdge deg))) (U V : Finset (SimpleGraph.HalfEdge deg)),
      V ∈ poolsAlong U L → #V ≤ #U := by
  intro L; induction L with
  | nil => intro U V hV; simp only [poolsAlong, List.mem_singleton] at hV; subst hV; exact le_rfl
  | cons e L ih =>
    intro U V hV; simp only [poolsAlong, List.mem_cons] at hV
    rcases hV with rfl | hV'
    · exact le_rfl
    · exact (ih _ _ hV').trans (Finset.card_filter_le _ _)

/-- Pool `U` is `(mCut, M0)`-bad if `#U ≥ mCut` and some compartment deviates by `> M0`. -/
def BadPool {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (mCut : ℕ) (M0 : ℝ) (U : Finset (SimpleGraph.HalfEdge deg)) : Prop :=
  mCut ≤ #U ∧ ∃ c : CompartmentIdx d k,
    M0 < |(poolCount U c : ℝ) - (#U : ℝ) / ((k ^ d : ℕ) : ℝ)|

/-- Definitional equation for `BadPool`. -/
theorem badPool_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (mCut : ℕ) (M0 : ℝ) (U : Finset (SimpleGraph.HalfEdge deg)) :
    BadPool mCut M0 U = (mCut ≤ #U ∧ ∃ c : CompartmentIdx d k,
      M0 < |(poolCount U c : ℝ) - (#U : ℝ) / ((k ^ d : ℕ) : ℝ)|) := by rfl

/-- Trace `L` encounters an `(mCut, M0)`-bad pool starting from `U`. -/
def HasBadPool {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (mCut : ℕ) (M0 : ℝ) (U : Finset (SimpleGraph.HalfEdge deg))
    (L : List (Sym2 (SimpleGraph.HalfEdge deg))) : Prop :=
  ∃ V ∈ poolsAlong U L, BadPool mCut M0 V

/-- Definitional equation for `HasBadPool`. -/
theorem hasBadPool_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (mCut : ℕ) (M0 : ℝ) (U : Finset (SimpleGraph.HalfEdge deg))
    (L : List (Sym2 (SimpleGraph.HalfEdge deg))) :
    HasBadPool mCut M0 U L = ∃ V ∈ poolsAlong U L, BadPool mCut M0 V := by rfl

/-- Step decomposition of `HasBadPool` on `e :: L`. -/
theorem hasBadPool_cons {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    {mCut : ℕ} {M0 : ℝ} {U : Finset (SimpleGraph.HalfEdge deg)}
    {e : Sym2 (SimpleGraph.HalfEdge deg)} {L : List (Sym2 (SimpleGraph.HalfEdge deg))} :
    HasBadPool mCut M0 U (e :: L) ↔
      BadPool mCut M0 U ∨ HasBadPool mCut M0 (U.filter (· ∉ e)) L := by
  simp only [HasBadPool, poolsAlong, List.mem_cons, exists_eq_or_imp]

/-- Exponential upper bound on the probability that `sequentialMatchingTracePMF U` encounters
an `(mCut, M0)`-bad pool. -/
theorem prob_hasBadPool_le {d k m : ℕ} [NeZero k] (hk : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} {mCut : ℕ} {α M0 uMin : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hu_min_pos : 0 < uMin)
    (hu_cut : ∀ U : Finset (SimpleGraph.HalfEdge deg), mCut ≤ #U →
      uMin ≤ (#U : ℝ) / ((k ^ d : ℕ) : ℝ) ∧ 4 ≤ (#U : ℝ) / ((k ^ d : ℕ) : ℝ) ∧
        (2 * (d : ℝ) + 1) * M0 ≤ ((#U : ℝ) / ((k ^ d : ℕ) : ℝ)) / 4)
    (hM0_pos : 0 < M0) :
    let γ : ℝ := (4 * α * (M0 / uMin) ^ 2 + (29 / 2) * α ^ 2) / ((k ^ d : ℕ) : ℝ)
    ∀ (n : ℕ) (U : Finset (SimpleGraph.HalfEdge deg)), #U = n →
      (sequentialMatchingTracePMF U).toMeasure.real {L | HasBadPool mCut M0 U L} ≤
        compPot α U * Real.exp (γ * (#U : ℝ) - α * M0) := by
  intro γ n; have hγ_nn : 0 ≤ γ := by positivity
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hcard; by_cases hcut : #U < mCut
    · rw [le_antisymm ((trace_pmf_measureReal_mono_support (sequentialMatchingTracePMF U)
          (B := (∅ : Set _)) fun L _ hL ↦ by
            rcases hL with ⟨V, hVU, hmV, _⟩
            have := mem_poolsAlong_card_le L U V hVU; omega).trans (by simp)) measureReal_nonneg]
      exact mul_nonneg (Finset.sum_nonneg fun c _ ↦ cosh2_nonneg α _) (Real.exp_pos _).le
    have hcut_ge : mCut ≤ #U := not_lt.mp hcut
    by_cases hbad : BadPool mCut M0 U
    · rcases hbad.2 with ⟨c, hc⟩
      have hcosh : Real.exp (α * M0) ≤ compPot α U := by
        rw [compPot_def]
        refine le_trans ?_ (Finset.single_le_sum (f := fun r ↦
          cosh2 α ((poolCount U r : ℝ) - (#U : ℝ) / ((k ^ d : ℕ) : ℝ)))
          (fun _ _ ↦ cosh2_nonneg α _) (Finset.mem_univ c))
        rw [cosh2_def]; rcases lt_abs.mp hc with _ | _
        · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_add_of_nonneg_right (by positivity))
        · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_add_of_nonneg_left (by positivity))
      calc _ ≤ (1 : ℝ) := trace_pmf_measureReal_le_one _ _
        _ = Real.exp (α * M0) * Real.exp (-α * M0) := by rw [← Real.exp_add]; simp
        _ ≤ compPot α U * Real.exp (γ * (#U : ℝ) - α * M0) :=
            mul_le_mul hcosh (Real.exp_le_exp.mpr
              (by nlinarith [show 0 ≤ γ * (#U : ℝ) by positivity])) (Real.exp_pos _).le
              (Finset.sum_nonneg fun r _ ↦ cosh2_nonneg α _)
    · obtain ⟨hu_ge, hu4, hM0⟩ := hu_cut U hcut_ge
      have hdev : ∀ c : CompartmentIdx d k,
          |(poolCount U c : ℝ) - (#U : ℝ) / ((k ^ d : ℕ) : ℝ)| ≤ M0 := fun c ↦ by
        by_contra hlt; push Not at hlt; exact hbad ⟨hcut_ge, c, hlt⟩
      have hM0_u4 : M0 ≤ ((#U : ℝ) / ((k ^ d : ℕ) : ℝ)) / 4 :=
        (le_mul_of_one_le_left hM0_pos.le (by linarith [show (0 : ℝ) ≤ d by positivity])).trans hM0
      obtain ⟨_, hne⟩ := allowedPairFinset_lower_bound hk U M0 hu4 hM0_u4 hdev
      have hW_pos : (0 : ℝ) < (#(allowedPairFinset U) : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
      rw [sequentialMatchingTracePMF_real_of_nonempty hne]
      have hterm : ∀ e ∈ allowedPairFinset U,
          (sequentialMatchingTracePMF (U.filter (· ∉ e))).toMeasure.real
              ((fun L ↦ e :: L) ⁻¹' {L | HasBadPool mCut M0 U L}) ≤
            compPot α (U.filter (· ∉ e)) * Real.exp (γ * ((#U : ℝ) - 2) - α * M0) := fun e he ↦ by
        have heq_card : (#(U.filter (· ∉ e)) : ℝ) = (#U : ℝ) - 2 :=
          eq_sub_of_add_eq (by exact_mod_cast card_filter_notMem_eq_sub_two he)
        rw [show (fun L ↦ e :: L) ⁻¹' {L | HasBadPool mCut M0 U L} =
          {L | HasBadPool mCut M0 (U.filter (· ∉ e)) L} from by
            ext L; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hasBadPool_cons, hbad, false_or]]
        exact (ih #(U.filter (· ∉ e)) (hcard ▸ card_filter_notMem_lt_of_mem_allowedPairFinset he)
          _ rfl).trans_eq (by rw [heq_card])
      have hstep := compPot_step_le hk U hα0 hα1 hu_min_pos hu_ge hu4 hM0_pos hM0 hdev
      rw [show (8 * α * (M0 / uMin) ^ 2 + 29 * α ^ 2) / ((k ^ d : ℕ) : ℝ) = 2 * γ by
        simp only [γ]; ring] at hstep
      calc _ ≤ (#(allowedPairFinset U) : ℝ)⁻¹ * ∑ e ∈ allowedPairFinset U,
              compPot α (U.filter (· ∉ e)) * Real.exp (γ * ((#U : ℝ) - 2) - α * M0) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = ((#(allowedPairFinset U) : ℝ)⁻¹ * ∑ e ∈ allowedPairFinset U,
              compPot α (U.filter (· ∉ e))) * Real.exp (γ * ((#U : ℝ) - 2) - α * M0) := by
            rw [← Finset.sum_mul]; ring
        _ ≤ (Real.exp (2 * γ) * compPot α U) * Real.exp (γ * ((#U : ℝ) - 2) - α * M0) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            rw [inv_mul_le_iff₀ hW_pos]; exact hstep.trans_eq (by ring)
        _ = compPot α U * Real.exp (γ * (#U : ℝ) - α * M0) := by
            rw [mul_comm (Real.exp (2 * γ)), mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma stoppedScore_step_exp_le {d k m : ℕ} [NeZero k] (hk : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} (U : Finset (SimpleGraph.HalfEdge deg))
    {i j : CompartmentIdx d k} (hij : AreAllowedCompartments i j)
    {θ β M0 : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hβ_gap : 4 * β ≤ θ / (4 * (2 * (d : ℝ) + 1))) (hM0_pos : 0 < M0)
    (h2M0 : 2 * M0 + 1 ≤ (θ / 4) * ((#U : ℝ) / ((k ^ d : ℕ) : ℝ)))
    (hdev : ∀ c : CompartmentIdx d k,
      |(poolCount U c : ℝ) - (#U : ℝ) / ((k ^ d : ℕ) : ℝ)| ≤ M0) :
    let p0 : ℝ := (1 - θ / 2) / (2 * (d : ℝ) + 1)
    ∑ e ∈ allowedPairFinset U,
        Real.exp (β * (p0 * (pairCompCount e i : ℝ) - (pairDirCount e i j : ℝ))) ≤
      (#(allowedPairFinset U) : ℝ) := by
  intro p0; let B : ℝ := 2 * (d : ℝ) + 1; let ubar : ℝ := (#U : ℝ) / ((k ^ d : ℕ) : ℝ)
  have hB1 : 1 ≤ B := by simp only [B]; linarith [show (0 : ℝ) ≤ d by positivity]
  have hp0_pos : 0 < p0 := div_pos (by linarith [hθ.2]) (by linarith)
  have hp0_le1 : p0 ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [hθ.1])
  have hpt : ∀ e ∈ allowedPairFinset U,
      Real.exp (β * (p0 * (pairCompCount e i : ℝ) - (pairDirCount e i j : ℝ))) ≤
        1 + β * (p0 * (pairCompCount e i : ℝ) - (pairDirCount e i j : ℝ)) +
          4 * β ^ 2 * (pairCompCount e i : ℝ) := by
    intro e _; let Y : ℝ := p0 * (pairCompCount e i : ℝ) - (pairDirCount e i j : ℝ)
    have hY_sq : Y ^ 2 ≤ 4 * (pairCompCount e i : ℝ) := by
      induction e using Sym2.ind with | _ a b =>
        simp only [Y, pairCompCount_mk, pairDirCount_mk]
        by_cases ha : a.1.1 = i <;> by_cases hb : b.1.1 = i <;>
          simp only [ha, hb, ↓reduceIte, false_and, true_and] <;>
          [skip; skip; skip; simp] <;> (push_cast; split_ifs <;> nlinarith)
    have hY_abs : |Y| ≤ 2 := abs_le.mpr <| by
      induction e using Sym2.ind with | _ a b =>
        simp only [Y, pairCompCount_mk, pairDirCount_mk]; push_cast
        split_ifs <;> constructor <;> nlinarith
    have hβY : |β * Y| ≤ 1 := by rw [abs_mul, abs_of_pos hβ0]; nlinarith
    have hexp := exp_le_one_add_add_sq' hβY; nlinarith [sq_nonneg β]
  have hSi_le : ∑ e ∈ allowedPairFinset U, (pairCompCount e i : ℝ) ≤
      (poolCount U i : ℝ) * B * (ubar + M0) := by
    rw [sum_pairCompCount_allowedPairFinset U i]
    have hcard : (#(ProbabilityTheory.torusBall i 1) : ℝ) = B := by
      simp only [B]; exact_mod_cast torusBall_one_card_eq hk i
    have hball : ∑ r ∈ ProbabilityTheory.torusBall i 1, (poolCount U r : ℝ) ≤ B * (ubar + M0) :=
      (Finset.sum_le_sum (g := fun _ ↦ ubar + M0)
        fun r _ ↦ by linarith [(abs_le.mp (hdev r)).2]).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, hcard])
    have hpi : (0 : ℝ) ≤ (poolCount U i : ℝ) := Nat.cast_nonneg _; nlinarith
  have hSij_ge : (poolCount U i : ℝ) * (ubar - M0 - 1) ≤
      ∑ e ∈ allowedPairFinset U, (pairDirCount e i j : ℝ) := by
    rw [sum_pairDirCount_allowedPairFinset U hij]; split_ifs
    · exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hdev i)).1]) (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hdev j)).1]) (Nat.cast_nonneg _)
  have hgap : (p0 + 4 * β) * B * (ubar + M0) ≤ ubar - M0 - 1 := by
    have hBne : B ≠ 0 := by linarith
    have hpB : p0 * B = 1 - θ / 2 := by simp only [p0, B]; field_simp [hBne]
    have hβB : 4 * β * B ≤ θ / 4 := by
      have := mul_le_mul_of_nonneg_right hβ_gap (show 0 ≤ B by linarith)
      rwa [show θ / (4 * B) * B = θ / 4 by field_simp [hBne]] at this
    have hu_nn : 0 ≤ ubar + M0 := by
      have : 0 ≤ (poolCount U i : ℝ) := Nat.cast_nonneg _; linarith [(abs_le.mp (hdev i)).2]
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : (p0 + 4 * β) * B ≤ 1 - θ / 4) hu_nn,
      hθ.1, hM0_pos, h2M0]
  have hdrift : (p0 + 4 * β) * ∑ e ∈ allowedPairFinset U, (pairCompCount e i : ℝ) ≤
      ∑ e ∈ allowedPairFinset U, (pairDirCount e i j : ℝ) :=
    (mul_le_mul_of_nonneg_left hSi_le (by positivity)).trans <|
      ((mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg _)).trans hSij_ge).trans_eq' (by ring)
  calc _ ≤ ∑ e ∈ allowedPairFinset U, (1 + β * (p0 * (pairCompCount e i : ℝ) -
          (pairDirCount e i j : ℝ)) + 4 * β ^ 2 * (pairCompCount e i : ℝ)) := Finset.sum_le_sum hpt
    _ = (#(allowedPairFinset U) : ℝ) + β * ((p0 + 4 * β) *
          ∑ e ∈ allowedPairFinset U, (pairCompCount e i : ℝ) -
            ∑ e ∈ allowedPairFinset U, (pairDirCount e i j : ℝ)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one, ← Finset.mul_sum]; ring
    _ ≤ (#(allowedPairFinset U) : ℝ) := by nlinarith

/-- Stopped directional stub-balance supermartingale score accumulated before `#U < mCut` or a
bad pool is encountered. -/
noncomputable def stoppedScore {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} (mCut : ℕ) (M0 p0 : ℝ) (i j : CompartmentIdx d k) :
    Finset (SimpleGraph.HalfEdge deg) → List (Sym2 (SimpleGraph.HalfEdge deg)) → ℝ
  | _, [] => 0
  | U, e :: L => @ite ℝ (¬ mCut ≤ #U ∨ BadPool mCut M0 U) (Classical.propDecidable _) 0
      ((p0 * (pairCompCount e i : ℝ) - (pairDirCount e i j : ℝ)) +
        stoppedScore mCut M0 p0 i j (U.filter (· ∉ e)) L)

/-- Base equation for `stoppedScore` on the empty trace. -/
theorem stoppedScore_nil {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (mCut : ℕ) (M0 p0 : ℝ) (i j : CompartmentIdx d k) (U : Finset (SimpleGraph.HalfEdge deg)) :
    stoppedScore mCut M0 p0 i j U [] = 0 := by rfl

/-- Step equation for `stoppedScore` on `e :: L`. -/
theorem stoppedScore_cons {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (mCut : ℕ) (M0 p0 : ℝ) (i j : CompartmentIdx d k) (U : Finset (SimpleGraph.HalfEdge deg))
    (e : Sym2 (SimpleGraph.HalfEdge deg)) (L : List (Sym2 (SimpleGraph.HalfEdge deg))) :
    stoppedScore mCut M0 p0 i j U (e :: L) =
      @ite ℝ (¬ mCut ≤ #U ∨ BadPool mCut M0 U) (Classical.propDecidable _) 0
        ((p0 * (pairCompCount e i : ℝ) - (pairDirCount e i j : ℝ)) +
          stoppedScore mCut M0 p0 i j (U.filter (· ∉ e)) L) := by rfl

private lemma stoppedScore_eq_zero_of_lt {d k m : ℕ}
    {deg : CompartmentVertex d k m → ℕ} {mCut : ℕ} {M0 p0 : ℝ} {i j : CompartmentIdx d k}
    {U : Finset (SimpleGraph.HalfEdge deg)} (hcut : #U < mCut)
    (L : List (Sym2 (SimpleGraph.HalfEdge deg))) : stoppedScore mCut M0 p0 i j U L = 0 := by
  cases L with
  | nil => simp [stoppedScore_nil]
  | cons e L' =>
    simp only [stoppedScore_cons]; split_ifs with h
    · rfl
    · exact absurd (Or.inl (not_le.mpr hcut)) h

/-- Exponential tail bound on `stoppedScore mCut M0 p0 i j U L` under
`sequentialMatchingTracePMF U`. -/
theorem prob_stoppedScore_ge_le {d k m : ℕ} [NeZero k] (hk : 3 ≤ k)
    {deg : CompartmentVertex d k m → ℕ} {mCut : ℕ} {θ β M0 : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hβ_gap : 4 * β ≤ θ / (4 * (2 * (d : ℝ) + 1))) (hM0_pos : 0 < M0)
    (hu_cut : ∀ U : Finset (SimpleGraph.HalfEdge deg), mCut ≤ #U →
      2 * M0 + 1 ≤ (θ / 4) * ((#U : ℝ) / ((k ^ d : ℕ) : ℝ)) ∧
        4 ≤ (#U : ℝ) / ((k ^ d : ℕ) : ℝ) ∧ M0 ≤ ((#U : ℝ) / ((k ^ d : ℕ) : ℝ)) / 4)
    {i j : CompartmentIdx d k} (hij : AreAllowedCompartments i j) :
    let p0 : ℝ := (1 - θ / 2) / (2 * (d : ℝ) + 1)
    ∀ (n : ℕ) (U : Finset (SimpleGraph.HalfEdge deg)), #U = n → ∀ t : ℝ,
      (sequentialMatchingTracePMF U).toMeasure.real {L | t ≤ stoppedScore mCut M0 p0 i j U L} ≤
        Real.exp (-β * t) := by
  intro p0 n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hcard t; by_cases ht : t ≤ 0
    · exact (trace_pmf_measureReal_le_one _ _).trans (Real.one_le_exp (by nlinarith))
    have ht_pos : 0 < t := lt_of_not_ge ht
    by_cases hstop : ¬ mCut ≤ #U ∨ BadPool mCut M0 U
    · have hzero : (sequentialMatchingTracePMF U).toMeasure.real
          {L | t ≤ stoppedScore mCut M0 p0 i j U L} = 0 :=
        le_antisymm ((trace_pmf_measureReal_mono_support (sequentialMatchingTracePMF U)
          (B := (∅ : Set _)) fun L _ hL ↦ by
            cases L with
            | nil => simp only [Set.mem_ofPred_eq, stoppedScore_nil] at hL; linarith
            | cons e L' =>
              simp only [Set.mem_ofPred_eq, stoppedScore_cons] at hL; split_ifs at hL; linarith
          ).trans (by simp)) measureReal_nonneg
      rw [hzero]; exact (Real.exp_pos _).le
    have hstop' := hstop; rw [not_or, not_not] at hstop'
    obtain ⟨hcut_ge, hnotbad⟩ := hstop'
    have hdev : ∀ c : CompartmentIdx d k,
        |(poolCount U c : ℝ) - (#U : ℝ) / ((k ^ d : ℕ) : ℝ)| ≤ M0 := fun c ↦ by
      by_contra hlt; push Not at hlt; exact hnotbad ⟨hcut_ge, c, hlt⟩
    obtain ⟨h2M0, hu4, hM0⟩ := hu_cut U hcut_ge
    obtain ⟨_, hne⟩ := allowedPairFinset_lower_bound hk U M0 hu4 hM0 hdev
    have hW_pos : (0 : ℝ) < (#(allowedPairFinset U) : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    rw [sequentialMatchingTracePMF_real_of_nonempty hne]
    let Y : Sym2 (SimpleGraph.HalfEdge deg) → ℝ :=
      fun e ↦ p0 * (pairCompCount e i : ℝ) - (pairDirCount e i j : ℝ)
    have hterm : ∀ e ∈ allowedPairFinset U,
        (sequentialMatchingTracePMF (U.filter (· ∉ e))).toMeasure.real
            ((fun L ↦ e :: L) ⁻¹' {L | t ≤ stoppedScore mCut M0 p0 i j U L}) ≤
          Real.exp (-β * t) * Real.exp (β * Y e) := fun e he ↦ by
      rw [show (fun L ↦ e :: L) ⁻¹' {L | t ≤ stoppedScore mCut M0 p0 i j U L} =
        {L | t - Y e ≤ stoppedScore mCut M0 p0 i j (U.filter (· ∉ e)) L} from by
          ext L; simp only [Set.mem_preimage, Set.mem_ofPred_eq, stoppedScore_cons]; split_ifs
          simp only [Y]; constructor <;> intro hh <;> linarith]
      exact (ih #(U.filter (· ∉ e)) (hcard ▸ card_filter_notMem_lt_of_mem_allowedPairFinset he)
        _ rfl (t - Y e)).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
    have hstep := stoppedScore_step_exp_le hk U hij hθ hβ0 hβ1 hβ_gap hM0_pos h2M0 hdev
    calc _ ≤ (#(allowedPairFinset U) : ℝ)⁻¹ * ∑ e ∈ allowedPairFinset U,
            Real.exp (-β * t) * Real.exp (β * Y e) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = Real.exp (-β * t) * ((#(allowedPairFinset U) : ℝ)⁻¹ *
            ∑ e ∈ allowedPairFinset U, Real.exp (β * Y e)) := by rw [← Finset.mul_sum]; ring
      _ ≤ Real.exp (-β * t) := by
          refine (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le).trans_eq (mul_one _)
          rw [inv_mul_le_iff₀ hW_pos, mul_one]; exact hstep

/-- Deterministic lower bound on `stoppedScore mCut M0 p0 i j U L` when `L` avoids bad pools. -/
theorem stoppedScore_ge_of_not_hasBadPool {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {mCut : ℕ} {M0 p0 : ℝ} (hp0 : 0 ≤ p0)
    (i j : CompartmentIdx d k) :
    let uRem : ℝ := ((mCut + 1 : ℕ) : ℝ) / ((k ^ d : ℕ) : ℝ) + M0
    ∀ (n : ℕ) (U : Finset (SimpleGraph.HalfEdge deg)), #U = n →
      ∀ {L : List (Sym2 (SimpleGraph.HalfEdge deg))},
        L ∈ (sequentialMatchingTracePMF U).support → ¬ HasBadPool mCut M0 U L →
          p0 * (((L.map (fun e ↦ pairCompCount e i)).sum : ℕ) : ℝ) -
              p0 * (if #U < mCut then (poolCount U i : ℝ) else uRem) -
              ((L.map (fun e ↦ pairDirCount e i j)).sum : ℝ) ≤
            stoppedScore mCut M0 p0 i j U L := by
  intro uRem n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro U hcard L hL hnobad
    have hcomp_le : ((L.map (fun e ↦ pairCompCount e i)).sum : ℝ) ≤ (poolCount U i : ℝ) := by
      rw [poolCount_def]; exact_mod_cast (trace_support_spec #U U rfl hL).2.2.2.1 i
    by_cases hcut : #U < mCut
    · simp only [hcut, ↓reduceIte]; rw [stoppedScore_eq_zero_of_lt hcut L]
      linarith [mul_le_mul_of_nonneg_left hcomp_le hp0,
        (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((L.map (fun e ↦ pairDirCount e i j)).sum : ℝ))]
    have hcut_ge : mCut ≤ #U := not_lt.mp hcut; simp only [hcut, ↓reduceIte]
    cases L with
    | nil =>
      simp only [List.map_nil, List.sum_nil, Nat.cast_zero, mul_zero, sub_zero, stoppedScore_nil]
      have hM0_nn : 0 ≤ M0 := by
        by_contra hM; push Not at hM
        exact hnobad ⟨U, by simp [poolsAlong], ⟨hcut_ge, i, hM.trans_le (abs_nonneg _)⟩⟩
      linarith [mul_nonneg hp0 (by simp only [uRem]; positivity : 0 ≤ uRem)]
    | cons e L' =>
      rw [sequentialMatchingTracePMF_of_nonempty (by
        by_contra hne; rw [sequentialMatchingTracePMF_of_not_nonempty hne,
          PMF.mem_support_pure_iff] at hL; cases hL), PMF.mem_support_bind_iff] at hL
      rcases hL with ⟨e', he'_supp, hL_map⟩
      rw [PMF.mem_support_map_iff] at hL_map; rcases hL_map with ⟨L'', hL'', heq⟩
      injection heq with he_eq hL_eq; subst he_eq hL_eq
      have he' : e' ∈ allowedPairFinset U := (mem_support_uniformFinsetPMF _).mp he'_supp
      let U' := U.filter (· ∉ e')
      have hlt : #U' < n := hcard ▸ card_filter_notMem_lt_of_mem_allowedPairFinset he'
      have hnotbadU : ¬ BadPool mCut M0 U := fun h ↦ hnobad (hasBadPool_cons.mpr (Or.inl h))
      have ih' := ih #U' hlt U' rfl hL'' fun h ↦ hnobad (hasBadPool_cons.mpr (Or.inr h))
      have hstopU : ¬ (¬ mCut ≤ #U ∨ BadPool mCut M0 U) :=
        not_or.mpr ⟨not_not.mpr hcut_ge, hnotbadU⟩
      simp only [stoppedScore_cons, List.map_cons, List.sum_cons, Nat.cast_add]; split_ifs
      by_cases hcut' : #U' < mCut
      · simp only [hcut', ↓reduceIte] at ih'
        have hcard_U : #U ≤ mCut + 1 := by
          have : #U' + 2 = #U := card_filter_notMem_eq_sub_two he'; omega
        have hu_le : (poolCount U i : ℝ) ≤ uRem := by
          have hdev_i : |(poolCount U i : ℝ) - (#U : ℝ) / ((k ^ d : ℕ) : ℝ)| ≤ M0 := by
            by_contra hlt_i; push Not at hlt_i; exact hnotbadU ⟨hcut_ge, i, hlt_i⟩
          have hK_pos : (0 : ℝ) < ((k ^ d : ℕ) : ℝ) :=
            Nat.cast_pos.mpr (pow_pos (NeZero.pos k) d)
          linarith [div_le_div_of_nonneg_right (by exact_mod_cast hcard_U :
            (#U : ℝ) ≤ ((mCut + 1 : ℕ) : ℝ)) hK_pos.le, (abs_le.mp hdev_i).2]
        have hcomp_L'' :
            ((L''.map (fun e ↦ pairCompCount e i)).sum : ℝ) ≤ (poolCount U' i : ℝ) := by
          rw [poolCount_def]; exact_mod_cast (trace_support_spec #U' U' rfl hL'').2.2.2.1 i
        have hpool_le : (poolCount U' i : ℝ) ≤ (poolCount U i : ℝ) := by
          rw [poolCount_def, poolCount_def]
          exact_mod_cast Finset.card_le_card
            (Finset.filter_subset_filter _ (Finset.filter_subset _ U))
        rw [stoppedScore_eq_zero_of_lt hcut' L'']
        linarith [mul_le_mul_of_nonneg_left ((hcomp_L''.trans hpool_le).trans hu_le) hp0,
          (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((L''.map (fun e ↦ pairDirCount e i j)).sum : ℝ))]
      · simp only [hcut', ↓reduceIte] at ih'; dsimp only [U'] at ih'; linarith

end Papers.arxiv_2108_04112
