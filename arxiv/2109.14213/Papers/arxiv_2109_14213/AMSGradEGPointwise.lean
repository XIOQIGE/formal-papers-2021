/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zehao Dou, Yuanzhi Li, "On the One-sided
   Convergence of Adam-type Algorithms in Non-convex Non-concave Min-max Optimization",
   arXiv:2109.14213 (v1), https://arxiv.org/abs/2109.14213. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_14213.AMSGradEGBase

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise Excess-Momentum and Step Bounds for AMSGrad Primal Blocks

Pointwise deterministic inequalities underlying the primal-block convergence engine
(`amsgrad_primal_block_bound`) for both `AMSGrad-EG` and `AMSGrad-EG-DRD` in Dou and Li
(`arXiv:2109.14213v1`):

1. `primal_excess_mom_sum_le`: excess-momentum recursion bound
   `U_k = max 0 (‖m̂_k‖ - 3 L D)` showing that excess momentum is driven strictly by stochastic
   noise and optional dual-block perturbations `Y_t`.
2. `primal_good_step_pointwise`: sharp weighted Young estimate on iterations with
   `β₁ t < 7 / 50`.
3. `primal_bad_step_pointwise`: direct large-momentum bound on iterations with
   `7 / 50 ≤ β₁ t`.
-/

open scoped InnerProductSpace BigOperators

public section

namespace Papers.arxiv_2109_14213

section PointwiseEngine

private lemma excess_mom_sq_step {b u e₁ e₂ y : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ((b * (2 * b + 1) / 3) * u + (1 - b) * (((2 * b + 1) / 3) * e₁ + e₂ + y)) ^ 2 ≤
      b * u ^ 2 + (1 / 2) * e₁ ^ 2 + (5 / 2) * e₂ ^ 2 + 5 * y ^ 2 := by
  let c := b * (2 * b + 1) / 3
  let w := ((2 * b + 1) / (2 * b + 3)) * e₁ + (3 / (2 * b + 3)) * e₂ + (3 / (2 * b + 3)) * y
  have h2b3 : 0 < 2 * b + 3 := by linarith
  have hc0 : 0 ≤ c := by dsimp only [c]; positivity
  have hc1 : c ≤ 1 := by dsimp only [c]; nlinarith
  have h1c : 1 - c = (1 - b) * (2 * b + 3) / 3 := by dsimp only [c]; ring
  have hcw : (1 - c) * w = (1 - b) * (((2 * b + 1) / 3) * e₁ + e₂ + y) := by
    rw [h1c]; dsimp only [w]; field_simp [h2b3.ne']
  have hconv : (c * u + (1 - c) * w) ^ 2 ≤ c * u ^ 2 + (1 - c) * w ^ 2 := by
    have hsq := mul_nonneg (mul_nonneg hc0 (sub_nonneg.mpr hc1)) (sq_nonneg (u - w))
    linarith
  rw [hcw] at hconv
  have hcs : w ^ 2 ≤ (5 / 2) * (((2 * b + 1) / (2 * b + 3)) * e₁) ^ 2 +
      (5 / 2) * ((3 / (2 * b + 3)) * e₂) ^ 2 + 5 * ((3 / (2 * b + 3)) * y) ^ 2 := by
    let X := ((2 * b + 1) / (2 * b + 3)) * e₁; let Y := (3 / (2 * b + 3)) * e₂
    let Z := (3 / (2 * b + 3)) * y
    have hq : 0 ≤ (5 / 4) * (X - Y) ^ 2 + (1 / 4) * (X + Y - 4 * Z) ^ 2 := by positivity
    change (X + Y + Z) ^ 2 ≤ (5 / 2) * X ^ 2 + (5 / 2) * Y ^ 2 + 5 * Z ^ 2; linarith
  have hcubic : 5 * (1 - b) * (2 * b + 1) ^ 2 ≤ 3 * (2 * b + 3) := by
    have h1 : 0 ≤ 20 * b * (b - 1 / 2) ^ 2 + 20 * (b - 7 / 20) ^ 2 := by positivity
    linarith [show 3 * (2 * b + 3) - 5 * (1 - b) * (2 * b + 1) ^ 2 =
      20 * b * (b - 1 / 2) ^ 2 + 20 * (b - 7 / 20) ^ 2 + 31 / 20 by ring]
  have hcu : c * u ^ 2 ≤ b * u ^ 2 :=
    mul_le_mul_of_nonneg_right (by dsimp only [c]; nlinarith) (sq_nonneg u)
  have he1_c : (1 - c) * ((5 / 2) * (((2 * b + 1) / (2 * b + 3)) * e₁) ^ 2) ≤ (1 / 2) * e₁ ^ 2 := by
    rw [show (1 - c) * ((5 / 2) * (((2 * b + 1) / (2 * b + 3)) * e₁) ^ 2) =
      (5 * (1 - b) * (2 * b + 1) ^ 2 / (6 * (2 * b + 3))) * e₁ ^ 2 by
        rw [h1c]; field_simp [h2b3.ne']; ring]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)) (sq_nonneg e₁)
  have he2_c : (1 - c) * ((5 / 2) * ((3 / (2 * b + 3)) * e₂) ^ 2) ≤ (5 / 2) * e₂ ^ 2 := by
    rw [show (1 - c) * ((5 / 2) * ((3 / (2 * b + 3)) * e₂) ^ 2) =
      (15 * (1 - b) / (2 * (2 * b + 3))) * e₂ ^ 2 by rw [h1c]; field_simp [h2b3.ne']; ring]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)) (sq_nonneg e₂)
  have hy_c : (1 - c) * (5 * ((3 / (2 * b + 3)) * y) ^ 2) ≤ 5 * y ^ 2 := by
    rw [show (1 - c) * (5 * ((3 / (2 * b + 3)) * y) ^ 2) =
      (15 * (1 - b) / (2 * b + 3)) * y ^ 2 by rw [h1c]; field_simp [h2b3.ne']; ring]
    exact mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ h2b3]; linarith) (sq_nonneg y)
  have hmul := mul_le_mul_of_nonneg_left hcs (sub_nonneg.mpr hc1)
  rw [mul_add, mul_add] at hmul
  have htot := hconv.trans (add_le_add hcu
    (hmul.trans (add_le_add (add_le_add he1_c he2_c) hy_c)))
  simpa only [c] using htot.trans_eq (by ring)

private lemma diag_cross_inner_le {n : ℕ} {H Hhat : Fin n → ℝ} (hH : ∀ i, 0 < H i)
    (hHle : ∀ i, H i ≤ Hhat i) (η : ℝ) (m dx : EuclideanSpace ℝ (Fin n)) :
    2 * η * ⟪m, dx⟫_ℝ ≤
      (1 / 2) * diagNormSq Hhat (η • diagMul (diagInv H) m) + 2 * diagNormSq Hhat dx := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, diagNormSq_apply,
    PiLp.smul_apply, smul_eq_mul, diagMul_apply, diagInv_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hHi := hH i; have hHhati := lt_of_lt_of_le hHi (hHle i)
  have hsq : 0 ≤ (1 / (2 * Hhat i)) * (η * m i - 2 * Hhat i * dx i) ^ 2 := by positivity
  have hinv_diff : 0 ≤ (H i)⁻¹ ^ 2 - (Hhat i)⁻¹ ^ 2 := by
    have hinv := inv_anti₀ hHi (hHle i); nlinarith [inv_nonneg.mpr hHhati.le]
  have hterm2 : 0 ≤ (1 / 2) * η ^ 2 * (m i) ^ 2 * Hhat i * ((H i)⁻¹ ^ 2 - (Hhat i)⁻¹ ^ 2) := by
    positivity
  have hid : (1 / 2) * (Hhat i * (η * ((H i)⁻¹ * m i)) ^ 2) + 2 * (Hhat i * (dx i) ^ 2) -
      2 * η * (m i * dx i) = (1 / (2 * Hhat i)) * (η * m i - 2 * Hhat i * dx i) ^ 2 +
        (1 / 2) * η ^ 2 * (m i) ^ 2 * Hhat i * ((H i)⁻¹ ^ 2 - (Hhat i)⁻¹ ^ 2) := by
    field_simp [hHi.ne', hHhati.ne']; ring
  linarith

/-- Pointwise excess-momentum recursion on a primal block of dimension `n₁`. -/
theorem primal_excess_mom_sum_le {n₁ N : ℕ} {Ω : Type*} {η δ L D : ℝ} {β₁ : ℕ → ℝ}
    {x xHat mX mHatX gX gHatX VxPrev VxHat : ℕ → Ω → EuclideanSpace ℝ (Fin n₁)}
    {Hx : ℕ → Ω → Fin n₁ → ℝ} {Y : ℕ → Ω → ℝ}
    (hδ : 0 < δ) (hη : 0 ≤ η) (hL : 0 ≤ L) (hD : 0 ≤ D) (hstep_eta : η * L ≤ δ / 3)
    (hβ₁ : ∀ t ∈ Finset.Icc 1 N, 0 ≤ β₁ t ∧ β₁ t ≤ 1) (hmHat0 : ∀ ω, mHatX 0 ω = 0)
    (hm_rec : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      mX t ω = amsgradMomStep (β₁ t) (mHatX (t - 1) ω) (gX (t - 1) ω))
    (hmHat_rec : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      mHatX t ω = amsgradMomStep (β₁ t) (mX t ω) (gHatX t ω))
    (hxHat_rec : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      xHat t ω = x (t - 1) ω + η • diagMul (diagInv (Hx t ω)) (mX t ω))
    (hHx_ge : ∀ t ∈ Finset.Icc 1 N, ∀ ω i, δ ≤ Hx t ω i)
    (hVxPrev_le : ∀ t ∈ Finset.Icc 1 N, ∀ ω, ‖VxPrev t ω‖ ≤ 2 * L * D)
    (hVxHat_lip : ∀ t ∈ Finset.Icc 1 N, ∀ ω,
      ‖VxHat t ω - VxPrev t ω‖ ≤ L * ‖xHat t ω - x (t - 1) ω‖ + Y t ω)
    (hY_nn : ∀ t ∈ Finset.Icc 1 N, ∀ ω, 0 ≤ Y t ω) (ω : Ω) :
    ∑ t ∈ Finset.Icc 1 N, (1 - β₁ t) * (max 0 (‖mHatX (t - 1) ω‖ - 3 * L * D)) ^ 2 ≤
      ∑ t ∈ Finset.Icc 1 N, ((1 / 2) * ‖gX (t - 1) ω - VxPrev t ω‖ ^ 2 +
        (5 / 2) * ‖gHatX t ω - VxHat t ω‖ ^ 2 + 5 * (Y t ω) ^ 2) := by
  let U : ℕ → ℝ := fun t ↦ max 0 (‖mX t ω‖ - 3 * L * D)
  let Uhat : ℕ → ℝ := fun t ↦ max 0 (‖mHatX t ω‖ - 3 * L * D)
  have hLD_nn : 0 ≤ L * D := mul_nonneg hL hD
  have hUhat0 : Uhat 0 = 0 := by
    dsimp only [Uhat]; rw [hmHat0 ω, norm_zero]; exact max_eq_left (by linarith)
  have hstep : ∀ t ∈ Finset.Icc 1 N, (Uhat t) ^ 2 - (Uhat (t - 1)) ^ 2 ≤
      -(1 - β₁ t) * (Uhat (t - 1)) ^ 2 + (1 / 2) * ‖gX (t - 1) ω - VxPrev t ω‖ ^ 2 +
        (5 / 2) * ‖gHatX t ω - VxHat t ω‖ ^ 2 + 5 * (Y t ω) ^ 2 := by
    intro t ht; obtain ⟨hb0, hb1⟩ := hβ₁ t ht; have h1b : 0 ≤ 1 - β₁ t := sub_nonneg.mpr hb1
    let e₁ := ‖gX (t - 1) ω - VxPrev t ω‖; let e₂ := ‖gHatX t ω - VxHat t ω‖
    have hgX_le : ‖gX (t - 1) ω‖ ≤ 2 * L * D + e₁ := by
      have h1 : ‖gX (t - 1) ω‖ ≤ ‖VxPrev t ω‖ + e₁ := by
        simpa [e₁, add_sub_cancel] using norm_add_le (VxPrev t ω) (gX (t - 1) ω - VxPrev t ω)
      linarith [hVxPrev_le t ht ω]
    have hmX_le : ‖mX t ω‖ ≤ 3 * L * D + β₁ t * Uhat (t - 1) + (1 - β₁ t) * e₁ := by
      rw [hm_rec t ht ω, amsgradMomStep_apply]
      have hmHp : ‖mHatX (t - 1) ω‖ ≤ 3 * L * D + Uhat (t - 1) := by
        linarith [le_max_right (0 : ℝ) (‖mHatX (t - 1) ω‖ - 3 * L * D)]
      have h1 : ‖β₁ t • mHatX (t - 1) ω + (1 - β₁ t) • gX (t - 1) ω‖ ≤
          β₁ t * (3 * L * D + Uhat (t - 1)) + (1 - β₁ t) * (2 * L * D + e₁) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hb0, Real.norm_of_nonneg h1b]
        exact add_le_add (mul_le_mul_of_nonneg_left hmHp hb0) (mul_le_mul_of_nonneg_left hgX_le h1b)
      have h3 : 0 ≤ (1 - β₁ t) * (L * D) := mul_nonneg h1b hLD_nn; linarith
    have hUt_le : U t ≤ β₁ t * Uhat (t - 1) + (1 - β₁ t) * e₁ := by
      have := le_max_left (0 : ℝ) (‖mHatX (t - 1) ω‖ - 3 * L * D)
      have := norm_nonneg (gX (t - 1) ω - VxPrev t ω); exact max_le (by positivity) (by linarith)
    have hxHat_diff : L * ‖xHat t ω - x (t - 1) ω‖ ≤ L * D + (1 / 3) * U t := by
      have h2 : ‖xHat t ω - x (t - 1) ω‖ ≤ η * ‖mX t ω‖ / δ := by
        rw [hxHat_rec t ht ω, add_sub_cancel_left]
        exact norm_smul_diagMul_diagInv_le hδ hη (hHx_ge t ht ω) (mX t ω)
      have hratio : L * η / δ ≤ 1 / 3 := by rw [div_le_div_iff₀ hδ (by norm_num)]; linarith
      calc L * ‖xHat t ω - x (t - 1) ω‖
          ≤ (L * η / δ) * ‖mX t ω‖ := (mul_le_mul_of_nonneg_left h2 hL).trans_eq (by ring)
        _ ≤ (1 / 3) * (3 * L * D + U t) := mul_le_mul hratio
            (by linarith [le_max_right (0 : ℝ) (‖mX t ω‖ - 3 * L * D)])
            (norm_nonneg _) (by norm_num)
        _ = L * D + (1 / 3) * U t := by ring
    have hgHat_le : ‖gHatX t ω‖ ≤ 3 * L * D + (1 / 3) * U t + Y t ω + e₂ := by
      have h1 : ‖VxHat t ω‖ ≤ ‖VxPrev t ω‖ + ‖VxHat t ω - VxPrev t ω‖ := by
        simpa [add_sub_cancel] using norm_add_le (VxPrev t ω) (VxHat t ω - VxPrev t ω)
      have h2 : ‖gHatX t ω‖ ≤ ‖VxHat t ω‖ + e₂ := by
        simpa [e₂, add_sub_cancel] using norm_add_le (VxHat t ω) (gHatX t ω - VxHat t ω)
      linarith [hVxPrev_le t ht ω, hVxHat_lip t ht ω]
    have hmHat_le : ‖mHatX t ω‖ ≤
        3 * L * D + ((2 * β₁ t + 1) / 3) * U t + (1 - β₁ t) * (e₂ + Y t ω) := by
      rw [hmHat_rec t ht ω, amsgradMomStep_apply]
      have hm_u : ‖mX t ω‖ ≤ 3 * L * D + U t := by
        linarith [le_max_right (0 : ℝ) (‖mX t ω‖ - 3 * L * D)]
      have h1 := add_le_add (mul_le_mul_of_nonneg_left hm_u hb0)
        (mul_le_mul_of_nonneg_left hgHat_le h1b)
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hb0, Real.norm_of_nonneg h1b]
      linarith [show β₁ t * (3 * L * D + U t) +
          (1 - β₁ t) * (3 * L * D + (1 / 3) * U t + Y t ω + e₂) =
        3 * L * D + ((2 * β₁ t + 1) / 3) * U t + (1 - β₁ t) * (e₂ + Y t ω) by ring]
    have hUhat_le : Uhat t ≤ (β₁ t * (2 * β₁ t + 1) / 3) * Uhat (t - 1) +
        (1 - β₁ t) * (((2 * β₁ t + 1) / 3) * e₁ + e₂ + Y t ω) := by
      have := hY_nn t ht ω; have := norm_nonneg (gHatX t ω - VxHat t ω)
      have := le_max_left (0 : ℝ) (‖mX t ω‖ - 3 * L * D)
      have h1 : Uhat t ≤ ((2 * β₁ t + 1) / 3) * U t + (1 - β₁ t) * (e₂ + Y t ω) :=
        max_le (by positivity) (by linarith)
      linarith [mul_le_mul_of_nonneg_left hUt_le (show 0 ≤ (2 * β₁ t + 1) / 3 by positivity)]
    have := le_max_left (0 : ℝ) (‖mHatX t ω‖ - 3 * L * D)
    have := le_max_left (0 : ℝ) (‖mHatX (t - 1) ω‖ - 3 * L * D)
    have := norm_nonneg (gX (t - 1) ω - VxPrev t ω); have := norm_nonneg (gHatX t ω - VxHat t ω)
    have := hY_nn t ht ω
    have hsq1 := sq_le_sq' (by linarith [show 0 ≤ (β₁ t * (2 * β₁ t + 1) / 3) * Uhat (t - 1) +
      (1 - β₁ t) * (((2 * β₁ t + 1) / 3) * e₁ + e₂ + Y t ω) by positivity]) hUhat_le
    linarith [hsq1.trans (excess_mom_sq_step hb0 hb1)]
  have htel : ∀ k ≤ N, ∑ t ∈ Finset.Icc 1 k,
      (((Uhat t) ^ 2 - (Uhat (t - 1)) ^ 2) : ℝ) = (Uhat k) ^ 2 := by
    intro k hkN; induction k with
    | zero => simp [hUhat0]
    | succ r ih =>
      have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih (by omega), show r + 1 - 1 = r by omega]; ring
  have hsum := Finset.sum_le_sum hstep; rw [htel N le_rfl] at hsum
  have hUN_nn : 0 ≤ (Uhat N) ^ 2 := sq_nonneg _
  have hlin : ∑ t ∈ Finset.Icc 1 N, (-(1 - β₁ t) * (Uhat (t - 1)) ^ 2 +
      (1 / 2) * ‖gX (t - 1) ω - VxPrev t ω‖ ^ 2 + (5 / 2) * ‖gHatX t ω - VxHat t ω‖ ^ 2 +
        5 * (Y t ω) ^ 2) =
      -∑ t ∈ Finset.Icc 1 N, (1 - β₁ t) * (Uhat (t - 1)) ^ 2 +
        ∑ t ∈ Finset.Icc 1 N, ((1 / 2) * ‖gX (t - 1) ω - VxPrev t ω‖ ^ 2 +
          (5 / 2) * ‖gHatX t ω - VxHat t ω‖ ^ 2 + 5 * (Y t ω) ^ 2) := by
    simp only [Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]; ring
  dsimp only [Uhat] at hsum hlin; linarith

private lemma primal_good_B_norm {n₁ : ℕ} {η δ L b : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hL : 0 ≤ L) (hstep_eta : η * L ≤ δ / 3)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {xPrev xHat mPrevHat VxPrev VxHat εPrev εHat : EuclideanSpace ℝ (Fin n₁)}
    {Hx HhatX : Fin n₁ → ℝ} (Sy : ℝ) (hHx_ge : ∀ i, δ ≤ Hx i) (hH_le : ∀ i, Hx i ≤ HhatX i)
    (hVxHat_lip_sq : ‖VxHat - VxPrev‖ ^ 2 ≤ L ^ 2 * ‖xHat - xPrev‖ ^ 2 + (L ^ 2 / δ) * Sy)
    (hSy_nn : 0 ≤ Sy) :
    diagNormSq HhatX ((η * (1 - b)) • diagMul (diagInv HhatX)
      ((VxHat - VxPrev) + (b • (VxPrev - mPrevHat) + (εHat - (1 - b) • εPrev)))) ≤
      (5 / 36) * diagNormSq HhatX (xHat - xPrev) + (5 / 36) * Sy +
        10 * η ^ 2 * b ^ 2 * (‖VxPrev - mPrevHat‖ ^ 2 / δ) +
        20 * η ^ 2 * diagNormSq (diagInv HhatX) εHat +
        20 * η ^ 2 * diagNormSq (diagInv Hx) εPrev := by
  have hHx_pos : ∀ i, 0 < Hx i := fun i ↦ lt_of_lt_of_le hδ (hHx_ge i)
  have hHhat_ge : ∀ i, δ ≤ HhatX i := fun i ↦ (hHx_ge i).trans (hH_le i)
  have hHhat_pos : ∀ i, 0 < HhatX i := fun i ↦ lt_of_lt_of_le hδ (hHhat_ge i)
  let R := (VxHat - VxPrev) + (b • (VxPrev - mPrevHat) + (εHat - (1 - b) • εPrev))
  have hB1 : diagNormSq HhatX ((η * (1 - b)) • diagMul (diagInv HhatX) R) ≤
      η ^ 2 * diagNormSq (diagInv HhatX) R := by
    rw [diagNormSq_smul, diagNormSq_diagMul_inv (fun i ↦ (hHhat_pos i).ne') R, mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (show (1 - b) ^ 2 ≤ 1 by nlinarith) (sq_nonneg η)).trans_eq
        (mul_one _)) (diagNormSq_nonneg (diagInv_nonneg hHhat_pos) R)
  have hR1 := diagNormSq_add_le (diagInv_nonneg hHhat_pos) (show (0 : ℝ) < 1 / 4 by norm_num)
    (VxHat - VxPrev) (b • (VxPrev - mPrevHat) + (εHat - (1 - b) • εPrev))
  rw [show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num,
    show (1 : ℝ) + (1 / 4 : ℝ)⁻¹ = 5 by norm_num] at hR1
  have heta_sq : η ^ 2 * L ^ 2 / δ ^ 2 ≤ 1 / 9 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hδ) (by norm_num)]
    linarith [sq_le_sq' (by linarith [mul_nonneg hη.le hL]) hstep_eta]
  have hlip_part : η ^ 2 * diagNormSq (diagInv HhatX) (VxHat - VxPrev) ≤
      (1 / 9) * diagNormSq HhatX (xHat - xPrev) + (1 / 9) * Sy := by
    have h1 := (diagNormSq_inv_le_div hδ hHhat_ge (VxHat - VxPrev)).trans
      (div_le_div_of_nonneg_right hVxHat_lip_sq hδ.le)
    have h2 := mul_norm_sq_le_diagNormSq hHhat_ge (xHat - xPrev)
    calc η ^ 2 * diagNormSq (diagInv HhatX) (VxHat - VxPrev)
        ≤ (η ^ 2 * L ^ 2 / δ ^ 2) * (δ * ‖xHat - xPrev‖ ^ 2) +
            (η ^ 2 * L ^ 2 / δ ^ 2) * Sy := by
          have := mul_le_mul_of_nonneg_left h1 (sq_nonneg η)
          linarith [show η ^ 2 * ((L ^ 2 * ‖xHat - xPrev‖ ^ 2 + (L ^ 2 / δ) * Sy) / δ) =
            (η ^ 2 * L ^ 2 / δ ^ 2) * (δ * ‖xHat - xPrev‖ ^ 2) +
              (η ^ 2 * L ^ 2 / δ ^ 2) * Sy by field_simp [hδ.ne']]
      _ ≤ (1 / 9) * (δ * ‖xHat - xPrev‖ ^ 2) + (1 / 9) * Sy :=
          add_le_add (mul_le_mul_of_nonneg_right heta_sq (by positivity))
            (mul_le_mul_of_nonneg_right heta_sq hSy_nn)
      _ ≤ (1 / 9) * diagNormSq HhatX (xHat - xPrev) + (1 / 9) * Sy :=
          add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num)) le_rfl
  have hrem_part : diagNormSq (diagInv HhatX)
      (b • (VxPrev - mPrevHat) + (εHat - (1 - b) • εPrev)) ≤
      2 * (b ^ 2 * (‖VxPrev - mPrevHat‖ ^ 2 / δ)) +
        4 * diagNormSq (diagInv HhatX) εHat + 4 * diagNormSq (diagInv Hx) εPrev := by
    have h2a := diagNormSq_add_le_two (diagInv_nonneg hHhat_pos)
      (b • (VxPrev - mPrevHat)) (εHat - (1 - b) • εPrev)
    have h2b := diagNormSq_sub_le_two (diagInv_nonneg hHhat_pos) εHat ((1 - b) • εPrev)
    rw [diagNormSq_smul] at h2a; rw [diagNormSq_smul] at h2b
    have hb2_inv := mul_le_mul_of_nonneg_left
      (diagNormSq_inv_le_div hδ hHhat_ge (VxPrev - mPrevHat)) (sq_nonneg b)
    have heps_1b := mul_le_mul_of_nonneg_right (show (1 - b) ^ 2 ≤ 1 by nlinarith)
      (diagNormSq_nonneg (diagInv_nonneg hHhat_pos) εPrev)
    have hmono := diagNormSq_inv_mono hHx_pos hH_le εPrev; linarith
  have hR_eta := mul_le_mul_of_nonneg_left hR1 (sq_nonneg η)
  have hrem_eta := mul_le_mul_of_nonneg_left hrem_part (show 0 ≤ 5 * η ^ 2 by positivity)
  dsimp only [R] at hB1; linarith

private lemma primal_vdiff_b2_le {n₁ : ℕ} {η δ G L D b : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hG : 0 < G) (hD : 0 < D) (hstep_eta : η * L ≤ δ / 3)
    (hb0 : 0 ≤ b) (hb_good : b < 7 / 50)
    {VxPrev mPrevHat : EuclideanSpace ℝ (Fin n₁)}
    (hmPrevHat_le : ‖mPrevHat‖ ≤ G) (hVxPrev_lip : ‖VxPrev‖ ≤ 2 * L * D)
    (hVxPrev_G : ‖VxPrev‖ ≤ G) :
    b ^ 2 * (‖VxPrev - mPrevHat‖ ^ 2 / δ) ≤
      (7 / 10) * (b * G * D / η) + 3 * (b ^ 2 * (max 0 (‖mPrevHat‖ - 3 * L * D)) ^ 2 / δ) := by
  have hL : 0 ≤ L := by have := norm_nonneg VxPrev; nlinarith
  have htri : ‖VxPrev - mPrevHat‖ ≤ min (2 * G) (5 * L * D) + max 0 (‖mPrevHat‖ - 3 * L * D) := by
    have h1 := norm_sub_le VxPrev mPrevHat
    have hm_u : ‖mPrevHat‖ ≤ 3 * L * D + max 0 (‖mPrevHat‖ - 3 * L * D) := by
      linarith [le_max_right (0 : ℝ) (‖mPrevHat‖ - 3 * L * D)]
    rcases le_total (2 * G) (5 * L * D) with hle | hle
    · rw [min_eq_left hle]; linarith [le_max_left (0 : ℝ) (‖mPrevHat‖ - 3 * L * D)]
    · rw [min_eq_right hle]; linarith
  have hsq_m : (‖VxPrev - mPrevHat‖) ^ 2 ≤
      (3 / 2) * (min (2 * G) (5 * L * D)) ^ 2 + 3 * (max 0 (‖mPrevHat‖ - 3 * L * D)) ^ 2 := by
    have h1 := sq_le_sq' (by linarith [norm_nonneg (VxPrev - mPrevHat)]) htri
    have h2 : 0 ≤ (1 / 2) * (min (2 * G) (5 * L * D) - 2 * max 0 (‖mPrevHat‖ - 3 * L * D)) ^ 2 :=
      by positivity
    linarith
  have hmin : (min (2 * G) (5 * L * D)) ^ 2 ≤ 10 * G * L * D :=
    (sq _).trans_le (mul_le_mul (min_le_left _ _) (min_le_right _ _)
      (le_min (by positivity) (by positivity)) (by positivity)) |>.trans_eq (by ring)
  have h15 : (3 / 2) * (min (2 * G) (5 * L * D)) ^ 2 / δ ≤ 5 * (G * D / η) := by
    rw [mul_div_assoc', div_le_div_iff₀ hδ hη]
    have h1 : (min (2 * G) (5 * L * D)) ^ 2 * η ≤ 10 * G * D * (η * L) := by
      linarith [mul_le_mul_of_nonneg_right hmin hη.le]
    have h2 : 10 * G * D * (η * L) ≤ 10 * G * D * (δ / 3) :=
      mul_le_mul_of_nonneg_left hstep_eta (by positivity)
    linarith
  have hd := div_le_div_of_nonneg_right hsq_m hδ.le
  rw [add_div, mul_div_assoc (3 : ℝ)] at hd
  have hVd := hd.trans (add_le_add h15 le_rfl)
  have hm1 := mul_le_mul_of_nonneg_left hVd (sq_nonneg b)
  have hm2 := mul_le_mul_of_nonneg_right (show b ^ 2 ≤ (7 / 50) * b by nlinarith)
    (show 0 ≤ G * D / η by positivity)
  linarith [show b ^ 2 * (5 * (G * D / η) + 3 * ((max 0 (‖mPrevHat‖ - 3 * L * D)) ^ 2 / δ)) =
    5 * (b ^ 2 * (G * D / η)) + 3 * (b ^ 2 * (max 0 (‖mPrevHat‖ - 3 * L * D)) ^ 2 / δ) by ring,
    show (7 / 50 : ℝ) * b * (G * D / η) = (7 / 50) * (b * G * D / η) by ring]

/-- Pointwise weighted-Young estimate for a primal block step with `0 ≤ b < 7 / 50`. -/
theorem primal_good_step_pointwise {n₁ : ℕ} {η δ G L D b : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hG : 0 < G) (hL : 0 ≤ L) (hD : 0 < D) (hstep_eta : η * L ≤ δ / 3)
    (hb0 : 0 ≤ b) (hb_good : b < 7 / 50)
    {xPrev xHat xNext xStar mPrevHat mCur mHatCur gPrev gHat VxPrev VxHat :
      EuclideanSpace ℝ (Fin n₁)} {Hx HhatX : Fin n₁ → ℝ} (Sy : ℝ)
    (hm_rec : mCur = amsgradMomStep b mPrevHat gPrev)
    (hmHat_rec : mHatCur = amsgradMomStep b mCur gHat)
    (hxHat_rec : xHat = xPrev + η • diagMul (diagInv Hx) mCur)
    (hx_rec : xNext = xPrev + η • diagMul (diagInv HhatX) mHatCur)
    (hHx_ge : ∀ i, δ ≤ Hx i) (hH_le : ∀ i, Hx i ≤ HhatX i)
    (hmCur_le : ‖mCur‖ ≤ G) (hmPrevHat_le : ‖mPrevHat‖ ≤ G)
    (hxNext_dist : ‖xNext - xStar‖ ≤ 2 * D) (hmvi : ⟪VxHat, xHat - xStar⟫_ℝ ≤ 0)
    (hVxPrev_lip : ‖VxPrev‖ ≤ 2 * L * D) (hVxPrev_G : ‖VxPrev‖ ≤ G)
    (hVxHat_lip_sq : ‖VxHat - VxPrev‖ ^ 2 ≤ L ^ 2 * ‖xHat - xPrev‖ ^ 2 + (L ^ 2 / δ) * Sy)
    (hSy_nn : 0 ≤ Sy) :
    diagNormSq (diagInv Hx) VxPrev ≤
      (954 / 637) *
        ((diagNormSq HhatX (xPrev - xStar) - diagNormSq HhatX (xNext - xStar)) / η ^ 2) +
      (30528 / 3185) * diagNormSq HhatX (diagMul (fun i ↦ (Hx i)⁻¹ - (HhatX i)⁻¹) mCur) +
      (453839 / 9555) * b * G * D / η +
      (113314 / 637) * b ^ 2 * (max 0 (‖mPrevHat‖ - 3 * L * D)) ^ 2 / δ +
      (30528 / 637) * diagNormSq (diagInv HhatX) (gHat - VxHat) +
      (159106 / 1911) * diagNormSq (diagInv Hx) (gPrev - VxPrev) +
      (212 / 637) * (Sy / η ^ 2) +
      (1908 / 637) * (1 - b) * ⟪gHat - VxHat, xHat - xStar⟫_ℝ / η := by
  have hb1 : b ≤ 1 := by linarith
  have hHx_pos : ∀ i, 0 < Hx i := fun i ↦ lt_of_lt_of_le hδ (hHx_ge i)
  have hHhat_pos : ∀ i, 0 < HhatX i := fun i ↦ lt_of_lt_of_le (hHx_pos i) (hH_le i)
  have hSx_bound : (637 / 900) * diagNormSq HhatX (xHat - xPrev) ≤
      (diagNormSq HhatX (xPrev - xStar) - diagNormSq HhatX (xNext - xStar)) +
      (32 / 5) * η ^ 2 * diagNormSq HhatX (diagMul (fun i ↦ (Hx i)⁻¹ - (HhatX i)⁻¹) mCur) +
      4 * η * b * G * D + 16 * η ^ 2 * b ^ 2 * (‖VxPrev - mPrevHat‖ ^ 2 / δ) +
      32 * η ^ 2 * diagNormSq (diagInv HhatX) (gHat - VxHat) +
      32 * η ^ 2 * diagNormSq (diagInv Hx) (gPrev - VxPrev) + (2 / 9) * Sy +
      2 * η * (1 - b) * ⟪gHat - VxHat, xHat - xStar⟫_ℝ := by
    have hinner_mHat : 2 * η * ⟪mHatCur, xHat - xStar⟫_ℝ ≤
        2 * η * (1 - b) * ⟪gHat - VxHat, xHat - xStar⟫_ℝ + 4 * η * b * G * D +
          (7 / 100) * diagNormSq HhatX (xHat - xPrev) +
          (7 / 25) * diagNormSq HhatX (xNext - xHat) := by
      have hmHat_split : mHatCur = b • mCur + (1 - b) • VxHat + (1 - b) • (gHat - VxHat) := by
        rw [hmHat_rec, amsgradMomStep_apply]; module
      have hcs_next : 2 * η * b * ⟪mCur, xNext - xStar⟫_ℝ ≤ 4 * η * b * G * D := by
        have h1 := (real_inner_le_norm mCur (xNext - xStar)).trans
          (mul_le_mul hmCur_le hxNext_dist (norm_nonneg _) hG.le)
        linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * η * b by positivity)]
      have hcross_hat : 2 * η * b * ⟪mCur, xHat - xNext⟫_ℝ ≤
          (7 / 100) * diagNormSq HhatX (xHat - xPrev) +
            (7 / 25) * diagNormSq HhatX (xNext - xHat) := by
        have hc := diag_cross_inner_le hHx_pos hH_le η mCur (xHat - xNext)
        rw [show η • diagMul (diagInv Hx) mCur = xHat - xPrev from by
          rw [hxHat_rec, add_sub_cancel_left], diagNormSq_sub_comm HhatX xHat xNext] at hc
        have hnn1 := diagNormSq_nonneg (fun i ↦ (hHhat_pos i).le) (xHat - xPrev)
        have hnn2 := diagNormSq_nonneg (fun i ↦ (hHhat_pos i).le) (xNext - xHat)
        have hm := (mul_le_mul_of_nonneg_left hc hb0).trans
          (mul_le_mul_of_nonneg_right hb_good.le (by positivity))
        linarith
      rw [hmHat_split, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left]
      have hmvi_term := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * η * (1 - b) by positivity) hmvi
      have hb_split : 2 * η * (b * ⟪mCur, xHat - xStar⟫_ℝ) =
          2 * η * b * ⟪mCur, xNext - xStar⟫_ℝ + 2 * η * b * ⟪mCur, xHat - xNext⟫_ℝ := by
        rw [show xHat - xStar = (xNext - xStar) + (xHat - xNext) by abel, inner_add_right]; ring
      linarith
    have hAB_eq : xNext - xHat = η • diagMul (fun i ↦ (HhatX i)⁻¹ - (Hx i)⁻¹) mCur +
        (η * (1 - b)) • diagMul (diagInv HhatX) ((VxHat - VxPrev) +
          (b • (VxPrev - mPrevHat) + ((gHat - VxHat) - (1 - b) • (gPrev - VxPrev)))) := by
      ext i
      have hm_i : mCur i = b * mPrevHat i + (1 - b) * gPrev i := by
        rw [hm_rec, amsgradMomStep_apply]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hmHat_i : mHatCur i = b * mCur i + (1 - b) * gHat i := by
        rw [hmHat_rec, amsgradMomStep_apply]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hx_rec, hxHat_rec]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diagMul_apply,
        diagInv_apply, hmHat_i, hm_i]; ring
    have hq := diagNormSq_add_le (fun i ↦ (hHhat_pos i).le) (show (0 : ℝ) < 4 by norm_num)
      (η • diagMul (fun i ↦ (HhatX i)⁻¹ - (Hx i)⁻¹) mCur)
      ((η * (1 - b)) • diagMul (diagInv HhatX) ((VxHat - VxPrev) +
        (b • (VxPrev - mPrevHat) + ((gHat - VxHat) - (1 - b) • (gPrev - VxPrev)))))
    rw [show (1 : ℝ) + 4 = 5 by norm_num,
      show (1 : ℝ) + (4 : ℝ)⁻¹ = 5 / 4 by norm_num, ← hAB_eq] at hq
    have hA_norm : diagNormSq HhatX (η • diagMul (fun i ↦ (HhatX i)⁻¹ - (Hx i)⁻¹) mCur) =
        η ^ 2 * diagNormSq HhatX (diagMul (fun i ↦ (Hx i)⁻¹ - (HhatX i)⁻¹) mCur) := by
      simp only [diagNormSq_apply, PiLp.smul_apply, smul_eq_mul, diagMul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hB_norm := primal_good_B_norm hδ hη hL hstep_eta hb0 hb1 (mPrevHat := mPrevHat)
      (εPrev := gPrev - VxPrev) (εHat := gHat - VxHat) Sy hHx_ge hH_le hVxHat_lip_sq hSy_nn
    rw [hA_norm] at hq
    have h3pt := three_point_diag_update_eq (fun i ↦ (hHhat_pos i).ne')
      xPrev xHat xNext xStar mHatCur η hx_rec
    rw [diagNormSq_sub_comm HhatX xPrev xHat, diagNormSq_sub_comm HhatX xHat xNext] at h3pt
    linarith
  have hmCur_inv_le : diagNormSq (diagInv Hx) mCur ≤ diagNormSq HhatX (xHat - xPrev) / η ^ 2 := by
    rw [(diagNormSq_diagMul_inv (fun i ↦ (hHx_pos i).ne') mCur).symm,
      le_div_iff₀ (sq_pos_of_pos hη)]
    have h2 := mul_le_mul_of_nonneg_right (diagNormSq_mono hH_le (diagMul (diagInv Hx) mCur))
      (sq_nonneg η)
    have h4 : diagNormSq HhatX (xHat - xPrev) =
        η ^ 2 * diagNormSq HhatX (diagMul (diagInv Hx) mCur) := by
      rw [hxHat_rec, add_sub_cancel_left, diagNormSq_smul]
    linarith
  have hVx_step1 : diagNormSq (diagInv Hx) VxPrev ≤
      (53 / 50) * (diagNormSq HhatX (xHat - xPrev) / η ^ 2) +
        (106 / 3) * b ^ 2 * (‖VxPrev - mPrevHat‖ ^ 2 / δ) +
        (106 / 3) * diagNormSq (diagInv Hx) (gPrev - VxPrev) := by
    have hVx_decomp : VxPrev = mCur + (b • (VxPrev - mPrevHat) - (1 - b) • (gPrev - VxPrev)) := by
      rw [hm_rec, amsgradMomStep_apply]; module
    have hY1 := diagNormSq_add_le (diagInv_nonneg hHx_pos) (show (0 : ℝ) < 3 / 50 by norm_num)
      mCur (b • (VxPrev - mPrevHat) - (1 - b) • (gPrev - VxPrev))
    rw [← hVx_decomp, show (1 : ℝ) + 3 / 50 = 53 / 50 by norm_num,
      show (1 : ℝ) + (3 / 50 : ℝ)⁻¹ = 53 / 3 by norm_num] at hY1
    have hY2 := diagNormSq_sub_le_two (diagInv_nonneg hHx_pos)
      (b • (VxPrev - mPrevHat)) ((1 - b) • (gPrev - VxPrev))
    rw [diagNormSq_smul, diagNormSq_smul] at hY2
    have hb2_inv := mul_le_mul_of_nonneg_left
      (diagNormSq_inv_le_div hδ hHx_ge (VxPrev - mPrevHat)) (sq_nonneg b)
    have heps_1b := mul_le_mul_of_nonneg_right (show (1 - b) ^ 2 ≤ 1 by nlinarith)
      (diagNormSq_nonneg (diagInv_nonneg hHx_pos) (gPrev - VxPrev))
    linarith
  have hSx_scaled := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hSx_bound (show (0 : ℝ) ≤ 954 / 637 by norm_num)) (sq_nonneg η)
  have hV_sc := mul_le_mul_of_nonneg_left
    (primal_vdiff_b2_le hδ hη hG hD hstep_eta hb0 hb_good hmPrevHat_le hVxPrev_lip hVxPrev_G)
    (show (0 : ℝ) ≤ 113314 / 1911 by norm_num)
  let T_x := diagNormSq HhatX (xPrev - xStar) - diagNormSq HhatX (xNext - xStar)
  let T_d := diagNormSq HhatX (diagMul (fun i ↦ (Hx i)⁻¹ - (HhatX i)⁻¹) mCur)
  let T_v := ‖VxPrev - mPrevHat‖ ^ 2 / δ
  let T_eh := diagNormSq (diagInv HhatX) (gHat - VxHat)
  let T_ep := diagNormSq (diagInv Hx) (gPrev - VxPrev)
  let T_cr := ⟪gHat - VxHat, xHat - xStar⟫_ℝ
  let T_u := (max 0 (‖mPrevHat‖ - 3 * L * D)) ^ 2
  change ((954 / 637 : ℝ) * ((637 / 900) * diagNormSq HhatX (xHat - xPrev))) / η ^ 2 ≤
    ((954 / 637) * (T_x + (32 / 5) * η ^ 2 * T_d + 4 * η * b * G * D + 16 * η ^ 2 * b ^ 2 * T_v +
      32 * η ^ 2 * T_eh + 32 * η ^ 2 * T_ep + (2 / 9) * Sy + 2 * η * (1 - b) * T_cr)) / η ^ 2
    at hSx_scaled
  change (113314 / 1911 : ℝ) * (b ^ 2 * T_v) ≤
    (113314 / 1911) * ((7 / 10) * (b * G * D / η) + 3 * (b ^ 2 * T_u / δ)) at hV_sc
  change diagNormSq (diagInv Hx) VxPrev ≤
    (53 / 50) * (diagNormSq HhatX (xHat - xPrev) / η ^ 2) + (106 / 3) * b ^ 2 * T_v +
      (106 / 3) * T_ep at hVx_step1
  change diagNormSq (diagInv Hx) VxPrev ≤
    (954 / 637) * (T_x / η ^ 2) + (30528 / 3185) * T_d + (453839 / 9555) * b * G * D / η +
      (113314 / 637) * b ^ 2 * T_u / δ + (30528 / 637) * T_eh + (159106 / 1911) * T_ep +
      (212 / 637) * (Sy / η ^ 2) + (1908 / 637) * (1 - b) * T_cr / η
  have hlhs_sc : ((954 / 637 : ℝ) * ((637 / 900) * diagNormSq HhatX (xHat - xPrev))) / η ^ 2 =
      (53 / 50) * (diagNormSq HhatX (xHat - xPrev) / η ^ 2) := by ring
  have hrhs_sc : ((954 / 637) * (T_x + (32 / 5) * η ^ 2 * T_d + 4 * η * b * G * D +
      16 * η ^ 2 * b ^ 2 * T_v + 32 * η ^ 2 * T_eh + 32 * η ^ 2 * T_ep + (2 / 9) * Sy +
      2 * η * (1 - b) * T_cr)) / η ^ 2 =
      (954 / 637) * (T_x / η ^ 2) + (30528 / 3185) * T_d + (3816 / 637) * (b * G * D / η) +
      (15264 / 637) * (b ^ 2 * T_v) + (30528 / 637) * T_eh + (30528 / 637) * T_ep +
      (212 / 637) * (Sy / η ^ 2) + (1908 / 637) * (1 - b) * T_cr / η := by
    field_simp [hη.ne']; ring
  rw [hlhs_sc, hrhs_sc] at hSx_scaled
  linarith [show (106 / 3 : ℝ) * b ^ 2 * T_v + (15264 / 637) * (b ^ 2 * T_v) =
      (113314 / 1911) * (b ^ 2 * T_v) by ring,
    show (3816 / 637 : ℝ) * (b * G * D / η) +
      (113314 / 1911) * ((7 / 10) * (b * G * D / η) + 3 * (b ^ 2 * T_u / δ)) =
      (453839 / 9555) * b * G * D / η + (113314 / 637) * b ^ 2 * T_u / δ by ring]

/-- Pointwise direct-dominance estimate for a primal block step with `7 / 50 ≤ b`. -/
theorem primal_bad_step_pointwise {n₁ : ℕ} {η δ G L D b : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hG : 0 < G) (hD : 0 < D) (hstep_eta : η * L ≤ δ / 3)
    (hb_bad : 7 / 50 ≤ b)
    {xPrev xNext xStar mCur mHatCur gPrev gHat VxPrev VxHat : EuclideanSpace ℝ (Fin n₁)}
    {Hx HhatX : Fin n₁ → ℝ} (Sy : ℝ)
    (hx_rec : xNext = xPrev + η • diagMul (diagInv HhatX) mHatCur)
    (hHx_ge : ∀ i, δ ≤ Hx i) (hH_le : ∀ i, Hx i ≤ HhatX i) (hmHat_le : ‖mHatCur‖ ≤ G)
    (hxPrev_dist : ‖xPrev - xStar‖ ≤ 2 * D) (hxNext_dist : ‖xNext - xStar‖ ≤ 2 * D)
    (hVxPrev_lip : ‖VxPrev‖ ≤ 2 * L * D) (hVxPrev_G : ‖VxPrev‖ ≤ G) (hSy_nn : 0 ≤ Sy) :
    diagNormSq (diagInv Hx) VxPrev ≤
      (954 / 637) *
        ((diagNormSq HhatX (xPrev - xStar) - diagNormSq HhatX (xNext - xStar)) / η ^ 2) +
      (30528 / 3185) * diagNormSq HhatX (diagMul (fun i ↦ (Hx i)⁻¹ - (HhatX i)⁻¹) mCur) +
      (636100 / 13377) * b * G * D / η +
      (30528 / 637) * diagNormSq (diagInv HhatX) (gHat - VxHat) +
      (159106 / 1911) * diagNormSq (diagInv Hx) (gPrev - VxPrev) +
      (212 / 637) * (Sy / η ^ 2) := by
  have hHx_pos : ∀ i, 0 < Hx i := fun i ↦ lt_of_lt_of_le hδ (hHx_ge i)
  have hHhat_pos : ∀ i, 0 < HhatX i := fun i ↦ lt_of_lt_of_le (hHx_pos i) (hH_le i)
  have hdirect : diagNormSq (diagInv Hx) VxPrev ≤ (100 / 21) * (b * G * D / η) := by
    have h1 := diagNormSq_inv_le_div hδ hHx_ge VxPrev
    have hsq : ‖VxPrev‖ ^ 2 ≤ G * (2 * L * D) := by
      rw [sq]; exact mul_le_mul hVxPrev_G hVxPrev_lip (norm_nonneg _) hG.le
    have h2 : G * (2 * L * D) / δ ≤ (2 / 3) * (G * D / η) := by
      rw [mul_div_assoc', div_le_div_iff₀ hδ hη]
      linarith [mul_le_mul_of_nonneg_left hstep_eta (show 0 ≤ 2 * G * D by positivity)]
    have hm : (2 / 3) * (G * D / η) ≤ (100 / 21) * (b * G * D / η) := by
      have h := mul_le_mul_of_nonneg_right (show (2 / 3 : ℝ) ≤ (100 / 21) * b by linarith)
        (show 0 ≤ G * D / η by positivity)
      linarith [show (100 / 21 : ℝ) * b * (G * D / η) = (100 / 21) * (b * G * D / η) by ring]
    exact h1.trans ((div_le_div_of_nonneg_right hsq hδ.le).trans (h2.trans hm))
  have hbridge : 0 ≤ (diagNormSq HhatX (xPrev - xStar) - diagNormSq HhatX (xNext - xStar)) / η ^ 2 +
      (200 / 7) * (b * G * D / η) := by
    have hdiff_id : diagNormSq HhatX (xNext - xStar) - diagNormSq HhatX (xPrev - xStar) =
        η * ⟪mHatCur, (xNext - xStar) + (xPrev - xStar)⟫_ℝ := by
      simp only [diagNormSq_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, PiLp.add_apply, PiLp.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hxi : xNext i = xPrev i + η * ((HhatX i)⁻¹ * mHatCur i) := by
        rw [hx_rec]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, diagMul_apply,
          diagInv_apply]
      rw [hxi]; field_simp [(hHhat_pos i).ne']; ring
    have hsum_dist : ‖(xNext - xStar) + (xPrev - xStar)‖ ≤ 4 * D :=
      (norm_add_le _ _).trans (by linarith)
    have hcs := mul_le_mul_of_nonneg_left
      ((real_inner_le_norm mHatCur _).trans (mul_le_mul hmHat_le hsum_dist (norm_nonneg _) hG.le))
      hη.le
    have h4GD := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ (200 / 7) * b by linarith)
      (show 0 ≤ η * G * D by positivity)
    have hnum : 0 ≤ (diagNormSq HhatX (xPrev - xStar) - diagNormSq HhatX (xNext - xStar)) +
        (200 / 7) * η * b * G * D := by
      linarith [show (200 / 7 : ℝ) * b * (η * G * D) = (200 / 7) * η * b * G * D by ring]
    have hdiv := div_le_div_of_nonneg_right hnum (sq_nonneg η)
    rw [zero_div, show ((diagNormSq HhatX (xPrev - xStar) - diagNormSq HhatX (xNext - xStar)) +
        (200 / 7) * η * b * G * D) / η ^ 2 =
        (diagNormSq HhatX (xPrev - xStar) - diagNormSq HhatX (xNext - xStar)) / η ^ 2 +
          (200 / 7) * (b * G * D / η) by field_simp [hη.ne']] at hdiv
    exact hdiv
  have hbridge_sc := mul_le_mul_of_nonneg_left hbridge (show (0 : ℝ) ≤ 954 / 637 by norm_num)
  have ht1 : 0 ≤ (30528 / 3185) *
      diagNormSq HhatX (diagMul (fun i ↦ (Hx i)⁻¹ - (HhatX i)⁻¹) mCur) :=
    mul_nonneg (by norm_num) (diagNormSq_nonneg (fun i ↦ (hHhat_pos i).le) _)
  have ht3 : 0 ≤ (30528 / 637) * diagNormSq (diagInv HhatX) (gHat - VxHat) :=
    mul_nonneg (by norm_num) (diagNormSq_nonneg (diagInv_nonneg hHhat_pos) _)
  have ht4 : 0 ≤ (159106 / 1911) * diagNormSq (diagInv Hx) (gPrev - VxPrev) :=
    mul_nonneg (by norm_num) (diagNormSq_nonneg (diagInv_nonneg hHx_pos) _)
  have ht5 : 0 ≤ (212 / 637) * (Sy / η ^ 2) := by positivity
  linarith [show (636100 / 13377 : ℝ) * b * G * D / η = (636100 / 13377) * (b * G * D / η) by ring]

end PointwiseEngine

end Papers.arxiv_2109_14213
