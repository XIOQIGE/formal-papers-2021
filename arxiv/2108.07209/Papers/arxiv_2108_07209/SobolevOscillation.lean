module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Dyda, Juha Lehrbäck, Antti V.
   Vähäkangas, "Fractional Poincar\'e and localized Hardy inequalities on metric spaces",
   arXiv:2108.07209, https://arxiv.org/abs/2108.07209, DOI:
   https://doi.org/10.1515/acv-2021-0069. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07209.SobolevChain

import TauCeti.MeasureTheory.Integral.Average

/-!
# Pointwise Sobolev–Maximal Oscillation Estimate

This module formalizes the index-splitting argument ($\Sigma' + \Sigma''$) of Theorem 3.4
(`main.tex`, lines 1049–1110) of Bartłomiej Dyda, Juha Lehrbäck, and Antti V. Vähäkangas,
*Fractional Poincaré and localized Hardy inequalities on metric spaces* (`arXiv:2108.07209`),
bounding `‖u x - u_{2B}‖ₑ` pointwise at open-ball Lebesgue points by a Riesz-potential interpolation
of `(⨍_{2B} g_{u,s,p,2B}^p)^{s/Q}` and `(M_{2B}^*(g_{u,s,p,2B}^p)(x))^{1/p^*}`.

## Main declarations

* `Papers.«arxiv-2108.07209».enorm_sub_setAverage_ball_le_sobolev_maximal`.

## Formalization notes

None.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_07209

section OscillationBound

private lemma ennreal_sum_add_tsum_nat_add (k : ℕ) (f : ℕ → ℝ≥0∞) :
    ∑ i ∈ Finset.range k, f i + ∑' i : ℕ, f (i + k) = ∑' i : ℕ, f i :=
  Summable.sum_add_tsum_nat_add' CompleteLattice.summable

private lemma geom_tsum_two_rpow_neg {α : ℝ} (hα : 0 < α) :
    (∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-α)) ^ m)) =
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-α))⁻¹) := by
  have hr_lt1 : (2 : ℝ) ^ (-α) < 1 := sub_pos.mp (one_sub_two_rpow_neg_pos hα)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_geometric_of_lt_one (by positivity) hr_lt1),
    tsum_geometric_of_lt_one (by positivity) hr_lt1]

private lemma geom_sum_range_two_rpow_neg_le {α : ℝ} (hα : 0 < α) (j₀ : ℕ) :
    (∑ j ∈ Finset.range j₀, ENNReal.ofReal (((2 : ℝ) ^ (-α)) ^ (j₀ - j))) ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-α))⁻¹) := by
  have hr_lt1 : (2 : ℝ) ^ (-α) < 1 := sub_pos.mp (one_sub_two_rpow_neg_pos hα)
  calc ∑ j ∈ Finset.range j₀, ENNReal.ofReal (((2 : ℝ) ^ (-α)) ^ (j₀ - j))
    _ ≤ ∑ j ∈ Finset.range j₀, ENNReal.ofReal (((2 : ℝ) ^ (-α)) ^ (j₀ - 1 - j)) :=
        Finset.sum_le_sum fun j _ ↦ ENNReal.ofReal_le_ofReal
          (pow_le_pow_of_le_one (by positivity) hr_lt1.le (by omega))
    _ = ∑ j ∈ Finset.range j₀, ENNReal.ofReal (((2 : ℝ) ^ (-α)) ^ j) :=
        Finset.sum_range_reflect (fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ (-α)) ^ j)) j₀
    _ ≤ ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-α)) ^ m) := sum_le_tsum _
    _ = ENNReal.ofReal ((1 - (2 : ℝ) ^ (-α))⁻¹) := geom_tsum_two_rpow_neg hα

private lemma exists_cutoff_index_sequence {c_D : ℝ≥0} {a : ℕ → ℝ≥0∞}
    (ha_doub : ∀ j : ℕ, 1 ≤ j → a j ≤ (c_D : ℝ≥0∞) * a (j + 1))
    (ha_tendsto : Tendsto a atTop (𝓝 0)) {A : ℝ≥0∞} (hA0 : A ≠ 0)
    (hA1 : A ≤ (c_D : ℝ≥0∞) ^ 3 * a 1) :
    ∃ j₀ : ℕ, 1 ≤ j₀ ∧ (c_D : ℝ≥0∞) ^ 2 * a j₀ ≤ A ∧ A ≤ (c_D : ℝ≥0∞) ^ 3 * a j₀ := by
  classical
  have hlim : Tendsto (fun j : ℕ ↦ (c_D : ℝ≥0∞) ^ 3 * a j) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := (c_D : ℝ≥0∞) ^ 3) ha_tendsto
      (Or.inr (ENNReal.pow_ne_top ENNReal.coe_ne_top))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr hA0)))
  let P : ℕ → Prop := fun k ↦ A ≤ (c_D : ℝ≥0∞) ^ 3 * a (k + 1)
  have hex : ∃ k : ℕ, ¬ P k := ⟨N, not_le.mpr (hN (N + 1) (Nat.le_succ N))⟩
  let m := Nat.find hex; have hm_spec : ¬ P m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hm0; rw [Nat.eq_zero_of_not_pos hm0] at hm_spec
    exact hm_spec (by simpa [P] using hA1)
  have hprev : P (m - 1) := not_not.mp (Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one))
  refine ⟨m, hm_pos, ?_, by simpa [P, Nat.sub_add_cancel hm_pos] using hprev⟩
  calc (c_D : ℝ≥0∞) ^ 2 * a m
    _ ≤ (c_D : ℝ≥0∞) ^ 2 * ((c_D : ℝ≥0∞) * a (m + 1)) := by gcongr; exact ha_doub m hm_pos
    _ = (c_D : ℝ≥0∞) ^ 3 * a (m + 1) := by ring
    _ ≤ A := (not_le.mp hm_spec).le

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma sobolev_first_sum_le {c_D c_σ : ℝ≥0} {Q p s σ : ℝ} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) (hRD : IsQuantReverseDoublingWith σ c_σ μ)
    (hp : 1 ≤ p) (hs : 0 < s) (hspQ : s * p < Q) {x₀ x : X} {r : ℝ} (hr : 0 < r)
    (hdiam : ENNReal.ofReal r < 2 * ediam (univ : Set X)) (hxB : x ∈ ball x₀ r) {u : X → ℝ}
    (hI0_pos : 0 < ∫⁻ y in ball x₀ (2 * r),
      fractionalSlobodeckijGrad μ s p (ball x₀ (2 * r)) u y ^ p ∂μ)
    (hI0_top : ∫⁻ y in ball x₀ (2 * r),
      fractionalSlobodeckijGrad μ s p (ball x₀ (2 * r)) u y ^ p ∂μ < ∞)
    (hMx_pos : 0 < ballUncenteredMaximalFunction μ (ball x₀ (2 * r))
      (fun y ↦ fractionalSlobodeckijGrad μ s p (ball x₀ (2 * r)) u y ^ p) x)
    (hMx_top : ballUncenteredMaximalFunction μ (ball x₀ (2 * r))
      (fun y ↦ fractionalSlobodeckijGrad μ s p (ball x₀ (2 * r)) u y ^ p) x < ∞)
    {j₀ : ℕ} (hj₀_ge1 : 1 ≤ j₀)
    (hj₀_hi : (∫⁻ y in ball x₀ (2 * r),
        fractionalSlobodeckijGrad μ s p (ball x₀ (2 * r)) u y ^ p ∂μ) /
      ballUncenteredMaximalFunction μ (ball x₀ (2 * r))
        (fun y ↦ fractionalSlobodeckijGrad μ s p (ball x₀ (2 * r)) u y ^ p) x ≤
      (c_D : ℝ≥0∞) ^ 3 * μ (sobolevChainBall x₀ x r j₀)) :
    let B₀ := ball x₀ (2 * r)
    let g₀ := fractionalSlobodeckijGrad μ s p B₀ u
    let pStar := Q * p / (Q - s * p)
    let c_σ' : ℝ := max 1 (c_σ : ℝ)
    (∑ j ∈ Finset.range j₀, μ (sobolevChainBall x₀ x r j) ^ (s / Q - 1 / p) *
        (∫⁻ y in sobolevChainBall x₀ x r j, g₀ y ^ p ∂μ) ^ (1 / p)) ≤
      ENNReal.ofReal ((2 ^ σ * c_σ' * (c_D : ℝ) ^ 3) ^ (1 / pStar) / (1 - 2 ^ (-(σ / pStar)))) *
        (∫⁻ y in B₀, g₀ y ^ p ∂μ) ^ (s / Q) *
        ballUncenteredMaximalFunction μ B₀ (fun y ↦ g₀ y ^ p) x ^ (1 / pStar) := by
  intro B₀ g₀ pStar c_σ'
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hQ_pos : 0 < Q := lt_of_le_of_lt (mul_nonneg hs.le hp_pos.le) hspQ
  have hσ_pos : 0 < σ := hRD.exp_pos; have hcD_pos : 0 < c_D := hD.pos
  have hpStar_pos : 0 < pStar := div_pos (mul_pos hQ_pos hp_pos) (sub_pos.mpr hspQ)
  let I₀ : ℝ≥0∞ := ∫⁻ y in B₀, g₀ y ^ p ∂μ
  let Mx : ℝ≥0∞ := ballUncenteredMaximalFunction μ B₀ (fun y ↦ g₀ y ^ p) x
  let cσ_nn : ℝ≥0 := max 1 c_σ
  have hcσ'_r : (0 : ℝ) < c_σ' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hj₀_ne0 : j₀ ≠ 0 := by omega
  have hBj0_eq : sobolevChainBall x₀ x r j₀ = ball x ((2 : ℝ) ^ (-(j₀ : ℤ)) * r) :=
    sobolevChainBall_of_ne_zero x₀ x r hj₀_ne0
  have hμj0_0 : μ (sobolevChainBall x₀ x r j₀) ≠ 0 := by
    rw [hBj0_eq]; exact hD.measure_ball_ne_zero x (by positivity)
  have hμj0_top : μ (sobolevChainBall x₀ x r j₀) ≠ ∞ := by
    rw [hBj0_eq]; exact hD.measure_ball_ne_top x (by positivity)
  have hlow_j : ∀ j ∈ Finset.range j₀,
      ENNReal.ofReal ((2 ^ σ * c_σ')⁻¹ * ((2 : ℝ) ^ σ) ^ (j₀ - j)) *
        μ (sobolevChainBall x₀ x r j₀) ≤ μ (sobolevChainBall x₀ x r j) := by
    intro j hj; rw [Finset.mem_range] at hj
    have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ σ := Real.rpow_pos_of_pos zero_lt_two _
    have hbase_le : ENNReal.ofReal ((2 ^ σ * c_σ')⁻¹ * ((2 : ℝ) ^ σ) ^ (j₀ - j)) *
        ((cσ_nn : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ) ^ (-σ)) ^ (j₀ - j))) ≤ 1 := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hinv_cancel : ((2 : ℝ) ^ σ) ^ (j₀ - j) * ((2 : ℝ) ^ (-σ)) ^ (j₀ - j) = 1 := by
        rw [← mul_pow, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_pow]
      calc (2 ^ σ * c_σ')⁻¹ * ((2 : ℝ) ^ σ) ^ (j₀ - j) * (c_σ' * ((2 : ℝ) ^ (-σ)) ^ (j₀ - j))
        _ = ((2 ^ σ * c_σ')⁻¹ * c_σ') *
              (((2 : ℝ) ^ σ) ^ (j₀ - j) * ((2 : ℝ) ^ (-σ)) ^ (j₀ - j)) := by ring
        _ = (2 ^ σ)⁻¹ * 1 := by rw [hinv_cancel]; field_simp [h2s_pos.ne', hcσ'_r.ne']
        _ ≤ 1 := by
            rw [mul_one]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow one_le_two hσ_pos.le)
    rcases eq_or_ne j 0 with rfl | hj_ne0
    · have hle_B1 : ENNReal.ofReal ((2 ^ σ * c_σ')⁻¹ * ((2 : ℝ) ^ σ) ^ j₀) *
          μ (sobolevChainBall x₀ x r j₀) ≤ μ (sobolevChainBall x₀ x r 1) := by
        rcases eq_or_lt_of_le hj₀_ge1 with rfl | hj₀_gt1
        · simp only [pow_one, mul_inv_rev]
          have h1 : c_σ'⁻¹ * (2 ^ σ)⁻¹ * 2 ^ σ ≤ 1 := by
            rw [mul_assoc, inv_mul_cancel₀ h2s_pos.ne', mul_one]
            exact inv_le_one_of_one_le₀ (le_max_left (1 : ℝ) (c_σ : ℝ))
          exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal h1) _).trans_eq (by simp)
        · have hrev1 := sobolevChainBall_measure_rev_le hRD hr hdiam le_rfl hj₀_ge1
            (x₀ := x₀) (x := x)
          have hpow_shift : ((2 : ℝ) ^ σ) ^ j₀ = (2 : ℝ) ^ σ * ((2 : ℝ) ^ σ) ^ (j₀ - 1) := by
            conv_lhs => rw [show j₀ = (j₀ - 1) + 1 by omega, pow_succ']
          have hinv1 : ((2 : ℝ) ^ σ) ^ (j₀ - 1) * ((2 : ℝ) ^ (-σ)) ^ (j₀ - 1) = 1 := by
            rw [← mul_pow, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_pow]
          have hcancel1 : (2 ^ σ * c_σ')⁻¹ * ((2 : ℝ) ^ σ) ^ j₀ *
              (c_σ' * ((2 : ℝ) ^ (-σ)) ^ (j₀ - 1)) = 1 := by
            rw [hpow_shift]
            calc (2 ^ σ * c_σ')⁻¹ * ((2 : ℝ) ^ σ * ((2 : ℝ) ^ σ) ^ (j₀ - 1)) *
                  (c_σ' * ((2 : ℝ) ^ (-σ)) ^ (j₀ - 1))
              _ = ((2 ^ σ * c_σ')⁻¹ * (2 ^ σ * c_σ')) *
                    (((2 : ℝ) ^ σ) ^ (j₀ - 1) * ((2 : ℝ) ^ (-σ)) ^ (j₀ - 1)) := by ring
              _ = 1 := by rw [hinv1, inv_mul_cancel₀ (by positivity), mul_one]
          calc ENNReal.ofReal ((2 ^ σ * c_σ')⁻¹ * ((2 : ℝ) ^ σ) ^ j₀) *
                μ (sobolevChainBall x₀ x r j₀)
            _ ≤ ENNReal.ofReal ((2 ^ σ * c_σ')⁻¹ * ((2 : ℝ) ^ σ) ^ j₀) *
                  ((cσ_nn : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ) ^ (-σ)) ^ (j₀ - 1)) *
                    μ (sobolevChainBall x₀ x r 1)) := by gcongr
            _ = ENNReal.ofReal ((2 ^ σ * c_σ')⁻¹ * ((2 : ℝ) ^ σ) ^ j₀ *
                  (c_σ' * ((2 : ℝ) ^ (-σ)) ^ (j₀ - 1))) * μ (sobolevChainBall x₀ x r 1) := by
                rw [show (cσ_nn : ℝ≥0∞) = ENNReal.ofReal c_σ' by
                      rw [← ENNReal.ofReal_coe_nnreal]; rfl,
                  ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_mul (by positivity), mul_assoc]
            _ = μ (sobolevChainBall x₀ x r 1) := by rw [hcancel1, ENNReal.ofReal_one, one_mul]
      simpa only [Nat.sub_zero] using
        hle_B1.trans (measure_mono (sobolevChainBall_succ_subset hr hxB 0))
    · calc ENNReal.ofReal ((2 ^ σ * c_σ')⁻¹ * ((2 : ℝ) ^ σ) ^ (j₀ - j)) *
            μ (sobolevChainBall x₀ x r j₀)
        _ ≤ (ENNReal.ofReal ((2 ^ σ * c_σ')⁻¹ * ((2 : ℝ) ^ σ) ^ (j₀ - j)) *
              ((cσ_nn : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ) ^ (-σ)) ^ (j₀ - j)))) *
              μ (sobolevChainBall x₀ x r j) := by
            rw [mul_assoc]; gcongr
            exact sobolevChainBall_measure_rev_le hRD hr hdiam (Nat.pos_of_ne_zero hj_ne0) hj.le
        _ ≤ 1 * μ (sobolevChainBall x₀ x r j) := by gcongr
        _ = μ (sobolevChainBall x₀ x r j) := one_mul _
  have hterm_j : ∀ j ∈ Finset.range j₀,
      μ (sobolevChainBall x₀ x r j) ^ (s / Q - 1 / p) *
        (∫⁻ y in sobolevChainBall x₀ x r j, g₀ y ^ p ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal ((2 ^ σ * c_σ' * (c_D : ℝ) ^ 3) ^ (1 / pStar)) *
        ENNReal.ofReal (((2 : ℝ) ^ (-(σ / pStar))) ^ (j₀ - j)) *
        I₀ ^ (s / Q) * Mx ^ (1 / pStar) := by
    intro j hj
    have hcD_r : (0 : ℝ) < c_D := by exact_mod_cast hcD_pos
    have hexp_neg : s / Q - 1 / p = -(1 / pStar) := by
      dsimp [pStar]; field_simp [hQ_pos.ne', hp_pos.ne', (sub_pos.mpr hspQ).ne']; ring
    have hrpow_pos := ENNReal.rpow_le_rpow (hlow_j j hj) (one_div_nonneg.mpr hpStar_pos.le)
    have hrpow_neg : μ (sobolevChainBall x₀ x r j) ^ (-(1 / pStar)) ≤
        (ENNReal.ofReal ((2 ^ σ * c_σ')⁻¹ * ((2 : ℝ) ^ σ) ^ (j₀ - j)) *
          μ (sobolevChainBall x₀ x r j₀)) ^ (-(1 / pStar)) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]; exact ENNReal.inv_le_inv.mpr hrpow_pos
    rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hμj0_top] at hrpow_neg
    have hfactor_eq : (ENNReal.ofReal ((2 ^ σ * c_σ')⁻¹ * ((2 : ℝ) ^ σ) ^ (j₀ - j))) ^
        (-(1 / pStar)) = ENNReal.ofReal ((2 ^ σ * c_σ') ^ (1 / pStar)) *
          ENNReal.ofReal (((2 : ℝ) ^ (-(σ / pStar))) ^ (j₀ - j)) := by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
        ← Real.rpow_neg (by positivity), neg_neg, ← Real.rpow_natCast ((2 : ℝ) ^ σ) (j₀ - j),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(σ / pStar))) (j₀ - j), ← Real.rpow_mul zero_le_two]
      congr 2; ring
    have hAx0 : (I₀ / Mx) ≠ 0 := (ENNReal.div_pos hI0_pos.ne' hMx_top.ne).ne'
    have h2 : (μ (sobolevChainBall x₀ x r j₀))⁻¹ ≤ (c_D : ℝ≥0∞) ^ 3 * (Mx / I₀) := by
      have hAx_inv : (I₀ / Mx)⁻¹ = Mx / I₀ := ENNReal.inv_div (.inl hMx_top.ne) (.inl hMx_pos.ne')
      have h1 : (I₀ / Mx) * (μ (sobolevChainBall x₀ x r j₀))⁻¹ ≤ (c_D : ℝ≥0∞) ^ 3 :=
        (mul_le_mul_left hj₀_hi _).trans_eq (by
          rw [mul_assoc, ENNReal.mul_inv_cancel hμj0_0 hμj0_top, mul_one])
      calc (μ (sobolevChainBall x₀ x r j₀))⁻¹
        _ = (Mx / I₀) * ((I₀ / Mx) * (μ (sobolevChainBall x₀ x r j₀))⁻¹) := by
            rw [← hAx_inv, ← mul_assoc, ENNReal.inv_mul_cancel hAx0
              (ENNReal.div_ne_top hI0_top.ne hMx_pos.ne'), one_mul]
        _ ≤ (c_D : ℝ≥0∞) ^ 3 * (Mx / I₀) := (mul_le_mul_right h1 _).trans_eq (by ring)
    have hμj0_hi : μ (sobolevChainBall x₀ x r j₀) ^ (-(1 / pStar)) ≤
        ENNReal.ofReal (((c_D : ℝ) ^ 3) ^ (1 / pStar)) * (Mx / I₀) ^ (1 / pStar) := by
      rw [ENNReal.rpow_neg, ← ENNReal.inv_rpow]
      refine (ENNReal.rpow_le_rpow h2 (one_div_nonneg.mpr hpStar_pos.le)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpStar_pos.le),
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_rpow_of_pos (by positivity)]
    have hI0_merge : (Mx / I₀) ^ (1 / pStar) * I₀ ^ (1 / p) = I₀ ^ (s / Q) * Mx ^ (1 / pStar) := by
      rw [ENNReal.div_eq_inv_mul,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpStar_pos.le),
        ENNReal.inv_rpow, ← ENNReal.rpow_neg, mul_comm (I₀ ^ (-(1 / pStar))), mul_assoc,
        ← ENNReal.rpow_add _ _ hI0_pos.ne' hI0_top.ne, add_comm (-(1 / pStar)),
        ← sub_eq_add_neg, show 1 / p - 1 / pStar = s / Q by linarith, mul_comm]
    have hconst_merge : ENNReal.ofReal ((2 ^ σ * c_σ') ^ (1 / pStar)) *
        ENNReal.ofReal (((c_D : ℝ) ^ 3) ^ (1 / pStar)) =
        ENNReal.ofReal ((2 ^ σ * c_σ' * (c_D : ℝ) ^ 3) ^ (1 / pStar)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
    have hrpow_prod : μ (sobolevChainBall x₀ x r j) ^ (-(1 / pStar)) ≤
        (ENNReal.ofReal ((2 ^ σ * c_σ') ^ (1 / pStar)) *
          ENNReal.ofReal (((2 : ℝ) ^ (-(σ / pStar))) ^ (j₀ - j))) *
        (ENNReal.ofReal (((c_D : ℝ) ^ 3) ^ (1 / pStar)) * (Mx / I₀) ^ (1 / pStar)) :=
      (hrpow_neg.trans_eq (by rw [hfactor_eq])).trans (mul_le_mul_right hμj0_hi _)
    calc μ (sobolevChainBall x₀ x r j) ^ (s / Q - 1 / p) *
          (∫⁻ y in sobolevChainBall x₀ x r j, g₀ y ^ p ∂μ) ^ (1 / p)
      _ ≤ ((ENNReal.ofReal ((2 ^ σ * c_σ') ^ (1 / pStar)) *
            ENNReal.ofReal (((2 : ℝ) ^ (-(σ / pStar))) ^ (j₀ - j))) *
            (ENNReal.ofReal (((c_D : ℝ) ^ 3) ^ (1 / pStar)) * (Mx / I₀) ^ (1 / pStar))) *
            I₀ ^ (1 / p) := by
          rw [hexp_neg]; gcongr
          exact lintegral_mono_set (sobolevChainBall_subset_two_ball hr hxB j)
      _ = ENNReal.ofReal ((2 ^ σ * c_σ' * (c_D : ℝ) ^ 3) ^ (1 / pStar)) *
            ENNReal.ofReal (((2 : ℝ) ^ (-(σ / pStar))) ^ (j₀ - j)) *
            I₀ ^ (s / Q) * Mx ^ (1 / pStar) := by
          calc _ = (ENNReal.ofReal ((2 ^ σ * c_σ') ^ (1 / pStar)) *
                ENNReal.ofReal (((c_D : ℝ) ^ 3) ^ (1 / pStar))) *
                ENNReal.ofReal (((2 : ℝ) ^ (-(σ / pStar))) ^ (j₀ - j)) *
                ((Mx / I₀) ^ (1 / pStar) * I₀ ^ (1 / p)) := by ring
            _ = _ := by rw [hconst_merge, hI0_merge]; ring
  have h1 := one_sub_two_rpow_neg_pos (div_pos hσ_pos hpStar_pos)
  have hcD_r : (0 : ℝ) < c_D := by exact_mod_cast hcD_pos
  calc ∑ j ∈ Finset.range j₀, μ (sobolevChainBall x₀ x r j) ^ (s / Q - 1 / p) *
        (∫⁻ y in sobolevChainBall x₀ x r j, g₀ y ^ p ∂μ) ^ (1 / p)
    _ ≤ (ENNReal.ofReal ((2 ^ σ * c_σ' * (c_D : ℝ) ^ 3) ^ (1 / pStar)) *
          I₀ ^ (s / Q) * Mx ^ (1 / pStar)) *
          ∑ j ∈ Finset.range j₀, ENNReal.ofReal (((2 : ℝ) ^ (-(σ / pStar))) ^ (j₀ - j)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j hj ↦ (hterm_j j hj).trans_eq (by ring)
    _ ≤ (ENNReal.ofReal ((2 ^ σ * c_σ' * (c_D : ℝ) ^ 3) ^ (1 / pStar)) *
          I₀ ^ (s / Q) * Mx ^ (1 / pStar)) *
          ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(σ / pStar)))⁻¹) := by
        gcongr; exact geom_sum_range_two_rpow_neg_le (div_pos hσ_pos hpStar_pos) j₀
    _ = ENNReal.ofReal ((2 ^ σ * c_σ' * (c_D : ℝ) ^ 3) ^ (1 / pStar) /
          (1 - 2 ^ (-(σ / pStar)))) * I₀ ^ (s / Q) * Mx ^ (1 / pStar) := by
        rw [div_eq_mul_inv ((2 ^ σ * c_σ' * (c_D : ℝ) ^ 3) ^ (1 / pStar)),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos h1]; ring

private lemma sobolev_second_sum_le {c_D c_σ : ℝ≥0} {Q p s σ : ℝ} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) (hRD : IsQuantReverseDoublingWith σ c_σ μ)
    (hp : 1 ≤ p) (hs : 0 < s) (hspQ : s * p < Q) {x₀ x : X} {r : ℝ} (hr : 0 < r)
    (hdiam : ENNReal.ofReal r < 2 * ediam (univ : Set X)) (hxB : x ∈ ball x₀ r) {u : X → ℝ}
    (hMx_pos : 0 < ballUncenteredMaximalFunction μ (ball x₀ (2 * r))
      (fun y ↦ fractionalSlobodeckijGrad μ s p (ball x₀ (2 * r)) u y ^ p) x)
    (hMx_top : ballUncenteredMaximalFunction μ (ball x₀ (2 * r))
      (fun y ↦ fractionalSlobodeckijGrad μ s p (ball x₀ (2 * r)) u y ^ p) x < ∞)
    {j₀ : ℕ} (hj₀_ge1 : 1 ≤ j₀)
    (hj₀_lo : (c_D : ℝ≥0∞) ^ 2 * μ (sobolevChainBall x₀ x r j₀) ≤
      (∫⁻ y in ball x₀ (2 * r),
        fractionalSlobodeckijGrad μ s p (ball x₀ (2 * r)) u y ^ p ∂μ) /
      ballUncenteredMaximalFunction μ (ball x₀ (2 * r))
        (fun y ↦ fractionalSlobodeckijGrad μ s p (ball x₀ (2 * r)) u y ^ p) x) :
    let B₀ := ball x₀ (2 * r)
    let g₀ := fractionalSlobodeckijGrad μ s p B₀ u
    let pStar := Q * p / (Q - s * p)
    let c_σ' : ℝ := max 1 (c_σ : ℝ)
    (∑' m : ℕ, μ (sobolevChainBall x₀ x r (j₀ + m)) ^ (s / Q - 1 / p) *
        (∫⁻ y in sobolevChainBall x₀ x r (j₀ + m), g₀ y ^ p ∂μ) ^ (1 / p)) ≤
      ENNReal.ofReal (c_σ' ^ (s / Q) / (1 - 2 ^ (-(σ * s / Q)))) *
        (∫⁻ y in B₀, g₀ y ^ p ∂μ) ^ (s / Q) *
        ballUncenteredMaximalFunction μ B₀ (fun y ↦ g₀ y ^ p) x ^ (1 / pStar) := by
  intro B₀ g₀ pStar c_σ'
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hQ_pos : 0 < Q := lt_of_le_of_lt (mul_nonneg hs.le hp_pos.le) hspQ
  have hσ_pos : 0 < σ := hRD.exp_pos
  have hpStar_pos : 0 < pStar := div_pos (mul_pos hQ_pos hp_pos) (sub_pos.mpr hspQ)
  have hexp_diff : 1 / p - s / Q = 1 / pStar := by
    dsimp [pStar]; field_simp [hp_pos.ne', hQ_pos.ne', (sub_pos.mpr hspQ).ne']
  let I₀ : ℝ≥0∞ := ∫⁻ y in B₀, g₀ y ^ p ∂μ
  let Mx : ℝ≥0∞ := ballUncenteredMaximalFunction μ B₀ (fun y ↦ g₀ y ^ p) x
  have hcσ'_r : (0 : ℝ) < c_σ' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hμj0_le_Ax : μ (sobolevChainBall x₀ x r j₀) ≤ I₀ / Mx :=
    (le_mul_of_one_le_left zero_le (one_le_pow₀ (by exact_mod_cast hD.one_le))).trans hj₀_lo
  have hterm_m : ∀ m : ℕ,
      μ (sobolevChainBall x₀ x r (j₀ + m)) ^ (s / Q - 1 / p) *
        (∫⁻ y in sobolevChainBall x₀ x r (j₀ + m), g₀ y ^ p ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (c_σ' ^ (s / Q)) *
        ENNReal.ofReal (((2 : ℝ) ^ (-(σ * s / Q))) ^ m) *
        I₀ ^ (s / Q) * Mx ^ (1 / pStar) := fun m ↦ by
    have hjm0 : j₀ + m ≠ 0 := by omega
    have hBjm_eq : sobolevChainBall x₀ x r (j₀ + m) =
        ball x ((2 : ℝ) ^ (-((j₀ + m : ℕ) : ℤ)) * r) :=
      sobolevChainBall_of_ne_zero x₀ x r hjm0
    have hμ_0 : μ (sobolevChainBall x₀ x r (j₀ + m)) ≠ 0 := by
      rw [hBjm_eq]; exact hD.measure_ball_ne_zero x (by positivity)
    have hμ_top : μ (sobolevChainBall x₀ x r (j₀ + m)) ≠ ∞ := by
      rw [hBjm_eq]; exact hD.measure_ball_ne_top x (by positivity)
    have hterm_eq : μ (sobolevChainBall x₀ x r (j₀ + m)) ^ (s / Q - 1 / p) *
        (∫⁻ y in sobolevChainBall x₀ x r (j₀ + m), g₀ y ^ p ∂μ) ^ (1 / p) =
        μ (sobolevChainBall x₀ x r (j₀ + m)) ^ (s / Q) *
          (⨍⁻ y in sobolevChainBall x₀ x r (j₀ + m), g₀ y ^ p ∂μ) ^ (1 / p) := by
      rw [setLAverage_eq, ENNReal.div_eq_inv_mul,
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp_pos.le),
        ENNReal.inv_rpow, ← ENNReal.rpow_neg, ← mul_assoc,
        ← ENNReal.rpow_add _ _ hμ_0 hμ_top, ← sub_eq_add_neg]
    have havg_le_Mx : ⨍⁻ y in sobolevChainBall x₀ x r (j₀ + m), g₀ y ^ p ∂μ ≤ Mx := by
      have h1 := setLAverage_le_ballUncenteredMaximalFunction μ B₀ (fun y ↦ g₀ y ^ p)
        (by positivity : 0 < (2 : ℝ) ^ (-((j₀ + m : ℕ) : ℤ)) * r)
        (mem_ball_self (by positivity))
        (hBjm_eq ▸ sobolevChainBall_subset_two_ball hr hxB (j₀ + m))
      rw [← hBjm_eq] at h1; simpa only [eNorm_eq_self] using h1
    have hrev_m : μ (sobolevChainBall x₀ x r (j₀ + m)) ≤
        ((max 1 c_σ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ) ^ (-σ)) ^ m) *
          μ (sobolevChainBall x₀ x r j₀) := by
      simpa only [Nat.add_sub_cancel_left] using
        sobolevChainBall_measure_rev_le hRD hr hdiam hj₀_ge1 (Nat.le_add_right j₀ m)
          (x₀ := x₀) (x := x)
    have hrpow_sQ := ENNReal.rpow_le_rpow hrev_m (div_nonneg hs.le hQ_pos.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hs.le hQ_pos.le),
      ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hs.le hQ_pos.le),
      ← ENNReal.ofReal_coe_nnreal] at hrpow_sQ
    change μ (sobolevChainBall x₀ x r (j₀ + m)) ^ (s / Q) ≤
      ENNReal.ofReal c_σ' ^ (s / Q) * ENNReal.ofReal (((2 : ℝ) ^ (-σ)) ^ m) ^ (s / Q) *
        μ (sobolevChainBall x₀ x r j₀) ^ (s / Q) at hrpow_sQ
    rw [ENNReal.ofReal_rpow_of_pos hcσ'_r, ENNReal.ofReal_rpow_of_pos (by positivity),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-σ)) m, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul zero_le_two,
      show -σ * (m : ℝ) * (s / Q) = -(σ * s / Q) * (m : ℝ) by ring,
      Real.rpow_mul zero_le_two (-(σ * s / Q)) (m : ℝ), Real.rpow_natCast] at hrpow_sQ
    have hμj0_sQ : μ (sobolevChainBall x₀ x r j₀) ^ (s / Q) ≤ (I₀ / Mx) ^ (s / Q) :=
      ENNReal.rpow_le_rpow hμj0_le_Ax (div_nonneg hs.le hQ_pos.le)
    have hI0_merge2 : (I₀ / Mx) ^ (s / Q) * Mx ^ (1 / p) = I₀ ^ (s / Q) * Mx ^ (1 / pStar) := by
      rw [ENNReal.div_eq_inv_mul,
        ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hs.le hQ_pos.le),
        ENNReal.inv_rpow, ← ENNReal.rpow_neg, mul_comm (Mx ^ (-(s / Q))), mul_assoc,
        ← ENNReal.rpow_add _ _ hMx_pos.ne' hMx_top.ne, add_comm, ← sub_eq_add_neg, hexp_diff]
    calc μ (sobolevChainBall x₀ x r (j₀ + m)) ^ (s / Q - 1 / p) *
          (∫⁻ y in sobolevChainBall x₀ x r (j₀ + m), g₀ y ^ p ∂μ) ^ (1 / p)
      _ ≤ (ENNReal.ofReal (c_σ' ^ (s / Q)) * ENNReal.ofReal (((2 : ℝ) ^ (-(σ * s / Q))) ^ m) *
            (I₀ / Mx) ^ (s / Q)) * Mx ^ (1 / p) := by
          rw [hterm_eq]; gcongr; exact hrpow_sQ.trans (mul_le_mul_right hμj0_sQ _)
      _ = ENNReal.ofReal (c_σ' ^ (s / Q)) * ENNReal.ofReal (((2 : ℝ) ^ (-(σ * s / Q))) ^ m) *
            I₀ ^ (s / Q) * Mx ^ (1 / pStar) := by
          rw [mul_assoc (ENNReal.ofReal _ * ENNReal.ofReal _), hI0_merge2]; ring
  have h2 := one_sub_two_rpow_neg_pos (div_pos (mul_pos hσ_pos hs) hQ_pos)
  calc ∑' m : ℕ, μ (sobolevChainBall x₀ x r (j₀ + m)) ^ (s / Q - 1 / p) *
        (∫⁻ y in sobolevChainBall x₀ x r (j₀ + m), g₀ y ^ p ∂μ) ^ (1 / p)
    _ ≤ (ENNReal.ofReal (c_σ' ^ (s / Q)) * I₀ ^ (s / Q) * Mx ^ (1 / pStar)) *
          ∑' m : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(σ * s / Q))) ^ m) := by
        rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum fun m ↦ (hterm_m m).trans_eq (by ring)
    _ = ENNReal.ofReal (c_σ' ^ (s / Q) / (1 - 2 ^ (-(σ * s / Q)))) *
          I₀ ^ (s / Q) * Mx ^ (1 / pStar) := by
        rw [geom_tsum_two_rpow_neg (div_pos (mul_pos hσ_pos hs) hQ_pos),
          div_eq_mul_inv (c_σ' ^ (s / Q)), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_inv_of_pos h2]; ring

private lemma sobolevOscillationConst_mul_rpow {c_D c_Q c_σ : ℝ≥0} {Q p s σ r : ℝ}
    (hQ : 0 < Q) (hp : 0 < p) (hs : 0 < s) (hspQ : s * p < Q) (hσ : 0 < σ) (hr : 0 < r)
    (hcD : 0 < c_D) (hcQ : 0 < c_Q) :
    let pStar := Q * p / (Q - s * p)
    (c_D : ℝ≥0∞) ^ 3 * ((2 : ℝ≥0∞) ^ s * ((c_D : ℝ≥0∞) ^ 2) ^ (1 / p)) *
      ENNReal.ofReal ((1 + (c_Q : ℝ)⁻¹) ^ (s / Q) * (2 * r) ^ s) *
      ENNReal.ofReal ((2 ^ σ * max 1 (c_σ : ℝ) * (c_D : ℝ) ^ 3) ^ (1 / pStar) /
          (1 - 2 ^ (-(σ / pStar))) +
        max 1 (c_σ : ℝ) ^ (s / Q) / (1 - 2 ^ (-(σ * s / Q)))) =
    ENNReal.ofReal (sobolevOscillationConst Q p s σ c_D c_Q c_σ) * ENNReal.ofReal (r ^ s) := by
  intro pStar
  have hpStar : 0 < pStar := div_pos (mul_pos hQ hp) (sub_pos.mpr hspQ)
  have h1 := one_sub_two_rpow_neg_pos (div_pos hσ hpStar)
  have h2 := one_sub_two_rpow_neg_pos (div_pos (mul_pos hσ hs) hQ)
  have hcσ' : (0 : ℝ) < max 1 (c_σ : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcD_r : (0 : ℝ) < c_D := by exact_mod_cast hcD
  have hcQ_r : (0 : ℝ) < c_Q := by exact_mod_cast hcQ
  have hcD3 : (c_D : ℝ≥0∞) ^ 3 = ENNReal.ofReal ((c_D : ℝ) ^ 3) := by
    rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow]
  have hcD2 : ((c_D : ℝ≥0∞) ^ 2) ^ (1 / p) = ENNReal.ofReal (((c_D : ℝ) ^ 2) ^ (1 / p)) := by
    rw [← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow,
      ENNReal.ofReal_rpow_of_pos (by positivity)]
  have h2s : (2 : ℝ≥0∞) ^ s = ENNReal.ofReal ((2 : ℝ) ^ s) := by
    rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_pos zero_lt_two]
  rw [sobolevOscillationConst_def]; dsimp only [pStar]
  rw [hcD3, hcD2, h2s, Real.mul_rpow zero_le_two hr.le, ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [show (2 : ℝ) ^ (2 * s) = (2 : ℝ) ^ s * (2 : ℝ) ^ s by
    rw [← Real.rpow_add zero_lt_two]; congr 1; ring]; ring

/-- Pointwise maximal oscillation bound (`main.tex`, lines 1105–1110) at an open-ball Lebesgue
point `x ∈ ball x₀ r`. -/
theorem enorm_sub_setAverage_ball_le_sobolev_maximal [OpensMeasurableSpace X]
    {c_D c_Q c_σ : ℝ≥0} {Q p s σ : ℝ} {μ : Measure X}
    (hD : IsOpenBallDoublingWith c_D μ) (hRD : IsQuantReverseDoublingWith σ c_σ μ)
    (hQD : IsQuantDoublingWith Q c_Q μ) (hp : 1 ≤ p) (hs : 0 < s) (hspQ : s * p < Q)
    {x₀ : X} {r : ℝ} (hr : 0 < r) (hdiam : ENNReal.ofReal r < 2 * ediam (univ : Set X))
    {u : X → ℝ} (hu_int : IntegrableOnBalls μ u)
    (hI0_pos : 0 < ∫⁻ y in ball x₀ (2 * r),
      fractionalSlobodeckijGrad μ s p (ball x₀ (2 * r)) u y ^ p ∂μ)
    (hI0_top : ∫⁻ y in ball x₀ (2 * r),
      fractionalSlobodeckijGrad μ s p (ball x₀ (2 * r)) u y ^ p ∂μ < ∞)
    {x : X} (hxB : x ∈ ball x₀ r) (hx_leb : IsOpenBallLebesguePoint μ u x)
    (hMx_top : ballUncenteredMaximalFunction μ (ball x₀ (2 * r))
      (fun y ↦ fractionalSlobodeckijGrad μ s p (ball x₀ (2 * r)) u y ^ p) x < ∞) :
    ‖u x - ⨍ w in ball x₀ (2 * r), u w ∂μ‖ₑ ≤
      ENNReal.ofReal (sobolevOscillationConst Q p s σ c_D c_Q c_σ) * ENNReal.ofReal (r ^ s) *
        (⨍⁻ y in ball x₀ (2 * r),
          fractionalSlobodeckijGrad μ s p (ball x₀ (2 * r)) u y ^ p ∂μ) ^ (s / Q) *
        ballUncenteredMaximalFunction μ (ball x₀ (2 * r))
          (fun y ↦ fractionalSlobodeckijGrad μ s p (ball x₀ (2 * r)) u y ^ p) x ^
          (1 / (Q * p / (Q - s * p))) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hQ_pos : 0 < Q := hQD.exp_pos; have hσ_pos : 0 < σ := hRD.exp_pos
  have hcD_pos : 0 < c_D := hD.pos; have hcQ_pos : 0 < c_Q := hQD.const_pos
  let B₀ : Set X := ball x₀ (2 * r); let g₀ : X → ℝ≥0∞ := fractionalSlobodeckijGrad μ s p B₀ u
  let I₀ : ℝ≥0∞ := ∫⁻ y in B₀, g₀ y ^ p ∂μ
  let Mx : ℝ≥0∞ := ballUncenteredMaximalFunction μ B₀ (fun y ↦ g₀ y ^ p) x
  have havgB0_le_Mx : ⨍⁻ y in B₀, g₀ y ^ p ∂μ ≤ Mx := by
    simpa only [eNorm_eq_self] using setLAverage_le_ballUncenteredMaximalFunction μ B₀
      (fun y ↦ g₀ y ^ p) (by positivity : 0 < 2 * r)
      (ball_subset_ball (by linarith : r ≤ 2 * r) hxB) Subset.rfl
  have hMx_pos : 0 < Mx := by
    rw [setLAverage_eq] at havgB0_le_Mx
    exact (ENNReal.div_pos hI0_pos.ne' (hD.measure_ball_ne_top x₀ (by positivity))).trans_le
      havgB0_le_Mx
  have hB0_sub_8B1 : B₀ ⊆ ball x ((2 : ℝ) ^ 3 * ((2 : ℝ) ^ (-1 : ℤ) * r)) := fun z hz ↦ by
    simp only [mem_ball, B₀] at hz ⊢
    have hxx0 : dist x₀ x < r := by rw [dist_comm]; exact mem_ball.mp hxB
    have htri := dist_triangle z x₀ x; norm_num; linarith
  have hμB0_le_B1 : μ B₀ ≤ (c_D : ℝ≥0∞) ^ 3 * μ (sobolevChainBall x₀ x r 1) := by
    rw [sobolevChainBall_one]
    exact (measure_mono hB0_sub_8B1).trans (hD.measure_ball_two_pow_mul_le 3 x (by positivity))
  have hAx1 : I₀ / Mx ≤ (c_D : ℝ≥0∞) ^ 3 * μ (sobolevChainBall x₀ x r 1) := by
    have hI0_le : I₀ ≤ Mx * μ B₀ := by
      dsimp only [I₀]; rw [setLAverage_eq] at havgB0_le_Mx
      exact (ENNReal.div_le_iff_le_mul (.inl (hD.measure_ball_ne_zero x₀ (by positivity)))
        (.inl (hD.measure_ball_ne_top x₀ (by positivity)))).mp havgB0_le_Mx
    exact (ENNReal.div_le_of_le_mul' hI0_le).trans hμB0_le_B1
  have hdoub1 : ∀ j : ℕ, 1 ≤ j →
      μ (sobolevChainBall x₀ x r j) ≤ (c_D : ℝ≥0∞) * μ (sobolevChainBall x₀ x r (j + 1)) := by
    intro j hj; have hj0 : j ≠ 0 := by omega
    rw [sobolevChainBall_of_ne_zero _ _ _ hj0,
      sobolevChainBall_of_ne_zero _ _ _ (Nat.succ_ne_zero j)]
    push_cast
    have hrad_pos : 0 < (2 : ℝ)⁻¹ * ((2 : ℝ) ^ (-(j : ℤ)) * r) := by positivity
    rw [show -((j : ℤ) + 1) = -(j : ℤ) + (-1 : ℤ) by omega, zpow_add₀ two_ne_zero,
      zpow_neg_one, show (2 : ℝ) ^ (-(j : ℤ)) * (2 : ℝ)⁻¹ * r =
        (2 : ℝ)⁻¹ * ((2 : ℝ) ^ (-(j : ℤ)) * r) by ring]
    exact (hD.measure_ball_two_mul_le x hrad_pos).trans_eq' (by congr 2; ring)
  have htendsto : Tendsto (fun j : ℕ ↦ μ (sobolevChainBall x₀ x r j)) atTop (𝓝 0) := by
    have hr_lt1 : (2 : ℝ) ^ (-σ) < 1 := sub_pos.mp (one_sub_two_rpow_neg_pos hσ_pos)
    have hpow0 : Tendsto (fun j : ℕ ↦ ((2 : ℝ) ^ (-σ)) ^ (j - 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr_lt1).comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun a ha ↦ by omega⟩)
    have hlim : Tendsto (fun j : ℕ ↦
        ((max 1 c_σ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (((2 : ℝ) ^ (-σ)) ^ (j - 1)) *
          μ (sobolevChainBall x₀ x r 1)) atTop (𝓝 0) := by
      have h1 := ENNReal.Tendsto.const_mul (a := ((max 1 c_σ : ℝ≥0) : ℝ≥0∞))
        (by simpa using ENNReal.tendsto_ofReal hpow0) (Or.inr ENNReal.coe_ne_top)
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inr (hD.measure_ball_ne_top x (by positivity)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    exact sobolevChainBall_measure_rev_le hRD hr hdiam le_rfl hj (x₀ := x₀) (x := x)
  obtain ⟨j₀, hj₀_ge1, hj₀_lo, hj₀_hi⟩ := exists_cutoff_index_sequence hdoub1 htendsto
    (ENNReal.div_pos hI0_pos.ne' hMx_top.ne).ne' hAx1
  let term : ℕ → ℝ≥0∞ := fun j ↦
    μ (sobolevChainBall x₀ x r j) ^ (s / Q - 1 / p) *
      (∫⁻ y in sobolevChainBall x₀ x r j, g₀ y ^ p ∂μ) ^ (1 / p)
  let C_sum : ℝ :=
    (2 ^ σ * max 1 (c_σ : ℝ) * (c_D : ℝ) ^ 3) ^ (1 / (Q * p / (Q - s * p))) /
        (1 - 2 ^ (-(σ / (Q * p / (Q - s * p))))) +
      max 1 (c_σ : ℝ) ^ (s / Q) / (1 - 2 ^ (-(σ * s / Q)))
  have htsum_bound : ∑' j : ℕ, term j ≤
      ENNReal.ofReal C_sum * I₀ ^ (s / Q) * Mx ^ (1 / (Q * p / (Q - s * p))) := by
    have hpStar : 0 < Q * p / (Q - s * p) := div_pos (mul_pos hQ_pos hp_pos) (sub_pos.mpr hspQ)
    have hcD_r : (0 : ℝ) < c_D := by exact_mod_cast hcD_pos
    have hcσ' : (0 : ℝ) < max 1 (c_σ : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h1 := one_sub_two_rpow_neg_pos (div_pos hσ_pos hpStar)
    have h2 := one_sub_two_rpow_neg_pos (div_pos (mul_pos hσ_pos hs) hQ_pos)
    rw [← ennreal_sum_add_tsum_nat_add j₀ term]; simp_rw [Nat.add_comm _ j₀]
    dsimp only [term, g₀, B₀]
    refine (add_le_add
      (sobolev_first_sum_le hD hRD hp hs hspQ hr hdiam hxB hI0_pos hI0_top hMx_pos hMx_top
        hj₀_ge1 hj₀_hi)
      (sobolev_second_sum_le hD hRD hp hs hspQ hr hdiam hxB hMx_pos hMx_top
        hj₀_ge1 hj₀_lo)).trans_eq ?_
    dsimp only [C_sum]; rw [ENNReal.ofReal_add (by positivity) (by positivity)]; ring
  have havg_sQ : (μ B₀) ^ (-(s / Q)) * I₀ ^ (s / Q) = (⨍⁻ y in B₀, g₀ y ^ p ∂μ) ^ (s / Q) := by
    rw [setLAverage_eq, ENNReal.div_eq_inv_mul,
      ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hs.le hQ_pos.le),
      ENNReal.inv_rpow, ← ENNReal.rpow_neg]
  have hconst := sobolevOscillationConst_mul_rpow (c_σ := c_σ) hQ_pos hp_pos hs hspQ hσ_pos hr
    hcD_pos hcQ_pos
  let C_pre : ℝ≥0∞ := (c_D : ℝ≥0∞) ^ 3 * ((2 : ℝ≥0∞) ^ s * ((c_D : ℝ≥0∞) ^ 2) ^ (1 / p)) *
    ENNReal.ofReal ((1 + (c_Q : ℝ)⁻¹) ^ (s / Q) * (2 * r) ^ s)
  refine ((sobolev_dyadic_chain_le hD hQD hp hs hr hxB hu_int hx_leb).trans
    (mul_le_mul_right htsum_bound _)).trans_eq ?_
  calc (C_pre * (μ B₀) ^ (-(s / Q))) *
        (ENNReal.ofReal C_sum * I₀ ^ (s / Q) * Mx ^ (1 / (Q * p / (Q - s * p))))
    _ = (C_pre * ENNReal.ofReal C_sum) * ((μ B₀) ^ (-(s / Q)) * I₀ ^ (s / Q)) *
          Mx ^ (1 / (Q * p / (Q - s * p))) := by ring
    _ = ENNReal.ofReal (sobolevOscillationConst Q p s σ c_D c_Q c_σ) * ENNReal.ofReal (r ^ s) *
          (⨍⁻ y in B₀, g₀ y ^ p ∂μ) ^ (s / Q) * Mx ^ (1 / (Q * p / (Q - s * p))) := by
        dsimp only [C_pre, C_sum]; rw [hconst, havg_sQ]

end OscillationBound

end Papers.arxiv_2108_07209
