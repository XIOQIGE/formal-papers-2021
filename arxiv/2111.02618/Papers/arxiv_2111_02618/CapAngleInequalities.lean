module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Khalfallah, Bojana Purtić, and Miodrag
   Mateljević, "Schwarz-Pick Lemma for Harmonic and Hyperbolic Harmonic Functions",
   arXiv:2111.02618 (v1), https://arxiv.org/abs/2111.02618. Original paper copyright (c) 2021 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.BallVolumeRatio

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Spherical Cap Angle and Ball-Volume Ratio Inequalities

Sharp inequalities for the consecutive Euclidean unit-ball volume ratio
`ω_*(n) = ω_{n - 1} / ω_n`, the consecutive unit-sphere surface-area ratio
`σ_*(n) = σ_{n - 1} / σ_n`, and the inverse spherical cap colatitude angle `γ(a) ∈ [0, π]` solving
`normalizedSphericalCapArea n (γ(a)) = (1 + a) / 2` for `a ∈ [-1, 1]`.

1. **Borgwardt and Alzer bounds**: Borgwardt's two-sided estimate
   `√(n / (2π)) ≤ ω_*(n) ≤ √((n + 1) / (2π))` for `n ≥ 2`, Alzer's sharp refinement with constants
   `A = 1 / 2` and `B = π / 2 - 1`, and optimality characterizations of `1 / 2`, `π / 2 - 1` (for
   `n ≥ 1`), and `8 / π - 2` (for `n ≥ 2`).
2. **Sphere area ratio and cap-angle ODE**: the strict two-sided bounds
   `1 / 2 < √((n - 1) / 8) < σ_*(n) < (n - 1) / 4` for `n ≥ 4`, and the interior differential
   identity `σ_*(n) * γ'(a) * sin(γ(a))^(n - 2) = 1 / 2` on `(-1, 1)` for `n ≥ 2`.
3. **High-dimensional cap-angle inequalities (`n ≥ 4`)**: the cosine bound `-cos(γ(a)) ≤ a` on
   `[0, 1]` with strictness on `(0, 1)` and equality exclusively at `{0, 1}`, together with the
   sharp two-sided sine-power bounds
   `1 - a^2 ≤ sin(γ(a))^(n - 1) ≤ ((n - 1) / (4 * σ_*(n))) * (1 - a^2)` on `[-1, 1]` and their
   strict interior refinements and exact equality characterizations (`{-1, 0, 1}` on the lower
   bound and `{-1, 1}` on the upper bound).
4. **Low-dimensional comparison (`n = 3` and `n = 2`)**: the exact identity
   `sin(γ_3(a))^2 = 1 - a^2` on `[-1, 1]` and the planar reversal
   `sin(γ_2(a)) = cos(π * a / 2) ≤ 1 - a^2` on `[-1, 1]` with equality exclusively at
   `{-1, 0, 1}`.

## Main declarations

* `borgwardt_unitBallVolumeRatio_bounds`, `alzer_unitBallVolumeRatio_bounds`,
  `alzer_lower_const_best_possible`, `alzer_upper_const_best_possible_of_one_le`,
  `alzer_refined_upper_const_best_possible_of_two_le`.
* `unitSphereAreaRatio_bounds`, `mul_deriv_sphericalCapAngle_mul_sin_pow`.
* `neg_cos_sphericalCapAngle_le`, `neg_cos_sphericalCapAngle_lt_of_mem_Ioo`,
  `neg_cos_sphericalCapAngle_eq_iff`.
* `one_sub_sq_le_sin_sphericalCapAngle_pow`, `one_sub_sq_lt_sin_sphericalCapAngle_pow`,
  `sin_sphericalCapAngle_pow_eq_one_sub_sq_iff`,
  `sin_sphericalCapAngle_pow_le_mul_one_sub_sq`, `sin_sphericalCapAngle_pow_lt_mul_one_sub_sq`,
  `sin_sphericalCapAngle_pow_eq_mul_one_sub_sq_iff`.
* `sin_sphericalCapAngle_three_pow`, `sin_sphericalCapAngle_two_le_one_sub_sq`,
  `sin_sphericalCapAngle_two_lt_one_sub_sq`, `sin_sphericalCapAngle_two_eq_one_sub_sq_iff`.

## Source correspondence

* `main.tex` (`arXiv:2111.02618v1`):
  - Section 2 (`\label{inq1}`, lines 427–441):
    `one_sub_sq_le_sin_sphericalCapAngle_pow`, `one_sub_sq_lt_sin_sphericalCapAngle_pow`,
    `sin_sphericalCapAngle_pow_eq_one_sub_sq_iff`,
    `sin_sphericalCapAngle_pow_le_mul_one_sub_sq`, `sin_sphericalCapAngle_pow_lt_mul_one_sub_sq`,
    `sin_sphericalCapAngle_pow_eq_mul_one_sub_sq_iff`.
  - Section 2, low-dimensional remark (lines 447–454):
    `sin_sphericalCapAngle_three_pow`, `sin_sphericalCapAngle_two_le_one_sub_sq`,
    `sin_sphericalCapAngle_two_lt_one_sub_sq`, `sin_sphericalCapAngle_two_eq_one_sub_sq_iff`.
  - Section 3 (`\label{ineqbor}`, lines 668–816):
    `borgwardt_unitBallVolumeRatio_bounds`, `alzer_unitBallVolumeRatio_bounds`,
    `alzer_lower_const_best_possible`, `alzer_upper_const_best_possible_of_one_le`,
    `alzer_refined_upper_const_best_possible_of_two_le`, `unitSphereAreaRatio_bounds`,
    `mul_deriv_sphericalCapAngle_mul_sin_pow`, `neg_cos_sphericalCapAngle_le`,
    `neg_cos_sphericalCapAngle_lt_of_mem_Ioo`, `neg_cos_sphericalCapAngle_eq_iff`.
-/

public section
noncomputable section
namespace Papers.arxiv_2111_02618

open Filter Metric Real Set
open scoped Topology

/-! ### Borgwardt and Alzer Bounds for Consecutive Unit-Ball Volume Ratios -/

/-- Borgwardt's two-sided inequality for the consecutive Euclidean unit-ball volume ratio in
dimensions `n ≥ 2`: `√(n / (2 * π)) ≤ unitBallVolumeRatio n ≤ √((n + 1) / (2 * π))`. -/
theorem borgwardt_unitBallVolumeRatio_bounds {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt ((n : ℝ) / (2 * Real.pi)) ≤ Metric.unitBallVolumeRatio n ∧
      Metric.unitBallVolumeRatio n ≤ Real.sqrt (((n : ℝ) + 1) / (2 * Real.pi)) :=
  Metric.unitBallVolumeRatio_borgwardt_bounds (by omega)

/-- Alzer's two-sided inequality for the consecutive Euclidean unit-ball volume ratio in dimensions
`n ≥ 2`:
`√((n + 1 / 2) / (2 * π)) ≤ unitBallVolumeRatio n ≤ √((n + (π / 2 - 1)) / (2 * π))`. -/
theorem alzer_unitBallVolumeRatio_bounds {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt (((n : ℝ) + 1 / 2) / (2 * Real.pi)) ≤ Metric.unitBallVolumeRatio n ∧
      Metric.unitBallVolumeRatio n ≤
        Real.sqrt (((n : ℝ) + (Real.pi / 2 - 1)) / (2 * Real.pi)) :=
  Metric.unitBallVolumeRatio_alzer_bounds (by omega)

/-- Optimality of the lower constant `1 / 2` in Alzer's bound across `n ≥ 2`: for every `A' : ℝ`,
`√((n + A') / (2 * π)) ≤ unitBallVolumeRatio n` holds for all `n ≥ 2` if and only if
`A' ≤ 1 / 2`. -/
theorem alzer_lower_const_best_possible (A' : ℝ) :
    (∀ n : ℕ, 2 ≤ n →
        Real.sqrt (((n : ℝ) + A') / (2 * Real.pi)) ≤ Metric.unitBallVolumeRatio n) ↔
      A' ≤ 1 / 2 := by
  have hpi2 : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  constructor
  · intro h
    refine ge_of_tendsto Metric.tendsto_two_pi_mul_unitBallVolumeRatio_sq_sub ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (-A')
    filter_upwards [eventually_ge_atTop (max 2 N)] with n hn
    have hn2 : 2 ≤ n := le_trans (le_max_left 2 N) hn
    have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right 2 N) hn
    have hnum_nn : 0 ≤ (n : ℝ) + A' := by linarith
    have hle := h n hn2
    have hsq : ((n : ℝ) + A') / (2 * Real.pi) ≤ Metric.unitBallVolumeRatio n ^ 2 := by
      have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      rwa [Real.sq_sqrt (div_nonneg hnum_nn hpi2.le)] at hpow
    have hmul := mul_le_mul_of_nonneg_left hsq hpi2.le
    rw [mul_div_cancel₀ _ hpi2.ne'] at hmul
    linarith
  · intro hA n hn
    refine le_trans (Real.sqrt_le_sqrt ?_) (alzer_unitBallVolumeRatio_bounds hn).1
    exact div_le_div_of_nonneg_right (by linarith) hpi2.le

/-- Optimality of the upper constant `π / 2 - 1` in Alzer's bound across `n ≥ 1` (with equality at
`n = 1`): for every `B' : ℝ`, `unitBallVolumeRatio n ≤ √((n + B') / (2 * π))` holds for all
`n ≥ 1` if and only if `π / 2 - 1 ≤ B'`. -/
theorem alzer_upper_const_best_possible_of_one_le (B' : ℝ) :
    (∀ n : ℕ, 1 ≤ n →
        Metric.unitBallVolumeRatio n ≤ Real.sqrt (((n : ℝ) + B') / (2 * Real.pi))) ↔
      Real.pi / 2 - 1 ≤ B' := by
  have hpi2 : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  constructor
  · intro h
    have h1 := h 1 le_rfl
    rw [Metric.unitBallVolumeRatio_one, Nat.cast_one] at h1
    have hpos : (0 : ℝ) < Real.sqrt ((1 + B') / (2 * Real.pi)) :=
      lt_of_lt_of_le (by norm_num) h1
    have hdiv_pos : 0 < (1 + B') / (2 * Real.pi) := Real.sqrt_pos.mp hpos
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ (1 + B') / (2 * Real.pi) := by
      have hpow := pow_le_pow_left₀ (by norm_num) h1 2
      rwa [Real.sq_sqrt hdiv_pos.le] at hpow
    have hmul := mul_le_mul_of_nonneg_left hsq hpi2.le
    rw [mul_div_cancel₀ _ hpi2.ne'] at hmul
    linarith
  · intro hB n hn
    refine le_trans (Metric.unitBallVolumeRatio_alzer_bounds hn).2 (Real.sqrt_le_sqrt ?_)
    exact div_le_div_of_nonneg_right (by linarith) hpi2.le

/-- Optimality of the refined upper constant `8 / π - 2` in Alzer's bound restricted to dimensions
`n ≥ 2` (with equality at `n = 2`): for every `B' : ℝ`,
`unitBallVolumeRatio n ≤ √((n + B') / (2 * π))` holds for all `n ≥ 2` if and only if
`8 / π - 2 ≤ B'`. -/
theorem alzer_refined_upper_const_best_possible_of_two_le (B' : ℝ) :
    (∀ n : ℕ, 2 ≤ n →
        Metric.unitBallVolumeRatio n ≤ Real.sqrt (((n : ℝ) + B') / (2 * Real.pi))) ↔
      8 / Real.pi - 2 ≤ B' := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2 : 0 < 2 * Real.pi := mul_pos two_pos hpi_pos
  constructor
  · intro h
    have h2 := h 2 le_rfl
    rw [Metric.unitBallVolumeRatio_two, Nat.cast_ofNat] at h2
    have h2_pos : 0 < (2 : ℝ) / Real.pi := div_pos two_pos hpi_pos
    have hdiv_pos : 0 < (2 + B') / (2 * Real.pi) :=
      Real.sqrt_pos.mp (lt_of_lt_of_le h2_pos h2)
    have hsq : (2 / Real.pi) ^ 2 ≤ (2 + B') / (2 * Real.pi) := by
      have hpow := pow_le_pow_left₀ h2_pos.le h2 2
      rwa [Real.sq_sqrt hdiv_pos.le] at hpow
    have hmul := mul_le_mul_of_nonneg_left hsq hpi2.le
    rw [mul_div_cancel₀ _ hpi2.ne'] at hmul
    have hsimp : 2 * Real.pi * (2 / Real.pi) ^ 2 = 8 / Real.pi := by
      field_simp [hpi_pos.ne']; ring
    linarith
  · intro hB n hn
    refine le_trans (Metric.unitBallVolumeRatio_le_sqrt_add_eight_div_pi_sub_two hn)
      (Real.sqrt_le_sqrt ?_)
    exact div_le_div_of_nonneg_right (by linarith) hpi2.le

/-! ### Consecutive Sphere Area Ratio Bounds and Cap-Angle Differential Identity -/

/-- Strict two-sided bounds on the consecutive Euclidean unit-sphere surface-area ratio in
dimensions `n ≥ 4`:
`1 / 2 < √((n - 1) / 8) < unitSphereAreaRatio n < (n - 1) / 4`. -/
theorem unitSphereAreaRatio_bounds {n : ℕ} (hn : 4 ≤ n) :
    1 / 2 < Real.sqrt (((n : ℝ) - 1) / 8) ∧
      Real.sqrt (((n : ℝ) - 1) / 8) < Metric.unitSphereAreaRatio n ∧
      Metric.unitSphereAreaRatio n < ((n : ℝ) - 1) / 4 :=
  Metric.unitSphereAreaRatio_bounds_of_four_le hn

/-- Interior differential equation for the inverse spherical cap colatitude angle: for every
integer `n ≥ 2` and every `a ∈ (-1, 1)`, the product of `unitSphereAreaRatio n`,
`deriv (sphericalCapAngle n) a`, and `sin (sphericalCapAngle n a) ^ (n - 2)` equals `1 / 2`. -/
theorem mul_deriv_sphericalCapAngle_mul_sin_pow {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : a ∈ Ioo (-1 : ℝ) 1) :
    Metric.unitSphereAreaRatio n * deriv (Metric.sphericalCapAngle n) a *
        Real.sin (Metric.sphericalCapAngle n a) ^ (n - 2) = 1 / 2 := by
  rw [(Metric.hasDerivAt_sphericalCapAngle hn ha).deriv]
  have hσ : Metric.unitSphereAreaRatio n ≠ 0 := Metric.unitSphereAreaRatio_ne_zero hn
  have hsin : Real.sin (Metric.sphericalCapAngle n a) ^ (n - 2) ≠ 0 :=
    pow_ne_zero _ (Metric.sin_sphericalCapAngle_pos hn ha).ne'
  field_simp [hσ, hsin]

/-! ### Mean-Value Helpers for Concave and Inflection Profiles on `[0, 1]` -/

private lemma pos_on_Ioo_of_deriv_strictAntiOn {G G' : ℝ → ℝ}
    (hcont : ContinuousOn G (Icc (0 : ℝ) 1)) (h0 : G 0 = 0) (h1 : G 1 = 0)
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt G (G' x) x)
    (hanti : StrictAntiOn G' (Ioo (0 : ℝ) 1)) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    0 < G a := by
  by_contra hle
  push Not at hle
  obtain ⟨ξ₁, hξ₁, hEq₁⟩ := exists_hasDerivAt_eq_slope G G' ha.1
    (hcont.mono (Icc_subset_Icc_right ha.2.le))
    (fun x hx ↦ hderiv x ⟨hx.1, hx.2.trans ha.2⟩)
  obtain ⟨ξ₂, hξ₂, hEq₂⟩ := exists_hasDerivAt_eq_slope G G' ha.2
    (hcont.mono (Icc_subset_Icc_left ha.1.le))
    (fun x hx ↦ hderiv x ⟨ha.1.trans hx.1, hx.2⟩)
  have hξ₁_mem : ξ₁ ∈ Ioo (0 : ℝ) 1 := ⟨hξ₁.1, hξ₁.2.trans ha.2⟩
  have hξ₂_mem : ξ₂ ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans hξ₂.1, hξ₂.2⟩
  have hlt : G' ξ₂ < G' ξ₁ := hanti hξ₁_mem hξ₂_mem (hξ₁.2.trans hξ₂.1)
  have hG'₁ : G' ξ₁ ≤ 0 := by
    rw [hEq₁, h0, sub_zero, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg hle ha.1.le
  have hG'₂ : 0 ≤ G' ξ₂ := by
    rw [hEq₂, h1, zero_sub]
    exact div_nonneg (neg_nonneg.mpr hle) (sub_pos.mpr ha.2).le
  linarith

private lemma pos_on_Ioo_of_deriv2_strictAntiOn {f f' f'' : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc (0 : ℝ) 1)) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf'_cont : ContinuousOn f' (Ico (0 : ℝ) 1)) (hf'0 : f' 0 = 0)
    (hderiv2 : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f' (f'' x) x)
    (hanti2 : StrictAntiOn f'' (Ioo (0 : ℝ) 1))
    (hf''_pos : ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) δ₀, 0 < f'' x)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    0 < f a := by
  by_contra hle
  push Not at hle
  obtain ⟨δ₀, hδ₀, hf''_δ₀⟩ := hf''_pos
  set δ : ℝ := min δ₀ a / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hδ₀.1 ha.1)
  have hδ_lt_δ₀ : δ < δ₀ := (half_lt_self (lt_min hδ₀.1 ha.1)).trans_le (min_le_left δ₀ a)
  have hδ_lt_a : δ < a := (half_lt_self (lt_min hδ₀.1 ha.1)).trans_le (min_le_right δ₀ a)
  have hδ_lt_1 : δ < 1 := hδ_lt_a.trans ha.2
  have hf'_pos_Ioo : ∀ x ∈ Ioo (0 : ℝ) δ, 0 < f' x := by
    intro x hx
    obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope f' f'' hx.1
      (hf'_cont.mono fun y hy ↦ ⟨hy.1, hy.2.trans_lt (hx.2.trans hδ_lt_1)⟩)
      (fun y hy ↦ hderiv2 y ⟨hy.1, hy.2.trans (hx.2.trans hδ_lt_1)⟩)
    rw [hf'0, sub_zero, sub_zero, eq_div_iff hx.1.ne'] at hEq
    rw [← hEq]
    exact mul_pos (hf''_δ₀ ξ ⟨hξ.1, hξ.2.trans (hx.2.trans hδ_lt_δ₀)⟩) hx.1
  obtain ⟨c₁, hc₁, hEq₁⟩ := exists_hasDerivAt_eq_slope f f' hδ_pos
    (hcont.mono (Icc_subset_Icc_right hδ_lt_1.le))
    (fun x hx ↦ hderiv x ⟨hx.1, hx.2.trans hδ_lt_1⟩)
  have hc₁_pos_deriv : 0 < f' c₁ := hf'_pos_Ioo c₁ hc₁
  have hfδ_pos : 0 < f δ := by
    rw [h0, sub_zero, sub_zero, eq_div_iff hδ_pos.ne'] at hEq₁
    rw [← hEq₁]
    exact mul_pos hc₁_pos_deriv hδ_pos
  obtain ⟨c₂, hc₂, hEq₂⟩ := exists_hasDerivAt_eq_slope f f' hδ_lt_a
    (hcont.mono (Icc_subset_Icc hδ_pos.le ha.2.le))
    (fun x hx ↦ hderiv x ⟨hδ_pos.trans hx.1, hx.2.trans ha.2⟩)
  have hc₂_neg_deriv : f' c₂ < 0 := by
    rw [hEq₂]
    exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hδ_lt_a)
  obtain ⟨c₃, hc₃, hEq₃⟩ := exists_hasDerivAt_eq_slope f f' ha.2
    (hcont.mono (Icc_subset_Icc_left ha.1.le))
    (fun x hx ↦ hderiv x ⟨ha.1.trans hx.1, hx.2⟩)
  have hc₃_nonneg_deriv : 0 ≤ f' c₃ := by
    rw [hEq₃, h1, zero_sub]
    exact div_nonneg (neg_nonneg.mpr hle) (sub_pos.mpr ha.2).le
  have hc₁_lt_c₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
  have hc₂_lt_c₃ : c₂ < c₃ := hc₂.2.trans hc₃.1
  have hc₁_pos : 0 < c₁ := hc₁.1
  have hc₃_lt_1 : c₃ < 1 := hc₃.2
  have hc₂_lt_1 : c₂ < 1 := hc₂_lt_c₃.trans hc₃_lt_1
  obtain ⟨ζ₁, hζ₁, hEqζ₁⟩ := exists_hasDerivAt_eq_slope f' f'' hc₁_lt_c₂
    (hf'_cont.mono fun x hx ↦ ⟨(hc₁_pos.trans_le hx.1).le, hx.2.trans_lt hc₂_lt_1⟩)
    (fun x hx ↦ hderiv2 x ⟨hc₁_pos.trans hx.1, hx.2.trans hc₂_lt_1⟩)
  obtain ⟨ζ₂, hζ₂, hEqζ₂⟩ := exists_hasDerivAt_eq_slope f' f'' hc₂_lt_c₃
    (hf'_cont.mono fun x hx ↦ ⟨((hc₁_pos.trans hc₁_lt_c₂).trans_le hx.1).le,
      hx.2.trans_lt hc₃_lt_1⟩)
    (fun x hx ↦ hderiv2 x ⟨(hc₁_pos.trans hc₁_lt_c₂).trans hx.1, hx.2.trans hc₃_lt_1⟩)
  have hζ₁_neg : f'' ζ₁ < 0 := by
    rw [hEqζ₁]
    exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hc₁_lt_c₂)
  have hζ₂_pos : 0 < f'' ζ₂ := by
    rw [hEqζ₂]
    exact div_pos (by linarith) (sub_pos.mpr hc₂_lt_c₃)
  have hζ₁_mem : ζ₁ ∈ Ioo (0 : ℝ) 1 := ⟨hc₁_pos.trans hζ₁.1, hζ₁.2.trans hc₂_lt_1⟩
  have hζ₂_mem : ζ₂ ∈ Ioo (0 : ℝ) 1 :=
    ⟨(hc₁_pos.trans hc₁_lt_c₂).trans hζ₂.1, hζ₂.2.trans hc₃_lt_1⟩
  have hanti_ζ : f'' ζ₂ < f'' ζ₁ := hanti2 hζ₁_mem hζ₂_mem (hζ₁.2.trans hζ₂.1)
  linarith

/-! ### High-Dimensional Cosine and Sine-Power Cap-Angle Inequalities (`n ≥ 4`) -/

private lemma strictAntiOn_sin_sphericalCapAngle_Ico {n : ℕ} (hn : 2 ≤ n) :
    StrictAntiOn (fun a : ℝ ↦ Real.sin (Metric.sphericalCapAngle n a)) (Ico (0 : ℝ) 1) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  have ha₁_icc : a₁ ∈ Icc (0 : ℝ) 1 := ⟨ha₁.1, ha₁.2.le⟩
  have ha₂_icc : a₂ ∈ Icc (0 : ℝ) 1 := ⟨ha₂.1, ha₂.2.le⟩
  have hγ_lt : Metric.sphericalCapAngle n a₁ < Metric.sphericalCapAngle n a₂ :=
    Metric.strictMonoOn_sphericalCapAngle hn
      ⟨by linarith [ha₁.1], ha₁.2.le⟩ ⟨by linarith [ha₂.1], ha₂.2.le⟩ hlt
  have hγ₁ := Metric.sphericalCapAngle_mem_Icc_pi_div_two hn ha₁_icc
  have hγ₂ := Metric.sphericalCapAngle_mem_Icc_pi_div_two hn ha₂_icc
  have hanti_sin : StrictAntiOn Real.sin (Icc (Real.pi / 2) Real.pi) := by
    intro θ₁ hθ₁ θ₂ hθ₂ hθ_lt
    rw [← Real.sin_pi_sub θ₁, ← Real.sin_pi_sub θ₂]
    exact Real.strictMonoOn_sin
      ⟨by linarith [hθ₂.2, Real.pi_pos], by linarith [hθ₂.1]⟩
      ⟨by linarith [hθ₁.2, Real.pi_pos], by linarith [hθ₁.1]⟩
      (by linarith)
  exact hanti_sin hγ₁ hγ₂ hγ_lt

private lemma strictAntiOn_sin_pow_sphericalCapAngle_Ioo {n : ℕ} (hn : 4 ≤ n) :
    StrictAntiOn (fun a : ℝ ↦ Real.sin (Metric.sphericalCapAngle n a) ^ (n - 3))
      (Ioo (0 : ℝ) 1) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  have hn2 : 2 ≤ n := by omega
  have hsin_lt : Real.sin (Metric.sphericalCapAngle n a₂) <
      Real.sin (Metric.sphericalCapAngle n a₁) :=
    strictAntiOn_sin_sphericalCapAngle_Ico hn2 ⟨ha₁.1.le, ha₁.2⟩ ⟨ha₂.1.le, ha₂.2⟩ hlt
  have hsin_nn : 0 ≤ Real.sin (Metric.sphericalCapAngle n a₂) :=
    (Metric.sin_sphericalCapAngle_pos hn2 ⟨by linarith [ha₂.1], ha₂.2⟩).le
  exact pow_lt_pow_left₀ hsin_lt hsin_nn (by omega)

/-- Strict interior cosine inequality for the spherical cap angle in dimensions `n ≥ 4`: for every
`a ∈ (0, 1)`, `-cos (sphericalCapAngle n a) < a`. -/
theorem neg_cos_sphericalCapAngle_lt_of_mem_Ioo {n : ℕ} (hn : 4 ≤ n) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    -Real.cos (Metric.sphericalCapAngle n a) < a := by
  have hn2 : 2 ≤ n := by omega
  let G : ℝ → ℝ := fun x ↦ x + Real.cos (Metric.sphericalCapAngle n x)
  let G' : ℝ → ℝ := fun x ↦
    1 - 1 / (2 * Metric.unitSphereAreaRatio n *
      Real.sin (Metric.sphericalCapAngle n x) ^ (n - 3))
  have hG_cont : ContinuousOn G (Icc (0 : ℝ) 1) :=
    continuousOn_id.add <| Real.continuous_cos.comp_continuousOn <|
      (Metric.continuousOn_sphericalCapAngle hn2).mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hG0 : G 0 = 0 := by
    dsimp only [G]
    rw [Metric.sphericalCapAngle_zero hn2, Real.cos_pi_div_two, add_zero]
  have hG1 : G 1 = 0 := by
    dsimp only [G]
    rw [Metric.sphericalCapAngle_one hn2, Real.cos_pi]; ring
  have hG_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt G (G' x) x := by
    intro x hx
    have hx_mem : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hγ := Metric.hasDerivAt_sphericalCapAngle hn2 hx_mem
    have hcos : HasDerivAt (fun y ↦ Real.cos (Metric.sphericalCapAngle n y))
        (-Real.sin (Metric.sphericalCapAngle n x) *
          (1 / (2 * Metric.unitSphereAreaRatio n *
            Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2)))) x :=
      (Real.hasDerivAt_cos (Metric.sphericalCapAngle n x)).comp x hγ
    have hσ : Metric.unitSphereAreaRatio n ≠ 0 := Metric.unitSphereAreaRatio_ne_zero hn2
    have hsin : Real.sin (Metric.sphericalCapAngle n x) ≠ 0 :=
      (Metric.sin_sphericalCapAngle_pos hn2 hx_mem).ne'
    have hpow : Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2) =
        Real.sin (Metric.sphericalCapAngle n x) ^ (n - 3) *
          Real.sin (Metric.sphericalCapAngle n x) := by
      rw [← pow_succ, show n - 3 + 1 = n - 2 by omega]
    have hsimp : 1 + (-Real.sin (Metric.sphericalCapAngle n x) *
        (1 / (2 * Metric.unitSphereAreaRatio n *
          Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2)))) = G' x := by
      dsimp only [G']
      rw [hpow]
      field_simp [hσ, hsin]
      ring
    have hd : HasDerivAt G
        (1 + (-Real.sin (Metric.sphericalCapAngle n x) *
          (1 / (2 * Metric.unitSphereAreaRatio n *
            Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2))))) x :=
      (hasDerivAt_id' x).add hcos
    rwa [hsimp] at hd
  have hG'_anti : StrictAntiOn G' (Ioo (0 : ℝ) 1) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    have hσ_pos : 0 < 2 * Metric.unitSphereAreaRatio n :=
      mul_pos two_pos (Metric.unitSphereAreaRatio_pos hn2)
    have hp_lt := strictAntiOn_sin_pow_sphericalCapAngle_Ioo hn hx₁ hx₂ hlt
    have hp₂_pos : 0 < Real.sin (Metric.sphericalCapAngle n x₂) ^ (n - 3) :=
      pow_pos (Metric.sin_sphericalCapAngle_pos hn2 ⟨by linarith [hx₂.1], hx₂.2⟩) _
    have hden_lt : 2 * Metric.unitSphereAreaRatio n *
          Real.sin (Metric.sphericalCapAngle n x₂) ^ (n - 3) <
        2 * Metric.unitSphereAreaRatio n *
          Real.sin (Metric.sphericalCapAngle n x₁) ^ (n - 3) :=
      mul_lt_mul_of_pos_left hp_lt hσ_pos
    have hdiv_lt := one_div_lt_one_div_of_lt (mul_pos hσ_pos hp₂_pos) hden_lt
    dsimp only [G']
    linarith
  have hpos : 0 < G a := pos_on_Ioo_of_deriv_strictAntiOn hG_cont hG0 hG1 hG_deriv hG'_anti ha
  dsimp only [G] at hpos
  linarith

/-- Cosine inequality for the spherical cap angle in dimensions `n ≥ 4`: for every `a ∈ [0, 1]`,
`-cos (sphericalCapAngle n a) ≤ a`. -/
theorem neg_cos_sphericalCapAngle_le {n : ℕ} (hn : 4 ≤ n) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    -Real.cos (Metric.sphericalCapAngle n a) ≤ a := by
  have hn2 : 2 ≤ n := by omega
  rcases eq_or_lt_of_le ha.1 with rfl | ha0
  · rw [Metric.sphericalCapAngle_zero hn2, Real.cos_pi_div_two, neg_zero]
  · rcases eq_or_lt_of_le ha.2 with rfl | ha1
    · rw [Metric.sphericalCapAngle_one hn2, Real.cos_pi, neg_neg]
    · exact (neg_cos_sphericalCapAngle_lt_of_mem_Ioo hn ⟨ha0, ha1⟩).le

/-- Equality characterization for `-cos (sphericalCapAngle n a) ≤ a` on `[0, 1]` in dimensions
`n ≥ 4`: equality holds if and only if `a = 0` or `a = 1`. -/
theorem neg_cos_sphericalCapAngle_eq_iff {n : ℕ} (hn : 4 ≤ n) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    -Real.cos (Metric.sphericalCapAngle n a) = a ↔ a = 0 ∨ a = 1 := by
  have hn2 : 2 ≤ n := by omega
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · by_contra hne
    push Not at hne
    have ha_ioo : a ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ha.1 hne.1.symm, lt_of_le_of_ne ha.2 hne.2⟩
    exact (neg_cos_sphericalCapAngle_lt_of_mem_Ioo hn ha_ioo).ne hEq
  · rintro (rfl | rfl)
    · rw [Metric.sphericalCapAngle_zero hn2, Real.cos_pi_div_two, neg_zero]
    · rw [Metric.sphericalCapAngle_one hn2, Real.cos_pi, neg_neg]

private lemma one_sub_sq_lt_sin_sphericalCapAngle_pow_of_mem_Ioo_zero_one {n : ℕ} (hn : 4 ≤ n)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    1 - a ^ 2 < Real.sin (Metric.sphericalCapAngle n a) ^ (n - 1) := by
  have hn2 : 2 ≤ n := by omega
  let h : ℝ → ℝ := fun x ↦ Real.sin (Metric.sphericalCapAngle n x) ^ (n - 1) - 1 + x ^ 2
  let h' : ℝ → ℝ := fun x ↦
    ((n : ℝ) - 1) * Real.cos (Metric.sphericalCapAngle n x) /
      (2 * Metric.unitSphereAreaRatio n) + 2 * x
  let h'' : ℝ → ℝ := fun x ↦
    -((n : ℝ) - 1) /
      (4 * Metric.unitSphereAreaRatio n ^ 2 *
        Real.sin (Metric.sphericalCapAngle n x) ^ (n - 3)) + 2
  have hγ_cont : ContinuousOn (Metric.sphericalCapAngle n) (Icc (0 : ℝ) 1) :=
    (Metric.continuousOn_sphericalCapAngle hn2).mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hh_cont : ContinuousOn h (Icc (0 : ℝ) 1) :=
    (((Real.continuous_sin.comp_continuousOn hγ_cont).pow (n - 1)).sub continuousOn_const).add
      (continuousOn_id.pow 2)
  have hh0 : h 0 = 0 := by
    dsimp only [h]
    rw [Metric.sphericalCapAngle_zero hn2, Real.sin_pi_div_two, one_pow]; norm_num
  have hh1 : h 1 = 0 := by
    dsimp only [h]
    rw [Metric.sphericalCapAngle_one hn2, Real.sin_pi, zero_pow (by omega)]; norm_num
  have hh'_cont : ContinuousOn h' (Ico (0 : ℝ) 1) := by
    refine (((continuousOn_const.mul
      (Real.continuous_cos.comp_continuousOn hγ_cont)).div_const _).add
      (continuousOn_const.mul continuousOn_id)).mono Ico_subset_Icc_self
  have hh'0 : h' 0 = 0 := by
    dsimp only [h']
    rw [Metric.sphericalCapAngle_zero hn2, Real.cos_pi_div_two]; norm_num
  have hh_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt h (h' x) x := by
    intro x hx
    have hx_mem : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hγ := Metric.hasDerivAt_sphericalCapAngle hn2 hx_mem
    have hsin : HasDerivAt (fun y ↦ Real.sin (Metric.sphericalCapAngle n y))
        (Real.cos (Metric.sphericalCapAngle n x) *
          (1 / (2 * Metric.unitSphereAreaRatio n *
            Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2)))) x :=
      (Real.hasDerivAt_sin (Metric.sphericalCapAngle n x)).comp x hγ
    have hpow : HasDerivAt (fun y ↦ Real.sin (Metric.sphericalCapAngle n y) ^ (n - 1))
        (((n : ℝ) - 1) * Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2) *
          (Real.cos (Metric.sphericalCapAngle n x) *
            (1 / (2 * Metric.unitSphereAreaRatio n *
              Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2))))) x := by
      have hp := hsin.pow (n - 1)
      rw [show n - 1 - 1 = n - 2 by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hp
      exact hp
    have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      have hp := hasDerivAt_pow 2 x
      rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one] at hp
      exact hp
    have hd : HasDerivAt h
        (((n : ℝ) - 1) * Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2) *
          (Real.cos (Metric.sphericalCapAngle n x) *
            (1 / (2 * Metric.unitSphereAreaRatio n *
              Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2)))) + 2 * x) x :=
      (hpow.sub_const 1).add hsq
    have hσ : Metric.unitSphereAreaRatio n ≠ 0 := Metric.unitSphereAreaRatio_ne_zero hn2
    have hsin_ne : Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2) ≠ 0 :=
      pow_ne_zero _ (Metric.sin_sphericalCapAngle_pos hn2 hx_mem).ne'
    have hsimp : ((n : ℝ) - 1) * Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2) *
        (Real.cos (Metric.sphericalCapAngle n x) *
          (1 / (2 * Metric.unitSphereAreaRatio n *
            Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2)))) + 2 * x = h' x := by
      dsimp only [h']
      field_simp [hσ, hsin_ne]
    rwa [hsimp] at hd
  have hh'_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt h' (h'' x) x := by
    intro x hx
    have hx_mem : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hγ := Metric.hasDerivAt_sphericalCapAngle hn2 hx_mem
    have hcos : HasDerivAt (fun y ↦ Real.cos (Metric.sphericalCapAngle n y))
        (-Real.sin (Metric.sphericalCapAngle n x) *
          (1 / (2 * Metric.unitSphereAreaRatio n *
            Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2)))) x :=
      (Real.hasDerivAt_cos (Metric.sphericalCapAngle n x)).comp x hγ
    have hterm1 : HasDerivAt
        (fun y ↦ ((n : ℝ) - 1) * Real.cos (Metric.sphericalCapAngle n y) /
          (2 * Metric.unitSphereAreaRatio n))
        (((n : ℝ) - 1) * (-Real.sin (Metric.sphericalCapAngle n x) *
          (1 / (2 * Metric.unitSphereAreaRatio n *
            Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2)))) /
          (2 * Metric.unitSphereAreaRatio n)) x :=
      (hcos.const_mul ((n : ℝ) - 1)).div_const (2 * Metric.unitSphereAreaRatio n)
    have hterm2 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
      have hid := (hasDerivAt_id' x).const_mul (2 : ℝ)
      rwa [mul_one] at hid
    have hd : HasDerivAt h'
        (((n : ℝ) - 1) * (-Real.sin (Metric.sphericalCapAngle n x) *
          (1 / (2 * Metric.unitSphereAreaRatio n *
            Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2)))) /
          (2 * Metric.unitSphereAreaRatio n) + 2) x :=
      hterm1.add hterm2
    have hσ : Metric.unitSphereAreaRatio n ≠ 0 := Metric.unitSphereAreaRatio_ne_zero hn2
    have hsin_ne : Real.sin (Metric.sphericalCapAngle n x) ≠ 0 :=
      (Metric.sin_sphericalCapAngle_pos hn2 hx_mem).ne'
    have hpow : Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2) =
        Real.sin (Metric.sphericalCapAngle n x) ^ (n - 3) *
          Real.sin (Metric.sphericalCapAngle n x) := by
      rw [← pow_succ, show n - 3 + 1 = n - 2 by omega]
    have hsimp : ((n : ℝ) - 1) * (-Real.sin (Metric.sphericalCapAngle n x) *
        (1 / (2 * Metric.unitSphereAreaRatio n *
          Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2)))) /
        (2 * Metric.unitSphereAreaRatio n) + 2 = h'' x := by
      dsimp only [h'']
      rw [hpow]
      field_simp [hσ, hsin_ne]
      ring
    rwa [hsimp] at hd
  have hh''_anti : StrictAntiOn h'' (Ioo (0 : ℝ) 1) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hσ_pos : 0 < 4 * Metric.unitSphereAreaRatio n ^ 2 :=
      mul_pos (by norm_num) (pow_pos (Metric.unitSphereAreaRatio_pos hn2) 2)
    have hp_lt := strictAntiOn_sin_pow_sphericalCapAngle_Ioo hn hx₁ hx₂ hlt
    have hp₂_pos : 0 < Real.sin (Metric.sphericalCapAngle n x₂) ^ (n - 3) :=
      pow_pos (Metric.sin_sphericalCapAngle_pos hn2 ⟨by linarith [hx₂.1], hx₂.2⟩) _
    have hden_lt : 4 * Metric.unitSphereAreaRatio n ^ 2 *
          Real.sin (Metric.sphericalCapAngle n x₂) ^ (n - 3) <
        4 * Metric.unitSphereAreaRatio n ^ 2 *
          Real.sin (Metric.sphericalCapAngle n x₁) ^ (n - 3) :=
      mul_lt_mul_of_pos_left hp_lt hσ_pos
    have hdiv_lt := div_lt_div_of_pos_left hn1_pos (mul_pos hσ_pos hp₂_pos) hden_lt
    dsimp only [h'']
    rw [neg_div, neg_div]
    linarith
  have hh''_pos_near_zero : ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) δ₀, 0 < h'' x := by
    have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hσ_gt := (unitSphereAreaRatio_bounds hn).2.1
    have hσ_pos : 0 < Metric.unitSphereAreaRatio n := Metric.unitSphereAreaRatio_pos hn2
    have hσ_sq : ((n : ℝ) - 1) / 8 < Metric.unitSphereAreaRatio n ^ 2 := by
      have hpow := pow_lt_pow_left₀ hσ_gt (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by linarith)] at hpow
    have hval0_pos : 0 < -((n : ℝ) - 1) / (4 * Metric.unitSphereAreaRatio n ^ 2 * 1) + 2 := by
      have hdiv_lt : ((n : ℝ) - 1) / (4 * Metric.unitSphereAreaRatio n ^ 2) < 2 :=
        (div_lt_iff₀ (by positivity)).mpr (by linarith)
      rw [mul_one, neg_div]
      linarith
    have hcont_at_0 : ContinuousWithinAt h'' (Icc (-1 : ℝ) 1) 0 := by
      have h0_mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have hsin_cont : ContinuousWithinAt
          (fun x ↦ 4 * Metric.unitSphereAreaRatio n ^ 2 *
            Real.sin (Metric.sphericalCapAngle n x) ^ (n - 3))
          (Icc (-1 : ℝ) 1) 0 :=
        continuousWithinAt_const.mul
          ((Real.continuous_sin.continuousAt.comp_continuousWithinAt
            (Metric.continuousOn_sphericalCapAngle hn2 0 h0_mem)).pow (n - 3))
      have hden0_ne : 4 * Metric.unitSphereAreaRatio n ^ 2 *
          Real.sin (Metric.sphericalCapAngle n 0) ^ (n - 3) ≠ 0 := by
        rw [Metric.sphericalCapAngle_zero hn2, Real.sin_pi_div_two, one_pow, mul_one]
        positivity
      exact (continuousWithinAt_const.div hsin_cont hden0_ne).add continuousWithinAt_const
    have hh''0 : h'' 0 = -((n : ℝ) - 1) / (4 * Metric.unitSphereAreaRatio n ^ 2 * 1) + 2 := by
      dsimp only [h'']
      rw [Metric.sphericalCapAngle_zero hn2, Real.sin_pi_div_two, one_pow]
    rw [← hh''0] at hval0_pos
    have hev : ∀ᶠ x in 𝓝[Icc (-1 : ℝ) 1] 0, 0 < h'' x :=
      hcont_at_0.eventually (Ioi_mem_nhds hval0_pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε_pos, hε⟩ := hev
    refine ⟨min ε 1 / 2, ⟨by positivity, by linarith [min_le_right ε 1]⟩, fun x hx ↦ ?_⟩
    have hx_lt_ε : dist x 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      linarith [hx.2, min_le_left ε 1]
    exact hε hx_lt_ε ⟨by linarith [hx.1], by linarith [hx.2, min_le_right ε 1]⟩
  have hpos : 0 < h a := pos_on_Ioo_of_deriv2_strictAntiOn hh_cont hh0 hh1 hh_deriv hh'_cont
    hh'0 hh'_deriv hh''_anti hh''_pos_near_zero ha
  dsimp only [h] at hpos
  linarith

/-- Strict lower sine-power inequality for the spherical cap angle in dimensions `n ≥ 4`: for
every `a ∈ (-1, 1)` with `a ≠ 0`, `1 - a ^ 2 < sin (sphericalCapAngle n a) ^ (n - 1)`. -/
theorem one_sub_sq_lt_sin_sphericalCapAngle_pow {n : ℕ} (hn : 4 ≤ n) {a : ℝ}
    (ha : a ∈ Ioo (-1 : ℝ) 1) (ha0 : a ≠ 0) :
    1 - a ^ 2 < Real.sin (Metric.sphericalCapAngle n a) ^ (n - 1) := by
  rcases lt_or_gt_of_ne ha0 with hneg | hpos
  · have hpos_neg : -a ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [ha.1]⟩
    have hlt := one_sub_sq_lt_sin_sphericalCapAngle_pow_of_mem_Ioo_zero_one hn hpos_neg
    rwa [neg_sq, Metric.sin_sphericalCapAngle_neg (by omega) ⟨ha.1.le, ha.2.le⟩] at hlt
  · exact one_sub_sq_lt_sin_sphericalCapAngle_pow_of_mem_Ioo_zero_one hn ⟨hpos, ha.2⟩

/-- Lower sine-power inequality for the spherical cap angle in dimensions `n ≥ 4`: for every
`a ∈ [-1, 1]`, `1 - a ^ 2 ≤ sin (sphericalCapAngle n a) ^ (n - 1)`. -/
theorem one_sub_sq_le_sin_sphericalCapAngle_pow {n : ℕ} (hn : 4 ≤ n) {a : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) :
    1 - a ^ 2 ≤ Real.sin (Metric.sphericalCapAngle n a) ^ (n - 1) := by
  have hn2 : 2 ≤ n := by omega
  rcases eq_or_lt_of_le ha.1 with rfl | ha_gt
  · rw [Metric.sphericalCapAngle_neg_one hn2, Real.sin_zero, zero_pow (by omega)]; norm_num
  · rcases eq_or_lt_of_le ha.2 with rfl | ha_lt
    · rw [Metric.sphericalCapAngle_one hn2, Real.sin_pi, zero_pow (by omega)]; norm_num
    · by_cases ha0 : a = 0
      · subst ha0
        rw [Metric.sphericalCapAngle_zero hn2, Real.sin_pi_div_two, one_pow]; norm_num
      · exact (one_sub_sq_lt_sin_sphericalCapAngle_pow hn ⟨ha_gt, ha_lt⟩ ha0).le

/-- Exact equality characterization for `1 - a ^ 2 ≤ sin (sphericalCapAngle n a) ^ (n - 1)` on
`[-1, 1]` in dimensions `n ≥ 4`: equality holds if and only if `a = -1`, `a = 0`, or `a = 1`. -/
theorem sin_sphericalCapAngle_pow_eq_one_sub_sq_iff {n : ℕ} (hn : 4 ≤ n) {a : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) :
    Real.sin (Metric.sphericalCapAngle n a) ^ (n - 1) = 1 - a ^ 2 ↔
      a = -1 ∨ a = 0 ∨ a = 1 := by
  have hn2 : 2 ≤ n := by omega
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · by_contra hne
    push Not at hne
    have ha_ioo : a ∈ Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ha.1 hne.1.symm, lt_of_le_of_ne ha.2 hne.2.2⟩
    exact (one_sub_sq_lt_sin_sphericalCapAngle_pow hn ha_ioo hne.2.1).ne' hEq
  · rintro (rfl | rfl | rfl)
    · rw [Metric.sphericalCapAngle_neg_one hn2, Real.sin_zero, zero_pow (by omega)]; norm_num
    · rw [Metric.sphericalCapAngle_zero hn2, Real.sin_pi_div_two, one_pow]; norm_num
    · rw [Metric.sphericalCapAngle_one hn2, Real.sin_pi, zero_pow (by omega)]; norm_num

private lemma sin_sphericalCapAngle_pow_lt_mul_one_sub_sq_of_nonneg {n : ℕ} (hn : 4 ≤ n)
    {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    Real.sin (Metric.sphericalCapAngle n a) ^ (n - 1) <
      ((n : ℝ) - 1) / (4 * Metric.unitSphereAreaRatio n) * (1 - a ^ 2) := by
  have hn2 : 2 ≤ n := by omega
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hσ_pos : 0 < Metric.unitSphereAreaRatio n := Metric.unitSphereAreaRatio_pos hn2
  let g : ℝ → ℝ := fun x ↦
    1 - x ^ 2 -
      4 * Metric.unitSphereAreaRatio n / ((n : ℝ) - 1) *
        Real.sin (Metric.sphericalCapAngle n x) ^ (n - 1)
  let g' : ℝ → ℝ := fun x ↦ -2 * (x + Real.cos (Metric.sphericalCapAngle n x))
  have hγ_cont : ContinuousOn (Metric.sphericalCapAngle n) (Icc (0 : ℝ) 1) :=
    (Metric.continuousOn_sphericalCapAngle hn2).mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    (continuousOn_const.sub (continuousOn_id.pow 2)).sub
      (continuousOn_const.mul ((Real.continuous_sin.comp_continuousOn hγ_cont).pow (n - 1)))
  have hg1 : g 1 = 0 := by
    dsimp only [g]
    rw [Metric.sphericalCapAngle_one hn2, Real.sin_pi, zero_pow (by omega)]; norm_num
  have hg_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x := by
    intro x hx
    have hx_mem : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    have hγ := Metric.hasDerivAt_sphericalCapAngle hn2 hx_mem
    have hsin : HasDerivAt (fun y ↦ Real.sin (Metric.sphericalCapAngle n y))
        (Real.cos (Metric.sphericalCapAngle n x) *
          (1 / (2 * Metric.unitSphereAreaRatio n *
            Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2)))) x :=
      (Real.hasDerivAt_sin (Metric.sphericalCapAngle n x)).comp x hγ
    have hpow : HasDerivAt (fun y ↦ Real.sin (Metric.sphericalCapAngle n y) ^ (n - 1))
        (((n : ℝ) - 1) * Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2) *
          (Real.cos (Metric.sphericalCapAngle n x) *
            (1 / (2 * Metric.unitSphereAreaRatio n *
              Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2))))) x := by
      have hp := hsin.pow (n - 1)
      rw [show n - 1 - 1 = n - 2 by omega, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hp
      exact hp
    have hsq : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (0 - 2 * x) x := by
      have hp := hasDerivAt_pow 2 x
      rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one] at hp
      exact (hasDerivAt_const x (1 : ℝ)).sub hp
    have hd : HasDerivAt g
        ((0 - 2 * x) - 4 * Metric.unitSphereAreaRatio n / ((n : ℝ) - 1) *
          (((n : ℝ) - 1) * Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2) *
            (Real.cos (Metric.sphericalCapAngle n x) *
              (1 / (2 * Metric.unitSphereAreaRatio n *
                Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2)))))) x :=
      hsq.sub (hpow.const_mul (4 * Metric.unitSphereAreaRatio n / ((n : ℝ) - 1)))
    have hsin_ne : Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2) ≠ 0 :=
      pow_ne_zero _ (Metric.sin_sphericalCapAngle_pos hn2 hx_mem).ne'
    have hsimp : (0 - 2 * x) - 4 * Metric.unitSphereAreaRatio n / ((n : ℝ) - 1) *
        (((n : ℝ) - 1) * Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2) *
          (Real.cos (Metric.sphericalCapAngle n x) *
            (1 / (2 * Metric.unitSphereAreaRatio n *
              Real.sin (Metric.sphericalCapAngle n x) ^ (n - 2))))) = g' x := by
      dsimp only [g']
      field_simp [hσ_pos.ne', hn1_pos.ne', hsin_ne]
      ring
    rwa [hsimp] at hd
  obtain ⟨ξ, hξ, hEq⟩ := exists_hasDerivAt_eq_slope g g' ha.2
    (hg_cont.mono (Icc_subset_Icc_left ha.1))
    (fun x hx ↦ hg_deriv x ⟨lt_of_le_of_lt ha.1 hx.1, hx.2⟩)
  have hξ_mem : ξ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha.1 hξ.1, hξ.2⟩
  have hcos_lt := neg_cos_sphericalCapAngle_lt_of_mem_Ioo hn hξ_mem
  have hg'_neg : g' ξ < 0 := by dsimp only [g']; linarith
  have hg_pos : 0 < g a := by
    rw [hg1, zero_sub, eq_div_iff (sub_pos.mpr ha.2).ne'] at hEq
    linarith [mul_neg_of_neg_of_pos hg'_neg (sub_pos.mpr ha.2)]
  dsimp only [g] at hg_pos
  have hc_pos : 0 < ((n : ℝ) - 1) / (4 * Metric.unitSphereAreaRatio n) :=
    div_pos hn1_pos (mul_pos (by norm_num) hσ_pos)
  have hmul := mul_lt_mul_of_pos_left (sub_pos.mp hg_pos) hc_pos
  have hcancel : ((n : ℝ) - 1) / (4 * Metric.unitSphereAreaRatio n) *
      (4 * Metric.unitSphereAreaRatio n / ((n : ℝ) - 1) *
        Real.sin (Metric.sphericalCapAngle n a) ^ (n - 1)) =
      Real.sin (Metric.sphericalCapAngle n a) ^ (n - 1) := by
    field_simp [hσ_pos.ne', hn1_pos.ne']
  rwa [hcancel] at hmul

/-- Strict upper sine-power inequality for the spherical cap angle in dimensions `n ≥ 4`: for
every `a ∈ (-1, 1)`,
`sin (sphericalCapAngle n a) ^ (n - 1) < ((n - 1) / (4 * unitSphereAreaRatio n)) * (1 - a ^ 2)`. -/
theorem sin_sphericalCapAngle_pow_lt_mul_one_sub_sq {n : ℕ} (hn : 4 ≤ n) {a : ℝ}
    (ha : a ∈ Ioo (-1 : ℝ) 1) :
    Real.sin (Metric.sphericalCapAngle n a) ^ (n - 1) <
      ((n : ℝ) - 1) / (4 * Metric.unitSphereAreaRatio n) * (1 - a ^ 2) := by
  rcases le_or_gt 0 a with hnonneg | hneg
  · exact sin_sphericalCapAngle_pow_lt_mul_one_sub_sq_of_nonneg hn ⟨hnonneg, ha.2⟩
  · have hlt := sin_sphericalCapAngle_pow_lt_mul_one_sub_sq_of_nonneg hn
      (a := -a) ⟨by linarith, by linarith [ha.1]⟩
    rwa [neg_sq, Metric.sin_sphericalCapAngle_neg (by omega) ⟨ha.1.le, ha.2.le⟩] at hlt

/-- Upper sine-power inequality for the spherical cap angle in dimensions `n ≥ 4`: for every
`a ∈ [-1, 1]`,
`sin (sphericalCapAngle n a) ^ (n - 1) ≤ ((n - 1) / (4 * unitSphereAreaRatio n)) * (1 - a ^ 2)`. -/
theorem sin_sphericalCapAngle_pow_le_mul_one_sub_sq {n : ℕ} (hn : 4 ≤ n) {a : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) :
    Real.sin (Metric.sphericalCapAngle n a) ^ (n - 1) ≤
      ((n : ℝ) - 1) / (4 * Metric.unitSphereAreaRatio n) * (1 - a ^ 2) := by
  have hn2 : 2 ≤ n := by omega
  rcases eq_or_lt_of_le ha.1 with rfl | ha_gt
  · rw [Metric.sphericalCapAngle_neg_one hn2, Real.sin_zero, zero_pow (by omega)]; norm_num
  · rcases eq_or_lt_of_le ha.2 with rfl | ha_lt
    · rw [Metric.sphericalCapAngle_one hn2, Real.sin_pi, zero_pow (by omega)]; norm_num
    · exact (sin_sphericalCapAngle_pow_lt_mul_one_sub_sq hn ⟨ha_gt, ha_lt⟩).le

/-- Exact equality characterization for
`sin (sphericalCapAngle n a) ^ (n - 1) ≤ ((n - 1) / (4 * unitSphereAreaRatio n)) * (1 - a ^ 2)` on
`[-1, 1]` in dimensions `n ≥ 4`: equality holds if and only if `a = -1` or `a = 1`. -/
theorem sin_sphericalCapAngle_pow_eq_mul_one_sub_sq_iff {n : ℕ} (hn : 4 ≤ n) {a : ℝ}
    (ha : a ∈ Icc (-1 : ℝ) 1) :
    Real.sin (Metric.sphericalCapAngle n a) ^ (n - 1) =
        ((n : ℝ) - 1) / (4 * Metric.unitSphereAreaRatio n) * (1 - a ^ 2) ↔
      a = -1 ∨ a = 1 := by
  have hn2 : 2 ≤ n := by omega
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · by_contra hne
    push Not at hne
    have ha_ioo : a ∈ Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ha.1 hne.1.symm, lt_of_le_of_ne ha.2 hne.2⟩
    exact (sin_sphericalCapAngle_pow_lt_mul_one_sub_sq hn ha_ioo).ne hEq
  · rintro (rfl | rfl)
    · rw [Metric.sphericalCapAngle_neg_one hn2, Real.sin_zero, zero_pow (by omega)]; norm_num
    · rw [Metric.sphericalCapAngle_one hn2, Real.sin_pi, zero_pow (by omega)]; norm_num

/-! ### Low-Dimensional Comparison (`n = 3` and `n = 2`) -/

/-- In dimension `3`, the spherical cap sine-power equals `1 - a ^ 2` identically on `[-1, 1]`:
`sin (sphericalCapAngle 3 a) ^ (3 - 1) = 1 - a ^ 2`. -/
theorem sin_sphericalCapAngle_three_pow {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    Real.sin (Metric.sphericalCapAngle 3 a) ^ (3 - 1) = 1 - a ^ 2 :=
  Metric.sin_sq_sphericalCapAngle_three ha

private lemma cos_pi_mul_div_two_lt_one_sub_sq_of_mem_Ioo_zero_one {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    Real.cos (Real.pi * a / 2) < 1 - a ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ 1 - x ^ 2 - Real.cos (Real.pi * x / 2)
  let f' : ℝ → ℝ := fun x ↦ -2 * x + Real.pi / 2 * Real.sin (Real.pi * x / 2)
  let f'' : ℝ → ℝ := fun x ↦ -2 + (Real.pi / 2) ^ 2 * Real.cos (Real.pi * x / 2)
  have hf_cont : Continuous f := by fun_prop
  have hf'_cont : Continuous f' := by fun_prop
  have hf''_cont : Continuous f'' := by fun_prop
  have hf0 : f 0 = 0 := by dsimp only [f]; norm_num
  have hf1 : f 1 = 0 := by
    dsimp only [f]
    rw [mul_one, Real.cos_pi_div_two]; norm_num
  have hf'0 : f' 0 = 0 := by dsimp only [f']; norm_num
  have hf_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y / 2) (Real.pi / 2) x := by
      have hid := ((hasDerivAt_id' x).const_mul Real.pi).div_const (2 : ℝ)
      rwa [mul_one] at hid
    have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (Real.pi * y / 2))
        (-Real.sin (Real.pi * x / 2) * (Real.pi / 2)) x := hlin.cos
    have hsq : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (0 - 2 * x) x := by
      have hp := hasDerivAt_pow 2 x
      rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one] at hp
      exact (hasDerivAt_const x (1 : ℝ)).sub hp
    have hd : HasDerivAt f ((0 - 2 * x) - -Real.sin (Real.pi * x / 2) * (Real.pi / 2)) x :=
      hsq.sub hcos
    have hsimp : (0 - 2 * x) - -Real.sin (Real.pi * x / 2) * (Real.pi / 2) = f' x := by
      dsimp only [f']; ring
    rwa [hsimp] at hd
  have hf'_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f' (f'' x) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ ↦ Real.pi * y / 2) (Real.pi / 2) x := by
      have hid := ((hasDerivAt_id' x).const_mul Real.pi).div_const (2 : ℝ)
      rwa [mul_one] at hid
    have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (Real.pi * y / 2))
        (Real.cos (Real.pi * x / 2) * (Real.pi / 2)) x := hlin.sin
    have hterm1 : HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) x := by
      have hid := (hasDerivAt_id' x).const_mul (-2 : ℝ)
      rwa [mul_one] at hid
    have hd : HasDerivAt f' (-2 + Real.pi / 2 * (Real.cos (Real.pi * x / 2) * (Real.pi / 2))) x :=
      hterm1.add (hsin.const_mul (Real.pi / 2))
    have hsimp : -2 + Real.pi / 2 * (Real.cos (Real.pi * x / 2) * (Real.pi / 2)) = f'' x := by
      dsimp only [f'']; ring
    rwa [hsimp] at hd
  have hf''_anti : StrictAntiOn f'' (Ioo (0 : ℝ) 1) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hx₁_pos : 0 < x₁ := hx₁.1
    have hx₂_pos : 0 < x₂ := hx₂.1
    have harg_lt : Real.pi * x₁ / 2 < Real.pi * x₂ / 2 := by nlinarith
    have hcos_lt : Real.cos (Real.pi * x₂ / 2) < Real.cos (Real.pi * x₁ / 2) :=
      Real.strictAntiOn_cos
        ⟨by positivity, by nlinarith [hx₁.2]⟩
        ⟨by positivity, by nlinarith [hx₂.2]⟩
        harg_lt
    have hc_pos : 0 < (Real.pi / 2) ^ 2 := by positivity
    dsimp only [f'']
    linarith [mul_lt_mul_of_pos_left hcos_lt hc_pos]
  have hf''_pos_near_zero : ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) δ₀, 0 < f'' x := by
    have hf''0_pos : 0 < f'' 0 := by
      dsimp only [f'']
      rw [mul_zero, zero_div, Real.cos_zero]
      nlinarith [Real.pi_gt_three]
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < f'' x :=
      hf''_cont.continuousAt.eventually (Ioi_mem_nhds hf''0_pos)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε_pos, hε⟩ := hev
    refine ⟨min ε 1 / 2, ⟨by positivity, by linarith [min_le_right ε 1]⟩, fun x hx ↦ ?_⟩
    exact hε (by rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; linarith [hx.2, min_le_left ε 1])
  have hpos : 0 < f a := pos_on_Ioo_of_deriv2_strictAntiOn hf_cont.continuousOn hf0 hf1 hf_deriv
    hf'_cont.continuousOn hf'0 hf'_deriv hf''_anti hf''_pos_near_zero ha
  dsimp only [f] at hpos
  linarith

/-- Strict planar cap-angle inequality: for every `a ∈ (-1, 1)` with `a ≠ 0`,
`sin (sphericalCapAngle 2 a) ^ (2 - 1) < 1 - a ^ 2`. -/
theorem sin_sphericalCapAngle_two_lt_one_sub_sq {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (ha0 : a ≠ 0) :
    Real.sin (Metric.sphericalCapAngle 2 a) ^ (2 - 1) < 1 - a ^ 2 := by
  rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, Metric.sin_sphericalCapAngle_two ⟨ha.1.le, ha.2.le⟩]
  rcases lt_or_gt_of_ne ha0 with hneg | hpos
  · have hlt := cos_pi_mul_div_two_lt_one_sub_sq_of_mem_Ioo_zero_one
      (a := -a) ⟨by linarith, by linarith [ha.1]⟩
    rwa [mul_neg, neg_div, Real.cos_neg, neg_sq] at hlt
  · exact cos_pi_mul_div_two_lt_one_sub_sq_of_mem_Ioo_zero_one ⟨hpos, ha.2⟩

/-- Planar cap-angle identity and reversed sine-power inequality (`n = 2`): for every `a ∈ [-1, 1]`,
`sin (sphericalCapAngle 2 a) = cos (π * a / 2)` and
`sin (sphericalCapAngle 2 a) ^ (2 - 1) ≤ 1 - a ^ 2`. -/
theorem sin_sphericalCapAngle_two_le_one_sub_sq {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    Real.sin (Metric.sphericalCapAngle 2 a) = Real.cos (Real.pi * a / 2) ∧
      Real.sin (Metric.sphericalCapAngle 2 a) ^ (2 - 1) ≤ 1 - a ^ 2 := by
  refine ⟨Metric.sin_sphericalCapAngle_two ha, ?_⟩
  rcases eq_or_lt_of_le ha.1 with rfl | ha_gt
  · rw [Metric.sphericalCapAngle_neg_one (by decide), Real.sin_zero]; norm_num
  · rcases eq_or_lt_of_le ha.2 with rfl | ha_lt
    · rw [Metric.sphericalCapAngle_one (by decide), Real.sin_pi]; norm_num
    · by_cases ha0 : a = 0
      · subst ha0
        rw [Metric.sphericalCapAngle_zero (by decide), Real.sin_pi_div_two]; norm_num
      · exact (sin_sphericalCapAngle_two_lt_one_sub_sq ⟨ha_gt, ha_lt⟩ ha0).le

/-- Exact equality characterization for `sin (sphericalCapAngle 2 a) ^ (2 - 1) ≤ 1 - a ^ 2` on
`[-1, 1]`: equality holds if and only if `a = -1`, `a = 0`, or `a = 1`. -/
theorem sin_sphericalCapAngle_two_eq_one_sub_sq_iff {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    Real.sin (Metric.sphericalCapAngle 2 a) ^ (2 - 1) = 1 - a ^ 2 ↔
      a = -1 ∨ a = 0 ∨ a = 1 := by
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · by_contra hne
    push Not at hne
    have ha_ioo : a ∈ Ioo (-1 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ha.1 hne.1.symm, lt_of_le_of_ne ha.2 hne.2.2⟩
    exact (sin_sphericalCapAngle_two_lt_one_sub_sq ha_ioo hne.2.1).ne hEq
  · rintro (rfl | rfl | rfl)
    · rw [Metric.sphericalCapAngle_neg_one (by decide), Real.sin_zero]; norm_num
    · rw [Metric.sphericalCapAngle_zero (by decide), Real.sin_pi_div_two]; norm_num
    · rw [Metric.sphericalCapAngle_one (by decide), Real.sin_pi]; norm_num

end Papers.arxiv_2111_02618
