module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiannis Hadjimichael, David I. Ketcheson,
   Lajos Lóczi, "Positivity preservation of implicit discretizations of the advection equation",
   arXiv:2105.07403 (v1), https://arxiv.org/abs/2105.07403. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Papers.arxiv_2105_07403.PositivityRoots

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Positivity Thresholds and Complete Classification for Odd Spatial Grid Sizes

This module formalizes the CFL-number thresholds `ν_R(k, θ)` and `ν_L(k, θ)`, their asymptotic
growth and limit laws, the critical time-stepping weights `θ_k`, and the four-regime classification
of positivity preservation for the full discretization matrix `M(2k + 1, θ, ν)` on odd grids
`m = 2k + 1 ≥ 3`, from Section 3.2 of Yiannis Hadjimichael, David I. Ketcheson, and Lajos Lóczi,
*Positivity preservation of implicit discretizations of the advection equation*
(`arXiv:2105.07403v1`), under standard Lean axioms.

## Main declarations

- **CFL thresholds `ν_R(k, θ)` and `ν_L(k, θ)`**: `nuR`, `nuR_pos`, `nuLFin`, `nuL`,
  `centeredThetaMatrix_odd_zero_zero_nonneg_iff_le_nuL`,
  `centeredThetaMatrix_odd_offDiag_firstRow_nonneg_iff_nuR_le`,
  `isEntrywiseNonneg_centeredThetaMatrix_odd_iff`, `nuR_lt_succ`, `nuR_bounds`,
  `nuR_lowerBound_asymptotic`, `nuR_upperBound_asymptotic`, `tendsto_nuR_atTop`,
  `nuLFin_succ_lt`, `nuL_succ_lt`, `nuL_eq_top_of_mem_Icc`, `tendsto_nuLFin_atTop`,
  `tendsto_nuL_atTop`, `tendsto_nuLFin_zero`, `tendsto_nuL_zero`,
  `tendsto_nuLFin_two_mul_div`, `tendsto_nuL_two_mul_div`.
- **Critical parameter `θ_k`, main odd-grid classification, and benchmarks**: `thetaCrit`,
  `nuR_one`, `nuLFin_one`, `thetaCrit_one`, `thetaCrit_mem_Ico`, `thetaCrit_lt_succ`,
  `nuR_eq_nuL_iff`, `existsUnique_thetaCrit`, `nuR_lt_nuL_iff`, `nuL_lt_nuR_of_lt_half`,
  `centeredThetaMatrix_odd_exists_neg_of_lt_half`,
  `not_isEntrywiseNonneg_centeredThetaMatrix_odd_of_lt_half`,
  `not_isFullyDiscretePosPreserving_centeredThetaMatrix_odd_of_lt_half`,
  `isEntrywiseNonneg_centeredThetaMatrix_odd_half_iff`,
  `isFullyDiscretePosPreserving_centeredThetaMatrix_odd_half_iff`,
  `finite_admissible_odd_grids_of_mem_Ioo`, `nonempty_admissible_odd_grids_of_mem_Ioo`,
  `isFullyDiscretePosPreserving_centeredThetaMatrix_odd_iff`,
  `isEntrywiseNonneg_centeredThetaMatrix_odd_one_iff`,
  `isFullyDiscretePosPreserving_centeredThetaMatrix_odd_one_iff`,
  `nuR_one_theta_properties`, `centeredThetaMatrix_corner_vanish`,
  `centeredThetaMatrix_three_half_four`,
  `isFullyDiscretePosPreserving_centeredThetaMatrix_five_one_five`,
  `isFullyDiscretePosPreserving_centeredThetaMatrix_five_four_fifths_six`,
  `isFullyDiscretePosPreserving_centeredThetaMatrix_five_three_fourths_six`.

## Source correspondence

- Section 3.2 (``, `positivity.tex`, lines 1151–1346):
  - Definitions & Corollary 4 (``, ``, ``,
    ``): `nuR`, `nuLFin`, `nuL`,
    `centeredThetaMatrix_odd_zero_zero_nonneg_iff_le_nuL`,
    `centeredThetaMatrix_odd_offDiag_firstRow_nonneg_iff_nuR_le`,
    `isEntrywiseNonneg_centeredThetaMatrix_odd_iff`.
  - Corollary 5 (``, ``, ``,
    ``): `nuR_lt_succ`, `nuR_bounds`, `nuR_lowerBound_asymptotic`,
    `nuR_upperBound_asymptotic`, `tendsto_nuR_atTop`, `nuLFin_succ_lt`, `nuL_succ_lt`,
    `nuL_eq_top_of_mem_Icc`, `tendsto_nuLFin_atTop`, `tendsto_nuL_atTop`, `tendsto_nuLFin_zero`,
    `tendsto_nuL_zero`, `tendsto_nuLFin_two_mul_div`, `tendsto_nuL_two_mul_div`.
  - Lemma 4 (``, ``): `thetaCrit`, `nuR_one`, `nuLFin_one`,
    `thetaCrit_one`, `thetaCrit_mem_Ico`, `thetaCrit_lt_succ`, `nuR_eq_nuL_iff`,
    `existsUnique_thetaCrit`, `nuR_lt_nuL_iff`, `nuL_lt_nuR_of_lt_half`.
  - Theorem 2 (``): `centeredThetaMatrix_odd_exists_neg_of_lt_half`,
    `not_isEntrywiseNonneg_centeredThetaMatrix_odd_of_lt_half`,
    `not_isFullyDiscretePosPreserving_centeredThetaMatrix_odd_of_lt_half`,
    `isEntrywiseNonneg_centeredThetaMatrix_odd_half_iff`,
    `isFullyDiscretePosPreserving_centeredThetaMatrix_odd_half_iff`,
    `finite_admissible_odd_grids_of_mem_Ioo`, `nonempty_admissible_odd_grids_of_mem_Ioo`,
    `isFullyDiscretePosPreserving_centeredThetaMatrix_odd_iff`,
    `isEntrywiseNonneg_centeredThetaMatrix_odd_one_iff`,
    `isFullyDiscretePosPreserving_centeredThetaMatrix_odd_one_iff`, `nuR_one_theta_properties`.
  - Remark (``): `centeredThetaMatrix_corner_vanish`,
    `centeredThetaMatrix_three_half_four`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2105_07403

/-! ### 4. CFL thresholds `ν_R(k, θ)` and `ν_L(k, θ)`, characterizations, and asymptotics -/

/-- Lower CFL threshold `ν_R(k, θ) = (2 y_R(k) / (1 - y_R(k)²)) · (1 / θ)`. -/
noncomputable def nuR (k : ℕ) (θ : ℝ) : ℝ := yToCflScale (yR k) * (1 / θ)
/-- Definitional expansion of `nuR`. -/
theorem nuR_def (k : ℕ) (θ : ℝ) : nuR k θ = yToCflScale (yR k) * (1 / θ) := by rfl
/-- Evaluation of `nuR`. -/
@[simp, grind =] theorem nuR_apply (k : ℕ) (θ : ℝ) : nuR k θ = yToCflScale (yR k) * (1 / θ) := by
  rfl

/-- Strict positivity `0 < nuR k θ` for `1 ≤ k` and `0 < θ`. -/
theorem nuR_pos {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : 0 < θ) : 0 < nuR k θ := by
  have hscale : 0 < yToCflScale (yR k) := bijOn_yToCflScale.mapsTo (yR_mem_Ioo hk)
  rw [nuR_apply]; positivity

/-- Finite upper CFL formula `ν_{L, fin}(k, θ) = (2 y_L(k, θ) / (1 - y_L(k, θ)²)) · (1 / θ)`. -/
noncomputable def nuLFin (k : ℕ) (θ : ℝ) : ℝ := yToCflScale (yL k θ) * (1 / θ)
/-- Definitional expansion of `nuLFin`. -/
theorem nuLFin_def (k : ℕ) (θ : ℝ) : nuLFin k θ = yToCflScale (yL k θ) * (1 / θ) := by rfl
/-- Evaluation of `nuLFin`. -/
@[simp, grind =] theorem nuLFin_apply (k : ℕ) (θ : ℝ) :
    nuLFin k θ = yToCflScale (yL k θ) * (1 / θ) := by rfl

/-- Extended-real upper CFL threshold `ν_L(k, θ) ∈ EReal`: equals `(nuLFin k θ : EReal)` when
`θ < 2k / (2k + 1)` and `⊤` (`+∞`) when `2k / (2k + 1) ≤ θ`. -/
noncomputable def nuL (k : ℕ) (θ : ℝ) : EReal :=
  if θ < (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) then (nuLFin k θ : EReal) else ⊤
/-- Definitional expansion of `nuL`. -/
theorem nuL_def (k : ℕ) (θ : ℝ) :
    nuL k θ = if θ < (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) then (nuLFin k θ : EReal) else ⊤ := by rfl

/-- Evaluation of `nuL` below `2k / (2k + 1)`. -/
theorem nuL_of_lt {k : ℕ} {θ : ℝ} (hθ : θ < (2 * (k : ℝ)) / (2 * (k : ℝ) + 1)) :
    nuL k θ = (nuLFin k θ : EReal) := by
  rw [nuL_def, ite_eq_left_iff.mpr fun h ↦ absurd hθ h]

/-- Evaluation `nuL k θ = ⊤` for `2k / (2k + 1) ≤ θ`. -/
theorem nuL_of_ge {k : ℕ} {θ : ℝ} (hθ : (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) ≤ θ) :
    nuL k θ = ⊤ := by
  rw [nuL_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hθ)]

/-- Value `nuL k θ = ⊤` on the upper interval `[2k / (2k + 1), 1]`. -/
theorem nuL_eq_top_of_mem_Icc {k : ℕ} {θ : ℝ}
    (hθ : θ ∈ Set.Icc ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1)) 1) : nuL k θ = ⊤ :=
  nuL_of_ge hθ.1

/-- For `1 ≤ k`, `θ ∈ (0, 1]`, and `0 < ν`, `M_{1, 1}(2k + 1, θ, ν) ≥ 0 ↔ (ν : EReal) ≤ nuL k θ`. -/
theorem centeredThetaMatrix_odd_zero_zero_nonneg_iff_le_nuL {k : ℕ} (hk : 1 ≤ k) {θ ν : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hν : 0 < ν) :
    0 ≤ centeredThetaMatrix (2 * k + 1) θ ν 0 0 ↔ (ν : EReal) ≤ nuL k θ := by
  rw [centeredThetaMatrix_odd_zero_zero_nonneg_iff hk hθ.1 hν]
  have hy := yParam_mem_Ioo hθ.1 hν
  by_cases hlt : θ < (2 * (k : ℝ)) / (2 * (k : ℝ) + 1)
  · rw [nuL_of_lt hlt, EReal.coe_le_coe_iff, polyPL_nonneg_iff_le_yL hk ⟨hθ.1, hlt⟩ hy,
      nuLFin_apply]
    have hmono := (strictMonoOn_yToCflScale).le_iff_le hy (yL_mem_Ioo hk ⟨hθ.1, hlt⟩)
    rw [yToCflScale_yParam hθ.1 hν] at hmono
    rw [← hmono]
    exact ⟨fun h ↦ by
      calc ν = (θ * ν) * (1 / θ) := by field_simp [hθ.1.ne']
        _ ≤ yToCflScale (yL k θ) * (1 / θ) :=
          mul_le_mul_of_nonneg_right h (by have := hθ.1; positivity),
      fun h ↦ by
        calc θ * ν ≤ θ * (yToCflScale (yL k θ) * (1 / θ)) :=
              mul_le_mul_of_nonneg_left h hθ.1.le
          _ = yToCflScale (yL k θ) := by field_simp [hθ.1.ne']⟩
  · push Not at hlt; rw [nuL_of_ge hlt]
    exact ⟨fun _ ↦ le_top, fun _ ↦ (polyPL_pos_of_ge_two_mul_div hk hlt hy).le⟩

/-- For `1 ≤ k`, `θ ∈ (0, 1]`, and `0 < ν`, all off-diagonal first-row entries
`M_{1, j}(2k + 1, θ, ν)` (`2 ≤ j ≤ 2k + 1`) are non-negative if and only if `nuR k θ ≤ ν`. -/
theorem centeredThetaMatrix_odd_offDiag_firstRow_nonneg_iff_nuR_le {k : ℕ} (hk : 1 ≤ k) {θ ν : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hν : 0 < ν) :
    (∀ (j : ℕ) (hj1 : 2 ≤ j) (hj2 : j ≤ 2 * k + 1),
      0 ≤ centeredThetaMatrix (2 * k + 1) θ ν 0 ⟨j - 1, by omega⟩) ↔ nuR k θ ≤ ν := by
  have hy := yParam_mem_Ioo hθ.1 hν; have hyR := yR_mem_Ioo hk
  rw [centeredThetaMatrix_odd_offDiag_firstRow_nonneg_iff hk hθ.1 hν, polyPR_nonneg_iff hk hy,
    ← (strictMonoOn_yToCflScale).le_iff_le hyR hy, yToCflScale_yParam hθ.1 hν, nuR_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc yToCflScale (yR k) * (1 / θ) ≤ (θ * ν) * (1 / θ) :=
        mul_le_mul_of_nonneg_right h (by have := hθ.1; positivity)
      _ = ν := by field_simp [hθ.1.ne']
  · calc yToCflScale (yR k) = θ * (yToCflScale (yR k) * (1 / θ)) := by field_simp [hθ.1.ne']
      _ ≤ θ * ν := mul_le_mul_of_nonneg_left h hθ.1.le

/-- Entrywise non-negativity characterization
`M(2k + 1, θ, ν) ≥ 0 ↔ nuR k θ ≤ ν ∧ (ν : EReal) ≤ nuL k θ` (`1 ≤ k`, `θ ∈ (0, 1]`, `0 < ν`). -/
theorem isEntrywiseNonneg_centeredThetaMatrix_odd_iff {k : ℕ} (hk : 1 ≤ k) {θ ν : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hν : 0 < ν) :
    (centeredThetaMatrix (2 * k + 1) θ ν).IsEntrywiseNonneg ↔
      (nuR k θ : EReal) ≤ (ν : EReal) ∧ (ν : EReal) ≤ nuL k θ := by
  rw [isEntrywiseNonneg_centeredThetaMatrix_odd_iff_poly hk hθ.1 hν,
    ← centeredThetaMatrix_odd_zero_zero_nonneg_iff hk hθ.1 hν,
    centeredThetaMatrix_odd_zero_zero_nonneg_iff_le_nuL hk hθ hν,
    ← centeredThetaMatrix_odd_offDiag_firstRow_nonneg_iff hk hθ.1 hν,
    centeredThetaMatrix_odd_offDiag_firstRow_nonneg_iff_nuR_le hk hθ hν,
    EReal.coe_le_coe_iff, and_comm]

/-- Strict monotonicity `nuR k θ < nuR (k + 1) θ` in `k` for `1 ≤ k` and `θ ∈ (0, 1]`. -/
theorem nuR_lt_succ {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    nuR k θ < nuR (k + 1) θ := by
  rw [nuR_apply, nuR_apply]
  exact mul_lt_mul_of_pos_right
    (strictMonoOn_yToCflScale (yR_mem_Ioo hk) (yR_mem_Ioo (by omega)) (yR_lt_succ hk))
    (one_div_pos.mpr hθ.1)

/-- Two-sided radical bounds on `nuR k θ` for `1 ≤ k` and `θ ∈ (0, 1]`. -/
theorem nuR_bounds {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    (2 * (Real.sqrt 2 + 1) ^ (1 / (2 * (k : ℝ) - 1)) /
        ((Real.sqrt 2 + 1) ^ (2 / (2 * (k : ℝ) - 1)) - 1)) * (1 / θ) < nuR k θ ∧
      nuR k θ <
        (2 * (Real.sqrt 2 - 1) ^ (1 / (2 * (k : ℝ) + 1)) /
          (1 - (Real.sqrt 2 - 1) ^ (2 / (2 * (k : ℝ) + 1)))) * (1 / θ) := by
  have hs := sqrt_two_sub_one_mem_Ioo
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv : Real.sqrt 2 - 1 = (Real.sqrt 2 + 1)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by linear_combination hs2)
  have hk_lo : 0 < 1 / (2 * (k : ℝ) - 1) := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    exact one_div_pos.mpr (by linarith)
  have hk_hi : 0 < 1 / (2 * (k : ℝ) + 1) := one_div_pos.mpr (by positivity)
  set y1 : ℝ := (Real.sqrt 2 - 1) ^ (1 / (2 * (k : ℝ) - 1))
  set y2 : ℝ := (Real.sqrt 2 - 1) ^ (1 / (2 * (k : ℝ) + 1))
  have hy1_mem : y1 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hs.1 _, Real.rpow_lt_one hs.1.le hs.2 hk_lo⟩
  have hy2_mem : y2 ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hs.1 _, Real.rpow_lt_one hs.1.le hs.2 hk_hi⟩
  obtain ⟨hb1, hb2⟩ := yR_bounds hk
  have hlt1 := strictMonoOn_yToCflScale hy1_mem (yR_mem_Ioo hk) hb1
  have hlt2 := strictMonoOn_yToCflScale (yR_mem_Ioo hk) hy2_mem hb2
  set u : ℝ := (Real.sqrt 2 + 1) ^ (1 / (2 * (k : ℝ) - 1))
  have hu_gt1 : 1 < u := Real.one_lt_rpow (by linarith [hs.1]) hk_lo
  have hu_pos : 0 < u := by linarith
  have hy1_inv : y1 = u⁻¹ := by dsimp only [y1, u]; rw [hinv, Real.inv_rpow (by positivity)]
  have hu_sq : u ^ 2 = (Real.sqrt 2 + 1) ^ (2 / (2 * (k : ℝ) - 1)) := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (1 / (2 * (k : ℝ) - 1)) * ((2 : ℕ) : ℝ) = 2 / (2 * (k : ℝ) - 1) by push_cast; ring]
  have hy1_scale : yToCflScale y1 = 2 * u / (u ^ 2 - 1) := by
    rw [yToCflScale_apply, hy1_inv]
    have hu2_ne : u ^ 2 - 1 ≠ 0 := by nlinarith
    have h1u2_ne : 1 - u⁻¹ ^ 2 ≠ 0 := by
      have := inv_lt_one_of_one_lt₀ hu_gt1; have := inv_pos.mpr hu_pos; nlinarith
    field_simp [hu_pos.ne', hu2_ne, h1u2_ne]
  have hy2_sq : y2 ^ 2 = (Real.sqrt 2 - 1) ^ (2 / (2 * (k : ℝ) + 1)) := by
    dsimp only [y2]; rw [← Real.rpow_natCast, ← Real.rpow_mul hs.1.le]
    congr 1; push_cast; ring
  rw [nuR_apply, ← hu_sq, ← hy1_scale, ← hy2_sq, ← yToCflScale_apply]
  exact ⟨mul_lt_mul_of_pos_right hlt1 (one_div_pos.mpr hθ.1),
    mul_lt_mul_of_pos_right hlt2 (one_div_pos.mpr hθ.1)⟩

private lemma csch_like_sub_inv_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    |2 * Real.exp t / (Real.exp (2 * t) - 1) - 1 / t| ≤ 3 * t := by
  have hb1 := Real.exp_bound (x := t) (by rw [abs_of_pos ht0]; linarith) (n := 3) (by norm_num)
  have hb2 := Real.exp_bound (x := 2 * t) (by rw [abs_of_pos (by linarith)]; linarith) (n := 3)
    (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    pow_one, Nat.factorial, Nat.succ_eq_add_one] at hb1 hb2
  norm_num [abs_of_pos ht0, abs_of_pos (by linarith : 0 < 2 * t)] at hb1 hb2
  set r1 : ℝ := Real.exp t - (1 + t + t ^ 2 / 2)
  set r2 : ℝ := Real.exp (2 * t) - (1 + 2 * t + (2 * t) ^ 2 / 2)
  have hr1 : |r1| ≤ t ^ 3 * (2 / 9) := hb1
  have hr2 : |r2| ≤ t ^ 3 * (16 / 9) := by
    have : (2 * t) ^ 3 * (2 / 9) = t ^ 3 * (16 / 9) := by ring
    simpa only [r2, this] using hb2
  have hexp_gt : 2 * t ≤ Real.exp (2 * t) - 1 := by linarith [Real.add_one_le_exp (2 * t)]
  have hden_pos : 0 < t * (Real.exp (2 * t) - 1) := mul_pos ht0 (by linarith)
  have hden_ge : 2 * t ^ 2 ≤ t * (Real.exp (2 * t) - 1) := by nlinarith
  have hdiff : 2 * Real.exp t / (Real.exp (2 * t) - 1) - 1 / t =
      (t ^ 3 + 2 * t * r1 - r2) / (t * (Real.exp (2 * t) - 1)) := by
    have he1 : Real.exp t = 1 + t + t ^ 2 / 2 + r1 := by dsimp [r1]; ring
    have he2 : Real.exp (2 * t) = 1 + 2 * t + 2 * t ^ 2 + r2 := by dsimp [r2]; ring
    field_simp [ht0.ne', (by linarith : Real.exp (2 * t) - 1 ≠ 0)]
    rw [he1, he2]; ring
  have hnum_le : |t ^ 3 + 2 * t * r1 - r2| ≤ 6 * t ^ 3 := by
    have htri : |t ^ 3 + 2 * t * r1 - r2| ≤ |t ^ 3| + |2 * t * r1| + |r2| := by
      calc |t ^ 3 + 2 * t * r1 - r2| ≤ |t ^ 3 + 2 * t * r1| + |r2| := abs_sub _ _
        _ ≤ |t ^ 3| + |2 * t * r1| + |r2| := by linarith [abs_add_le (t ^ 3) (2 * t * r1)]
    rw [abs_of_pos (by positivity : 0 < t ^ 3), abs_mul,
      abs_of_pos (by positivity : 0 < 2 * t)] at htri
    have ht4 : 2 * t * |r1| ≤ t ^ 3 * (2 / 9) := by nlinarith [pow_pos ht0 3]
    nlinarith [pow_pos ht0 3]
  rw [hdiff, abs_div, abs_of_pos hden_pos]
  calc |t ^ 3 + 2 * t * r1 - r2| / (t * (Real.exp (2 * t) - 1))
      ≤ (6 * t ^ 3) / (2 * t ^ 2) := div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = 3 * t := by field_simp [ht0.ne']; ring

/-- Linear-plus-constant asymptotic expansion
`((2 / ln(√2 + 1)) k - 1 / ln(√2 + 1) + O(1 / k)) · (1 / θ)` of the lower bound in `nuR_bounds`. -/
theorem nuR_lowerBound_asymptotic (θ : ℝ) :
    (fun k : ℕ ↦
      (2 * (Real.sqrt 2 + 1) ^ (1 / (2 * (k : ℝ) - 1)) /
          ((Real.sqrt 2 + 1) ^ (2 / (2 * (k : ℝ) - 1)) - 1)) * (1 / θ) -
        (2 / Real.log (Real.sqrt 2 + 1) * (k : ℝ) - 1 / Real.log (Real.sqrt 2 + 1)) * (1 / θ))
      =O[Filter.atTop] (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  set a : ℝ := Real.sqrt 2 + 1
  have ha_gt1 : 1 < a := by dsimp [a]; linarith [sqrt_two_sub_one_mem_Ioo.1]
  have ha_pos : 0 < a := by linarith
  set α : ℝ := Real.log a
  have hα_pos : 0 < α := Real.log_pos ha_gt1
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * α + 2)
  refine Asymptotics.isBigO_iff.mpr ⟨(3 * α + 1) * |1 / θ|, Filter.eventually_atTop.mpr ⟨N0, ?_⟩⟩
  intro k hk
  have hk_gt : 2 * α + 2 < (k : ℝ) := lt_of_lt_of_le hN0 (Nat.cast_le.mpr hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hd_ge : (k : ℝ) ≤ 2 * (k : ℝ) - 1 := by linarith
  have hd_pos : 0 < 2 * (k : ℝ) - 1 := lt_of_lt_of_le hk_pos hd_ge
  set t : ℝ := α / (2 * (k : ℝ) - 1)
  have ht0 : 0 < t := div_pos hα_pos hd_pos
  have ht_half : t ≤ 1 / 2 := (div_le_div_of_nonneg_left hα_pos.le hk_pos hd_ge).trans
    ((div_le_iff₀ hk_pos).mpr (by linarith))
  have he1 : a ^ (1 / (2 * (k : ℝ) - 1)) = Real.exp t := by
    rw [Real.rpow_def_of_pos ha_pos, show Real.log a * (1 / (2 * (k : ℝ) - 1)) = t by
      dsimp [t, α]; ring]
  have he2 : a ^ (2 / (2 * (k : ℝ) - 1)) = Real.exp (2 * t) := by
    rw [Real.rpow_def_of_pos ha_pos, show Real.log a * (2 / (2 * (k : ℝ) - 1)) = 2 * t by
      dsimp [t, α]; ring]
  have hinv_t : 1 / t = 2 / α * (k : ℝ) - 1 / α := by
    dsimp only [t]; field_simp [hα_pos.ne', hd_pos.ne']
  rw [he1, he2, ← hinv_t, ← sub_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (one_div_pos.mpr hk_pos)]
  have h3t : 3 * t ≤ (3 * α + 1) * (1 / (k : ℝ)) := by
    calc 3 * t ≤ 3 * (α / (k : ℝ)) := by
          linarith [div_le_div_of_nonneg_left hα_pos.le hk_pos hd_ge]
      _ = (3 * α) * (1 / (k : ℝ)) := by ring
      _ ≤ (3 * α + 1) * (1 / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (one_div_nonneg.mpr hk_pos.le)
  calc |2 * Real.exp t / (Real.exp (2 * t) - 1) - 1 / t| * |1 / θ|
      ≤ ((3 * α + 1) * (1 / (k : ℝ))) * |1 / θ| :=
        mul_le_mul_of_nonneg_right ((csch_like_sub_inv_le ht0 ht_half).trans h3t) (abs_nonneg _)
    _ = (3 * α + 1) * |1 / θ| * (1 / (k : ℝ)) := by ring

/-- Linear-plus-constant asymptotic expansion
`((2 / ln(√2 + 1)) k + 1 / ln(√2 + 1) + O(1 / k)) · (1 / θ)` of the upper bound in `nuR_bounds`. -/
theorem nuR_upperBound_asymptotic (θ : ℝ) :
    (fun k : ℕ ↦
      (2 * (Real.sqrt 2 - 1) ^ (1 / (2 * (k : ℝ) + 1)) /
          (1 - (Real.sqrt 2 - 1) ^ (2 / (2 * (k : ℝ) + 1)))) * (1 / θ) -
        (2 / Real.log (Real.sqrt 2 + 1) * (k : ℝ) + 1 / Real.log (Real.sqrt 2 + 1)) * (1 / θ))
      =O[Filter.atTop] (fun k : ℕ ↦ 1 / (k : ℝ)) := by
  set a : ℝ := Real.sqrt 2 + 1
  have hs := sqrt_two_sub_one_mem_Ioo
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv : Real.sqrt 2 - 1 = a⁻¹ :=
    eq_inv_of_mul_eq_one_left (by dsimp [a]; linear_combination hs2)
  set α : ℝ := Real.log a
  have hα_pos : 0 < α := Real.log_pos (by dsimp [a]; linarith [hs.1])
  have hlog_sub : Real.log (Real.sqrt 2 - 1) = -α := by rw [hinv, Real.log_inv]
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * α + 2)
  refine Asymptotics.isBigO_iff.mpr ⟨(3 * α + 1) * |1 / θ|, Filter.eventually_atTop.mpr ⟨N0, ?_⟩⟩
  intro k hk
  have hk_gt : 2 * α + 2 < (k : ℝ) := lt_of_lt_of_le hN0 (Nat.cast_le.mpr hk)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hd_ge : (k : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith
  have hd_pos : 0 < 2 * (k : ℝ) + 1 := by linarith
  set t : ℝ := α / (2 * (k : ℝ) + 1)
  have ht0 : 0 < t := div_pos hα_pos hd_pos
  have ht_half : t ≤ 1 / 2 := (div_le_div_of_nonneg_left hα_pos.le hk_pos hd_ge).trans
    ((div_le_iff₀ hk_pos).mpr (by linarith))
  have hrewrite :
      2 * (Real.sqrt 2 - 1) ^ (1 / (2 * (k : ℝ) + 1)) /
          (1 - (Real.sqrt 2 - 1) ^ (2 / (2 * (k : ℝ) + 1))) =
        2 * Real.exp t / (Real.exp (2 * t) - 1) := by
    rw [Real.rpow_def_of_pos hs.1, Real.rpow_def_of_pos hs.1, hlog_sub,
      show -α * (1 / (2 * (k : ℝ) + 1)) = -t by dsimp [t]; ring,
      show -α * (2 / (2 * (k : ℝ) + 1)) = -(2 * t) by dsimp [t]; ring,
      Real.exp_neg, Real.exp_neg]
    have he2_gt1 : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith)
    have h1_ne : 1 - (Real.exp (2 * t))⁻¹ ≠ 0 := by
      have := inv_lt_one_of_one_lt₀ he2_gt1; linarith
    have he2_eq : Real.exp (2 * t) = Real.exp t * Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    field_simp [(Real.exp_pos t).ne', (Real.exp_pos (2 * t)).ne', h1_ne,
      (by linarith : Real.exp (2 * t) - 1 ≠ 0)]
    rw [he2_eq]; ring
  have hinv_t : 1 / t = 2 / α * (k : ℝ) + 1 / α := by
    dsimp only [t]; field_simp [hα_pos.ne', hd_pos.ne']
  rw [hrewrite, ← hinv_t, ← sub_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (one_div_pos.mpr hk_pos)]
  have h3t : 3 * t ≤ (3 * α + 1) * (1 / (k : ℝ)) := by
    calc 3 * t ≤ 3 * (α / (k : ℝ)) := by
          linarith [div_le_div_of_nonneg_left hα_pos.le hk_pos hd_ge]
      _ = (3 * α) * (1 / (k : ℝ)) := by ring
      _ ≤ (3 * α + 1) * (1 / (k : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (one_div_nonneg.mpr hk_pos.le)
  calc |2 * Real.exp t / (Real.exp (2 * t) - 1) - 1 / t| * |1 / θ|
      ≤ ((3 * α + 1) * (1 / (k : ℝ))) * |1 / θ| :=
        mul_le_mul_of_nonneg_right ((csch_like_sub_inv_le ht0 ht_half).trans h3t) (abs_nonneg _)
    _ = (3 * α + 1) * |1 / θ| * (1 / (k : ℝ)) := by ring

/-- Divergence `lim_{k → ∞} nuR k θ = +∞` for `θ ∈ (0, 1]`. -/
theorem tendsto_nuR_atTop {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    Filter.Tendsto (fun k ↦ nuR k θ) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  set M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set y0 : ℝ := max (1 / 2) (1 - 1 / (2 * (M' + 1)))
  have hy0_lt1 : y0 < 1 := max_lt (by norm_num)
    (by linarith [one_div_pos.mpr (by linarith : 0 < 2 * (M' + 1))])
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendsto_yR_atTop.eventually (lt_mem_nhds hy0_lt1))
  refine Filter.eventually_atTop.mpr ⟨max 1 N, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hyR := yR_mem_Ioo hk1
  have hy0_lt : y0 < yR k := hN k (le_trans (le_max_right _ _) hk)
  have h1my : 1 - yR k < 1 / (2 * (M' + 1)) := by
    have : 1 - 1 / (2 * (M' + 1)) < yR k := lt_of_le_of_lt (le_max_right _ _) hy0_lt; linarith
  have h1y2_le : 1 - (yR k) ^ 2 < 1 / (M' + 1) := by
    have : 1 + yR k < 2 := by linarith [hyR.2]
    have h1my_pos : 0 < 1 - yR k := sub_pos.mpr hyR.2
    calc 1 - (yR k) ^ 2 = (1 + yR k) * (1 - yR k) := by ring
      _ < 2 * (1 / (2 * (M' + 1))) := by nlinarith
      _ = 1 / (M' + 1) := by field_simp [(by linarith : M' + 1 ≠ 0)]
  have hscale_gt : M' + 1 < yToCflScale (yR k) := by
    rw [yToCflScale_apply, lt_div_iff₀ (by nlinarith [hyR.1, hyR.2])]
    have : (M' + 1) * (1 - (yR k) ^ 2) < (M' + 1) * (1 / (M' + 1)) :=
      mul_lt_mul_of_pos_left h1y2_le (by linarith)
    rw [mul_one_div_cancel (by linarith)] at this
    linarith [lt_of_le_of_lt (le_max_left _ _) hy0_lt]
  have h1theta : 1 ≤ 1 / θ := (one_le_div hθ.1).mpr hθ.2
  calc M ≤ M' := le_max_left _ _
    _ ≤ yToCflScale (yR k) * 1 := by linarith
    _ ≤ yToCflScale (yR k) * (1 / θ) := mul_le_mul_of_nonneg_left h1theta (by linarith)
    _ = nuR k θ := (nuR_apply k θ).symm

/-- Strict decrease `nuLFin (k + 1) θ < nuLFin k θ` for `1 ≤ k` and `0 < θ < 2k / (2k + 1)`. -/
theorem nuLFin_succ_lt {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1))) :
    nuLFin (k + 1) θ < nuLFin k θ := by
  have hθ' : θ ∈ Set.Ioo (0 : ℝ) ((2 * ((k + 1 : ℕ) : ℝ)) / (2 * ((k + 1 : ℕ) : ℝ) + 1)) :=
    ⟨hθ.1, lt_trans hθ.2 (two_mul_div_lt_succ k)⟩
  rw [nuLFin_apply, nuLFin_apply]
  exact mul_lt_mul_of_pos_right
    (strictMonoOn_yToCflScale (yL_mem_Ioo (by omega) hθ') (yL_mem_Ioo hk hθ) (yL_succ_lt hk hθ))
    (one_div_pos.mpr hθ.1)

/-- Strict decrease `nuL (k + 1) θ < nuL k θ` in `EReal` for `1 ≤ k` and
`0 < θ < 2k / (2k + 1)`. -/
theorem nuL_succ_lt {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1))) :
    nuL (k + 1) θ < nuL k θ := by
  rw [nuL_of_lt (lt_trans hθ.2 (two_mul_div_lt_succ k)), nuL_of_lt hθ.2, EReal.coe_lt_coe_iff]
  exact nuLFin_succ_lt hk hθ

private lemma yToCflScale_sqrt_theta_div_two_sub {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    yToCflScale (Real.sqrt (θ / (2 - θ))) * (1 / θ) =
      (1 / (1 - θ)) * Real.sqrt ((2 - θ) / θ) := by
  rcases hθ with ⟨hθ0, hθ1⟩
  have h2m : 0 < 2 - θ := by linarith
  have h1m : 0 < 1 - θ := by linarith
  have hsq : Real.sqrt (θ / (2 - θ)) ^ 2 = θ / (2 - θ) := Real.sq_sqrt (by positivity)
  have h1s2 : 1 - Real.sqrt (θ / (2 - θ)) ^ 2 = (2 * (1 - θ)) / (2 - θ) := by
    rw [hsq]; field_simp [h2m.ne']; ring
  have hs_mul : Real.sqrt (θ / (2 - θ)) * Real.sqrt ((2 - θ) / θ) = 1 := by
    rw [← Real.sqrt_mul (by positivity),
      show (θ / (2 - θ)) * ((2 - θ) / θ) = 1 by field_simp [hθ0.ne', h2m.ne'], Real.sqrt_one]
  have hs_pos : 0 < Real.sqrt ((2 - θ) / θ) := Real.sqrt_pos.mpr (by positivity)
  have hs_eq : Real.sqrt (θ / (2 - θ)) = 1 / Real.sqrt ((2 - θ) / θ) := by
    rw [one_div]; exact eq_inv_of_mul_eq_one_left hs_mul
  have hs_sq2 : Real.sqrt ((2 - θ) / θ) ^ 2 = (2 - θ) / θ := Real.sq_sqrt (by positivity)
  rw [yToCflScale_apply, h1s2, hs_eq]
  field_simp [hθ0.ne', h2m.ne', h1m.ne', hs_pos.ne']
  rw [hs_sq2]; field_simp [hθ0.ne', h2m.ne']

/-- Limit `lim_{k → ∞} nuLFin k θ = (1 / (1 - θ)) √((2 - θ) / θ)` for `θ ∈ (0, 1)`. -/
theorem tendsto_nuLFin_atTop {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun k ↦ nuLFin k θ) Filter.atTop
      (𝓝 ((1 / (1 - θ)) * Real.sqrt ((2 - θ) / θ))) := by
  obtain ⟨hys_mem, htend⟩ := tendsto_yL_atTop hθ
  have hcont : ContinuousAt (fun y : ℝ ↦ (2 * y / (1 - y ^ 2)) * (1 / θ))
      (Real.sqrt (θ / (2 - θ))) := by
    refine (ContinuousAt.div (by fun_prop) (by fun_prop) ?_).mul continuousAt_const
    nlinarith [hys_mem.1, hys_mem.2]
  rw [← yToCflScale_sqrt_theta_div_two_sub hθ, yToCflScale_apply,
    show (fun k ↦ nuLFin k θ) = fun k ↦ (2 * yL k θ / (1 - (yL k θ) ^ 2)) * (1 / θ) from
      funext fun k ↦ by rw [nuLFin_apply, yToCflScale_apply]]
  exact hcont.tendsto.comp htend

/-- Limit `lim_{k → ∞} nuL k θ = ((1 / (1 - θ)) √((2 - θ) / θ) : EReal)` for `θ ∈ (0, 1)`. -/
theorem tendsto_nuL_atTop {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (fun k ↦ nuL k θ) Filter.atTop
      (𝓝 (((1 / (1 - θ)) * Real.sqrt ((2 - θ) / θ) : ℝ) : EReal)) := by
  have htend : Filter.Tendsto (fun k ↦ (nuLFin k θ : EReal)) Filter.atTop
      (𝓝 (((1 / (1 - θ)) * Real.sqrt ((2 - θ) / θ) : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr (tendsto_nuLFin_atTop hθ)
  obtain ⟨N, hN⟩ := exists_nat_gt (θ / (2 * (1 - θ)) + 1)
  refine htend.congr' (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
  have hlt : θ < (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) := by
    have hk_gt : θ / (2 * (1 - θ)) + 1 < (k : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hk)
    have h1m : 0 < 2 * (1 - θ) := by linarith [hθ.2]
    have hlt_mul := (div_lt_iff₀ h1m).mp (by linarith : θ / (2 * (1 - θ)) < (k : ℝ))
    rw [lt_div_iff₀ (by positivity)]
    linarith
  exact (nuL_of_lt hlt).symm

private lemma limit_le_nuLFin {k : ℕ} (hk : 1 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1))) :
    (1 / (1 - θ)) * Real.sqrt ((2 - θ) / θ) ≤ nuLFin k θ := by
  have hθ1 : θ < 1 := by
    have : (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith [hθ.2]
  have hys_mem : Real.sqrt (θ / (2 - θ)) ∈ Set.Ioo (0 : ℝ) 1 := (tendsto_yL_atTop ⟨hθ.1, hθ1⟩).1
  rw [← yToCflScale_sqrt_theta_div_two_sub ⟨hθ.1, hθ1⟩, nuLFin_apply]
  exact mul_le_mul_of_nonneg_right
    (strictMonoOn_yToCflScale hys_mem (yL_mem_Ioo hk hθ) (yL_limit_lower_bound hk hθ)).le
    (one_div_nonneg.mpr hθ.1.le)

/-- Right-hand divergence `lim_{θ → 0⁺} nuLFin k θ = +∞` for `1 ≤ k`. -/
theorem tendsto_nuLFin_zero {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (nuLFin k) (𝓝[>] 0) Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro M
  set M' : ℝ := max M 1 + 1
  have hM'_pos : 0 < M' := by dsimp [M']; positivity
  set δ : ℝ := min ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1)) (1 / M' ^ 2)
  have hB_pos : (0 : ℝ) < (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; positivity
  have hδ_pos : 0 < δ := lt_min hB_pos (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with θ ⟨hθ0, hθδ⟩
  have hθ_B : θ < (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) := lt_of_lt_of_le hθδ (min_le_left _ _)
  have hθ1 : θ < 1 := by
    have : (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hθ_M : θ < 1 / M' ^ 2 := lt_of_lt_of_le hθδ (min_le_right _ _)
  have hfrac : M' ^ 2 < (2 - θ) / θ := by
    rw [lt_div_iff₀ hθ0]
    have : M' ^ 2 * θ < M' ^ 2 * (1 / M' ^ 2) := mul_lt_mul_of_pos_left hθ_M (sq_pos_of_pos hM'_pos)
    rw [mul_one_div_cancel (sq_pos_of_pos hM'_pos).ne'] at this
    linarith
  have hsqrt : M' < Real.sqrt ((2 - θ) / θ) := by
    rw [← Real.sqrt_sq hM'_pos.le]; exact Real.sqrt_lt_sqrt (sq_nonneg M') hfrac
  have h1m : 1 ≤ 1 / (1 - θ) := (one_le_div (by linarith)).mpr (by linarith)
  have hlow := limit_le_nuLFin hk ⟨hθ0, hθ_B⟩
  calc M ≤ M' := le_trans (le_max_left M 1) (by linarith)
    _ ≤ 1 * Real.sqrt ((2 - θ) / θ) := by linarith
    _ ≤ (1 / (1 - θ)) * Real.sqrt ((2 - θ) / θ) :=
        mul_le_mul_of_nonneg_right h1m (Real.sqrt_nonneg _)
    _ ≤ nuLFin k θ := hlow

/-- Extended-real right-hand limit `lim_{θ → 0⁺} nuL k θ = ⊤` for `1 ≤ k`. -/
theorem tendsto_nuL_zero {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (nuL k) (𝓝[>] 0) (𝓝 (⊤ : EReal)) := by
  have htend : Filter.Tendsto (fun θ ↦ (nuLFin k θ : EReal)) (𝓝[>] 0) (𝓝 ⊤) :=
    EReal.tendsto_coe_nhds_top_iff.mpr (tendsto_nuLFin_zero hk)
  have hB_pos : (0 : ℝ) < (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) := by
    have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; positivity
  refine htend.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hB_pos] with θ hθ
  exact (nuL_of_lt hθ.2).symm

/-- Left-hand divergence `lim_{θ → (2k/(2k+1))⁻} nuLFin k θ = +∞` for `1 ≤ k`. -/
theorem tendsto_nuLFin_two_mul_div {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (nuLFin k) (𝓝[<] ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1))) Filter.atTop := by
  set B : ℝ := (2 * (k : ℝ)) / (2 * (k : ℝ) + 1)
  have hB_pos : 0 < B := by
    dsimp only [B]; have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; positivity
  have hB_lt1 : B < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hscale : Filter.Tendsto (fun y : ℝ ↦ 2 * y / (1 - y ^ 2)) (𝓝[<] 1) Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro M
    set M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set y0 : ℝ := max (1 / 2) (1 - 1 / (2 * (M' + 1)))
    have hy0_lt1 : y0 < 1 := max_lt (by norm_num)
      (by linarith [one_div_pos.mpr (by linarith : 0 < 2 * (M' + 1))])
    filter_upwards [Ioo_mem_nhdsLT hy0_lt1] with y ⟨hy0y, hy1⟩
    have h1my : 1 - y < 1 / (2 * (M' + 1)) := by
      have : 1 - 1 / (2 * (M' + 1)) < y := lt_of_le_of_lt (le_max_right _ _) hy0y; linarith
    have hy_half : 1 / 2 < y := lt_of_le_of_lt (le_max_left _ _) hy0y
    have h1my_pos : 0 < 1 - y := sub_pos.mpr hy1
    have h1y2_lt : 1 - y ^ 2 < 1 / (M' + 1) := by
      have : 1 + y < 2 := by linarith
      calc 1 - y ^ 2 = (1 + y) * (1 - y) := by ring
        _ < 2 * (1 / (2 * (M' + 1))) := by nlinarith
        _ = 1 / (M' + 1) := by field_simp [(by linarith : M' + 1 ≠ 0)]
    have hscale_gt : M' + 1 < 2 * y / (1 - y ^ 2) := by
      rw [lt_div_iff₀ (by nlinarith [hy_half, hy1])]
      have : (M' + 1) * (1 - y ^ 2) < (M' + 1) * (1 / (M' + 1)) :=
        mul_lt_mul_of_pos_left h1y2_lt (by linarith)
      rw [mul_one_div_cancel (by linarith)] at this; linarith
    exact le_trans (le_max_left M 1) (le_of_lt (by linarith : M' < 2 * y / (1 - y ^ 2)))
  have hy_within : Filter.Tendsto (yL k) (𝓝[<] B) (𝓝[<] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_yL_two_mul_div hk, by
      filter_upwards [Ioo_mem_nhdsLT hB_pos] with θ hθ
      exact (yL_mem_Ioo hk hθ).2⟩
  have hcomp := hscale.comp hy_within
  rw [Filter.tendsto_atTop] at hcomp ⊢
  intro M
  filter_upwards [hcomp (max M 0), Ioo_mem_nhdsLT hB_pos] with θ hθ_sc hθ_mem
  have h1th : 1 ≤ 1 / θ := (one_le_div hθ_mem.1).mpr (le_trans hθ_mem.2.le hB_lt1.le)
  have hle : max M 0 ≤ 2 * yL k θ / (1 - (yL k θ) ^ 2) := hθ_sc
  rw [nuLFin_apply, yToCflScale_apply]
  calc M ≤ max M 0 := le_max_left _ _
    _ ≤ (2 * yL k θ / (1 - (yL k θ) ^ 2)) * 1 := by linarith
    _ ≤ (2 * yL k θ / (1 - (yL k θ) ^ 2)) * (1 / θ) :=
      mul_le_mul_of_nonneg_left h1th (le_trans (le_max_right M 0) hle)

/-- Extended-real left-hand limit `lim_{θ → (2k/(2k+1))⁻} nuL k θ = ⊤` for `1 ≤ k`. -/
theorem tendsto_nuL_two_mul_div {k : ℕ} (hk : 1 ≤ k) :
    Filter.Tendsto (nuL k) (𝓝[<] ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1))) (𝓝 (⊤ : EReal)) := by
  have htend : Filter.Tendsto (fun θ ↦ (nuLFin k θ : EReal))
      (𝓝[<] ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1))) (𝓝 ⊤) :=
    EReal.tendsto_coe_nhds_top_iff.mpr (tendsto_nuLFin_two_mul_div hk)
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  exact (nuL_of_lt hθ).symm

/-! ### 5. Critical parameter `θ_k`, `k = 1` closed forms, main classification, and benchmarks -/

/-- Critical time-stepping weight `θ_k = Θ(y_R(k), k)` where `ν_R(k, θ_k) = ν_L(k, θ_k)`. -/
noncomputable def thetaCrit (k : ℕ) : ℝ := thetaAux (yR k) k
/-- Definitional expansion of `thetaCrit`. -/
theorem thetaCrit_def (k : ℕ) : thetaCrit k = thetaAux (yR k) k := by rfl
/-- Evaluation of `thetaCrit`. -/
@[simp, grind =] theorem thetaCrit_apply (k : ℕ) : thetaCrit k = thetaAux (yR k) k := by rfl

/-- Explicit `k = 1` lower CFL threshold `nuR 1 θ = 2 / θ` for all `θ : ℝ`. -/
theorem nuR_one (θ : ℝ) : nuR 1 θ = 2 / θ := by
  set y : ℝ := yR 1
  have hy := yR_mem_Ioo le_rfl
  have h0 := polyPR_yR le_rfl; rw [polyPR_apply] at h0
  have h0' : y ^ 4 + y ^ 3 + y - 1 = 0 := by
    simpa only [mul_one, show (2 : ℕ) * 1 + 1 = 3 by rfl, show (2 : ℕ) * 1 - 1 = 1 by rfl,
      pow_one] using h0
  have hfac : y ^ 4 + y ^ 3 + y - 1 = (y ^ 2 + 1) * (y ^ 2 + y - 1) := by ring
  have hquad : y ^ 2 + y - 1 = 0 :=
    (mul_eq_zero.mp (hfac.symm.trans h0')).resolve_left (by positivity)
  have hy_scale : yToCflScale y = 2 := by
    rw [yToCflScale_apply]
    have h1y2 : 1 - y ^ 2 = y := by linarith
    rw [h1y2, mul_div_cancel_right₀ _ hy.1.ne']
  rw [nuR_apply, hy_scale]; ring

/-- Explicit `k = 1` finite upper CFL threshold `nuLFin 1 θ = 2 / √(θ (2 - 3 θ))` for
`θ ∈ (0, 2 / 3)`. -/
theorem nuLFin_one {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (2 / 3)) :
    nuLFin 1 θ = 2 / Real.sqrt (θ * (2 - 3 * θ)) := by
  have hθ' : θ ∈ Set.Ioo (0 : ℝ) ((2 * ((1 : ℕ) : ℝ)) / (2 * ((1 : ℕ) : ℝ) + 1)) := by
    norm_num; exact hθ
  set y : ℝ := yL 1 θ
  have hy := yL_mem_Ioo le_rfl hθ'
  have haux := thetaAux_yL le_rfl hθ'; rw [thetaAux_apply] at haux
  have haux' : 2 * y ^ 2 * (1 - y ^ 4) / ((1 + y ^ 2) * (1 - y ^ 6)) = θ := by
    simpa only [mul_one, show (4 : ℕ) * 1 + 2 = 6 by rfl] using haux
  have h1y2 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  have h1y6 : 1 - y ^ 6 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by norm_num))).ne'
  have hfac1 : 1 - y ^ 4 = (1 - y ^ 2) * (1 + y ^ 2) := by ring
  have hfac2 : 1 - y ^ 6 = (1 - y ^ 2) * (1 + y ^ 2 + y ^ 4) := by ring
  have hsimp : 2 * y ^ 2 / (1 + y ^ 2 + y ^ 4) = θ := by
    rw [← haux', hfac1, hfac2]; field_simp [h1y2, (by positivity : 1 + y ^ 2 ≠ 0)]
  have hden_pos : 0 < 1 + y ^ 2 + y ^ 4 := by positivity
  have hpoly : θ * (1 + y ^ 2 + y ^ 4) = 2 * y ^ 2 := (div_eq_iff hden_pos.ne').mp hsimp |>.symm
  have hsq_eq : ((1 - y ^ 2) / y) ^ 2 = (2 - 3 * θ) / θ := by
    have hmul : (1 + y ^ 2 + y ^ 4) - 3 * y ^ 2 = (1 - y ^ 2) ^ 2 := by ring
    have hnum_eq : (1 - y ^ 2) ^ 2 * θ = (2 - 3 * θ) * y ^ 2 := by
      linear_combination hpoly - θ * hmul
    rw [div_pow, div_eq_div_iff (pow_ne_zero 2 hy.1.ne') hθ.1.ne']
    exact hnum_eq
  have hpos_lhs : 0 < (1 - y ^ 2) / y := div_pos (by nlinarith [hy.1, hy.2]) hy.1
  have hsqrt_eq : (1 - y ^ 2) / y = Real.sqrt ((2 - 3 * θ) / θ) := by
    rw [← hsq_eq, Real.sqrt_sq hpos_lhs.le]
  have h2m3_pos : 0 < 2 - 3 * θ := by linarith [hθ.2]
  have hmul_sq : Real.sqrt ((2 - 3 * θ) / θ) * θ = Real.sqrt (θ * (2 - 3 * θ)) := by
    have hθ_pos := hθ.1
    calc Real.sqrt ((2 - 3 * θ) / θ) * θ
        = Real.sqrt ((2 - 3 * θ) / θ) * Real.sqrt (θ ^ 2) := by rw [Real.sqrt_sq hθ_pos.le]
      _ = Real.sqrt (((2 - 3 * θ) / θ) * θ ^ 2) :=
          (Real.sqrt_mul (div_nonneg h2m3_pos.le hθ_pos.le) (θ ^ 2)).symm
      _ = Real.sqrt (θ * (2 - 3 * θ)) := by congr 1; field_simp [hθ_pos.ne']
  rw [nuLFin_apply, yToCflScale_apply]
  calc 2 * y / (1 - y ^ 2) * (1 / θ) = 2 / (((1 - y ^ 2) / y) * θ) := by
        field_simp [hy.1.ne', h1y2, hθ.1.ne']
    _ = 2 / Real.sqrt (θ * (2 - 3 * θ)) := by rw [hsqrt_eq, hmul_sq]

/-- Exact `k = 1` critical value `thetaCrit 1 = 1 / 2`. -/
theorem thetaCrit_one : thetaCrit 1 = 1 / 2 := by
  set y : ℝ := yR 1
  have hy := yR_mem_Ioo le_rfl
  have h0 := polyPR_yR le_rfl; rw [polyPR_apply] at h0
  have h0' : y ^ 4 + y ^ 3 + y - 1 = 0 := by
    simpa only [mul_one, show (2 : ℕ) * 1 + 1 = 3 by rfl, show (2 : ℕ) * 1 - 1 = 1 by rfl,
      pow_one] using h0
  have hfac : y ^ 4 + y ^ 3 + y - 1 = (y ^ 2 + 1) * (y ^ 2 + y - 1) := by ring
  have hquad : y ^ 2 + y - 1 = 0 :=
    (mul_eq_zero.mp (hfac.symm.trans h0')).resolve_left (by positivity)
  have h1y2 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  have h1y6 : 1 - y ^ 6 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by norm_num))).ne'
  have hnum : 4 * y ^ 2 * (1 - y ^ 4) = (1 + y ^ 2) * (1 - y ^ 6) := by
    have hid : 4 * y ^ 2 * (1 - y ^ 4) - (1 + y ^ 2) * (1 - y ^ 6) =
        (y ^ 6 + y ^ 5 - 3 * y ^ 4 + y ^ 2 - y - 1) * (y ^ 2 + y - 1) := by
      have hy2 : y ^ 2 = 1 - y := by linarith
      have hy4 : y ^ 4 = 2 - 3 * y := by calc
        y ^ 4 = (y ^ 2) ^ 2 := by ring
        _ = (1 - y) ^ 2 := by rw [hy2]
        _ = 1 - 2 * y + y ^ 2 := by ring
        _ = 2 - 3 * y := by rw [hy2]; ring
      have hy6 : y ^ 6 = 5 - 8 * y := by calc
        y ^ 6 = y ^ 2 * y ^ 4 := by ring
        _ = (1 - y) * (2 - 3 * y) := by rw [hy2, hy4]
        _ = 2 - 5 * y + 3 * y ^ 2 := by ring
        _ = 5 - 8 * y := by rw [hy2]; ring
      rw [hy2, hy4, hy6]; linarith
    have hzero :
        (y ^ 6 + y ^ 5 - 3 * y ^ 4 + y ^ 2 - y - 1) * (y ^ 2 + y - 1) = 0 := by
      rw [hquad, mul_zero]
    linarith
  rw [thetaCrit_apply, thetaAux_apply]
  simp only [mul_one, show (4 : ℕ) * 1 + 2 = 6 by rfl]
  rw [div_eq_div_iff (mul_ne_zero (by positivity) h1y6) (by norm_num)]
  linear_combination hnum

/-- Strict monotonicity `thetaCrit k < thetaCrit (k + 1)` for `1 ≤ k`. -/
theorem thetaCrit_lt_succ {k : ℕ} (hk : 1 ≤ k) : thetaCrit k < thetaCrit (k + 1) := by
  have h1 : thetaAux (yR k) k < thetaAux (yR k) (k + 1) := thetaAux_lt_succ k (yR_mem_Ioo hk)
  have h2 : thetaAux (yR k) (k + 1) < thetaAux (yR (k + 1)) (k + 1) :=
    strictMonoOn_thetaAux (by omega) (yR_mem_Ioo hk) (yR_mem_Ioo (by omega)) (yR_lt_succ hk)
  exact lt_trans h1 h2

private lemma half_le_thetaCrit {k : ℕ} (hk : 1 ≤ k) : 1 / 2 ≤ thetaCrit k := by
  induction k, hk using Nat.le_induction with
  | base => rw [thetaCrit_one]
  | succ m hm ih => exact le_trans ih (thetaCrit_lt_succ hm).le

/-- Membership `thetaCrit k ∈ [1 / 2, 2k / (2k + 1))` for `1 ≤ k`. -/
theorem thetaCrit_mem_Ico {k : ℕ} (hk : 1 ≤ k) :
    thetaCrit k ∈ Set.Ico (1 / 2 : ℝ) ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1)) :=
  ⟨half_le_thetaCrit hk, (thetaAux_mem_Ioo hk (yR_mem_Ioo hk)).2⟩

/-- Equivalence `(nuR k θ : EReal) = nuL k θ ↔ θ = thetaCrit k` for `1 ≤ k` and `θ ∈ (0, 1]`. -/
theorem nuR_eq_nuL_iff {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    (nuR k θ : EReal) = nuL k θ ↔ θ = thetaCrit k := by
  by_cases hlt : θ < (2 * (k : ℝ)) / (2 * (k : ℝ) + 1)
  · rw [nuL_of_lt hlt, EReal.coe_eq_coe_iff, nuR_apply, nuLFin_apply]
    have hpos : 0 < 1 / θ := one_div_pos.mpr hθ.1
    have hyR := yR_mem_Ioo hk; have hyL := yL_mem_Ioo hk ⟨hθ.1, hlt⟩
    rw [mul_left_inj' hpos.ne', strictMonoOn_yToCflScale.injOn.eq_iff hyR hyL]
    constructor
    · intro heq; rw [thetaCrit_apply, heq, thetaAux_yL hk ⟨hθ.1, hlt⟩]
    · intro hθeq
      have hcrit : thetaAux (yR k) k = thetaAux (yL k θ) k := by
        rw [← thetaCrit_apply, ← hθeq, thetaAux_yL hk ⟨hθ.1, hlt⟩]
      exact (strictMonoOn_thetaAux hk).injOn hyR hyL hcrit
  · push Not at hlt; rw [nuL_of_ge hlt]
    exact ⟨fun h ↦ absurd h (EReal.coe_ne_top _),
      fun h ↦ by linarith [(thetaCrit_mem_Ico hk).2]⟩

/-- Existence and uniqueness of `θ_k ∈ [1 / 2, 2k / (2k + 1))` solving `nuR k θ = nuL k θ`. -/
theorem existsUnique_thetaCrit {k : ℕ} (hk : 1 ≤ k) :
    ∃! θ : ℝ, θ ∈ Set.Ico (1 / 2 : ℝ) ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1)) ∧
      (nuR k θ : EReal) = nuL k θ := by
  have hmem := thetaCrit_mem_Ico hk
  have hB1 : (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨thetaCrit k, ⟨hmem, (nuR_eq_nuL_iff hk ⟨by linarith [hmem.1],
    by linarith [hmem.2]⟩).mpr rfl⟩, fun θ ⟨hθ, heq⟩ ↦
      (nuR_eq_nuL_iff hk ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).mp heq⟩

/-- Ordering equivalence `(nuR k θ : EReal) < nuL k θ ↔ thetaCrit k < θ` for `1 ≤ k` and
`θ ∈ (0, 1]`. -/
theorem nuR_lt_nuL_iff {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    (nuR k θ : EReal) < nuL k θ ↔ thetaCrit k < θ := by
  by_cases hlt : θ < (2 * (k : ℝ)) / (2 * (k : ℝ) + 1)
  · rw [nuL_of_lt hlt, EReal.coe_lt_coe_iff, nuR_apply, nuLFin_apply,
      mul_lt_mul_iff_left₀ (one_div_pos.mpr hθ.1)]
    have hyR := yR_mem_Ioo hk; have hyL := yL_mem_Ioo hk ⟨hθ.1, hlt⟩
    rw [strictMonoOn_yToCflScale.lt_iff_lt hyR hyL, thetaCrit_apply]
    have hiff := ((strictMonoOn_thetaAux hk).lt_iff_lt hyR hyL).symm
    rwa [thetaAux_yL hk ⟨hθ.1, hlt⟩] at hiff
  · push Not at hlt; rw [nuL_of_ge hlt]
    exact ⟨fun _ ↦ lt_of_lt_of_le (thetaCrit_mem_Ico hk).2 hlt, fun _ ↦ EReal.coe_lt_top _⟩

/-- For `1 ≤ k` and `θ ∈ (0, 1 / 2)`, `nuL k θ < (nuR k θ : EReal)`. -/
theorem nuL_lt_nuR_of_lt_half {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    nuL k θ < (nuR k θ : EReal) := by
  have hθ_Ioc : θ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hθ.1, by linarith [hθ.2]⟩
  have hle_crit : θ < thetaCrit k := lt_of_lt_of_le hθ.2 (thetaCrit_mem_Ico hk).1
  by_contra hge; push Not at hge
  rcases eq_or_lt_of_le hge with heq | hlt
  · have := (nuR_eq_nuL_iff hk hθ_Ioc).mp heq; linarith
  · have := (nuR_lt_nuL_iff hk hθ_Ioc).mp hlt; linarith

/-- Explicit negative matrix entry for `θ ∈ [0, 1 / 2)`, `1 ≤ k`, `0 < ν`. -/
theorem centeredThetaMatrix_odd_exists_neg_of_lt_half {k : ℕ} (hk : 1 ≤ k) {θ ν : ℝ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) (1 / 2)) (hν : 0 < ν) :
    ∃ i j : Fin (2 * k + 1), centeredThetaMatrix (2 * k + 1) θ ν i j < 0 := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · have hm : 3 ≤ 2 * k + 1 := by omega
    have : NeZero (2 * k + 1) := ⟨by omega⟩
    refine ⟨0, ⟨2 * k, by omega⟩, ?_⟩
    have hne : (0 : Fin (2 * k + 1)) ≠ ⟨2 * k, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    rw [centeredThetaMatrix_theta_zero, Matrix.add_apply, Matrix.one_apply_ne hne, zero_add,
      Matrix.smul_apply, smul_eq_mul, show (⟨2 * k, by omega⟩ : Fin (2 * k + 1)) =
        ⟨(2 * k + 1) - 1, by omega⟩ from rfl, centeredDiff2Matrix_zero_last hm]
    linarith
  · have hθ_Ioc : θ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hθ_pos, by linarith [hθ.2]⟩
    have hlt := nuL_lt_nuR_of_lt_half hk ⟨hθ_pos, hθ.2⟩
    have hnot : ¬ ((nuR k θ : EReal) ≤ (ν : EReal) ∧ (ν : EReal) ≤ nuL k θ) := fun ⟨h1, h2⟩ ↦
      not_lt.mpr (h1.trans h2) hlt
    rw [← isEntrywiseNonneg_centeredThetaMatrix_odd_iff hk hθ_Ioc hν, Matrix.isEntrywiseNonneg_iff]
      at hnot
    push Not at hnot; exact hnot

/-- Non-positivity for `θ ∈ [0, 1 / 2)`: `M(2k + 1, θ, ν)` is never entrywise non-negative
(`1 ≤ k`, `0 < ν`). -/
theorem not_isEntrywiseNonneg_centeredThetaMatrix_odd_of_lt_half {k : ℕ} (hk : 1 ≤ k) {θ ν : ℝ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) (1 / 2)) (hν : 0 < ν) :
    ¬ (centeredThetaMatrix (2 * k + 1) θ ν).IsEntrywiseNonneg := by
  obtain ⟨i, j, hij⟩ := centeredThetaMatrix_odd_exists_neg_of_lt_half hk hθ hν
  rw [Matrix.isEntrywiseNonneg_iff]; push Not; exact ⟨i, j, hij⟩

/-- Non-positivity-preservation for `θ ∈ [0, 1 / 2)` (`1 ≤ k`, `0 < ν`). -/
theorem not_isFullyDiscretePosPreserving_centeredThetaMatrix_odd_of_lt_half {k : ℕ} (hk : 1 ≤ k)
    {θ ν : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) (1 / 2)) (hν : 0 < ν) :
    ¬ IsFullyDiscretePosPreserving (centeredThetaMatrix (2 * k + 1) θ ν) := by
  rw [isFullyDiscretePosPreserving_iff_isEntrywiseNonneg]
  exact not_isEntrywiseNonneg_centeredThetaMatrix_odd_of_lt_half hk hθ hν

/-- Exact classification at `θ = 1 / 2`: `M(2k + 1, 1 / 2, ν) ≥ 0 ↔ k = 1 ∧ ν = 4` (`1 ≤ k`,
`0 < ν`). -/
theorem isEntrywiseNonneg_centeredThetaMatrix_odd_half_iff {k : ℕ} (hk : 1 ≤ k) {ν : ℝ}
    (hν : 0 < ν) :
    (centeredThetaMatrix (2 * k + 1) (1 / 2) ν).IsEntrywiseNonneg ↔ k = 1 ∧ ν = 4 := by
  have hθ_Ioc : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by norm_num
  rw [isEntrywiseNonneg_centeredThetaMatrix_odd_iff hk hθ_Ioc hν]
  have hR1 : nuR 1 (1 / 2) = 4 := by rw [nuR_one]; norm_num
  have hL1 : nuLFin 1 (1 / 2) = 4 := by
    rw [nuLFin_one (by norm_num), show (1 / 2 : ℝ) * (2 - 3 * (1 / 2)) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hL1_ere : nuL 1 (1 / 2) = ((4 : ℝ) : EReal) := by
    rw [nuL_of_lt (by norm_num : (1 / 2 : ℝ) < (2 * ((1 : ℕ) : ℝ)) / (2 * ((1 : ℕ) : ℝ) + 1)),
      hL1]
  constructor
  · rintro ⟨h1, h2⟩
    rcases eq_or_lt_of_le hk with rfl | hk2
    · change (nuR 1 (1 / 2) : EReal) ≤ (ν : EReal) at h1
      change (ν : EReal) ≤ nuL 1 (1 / 2) at h2
      rw [hR1, EReal.coe_le_coe_iff] at h1
      rw [hL1_ere, EReal.coe_le_coe_iff] at h2
      exact ⟨rfl, le_antisymm h2 h1⟩
    · have hcrit_gt : (1 / 2 : ℝ) < thetaCrit k := by
        have hlt1 := thetaCrit_lt_succ (by omega : 1 ≤ 1)
        rw [thetaCrit_one] at hlt1
        have hle_m : ∀ m : ℕ, 2 ≤ m → thetaCrit 2 ≤ thetaCrit m := fun m hm ↦ by
          induction m, hm using Nat.le_induction with
          | base => exact le_rfl
          | succ n hn ih => exact le_trans ih (thetaCrit_lt_succ (by omega)).le
        exact lt_of_lt_of_le hlt1 (hle_m k hk2)
      have hcontra : ¬ ((nuR k (1 / 2) : EReal) ≤ nuL k (1 / 2)) := by
        intro hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · have := (nuR_eq_nuL_iff hk hθ_Ioc).mp heq; linarith
        · have := (nuR_lt_nuL_iff hk hθ_Ioc).mp hlt; linarith
      exact False.elim (hcontra (h1.trans h2))
  · rintro ⟨rfl, rfl⟩
    rw [hR1, hL1_ere]
    exact ⟨le_rfl, le_rfl⟩

/-- Crank–Nicolson (`θ = 1 / 2`) positivity-preservation classification (`1 ≤ k`, `0 < ν`). -/
theorem isFullyDiscretePosPreserving_centeredThetaMatrix_odd_half_iff {k : ℕ} (hk : 1 ≤ k) {ν : ℝ}
    (hν : 0 < ν) :
    IsFullyDiscretePosPreserving (centeredThetaMatrix (2 * k + 1) (1 / 2) ν) ↔ k = 1 ∧ ν = 4 := by
  rw [isFullyDiscretePosPreserving_iff_isEntrywiseNonneg]
  exact isEntrywiseNonneg_centeredThetaMatrix_odd_half_iff hk hν

/-- Finiteness of the set of grid parameters `k ≥ 1` admitting some `ν > 0` with
`M(2k + 1, θ, ν) ≥ 0` when `θ ∈ (1 / 2, 1)`. -/
theorem finite_admissible_odd_grids_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    {k : ℕ | 1 ≤ k ∧ ∃ ν > 0, (centeredThetaMatrix (2 * k + 1) θ ν).IsEntrywiseNonneg}.Finite := by
  have hθ_Ioo01 : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.1], hθ.2⟩
  have hθ_Ioc : θ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hθ_Ioo01.1, hθ_Ioo01.2.le⟩
  set L : ℝ := (1 / (1 - θ)) * Real.sqrt ((2 - θ) / θ)
  have hlim_L : Filter.Tendsto (fun k ↦ nuL k θ) Filter.atTop (𝓝 (L : EReal)) :=
    tendsto_nuL_atTop hθ_Ioo01
  have hlim_R : Filter.Tendsto (fun k ↦ nuR k θ) Filter.atTop Filter.atTop :=
    tendsto_nuR_atTop hθ_Ioc
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp
    (hlim_L.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.mpr (lt_add_one L))))
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp (hlim_R.eventually_gt_atTop (L + 1))
  refine (Set.finite_lt_nat (max N1 N2)).subset fun k ⟨hk1, ν, hν, hM⟩ ↦ ?_
  change k < max N1 N2
  by_contra! hge
  have hk1_le : N1 ≤ k := le_trans (le_max_left _ _) hge
  have hk2_le : N2 ≤ k := le_trans (le_max_right _ _) hge
  rw [isEntrywiseNonneg_centeredThetaMatrix_odd_iff hk1 hθ_Ioc hν] at hM
  have h1 : (nuR k θ : EReal) ≤ nuL k θ := hM.1.trans hM.2
  have h2 : nuL k θ < ((L + 1 : ℝ) : EReal) := hN1 k hk1_le
  have h3 : ((L + 1 : ℝ) : EReal) < (nuR k θ : EReal) := EReal.coe_lt_coe_iff.mpr (hN2 k hk2_le)
  exact absurd (h3.trans_le (h1.trans h2.le)) (lt_irrefl _)

/-- Nonemptiness of the set of admissible grid parameters `k ≥ 1` for `θ ∈ (1 / 2, 1)`
(witnessed by `k = 1`). -/
theorem nonempty_admissible_odd_grids_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    {k : ℕ | 1 ≤ k ∧
      ∃ ν > 0, (centeredThetaMatrix (2 * k + 1) θ ν).IsEntrywiseNonneg}.Nonempty := by
  have hθ_Ioc : θ ∈ Set.Ioc (0 : ℝ) 1 := ⟨by linarith [hθ.1], hθ.2.le⟩
  refine ⟨1, le_rfl, nuR 1 θ, nuR_pos le_rfl hθ_Ioc.1, ?_⟩
  rw [isEntrywiseNonneg_centeredThetaMatrix_odd_iff le_rfl hθ_Ioc (nuR_pos le_rfl hθ_Ioc.1)]
  exact ⟨le_rfl, ((nuR_lt_nuL_iff le_rfl hθ_Ioc).mpr (by rw [thetaCrit_one]; exact hθ.1)).le⟩

/-- Positivity-preservation characterization on `θ ∈ (0, 1]` (`1 ≤ k`, `0 < ν`). -/
theorem isFullyDiscretePosPreserving_centeredThetaMatrix_odd_iff {k : ℕ} (hk : 1 ≤ k) {θ ν : ℝ}
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (hν : 0 < ν) :
    IsFullyDiscretePosPreserving (centeredThetaMatrix (2 * k + 1) θ ν) ↔
      (nuR k θ : EReal) ≤ (ν : EReal) ∧ (ν : EReal) ≤ nuL k θ := by
  rw [isFullyDiscretePosPreserving_iff_isEntrywiseNonneg]
  exact isEntrywiseNonneg_centeredThetaMatrix_odd_iff hk hθ hν

/-- Backward-Euler (`θ = 1`) entrywise non-negativity equivalence
`M(2k + 1, 1, ν) ≥ 0 ↔ nuR k 1 ≤ ν` (`1 ≤ k`, `0 < ν`). -/
theorem isEntrywiseNonneg_centeredThetaMatrix_odd_one_iff {k : ℕ} (hk : 1 ≤ k) {ν : ℝ}
    (hν : 0 < ν) :
    (centeredThetaMatrix (2 * k + 1) 1 ν).IsEntrywiseNonneg ↔ nuR k 1 ≤ ν := by
  have hθ_Ioc : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by norm_num
  have hge : (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) ≤ (1 : ℝ) :=
    (div_le_one (by positivity)).mpr (by linarith)
  rw [isEntrywiseNonneg_centeredThetaMatrix_odd_iff hk hθ_Ioc hν, nuL_of_ge hge,
    EReal.coe_le_coe_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_top⟩⟩

/-- Backward-Euler (`θ = 1`) positivity-preservation equivalence (`1 ≤ k`, `0 < ν`). -/
theorem isFullyDiscretePosPreserving_centeredThetaMatrix_odd_one_iff {k : ℕ} (hk : 1 ≤ k) {ν : ℝ}
    (hν : 0 < ν) :
    IsFullyDiscretePosPreserving (centeredThetaMatrix (2 * k + 1) 1 ν) ↔ nuR k 1 ≤ ν := by
  rw [isFullyDiscretePosPreserving_iff_isEntrywiseNonneg]
  exact isEntrywiseNonneg_centeredThetaMatrix_odd_one_iff hk hν

/-- Bundled monotonicity, divergence, and `θ = 1` two-sided estimates for `nuR k 1`. -/
theorem nuR_one_theta_properties {k : ℕ} (hk : 1 ≤ k) :
    0 < nuR k 1 ∧ nuR k 1 < nuR (k + 1) 1 ∧
      Filter.Tendsto (fun m ↦ nuR m 1) Filter.atTop Filter.atTop ∧
      (2 * (Real.sqrt 2 + 1) ^ (1 / (2 * (k : ℝ) - 1)) /
          ((Real.sqrt 2 + 1) ^ (2 / (2 * (k : ℝ) - 1)) - 1) < nuR k 1 ∧
        nuR k 1 <
          2 * (Real.sqrt 2 - 1) ^ (1 / (2 * (k : ℝ) + 1)) /
            (1 - (Real.sqrt 2 - 1) ^ (2 / (2 * (k : ℝ) + 1)))) := by
  have hθ : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by norm_num
  obtain ⟨hb1, hb2⟩ := nuR_bounds hk hθ
  simp only [div_one, mul_one] at hb1 hb2
  exact ⟨nuR_pos hk zero_lt_one, nuR_lt_succ hk hθ, tendsto_nuR_atTop hθ, hb1, hb2⟩

/-- Simultaneous corner vanishing at `(thetaCrit k, nuR k (thetaCrit k))` (`1 ≤ k`):
both `M_{1, 1}` and `M_{1, 2k+1}` vanish while `M` remains entrywise non-negative. -/
theorem centeredThetaMatrix_corner_vanish {k : ℕ} (hk : 1 ≤ k) :
    let θ := thetaCrit k
    let ν := nuR k θ
    centeredThetaMatrix (2 * k + 1) θ ν 0 0 = 0 ∧
      centeredThetaMatrix (2 * k + 1) θ ν 0 ⟨2 * k, by omega⟩ = 0 ∧
      (centeredThetaMatrix (2 * k + 1) θ ν).IsEntrywiseNonneg := by
  intro θ ν
  have hmem := thetaCrit_mem_Ico hk
  have hθ_pos : 0 < θ := by linarith [hmem.1]
  have hθ_Ioc : θ ∈ Set.Ioc (0 : ℝ) 1 := by
    have : (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    exact ⟨hθ_pos, by linarith [hmem.2]⟩
  have hν_pos : 0 < ν := nuR_pos hk hθ_pos
  have hy_eq : yParam θ ν = yR k := by
    have hprod : θ * ν = yToCflScale (yR k) := by
      dsimp only [ν]; rw [nuR_apply]; field_simp [hθ_pos.ne']
    have hy_sc := yToCflScale_yParam hθ_pos hν_pos
    rw [hprod] at hy_sc
    exact strictMonoOn_yToCflScale.injOn (yParam_mem_Ioo hθ_pos hν_pos) (yR_mem_Ioo hk) hy_sc
  have h00 : centeredThetaMatrix (2 * k + 1) θ ν 0 0 = 0 := by
    rw [centeredThetaMatrix_odd_zero_zero_eq hk hθ_pos hν_pos, hy_eq,
      (polyPL_eq_zero_iff_eq_thetaAux k θ (yR_mem_Ioo hk)).mpr rfl, zero_div]
  have hlast : centeredThetaMatrix (2 * k + 1) θ ν 0 ⟨2 * k, by omega⟩ = 0 := by
    have h1 :=
      centeredThetaMatrix_odd_firstRow_eq hk (by omega : 2 ≤ 2 * k + 1) le_rfl hθ_pos hν_pos
    simp only [Nat.add_sub_cancel] at h1
    rw [h1, hy_eq, polyPjk_two_mul_add_one hk, polyPR_yR hk, mul_zero]
  have hnonneg : (centeredThetaMatrix (2 * k + 1) θ ν).IsEntrywiseNonneg := by
    rw [isEntrywiseNonneg_centeredThetaMatrix_odd_iff hk hθ_Ioc hν_pos]
    exact ⟨le_rfl, (nuR_eq_nuL_iff hk hθ_Ioc).mpr rfl |>.le⟩
  exact ⟨h00, hlast, hnonneg⟩

/-- Explicit shift matrix `M(3, 1 / 2, 4) = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]`. -/
theorem centeredThetaMatrix_three_half_four :
    centeredThetaMatrix 3 (1 / 2) 4 = Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]] := by
  have hm : 3 ≤ 3 := le_rfl
  rw [centeredThetaMatrix_eq_rowCirculant hm (1 / 2) 4]
  have hrow := centeredThetaMatrix_three_firstRow (1 / 2) 4
  ext i j
  rw [Matrix.rowCirculant_apply, congrFun hrow (j - i)]
  fin_cases i <;> fin_cases j <;> norm_num

/-! ### 6. Intended-domain positivity-preservation benchmarks for `m = 5` (`k = 2`) -/

/-- Concrete intended-domain witness: backward Euler (`θ = 1`) on `m = 5` (`k = 2`) at `ν = 5`
is fully discrete positivity preserving. -/
theorem isFullyDiscretePosPreserving_centeredThetaMatrix_five_one_five :
    IsFullyDiscretePosPreserving (centeredThetaMatrix 5 1 5) := by
  rw [isFullyDiscretePosPreserving_iff_isEntrywiseNonneg,
    isEntrywiseNonneg_centeredThetaMatrix_iff_firstRow (by omega)]
  have hrow := centeredThetaMatrix_five_firstRow 1 5
  intro j
  rw [congrFun hrow j]
  fin_cases j <;> norm_num

/-- Concrete intended-domain witness: `θ = 4 / 5` on `m = 5` (`k = 2`) at `ν = 6` is fully
discrete positivity preserving. -/
theorem isFullyDiscretePosPreserving_centeredThetaMatrix_five_four_fifths_six :
    IsFullyDiscretePosPreserving (centeredThetaMatrix 5 (4 / 5) 6) := by
  rw [isFullyDiscretePosPreserving_iff_isEntrywiseNonneg,
    isEntrywiseNonneg_centeredThetaMatrix_iff_firstRow (by omega)]
  have hrow := centeredThetaMatrix_five_firstRow (4 / 5) 6
  intro j
  rw [congrFun hrow j]
  fin_cases j <;> norm_num

/-- Concrete intended-domain witness: `θ = 3 / 4` on `m = 5` (`k = 2`) at `ν = 6` lies inside
`[ν_R(2, 3/4), ν_L(2, 3/4)]` and is fully discrete positivity preserving. -/
theorem isFullyDiscretePosPreserving_centeredThetaMatrix_five_three_fourths_six :
    IsFullyDiscretePosPreserving (centeredThetaMatrix 5 (3 / 4) 6) := by
  rw [isFullyDiscretePosPreserving_iff_isEntrywiseNonneg,
    isEntrywiseNonneg_centeredThetaMatrix_iff_firstRow (by omega)]
  have hrow := centeredThetaMatrix_five_firstRow (3 / 4) 6
  intro j
  rw [congrFun hrow j]
  fin_cases j <;> norm_num

end Papers.arxiv_2105_07403
