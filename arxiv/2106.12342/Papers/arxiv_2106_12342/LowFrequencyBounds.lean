/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khaldi Said, "Pitt inequality for the
   linear structurally damped $\sigma$-evolution equations", arXiv:2106.12342,
   https://arxiv.org/abs/2106.12342. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
- Title: "Pitt inequality for the linear structurally damped σ-evolution equations"
- Author: Khaldi Said (Khaldi Saïd)
- Source: arXiv:2106.12342 (v1, 2021-06-23), https://arxiv.org/abs/2106.12342
- Copyright © 2021 Khaldi Said
- License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- Disclaimer of warranties: Provided as-is without warranties under Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 formalization is an AI-generated adapted work derived from
  the source preprint above; no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2106_12342.CharacteristicRoots
public import Papers.arxiv_2106_12342.FrequencyBounds
public import Papers.arxiv_2106_12342.FrequencyEstimates
public import Papers.arxiv_2106_12342.Preliminaries

/-!
# Low-Frequency $L^2$ Decay Estimates via Hausdorff–Young and Pitt's Inequality

This module establishes the low-frequency (`‖ξ‖ ≤ lowFreqCutoff σ δ`) $L^2$ decay bounds for the
`u₀` and `u₁` components of the Fourier solution formula (Equation (3.1)) in Section 3 of
Khaldi Saïd, *Pitt inequality for the linear structurally damped $\sigma$-evolution equations*
(`arXiv:2106.12342v1`).

## Main declarations

* `Papers.arxiv_2106_12342.exists_lowFreq_u0_hy_L2_bound` and
  `Papers.arxiv_2106_12342.exists_lowFreq_u0_hy_L2_bound_one`: low-frequency $L^2$ decay for `u₀`
  data in `L^m(ℝⁿ) ∩ L²(ℝⁿ)` via Hausdorff–Young (`m ∈ (1, 2]` and `m = 1`, Section 3,
  lines 277–296).
* `Papers.arxiv_2106_12342.exists_lowFreq_u0_pitt_L2_bound`: low-frequency $L^2$ decay for `u₀`
  data in `L^{2δ, m}(ℝⁿ) ∩ L²(ℝⁿ)` via Pitt's inequality (`m ∈ (1, 2]`, Corollary, Section 1).
* `Papers.arxiv_2106_12342.exists_lowFreq_u1_pitt_L2_bound`: low-frequency $L^2$ decay for `u₁`
  data in `L^{2δ, m}(ℝⁿ) ∩ L²(ℝⁿ)` via Pitt's inequality (`m ∈ (1, 2]`, Section 3, lines 298–308).
* `Papers.arxiv_2106_12342.exists_lowFreq_u1_hy_L2_bound`: low-frequency $L^2$ decay for `u₁`
  data in `L^m(ℝⁿ) ∩ L²(ℝⁿ)` via Hausdorff–Young (`m ∈ [1, 2)`, Proposition, Equation (1.3)).

## Source correspondence

* Section 3, low-frequency Hausdorff–Young estimates for `u₀` (lines 277–296):
  `exists_lowFreq_u0_hy_L2_bound`, `exists_lowFreq_u0_hy_L2_bound_one`.
* Section 3, low-frequency Pitt estimates for `u₁` (lines 298–308):
  `exists_lowFreq_u1_pitt_L2_bound`.
* Section 1, Corollary & Proposition (Equations (1.3), (1.12)–(1.17)):
  `exists_lowFreq_u0_pitt_L2_bound`, `exists_lowFreq_u1_hy_L2_bound`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform

namespace Papers.arxiv_2106_12342

section LowFrequencyEstimates

/-- Almost-everywhere non-vanishing of `ξ : Space n` with respect to Lebesgue measure when `1 ≤ n`.
-/
private lemma ae_ne_zero_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ξ : Space n ∂volume, ξ ≠ 0 := by
  have hnt : Nontrivial (Space n) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  rw [ae_iff]
  simp

/-- Exponent comparison `-(n/(2δ))(1/m - 1/2) - (a + 2(σ - 2δ))/(2δ) ≤
-(n/(2(σ - δ)))(1/m - 1/2) - a/(2(σ - δ))` for `0 < 2δ < σ`, `1 ≤ m ≤ 2`, `0 ≤ a`. -/
private lemma u0_lowFreq_exp_le {n : ℕ} {σ δ m a : ℝ}
    (hδ : 0 < δ) (h2δ : 2 * δ < σ) (hm_ge : 1 ≤ m) (hm_le : m ≤ 2) (ha : 0 ≤ a) :
    -(n : ℝ) / (2 * δ) * (1 / m - 1 / 2) - (a + 2 * (σ - 2 * δ)) / (2 * δ) ≤
      -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - a / (2 * (σ - δ)) := by
  have hm_pos : 0 < m := zero_lt_one.trans_le hm_ge
  have hσδ : 0 < σ - δ := by linarith
  have hσ2δ : 0 < σ - 2 * δ := by linarith
  have hdiff_m : 0 ≤ 1 / m - 1 / 2 := by
    have : 1 / 2 ≤ 1 / m := one_div_le_one_div_of_le hm_pos hm_le
    linarith
  have h1 : (n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) ≤
      (n : ℝ) / (2 * δ) * (1 / m - 1 / 2) := by
    refine mul_le_mul_of_nonneg_right ?_ hdiff_m
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by linarith)
  have h2 : a / (2 * (σ - δ)) ≤ (a + 2 * (σ - 2 * δ)) / (2 * δ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hn1 : -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) =
      -((n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2)) := by ring
  have hn2 : -(n : ℝ) / (2 * δ) * (1 / m - 1 / 2) =
      -((n : ℝ) / (2 * δ) * (1 / m - 1 / 2)) := by ring
  linarith

/-- Exponent comparison `-(n/(2δ))(1/m - 1/2) - (a + 2(σ - δ))/(2δ) ≤
-(n/(2(σ - δ)))(1/m - 1/2) - (a + 2(σ - δ))/(2(σ - δ))` for `0 < 2δ < σ`, `1 ≤ m ≤ 2`, `0 ≤ a`.
-/
private lemma u0Deriv_lowFreq_exp_le {n : ℕ} {σ δ m a : ℝ}
    (hδ : 0 < δ) (h2δ : 2 * δ < σ) (hm_ge : 1 ≤ m) (hm_le : m ≤ 2) (ha : 0 ≤ a) :
    -(n : ℝ) / (2 * δ) * (1 / m - 1 / 2) - (a + 2 * (σ - δ)) / (2 * δ) ≤
      -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - (a + 2 * (σ - δ)) / (2 * (σ - δ)) := by
  have hm_pos : 0 < m := zero_lt_one.trans_le hm_ge
  have hσδ : 0 < σ - δ := by linarith
  have hdiff_m : 0 ≤ 1 / m - 1 / 2 := by
    have : 1 / 2 ≤ 1 / m := one_div_le_one_div_of_le hm_pos hm_le
    linarith
  have h1 : (n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) ≤
      (n : ℝ) / (2 * δ) * (1 / m - 1 / 2) := by
    refine mul_le_mul_of_nonneg_right ?_ hdiff_m
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by linarith)
  have h2 : (a + 2 * (σ - δ)) / (2 * (σ - δ)) ≤ (a + 2 * (σ - δ)) / (2 * δ) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hn1 : -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) =
      -((n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2)) := by ring
  have hn2 : -(n : ℝ) / (2 * δ) * (1 / m - 1 / 2) =
      -((n : ℝ) / (2 * δ) * (1 / m - 1 / 2)) := by ring
  linarith

/-- Exponent comparison under the Proposition dimension condition `2m(2δ - a)/(2 - m) < n`. -/
private lemma prop_dim_exp_le {n : ℕ} {σ δ m a : ℝ}
    (hδ : 0 < δ) (h2δ : 2 * δ < σ) (hm_ge : 1 ≤ m) (hm_lt : m < 2)
    (hdim : 2 * m * (2 * δ - a) / (2 - m) < (n : ℝ)) :
    -(n : ℝ) / (2 * δ) * (1 / m - 1 / 2) - (a - 2 * δ) / (2 * δ) ≤
      -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - (a - 2 * δ) / (2 * (σ - δ)) := by
  have hm_pos : 0 < m := zero_lt_one.trans_le hm_ge
  have h2m_pos : 0 < 2 - m := sub_pos.mpr hm_lt
  have hσδ : 0 < σ - δ := by linarith
  have hpos_num : 0 < (n : ℝ) * (1 / m - 1 / 2) + (a - 2 * δ) := by
    have hmul : 2 * m * (2 * δ - a) < (n : ℝ) * (2 - m) := (div_lt_iff₀ h2m_pos).mp hdim
    have hrewrite : ((n : ℝ) * (1 / m - 1 / 2) + (a - 2 * δ)) * (2 * m) =
        (n : ℝ) * (2 - m) - 2 * m * (2 * δ - a) := by
      field_simp [hm_pos.ne']; ring
    have hprod_pos : 0 < ((n : ℝ) * (1 / m - 1 / 2) + (a - 2 * δ)) * (2 * m) := by linarith
    exact pos_of_mul_pos_left hprod_pos (by positivity)
  have hle : ((n : ℝ) * (1 / m - 1 / 2) + (a - 2 * δ)) / (2 * (σ - δ)) ≤
      ((n : ℝ) * (1 / m - 1 / 2) + (a - 2 * δ)) / (2 * δ) :=
    div_le_div_of_nonneg_left hpos_num.le (by positivity) (by linarith)
  have hn1 : -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - (a - 2 * δ) / (2 * (σ - δ)) =
      -((n : ℝ) * (1 / m - 1 / 2) + (a - 2 * δ)) / (2 * (σ - δ)) := by ring
  have hn2 : -(n : ℝ) / (2 * δ) * (1 / m - 1 / 2) - (a - 2 * δ) / (2 * δ) =
      -((n : ℝ) * (1 / m - 1 / 2) + (a - 2 * δ)) / (2 * δ) := by ring
  rw [hn1, hn2, neg_div, neg_div]
  linarith

private lemma pt_lowFreq_u0_sol_le {n : ℕ} {σ δ a t : ℝ}
    (hn : 1 ≤ n) (h2δ : 2 * δ < σ) (ht : 0 ≤ t) (u₀ : Space n → ℂ) :
    ∀ᵐ ξ : Space n ∂volume, ‖ξ‖ ≤ lowFreqCutoff σ δ →
      ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZero σ δ t ξ * fourierL2 u₀ ξ‖ ≤
        (2 * Real.sqrt 2 * (‖ξ‖ ^ (a + 2 * (σ - 2 * δ)) *
            Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t)) +
          Real.sqrt 2 * (‖ξ‖ ^ a *
            Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t))) *
          ‖fourierL2 u₀ ξ‖ := by
  filter_upwards [ae_ne_zero_of_one_le (n := n) hn] with ξ hξ0 hξ
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_solKernelZero_lowFreq h2δ ht hξ0 hξ).trans ?_
  have hexp_half : Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) ≤
      Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg (norm_nonneg ξ) (2 * (σ - δ))])
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hexp_half (Real.rpow_nonneg (norm_nonneg ξ) a))
      (Real.sqrt_nonneg 2)) _

private lemma pt_lowFreq_u0_deriv_le {n : ℕ} {σ δ a t : ℝ}
    (hn : 1 ≤ n) (h2δ : 2 * δ < σ) (ht : 0 ≤ t) (u₀ : Space n → ℂ) :
    ∀ᵐ ξ : Space n ∂volume, ‖ξ‖ ≤ lowFreqCutoff σ δ →
      ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZeroDeriv σ δ t ξ * fourierL2 u₀ ξ‖ ≤
        (Real.sqrt 2 * (‖ξ‖ ^ (a + 2 * (σ - δ)) *
            Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t)) +
          Real.sqrt 2 * (‖ξ‖ ^ (a + 2 * (σ - δ)) *
            Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t))) *
          ‖fourierL2 u₀ ξ‖ := by
  filter_upwards [ae_ne_zero_of_one_le (n := n) hn] with ξ hξ0 hξ
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_solKernelZeroDeriv_lowFreq h2δ ht hξ0 hξ).trans ?_
  have hexp_half : Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) ≤
      Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg (norm_nonneg ξ) (2 * (σ - δ))])
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hexp_half (Real.rpow_nonneg (norm_nonneg ξ) (a + 2 * (σ - δ))))
      (Real.sqrt_nonneg 2)) _

/-- **Low-frequency `L²` decay for `u₀` via Hausdorff–Young (`m ∈ (1, 2]`)** (Section 3,
lines 277–296): for `1 ≤ n`, `0 < 2δ < σ`, `m ∈ (1, 2]`, and `a ≥ 0`, on `{ξ | ‖ξ‖ ≤ r₀}` both
`|ξ|^a K₀(t, ξ) û₀(ξ)` (`i = 0`) and `|ξ|^a ∂_t K₀(t, ξ) û₀(ξ)` (`i = 1`) are bounded by
`C (1 + t)^{-(n/(2(σ - δ)))(1/m - 1/2) - (a + 2i(σ - δ))/(2(σ - δ))} ‖u₀‖_{L^m}`. -/
theorem exists_lowFreq_u0_hy_L2_bound {n : ℕ} {σ δ m a : ℝ}
    (hn : 1 ≤ n) (hδ : 0 < δ) (h2δ : 2 * δ < σ) (hm_gt : 1 < m) (hm_le : m ≤ 2) (ha : 0 ≤ a) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ : Space n → ℂ, MemLp u₀ 2 volume →
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZero σ δ t ξ * fourierL2 u₀ ξ)) 2 volume ≤
        ENNReal.ofReal
          (C * (1 + t) ^ (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - a / (2 * (σ - δ)))) *
          eLpNorm u₀ (ENNReal.ofReal m) volume ∧
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZeroDeriv σ δ t ξ * fourierL2 u₀ ξ)) 2 volume ≤
        ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) -
              (a + 2 * (σ - δ)) / (2 * (σ - δ)))) *
          eLpNorm u₀ (ENNReal.ofReal m) volume := by
  have hm_pos : 0 < m := zero_lt_one.trans hm_gt
  have hm1 : 0 < m - 1 := sub_pos.mpr hm_gt
  have hσδ : 0 < σ - δ := by linarith
  have hσ2δ : 0 < σ - 2 * δ := by linarith
  have ha_pos_cond : ∀ (α : ℝ), 0 ≤ α →
      (∀ (_ : m < 2), -(n : ℝ) < α * (2 * m / (2 - m))) ∧ (m = 2 → 0 ≤ α) := by
    intro α hα
    refine ⟨fun hm_lt ↦ ?_, fun _ ↦ hα⟩
    have h2m : 0 < 2 - m := sub_pos.mpr hm_lt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hrhs : 0 ≤ α * (2 * m / (2 - m)) := by positivity
    linarith
  obtain ⟨C₁, hC₁_pos, hB₁⟩ := exists_lowFreq_radial_mult_L2_le_two (n := n) (σ := σ) (δ := δ)
    (m := m) (β := 2 * δ) (α := a + 2 * (σ - 2 * δ)) (C_H := 1) h2δ hm_gt hm_le (by positivity)
    (ha_pos_cond _ (by positivity)).1 (ha_pos_cond _ (by positivity)).2 zero_lt_one
  obtain ⟨C₂, hC₂_pos, hB₂⟩ := exists_lowFreq_radial_mult_L2_le_two (n := n) (σ := σ) (δ := δ)
    (m := m) (β := 2 * (σ - δ)) (α := a) (C_H := 1) h2δ hm_gt hm_le (by positivity)
    (ha_pos_cond _ ha).1 (ha_pos_cond _ ha).2 zero_lt_one
  obtain ⟨C₃, hC₃_pos, hB₃⟩ := exists_lowFreq_radial_mult_L2_le_two (n := n) (σ := σ) (δ := δ)
    (m := m) (β := 2 * δ) (α := a + 2 * (σ - δ)) (C_H := 1) h2δ hm_gt hm_le (by positivity)
    (ha_pos_cond _ (by positivity)).1 (ha_pos_cond _ (by positivity)).2 zero_lt_one
  obtain ⟨C₄, hC₄_pos, hB₄⟩ := exists_lowFreq_radial_mult_L2_le_two (n := n) (σ := σ) (δ := δ)
    (m := m) (β := 2 * (σ - δ)) (α := a + 2 * (σ - δ)) (C_H := 1) h2δ hm_gt hm_le
    (by positivity) (ha_pos_cond _ (by positivity)).1 (ha_pos_cond _ (by positivity)).2
    zero_lt_one
  let C_tot : ℝ := max (2 * Real.sqrt 2 * C₁ + Real.sqrt 2 * C₂)
    (Real.sqrt 2 * C₃ + Real.sqrt 2 * C₄)
  refine ⟨C_tot, by positivity, fun t ht u₀ hu₀ ↦ ?_⟩
  have hHY : eLpNorm (fourierL2 u₀) (ENNReal.ofReal (m / (m - 1))) volume ≤
      ENNReal.ofReal 1 * eLpNorm u₀ (ENNReal.ofReal m) volume := by
    rw [ENNReal.ofReal_one, one_mul]
    rcases eq_or_lt_of_le hm_le with rfl | hm_lt
    · have h2_eq : (2 : ℝ) / (2 - 1) = 2 := by norm_num
      rw [h2_eq, ENNReal.ofReal_ofNat]
      exact (eLpNorm_fourierL2_eq hu₀).le
    · have hconj : 1 / (m / (m - 1)) + 1 / m = 1 := by
        field_simp [hm_pos.ne', hm1.ne']; ring
      exact hausdorff_young_L2 hm_gt hm_lt hconj hu₀
  obtain ⟨hK0_m, hK0d_m, _, _⟩ := measurable_solKernels (n := n) σ δ t
  have ha_m : Measurable (fun ξ : Space n ↦ ((‖ξ‖ ^ a : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_norm.pow_const a)
  refine ⟨?_, ?_⟩
  · have hcomb := eLpNorm_lowFreq_twoTerm_le ht (by positivity) (by positivity) hC₁_pos hC₂_pos
      (u0_lowFreq_exp_le hδ h2δ hm_gt.le hm_le ha) le_rfl
      ((ha_m.mul hK0_m).aestronglyMeasurable.mul (aestronglyMeasurable_fourierL2 u₀))
      (aestronglyMeasurable_fourierL2 u₀) (eLpNorm u₀ (ENNReal.ofReal m) volume)
      (pt_lowFreq_u0_sol_le hn h2δ ht u₀)
      (hB₁ t ht (fourierL2 u₀) _ (aestronglyMeasurable_fourierL2 u₀) hHY)
      (hB₂ t ht (fourierL2 u₀) _ (aestronglyMeasurable_fourierL2 u₀) hHY)
    refine hcomb.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hcomb := eLpNorm_lowFreq_twoTerm_le ht (by positivity) (by positivity) hC₃_pos hC₄_pos
      (u0Deriv_lowFreq_exp_le hδ h2δ hm_gt.le hm_le ha) le_rfl
      ((ha_m.mul hK0d_m).aestronglyMeasurable.mul (aestronglyMeasurable_fourierL2 u₀))
      (aestronglyMeasurable_fourierL2 u₀) (eLpNorm u₀ (ENNReal.ofReal m) volume)
      (pt_lowFreq_u0_deriv_le hn h2δ ht u₀)
      (hB₃ t ht (fourierL2 u₀) _ (aestronglyMeasurable_fourierL2 u₀) hHY)
      (hB₄ t ht (fourierL2 u₀) _ (aestronglyMeasurable_fourierL2 u₀) hHY)
    refine hcomb.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma eLpNorm_fourierL2_top_le_one {n : ℕ} {u : Space n → ℂ} (hu : MemLp u 2 volume) :
    eLpNorm (fourierL2 u) ⊤ volume ≤ eLpNorm u 1 volume := by
  by_cases hu₁ : Integrable u volume
  · exact hausdorff_young_L2_one hu₁ hu
  · have htop : eLpNorm u 1 volume = ⊤ := by
      by_contra hne
      exact hu₁ (memLp_one_iff_integrable.mp (lt_top_iff_ne_top.mpr hne))
    rw [htop]; exact le_top

private lemma exists_lowFreq_u0_hy_L2_bound_one_sol {n : ℕ} {σ δ a : ℝ}
    (hn : 1 ≤ n) (hδ : 0 < δ) (h2δ : 2 * δ < σ) (ha : 0 ≤ a) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ : Space n → ℂ, MemLp u₀ 2 volume →
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZero σ δ t ξ * fourierL2 u₀ ξ)) 2 volume ≤
        ENNReal.ofReal
          (C * (1 + t) ^ (-(n : ℝ) / (2 * (σ - δ)) * (1 - 1 / 2) - a / (2 * (σ - δ)))) *
          eLpNorm u₀ 1 volume := by
  have hσδ : 0 < σ - δ := by linarith
  have hσ2δ : 0 < σ - 2 * δ := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1_div : (1 : ℝ) / (1 : ℝ) - 1 / 2 = 1 - 1 / 2 := by norm_num
  obtain ⟨C₁, hC₁_pos, hB₁⟩ := exists_lowFreq_radial_mult_L2_one (n := n) (σ := σ) (δ := δ)
    (β := 2 * δ) (α := a + 2 * (σ - 2 * δ)) h2δ (by positivity) (by nlinarith)
  obtain ⟨C₂, hC₂_pos, hB₂⟩ := exists_lowFreq_radial_mult_L2_one (n := n) (σ := σ) (δ := δ)
    (β := 2 * (σ - δ)) (α := a) h2δ (by positivity) (by nlinarith)
  refine ⟨2 * Real.sqrt 2 * C₁ + Real.sqrt 2 * C₂, by positivity, fun t ht u₀ hu₀ ↦ ?_⟩
  have hHY1 := eLpNorm_fourierL2_top_le_one hu₀
  obtain ⟨hK0_m, _, _, _⟩ := measurable_solKernels (n := n) σ δ t
  have ha_m : Measurable (fun ξ : Space n ↦ ((‖ξ‖ ^ a : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_norm.pow_const a)
  have hB₁' : eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
      (fun ξ ↦ ((‖ξ‖ ^ (a + 2 * (σ - 2 * δ)) *
        Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) : ℝ) : ℂ) * fourierL2 u₀ ξ)) 2 volume ≤
      ENNReal.ofReal (C₁ * (1 + t) ^
        (-(n : ℝ) / (2 * δ) * (1 - 1 / 2) - (a + 2 * (σ - 2 * δ)) / (2 * δ))) *
        eLpNorm u₀ 1 volume :=
    (hB₁ t ht (fourierL2 u₀) (aestronglyMeasurable_fourierL2 u₀)).trans
      (mul_le_mul_right hHY1 _)
  have hB₂' : eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
      (fun ξ ↦ ((‖ξ‖ ^ a *
        Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t) : ℝ) : ℂ) * fourierL2 u₀ ξ)) 2 volume ≤
      ENNReal.ofReal (C₂ * (1 + t) ^
        (-(n : ℝ) / (2 * (σ - δ)) * (1 - 1 / 2) - a / (2 * (σ - δ)))) *
        eLpNorm u₀ 1 volume :=
    (hB₂ t ht (fourierL2 u₀) (aestronglyMeasurable_fourierL2 u₀)).trans
      (mul_le_mul_right hHY1 _)
  exact eLpNorm_lowFreq_twoTerm_le ht (by positivity) (by positivity) hC₁_pos hC₂_pos
    (by rw [← h1_div]; exact u0_lowFreq_exp_le hδ h2δ le_rfl one_le_two ha) le_rfl
    ((ha_m.mul hK0_m).aestronglyMeasurable.mul (aestronglyMeasurable_fourierL2 u₀))
    (aestronglyMeasurable_fourierL2 u₀) (eLpNorm u₀ 1 volume)
    (pt_lowFreq_u0_sol_le hn h2δ ht u₀) hB₁' hB₂'

private lemma exists_lowFreq_u0_hy_L2_bound_one_deriv {n : ℕ} {σ δ a : ℝ}
    (hn : 1 ≤ n) (hδ : 0 < δ) (h2δ : 2 * δ < σ) (ha : 0 ≤ a) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ : Space n → ℂ, MemLp u₀ 2 volume →
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZeroDeriv σ δ t ξ * fourierL2 u₀ ξ)) 2 volume ≤
        ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 - 1 / 2) -
              (a + 2 * (σ - δ)) / (2 * (σ - δ)))) *
          eLpNorm u₀ 1 volume := by
  have hσδ : 0 < σ - δ := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1_div : (1 : ℝ) / (1 : ℝ) - 1 / 2 = 1 - 1 / 2 := by norm_num
  obtain ⟨C₃, hC₃_pos, hB₃⟩ := exists_lowFreq_radial_mult_L2_one (n := n) (σ := σ) (δ := δ)
    (β := 2 * δ) (α := a + 2 * (σ - δ)) h2δ (by positivity) (by nlinarith)
  obtain ⟨C₄, hC₄_pos, hB₄⟩ := exists_lowFreq_radial_mult_L2_one (n := n) (σ := σ) (δ := δ)
    (β := 2 * (σ - δ)) (α := a + 2 * (σ - δ)) h2δ (by positivity) (by nlinarith)
  refine ⟨Real.sqrt 2 * C₃ + Real.sqrt 2 * C₄, by positivity, fun t ht u₀ hu₀ ↦ ?_⟩
  have hHY1 := eLpNorm_fourierL2_top_le_one hu₀
  obtain ⟨_, hK0d_m, _, _⟩ := measurable_solKernels (n := n) σ δ t
  have ha_m : Measurable (fun ξ : Space n ↦ ((‖ξ‖ ^ a : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_norm.pow_const a)
  have hB₃' : eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
      (fun ξ ↦ ((‖ξ‖ ^ (a + 2 * (σ - δ)) *
        Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) : ℝ) : ℂ) * fourierL2 u₀ ξ)) 2 volume ≤
      ENNReal.ofReal (C₃ * (1 + t) ^
        (-(n : ℝ) / (2 * δ) * (1 - 1 / 2) - (a + 2 * (σ - δ)) / (2 * δ))) *
        eLpNorm u₀ 1 volume :=
    (hB₃ t ht (fourierL2 u₀) (aestronglyMeasurable_fourierL2 u₀)).trans
      (mul_le_mul_right hHY1 _)
  have hB₄' : eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
      (fun ξ ↦ ((‖ξ‖ ^ (a + 2 * (σ - δ)) *
        Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t) : ℝ) : ℂ) * fourierL2 u₀ ξ)) 2 volume ≤
      ENNReal.ofReal (C₄ * (1 + t) ^
        (-(n : ℝ) / (2 * (σ - δ)) * (1 - 1 / 2) - (a + 2 * (σ - δ)) / (2 * (σ - δ)))) *
        eLpNorm u₀ 1 volume :=
    (hB₄ t ht (fourierL2 u₀) (aestronglyMeasurable_fourierL2 u₀)).trans
      (mul_le_mul_right hHY1 _)
  exact eLpNorm_lowFreq_twoTerm_le ht (by positivity) (by positivity) hC₃_pos hC₄_pos
    (by rw [← h1_div]; exact u0Deriv_lowFreq_exp_le hδ h2δ le_rfl one_le_two ha) le_rfl
    ((ha_m.mul hK0d_m).aestronglyMeasurable.mul (aestronglyMeasurable_fourierL2 u₀))
    (aestronglyMeasurable_fourierL2 u₀) (eLpNorm u₀ 1 volume)
    (pt_lowFreq_u0_deriv_le hn h2δ ht u₀) hB₃' hB₄'

/-- **Low-frequency `L²` decay for `u₀` at the `m = 1` endpoint** (Proposition, Equation (1.3)
at `m = 1`): for `1 ≤ n`, `0 < 2δ < σ`, and `a ≥ 0`, on `{ξ | ‖ξ‖ ≤ r₀}` both
`|ξ|^a K₀(t, ξ) û₀(ξ)` (`i = 0`) and `|ξ|^a ∂_t K₀(t, ξ) û₀(ξ)` (`i = 1`) are bounded by
`C (1 + t)^{-(n/(2(σ - δ)))(1 - 1/2) - (a + 2i(σ - δ))/(2(σ - δ))} ‖u₀‖_{L¹}`. -/
theorem exists_lowFreq_u0_hy_L2_bound_one {n : ℕ} {σ δ a : ℝ}
    (hn : 1 ≤ n) (hδ : 0 < δ) (h2δ : 2 * δ < σ) (ha : 0 ≤ a) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ : Space n → ℂ, MemLp u₀ 2 volume →
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZero σ δ t ξ * fourierL2 u₀ ξ)) 2 volume ≤
        ENNReal.ofReal
          (C * (1 + t) ^ (-(n : ℝ) / (2 * (σ - δ)) * (1 - 1 / 2) - a / (2 * (σ - δ)))) *
          eLpNorm u₀ 1 volume ∧
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZeroDeriv σ δ t ξ * fourierL2 u₀ ξ)) 2 volume ≤
        ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 - 1 / 2) -
              (a + 2 * (σ - δ)) / (2 * (σ - δ)))) *
          eLpNorm u₀ 1 volume := by
  obtain ⟨C₁, hC₁, hB₁⟩ := exists_lowFreq_u0_hy_L2_bound_one_sol (n := n) hn hδ h2δ ha
  obtain ⟨C₂, hC₂, hB₂⟩ := exists_lowFreq_u0_hy_L2_bound_one_deriv (n := n) hn hδ h2δ ha
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun t ht u₀ hu₀ ↦ ⟨?_, ?_⟩⟩
  · refine (hB₁ t ht u₀ hu₀).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · refine (hB₂ t ht u₀ hu₀).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Low-frequency `L²` decay for `u₀` via Pitt's inequality (`m ∈ (1, 2]`)** (Corollary,
Equations (1.12)–(1.17)): when `u₀ ∈ L^{2δ, m}(ℝⁿ) ∩ L²(ℝⁿ)` and `n > 2mδ/(m - 1)`, writing
`|ξ|^α = |ξ|^{α + 2δ} |ξ|^{-2δ}` and applying Pitt's inequality yields the improved decay rate
`-(n/(2(σ - δ)))(1/m - 1/2) - (a + 2i(σ - δ))/(2(σ - δ)) - δ/(σ - δ)`. -/
theorem exists_lowFreq_u0_pitt_L2_bound {n : ℕ} {σ δ m a : ℝ}
    (hδ : 0 < δ) (h2δ : 2 * δ < σ) (hm_gt : 1 < m) (hm_le : m ≤ 2) (ha : 0 ≤ a)
    (hdim : 2 * m * δ / (m - 1) < (n : ℝ)) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₀ : Space n → ℂ, MemLp u₀ 2 volume →
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZero σ δ t ξ * fourierL2 u₀ ξ)) 2 volume ≤
        ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) -
              a / (2 * (σ - δ)) - δ / (σ - δ))) *
          weightedLpNorm (2 * δ) m u₀ ∧
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZeroDeriv σ δ t ξ * fourierL2 u₀ ξ)) 2 volume ≤
        ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) -
              (a + 2 * (σ - δ)) / (2 * (σ - δ)) - δ / (σ - δ))) *
          weightedLpNorm (2 * δ) m u₀ := by
  have hm_pos : 0 < m := zero_lt_one.trans hm_gt
  have hm1 : 0 < m - 1 := sub_pos.mpr hm_gt
  have hσδ : 0 < σ - δ := by linarith
  have hσ2δ : 0 < σ - 2 * δ := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hdim
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos)
  have hs_dual : (m / (m - 1)) * (2 * δ) < (n : ℝ) := by
    have h1 : (m / (m - 1)) * (2 * δ) = 2 * m * δ / (m - 1) := by field_simp [hm1.ne']
    rw [h1]; exact hdim
  obtain ⟨c_pitt, hc_pitt_pos, hPitt⟩ := exists_pitt_inequality_L2 (n := n) (m := m)
    (s := 2 * δ) hn hm_gt hm_le (by positivity) hs_dual
  have ha_pos_cond : ∀ (α : ℝ), 0 ≤ α →
      (∀ (_ : m < 2), -(n : ℝ) < α * (2 * m / (2 - m))) ∧ (m = 2 → 0 ≤ α) := by
    intro α hα
    refine ⟨fun hm_lt ↦ ?_, fun _ ↦ hα⟩
    have h2m : 0 < 2 - m := sub_pos.mpr hm_lt
    have hrhs : 0 ≤ α * (2 * m / (2 - m)) := by positivity
    linarith
  obtain ⟨C₁, hC₁_pos, hB₁⟩ := exists_lowFreq_radial_mult_L2_le_two (n := n) (σ := σ) (δ := δ)
    (m := m) (β := 2 * δ) (α := (a + 2 * δ) + 2 * (σ - 2 * δ)) (C_H := c_pitt)
    h2δ hm_gt hm_le (by positivity)
    (ha_pos_cond _ (by positivity)).1 (ha_pos_cond _ (by positivity)).2 hc_pitt_pos
  obtain ⟨C₂, hC₂_pos, hB₂⟩ := exists_lowFreq_radial_mult_L2_le_two (n := n) (σ := σ) (δ := δ)
    (m := m) (β := 2 * (σ - δ)) (α := a + 2 * δ) (C_H := c_pitt)
    h2δ hm_gt hm_le (by positivity)
    (ha_pos_cond _ (by positivity)).1 (ha_pos_cond _ (by positivity)).2 hc_pitt_pos
  obtain ⟨C₃, hC₃_pos, hB₃⟩ := exists_lowFreq_radial_mult_L2_le_two (n := n) (σ := σ) (δ := δ)
    (m := m) (β := 2 * δ) (α := (a + 2 * δ) + 2 * (σ - δ)) (C_H := c_pitt)
    h2δ hm_gt hm_le (by positivity)
    (ha_pos_cond _ (by positivity)).1 (ha_pos_cond _ (by positivity)).2 hc_pitt_pos
  obtain ⟨C₄, hC₄_pos, hB₄⟩ := exists_lowFreq_radial_mult_L2_le_two (n := n) (σ := σ) (δ := δ)
    (m := m) (β := 2 * (σ - δ)) (α := (a + 2 * δ) + 2 * (σ - δ)) (C_H := c_pitt)
    h2δ hm_gt hm_le (by positivity)
    (ha_pos_cond _ (by positivity)).1 (ha_pos_cond _ (by positivity)).2 hc_pitt_pos
  let C_tot : ℝ := max (2 * Real.sqrt 2 * C₁ + Real.sqrt 2 * C₂)
    (Real.sqrt 2 * C₃ + Real.sqrt 2 * C₄)
  refine ⟨C_tot, by positivity, fun t ht u₀ hu₀ ↦ ?_⟩
  let H : Space n → ℂ := fun ξ ↦ ‖ξ‖ ^ (-2 * δ) • fourierL2 u₀ ξ
  have hH_meas : AEStronglyMeasurable H volume :=
    ((measurable_norm.pow_const (-2 * δ)).aestronglyMeasurable).smul
      (aestronglyMeasurable_fourierL2 u₀)
  have hH_bound : eLpNorm H (ENNReal.ofReal (m / (m - 1))) volume ≤
      ENNReal.ofReal c_pitt * weightedLpNorm (2 * δ) m u₀ := by
    simpa only [H, neg_mul] using hPitt u₀ hu₀
  obtain ⟨hK0_m, hK0d_m, _, _⟩ := measurable_solKernels (n := n) σ δ t
  have ha_m : Measurable (fun ξ : Space n ↦ ((‖ξ‖ ^ a : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_norm.pow_const a)
  have hae0 := ae_ne_zero_of_one_le (n := n) hn
  have hshift_norm : ∀ (α : ℝ) (ξ : Space n), ξ ≠ 0 →
      ‖ξ‖ ^ α * ‖fourierL2 u₀ ξ‖ = ‖ξ‖ ^ (α + 2 * δ) * ‖H ξ‖ := by
    intro α ξ hξ0
    have hr_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    dsimp only [H]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr_pos _),
      ← mul_assoc, ← Real.rpow_add hr_pos]
    congr 2; ring
  have hexp1 : -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - (a + 2 * δ) / (2 * (σ - δ)) =
      -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - a / (2 * (σ - δ)) - δ / (σ - δ) := by
    field_simp [hσδ.ne']; ring
  have hexp2 : -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) -
      ((a + 2 * δ) + 2 * (σ - δ)) / (2 * (σ - δ)) =
      -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) -
        (a + 2 * (σ - δ)) / (2 * (σ - δ)) - δ / (σ - δ) := by
    field_simp [hσδ.ne']; ring
  refine ⟨?_, ?_⟩
  · have hpt : ∀ᵐ ξ : Space n ∂volume, ‖ξ‖ ≤ lowFreqCutoff σ δ →
        ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZero σ δ t ξ * fourierL2 u₀ ξ‖ ≤
          (2 * Real.sqrt 2 * (‖ξ‖ ^ ((a + 2 * δ) + 2 * (σ - 2 * δ)) *
              Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t)) +
            Real.sqrt 2 * (‖ξ‖ ^ (a + 2 * δ) *
              Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t))) *
            ‖H ξ‖ := by
      filter_upwards [hae0] with ξ hξ0 hξ
      rw [norm_mul]
      calc ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZero σ δ t ξ‖ * ‖fourierL2 u₀ ξ‖
          ≤ (2 * Real.sqrt 2 * (‖ξ‖ ^ (a + 2 * (σ - 2 * δ)) *
              Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t)) +
            Real.sqrt 2 * (‖ξ‖ ^ a *
              Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t))) *
              ‖fourierL2 u₀ ξ‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            refine (norm_solKernelZero_lowFreq h2δ ht hξ0 hξ).trans ?_
            have hexp_half : Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) ≤
                Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t) :=
              Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg (norm_nonneg ξ) (2 * (σ - δ))])
            gcongr
        _ = 2 * Real.sqrt 2 * (‖ξ‖ ^ (a + 2 * (σ - 2 * δ)) * ‖fourierL2 u₀ ξ‖) *
              Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) +
            Real.sqrt 2 * (‖ξ‖ ^ a * ‖fourierL2 u₀ ξ‖) *
              Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t) := by ring
        _ = _ := by
            rw [hshift_norm _ ξ hξ0, hshift_norm _ ξ hξ0]
            have hexp_comm : a + 2 * (σ - 2 * δ) + 2 * δ = (a + 2 * δ) + 2 * (σ - 2 * δ) := by
              ring
            rw [hexp_comm]; ring
    rw [← hexp1]
    have hcomb := eLpNorm_lowFreq_twoTerm_le ht (by positivity) (by positivity) hC₁_pos hC₂_pos
      (u0_lowFreq_exp_le hδ h2δ hm_gt.le hm_le (by positivity)) le_rfl
      ((ha_m.mul hK0_m).aestronglyMeasurable.mul (aestronglyMeasurable_fourierL2 u₀))
      hH_meas (weightedLpNorm (2 * δ) m u₀) hpt
      (hB₁ t ht H _ hH_meas hH_bound)
      (hB₂ t ht H _ hH_meas hH_bound)
    refine hcomb.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hpt : ∀ᵐ ξ : Space n ∂volume, ‖ξ‖ ≤ lowFreqCutoff σ δ →
        ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZeroDeriv σ δ t ξ * fourierL2 u₀ ξ‖ ≤
          (Real.sqrt 2 * (‖ξ‖ ^ ((a + 2 * δ) + 2 * (σ - δ)) *
              Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t)) +
            Real.sqrt 2 * (‖ξ‖ ^ ((a + 2 * δ) + 2 * (σ - δ)) *
              Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t))) *
            ‖H ξ‖ := by
      filter_upwards [hae0] with ξ hξ0 hξ
      rw [norm_mul]
      calc ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelZeroDeriv σ δ t ξ‖ * ‖fourierL2 u₀ ξ‖
          ≤ (Real.sqrt 2 * (‖ξ‖ ^ (a + 2 * (σ - δ)) *
              Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t)) +
            Real.sqrt 2 * (‖ξ‖ ^ (a + 2 * (σ - δ)) *
              Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t))) *
              ‖fourierL2 u₀ ξ‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            refine (norm_solKernelZeroDeriv_lowFreq h2δ ht hξ0 hξ).trans ?_
            have hexp_half : Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) ≤
                Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t) :=
              Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg (norm_nonneg ξ) (2 * (σ - δ))])
            gcongr
        _ = Real.sqrt 2 * (‖ξ‖ ^ (a + 2 * (σ - δ)) * ‖fourierL2 u₀ ξ‖) *
              Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) +
            Real.sqrt 2 * (‖ξ‖ ^ (a + 2 * (σ - δ)) * ‖fourierL2 u₀ ξ‖) *
              Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t) := by ring
        _ = _ := by
            rw [hshift_norm _ ξ hξ0]
            have hexp_comm : a + 2 * (σ - δ) + 2 * δ = (a + 2 * δ) + 2 * (σ - δ) := by ring
            rw [hexp_comm]; ring
    rw [← hexp2]
    have hcomb := eLpNorm_lowFreq_twoTerm_le ht (by positivity) (by positivity) hC₃_pos hC₄_pos
      (u0Deriv_lowFreq_exp_le hδ h2δ hm_gt.le hm_le (by positivity)) le_rfl
      ((ha_m.mul hK0d_m).aestronglyMeasurable.mul (aestronglyMeasurable_fourierL2 u₀))
      hH_meas (weightedLpNorm (2 * δ) m u₀) hpt
      (hB₃ t ht H _ hH_meas hH_bound)
      (hB₄ t ht H _ hH_meas hH_bound)
    refine hcomb.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Low-frequency `L²` decay for `u₁` via Pitt's inequality (`m ∈ (1, 2]`)** (Section 3,
lines 298–308; Theorem 1.1, Equations (1.6)–(1.11)): for `0 < 2δ < σ`, `m ∈ (1, 2]`, `a ≥ 0`,
and `n > 2mδ/(m - 1)`, on `{ξ | ‖ξ‖ ≤ r₀}` both `|ξ|^a K₁(t, ξ) û₁(ξ)` (`i = 0`) and
`|ξ|^a ∂_t K₁(t, ξ) û₁(ξ)` (`i = 1`) are bounded by
`C (1 + t)^{-(n/(2(σ - δ)))(1/m - 1/2) - a/(2(σ - δ)) - i} ‖|x|^{2δ} u₁‖_{L^m}`. -/
theorem exists_lowFreq_u1_pitt_L2_bound {n : ℕ} {σ δ m a : ℝ}
    (hδ : 0 < δ) (h2δ : 2 * δ < σ) (hm_gt : 1 < m) (hm_le : m ≤ 2) (ha : 0 ≤ a)
    (hdim : 2 * m * δ / (m - 1) < (n : ℝ)) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₁ : Space n → ℂ, MemLp u₁ 2 volume →
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOne σ δ t ξ * fourierL2 u₁ ξ)) 2 volume ≤
        ENNReal.ofReal
          (C * (1 + t) ^ (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - a / (2 * (σ - δ)))) *
          weightedLpNorm (2 * δ) m u₁ ∧
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOneDeriv σ δ t ξ * fourierL2 u₁ ξ)) 2 volume ≤
        ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - a / (2 * (σ - δ)) - 1)) *
          weightedLpNorm (2 * δ) m u₁ := by
  have hm_pos : 0 < m := zero_lt_one.trans hm_gt
  have hm1 : 0 < m - 1 := sub_pos.mpr hm_gt
  have hσδ : 0 < σ - δ := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hdim
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.cast_pos.mp hn_pos)
  have hs_dual : (m / (m - 1)) * (2 * δ) < (n : ℝ) := by
    have h1 : (m / (m - 1)) * (2 * δ) = 2 * m * δ / (m - 1) := by field_simp [hm1.ne']
    rw [h1]; exact hdim
  obtain ⟨c_pitt, hc_pitt_pos, hPitt⟩ := exists_pitt_inequality_L2 (n := n) (m := m)
    (s := 2 * δ) hn hm_gt hm_le (by positivity) hs_dual
  have ha_pos_cond : ∀ (α : ℝ), 0 ≤ α →
      (∀ (_ : m < 2), -(n : ℝ) < α * (2 * m / (2 - m))) ∧ (m = 2 → 0 ≤ α) := by
    intro α hα
    refine ⟨fun hm_lt ↦ ?_, fun _ ↦ hα⟩
    have h2m : 0 < 2 - m := sub_pos.mpr hm_lt
    have hrhs : 0 ≤ α * (2 * m / (2 - m)) := by positivity
    linarith
  obtain ⟨C₁, hC₁_pos, hB₁⟩ := exists_lowFreq_radial_mult_L2_le_two (n := n) (σ := σ) (δ := δ)
    (m := m) (β := 2 * (σ - δ)) (α := a) (C_H := c_pitt) h2δ hm_gt hm_le (by positivity)
    (ha_pos_cond _ ha).1 (ha_pos_cond _ ha).2 hc_pitt_pos
  obtain ⟨C₂, hC₂_pos, hB₂⟩ := exists_lowFreq_radial_mult_L2_le_two (n := n) (σ := σ) (δ := δ)
    (m := m) (β := 2 * δ) (α := a) (C_H := c_pitt) h2δ hm_gt hm_le (by positivity)
    (ha_pos_cond _ ha).1 (ha_pos_cond _ ha).2 hc_pitt_pos
  obtain ⟨C₃, hC₃_pos, hB₃⟩ := exists_lowFreq_radial_mult_L2_le_two (n := n) (σ := σ) (δ := δ)
    (m := m) (β := 2 * (σ - δ)) (α := a + 2 * (σ - δ)) (C_H := c_pitt) h2δ hm_gt hm_le
    (by positivity) (ha_pos_cond _ (by positivity)).1 (ha_pos_cond _ (by positivity)).2
    hc_pitt_pos
  obtain ⟨C₄, hC₄_pos, hB₄⟩ := exists_lowFreq_radial_mult_L2_le_two (n := n) (σ := σ) (δ := δ)
    (m := m) (β := 2 * δ) (α := a + 2 * δ) (C_H := c_pitt) h2δ hm_gt hm_le (by positivity)
    (ha_pos_cond _ (by positivity)).1 (ha_pos_cond _ (by positivity)).2 hc_pitt_pos
  let C_tot : ℝ := max (Real.sqrt 2 * C₁ + Real.sqrt 2 * C₂)
    (2 * Real.sqrt 2 * C₃ + Real.sqrt 2 * C₄)
  refine ⟨C_tot, by positivity, fun t ht u₁ hu₁ ↦ ?_⟩
  let H : Space n → ℂ := fun ξ ↦ ‖ξ‖ ^ (-2 * δ) • fourierL2 u₁ ξ
  have hH_meas : AEStronglyMeasurable H volume :=
    ((measurable_norm.pow_const (-2 * δ)).aestronglyMeasurable).smul
      (aestronglyMeasurable_fourierL2 u₁)
  have hH_bound : eLpNorm H (ENNReal.ofReal (m / (m - 1))) volume ≤
      ENNReal.ofReal c_pitt * weightedLpNorm (2 * δ) m u₁ := by
    simpa only [H, neg_mul] using hPitt u₁ hu₁
  obtain ⟨_, _, hK1_m, hK1d_m⟩ := measurable_solKernels (n := n) σ δ t
  have ha_m : Measurable (fun ξ : Space n ↦ ((‖ξ‖ ^ a : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_norm.pow_const a)
  have hae0 := ae_ne_zero_of_one_le (n := n) hn
  have hdiff_m : 0 ≤ 1 / m - 1 / 2 := by
    have : 1 / 2 ≤ 1 / m := one_div_le_one_div_of_le hm_pos hm_le
    linarith
  have he_i0 : -(n : ℝ) / (2 * δ) * (1 / m - 1 / 2) - a / (2 * δ) ≤
      -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - a / (2 * (σ - δ)) := by
    have h1 : (n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) ≤
        (n : ℝ) / (2 * δ) * (1 / m - 1 / 2) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity) (by linarith)) hdiff_m
    have h2 : a / (2 * (σ - δ)) ≤ a / (2 * δ) :=
      div_le_div_of_nonneg_left ha (by positivity) (by linarith)
    have hn1 : -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) =
        -((n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2)) := by ring
    have hn2 : -(n : ℝ) / (2 * δ) * (1 / m - 1 / 2) =
        -((n : ℝ) / (2 * δ) * (1 / m - 1 / 2)) := by ring
    linarith
  have he_i1_eq : -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) -
      (a + 2 * (σ - δ)) / (2 * (σ - δ)) =
      -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - a / (2 * (σ - δ)) - 1 := by
    field_simp [hσδ.ne']; ring
  have he_i1 : -(n : ℝ) / (2 * δ) * (1 / m - 1 / 2) - (a + 2 * δ) / (2 * δ) ≤
      -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - a / (2 * (σ - δ)) - 1 := by
    have h2δ_eq : -(n : ℝ) / (2 * δ) * (1 / m - 1 / 2) - (a + 2 * δ) / (2 * δ) =
        -(n : ℝ) / (2 * δ) * (1 / m - 1 / 2) - a / (2 * δ) - 1 := by
      field_simp [hδ.ne']; ring
    linarith
  refine ⟨?_, ?_⟩
  · have hpt : ∀ᵐ ξ : Space n ∂volume, ‖ξ‖ ≤ lowFreqCutoff σ δ →
        ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOne σ δ t ξ * fourierL2 u₁ ξ‖ ≤
          (Real.sqrt 2 * (‖ξ‖ ^ a * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t)) +
            Real.sqrt 2 * (‖ξ‖ ^ a * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t))) *
            ‖H ξ‖ := by
      filter_upwards [hae0] with ξ hξ0 hξ
      have hr_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
      rw [norm_mul]
      have hH_norm : ‖H ξ‖ = ‖ξ‖ ^ (-2 * δ) * ‖fourierL2 u₁ ξ‖ := by
        dsimp only [H]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
      calc ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOne σ δ t ξ‖ * ‖fourierL2 u₁ ξ‖
          ≤ (Real.sqrt 2 * (‖ξ‖ ^ a * Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) * ‖ξ‖ ^ (-2 * δ)) +
              Real.sqrt 2 *
                (‖ξ‖ ^ a * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) * ‖ξ‖ ^ (-2 * δ))) *
              ‖fourierL2 u₁ ξ‖ :=
            mul_le_mul_of_nonneg_right (norm_solKernelOne_lowFreq h2δ ht hξ0 hξ) (norm_nonneg _)
        _ ≤ (Real.sqrt 2 *
              (‖ξ‖ ^ a * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t) * ‖ξ‖ ^ (-2 * δ)) +
            Real.sqrt 2 *
              (‖ξ‖ ^ a * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) * ‖ξ‖ ^ (-2 * δ))) *
              ‖fourierL2 u₁ ξ‖ := by
            have hexp_half : Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) ≤
                Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t) :=
              Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg (norm_nonneg ξ) (2 * (σ - δ))])
            gcongr
        _ = _ := by rw [hH_norm]; ring
    have hcomb := eLpNorm_lowFreq_twoTerm_le ht (by positivity) (by positivity) hC₁_pos hC₂_pos
      le_rfl he_i0
      ((ha_m.mul hK1_m).aestronglyMeasurable.mul (aestronglyMeasurable_fourierL2 u₁))
      hH_meas (weightedLpNorm (2 * δ) m u₁) hpt
      (hB₁ t ht H _ hH_meas hH_bound)
      (hB₂ t ht H _ hH_meas hH_bound)
    refine hcomb.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hpt : ∀ᵐ ξ : Space n ∂volume, ‖ξ‖ ≤ lowFreqCutoff σ δ →
        ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOneDeriv σ δ t ξ * fourierL2 u₁ ξ‖ ≤
          (2 * Real.sqrt 2 *
              (‖ξ‖ ^ (a + 2 * (σ - δ)) * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t)) +
            Real.sqrt 2 *
              (‖ξ‖ ^ (a + 2 * δ) * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t))) *
            ‖H ξ‖ := by
      filter_upwards [hae0] with ξ hξ0 hξ
      have hr_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
      rw [norm_mul]
      have hH_norm : ‖H ξ‖ = ‖ξ‖ ^ (-2 * δ) * ‖fourierL2 u₁ ξ‖ := by
        dsimp only [H]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hr_pos _)]
      calc ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOneDeriv σ δ t ξ‖ * ‖fourierL2 u₁ ξ‖
          ≤ (2 * Real.sqrt 2 *
              (‖ξ‖ ^ (a + 2 * (σ - δ)) * Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) * ‖ξ‖ ^ (-2 * δ)) +
            Real.sqrt 2 *
              (‖ξ‖ ^ (a + 2 * δ) * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) *
                ‖ξ‖ ^ (-2 * δ))) * ‖fourierL2 u₁ ξ‖ :=
            mul_le_mul_of_nonneg_right (norm_solKernelOneDeriv_lowFreq h2δ ht hξ0 hξ)
              (norm_nonneg _)
        _ ≤ (2 * Real.sqrt 2 *
              (‖ξ‖ ^ (a + 2 * (σ - δ)) * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t) *
                ‖ξ‖ ^ (-2 * δ)) +
            Real.sqrt 2 *
              (‖ξ‖ ^ (a + 2 * δ) * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) *
                ‖ξ‖ ^ (-2 * δ))) * ‖fourierL2 u₁ ξ‖ := by
            have hexp_half : Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) ≤
                Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t) :=
              Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg (norm_nonneg ξ) (2 * (σ - δ))])
            gcongr
        _ = _ := by rw [hH_norm]; ring
    have hcomb := eLpNorm_lowFreq_twoTerm_le ht (by positivity) (by positivity) hC₃_pos hC₄_pos
      (le_of_eq he_i1_eq) he_i1
      ((ha_m.mul hK1d_m).aestronglyMeasurable.mul (aestronglyMeasurable_fourierL2 u₁))
      hH_meas (weightedLpNorm (2 * δ) m u₁) hpt
      (hB₃ t ht H _ hH_meas hH_bound)
      (hB₄ t ht H _ hH_meas hH_bound)
    refine hcomb.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Low-frequency `L²` decay for `u₁` via Hausdorff–Young (`m ∈ [1, 2)`)** (Proposition,
Equation (1.3)): for `1 ≤ n`, `0 < 2δ < σ`, `m ∈ [1, 2)`, `a ≥ 0`, and `n > 2m(2δ - a)/(2 - m)`,
on `{ξ | ‖ξ‖ ≤ r₀}` both `|ξ|^a K₁(t, ξ) û₁(ξ)` (`i = 0`) and `|ξ|^a ∂_t K₁(t, ξ) û₁(ξ)` (`i = 1`)
are bounded by `C (1 + t)^{-(n/(2(σ - δ)))(1/m - 1/2) - (a - 2δ)/(2(σ - δ)) - i} ‖u₁‖_{L^m}`. -/
theorem exists_lowFreq_u1_hy_L2_bound {n : ℕ} {σ δ m a : ℝ}
    (hn : 1 ≤ n) (hδ : 0 < δ) (h2δ : 2 * δ < σ) (hm_ge : 1 ≤ m) (hm_lt : m < 2) (ha : 0 ≤ a)
    (hdim : 2 * m * (2 * δ - a) / (2 - m) < (n : ℝ)) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ u₁ : Space n → ℂ, MemLp u₁ 2 volume →
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOne σ δ t ξ * fourierL2 u₁ ξ)) 2 volume ≤
        ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - (a - 2 * δ) / (2 * (σ - δ)))) *
          eLpNorm u₁ (ENNReal.ofReal m) volume ∧
      eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
          (fun ξ ↦ ((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOneDeriv σ δ t ξ * fourierL2 u₁ ξ)) 2 volume ≤
        ENNReal.ofReal
          (C * (1 + t) ^
            (-(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) -
              (a - 2 * δ) / (2 * (σ - δ)) - 1)) *
          eLpNorm u₁ (ENNReal.ofReal m) volume := by
  have _ := ha
  have hm_pos : 0 < m := zero_lt_one.trans_le hm_ge
  have h2m_pos : 0 < 2 - m := sub_pos.mpr hm_lt
  have hσδ : 0 < σ - δ := by linarith
  have hdim_mul : 2 * m * (2 * δ - a) < (n : ℝ) * (2 - m) := (div_lt_iff₀ h2m_pos).mp hdim
  have hα_base : -(n : ℝ) < (a - 2 * δ) * (2 * m / (2 - m)) := by
    rw [← mul_div_assoc, lt_div_iff₀ h2m_pos]; linarith
  have hα_ge : ∀ α : ℝ, a - 2 * δ ≤ α → -(n : ℝ) < α * (2 * m / (2 - m)) := fun α hα ↦
    lt_of_lt_of_le hα_base (mul_le_mul_of_nonneg_right hα (by positivity))
  have hae0 := ae_ne_zero_of_one_le (n := n) hn
  have hK1_m : ∀ t : ℝ, Measurable (solKernelOne σ δ t) := fun t ↦
    (measurable_solKernels (n := n) σ δ t).2.2.1
  have hK1d_m : ∀ t : ℝ, Measurable (solKernelOneDeriv σ δ t) := fun t ↦
    (measurable_solKernels (n := n) σ δ t).2.2.2
  have ha_m : Measurable (fun ξ : Space n ↦ ((‖ξ‖ ^ a : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp (measurable_norm.pow_const a)
  have he_i1_eq : -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) -
      (a + 2 * (σ - δ) - 2 * δ) / (2 * (σ - δ)) =
      -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - (a - 2 * δ) / (2 * (σ - δ)) - 1 := by
    field_simp [hσδ.ne']; ring
  have he_i1_2δ : -(n : ℝ) / (2 * δ) * (1 / m - 1 / 2) - a / (2 * δ) =
      -(n : ℝ) / (2 * δ) * (1 / m - 1 / 2) - (a - 2 * δ) / (2 * δ) - 1 := by
    field_simp [hδ.ne']; ring
  have he_i1_le : -(n : ℝ) / (2 * δ) * (1 / m - 1 / 2) - a / (2 * δ) ≤
      -(n : ℝ) / (2 * (σ - δ)) * (1 / m - 1 / 2) - (a - 2 * δ) / (2 * (σ - δ)) - 1 := by
    rw [he_i1_2δ]
    linarith [prop_dim_exp_le hδ h2δ hm_ge hm_lt hdim]
  have hpt_i0 : ∀ (t : ℝ) (u₁ : Space n → ℂ), 0 ≤ t →
      ∀ᵐ ξ : Space n ∂volume, ‖ξ‖ ≤ lowFreqCutoff σ δ →
        ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOne σ δ t ξ * fourierL2 u₁ ξ‖ ≤
          (Real.sqrt 2 *
              (‖ξ‖ ^ (a - 2 * δ) * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t)) +
            Real.sqrt 2 *
              (‖ξ‖ ^ (a - 2 * δ) * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t))) *
            ‖fourierL2 u₁ ξ‖ := by
    intro t u₁ ht
    filter_upwards [hae0] with ξ hξ0 hξ
    have hr_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    have hpow : ‖ξ‖ ^ a * ‖ξ‖ ^ (-2 * δ) = ‖ξ‖ ^ (a - 2 * δ) := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    rw [norm_mul]
    calc ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOne σ δ t ξ‖ * ‖fourierL2 u₁ ξ‖
        ≤ (Real.sqrt 2 * (‖ξ‖ ^ a * Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) * ‖ξ‖ ^ (-2 * δ)) +
            Real.sqrt 2 *
              (‖ξ‖ ^ a * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) * ‖ξ‖ ^ (-2 * δ))) *
            ‖fourierL2 u₁ ξ‖ :=
          mul_le_mul_of_nonneg_right (norm_solKernelOne_lowFreq h2δ ht hξ0 hξ) (norm_nonneg _)
      _ ≤ (Real.sqrt 2 *
            (‖ξ‖ ^ a * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t) * ‖ξ‖ ^ (-2 * δ)) +
          Real.sqrt 2 *
            (‖ξ‖ ^ a * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) * ‖ξ‖ ^ (-2 * δ))) *
            ‖fourierL2 u₁ ξ‖ := by
          have hexp_half : Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) ≤
              Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t) :=
            Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg (norm_nonneg ξ) (2 * (σ - δ))])
          gcongr
      _ = Real.sqrt 2 * ((‖ξ‖ ^ a * ‖ξ‖ ^ (-2 * δ)) *
            Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t)) * ‖fourierL2 u₁ ξ‖ +
          Real.sqrt 2 * ((‖ξ‖ ^ a * ‖ξ‖ ^ (-2 * δ)) *
            Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t)) * ‖fourierL2 u₁ ξ‖ := by ring
      _ = _ := by rw [hpow]; ring
  have hpt_i1 : ∀ (t : ℝ) (u₁ : Space n → ℂ), 0 ≤ t →
      ∀ᵐ ξ : Space n ∂volume, ‖ξ‖ ≤ lowFreqCutoff σ δ →
        ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOneDeriv σ δ t ξ * fourierL2 u₁ ξ‖ ≤
          (2 * Real.sqrt 2 *
              (‖ξ‖ ^ (a + 2 * (σ - δ) - 2 * δ) *
                Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t)) +
            Real.sqrt 2 * (‖ξ‖ ^ a * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t))) *
            ‖fourierL2 u₁ ξ‖ := by
    intro t u₁ ht
    filter_upwards [hae0] with ξ hξ0 hξ
    have hr_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    have hp1 : ‖ξ‖ ^ (a + 2 * (σ - δ)) * ‖ξ‖ ^ (-2 * δ) =
        ‖ξ‖ ^ (a + 2 * (σ - δ) - 2 * δ) := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    have hp2 : ‖ξ‖ ^ (a + 2 * δ) * ‖ξ‖ ^ (-2 * δ) = ‖ξ‖ ^ a := by
      rw [← Real.rpow_add hr_pos]; congr 1; ring
    rw [norm_mul]
    calc ‖((‖ξ‖ ^ a : ℝ) : ℂ) * solKernelOneDeriv σ δ t ξ‖ * ‖fourierL2 u₁ ξ‖
        ≤ (2 * Real.sqrt 2 *
            (‖ξ‖ ^ (a + 2 * (σ - δ)) * Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) * ‖ξ‖ ^ (-2 * δ)) +
          Real.sqrt 2 *
            (‖ξ‖ ^ (a + 2 * δ) * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) *
              ‖ξ‖ ^ (-2 * δ))) * ‖fourierL2 u₁ ξ‖ :=
          mul_le_mul_of_nonneg_right (norm_solKernelOneDeriv_lowFreq h2δ ht hξ0 hξ) (norm_nonneg _)
      _ ≤ (2 * Real.sqrt 2 *
            (‖ξ‖ ^ (a + 2 * (σ - δ)) * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t) *
              ‖ξ‖ ^ (-2 * δ)) +
          Real.sqrt 2 *
            (‖ξ‖ ^ (a + 2 * δ) * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) *
              ‖ξ‖ ^ (-2 * δ))) * ‖fourierL2 u₁ ξ‖ := by
          have hexp_half : Real.exp (-‖ξ‖ ^ (2 * (σ - δ)) * t) ≤
              Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t) :=
            Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg (norm_nonneg ξ) (2 * (σ - δ))])
          gcongr
      _ = 2 * Real.sqrt 2 * ((‖ξ‖ ^ (a + 2 * (σ - δ)) * ‖ξ‖ ^ (-2 * δ)) *
            Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t)) * ‖fourierL2 u₁ ξ‖ +
          Real.sqrt 2 * ((‖ξ‖ ^ (a + 2 * δ) * ‖ξ‖ ^ (-2 * δ)) *
            Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t)) * ‖fourierL2 u₁ ξ‖ := by ring
      _ = _ := by rw [hp1, hp2]; ring
  rcases eq_or_lt_of_le hm_ge with rfl | hm_gt
  · have h2_eq : 2 * (1 : ℝ) / (2 - (1 : ℝ)) = 2 := by norm_num
    have h1_div : (1 : ℝ) / (1 : ℝ) - 1 / 2 = 1 - 1 / 2 := by norm_num
    have h2_mul : a - 2 * (1 : ℝ) / (2 - (1 : ℝ)) * δ = a - 2 * δ := by norm_num
    obtain ⟨C₁, hC₁_pos, hB₁⟩ := exists_lowFreq_radial_mult_L2_one (n := n) (σ := σ) (δ := δ)
      (β := 2 * (σ - δ)) (α := a - 2 * δ) h2δ (by positivity)
      (by rw [← h2_eq, h2_mul]; exact hα_ge (a - 2 * δ) le_rfl)
    obtain ⟨C₂, hC₂_pos, hB₂⟩ := exists_lowFreq_radial_mult_L2_one (n := n) (σ := σ) (δ := δ)
      (β := 2 * δ) (α := a - 2 * δ) h2δ (by positivity)
      (by rw [← h2_eq, h2_mul]; exact hα_ge (a - 2 * δ) le_rfl)
    obtain ⟨C₃, hC₃_pos, hB₃⟩ := exists_lowFreq_radial_mult_L2_one (n := n) (σ := σ) (δ := δ)
      (β := 2 * (σ - δ)) (α := a + 2 * (σ - δ) - 2 * δ) h2δ (by positivity)
      (by rw [← h2_eq]; exact hα_ge _ (by linarith))
    obtain ⟨C₄, hC₄_pos, hB₄⟩ := exists_lowFreq_radial_mult_L2_one (n := n) (σ := σ) (δ := δ)
      (β := 2 * δ) (α := a) h2δ (by positivity)
      (by rw [← h2_eq]; exact hα_ge _ (by linarith))
    let C_tot : ℝ := max (Real.sqrt 2 * C₁ + Real.sqrt 2 * C₂)
      (2 * Real.sqrt 2 * C₃ + Real.sqrt 2 * C₄)
    refine ⟨C_tot, by positivity, fun t ht u₁ hu₁ ↦ ?_⟩
    have hHY1 := eLpNorm_fourierL2_top_le_one hu₁
    rw [ENNReal.ofReal_one]
    have hB₁' : eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
        (fun ξ ↦ ((‖ξ‖ ^ (a - 2 * δ) *
          Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t) : ℝ) : ℂ) * fourierL2 u₁ ξ)) 2 volume ≤
        ENNReal.ofReal (C₁ * (1 + t) ^
          (-(n : ℝ) / (2 * (σ - δ)) * (1 - 1 / 2) - (a - 2 * δ) / (2 * (σ - δ)))) *
          eLpNorm u₁ 1 volume :=
      (hB₁ t ht (fourierL2 u₁) (aestronglyMeasurable_fourierL2 u₁)).trans
        (mul_le_mul_right hHY1 _)
    have hB₂' : eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
        (fun ξ ↦ ((‖ξ‖ ^ (a - 2 * δ) *
          Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) : ℝ) : ℂ) * fourierL2 u₁ ξ)) 2 volume ≤
        ENNReal.ofReal (C₂ * (1 + t) ^
          (-(n : ℝ) / (2 * δ) * (1 - 1 / 2) - (a - 2 * δ) / (2 * δ))) *
          eLpNorm u₁ 1 volume :=
      (hB₂ t ht (fourierL2 u₁) (aestronglyMeasurable_fourierL2 u₁)).trans
        (mul_le_mul_right hHY1 _)
    have hB₃' : eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
        (fun ξ ↦ ((‖ξ‖ ^ (a + 2 * (σ - δ) - 2 * δ) *
          Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * (σ - δ)) * t) : ℝ) : ℂ) * fourierL2 u₁ ξ)) 2 volume ≤
        ENNReal.ofReal (C₃ * (1 + t) ^
          (-(n : ℝ) / (2 * (σ - δ)) * (1 - 1 / 2) -
            (a + 2 * (σ - δ) - 2 * δ) / (2 * (σ - δ)))) *
          eLpNorm u₁ 1 volume :=
      (hB₃ t ht (fourierL2 u₁) (aestronglyMeasurable_fourierL2 u₁)).trans
        (mul_le_mul_right hHY1 _)
    have hB₄' : eLpNorm ({ξ : Space n | ‖ξ‖ ≤ lowFreqCutoff σ δ}.indicator
        (fun ξ ↦ ((‖ξ‖ ^ a *
          Real.exp (-(1 / 2 : ℝ) * ‖ξ‖ ^ (2 * δ) * t) : ℝ) : ℂ) * fourierL2 u₁ ξ)) 2 volume ≤
        ENNReal.ofReal (C₄ * (1 + t) ^
          (-(n : ℝ) / (2 * δ) * (1 - 1 / 2) - a / (2 * δ))) *
          eLpNorm u₁ 1 volume :=
      (hB₄ t ht (fourierL2 u₁) (aestronglyMeasurable_fourierL2 u₁)).trans
        (mul_le_mul_right hHY1 _)
    refine ⟨?_, ?_⟩
    · have hcomb := eLpNorm_lowFreq_twoTerm_le ht (by positivity) (by positivity) hC₁_pos hC₂_pos
        (by rw [← h1_div])
        (by rw [← h1_div]; exact prop_dim_exp_le hδ h2δ le_rfl (by norm_num) hdim)
        ((ha_m.mul (hK1_m t)).aestronglyMeasurable.mul (aestronglyMeasurable_fourierL2 u₁))
        (aestronglyMeasurable_fourierL2 u₁) (eLpNorm u₁ 1 volume) (hpt_i0 t u₁ ht) hB₁' hB₂'
      refine hcomb.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have hcomb := eLpNorm_lowFreq_twoTerm_le ht (by positivity) (by positivity) hC₃_pos hC₄_pos
        (by rw [← h1_div, he_i1_eq]) (by rw [← h1_div]; exact he_i1_le)
        ((ha_m.mul (hK1d_m t)).aestronglyMeasurable.mul (aestronglyMeasurable_fourierL2 u₁))
        (aestronglyMeasurable_fourierL2 u₁) (eLpNorm u₁ 1 volume) (hpt_i1 t u₁ ht) hB₃' hB₄'
      refine hcomb.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hm1 : 0 < m - 1 := sub_pos.mpr hm_gt
    obtain ⟨C₁, hC₁_pos, hB₁⟩ := exists_lowFreq_radial_mult_L2_le_two (n := n) (σ := σ) (δ := δ)
      (m := m) (β := 2 * (σ - δ)) (α := a - 2 * δ) (C_H := 1) h2δ hm_gt hm_lt.le
      (by positivity) (fun _ ↦ hα_ge _ le_rfl) (fun h ↦ by linarith) zero_lt_one
    obtain ⟨C₂, hC₂_pos, hB₂⟩ := exists_lowFreq_radial_mult_L2_le_two (n := n) (σ := σ) (δ := δ)
      (m := m) (β := 2 * δ) (α := a - 2 * δ) (C_H := 1) h2δ hm_gt hm_lt.le
      (by positivity) (fun _ ↦ hα_ge _ le_rfl) (fun h ↦ by linarith) zero_lt_one
    obtain ⟨C₃, hC₃_pos, hB₃⟩ := exists_lowFreq_radial_mult_L2_le_two (n := n) (σ := σ) (δ := δ)
      (m := m) (β := 2 * (σ - δ)) (α := a + 2 * (σ - δ) - 2 * δ) (C_H := 1) h2δ hm_gt hm_lt.le
      (by positivity) (fun _ ↦ hα_ge _ (by linarith)) (fun h ↦ by linarith) zero_lt_one
    obtain ⟨C₄, hC₄_pos, hB₄⟩ := exists_lowFreq_radial_mult_L2_le_two (n := n) (σ := σ) (δ := δ)
      (m := m) (β := 2 * δ) (α := a) (C_H := 1) h2δ hm_gt hm_lt.le
      (by positivity) (fun _ ↦ hα_ge _ (by linarith)) (fun h ↦ by linarith) zero_lt_one
    let C_tot : ℝ := max (Real.sqrt 2 * C₁ + Real.sqrt 2 * C₂)
      (2 * Real.sqrt 2 * C₃ + Real.sqrt 2 * C₄)
    refine ⟨C_tot, by positivity, fun t ht u₁ hu₁ ↦ ?_⟩
    have hHY : eLpNorm (fourierL2 u₁) (ENNReal.ofReal (m / (m - 1))) volume ≤
        ENNReal.ofReal 1 * eLpNorm u₁ (ENNReal.ofReal m) volume := by
      rw [ENNReal.ofReal_one, one_mul]
      have hconj : 1 / (m / (m - 1)) + 1 / m = 1 := by
        field_simp [hm_pos.ne', hm1.ne']; ring
      exact hausdorff_young_L2 hm_gt hm_lt hconj hu₁
    refine ⟨?_, ?_⟩
    · have hcomb := eLpNorm_lowFreq_twoTerm_le ht (by positivity) (by positivity) hC₁_pos hC₂_pos
        le_rfl (prop_dim_exp_le hδ h2δ hm_gt.le hm_lt hdim)
        ((ha_m.mul (hK1_m t)).aestronglyMeasurable.mul (aestronglyMeasurable_fourierL2 u₁))
        (aestronglyMeasurable_fourierL2 u₁) (eLpNorm u₁ (ENNReal.ofReal m) volume) (hpt_i0 t u₁ ht)
        (hB₁ t ht (fourierL2 u₁) _ (aestronglyMeasurable_fourierL2 u₁) hHY)
        (hB₂ t ht (fourierL2 u₁) _ (aestronglyMeasurable_fourierL2 u₁) hHY)
      refine hcomb.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have hcomb := eLpNorm_lowFreq_twoTerm_le ht (by positivity) (by positivity) hC₃_pos hC₄_pos
        (le_of_eq he_i1_eq) he_i1_le
        ((ha_m.mul (hK1d_m t)).aestronglyMeasurable.mul (aestronglyMeasurable_fourierL2 u₁))
        (aestronglyMeasurable_fourierL2 u₁) (eLpNorm u₁ (ENNReal.ofReal m) volume) (hpt_i1 t u₁ ht)
        (hB₃ t ht (fourierL2 u₁) _ (aestronglyMeasurable_fourierL2 u₁) hHY)
        (hB₄ t ht (fourierL2 u₁) _ (aestronglyMeasurable_fourierL2 u₁) hHY)
      refine hcomb.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le)
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end LowFrequencyEstimates

end Papers.arxiv_2106_12342
