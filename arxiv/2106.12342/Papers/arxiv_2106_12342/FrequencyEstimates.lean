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
public import Papers.arxiv_2106_12342.Preliminaries

import PaperLib.Analysis.Fourier.PittInequality
import TauCeti.Analysis.Fourier.HausdorffYoung
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Frequency-Localized $L^2$ Decay Estimates

This module formalizes the radial multiplier scaling estimates and ball-truncation $L^2$
extensions of Pitt's inequality and the Hausdorff–Young inequality used in Section 3 of
Khaldi Saïd, *Pitt inequality for the linear structurally damped $\sigma$-evolution equations*
(`arXiv:2106.12342v1`):

1. Radial stretched-exponential decay bounds in $L^{\frac{2m}{2-m}}(\mathbb{R}^n)$ and
   $L^\infty(\mathbb{R}^n)$ via scaling $\xi = (1 + t)^{-1/\beta}\eta$ (Section 3, lines 281–296).
2. Ball-truncation extension of Pitt's inequality and the Hausdorff–Young inequality from
   integrable functions to $L^2(\mathbb{R}^n)$ via Plancherel and Fatou's lemma
   (Section 3, lines 277–308).

## Main declarations

* `Papers.arxiv_2106_12342.rpow_mul_exp_neg_le_const` and
  `Papers.arxiv_2106_12342.exp_neg_le_one_add_rpow`: elementary Gamma-type and exponential
  domination bounds.
* `Papers.arxiv_2106_12342.exists_radial_exp_Linf_bound` and
  `Papers.arxiv_2106_12342.exists_radial_exp_Lp_bound`: radial $L^\infty$ and
  $L^{2m/(2-m)}$ decay bounds.
* `Papers.arxiv_2106_12342.exists_pitt_inequality_L2`: Pitt inequality on $L^2(\mathbb{R}^n)$.
* `Papers.arxiv_2106_12342.hausdorff_young_L2` and
  `Papers.arxiv_2106_12342.hausdorff_young_L2_one`: Hausdorff–Young inequalities on
  $L^2(\mathbb{R}^n)$.

## Source correspondence

* Section 3, radial multiplier decay (lines 281–296): `exists_radial_exp_Linf_bound`,
  `exists_radial_exp_Lp_bound`.
* Section 3, $L^2$ Pitt & Hausdorff–Young extensions (lines 277–308):
  `exists_pitt_inequality_L2`, `hausdorff_young_L2`, `hausdorff_young_L2_one`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform

namespace Papers.arxiv_2106_12342

section RadialMultiplierDecay

/-- Elementary Gamma-type bound `x^p exp(-x) ≤ C` for all `x ≥ 0` and `p ≥ 0`. -/
lemma rpow_mul_exp_neg_le_const {p : ℝ} (hp : 0 ≤ p) :
    ∃ C > 0, ∀ x : ℝ, 0 ≤ x → x ^ p * Real.exp (-x) ≤ C := by
  let k : ℕ := Nat.ceil p + 1
  have hk_gt : p < (k : ℝ) := lt_of_le_of_lt (Nat.le_ceil p) (by exact_mod_cast Nat.lt_succ_self _)
  refine ⟨(k.factorial : ℝ) + 1, by positivity, fun x hx ↦ ?_⟩
  by_cases hx1 : x ≤ 1
  · have h1 : x ^ p ≤ 1 := Real.rpow_le_one hx hx1 hp
    have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hmul : x ^ p * Real.exp (-x) ≤ 1 :=
      (mul_le_of_le_one_right (Real.rpow_nonneg hx p) h2).trans h1
    have hk_nn : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg k.factorial
    linarith
  · push Not at hx1
    have hsum : x ^ k / (k.factorial : ℝ) ≤ Real.exp x := by
      have hterm := Real.sum_le_exp_of_nonneg hx (k + 1)
      have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
      exact (Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hx i)
        (Nat.cast_nonneg _)) hmem).trans hterm
    have hpow : x ^ p ≤ x ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hk_gt.le
    rw [Real.rpow_natCast] at hpow
    have hexp_inv : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
    rw [hexp_inv, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
    have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hmul : x ^ k ≤ Real.exp x * (k.factorial : ℝ) := (div_le_iff₀ hk_pos).mp hsum
    nlinarith [Real.exp_pos x]

/-- Exponential decay is dominated by any polynomial `(1 + t)^{-M}` for `t ≥ 0`, `γ > 0`,
`M ≥ 0`. -/
lemma exp_neg_le_one_add_rpow {γ M : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → Real.exp (-γ * t) ≤ C * (1 + t) ^ (-M) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := rpow_mul_exp_neg_le_const hM
  refine ⟨max (2 ^ M) (C₀ * γ ^ (-M) * 2 ^ M), by positivity, fun t ht ↦ ?_⟩
  by_cases ht1 : t ≤ 1
  · have h1 : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : (1 : ℝ) ≤ 2 ^ M * (1 + t) ^ (-M) := by
      have hpow : (1 + t) ^ M ≤ 2 ^ M := Real.rpow_le_rpow (by linarith) (by linarith) hM
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, one_le_div (by positivity)]
      exact hpow
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (by linarith) _)))
  · push Not at ht1
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    have hgam := hC₀ (γ * t) (by positivity)
    rw [Real.mul_rpow hγ.le ht] at hgam
    have hexp_le : Real.exp (-γ * t) ≤ C₀ * γ ^ (-M) * t ^ (-M) := by
      have h1 : Real.exp (-γ * t) * (γ ^ M * t ^ M) ≤ C₀ := by
        have heq : -γ * t = -(γ * t) := by ring
        rw [heq]; linarith
      rw [Real.rpow_neg hγ.le, Real.rpow_neg ht_pos.le,
        ← div_eq_mul_inv, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
      exact h1
    have ht_dom : t ^ (-M) ≤ 2 ^ M * (1 + t) ^ (-M) := by
      have hpow : (1 + t) ^ M ≤ (2 * t) ^ M := Real.rpow_le_rpow (by linarith) (by linarith) hM
      rw [Real.mul_rpow zero_le_two ht_pos.le] at hpow
      rw [Real.rpow_neg ht_pos.le, Real.rpow_neg (by linarith),
        ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc (t ^ M)⁻¹ * (1 + t) ^ M
          ≤ (t ^ M)⁻¹ * (2 ^ M * t ^ M) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = 2 ^ M := by field_simp [(Real.rpow_pos_of_pos ht_pos M).ne']
    calc Real.exp (-γ * t)
        ≤ C₀ * γ ^ (-M) * t ^ (-M) := hexp_le
      _ ≤ C₀ * γ ^ (-M) * (2 ^ M * (1 + t) ^ (-M)) :=
          mul_le_mul_of_nonneg_left ht_dom (by positivity)
      _ = C₀ * γ ^ (-M) * 2 ^ M * (1 + t) ^ (-M) := by ring
      _ ≤ max (2 ^ M) (C₀ * γ ^ (-M) * 2 ^ M) * (1 + t) ^ (-M) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)

/-- Pointwise `L^∞` decay bound `‖ξ‖^α exp(-(1 + t)‖ξ‖^β / 2) ≤ C (1 + t)^{-α / β}` for
`β > 0` and `α ≥ 0` (Section 3, `m = 2` endpoint). -/
lemma exists_radial_exp_Linf_bound {n : ℕ} {β α : ℝ} (hβ : 0 < β) (hα : 0 ≤ α) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → ∀ ξ : Space n,
      ‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * (1 + t) * ‖ξ‖ ^ β) ≤ C * (1 + t) ^ (-α / β) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := rpow_mul_exp_neg_le_const (div_nonneg hα hβ.le)
  refine ⟨C₀ * (1 / 2 : ℝ) ^ (-α / β), by positivity, fun t ht ξ ↦ ?_⟩
  set x : ℝ := (1 / 2 : ℝ) * (1 + t) * ‖ξ‖ ^ β
  have hx_nn : 0 ≤ x := by positivity
  have h1t : 0 < 1 + t := by linarith
  have hxpow : x ^ (α / β) = (1 / 2 : ℝ) ^ (α / β) * (1 + t) ^ (α / β) * ‖ξ‖ ^ α := by
    dsimp only [x]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg ξ) β),
      Real.mul_rpow (by positivity) h1t.le, ← Real.rpow_mul (norm_nonneg ξ),
      mul_div_cancel₀ _ hβ.ne']
  have hbound := hC₀ x hx_nn
  rw [hxpow, show -x = -(1 / 2 : ℝ) * (1 + t) * ‖ξ‖ ^ β by dsimp only [x]; ring] at hbound
  have hc1 : (1 / 2 : ℝ) ^ (α / β) * (1 / 2 : ℝ) ^ (-α / β) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2),
      show α / β + -α / β = 0 by ring, Real.rpow_zero]
  have hc2 : (1 + t) ^ (α / β) * (1 + t) ^ (-α / β) = 1 := by
    rw [← Real.rpow_add h1t, show α / β + -α / β = 0 by ring, Real.rpow_zero]
  calc ‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * (1 + t) * ‖ξ‖ ^ β)
      = ((1 / 2 : ℝ) ^ (-α / β) * (1 + t) ^ (-α / β)) *
          ((1 / 2 : ℝ) ^ (α / β) * (1 + t) ^ (α / β) * ‖ξ‖ ^ α *
            Real.exp (-(1 / 2 : ℝ) * (1 + t) * ‖ξ‖ ^ β)) := by
          calc _ = ((1 / 2 : ℝ) ^ (α / β) * (1 / 2 : ℝ) ^ (-α / β)) *
                  ((1 + t) ^ (α / β) * (1 + t) ^ (-α / β)) *
                  (‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * (1 + t) * ‖ξ‖ ^ β)) := by
                  rw [hc1, hc2]; ring
            _ = _ := by ring
    _ ≤ ((1 / 2 : ℝ) ^ (-α / β) * (1 + t) ^ (-α / β)) * C₀ :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = C₀ * (1 / 2 : ℝ) ^ (-α / β) * (1 + t) ^ (-α / β) := by ring

/-- Radial `L^{2m/(2 - m)}(ℝⁿ)` stretched-exponential decay bound via scaling
`ξ = (1 + t)^{-1/β} η` (Section 3, lines 286–296). -/
lemma exists_radial_exp_Lp_bound {n : ℕ} {m β α : ℝ}
    (hm_ge : 1 ≤ m) (hm_lt : m < 2) (hβ : 0 < β)
    (hα : -(n : ℝ) < α * (2 * m / (2 - m))) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      eLpNorm (fun ξ : Space n ↦
          (((‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * (1 + t) * ‖ξ‖ ^ β) : ℝ) : ℂ)))
        (ENNReal.ofReal (2 * m / (2 - m))) volume ≤
        ENNReal.ofReal (C * (1 + t) ^ (-(n : ℝ) / β * (1 / m - 1 / 2) - α / β)) := by
  have hm_pos : 0 < m := zero_lt_one.trans_le hm_ge
  have hm2 : 0 < 2 - m := sub_pos.mpr hm_lt
  set q : ℝ := 2 * m / (2 - m)
  have hq_pos : 0 < q := by positivity
  set p : ℝ := α * q
  have hp_sub : -(Module.finrank ℝ (Space n) : ℝ) < p := by
    simpa [finrank_euclideanSpace_fin] using hα
  set g0 : Space n → ℝ≥0∞ := fun η ↦
    ENNReal.ofReal (‖η‖ ^ p * Real.exp (-(q / 2) * ‖η‖ ^ β))
  have hg0_meas : Measurable g0 := by
    dsimp only [g0]
    fun_prop
  have hI0_lt : ∫⁻ η : Space n, g0 η < ⊤ := by
    have hball_lt : ∫⁻ η in Metric.ball (0 : Space n) 1, g0 η < ⊤ := by
      have hball_int := TauCeti.integrableOn_norm_rpow_ball (mu := (volume : Measure (Space n)))
        hp_sub (R := 1)
      have hle : ∫⁻ η in Metric.ball (0 : Space n) 1, g0 η ≤
          ∫⁻ η in Metric.ball (0 : Space n) 1, ENNReal.ofReal (‖η‖ ^ p) := by
        refine setLIntegral_mono' measurableSet_ball fun η _ ↦ ENNReal.ofReal_le_ofReal ?_
        have hexp : Real.exp (-(q / 2) * ‖η‖ ^ β) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_nonneg (norm_nonneg η) β])
        exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg η) p) hexp
      refine hle.trans_lt ?_
      have hfin := hball_int.2
      refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_ball fun η _ ↦ ?_) hfin
      rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg η) p)]
    have hcompl_lt : ∫⁻ η in (Metric.ball (0 : Space n) 1)ᶜ, g0 η < ⊤ := by
      set p' : ℝ := max 0 (p + (n : ℝ) + 1)
      obtain ⟨C₁, hC₁_pos, hC₁⟩ := rpow_mul_exp_neg_le_const (p := p' / β) (by positivity)
      set K₁ : ℝ := C₁ * (q / 2) ^ (-p' / β)
      have hK₁_pos : 0 < K₁ := by positivity
      have hcompl_pt : ∀ η ∈ (Metric.ball (0 : Space n) 1)ᶜ,
          g0 η ≤ ENNReal.ofReal K₁ * ENNReal.ofReal (‖η‖ ^ (-(n : ℝ) - 1)) := by
        intro η hη
        rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hη
        have hη_pos : 0 < ‖η‖ := zero_lt_one.trans_le hη
        have hgam := hC₁ ((q / 2) * ‖η‖ ^ β) (by positivity)
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hη_pos.le β),
          ← Real.rpow_mul hη_pos.le, mul_div_cancel₀ _ hβ.ne'] at hgam
        have h1 : ‖η‖ ^ p' * Real.exp (-(q / 2) * ‖η‖ ^ β) ≤ K₁ := by
          have hq2_pos : 0 < (q / 2) ^ (p' / β) := Real.rpow_pos_of_pos (by positivity) _
          have hq2_inv : ((q / 2) ^ (p' / β))⁻¹ = (q / 2) ^ (-p' / β) := by
            rw [← Real.rpow_neg (by positivity), neg_div]
          dsimp only [K₁]
          rw [← hq2_inv, ← div_eq_mul_inv, le_div_iff₀ hq2_pos]
          have heq : ‖η‖ ^ p' * Real.exp (-(q / 2) * ‖η‖ ^ β) * (q / 2) ^ (p' / β) =
              (q / 2) ^ (p' / β) * ‖η‖ ^ p' * Real.exp (-(q / 2 * ‖η‖ ^ β)) := by
            have hexp : -(q / 2) * ‖η‖ ^ β = -(q / 2 * ‖η‖ ^ β) := by ring
            rw [hexp]; ring
          rw [heq]; exact hgam
        have h2 : ‖η‖ ^ p ≤ ‖η‖ ^ p' * ‖η‖ ^ (-(n : ℝ) - 1) := by
          rw [← Real.rpow_add hη_pos]
          exact Real.rpow_le_rpow_of_exponent_le hη (by linarith [le_max_right (0 : ℝ) (p + n + 1)])
        rw [← ENNReal.ofReal_mul hK₁_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ‖η‖ ^ p * Real.exp (-(q / 2) * ‖η‖ ^ β)
            ≤ (‖η‖ ^ p' * ‖η‖ ^ (-(n : ℝ) - 1)) * Real.exp (-(q / 2) * ‖η‖ ^ β) :=
              mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = (‖η‖ ^ p' * Real.exp (-(q / 2) * ‖η‖ ^ β)) * ‖η‖ ^ (-(n : ℝ) - 1) := by ring
          _ ≤ K₁ * ‖η‖ ^ (-(n : ℝ) - 1) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hη_pos.le _)
      have hshell_cover : (Metric.ball (0 : Space n) 1)ᶜ ⊆
          ⋃ k : ℕ, Metric.ball (0 : Space n) ((2 : ℝ) ^ (k + 1)) \
            Metric.ball (0 : Space n) ((2 : ℝ) ^ k) := by
        intro η hη
        rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hη
        obtain ⟨k, hk⟩ := exists_nat_pow_near hη one_lt_two
        exact mem_iUnion.mpr ⟨k, ⟨by simpa [dist_zero_right] using hk.2,
          by simpa [dist_zero_right] using not_lt.mpr hk.1⟩⟩
      set ω₀ : ℝ := volume.real (Metric.ball (0 : Space n) 1)
      have hball_one : volume (Metric.ball (0 : Space n) 1) = ENNReal.ofReal ω₀ :=
        (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
      have hshell_sum : ∫⁻ η in (Metric.ball (0 : Space n) 1)ᶜ,
          ENNReal.ofReal (‖η‖ ^ (-(n : ℝ) - 1)) < ⊤ := by
        refine lt_of_le_of_lt ((lintegral_mono_set hshell_cover).trans
          (lintegral_iUnion_le _ _)) ?_
        have hterm : ∀ k : ℕ,
            ∫⁻ η in Metric.ball (0 : Space n) ((2 : ℝ) ^ (k + 1)) \
              Metric.ball (0 : Space n) ((2 : ℝ) ^ k),
              ENNReal.ofReal (‖η‖ ^ (-(n : ℝ) - 1)) ≤
              ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * ω₀) * ((1 / 2 : ℝ≥0∞) ^ k) := by
          intro k
          have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
          have h2k1_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := pow_pos zero_lt_two (k + 1)
          have hle_pt : ∫⁻ η in Metric.ball (0 : Space n) ((2 : ℝ) ^ (k + 1)) \
              Metric.ball (0 : Space n) ((2 : ℝ) ^ k),
              ENNReal.ofReal (‖η‖ ^ (-(n : ℝ) - 1)) ≤
              ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-(n : ℝ) - 1)) *
                volume (Metric.ball (0 : Space n) ((2 : ℝ) ^ (k + 1))) := by
            calc _ ≤ ∫⁻ _ in Metric.ball (0 : Space n) ((2 : ℝ) ^ (k + 1)) \
                    Metric.ball (0 : Space n) ((2 : ℝ) ^ k),
                    ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-(n : ℝ) - 1)) := by
                  refine setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball)
                    fun η hη ↦ ENNReal.ofReal_le_ofReal ?_
                  have hη_ge : (2 : ℝ) ^ k ≤ ‖η‖ := by
                    simpa [dist_zero_right] using hη.2
                  exact Real.rpow_le_rpow_of_nonpos h2k_pos hη_ge (by linarith)
              _ = ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-(n : ℝ) - 1)) *
                    volume (Metric.ball (0 : Space n) ((2 : ℝ) ^ (k + 1)) \
                      Metric.ball (0 : Space n) ((2 : ℝ) ^ k)) := by
                  rw [setLIntegral_const]
              _ ≤ _ := mul_le_mul_right (measure_mono Set.sdiff_subset) _
          refine hle_pt.trans ?_
          rw [MeasureTheory.Measure.addHaar_ball_of_pos volume (0 : Space n) h2k1_pos,
            finrank_euclideanSpace_fin, hball_one,
            ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          have hhalf : ((1 / 2 : ℝ≥0∞) ^ k) = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
            rw [ENNReal.ofReal_pow (by positivity), one_div, one_div,
              ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
          rw [hhalf, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow1 : ((2 : ℝ) ^ k) ^ (-(n : ℝ) - 1) = (2 : ℝ) ^ (-((k : ℝ) * (n : ℝ) + k)) := by
            rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two]
            congr 1; ring
          have hpow2 : ((2 : ℝ) ^ (k + 1)) ^ n = (2 : ℝ) ^ ((k : ℝ) * (n : ℝ) + n) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (k + 1)) n,
              ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul zero_le_two]
            push_cast; congr 1; ring
          have hpow3 : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ k =
              (2 : ℝ) ^ ((n : ℝ) + 1 - k) := by
            rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) (n + 1),
              ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_neg zero_le_two,
              ← Real.rpow_add zero_lt_two]
            push_cast
            congr 1
          rw [hpow1, hpow2]
          calc (2 : ℝ) ^ (-((k : ℝ) * (n : ℝ) + k)) * ((2 : ℝ) ^ ((k : ℝ) * (n : ℝ) + n) * ω₀)
              = ((2 : ℝ) ^ (-((k : ℝ) * (n : ℝ) + k)) *
                  (2 : ℝ) ^ ((k : ℝ) * (n : ℝ) + n)) * ω₀ := by ring
            _ = (2 : ℝ) ^ ((n : ℝ) - k) * ω₀ := by
                rw [← Real.rpow_add zero_lt_two]; congr 2; ring
            _ ≤ (2 : ℝ) ^ ((n : ℝ) + 1 - k) * ω₀ := by
                gcongr
                · exact one_le_two
                · exact le_add_of_nonneg_right zero_le_one
            _ = ((2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ k) * ω₀ := by rw [hpow3]
            _ = (2 : ℝ) ^ (n + 1) * ω₀ * (1 / 2 : ℝ) ^ k := by ring
        calc ∑' k : ℕ, ∫⁻ η in Metric.ball (0 : Space n) ((2 : ℝ) ^ (k + 1)) \
              Metric.ball (0 : Space n) ((2 : ℝ) ^ k), ENNReal.ofReal (‖η‖ ^ (-(n : ℝ) - 1))
            ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (n + 1) * ω₀) * ((1 / 2 : ℝ≥0∞) ^ k) :=
              tsum_le_tsum hterm
          _ < ⊤ := by
              rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
              exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)
      refine (setLIntegral_mono' measurableSet_ball.compl hcompl_pt).trans_lt ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hshell_sum
    rw [← lintegral_add_compl g0 measurableSet_ball]
    exact ENNReal.add_lt_top.mpr ⟨hball_lt, hcompl_lt⟩
  set I0_real : ℝ := (∫⁻ η : Space n, g0 η).toReal
  refine ⟨I0_real ^ (1 / q) + 1, by positivity, fun t ht ↦ ?_⟩
  have h1t : 0 < 1 + t := by linarith
  set c : ℝ := (1 + t) ^ (-(1 / β))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos h1t _
  have hc_pow : (1 + t) * c ^ β = 1 := by
    dsimp only [c]
    rw [← Real.rpow_mul h1t.le,
      show -(1 / β) * β = -1 by field_simp [hβ.ne'],
      Real.rpow_neg_one, mul_inv_cancel₀ h1t.ne']
  set f_t : Space n → ℂ := fun ξ ↦
    (((‖ξ‖ ^ α * Real.exp (-(1 / 2 : ℝ) * (1 + t) * ‖ξ‖ ^ β) : ℝ) : ℂ))
  have hf_meas : AEStronglyMeasurable f_t volume := by
    dsimp only [f_t]
    fun_prop
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
    ENNReal.ofReal_ne_top hf_meas, ENNReal.toReal_ofReal hq_pos.le]
  have hlint_eq : ∫⁻ ξ : Space n, ‖f_t ξ‖ₑ ^ q =
      ENNReal.ofReal (c ^ ((n : ℝ) + p)) * ∫⁻ η : Space n, g0 η := by
    have hcomp := MeasureTheory.Measure.lintegral_comp_smul (μ := (volume : Measure (Space n)))
      (fun ξ : Space n ↦ ‖f_t ξ‖ₑ ^ q) hc_pos.ne'
    have hscaled : ∫⁻ η : Space n, ‖f_t (c • η)‖ₑ ^ q =
        ENNReal.ofReal ((c ^ n)⁻¹) * ∫⁻ ξ : Space n, ‖f_t ξ‖ₑ ^ q := by
      rw [hcomp, abs_of_pos (inv_pos.mpr (pow_pos hc_pos _)), finrank_euclideanSpace_fin]
    have hcn_pos : 0 < c ^ n := pow_pos hc_pos n
    have hcancel : ENNReal.ofReal (c ^ n) * ENNReal.ofReal ((c ^ n)⁻¹) = 1 := by
      rw [← ENNReal.ofReal_mul hcn_pos.le, mul_inv_cancel₀ hcn_pos.ne', ENNReal.ofReal_one]
    have hpt_scale : ∫⁻ η : Space n, ‖f_t (c • η)‖ₑ ^ q =
        ENNReal.ofReal (c ^ p) * ∫⁻ η : Space n, g0 η := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun η ↦ ?_
      dsimp only [f_t, g0]
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hrpow1 :
          ENNReal.ofReal (‖c • η‖ ^ α * Real.exp (-(1 / 2 : ℝ) * (1 + t) * ‖c • η‖ ^ β)) ^ q =
            ENNReal.ofReal
              ((‖c • η‖ ^ α * Real.exp (-(1 / 2 : ℝ) * (1 + t) * ‖c • η‖ ^ β)) ^ q) :=
        ENNReal.ofReal_rpow_of_nonneg
          (x := ‖c • η‖ ^ α * Real.exp (-(1 / 2 : ℝ) * (1 + t) * ‖c • η‖ ^ β))
          (p := q) (by positivity) hq_pos.le
      rw [hrpow1, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos,
        Real.mul_rpow (Real.rpow_nonneg (mul_nonneg hc_pos.le (norm_nonneg η)) α)
          (Real.exp_pos _).le,
        ← Real.rpow_mul (mul_nonneg hc_pos.le (norm_nonneg η)),
        Real.mul_rpow hc_pos.le (norm_nonneg η),
        Real.mul_rpow hc_pos.le (norm_nonneg η),
        ← Real.exp_mul]
      have hexp_simp : (-(1 / 2 : ℝ) * (1 + t) * (c ^ β * ‖η‖ ^ β)) * q = -(q / 2) * ‖η‖ ^ β := by
        calc _ = -(q / 2) * ((1 + t) * c ^ β) * ‖η‖ ^ β := by ring
          _ = -(q / 2) * 1 * ‖η‖ ^ β := by rw [hc_pow]
          _ = -(q / 2) * ‖η‖ ^ β := by ring
      rw [hexp_simp]
      dsimp only [p]
      ring
    calc ∫⁻ ξ : Space n, ‖f_t ξ‖ₑ ^ q
        = (ENNReal.ofReal (c ^ n) * ENNReal.ofReal ((c ^ n)⁻¹)) *
            ∫⁻ ξ : Space n, ‖f_t ξ‖ₑ ^ q := by rw [hcancel, one_mul]
      _ = ENNReal.ofReal (c ^ n) *
            (ENNReal.ofReal ((c ^ n)⁻¹) * ∫⁻ ξ : Space n, ‖f_t ξ‖ₑ ^ q) := by ring
      _ = ENNReal.ofReal (c ^ (n : ℝ)) * ∫⁻ η : Space n, ‖f_t (c • η)‖ₑ ^ q := by
          rw [← hscaled, Real.rpow_natCast]
      _ = ENNReal.ofReal (c ^ (n : ℝ)) * (ENNReal.ofReal (c ^ p) * ∫⁻ η : Space n, g0 η) := by
          rw [hpt_scale]
      _ = (ENNReal.ofReal (c ^ (n : ℝ)) * ENNReal.ofReal (c ^ p)) * ∫⁻ η : Space n, g0 η := by ring
      _ = ENNReal.ofReal (c ^ ((n : ℝ) + p)) * ∫⁻ η : Space n, g0 η := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc_pos.le _), ← Real.rpow_add hc_pos]
  have hrpow_I0 : (∫⁻ η : Space n, g0 η) ^ (1 / q) = ENNReal.ofReal (I0_real ^ (1 / q)) := by
    rw [← ENNReal.ofReal_toReal hI0_lt.ne,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity)]
  rw [hlint_eq, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hc_pos ((n : ℝ) + p)),
    hrpow_I0, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp_total : (c ^ ((n : ℝ) + p)) ^ (1 / q) =
      (1 + t) ^ (-(n : ℝ) / β * (1 / m - 1 / 2) - α / β) := by
    dsimp only [c, p, q]
    rw [← Real.rpow_mul h1t.le, ← Real.rpow_mul h1t.le]
    congr 1
    field_simp [hβ.ne', hm_pos.ne', hm2.ne']
    ring
  rw [hexp_total, mul_comm]
  nlinarith [Real.rpow_pos_of_pos h1t (-(n : ℝ) / β * (1 / m - 1 / 2) - α / β)]

end RadialMultiplierDecay

section BallTruncationLpExtensions

/-- Extension of Pitt's weighted Fourier inequality from `L¹(ℝⁿ)` to `L²(ℝⁿ)` via ball
truncation, Plancherel's isometry `fourierL2`, and Fatou's lemma (Section 3, lines 298–308). -/
theorem exists_pitt_inequality_L2 {n : ℕ} (hn : 1 ≤ n) {m s : ℝ}
    (hm_gt : 1 < m) (hm_le : m ≤ 2) (hs_nonneg : 0 ≤ s)
    (hs_sub : m / (m - 1) * s < (n : ℝ)) :
    ∃ c > 0, ∀ g : Space n → ℂ, MemLp g 2 volume →
      eLpNorm (fun ξ : Space n ↦ ‖ξ‖ ^ (-s) • fourierL2 g ξ)
        (ENNReal.ofReal (m / (m - 1))) volume ≤
        ENNReal.ofReal c * weightedLpNorm s m g := by
  have hd : 1 ≤ Module.finrank ℝ (Space n) := by simpa using hn
  obtain ⟨c, hc_pos, hc⟩ := MeasureTheory.exists_pitt_inequality_conj_const hd hm_gt hm_le
    hs_nonneg (by simpa using hs_sub)
  have hm_pos : 0 < m := zero_lt_one.trans hm_gt
  have hm1 : 0 < m - 1 := sub_pos.mpr hm_gt
  set m' : ℝ := m / (m - 1)
  have hm'_pos : 0 < m' := by positivity
  refine ⟨c, hc_pos, fun g hg2 ↦ ?_⟩
  by_cases hW_top : weightedLpNorm s m g = ⊤
  · rw [hW_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_pos).ne']
    exact le_top
  have hball_meas : ∀ k : ℕ, MeasurableSet (Metric.ball (0 : Space n) ((k : ℝ) + 1)) :=
    fun _ ↦ measurableSet_ball
  let g_k : ℕ → Space n → ℂ := fun k ↦ (Metric.ball (0 : Space n) ((k : ℝ) + 1)).indicator g
  have hg_k2 : ∀ k : ℕ, MemLp (g_k k) 2 volume := fun k ↦
    hg2.indicator (hball_meas k).nullMeasurableSet
  have hg_k1 : ∀ k : ℕ, Integrable (g_k k) volume := by
    intro k
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space n) ((k : ℝ) + 1))) :=
      ⟨by simp [measure_ball_lt_top]⟩
    exact (integrable_indicator_iff (hball_meas k)).mpr
      ((hg2.mono_measure Measure.restrict_le_self).integrable (by norm_num))
  have htrunc_bound : ∀ k : ℕ,
      eLpNorm (fun ξ : Space n ↦ ‖ξ‖ ^ (-s) • fourierL2 (g_k k) ξ)
        (ENNReal.ofReal m') volume ≤ ENNReal.ofReal c * weightedLpNorm s m g := by
    intro k
    have hcongr : eLpNorm (fun ξ : Space n ↦ ‖ξ‖ ^ (-s) • fourierL2 (g_k k) ξ)
        (ENNReal.ofReal m') volume =
        eLpNorm (fun ξ : Space n ↦ ‖ξ‖ ^ (-s) • 𝓕 (g_k k) ξ) (ENNReal.ofReal m') volume := by
      refine eLpNorm_congr_ae ?_
      filter_upwards [fourierL2_ae_eq_fourier (hg_k1 k) (hg_k2 k)] with ξ hξ
      simp [hξ]
    rw [hcongr]
    refine (hc (g_k k) (hg_k1 k)).trans (mul_le_mul_right ?_ _)
    dsimp only [g_k]
    refine eLpNorm_mono_eNorm
      (((measurable_norm.pow_const s).aestronglyMeasurable).smul
        (hg_k2 k).aestronglyMeasurable) fun x ↦ ?_
    rw [eNorm_smul, eNorm_smul]
    exact mul_le_mul_right (eNorm_indicator_le_eNorm_self _ _) _
  have htends_L2 : Tendsto (fun k : ℕ ↦ eLpNorm (g - g_k k) 2 volume) atTop (𝓝 0) := by
    have hdom : Integrable (fun x : Space n ↦ ‖g x‖ ^ (2 : ℝ)) volume :=
      hg2.integrable_norm_rpow (by norm_num) (by norm_num)
    have hlim_int : Tendsto (fun k : ℕ ↦ ∫ x : Space n, ‖g x - g_k k x‖ ^ (2 : ℝ))
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : Space n, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun x : Space n ↦ ‖g x‖ ^ (2 : ℝ))
        (fun k ↦ ((hg2.sub (hg_k2 k)).aestronglyMeasurable.norm.aemeasurable.pow_const
          (2 : ℝ)).aestronglyMeasurable)
        hdom (fun k ↦ Filter.Eventually.of_forall fun x ↦ ?_)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      · dsimp only [g_k]
        by_cases hx : x ∈ Metric.ball (0 : Space n) ((k : ℝ) + 1)
        · simp [hx]
        · simp [hx]
      · refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖x‖) fun k hk ↦ ?_
        have hx : x ∈ Metric.ball (0 : Space n) ((k : ℝ) + 1) := by
          rw [Metric.mem_ball, dist_zero_right]
          have hceil : ‖x‖ ≤ (k : ℝ) := (Nat.le_ceil ‖x‖).trans (by exact_mod_cast hk)
          linarith
        simp [g_k, hx]
    have hrew : ∀ k : ℕ, eLpNorm (g - g_k k) 2 volume =
        ENNReal.ofReal ((∫ x : Space n, ‖g x - g_k k x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
      intro k
      have hm := hg2.sub (hg_k2 k)
      have hint_k : Integrable (fun x : Space n ↦ ‖g x - g_k k x‖ ^ (2 : ℝ)) volume :=
        hm.integrable_norm_rpow (by norm_num) (by norm_num)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hm.aestronglyMeasurable,
        ENNReal.toReal_ofNat]
      have hlint_k : ∫⁻ x : Space n, ‖(g - g_k k) x‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (∫ x : Space n, ‖g x - g_k k x‖ ^ (2 : ℝ)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_k
          (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        refine lintegral_congr fun x ↦ ?_
        rw [Pi.sub_apply, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      rw [hlint_k, ENNReal.ofReal_rpow_of_nonneg
        (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _) (by norm_num)]
    simp_rw [hrew]
    have hcont : Continuous fun y : ℝ ↦ ENNReal.ofReal (y ^ (1 / 2 : ℝ)) :=
      ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const (by norm_num))
    simpa [Function.comp_def] using (hcont.tendsto 0).comp hlim_int
  have htends_fourier :
      Tendsto (fun k : ℕ ↦ eLpNorm (fourierL2 g - fourierL2 (g_k k)) 2 volume) atTop (𝓝 0) := by
    have heq : ∀ k : ℕ, eLpNorm (fourierL2 g - fourierL2 (g_k k)) 2 volume =
        eLpNorm (g - g_k k) 2 volume := fun k ↦ by
      rw [← eLpNorm_congr_ae (fourierL2_sub hg2 (hg_k2 k)),
        eLpNorm_fourierL2_eq (hg2.sub (hg_k2 k))]
    simpa [heq] using htends_L2
  have hmeas_tendsto :
      TendstoInMeasure volume (fun k : ℕ ↦ fourierL2 (g_k k)) atTop (fourierL2 g) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (htends_fourier.congr fun k ↦ eLpNorm_sub_comm _ _ 2 volume)
  obtain ⟨φ, _, hφ_ae⟩ := hmeas_tendsto.exists_seq_tendsto_ae
  have hmeas_lhs : AEStronglyMeasurable
      (fun ξ : Space n ↦ ‖ξ‖ ^ (-s) • fourierL2 g ξ) volume :=
    ((measurable_norm.pow_const (-s)).aestronglyMeasurable).smul
      (aestronglyMeasurable_fourierL2 g)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hm'_pos).ne'
    ENNReal.ofReal_ne_top hmeas_lhs, ENNReal.toReal_ofReal hm'_pos.le]
  have hfatou : ∫⁻ ξ : Space n, ‖‖ξ‖ ^ (-s) • fourierL2 g ξ‖ₑ ^ m' ≤
      (ENNReal.ofReal c * weightedLpNorm s m g) ^ m' := by
    have hae_lim : ∀ᵐ ξ : Space n ∂volume,
        Tendsto (fun j : ℕ ↦ ‖‖ξ‖ ^ (-s) • fourierL2 (g_k (φ j)) ξ‖ₑ ^ m')
          atTop (𝓝 (‖‖ξ‖ ^ (-s) • fourierL2 g ξ‖ₑ ^ m')) := by
      filter_upwards [hφ_ae] with ξ hξ
      have hcont : Continuous fun z : ℂ ↦ ‖‖ξ‖ ^ (-s) • z‖ₑ ^ m' :=
        ENNReal.continuous_rpow_const.comp (continuous_eNorm.comp (continuous_const_smul _))
      exact (hcont.tendsto _).comp hξ
    have hae_eq : (fun ξ : Space n ↦ ‖‖ξ‖ ^ (-s) • fourierL2 g ξ‖ₑ ^ m') =ᵐ[volume]
        fun ξ : Space n ↦
          liminf (fun j : ℕ ↦ ‖‖ξ‖ ^ (-s) • fourierL2 (g_k (φ j)) ξ‖ₑ ^ m') atTop := by
      filter_upwards [hae_lim] with ξ hξ
      exact hξ.liminf_eq.symm
    rw [lintegral_congr_ae hae_eq]
    refine (lintegral_liminf_le' fun j ↦
      (((measurable_norm.pow_const (-s)).aestronglyMeasurable).smul
        (aestronglyMeasurable_fourierL2 (g_k (φ j)))).eNorm.pow_const m').trans ?_
    refine liminf_le_of_le (h := fun b hb ↦ ?_)
    obtain ⟨j, hj⟩ := hb.exists
    refine hj.trans ?_
    have hb' := htrunc_bound (φ j)
    have hmeas_j : AEStronglyMeasurable
        (fun ξ : Space n ↦ ‖ξ‖ ^ (-s) • fourierL2 (g_k (φ j)) ξ) volume :=
      ((measurable_norm.pow_const (-s)).aestronglyMeasurable).smul
        (aestronglyMeasurable_fourierL2 (g_k (φ j)))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hm'_pos).ne'
      ENNReal.ofReal_ne_top hmeas_j, ENNReal.toReal_ofReal hm'_pos.le] at hb'
    have hpow := ENNReal.rpow_le_rpow hb' hm'_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hm'_pos.ne', ENNReal.rpow_one] at hpow
    exact hpow
  calc (∫⁻ ξ : Space n, ‖‖ξ‖ ^ (-s) • fourierL2 g ξ‖ₑ ^ m') ^ (1 / m')
      ≤ ((ENNReal.ofReal c * weightedLpNorm s m g) ^ m') ^ (1 / m') :=
        ENNReal.rpow_le_rpow hfatou (by positivity)
    _ = ENNReal.ofReal c * weightedLpNorm s m g := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hm'_pos.ne', ENNReal.rpow_one]

/-- Extension of the Hausdorff–Young inequality from `L¹(ℝⁿ)` to `L²(ℝⁿ)` via ball truncation
(Remark 2.2, Equation (2.2)). -/
theorem hausdorff_young_L2 {n : ℕ} {m m' : ℝ}
    (hm_gt : 1 < m) (hm_lt : m < 2) (hconj : 1 / m' + 1 / m = 1)
    {g : Space n → ℂ} (hg2 : MemLp g 2 volume) :
    eLpNorm (fourierL2 g) (ENNReal.ofReal m') volume ≤
      eLpNorm g (ENNReal.ofReal m) volume := by
  have hm_pos : 0 < m := zero_lt_one.trans hm_gt
  have hm'_pos : 0 < m' := by
    have : 1 / m' = 1 - 1 / m := by linarith
    have : 1 / m < 1 := (div_lt_one hm_pos).mpr hm_gt
    exact one_div_pos.mp (by linarith)
  have hrc_enn : (ENNReal.ofReal m).HolderConjugate (ENNReal.ofReal m') := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos hm_pos,
      ← ENNReal.ofReal_inv_of_pos hm'_pos, ← ENNReal.ofReal_add (by positivity) (by positivity),
      inv_eq_one_div, inv_eq_one_div, add_comm, hconj, ENNReal.ofReal_one]
  by_cases hM_top : eLpNorm g (ENNReal.ofReal m) volume = ⊤
  · rw [hM_top]; exact le_top
  have hball_meas : ∀ k : ℕ, MeasurableSet (Metric.ball (0 : Space n) ((k : ℝ) + 1)) :=
    fun _ ↦ measurableSet_ball
  let g_k : ℕ → Space n → ℂ := fun k ↦ (Metric.ball (0 : Space n) ((k : ℝ) + 1)).indicator g
  have hg_k2 : ∀ k : ℕ, MemLp (g_k k) 2 volume := fun k ↦
    hg2.indicator (hball_meas k).nullMeasurableSet
  have hg_k1 : ∀ k : ℕ, Integrable (g_k k) volume := by
    intro k
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Space n) ((k : ℝ) + 1))) :=
      ⟨by simp [measure_ball_lt_top]⟩
    exact (integrable_indicator_iff (hball_meas k)).mpr
      ((hg2.mono_measure Measure.restrict_le_self).integrable (by norm_num))
  have htrunc_bound : ∀ k : ℕ,
      eLpNorm (fourierL2 (g_k k)) (ENNReal.ofReal m') volume ≤
        eLpNorm g (ENNReal.ofReal m) volume := by
    intro k
    rw [eLpNorm_congr_ae (fourierL2_ae_eq_fourier (hg_k1 k) (hg_k2 k)), ← hrc_enn.conjExponent_eq]
    refine ((hg_k1 k).eLpNorm_fourier_le (ENNReal.one_le_ofReal.mpr hm_gt.le)
      (by simpa using ENNReal.ofReal_le_ofReal hm_lt.le)).trans ?_
    refine eLpNorm_mono_eNorm (hg_k2 k).aestronglyMeasurable fun x ↦
      eNorm_indicator_le_eNorm_self _ _
  have htends_L2 : Tendsto (fun k : ℕ ↦ eLpNorm (g - g_k k) 2 volume) atTop (𝓝 0) := by
    have hdom : Integrable (fun x : Space n ↦ ‖g x‖ ^ (2 : ℝ)) volume :=
      hg2.integrable_norm_rpow (by norm_num) (by norm_num)
    have hlim_int : Tendsto (fun k : ℕ ↦ ∫ x : Space n, ‖g x - g_k k x‖ ^ (2 : ℝ))
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ : Space n, (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun x : Space n ↦ ‖g x‖ ^ (2 : ℝ))
        (fun k ↦ ((hg2.sub (hg_k2 k)).aestronglyMeasurable.norm.aemeasurable.pow_const
          (2 : ℝ)).aestronglyMeasurable)
        hdom (fun k ↦ Filter.Eventually.of_forall fun x ↦ ?_)
        (Filter.Eventually.of_forall fun x ↦ ?_)
      · by_cases hx : x ∈ Metric.ball (0 : Space n) ((k : ℝ) + 1) <;> simp [g_k, hx]
      · refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖x‖) fun k hk ↦ ?_
        have hx : x ∈ Metric.ball (0 : Space n) ((k : ℝ) + 1) := by
          rw [Metric.mem_ball, dist_zero_right]
          have hceil : ‖x‖ ≤ (k : ℝ) := (Nat.le_ceil ‖x‖).trans (by exact_mod_cast hk)
          linarith
        simp [g_k, hx]
    have hrew : ∀ k : ℕ, eLpNorm (g - g_k k) 2 volume =
        ENNReal.ofReal ((∫ x : Space n, ‖g x - g_k k x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) := by
      intro k
      have hm := hg2.sub (hg_k2 k)
      have hint_k : Integrable (fun x : Space n ↦ ‖g x - g_k k x‖ ^ (2 : ℝ)) volume :=
        hm.integrable_norm_rpow (by norm_num) (by norm_num)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          hm.aestronglyMeasurable,
        ENNReal.toReal_ofNat]
      have hlint_k : ∫⁻ x : Space n, ‖(g - g_k k) x‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (∫ x : Space n, ‖g x - g_k k x‖ ^ (2 : ℝ)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_k
          (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)]
        refine lintegral_congr fun x ↦ ?_
        rw [Pi.sub_apply, ← ofReal_norm,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      rw [hlint_k, ENNReal.ofReal_rpow_of_nonneg
        (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _) (by norm_num)]
    simp_rw [hrew]
    have hcont : Continuous fun y : ℝ ↦ ENNReal.ofReal (y ^ (1 / 2 : ℝ)) :=
      ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const (by norm_num))
    simpa [Function.comp_def] using (hcont.tendsto 0).comp hlim_int
  have htends_fourier :
      Tendsto (fun k : ℕ ↦ eLpNorm (fourierL2 g - fourierL2 (g_k k)) 2 volume) atTop (𝓝 0) := by
    have heq : ∀ k : ℕ, eLpNorm (fourierL2 g - fourierL2 (g_k k)) 2 volume =
        eLpNorm (g - g_k k) 2 volume := fun k ↦ by
      rw [← eLpNorm_congr_ae (fourierL2_sub hg2 (hg_k2 k)),
        eLpNorm_fourierL2_eq (hg2.sub (hg_k2 k))]
    simpa [heq] using htends_L2
  have hmeas_tendsto :
      TendstoInMeasure volume (fun k : ℕ ↦ fourierL2 (g_k k)) atTop (fourierL2 g) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num)
      (htends_fourier.congr fun k ↦ eLpNorm_sub_comm _ _ 2 volume)
  obtain ⟨φ, _, hφ_ae⟩ := hmeas_tendsto.exists_seq_tendsto_ae
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hm'_pos).ne'
    ENNReal.ofReal_ne_top (aestronglyMeasurable_fourierL2 g), ENNReal.toReal_ofReal hm'_pos.le]
  have hfatou : ∫⁻ ξ : Space n, ‖fourierL2 g ξ‖ₑ ^ m' ≤
      eLpNorm g (ENNReal.ofReal m) volume ^ m' := by
    have hae_lim : ∀ᵐ ξ : Space n ∂volume,
        Tendsto (fun j : ℕ ↦ ‖fourierL2 (g_k (φ j)) ξ‖ₑ ^ m') atTop
          (𝓝 (‖fourierL2 g ξ‖ₑ ^ m')) := by
      filter_upwards [hφ_ae] with ξ hξ
      have hcont : Continuous fun z : ℂ ↦ ‖z‖ₑ ^ m' :=
        ENNReal.continuous_rpow_const.comp continuous_eNorm
      exact (hcont.tendsto _).comp hξ
    have hae_eq : (fun ξ : Space n ↦ ‖fourierL2 g ξ‖ₑ ^ m') =ᵐ[volume]
        fun ξ : Space n ↦ liminf (fun j : ℕ ↦ ‖fourierL2 (g_k (φ j)) ξ‖ₑ ^ m') atTop := by
      filter_upwards [hae_lim] with ξ hξ
      exact hξ.liminf_eq.symm
    rw [lintegral_congr_ae hae_eq]
    refine (lintegral_liminf_le' fun j ↦
      (aestronglyMeasurable_fourierL2 (g_k (φ j))).eNorm.pow_const m').trans ?_
    refine liminf_le_of_le (h := fun b hb ↦ ?_)
    obtain ⟨j, hj⟩ := hb.exists
    refine hj.trans ?_
    have hb' := htrunc_bound (φ j)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hm'_pos).ne'
      ENNReal.ofReal_ne_top (aestronglyMeasurable_fourierL2 (g_k (φ j))),
      ENNReal.toReal_ofReal hm'_pos.le] at hb'
    have hpow := ENNReal.rpow_le_rpow hb' hm'_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hm'_pos.ne', ENNReal.rpow_one] at hpow
    exact hpow
  calc (∫⁻ ξ : Space n, ‖fourierL2 g ξ‖ₑ ^ m') ^ (1 / m')
      ≤ (eLpNorm g (ENNReal.ofReal m) volume ^ m') ^ (1 / m') :=
        ENNReal.rpow_le_rpow hfatou (by positivity)
    _ = eLpNorm g (ENNReal.ofReal m) volume := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hm'_pos.ne', ENNReal.rpow_one]

/-- Endpoint `m = 1` Riemann–Lebesgue / Hausdorff–Young inequality `‖𝓕_{L²} g‖_{L^∞} ≤ ‖g‖_{L¹}`
for `g ∈ L¹(ℝⁿ) ∩ L²(ℝⁿ)`. -/
theorem hausdorff_young_L2_one {n : ℕ} {g : Space n → ℂ}
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    eLpNorm (fourierL2 g) ⊤ volume ≤ eLpNorm g 1 volume := by
  rw [eLpNorm_congr_ae (fourierL2_ae_eq_fourier hg1 hg2)]
  exact TauCeti.eLpNorm_fourier_top_le g

end BallTruncationLpExtensions

end Papers.arxiv_2106_12342
