module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11602.StripSobolev

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Time-Integral Kernel Bounds, Cutoff Series, and Minkowski Integral Inequalities

Exact time-integral estimates for the $\min$-kernels appearing in the linearized semigroup bounds,
the harmonic and $k^{-3/2}$ cutoff series Cauchy–Schwarz estimate, $L^1_t$ and $L^2_t$ triangular
Minkowski integral inequalities, and the Bochner-integral triangle inequality for
`stripPairLinfty` under standard Lean axioms (`arXiv:2108.11602`).

## Main declarations

- Exact $\min$-kernel time-integral bounds: `integral_min_inv_sqrt_inv_sq_le`,
  `integral_min_one_inv_sqrt_cube_le`, `integral_min_one_inv_cube_le`
- Harmonic and $k^{-3/2}$ cutoff series bounds: `sum_inv_Icc_le_one_add_log`,
  `summable_rpow_neg_three_halves_shift`, `tsum_rpow_neg_three_halves_shift_le`,
  `tsum_sqrt_min_cutoff_sq_le`
- Triangular $L^1_t$ and $L^2_t$ Minkowski integral inequalities and `stripPairLinfty` Bochner
  integral bound: `intervalIntegrable_norm_integral_Ioc`, `integral_norm_integral_Ioc_le`,
  `integral_norm_integral_Ioc_le_of_continuousOn`, `intervalIntegrable_sq_integral_Ioc`,
  `sqrt_integral_sq_integral_Ioc_le`, `stripPairLinfty_integral_Ioc_le_of_integrableOn`,
  `stripPairLinfty_integral_Ioc_le`

## Source correspondence

- Time-integral bounds on $\min((\nu t)^{-1/2}, (\nu t^2)^{-1})$,
  $\min(1, (\nu t^3)^{-1/2})$, and $\min(1, (\nu t^3)^{-1})$ (Section 3, Proof of Lemma 3.1):
  `integral_min_inv_sqrt_inv_sq_le`, `integral_min_one_inv_sqrt_cube_le`,
  `integral_min_one_inv_cube_le`
- Frequency-cutoff harmonic and $k^{-3/2}$ series Cauchy–Schwarz estimate
  (Section 3, Proof of Lemma 3.1): `sum_inv_Icc_le_one_add_log`,
  `summable_rpow_neg_three_halves_shift`, `tsum_rpow_neg_three_halves_shift_le`,
  `tsum_sqrt_min_cutoff_sq_le`
- Triangular Minkowski integral inequalities and $L^\infty$ Bochner integral reduction for Duhamel
  estimates (Section 4): `integral_norm_integral_Ioc_le`, `sqrt_integral_sq_integral_Ioc_le`,
  `stripPairLinfty_integral_Ioc_le`

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### 1. Exact $\min$-Kernel Time-Integral Bounds -/

private lemma intervalIntegrable_of_nonneg_le_of_le {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc a b)))
    (hg_int : IntervalIntegrable g volume a b)
    (hnonneg : ∀ t ∈ Set.Ioc a b, 0 ≤ f t)
    (hle : ∀ t ∈ Set.Ioc a b, f t ≤ g t) :
    IntervalIntegrable f volume a b ∧ ∫ t in a..b, f t ≤ ∫ t in a..b, g t := by
  have hg_on : IntegrableOn g (Set.Ioc a b) volume := hg_int.1
  have hf_on : IntegrableOn f (Set.Ioc a b) volume := by
    refine hg_on.mono' hf_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (hnonneg t ht)]
    exact hle t ht
  have hf_int : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hf_on
  refine ⟨hf_int, ?_⟩
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  refine setIntegral_mono_on hf_on hg_on measurableSet_Ioc hle

private lemma intervalIntegral_rpow_tail_le {a T r : ℝ} (ha : 0 < a) (haT : a ≤ T)
    (hr : r < -1) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ r) volume a T ∧
    ∫ t in a..T, t ^ r ≤ (-r - 1)⁻¹ * a ^ (r + 1) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc a T := by
    rw [Set.uIcc_of_le haT]
    exact fun h ↦ not_lt.mpr h.1 ha
  have hr1 : r ≠ -1 := ne_of_lt hr
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ r) volume a T :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr h0)
  refine ⟨hint, ?_⟩
  rw [integral_rpow (Or.inr ⟨hr1, h0⟩)]
  have hT_pos : 0 < T := ha.trans_le haT
  have hTr_nonneg : 0 ≤ T ^ (r + 1) := Real.rpow_nonneg hT_pos.le _
  have hden : 0 < -r - 1 := by linarith
  have heq : (T ^ (r + 1) - a ^ (r + 1)) / (r + 1) =
      (-r - 1)⁻¹ * a ^ (r + 1) - (-r - 1)⁻¹ * T ^ (r + 1) := by
    have h1 : r + 1 = -(-r - 1) := by ring
    rw [h1, div_neg, div_eq_inv_mul]
    ring
  rw [heq]
  linarith [mul_nonneg (inv_nonneg.mpr hden.le) hTr_nonneg]

/-- Time-integral bound for the $\partial_x$ semigroup kernel:
$\int_0^T \min((\nu t)^{-1/2}, (\nu t^2)^{-1})\,dt \le 3 \nu^{-2/3}$. -/
theorem integral_min_inv_sqrt_inv_sq_le {ν : ℝ} (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable
      (fun t : ℝ ↦ min ((Real.sqrt (ν * t))⁻¹) ((ν * t ^ 2)⁻¹)) volume 0 T ∧
    ∫ t in (0 : ℝ)..T, min ((Real.sqrt (ν * t))⁻¹) ((ν * t ^ 2)⁻¹) ≤
      3 * ν ^ (-(2 : ℝ) / 3) := by
  set f : ℝ → ℝ := fun t ↦ min ((Real.sqrt (ν * t))⁻¹) ((ν * t ^ 2)⁻¹)
  set c : ℝ := ν ^ (-(1 : ℝ) / 3)
  set t₁ : ℝ := min T c
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hν _
  have ht₁_nonneg : 0 ≤ t₁ := le_min hT hc_pos.le
  have ht₁_le_T : t₁ ≤ T := min_le_left T c
  have ht₁_le_c : t₁ ≤ c := min_le_right T c
  have hf_meas : Measurable f :=
    ((Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_id)).inv).min
      ((measurable_const.mul (measurable_id.pow_const 2)).inv)
  have hf_nonneg : ∀ t : ℝ, 0 ≤ f t := fun t ↦
    le_min (inv_nonneg.mpr (Real.sqrt_nonneg _)) (inv_nonneg.mpr (mul_nonneg hν.le (sq_nonneg t)))
  -- First piece: `[0, t₁]`
  have h1_g_int : IntervalIntegrable (fun t : ℝ ↦ ν ^ (-(1 : ℝ) / 2) * t ^ (-(1 : ℝ) / 2))
      volume 0 t₁ :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have h1 := intervalIntegrable_of_nonneg_le_of_le ht₁_nonneg hf_meas.aestronglyMeasurable
    h1_g_int (fun t _ ↦ hf_nonneg t) (fun t ht ↦ by
      refine (min_le_left _ _).trans_eq ?_
      rw [Real.sqrt_mul hν.le, mul_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_neg hν.le, ← Real.rpow_neg ht.1.le]
      norm_num)
  have h1_bound : ∫ t in (0 : ℝ)..t₁, f t ≤ 2 * ν ^ (-(2 : ℝ) / 3) := by
    refine h1.2.trans ?_
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num))]
    have h0pow : (0 : ℝ) ^ (-(1 : ℝ) / 2 + 1) = 0 := by
      rw [show -(1 : ℝ) / 2 + 1 = 1 / 2 by norm_num]
      exact Real.zero_rpow (by norm_num)
    rw [h0pow, sub_zero, show -(1 : ℝ) / 2 + 1 = 1 / 2 by norm_num]
    have hpow_le : t₁ ^ ((1 : ℝ) / 2) ≤ c ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow ht₁_nonneg ht₁_le_c (by norm_num)
    calc ν ^ (-(1 : ℝ) / 2) * (t₁ ^ ((1 : ℝ) / 2) / (1 / 2))
        = 2 * (ν ^ (-(1 : ℝ) / 2) * t₁ ^ ((1 : ℝ) / 2)) := by ring
      _ ≤ 2 * (ν ^ (-(1 : ℝ) / 2) * c ^ ((1 : ℝ) / 2)) := by
          gcongr
      _ = 2 * ν ^ (-(2 : ℝ) / 3) := by
          congr 1
          rw [← Real.rpow_mul hν.le, ← Real.rpow_add hν]
          norm_num
  -- Second piece: `[t₁, T]`
  have h2 : IntervalIntegrable f volume t₁ T ∧
      ∫ t in t₁..T, f t ≤ ν ^ (-(2 : ℝ) / 3) := by
    rcases le_or_gt T c with hTc | hcT
    · have ht₁_eq : t₁ = T := min_eq_left hTc
      rw [ht₁_eq]
      refine ⟨IntervalIntegrable.refl, ?_⟩
      rw [intervalIntegral.integral_same]
      positivity
    · have ht₁_eq : t₁ = c := min_eq_right hcT.le
      rw [ht₁_eq]
      have htail := intervalIntegral_rpow_tail_le hc_pos hcT.le (r := (-2 : ℝ)) (by norm_num)
      have h2_raw := intervalIntegrable_of_nonneg_le_of_le hcT.le hf_meas.aestronglyMeasurable
        (htail.1.const_mul ν⁻¹) (fun t _ ↦ hf_nonneg t) (fun t ht ↦ by
          refine (min_le_right _ _).trans_eq ?_
          rw [mul_inv, ← Real.rpow_natCast t 2, ← Real.rpow_neg (hc_pos.trans ht.1).le]
          norm_num)
      refine ⟨h2_raw.1, h2_raw.2.trans ?_⟩
      rw [intervalIntegral.integral_const_mul]
      calc ν⁻¹ * ∫ t in c..T, t ^ (-2 : ℝ)
          ≤ ν⁻¹ * ((-(-2 : ℝ) - 1)⁻¹ * c ^ ((-2 : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left htail.2 (inv_nonneg.mpr hν.le)
        _ = ν ^ (-(2 : ℝ) / 3) := by
            norm_num [c]
            rw [← Real.rpow_neg_one ν, ← Real.rpow_mul hν.le, ← Real.rpow_add hν]
            norm_num
  refine ⟨h1.1.trans h2.1, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1]
  linarith [h1_bound, h2.2]

/-- Time-integral bound for the first Biot–Savart $L^\infty$ kernel:
$\int_0^T \min(1, (\nu t^3)^{-1/2})\,dt \le 3 \nu^{-1/3}$. -/
theorem integral_min_one_inv_sqrt_cube_le {ν : ℝ} (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable
      (fun t : ℝ ↦ min (1 : ℝ) ((ν * t ^ 3) ^ (-(1 : ℝ) / 2))) volume 0 T ∧
    ∫ t in (0 : ℝ)..T, min (1 : ℝ) ((ν * t ^ 3) ^ (-(1 : ℝ) / 2)) ≤
      3 * ν ^ (-(1 : ℝ) / 3) := by
  set f : ℝ → ℝ := fun t ↦ min (1 : ℝ) ((ν * t ^ 3) ^ (-(1 : ℝ) / 2))
  set c : ℝ := ν ^ (-(1 : ℝ) / 3)
  set t₁ : ℝ := min T c
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hν _
  have ht₁_nonneg : 0 ≤ t₁ := le_min hT hc_pos.le
  have ht₁_le_c : t₁ ≤ c := min_le_right T c
  have hf_meas : Measurable f :=
    measurable_const.min
      ((measurable_const.mul (measurable_id.pow_const 3)).pow_const (-(1 : ℝ) / 2))
  have hf_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := fun t ht ↦
    le_min zero_le_one (Real.rpow_nonneg (mul_nonneg hν.le (pow_nonneg ht 3)) _)
  -- First piece: `[0, t₁]`
  have h1 := intervalIntegrable_of_nonneg_le_of_le ht₁_nonneg hf_meas.aestronglyMeasurable
    intervalIntegrable_const (fun t ht ↦ hf_nonneg t ht.1.le) (fun t _ ↦ min_le_left _ _)
  have h1_bound : ∫ t in (0 : ℝ)..t₁, f t ≤ c := by
    refine h1.2.trans ?_
    simp [ht₁_le_c]
  -- Second piece: `[t₁, T]`
  have h2 : IntervalIntegrable f volume t₁ T ∧ ∫ t in t₁..T, f t ≤ 2 * c := by
    rcases le_or_gt T c with hTc | hcT
    · have ht₁_eq : t₁ = T := min_eq_left hTc
      rw [ht₁_eq]
      refine ⟨IntervalIntegrable.refl, ?_⟩
      rw [intervalIntegral.integral_same]
      positivity
    · have ht₁_eq : t₁ = c := min_eq_right hcT.le
      rw [ht₁_eq]
      have htail :=
        intervalIntegral_rpow_tail_le hc_pos hcT.le (r := (-(3 : ℝ) / 2)) (by norm_num)
      have h2_raw := intervalIntegrable_of_nonneg_le_of_le hcT.le hf_meas.aestronglyMeasurable
        (htail.1.const_mul (ν ^ (-(1 : ℝ) / 2)))
        (fun t ht ↦ hf_nonneg t (hc_pos.trans ht.1).le) (fun t ht ↦ by
          refine (min_le_right _ _).trans_eq ?_
          have ht_pos : 0 < t := hc_pos.trans ht.1
          rw [Real.mul_rpow hν.le (pow_nonneg ht_pos.le 3), ← Real.rpow_natCast t 3,
            ← Real.rpow_mul ht_pos.le]
          norm_num)
      refine ⟨h2_raw.1, h2_raw.2.trans ?_⟩
      rw [intervalIntegral.integral_const_mul]
      calc ν ^ (-(1 : ℝ) / 2) * ∫ t in c..T, t ^ (-(3 : ℝ) / 2)
          ≤ ν ^ (-(1 : ℝ) / 2) *
              ((-(-(3 : ℝ) / 2) - 1)⁻¹ * c ^ (-(3 : ℝ) / 2 + 1)) :=
            mul_le_mul_of_nonneg_left htail.2 (Real.rpow_nonneg hν.le _)
        _ = 2 * c := by
            have hcoeff : (-(-(3 : ℝ) / 2) - 1)⁻¹ = 2 := by norm_num
            rw [hcoeff, show -(3 : ℝ) / 2 + 1 = -(1 : ℝ) / 2 by norm_num]
            rw [show ν ^ (-(1 : ℝ) / 2) * (2 * c ^ (-(1 : ℝ) / 2)) =
              2 * (ν ^ (-(1 : ℝ) / 2) * c ^ (-(1 : ℝ) / 2)) by ring]
            congr 1
            rw [← Real.rpow_mul hν.le, ← Real.rpow_add hν]
            norm_num [c]
  refine ⟨h1.1.trans h2.1, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1]
  linarith [h1_bound, h2.2]

/-- Time-integral bound for the second Biot–Savart $L^\infty$ kernel:
$\int_0^T \min(1, (\nu t^3)^{-1})\,dt \le \frac{3}{2} \nu^{-1/3}$. -/
theorem integral_min_one_inv_cube_le {ν : ℝ} (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T) :
    IntervalIntegrable (fun t : ℝ ↦ min (1 : ℝ) ((ν * t ^ 3)⁻¹)) volume 0 T ∧
    ∫ t in (0 : ℝ)..T, min (1 : ℝ) ((ν * t ^ 3)⁻¹) ≤ (3 / 2) * ν ^ (-(1 : ℝ) / 3) := by
  set f : ℝ → ℝ := fun t ↦ min (1 : ℝ) ((ν * t ^ 3)⁻¹)
  set c : ℝ := ν ^ (-(1 : ℝ) / 3)
  set t₁ : ℝ := min T c
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hν _
  have ht₁_nonneg : 0 ≤ t₁ := le_min hT hc_pos.le
  have ht₁_le_c : t₁ ≤ c := min_le_right T c
  have hf_meas : Measurable f :=
    measurable_const.min ((measurable_const.mul (measurable_id.pow_const 3)).inv)
  have hf_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t := fun t ht ↦
    le_min zero_le_one (inv_nonneg.mpr (mul_nonneg hν.le (pow_nonneg ht 3)))
  -- First piece: `[0, t₁]`
  have h1 := intervalIntegrable_of_nonneg_le_of_le ht₁_nonneg hf_meas.aestronglyMeasurable
    intervalIntegrable_const (fun t ht ↦ hf_nonneg t ht.1.le) (fun t _ ↦ min_le_left _ _)
  have h1_bound : ∫ t in (0 : ℝ)..t₁, f t ≤ c := by
    refine h1.2.trans ?_
    simp [ht₁_le_c]
  -- Second piece: `[t₁, T]`
  have h2 : IntervalIntegrable f volume t₁ T ∧ ∫ t in t₁..T, f t ≤ (1 / 2) * c := by
    rcases le_or_gt T c with hTc | hcT
    · have ht₁_eq : t₁ = T := min_eq_left hTc
      rw [ht₁_eq]
      refine ⟨IntervalIntegrable.refl, ?_⟩
      rw [intervalIntegral.integral_same]
      positivity
    · have ht₁_eq : t₁ = c := min_eq_right hcT.le
      rw [ht₁_eq]
      have htail := intervalIntegral_rpow_tail_le hc_pos hcT.le (r := (-3 : ℝ)) (by norm_num)
      have h2_raw := intervalIntegrable_of_nonneg_le_of_le hcT.le hf_meas.aestronglyMeasurable
        (htail.1.const_mul ν⁻¹) (fun t ht ↦ hf_nonneg t (hc_pos.trans ht.1).le) (fun t ht ↦ by
          refine (min_le_right _ _).trans_eq ?_
          rw [mul_inv, ← Real.rpow_natCast t 3, ← Real.rpow_neg (hc_pos.trans ht.1).le]
          norm_num)
      refine ⟨h2_raw.1, h2_raw.2.trans ?_⟩
      rw [intervalIntegral.integral_const_mul]
      calc ν⁻¹ * ∫ t in c..T, t ^ (-3 : ℝ)
          ≤ ν⁻¹ * ((-(-3 : ℝ) - 1)⁻¹ * c ^ ((-3 : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left htail.2 (inv_nonneg.mpr hν.le)
        _ = (1 / 2) * c := by
            have hcoeff : (-(-3 : ℝ) - 1)⁻¹ = 1 / 2 := by norm_num
            rw [hcoeff, show (-3 : ℝ) + 1 = -2 by norm_num]
            rw [show ν⁻¹ * ((1 / 2) * c ^ (-2 : ℝ)) = (1 / 2) * (ν⁻¹ * c ^ (-2 : ℝ)) by ring]
            congr 1
            rw [← Real.rpow_neg_one ν, ← Real.rpow_mul hν.le, ← Real.rpow_add hν]
            norm_num [c]
  refine ⟨h1.1.trans h2.1, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1.1 h2.1]
  linarith [h1_bound, h2.2]

/-! ### 2. Harmonic and $k^{-3/2}$ Cutoff Series Bounds -/

/-- Elementary harmonic partial-sum bound: $\sum_{k=1}^N k^{-1} \le 1 + \log N$ for $N \ge 1$. -/
theorem sum_inv_Icc_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹ ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hstep : ((m : ℝ) + 1)⁻¹ ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
      have hsub : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(((m : ℝ) + 1)⁻¹) := by
        field_simp
        ring
      linarith
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    linarith

/-- Summability of the shifted $p$-series $\sum_{k=0}^\infty (k + N + 1)^{-3/2}$. -/
theorem summable_rpow_neg_three_halves_shift (N : ℕ) :
    Summable (fun k : ℕ ↦ ((k + N + 1 : ℝ)) ^ (-(3 : ℝ) / 2)) := by
  have hbase : Summable (fun n : ℕ ↦ ((n : ℝ)) ^ (-(3 : ℝ) / 2)) := by
    simpa [Real.summable_nat_rpow] using (show -(3 : ℝ) / 2 < -1 by norm_num)
  have hinj : Function.Injective (fun k : ℕ ↦ k + (N + 1)) := add_left_injective (N + 1)
  refine (hbase.comp_injective hinj).congr fun k ↦ ?_
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  ring_nf

private lemma rpow_neg_three_halves_le_sub {x : ℝ} (hx : 0 < x) :
    (x + 1) ^ (-(3 : ℝ) / 2) ≤ 2 * x ^ (-(1 : ℝ) / 2) - 2 * (x + 1) ^ (-(1 : ℝ) / 2) := by
  have hx1 : 0 < x + 1 := by linarith
  set a : ℝ := Real.sqrt x
  set b : ℝ := Real.sqrt (x + 1)
  have ha : 0 < a := Real.sqrt_pos.mpr hx
  have hb : 0 < b := Real.sqrt_pos.mpr hx1
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hsq : b ^ 2 - a ^ 2 = 1 := by
    rw [Real.sq_sqrt hx1.le, Real.sq_sqrt hx.le]; ring
  have hlhs : (x + 1) ^ (-(3 : ℝ) / 2) = (b ^ 3)⁻¹ := by
    rw [show b ^ 3 = (x + 1) ^ ((3 : ℝ) / 2) by
      rw [show b = (x + 1) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow _,
        ← Real.rpow_natCast, ← Real.rpow_mul hx1.le]
      norm_num]
    rw [← Real.rpow_neg hx1.le]
    norm_num
  have hrhs1 : x ^ (-(1 : ℝ) / 2) = a⁻¹ := by
    rw [show a = x ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow _, ← Real.rpow_neg hx.le]
    norm_num
  have hrhs2 : (x + 1) ^ (-(1 : ℝ) / 2) = b⁻¹ := by
    rw [show b = (x + 1) ^ ((1 : ℝ) / 2) from Real.sqrt_eq_rpow _, ← Real.rpow_neg hx1.le]
    norm_num
  rw [hlhs, hrhs1, hrhs2]
  have hdiff : 2 * a⁻¹ - 2 * b⁻¹ = 2 * (b - a) / (a * b) := by
    field_simp
  rw [hdiff, inv_eq_one_div, div_le_div_iff₀ (pow_pos hb 3) (mul_pos ha hb)]
  have hprod : 2 * (b - a) * b ^ 3 = 2 * b ^ 3 / (b + a) := by
    have hba : (b - a) * (b + a) = 1 := by nlinarith [hsq]
    have hpos : 0 < b + a := by linarith
    field_simp
    nlinarith [hba]
  have hdom : a * b * (b + a) ≤ 2 * b ^ 3 := by
    have h1 : a * b ≤ b * b := mul_le_mul_of_nonneg_right hab hb.le
    have h2 : b + a ≤ 2 * b := by linarith
    nlinarith [mul_le_mul h1 h2 (by positivity) (by positivity)]
  have hpos : 0 < b + a := by linarith
  have hmain : a * b ≤ 2 * b ^ 3 / (b + a) := (le_div_iff₀ hpos).mpr hdom
  linarith [hprod, hmain]

/-- Tail estimate for the $k^{-3/2}$ series:
$\sum_{k=0}^\infty (k + N + 1)^{-3/2} \le 2 N^{-1/2}$ for $N \ge 1$. -/
theorem tsum_rpow_neg_three_halves_shift_le (N : ℕ) (hN : 1 ≤ N) :
    ∑' k : ℕ, ((k + N + 1 : ℝ)) ^ (-(3 : ℝ) / 2) ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / 2) := by
  refine (summable_rpow_neg_three_halves_shift N).tsum_le_of_sum_range_le fun M ↦ ?_
  have htele : ∑ k ∈ Finset.range M, ((k + N + 1 : ℝ)) ^ (-(3 : ℝ) / 2) ≤
      ∑ k ∈ Finset.range M,
        (2 * ((k + N : ℝ)) ^ (-(1 : ℝ) / 2) - 2 * (((k + 1 : ℕ) + N : ℝ)) ^ (-(1 : ℝ) / 2)) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hkN : (0 : ℝ) < (k + N : ℝ) := by positivity
    have h := rpow_neg_three_halves_le_sub hkN
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm] using h
  refine htele.trans ?_
  have hsum_sub :
      ∑ k ∈ Finset.range M,
        (2 * ((k + N : ℝ)) ^ (-(1 : ℝ) / 2) - 2 * (((k + 1 : ℕ) + N : ℝ)) ^ (-(1 : ℝ) / 2)) =
      2 * ((0 + N : ℝ)) ^ (-(1 : ℝ) / 2) - 2 * ((M + N : ℝ)) ^ (-(1 : ℝ) / 2) := by
    clear htele
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  rw [hsum_sub, zero_add]
  have hnonneg : 0 ≤ 2 * ((M + N : ℝ)) ^ (-(1 : ℝ) / 2) := by positivity
  linarith

/-- Frequency-cutoff Cauchy–Schwarz bound combining the harmonic partial sum and the $k^{-3/2}$
tail series for all $\nu > 0$. -/
theorem tsum_sqrt_min_cutoff_sq_le {ν : ℝ} (hν0 : 0 < ν) {b : ℕ → ℝ}
    (hb : Summable (fun k : ℕ ↦ b (k + 1) ^ 2)) :
    Summable (fun k : ℕ ↦
      Real.sqrt (min (((k + 1 : ℝ))⁻¹ * ν ^ (-(1 : ℝ) / 3))
        (((k + 1 : ℝ)) ^ (-(3 : ℝ) / 2) * ν ^ (-(1 : ℝ) / 2)) * b (k + 1) ^ 2)) ∧
    (∑' k : ℕ,
      Real.sqrt (min (((k + 1 : ℝ))⁻¹ * ν ^ (-(1 : ℝ) / 3))
        (((k + 1 : ℝ)) ^ (-(3 : ℝ) / 2) * ν ^ (-(1 : ℝ) / 2)) * b (k + 1) ^ 2)) ^ 2 ≤
      (2 + 2 * Real.sqrt 2) * (|Real.log ν| + 1) * ν ^ (-(1 : ℝ) / 3) *
        ∑' k : ℕ, b (k + 1) ^ 2 := by
  set a : ℕ → ℝ := fun k ↦
    min (((k + 1 : ℝ))⁻¹ * ν ^ (-(1 : ℝ) / 3))
      (((k + 1 : ℝ)) ^ (-(3 : ℝ) / 2) * ν ^ (-(1 : ℝ) / 2))
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦
    le_min (by positivity) (by positivity)
  have ha_summable : Summable a := by
    refine ((summable_rpow_neg_three_halves_shift 0).mul_right
      (ν ^ (-(1 : ℝ) / 2))).of_nonneg_of_le ha_nonneg fun k ↦ ?_
    refine (min_le_right _ _).trans_eq ?_
    simp
  have hprod_eq : ∀ k : ℕ, Real.sqrt (a k * b (k + 1) ^ 2) = Real.sqrt (a k) * |b (k + 1)| := by
    intro k
    rw [Real.sqrt_mul (ha_nonneg k), Real.sqrt_sq_eq_abs]
  have hterm_summable : Summable (fun k : ℕ ↦ Real.sqrt (a k * b (k + 1) ^ 2)) := by
    refine ((ha_summable.add hb).mul_left (1 / 2)).of_nonneg_of_le
      (fun k ↦ Real.sqrt_nonneg _) fun k ↦ ?_
    rw [hprod_eq k]
    have hsq : 0 ≤ (Real.sqrt (a k) - |b (k + 1)|) ^ 2 := sq_nonneg _
    have h1 : Real.sqrt (a k) ^ 2 = a k := Real.sq_sqrt (ha_nonneg k)
    have h2 : |b (k + 1)| ^ 2 = b (k + 1) ^ 2 := sq_abs _
    nlinarith
  refine ⟨hterm_summable, ?_⟩
  -- Step 1: Global Cauchy–Schwarz on `tsum` via partial sums.
  have hcs_tsum : (∑' k : ℕ, Real.sqrt (a k * b (k + 1) ^ 2)) ^ 2 ≤
      (∑' k : ℕ, a k) * (∑' k : ℕ, b (k + 1) ^ 2) := by
    have htend := hterm_summable.hasSum.tendsto_sum_nat.pow 2
    refine le_of_tendsto htend (Eventually.of_forall fun M ↦ ?_)
    have hfin : (∑ k ∈ Finset.range M, Real.sqrt (a k * b (k + 1) ^ 2)) ^ 2 ≤
        (∑ k ∈ Finset.range M, a k) * (∑ k ∈ Finset.range M, b (k + 1) ^ 2) := by
      have heq : ∑ k ∈ Finset.range M, Real.sqrt (a k * b (k + 1) ^ 2) =
          ∑ k ∈ Finset.range M, Real.sqrt (a k) * |b (k + 1)| :=
        Finset.sum_congr rfl fun k _ ↦ hprod_eq k
      rw [heq]
      refine (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M)
        (fun k ↦ Real.sqrt (a k)) (fun k ↦ |b (k + 1)|)).trans_eq ?_
      congr 1
      · exact Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (ha_nonneg k)
      · exact Finset.sum_congr rfl fun k _ ↦ sq_abs _
    refine hfin.trans (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
      (tsum_nonneg ha_nonneg))
    · exact ha_summable.sum_le_tsum (Finset.range M) fun k _ ↦ ha_nonneg k
    · exact hb.sum_le_tsum (Finset.range M) fun k _ ↦ sq_nonneg _
  -- Step 2: Bound `∑' k, a k` by splitting on `ν < 1` vs `1 ≤ ν`.
  have ha_tsum_le :
      ∑' k : ℕ, a k ≤ (2 + 2 * Real.sqrt 2) * (|Real.log ν| + 1) * ν ^ (-(1 : ℝ) / 3) := by
    rcases lt_or_ge ν 1 with hν1 | hν1
    · -- Case `0 < ν < 1`: split at `N := Nat.floor (ν ^ (-(1:ℝ)/3))`.
      set c : ℝ := ν ^ (-(1 : ℝ) / 3)
      have hc_gt_one : 1 < c := by
        have h1 : (1 : ℝ) < ν⁻¹ := one_lt_inv_iff₀.mpr ⟨hν0, hν1⟩
        rw [show c = (ν⁻¹) ^ ((1 : ℝ) / 3) by
          rw [Real.inv_rpow hν0.le, ← Real.rpow_neg hν0.le]; simp only [c, neg_div]]
        exact Real.one_lt_rpow h1 (by norm_num)
      set N : ℕ := Nat.floor c
      have hN_ge_one : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr <| by
        intro h0
        have hlt : c < 1 := by
          have hlt' : c < (N : ℝ) + 1 := Nat.lt_floor_add_one c
          rw [h0] at hlt'; norm_num at hlt'; exact hlt'
        linarith
      have hN_le_c : (N : ℝ) ≤ c := Nat.floor_le (by positivity)
      have hc_lt_N1 : c < (N : ℝ) + 1 := Nat.lt_floor_add_one c
      have hc_le_twoN : c ≤ 2 * (N : ℝ) := by
        have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_one
        linarith
      have hsplit : ∑' k : ℕ, a k = (∑ k ∈ Finset.range N, a k) + ∑' k : ℕ, a (k + N) :=
        (ha_summable.sum_add_tsum_nat_add N).symm
      -- Head bound: harmonic partial sum.
      have hhead : ∑ k ∈ Finset.range N, a k ≤ (|Real.log ν| + 1) * c := by
        have h1 : ∑ k ∈ Finset.range N, a k ≤
            c * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹ := by
          rw [Finset.mul_sum]
          have hbij : ∑ k ∈ Finset.range N, (((k + 1 : ℝ))⁻¹ * c) =
              ∑ m ∈ Finset.Icc 1 N, c * ((m : ℝ))⁻¹ := by
            refine Finset.sum_nbij (· + 1) (fun k hk ↦ ?_)
              (fun _ _ _ _ h ↦ by dsimp only at h; omega)
              (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by
                have := (Finset.mem_Icc.mp hm).1; have := (Finset.mem_Icc.mp hm).2; omega), by
                dsimp only; have := (Finset.mem_Icc.mp hm).1; omega⟩)
              (fun k _ ↦ by push_cast; ring)
            rw [Finset.mem_Icc]
            exact ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
          rw [← hbij]
          exact Finset.sum_le_sum fun k _ ↦ min_le_left _ _
        have h2 : ∑ k ∈ Finset.Icc 1 N, ((k : ℝ))⁻¹ ≤ 1 + Real.log (N : ℝ) :=
          sum_inv_Icc_le_one_add_log N hN_ge_one
        have hlogN : Real.log (N : ℝ) ≤ |Real.log ν| := by
          have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge_one
          have hlog_le : Real.log (N : ℝ) ≤ Real.log c := Real.log_le_log hN_pos hN_le_c
          have hlog_c : Real.log c = -(1 / 3 : ℝ) * Real.log ν := by
            rw [Real.log_rpow hν0]; ring
          have hlog_neg : Real.log ν < 0 := Real.log_neg hν0 hν1
          rw [abs_of_neg hlog_neg]
          linarith
        have hc_pos : 0 < c := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h2 hc_pos.le]
      -- Tail bound: shifted `k^{-3/2}` sum.
      have htail : ∑' k : ℕ, a (k + N) ≤ 2 * Real.sqrt 2 * c := by
        have htail_sum : Summable (fun k : ℕ ↦ a (k + N)) :=
          ha_summable.comp_injective (add_left_injective N)
        have hle1 : ∑' k : ℕ, a (k + N) ≤
            (∑' k : ℕ, ((k + N + 1 : ℝ)) ^ (-(3 : ℝ) / 2)) * ν ^ (-(1 : ℝ) / 2) := by
          rw [← tsum_mul_right]
          refine htail_sum.tsum_le_tsum (fun k ↦ ?_)
            ((summable_rpow_neg_three_halves_shift N).mul_right _)
          refine (min_le_right _ _).trans_eq ?_
          push_cast; ring_nf
        have hle2 : ∑' k : ℕ, ((k + N + 1 : ℝ)) ^ (-(3 : ℝ) / 2) ≤
            2 * (N : ℝ) ^ (-(1 : ℝ) / 2) := tsum_rpow_neg_three_halves_shift_le N hN_ge_one
        have hN_rpow : (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ Real.sqrt 2 * ν ^ ((1 : ℝ) / 6) := by
          have hhalf_pos : 0 < c / 2 := by positivity
          have hhalf_le : c / 2 ≤ (N : ℝ) := by linarith
          have h1 : (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ (c / 2) ^ (-(1 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos hhalf_pos hhalf_le (by norm_num)
          refine h1.trans_eq ?_
          rw [Real.div_rpow (by positivity) (by norm_num), Real.sqrt_eq_rpow,
            ← Real.rpow_mul hν0.le]
          have hdiv : ((2 : ℝ) ^ (-(1 : ℝ) / 2))⁻¹ = (2 : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_neg (by norm_num)]; norm_num
          rw [div_eq_mul_inv, hdiv, mul_comm]
          norm_num
        have hprod : 2 * (Real.sqrt 2 * ν ^ ((1 : ℝ) / 6)) * ν ^ (-(1 : ℝ) / 2) =
            2 * Real.sqrt 2 * c := by
          rw [show 2 * (Real.sqrt 2 * ν ^ ((1 : ℝ) / 6)) * ν ^ (-(1 : ℝ) / 2) =
            2 * Real.sqrt 2 * (ν ^ ((1 : ℝ) / 6) * ν ^ (-(1 : ℝ) / 2)) by ring]
          congr 1
          rw [← Real.rpow_add hν0]
          norm_num [c]
        have hν_nonneg : 0 ≤ ν ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hν0.le _
        calc ∑' k : ℕ, a (k + N)
            ≤ (∑' k : ℕ, ((k + N + 1 : ℝ)) ^ (-(3 : ℝ) / 2)) * ν ^ (-(1 : ℝ) / 2) := hle1
          _ ≤ (2 * (N : ℝ) ^ (-(1 : ℝ) / 2)) * ν ^ (-(1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hle2 hν_nonneg
          _ ≤ (2 * (Real.sqrt 2 * ν ^ ((1 : ℝ) / 6))) * ν ^ (-(1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right (by linarith) hν_nonneg
          _ = 2 * Real.sqrt 2 * c := hprod
      -- Combine head and tail bounds.
      rw [hsplit]
      have hc_nonneg : 0 ≤ c := by linarith
      have habs_nonneg : 0 ≤ |Real.log ν| := abs_nonneg _
      have hsqrt_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      have hcoeff : (|Real.log ν| + 1) + 2 * Real.sqrt 2 ≤
          (2 + 2 * Real.sqrt 2) * (|Real.log ν| + 1) := by nlinarith
      have hsum_le : (∑ k ∈ Finset.range N, a k) + ∑' k : ℕ, a (k + N) ≤
          ((|Real.log ν| + 1) + 2 * Real.sqrt 2) * c := by linarith
      exact hsum_le.trans (mul_le_mul_of_nonneg_right hcoeff hc_nonneg)
    · -- Case `1 ≤ ν`: bound directly by the `k^{-3/2}` tail series and `ν^{-1/2} ≤ ν^{-1/3}`.
      have hsum0 : Summable (fun k : ℕ ↦ ((k + 1 : ℝ)) ^ (-(3 : ℝ) / 2)) :=
        (summable_rpow_neg_three_halves_shift 0).congr fun k ↦
          congrArg (· ^ (-(3 : ℝ) / 2)) (by push_cast; ring)
      have htsum_le1 : ∑' k : ℕ, a k ≤
          (∑' k : ℕ, ((k + 1 : ℝ)) ^ (-(3 : ℝ) / 2)) * ν ^ (-(1 : ℝ) / 2) := by
        rw [← tsum_mul_right]
        exact ha_summable.tsum_le_tsum (fun k ↦ min_le_right _ _) (hsum0.mul_right _)
      have hseries_le : ∑' k : ℕ, ((k + 1 : ℝ)) ^ (-(3 : ℝ) / 2) ≤ 3 := by
        have htail1 : ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) + 1) ^ (-(3 : ℝ) / 2) ≤ 2 := by
          have h := tsum_rpow_neg_three_halves_shift_le 1 le_rfl
          have hcast : ∀ k : ℕ, (((k + 1 : ℕ) : ℝ) + 1) ^ (-(3 : ℝ) / 2) =
              ((k + (1 : ℕ) + 1 : ℝ)) ^ (-(3 : ℝ) / 2) := fun k ↦
            congrArg (· ^ (-(3 : ℝ) / 2)) (by push_cast; ring)
          have h1 : (2 : ℝ) * ((1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) = 2 := by
            simp only [Nat.cast_one, Real.one_rpow, mul_one]
          rw [h1] at h
          simp_rw [hcast]
          exact h
        have h0 : (((0 : ℕ) : ℝ) + 1) ^ (-(3 : ℝ) / 2) = 1 := by
          simp only [Nat.cast_zero, zero_add, Real.one_rpow]
        rw [hsum0.tsum_eq_zero_add, h0]
        linarith
      have h1_le_2sqrt2 : (1 : ℝ) ≤ 2 * Real.sqrt 2 :=
        (sq_le_sq₀ zero_le_one (by positivity)).mp
          (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
      have h3_le : (3 : ℝ) ≤ 2 + 2 * Real.sqrt 2 := by linarith
      have hrpow_le : ν ^ (-(1 : ℝ) / 2) ≤ ν ^ (-(1 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le hν1 (by norm_num)
      have hν_nn : 0 ≤ ν ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hν0.le _
      have hlog1_ge : (1 : ℝ) ≤ |Real.log ν| + 1 := by linarith [abs_nonneg (Real.log ν)]
      calc ∑' k : ℕ, a k
          ≤ (∑' k : ℕ, ((k + 1 : ℝ)) ^ (-(3 : ℝ) / 2)) * ν ^ (-(1 : ℝ) / 2) := htsum_le1
        _ ≤ 3 * ν ^ (-(1 : ℝ) / 2) := mul_le_mul_of_nonneg_right hseries_le hν_nn
        _ ≤ (2 + 2 * Real.sqrt 2) * ν ^ (-(1 : ℝ) / 3) :=
            mul_le_mul h3_le hrpow_le hν_nn (by positivity)
        _ = (2 + 2 * Real.sqrt 2) * 1 * ν ^ (-(1 : ℝ) / 3) := by ring
        _ ≤ (2 + 2 * Real.sqrt 2) * (|Real.log ν| + 1) * ν ^ (-(1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog1_ge (by positivity))
              (Real.rpow_nonneg hν0.le _)
  refine hcs_tsum.trans ?_
  exact mul_le_mul_of_nonneg_right ha_tsum_le (tsum_nonneg fun _ ↦ sq_nonneg _)

/-! ### 3. Triangular $L^1_t$ and $L^2_t$ Minkowski Integral Inequalities -/

private lemma measurableSet_triangle : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
  measurableSet_le measurable_snd measurable_fst

private lemma lintegral_triangle_swap {T : ℝ} {g : ℝ → ℝ → ℝ≥0∞}
    (hg : Measurable (Function.uncurry g)) :
    (∫⁻ t in Set.Ioc 0 T, ∫⁻ s in Set.Ioc 0 t, g t s) =
      ∫⁻ s in Set.Ioc 0 T, ∫⁻ t in Set.Ioc s T, g t s := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  let G : ℝ × ℝ → ℝ≥0∞ := Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (Function.uncurry g)
  have hG_meas : Measurable G := hg.indicator measurableSet_triangle
  have hlhs : (∫⁻ t in Set.Ioc 0 T, ∫⁻ s in Set.Ioc 0 t, g t s) =
      ∫⁻ t, (∫⁻ s, G (t, s) ∂μ) ∂μ := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hsub : Set.Ioc 0 T ∩ Set.Iic t = Set.Ioc 0 t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun ⟨⟨h0, _⟩, hst⟩ ↦ ⟨h0, hst⟩, fun ⟨h0, hst⟩ ↦ ⟨⟨h0, hst.trans ht.2⟩, hst⟩⟩
    have h1 : ∀ s, G (t, s) = Set.indicator (Set.Iic t) (fun s ↦ g t s) s := by
      intro s; by_cases hst : s ≤ t <;> simp [G, hst]
    simp_rw [h1]
    rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.inter_comm, hsub]
  have hrhs : (∫⁻ s in Set.Ioc 0 T, ∫⁻ t in Set.Ioc s T, g t s) =
      ∫⁻ s, (∫⁻ t, G (t, s) ∂μ) ∂μ := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsub : Set.Ioc 0 T ∩ Set.Ici s = Set.Icc s T := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun ⟨⟨_, htT⟩, hst⟩ ↦ ⟨hst, htT⟩, fun ⟨hst, htT⟩ ↦ ⟨⟨hs.1.trans_le hst, htT⟩, hst⟩⟩
    have h1 : ∀ t, G (t, s) = Set.indicator (Set.Ici s) (fun t ↦ g t s) t := by
      intro t; by_cases hst : s ≤ t <;> simp [G, hst]
    simp_rw [h1]
    rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      Set.inter_comm, hsub, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  rw [hlhs, hrhs]
  exact lintegral_lintegral_swap hG_meas.aemeasurable

/-- Interval integrability of $t \mapsto \|\int_0^t v(t, s)\,ds\|$ on $[0, T]$ under Tonelli
hypotheses on the triangle $0 < s \le t \le T$. -/
theorem intervalIntegrable_norm_integral_Ioc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (hT : 0 ≤ T) {v : ℝ → ℝ → E}
    (hv_meas : AEStronglyMeasurable (Function.uncurry v)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))))
    (hv_int : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)),
      IntegrableOn (fun t ↦ ‖v t s‖) (Set.Ioc s T) volume)
    (hv_outer : IntegrableOn (fun s ↦ ∫ t in s..T, ‖v t s‖) (Set.Ioc 0 T) volume) :
    IntervalIntegrable (fun t ↦ ‖∫ s in Set.Ioc 0 t, v t s‖) volume 0 T := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  let V : ℝ × ℝ → E := Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (Function.uncurry v)
  have hV_meas : AEStronglyMeasurable V (μ.prod μ) := hv_meas.indicator measurableSet_triangle
  have hV_int : Integrable V (μ.prod μ) := by
    refine ⟨hV_meas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hV_meas.eNorm]
    have hslice : ∀ᵐ s ∂μ,
        (∫⁻ t, ‖V (t, s)‖ₑ ∂μ) = ENNReal.ofReal (∫ t in s..T, ‖v t s‖) := by
      filter_upwards [hv_int, ae_restrict_mem measurableSet_Ioc] with s hs_int hs_mem
      have hsub : Set.Ioc 0 T ∩ Set.Ici s = Set.Icc s T := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
        exact ⟨fun ⟨⟨_, htT⟩, hst⟩ ↦ ⟨hst, htT⟩,
          fun ⟨hst, htT⟩ ↦ ⟨⟨hs_mem.1.trans_le hst, htT⟩, hst⟩⟩
      have heq_int : (∫⁻ t, ‖V (t, s)‖ₑ ∂μ) = ∫⁻ t in Set.Ioc s T, ‖v t s‖ₑ := by
        have h1 : ∀ t, ‖V (t, s)‖ₑ = Set.indicator (Set.Ici s) (fun t ↦ ‖v t s‖ₑ) t := by
          intro t; by_cases hst : s ≤ t <;> simp [V, hst]
        simp_rw [h1]
        rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
          Set.inter_comm, hsub, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      rw [heq_int, intervalIntegral.integral_of_le hs_mem.2,
        ofReal_integral_eq_lintegral_ofReal hs_int (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      refine lintegral_congr fun t ↦ ?_
      rw [ofReal_norm]
    rw [lintegral_congr_ae hslice,
      ← ofReal_integral_eq_lintegral_ofReal hv_outer
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact intervalIntegral.integral_nonneg hs.2 fun _ _ ↦ norm_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have houter_norm : Integrable (fun t ↦ ∫ s, ‖V (t, s)‖ ∂μ) μ := hV_int.norm.integral_prod_left
  have hmeas_int : AEStronglyMeasurable (fun t ↦ ‖∫ s, V (t, s) ∂μ‖) μ :=
    hV_meas.integral_prod_right'.norm
  have hdom : Integrable (fun t ↦ ‖∫ s, V (t, s) ∂μ‖) μ := by
    refine houter_norm.mono' hmeas_int (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_integral_le_integral_norm _
  have hcongr :
      (fun t ↦ ‖∫ s in Set.Ioc 0 t, v t s‖) =ᵐ[μ] (fun t ↦ ‖∫ s, V (t, s) ∂μ‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    congr 1
    have hsub : Set.Ioc 0 T ∩ Set.Iic t = Set.Ioc 0 t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun ⟨⟨h0, _⟩, hst⟩ ↦ ⟨h0, hst⟩, fun ⟨h0, hst⟩ ↦ ⟨⟨h0, hst.trans ht.2⟩, hst⟩⟩
    have h1 : ∀ s, V (t, s) = Set.indicator (Set.Iic t) (fun s ↦ v t s) s := by
      intro s; by_cases hst : s ≤ t <;> simp [V, hst]
    simp_rw [h1]
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.inter_comm, hsub]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hdom.congr hcongr.symm)

/-- Triangular $L^1_t$ Minkowski integral inequality:
$\int_0^T \|\int_0^t v(t, s)\,ds\|\,dt \le \int_0^T \int_s^T \|v(t, s)\|\,dt\,ds$. -/
theorem integral_norm_integral_Ioc_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) {v : ℝ → ℝ → E}
    (hv_meas : AEStronglyMeasurable (Function.uncurry v)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))))
    (hv_int : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)),
      IntegrableOn (fun t ↦ ‖v t s‖) (Set.Ioc s T) volume)
    (hv_outer : IntegrableOn (fun s ↦ ∫ t in s..T, ‖v t s‖) (Set.Ioc 0 T) volume) :
    ∫ t in (0 : ℝ)..T, ‖∫ s in Set.Ioc 0 t, v t s‖ ≤
      ∫ s in (0 : ℝ)..T, ∫ t in s..T, ‖v t s‖ := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  let V : ℝ × ℝ → E := Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (Function.uncurry v)
  have hV_meas : AEStronglyMeasurable V (μ.prod μ) := hv_meas.indicator measurableSet_triangle
  have hV_int : Integrable V (μ.prod μ) := by
    refine ⟨hV_meas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hV_meas.eNorm]
    have hslice : ∀ᵐ s ∂μ,
        (∫⁻ t, ‖V (t, s)‖ₑ ∂μ) = ENNReal.ofReal (∫ t in s..T, ‖v t s‖) := by
      filter_upwards [hv_int, ae_restrict_mem measurableSet_Ioc] with s hs_int hs_mem
      have hsub : Set.Ioc 0 T ∩ Set.Ici s = Set.Icc s T := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
        exact ⟨fun ⟨⟨_, htT⟩, hst⟩ ↦ ⟨hst, htT⟩,
          fun ⟨hst, htT⟩ ↦ ⟨⟨hs_mem.1.trans_le hst, htT⟩, hst⟩⟩
      have heq_int : (∫⁻ t, ‖V (t, s)‖ₑ ∂μ) = ∫⁻ t in Set.Ioc s T, ‖v t s‖ₑ := by
        have h1 : ∀ t, ‖V (t, s)‖ₑ = Set.indicator (Set.Ici s) (fun t ↦ ‖v t s‖ₑ) t := by
          intro t; by_cases hst : s ≤ t <;> simp [V, hst]
        simp_rw [h1]
        rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
          Set.inter_comm, hsub, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      rw [heq_int, intervalIntegral.integral_of_le hs_mem.2,
        ofReal_integral_eq_lintegral_ofReal hs_int (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      refine lintegral_congr fun t ↦ ?_
      rw [ofReal_norm]
    rw [lintegral_congr_ae hslice,
      ← ofReal_integral_eq_lintegral_ofReal hv_outer
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact intervalIntegral.integral_nonneg hs.2 fun _ _ ↦ norm_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hlhs_int : Integrable (fun t ↦ ‖∫ s in Set.Ioc 0 t, v t s‖) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      (intervalIntegrable_norm_integral_Ioc hT hv_meas hv_int hv_outer)
  have hmid_int : Integrable (fun t ↦ ∫ s, ‖V (t, s)‖ ∂μ) μ := hV_int.norm.integral_prod_left
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  have hstep1 :
      (∫ t, ‖∫ s in Set.Ioc 0 t, v t s‖ ∂μ) ≤ ∫ t, (∫ s, ‖V (t, s)‖ ∂μ) ∂μ := by
    refine integral_mono_ae hlhs_int hmid_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hsub : Set.Ioc 0 T ∩ Set.Iic t = Set.Ioc 0 t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun ⟨⟨h0, _⟩, hst⟩ ↦ ⟨h0, hst⟩, fun ⟨h0, hst⟩ ↦ ⟨⟨h0, hst.trans ht.2⟩, hst⟩⟩
    have h1 : ∀ s, ‖V (t, s)‖ = Set.indicator (Set.Iic t) (fun s ↦ ‖v t s‖) s := by
      intro s; by_cases hst : s ≤ t <;> simp [V, hst]
    simp_rw [h1]
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.inter_comm, hsub]
    exact norm_integral_le_integral_norm _
  have hstep2 : (∫ t, (∫ s, ‖V (t, s)‖ ∂μ) ∂μ) = ∫ s, (∫ t, ‖V (t, s)‖ ∂μ) ∂μ :=
    integral_integral_swap hV_int.norm
  have hstep3 : (∫ s, (∫ t, ‖V (t, s)‖ ∂μ) ∂μ) = ∫ s, (∫ t in s..T, ‖v t s‖) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hsub : Set.Ioc 0 T ∩ Set.Ici s = Set.Icc s T := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      exact ⟨fun ⟨⟨_, htT⟩, hst⟩ ↦ ⟨hst, htT⟩,
        fun ⟨hst, htT⟩ ↦ ⟨⟨hs.1.trans_le hst, htT⟩, hst⟩⟩
    have h1 : ∀ t, ‖V (t, s)‖ = Set.indicator (Set.Ici s) (fun t ↦ ‖v t s‖) t := by
      intro t; by_cases hst : s ≤ t <;> simp [V, hst]
    simp_rw [h1]
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      Set.inter_comm, hsub, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      intervalIntegral.integral_of_le hs.2]
  exact hstep1.trans_eq (hstep2.trans hstep3)

/-- Triangular $L^1_t$ Minkowski integral inequality for `v` continuous on the compact triangle
$\{(t, s) \mid 0 \le s \le t \le T\}$. -/
theorem integral_norm_integral_Ioc_le_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (hT : 0 ≤ T) {v : ℝ → ℝ → E}
    (hv : ContinuousOn (Function.uncurry v) {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T}) :
    ∫ t in (0 : ℝ)..T, ‖∫ s in Set.Ioc 0 t, v t s‖ ≤
      ∫ s in (0 : ℝ)..T, ∫ t in s..T, ‖v t s‖ := by
  let K : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ T}
  let w : ℝ → ℝ → E := fun t s ↦ if (t, s) ∈ K then v t s else 0
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_fst).inter
        (isClosed_le continuous_fst continuous_const))
  have hK_compact : IsCompact K := by
    refine IsCompact.of_isClosed_subset
      ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod (isCompact_Icc (a := (0 : ℝ)) (b := T)))
      hK_closed fun p hp ↦ ?_
    exact ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1, hp.2.1.trans hp.2.2⟩⟩
  have hK_meas : MeasurableSet K := hK_closed.measurableSet
  have hw_meas : AEStronglyMeasurable (Function.uncurry w)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))) := by
    have h1 : AEStronglyMeasurable (Set.indicator K (Function.uncurry v))
        ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T))) :=
      (aestronglyMeasurable_indicator_iff hK_meas).mpr (hv.aestronglyMeasurable hK_meas)
    refine h1.congr (Eventually.of_forall fun ⟨t, s⟩ ↦ ?_)
    by_cases hp : (t, s) ∈ K <;> simp [w, hp]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ p ∈ K, ‖v p.1 p.2‖ ≤ M := by
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · exact ⟨0, fun p hp ↦ by simp [hKe] at hp⟩
    · obtain ⟨p₀, _, hp₀⟩ := hK_compact.exists_isMaxOn hKne hv.norm
      exact ⟨‖v p₀.1 p₀.2‖, fun p hp ↦ hp₀ hp⟩
  have hw_bound : ∀ t s, ‖w t s‖ ≤ max M 0 := fun t s ↦ by
    by_cases hp : (t, s) ∈ K
    · simp only [w, hp, ↓reduceIte]; exact (hM (t, s) hp).trans (le_max_left M 0)
    · simp [w, hp]
  have hw_int : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)),
      IntegrableOn (fun t ↦ ‖w t s‖) (Set.Ioc s T) volume := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hcont_slice : ContinuousOn (fun t ↦ ‖v t s‖) (Set.Icc s T) :=
      hv.norm.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨hs.1.le, ht.1, ht.2⟩
    have h_on : IntegrableOn (fun t ↦ ‖v t s‖) (Set.Ioc s T) volume :=
      hcont_slice.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    refine h_on.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    have hp : (t, s) ∈ K := ⟨hs.1.le, ht.1.le, ht.2⟩
    simp [w, hp]
  have hw_outer : IntegrableOn (fun s ↦ ∫ t in s..T, ‖w t s‖) (Set.Ioc 0 T) volume := by
    have hmeas_outer : AEStronglyMeasurable (fun s ↦ ∫ t in s..T, ‖w t s‖)
        (volume.restrict (Set.Ioc 0 T)) := by
      let μ := volume.restrict (Set.Ioc 0 T)
      have hV_meas : AEStronglyMeasurable
          (Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p ↦ ‖w p.1 p.2‖)) (μ.prod μ) :=
        hw_meas.norm.indicator measurableSet_triangle
      refine hV_meas.prod_swap.integral_prod_right'.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hsub : Set.Ioc 0 T ∩ Set.Ici s = Set.Icc s T := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
        exact ⟨fun ⟨⟨_, htT⟩, hst⟩ ↦ ⟨hst, htT⟩,
          fun ⟨hst, htT⟩ ↦ ⟨⟨hs.1.trans_le hst, htT⟩, hst⟩⟩
      have h1 : ∀ t, Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (fun p ↦ ‖w p.1 p.2‖) (t, s) =
          Set.indicator (Set.Ici s) (fun t ↦ ‖w t s‖) t := by
        intro t; by_cases hst : s ≤ t <;> simp [hst]
      simp_rw [Prod.swap_prod_mk, h1]
      rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
        Set.inter_comm, hsub, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        intervalIntegral.integral_of_le hs.2]
    refine (integrableOn_const (C := max M 0 * T) (by simp)).mono' hmeas_outer ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hs.2 fun _ _ ↦ norm_nonneg _),
      intervalIntegral.integral_of_le hs.2]
    have hle : ∫ t in Set.Ioc s T, ‖w t s‖ ≤ ∫ _ in Set.Ioc s T, max M 0 := by
      refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioc
        fun t _ ↦ hw_bound t s
      have hcont_slice : ContinuousOn (fun t ↦ ‖v t s‖) (Set.Icc s T) :=
        hv.norm.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨hs.1.le, ht.1, ht.2⟩
      refine (hcont_slice.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
        (fun t ht ↦ ?_) measurableSet_Ioc
      have hp : (t, s) ∈ K := ⟨hs.1.le, ht.1.le, ht.2⟩
      simp [w, hp]
    refine hle.trans ?_
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hs.2]
    nlinarith [le_max_right M 0, hs.1]
  have hmain := integral_norm_integral_Ioc_le hT hw_meas hw_int hw_outer
  have hlhs_eq : (∫ t in (0 : ℝ)..T, ‖∫ s in Set.Ioc 0 t, w t s‖) =
      ∫ t in (0 : ℝ)..T, ‖∫ s in Set.Ioc 0 t, v t s‖ := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hp : (t, s) ∈ K := ⟨hs.1.le, hs.2, ht.2⟩
    simp [w, hp]
  have hrhs_eq : (∫ s in (0 : ℝ)..T, ∫ t in s..T, ‖w t s‖) =
      ∫ s in (0 : ℝ)..T, ∫ t in s..T, ‖v t s‖ := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_of_le hs.2]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hp : (t, s) ∈ K := ⟨hs.1.le, ht.1.le, ht.2⟩
    simp [w, hp]
  rwa [hlhs_eq, hrhs_eq] at hmain

private lemma lintegral_sq_lintegral_le_sq_lintegral_rpow {T : ℝ} {G : ℝ → ℝ → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G)) :
    (∫⁻ t in Set.Ioc 0 T, (∫⁻ s in Set.Ioc 0 T, G t s) ^ (2 : ℝ)) ≤
      (∫⁻ s in Set.Ioc 0 T, (∫⁻ t in Set.Ioc 0 T, G t s ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hpow2 (x : ℝ≥0∞) : x ^ (2 : ℝ) = x * x := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]
  simp_rw [hpow2]
  have hmeas_t (s : ℝ) : Measurable (fun t ↦ G t s) :=
    hG.comp (measurable_id.prodMk measurable_const)
  have hmeas_s (t : ℝ) : Measurable (fun s ↦ G t s) :=
    hG.comp (measurable_const.prodMk measurable_id)
  have hstep1 :
      (∫⁻ t, (∫⁻ s₁, G t s₁ ∂μ) * (∫⁻ s₂, G t s₂ ∂μ) ∂μ) =
        ∫⁻ s₁, (∫⁻ s₂, (∫⁻ t, G t s₁ * G t s₂ ∂μ) ∂μ) ∂μ := by
    have hinner (t : ℝ) :
        (∫⁻ s₁, G t s₁ ∂μ) * (∫⁻ s₂, G t s₂ ∂μ) =
          ∫⁻ s₁, (∫⁻ s₂, G t s₁ * G t s₂ ∂μ) ∂μ := by
      rw [← lintegral_mul_const _ (hmeas_s t)]
      refine lintegral_congr fun s₁ ↦ ?_
      rw [lintegral_const_mul _ (hmeas_s t)]
    simp_rw [hinner]
    have hmeas_inner : Measurable (fun p : ℝ × ℝ ↦ ∫⁻ s₂, G p.1 p.2 * G p.1 s₂ ∂μ) := by
      have h3 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ G q.1.1 q.1.2 * G q.1.1 q.2) :=
        (hG.comp (measurable_fst.comp measurable_fst |>.prodMk
          (measurable_snd.comp measurable_fst))).mul
          (hG.comp (measurable_fst.comp measurable_fst |>.prodMk measurable_snd))
      exact h3.lintegral_prod_right'
    rw [lintegral_lintegral_swap hmeas_inner.aemeasurable]
    refine lintegral_congr fun s₁ ↦ ?_
    have hmeas_ts2 : Measurable (fun p : ℝ × ℝ ↦ G p.1 s₁ * G p.1 p.2) :=
      (hG.comp (measurable_fst.prodMk measurable_const)).mul hG
    exact lintegral_lintegral_swap hmeas_ts2.aemeasurable
  rw [hstep1]
  have hcs (s₁ s₂ : ℝ) :
      (∫⁻ t, G t s₁ * G t s₂ ∂μ) ≤
        (∫⁻ t, G t s₁ * G t s₁ ∂μ) ^ ((1 : ℝ) / 2) *
          (∫⁻ t, G t s₂ * G t s₂ ∂μ) ^ ((1 : ℝ) / 2) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (hmeas_t s₁).aemeasurable (hmeas_t s₂).aemeasurable
    simpa only [one_div, hpow2, Pi.mul_apply] using h
  have hstep2 :
      (∫⁻ s₁, (∫⁻ s₂, (∫⁻ t, G t s₁ * G t s₂ ∂μ) ∂μ) ∂μ) ≤
        ∫⁻ s₁, (∫⁻ s₂,
          (∫⁻ t, G t s₁ * G t s₁ ∂μ) ^ ((1 : ℝ) / 2) *
            (∫⁻ t, G t s₂ * G t s₂ ∂μ) ^ ((1 : ℝ) / 2) ∂μ) ∂μ :=
    lintegral_mono fun s₁ ↦ lintegral_mono fun s₂ ↦ hcs s₁ s₂
  refine hstep2.trans_eq ?_
  have hmeas_norm : Measurable (fun s ↦ (∫⁻ t, G t s * G t s ∂μ) ^ ((1 : ℝ) / 2)) := by
    have h2 : Measurable (fun p : ℝ × ℝ ↦ G p.2 p.1 * G p.2 p.1) :=
      (hG.comp (measurable_snd.prodMk measurable_fst)).mul
        (hG.comp (measurable_snd.prodMk measurable_fst))
    exact h2.lintegral_prod_right'.pow_const _
  have hfac (s₁ : ℝ) :
      (∫⁻ s₂,
        (∫⁻ t, G t s₁ * G t s₁ ∂μ) ^ ((1 : ℝ) / 2) *
          (∫⁻ t, G t s₂ * G t s₂ ∂μ) ^ ((1 : ℝ) / 2) ∂μ) =
      (∫⁻ t, G t s₁ * G t s₁ ∂μ) ^ ((1 : ℝ) / 2) *
        (∫⁻ s₂, (∫⁻ t, G t s₂ * G t s₂ ∂μ) ^ ((1 : ℝ) / 2) ∂μ) :=
    lintegral_const_mul _ hmeas_norm
  simp_rw [hfac]
  exact lintegral_mul_const _ hmeas_norm

/-- Interval integrability of $t \mapsto (\int_0^t F(t, s)\,ds)^2$ on $[0, T]$ under the $L^2_t$
Minkowski hypotheses. -/
theorem intervalIntegrable_sq_integral_Ioc {T : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ → ℝ}
    (hF_nonneg : ∀ t s, 0 ≤ F t s)
    (hF_meas : Measurable (Function.uncurry F))
    (hF_sq : ∀ s ∈ Set.Icc 0 T, IntegrableOn (fun t ↦ F t s ^ 2) (Set.Icc s T) volume)
    (hF_outer : IntegrableOn (fun s ↦ Real.sqrt (∫ t in s..T, F t s ^ 2)) (Set.Icc 0 T) volume) :
    IntervalIntegrable (fun t ↦ (∫ s in Set.Ioc 0 t, F t s) ^ 2) volume 0 T := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  let G : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ if s ≤ t then ENNReal.ofReal (F t s) else 0
  have hG_meas : Measurable (Function.uncurry G) := by
    have h1 : Measurable (Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (F p.1 p.2))) :=
      (ENNReal.measurable_ofReal.comp hF_meas).indicator measurableSet_triangle
    have heq : Function.uncurry G = Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (F p.1 p.2)) := by
      ext ⟨t, s⟩; by_cases h : s ≤ t <;> simp [G, h]
    rwa [heq]
  have hmink := lintegral_sq_lintegral_le_sq_lintegral_rpow (T := T) hG_meas
  have hrhs_eq :
      (∫⁻ s, (∫⁻ t, G t s ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ∂μ) =
        ENNReal.ofReal (∫ s in Set.Ioc 0 T, Real.sqrt (∫ t in s..T, F t s ^ 2)) := by
    have hinner : ∀ s ∈ Set.Ioc 0 T,
        (∫⁻ t, G t s ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) =
          ENNReal.ofReal (Real.sqrt (∫ t in s..T, F t s ^ 2)) := by
      intro s hs
      have hsub : Set.Ioc 0 T ∩ Set.Ici s = Set.Icc s T := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
        exact ⟨fun ⟨⟨_, htT⟩, hst⟩ ↦ ⟨hst, htT⟩,
          fun ⟨hst, htT⟩ ↦ ⟨⟨hs.1.trans_le hst, htT⟩, hst⟩⟩
      have hslice : (∫⁻ t, G t s ^ (2 : ℝ) ∂μ) =
          ENNReal.ofReal (∫ t in s..T, F t s ^ 2) := by
        have h1 : ∀ t, G t s ^ (2 : ℝ) =
            Set.indicator (Set.Ici s) (fun t ↦ ENNReal.ofReal (F t s ^ 2)) t := by
          intro t
          by_cases hst : s ≤ t
          · simp only [G, hst, ↓reduceIte, Set.indicator_of_mem, Set.mem_Ici]
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
              ← ENNReal.ofReal_pow (hF_nonneg t s)]
          · simp [G, hst]
        simp_rw [h1]
        rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
          Set.inter_comm, hsub,
          ← ofReal_integral_eq_lintegral_ofReal (hF_sq s ⟨hs.1.le, hs.2⟩)
            (Eventually.of_forall fun _ ↦ sq_nonneg _),
          Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, intervalIntegral.integral_of_le hs.2]
      rw [hslice, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg
        (intervalIntegral.integral_nonneg hs.2 fun _ _ ↦ sq_nonneg _) (by norm_num)]
    rw [setLIntegral_congr_fun measurableSet_Ioc hinner,
      ← ofReal_integral_eq_lintegral_ofReal (hF_outer.mono_set Set.Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)]
  have hfin : (∫⁻ t, (∫⁻ s, G t s ∂μ) ^ (2 : ℝ) ∂μ) < ⊤ := by
    refine hmink.trans_lt ?_
    rw [hrhs_eq]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hmeas_lhs_ae : AEStronglyMeasurable (fun t ↦ (∫ s in Set.Ioc 0 t, F t s) ^ 2) μ := by
    have h1 : StronglyMeasurable (fun t ↦ ∫ s, Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
        (Function.uncurry F) (t, s) ∂μ) :=
      (hF_meas.indicator measurableSet_triangle).stronglyMeasurable.integral_prod_right'
    refine (h1.pow 2).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    dsimp only [Pi.pow_apply]
    congr 1
    have hsub : Set.Ioc 0 T ∩ Set.Iic t = Set.Ioc 0 t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      exact ⟨fun ⟨⟨h0, _⟩, hst⟩ ↦ ⟨h0, hst⟩, fun ⟨h0, hst⟩ ↦ ⟨⟨h0, hst.trans ht.2⟩, hst⟩⟩
    have h2 : ∀ s, Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (Function.uncurry F) (t, s) =
        Set.indicator (Set.Iic t) (fun s ↦ F t s) s := by
      intro s; by_cases hst : s ≤ t <;> simp [hst]
    simp_rw [h2]
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.inter_comm, hsub]
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ⟨hmeas_lhs_ae, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _),
    ENNReal.ofReal_pow (integral_nonneg fun s ↦ hF_nonneg t s),
    ← ENNReal.rpow_natCast, show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have hsub : Set.Ioc 0 T ∩ Set.Iic t = Set.Ioc 0 t := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
    exact ⟨fun ⟨⟨h0, _⟩, hst⟩ ↦ ⟨h0, hst⟩, fun ⟨h0, hst⟩ ↦ ⟨⟨h0, hst.trans ht.2⟩, hst⟩⟩
  have hG_eq : (∫⁻ s, G t s ∂μ) = ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (F t s) := by
    have h1 : ∀ s, G t s = Set.indicator (Set.Iic t) (fun s ↦ ENNReal.ofReal (F t s)) s := by
      intro s; by_cases hst : s ≤ t <;> simp [G, hst]
    simp_rw [h1]
    rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.inter_comm, hsub]
  rw [hG_eq]
  by_cases hint_t : IntegrableOn (fun s ↦ F t s) (Set.Ioc 0 t) volume
  · rw [ofReal_integral_eq_lintegral_ofReal hint_t (Eventually.of_forall fun s ↦ hF_nonneg t s)]
  · rw [integral_undef hint_t, ENNReal.ofReal_zero]
    exact zero_le

/-- Triangular $L^2_t$ Minkowski integral inequality:
$\left(\int_0^T \left(\int_0^t F(t, s)\,ds\right)^2 dt\right)^{1/2} \le
\int_0^T \left(\int_s^T F(t, s)^2\,dt\right)^{1/2} ds$. -/
theorem sqrt_integral_sq_integral_Ioc_le {T : ℝ} (hT : 0 ≤ T) {F : ℝ → ℝ → ℝ}
    (hF_nonneg : ∀ t s, 0 ≤ F t s)
    (hF_meas : Measurable (Function.uncurry F))
    (hF_sq : ∀ s ∈ Set.Icc 0 T, IntegrableOn (fun t ↦ F t s ^ 2) (Set.Icc s T) volume)
    (hF_outer : IntegrableOn (fun s ↦ Real.sqrt (∫ t in s..T, F t s ^ 2)) (Set.Icc 0 T) volume) :
    Real.sqrt (∫ t in (0 : ℝ)..T, (∫ s in Set.Ioc 0 t, F t s) ^ 2) ≤
      ∫ s in (0 : ℝ)..T, Real.sqrt (∫ t in s..T, F t s ^ 2) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  let G : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ if s ≤ t then ENNReal.ofReal (F t s) else 0
  have hG_meas : Measurable (Function.uncurry G) := by
    have h1 : Measurable (Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (F p.1 p.2))) :=
      (ENNReal.measurable_ofReal.comp hF_meas).indicator measurableSet_triangle
    have heq : Function.uncurry G = Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
        (fun p : ℝ × ℝ ↦ ENNReal.ofReal (F p.1 p.2)) := by
      ext ⟨t, s⟩; by_cases h : s ≤ t <;> simp [G, h]
    rwa [heq]
  have hmink := lintegral_sq_lintegral_le_sq_lintegral_rpow (T := T) hG_meas
  set R : ℝ := ∫ s in (0 : ℝ)..T, Real.sqrt (∫ t in s..T, F t s ^ 2)
  have hR_nonneg : 0 ≤ R :=
    intervalIntegral.integral_nonneg hT fun _ _ ↦ Real.sqrt_nonneg _
  have hrhs_eq :
      (∫⁻ s, (∫⁻ t, G t s ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ∂μ) = ENNReal.ofReal R := by
    have hinner : ∀ s ∈ Set.Ioc 0 T,
        (∫⁻ t, G t s ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) =
          ENNReal.ofReal (Real.sqrt (∫ t in s..T, F t s ^ 2)) := by
      intro s hs
      have hsub : Set.Ioc 0 T ∩ Set.Ici s = Set.Icc s T := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
        exact ⟨fun ⟨⟨_, htT⟩, hst⟩ ↦ ⟨hst, htT⟩,
          fun ⟨hst, htT⟩ ↦ ⟨⟨hs.1.trans_le hst, htT⟩, hst⟩⟩
      have hslice : (∫⁻ t, G t s ^ (2 : ℝ) ∂μ) =
          ENNReal.ofReal (∫ t in s..T, F t s ^ 2) := by
        have h1 : ∀ t, G t s ^ (2 : ℝ) =
            Set.indicator (Set.Ici s) (fun t ↦ ENNReal.ofReal (F t s ^ 2)) t := by
          intro t
          by_cases hst : s ≤ t
          · simp only [G, hst, ↓reduceIte, Set.indicator_of_mem, Set.mem_Ici]
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
              ← ENNReal.ofReal_pow (hF_nonneg t s)]
          · simp [G, hst]
        simp_rw [h1]
        rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
          Set.inter_comm, hsub,
          ← ofReal_integral_eq_lintegral_ofReal (hF_sq s ⟨hs.1.le, hs.2⟩)
            (Eventually.of_forall fun _ ↦ sq_nonneg _),
          Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, intervalIntegral.integral_of_le hs.2]
      rw [hslice, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg
        (intervalIntegral.integral_nonneg hs.2 fun _ _ ↦ sq_nonneg _) (by norm_num)]
    rw [setLIntegral_congr_fun measurableSet_Ioc hinner,
      ← ofReal_integral_eq_lintegral_ofReal (hF_outer.mono_set Set.Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _),
      ← intervalIntegral.integral_of_le hT]
  have hlhs_int : Integrable (fun t ↦ (∫ s in Set.Ioc 0 t, F t s) ^ 2) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      (intervalIntegrable_sq_integral_Ioc hT hF_nonneg hF_meas hF_sq hF_outer)
  have hlhs_le : ENNReal.ofReal (∫ t in (0 : ℝ)..T, (∫ s in Set.Ioc 0 t, F t s) ^ 2) ≤
      ENNReal.ofReal (R ^ 2) := by
    rw [intervalIntegral.integral_of_le hT,
      ofReal_integral_eq_lintegral_ofReal hlhs_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    have hpt : (∫⁻ t, ENNReal.ofReal ((∫ s in Set.Ioc 0 t, F t s) ^ 2) ∂μ) ≤
        ∫⁻ t, (∫⁻ s, G t s ∂μ) ^ (2 : ℝ) ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [ENNReal.ofReal_pow (integral_nonneg fun s ↦ hF_nonneg t s),
        ← ENNReal.rpow_natCast, show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num]
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      have hsub : Set.Ioc 0 T ∩ Set.Iic t = Set.Ioc 0 t := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
        exact ⟨fun ⟨⟨h0, _⟩, hst⟩ ↦ ⟨h0, hst⟩, fun ⟨h0, hst⟩ ↦ ⟨⟨h0, hst.trans ht.2⟩, hst⟩⟩
      have hG_eq : (∫⁻ s, G t s ∂μ) = ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (F t s) := by
        have h1 : ∀ s, G t s = Set.indicator (Set.Iic t) (fun s ↦ ENNReal.ofReal (F t s)) s := by
          intro s; by_cases hst : s ≤ t <;> simp [G, hst]
        simp_rw [h1]
        rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
          Set.inter_comm, hsub]
      rw [hG_eq]
      by_cases hint_t : IntegrableOn (fun s ↦ F t s) (Set.Ioc 0 t) volume
      · rw [ofReal_integral_eq_lintegral_ofReal hint_t (Eventually.of_forall fun s ↦ hF_nonneg t s)]
      · rw [integral_undef hint_t, ENNReal.ofReal_zero]; exact zero_le
    refine hpt.trans (hmink.trans_eq ?_)
    rw [hrhs_eq, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      ← ENNReal.ofReal_pow hR_nonneg]
  have hsq_le : (∫ t in (0 : ℝ)..T, (∫ s in Set.Ioc 0 t, F t s) ^ 2) ≤ R ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg R)).mp hlhs_le
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq hR_nonneg)

/-! ### 4. Bochner Integral Triangle Inequality for `stripPairLinfty` -/

private lemma linear_comb_le_sqrt_sq {p q a b : ℝ} (hpq : p ^ 2 + q ^ 2 ≤ 1) :
    p * a + q * b ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  have h1 : (p * a + q * b) ^ 2 ≤ (p ^ 2 + q ^ 2) * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (p * b - q * a)]
  have h2 : (p ^ 2 + q ^ 2) * (a ^ 2 + b ^ 2) ≤ a ^ 2 + b ^ 2 := by
    nlinarith [add_nonneg (sq_nonneg a) (sq_nonneg b)]
  have h3 : (p * a + q * b) ^ 2 ≤ Real.sqrt (a ^ 2 + b ^ 2) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; linarith
  exact (abs_le_of_sq_le_sq' (by nlinarith) (Real.sqrt_nonneg _)).2

private lemma sqrt_sq_le_of_forall_rat_unit_disk {a b M : ℝ} (hM : 0 ≤ M)
    (h : ∀ p q : ℚ, (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≤ 1 → (p : ℝ) * a + (q : ℝ) * b ≤ M) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ M := by
  set r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg (a ^ 2 + b ^ 2)
  rcases hr_nonneg.eq_or_lt with hr0 | hr_pos
  · exact hr0 ▸ hM
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- Choose `δ ∈ (0, 1)` small enough that `δ * r ≤ ε / 2`.
  set δ : ℝ := min (1 / 2) (ε / (2 * r))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδr : δ * r ≤ ε / 2 := by
    have h1 : δ ≤ ε / (2 * r) := min_le_right _ _
    calc δ * r ≤ (ε / (2 * r)) * r := mul_le_mul_of_nonneg_right h1 hr_pos.le
      _ = ε / 2 := by field_simp
  set x₀ : ℝ := (1 - δ) * (a / r)
  set y₀ : ℝ := (1 - δ) * (b / r)
  have hnorm_lt : x₀ ^ 2 + y₀ ^ 2 < 1 := by
    have hr2 : a ^ 2 + b ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have hxy : x₀ ^ 2 + y₀ ^ 2 = (1 - δ) ^ 2 := by
      have : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, hr2, div_self (pow_ne_zero 2 hr_pos.ne')]
      calc x₀ ^ 2 + y₀ ^ 2 = (1 - δ) ^ 2 * ((a / r) ^ 2 + (b / r) ^ 2) := by ring
        _ = (1 - δ) ^ 2 := by rw [this, mul_one]
    rw [hxy]
    nlinarith
  -- Choose `η > 0` small enough that rational approximations within `η` stay inside the unit disk
  -- and change `p * a + q * b` by at most `ε / 2`.
  have hcont_disk : Continuous (fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2) := by fun_prop
  have hcont_lin : Continuous (fun z : ℝ × ℝ ↦ z.1 * a + z.2 * b) := by fun_prop
  have hopen1 : IsOpen {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1} :=
    isOpen_lt hcont_disk continuous_const
  have hopen2 : IsOpen {z : ℝ × ℝ | (x₀ * a + y₀ * b) - ε / 2 < z.1 * a + z.2 * b} :=
    isOpen_lt continuous_const hcont_lin
  have hmem : (x₀, y₀) ∈ {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1} ∩
      {z : ℝ × ℝ | (x₀ * a + y₀ * b) - ε / 2 < z.1 * a + z.2 * b} :=
    ⟨hnorm_lt, by change (x₀ * a + y₀ * b) - ε / 2 < x₀ * a + y₀ * b; linarith⟩
  have hdense : DenseRange (fun pq : ℚ × ℚ ↦ ((pq.1 : ℝ), (pq.2 : ℝ))) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  obtain ⟨⟨p, q⟩, hpq1, hpq2⟩ := hdense.exists_mem_open (hopen1.inter hopen2) ⟨(x₀, y₀), hmem⟩
  change (p : ℝ) ^ 2 + (q : ℝ) ^ 2 < 1 at hpq1
  change (x₀ * a + y₀ * b) - ε / 2 < (p : ℝ) * a + (q : ℝ) * b at hpq2
  have hbound : (p : ℝ) * a + (q : ℝ) * b ≤ M := h p q (le_of_lt hpq1)
  have hlin0 : x₀ * a + y₀ * b = (1 - δ) * r := by
    have hr2 : a ^ 2 + b ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
    calc x₀ * a + y₀ * b = (1 - δ) * ((a ^ 2 + b ^ 2) / r) := by ring
      _ = (1 - δ) * (r ^ 2 / r) := by rw [hr2]
      _ = (1 - δ) * r := by rw [sq, mul_div_cancel_right₀ r hr_pos.ne']
  linarith

private lemma ae_le_of_setIntegral_le {w : StripL2} {M : ℝ}
    (h : ∀ E : Set PeriodicStrip, MeasurableSet E → volume E ≠ ⊤ →
      ∫ z in E, w z ≤ M * (volume E).toReal) :
    ∀ᵐ z ∂(volume : Measure PeriodicStrip), w z ≤ M := by
  let wf : PeriodicStrip → ℝ := (Lp.aestronglyMeasurable w).mk w
  have hwf_meas : Measurable wf := (Lp.aestronglyMeasurable w).stronglyMeasurable_mk.measurable
  have hwf_ae : w =ᵐ[volume] wf := (Lp.aestronglyMeasurable w).ae_eq_mk
  suffices h' : ∀ᵐ z ∂(volume : Measure PeriodicStrip), wf z ≤ M by
    filter_upwards [hwf_ae, h'] with z hz1 hz2
    rwa [hz1]
  have hstep (n : ℕ) : volume {z : PeriodicStrip | M + ((n : ℝ) + 1)⁻¹ < wf z} = 0 := by
    set A : Set PeriodicStrip := {z : PeriodicStrip | M + ((n : ℝ) + 1)⁻¹ < wf z}
    have hA_meas : MeasurableSet A := measurableSet_lt measurable_const hwf_meas
    have hA_eq : A = ⋃ k : ℕ, A ∩ spanningSets (volume : Measure PeriodicStrip) k := by
      rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
    rw [hA_eq, measure_iUnion_null_iff]
    intro k
    let E : Set PeriodicStrip := A ∩ spanningSets (volume : Measure PeriodicStrip) k
    have hE_meas : MeasurableSet E := hA_meas.inter (measurableSet_spanningSets volume k)
    have hE_lt : volume E < ⊤ :=
      (measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top volume k)
    -- Use `IntegrableOn` from `MemLp w 2` on finite-measure set `E`.
    have hE_int_wf : IntegrableOn wf E volume := by
      have : IsFiniteMeasure (volume.restrict E) := ⟨by simpa [Measure.restrict_apply_univ]⟩
      exact ((Lp.memLp w).restrict E |>.mono_exponent (by norm_num)).integrable le_rfl
        |>.congr hwf_ae.restrict
    have hlow : (M + ((n : ℝ) + 1)⁻¹) * (volume E).toReal ≤ ∫ z in E, wf z := by
      calc (M + ((n : ℝ) + 1)⁻¹) * (volume E).toReal
          = ∫ _ in E, (M + ((n : ℝ) + 1)⁻¹) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
        _ ≤ ∫ z in E, wf z := by
              refine setIntegral_mono_on (integrableOn_const hE_lt.ne) hE_int_wf hE_meas ?_
              intro z hz
              exact le_of_lt hz.1
    have hhigh : ∫ z in E, wf z ≤ M * (volume E).toReal := by
      rw [← setIntegral_congr_ae hE_meas (hwf_ae.mono fun z hz _ ↦ hz)]
      exact h E hE_meas hE_lt.ne
    have hinv_pos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    have hzero : (volume E).toReal = 0 := by
      nlinarith [ENNReal.toReal_nonneg (a := volume E)]
    exact (ENNReal.toReal_eq_zero_iff (volume E)).mp hzero |>.resolve_right hE_lt.ne
  have hnull : volume {z : PeriodicStrip | M < wf z} = 0 := by
    have hsub : {z : PeriodicStrip | M < wf z} ⊆
        ⋃ n : ℕ, {z : PeriodicStrip | M + ((n : ℝ) + 1)⁻¹ < wf z} := by
      intro z hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      change M + ((n : ℝ) + 1)⁻¹ < wf z
      rw [one_div] at hn
      linarith
    exact measure_mono_null hsub (measure_iUnion_null hstep)
  rw [ae_iff]
  simpa only [not_le] using hnull

private lemma inner_indicatorConstLp_eq_setIntegral (E : Set PeriodicStrip)
    (hE : MeasurableSet E) (hE_lt : volume E ≠ ⊤) (f : StripL2) :
    @inner ℝ StripL2 _ (indicatorConstLp 2 hE hE_lt (1 : ℝ)) f = ∫ z in E, f z := by
  rw [L2.inner_def]
  have h1 : (fun z : PeriodicStrip ↦
      @inner ℝ ℝ _ (indicatorConstLp 2 hE hE_lt (1 : ℝ) z) (f z)) =ᵐ[volume]
      Set.indicator E (fun z ↦ f z) := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure PeriodicStrip))
      (hs := hE) (hμs := hE_lt) (c := (1 : ℝ))] with z hz
    rw [hz]
    by_cases hzm : z ∈ E <;> simp [hzm]
  rw [integral_congr_ae h1, integral_indicator hE]

/-- Bochner-integral triangle inequality for `stripPairLinfty` under general `IntegrableOn`
hypotheses on `u₁, u₂ : ℝ → StripL2`. -/
theorem stripPairLinfty_integral_Ioc_le_of_integrableOn {t : ℝ}
    {u₁ u₂ : ℝ → StripL2}
    (hu₁ : IntegrableOn u₁ (Set.Ioc 0 t) volume)
    (hu₂ : IntegrableOn u₂ (Set.Ioc 0 t) volume)
    (hint : IntegrableOn (fun s ↦ (stripPairLinfty (u₁ s) (u₂ s)).toReal)
      (Set.Ioc 0 t) volume)
    (hfin : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)), stripPairLinfty (u₁ s) (u₂ s) ≠ ⊤) :
    stripPairLinfty (∫ s in Set.Ioc 0 t, u₁ s) (∫ s in Set.Ioc 0 t, u₂ s) ≤
      ENNReal.ofReal (∫ s in Set.Ioc 0 t, (stripPairLinfty (u₁ s) (u₂ s)).toReal) := by
  set U₁ : StripL2 := ∫ s in Set.Ioc 0 t, u₁ s
  set U₂ : StripL2 := ∫ s in Set.Ioc 0 t, u₂ s
  set M : ℝ := ∫ s in Set.Ioc 0 t, (stripPairLinfty (u₁ s) (u₂ s)).toReal
  have hM_nonneg : 0 ≤ M := integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
  have hpair_meas : AEStronglyMeasurable
      (fun z : PeriodicStrip ↦ Real.sqrt (U₁ z ^ 2 + U₂ z ^ 2)) volume :=
    Continuous.comp_aestronglyMeasurable
      (g := fun q : ℝ × ℝ ↦ Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) (by fun_prop)
      ((Lp.aestronglyMeasurable U₁).prodMk (Lp.aestronglyMeasurable U₂))
  rw [stripPairLinfty_def, eLpNorm_exponent_top hpair_meas]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
  -- Show for each rational unit-disk pair `(p, q)` that `p * U₁ z + q * U₂ z ≤ M` a.e.
  have hrat : ∀ p q : ℚ, (p : ℝ) ^ 2 + (q : ℝ) ^ 2 ≤ 1 →
      ∀ᵐ z ∂(volume : Measure PeriodicStrip), (p : ℝ) * U₁ z + (q : ℝ) * U₂ z ≤ M := by
    intro p q hpq
    let W : StripL2 := (p : ℝ) • U₁ + (q : ℝ) • U₂
    have hW_ae : ∀ᵐ z ∂(volume : Measure PeriodicStrip),
        W z = (p : ℝ) * U₁ z + (q : ℝ) * U₂ z := by
      filter_upwards [Lp.coeFn_add ((p : ℝ) • U₁) ((q : ℝ) • U₂),
        Lp.coeFn_smul (p : ℝ) U₁, Lp.coeFn_smul (q : ℝ) U₂] with z hadd hsm1 hsm2
      change ((p : ℝ) • U₁ + (q : ℝ) • U₂) z = (p : ℝ) * U₁ z + (q : ℝ) * U₂ z
      rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    suffices hW_le : ∀ᵐ z ∂(volume : Measure PeriodicStrip), W z ≤ M by
      filter_upwards [hW_ae, hW_le] with z h1 h2; linarith
    refine ae_le_of_setIntegral_le fun E hE hE_lt ↦ ?_
    let L : StripL2 →L[ℝ] ℝ := innerSL ℝ (indicatorConstLp 2 hE hE_lt (1 : ℝ))
    have hL_apply (f : StripL2) : L f = ∫ z in E, f z :=
      inner_indicatorConstLp_eq_setIntegral E hE hE_lt f
    rw [← hL_apply W]
    have hLW : L W = ∫ s in Set.Ioc 0 t,
        ((p : ℝ) * L (u₁ s) + (q : ℝ) * L (u₂ s)) := by
      have h1 : L U₁ = ∫ s in Set.Ioc 0 t, L (u₁ s) :=
        (L.integral_comp_comm hu₁).symm
      have h2 : L U₂ = ∫ s in Set.Ioc 0 t, L (u₂ s) :=
        (L.integral_comp_comm hu₂).symm
      have hi1 : IntegrableOn (fun s ↦ (p : ℝ) * L (u₁ s)) (Set.Ioc 0 t) volume :=
        (L.integrable_comp hu₁).const_mul (p : ℝ)
      have hi2 : IntegrableOn (fun s ↦ (q : ℝ) * L (u₂ s)) (Set.Ioc 0 t) volume :=
        (L.integrable_comp hu₂).const_mul (q : ℝ)
      simp only [W, map_add, map_smul, smul_eq_mul, h1, h2,
        ← integral_const_mul, integral_add hi1 hi2]
    rw [hLW, ← integral_mul_const]
    have hi_lhs : IntegrableOn (fun s ↦ (p : ℝ) * L (u₁ s) + (q : ℝ) * L (u₂ s))
        (Set.Ioc 0 t) volume :=
      ((L.integrable_comp hu₁).const_mul (p : ℝ)).add ((L.integrable_comp hu₂).const_mul (q : ℝ))
    refine integral_mono_ae hi_lhs (hint.mul_const _) ?_
    filter_upwards [hfin] with s hs_fin
    have : IsFiniteMeasure (volume.restrict E) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hE_lt.lt_top⟩
    have hslice_eq : (p : ℝ) * L (u₁ s) + (q : ℝ) * L (u₂ s) =
        ∫ z in E, ((p : ℝ) * u₁ s z + (q : ℝ) * u₂ s z) := by
      have hi1 : IntegrableOn (fun z ↦ (p : ℝ) * u₁ s z) E volume :=
        (((Lp.memLp (u₁ s)).restrict E |>.mono_exponent (by norm_num)).integrable
          le_rfl).const_mul _
      have hi2 : IntegrableOn (fun z ↦ (q : ℝ) * u₂ s z) E volume :=
        (((Lp.memLp (u₂ s)).restrict E |>.mono_exponent (by norm_num)).integrable
          le_rfl).const_mul _
      rw [hL_apply, hL_apply, ← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
    rw [hslice_eq]
    have hi_comb : IntegrableOn (fun z ↦ (p : ℝ) * u₁ s z + (q : ℝ) * u₂ s z) E volume :=
      ((((Lp.memLp (u₁ s)).restrict E |>.mono_exponent (by norm_num)).integrable le_rfl).const_mul
        _).add
      ((((Lp.memLp (u₂ s)).restrict E |>.mono_exponent (by norm_num)).integrable le_rfl).const_mul
        _)
    have hconst_int : IntegrableOn
        (fun _ : PeriodicStrip ↦ (stripPairLinfty (u₁ s) (u₂ s)).toReal) E volume :=
      integrableOn_const hE_lt
    calc ∫ z in E, ((p : ℝ) * u₁ s z + (q : ℝ) * u₂ s z)
        ≤ ∫ _ in E, (stripPairLinfty (u₁ s) (u₂ s)).toReal := by
          refine integral_mono_ae hi_comb hconst_int ?_
          have hm_s : AEStronglyMeasurable
              (fun z : PeriodicStrip ↦ Real.sqrt (u₁ s z ^ 2 + u₂ s z ^ 2)) volume :=
            Continuous.comp_aestronglyMeasurable
              (g := fun q : ℝ × ℝ ↦ Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) (by fun_prop)
              ((Lp.aestronglyMeasurable (u₁ s)).prodMk (Lp.aestronglyMeasurable (u₂ s)))
          have hae_s : ∀ᵐ z ∂(volume : Measure PeriodicStrip),
              ‖Real.sqrt (u₁ s z ^ 2 + u₂ s z ^ 2)‖ₑ ≤ stripPairLinfty (u₁ s) (u₂ s) := by
            rw [stripPairLinfty_def, eLpNorm_exponent_top hm_s]
            exact ae_le_eLpNormEssSup
          filter_upwards [ae_restrict_of_ae hae_s] with z hz
          have hsq_le : Real.sqrt (u₁ s z ^ 2 + u₂ s z ^ 2) ≤
              (stripPairLinfty (u₁ s) (u₂ s)).toReal := by
            rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hz
            exact (ENNReal.ofReal_le_iff_le_toReal hs_fin).mp hz
          exact (linear_comb_le_sqrt_sq hpq).trans hsq_le
      _ = (stripPairLinfty (u₁ s) (u₂ s)).toReal * (volume E).toReal := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
  have hall : ∀ᵐ z ∂(volume : Measure PeriodicStrip),
      ∀ pq : ℚ × ℚ, (pq.1 : ℝ) ^ 2 + (pq.2 : ℝ) ^ 2 ≤ 1 →
        (pq.1 : ℝ) * U₁ z + (pq.2 : ℝ) * U₂ z ≤ M := by
    rw [ae_all_iff]
    intro pq
    by_cases hpq : (pq.1 : ℝ) ^ 2 + (pq.2 : ℝ) ^ 2 ≤ 1
    · filter_upwards [hrat pq.1 pq.2 hpq] with z hz _
      exact hz
    · exact Eventually.of_forall fun _ h ↦ absurd h hpq
  filter_upwards [hall] with z hz
  rw [← ofReal_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (sqrt_sq_le_of_forall_rat_unit_disk hM_nonneg fun p q hpq ↦ hz (p, q) hpq)

/-- Bochner-integral triangle inequality for `stripPairLinfty` on continuous `StripL2`-valued
integrands `u₁, u₂ : ℝ → StripL2`. -/
theorem stripPairLinfty_integral_Ioc_le {t : ℝ}
    {u₁ u₂ : ℝ → StripL2}
    (hu₁ : ContinuousOn u₁ (Set.Icc 0 t)) (hu₂ : ContinuousOn u₂ (Set.Icc 0 t))
    (hint : IntegrableOn (fun s ↦ (stripPairLinfty (u₁ s) (u₂ s)).toReal)
      (Set.Ioc 0 t) volume)
    (hfin : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 t)), stripPairLinfty (u₁ s) (u₂ s) ≠ ⊤) :
    stripPairLinfty (∫ s in Set.Ioc 0 t, u₁ s) (∫ s in Set.Ioc 0 t, u₂ s) ≤
      ENNReal.ofReal (∫ s in Set.Ioc 0 t, (stripPairLinfty (u₁ s) (u₂ s)).toReal) :=
  stripPairLinfty_integral_Ioc_le_of_integrableOn
    (hu₁.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (hu₂.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    hint hfin

end Papers.arxiv_2108_11602
