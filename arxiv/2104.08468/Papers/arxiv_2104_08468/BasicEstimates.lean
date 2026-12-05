module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruy Coimbra Charao, Alessandra Piske, Ryo
   Ikehata, "A dissipative logarithmic-Laplacian type of plate equation: Asymptotic profile and
   decay rates", arXiv:2104.08468, https://arxiv.org/abs/2104.08468, DOI:
   https://doi.org/10.3934/dcds.2021189. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.SphericalZonal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Basic Radial Integral and Exponential Estimates for the Logarithmic-Laplacian Plate Equation

Foundational scalar inequalities, frequency-zone radial integrals, and Euclidean polar-coordinate
reduction formulas used in the energy decay and asymptotic profile analysis of the dissipative
logarithmic-Laplacian plate equation (`arXiv:2104.08468`).

## Main declarations

- **Low-frequency radial integral (`[0, 1]`)**:
  `lowFreqIntegral`, `lowFreqIntegral_def`, `lowFreqIntegral_eq_integral_Ioo`,
  `lowFreqIntegral_zero_right`, `lowFreqIntegral_nonneg`,
  `integrableOn_lowFreqIntegrand_Ioo`, `integrableOn_lowFreqIntegrand_Icc`,
  `setIntegral_Icc_le_lowFreqIntegral`, `exists_lowFreqIntegral_le`,
  `exists_lowFreqIntegral_le_of_nonneg`, `exists_lowFreqIntegral_asymp`.
- **High-frequency radial integral (`[1, ∞)`)**:
  `highFreqIntegral`, `highFreqIntegral_def`, `highFreqIntegral_eq_integral_Ioi`,
  `highFreqIntegral_nonneg`, `integrableOn_highFreqIntegrand_Ioi`,
  `integrableOn_highFreqIntegrand_Ici`, `exists_highFreqIntegral_asymp`.
- **Middle-frequency radial integral (`[η, 1]`)**:
  `integrableOn_midFreqIntegrand_Icc`, `exists_midFreqIntegral_le`.
- **Shifted-logarithm exponential-power bounds**:
  `rpow_mul_exp_neg_le`, `rpow_mul_exp_shiftedLog_le`,
  `exists_rpow_mul_exp_shiftedLog_le`, `rpow_mul_exp_shiftedLog_le_of_mem_Icc`,
  `exists_rpow_mul_exp_shiftedLog_le_of_mem_Icc`.
- **Hyperbolic sine bounds**:
  `sinh_le_mul_exp`, `sinh_div_le_exp`, `exists_sinh_div_le_exp`.
- **Euclidean radial integration (`EuclideanSpace ℝ (Fin n)`, using
  `MvPolynomial.sphereSurfaceArea`)**:
  `integrable_radial_iff`, `integrable_radial_rpow_iff`, `integral_radial`, `integral_radial_rpow`,
  `integrableOn_radial_norm_le_iff`, `integrableOn_radial_norm_le_rpow_iff`,
  `setIntegral_radial_norm_le`, `setIntegral_radial_norm_le_rpow`,
  `integrableOn_radial_norm_Icc_iff`, `integrableOn_radial_norm_Icc_rpow_iff`,
  `setIntegral_radial_norm_Icc`, `setIntegral_radial_norm_Icc_rpow`,
  `integrableOn_radial_norm_ge_iff`, `integrableOn_radial_norm_ge_rpow_iff`,
  `setIntegral_radial_norm_ge`, `setIntegral_radial_norm_ge_rpow`.

## Source correspondence

- `main.tex` (`arXiv:2104.08468`):
  - Unit-sphere surface area notation $\omega_n$ (Section 1, line 284):
    `MvPolynomial.sphereSurfaceArea` and polar-coordinate reduction theorems on
    `EuclideanSpace ℝ (Fin n)`.
  - Low-frequency integral $I_p(t)$ and Lemma 2.1 (``, lines 298–306):
    `lowFreqIntegral`, `exists_lowFreqIntegral_asymp`, `exists_lowFreqIntegral_le`, and
    `exists_lowFreqIntegral_le_of_nonneg`.
  - High-frequency integral $J_p(t)$ and Lemma 2.2 (``, lines 310–318):
    `highFreqIntegral` and `exists_highFreqIntegral_asymp`.
  - Middle-frequency estimate Lemma 2.3 (``, lines 321–323):
    `exists_midFreqIntegral_le`.
  - Shifted-logarithm exponential-power estimate Lemma 2.4 (``,
    lines 332–345): `rpow_mul_exp_neg_le`, `rpow_mul_exp_shiftedLog_le`,
    `exists_rpow_mul_exp_shiftedLog_le`, `rpow_mul_exp_shiftedLog_le_of_mem_Icc`, and
    `exists_rpow_mul_exp_shiftedLog_le_of_mem_Icc`.
  - Hyperbolic sine estimate Lemma 2.5 (``, lines 347–351):
    `sinh_le_mul_exp`, `sinh_div_le_exp`, and `exists_sinh_div_le_exp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal

namespace Papers.arxiv_2104_08468

/-! ### Low-frequency radial integral on `[0, 1]` -/

/-- The low-frequency radial integral $\int_0^1 (1 + r^2)^{-t} r^p \, \mathrm{d}r$. -/
def lowFreqIntegral (p t : ℝ) : ℝ :=
  ∫ r in Set.Icc (0 : ℝ) 1, (1 + r ^ 2) ^ (-t) * r ^ p

/-- Definitional unfolding of `lowFreqIntegral` as an integral over `Set.Icc 0 1`. -/
theorem lowFreqIntegral_def (p t : ℝ) :
    lowFreqIntegral p t = ∫ r in Set.Icc (0 : ℝ) 1, (1 + r ^ 2) ^ (-t) * r ^ p :=
  rfl

/-- `lowFreqIntegral` agrees with the corresponding integral over the open unit interval
`Set.Ioo 0 1`. -/
theorem lowFreqIntegral_eq_integral_Ioo (p t : ℝ) :
    lowFreqIntegral p t = ∫ r in Set.Ioo (0 : ℝ) 1, (1 + r ^ 2) ^ (-t) * r ^ p := by
  rw [lowFreqIntegral_def, integral_Icc_eq_integral_Ioo]

/-- At `t = 0`, `lowFreqIntegral p 0` evaluates to `1 / (p + 1)` whenever `-1 < p`. -/
@[simp, grind =]
theorem lowFreqIntegral_zero_right {p : ℝ} (hp : -1 < p) :
    lowFreqIntegral p 0 = 1 / (p + 1) := by
  have hp1 : p + 1 ≠ 0 := by linarith
  rw [lowFreqIntegral_def, integral_Icc_eq_integral_Ioc]
  simp only [neg_zero, Real.rpow_zero, one_mul]
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hp),
    Real.one_rpow, Real.zero_rpow hp1, sub_zero]

/-- `lowFreqIntegral p t` is nonnegative for all real parameters `p` and `t`. -/
theorem lowFreqIntegral_nonneg (p t : ℝ) : 0 ≤ lowFreqIntegral p t := by
  rw [lowFreqIntegral_def]
  refine setIntegral_nonneg measurableSet_Icc fun r hr ↦ ?_
  have h1 : 0 ≤ (1 + r ^ 2) ^ (-t) := by positivity
  have h2 : 0 ≤ r ^ p := Real.rpow_nonneg hr.1 p
  exact mul_nonneg h1 h2

/-- For `-1 < p` and every `t : ℝ`, the low-frequency radial integrand
`r ↦ (1 + r ^ 2) ^ (-t) * r ^ p` is integrable on `Set.Ioo 0 1`. -/
theorem integrableOn_lowFreqIntegrand_Ioo {p : ℝ} (hp : -1 < p) (t : ℝ) :
    IntegrableOn (fun r : ℝ ↦ (1 + r ^ 2) ^ (-t) * r ^ p) (Set.Ioo 0 1) := by
  have hrpow : IntegrableOn (fun r : ℝ ↦ r ^ p) (Set.Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 hp
  have hcont : ContinuousOn (fun r : ℝ ↦ (1 + r ^ 2) ^ (-t)) (Set.Icc 0 1) := by
    refine ContinuousOn.rpow_const ?_ fun r _ ↦ Or.inl (by positivity)
    fun_prop
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ (1 + r ^ 2) ^ (-t) * r ^ p)
      (volume.restrict (Set.Ioo 0 1)) := by
    refine ((hcont.mono Ioo_subset_Icc_self).mul ?_).aestronglyMeasurable measurableSet_Ioo
    exact ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl hr.1.ne'
  refine (hrpow.const_mul M).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.1.le p)]
  exact mul_le_mul_of_nonneg_right (hM r (Ioo_subset_Icc_self hr)) (Real.rpow_nonneg hr.1.le p)

/-- For `-1 < p` and every `t : ℝ`, the low-frequency radial integrand
`r ↦ (1 + r ^ 2) ^ (-t) * r ^ p` is integrable on `Set.Icc 0 1`. -/
theorem integrableOn_lowFreqIntegrand_Icc {p : ℝ} (hp : -1 < p) (t : ℝ) :
    IntegrableOn (fun r : ℝ ↦ (1 + r ^ 2) ^ (-t) * r ^ p) (Set.Icc 0 1) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioo]
  exact integrableOn_lowFreqIntegrand_Ioo hp t

/-- Integrating `(1 + r ^ 2) ^ (-t) * r ^ p` over any subinterval `Set.Icc 0 δ` with `δ ≤ 1`
is bounded above by `lowFreqIntegral p t` when `-1 < p`. -/
theorem setIntegral_Icc_le_lowFreqIntegral {p δ : ℝ} (hp : -1 < p) (hδ : δ ≤ 1) (t : ℝ) :
    (∫ r in Set.Icc 0 δ, (1 + r ^ 2) ^ (-t) * r ^ p) ≤ lowFreqIntegral p t := by
  rw [lowFreqIntegral_def]
  refine setIntegral_mono_set (integrableOn_lowFreqIntegrand_Icc hp t) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hr.1 p)
  · exact Eventually.of_forall fun r hr ↦ ⟨hr.1, hr.2.trans hδ⟩

private lemma exp_log_two_mul_le_one_add {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    Real.exp (Real.log 2 * u) ≤ 1 + u := by
  have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (Real.log 2))
    (sub_nonneg.2 hu₁) hu₀ (sub_add_cancel 1 u)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    Real.exp_log zero_lt_two] at hconv
  calc
    Real.exp (Real.log 2 * u) = Real.exp (u * Real.log 2) := by rw [mul_comm]
    _ ≤ 1 - u + u * 2 := hconv
    _ = 1 + u := by ring

private lemma lowFreqIntegral_le_explicit {p t : ℝ} (hp : -1 < p) (ht : 0 < t) :
    lowFreqIntegral p t ≤
      ((Real.log 2) ^ (-(p + 1) / 2) * (1 / 2) * Real.Gamma ((p + 1) / 2)) *
        t ^ (-(p + 1) / 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set b : ℝ := Real.log 2 * t
  have hb : 0 < b := mul_pos hlog2 ht
  have hint_dom : IntegrableOn (fun r : ℝ ↦ r ^ p * Real.exp (-b * r ^ (2 : ℝ))) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow hp two_pos hb
  have hpw : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      (1 + r ^ 2) ^ (-t) * r ^ p ≤ r ^ p * Real.exp (-b * r ^ (2 : ℝ)) := by
    intro r hr
    have hr2_le : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
    have hexp : Real.exp (Real.log 2 * r ^ 2) ≤ 1 + r ^ 2 :=
      exp_log_two_mul_le_one_add (sq_nonneg r) hr2_le
    have hlog : Real.log 2 * r ^ 2 ≤ Real.log (1 + r ^ 2) :=
      (Real.le_log_iff_exp_le (by positivity)).2 hexp
    have hbase : (1 + r ^ 2) ^ (-t) ≤ Real.exp (-b * r ^ (2 : ℝ)) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.rpow_two]
      refine Real.exp_le_exp.2 ?_
      have hmul : Real.log (1 + r ^ 2) * (-t) ≤ (Real.log 2 * r ^ 2) * (-t) :=
        mul_le_mul_of_nonpos_right hlog (neg_nonpos.2 ht.le)
      linarith [show (Real.log 2 * r ^ 2) * (-t) = -b * r ^ 2 by ring]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hbase (Real.rpow_nonneg hr.1.le p)
  calc
    lowFreqIntegral p t = ∫ r in Set.Ioo (0 : ℝ) 1, (1 + r ^ 2) ^ (-t) * r ^ p :=
      lowFreqIntegral_eq_integral_Ioo p t
    _ ≤ ∫ r in Set.Ioo (0 : ℝ) 1, r ^ p * Real.exp (-b * r ^ (2 : ℝ)) := by
      refine setIntegral_mono_on (integrableOn_lowFreqIntegrand_Ioo hp t)
        (hint_dom.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo hpw
    _ ≤ ∫ r in Set.Ioi (0 : ℝ), r ^ p * Real.exp (-b * r ^ (2 : ℝ)) := by
      refine setIntegral_mono_set hint_dom ?_ (Eventually.of_forall fun r hr ↦ hr.1)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (Real.rpow_nonneg hr.le p) (Real.exp_pos _).le
    _ = b ^ (-(p + 1) / 2) * (1 / 2) * Real.Gamma ((p + 1) / 2) :=
      integral_rpow_mul_exp_neg_mul_rpow two_pos hp hb
    _ = ((Real.log 2) ^ (-(p + 1) / 2) * (1 / 2) * Real.Gamma ((p + 1) / 2)) *
          t ^ (-(p + 1) / 2) := by
      rw [show b = Real.log 2 * t from rfl, Real.mul_rpow hlog2.le ht.le]
      ring

private lemma lowFreqIntegral_ge_explicit {p t : ℝ} (hp : -1 < p) (ht : 1 ≤ t) :
    (Real.exp (-1) / (p + 1)) * t ^ (-(p + 1) / 2) ≤ lowFreqIntegral p t := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hp1 : 0 < p + 1 := by linarith
  set δ : ℝ := t ^ (-1 / 2 : ℝ)
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos ht0 _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by norm_num)
  have hδ_sq : δ ^ 2 = t⁻¹ := by
    rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul ht0.le]
    norm_num
    exact Real.rpow_neg_one t
  have hsub : Set.Ioo (0 : ℝ) δ ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun r hr ↦ ⟨hr.1, hr.2.trans_le hδ1⟩
  have hlow_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-1) * r ^ p) (Set.Ioo 0 δ) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ0).2 hp).const_mul (Real.exp (-1))
  have hpw : ∀ r ∈ Set.Ioo (0 : ℝ) δ,
      Real.exp (-1) * r ^ p ≤ (1 + r ^ 2) ^ (-t) * r ^ p := by
    intro r hr
    have hr_sq : r ^ 2 ≤ t⁻¹ := by
      calc
        r ^ 2 ≤ δ ^ 2 := sq_le_sq' (by linarith [hr.1, hδ0]) hr.2.le
        _ = t⁻¹ := hδ_sq
    have hlog : Real.log (1 + r ^ 2) ≤ t⁻¹ := by
      have h1 : 1 + r ^ 2 ≤ Real.exp (r ^ 2) := by
        linarith [Real.add_one_le_exp (r ^ 2)]
      exact ((Real.log_le_iff_le_exp (by positivity)).2 h1).trans hr_sq
    have hbase : Real.exp (-1) ≤ (1 + r ^ 2) ^ (-t) := by
      rw [Real.rpow_def_of_pos (by positivity)]
      refine Real.exp_le_exp.2 ?_
      have hmul : t⁻¹ * (-t) ≤ Real.log (1 + r ^ 2) * (-t) :=
        mul_le_mul_of_nonpos_right hlog (neg_nonpos.2 ht0.le)
      rwa [mul_neg, inv_mul_cancel₀ ht0.ne'] at hmul
    exact mul_le_mul_of_nonneg_right hbase (Real.rpow_nonneg hr.1.le p)
  have heval : ∫ r in Set.Ioo (0 : ℝ) δ, Real.exp (-1) * r ^ p =
      (Real.exp (-1) / (p + 1)) * t ^ (-(p + 1) / 2) := by
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hδ0.le, integral_rpow (Or.inl hp),
      Real.zero_rpow hp1.ne', sub_zero, ← Real.rpow_mul ht0.le]
    have hexp_eq : (-1 / 2 : ℝ) * (p + 1) = -(p + 1) / 2 := by ring
    rw [hexp_eq]
    ring
  calc
    (Real.exp (-1) / (p + 1)) * t ^ (-(p + 1) / 2)
      = ∫ r in Set.Ioo (0 : ℝ) δ, Real.exp (-1) * r ^ p := heval.symm
    _ ≤ ∫ r in Set.Ioo (0 : ℝ) δ, (1 + r ^ 2) ^ (-t) * r ^ p :=
      setIntegral_mono_on hlow_int
        ((integrableOn_lowFreqIntegrand_Ioo hp t).mono_set hsub) measurableSet_Ioo hpw
    _ ≤ ∫ r in Set.Ioo (0 : ℝ) 1, (1 + r ^ 2) ^ (-t) * r ^ p := by
      refine setIntegral_mono_set (integrableOn_lowFreqIntegrand_Ioo hp t) ?_
        (Eventually.of_forall hsub)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact mul_nonneg (by positivity) (Real.rpow_nonneg hr.1.le p)
    _ = lowFreqIntegral p t := (lowFreqIntegral_eq_integral_Ioo p t).symm

/-- For every `-1 < p`, there exists `C > 0` such that
`lowFreqIntegral p t ≤ C * t ^ (-(p + 1) / 2)` for all `t > 0`. -/
theorem exists_lowFreqIntegral_le {p : ℝ} (hp : -1 < p) :
    ∃ C > 0, ∀ t > 0, lowFreqIntegral p t ≤ C * t ^ (-(p + 1) / 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp2 : 0 < (p + 1) / 2 := by linarith
  refine ⟨(Real.log 2) ^ (-(p + 1) / 2) * (1 / 2) * Real.Gamma ((p + 1) / 2),
    by positivity, fun t ht ↦ lowFreqIntegral_le_explicit hp ht⟩

/-- Global positive-time upper bound for `lowFreqIntegral p t` when `0 ≤ p`: there exists
`C > 0` such that `lowFreqIntegral p t ≤ C * t ^ (-(p + 1) / 2)` for all `t > 0`. -/
theorem exists_lowFreqIntegral_le_of_nonneg {p : ℝ} (hp : 0 ≤ p) :
    ∃ C > 0, ∀ t > 0, lowFreqIntegral p t ≤ C * t ^ (-(p + 1) / 2) :=
  exists_lowFreqIntegral_le (by linarith)

/-- Two-sided large-time asymptotic bound for `lowFreqIntegral p t` when `-1 < p`: there exist
constants `c₁ > 0`, `c₂ > 0`, and `T₀ > 0` such that
`c₁ * t ^ (-(p + 1) / 2) ≤ lowFreqIntegral p t ≤ c₂ * t ^ (-(p + 1) / 2)` for all `t ≥ T₀`. -/
theorem exists_lowFreqIntegral_asymp {p : ℝ} (hp : -1 < p) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ T₀ > 0, ∀ t ≥ T₀,
      c₁ * t ^ (-(p + 1) / 2) ≤ lowFreqIntegral p t ∧
        lowFreqIntegral p t ≤ c₂ * t ^ (-(p + 1) / 2) := by
  have hp1 : 0 < p + 1 := by linarith
  have hp2 : 0 < (p + 1) / 2 := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.exp (-1) / (p + 1), by positivity,
    (Real.log 2) ^ (-(p + 1) / 2) * (1 / 2) * Real.Gamma ((p + 1) / 2), by positivity,
    1, zero_lt_one, fun t ht ↦ ⟨lowFreqIntegral_ge_explicit hp ht,
      lowFreqIntegral_le_explicit hp (zero_lt_one.trans_le ht)⟩⟩

/-! ### High-frequency radial integral on `[1, ∞)` -/

/-- The high-frequency radial integral $\int_1^\infty (1 + r^2)^{-t} r^p \, \mathrm{d}r$. -/
def highFreqIntegral (p t : ℝ) : ℝ :=
  ∫ r in Set.Ici (1 : ℝ), (1 + r ^ 2) ^ (-t) * r ^ p

/-- Definitional unfolding of `highFreqIntegral` as an integral over `Set.Ici 1`. -/
theorem highFreqIntegral_def (p t : ℝ) :
    highFreqIntegral p t = ∫ r in Set.Ici (1 : ℝ), (1 + r ^ 2) ^ (-t) * r ^ p :=
  rfl

/-- `highFreqIntegral` agrees with the corresponding integral over the open ray `Set.Ioi 1`. -/
theorem highFreqIntegral_eq_integral_Ioi (p t : ℝ) :
    highFreqIntegral p t = ∫ r in Set.Ioi (1 : ℝ), (1 + r ^ 2) ^ (-t) * r ^ p := by
  rw [highFreqIntegral_def, integral_Ici_eq_integral_Ioi]

/-- `highFreqIntegral p t` is nonnegative for all real parameters `p` and `t`. -/
theorem highFreqIntegral_nonneg (p t : ℝ) : 0 ≤ highFreqIntegral p t := by
  rw [highFreqIntegral_def]
  refine setIntegral_nonneg measurableSet_Ici fun r hr ↦ ?_
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  exact mul_nonneg (by positivity) (Real.rpow_nonneg hr0 p)

/-- Whenever `(p + 1) / 2 < t`, the high-frequency integrand `r ↦ (1 + r ^ 2) ^ (-t) * r ^ p`
is integrable on `Set.Ioi 1`. -/
theorem integrableOn_highFreqIntegrand_Ioi {p t : ℝ} (ht : (p + 1) / 2 < t) :
    IntegrableOn (fun r : ℝ ↦ (1 + r ^ 2) ^ (-t) * r ^ p) (Set.Ioi 1) := by
  have hq : p - 2 * t < -1 := by linarith
  have hdom : IntegrableOn (fun r : ℝ ↦ max 1 ((2 : ℝ) ^ (-t)) * r ^ (p - 2 * t)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hq zero_lt_one).const_mul _
  have hcont : ContinuousOn (fun r : ℝ ↦ (1 + r ^ 2) ^ (-t) * r ^ p) (Set.Ioi 1) := by
    refine (ContinuousOn.rpow_const ?_ fun r _ ↦ Or.inl (by positivity)).mul
      (ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (zero_lt_one.trans hr).ne')
    fun_prop
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hnonneg : 0 ≤ (1 + r ^ 2) ^ (-t) * r ^ p :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hr0.le p)
  rw [Real.norm_of_nonneg hnonneg]
  have hbase : (1 + r ^ 2) ^ (-t) ≤ max 1 ((2 : ℝ) ^ (-t)) * r ^ (-2 * t) := by
    have hr_sq_eq : (r ^ 2) ^ (-t) = r ^ (-2 * t) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le]; ring_nf
    by_cases ht0 : 0 ≤ t
    · have h1 : (1 + r ^ 2) ^ (-t) ≤ r ^ (-2 * t) :=
        (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr0) (by linarith) (neg_nonpos.2 ht0)).trans_eq
          hr_sq_eq
      exact h1.trans ((one_mul _).symm.le.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0.le _)))
    · push Not at ht0
      have h2 : (1 + r ^ 2) ^ (-t) ≤ (2 * r ^ 2) ^ (-t) :=
        Real.rpow_le_rpow (by positivity) (by nlinarith [mem_Ioi.1 hr]) (by linarith)
      rw [Real.mul_rpow zero_le_two (sq_nonneg r), hr_sq_eq] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr0.le _))
  calc
    (1 + r ^ 2) ^ (-t) * r ^ p ≤ max 1 ((2 : ℝ) ^ (-t)) * r ^ (-2 * t) * r ^ p :=
      mul_le_mul_of_nonneg_right hbase (Real.rpow_nonneg hr0.le p)
    _ = max 1 ((2 : ℝ) ^ (-t)) * (r ^ (-2 * t) * r ^ p) := by ring
    _ = max 1 ((2 : ℝ) ^ (-t)) * r ^ (p - 2 * t) := by rw [← Real.rpow_add hr0]; ring_nf

/-- Whenever `(p + 1) / 2 < t`, the high-frequency integrand `r ↦ (1 + r ^ 2) ^ (-t) * r ^ p`
is integrable on `Set.Ici 1`. -/
theorem integrableOn_highFreqIntegrand_Ici {p t : ℝ} (ht : (p + 1) / 2 < t) :
    IntegrableOn (fun r : ℝ ↦ (1 + r ^ 2) ^ (-t) * r ^ p) (Set.Ici 1) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_highFreqIntegrand_Ioi ht

private lemma highFreqIntegral_eq_substituted (p t : ℝ) :
    highFreqIntegral p t =
      (2 : ℝ) ^ (-t) *
        ∫ s in Set.Ioi (0 : ℝ),
          Real.exp (-(t - 1) * s) * (2 * Real.exp s - 1) ^ ((p - 1) / 2) := by
  let φ : ℝ → ℝ := fun s ↦ Real.sqrt (2 * Real.exp s - 1)
  let φ' : ℝ → ℝ := fun s ↦ Real.exp s / φ s
  have hpos_inner : ∀ s ∈ Set.Ioi (0 : ℝ), 1 < 2 * Real.exp s - 1 := by
    intro s hs
    have : 1 < Real.exp s := Real.one_lt_exp_iff.2 hs
    linarith
  have hφ_pos : ∀ s ∈ Set.Ioi (0 : ℝ), 0 < φ s := by
    intro s hs
    exact Real.sqrt_pos.2 (zero_lt_one.trans (hpos_inner s hs))
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt φ (φ' s) (Set.Ioi 0) s := by
    intro s hs
    have hpos0 : 0 < 2 * Real.exp s - 1 := zero_lt_one.trans (hpos_inner s hs)
    have hd1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.exp x - 1) (2 * Real.exp s) s := by
      simpa using ((Real.hasDerivAt_exp s).const_mul 2).sub_const 1
    have hd2 : HasDerivAt φ (2 * Real.exp s / (2 * φ s)) s := hd1.sqrt hpos0.ne'
    have hsimp : 2 * Real.exp s / (2 * φ s) = φ' s := by
      dsimp [φ']
      ring
    exact (hsimp ▸ hd2).hasDerivWithinAt
  have hinj : InjOn φ (Set.Ioi 0) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hsq₁ : φ s₁ ^ 2 = 2 * Real.exp s₁ - 1 :=
      Real.sq_sqrt (zero_lt_one.trans (hpos_inner s₁ hs₁)).le
    have hsq₂ : φ s₂ ^ 2 = 2 * Real.exp s₂ - 1 :=
      Real.sq_sqrt (zero_lt_one.trans (hpos_inner s₂ hs₂)).le
    have hexp : Real.exp s₁ = Real.exp s₂ := by
      have : φ s₁ ^ 2 = φ s₂ ^ 2 := by rw [heq]
      linarith
    exact Real.exp_injective hexp
  have himg : φ '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) := by
    ext r
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (Real.lt_sqrt zero_le_one).2 (by linarith [hpos_inner s hs])
    · intro hr
      have harg : 1 < (1 + r ^ 2) / 2 := by nlinarith
      refine ⟨Real.log ((1 + r ^ 2) / 2), Real.log_pos harg, ?_⟩
      dsimp [φ]
      rw [Real.exp_log (zero_lt_one.trans harg)]
      have : 2 * ((1 + r ^ 2) / 2) - 1 = r ^ 2 := by ring
      rw [this, Real.sqrt_sq (zero_le_one.trans hr.le)]
  rw [highFreqIntegral_eq_integral_Ioi, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hinner0 : 0 < 2 * Real.exp s - 1 := zero_lt_one.trans (hpos_inner s hs)
  have hφs_pos : 0 < φ s := hφ_pos s hs
  have hφ'_pos : 0 < φ' s := div_pos (Real.exp_pos s) hφs_pos
  have hφ_sq : 1 + φ s ^ 2 = 2 * Real.exp s := by
    have : φ s ^ 2 = 2 * Real.exp s - 1 := Real.sq_sqrt hinner0.le
    linarith
  have hφ_rpow : φ s ^ p / φ s = (2 * Real.exp s - 1) ^ ((p - 1) / 2) := by
    have hsqrt : φ s = (2 * Real.exp s - 1) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    rw [div_eq_mul_inv, ← Real.rpow_neg_one (φ s), ← Real.rpow_add hφs_pos, hsqrt,
      ← Real.rpow_mul hinner0.le]
    congr 1
    ring
  have hexp_pow : (2 * Real.exp s) ^ (-t) * Real.exp s =
      (2 : ℝ) ^ (-t) * Real.exp (-(t - 1) * s) := by
    rw [Real.mul_rpow zero_le_two (Real.exp_pos s).le, ← Real.exp_mul, mul_assoc,
      ← Real.exp_add]
    congr 2
    ring
  simp only [smul_eq_mul, abs_of_pos hφ'_pos, hφ_sq]
  calc
    φ' s * ((2 * Real.exp s) ^ (-t) * φ s ^ p)
      = ((2 * Real.exp s) ^ (-t) * Real.exp s) * (φ s ^ p / φ s) := by
        dsimp [φ']
        ring
    _ = (2 : ℝ) ^ (-t) * (Real.exp (-(t - 1) * s) * (2 * Real.exp s - 1) ^ ((p - 1) / 2)) := by
        rw [hexp_pow, hφ_rpow, mul_assoc]

/-- Two-sided large-time asymptotic bound for `highFreqIntegral p t` for any `p : ℝ`: there exist
constants `c₁ > 0`, `c₂ > 0`, and `T₀ > 1` such that
`c₁ * (2 ^ (-t) / (t - 1)) ≤ highFreqIntegral p t ≤ c₂ * (2 ^ (-t) / (t - 1))` for all
`t ≥ T₀`. -/
theorem exists_highFreqIntegral_asymp (p : ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ T₀ > 1, ∀ t ≥ T₀,
      c₁ * ((2 : ℝ) ^ (-t) / (t - 1)) ≤ highFreqIntegral p t ∧
        highFreqIntegral p t ≤ c₂ * ((2 : ℝ) ^ (-t) / (t - 1)) := by
  set q : ℝ := (p - 1) / 2
  set m : ℝ := |q|
  have hm_nonneg : 0 ≤ m := abs_nonneg q
  refine ⟨(2 : ℝ) ^ (-m - 1), by positivity, (2 : ℝ) ^ (m + 1), by positivity,
    2 + 2 * m, by linarith, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t - 1 := by linarith
  have ht1_pos : 0 < t - 1 := zero_lt_one.trans_le ht1
  have hm_le : 2 * m ≤ t - 1 := by linarith
  have ha_low : -(t - 1 + m) < 0 := by linarith
  have ha_upp : -(t - 1 - m) < 0 := by linarith
  have hpw_upp : ∀ s ∈ Set.Ioi (0 : ℝ),
      Real.exp (-(t - 1) * s) * (2 * Real.exp s - 1) ^ q ≤
        (2 : ℝ) ^ m * Real.exp (-(t - 1 - m) * s) := by
    intro s hs
    have hexp1 : 1 < Real.exp s := Real.one_lt_exp_iff.2 hs
    have hinner1 : 1 ≤ 2 * Real.exp s - 1 := by linarith
    have hinner2 : 2 * Real.exp s - 1 ≤ 2 * Real.exp s := by linarith
    have hq_upp : (2 * Real.exp s - 1) ^ q ≤ (2 * Real.exp s) ^ m := by
      calc
        (2 * Real.exp s - 1) ^ q ≤ (2 * Real.exp s - 1) ^ m :=
          Real.rpow_le_rpow_of_exponent_le hinner1 (le_abs_self q)
        _ ≤ (2 * Real.exp s) ^ m :=
          Real.rpow_le_rpow (zero_le_one.trans hinner1) hinner2 hm_nonneg
    calc
      Real.exp (-(t - 1) * s) * (2 * Real.exp s - 1) ^ q
        ≤ Real.exp (-(t - 1) * s) * (2 * Real.exp s) ^ m :=
          mul_le_mul_of_nonneg_left hq_upp (Real.exp_pos _).le
      _ = Real.exp (-(t - 1) * s) * ((2 : ℝ) ^ m * Real.exp (s * m)) := by
          rw [Real.mul_rpow zero_le_two (Real.exp_pos s).le, ← Real.exp_mul]
      _ = (2 : ℝ) ^ m * (Real.exp (-(t - 1) * s) * Real.exp (s * m)) := by ring
      _ = (2 : ℝ) ^ m * Real.exp (-(t - 1 - m) * s) := by
          rw [← Real.exp_add]
          congr 2
          ring
  have hpw_low : ∀ s ∈ Set.Ioi (0 : ℝ),
      (2 : ℝ) ^ (-m) * Real.exp (-(t - 1 + m) * s) ≤
        Real.exp (-(t - 1) * s) * (2 * Real.exp s - 1) ^ q := by
    intro s hs
    have hexp1 : 1 < Real.exp s := Real.one_lt_exp_iff.2 hs
    have hinner1 : 1 ≤ 2 * Real.exp s - 1 := by linarith
    have hinner2 : 2 * Real.exp s - 1 ≤ 2 * Real.exp s := by linarith
    have hq_low : (2 * Real.exp s) ^ (-m) ≤ (2 * Real.exp s - 1) ^ q := by
      calc
        (2 * Real.exp s) ^ (-m) ≤ (2 * Real.exp s - 1) ^ (-m) :=
          Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hinner1) hinner2
            (neg_nonpos.2 hm_nonneg)
        _ ≤ (2 * Real.exp s - 1) ^ q :=
          Real.rpow_le_rpow_of_exponent_le hinner1 (neg_abs_le q)
    calc
      (2 : ℝ) ^ (-m) * Real.exp (-(t - 1 + m) * s)
        = (2 : ℝ) ^ (-m) * (Real.exp (-(t - 1) * s) * Real.exp (s * (-m))) := by
            rw [← Real.exp_add]
            congr 2
            ring
      _ = Real.exp (-(t - 1) * s) * ((2 : ℝ) ^ (-m) * Real.exp (s * (-m))) := by ring
      _ = Real.exp (-(t - 1) * s) * (2 * Real.exp s) ^ (-m) := by
            rw [Real.mul_rpow zero_le_two (Real.exp_pos s).le, ← Real.exp_mul]
      _ ≤ Real.exp (-(t - 1) * s) * (2 * Real.exp s - 1) ^ q :=
            mul_le_mul_of_nonneg_left hq_low (Real.exp_pos _).le
  have hint_mid : IntegrableOn
      (fun s : ℝ ↦ Real.exp (-(t - 1) * s) * (2 * Real.exp s - 1) ^ q) (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ (2 : ℝ) ^ m * Real.exp (-(t - 1 - m) * s))
        (Set.Ioi 0) := (integrableOn_exp_mul_Ioi ha_upp 0).const_mul _
    have hcont : ContinuousOn
        (fun s : ℝ ↦ Real.exp (-(t - 1) * s) * (2 * Real.exp s - 1) ^ q) (Set.Ioi 0) := by
      refine (Continuous.continuousOn (by fun_prop)).mul
        (ContinuousOn.rpow_const ?_ fun s hs ↦ Or.inl ?_)
      · fun_prop
      · have : 1 < Real.exp s := Real.one_lt_exp_iff.2 hs
        linarith
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hexp1 : 1 < Real.exp s := Real.one_lt_exp_iff.2 hs
    have hnonneg : 0 ≤ Real.exp (-(t - 1) * s) * (2 * Real.exp s - 1) ^ q :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) q)
    rw [Real.norm_of_nonneg hnonneg]
    exact hpw_upp s hs
  rw [highFreqIntegral_eq_substituted]
  constructor
  · have hint_low : IntegrableOn (fun s : ℝ ↦ (2 : ℝ) ^ (-m) * Real.exp (-(t - 1 + m) * s))
        (Set.Ioi 0) := (integrableOn_exp_mul_Ioi ha_low 0).const_mul _
    have hint_le := setIntegral_mono_on hint_low hint_mid measurableSet_Ioi hpw_low
    rw [integral_const_mul, integral_exp_mul_Ioi ha_low 0, mul_zero, Real.exp_zero,
      neg_div_neg_eq] at hint_le
    have hden : 1 / (2 * (t - 1)) ≤ 1 / (t - 1 + m) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have h2 : (2 : ℝ) ^ (-m - 1) * ((2 : ℝ) ^ (-t) / (t - 1)) =
        (2 : ℝ) ^ (-t) * ((2 : ℝ) ^ (-m) * (1 / (2 * (t - 1)))) := by
      rw [show (-m - 1 : ℝ) = -m + (-1) by ring, Real.rpow_add zero_lt_two,
        Real.rpow_neg_one]
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hden (by positivity)).trans hint_le) (by positivity)
  · have hint_upp : IntegrableOn (fun s : ℝ ↦ (2 : ℝ) ^ m * Real.exp (-(t - 1 - m) * s))
        (Set.Ioi 0) := (integrableOn_exp_mul_Ioi ha_upp 0).const_mul _
    have hint_le := setIntegral_mono_on hint_mid hint_upp measurableSet_Ioi hpw_upp
    rw [integral_const_mul, integral_exp_mul_Ioi ha_upp 0, mul_zero, Real.exp_zero,
      neg_div_neg_eq] at hint_le
    have hden : 1 / (t - 1 - m) ≤ 2 / (t - 1) := by
      rw [div_le_div_iff₀ (by linarith) ht1_pos]
      linarith
    have h2 : (2 : ℝ) ^ (m + 1) * ((2 : ℝ) ^ (-t) / (t - 1)) =
        (2 : ℝ) ^ (-t) * ((2 : ℝ) ^ m * (2 / (t - 1))) := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one]
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left
      (hint_le.trans (mul_le_mul_of_nonneg_left hden (by positivity))) (by positivity)

/-! ### Middle-frequency radial integral on `[η, 1]` -/

/-- For `0 < η`, the radial integrand `r ↦ (1 + r ^ 2) ^ (-t) * r ^ p` is integrable on
`Set.Icc η 1` for all real `p` and `t`. -/
theorem integrableOn_midFreqIntegrand_Icc (p : ℝ) {η : ℝ} (hη₀ : 0 < η) (t : ℝ) :
    IntegrableOn (fun r : ℝ ↦ (1 + r ^ 2) ^ (-t) * r ^ p) (Set.Icc η 1) := by
  refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
  refine (ContinuousOn.rpow_const ?_ fun r _ ↦ Or.inl (by positivity)).mul
    (ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (hη₀.trans_le hr.1).ne')
  fun_prop

/-- Exponential decay bound for the middle-frequency radial integral on `Set.Icc η 1`: for any
`p : ℝ` and `η ∈ (0, 1]`, there exists `C > 0` such that
`∫ r in Set.Icc η 1, (1 + r ^ 2) ^ (-t) * r ^ p ≤ C * (1 + η ^ 2) ^ (-t)` for all `t ≥ 0`. -/
theorem exists_midFreqIntegral_le (p : ℝ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η ≤ 1) :
    ∃ C > 0, ∀ t ≥ (0 : ℝ),
      (∫ r in Set.Icc η 1, (1 + r ^ 2) ^ (-t) * r ^ p) ≤ C * (1 + η ^ 2) ^ (-t) := by
  set C : ℝ := max (η ^ p) 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨C, hC, fun t (ht : 0 ≤ t) ↦ ?_⟩
  have hpw : ∀ r ∈ Set.Icc η 1,
      (1 + r ^ 2) ^ (-t) * r ^ p ≤ C * (1 + η ^ 2) ^ (-t) := by
    intro r hr
    have hr0 : 0 < r := hη₀.trans_le hr.1
    have h1 : (1 + r ^ 2) ^ (-t) ≤ (1 + η ^ 2) ^ (-t) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hr.1, hη₀]) (neg_nonpos.2 ht)
    have h2 : r ^ p ≤ C := by
      by_cases hp : 0 ≤ p
      · exact (Real.rpow_le_rpow hr0.le hr.2 hp).trans
          ((Real.one_rpow p).le.trans (le_max_right _ _))
      · push Not at hp
        exact (Real.rpow_le_rpow_of_nonpos hη₀ hr.1 hp.le).trans (le_max_left _ _)
    exact (mul_le_mul h1 h2 (Real.rpow_nonneg hr0.le p) (by positivity)).trans_eq (mul_comm _ _)
  calc
    (∫ r in Set.Icc η 1, (1 + r ^ 2) ^ (-t) * r ^ p)
      ≤ ∫ _ in Set.Icc η 1, C * (1 + η ^ 2) ^ (-t) :=
        setIntegral_mono_on (integrableOn_midFreqIntegrand_Icc p hη₀ t)
          (integrableOn_const isCompact_Icc.measure_ne_top) measurableSet_Icc hpw
    _ = (1 - η) * (C * (1 + η ^ 2) ^ (-t)) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hη₁, smul_eq_mul]
    _ ≤ C * (1 + η ^ 2) ^ (-t) := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (by linarith : 1 - η ≤ 1) (by positivity)

/-! ### Shifted-logarithm exponential-power bounds -/

/-- For every `ν > 0` and `s ≥ 0`, `s ^ ν * Real.exp (-s) ≤ (ν / Real.exp 1) ^ ν`. -/
theorem rpow_mul_exp_neg_le {ν s : ℝ} (hν : 0 < ν) (hs : 0 ≤ s) :
    s ^ ν * Real.exp (-s) ≤ (ν / Real.exp 1) ^ ν := by
  have h1 : s / ν ≤ Real.exp (s / ν - 1) := by
    linarith [Real.add_one_le_exp (s / ν - 1)]
  have h2 : s ≤ ν / Real.exp 1 * Real.exp (s / ν) := by
    have hmul : s / ν * ν ≤ Real.exp (s / ν - 1) * ν :=
      mul_le_mul_of_nonneg_right h1 hν.le
    rw [div_mul_cancel₀ _ hν.ne', sub_eq_add_neg, Real.exp_add, Real.exp_neg] at hmul
    calc
      s ≤ Real.exp (s / ν) * (Real.exp 1)⁻¹ * ν := hmul
      _ = ν / Real.exp 1 * Real.exp (s / ν) := by ring
  have h3 : s ^ ν ≤ (ν / Real.exp 1) ^ ν * Real.exp s := by
    calc
      s ^ ν ≤ (ν / Real.exp 1 * Real.exp (s / ν)) ^ ν :=
        Real.rpow_le_rpow hs h2 hν.le
      _ = (ν / Real.exp 1) ^ ν * (Real.exp (s / ν)) ^ ν :=
        Real.mul_rpow (by positivity) (Real.exp_pos _).le
      _ = (ν / Real.exp 1) ^ ν * Real.exp s := by
        rw [← Real.exp_mul, div_mul_cancel₀ _ hν.ne']
  calc
    s ^ ν * Real.exp (-s) ≤ (ν / Real.exp 1) ^ ν * Real.exp s * Real.exp (-s) :=
      mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = (ν / Real.exp 1) ^ ν * (Real.exp s * Real.exp (-s)) := mul_assoc _ _ _
    _ = (ν / Real.exp 1) ^ ν := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Explicit-constant shifted-logarithm exponential-power bound: for `c > 0`, `ν > 0`, `a : ℝ`,
`ξ : EuclideanSpace ℝ (Fin n)`, and `t ≥ 0`,
`t ^ ν * exp (-c * (1 + log (1 + ‖ξ‖ ^ 2)) ^ a * t) ≤
  (c⁻¹ * ν / exp 1) ^ ν * (1 + log (1 + ‖ξ‖ ^ 2)) ^ (-a * ν)`. -/
theorem rpow_mul_exp_shiftedLog_le {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν) (a : ℝ) {n : ℕ}
    (ξ : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t) :
    t ^ ν * Real.exp (-c * (1 + Real.log (1 + ‖ξ‖ ^ 2)) ^ a * t) ≤
      (c⁻¹ * ν / Real.exp 1) ^ ν * (1 + Real.log (1 + ‖ξ‖ ^ 2)) ^ (-a * ν) := by
  set w : ℝ := 1 + Real.log (1 + ‖ξ‖ ^ 2)
  have hw_pos : 0 < w := by
    have : 0 ≤ Real.log (1 + ‖ξ‖ ^ 2) := Real.log_nonneg (by linarith [sq_nonneg ‖ξ‖])
    linarith
  set s : ℝ := c * w ^ a * t
  have hs : 0 ≤ s := by positivity
  have ht_eq : t = c⁻¹ * w ^ (-a) * s := by
    dsimp [s]
    calc
      t = (c⁻¹ * c) * (w ^ (-a) * w ^ a) * t := by
        rw [inv_mul_cancel₀ hc.ne', ← Real.rpow_add hw_pos, neg_add_cancel, Real.rpow_zero]; ring
      _ = c⁻¹ * w ^ (-a) * (c * w ^ a * t) := by ring
  have ht_rpow : t ^ ν = (c⁻¹) ^ ν * w ^ (-a * ν) * s ^ ν := by
    rw [ht_eq, Real.mul_rpow (by positivity) hs,
      Real.mul_rpow (inv_nonneg.2 hc.le) (Real.rpow_nonneg hw_pos.le _), ← Real.rpow_mul hw_pos.le]
  calc
    t ^ ν * Real.exp (-c * w ^ a * t)
      = (c⁻¹) ^ ν * w ^ (-a * ν) * (s ^ ν * Real.exp (-s)) := by
          rw [ht_rpow, show -c * w ^ a * t = -s by dsimp [s]; ring]; ring
    _ ≤ (c⁻¹) ^ ν * w ^ (-a * ν) * (ν / Real.exp 1) ^ ν :=
          mul_le_mul_of_nonneg_left (rpow_mul_exp_neg_le hν hs) (by positivity)
    _ = ((c⁻¹) ^ ν * (ν / Real.exp 1) ^ ν) * w ^ (-a * ν) := by ring
    _ = (c⁻¹ * ν / Real.exp 1) ^ ν * w ^ (-a * ν) := by
          rw [← Real.mul_rpow (inv_nonneg.2 hc.le) (by positivity), mul_div_assoc]

/-- For `c > 0`, `ν > 0`, and `a : ℝ`, there exists `C > 0` such that for all `n : ℕ`,
`ξ : EuclideanSpace ℝ (Fin n)`, and `t ≥ 0`,
`t ^ ν * exp (-c * (1 + log (1 + ‖ξ‖ ^ 2)) ^ a * t) ≤
  C * (1 + log (1 + ‖ξ‖ ^ 2)) ^ (-a * ν)`. -/
theorem exists_rpow_mul_exp_shiftedLog_le {c ν : ℝ} (hc : 0 < c) (hν : 0 < ν) (a : ℝ) :
    ∃ C > 0, ∀ (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t →
      t ^ ν * Real.exp (-c * (1 + Real.log (1 + ‖ξ‖ ^ 2)) ^ a * t) ≤
        C * (1 + Real.log (1 + ‖ξ‖ ^ 2)) ^ (-a * ν) :=
  ⟨(c⁻¹ * ν / Real.exp 1) ^ ν, by positivity,
    fun _ ξ _ ht ↦ rpow_mul_exp_shiftedLog_le hc hν a ξ ht⟩

/-- Explicit uniform shifted-logarithm exponential-power bound over a compact exponent interval
`ν ∈ Set.Icc ν₀ ν₁` with `0 < ν₀`: the constant `(max 1 (c⁻¹ * ν₁ / Real.exp 1)) ^ ν₁` is
independent of `ν`, `n`, `ξ`, and `t ≥ 0`. -/
theorem rpow_mul_exp_shiftedLog_le_of_mem_Icc {c ν₀ ν₁ ν : ℝ} (hc : 0 < c) (hν₀ : 0 < ν₀)
    (hν : ν ∈ Set.Icc ν₀ ν₁) (a : ℝ) {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : 0 ≤ t) :
    t ^ ν * Real.exp (-c * (1 + Real.log (1 + ‖ξ‖ ^ 2)) ^ a * t) ≤
      (max 1 (c⁻¹ * ν₁ / Real.exp 1)) ^ ν₁ * (1 + Real.log (1 + ‖ξ‖ ^ 2)) ^ (-a * ν) := by
  have hν_pos : 0 < ν := hν₀.trans_le hν.1
  set B : ℝ := max 1 (c⁻¹ * ν₁ / Real.exp 1)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hbase_le : c⁻¹ * ν / Real.exp 1 ≤ B :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hν.2 (inv_nonneg.2 hc.le))
      (Real.exp_pos 1).le).trans (le_max_right _ _)
  have hC_le : (c⁻¹ * ν / Real.exp 1) ^ ν ≤ B ^ ν₁ :=
    (Real.rpow_le_rpow (by positivity) hbase_le hν_pos.le).trans
      (Real.rpow_le_rpow_of_exponent_le hB1 hν.2)
  have hw_pos : 0 < 1 + Real.log (1 + ‖ξ‖ ^ 2) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg (by linarith [sq_nonneg ‖ξ‖]))
  exact (rpow_mul_exp_shiftedLog_le hc hν_pos a ξ ht).trans
    (mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hw_pos.le _))

/-- Uniform shifted-logarithm exponential-power bound for `ν ∈ Set.Icc ν₀ ν₁` (`0 < ν₀ ≤ ν₁`),
producing a single constant `C > 0` independent of `ν`, `n`, `ξ`, and `t ≥ 0`. -/
theorem exists_rpow_mul_exp_shiftedLog_le_of_mem_Icc {c ν₀ ν₁ : ℝ} (hc : 0 < c) (hν₀ : 0 < ν₀)
    (hν₁ : ν₀ ≤ ν₁) (a : ℝ) :
    ∃ C > 0, ∀ ν ∈ Set.Icc ν₀ ν₁, ∀ (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ), 0 ≤ t →
      t ^ ν * Real.exp (-c * (1 + Real.log (1 + ‖ξ‖ ^ 2)) ^ a * t) ≤
        C * (1 + Real.log (1 + ‖ξ‖ ^ 2)) ^ (-a * ν) := by
  have hν₁_pos : 0 < ν₁ := hν₀.trans_le hν₁
  have hB_pos : 0 < max 1 (c⁻¹ * ν₁ / Real.exp 1) := zero_lt_one.trans_le (le_max_left _ _)
  exact ⟨(max 1 (c⁻¹ * ν₁ / Real.exp 1)) ^ ν₁, Real.rpow_pos_of_pos hB_pos ν₁,
    fun _ hν _ ξ _ ht ↦ rpow_mul_exp_shiftedLog_le_of_mem_Icc hc hν₀ hν a ξ ht⟩

/-! ### Hyperbolic sine bounds -/

/-- For every `x ≥ 0`, `Real.sinh x ≤ x * Real.exp x`. -/
theorem sinh_le_mul_exp {x : ℝ} (hx : 0 ≤ x) : Real.sinh x ≤ x * Real.exp x := by
  have hderiv : ∀ t ∈ Set.Icc 0 x, deriv Real.sinh t ≤ Real.exp x := by
    intro t ht
    rw [Real.deriv_sinh, Real.cosh_eq]
    have h1 : Real.exp t ≤ Real.exp x := Real.exp_le_exp.2 ht.2
    have h2 : Real.exp (-t) ≤ Real.exp x := Real.exp_le_exp.2 (by linarith [ht.1])
    linarith
  have hmvt := (convex_Icc 0 x).image_sub_le_mul_sub_of_deriv_le
    Real.continuous_sinh.continuousOn Real.differentiable_sinh.differentiableOn
    (fun t ht ↦ hderiv t (interior_subset ht)) 0 (left_mem_Icc.2 hx) x (right_mem_Icc.2 hx) hx
  simpa [Real.sinh_zero, mul_comm] using hmvt

/-- For every `x > 0`, `Real.sinh x / x ≤ Real.exp x`. -/
theorem sinh_div_le_exp {x : ℝ} (hx : 0 < x) : Real.sinh x / x ≤ Real.exp x := by
  rw [div_le_iff₀ hx, mul_comm]
  exact sinh_le_mul_exp hx.le

/-- There exists `C > 0` such that `Real.sinh x / x ≤ C * Real.exp x` for all `x > 0`. -/
theorem exists_sinh_div_le_exp : ∃ C > 0, ∀ x > 0, Real.sinh x / x ≤ C * Real.exp x :=
  ⟨1, zero_lt_one, fun x hx ↦ by simpa only [one_mul] using sinh_div_le_exp hx⟩

/-! ### Euclidean radial integration via `MvPolynomial.sphereSurfaceArea` -/

private lemma mul_volume_real_ball_eq_sphereSurfaceArea (n : ℕ) :
    (n : ℝ) * (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))).real
        (Metric.ball 0 1) =
      MvPolynomial.sphereSurfaceArea n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [MvPolynomial.sphereSurfaceArea_def, Real.Gamma_zero]
  · have h1 := TauCeti.euclideanHausdorffMeasure_sphere_zero_one (E := EuclideanSpace ℝ (Fin n))
    have h2 := TauCeti.euclideanHausdorffMeasure_sphere_zero_one_eq_ofReal
      (E := EuclideanSpace ℝ (Fin n))
    rw [h1, finrank_euclideanSpace_fin] at h2
    have hreal := congrArg ENNReal.toReal h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ← Measure.real,
      ← MvPolynomial.sphereSurfaceArea_def,
      ENNReal.toReal_ofReal (MvPolynomial.sphereSurfaceArea_pos hn).le] at hreal
    exact hreal

private lemma nontrivial_euclideanSpace_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  apply Module.nontrivial_of_finrank_pos (R := ℝ)
  rw [finrank_euclideanSpace_fin]
  exact hn

private lemma indicator_radial_preimage (n : ℕ) (s : Set ℝ) (g : ℝ → ℝ) :
    ({ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ∈ s}).indicator (fun ξ ↦ g ‖ξ‖) =
      fun ξ ↦ s.indicator g ‖ξ‖ := by
  ext ξ
  by_cases hξ : ‖ξ‖ ∈ s <;> simp [hξ]

private lemma smul_indicator_radial (n : ℕ) (s : Set ℝ) (g : ℝ → ℝ) :
    (fun r : ℝ ↦ r ^ (n - 1) • s.indicator g r) =
      s.indicator (fun r : ℝ ↦ r ^ (n - 1) * g r) := by
  ext r
  by_cases hr : r ∈ s <;> simp [hr]

private lemma measurableSet_radial_preimage (n : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurableSet {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ∈ s} :=
  hs.preimage continuous_norm.measurable

private lemma integrableOn_radial_preimage_iff {n : ℕ} (hn : 1 ≤ n) {s : Set ℝ}
    (hs : MeasurableSet s) {g : ℝ → ℝ} :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖) {ξ | ‖ξ‖ ∈ s} ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * g r) (Set.Ioi 0 ∩ s) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  rw [← integrable_indicator_iff (measurableSet_radial_preimage n hs),
    indicator_radial_preimage, integrable_fun_norm_addHaar volume, finrank_euclideanSpace_fin,
    smul_indicator_radial, integrableOn_indicator_iff hs.nullMeasurableSet, inter_comm]

private lemma setIntegral_radial_preimage {n : ℕ} (hn : 1 ≤ n) {s : Set ℝ}
    (hs : MeasurableSet s) (g : ℝ → ℝ) :
    (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ∈ s}, g ‖ξ‖) =
      MvPolynomial.sphereSurfaceArea n * ∫ r in Set.Ioi 0 ∩ s, r ^ (n - 1) * g r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  rw [← integral_indicator (measurableSet_radial_preimage n hs), indicator_radial_preimage,
    integral_fun_norm_addHaar volume, finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul,
    ← mul_assoc, mul_volume_real_ball_eq_sphereSurfaceArea, smul_indicator_radial,
    setIntegral_indicator hs, inter_comm]

private lemma pow_pred_eq_rpow_sub_one {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    r ^ (n - 1) = r ^ ((n : ℝ) - 1) := by
  rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]

/-- On `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`), a radial function `ξ ↦ g ‖ξ‖` is integrable if and
only if `r ↦ r ^ (n - 1) * g r` is integrable on `Set.Ioi 0`. -/
theorem integrable_radial_iff {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ} :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖) ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * g r) (Set.Ioi 0) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  have h := integrable_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n))) (f := g)
  rwa [finrank_euclideanSpace_fin] at h

/-- Real-power radial integrability criterion on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`):
`ξ ↦ g ‖ξ‖` is integrable if and only if `r ↦ r ^ ((n : ℝ) - 1) * g r` is integrable on
`Set.Ioi 0`. -/
theorem integrable_radial_rpow_iff {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ} :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖) ↔
      IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) * g r) (Set.Ioi 0) := by
  simp_rw [← pow_pred_eq_rpow_sub_one hn]
  exact integrable_radial_iff hn

/-- Polar-coordinate formula on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`):
`∫ ξ, g ‖ξ‖ = MvPolynomial.sphereSurfaceArea n * ∫ r in Set.Ioi 0, r ^ (n - 1) * g r`. -/
theorem integral_radial {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) :
    (∫ ξ : EuclideanSpace ℝ (Fin n), g ‖ξ‖) =
      MvPolynomial.sphereSurfaceArea n * ∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) * g r := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_one_le hn
  rw [integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin n))) g,
    finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
    mul_volume_real_ball_eq_sphereSurfaceArea]
  simp only [smul_eq_mul]

/-- Real-power polar-coordinate formula on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`):
`∫ ξ, g ‖ξ‖ = MvPolynomial.sphereSurfaceArea n * ∫ r in Set.Ioi 0, r ^ ((n : ℝ) - 1) * g r`. -/
theorem integral_radial_rpow {n : ℕ} (hn : 1 ≤ n) (g : ℝ → ℝ) :
    (∫ ξ : EuclideanSpace ℝ (Fin n), g ‖ξ‖) =
      MvPolynomial.sphereSurfaceArea n * ∫ r in Set.Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) * g r := by
  simp_rw [← pow_pred_eq_rpow_sub_one hn]
  exact integral_radial hn g

/-- On `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`), `ξ ↦ g ‖ξ‖` is integrable on `{ξ | ‖ξ‖ ≤ R}` if and
only if `r ↦ r ^ (n - 1) * g r` is integrable on `Set.Icc 0 R`. -/
theorem integrableOn_radial_norm_le_iff {n : ℕ} (hn : 1 ≤ n) {R : ℝ} {g : ℝ → ℝ} :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖) {ξ | ‖ξ‖ ≤ R} ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * g r) (Set.Icc 0 R) := by
  change IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖) {ξ | ‖ξ‖ ∈ Set.Iic R} ↔ _
  rw [integrableOn_radial_preimage_iff hn measurableSet_Iic, Ioi_inter_Iic,
    integrableOn_Icc_iff_integrableOn_Ioc]

/-- Real-power radial integrability on the closed ball `{ξ | ‖ξ‖ ≤ R}` in
`EuclideanSpace ℝ (Fin n)` (`1 ≤ n`). -/
theorem integrableOn_radial_norm_le_rpow_iff {n : ℕ} (hn : 1 ≤ n) {R : ℝ} {g : ℝ → ℝ} :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖) {ξ | ‖ξ‖ ≤ R} ↔
      IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) * g r) (Set.Icc 0 R) := by
  simp_rw [← pow_pred_eq_rpow_sub_one hn]
  exact integrableOn_radial_norm_le_iff hn

/-- Polar-coordinate integral over `{ξ | ‖ξ‖ ≤ R}` in `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`). -/
theorem setIntegral_radial_norm_le {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (g : ℝ → ℝ) :
    (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ R}, g ‖ξ‖) =
      MvPolynomial.sphereSurfaceArea n * ∫ r in Set.Icc 0 R, r ^ (n - 1) * g r := by
  change (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ∈ Set.Iic R}, g ‖ξ‖) = _
  rw [setIntegral_radial_preimage hn measurableSet_Iic g, Ioi_inter_Iic,
    integral_Icc_eq_integral_Ioc]

/-- Real-power polar-coordinate integral over `{ξ | ‖ξ‖ ≤ R}` in `EuclideanSpace ℝ (Fin n)`
(`1 ≤ n`). -/
theorem setIntegral_radial_norm_le_rpow {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (g : ℝ → ℝ) :
    (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ R}, g ‖ξ‖) =
      MvPolynomial.sphereSurfaceArea n * ∫ r in Set.Icc 0 R, r ^ ((n : ℝ) - 1) * g r := by
  simp_rw [← pow_pred_eq_rpow_sub_one hn]
  exact setIntegral_radial_norm_le hn g

private lemma Ioi_zero_inter_Icc_ae_eq {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) :
    (Set.Ioi (0 : ℝ) ∩ Set.Icc r₁ r₂) =ᵐ[volume] Set.Icc r₁ r₂ := by
  rcases eq_or_lt_of_le hr₁ with rfl | hpos
  · have heq : Set.Ioi (0 : ℝ) ∩ Set.Icc 0 r₂ = Set.Ioc 0 r₂ := by
      ext r
      simp [and_comm, and_left_comm, lt_iff_le_and_ne, eq_comm]
    rw [heq]
    exact Ioc_ae_eq_Icc
  · have heq : Set.Ioi (0 : ℝ) ∩ Set.Icc r₁ r₂ = Set.Icc r₁ r₂ :=
      inter_eq_right.2 fun _ hr ↦ hpos.trans_le hr.1
    rw [heq]

/-- On `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`), for `0 ≤ r₁`, `ξ ↦ g ‖ξ‖` is integrable on the
spherical shell `{ξ | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂}` if and only if `r ↦ r ^ (n - 1) * g r` is integrable
on `Set.Icc r₁ r₂`. -/
theorem integrableOn_radial_norm_Icc_iff {n : ℕ} (hn : 1 ≤ n) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    {g : ℝ → ℝ} :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖) {ξ | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂} ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * g r) (Set.Icc r₁ r₂) := by
  change IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖) {ξ | ‖ξ‖ ∈ Set.Icc r₁ r₂} ↔ _
  rw [integrableOn_radial_preimage_iff hn measurableSet_Icc,
    integrableOn_congr_set_ae (Ioi_zero_inter_Icc_ae_eq hr₁)]

/-- Real-power radial integrability on the spherical shell `{ξ | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂}` in
`EuclideanSpace ℝ (Fin n)` (`1 ≤ n`, `0 ≤ r₁`). -/
theorem integrableOn_radial_norm_Icc_rpow_iff {n : ℕ} (hn : 1 ≤ n) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    {g : ℝ → ℝ} :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖) {ξ | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂} ↔
      IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) * g r) (Set.Icc r₁ r₂) := by
  simp_rw [← pow_pred_eq_rpow_sub_one hn]
  exact integrableOn_radial_norm_Icc_iff hn hr₁

/-- Polar-coordinate integral over `{ξ | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂}` in `EuclideanSpace ℝ (Fin n)`
(`1 ≤ n`, `0 ≤ r₁`). -/
theorem setIntegral_radial_norm_Icc {n : ℕ} (hn : 1 ≤ n) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (g : ℝ → ℝ) :
    (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂}, g ‖ξ‖) =
      MvPolynomial.sphereSurfaceArea n * ∫ r in Set.Icc r₁ r₂, r ^ (n - 1) * g r := by
  change (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ∈ Set.Icc r₁ r₂}, g ‖ξ‖) = _
  rw [setIntegral_radial_preimage hn measurableSet_Icc g,
    setIntegral_congr_set (Ioi_zero_inter_Icc_ae_eq hr₁)]

/-- Real-power polar-coordinate integral over `{ξ | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂}` in
`EuclideanSpace ℝ (Fin n)` (`1 ≤ n`, `0 ≤ r₁`). -/
theorem setIntegral_radial_norm_Icc_rpow {n : ℕ} (hn : 1 ≤ n) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (g : ℝ → ℝ) :
    (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | r₁ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ r₂}, g ‖ξ‖) =
      MvPolynomial.sphereSurfaceArea n * ∫ r in Set.Icc r₁ r₂, r ^ ((n : ℝ) - 1) * g r := by
  simp_rw [← pow_pred_eq_rpow_sub_one hn]
  exact setIntegral_radial_norm_Icc hn hr₁ g

private lemma Ioi_zero_inter_Ici_ae_eq {R : ℝ} (hR : 0 ≤ R) :
    (Set.Ioi (0 : ℝ) ∩ Set.Ici R) =ᵐ[volume] Set.Ici R := by
  rcases eq_or_lt_of_le hR with rfl | hpos
  · have heq : Set.Ioi (0 : ℝ) ∩ Set.Ici 0 = Set.Ioi 0 := inter_eq_left.2 Ioi_subset_Ici_self
    rw [heq]
    exact Ioi_ae_eq_Ici
  · have heq : Set.Ioi (0 : ℝ) ∩ Set.Ici R = Set.Ici R :=
      inter_eq_right.2 fun _ hr ↦ hpos.trans_le hr
    rw [heq]

/-- On `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`), for `0 ≤ R`, `ξ ↦ g ‖ξ‖` is integrable on the
exterior region `{ξ | R ≤ ‖ξ‖}` if and only if `r ↦ r ^ (n - 1) * g r` is integrable on
`Set.Ici R`. -/
theorem integrableOn_radial_norm_ge_iff {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) {g : ℝ → ℝ} :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖) {ξ | R ≤ ‖ξ‖} ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * g r) (Set.Ici R) := by
  change IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖) {ξ | ‖ξ‖ ∈ Set.Ici R} ↔ _
  rw [integrableOn_radial_preimage_iff hn measurableSet_Ici,
    integrableOn_congr_set_ae (Ioi_zero_inter_Ici_ae_eq hR)]

/-- Real-power radial integrability on the exterior region `{ξ | R ≤ ‖ξ‖}` in
`EuclideanSpace ℝ (Fin n)` (`1 ≤ n`, `0 ≤ R`). -/
theorem integrableOn_radial_norm_ge_rpow_iff {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    {g : ℝ → ℝ} :
    IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin n) ↦ g ‖ξ‖) {ξ | R ≤ ‖ξ‖} ↔
      IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) * g r) (Set.Ici R) := by
  simp_rw [← pow_pred_eq_rpow_sub_one hn]
  exact integrableOn_radial_norm_ge_iff hn hR

/-- Polar-coordinate integral over `{ξ | R ≤ ‖ξ‖}` in `EuclideanSpace ℝ (Fin n)`
(`1 ≤ n`, `0 ≤ R`). -/
theorem setIntegral_radial_norm_ge {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) (g : ℝ → ℝ) :
    (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | R ≤ ‖ξ‖}, g ‖ξ‖) =
      MvPolynomial.sphereSurfaceArea n * ∫ r in Set.Ici R, r ^ (n - 1) * g r := by
  change (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ∈ Set.Ici R}, g ‖ξ‖) = _
  rw [setIntegral_radial_preimage hn measurableSet_Ici g,
    setIntegral_congr_set (Ioi_zero_inter_Ici_ae_eq hR)]

/-- Real-power polar-coordinate integral over `{ξ | R ≤ ‖ξ‖}` in `EuclideanSpace ℝ (Fin n)`
(`1 ≤ n`, `0 ≤ R`). -/
theorem setIntegral_radial_norm_ge_rpow {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R) (g : ℝ → ℝ) :
    (∫ ξ in {ξ : EuclideanSpace ℝ (Fin n) | R ≤ ‖ξ‖}, g ‖ξ‖) =
      MvPolynomial.sphereSurfaceArea n * ∫ r in Set.Ici R, r ^ ((n : ℝ) - 1) * g r := by
  simp_rw [← pow_pred_eq_rpow_sub_one hn]
  exact setIntegral_radial_norm_ge hn hR g

end Papers.arxiv_2104_08468
