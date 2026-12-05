module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gane Samb Lo, Mohammad Ahsanullah, and
   Aladji Babacar Niang, "Simultaneous Joint Lower and Upper record values Probability Laws for
   Absolutely Continuous or Discrete Data", arXiv:2109.04577 (v1),
   https://arxiv.org/abs/2109.04577.
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or licensors is implied.
   See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2109_04577.Defs
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Continuous Marginal Record Densities and Coordinate-Projection Laws

Marginal probability density functions and integral identities for simultaneous strong lower and
upper record values of absolutely continuous i.i.d. sequences (`μ = volume.withDensity (fun t ↦
ENNReal.ofReal (f t))` with cumulative distribution function `cdf μ`), together with a
coordinate-projection `HasLaw` transfer theorem under measure-preserving product decompositions.

## Main declarations

- Marginal densities and algebraic identity: `continuousInitialUpper2PDF`,
  `continuousLower2Upper2PDF`, `continuousInitialUpper2Upper3PDF`, `continuousLower2Upper3PDF`,
  `continuousLower3Upper2PDF`, `continuousLower3Upper3PDF`, `inv_one_sub_mul_sub_eq`.
- Tail and logarithmic-derivative CDF integrals: `integral_Iio_eq_cdf`,
  `integral_Ioi_eq_one_sub_cdf`, `integrableOn_div_cdf`, `integral_Ioo_div_cdf_eq_log_div`,
  `integrableOn_div_one_sub_cdf`, `integral_Ioo_div_one_sub_cdf_eq_log_div`,
  `integrableOn_div_cdf_mul_one_sub_cdf`, `integral_Ioo_div_cdf_mul_one_sub_cdf`,
  `integrableOn_inner_continuousLower2Upper3PDF`, `integrableOn_inner_continuousLower3Upper2PDF`,
  `integrableOn_inner_continuousLower3Upper3PDF`.
- Marginal integral identities (`n = 2`, `n = 3`) and coordinate-projection `HasLaw` transfer:
  `integral_continuousJointRecordPDF2_eq_continuousInitialUpper2PDF`,
  `ae_integral_continuousJointRecordPDF2_eq_continuousInitialUpper2PDF`,
  `integral_continuousJointRecordPDF2_eq_continuousLower2Upper2PDF`,
  `ae_integral_continuousJointRecordPDF2_eq_continuousLower2Upper2PDF`,
  `integral_continuousJointRecordPDF3_eq_continuousInitialUpper2Upper3PDF`,
  `iteratedIntegral_continuousJointRecordPDF3_eq_continuousInitialUpper2Upper3PDF`,
  `ae_integral_continuousJointRecordPDF3_eq_continuousInitialUpper2Upper3PDF`,
  `ae_iteratedIntegral_continuousJointRecordPDF3_eq_continuousInitialUpper2Upper3PDF`,
  `integral_continuousJointRecordPDF3_eq_continuousLower2Upper2PDF`,
  `ae_integral_continuousJointRecordPDF3_eq_continuousLower2Upper2PDF`,
  `integral_continuousJointRecordPDF3_eq_continuousLower2Upper3PDF`,
  `ae_integral_continuousJointRecordPDF3_eq_continuousLower2Upper3PDF`,
  `integral_continuousJointRecordPDF3_eq_continuousLower3Upper2PDF`,
  `ae_integral_continuousJointRecordPDF3_eq_continuousLower3Upper2PDF`,
  `integral_continuousJointRecordPDF3_eq_continuousLower3Upper3PDF`,
  `ae_integral_continuousJointRecordPDF3_eq_continuousLower3Upper3PDF`,
  `hasLaw_comp_fst_withDensity_of_measurePreserving`.

## Source correspondence

- Section 2.1.2 `(i)` and Corollary 1: `continuousInitialUpper2PDF`,
  `continuousLower2Upper2PDF`, and the `continuousJointRecordPDF2` marginal theorems.
- Section 2.2.2 `(i)`–`(ii)`, Equation (2.1), and Corollaries 2–4:
  `continuousInitialUpper2Upper3PDF`, `continuousLower2Upper3PDF`,
  `continuousLower3Upper2PDF`, `continuousLower3Upper3PDF`, `inv_one_sub_mul_sub_eq`, and the
  `continuousJointRecordPDF3` marginal theorems.
-/

public section
noncomputable section

namespace Papers.arxiv_2109_04577

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Continuous Marginal Density Functions and Partial-Fraction Identity -/

section MarginalDefs

/-- Joint density of the initial observation and second upper record `(Y 0, Y^{(2)})` for
continuous i.i.d. data with density `f` and cumulative distribution function `F`. -/
def continuousInitialUpper2PDF (f F : ℝ → ℝ) (y₁ y₃ : ℝ) : ℝ :=
  if y₁ < y₃ then f y₁ / (1 - F y₁) * f y₃ else 0

theorem continuousInitialUpper2PDF_def (f F : ℝ → ℝ) (y₁ y₃ : ℝ) :
    continuousInitialUpper2PDF f F y₁ y₃ =
      if y₁ < y₃ then f y₁ / (1 - F y₁) * f y₃ else 0 := (rfl)

@[simp, grind =]
theorem continuousInitialUpper2PDF_of_not_lt (f F : ℝ → ℝ) {y₁ y₃ : ℝ} (h : ¬ y₁ < y₃) :
    continuousInitialUpper2PDF f F y₁ y₃ = 0 := by simp [continuousInitialUpper2PDF_def, h]

/-- Nonnegativity of `continuousInitialUpper2PDF` when `0 ≤ f y₁`, `0 ≤ f y₃`, and `F y₁ < 1`. -/
theorem continuousInitialUpper2PDF_nonneg {f F : ℝ → ℝ} {y₁ y₃ : ℝ}
    (hf₁ : 0 ≤ f y₁) (hf₃ : 0 ≤ f y₃) (hF₁ : F y₁ < 1) :
    0 ≤ continuousInitialUpper2PDF f F y₁ y₃ := by
  rw [continuousInitialUpper2PDF_def]
  split_ifs
  · exact mul_nonneg (div_nonneg hf₁ (sub_pos.mpr hF₁).le) hf₃
  · exact le_rfl

/-- Joint density of the second lower and second upper records `(Y_{(2)}, Y^{(2)})` for continuous
i.i.d. data with density `f` and cumulative distribution function `F`. -/
def continuousLower2Upper2PDF (f F : ℝ → ℝ) (y z : ℝ) : ℝ :=
  if y < z then f y * f z * (Real.log (F z / F y) + Real.log ((1 - F y) / (1 - F z))) else 0

theorem continuousLower2Upper2PDF_def (f F : ℝ → ℝ) (y z : ℝ) :
    continuousLower2Upper2PDF f F y z =
      if y < z then f y * f z * (Real.log (F z / F y) + Real.log ((1 - F y) / (1 - F z))) else 0 :=
  (rfl)

@[simp, grind =]
theorem continuousLower2Upper2PDF_of_not_lt (f F : ℝ → ℝ) {y z : ℝ} (h : ¬ y < z) :
    continuousLower2Upper2PDF f F y z = 0 := by simp [continuousLower2Upper2PDF_def, h]

/-- Nonnegativity of `continuousLower2Upper2PDF` when `0 ≤ f y`, `0 ≤ f z`, and
`0 < F y ≤ F z < 1`. -/
theorem continuousLower2Upper2PDF_nonneg {f F : ℝ → ℝ} {y z : ℝ}
    (hfy : 0 ≤ f y) (hfz : 0 ≤ f z) (hFy : 0 < F y) (hFyz : F y ≤ F z) (hFz : F z < 1) :
    0 ≤ continuousLower2Upper2PDF f F y z := by
  rw [continuousLower2Upper2PDF_def]
  split_ifs
  · exact mul_nonneg (mul_nonneg hfy hfz) (add_nonneg
      (Real.log_nonneg ((one_le_div hFy).mpr hFyz))
      (Real.log_nonneg ((one_le_div (sub_pos.mpr hFz)).mpr (sub_le_sub_left hFyz 1))))
  · exact le_rfl

/-- Joint density of the initial observation and second and third upper records
`(Y 0, Y^{(2)}, Y^{(3)})` for continuous i.i.d. data with density `f` and cdf `F`. -/
def continuousInitialUpper2Upper3PDF (f F : ℝ → ℝ) (x z₁ z₂ : ℝ) : ℝ :=
  if x < z₁ ∧ z₁ < z₂ then f x * f z₁ * f z₂ / ((1 - F x) * (1 - F z₁)) else 0

theorem continuousInitialUpper2Upper3PDF_def (f F : ℝ → ℝ) (x z₁ z₂ : ℝ) :
    continuousInitialUpper2Upper3PDF f F x z₁ z₂ =
      if x < z₁ ∧ z₁ < z₂ then f x * f z₁ * f z₂ / ((1 - F x) * (1 - F z₁)) else 0 := (rfl)

/-- Nonnegativity of `continuousInitialUpper2Upper3PDF` when `0 ≤ f x`, `0 ≤ f z₁`, `0 ≤ f z₂`,
`F x < 1`, and `F z₁ < 1`. -/
theorem continuousInitialUpper2Upper3PDF_nonneg {f F : ℝ → ℝ} {x z₁ z₂ : ℝ}
    (hfx : 0 ≤ f x) (hf₁ : 0 ≤ f z₁) (hf₂ : 0 ≤ f z₂) (hFx : F x < 1) (hFz₁ : F z₁ < 1) :
    0 ≤ continuousInitialUpper2Upper3PDF f F x z₁ z₂ := by
  rw [continuousInitialUpper2Upper3PDF_def]
  split_ifs
  · exact div_nonneg (mul_nonneg (mul_nonneg hfx hf₁) hf₂)
      (mul_nonneg (sub_pos.mpr hFx).le (sub_pos.mpr hFz₁).le)
  · exact le_rfl

/-- Joint density of the second lower and third upper records `(Y_{(2)}, Y^{(3)})` for continuous
i.i.d. data with density `f` and cumulative distribution function `F`. -/
def continuousLower2Upper3PDF (f F : ℝ → ℝ) (y z : ℝ) : ℝ :=
  if y < z then
    -(f y * f z * ∫ x in Ioo y z, f x / (F x * (1 - F x)) * Real.log ((1 - F z) / (1 - F x)))
  else 0

theorem continuousLower2Upper3PDF_def (f F : ℝ → ℝ) (y z : ℝ) :
    continuousLower2Upper3PDF f F y z = if y < z then
      -(f y * f z * ∫ x in Ioo y z, f x / (F x * (1 - F x)) * Real.log ((1 - F z) / (1 - F x)))
    else 0 := (rfl)

@[simp, grind =]
theorem continuousLower2Upper3PDF_of_not_lt (f F : ℝ → ℝ) {y z : ℝ} (h : ¬ y < z) :
    continuousLower2Upper3PDF f F y z = 0 := by simp [continuousLower2Upper3PDF_def, h]

/-- Representation of `continuousLower2Upper3PDF` using an ordered interval integral `y..z`. -/
theorem continuousLower2Upper3PDF_eq_intervalIntegral (f F : ℝ → ℝ) (y z : ℝ) :
    continuousLower2Upper3PDF f F y z = if y < z then
      -(f y * f z * ∫ x in y..z, f x / (F x * (1 - F x)) * Real.log ((1 - F z) / (1 - F x)))
    else 0 := by
  rw [continuousLower2Upper3PDF_def]
  split_ifs with h
  · rw [intervalIntegral.integral_of_le h.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  · rfl

/-- Nonnegativity of `continuousLower2Upper3PDF` when `0 ≤ f y`, `0 ≤ f z`, `0 ≤ᵐ[volume] f`, `F`
is monotone, `0 < F y`, and `F z < 1`. -/
theorem continuousLower2Upper3PDF_nonneg {f F : ℝ → ℝ} {y z : ℝ}
    (hfy : 0 ≤ f y) (hfz : 0 ≤ f z) (hnn : 0 ≤ᵐ[volume] f) (hmono : Monotone F)
    (hFy : 0 < F y) (hFz : F z < 1) :
    0 ≤ continuousLower2Upper3PDF f F y z := by
  rw [continuousLower2Upper3PDF_def]
  split_ifs
  · rw [neg_nonneg]
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hfy hfz) (integral_nonpos_of_ae ?_)
    filter_upwards [ae_restrict_of_ae hnn, ae_restrict_mem measurableSet_Ioo] with x hfx hx
    have hFx : 0 < F x := hFy.trans_le (hmono hx.1.le)
    have hFx1 : 0 < 1 - F x := sub_pos.mpr ((hmono hx.2.le).trans_lt hFz)
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hfx (mul_pos hFx hFx1).le)
      (Real.log_nonpos (div_nonneg (sub_pos.mpr hFz).le hFx1.le)
        ((div_le_one hFx1).mpr (sub_le_sub_left (hmono hx.2.le) 1)))
  · exact le_rfl

/-- Joint density of the third lower and second upper records `(Y_{(3)}, Y^{(2)})` for continuous
i.i.d. data with density `f` and cumulative distribution function `F`. -/
def continuousLower3Upper2PDF (f F : ℝ → ℝ) (y z : ℝ) : ℝ :=
  if y < z then
    -(f y * f z * ∫ x in Ioo y z, f x / (F x * (1 - F x)) * Real.log (F y / F x))
  else 0

theorem continuousLower3Upper2PDF_def (f F : ℝ → ℝ) (y z : ℝ) :
    continuousLower3Upper2PDF f F y z = if y < z then
      -(f y * f z * ∫ x in Ioo y z, f x / (F x * (1 - F x)) * Real.log (F y / F x))
    else 0 := (rfl)

@[simp, grind =]
theorem continuousLower3Upper2PDF_of_not_lt (f F : ℝ → ℝ) {y z : ℝ} (h : ¬ y < z) :
    continuousLower3Upper2PDF f F y z = 0 := by simp [continuousLower3Upper2PDF_def, h]

/-- Representation of `continuousLower3Upper2PDF` using an ordered interval integral `y..z`. -/
theorem continuousLower3Upper2PDF_eq_intervalIntegral (f F : ℝ → ℝ) (y z : ℝ) :
    continuousLower3Upper2PDF f F y z = if y < z then
      -(f y * f z * ∫ x in y..z, f x / (F x * (1 - F x)) * Real.log (F y / F x))
    else 0 := by
  rw [continuousLower3Upper2PDF_def]
  split_ifs with h
  · rw [intervalIntegral.integral_of_le h.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  · rfl

/-- Nonnegativity of `continuousLower3Upper2PDF` when `0 ≤ f y`, `0 ≤ f z`, `0 ≤ᵐ[volume] f`, `F`
is monotone, `0 < F y`, and `F z < 1`. -/
theorem continuousLower3Upper2PDF_nonneg {f F : ℝ → ℝ} {y z : ℝ}
    (hfy : 0 ≤ f y) (hfz : 0 ≤ f z) (hnn : 0 ≤ᵐ[volume] f) (hmono : Monotone F)
    (hFy : 0 < F y) (hFz : F z < 1) :
    0 ≤ continuousLower3Upper2PDF f F y z := by
  rw [continuousLower3Upper2PDF_def]
  split_ifs
  · rw [neg_nonneg]
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hfy hfz) (integral_nonpos_of_ae ?_)
    filter_upwards [ae_restrict_of_ae hnn, ae_restrict_mem measurableSet_Ioo] with x hfx hx
    have hFx : 0 < F x := hFy.trans_le (hmono hx.1.le)
    have hFx1 : 0 < 1 - F x := sub_pos.mpr ((hmono hx.2.le).trans_lt hFz)
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hfx (mul_pos hFx hFx1).le)
      (Real.log_nonpos (div_nonneg hFy.le hFx.le) ((div_le_one hFx).mpr (hmono hx.1.le)))
  · exact le_rfl

/-- Joint density of the third lower and third upper records `(Y_{(3)}, Y^{(3)})` for continuous
i.i.d. data with density `f` and cumulative distribution function `F`. -/
def continuousLower3Upper3PDF (f F : ℝ → ℝ) (y z : ℝ) : ℝ :=
  if y < z then
    f y * f z * ∫ x in Ioo y z,
      f x / (F x * (1 - F x)) * Real.log (F y / F x) * Real.log ((1 - F z) / (1 - F x))
  else 0

theorem continuousLower3Upper3PDF_def (f F : ℝ → ℝ) (y z : ℝ) :
    continuousLower3Upper3PDF f F y z = if y < z then
      f y * f z * ∫ x in Ioo y z,
        f x / (F x * (1 - F x)) * Real.log (F y / F x) * Real.log ((1 - F z) / (1 - F x))
    else 0 := (rfl)

@[simp, grind =]
theorem continuousLower3Upper3PDF_of_not_lt (f F : ℝ → ℝ) {y z : ℝ} (h : ¬ y < z) :
    continuousLower3Upper3PDF f F y z = 0 := by simp [continuousLower3Upper3PDF_def, h]

/-- Representation of `continuousLower3Upper3PDF` using an ordered interval integral `y..z`. -/
theorem continuousLower3Upper3PDF_eq_intervalIntegral (f F : ℝ → ℝ) (y z : ℝ) :
    continuousLower3Upper3PDF f F y z = if y < z then
      f y * f z * ∫ x in y..z,
        f x / (F x * (1 - F x)) * Real.log (F y / F x) * Real.log ((1 - F z) / (1 - F x))
    else 0 := by
  rw [continuousLower3Upper3PDF_def]
  split_ifs with h
  · rw [intervalIntegral.integral_of_le h.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  · rfl

/-- Nonnegativity of `continuousLower3Upper3PDF` when `0 ≤ f y`, `0 ≤ f z`, `0 ≤ᵐ[volume] f`, `F`
is monotone, `0 < F y`, and `F z < 1`. -/
theorem continuousLower3Upper3PDF_nonneg {f F : ℝ → ℝ} {y z : ℝ}
    (hfy : 0 ≤ f y) (hfz : 0 ≤ f z) (hnn : 0 ≤ᵐ[volume] f) (hmono : Monotone F)
    (hFy : 0 < F y) (hFz : F z < 1) :
    0 ≤ continuousLower3Upper3PDF f F y z := by
  rw [continuousLower3Upper3PDF_def]
  split_ifs
  · refine mul_nonneg (mul_nonneg hfy hfz) (integral_nonneg_of_ae ?_)
    filter_upwards [ae_restrict_of_ae hnn, ae_restrict_mem measurableSet_Ioo] with x hfx hx
    have hFx : 0 < F x := hFy.trans_le (hmono hx.1.le)
    have hFx1 : 0 < 1 - F x := sub_pos.mpr ((hmono hx.2.le).trans_lt hFz)
    rw [mul_assoc]
    exact mul_nonneg (div_nonneg hfx (mul_pos hFx hFx1).le) (mul_nonneg_of_nonpos_of_nonpos
      (Real.log_nonpos (div_nonneg hFy.le hFx.le) ((div_le_one hFx).mpr (hmono hx.1.le)))
      (Real.log_nonpos (div_nonneg (sub_pos.mpr hFz).le hFx1.le)
        ((div_le_one hFx1).mpr (sub_le_sub_left (hmono hx.2.le) 1))))
  · exact le_rfl

/-- Partial-fraction identity `1 / ((1 - v) * (u - v)) = 1 / (1 - u) * (1 / (u - v) - 1 / (1 - v))`
for `1 - u ≠ 0`, `1 - v ≠ 0`, and `u - v ≠ 0`. -/
theorem inv_one_sub_mul_sub_eq {u v : ℝ} (hu : 1 - u ≠ 0) (hv : 1 - v ≠ 0) (huv : u - v ≠ 0) :
    1 / ((1 - v) * (u - v)) = 1 / (1 - u) * (1 / (u - v) - 1 / (1 - v)) := by
  field_simp; ring

end MarginalDefs

/-! ### 2. Tail Integrals and Logarithmic Derivative CDF Integrals -/

private lemma nullSingletonClass_of_eq_withDensity {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) : NullSingletonClass μ :=
  ⟨fun t ↦ hμ ▸ withDensity_absolutelyContinuous volume _ (measure_singleton t)⟩

private lemma ae_eq_zero_of_measure_eq_zero {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {s : Set ℝ} (hs : MeasurableSet s) (hnull : μ s = 0) : ∀ᵐ t ∂volume, t ∈ s → f t = 0 := by
  rw [hμ, withDensity_apply _ hs, lintegral_eq_zero_iff' hf.ennreal_ofReal.restrict] at hnull
  filter_upwards [ae_imp_of_ae_restrict hnull, hnn] with t ht hft hmem
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp (ht hmem)) hft

section CdfIntegrals

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}

/-- Lower-tail density integral `∫ t in Iio x, f t = cdf μ x` for a probability measure `μ`
with nonnegative density `f`. -/
theorem integral_Iio_eq_cdf (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f) (x : ℝ) :
    ∫ t in Iio x, f t = cdf μ x := by
  have : NullSingletonClass μ := nullSingletonClass_of_eq_withDensity hμ
  rw [← TauCeti.Probability.measureReal_withDensity_ofReal (ae_restrict_of_ae hnn)
    measurableSet_Iio hf.restrict, ← hμ, ← strictCdf_def, strictCdf_eq_cdf]

/-- Upper-tail density integral `∫ t in Ioi x, f t = 1 - cdf μ x` for a probability measure `μ`
with nonnegative density `f`. -/
theorem integral_Ioi_eq_one_sub_cdf (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f) (x : ℝ) :
    ∫ t in Ioi x, f t = 1 - cdf μ x := by
  rw [← TauCeti.Probability.measureReal_withDensity_ofReal (ae_restrict_of_ae hnn)
    measurableSet_Ioi hf.restrict, ← hμ, Measure.measureReal_Ioi_eq_one_sub_cdf]

private lemma intervalIntegrable_and_integral_div_cdf
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 < cdf μ a) :
    IntervalIntegrable (fun t ↦ f t / cdf μ t) volume a b ∧
      ∫ t in a..b, f t / cdf μ t = Real.log (cdf μ b) - Real.log (cdf μ a) := by
  have hAC := TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity hμ hf hnn a b
  have hne : ∀ t ∈ uIcc a b, cdf μ t ≠ 0 := by
    rw [uIcc_of_le hab]; exact fun t ht ↦ (ha.trans_le (monotone_cdf μ ht.1)).ne'
  have hderiv : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt (cdf μ) (f t) t :=
    (TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity hμ hf hnn).mono fun _ ht _ ↦ ht
  exact ⟨hAC.intervalIntegrable_div_of_ae_hasDerivAt hne hderiv,
    hAC.integral_div_eq_log_sub_log hne hderiv⟩

/-- Integrability of the logarithmic derivative `f / cdf μ` on `Ioo a b` when `a ≤ b` and
`0 < cdf μ a`. -/
theorem integrableOn_div_cdf (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 < cdf μ a) :
    IntegrableOn (fun t ↦ f t / cdf μ t) (Ioo a b) volume :=
  (intervalIntegrable_and_integral_div_cdf hμ hf hnn hab ha).1.1.mono_set Ioo_subset_Ioc_self

/-- Fundamental theorem of calculus for `f / cdf μ` on `Ioo a b` when `a ≤ b` and
`0 < cdf μ a`. -/
theorem integral_Ioo_div_cdf_eq_log_div (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 < cdf μ a) :
    ∫ t in Ioo a b, f t / cdf μ t = Real.log (cdf μ b / cdf μ a) := by
  have hb : 0 < cdf μ b := ha.trans_le (monotone_cdf μ hab)
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    (intervalIntegrable_and_integral_div_cdf hμ hf hnn hab ha).2, Real.log_div hb.ne' ha.ne']

private lemma intervalIntegrable_and_integral_div_one_sub_cdf
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {a b : ℝ} (hab : a ≤ b) (hb : cdf μ b < 1) :
    IntervalIntegrable (fun t ↦ f t / (1 - cdf μ t)) volume a b ∧
      ∫ t in a..b, -f t / (1 - cdf μ t) = Real.log (1 - cdf μ b) - Real.log (1 - cdf μ a) := by
  let S : ℝ → ℝ := fun t ↦ 1 - cdf μ t
  have hS : AbsolutelyContinuousOnInterval S a b :=
    (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval.sub
      (TauCeti.Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity hμ hf hnn a b)
  have hpos : ∀ t ∈ uIcc a b, 0 < S t := by
    rw [uIcc_of_le hab]; exact fun t ht ↦ sub_pos.mpr ((monotone_cdf μ ht.2).trans_lt hb)
  have hderiv : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt S (-f t) t :=
    (TauCeti.Probability.ae_hasDerivAt_cdf_of_eq_withDensity hμ hf hnn).mono fun _ ht _ ↦
      ht.const_sub 1
  exact ⟨(TauCeti.Probability.survival_eq_exp_integral_hazard hS hpos hderiv).1,
    hS.integral_div_eq_log_sub_log (fun t ht ↦ (hpos t ht).ne') hderiv⟩

/-- Integrability of the hazard rate `f / (1 - cdf μ)` on `Ioo a b` when `a ≤ b` and
`cdf μ b < 1`. -/
theorem integrableOn_div_one_sub_cdf (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {a b : ℝ} (hab : a ≤ b) (hb : cdf μ b < 1) :
    IntegrableOn (fun t ↦ f t / (1 - cdf μ t)) (Ioo a b) volume :=
  (intervalIntegrable_and_integral_div_one_sub_cdf hμ hf hnn hab hb).1.1.mono_set
    Ioo_subset_Ioc_self

/-- Fundamental theorem of calculus for the hazard rate `f / (1 - cdf μ)` on `Ioo a b` when
`a ≤ b` and `cdf μ b < 1`. -/
theorem integral_Ioo_div_one_sub_cdf_eq_log_div
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {a b : ℝ} (hab : a ≤ b) (hb : cdf μ b < 1) :
    ∫ t in Ioo a b, f t / (1 - cdf μ t) = Real.log ((1 - cdf μ a) / (1 - cdf μ b)) := by
  have hlog := (intervalIntegrable_and_integral_div_one_sub_cdf hμ hf hnn hab hb).2
  simp only [neg_div, intervalIntegral.integral_neg] at hlog
  have ha1 : 0 < 1 - cdf μ a := sub_pos.mpr ((monotone_cdf μ hab).trans_lt hb)
  have hb1 : 0 < 1 - cdf μ b := sub_pos.mpr hb
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    neg_eq_iff_eq_neg.mp hlog, neg_sub, Real.log_div ha1.ne' hb1.ne']

omit [IsProbabilityMeasure μ] in
private lemma eqOn_div_cdf_mul_one_sub_cdf {a b : ℝ} (ha : 0 < cdf μ a) (hb : cdf μ b < 1) :
    EqOn (fun t ↦ f t / (cdf μ t * (1 - cdf μ t)))
      (fun t ↦ f t / cdf μ t + f t / (1 - cdf μ t)) (Ioo a b) := fun t ht ↦ by
  have ht0 : cdf μ t ≠ 0 := (ha.trans_le (monotone_cdf μ ht.1.le)).ne'
  have ht1 : 1 - cdf μ t ≠ 0 := (sub_pos.mpr ((monotone_cdf μ ht.2.le).trans_lt hb)).ne'
  calc
    f t / (cdf μ t * (1 - cdf μ t)) = f t * (1 / (cdf μ t * (1 - cdf μ t))) := by ring
    _ = f t * (1 / (1 - cdf μ t) + 1 / cdf μ t) := by rw [← one_div_one_sub_add_one_div ht0 ht1]
    _ = f t / cdf μ t + f t / (1 - cdf μ t) := by ring

/-- Integrability of `f / (cdf μ * (1 - cdf μ))` on `Ioo a b` when `a ≤ b`, `0 < cdf μ a`, and
`cdf μ b < 1`. -/
theorem integrableOn_div_cdf_mul_one_sub_cdf
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 < cdf μ a) (hb : cdf μ b < 1) :
    IntegrableOn (fun t ↦ f t / (cdf μ t * (1 - cdf μ t))) (Ioo a b) volume :=
  ((integrableOn_div_cdf hμ hf hnn hab ha).add
    (integrableOn_div_one_sub_cdf hμ hf hnn hab hb)).congr_fun
    (eqOn_div_cdf_mul_one_sub_cdf ha hb).symm measurableSet_Ioo

/-- Integral identity for `f / (cdf μ * (1 - cdf μ))` on `Ioo a b` when `a ≤ b`, `0 < cdf μ a`,
and `cdf μ b < 1`. -/
theorem integral_Ioo_div_cdf_mul_one_sub_cdf
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 < cdf μ a) (hb : cdf μ b < 1) :
    ∫ t in Ioo a b, f t / (cdf μ t * (1 - cdf μ t)) =
      Real.log (cdf μ b / cdf μ a) + Real.log ((1 - cdf μ a) / (1 - cdf μ b)) := by
  rw [setIntegral_congr_fun measurableSet_Ioo (eqOn_div_cdf_mul_one_sub_cdf ha hb),
    integral_add (integrableOn_div_cdf hμ hf hnn hab ha)
      (integrableOn_div_one_sub_cdf hμ hf hnn hab hb),
    integral_Ioo_div_cdf_eq_log_div hμ hf hnn hab ha,
    integral_Ioo_div_one_sub_cdf_eq_log_div hμ hf hnn hab hb]

private lemma integrableOn_mul_of_continuousOn_Icc {g φ : ℝ → ℝ} {y z : ℝ}
    (hg : IntegrableOn g (Ioo y z) volume) (hφ : ContinuousOn φ (Icc y z)) :
    IntegrableOn (fun x ↦ g x * φ x) (Ioo y z) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  refine (hg.norm.mul_const C).mono' (hg.aestronglyMeasurable.mul
    ((hφ.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC x (Ioo_subset_Icc_self hx)) (norm_nonneg _)

private lemma continuousOn_log_one_sub_div
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) {y z : ℝ} (hz : cdf μ z < 1) :
    ContinuousOn (fun x ↦ Real.log ((1 - cdf μ z) / (1 - cdf μ x))) (Icc y z) := by
  have : NullSingletonClass μ := nullSingletonClass_of_eq_withDensity hμ
  have hcont : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  refine ContinuousOn.log
    (continuousOn_const.div (continuousOn_const.sub hcont.continuousOn) fun x hx ↦
      (sub_pos.mpr ((monotone_cdf μ hx.2).trans_lt hz)).ne')
    fun x hx ↦ (div_pos (sub_pos.mpr hz) (sub_pos.mpr ((monotone_cdf μ hx.2).trans_lt hz))).ne'

private lemma continuousOn_log_cdf_div
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t)) {y z : ℝ} (hy : 0 < cdf μ y) :
    ContinuousOn (fun x ↦ Real.log (cdf μ y / cdf μ x)) (Icc y z) := by
  have : NullSingletonClass μ := nullSingletonClass_of_eq_withDensity hμ
  have hcont : Continuous (cdf μ) := Measure.continuous_cdf_of_noAtoms μ
  refine ContinuousOn.log
    (continuousOn_const.div hcont.continuousOn fun x hx ↦ (hy.trans_le (monotone_cdf μ hx.1)).ne')
    fun x hx ↦ (div_pos hy (hy.trans_le (monotone_cdf μ hx.1))).ne'

/-- Integrability of the inner integral in `continuousLower2Upper3PDF` on `Ioo y z` when
`y ≤ z`, `0 < cdf μ y`, and `cdf μ z < 1`. -/
theorem integrableOn_inner_continuousLower2Upper3PDF
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {y z : ℝ} (hyz : y ≤ z) (hy : 0 < cdf μ y) (hz : cdf μ z < 1) :
    IntegrableOn (fun x ↦ f x / (cdf μ x * (1 - cdf μ x)) *
      Real.log ((1 - cdf μ z) / (1 - cdf μ x))) (Ioo y z) volume :=
  integrableOn_mul_of_continuousOn_Icc
    (integrableOn_div_cdf_mul_one_sub_cdf hμ hf hnn hyz hy hz) (continuousOn_log_one_sub_div hμ hz)

/-- Integrability of the inner integral in `continuousLower3Upper2PDF` on `Ioo y z` when
`y ≤ z`, `0 < cdf μ y`, and `cdf μ z < 1`. -/
theorem integrableOn_inner_continuousLower3Upper2PDF
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {y z : ℝ} (hyz : y ≤ z) (hy : 0 < cdf μ y) (hz : cdf μ z < 1) :
    IntegrableOn (fun x ↦ f x / (cdf μ x * (1 - cdf μ x)) *
      Real.log (cdf μ y / cdf μ x)) (Ioo y z) volume :=
  integrableOn_mul_of_continuousOn_Icc
    (integrableOn_div_cdf_mul_one_sub_cdf hμ hf hnn hyz hy hz) (continuousOn_log_cdf_div hμ hy)

/-- Integrability of the inner integral in `continuousLower3Upper3PDF` on `Ioo y z` when
`y ≤ z`, `0 < cdf μ y`, and `cdf μ z < 1`. -/
theorem integrableOn_inner_continuousLower3Upper3PDF
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {y z : ℝ} (hyz : y ≤ z) (hy : 0 < cdf μ y) (hz : cdf μ z < 1) :
    IntegrableOn (fun x ↦ f x / (cdf μ x * (1 - cdf μ x)) *
      Real.log (cdf μ y / cdf μ x) * Real.log ((1 - cdf μ z) / (1 - cdf μ x)))
      (Ioo y z) volume := by
  simpa only [Pi.mul_apply, mul_assoc] using integrableOn_mul_of_continuousOn_Icc
    (integrableOn_div_cdf_mul_one_sub_cdf hμ hf hnn hyz hy hz)
    ((continuousOn_log_cdf_div hμ hy).mul (continuousOn_log_one_sub_div hμ hz))

end CdfIntegrals

/-! ### 3. Marginal Integral Identities (`n = 2` and `n = 3`) -/

private lemma qmp_fst {α β : Type*} [MeasureSpace α] [MeasureSpace β] :
    QuasiMeasurePreserving Prod.fst (volume : Measure (α × β)) volume :=
  Measure.quasiMeasurePreserving_fst

private lemma qmp_snd {α β : Type*} [MeasureSpace α] [MeasureSpace β] :
    QuasiMeasurePreserving Prod.snd (volume : Measure (α × β)) volume :=
  Measure.quasiMeasurePreserving_snd

private lemma ae_prod_pair {P : ℝ → Prop} (hP : ∀ᵐ t ∂volume, P t) :
    ∀ᵐ p : ℝ × ℝ ∂volume, P p.1 ∧ P p.2 := (qmp_fst.ae hP).and (qmp_snd.ae hP)

private lemma ae_prod_triple {P : ℝ → Prop} (hP : ∀ᵐ t ∂volume, P t) :
    ∀ᵐ p : ℝ × ℝ × ℝ ∂volume, P p.1 ∧ P p.2.1 ∧ P p.2.2 :=
  (qmp_fst.ae hP).and (qmp_snd.ae (ae_prod_pair hP))

private lemma volume_integral_prod {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)]
    {g : α × β → ℝ} (hg : Integrable g volume) :
    ∫ p : α × β, g p = ∫ a, ∫ b, g (a, b) := MeasureTheory.integral_prod g hg

private lemma volume_integral_prod_mul {α β : Type*} [MeasureSpace α] [MeasureSpace β]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)]
    (g₁ : α → ℝ) (g₂ : β → ℝ) :
    ∫ p : α × β, g₁ p.1 * g₂ p.2 = (∫ a, g₁ a) * ∫ b, g₂ b := MeasureTheory.integral_prod_mul g₁ g₂

private lemma measurable_continuousRecordKernel3 {E : Type*} [MeasurableSpace E]
    (ν : Measure ℝ) {a b c : E → ℝ} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable (fun p ↦ continuousRecordKernel3 (cdf ν) (a p) (b p) (c p)) := by
  simp_rw [continuousRecordKernel3_def]
  have hF := (monotone_cdf ν).measurable
  have hFa := hF.comp ha; have hFb := hF.comp hb; have hFc := hF.comp hc
  fun_prop

private lemma ite_eq_indicator_of_iff {α : Type*} {P : α → Prop} [DecidablePred P] {S : Set α}
    {g₁ g₂ : α → ℝ} (hiff : ∀ x, P x ↔ x ∈ S) (heq : ∀ x ∈ S, g₁ x = g₂ x) :
    (fun x ↦ if P x then g₁ x else 0) = S.indicator g₂ := by
  ext x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, ← heq x hx]
    have hPx : P x := (hiff x).mpr hx
    simp [hPx]
  · rw [indicator_of_notMem hx]
    have hPx : ¬ P x := fun h ↦ hx ((hiff x).mp h)
    simp [hPx]

section MarginalIntegrals

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}

/-- Almost every real point `t` satisfies either `f t = 0` or `0 < cdf μ t ∧ cdf μ t < 1`. -/
private lemma ae_eq_zero_or_cdf_pos_and_lt_one
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f) :
    ∀ᵐ t ∂volume, f t = 0 ∨ (0 < cdf μ t ∧ cdf μ t < 1) := by
  have hlo_rat : ∀ q : ℚ, ∀ᵐ t ∂volume, cdf μ (q : ℝ) = 0 → t ≤ (q : ℝ) → f t = 0 := fun q ↦ by
    by_cases hq : cdf μ (q : ℝ) = 0
    · rw [cdf_eq_real, measureReal_eq_zero_iff] at hq
      exact (ae_eq_zero_of_measure_eq_zero hμ hf hnn measurableSet_Iic hq).mono fun _ ht _ ↦ ht
    · exact ae_of_all _ fun _ hc ↦ (hq hc).elim
  have hhi_rat : ∀ q : ℚ, ∀ᵐ t ∂volume, cdf μ (q : ℝ) = 1 → (q : ℝ) < t → f t = 0 := fun q ↦ by
    by_cases hq : cdf μ (q : ℝ) = 1
    · have hreal := Measure.measureReal_Ioi_eq_one_sub_cdf μ (q : ℝ)
      rw [hq, sub_self, measureReal_eq_zero_iff] at hreal
      exact (ae_eq_zero_of_measure_eq_zero hμ hf hnn measurableSet_Ioi hreal).mono fun _ ht _ ↦ ht
    · exact ae_of_all _ fun _ hc ↦ (hq hc).elim
  let B₀ : Set ℝ := {t | cdf μ t = 0 ∧ ∀ q : ℚ, t < (q : ℝ) → 0 < cdf μ (q : ℝ)}
  let B₁ : Set ℝ := {t | cdf μ t = 1 ∧ ∀ q : ℚ, (q : ℝ) < t → cdf μ (q : ℝ) < 1}
  have hB₀ : B₀.Subsingleton := fun t₁ ht₁ t₂ ht₂ ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
      exact (ht₁.2 q hq₁).not_ge ((monotone_cdf μ hq₂.le).trans_eq ht₂.1)
    · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hgt
      exact (ht₂.2 q hq₁).not_ge ((monotone_cdf μ hq₂.le).trans_eq ht₁.1)
  have hB₁ : B₁.Subsingleton := fun t₁ ht₁ t₂ ht₂ ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
      exact (ht₂.2 q hq₂).not_ge (ht₁.1.symm.le.trans (monotone_cdf μ hq₁.le))
    · obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hgt
      exact (ht₁.2 q hq₂).not_ge (ht₂.1.symm.le.trans (monotone_cdf μ hq₁.le))
  filter_upwards [ae_all_iff.mpr hlo_rat, ae_all_iff.mpr hhi_rat,
    compl_mem_ae_iff.mpr (hB₀.countable.measure_zero volume),
    compl_mem_ae_iff.mpr (hB₁.countable.measure_zero volume)] with t hlo hhi htB₀ htB₁
  by_cases h0 : cdf μ t = 0
  · obtain ⟨q, hq₁, hq₂⟩ : ∃ q : ℚ, t < (q : ℝ) ∧ cdf μ (q : ℝ) ≤ 0 := by
      by_contra! hall; exact htB₀ ⟨h0, hall⟩
    exact Or.inl (hlo q (le_antisymm hq₂ (cdf_nonneg μ _)) hq₁.le)
  · by_cases h1 : cdf μ t = 1
    · obtain ⟨q, hq₁, hq₂⟩ : ∃ q : ℚ, (q : ℝ) < t ∧ 1 ≤ cdf μ (q : ℝ) := by
        by_contra! hall; exact htB₁ ⟨h1, hall⟩
      exact Or.inl (hhi q (le_antisymm (cdf_le_one μ _) hq₂) hq₁)
    · exact Or.inr ⟨lt_of_le_of_ne (cdf_nonneg μ t) (Ne.symm h0),
        lt_of_le_of_ne (cdf_le_one μ t) h1⟩

/-- Pointwise marginal integral of `continuousJointRecordPDF2` over the second lower record value
`y₂`, recovering `continuousInitialUpper2PDF`. -/
theorem integral_continuousJointRecordPDF2_eq_continuousInitialUpper2PDF
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {y₁ y₃ : ℝ} (hy₁ : f y₁ = 0 ∨ (0 < cdf μ y₁ ∧ cdf μ y₁ < 1)) :
    ∫ y₂, continuousJointRecordPDF2 f (cdf μ) y₁ y₂ y₃ =
      continuousInitialUpper2PDF f (cdf μ) y₁ y₃ := by
  simp_rw [continuousJointRecordPDF2_def, continuousInitialUpper2PDF_def]
  split_ifs with hlt
  · rcases hy₁ with hfy₁ | ⟨hy₁_pos, hy₁_lt⟩
    · simp [hfy₁]
    · have heq : (fun y₂ ↦ if y₂ < y₁ ∧ y₁ < y₃ then
          f y₁ * f y₂ * f y₃ * (1 / (1 - cdf μ y₁) + 1 / cdf μ y₁) else 0) =
          (Iio y₁).indicator
            (fun y₂ ↦ (f y₁ * f y₃ * (1 / (1 - cdf μ y₁) + 1 / cdf μ y₁)) * f y₂) := by
        ext y₂
        by_cases hy₂ : y₂ < y₁ <;> simp [hy₂, hlt, Set.mem_Iio, mul_assoc, mul_left_comm, mul_comm]
      have hy₁_ne : cdf μ y₁ ≠ 0 := hy₁_pos.ne'
      have hy₁_sub : 1 - cdf μ y₁ ≠ 0 := (sub_pos.mpr hy₁_lt).ne'
      rw [heq, integral_indicator measurableSet_Iio, integral_const_mul,
        integral_Iio_eq_cdf hμ hf hnn y₁, one_div_one_sub_add_one_div hy₁_ne hy₁_sub]
      field_simp
  · simp [hlt]

/-- Almost-everywhere marginal integral of `continuousJointRecordPDF2` over `y₂`, recovering
`continuousInitialUpper2PDF`. -/
theorem ae_integral_continuousJointRecordPDF2_eq_continuousInitialUpper2PDF
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f) :
    (fun p : ℝ × ℝ ↦ ∫ y₂, continuousJointRecordPDF2 f (cdf μ) p.1 y₂ p.2) =ᵐ[volume]
      fun p : ℝ × ℝ ↦ continuousInitialUpper2PDF f (cdf μ) p.1 p.2 := by
  filter_upwards [ae_prod_pair (ae_eq_zero_or_cdf_pos_and_lt_one hμ hf hnn)] with p hp
  exact integral_continuousJointRecordPDF2_eq_continuousInitialUpper2PDF hμ hf hnn hp.1

/-- Pointwise marginal integral of `continuousJointRecordPDF2` over the initial value `y₁`,
recovering `continuousLower2Upper2PDF`. -/
theorem integral_continuousJointRecordPDF2_eq_continuousLower2Upper2PDF
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {y z : ℝ} (hy : f y = 0 ∨ 0 < cdf μ y) (hz : f z = 0 ∨ cdf μ z < 1) :
    ∫ y₁, continuousJointRecordPDF2 f (cdf μ) y₁ y z =
      continuousLower2Upper2PDF f (cdf μ) y z := by
  simp_rw [continuousJointRecordPDF2_def, continuousLower2Upper2PDF_def]
  split_ifs with hyz
  · rcases hy with hfy | hy_pos
    · simp [hfy]
    · rcases hz with hfz | hz_lt
      · simp [hfz]
      · have heq : (fun y₁ ↦ if y < y₁ ∧ y₁ < z then
            f y₁ * f y * f z * (1 / (1 - cdf μ y₁) + 1 / cdf μ y₁) else 0) =
            (Ioo y z).indicator (fun y₁ ↦ f y * f z * (f y₁ / (cdf μ y₁ * (1 - cdf μ y₁)))) := by
          refine ite_eq_indicator_of_iff (fun _ ↦ Iff.rfl) fun y₁ hmem ↦ ?_
          have h0 : cdf μ y₁ ≠ 0 := (hy_pos.trans_le (monotone_cdf μ hmem.1.le)).ne'
          have h1 : 1 - cdf μ y₁ ≠ 0 :=
            (sub_pos.mpr ((monotone_cdf μ hmem.2.le).trans_lt hz_lt)).ne'
          rw [one_div_one_sub_add_one_div h0 h1]; simp only [div_eq_mul_inv, mul_inv]; ring
        rw [heq, integral_indicator measurableSet_Ioo, integral_const_mul,
          integral_Ioo_div_cdf_mul_one_sub_cdf hμ hf hnn hyz.le hy_pos hz_lt]
  · simp [show ∀ y₁, ¬ (y < y₁ ∧ y₁ < z) from fun _ h ↦ hyz (h.1.trans h.2)]

/-- Almost-everywhere marginal integral of `continuousJointRecordPDF2` over `y₁`, recovering
`continuousLower2Upper2PDF`. -/
theorem ae_integral_continuousJointRecordPDF2_eq_continuousLower2Upper2PDF
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f) :
    (fun p : ℝ × ℝ ↦ ∫ y₁, continuousJointRecordPDF2 f (cdf μ) y₁ p.1 p.2) =ᵐ[volume]
      fun p : ℝ × ℝ ↦ continuousLower2Upper2PDF f (cdf μ) p.1 p.2 := by
  filter_upwards [ae_prod_pair (ae_eq_zero_or_cdf_pos_and_lt_one hμ hf hnn)] with p hp
  exact integral_continuousJointRecordPDF2_eq_continuousLower2Upper2PDF hμ hf hnn
    (hp.1.imp_right And.left) (hp.2.imp_right And.right)

private lemma integrable_and_integral_lowerTriangle_div_cdf
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f) (x : ℝ) :
    let G : ℝ × ℝ → ℝ := fun p ↦ if p.2 < p.1 ∧ p.1 < x then f p.1 * f p.2 / cdf μ p.1 else 0
    Integrable G volume ∧ ∫ p : ℝ × ℝ, G p = cdf μ x := by
  intro G
  have hf_int := TauCeti.Probability.integrable_of_eq_withDensity hμ hf hnn
  have hS_meas : MeasurableSet {p : ℝ × ℝ | p.2 < p.1 ∧ p.1 < x} :=
    (measurableSet_lt measurable_snd measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)
  have hG_eq : G = {p : ℝ × ℝ | p.2 < p.1 ∧ p.1 < x}.indicator
      (fun p ↦ f p.1 * f p.2 / cdf μ p.1) :=
    ite_eq_indicator_of_iff (fun _ ↦ Iff.rfl) fun _ _ ↦ rfl
  have hG_meas : AEMeasurable G volume := by
    rw [hG_eq]
    exact (((hf.comp_quasiMeasurePreserving qmp_fst).mul
      (hf.comp_quasiMeasurePreserving qmp_snd)).div
      ((monotone_cdf μ).measurable.comp measurable_fst).aemeasurable).indicator hS_meas
  have hG_nn : 0 ≤ᵐ[volume] G := by
    filter_upwards [ae_prod_pair hnn] with p hp
    dsimp only [G]; split_ifs
    · exact div_nonneg (mul_nonneg hp.1 hp.2) (cdf_nonneg μ p.1)
    · exact le_rfl
  have hlint : ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (G p) ∂volume = ENNReal.ofReal (cdf μ x) := by
    change ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (G p) ∂(volume.prod volume) = _
    rw [lintegral_prod _ hG_meas.ennreal_ofReal]
    have hinner : (fun y₁ ↦ ∫⁻ y₂, ENNReal.ofReal (G (y₁, y₂)) ∂volume) =ᵐ[volume]
        (Iio x).indicator (fun y₁ ↦ ENNReal.ofReal (f y₁)) := by
      filter_upwards [hnn, ae_eq_zero_or_cdf_pos_and_lt_one hμ hf hnn] with y₁ hy₁_nn hy₁_cdf
      by_cases hy₁x : y₁ < x
      · rw [indicator_of_mem (show y₁ ∈ Iio x from hy₁x)]
        rcases hy₁_cdf with hfy₁ | ⟨hy₁_pos, -⟩
        · simp [G, hfy₁]
        · have heq : (fun y₂ ↦ ENNReal.ofReal (G (y₁, y₂))) =
              (Iio y₁).indicator (fun y₂ ↦ ENNReal.ofReal (f y₁ / cdf μ y₁ * f y₂)) := by
            ext y₂; by_cases hy₂ : y₂ < y₁ <;> simp [G, hy₂, hy₁x, mul_div_right_comm]
          have hc_nn : 0 ≤ f y₁ / cdf μ y₁ := div_nonneg hy₁_nn hy₁_pos.le
          rw [heq, lintegral_indicator measurableSet_Iio,
            ← ofReal_integral_eq_lintegral_ofReal (hf_int.integrableOn.const_mul _)
              (ae_restrict_of_ae (hnn.mono fun _ ht ↦ mul_nonneg hc_nn ht)),
            integral_const_mul, integral_Iio_eq_cdf hμ hf hnn y₁,
            div_mul_cancel₀ _ hy₁_pos.ne']
      · simp [G, hy₁x]
    rw [lintegral_congr_ae hinner, lintegral_indicator measurableSet_Iio,
      ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_restrict_of_ae hnn),
      integral_Iio_eq_cdf hμ hf hnn x]
  have hint : Integrable G volume := by
    refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def,
      lintegral_congr_ae (hG_nn.mono fun p hp ↦ Real.eNorm_eq_ofReal hp), hlint]
    exact ENNReal.ofReal_lt_top
  exact ⟨hint, by rw [integral_eq_lintegral_of_nonneg_ae hG_nn hG_meas.aestronglyMeasurable,
    hlint, ENNReal.toReal_ofReal (cdf_nonneg μ x)]⟩

private lemma ae_continuousJointRecordPDF3_lowerTriangle
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {x z₁ z₂ : ℝ} (hxz : x < z₁ ∧ z₁ < z₂) (hz₁_lt : cdf μ z₁ < 1) :
    (fun p : ℝ × ℝ ↦ continuousJointRecordPDF3 f (cdf μ) x p.1 p.2 z₁ z₂) =ᵐ[volume]
      fun p : ℝ × ℝ ↦
        (f x * f z₁ * f z₂ / (cdf μ x * (1 - cdf μ x) * (1 - cdf μ z₁))) *
          (if p.2 < p.1 ∧ p.1 < x then f p.1 * f p.2 / cdf μ p.1 else 0) := by
  filter_upwards [ae_prod_pair (ae_eq_zero_or_cdf_pos_and_lt_one hμ hf hnn)] with p hp
  rw [continuousJointRecordPDF3_def]
  by_cases hlt : p.2 < p.1 ∧ p.1 < x
  · simp only [hlt.1, hlt.2, hxz.1, hxz.2, and_self, ↓reduceIte]
    rcases hp.1 with hfp₁ | ⟨hp₁_pos, -⟩
    · simp [hfp₁]
    · rw [continuousRecordKernel3_eq_inv_prod hp₁_pos (monotone_cdf μ hlt.2.le)
        (monotone_cdf μ hxz.1.le) hz₁_lt]
      simp only [div_eq_mul_inv, mul_inv]; ring
  · simp [hlt, show ¬ (p.2 < p.1 ∧ p.1 < x ∧ x < z₁ ∧ z₁ < z₂) from fun h ↦ hlt ⟨h.1, h.2.1⟩]

/-- Pointwise double-integral marginal of `continuousJointRecordPDF3` over `(y₁, y₂) : ℝ × ℝ`,
recovering `continuousInitialUpper2Upper3PDF`. -/
theorem integral_continuousJointRecordPDF3_eq_continuousInitialUpper2Upper3PDF
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {x z₁ z₂ : ℝ} (hx : f x = 0 ∨ 0 < cdf μ x) (hz₁ : f z₁ = 0 ∨ cdf μ z₁ < 1) :
    ∫ p : ℝ × ℝ, continuousJointRecordPDF3 f (cdf μ) x p.1 p.2 z₁ z₂ =
      continuousInitialUpper2Upper3PDF f (cdf μ) x z₁ z₂ := by
  rw [continuousInitialUpper2Upper3PDF_def]
  split_ifs with hxz
  · rcases hx with hfx | hx_pos
    · simp [continuousJointRecordPDF3_def, hfx]
    · rcases hz₁ with hfz₁ | hz₁_lt
      · simp [continuousJointRecordPDF3_def, hfz₁]
      · obtain ⟨-, hG_val⟩ := integrable_and_integral_lowerTriangle_div_cdf hμ hf hnn x
        have hx_ne : cdf μ x ≠ 0 := hx_pos.ne'
        have hx1_ne : 1 - cdf μ x ≠ 0 :=
          (sub_pos.mpr ((monotone_cdf μ hxz.1.le).trans_lt hz₁_lt)).ne'
        have hz1_ne : 1 - cdf μ z₁ ≠ 0 := (sub_pos.mpr hz₁_lt).ne'
        rw [integral_congr_ae (ae_continuousJointRecordPDF3_lowerTriangle hμ hf hnn hxz hz₁_lt),
          integral_const_mul, hG_val]
        field_simp
  · have hnot : ∀ p : ℝ × ℝ, continuousJointRecordPDF3 f (cdf μ) x p.1 p.2 z₁ z₂ = 0 := fun p ↦ by
      simp [continuousJointRecordPDF3_def,
        show ¬ (p.2 < p.1 ∧ p.1 < x ∧ x < z₁ ∧ z₁ < z₂) from fun h ↦ hxz ⟨h.2.2.1, h.2.2.2⟩]
    simp [hnot]

/-- Pointwise iterated-integral marginal `∫ y₁, ∫ y₂` of `continuousJointRecordPDF3`, recovering
`continuousInitialUpper2Upper3PDF`. -/
theorem iteratedIntegral_continuousJointRecordPDF3_eq_continuousInitialUpper2Upper3PDF
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {x z₁ z₂ : ℝ} (hx : f x = 0 ∨ 0 < cdf μ x) (hz₁ : f z₁ = 0 ∨ cdf μ z₁ < 1) :
    ∫ y₁, ∫ y₂, continuousJointRecordPDF3 f (cdf μ) x y₁ y₂ z₁ z₂ =
      continuousInitialUpper2Upper3PDF f (cdf μ) x z₁ z₂ := by
  rw [← integral_continuousJointRecordPDF3_eq_continuousInitialUpper2Upper3PDF hμ hf hnn hx hz₁]
  by_cases hxz : x < z₁ ∧ z₁ < z₂
  · rcases hx with hfx | hx_pos
    · simp [continuousJointRecordPDF3_def, hfx]
    · rcases hz₁ with hfz₁ | hz₁_lt
      · simp [continuousJointRecordPDF3_def, hfz₁]
      · obtain ⟨hG_int, -⟩ := integrable_and_integral_lowerTriangle_div_cdf hμ hf hnn x
        exact (volume_integral_prod ((hG_int.const_mul _).congr
          (ae_continuousJointRecordPDF3_lowerTriangle hμ hf hnn hxz hz₁_lt).symm)).symm
  · have hnot : ∀ y₁ y₂, continuousJointRecordPDF3 f (cdf μ) x y₁ y₂ z₁ z₂ = 0 := fun y₁ y₂ ↦ by
      simp [continuousJointRecordPDF3_def,
        show ¬ (y₂ < y₁ ∧ y₁ < x ∧ x < z₁ ∧ z₁ < z₂) from fun h ↦ hxz ⟨h.2.2.1, h.2.2.2⟩]
    simp [hnot]

/-- Almost-everywhere double-integral marginal of `continuousJointRecordPDF3` over `(y₁, y₂)`,
recovering `continuousInitialUpper2Upper3PDF`. -/
theorem ae_integral_continuousJointRecordPDF3_eq_continuousInitialUpper2Upper3PDF
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f) :
    (fun q : ℝ × ℝ × ℝ ↦ ∫ p : ℝ × ℝ, continuousJointRecordPDF3 f (cdf μ) q.1 p.1 p.2 q.2.1 q.2.2)
      =ᵐ[volume]
      fun q : ℝ × ℝ × ℝ ↦ continuousInitialUpper2Upper3PDF f (cdf μ) q.1 q.2.1 q.2.2 := by
  filter_upwards [ae_prod_triple (ae_eq_zero_or_cdf_pos_and_lt_one hμ hf hnn)] with q hq
  exact integral_continuousJointRecordPDF3_eq_continuousInitialUpper2Upper3PDF hμ hf hnn
    (hq.1.imp_right And.left) (hq.2.1.imp_right And.right)

/-- Almost-everywhere iterated-integral marginal `∫ y₁, ∫ y₂` of `continuousJointRecordPDF3`,
recovering `continuousInitialUpper2Upper3PDF`. -/
theorem ae_iteratedIntegral_continuousJointRecordPDF3_eq_continuousInitialUpper2Upper3PDF
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f) :
    (fun q : ℝ × ℝ × ℝ ↦ ∫ y₁, ∫ y₂, continuousJointRecordPDF3 f (cdf μ) q.1 y₁ y₂ q.2.1 q.2.2)
      =ᵐ[volume]
      fun q : ℝ × ℝ × ℝ ↦ continuousInitialUpper2Upper3PDF f (cdf μ) q.1 q.2.1 q.2.2 := by
  filter_upwards [ae_prod_triple (ae_eq_zero_or_cdf_pos_and_lt_one hμ hf hnn)] with q hq
  exact iteratedIntegral_continuousJointRecordPDF3_eq_continuousInitialUpper2Upper3PDF hμ hf hnn
    (hq.1.imp_right And.left) (hq.2.1.imp_right And.right)

/-- Unified Fubini evaluation for triple-fiber integrals of `continuousJointRecordPDF3` on
`{p : ℝ × ℝ × ℝ | p.1 ∈ Ioo y z ∧ p.2.1 ∈ A p.1 ∧ p.2.2 ∈ B p.1}` when `0 < cdf μ y` and
`cdf μ z < 1`. -/
private lemma integral_triple_fiber
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {y z c : ℝ} (hy : 0 < cdf μ y) (hz : cdf μ z < 1)
    {A B : ℝ → Set ℝ} (hA : ∀ x ∈ Ioo y z, MeasurableSet (A x))
    (hB : ∀ x ∈ Ioo y z, MeasurableSet (B x))
    (hS : MeasurableSet {p : ℝ × ℝ × ℝ | p.1 ∈ Ioo y z ∧ p.2.1 ∈ A p.1 ∧ p.2.2 ∈ B p.1})
    {b₀ c₀ : ℝ × ℝ × ℝ → ℝ} (hb₀ : Measurable b₀) (hc₀ : Measurable c₀)
    (hord : ∀ p : ℝ × ℝ × ℝ, p.1 ∈ Ioo y z ∧ p.2.1 ∈ A p.1 ∧ p.2.2 ∈ B p.1 →
      y ≤ b₀ p ∧ b₀ p ≤ p.1 ∧ p.1 ≤ c₀ p ∧ c₀ p ≤ z)
    {g φ ψ : ℝ → ℝ} {H : ℝ × ℝ × ℝ → ℝ}
    (hH_ker : ∀ p : ℝ × ℝ × ℝ, H p =
      {q : ℝ × ℝ × ℝ | q.1 ∈ Ioo y z ∧ q.2.1 ∈ A q.1 ∧ q.2.2 ∈ B q.1}.indicator
        (fun q ↦ c * f q.1 * f q.2.1 * f q.2.2 *
          continuousRecordKernel3 (cdf μ) q.1 (b₀ q) (c₀ q)) p)
    (hH_fac : ∀ p : ℝ × ℝ × ℝ, p.1 ∈ Ioo y z ∧ p.2.1 ∈ A p.1 ∧ p.2.2 ∈ B p.1 →
      H p = g p.1 * φ p.2.1 * ψ p.2.2) :
    ∫ p : ℝ × ℝ × ℝ, H p = ∫ x in Ioo y z, g x * (∫ u in A x, φ u) * ∫ v in B x, ψ v := by
  let S : Set (ℝ × ℝ × ℝ) := {p | p.1 ∈ Ioo y z ∧ p.2.1 ∈ A p.1 ∧ p.2.2 ∈ B p.1}
  let K : ℝ × ℝ × ℝ → ℝ := fun p ↦ c * continuousRecordKernel3 (cdf μ) p.1 (b₀ p) (c₀ p)
  have hf_int := TauCeti.Probability.integrable_of_eq_withDensity hμ hf hnn
  have hK_meas : Measurable K :=
    measurable_const.mul (measurable_continuousRecordKernel3 μ measurable_fst hb₀ hc₀)
  have hH_ind : H = S.indicator (fun p ↦ f p.1 * f p.2.1 * f p.2.2 * K p) := by
    ext p; rw [hH_ker p]; by_cases hp : p ∈ S
    · rw [indicator_of_mem hp, indicator_of_mem hp]; dsimp only [K]; ring
    · rw [indicator_of_notMem hp, indicator_of_notMem hp]
  have hmeas : AEMeasurable H volume := by
    rw [hH_ind]
    exact (((((hf.comp_quasiMeasurePreserving qmp_fst).mul
      (hf.comp_quasiMeasurePreserving (qmp_fst.comp qmp_snd))).mul
      (hf.comp_quasiMeasurePreserving (qmp_snd.comp qmp_snd))).mul
      hK_meas.aemeasurable)).indicator hS
  let M : ℝ := ‖c‖ / ((cdf μ y) ^ 2 * (1 - cdf μ z) ^ 2)
  have hden_pos : 0 < (cdf μ y) ^ 2 * (1 - cdf μ z) ^ 2 :=
    mul_pos (sq_pos_of_pos hy) (sq_pos_of_pos (sub_pos.mpr hz))
  have hint : Integrable H volume := by
    refine ((hf_int.mul_prod (hf_int.mul_prod hf_int)).const_mul M).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_prod_triple hnn] with p hp
    rw [hH_ind]
    by_cases hmem : p ∈ S
    · obtain ⟨hb_ge, hbx, hxc, hc_le⟩ := hord p hmem
      have hb_pos := hy.trans_le (monotone_cdf μ hb_ge)
      have hx_pos := hb_pos.trans_le (monotone_cdf μ hbx)
      have hc_sub : 0 < 1 - cdf μ (c₀ p) := sub_pos.mpr ((monotone_cdf μ hc_le).trans_lt hz)
      have hx_sub : 0 < 1 - cdf μ p.1 :=
        sub_pos.mpr ((monotone_cdf μ (hxc.trans hc_le)).trans_lt hz)
      have hK_le : ‖K p‖ ≤ M := by
        dsimp only [K, M]
        rw [continuousRecordKernel3_eq_inv_prod hb_pos (monotone_cdf μ hbx)
            (monotone_cdf μ hxc) ((monotone_cdf μ hc_le).trans_lt hz),
          norm_mul, norm_div, norm_one, mul_one_div,
          Real.norm_of_nonneg (mul_pos (mul_pos (mul_pos hb_pos hx_pos) hx_sub) hc_sub).le]
        refine div_le_div_of_nonneg_left (norm_nonneg _) hden_pos ?_
        have h1 : (cdf μ y) ^ 2 ≤ cdf μ (b₀ p) * cdf μ p.1 := by
          rw [sq]; exact mul_le_mul (monotone_cdf μ hb_ge)
            (monotone_cdf μ (hb_ge.trans hbx)) hy.le hb_pos.le
        have h2 : (1 - cdf μ z) ^ 2 ≤ (1 - cdf μ p.1) * (1 - cdf μ (c₀ p)) := by
          rw [sq]; exact mul_le_mul (sub_le_sub_left (monotone_cdf μ (hxc.trans hc_le)) 1)
            (sub_le_sub_left (monotone_cdf μ hc_le) 1) (sub_pos.mpr hz).le hx_sub.le
        calc
          (cdf μ y) ^ 2 * (1 - cdf μ z) ^ 2 ≤
              (cdf μ (b₀ p) * cdf μ p.1) * ((1 - cdf μ p.1) * (1 - cdf μ (c₀ p))) :=
            mul_le_mul h1 h2 (sq_pos_of_pos (sub_pos.mpr hz)).le (mul_pos hb_pos hx_pos).le
          _ = cdf μ (b₀ p) * cdf μ p.1 * (1 - cdf μ p.1) * (1 - cdf μ (c₀ p)) := by ring
      rw [indicator_of_mem hmem, norm_mul, norm_mul, norm_mul,
        Real.norm_of_nonneg hp.1, Real.norm_of_nonneg hp.2.1, Real.norm_of_nonneg hp.2.2]
      calc
        f p.1 * f p.2.1 * f p.2.2 * ‖K p‖ ≤ f p.1 * f p.2.1 * f p.2.2 * M :=
          mul_le_mul_of_nonneg_left hK_le (mul_nonneg (mul_nonneg hp.1 hp.2.1) hp.2.2)
        _ = M * (f p.1 * (f p.2.1 * f p.2.2)) := by ring
    · rw [indicator_of_notMem hmem, norm_zero]
      exact mul_nonneg (div_nonneg (norm_nonneg _) hden_pos.le)
        (mul_nonneg hp.1 (mul_nonneg hp.2.1 hp.2.2))
  rw [volume_integral_prod hint]
  have hinner : (fun x ↦ ∫ q : ℝ × ℝ, H (x, q)) =
      (Ioo y z).indicator (fun x ↦ g x * (∫ u in A x, φ u) * ∫ v in B x, ψ v) := by
    ext x; by_cases hx : x ∈ Ioo y z
    · rw [indicator_of_mem hx]
      have hq_eq : (fun q : ℝ × ℝ ↦ H (x, q)) =
          fun q : ℝ × ℝ ↦ ((A x).indicator (fun u ↦ g x * φ u) q.1) * ((B x).indicator ψ q.2) := by
        ext q; by_cases hq : q.1 ∈ A x ∧ q.2 ∈ B x
        · rw [hH_fac (x, q) ⟨hx, hq.1, hq.2⟩, indicator_of_mem hq.1, indicator_of_mem hq.2]
        · rw [hH_ker (x, q), indicator_of_notMem (show (x, q) ∉ S from fun h ↦ hq ⟨h.2.1, h.2.2⟩)]
          by_cases hq1 : q.1 ∈ A x
          · simp [indicator_of_notMem (show q.2 ∉ B x from fun h2 ↦ hq ⟨hq1, h2⟩)]
          · simp [indicator_of_notMem hq1]
      rw [hq_eq, volume_integral_prod_mul, integral_indicator (hA x hx), integral_const_mul,
        integral_indicator (hB x hx), mul_assoc]
    · rw [indicator_of_notMem hx]
      have hzero : ∀ q : ℝ × ℝ, H (x, q) = 0 := fun q ↦ by
        rw [hH_ker (x, q), indicator_of_notMem (show (x, q) ∉ S from fun h ↦ hx h.1)]
      simp [hzero]
  rw [hinner, integral_indicator measurableSet_Ioo]

/-- Pointwise triple-integral marginal of `continuousJointRecordPDF3` over `(x, y₂, z₂)`,
confirming consistency with `continuousLower2Upper2PDF`. -/
theorem integral_continuousJointRecordPDF3_eq_continuousLower2Upper2PDF
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {y₁ z₁ : ℝ} (hy₁ : f y₁ = 0 ∨ 0 < cdf μ y₁) (hz₁ : f z₁ = 0 ∨ cdf μ z₁ < 1) :
    ∫ p : ℝ × ℝ × ℝ, continuousJointRecordPDF3 f (cdf μ) p.1 y₁ p.2.1 z₁ p.2.2 =
      continuousLower2Upper2PDF f (cdf μ) y₁ z₁ := by
  simp_rw [continuousJointRecordPDF3_def, continuousLower2Upper2PDF_def]
  split_ifs with hyz
  · rcases hy₁ with hfy₁ | hy₁_pos
    · simp [hfy₁]
    · rcases hz₁ with hfz₁ | hz₁_lt
      · simp [hfz₁]
      · have heq : (fun p : ℝ × ℝ × ℝ ↦
            if p.2.1 < y₁ ∧ y₁ < p.1 ∧ p.1 < z₁ ∧ z₁ < p.2.2 then
              f p.1 * f y₁ * f p.2.1 * f z₁ * f p.2.2 * continuousRecordKernel3 (cdf μ) p.1 y₁ z₁
            else 0) =
            fun p ↦ ((Ioo y₁ z₁).indicator (fun x ↦ f y₁ * f z₁ / (cdf μ y₁ * (1 - cdf μ z₁)) *
              (f x / (cdf μ x * (1 - cdf μ x)))) p.1) *
              ((Iio y₁).indicator f p.2.1 * (Ioi z₁).indicator f p.2.2) := by
          ext p
          by_cases hm : p.2.1 < y₁ ∧ y₁ < p.1 ∧ p.1 < z₁ ∧ z₁ < p.2.2
          · obtain ⟨hm₁, hm₂, hm₃, hm₄⟩ := hm
            simp only [hm₁, hm₂, hm₃, hm₄, and_self, ↓reduceIte,
              indicator_of_mem (show p.1 ∈ Ioo y₁ z₁ from ⟨hm₂, hm₃⟩),
              indicator_of_mem (show p.2.1 ∈ Iio y₁ from hm₁),
              indicator_of_mem (show p.2.2 ∈ Ioi z₁ from hm₄)]
            rw [continuousRecordKernel3_eq_inv_prod hy₁_pos (monotone_cdf μ hm₂.le)
              (monotone_cdf μ hm₃.le) hz₁_lt]
            simp only [div_eq_mul_inv, mul_inv]; ring
          · simp only [hm, ↓reduceIte]
            by_cases hx_mem : p.1 ∈ Ioo y₁ z₁
            · by_cases hy₂_mem : p.2.1 ∈ Iio y₁
              · simp [indicator_of_notMem
                  (show p.2.2 ∉ Ioi z₁ from fun hz₂ ↦ hm ⟨hy₂_mem, hx_mem.1, hx_mem.2, hz₂⟩)]
              · simp [indicator_of_notMem hy₂_mem]
            · simp [indicator_of_notMem hx_mem]
        have hy₁_ne : cdf μ y₁ ≠ 0 := hy₁_pos.ne'
        have hz₁_ne : 1 - cdf μ z₁ ≠ 0 := (sub_pos.mpr hz₁_lt).ne'
        rw [heq, volume_integral_prod_mul _
            (fun q : ℝ × ℝ ↦ (Iio y₁).indicator f q.1 * (Ioi z₁).indicator f q.2),
          volume_integral_prod_mul, integral_indicator measurableSet_Ioo, integral_const_mul,
          integral_Ioo_div_cdf_mul_one_sub_cdf hμ hf hnn hyz.le hy₁_pos hz₁_lt,
          integral_indicator measurableSet_Iio, integral_Iio_eq_cdf hμ hf hnn y₁,
          integral_indicator measurableSet_Ioi, integral_Ioi_eq_one_sub_cdf hμ hf hnn z₁]
        field_simp
  · simp [show ∀ p : ℝ × ℝ × ℝ, ¬ (p.2.1 < y₁ ∧ y₁ < p.1 ∧ p.1 < z₁ ∧ z₁ < p.2.2) from
      fun _ h ↦ hyz (h.2.1.trans h.2.2.1)]

/-- Almost-everywhere triple-integral marginal of `continuousJointRecordPDF3` over `(x, y₂, z₂)`,
recovering `continuousLower2Upper2PDF`. -/
theorem ae_integral_continuousJointRecordPDF3_eq_continuousLower2Upper2PDF
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f) :
    (fun q : ℝ × ℝ ↦
      ∫ p : ℝ × ℝ × ℝ, continuousJointRecordPDF3 f (cdf μ) p.1 q.1 p.2.1 q.2 p.2.2) =ᵐ[volume]
      fun q : ℝ × ℝ ↦ continuousLower2Upper2PDF f (cdf μ) q.1 q.2 := by
  filter_upwards [ae_prod_pair (ae_eq_zero_or_cdf_pos_and_lt_one hμ hf hnn)] with q hq
  exact integral_continuousJointRecordPDF3_eq_continuousLower2Upper2PDF hμ hf hnn
    (hq.1.imp_right And.left) (hq.2.imp_right And.right)

/-- Pointwise triple-integral marginal of `continuousJointRecordPDF3` over `(x, y₂, z₁)`,
recovering `continuousLower2Upper3PDF`. -/
theorem integral_continuousJointRecordPDF3_eq_continuousLower2Upper3PDF
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {y₁ z₂ : ℝ} (hy₁ : f y₁ = 0 ∨ 0 < cdf μ y₁) (hz₂ : f z₂ = 0 ∨ cdf μ z₂ < 1) :
    ∫ p : ℝ × ℝ × ℝ, continuousJointRecordPDF3 f (cdf μ) p.1 y₁ p.2.1 p.2.2 z₂ =
      continuousLower2Upper3PDF f (cdf μ) y₁ z₂ := by
  rw [continuousLower2Upper3PDF_def]
  split_ifs with hyz
  · rcases hy₁ with hfy₁ | hy₁_pos
    · simp [continuousJointRecordPDF3_def, hfy₁]
    · rcases hz₂ with hfz₂ | hz₂_lt
      · simp [continuousJointRecordPDF3_def, hfz₂]
      · have hS : MeasurableSet {p : ℝ × ℝ × ℝ |
            p.1 ∈ Ioo y₁ z₂ ∧ p.2.1 ∈ Iio y₁ ∧ p.2.2 ∈ Ioo p.1 z₂} :=
          (measurable_fst measurableSet_Ioo).inter <|
            ((measurable_fst.comp measurable_snd) measurableSet_Iio).inter <|
              (measurableSet_lt measurable_fst (measurable_snd.comp measurable_snd)).inter
                (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_const)
        rw [integral_triple_fiber hμ hf hnn hy₁_pos hz₂_lt
          (A := fun _ ↦ Iio y₁) (B := fun x ↦ Ioo x z₂)
          (fun _ _ ↦ measurableSet_Iio) (fun _ _ ↦ measurableSet_Ioo) hS
          (b₀ := fun _ ↦ y₁) (c₀ := fun p ↦ p.2.2) (by fun_prop) (by fun_prop)
          (fun _ hp ↦ ⟨le_rfl, hp.1.1.le, hp.2.2.1.le, hp.2.2.2.le⟩) (c := f y₁ * f z₂)
          (g := fun x ↦ f y₁ * f z₂ / cdf μ y₁ * (f x / (cdf μ x * (1 - cdf μ x))))
          (φ := f) (ψ := fun z₁ ↦ f z₁ / (1 - cdf μ z₁)) ?_ ?_]
        · have hcongr : EqOn
              (fun x ↦ (f y₁ * f z₂ / cdf μ y₁ * (f x / (cdf μ x * (1 - cdf μ x)))) *
                (∫ u in Iio y₁, f u) * ∫ v in Ioo x z₂, f v / (1 - cdf μ v))
              (fun x ↦ -(f y₁ * f z₂ * (f x / (cdf μ x * (1 - cdf μ x)) *
                Real.log ((1 - cdf μ z₂) / (1 - cdf μ x))))) (Ioo y₁ z₂) := fun x hx ↦ by
            dsimp only
            have hx_sub : 0 < 1 - cdf μ x := sub_pos.mpr ((monotone_cdf μ hx.2.le).trans_lt hz₂_lt)
            have hz₂_sub : 0 < 1 - cdf μ z₂ := sub_pos.mpr hz₂_lt
            have hy₁_ne : cdf μ y₁ ≠ 0 := hy₁_pos.ne'
            rw [integral_Iio_eq_cdf hμ hf hnn y₁,
              integral_Ioo_div_one_sub_cdf_eq_log_div hμ hf hnn hx.2.le hz₂_lt,
              Real.log_div hx_sub.ne' hz₂_sub.ne', Real.log_div hz₂_sub.ne' hx_sub.ne']
            field_simp; ring
          rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_neg, integral_const_mul]
        · simp_rw [continuousJointRecordPDF3_def]
          exact congr_fun (ite_eq_indicator_of_iff
            (fun q ↦ ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h2, h3.trans h4⟩, h1, h3, h4⟩,
              fun ⟨⟨h2, _⟩, h1, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩) (fun _ _ ↦ by ring))
        · intro p hp; rw [continuousJointRecordPDF3_def]
          simp only [mem_Iio.mp hp.2.1, hp.1.1, hp.2.2.1, hp.2.2.2, and_self, ↓reduceIte]
          rw [continuousRecordKernel3_eq_inv_prod hy₁_pos (monotone_cdf μ hp.1.1.le)
            (monotone_cdf μ hp.2.2.1.le) ((monotone_cdf μ hp.2.2.2.le).trans_lt hz₂_lt)]
          simp only [div_eq_mul_inv, mul_inv]; ring
  · have hnot : ∀ p : ℝ × ℝ × ℝ,
        continuousJointRecordPDF3 f (cdf μ) p.1 y₁ p.2.1 p.2.2 z₂ = 0 := fun p ↦ by
      simp [continuousJointRecordPDF3_def, show ¬ (p.2.1 < y₁ ∧ y₁ < p.1 ∧ p.1 < p.2.2 ∧
        p.2.2 < z₂) from fun h ↦ hyz (h.2.1.trans (h.2.2.1.trans h.2.2.2))]
    simp [hnot]

/-- Almost-everywhere triple-integral marginal of `continuousJointRecordPDF3` over `(x, y₂, z₁)`,
recovering `continuousLower2Upper3PDF`. -/
theorem ae_integral_continuousJointRecordPDF3_eq_continuousLower2Upper3PDF
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f) :
    (fun q : ℝ × ℝ ↦
      ∫ p : ℝ × ℝ × ℝ, continuousJointRecordPDF3 f (cdf μ) p.1 q.1 p.2.1 p.2.2 q.2) =ᵐ[volume]
      fun q : ℝ × ℝ ↦ continuousLower2Upper3PDF f (cdf μ) q.1 q.2 := by
  filter_upwards [ae_prod_pair (ae_eq_zero_or_cdf_pos_and_lt_one hμ hf hnn)] with q hq
  exact integral_continuousJointRecordPDF3_eq_continuousLower2Upper3PDF hμ hf hnn
    (hq.1.imp_right And.left) (hq.2.imp_right And.right)

/-- Pointwise triple-integral marginal of `continuousJointRecordPDF3` over `(x, y₁, z₂)`,
recovering `continuousLower3Upper2PDF`. -/
theorem integral_continuousJointRecordPDF3_eq_continuousLower3Upper2PDF
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {y₂ z₁ : ℝ} (hy₂ : f y₂ = 0 ∨ 0 < cdf μ y₂) (hz₁ : f z₁ = 0 ∨ cdf μ z₁ < 1) :
    ∫ p : ℝ × ℝ × ℝ, continuousJointRecordPDF3 f (cdf μ) p.1 p.2.1 y₂ z₁ p.2.2 =
      continuousLower3Upper2PDF f (cdf μ) y₂ z₁ := by
  rw [continuousLower3Upper2PDF_def]
  split_ifs with hyz
  · rcases hy₂ with hfy₂ | hy₂_pos
    · simp [continuousJointRecordPDF3_def, hfy₂]
    · rcases hz₁ with hfz₁ | hz₁_lt
      · simp [continuousJointRecordPDF3_def, hfz₁]
      · have hS : MeasurableSet {p : ℝ × ℝ × ℝ |
            p.1 ∈ Ioo y₂ z₁ ∧ p.2.1 ∈ Ioo y₂ p.1 ∧ p.2.2 ∈ Ioi z₁} :=
          (measurable_fst measurableSet_Ioo).inter <|
            ((measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
              (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst)).inter
              ((measurable_snd.comp measurable_snd) measurableSet_Ioi)
        rw [integral_triple_fiber hμ hf hnn hy₂_pos hz₁_lt
          (A := fun x ↦ Ioo y₂ x) (B := fun _ ↦ Ioi z₁)
          (fun _ _ ↦ measurableSet_Ioo) (fun _ _ ↦ measurableSet_Ioi) hS
          (b₀ := fun p ↦ p.2.1) (c₀ := fun _ ↦ z₁) (by fun_prop) (by fun_prop)
          (fun _ hp ↦ ⟨hp.2.1.1.le, hp.2.1.2.le, hp.1.2.le, le_rfl⟩) (c := f y₂ * f z₁)
          (g := fun x ↦ f y₂ * f z₁ / (1 - cdf μ z₁) * (f x / (cdf μ x * (1 - cdf μ x))))
          (φ := fun y₁ ↦ f y₁ / cdf μ y₁) (ψ := f) ?_ ?_]
        · have hcongr : EqOn
              (fun x ↦ (f y₂ * f z₁ / (1 - cdf μ z₁) * (f x / (cdf μ x * (1 - cdf μ x)))) *
                (∫ u in Ioo y₂ x, f u / cdf μ u) * ∫ v in Ioi z₁, f v)
              (fun x ↦ -(f y₂ * f z₁ * (f x / (cdf μ x * (1 - cdf μ x)) *
                Real.log (cdf μ y₂ / cdf μ x)))) (Ioo y₂ z₁) := fun x hx ↦ by
            dsimp only
            have hx_pos : 0 < cdf μ x := hy₂_pos.trans_le (monotone_cdf μ hx.1.le)
            have hz₁_ne : 1 - cdf μ z₁ ≠ 0 := (sub_pos.mpr hz₁_lt).ne'
            rw [integral_Ioo_div_cdf_eq_log_div hμ hf hnn hx.1.le hy₂_pos,
              integral_Ioi_eq_one_sub_cdf hμ hf hnn z₁,
              Real.log_div hx_pos.ne' hy₂_pos.ne', Real.log_div hy₂_pos.ne' hx_pos.ne']
            field_simp; ring
          rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_neg, integral_const_mul]
        · simp_rw [continuousJointRecordPDF3_def]
          exact congr_fun (ite_eq_indicator_of_iff
            (fun q ↦ ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1.trans h2, h3⟩, ⟨h1, h2⟩, h4⟩,
              fun ⟨⟨_, h3⟩, ⟨h1, h2⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩) (fun _ _ ↦ by ring))
        · intro p hp; rw [continuousJointRecordPDF3_def]
          simp only [hp.2.1.1, hp.2.1.2, hp.1.2, mem_Ioi.mp hp.2.2, and_self, ↓reduceIte]
          rw [continuousRecordKernel3_eq_inv_prod
            (hy₂_pos.trans_le (monotone_cdf μ hp.2.1.1.le))
            (monotone_cdf μ hp.2.1.2.le) (monotone_cdf μ hp.1.2.le) hz₁_lt]
          simp only [div_eq_mul_inv, mul_inv]; ring
  · have hnot : ∀ p : ℝ × ℝ × ℝ,
        continuousJointRecordPDF3 f (cdf μ) p.1 p.2.1 y₂ z₁ p.2.2 = 0 := fun p ↦ by
      simp [continuousJointRecordPDF3_def, show ¬ (y₂ < p.2.1 ∧ p.2.1 < p.1 ∧ p.1 < z₁ ∧
        z₁ < p.2.2) from fun h ↦ hyz ((h.1.trans h.2.1).trans h.2.2.1)]
    simp [hnot]

/-- Almost-everywhere triple-integral marginal of `continuousJointRecordPDF3` over `(x, y₁, z₂)`,
recovering `continuousLower3Upper2PDF`. -/
theorem ae_integral_continuousJointRecordPDF3_eq_continuousLower3Upper2PDF
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f) :
    (fun q : ℝ × ℝ ↦
      ∫ p : ℝ × ℝ × ℝ, continuousJointRecordPDF3 f (cdf μ) p.1 p.2.1 q.1 q.2 p.2.2) =ᵐ[volume]
      fun q : ℝ × ℝ ↦ continuousLower3Upper2PDF f (cdf μ) q.1 q.2 := by
  filter_upwards [ae_prod_pair (ae_eq_zero_or_cdf_pos_and_lt_one hμ hf hnn)] with q hq
  exact integral_continuousJointRecordPDF3_eq_continuousLower3Upper2PDF hμ hf hnn
    (hq.1.imp_right And.left) (hq.2.imp_right And.right)

/-- Pointwise triple-integral marginal of `continuousJointRecordPDF3` over `(x, y₁, z₁)`,
recovering `continuousLower3Upper3PDF`. -/
theorem integral_continuousJointRecordPDF3_eq_continuousLower3Upper3PDF
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f)
    {y₂ z₂ : ℝ} (hy₂ : f y₂ = 0 ∨ 0 < cdf μ y₂) (hz₂ : f z₂ = 0 ∨ cdf μ z₂ < 1) :
    ∫ p : ℝ × ℝ × ℝ, continuousJointRecordPDF3 f (cdf μ) p.1 p.2.1 y₂ p.2.2 z₂ =
      continuousLower3Upper3PDF f (cdf μ) y₂ z₂ := by
  rw [continuousLower3Upper3PDF_def]
  split_ifs with hyz
  · rcases hy₂ with hfy₂ | hy₂_pos
    · simp [continuousJointRecordPDF3_def, hfy₂]
    · rcases hz₂ with hfz₂ | hz₂_lt
      · simp [continuousJointRecordPDF3_def, hfz₂]
      · have hS : MeasurableSet {p : ℝ × ℝ × ℝ |
            p.1 ∈ Ioo y₂ z₂ ∧ p.2.1 ∈ Ioo y₂ p.1 ∧ p.2.2 ∈ Ioo p.1 z₂} :=
          (measurable_fst measurableSet_Ioo).inter <|
            ((measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
              (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst)).inter <|
              (measurableSet_lt measurable_fst (measurable_snd.comp measurable_snd)).inter
                (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_const)
        rw [integral_triple_fiber hμ hf hnn hy₂_pos hz₂_lt
          (A := fun x ↦ Ioo y₂ x) (B := fun x ↦ Ioo x z₂)
          (fun _ _ ↦ measurableSet_Ioo) (fun _ _ ↦ measurableSet_Ioo) hS
          (b₀ := fun p ↦ p.2.1) (c₀ := fun p ↦ p.2.2) (by fun_prop) (by fun_prop)
          (fun _ hp ↦ ⟨hp.2.1.1.le, hp.2.1.2.le, hp.2.2.1.le, hp.2.2.2.le⟩) (c := f y₂ * f z₂)
          (g := fun x ↦ f y₂ * f z₂ * (f x / (cdf μ x * (1 - cdf μ x))))
          (φ := fun y₁ ↦ f y₁ / cdf μ y₁) (ψ := fun z₁ ↦ f z₁ / (1 - cdf μ z₁)) ?_ ?_]
        · have hcongr : EqOn
              (fun x ↦ (f y₂ * f z₂ * (f x / (cdf μ x * (1 - cdf μ x)))) *
                (∫ u in Ioo y₂ x, f u / cdf μ u) * ∫ v in Ioo x z₂, f v / (1 - cdf μ v))
              (fun x ↦ f y₂ * f z₂ * (f x / (cdf μ x * (1 - cdf μ x)) *
                Real.log (cdf μ y₂ / cdf μ x) * Real.log ((1 - cdf μ z₂) / (1 - cdf μ x))))
              (Ioo y₂ z₂) := fun x hx ↦ by
            dsimp only
            have hx_pos : 0 < cdf μ x := hy₂_pos.trans_le (monotone_cdf μ hx.1.le)
            have hx_sub : 0 < 1 - cdf μ x := sub_pos.mpr ((monotone_cdf μ hx.2.le).trans_lt hz₂_lt)
            have hz₂_sub : 0 < 1 - cdf μ z₂ := sub_pos.mpr hz₂_lt
            rw [integral_Ioo_div_cdf_eq_log_div hμ hf hnn hx.1.le hy₂_pos,
              integral_Ioo_div_one_sub_cdf_eq_log_div hμ hf hnn hx.2.le hz₂_lt,
              Real.log_div hx_pos.ne' hy₂_pos.ne', Real.log_div hy₂_pos.ne' hx_pos.ne',
              Real.log_div hx_sub.ne' hz₂_sub.ne', Real.log_div hz₂_sub.ne' hx_sub.ne']
            ring
          rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul]
        · simp_rw [continuousJointRecordPDF3_def]
          exact congr_fun (ite_eq_indicator_of_iff
            (fun q ↦ ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1.trans h2, h3.trans h4⟩, ⟨h1, h2⟩, ⟨h3, h4⟩⟩,
              fun ⟨_, ⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨h1, h2, h3, h4⟩⟩) (fun _ _ ↦ by ring))
        · intro p hp; rw [continuousJointRecordPDF3_def]
          simp only [hp.2.1.1, hp.2.1.2, hp.2.2.1, hp.2.2.2, and_self, ↓reduceIte]
          rw [continuousRecordKernel3_eq_inv_prod
            (hy₂_pos.trans_le (monotone_cdf μ hp.2.1.1.le))
            (monotone_cdf μ hp.2.1.2.le) (monotone_cdf μ hp.2.2.1.le)
            ((monotone_cdf μ hp.2.2.2.le).trans_lt hz₂_lt)]
          simp only [div_eq_mul_inv, mul_inv]; ring
  · have hnot : ∀ p : ℝ × ℝ × ℝ,
        continuousJointRecordPDF3 f (cdf μ) p.1 p.2.1 y₂ p.2.2 z₂ = 0 := fun p ↦ by
      simp [continuousJointRecordPDF3_def, show ¬ (y₂ < p.2.1 ∧ p.2.1 < p.1 ∧ p.1 < p.2.2 ∧
        p.2.2 < z₂) from fun h ↦ hyz ((h.1.trans h.2.1).trans (h.2.2.1.trans h.2.2.2))]
    simp [hnot]

/-- Almost-everywhere triple-integral marginal of `continuousJointRecordPDF3` over `(x, y₁, z₁)`,
recovering `continuousLower3Upper3PDF`. -/
theorem ae_integral_continuousJointRecordPDF3_eq_continuousLower3Upper3PDF
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hf : AEMeasurable f volume) (hnn : 0 ≤ᵐ[volume] f) :
    (fun q : ℝ × ℝ ↦
      ∫ p : ℝ × ℝ × ℝ, continuousJointRecordPDF3 f (cdf μ) p.1 p.2.1 q.1 p.2.2 q.2) =ᵐ[volume]
      fun q : ℝ × ℝ ↦ continuousLower3Upper3PDF f (cdf μ) q.1 q.2 := by
  filter_upwards [ae_prod_pair (ae_eq_zero_or_cdf_pos_and_lt_one hμ hf hnn)] with q hq
  exact integral_continuousJointRecordPDF3_eq_continuousLower3Upper3PDF hμ hf hnn
    (hq.1.imp_right And.left) (hq.2.imp_right And.right)

end MarginalIntegrals

/-! ### 4. Coordinate-Projection Marginal `HasLaw` Transfer -/

section CoordinateProjection

/-- Coordinate-projection density law transfer: if `Z` has density `g` with respect to `volume` on
`E` under a finite measure `P`, `e : E ≃ᵐ α × β` preserves `volume`, and the fiber integral
`a ↦ ∫ b, g (e.symm (a, b))` agrees `volume`-a.e. with a nonnegative `volume`-a.e. measurable
function `h`, then `Prod.fst ∘ e ∘ Z` has density `h` with respect to `volume` on `α`. -/
theorem hasLaw_comp_fst_withDensity_of_measurePreserving
    {Ω E α β : Type*} [MeasurableSpace Ω] [MeasureSpace E] [MeasureSpace α] [MeasureSpace β]
    [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)]
    {P : Measure Ω} [IsFiniteMeasure P] {Z : Ω → E} {g : E → ℝ} {h : α → ℝ} {e : E ≃ᵐ α × β}
    (hZ : HasLaw Z (volume.withDensity fun q ↦ ENNReal.ofReal (g q)) P)
    (hg_meas : AEMeasurable g volume) (hg_nn : 0 ≤ᵐ[volume] g)
    (he : MeasurePreserving e volume volume)
    (hh : (fun a ↦ ∫ b, g (e.symm (a, b))) =ᵐ[volume] h)
    (hh_meas : AEMeasurable h volume) (hh_nn : 0 ≤ᵐ[volume] h) :
    HasLaw (Prod.fst ∘ e ∘ Z) (volume.withDensity fun a ↦ ENNReal.ofReal (h a)) P := by
  have heZ : AEMeasurable (Prod.fst ∘ e ∘ Z) P :=
    (measurable_fst.comp e.measurable).comp_aemeasurable hZ.aemeasurable
  refine ⟨heZ, ?_⟩
  have hfin_map : IsFiniteMeasure (P.map Z) := Measure.isFiniteMeasure_map P Z
  have hg_int : Integrable g volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hZ.map_eq hg_meas hg_nn
  have hge_int : Integrable (g ∘ e.symm) (volume.prod volume) :=
    he.symm.integrable_comp_emb e.symm.measurableEmbedding |>.mpr hg_int
  have hh_int : Integrable h volume := hge_int.integral_prod_left.congr hh
  have hfin_rhs : IsFiniteMeasure (volume.withDensity fun a ↦ ENNReal.ofReal (h a)) :=
    isFiniteMeasure_withDensity_ofReal hh_int.2
  refine Measure.ext fun s hs ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ s),
    ← ENNReal.ofReal_toReal (measure_ne_top (volume.withDensity _) s)]
  congr 1
  change (P.map ((Prod.fst ∘ e) ∘ Z)).real s =
    (volume.withDensity fun a ↦ ENNReal.ofReal (h a)).real s
  have hmap : P.map ((Prod.fst ∘ e) ∘ Z) =
      (volume.withDensity fun q ↦ ENNReal.ofReal (g q)).map (Prod.fst ∘ e) := by
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_fst.comp e.measurable).aemeasurable
      hZ.aemeasurable, hZ.map_eq]
  rw [hmap, map_measureReal_apply (measurable_fst.comp e.measurable) hs,
    ← integral_indicator_one ((measurable_fst.comp e.measurable) hs),
    ← integral_indicator_one hs,
    TauCeti.Probability.integral_withDensity_ofReal hg_meas hg_nn,
    TauCeti.Probability.integral_withDensity_ofReal hh_meas hh_nn]
  simp only [smul_eq_mul]
  have hind : (fun x ↦ g x * (Prod.fst ∘ e ⁻¹' s).indicator 1 x) =
      fun x ↦ g x * s.indicator 1 (e x).1 := by
    ext x; by_cases hx : (e x).1 ∈ s <;> simp [hx]
  have hpres : ∫ x, g x * s.indicator 1 (e x).1 =
      ∫ p : α × β, g (e.symm p) * s.indicator 1 p.1 ∂(volume.prod volume) := by
    rw [← he.symm.integral_comp e.symm.measurableEmbedding]
    simp only [MeasurableEquiv.apply_symm_apply]; rfl
  have hp_int : Integrable (fun p : α × β ↦ g (e.symm p) * s.indicator 1 p.1)
      (volume.prod volume) := by
    refine hge_int.norm.mono' (hge_int.aestronglyMeasurable.mul
      (((measurable_const.indicator hs).comp measurable_fst).aestronglyMeasurable)) ?_
    exact ae_of_all _ fun p ↦ by by_cases hp : p.1 ∈ s <;> simp [hp]
  rw [hind, hpres, MeasureTheory.integral_prod _ hp_int]
  refine integral_congr_ae ?_
  filter_upwards [hh] with a ha
  rw [integral_mul_const, ha]

end CoordinateProjection

end Papers.arxiv_2109_04577
