module

public import PaperLib.Statistics.Dependence.Copula.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.CondDistrib

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.WithDensity
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Conditional Convolution Method on the Unit Interval (`arXiv:2101.04661v1`)

This module formalizes the conditional convolution method for constructing continuous probability
distributions on `(0, 1)` from bivariate positive random vectors `(X, Y)`, the
Farlie–Gumbel–Morgenstern bivariate density construction, the reflection and multivariate
partial-sum reductions, and the baseline Lindley distribution from Aniket Biswas and Subrata
Chakraborty, *A new method for constructing continuous distributions on the unit interval*
(`arXiv:2101.04661v1`).

## Main declarations

* `margPDFX`, `margPDFY`, `condPDFXGivenY`, `condCDFXGivenY`: marginal and conditional densities
  and conditional cumulative distribution function on `(0, ∞) × (0, ∞)`.
* `convSumPDF`, `convSumPDF_eq_integral_condPDFXGivenY`, `hasLaw_add_withDensity_convSumPDF`,
  `cdf_add_eq_integral_condCDFXGivenY`: convolution density and cumulative distribution function
  of `Z = X + Y` with `HasLaw` and `HasPDF` bridges.
* `condUnitPDF`, `condUnitMeasure`, `condConvSlicePDF`, `condConvKernel`,
  `condDistrib_add_ae_eq_condConvKernel`: unit-interval conditional density and law, Markov slice
  kernel, and `condDistrib` disintegration identification.
* `fgmJointPDF`, `fgmJointMeasure`, `fgmJointMeasure_Iic_prod`: Farlie–Gumbel–Morgenstern
  bivariate density and joint law recovering `ProbabilityTheory.Copula.fgm` on lower quadrants.
* `condUnitPDF_swap`, `map_one_sub_condUnitMeasure`, `partialPosSum`, `complPosSum`: reflection
  `1 - U` and multivariate partial-sum reduction.
* `lindleyPDFReal`, `lindleyPDF`, `lindleyMeasure`: baseline Lindley distribution on `(0, ∞)`.

## Source correspondence

* Section 2 (`Version_1.tex`, lines 62–89): `margPDFX`, `margPDFY`, `condPDFXGivenY`,
  `condCDFXGivenY`; `\label{eq:Fz}`: `cdf_add_eq_iterated_integral`,
  `cdf_add_eq_integral_condCDFXGivenY`, `cdf_add_eq_integral_cdf_mul_of_indepFun`;
  `\label{eq:fz}`: `convSumPDF`, `convSumPDF_eq_integral_condPDFXGivenY`,
  `convSumPDF_eq_integral_condPDFXGivenY_of_pos`, `convSumPDF_prod`,
  `hasLaw_add_withDensity_convSumPDF`, `hasPDF_add_of_jointDensity`, `pdf_add_ae_eq_convSumPDF`,
  `hasLaw_add_withDensity_convSumPDF_prod`; `\label{eq:fu}`: `condUnitPDF`, `condUnitMeasure`,
  `isProbabilityMeasure_condUnitMeasure`, `cdf_condUnitMeasure_of_mem_Icc`, `condConvSlicePDF`,
  `condConvKernel`, `compProd_map_add_condConvKernel`, `condDistrib_add_ae_eq_condConvKernel`;
  `\label{eq:fgm}`: `fgmJointPDF`, `fgmJointMeasure`, `margPDFX_fgmJointPDF`,
  `margPDFY_fgmJointPDF`, `isProbabilityMeasure_fgmJointMeasure`, `fgmJointMeasure_Iic_prod`.
* Section 3.2 (`Version_1.tex`, line 149): `lindleyPDFReal`, `lindleyPDF`, `lindleyMeasure`,
  `lindleyMeasure_eq_add_smul`, `isProbabilityMeasure_lindleyMeasure`,
  `cdf_lindleyMeasure_of_nonneg`.
* Section 5 (`Version_1.tex`, lines 370–372): `condUnitPDF_swap`, `map_one_sub_condUnitMeasure`,
  `partialPosSum`, `complPosSum`, `partialPosSum_add_complPosSum`,
  `ae_pos_partialPosSum_complPosSum`, `condDistrib_partialPosSum_sum`.

## Formalization notes

None.
-/

public section
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2101_04661

/-! ### Bivariate Marginals and Conditionals on `(0, ∞) × (0, ∞)` -/

/-- First marginal density `f_X(x) = ∫_{y > 0} f_{X,Y}(x, y) dy` on `(0, ∞) × (0, ∞)`. -/
def margPDFX (fXY : ℝ × ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in Set.Ioi (0 : ℝ), fXY (x, y)

/-- Definitional unfolding of `margPDFX`. -/
theorem margPDFX_def (fXY : ℝ × ℝ → ℝ) (x : ℝ) :
    margPDFX fXY x = ∫ y in Set.Ioi (0 : ℝ), fXY (x, y) := (rfl)

/-- Second marginal density `f_Y(y) = ∫_{x > 0} f_{X,Y}(x, y) dx` on `(0, ∞) × (0, ∞)`. -/
def margPDFY (fXY : ℝ × ℝ → ℝ) (y : ℝ) : ℝ := ∫ x in Set.Ioi (0 : ℝ), fXY (x, y)

/-- Definitional unfolding of `margPDFY`. -/
theorem margPDFY_def (fXY : ℝ × ℝ → ℝ) (y : ℝ) :
    margPDFY fXY y = ∫ x in Set.Ioi (0 : ℝ), fXY (x, y) := (rfl)

/-- Conditional density `f_{X|Y}(x | y) = f_{X,Y}(x, y) / f_Y(y)` of `X` given `Y = y`. -/
def condPDFXGivenY (fXY : ℝ × ℝ → ℝ) (y x : ℝ) : ℝ := fXY (x, y) / margPDFY fXY y

/-- Definitional unfolding of `condPDFXGivenY`. -/
theorem condPDFXGivenY_def (fXY : ℝ × ℝ → ℝ) (y x : ℝ) :
    condPDFXGivenY fXY y x = fXY (x, y) / margPDFY fXY y := (rfl)

/-- Conditional cumulative distribution function `F_{X|Y}(x | y) = ∫_0^x f_{X|Y}(t | y) dt` for
`x > 0`, extended by `0` on `(-∞, 0]`. -/
def condCDFXGivenY (fXY : ℝ × ℝ → ℝ) (y x : ℝ) : ℝ :=
  if 0 < x then ∫ t in (0 : ℝ)..x, condPDFXGivenY fXY y t else 0

/-- Definitional unfolding of `condCDFXGivenY`. -/
theorem condCDFXGivenY_def (fXY : ℝ × ℝ → ℝ) (y x : ℝ) :
    condCDFXGivenY fXY y x =
      if 0 < x then ∫ t in (0 : ℝ)..x, condPDFXGivenY fXY y t else 0 := (rfl)

/-- `condCDFXGivenY` vanishes for `x ≤ 0`. -/
@[simp, grind =] theorem condCDFXGivenY_of_nonpos (fXY : ℝ × ℝ → ℝ) (y : ℝ) {x : ℝ} (hx : x ≤ 0) :
    condCDFXGivenY fXY y x = 0 := by rw [condCDFXGivenY_def, ite_eq_right (not_lt.mpr hx)]

/-- Evaluation of `condCDFXGivenY` for `0 < x`. -/
theorem condCDFXGivenY_of_pos (fXY : ℝ × ℝ → ℝ) (y : ℝ) {x : ℝ} (hx : 0 < x) :
    condCDFXGivenY fXY y x = ∫ t in (0 : ℝ)..x, condPDFXGivenY fXY y t := by
  rw [condCDFXGivenY_def, ite_eq_left hx]

/-! ### Sum Convolution Density, CDF, and `HasLaw` / `HasPDF` Bridges -/

private lemma setIntegral_Iic_eq_intervalIntegral {g : ℝ → ℝ} (hg : ∀ x ≤ 0, g x = 0) {b : ℝ}
    (hb : 0 ≤ b) : ∫ x in Set.Iic b, g x = ∫ x in (0 : ℝ)..b, g x := by
  rw [intervalIntegral.integral_of_le hb, ← integral_indicator measurableSet_Iic,
    ← integral_indicator measurableSet_Ioc]
  congr 1 with x; by_cases hx0 : x ≤ 0
  · have hnot : x ∉ Set.Ioc (0 : ℝ) b := fun h ↦ not_lt.mpr hx0 h.1
    by_cases hxb : x ∈ Set.Iic b <;> simp [hnot, hxb, hg x hx0]
  · by_cases hxb : x ≤ b
    · simp [Set.mem_Iic.mpr hxb, Set.mem_Ioc.mpr ⟨lt_of_not_ge hx0, hxb⟩]
    · have h1 : x ∉ Set.Iic b := hxb
      have h2 : x ∉ Set.Ioc (0 : ℝ) b := fun h ↦ hxb h.2
      simp [h1, h2]

private lemma setIntegral_Ioi_eq_integral {g : ℝ → ℝ} (hg : ∀ x ≤ 0, g x = 0) :
    ∫ x in Set.Ioi (0 : ℝ), g x = ∫ x, g x := by
  rw [← integral_indicator measurableSet_Ioi]; congr 1 with x
  by_cases hx : 0 < x
  · simp [Set.mem_Ioi.mpr hx]
  · simp [hx, hg x (le_of_not_gt hx)]

/-- Convolution density `f_Z(z) = ∫_0^z f_{X,Y}(z - y, y) dy` of `Z = X + Y` for `z > 0`,
extended by `0` on `(-∞, 0]`. -/
def convSumPDF (fXY : ℝ × ℝ → ℝ) (z : ℝ) : ℝ :=
  if 0 < z then ∫ y in (0 : ℝ)..z, fXY (z - y, y) else 0

/-- Definitional unfolding of `convSumPDF`. -/
theorem convSumPDF_def (fXY : ℝ × ℝ → ℝ) (z : ℝ) :
    convSumPDF fXY z = if 0 < z then ∫ y in (0 : ℝ)..z, fXY (z - y, y) else 0 := (rfl)

/-- `convSumPDF` vanishes for `z ≤ 0`. -/
@[simp, grind =] theorem convSumPDF_of_nonpos (fXY : ℝ × ℝ → ℝ) {z : ℝ} (hz : z ≤ 0) :
    convSumPDF fXY z = 0 := by rw [convSumPDF_def, ite_eq_right (not_lt.mpr hz)]

/-- Evaluation of `convSumPDF` for `0 < z`. -/
theorem convSumPDF_of_pos (fXY : ℝ × ℝ → ℝ) {z : ℝ} (hz : 0 < z) :
    convSumPDF fXY z = ∫ y in (0 : ℝ)..z, fXY (z - y, y) := by rw [convSumPDF_def, ite_eq_left hz]

private lemma integral_Ioo_sub_eq_convSumPDF (fXY : ℝ × ℝ → ℝ) {z : ℝ} (hz : 0 < z) :
    ∫ u in Set.Ioo (0 : ℝ) z, fXY (u, z - u) = convSumPDF fXY z := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.le,
    convSumPDF_of_pos fXY hz]
  simpa [sub_sub_cancel] using
    (intervalIntegral.integral_comp_sub_left (a := 0) (b := z) (fun y ↦ fXY (y, z - y)) z).symm

/-- If `fXY` is nonnegative on `(0, ∞) × (0, ∞)`, then `convSumPDF fXY` is nonnegative on `ℝ`. -/
theorem convSumPDF_nonneg {fXY : ℝ × ℝ → ℝ}
    (hnn : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), 0 ≤ fXY p) (z : ℝ) :
    0 ≤ convSumPDF fXY z := by
  by_cases hz : 0 < z
  · rw [← integral_Ioo_sub_eq_convSumPDF fXY hz]
    exact setIntegral_nonneg measurableSet_Ioo fun u hu ↦ hnn (u, z - u) ⟨hu.1, sub_pos.mpr hu.2⟩
  · rw [convSumPDF_of_nonpos fXY (le_of_not_gt hz)]

/-- If `fXY` is jointly measurable on `ℝ × ℝ`, then `convSumPDF fXY` is measurable on `ℝ`. -/
@[fun_prop] theorem measurable_convSumPDF {fXY : ℝ × ℝ → ℝ} (hf : Measurable fXY) :
    Measurable (convSumPDF fXY) := by
  have hslice : Measurable fun p : ℝ × ℝ ↦
      if 0 < p.2 ∧ p.2 ≤ p.1 then fXY (p.1 - p.2, p.2) else 0 :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst))
      (hf.comp ((measurable_fst.sub measurable_snd).prodMk measurable_snd)) measurable_const
  have heq : convSumPDF fXY = fun z : ℝ ↦
      if 0 < z then ∫ y : ℝ, (if 0 < y ∧ y ≤ z then fXY (z - y, y) else 0) else 0 := by
    ext z; rw [convSumPDF_def]; split_ifs with hz
    · rw [intervalIntegral.integral_of_le hz.le, ← integral_indicator measurableSet_Ioc]
      congr 1 with y; by_cases hy : 0 < y ∧ y ≤ z <;> simp [Set.mem_Ioc, hy]
    · rfl
  rw [heq]
  exact Measurable.ite measurableSet_Ioi
    (hslice.stronglyMeasurable.integral_prod_right').measurable measurable_const

/-- Swapping the two coordinates of `fXY` leaves `convSumPDF` unchanged. -/
theorem convSumPDF_swap (fXY : ℝ × ℝ → ℝ) (z : ℝ) :
    convSumPDF (fun p ↦ fXY p.swap) z = convSumPDF fXY z := by
  by_cases hz : 0 < z
  · rw [convSumPDF_of_pos _ hz, ← integral_Ioo_sub_eq_convSumPDF fXY hz,
      intervalIntegral.integral_of_le hz.le, integral_Ioc_eq_integral_Ioo]; rfl
  · simp [convSumPDF_of_nonpos _ (le_of_not_gt hz)]

private lemma eq_zero_on_Ioi_of_setIntegral_eq_zero {g : ℝ → ℝ} (hcont : ContinuousOn g (Set.Ioi 0))
    (hnn : ∀ x > 0, 0 ≤ g x) (hint : IntegrableOn g (Set.Ioi 0))
    (hzero : ∫ x in Set.Ioi (0 : ℝ), g x = 0) {x : ℝ} (hx : 0 < x) : g x = 0 := by
  have hae : g =ᵐ[volume.restrict (Set.Ioi 0)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hnn)) hint).mp hzero
  by_contra hne
  obtain ⟨U, hUopen, hxU, hUsub⟩ := mem_nhdsWithin.mp
    (hcont x hx (isOpen_Ioi.mem_nhds (lt_of_le_of_ne (hnn x hx) (Ne.symm hne))))
  have hvol_pos : 0 < volume (U ∩ Set.Ioi 0) :=
    (hUopen.inter isOpen_Ioi).measure_pos volume ⟨x, hxU, hx⟩
  have hvol_zero : volume (U ∩ Set.Ioi 0) = 0 := by
    refine measure_mono_null (t := {t : ℝ | g t ≠ 0} ∩ Set.Ioi 0)
      (fun t ht ↦ ⟨(hUsub ht).ne', ht.2⟩) ?_
    rwa [← Measure.restrict_apply' measurableSet_Ioi]
  exact hvol_pos.ne' hvol_zero

/-- Conditional representation of `convSumPDF` when `margPDFY` is nonzero throughout `(0, z)`. -/
theorem convSumPDF_eq_integral_condPDFXGivenY_of_pos {fXY : ℝ × ℝ → ℝ} {z : ℝ} (hz : 0 < z)
    (hmarg : ∀ y ∈ Set.Ioo 0 z, margPDFY fXY y ≠ 0) :
    convSumPDF fXY z = ∫ y in (0 : ℝ)..z, condPDFXGivenY fXY y (z - y) * margPDFY fXY y := by
  rw [convSumPDF_of_pos fXY hz]; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne z] with y hyz hy
  rw [Set.uIoc_of_le hz.le] at hy
  rw [condPDFXGivenY_def, div_mul_cancel₀ _ (hmarg y ⟨hy.1, lt_of_le_of_ne hy.2 hyz⟩)]

/-- Conditional representation of `convSumPDF` under slicewise continuity, nonnegativity, and
integrability on `(0, ∞)`. -/
theorem convSumPDF_eq_integral_condPDFXGivenY {fXY : ℝ × ℝ → ℝ} {z : ℝ} (hz : 0 < z)
    (hcont : ∀ y ∈ Set.Ioo 0 z, ContinuousOn (fun x ↦ fXY (x, y)) (Set.Ioi 0))
    (hnn : ∀ x > 0, ∀ y ∈ Set.Ioo 0 z, 0 ≤ fXY (x, y))
    (hint : ∀ y ∈ Set.Ioo 0 z, IntegrableOn (fun x ↦ fXY (x, y)) (Set.Ioi 0)) :
    convSumPDF fXY z = ∫ y in (0 : ℝ)..z, condPDFXGivenY fXY y (z - y) * margPDFY fXY y := by
  rw [convSumPDF_of_pos fXY hz]; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne z] with y hyz hy
  rw [Set.uIoc_of_le hz.le] at hy
  have hyoo : y ∈ Set.Ioo 0 z := ⟨hy.1, lt_of_le_of_ne hy.2 hyz⟩
  by_cases hm : margPDFY fXY y = 0
  · rw [eq_zero_on_Ioi_of_setIntegral_eq_zero (hcont y hyoo) (fun x hx ↦ hnn x hx y hyoo)
      (hint y hyoo) hm (sub_pos.mpr hyoo.2), hm, mul_zero]
  · rw [condPDFXGivenY_def, div_mul_cancel₀ _ hm]

/-- Product-density specialization of `convSumPDF` for `0 < z`. -/
theorem convSumPDF_prod (fX fY : ℝ → ℝ) {z : ℝ} (hz : 0 < z) :
    convSumPDF (fun p ↦ fX p.1 * fY p.2) z = ∫ y in (0 : ℝ)..z, fX (z - y) * fY y :=
  convSumPDF_of_pos _ hz

private lemma map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (g : α → ℝ≥0∞) :
    (μ.withDensity g).map e = ν.withDensity (g ∘ e.symm) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs,
    he.lintegral_map_equiv (s.indicator (g ∘ e.symm)) e]
  congr 1 with p; by_cases hp : e p ∈ s <;> simp [hp]

private def shearSumSnd : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun p := (p.1 + p.2, p.2)
  invFun q := (q.1 - q.2, q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

private lemma measurePreserving_shearSumSnd :
    MeasurePreserving shearSumSnd (volume : Measure (ℝ × ℝ)) volume := by
  rw [Measure.volume_eq_prod]; exact measurePreserving_add_prod volume volume

private def shearSumFst : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun p := (p.1 + p.2, p.1)
  invFun q := (q.2, q.1 - q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

private lemma measurePreserving_shearSumFst :
    MeasurePreserving shearSumFst (volume : Measure (ℝ × ℝ)) volume := by
  have heq : (shearSumFst : ℝ × ℝ → ℝ × ℝ) =
      (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.2)) ∘ Prod.swap := by ext p <;> simp [shearSumFst, add_comm]
  refine ⟨shearSumFst.measurable, ?_⟩; rw [heq, Measure.volume_eq_prod]
  exact ((measurePreserving_add_prod (volume : Measure ℝ) volume).comp
    Measure.measurePreserving_swap).map_eq

private lemma map_add_withDensity_lintegral {fXY : ℝ × ℝ → ℝ} (hf : Measurable fXY) :
    (volume.withDensity (fun p ↦ ENNReal.ofReal (fXY p))).map (fun p : ℝ × ℝ ↦ p.1 + p.2) =
      volume.withDensity (fun z ↦ ∫⁻ y : ℝ, ENNReal.ofReal (fXY (z - y, y))) := by
  have hcomp : (fun p : ℝ × ℝ ↦ p.1 + p.2) = Prod.fst ∘ shearSumSnd := rfl
  rw [hcomp, ← Measure.map_map measurable_fst shearSumSnd.measurable,
    map_withDensity_equiv shearSumSnd measurePreserving_shearSumSnd]
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs]
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set ℝ) := by ext q; simp
  rw [hpre, Measure.volume_eq_prod, ← lintegral_indicator (hs.prod MeasurableSet.univ),
    lintegral_prod _ (by
      have hm : Measurable (fun q : ℝ × ℝ ↦ ENNReal.ofReal (fXY (shearSumSnd.symm q))) :=
        (hf.comp shearSumSnd.symm.measurable).ennreal_ofReal
      exact (hm.indicator (hs.prod MeasurableSet.univ)).aemeasurable),
    ← lintegral_indicator hs]
  congr 1 with z; by_cases hz : z ∈ s <;> simp [hz, shearSumSnd]

private lemma lintegral_slice_eq_ofReal_convSumPDF {fXY : ℝ × ℝ → ℝ} (hnn : ∀ p, 0 ≤ fXY p)
    (hsupp : ∀ p, p ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) → fXY p = 0)
    {z : ℝ} (hint : Integrable (fun y : ℝ ↦ fXY (z - y, y)) volume) :
    (∫⁻ y : ℝ, ENNReal.ofReal (fXY (z - y, y))) = ENNReal.ofReal (convSumPDF fXY z) := by
  by_cases hz : 0 < z
  · have hrestrict : (∫⁻ y : ℝ, ENNReal.ofReal (fXY (z - y, y))) =
        ∫⁻ y in Set.Ioc (0 : ℝ) z, ENNReal.ofReal (fXY (z - y, y)) := by
      rw [← lintegral_indicator measurableSet_Ioc]; congr 1 with y
      by_cases hy : y ∈ Set.Ioc (0 : ℝ) z
      · simp [hy]
      · simp [hy, hsupp (z - y, y) (fun hp ↦ hy ⟨hp.2, (sub_pos.mp hp.1).le⟩)]
    rw [hrestrict, ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (ae_of_all _ fun y ↦ hnn _), convSumPDF_of_pos fXY hz, intervalIntegral.integral_of_le hz.le]
  · rw [convSumPDF_of_nonpos fXY (le_of_not_gt hz), ENNReal.ofReal_zero]
    have hzero : ∀ y : ℝ, ENNReal.ofReal (fXY (z - y, y)) = 0 := fun y ↦ by
      rw [hsupp (z - y, y) (fun hp ↦ hz ((add_pos hp.1 hp.2).trans_eq (sub_add_cancel z y))),
        ENNReal.ofReal_zero]
    simp [hzero]

/-- If `(X, Y)` has joint density `fXY` supported on `(0, ∞) × (0, ∞)` on a finite measure space,
then `X + Y` has law with density `convSumPDF fXY`. -/
theorem hasLaw_add_withDensity_convSumPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} {fXY : ℝ × ℝ → ℝ}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (volume.withDensity (fun p ↦ ENNReal.ofReal (fXY p))) P)
    (hf : Measurable fXY) (hnn : ∀ p, 0 ≤ fXY p)
    (hsupp : ∀ p, p ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) → fXY p = 0) :
    HasLaw (fun ω ↦ X ω + Y ω)
      (volume.withDensity (fun z ↦ ENNReal.ofReal (convSumPDF fXY z))) P := by
  have : IsFiniteMeasure (volume.withDensity (fun p ↦ ENNReal.ofReal (fXY p))) :=
    hXY.isFiniteMeasure_iff.mp inferInstance
  have hint_fXY : Integrable fXY volume :=
    TauCeti.Probability.integrable_of_eq_withDensity rfl hf.aemeasurable (ae_of_all _ hnn)
  have hint_shear : Integrable (fun q : ℝ × ℝ ↦ fXY (q.1 - q.2, q.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (measurePreserving_shearSumSnd.symm shearSumSnd).integrable_comp_emb
      shearSumSnd.symm.measurableEmbedding |>.mpr hint_fXY
  refine HasLaw.fun_comp (Y := fun p : ℝ × ℝ ↦ p.1 + p.2)
    ⟨(measurable_fst.add measurable_snd).aemeasurable, ?_⟩ hXY
  rw [map_add_withDensity_lintegral hf]; refine withDensity_congr_ae ?_
  filter_upwards [hint_shear.prod_right_ae] with z hz
  exact lintegral_slice_eq_ofReal_convSumPDF hnn hsupp hz

/-- If `(X, Y)` has a nonnegative measurable joint density `fXY` on `ℝ × ℝ`, then `X + Y` admits a
probability density function with respect to Lebesgue measure. -/
theorem hasPDF_add_of_jointDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}
    {fXY : ℝ × ℝ → ℝ}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (volume.withDensity (fun p ↦ ENNReal.ofReal (fXY p))) P)
    (hf : Measurable fXY) : HasPDF (fun ω ↦ X ω + Y ω) P := by
  have hlaw : HasLaw (fun ω ↦ X ω + Y ω)
      (volume.withDensity (fun z ↦ ∫⁻ y : ℝ, ENNReal.ofReal (fXY (z - y, y)))) P :=
    HasLaw.fun_comp (Y := fun p : ℝ × ℝ ↦ p.1 + p.2)
      ⟨(measurable_fst.add measurable_snd).aemeasurable, map_add_withDensity_lintegral hf⟩ hXY
  have hm : Measurable fun z : ℝ ↦ ∫⁻ y : ℝ, ENNReal.ofReal (fXY (z - y, y)) :=
    ((hf.comp ((measurable_fst.sub measurable_snd).prodMk measurable_snd)).ennreal_ofReal)
      |>.lintegral_prod_right'
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity hm.aemeasurable hlaw

/-- Almost-everywhere identification of `pdf (X + Y)` with `ENNReal.ofReal ∘ convSumPDF fXY` on a
finite measure space. -/
theorem pdf_add_ae_eq_convSumPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} {fXY : ℝ × ℝ → ℝ}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (volume.withDensity (fun p ↦ ENNReal.ofReal (fXY p))) P)
    (hf : Measurable fXY) (hnn : ∀ p, 0 ≤ fXY p)
    (hsupp : ∀ p, p ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) → fXY p = 0) :
    pdf (fun ω ↦ X ω + Y ω) P =ᵐ[volume] fun z ↦ ENNReal.ofReal (convSumPDF fXY z) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_convSumPDF hf).ennreal_ofReal.aemeasurable
    (hasLaw_add_withDensity_convSumPDF hXY hf hnn hsupp)

private lemma hasLaw_prod_withDensity_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} {fX fY : ℝ → ℝ} (hind : IndepFun X Y P)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (fX x))) P)
    (hY : HasLaw Y (volume.withDensity (fun y ↦ ENNReal.ofReal (fY y))) P)
    (hfX : Measurable fX) (hfY : Measurable fY) (hXnn : ∀ x, 0 ≤ fX x) :
    HasLaw (fun ω ↦ (X ω, Y ω))
      (volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fX p.1 * fY p.2))) P := by
  have hprod := hind.hasLaw_prod hX hY
  have heq : (volume.withDensity (fun x ↦ ENNReal.ofReal (fX x))).prod
      (volume.withDensity (fun y ↦ ENNReal.ofReal (fY y))) =
      volume.withDensity (fun p : ℝ × ℝ ↦ ENNReal.ofReal (fX p.1 * fY p.2)) := by
    rw [prod_withDensity hfX.ennreal_ofReal hfY.ennreal_ofReal, ← Measure.volume_eq_prod]
    refine withDensity_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only; rw [← ENNReal.ofReal_mul (hXnn p.1)]
  rwa [heq] at hprod

private lemma mul_eq_zero_of_notMem_pos_quadrant {fX fY : ℝ → ℝ} (hX0 : ∀ x ≤ 0, fX x = 0)
    (hY0 : ∀ y ≤ 0, fY y = 0) (p : ℝ × ℝ) (hp : p ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :
    fX p.1 * fY p.2 = 0 := by
  by_cases hx : p.1 ≤ 0
  · simp [hX0 p.1 hx]
  · simp [hY0 p.2 (le_of_not_gt fun hy' ↦ hp ⟨lt_of_not_ge hx, hy'⟩)]

/-- If `X` and `Y` are independent with nonnegative measurable densities `fX` and `fY` vanishing on
`(-∞, 0]` on a finite measure space, then `X + Y` has law with density
`convSumPDF (fun p ↦ fX p.1 * fY p.2)`. -/
theorem hasLaw_add_withDensity_convSumPDF_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} {fX fY : ℝ → ℝ} (hind : IndepFun X Y P)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (fX x))) P)
    (hY : HasLaw Y (volume.withDensity (fun y ↦ ENNReal.ofReal (fY y))) P)
    (hfX : Measurable fX) (hfY : Measurable fY) (hXnn : ∀ x, 0 ≤ fX x) (hYnn : ∀ y, 0 ≤ fY y)
    (hX0 : ∀ x ≤ 0, fX x = 0) (hY0 : ∀ y ≤ 0, fY y = 0) :
    HasLaw (fun ω ↦ X ω + Y ω)
      (volume.withDensity
        (fun z ↦ ENNReal.ofReal (convSumPDF (fun p ↦ fX p.1 * fY p.2) z))) P :=
  hasLaw_add_withDensity_convSumPDF
    (hasLaw_prod_withDensity_of_indepFun hind hX hY hfX hfY hXnn)
    ((hfX.comp measurable_fst).mul (hfY.comp measurable_snd))
    (fun p ↦ mul_nonneg (hXnn p.1) (hYnn p.2)) (mul_eq_zero_of_notMem_pos_quadrant hX0 hY0)

/-- Iterated-integral representation of the cumulative distribution function of `X + Y` for
`0 ≤ z` when `(X, Y)` has joint density `fXY` supported on `(0, ∞) × (0, ∞)`. -/
theorem cdf_add_eq_iterated_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {fXY : ℝ × ℝ → ℝ}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (volume.withDensity (fun p ↦ ENNReal.ofReal (fXY p))) P)
    (hf : Measurable fXY) (hnn : ∀ p, 0 ≤ fXY p)
    (hsupp : ∀ p, p ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) → fXY p = 0) {z : ℝ} (hz : 0 ≤ z) :
    cdf (P.map (fun ω ↦ X ω + Y ω)) z =
      ∫ y in (0 : ℝ)..z, ∫ x in (0 : ℝ)..(z - y), fXY (x, y) := by
  have hsum := hasLaw_add_withDensity_convSumPDF hXY hf hnn hsupp
  have : IsProbabilityMeasure (P.map (fun ω ↦ X ω + Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff hsum.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (volume.withDensity (fun p ↦ ENNReal.ofReal (fXY p))) :=
    hXY.isProbabilityMeasure_iff.mp inferInstance
  have hint_fXY : Integrable fXY volume :=
    TauCeti.Probability.integrable_of_eq_withDensity rfl hf.aemeasurable (ae_of_all _ hnn)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 ≤ z}
  have hS : MeasurableSet S := measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hcdf : cdf (P.map (fun ω ↦ X ω + Y ω)) z = ∫ p in S, fXY p := by
    rw [cdf_eq_real, map_measureReal_apply_of_aemeasurable hsum.aemeasurable measurableSet_Iic]
    exact (hXY.measureReal_eq hS).trans (TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ hnn) hS hf.aemeasurable)
  rw [hcdf, ← integral_indicator hS, Measure.volume_eq_prod,
    integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact hint_fXY.indicator hS)]
  have houter : (fun y : ℝ ↦ ∫ x : ℝ, S.indicator fXY (x, y)) =
      (Set.Ioc (0 : ℝ) z).indicator (fun y ↦ ∫ x in (0 : ℝ)..(z - y), fXY (x, y)) := by
    ext y; by_cases hy : y ∈ Set.Ioc (0 : ℝ) z
    · rw [Set.indicator_of_mem hy,
        ← setIntegral_Iic_eq_intervalIntegral
          (fun x hx ↦ hsupp (x, y) fun hp ↦ not_lt.mpr hx hp.1) (sub_nonneg.mpr hy.2),
        ← integral_indicator measurableSet_Iic]
      congr 1 with x; by_cases hxz : x ≤ z - y
      · have hpS : (x, y) ∈ S := by dsimp [S]; linarith
        simp [Set.mem_Iic.mpr hxz, hpS]
      · have hpS : (x, y) ∉ S := by dsimp [S]; linarith
        have hxI : x ∉ Set.Iic (z - y) := hxz; simp [hxI, hpS]
    · rw [Set.indicator_of_notMem hy]
      have hzero_x : ∀ x : ℝ, S.indicator fXY (x, y) = 0 := fun x ↦ by
        by_cases hp : 0 < x ∧ 0 < y
        · have hyz : z < y := lt_of_not_ge fun hyz ↦ hy ⟨hp.2, hyz⟩
          have hpS : (x, y) ∉ S := by dsimp [S]; linarith [hp.1]
          simp [hpS]
        · by_cases hpS : (x, y) ∈ S <;> simp [hpS, hsupp (x, y) hp]
      simp [hzero_x]
  rw [houter, integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hz]

/-- Conditional cumulative distribution representation of the cumulative distribution function of
`X + Y` for `0 ≤ z`. -/
theorem cdf_add_eq_integral_condCDFXGivenY {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {fXY : ℝ × ℝ → ℝ}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (volume.withDensity (fun p ↦ ENNReal.ofReal (fXY p))) P)
    (hf : Measurable fXY) (hnn : ∀ p, 0 ≤ fXY p)
    (hsupp : ∀ p, p ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) → fXY p = 0) {z : ℝ} (hz : 0 ≤ z) :
    cdf (P.map (fun ω ↦ X ω + Y ω)) z =
      ∫ y in (0 : ℝ)..z, condCDFXGivenY fXY y (z - y) * margPDFY fXY y := by
  rw [cdf_add_eq_iterated_integral hXY hf hnn hsupp hz]
  have : IsProbabilityMeasure (volume.withDensity (fun p ↦ ENNReal.ofReal (fXY p))) :=
    hXY.isProbabilityMeasure_iff.mp inferInstance
  have hint_fXY : Integrable fXY (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact TauCeti.Probability.integrable_of_eq_withDensity rfl hf.aemeasurable (ae_of_all _ hnn)
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hint_fXY.prod_left_ae, (volume : Measure ℝ).ae_ne z] with y hint_y hyz hy
  rw [Set.uIoc_of_le hz] at hy
  have hzy : 0 < z - y := sub_pos.mpr (lt_of_le_of_ne hy.2 hyz)
  rw [condCDFXGivenY_of_pos fXY y hzy]
  by_cases hm : margPDFY fXY y = 0
  · rw [hm, mul_zero]
    have hle : ∫ x in (0 : ℝ)..(z - y), fXY (x, y) ≤ margPDFY fXY y := by
      rw [intervalIntegral.integral_of_le hzy.le, margPDFY_def]
      exact setIntegral_mono_set hint_y.integrableOn
        (ae_of_all _ fun x ↦ hnn (x, y)) (Eventually.of_forall Set.Ioc_subset_Ioi_self)
    have hge : 0 ≤ ∫ x in (0 : ℝ)..(z - y), fXY (x, y) := by
      rw [intervalIntegral.integral_of_le hzy.le]
      exact setIntegral_nonneg measurableSet_Ioc fun x _ ↦ hnn (x, y)
    linarith
  · simp only [condPDFXGivenY_def, intervalIntegral.integral_div]
    exact (div_mul_cancel₀ _ hm).symm

/-- Independent specialization of the cumulative distribution function of `X + Y` for `0 ≤ z`. -/
theorem cdf_add_eq_integral_cdf_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {fX fY : ℝ → ℝ} (hind : IndepFun X Y P)
    (hX : HasLaw X (volume.withDensity (fun x ↦ ENNReal.ofReal (fX x))) P)
    (hY : HasLaw Y (volume.withDensity (fun y ↦ ENNReal.ofReal (fY y))) P)
    (hfX : Measurable fX) (hfY : Measurable fY) (hXnn : ∀ x, 0 ≤ fX x) (hYnn : ∀ y, 0 ≤ fY y)
    (hX0 : ∀ x ≤ 0, fX x = 0) (hY0 : ∀ y ≤ 0, fY y = 0) {z : ℝ} (hz : 0 ≤ z) :
    cdf (P.map (fun ω ↦ X ω + Y ω)) z = ∫ y in (0 : ℝ)..z, cdf (P.map X) (z - y) * fY y := by
  have hXY := hasLaw_prod_withDensity_of_indepFun hind hX hY hfX hfY hXnn
  rw [cdf_add_eq_iterated_integral hXY ((hfX.comp measurable_fst).mul (hfY.comp measurable_snd))
    (fun p ↦ mul_nonneg (hXnn p.1) (hYnn p.2)) (mul_eq_zero_of_notMem_pos_quadrant hX0 hY0) hz]
  have hprobX : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (fX x))) :=
    hX.map_eq ▸ hprobX
  have hintX : Integrable fX volume :=
    TauCeti.Probability.integrable_of_eq_withDensity rfl hfX.aemeasurable (ae_of_all _ hXnn)
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun y hy ↦ ?_)
  rw [Set.uIoc_of_le hz] at hy; dsimp only; rw [intervalIntegral.integral_mul_const]
  congr 1; rw [cdf_eq_real, hX.map_eq, TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_of_all _ hXnn) measurableSet_Iic hfX.aemeasurable,
    setIntegral_Iic_eq_intervalIntegral hX0 (sub_nonneg.mpr hy.2)]

/-! ### Unit Conditional Convolution and `condDistrib` Disintegration Bridge -/

/-- Conditional density `f_U(u) = f_{X,Y}(u, 1 - u) / f_Z(1)` on `(0, 1)`, extended by `0` outside
`(0, 1)`. -/
def condUnitPDF (fXY : ℝ × ℝ → ℝ) (u : ℝ) : ℝ :=
  if u ∈ Set.Ioo (0 : ℝ) 1 then fXY (u, 1 - u) / convSumPDF fXY 1 else 0

/-- Definitional unfolding of `condUnitPDF`. -/
theorem condUnitPDF_def (fXY : ℝ × ℝ → ℝ) (u : ℝ) :
    condUnitPDF fXY u =
      if u ∈ Set.Ioo (0 : ℝ) 1 then fXY (u, 1 - u) / convSumPDF fXY 1 else 0 := (rfl)

/-- `condUnitPDF` vanishes outside `Set.Ioo 0 1`. -/
@[simp, grind =] theorem condUnitPDF_of_notMem_Ioo (fXY : ℝ × ℝ → ℝ) {u : ℝ}
    (hu : u ∉ Set.Ioo (0 : ℝ) 1) : condUnitPDF fXY u = 0 := by
  rw [condUnitPDF_def, ite_eq_right hu]

/-- Evaluation of `condUnitPDF` on `Set.Ioo 0 1`. -/
theorem condUnitPDF_of_mem_Ioo (fXY : ℝ × ℝ → ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    condUnitPDF fXY u = fXY (u, 1 - u) / convSumPDF fXY 1 := by rw [condUnitPDF_def, ite_eq_left hu]

/-- Product-density specialization of `condUnitPDF` on `Set.Ioo 0 1`. -/
theorem condUnitPDF_prod_of_mem_Ioo (fX fY : ℝ → ℝ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    condUnitPDF (fun p ↦ fX p.1 * fY p.2) u =
      fX u * fY (1 - u) / convSumPDF (fun p ↦ fX p.1 * fY p.2) 1 := condUnitPDF_of_mem_Ioo _ hu

/-- If `fXY (u, 1 - u) ≥ 0` for all `u ∈ (0, 1)`, then `condUnitPDF fXY` is nonnegative on `ℝ`. -/
theorem condUnitPDF_nonneg {fXY : ℝ × ℝ → ℝ}
    (hnn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ fXY (u, 1 - u)) (u : ℝ) : 0 ≤ condUnitPDF fXY u := by
  by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
  · rw [condUnitPDF_of_mem_Ioo fXY hu, ← integral_Ioo_sub_eq_convSumPDF fXY zero_lt_one]
    exact div_nonneg (hnn u hu) (setIntegral_nonneg measurableSet_Ioo hnn)
  · rw [condUnitPDF_of_notMem_Ioo fXY hu]

/-- If `fXY` is jointly measurable, then `condUnitPDF fXY` is measurable on `ℝ`. -/
@[fun_prop] theorem measurable_condUnitPDF {fXY : ℝ × ℝ → ℝ} (hf : Measurable fXY) :
    Measurable (condUnitPDF fXY) :=
  Measurable.ite measurableSet_Ioo
    ((hf.comp (measurable_id.prodMk (measurable_const.sub measurable_id))).div_const _)
    measurable_const

/-- Probability measure on `ℝ` supported on `(0, 1)` with Lebesgue density `condUnitPDF fXY`. -/
def condUnitMeasure (fXY : ℝ × ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun u ↦ ENNReal.ofReal (condUnitPDF fXY u))

/-- Definitional unfolding of `condUnitMeasure`. -/
theorem condUnitMeasure_def (fXY : ℝ × ℝ → ℝ) :
    condUnitMeasure fXY = volume.withDensity (fun u ↦ ENNReal.ofReal (condUnitPDF fXY u)) := (rfl)

/-- When `0 < convSumPDF fXY 1`, `condUnitPDF fXY` integrates to `1` over `ℝ`. -/
theorem integral_condUnitPDF_eq_one {fXY : ℝ × ℝ → ℝ} (hpos : 0 < convSumPDF fXY 1) :
    ∫ u, condUnitPDF fXY u = 1 := by
  have heq : condUnitPDF fXY =
      (Set.Ioo (0 : ℝ) 1).indicator (fun u ↦ fXY (u, 1 - u) / convSumPDF fXY 1) := by
    ext u; by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1 <;> simp [condUnitPDF_def, hu]
  rw [heq, integral_indicator measurableSet_Ioo, integral_div,
    integral_Ioo_sub_eq_convSumPDF fXY zero_lt_one, div_self hpos.ne']

/-- When `fXY (u, 1 - u) ≥ 0` on `(0, 1)` and `0 < convSumPDF fXY 1`, `condUnitMeasure fXY` is a
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_condUnitMeasure {fXY : ℝ × ℝ → ℝ}
    (hnn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ fXY (u, 1 - u)) (hpos : 0 < convSumPDF fXY 1) :
    IsProbabilityMeasure (condUnitMeasure fXY) := by
  have hint1 := integral_condUnitPDF_eq_one hpos
  have hint : Integrable (condUnitPDF fXY) volume :=
    Integrable.of_integral_ne_zero (hint1.symm ▸ one_ne_zero)
  refine ⟨?_⟩
  rw [condUnitMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (condUnitPDF_nonneg hnn)),
    hint1, ENNReal.ofReal_one]

/-- `condUnitMeasure fXY` assigns zero mass to the complement of `(0, 1)`. -/
theorem condUnitMeasure_compl_Ioo (fXY : ℝ × ℝ → ℝ) :
    condUnitMeasure fXY (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
  rw [condUnitMeasure_def, withDensity_apply _ measurableSet_Ioo.compl,
    setLIntegral_congr_fun measurableSet_Ioo.compl (fun u hu ↦ by
      rw [condUnitPDF_of_notMem_Ioo fXY hu, ENNReal.ofReal_zero]), lintegral_zero]

/-- Cumulative distribution function of `condUnitMeasure fXY` on `[0, 1]`. -/
theorem cdf_condUnitMeasure_of_mem_Icc {fXY : ℝ × ℝ → ℝ}
    (hnn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ fXY (u, 1 - u)) (hpos : 0 < convSumPDF fXY 1)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    cdf (condUnitMeasure fXY) u = (∫ v in (0 : ℝ)..u, fXY (v, 1 - v)) / convSumPDF fXY 1 := by
  have : IsProbabilityMeasure (condUnitMeasure fXY) :=
    isProbabilityMeasure_condUnitMeasure hnn hpos
  have hint : Integrable (condUnitPDF fXY) volume :=
    Integrable.of_integral_ne_zero ((integral_condUnitPDF_eq_one hpos).symm ▸ one_ne_zero)
  rw [cdf_eq_real, condUnitMeasure_def, TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_of_all _ (condUnitPDF_nonneg hnn)) measurableSet_Iic
    hint.aestronglyMeasurable.aemeasurable.restrict,
    intervalIntegral.integral_of_le hu.1, ← integral_div, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne u] with v hvu
  by_cases hv : v ∈ Set.Ioo (0 : ℝ) u
  · have h1 : v ∈ Set.Iic u := hv.2.le
    simp [hv, h1, condUnitPDF_of_mem_Ioo fXY ⟨hv.1, lt_of_lt_of_le hv.2 hu.2⟩]
  · by_cases h1 : v ∈ Set.Iic u
    · have hvle0 : v ≤ 0 := le_of_not_gt fun hv0 ↦ hv ⟨hv0, lt_of_le_of_ne h1 hvu⟩
      simp [hv, h1, condUnitPDF_of_notMem_Ioo fXY (fun h ↦ not_lt.mpr hvle0 h.1)]
    · simp [hv, h1]

/-- Any random variable `U` with law `condUnitMeasure fXY` (`0 < convSumPDF fXY 1`) admits a
probability density function with respect to Lebesgue measure. -/
theorem hasPDF_of_hasLaw_condUnitMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {fXY : ℝ × ℝ → ℝ} (hpos : 0 < convSumPDF fXY 1)
    (hU : HasLaw U (condUnitMeasure fXY) P) : HasPDF U P := by
  have hint : Integrable (condUnitPDF fXY) volume :=
    Integrable.of_integral_ne_zero ((integral_condUnitPDF_eq_one hpos).symm ▸ one_ne_zero)
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal hU

/-- If `U` has law `condUnitMeasure fXY` (`0 < convSumPDF fXY 1`), its Radon–Nikodym density
agrees almost everywhere with `ENNReal.ofReal ∘ condUnitPDF fXY`. -/
theorem pdf_eq_of_hasLaw_condUnitMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Ω → ℝ} {fXY : ℝ × ℝ → ℝ} (hpos : 0 < convSumPDF fXY 1)
    (hU : HasLaw U (condUnitMeasure fXY) P) :
    pdf U P =ᵐ[volume] fun u ↦ ENNReal.ofReal (condUnitPDF fXY u) := by
  have hint : Integrable (condUnitPDF fXY) volume :=
    Integrable.of_integral_ne_zero ((integral_condUnitPDF_eq_one hpos).symm ▸ one_ne_zero)
  exact TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal hU

/-- Slice conditional density `f_{X | X + Y = z}(u) = f_{X,Y}(u, z - u) / f_Z(z)` on `u ∈ (0, z)`
for `z > 0`, extended by `0` elsewhere. -/
def condConvSlicePDF (fXY : ℝ × ℝ → ℝ) (z u : ℝ) : ℝ :=
  if 0 < z ∧ u ∈ Set.Ioo 0 z then fXY (u, z - u) / convSumPDF fXY z else 0

/-- Definitional unfolding of `condConvSlicePDF`. -/
theorem condConvSlicePDF_def (fXY : ℝ × ℝ → ℝ) (z u : ℝ) :
    condConvSlicePDF fXY z u =
      if 0 < z ∧ u ∈ Set.Ioo 0 z then fXY (u, z - u) / convSumPDF fXY z else 0 := (rfl)

/-- At `z = 1`, `condConvSlicePDF fXY 1` coincides with `condUnitPDF fXY`. -/
@[simp, grind =] theorem condConvSlicePDF_one (fXY : ℝ × ℝ → ℝ) :
    condConvSlicePDF fXY 1 = condUnitPDF fXY := by
  ext u; simp [condConvSlicePDF_def, condUnitPDF_def, zero_lt_one]

private def condConvGoodSet (fXY : ℝ × ℝ → ℝ) : Set ℝ :=
  {z : ℝ | 0 < z ∧ 0 < ∫⁻ u in Set.Ioo 0 z, ENNReal.ofReal (fXY (u, z - u)) ∧
    (∫⁻ u in Set.Ioo 0 z, ENNReal.ofReal (fXY (u, z - u))) < ⊤}

private lemma measurableSet_condConvGoodSet {fXY : ℝ × ℝ → ℝ} (hf : Measurable fXY) :
    MeasurableSet (condConvGoodSet fXY) := by
  have hg : Measurable fun p : ℝ × ℝ ↦
      if 0 < p.2 ∧ p.2 < p.1 then ENNReal.ofReal (fXY (p.2, p.1 - p.2)) else 0 :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst))
      ((hf.comp (measurable_snd.prodMk (measurable_fst.sub measurable_snd))).ennreal_ofReal)
      measurable_const
  have hL : Measurable fun z : ℝ ↦ ∫⁻ u in Set.Ioo 0 z, ENNReal.ofReal (fXY (u, z - u)) := by
    have heq : (fun z : ℝ ↦ ∫⁻ u in Set.Ioo 0 z, ENNReal.ofReal (fXY (u, z - u))) =
        fun z : ℝ ↦ ∫⁻ u : ℝ,
          if 0 < u ∧ u < z then ENNReal.ofReal (fXY (u, z - u)) else 0 := by
      ext z; rw [← lintegral_indicator measurableSet_Ioo]
      congr 1 with u; by_cases hu : 0 < u ∧ u < z <;> simp [Set.mem_Ioo, hu]
    rw [heq]; exact hg.lintegral_prod_right'
  exact measurableSet_Ioi.inter
    ((measurableSet_lt measurable_const hL).inter (measurableSet_lt hL measurable_const))

private lemma measurable_uncurry_condConvSlicePDF {fXY : ℝ × ℝ → ℝ} (hf : Measurable fXY) :
    Measurable (Function.uncurry fun z u ↦ ENNReal.ofReal (condConvSlicePDF fXY z u)) := by
  have hcond : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.2 ∈ Set.Ioo 0 p.1} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst))
  have hval : Measurable fun p : ℝ × ℝ ↦ fXY (p.2, p.1 - p.2) / convSumPDF fXY p.1 :=
    (hf.comp (measurable_snd.prodMk (measurable_fst.sub measurable_snd))).div
      ((measurable_convSumPDF hf).comp measurable_fst)
  exact (Measurable.ite hcond hval measurable_const).ennreal_ofReal

/-- Regular conditional convolution kernel `condConvKernel fXY : Kernel ℝ ℝ` sending each regular
sum value `z > 0` to `volume.withDensity (ofReal ∘ condConvSlicePDF fXY z)` and defaulting to
`TauCeti.Probability.uniformMeasure 0 1` elsewhere. -/
def condConvKernel (fXY : ℝ × ℝ → ℝ) : Kernel ℝ ℝ := by
  classical
  exact if hf : Measurable fXY then
    Kernel.piecewise (measurableSet_condConvGoodSet hf)
      (Kernel.withDensity (Kernel.const ℝ volume)
        (fun z u ↦ ENNReal.ofReal (condConvSlicePDF fXY z u)))
      (Kernel.const ℝ (TauCeti.Probability.uniformMeasure 0 1))
  else
    Kernel.const ℝ (TauCeti.Probability.uniformMeasure 0 1)

private lemma lintegral_slice_Ioo_eq_ofReal_convSumPDF {fXY : ℝ × ℝ → ℝ} (hf : Measurable fXY)
    (hnn : ∀ p, 0 ≤ fXY p) {z : ℝ} (hz : 0 < z)
    (hfin : (∫⁻ u in Set.Ioo 0 z, ENNReal.ofReal (fXY (u, z - u))) < ⊤) :
    (∫⁻ u in Set.Ioo 0 z, ENNReal.ofReal (fXY (u, z - u))) =
      ENNReal.ofReal (convSumPDF fXY z) := by
  have hm : Measurable fun u : ℝ ↦ fXY (u, z - u) :=
    hf.comp (measurable_id.prodMk (measurable_const.sub measurable_id))
  have hint : IntegrableOn (fun u : ℝ ↦ fXY (u, z - u)) (Set.Ioo 0 z) volume :=
    ⟨hm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u ↦ hnn (u, z - u))).mpr hfin⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun u ↦ hnn (u, z - u)),
    integral_Ioo_sub_eq_convSumPDF fXY hz]

/-- For any nonnegative function `fXY : ℝ × ℝ → ℝ`, `condConvKernel fXY` is a Markov kernel. -/
theorem isMarkovKernel_condConvKernel {fXY : ℝ × ℝ → ℝ} (hnn : ∀ p, 0 ≤ fXY p) :
    IsMarkovKernel (condConvKernel fXY) := by
  classical
  unfold condConvKernel; split_ifs with hf
  · refine ⟨fun z ↦ ?_⟩
    rw [Kernel.piecewise_apply]; split_ifs with hz
    · rw [Kernel.withDensity_apply _ (measurable_uncurry_condConvSlicePDF hf), Kernel.const_apply]
      rcases hz with ⟨hz_pos, hL_pos, hL_lt⟩
      have hL_eq := lintegral_slice_Ioo_eq_ofReal_convSumPDF hf hnn hz_pos hL_lt
      have hconv_pos : 0 < convSumPDF fXY z := ENNReal.ofReal_pos.mp (hL_eq ▸ hL_pos)
      refine ⟨?_⟩; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hind : (fun u : ℝ ↦ ENNReal.ofReal (condConvSlicePDF fXY z u)) =
          (Set.Ioo 0 z).indicator
            (fun u ↦ ENNReal.ofReal (fXY (u, z - u)) * (ENNReal.ofReal (convSumPDF fXY z))⁻¹) := by
        ext u; by_cases hu : u ∈ Set.Ioo 0 z
        · rw [Set.indicator_of_mem hu, condConvSlicePDF_def, ite_eq_left ⟨hz_pos, hu⟩,
            ENNReal.ofReal_div_of_pos hconv_pos, div_eq_mul_inv]
        · rw [Set.indicator_of_notMem hu, condConvSlicePDF_def, ite_eq_right (fun h ↦ hu h.2),
            ENNReal.ofReal_zero]
      rw [hind, lintegral_indicator measurableSet_Ioo,
        lintegral_mul_const _ (f := fun u ↦ ENNReal.ofReal (fXY (u, z - u))) (by fun_prop), hL_eq,
        ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hconv_pos).ne' ENNReal.ofReal_ne_top]
    · rw [Kernel.const_apply]; infer_instance
  · infer_instance

/-- At `z = 1`, `condConvKernel fXY 1` agrees with `condUnitMeasure fXY` whenever `fXY` is
measurable, nonnegative on the unit simplex slice, and `0 < convSumPDF fXY 1`. -/
theorem condConvKernel_one_eq_condUnitMeasure {fXY : ℝ × ℝ → ℝ} (hf : Measurable fXY)
    (hnn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ fXY (u, 1 - u)) (hpos : 0 < convSumPDF fXY 1) :
    condConvKernel fXY 1 = condUnitMeasure fXY := by
  classical
  have hint_unit : Integrable (condUnitPDF fXY) volume :=
    Integrable.of_integral_ne_zero ((integral_condUnitPDF_eq_one hpos).symm ▸ one_ne_zero)
  have hint_slice : IntegrableOn (fun u : ℝ ↦ fXY (u, 1 - u)) (Set.Ioo (0 : ℝ) 1) volume :=
    IntegrableOn.congr_fun (hint_unit.integrableOn.mul_const (convSumPDF fXY 1))
      (fun u hu ↦ by rw [condUnitPDF_of_mem_Ioo fXY hu, div_mul_cancel₀ _ hpos.ne'])
      measurableSet_Ioo
  have hL_eq : (∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (fXY (u, 1 - u))) =
      ENNReal.ofReal (convSumPDF fXY 1) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_slice
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ hnn)),
      integral_Ioo_sub_eq_convSumPDF fXY zero_lt_one]
  have hgood : (1 : ℝ) ∈ condConvGoodSet fXY :=
    ⟨zero_lt_one, hL_eq ▸ ENNReal.ofReal_pos.mpr hpos, hL_eq ▸ ENNReal.ofReal_lt_top⟩
  unfold condConvKernel
  rw [dite_eq_left hf, Kernel.piecewise_apply, ite_eq_left hgood,
    Kernel.withDensity_apply _ (measurable_uncurry_condConvSlicePDF hf), Kernel.const_apply,
    condConvSlicePDF_one, condUnitMeasure_def]

/-- Measure-kernel composition-product identity reconstructing the joint law of `(X + Y, X)` from
`P.map (X + Y)` and `condConvKernel fXY`. -/
theorem compProd_map_add_condConvKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} {fXY : ℝ × ℝ → ℝ}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (volume.withDensity (fun p ↦ ENNReal.ofReal (fXY p))) P)
    (hf : Measurable fXY) (hnn : ∀ p, 0 ≤ fXY p)
    (hsupp : ∀ p, p ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) → fXY p = 0) :
    (P.map (fun ω ↦ X ω + Y ω)) ⊗ₘ condConvKernel fXY = P.map (fun ω ↦ (X ω + Y ω, X ω)) := by
  classical
  have : IsMarkovKernel (condConvKernel fXY) := isMarkovKernel_condConvKernel hnn
  have hsum := hasLaw_add_withDensity_convSumPDF hXY hf hnn hsupp
  have : IsFiniteMeasure (volume.withDensity (fun p ↦ ENNReal.ofReal (fXY p))) :=
    hXY.isFiniteMeasure_iff.mp inferInstance
  have hint_fXY : Integrable fXY volume :=
    TauCeti.Probability.integrable_of_eq_withDensity rfl hf.aemeasurable (ae_of_all _ hnn)
  have hint_shear : Integrable (fun q : ℝ × ℝ ↦ fXY (q.2, q.1 - q.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (measurePreserving_shearSumFst.symm shearSumFst).integrable_comp_emb
      shearSumFst.symm.measurableEmbedding |>.mpr hint_fXY
  have hjoint : P.map (fun ω ↦ (X ω + Y ω, X ω)) =
      volume.withDensity (fun q : ℝ × ℝ ↦ ENNReal.ofReal (fXY (q.2, q.1 - q.2))) := by
    have hcomp : (fun ω ↦ (X ω + Y ω, X ω)) = shearSumFst ∘ (fun ω ↦ (X ω, Y ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable shearSumFst.measurable.aemeasurable
      hXY.aemeasurable, hXY.map_eq, map_withDensity_equiv shearSumFst measurePreserving_shearSumFst]
    rfl
  ext A hA
  rw [hsum.map_eq, Measure.compProd_apply hA,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_convSumPDF hf).ennreal_ofReal
      (Kernel.measurable_kernel_prodMk_left hA),
    hjoint, withDensity_apply _ hA, Measure.volume_eq_prod, ← lintegral_indicator hA,
    lintegral_prod _ (by fun_prop)]
  refine lintegral_congr_ae ?_; filter_upwards [hint_shear.prod_right_ae] with z hint_z
  simp only [Pi.mul_apply]
  have hsec_rhs : (∫⁻ u : ℝ, A.indicator
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal (fXY (q.2, q.1 - q.2))) (z, u)) =
      ∫⁻ u in Prod.mk z ⁻¹' A, ENNReal.ofReal (fXY (u, z - u)) := by
    rw [← lintegral_indicator (measurable_prodMk_left hA)]; rfl
  rw [hsec_rhs]
  by_cases hz : 0 < z
  · have hL_lt : (∫⁻ u in Set.Ioo 0 z, ENNReal.ofReal (fXY (u, z - u))) < ⊤ :=
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun u ↦ hnn (u, z - u))).mp
        (hint_z.integrableOn (s := Set.Ioo 0 z)).2
    have hL_eq := lintegral_slice_Ioo_eq_ofReal_convSumPDF hf hnn hz hL_lt
    by_cases hpos : 0 < convSumPDF fXY z
    · have hgood : z ∈ condConvGoodSet fXY :=
        ⟨hz, hL_eq ▸ ENNReal.ofReal_pos.mpr hpos, hL_lt⟩
      have hker : condConvKernel fXY z =
          volume.withDensity (fun u ↦ ENNReal.ofReal (condConvSlicePDF fXY z u)) := by
        unfold condConvKernel
        rw [dite_eq_left hf, Kernel.piecewise_apply, ite_eq_left hgood,
          Kernel.withDensity_apply _ (measurable_uncurry_condConvSlicePDF hf), Kernel.const_apply]
      have hm_slice : Measurable (fun u : ℝ ↦ ENNReal.ofReal (condConvSlicePDF fXY z u)) :=
        (measurable_uncurry_condConvSlicePDF hf).comp measurable_prodMk_left
      rw [hker, withDensity_apply _ (measurable_prodMk_left hA),
        ← lintegral_const_mul (ENNReal.ofReal (convSumPDF fXY z)) hm_slice]
      refine setLIntegral_congr_fun (measurable_prodMk_left hA) fun u _ ↦ ?_
      by_cases hu : u ∈ Set.Ioo 0 z
      · rw [condConvSlicePDF_def, ite_eq_left ⟨hz, hu⟩, ← ENNReal.ofReal_mul hpos.le,
          mul_div_cancel₀ _ hpos.ne']
      · rw [condConvSlicePDF_def, ite_eq_right (fun h ↦ hu h.2), ENNReal.ofReal_zero, mul_zero,
          hsupp (u, z - u) (fun hp ↦ hu ⟨hp.1, sub_pos.mp hp.2⟩), ENNReal.ofReal_zero]
    · have hconv0 : convSumPDF fXY z ≤ 0 := le_of_not_gt hpos
      rw [ENNReal.ofReal_eq_zero.mpr hconv0, zero_mul]
      have hall0 : (∫⁻ u : ℝ, ENNReal.ofReal (fXY (u, z - u))) = 0 := by
        rw [← ENNReal.ofReal_eq_zero.mpr hconv0, ← hL_eq, ← lintegral_indicator measurableSet_Ioo]
        congr 1 with u; by_cases hu : u ∈ Set.Ioo 0 z
        · simp [hu]
        · simp [hu, hsupp (u, z - u) (fun hp ↦ hu ⟨hp.1, sub_pos.mp hp.2⟩)]
      exact (nonpos_iff_eq_zero.mp ((setLIntegral_le_lintegral _ _).trans_eq hall0)).symm
  · rw [convSumPDF_of_nonpos fXY (le_of_not_gt hz), ENNReal.ofReal_zero, zero_mul]
    have hzero : ∀ u : ℝ, ENNReal.ofReal (fXY (u, z - u)) = 0 := fun u ↦ by
      rw [hsupp (u, z - u) (fun hp ↦ hz ((add_pos hp.1 hp.2).trans_eq (add_sub_cancel u z))),
        ENNReal.ofReal_zero]
    simp [hzero]

/-- Regular conditional distribution of `X` given `X + Y` agrees almost everywhere under the law of
`X + Y` with `condConvKernel fXY`. -/
theorem condDistrib_add_ae_eq_condConvKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X Y : Ω → ℝ} {fXY : ℝ × ℝ → ℝ}
    (hXY : HasLaw (fun ω ↦ (X ω, Y ω)) (volume.withDensity (fun p ↦ ENNReal.ofReal (fXY p))) P)
    (hf : Measurable fXY) (hnn : ∀ p, 0 ≤ fXY p)
    (hsupp : ∀ p, p ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) → fXY p = 0) :
    condDistrib X (fun ω ↦ X ω + Y ω) P =ᵐ[P.map (fun ω ↦ X ω + Y ω)] condConvKernel fXY := by
  have : IsMarkovKernel (condConvKernel fXY) := isMarkovKernel_condConvKernel hnn
  have hX : AEMeasurable X P := measurable_fst.aemeasurable.comp_aemeasurable hXY.aemeasurable
  have hY : AEMeasurable Y P := measurable_snd.aemeasurable.comp_aemeasurable hXY.aemeasurable
  exact condDistrib_ae_eq_of_measure_eq_compProd (hX.add hY) hX
    (compProd_map_add_condConvKernel hXY hf hnn hsupp).symm

/-! ### Farlie–Gumbel–Morgenstern (FGM) Bivariate Density and Joint Law -/

/-- Farlie–Gumbel–Morgenstern bivariate density
`f_{X,Y}(x, y) = f_X(x) f_Y(y) [1 + α (2 F_X(x) - 1)(2 F_Y(y) - 1)]`. -/
def fgmJointPDF (fX FX fY FY : ℝ → ℝ) (α : ℝ) (p : ℝ × ℝ) : ℝ :=
  fX p.1 * fY p.2 * (1 + α * (2 * FX p.1 - 1) * (2 * FY p.2 - 1))

/-- Definitional unfolding of `fgmJointPDF`. -/
theorem fgmJointPDF_def (fX FX fY FY : ℝ → ℝ) (α : ℝ) (p : ℝ × ℝ) :
    fgmJointPDF fX FX fY FY α p =
      fX p.1 * fY p.2 * (1 + α * (2 * FX p.1 - 1) * (2 * FY p.2 - 1)) := (rfl)

/-- At `α = 0`, `fgmJointPDF` reduces to the independent product density `fX p.1 * fY p.2`. -/
@[simp, grind =] theorem fgmJointPDF_zero (fX FX fY FY : ℝ → ℝ) (p : ℝ × ℝ) :
    fgmJointPDF fX FX fY FY 0 p = fX p.1 * fY p.2 := by simp [fgmJointPDF_def]

/-- Joint measure on `ℝ × ℝ` with Lebesgue density `fgmJointPDF fX (cdf μX) fY (cdf μY) α`. -/
def fgmJointMeasure (μX μY : Measure ℝ) (fX fY : ℝ → ℝ) (α : ℝ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p ↦ ENNReal.ofReal (fgmJointPDF fX (cdf μX) fY (cdf μY) α p))

/-- Definitional unfolding of `fgmJointMeasure`. -/
theorem fgmJointMeasure_def (μX μY : Measure ℝ) (fX fY : ℝ → ℝ) (α : ℝ) :
    fgmJointMeasure μX μY fX fY α =
      volume.withDensity (fun p ↦ ENNReal.ofReal (fgmJointPDF fX (cdf μX) fY (cdf μY) α p)) := (rfl)

/-- For nonnegative marginal densities `fX, fY` and `α ∈ [-1, 1]`, `fgmJointPDF` with marginal
cumulative distribution functions `cdf μX` and `cdf μY` is nonnegative on `ℝ × ℝ`. -/
theorem fgmJointPDF_nonneg (μX μY : Measure ℝ) {fX fY : ℝ → ℝ} {α : ℝ}
    (hXnn : ∀ x, 0 ≤ fX x) (hYnn : ∀ y, 0 ≤ fY y) (hα : α ∈ Set.Icc (-1 : ℝ) 1) (p : ℝ × ℝ) :
    0 ≤ fgmJointPDF fX (cdf μX) fY (cdf μY) α p := by
  rw [fgmJointPDF_def]
  have hu : |2 * cdf μX p.1 - 1| ≤ 1 := abs_le.mpr
    ⟨by linarith [cdf_nonneg μX p.1], by linarith [cdf_le_one μX p.1]⟩
  have hv : |2 * cdf μY p.2 - 1| ≤ 1 := abs_le.mpr
    ⟨by linarith [cdf_nonneg μY p.2], by linarith [cdf_le_one μY p.2]⟩
  have hprod : |α * (2 * cdf μX p.1 - 1) * (2 * cdf μY p.2 - 1)| ≤ 1 := by
    rw [abs_mul, abs_mul]
    calc |α| * |2 * cdf μX p.1 - 1| * |2 * cdf μY p.2 - 1|
        ≤ 1 * 1 * 1 := by gcongr; exact abs_le.mpr hα
      _ = 1 := by norm_num
  exact mul_nonneg (mul_nonneg (hXnn p.1) (hYnn p.2)) (by linarith [(abs_le.mp hprod).1])

/-- If `fX` and `fY` vanish on `(-∞, 0]`, then `fgmJointPDF` vanishes outside `(0, ∞) × (0, ∞)`. -/
theorem fgmJointPDF_eq_zero_of_notMem_pos_quadrant {fX FX fY FY : ℝ → ℝ} {α : ℝ}
    (hX0 : ∀ x ≤ 0, fX x = 0) (hY0 : ∀ y ≤ 0, fY y = 0)
    {p : ℝ × ℝ} (hp : p ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :
    fgmJointPDF fX FX fY FY α p = 0 := by
  rw [fgmJointPDF_def, mul_eq_zero_of_notMem_pos_quadrant hX0 hY0 p hp, zero_mul]

private lemma two_mul_setIntegral_mul_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f t))) (hf : Measurable f)
    (hnn : ∀ t, 0 ≤ f t) (A : Set ℝ) (hA : MeasurableSet A)
    (hdown : ∀ ⦃s t⦄, t ∈ A → s ≤ t → s ∈ A) :
    2 * ∫ t in A, f t * cdf μ t = (∫ t in A, f t) ^ 2 := by
  have hint : Integrable f volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hμ hf.aemeasurable (ae_of_all _ hnn)
  have hcdf_eq : ∀ t, cdf μ t = ∫ s in Set.Iic t, f s := fun t ↦ by
    rw [cdf_eq_real, hμ, TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ hnn) measurableSet_Iic hf.aemeasurable]
  let g : ℝ × ℝ → ℝ := fun p ↦ A.indicator f p.1 * A.indicator f p.2
  have hg_int : Integrable g (volume.prod volume) :=
    (hint.indicator hA).op_fst_snd continuous_mul ⟨1, fun x y ↦ by simp⟩ (hint.indicator hA)
  let L₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ p.2}
  let L₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hL₁ : MeasurableSet L₁ := measurableSet_le measurable_fst measurable_snd
  have hL₂ : MeasurableSet L₂ := measurableSet_lt measurable_snd measurable_fst
  have hsplit : g = L₁.indicator g + L₂.indicator g := by
    ext p; by_cases hp : p.1 ≤ p.2
    · have hp2 : p ∉ L₂ := not_lt.mpr hp; simp [L₁, hp, hp2]
    · have hp1 : p ∉ L₁ := hp; have hp2 : p ∈ L₂ := lt_of_not_ge hp; simp [hp1, hp2]
  have hae_swap : L₂.indicator g =ᵐ[volume.prod volume] (fun p ↦ L₁.indicator g p.swap) := by
    filter_upwards [compl_mem_ae_iff.mpr (Measure.prod_graph_eq_zero (μ := volume)
      (ν := volume) measurable_id)] with p hp
    have hne : p.2 ≠ p.1 := hp
    by_cases hle : p.2 ≤ p.1
    · have hlt : p ∈ L₂ := lt_of_le_of_ne hle hne; have hsw : p.swap ∈ L₁ := hle
      simp [hlt, hsw, g, mul_comm]
    · have hlt : p ∉ L₂ := fun h ↦ hle h.le; have hsw : p.swap ∉ L₁ := hle; simp [hlt, hsw]
  have hswap_eq : ∫ p, L₂.indicator g p ∂(volume.prod volume) =
      ∫ p, L₁.indicator g p ∂(volume.prod volume) :=
    (integral_congr_ae hae_swap).trans
      (Measure.measurePreserving_swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
        (L₁.indicator g))
  have hsq : ∫ p, g p ∂(volume.prod volume) = (∫ t in A, f t) ^ 2 := by
    rw [integral_prod_mul (A.indicator f) (A.indicator f), integral_indicator hA, sq]
  have hL₁_eq : ∫ p, L₁.indicator g p ∂(volume.prod volume) = ∫ t in A, f t * cdf μ t := by
    rw [integral_prod_symm _ (hg_int.indicator hL₁), ← integral_indicator hA]
    congr 1 with t; by_cases ht : t ∈ A
    · rw [Set.indicator_of_mem ht, hcdf_eq t, ← integral_const_mul,
        ← integral_indicator measurableSet_Iic]
      congr 1 with s; by_cases hst : s ≤ t
      · have hsA : s ∈ A := hdown ht hst; have hmem : (s, t) ∈ L₁ := hst
        simp [hmem, Set.mem_Iic.mpr hst, g, ht, hsA, mul_comm]
      · have hmem : (s, t) ∉ L₁ := hst; have hIic : s ∉ Set.Iic t := hst; simp [hmem, hIic]
    · rw [Set.indicator_of_notMem ht]
      have hz : ∀ s : ℝ, L₁.indicator g (s, t) = 0 := fun s ↦ by
        by_cases hst : (s, t) ∈ L₁ <;> simp [hst, g, ht]
      simp [hz]
  have hsum_int : ∫ p, g p ∂(volume.prod volume) =
      ∫ p, L₁.indicator g p ∂(volume.prod volume) +
        ∫ p, L₂.indicator g p ∂(volume.prod volume) := by
    conv_lhs => rw [hsplit]
    exact integral_add (hg_int.indicator hL₁) (hg_int.indicator hL₂)
  linarith

private lemma fgm_marginal_facts {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f t))) (hf : Measurable f)
    (hnn : ∀ t, 0 ≤ f t) :
    Integrable f volume ∧ Integrable (fun t ↦ f t * (2 * cdf μ t - 1)) volume ∧
      ∫ t, f t = 1 ∧ ∫ t, f t * (2 * cdf μ t - 1) = 0 ∧
      (∀ x, ∫ t in Set.Iic x, f t = cdf μ x) ∧
      (∀ x, ∫ t in Set.Iic x, f t * (2 * cdf μ t - 1) = cdf μ x * (cdf μ x - 1)) := by
  have hint : Integrable f volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hμ hf.aemeasurable (ae_of_all _ hnn)
  have hint_fcdf : Integrable (fun t ↦ f t * cdf μ t) volume :=
    hint.mono' (hf.mul (monotone_cdf μ).measurable).aestronglyMeasurable (ae_of_all _ fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn t), abs_of_nonneg (cdf_nonneg μ t)]
      exact mul_le_of_le_one_right (hnn t) (cdf_le_one μ t))
  have hlin : (fun t ↦ f t * (2 * cdf μ t - 1)) = fun t ↦ 2 * (f t * cdf μ t) - f t := by
    ext t; ring
  have hint_term : Integrable (fun t ↦ f t * (2 * cdf μ t - 1)) volume := by
    rw [hlin]; exact (hint_fcdf.const_mul 2).sub hint
  have h_univ : ∫ t : ℝ, f t = 1 := by
    have h1 := TauCeti.Probability.measureReal_withDensity_ofReal (μ := volume) (s := Set.univ)
      (ρ := f) (ae_of_all _ hnn) MeasurableSet.univ hf.aemeasurable
    rw [Measure.restrict_univ, ← hμ, probReal_univ] at h1; exact h1.symm
  have h2u := two_mul_setIntegral_mul_cdf hμ hf hnn Set.univ MeasurableSet.univ
    (fun _ _ _ _ ↦ trivial)
  rw [Measure.restrict_univ, h_univ, one_pow] at h2u
  have h_zero : ∫ t : ℝ, f t * (2 * cdf μ t - 1) = 0 := by
    rw [hlin, integral_sub (hint_fcdf.const_mul 2) hint, integral_const_mul, h2u, h_univ, sub_self]
  have hcdf_x : ∀ x, ∫ t in Set.Iic x, f t = cdf μ x := fun x ↦ by
    rw [cdf_eq_real, hμ, TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ hnn) measurableSet_Iic hf.aemeasurable]
  refine ⟨hint, hint_term, h_univ, h_zero, hcdf_x, fun x ↦ ?_⟩
  have h2x := two_mul_setIntegral_mul_cdf hμ hf hnn (Set.Iic x) measurableSet_Iic
    (fun _ _ ht hst ↦ hst.trans ht)
  rw [hlin, integral_sub (hint_fcdf.integrableOn.const_mul 2) hint.integrableOn,
    integral_const_mul, h2x, hcdf_x x]; ring

/-- First marginal density of `fgmJointPDF fX (cdf μX) fY (cdf μY) α` equals `fX`. -/
theorem margPDFX_fgmJointPDF {μX μY : Measure ℝ} [IsProbabilityMeasure μY] {fX fY : ℝ → ℝ}
    (hμY : μY = volume.withDensity (fun y ↦ ENNReal.ofReal (fY y)))
    (hfY : Measurable fY) (hYnn : ∀ y, 0 ≤ fY y) (hY0 : ∀ y ≤ 0, fY y = 0)
    (α x : ℝ) : margPDFX (fgmJointPDF fX (cdf μX) fY (cdf μY) α) x = fX x := by
  obtain ⟨hintY, hint_term, h1, h0, -, -⟩ := fgm_marginal_facts hμY hfY hYnn
  rw [margPDFX_def]
  have heq : (fun y ↦ fgmJointPDF fX (cdf μX) fY (cdf μY) α (x, y)) =
      fun y ↦ fX x * fY y + (fX x * α * (2 * cdf μX x - 1)) * (fY y * (2 * cdf μY y - 1)) := by
    ext y; rw [fgmJointPDF_def]; ring
  rw [heq, integral_add (hintY.integrableOn.const_mul _) (hint_term.integrableOn.const_mul _),
    integral_const_mul, integral_const_mul, setIntegral_Ioi_eq_integral hY0,
    setIntegral_Ioi_eq_integral (fun y hy ↦ by simp [hY0 y hy]), h1, h0, mul_one, mul_zero,
    add_zero]

/-- Second marginal density of `fgmJointPDF fX (cdf μX) fY (cdf μY) α` equals `fY`. -/
theorem margPDFY_fgmJointPDF {μX μY : Measure ℝ} [IsProbabilityMeasure μX] {fX fY : ℝ → ℝ}
    (hμX : μX = volume.withDensity (fun x ↦ ENNReal.ofReal (fX x)))
    (hfX : Measurable fX) (hXnn : ∀ x, 0 ≤ fX x) (hX0 : ∀ x ≤ 0, fX x = 0)
    (α y : ℝ) : margPDFY (fgmJointPDF fX (cdf μX) fY (cdf μY) α) y = fY y := by
  have hsymm : margPDFY (fgmJointPDF fX (cdf μX) fY (cdf μY) α) y =
      margPDFX (fgmJointPDF fY (cdf μY) fX (cdf μX) α) y := by
    rw [margPDFY_def, margPDFX_def]
    congr 1 with x; rw [fgmJointPDF_def, fgmJointPDF_def]; ring
  rw [hsymm, margPDFX_fgmJointPDF hμX hfX hXnn hX0]

private lemma integrable_and_setIntegral_fgmJointPDF_prod {μX μY : Measure ℝ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY] {fX fY : ℝ → ℝ}
    (hμX : μX = volume.withDensity (fun x ↦ ENNReal.ofReal (fX x)))
    (hμY : μY = volume.withDensity (fun y ↦ ENNReal.ofReal (fY y)))
    (hfX : Measurable fX) (hfY : Measurable fY) (hXnn : ∀ x, 0 ≤ fX x) (hYnn : ∀ y, 0 ≤ fY y)
    (α : ℝ) {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Integrable (fgmJointPDF fX (cdf μX) fY (cdf μY) α) volume ∧
      ∫ p in A ×ˢ B, fgmJointPDF fX (cdf μX) fY (cdf μY) α p =
        (∫ x in A, fX x) * (∫ y in B, fY y) +
          α * (∫ x in A, fX x * (2 * cdf μX x - 1)) *
            (∫ y in B, fY y * (2 * cdf μY y - 1)) := by
  obtain ⟨hintX, hintTX, -, -, -, -⟩ := fgm_marginal_facts hμX hfX hXnn
  obtain ⟨hintY, hintTY, -, -, -, -⟩ := fgm_marginal_facts hμY hfY hYnn
  have hp1 : Integrable (fun p : ℝ × ℝ ↦ fX p.1 * fY p.2) volume := by
    rw [Measure.volume_eq_prod]
    exact hintX.op_fst_snd continuous_mul ⟨1, fun _ _ ↦ by simp⟩ hintY
  have hp2 : Integrable (fun p : ℝ × ℝ ↦
      (α * (fX p.1 * (2 * cdf μX p.1 - 1))) * (fY p.2 * (2 * cdf μY p.2 - 1))) volume := by
    rw [Measure.volume_eq_prod]
    exact (hintTX.const_mul α).op_fst_snd continuous_mul ⟨1, fun _ _ ↦ by simp⟩ hintTY
  have hsplit : fgmJointPDF fX (cdf μX) fY (cdf μY) α = fun p : ℝ × ℝ ↦
      fX p.1 * fY p.2 +
        (α * (fX p.1 * (2 * cdf μX p.1 - 1))) * (fY p.2 * (2 * cdf μY p.2 - 1)) := by
    ext p; rw [fgmJointPDF_def]; ring
  have hrect : ∀ g₁ g₂ : ℝ → ℝ, ∫ p in A ×ˢ B, g₁ p.1 * g₂ p.2 =
      (∫ x in A, g₁ x) * (∫ y in B, g₂ y) := fun g₁ g₂ ↦ by
    rw [← integral_indicator (hA.prod hB), Measure.volume_eq_prod]
    have heq : (A ×ˢ B).indicator (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2) =
        fun p ↦ A.indicator g₁ p.1 * B.indicator g₂ p.2 := by
      ext p; by_cases hx : p.1 ∈ A <;> by_cases hy : p.2 ∈ B <;> simp [Set.mem_prod, hx, hy]
    rw [heq, integral_prod_mul, integral_indicator hA, integral_indicator hB]
  refine ⟨hsplit ▸ hp1.add hp2, ?_⟩
  rw [hsplit, integral_add hp1.integrableOn hp2.integrableOn, hrect fX fY,
    hrect (fun x ↦ α * (fX x * (2 * cdf μX x - 1))) (fun y ↦ fY y * (2 * cdf μY y - 1)),
    integral_const_mul, mul_assoc]

/-- When `μX` and `μY` are probability measures on `ℝ` with nonnegative densities `fX, fY` and
`α ∈ [-1, 1]`, `fgmJointMeasure μX μY fX fY α` is a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_fgmJointMeasure {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] {fX fY : ℝ → ℝ} {α : ℝ}
    (hμX : μX = volume.withDensity (fun x ↦ ENNReal.ofReal (fX x)))
    (hμY : μY = volume.withDensity (fun y ↦ ENNReal.ofReal (fY y)))
    (hfX : Measurable fX) (hfY : Measurable fY) (hXnn : ∀ x, 0 ≤ fX x) (hYnn : ∀ y, 0 ≤ fY y)
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) :
    IsProbabilityMeasure (fgmJointMeasure μX μY fX fY α) := by
  obtain ⟨-, -, hX1, hX0, -, -⟩ := fgm_marginal_facts hμX hfX hXnn
  obtain ⟨-, -, hY1, hY0, -, -⟩ := fgm_marginal_facts hμY hfY hYnn
  obtain ⟨hint, hrect⟩ := integrable_and_setIntegral_fgmJointPDF_prod hμX hμY hfX hfY hXnn hYnn α
    MeasurableSet.univ MeasurableSet.univ
  rw [Set.univ_prod_univ, Measure.restrict_univ, Measure.restrict_univ, hX1, hY1, hX0, hY0] at hrect
  refine ⟨?_⟩
  rw [fgmJointMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ (fgmJointPDF_nonneg μX μY hXnn hYnn hα)), hrect]
  norm_num

/-- Lower-quadrant evaluation of `fgmJointMeasure` recovers `ProbabilityTheory.Copula.fgm` applied
to the marginal cumulative distribution functions `cdf μX x` and `cdf μY y`. -/
theorem fgmJointMeasure_Iic_prod {μX μY : Measure ℝ} [IsProbabilityMeasure μX]
    [IsProbabilityMeasure μY] {fX fY : ℝ → ℝ} {α : ℝ}
    (hμX : μX = volume.withDensity (fun x ↦ ENNReal.ofReal (fX x)))
    (hμY : μY = volume.withDensity (fun y ↦ ENNReal.ofReal (fY y)))
    (hfX : Measurable fX) (hfY : Measurable fY) (hXnn : ∀ x, 0 ≤ fX x) (hYnn : ∀ y, 0 ≤ fY y)
    (hα : α ∈ Set.Icc (-1 : ℝ) 1) (x y : ℝ) :
    (fgmJointMeasure μX μY fX fY α).real (Set.Iic x ×ˢ Set.Iic y) =
      Copula.fgm α hα ⟨cdf μX x, ⟨cdf_nonneg μX x, cdf_le_one μX x⟩⟩
        ⟨cdf μY y, ⟨cdf_nonneg μY y, cdf_le_one μY y⟩⟩ := by
  obtain ⟨-, -, -, -, hFX, hTX⟩ := fgm_marginal_facts hμX hfX hXnn
  obtain ⟨-, -, -, -, hFY, hTY⟩ := fgm_marginal_facts hμY hfY hYnn
  obtain ⟨hint, hrect⟩ := integrable_and_setIntegral_fgmJointPDF_prod hμX hμY hfX hfY hXnn hYnn α
    (measurableSet_Iic (a := x)) (measurableSet_Iic (a := y))
  rw [fgmJointMeasure_def, TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_of_all _ (fgmJointPDF_nonneg μX μY hXnn hYnn hα))
    (measurableSet_Iic.prod measurableSet_Iic) hint.aestronglyMeasurable.aemeasurable.restrict,
    hrect, hFX x, hFY y, hTX x, hTY y, Copula.fgm_apply]
  dsimp only; ring

/-! ### Reflection Identity and Multivariate Partial-Sum Extension -/

/-- Swapping `(X, Y)` reflects the unit conditional convolution density via `v ↦ 1 - v`. -/
theorem condUnitPDF_swap (fXY : ℝ × ℝ → ℝ) (v : ℝ) :
    condUnitPDF (fun p ↦ fXY p.swap) v = condUnitPDF fXY (1 - v) := by
  have hmem : v ∈ Set.Ioo (0 : ℝ) 1 ↔ 1 - v ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨fun hv ↦ ⟨sub_pos.mpr hv.2, by linarith [hv.1]⟩,
     fun hv ↦ ⟨by linarith [hv.2], sub_pos.mp hv.1⟩⟩
  by_cases hv : v ∈ Set.Ioo (0 : ℝ) 1
  · rw [condUnitPDF_of_mem_Ioo _ hv, condUnitPDF_of_mem_Ioo _ (hmem.mp hv), convSumPDF_swap]
    simp [sub_sub_cancel]
  · rw [condUnitPDF_of_notMem_Ioo _ hv, condUnitPDF_of_notMem_Ioo _ (mt hmem.mpr hv)]

private def subLeftOneEquiv : ℝ ≃ᵐ ℝ where
  toFun u := 1 - u
  invFun v := 1 - v
  left_inv u := by ring
  right_inv v := by ring
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

/-- Pushing `condUnitMeasure fXY` forward along `u ↦ 1 - u` yields the unit conditional measure of
`p ↦ fXY p.swap`. -/
theorem map_one_sub_condUnitMeasure (fXY : ℝ × ℝ → ℝ) :
    (condUnitMeasure fXY).map (fun u ↦ 1 - u) = condUnitMeasure (fun p ↦ fXY p.swap) := by
  have he : MeasurePreserving subLeftOneEquiv (volume : Measure ℝ) volume :=
    volume.measurePreserving_sub_left 1
  change (condUnitMeasure fXY).map subLeftOneEquiv = condUnitMeasure (fun p ↦ fXY p.swap)
  rw [condUnitMeasure_def, condUnitMeasure_def, map_withDensity_equiv subLeftOneEquiv he]
  refine withDensity_congr_ae (ae_of_all _ fun v ↦ ?_)
  dsimp [subLeftOneEquiv]; rw [condUnitPDF_swap]

/-- Partial sum `∑_{i < k} X_i` of the first `k` coordinates of an `n`-component random vector. -/
def partialPosSum {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), X i ω

/-- Definitional unfolding of `partialPosSum`. -/
theorem partialPosSum_def {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (k : ℕ) (ω : Ω) :
    partialPosSum X k ω = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), X i ω := (rfl)

/-- Complementary partial sum `∑_{k ≤ i} X_i` of an `n`-component random vector. -/
def complPosSum {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val), X i ω

/-- Definitional unfolding of `complPosSum`. -/
theorem complPosSum_def {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (k : ℕ) (ω : Ω) :
    complPosSum X k ω = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val), X i ω := (rfl)

/-- Decomposition of the full sum `∑ i, X i ω` into `partialPosSum X k ω + complPosSum X k ω`. -/
theorem partialPosSum_add_complPosSum {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (k : ℕ) (ω : Ω) :
    partialPosSum X k ω + complPosSum X k ω = ∑ i, X i ω := by
  rw [partialPosSum_def, complPosSum_def]
  have hflt : Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val) =
      Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < k) := by ext i; simp [not_lt]
  rw [hflt]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < k) (fun i ↦ X i ω)

/-- If `1 ≤ k < n` and each coordinate `X i` is almost surely positive, then `partialPosSum X k` and
`complPosSum X k` are almost surely positive and `partialPosSum X k / ∑ i, X i ∈ (0, 1)` almost
surely. -/
theorem ae_pos_partialPosSum_complPosSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} {X : Fin n → Ω → ℝ} (hk1 : 1 ≤ k) (hkn : k < n)
    (hpos : ∀ i, ∀ᵐ ω ∂P, 0 < X i ω) :
    ∀ᵐ ω ∂P, 0 < partialPosSum X k ω ∧ 0 < complPosSum X k ω ∧
      partialPosSum X k ω / (∑ i, X i ω) ∈ Set.Ioo (0 : ℝ) 1 := by
  filter_upwards [ae_all_iff.mpr hpos] with ω hω
  have hp1 : 0 < partialPosSum X k ω := Finset.sum_pos (fun i _ ↦ hω i)
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
  have hp2 : 0 < complPosSum X k ω := Finset.sum_pos (fun i _ ↦ hω i)
    ⟨⟨k, hkn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  have htot : 0 < ∑ i, X i ω := by
    rw [← partialPosSum_add_complPosSum X k ω]; exact add_pos hp1 hp2
  refine ⟨hp1, hp2, div_pos hp1 htot, (div_lt_one htot).mpr ?_⟩
  rw [← partialPosSum_add_complPosSum X k ω]; linarith

/-- Reduction of the regular conditional distribution of `partialPosSum X k` given `∑ i, X i` to
conditioning on `partialPosSum X k + complPosSum X k`. -/
theorem condDistrib_partialPosSum_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {n : ℕ} (X : Fin n → Ω → ℝ) (k : ℕ) :
    condDistrib (partialPosSum X k) (fun ω ↦ ∑ i, X i ω) P =
      condDistrib (partialPosSum X k) (fun ω ↦ partialPosSum X k ω + complPosSum X k ω) P := by
  congr 1 with ω; exact (partialPosSum_add_complPosSum X k ω).symm

/-! ### Baseline Lindley Distribution on `(0, ∞)` -/

/-- Real-valued probability density function
`f(x | θ) = θ² (1 + x) exp(-θ x) / (1 + θ)` for `x > 0` (and `0` on `(-∞, 0]`) of the Lindley
distribution. -/
def lindleyPDFReal (θ x : ℝ) : ℝ :=
  if 0 < x then θ ^ 2 * (1 + x) * Real.exp (-θ * x) / (1 + θ) else 0

/-- Definitional unfolding of `lindleyPDFReal`. -/
theorem lindleyPDFReal_def (θ x : ℝ) :
    lindleyPDFReal θ x =
      if 0 < x then θ ^ 2 * (1 + x) * Real.exp (-θ * x) / (1 + θ) else 0 := (rfl)

/-- `lindleyPDFReal` vanishes on `(-∞, 0]`. -/
@[simp, grind =] theorem lindleyPDFReal_of_nonpos (θ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    lindleyPDFReal θ x = 0 := by rw [lindleyPDFReal_def, ite_eq_right (not_lt.mpr hx)]

/-- Evaluation of `lindleyPDFReal` for `0 < x`. -/
theorem lindleyPDFReal_of_pos (θ : ℝ) {x : ℝ} (hx : 0 < x) :
    lindleyPDFReal θ x = θ ^ 2 * (1 + x) * Real.exp (-θ * x) / (1 + θ) := by
  rw [lindleyPDFReal_def, ite_eq_left hx]

/-- For `0 < θ`, `lindleyPDFReal θ` is nonnegative everywhere on `ℝ`. -/
theorem lindleyPDFReal_nonneg {θ : ℝ} (hθ : 0 < θ) (x : ℝ) : 0 ≤ lindleyPDFReal θ x := by
  rw [lindleyPDFReal_def]; split_ifs with hx <;> positivity

/-- `lindleyPDFReal θ` is continuous on `(0, ∞)`. -/
@[fun_prop] theorem continuousOn_lindleyPDFReal (θ : ℝ) :
    ContinuousOn (lindleyPDFReal θ) (Set.Ioi 0) :=
  ContinuousOn.congr (f := fun x ↦ θ ^ 2 * (1 + x) * Real.exp (-θ * x) / (1 + θ)) (by fun_prop)
    (fun x hx ↦ lindleyPDFReal_of_pos θ hx)

/-- `lindleyPDFReal θ` is Borel measurable on `ℝ`. -/
@[fun_prop] theorem measurable_lindleyPDFReal (θ : ℝ) : Measurable (lindleyPDFReal θ) := by
  unfold lindleyPDFReal; exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- `ℝ≥0∞`-valued probability density function of the Lindley distribution. -/
def lindleyPDF (θ x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (lindleyPDFReal θ x)

/-- Definitional unfolding of `lindleyPDF`. -/
theorem lindleyPDF_def (θ x : ℝ) : lindleyPDF θ x = ENNReal.ofReal (lindleyPDFReal θ x) := (rfl)

/-- `lindleyPDF θ` is measurable on `ℝ`. -/
@[fun_prop] theorem measurable_lindleyPDF (θ : ℝ) : Measurable (lindleyPDF θ) :=
  (measurable_lindleyPDFReal θ).ennreal_ofReal

/-- Measure on `ℝ` defined by the Lindley distribution with parameter `θ`. -/
def lindleyMeasure (θ : ℝ) : Measure ℝ := volume.withDensity (lindleyPDF θ)

/-- Definitional unfolding of `lindleyMeasure`. -/
theorem lindleyMeasure_def (θ : ℝ) : lindleyMeasure θ = volume.withDensity (lindleyPDF θ) := (rfl)

/-- Two-component mixture decomposition of `lindleyMeasure θ` (`0 < θ`) into `expMeasure θ` with
weight `θ / (1 + θ)` and `gammaMeasure 2 θ` with weight `1 / (1 + θ)`. -/
theorem lindleyMeasure_eq_add_smul {θ : ℝ} (hθ : 0 < θ) :
    lindleyMeasure θ =
      ENNReal.ofReal (θ / (1 + θ)) • expMeasure θ +
        ENNReal.ofReal (1 / (1 + θ)) • gammaMeasure 2 θ := by
  have hm1 := TauCeti.Probability.measurable_gammaPDF 1 θ
  have hm2 := TauCeti.Probability.measurable_gammaPDF 2 θ
  rw [lindleyMeasure_def, expMeasure, gammaMeasure, gammaMeasure,
    ← withDensity_smul (ENNReal.ofReal (θ / (1 + θ))) hm1,
    ← withDensity_smul (ENNReal.ofReal (1 / (1 + θ))) hm2,
    ← withDensity_add_right _ (hm2.const_smul _)]
  refine withDensity_congr_ae ?_; filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx0
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lindleyPDF_def]
  rcases lt_trichotomy x 0 with hxneg | rfl | hxpos
  · rw [lindleyPDFReal_of_nonpos θ hxneg.le, ENNReal.ofReal_zero,
      gammaPDF_of_neg hxneg, gammaPDF_of_neg hxneg, mul_zero, mul_zero, add_zero]
  · exact (hx0 rfl).elim
  · rw [lindleyPDFReal_of_pos θ hxpos, gammaPDF_of_nonneg hxpos.le, gammaPDF_of_nonneg hxpos.le]
    have hw1 : 0 ≤ θ / (1 + θ) := by positivity
    have hw2 : 0 ≤ 1 / (1 + θ) := by positivity
    have hg1 : 0 ≤ θ ^ (1 : ℝ) / Real.Gamma 1 * x ^ ((1 : ℝ) - 1) * Real.exp (-(θ * x)) := by
      positivity
    have hg2 : 0 ≤ θ ^ (2 : ℝ) / Real.Gamma 2 * x ^ ((2 : ℝ) - 1) * Real.exp (-(θ * x)) := by
      positivity
    rw [← ENNReal.ofReal_mul hw1, ← ENNReal.ofReal_mul hw2,
      ← ENNReal.ofReal_add (mul_nonneg hw1 hg1) (mul_nonneg hw2 hg2)]
    congr 1
    have hpow2 : θ ^ (2 : ℝ) = θ ^ 2 := Real.rpow_natCast θ 2
    have hx1 : x ^ ((2 : ℝ) - 1) = x := by norm_num
    have hG2 : Real.Gamma 2 = 1 := by simp
    rw [Real.rpow_one, Real.Gamma_one, sub_self, Real.rpow_zero, hG2, hpow2, hx1,
      neg_mul_eq_neg_mul]; field_simp

/-- For `0 < θ`, `lindleyMeasure θ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_lindleyMeasure {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (lindleyMeasure θ) := by
  have : IsProbabilityMeasure (expMeasure θ) := isProbabilityMeasure_expMeasure hθ
  have : IsProbabilityMeasure (gammaMeasure 2 θ) := isProbabilityMeasure_gammaMeasure zero_lt_two hθ
  refine ⟨?_⟩
  rw [lindleyMeasure_eq_add_smul hθ, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hsum : θ / (1 + θ) + 1 / (1 + θ) = 1 := by field_simp; ring
  rw [hsum, ENNReal.ofReal_one]

/-- `lindleyMeasure θ` assigns zero mass to `(-∞, 0]`. -/
theorem lindleyMeasure_Iic_zero (θ : ℝ) : lindleyMeasure θ (Set.Iic 0) = 0 := by
  rw [lindleyMeasure_def, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic (fun x hx ↦ by
      rw [lindleyPDF_def, lindleyPDFReal_of_nonpos θ hx, ENNReal.ofReal_zero]), lintegral_zero]

/-- For `0 < θ`, `lindleyPDFReal θ` is integrable over `ℝ`. -/
theorem integrable_lindleyPDFReal {θ : ℝ} (hθ : 0 < θ) : Integrable (lindleyPDFReal θ) := by
  have : IsProbabilityMeasure (lindleyMeasure θ) := isProbabilityMeasure_lindleyMeasure hθ
  exact TauCeti.Probability.integrable_of_eq_withDensity (lindleyMeasure_def θ)
    (measurable_lindleyPDFReal θ).aemeasurable (ae_of_all _ (lindleyPDFReal_nonneg hθ))

/-- For `0 < θ`, `lindleyPDFReal θ` integrates to `1` over `ℝ`. -/
theorem integral_lindleyPDFReal {θ : ℝ} (hθ : 0 < θ) : ∫ x, lindleyPDFReal θ x = 1 := by
  have hprob : IsProbabilityMeasure (lindleyMeasure θ) := isProbabilityMeasure_lindleyMeasure hθ
  have h := TauCeti.Probability.measureReal_withDensity_ofReal (μ := volume) (s := Set.univ)
    (ae_of_all _ (lindleyPDFReal_nonneg hθ)) MeasurableSet.univ
    (measurable_lindleyPDFReal θ).aemeasurable
  rw [Measure.restrict_univ] at h
  have h' : (lindleyMeasure θ).real Set.univ = ∫ x, lindleyPDFReal θ x := h
  exact h'.symm.trans (@probReal_univ _ _ _ hprob)

/-- Any random variable with law `lindleyMeasure θ` admits a probability density function with
respect to Lebesgue measure. -/
theorem hasPDF_of_hasLaw_lindleyMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {θ : ℝ} (hX : HasLaw X (lindleyMeasure θ) P) : HasPDF X P :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity (measurable_lindleyPDF θ).aemeasurable hX

/-- If `X` has law `lindleyMeasure θ`, its Radon–Nikodym density agrees almost everywhere with
`lindleyPDF θ`. -/
theorem pdf_eq_lindleyPDF_of_hasLaw_lindleyMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {θ : ℝ} (hX : HasLaw X (lindleyMeasure θ) P) :
    pdf X P =ᵐ[volume] lindleyPDF θ :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity (measurable_lindleyPDF θ).aemeasurable hX

/-- For `0 < θ` and `x ≤ 0`, `cdf (lindleyMeasure θ) x = 0`. -/
theorem cdf_lindleyMeasure_of_nonpos {θ : ℝ} (hθ : 0 < θ) {x : ℝ} (hx : x ≤ 0) :
    cdf (lindleyMeasure θ) x = 0 := by
  have : IsProbabilityMeasure (lindleyMeasure θ) := isProbabilityMeasure_lindleyMeasure hθ
  rw [cdf_eq_real, measureReal_def,
    measure_mono_null (Set.Iic_subset_Iic.mpr hx) (lindleyMeasure_Iic_zero θ), ENNReal.toReal_zero]

/-- Closed-form cumulative distribution function
`1 - (1 + θ + θ x) / (1 + θ) * exp(-θ x)` of `lindleyMeasure θ` (`0 < θ`) for `0 ≤ x`. -/
theorem cdf_lindleyMeasure_of_nonneg {θ : ℝ} (hθ : 0 < θ) {x : ℝ} (hx : 0 ≤ x) :
    cdf (lindleyMeasure θ) x = 1 - (1 + θ + θ * x) / (1 + θ) * Real.exp (-θ * x) := by
  have : IsProbabilityMeasure (lindleyMeasure θ) := isProbabilityMeasure_lindleyMeasure hθ
  rw [cdf_eq_real, lindleyMeasure_def]
  change (volume.withDensity (fun t ↦ ENNReal.ofReal (lindleyPDFReal θ t))).real (Set.Iic x) = _
  rw [TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_of_all _ (lindleyPDFReal_nonneg hθ)) measurableSet_Iic
    (measurable_lindleyPDFReal θ).aemeasurable,
    setIntegral_Iic_eq_intervalIntegral (fun t ht ↦ lindleyPDFReal_of_nonpos θ ht) hx]
  have hcongr : ∫ t in (0 : ℝ)..x, lindleyPDFReal θ t =
      ∫ t in (0 : ℝ)..x, θ ^ 2 * (1 + t) * Real.exp (-θ * t) / (1 + θ) := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [Set.uIoc_of_le hx] at ht; exact lindleyPDFReal_of_pos θ ht.1
  rw [hcongr]
  let G : ℝ → ℝ := fun t ↦ -((1 + θ + θ * t) / (1 + θ) * Real.exp (-θ * t))
  have hderiv : ∀ t ∈ Set.uIcc 0 x,
      HasDerivAt G (θ ^ 2 * (1 + t) * Real.exp (-θ * t) / (1 + θ)) t := fun t _ ↦ by
    have hd1 : HasDerivAt (fun s ↦ (1 + θ + θ * s) / (1 + θ)) (θ / (1 + θ)) t := by
      convert (((hasDerivAt_id' t).const_mul θ).const_add (1 + θ)).div_const (1 + θ) using 1; ring
    have hd2 : HasDerivAt (fun s ↦ Real.exp (-θ * s)) (-θ * Real.exp (-θ * t)) t := by
      convert ((hasDerivAt_id' t).const_mul (-θ)).exp using 1; ring
    convert (hd1.mul hd2).neg using 1; field_simp; ring
  have hint_cont : IntervalIntegrable
      (fun t ↦ θ ^ 2 * (1 + t) * Real.exp (-θ * t) / (1 + θ)) volume 0 x :=
    (by fun_prop : Continuous (fun t ↦ θ ^ 2 * (1 + t) * Real.exp (-θ * t) / (1 + θ)))
      |>.intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cont]
  dsimp [G]
  have h1θ : (1 + θ) ≠ 0 := by positivity
  simp only [mul_zero, add_zero, div_self h1θ, Real.exp_zero]; ring

end Papers.arxiv_2101_04661
