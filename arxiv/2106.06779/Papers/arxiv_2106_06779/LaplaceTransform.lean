module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomvelo Sibisi, "A Cluster Model for Growth
   of Random Trees", arXiv:2106.06779, https://arxiv.org/abs/2106.06779. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Cumulative Distributions and Laplace Transforms on the Nonnegative Half-Line

This module formalizes the basic definitions of Section 2 (`sec:prelim`) of Nomvelo Karabo Sibisi,
*"A Cluster Model for Growth of Random Trees"* (`arXiv:2106.06779`).

## Main declarations

- `Papers.arxiv_2106_06779.cdfOfPosDensity`: cumulative distribution function
  `F(x) = \int_0^x f(u)\,du` associated to a density `f` on `(0, \infty)`.
- `Papers.arxiv_2106_06779.laplaceTransformDensity`: Laplace transform
  `\mathcal{L}\{f\}(s) = \int_0^\infty e^{-sx} f(x)\,dx` on `(0, \infty)`.
- `Papers.arxiv_2106_06779.supportPosDensity`: measure on `(0, \infty)` with Lebesgue density
  `f`.

## Source correspondence

- `Cluster_Final.tex:546-552` (Notation): `cdfOfPosDensity`, `tendsto_cdfOfPosDensity_atTop`,
  `hasDerivAt_cdfOfPosDensity`.
- `Cluster_Final.tex:554-569` (`eq:laplaceF`, `eq:laplacef`): `laplaceTransformDensity`,
  `laplaceTransformDensity_eq_laplaceTransform`.

## Formalization Notes

None for this module.
-/

public section

namespace Papers.arxiv_2106_06779

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### Cumulative distribution functions and Laplace transforms on `(0, \infty)` -/

/-- The cumulative distribution function `F(x) = \int_0^x f(u)\,du` associated to a density `f`
on `(0, \infty)`, vanishing for `x ≤ 0`. -/
noncomputable def cdfOfPosDensity (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then ∫ u in Ioc (0 : ℝ) x, f u else 0

/-- Definitional unfolding lemma for `cdfOfPosDensity`. -/
theorem cdfOfPosDensity_def (f : ℝ → ℝ) (x : ℝ) :
    cdfOfPosDensity f x = if 0 < x then ∫ u in Ioc (0 : ℝ) x, f u else 0 := by
  rfl

/-- For `x ≤ 0`, `cdfOfPosDensity f x = 0`. -/
@[simp]
theorem cdfOfPosDensity_of_nonpos (f : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    cdfOfPosDensity f x = 0 := by
  simp [cdfOfPosDensity, not_lt.mpr hx]

/-- On `0 < x`, `cdfOfPosDensity f x = ∫ u in Ioc 0 x, f u`. -/
@[simp]
theorem cdfOfPosDensity_of_pos (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    cdfOfPosDensity f x = ∫ u in Ioc (0 : ℝ) x, f u := by
  simp [cdfOfPosDensity, hx]

/-- If `f` is integrable on `(0, \infty)` with total integral `1`, then `cdfOfPosDensity f x → 1`
as `x → +\infty` (`Cluster_Final.tex:551`). -/
theorem tendsto_cdfOfPosDensity_atTop {f : ℝ → ℝ} (hf_int : IntegrableOn f (Ioi (0 : ℝ)))
    (hf_tot : ∫ u in Ioi (0 : ℝ), f u = 1) :
    Tendsto (cdfOfPosDensity f) atTop (𝓝 1) := by
  have h_tend := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hf_int tendsto_id
  rw [hf_tot] at h_tend
  refine h_tend.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp [intervalIntegral.integral_of_le hx.le, cdfOfPosDensity_of_pos f hx]

/-- At any `x > 0` where `f` is locally integrable on `(0, x + 1]` and continuous at `x`,
`cdfOfPosDensity f` has derivative `f x` (`Cluster_Final.tex:549`). -/
theorem hasDerivAt_cdfOfPosDensity {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf_int : IntegrableOn f (Ioc (0 : ℝ) (x + 1))) (hf_cont : ContinuousAt f x) :
    HasDerivAt (cdfOfPosDensity f) (f x) x := by
  have h_hint : IntervalIntegrable f volume 0 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
    exact hf_int.mono_set (Ioc_subset_Ioc_right (le_of_lt (lt_add_one x)))
  have h_str : StronglyMeasurableAtFilter f (𝓝 x) volume := by
    refine ⟨Ioo (0 : ℝ) (x + 1), IsOpen.mem_nhds isOpen_Ioo ⟨hx, lt_add_one x⟩, ?_⟩
    exact (hf_int.mono_set Ioo_subset_Ioc_self).aestronglyMeasurable
  have h_ftc : HasDerivAt (fun y : ℝ ↦ ∫ u in (0 : ℝ)..y, f u) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right h_hint h_str hf_cont
  refine h_ftc.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hx] with y hy
  rw [cdfOfPosDensity_of_pos f hy, intervalIntegral.integral_of_le hy.le]

/-- The Laplace transform `\mathcal{L}\{f\}(s) = \int_0^\infty e^{-sx} f(x)\,dx` of a function
`f : ℝ → ℝ` on the nonnegative half-line. -/
noncomputable def laplaceTransformDensity (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * f x

/-- Definitional unfolding lemma for `laplaceTransformDensity`. -/
theorem laplaceTransformDensity_def (f : ℝ → ℝ) (s : ℝ) :
    laplaceTransformDensity f s = ∫ x in Ioi (0 : ℝ), Real.exp (-s * x) * f x := by
  rfl

/-- At `s = 0`, the Laplace transform of a density equals its integral over `(0, \infty)`. -/
@[simp]
theorem laplaceTransformDensity_zero (f : ℝ → ℝ) :
    laplaceTransformDensity f 0 = ∫ x in Ioi (0 : ℝ), f x := by
  simp [laplaceTransformDensity]

/-- Nonnegativity of `laplaceTransformDensity` for functions nonnegative on `(0, \infty)`. -/
theorem laplaceTransformDensity_nonneg {f : ℝ → ℝ} (hf : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x) (s : ℝ) :
    0 ≤ laplaceTransformDensity f s := by
  rw [laplaceTransformDensity]
  refine setIntegral_nonneg measurableSet_Ioi fun x hx ↦ ?_
  exact mul_nonneg (Real.exp_nonneg _) (hf x hx)

/-- The measure on `ℝ` supported on `(0, \infty)` with Lebesgue density `f`. -/
noncomputable def supportPosDensity (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity fun x ↦ ENNReal.ofReal (f x)

/-- Definitional unfolding lemma for `supportPosDensity`. -/
theorem supportPosDensity_def (f : ℝ → ℝ) :
    supportPosDensity f =
      (volume.restrict (Ioi (0 : ℝ))).withDensity fun x ↦ ENNReal.ofReal (f x) := by
  rfl

/-- Presentation of `supportPosDensity f` as a global `volume.withDensity` using `Ioi 0`. -/
theorem supportPosDensity_eq_withDensity_ite (f : ℝ → ℝ) :
    supportPosDensity f =
      volume.withDensity fun x ↦ ENNReal.ofReal (if 0 < x then f x else 0) := by
  rw [supportPosDensity_def, ← withDensity_indicator measurableSet_Ioi]
  congr 1
  ext x
  by_cases hx : 0 < x
  · simp [hx]
  · simp [hx]

/-- `supportPosDensity f` assigns zero mass to `(-∞, 0]`. -/
@[simp]
theorem supportPosDensity_Iic_zero (f : ℝ → ℝ) :
    supportPosDensity f (Iic 0) = 0 := by
  rw [supportPosDensity_def, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have hdisj : Iic (0 : ℝ) ∩ Ioi 0 = ∅ := by ext x; simp [not_lt]
  rw [hdisj, Measure.restrict_empty, lintegral_zero_measure]

/-- Points drawn from `supportPosDensity f` lie in `(0, \infty)` almost surely. -/
theorem ae_pos_supportPosDensity (f : ℝ → ℝ) :
    ∀ᵐ x ∂supportPosDensity f, 0 < x := by
  rw [ae_iff]
  simpa only [not_lt, ← Iic_def] using supportPosDensity_Iic_zero f

/-- `supportPosDensity f` is a finite measure whenever `f` is integrable on `(0, \infty)`. -/
theorem isFiniteMeasure_supportPosDensity {f : ℝ → ℝ}
    (hf_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x)
    (hf_integrable : IntegrableOn f (Ioi (0 : ℝ))) :
    IsFiniteMeasure (supportPosDensity f) := by
  refine ⟨?_⟩
  rw [supportPosDensity_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_integrable
      ((ae_restrict_mem measurableSet_Ioi).mono hf_nonneg)]
  exact ENNReal.ofReal_lt_top

/-- `supportPosDensity f` is a probability measure whenever `f` is nonnegative on `(0, \infty)`
and integrates to `1` over `(0, \infty)`. -/
theorem isProbabilityMeasure_supportPosDensity {f : ℝ → ℝ}
    (hf_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x)
    (hf_int : ∫ x in Ioi (0 : ℝ), f x = 1)
    (hf_integrable : IntegrableOn f (Ioi (0 : ℝ))) :
    IsProbabilityMeasure (supportPosDensity f) := by
  refine ⟨?_⟩
  rw [supportPosDensity_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h_eq : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (f x)) =
      ENNReal.ofReal (∫ x in Ioi (0 : ℝ), f x) :=
    (ofReal_integral_eq_lintegral_ofReal hf_integrable
      ((ae_restrict_mem measurableSet_Ioi).mono hf_nonneg)).symm
  rw [h_eq, hf_int, ENNReal.ofReal_one]

/-- Bridge between `laplaceTransformDensity` and `TauCeti.laplaceTransform` on `Measure ℝ≥0`
(`eq:laplaceF` and `eq:laplacef`). -/
theorem laplaceTransformDensity_eq_laplaceTransform {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x) (s : ℝ) :
    laplaceTransformDensity f s =
      TauCeti.laplaceTransform ((supportPosDensity f).map Real.toNNReal) s := by
  rw [laplaceTransformDensity_def, TauCeti.laplaceTransform_apply, supportPosDensity_def]
  rw [integral_map measurable_real_toNNReal.aemeasurable]
  · rw [integral_withDensity_eq_integral_toReal_smul (hf_meas.ennreal_ofReal)
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [ENNReal.toReal_ofReal (hf_nonneg x hx), Real.coe_toNNReal x hx0, smul_eq_mul,
      show -(s * x) = -s * x by ring, mul_comm]
  · refine Measurable.aestronglyMeasurable ?_
    exact Real.measurable_exp.comp (measurable_const.mul measurable_coe_nnreal_real).neg

/-- Two measurable functions continuous and nonnegative on `(0, ∞)` with equal `supportPosDensity`
measures agree pointwise on `(0, ∞)`. -/
theorem eqOn_Ioi_of_supportPosDensity_eq_of_continuousOn {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_cont : ContinuousOn f (Ioi (0 : ℝ))) (hg_cont : ContinuousOn g (Ioi (0 : ℝ)))
    (hf_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x) (hg_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ g x)
    (h_eq : supportPosDensity f = supportPosDensity g) :
    EqOn f g (Ioi (0 : ℝ)) := by
  have hmeas_f : Measurable fun x : ℝ ↦ ENNReal.ofReal (if 0 < x then f x else 0) :=
    ENNReal.measurable_ofReal.comp (hf_meas.ite measurableSet_Ioi measurable_const)
  have hmeas_g : Measurable fun x : ℝ ↦ ENNReal.ofReal (if 0 < x then g x else 0) :=
    ENNReal.measurable_ofReal.comp (hg_meas.ite measurableSet_Ioi measurable_const)
  have h_ae : (fun x ↦ ENNReal.ofReal (if 0 < x then f x else 0)) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (if 0 < x then g x else 0) := by
    rw [supportPosDensity_eq_withDensity_ite, supportPosDensity_eq_withDensity_ite] at h_eq
    have hf_rn := Measure.rnDeriv_withDensity volume hmeas_f
    have hg_rn := Measure.rnDeriv_withDensity volume hmeas_g
    exact hf_rn.symm.trans (by simpa [h_eq] using hg_rn)
  intro x hx
  by_contra hne
  have hcont_sub : ContinuousOn (fun y ↦ f y - g y) (Ioi (0 : ℝ)) := hf_cont.sub hg_cont
  have hnhds : ∀ᶠ y in 𝓝 x, y ∈ Ioi (0 : ℝ) ∧ f y ≠ g y := by
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ Ioi (0 : ℝ) := isOpen_Ioi.mem_nhds hx
    have h2 : ∀ᶠ y in 𝓝 x, f y - g y ≠ 0 :=
      (hcont_sub.continuousAt (isOpen_Ioi.mem_nhds hx)).eventually_ne (sub_ne_zero.mpr hne)
    exact h1.and (h2.mono fun y hy ↦ sub_ne_zero.mp hy)
  obtain ⟨U, hUsub, hUopen, hxU⟩ := eventually_nhds_iff.mp hnhds
  have hUpos : 0 < volume U := hUopen.measure_pos volume ⟨x, hxU⟩
  have hdisj : ∀ y ∈ U,
      ENNReal.ofReal (if 0 < y then f y else 0) ≠ ENNReal.ofReal (if 0 < y then g y else 0) := by
    intro y hy heq
    have hy0 : 0 < y := (hUsub y hy).1
    have hfne : f y ≠ g y := (hUsub y hy).2
    simp only [hy0, ↓reduceIte] at heq
    exact hfne ((ENNReal.ofReal_eq_ofReal_iff (hf_nn y hy0) (hg_nn y hy0)).mp heq)
  have hzero : volume U = 0 :=
    measure_mono_null (fun y hy ↦ hdisj y hy) (ae_iff.mp h_ae)
  exact hUpos.ne' hzero

end Papers.arxiv_2106_06779

end
