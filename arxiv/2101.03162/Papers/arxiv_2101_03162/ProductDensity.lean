module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imène Trigui, Edouard Komi Agbogla,
   Mustapha Benjillali, Wessam Ajib, Wei-Ping Zhu, "Bit Error Rate Analysis for Reconfigurable
   Intelligent Surfaces with Phase Errors", arXiv:2101.03162 (v1),
   https://arxiv.org/abs/2101.03162. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Density
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Phase Cosine and Rayleigh-Phase Product Densities

This module formalizes the probability density functions of the quantized phase cosine
$v_i = \cos(\theta_i^{\mathcal{E}})$ and of the product $g_i v_i$ from Section 3
(Eqs. (9), (11), and (12)) of Trigui, Agbogla, Benjillali, Ajib, and Zhu,
*Bit Error Rate Analysis for Reconfigurable Intelligent Surfaces with Phase Errors*
(`arXiv:2101.03162v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.03162».phaseCosinePDF` — PDF of $v_i = \cos(\theta_i^{\mathcal{E}})$
  (Eq. (9)).
* `Papers.«arxiv-2101.03162».integral_cos_uniformMeasure`,
  `Papers.«arxiv-2101.03162».map_cos_uniformMeasure`,
  `Papers.«arxiv-2101.03162».hasLaw_cos_uniformMeasure`,
  `Papers.«arxiv-2101.03162».hasPDF_cos_uniformMeasure` — pushforward law and PDF of
  $\cos(\theta_i^{\mathcal{E}})$ under uniform phase errors.
* `Papers.«arxiv-2101.03162».rayleighPhaseProductPDF` — PDF of $g_i v_i$ (Eq. (12)).
* `Papers.«arxiv-2101.03162».rayleighPhaseProductPDF_eq_integral` — repaired integral formula
  (Eq. (11) with missing factor $x$ restored), and
  `Papers.«arxiv-2101.03162».literal_eq11_ne_rayleighPhaseProductPDF` — counterexample showing
  literal Eq. (11) without $x$ differs whenever $x \neq 1$.
* `Papers.«arxiv-2101.03162».integral_mul_cos_weibull_uniform` — exact PDF of $g_i \cos(\theta_i)$.
* `Papers.«arxiv-2101.03162».hasPDF_prod_weibull_cos` — shared Tonelli product-density pipeline
  for $h_i g_i \cos(\theta_i)$.

## Source correspondence

Formalizes Eqs. (9), (11) (repaired), and (12) in `RIS_TWCL.tex`
(`arXiv:2101.03162v1`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2101_03162

private lemma mul_exp_neg_le_one (u : ℝ) : u * Real.exp (-u) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ (by linarith [Real.add_one_le_exp u]) (Real.exp_pos u).le

/-! ### Phase cosine and Rayleigh-phase product densities -/

/-- PDF of $v_i = \cos(\theta_i^{\mathcal{E}})$ for $\theta_i^{\mathcal{E}}$ uniform on
$[-\pi/L, \pi/L]$. -/
def phaseCosinePDF (L v : ℝ) : ℝ :=
  if Real.cos (Real.pi / L) < v ∧ v < 1 then L / (Real.pi * Real.sqrt (1 - v ^ 2)) else 0

/-- Defining equation for `phaseCosinePDF`. -/
theorem phaseCosinePDF_def (L v : ℝ) :
    phaseCosinePDF L v =
      if Real.cos (Real.pi / L) < v ∧ v < 1 then
        L / (Real.pi * Real.sqrt (1 - v ^ 2))
      else 0 :=
  (rfl)

/-- Evaluation of `phaseCosinePDF` inside its open support interval `(cos (π / L), 1)`. -/
@[simp]
theorem phaseCosinePDF_of_mem {L v : ℝ} (hv : Real.cos (Real.pi / L) < v ∧ v < 1) :
    phaseCosinePDF L v = L / (Real.pi * Real.sqrt (1 - v ^ 2)) := by
  rw [phaseCosinePDF_def, ite_eq_left hv]

/-- Evaluation of `phaseCosinePDF` outside `(cos (π / L), 1)`. -/
@[simp]
theorem phaseCosinePDF_of_notMem {L v : ℝ}
    (hv : ¬ (Real.cos (Real.pi / L) < v ∧ v < 1)) :
    phaseCosinePDF L v = 0 := by
  rw [phaseCosinePDF_def, ite_eq_right hv]

/-- Nonnegativity of `phaseCosinePDF L` when `0 ≤ L`. -/
theorem phaseCosinePDF_nonneg {L : ℝ} (hL : 0 ≤ L) (v : ℝ) : 0 ≤ phaseCosinePDF L v := by
  rw [phaseCosinePDF_def]
  split_ifs <;> positivity

/-- Borel measurability of `phaseCosinePDF L`. -/
@[fun_prop]
theorem measurable_phaseCosinePDF (L : ℝ) : Measurable (phaseCosinePDF L) := by
  rw [show phaseCosinePDF L = fun v ↦
      if Real.cos (Real.pi / L) < v ∧ v < 1 then L / (Real.pi * Real.sqrt (1 - v ^ 2)) else 0
    from funext (phaseCosinePDF_def L)]
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- PDF of the product $g_i v_i = g_i \cos(\theta_i^{\mathcal{E}})$ for $L > 2$. -/
def rayleighPhaseProductPDF (L x : ℝ) : ℝ :=
  if 0 < x then
    (L / Real.sqrt Real.pi) * Real.exp (-x ^ 2) * TauCeti.Real.erf (x * Real.tan (Real.pi / L))
  else 0

/-- Defining equation for `rayleighPhaseProductPDF`. -/
theorem rayleighPhaseProductPDF_def (L x : ℝ) :
    rayleighPhaseProductPDF L x =
      if 0 < x then
        (L / Real.sqrt Real.pi) * Real.exp (-x ^ 2) *
          TauCeti.Real.erf (x * Real.tan (Real.pi / L))
      else 0 :=
  (rfl)

/-- Evaluation of `rayleighPhaseProductPDF` on `(0, ∞)`. -/
@[simp]
theorem rayleighPhaseProductPDF_of_pos {L x : ℝ} (hx : 0 < x) :
    rayleighPhaseProductPDF L x =
      (L / Real.sqrt Real.pi) * Real.exp (-x ^ 2) *
        TauCeti.Real.erf (x * Real.tan (Real.pi / L)) := by
  rw [rayleighPhaseProductPDF_def, ite_eq_left hx]

/-- Evaluation of `rayleighPhaseProductPDF` on `(-∞, 0]`. -/
@[simp]
theorem rayleighPhaseProductPDF_of_nonpos {L x : ℝ} (hx : x ≤ 0) :
    rayleighPhaseProductPDF L x = 0 := by
  rw [rayleighPhaseProductPDF_def, ite_eq_right (not_lt.mpr hx)]

/-- Nonnegativity of `rayleighPhaseProductPDF L` everywhere on `ℝ` for `2 < L`. -/
theorem rayleighPhaseProductPDF_nonneg {L : ℝ} (hL : 2 < L) (x : ℝ) :
    0 ≤ rayleighPhaseProductPDF L x := by
  rw [rayleighPhaseProductPDF_def]
  split_ifs with hx
  · have hpiL : 0 < Real.pi / L := div_pos Real.pi_pos (by linarith)
    have hpiL2 : Real.pi / L < Real.pi / 2 := div_lt_div_of_pos_left Real.pi_pos zero_lt_two hL
    have htan : 0 < Real.tan (Real.pi / L) := Real.tan_pos_of_pos_of_lt_pi_div_two hpiL hpiL2
    have herf : 0 ≤ TauCeti.Real.erf (x * Real.tan (Real.pi / L)) :=
      TauCeti.Real.erf_nonneg (mul_nonneg hx.le htan.le)
    positivity
  · exact le_rfl

/-- Borel measurability of `rayleighPhaseProductPDF L`. -/
@[fun_prop]
theorem measurable_rayleighPhaseProductPDF (L : ℝ) :
    Measurable (rayleighPhaseProductPDF L) := by
  rw [show rayleighPhaseProductPDF L = fun x ↦
      if 0 < x then (L / Real.sqrt Real.pi) * Real.exp (-x ^ 2) *
        TauCeti.Real.erf (x * Real.tan (Real.pi / L)) else 0
    from funext (rayleighPhaseProductPDF_def L)]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((measurable_const.mul (measurable_id.pow_const 2).neg.exp).mul
    (TauCeti.Real.continuous_erf.measurable.comp (measurable_id.mul_const _)))

/-! ### Phase cosine pushforward law (Eq. (9)) -/

private lemma cos_image_Ioo {L : ℝ} (hL : 2 ≤ L) :
    Real.cos '' Set.Ioo 0 (Real.pi / L) = Set.Ioo (Real.cos (Real.pi / L)) 1 := by
  have hpiL : 0 < Real.pi / L := div_pos Real.pi_pos (by linarith)
  have hpiL_le : Real.pi / L ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two hL
  ext v
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨θ, ⟨hθ0, hθL⟩, rfl⟩
    refine ⟨Real.strictAntiOn_cos ⟨hθ0.le, by linarith [Real.pi_pos]⟩
      ⟨hpiL.le, by linarith [Real.pi_pos]⟩ hθL, ?_⟩
    simpa only [Real.cos_zero] using
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ0.le, by linarith [Real.pi_pos]⟩ hθ0
  · rintro ⟨hvL, hv1⟩
    have hcos_ge : -1 ≤ Real.cos (Real.pi / L) := Real.neg_one_le_cos _
    refine ⟨Real.arccos v, ⟨Real.arccos_pos.mpr hv1, ?_⟩, Real.cos_arccos (by linarith) hv1.le⟩
    have harc :=
      Real.strictAntiOn_arccos ⟨by linarith, Real.cos_le_one _⟩ ⟨by linarith, hv1.le⟩ hvL
    rwa [Real.arccos_cos hpiL.le (by linarith [Real.pi_pos])] at harc

/-- **Expectation under uniform phase error**: for `2 ≤ L`,
`∫ θ, f (cos θ) ∂uniformMeasure (-π / L) (π / L) =
  ∫ v in cos (π / L)..1, (L / (π * √(1 - v ^ 2))) • f v`. -/
theorem integral_cos_uniformMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} (hL : 2 ≤ L) (f : ℝ → E) :
    ∫ θ, f (Real.cos θ) ∂TauCeti.Probability.uniformMeasure (-Real.pi / L) (Real.pi / L) =
      ∫ v in Real.cos (Real.pi / L)..1, (L / (Real.pi * Real.sqrt (1 - v ^ 2))) • f v := by
  have hLpos : 0 < L := by linarith
  have hpiL : 0 < Real.pi / L := div_pos Real.pi_pos hLpos
  have hpiL_le : Real.pi / L ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two hL
  have hneg_piL : -Real.pi / L < 0 := by
    rw [neg_div]
    exact neg_neg_of_pos hpiL
  have hab : -Real.pi / L ≤ Real.pi / L := by linarith
  rw [TauCeti.Probability.integral_uniformMeasure hab]
  let g : ℝ → E := fun v ↦ (1 / Real.sqrt (1 - v ^ 2)) • f v
  have hs : MeasurableSet (Set.Ioo (0 : ℝ) (Real.pi / L)) := measurableSet_Ioo
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / L),
      HasDerivWithinAt Real.cos (-Real.sin θ) (Set.Ioo 0 (Real.pi / L)) θ :=
    fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt
  have hinj : Set.InjOn Real.cos (Set.Ioo (0 : ℝ) (Real.pi / L)) :=
    Real.strictAntiOn_cos.injOn.mono
      (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right (by linarith [Real.pi_pos])))
  have himg := cos_image_Ioo hL
  have hcongr : Set.EqOn (fun θ ↦ |-Real.sin θ| • g (Real.cos θ)) (fun θ ↦ f (Real.cos θ))
      (Set.Ioo 0 (Real.pi / L)) := by
    intro θ hθ
    have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hsqrt : Real.sqrt (1 - (Real.cos θ) ^ 2) = Real.sin θ := by
      rw [← Real.sin_sq θ, Real.sqrt_sq hsin.le]
    have habs_sin : |-Real.sin θ| = Real.sin θ := by rw [abs_neg, abs_of_pos hsin]
    dsimp only
    rw [habs_sin]
    simp only [g, hsqrt, smul_smul, mul_one_div_cancel hsin.ne', one_smul]
  have hint_iff : IntegrableOn g (Set.Ioo (Real.cos (Real.pi / L)) 1) ↔
      IntegrableOn (fun θ ↦ f (Real.cos θ)) (Set.Ioo 0 (Real.pi / L)) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul hs hderiv hinj g]
    exact integrableOn_congr_fun hcongr hs
  have hint_eq : ∫ v in Set.Ioo (Real.cos (Real.pi / L)) 1, g v =
      ∫ θ in Set.Ioo 0 (Real.pi / L), f (Real.cos θ) := by
    rw [← himg, integral_image_eq_integral_abs_deriv_smul hs hderiv hinj g]
    exact setIntegral_congr_fun hs hcongr
  by_cases hint : IntegrableOn (fun θ ↦ f (Real.cos θ)) (Set.Ioo 0 (Real.pi / L))
  · have hint_ioc : IntegrableOn (fun θ ↦ f (Real.cos θ)) (Set.Ioc 0 (Real.pi / L)) := by
      rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact hint
    have hint_pos : IntervalIntegrable (fun θ ↦ f (Real.cos θ)) volume 0 (Real.pi / L) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hpiL.le).mpr hint_ioc
    have hint_neg : IntervalIntegrable (fun θ ↦ f (Real.cos θ)) volume (-Real.pi / L) 0 := by
      have h1 : IntervalIntegrable (fun θ ↦ f (Real.cos (-θ))) volume (-0) (-(Real.pi / L)) :=
        (IntervalIntegrable.iff_comp_neg).mp hint_pos
      simpa only [neg_zero, neg_div, Real.cos_neg] using h1.symm
    have hsplit : ∫ θ in (-Real.pi / L)..(Real.pi / L), f (Real.cos θ) =
        (∫ θ in (-Real.pi / L)..0, f (Real.cos θ)) +
          (∫ θ in 0..(Real.pi / L), f (Real.cos θ)) :=
      (intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos).symm
    have hneg_int : ∫ θ in (-Real.pi / L)..0, f (Real.cos θ) =
        ∫ θ in 0..(Real.pi / L), f (Real.cos θ) := by
      simpa only [neg_zero, neg_div, neg_neg, Real.cos_neg] using
        intervalIntegral.integral_comp_neg (a := -Real.pi / L) (b := 0) (fun θ ↦ f (Real.cos θ))
    rw [hsplit, hneg_int, ← two_smul ℝ, smul_smul,
      show (Real.pi / L - -Real.pi / L)⁻¹ * 2 = L / Real.pi by field_simp; ring,
      intervalIntegral.integral_of_le hpiL.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← hint_eq, intervalIntegral.integral_of_le (Real.cos_le_one _),
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
    simp only [g, smul_smul]
    congr 1
    ring
  · have hnot_lhs : ¬ IntegrableOn (fun θ ↦ f (Real.cos θ))
        (Set.Ioc (-Real.pi / L) (Real.pi / L)) := fun h ↦ hint (h.mono_set
      (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_left hneg_piL.le)))
    have hnot_g : ¬ IntegrableOn g (Set.Ioc (Real.cos (Real.pi / L)) 1) := by
      intro h
      rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h
      exact hint (hint_iff.mp h)
    have hnot_rhs : ¬ IntegrableOn (fun v ↦ (L / (Real.pi * Real.sqrt (1 - v ^ 2))) • f v)
        (Set.Ioc (Real.cos (Real.pi / L)) 1) := by
      intro h
      apply hnot_g
      have hscale : g =
          (fun v ↦ (Real.pi / L) • ((L / (Real.pi * Real.sqrt (1 - v ^ 2))) • f v)) := by
        ext v
        simp only [g, smul_smul]
        congr 1
        field_simp [hLpos.ne', Real.pi_ne_zero]
      rw [hscale]
      exact h.smul (Real.pi / L)
    have hnot_int1 : ¬ IntervalIntegrable (fun θ ↦ f (Real.cos θ))
        volume (-Real.pi / L) (Real.pi / L) :=
      mt (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hnot_lhs
    have hnot_int2 : ¬ IntervalIntegrable
        (fun v ↦ (L / (Real.pi * Real.sqrt (1 - v ^ 2))) • f v)
        volume (Real.cos (Real.pi / L)) 1 :=
      mt (intervalIntegrable_iff_integrableOn_Ioc_of_le (Real.cos_le_one _)).mp hnot_rhs
    rw [intervalIntegral.integral_undef hnot_int1, smul_zero,
      intervalIntegral.integral_undef hnot_int2]

/-- Integrability of `phaseCosinePDF L` on `ℝ` for `2 ≤ L`. -/
theorem integrable_phaseCosinePDF {L : ℝ} (hL : 2 ≤ L) : Integrable (phaseCosinePDF L) := by
  have hpiL : 0 < Real.pi / L := div_pos Real.pi_pos (by linarith)
  have hpiL_le : Real.pi / L ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two hL
  have hs : MeasurableSet (Set.Ioo (0 : ℝ) (Real.pi / L)) := measurableSet_Ioo
  have hderiv : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / L),
      HasDerivWithinAt Real.cos (-Real.sin θ) (Set.Ioo 0 (Real.pi / L)) θ :=
    fun θ _ ↦ (Real.hasDerivAt_cos θ).hasDerivWithinAt
  have hinj : Set.InjOn Real.cos (Set.Ioo (0 : ℝ) (Real.pi / L)) :=
    Real.strictAntiOn_cos.injOn.mono
      (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc_right (by linarith [Real.pi_pos])))
  let g : ℝ → ℝ := fun v ↦ L / (Real.pi * Real.sqrt (1 - v ^ 2))
  have hcongr : Set.EqOn (fun θ ↦ |-Real.sin θ| * g (Real.cos θ)) (fun _ ↦ L / Real.pi)
      (Set.Ioo 0 (Real.pi / L)) := by
    intro θ hθ
    have hsin : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hsqrt : Real.sqrt (1 - (Real.cos θ) ^ 2) = Real.sin θ := by
      rw [← Real.sin_sq θ, Real.sqrt_sq hsin.le]
    have habs_sin : |-Real.sin θ| = Real.sin θ := by rw [abs_neg, abs_of_pos hsin]
    dsimp only
    rw [habs_sin]
    simp only [g, hsqrt]
    field_simp [hsin.ne', Real.pi_ne_zero]
  have hint_g : IntegrableOn g (Set.Ioo (Real.cos (Real.pi / L)) 1) := by
    rw [← cos_image_Ioo hL, integrableOn_image_iff_integrableOn_abs_deriv_smul hs hderiv hinj g]
    exact (integrableOn_congr_fun hcongr hs).mpr (integrableOn_const (by simp))
  refine (integrableOn_iff_integrable_of_support_subset (s := Set.Ioo (Real.cos (Real.pi / L)) 1)
    ?_).mp (hint_g.congr_fun (fun v hv ↦ (phaseCosinePDF_of_mem hv).symm) measurableSet_Ioo)
  intro v hv
  by_contra hnot
  exact hv (phaseCosinePDF_of_notMem hnot)

/-- Pushforward measure of `uniformMeasure (-π / L) (π / L)` under `Real.cos` for `2 ≤ L`. -/
theorem map_cos_uniformMeasure {L : ℝ} (hL : 2 ≤ L) :
    (TauCeti.Probability.uniformMeasure (-Real.pi / L) (Real.pi / L)).map Real.cos =
      volume.withDensity fun v ↦ ENNReal.ofReal (phaseCosinePDF L v) := by
  have hLpos : 0 < L := by linarith
  have hpiL : 0 < Real.pi / L := div_pos Real.pi_pos hLpos
  let μ := TauCeti.Probability.uniformMeasure (-Real.pi / L) (Real.pi / L)
  have hlt_pi : -Real.pi / L < Real.pi / L :=
    div_lt_div_of_pos_right (neg_lt_self Real.pi_pos) hLpos
  have hμ_prob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure hlt_pi
  let ν := volume.withDensity fun v ↦ ENNReal.ofReal (phaseCosinePDF L v)
  have hreal : ∀ s : Set ℝ, MeasurableSet s → (μ.map Real.cos).real s = ν.real s := by
    intro s hs
    let f : ℝ → ℝ := s.indicator (fun _ ↦ 1)
    have hf : Measurable f := measurable_const.indicator hs
    have hlhs : (μ.map Real.cos).real s = ∫ θ, f (Real.cos θ) ∂μ := by
      rw [Measure.real_def, Measure.map_apply measurable_cos hs, ← Measure.real_def,
        ← integral_indicator_one (measurable_cos hs)]
      refine integral_congr_ae (.of_forall fun θ ↦ ?_)
      by_cases hθ : Real.cos θ ∈ s <;> simp [f, hθ]
    have hmid : ∫ θ, f (Real.cos θ) ∂μ = ∫ v, phaseCosinePDF L v * f v := by
      have hrhs_eq : ∫ v, phaseCosinePDF L v * f v =
          ∫ v in Set.Ioo (Real.cos (Real.pi / L)) 1, phaseCosinePDF L v * f v := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
        intro v hv
        rw [phaseCosinePDF_of_notMem hv, zero_mul]
      rw [hrhs_eq, integral_cos_uniformMeasure hL f,
        intervalIntegral.integral_of_le (Real.cos_le_one _),
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
      rw [phaseCosinePDF_of_mem hv, smul_eq_mul]
    have hrhs : ν.real s = ∫ v, phaseCosinePDF L v * f v := by
      rw [TauCeti.Probability.measureReal_withDensity_ofReal
        (ae_of_all _ fun v ↦ phaseCosinePDF_nonneg hLpos.le v) hs
        (measurable_phaseCosinePDF L).aemeasurable, ← integral_indicator hs]
      congr 1
      ext v
      by_cases hv : v ∈ s <;> simp [f, hv]
    rw [hlhs, hmid, hrhs]
  have hfin_ν : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_phaseCosinePDF hL)
        (ae_of_all _ fun v ↦ phaseCosinePDF_nonneg hLpos.le v)]
    exact ENNReal.ofReal_lt_top
  ext s hs
  rw [← ENNReal.ofReal_toReal (measure_ne_top (μ.map Real.cos) s),
    ← ENNReal.ofReal_toReal (measure_ne_top ν s)]
  exact congrArg ENNReal.ofReal (hreal s hs)

/-- `Real.cos` under `uniformMeasure (-π / L) (π / L)` has law
`volume.withDensity (ofReal ∘ phaseCosinePDF L)`. -/
theorem hasLaw_cos_uniformMeasure {L : ℝ} (hL : 2 ≤ L) :
    ProbabilityTheory.HasLaw Real.cos
      (volume.withDensity fun v ↦ ENNReal.ofReal (phaseCosinePDF L v))
      (TauCeti.Probability.uniformMeasure (-Real.pi / L) (Real.pi / L)) where
  aemeasurable := measurable_cos.aemeasurable
  map_eq := map_cos_uniformMeasure hL

/-- `Real.cos` under `uniformMeasure (-π / L) (π / L)` has PDF `phaseCosinePDF L`
for `2 < L`. -/
theorem hasPDF_cos_uniformMeasure {L : ℝ} (hL : 2 < L) :
    MeasureTheory.HasPDF Real.cos
      (TauCeti.Probability.uniformMeasure (-Real.pi / L) (Real.pi / L)) ∧
      (TauCeti.Probability.uniformMeasure (-Real.pi / L) (Real.pi / L)).map Real.cos =
        volume.withDensity fun v ↦ ENNReal.ofReal (phaseCosinePDF L v) := by
  have hmap := map_cos_uniformMeasure hL.le
  refine ⟨hasPDF_of_map_eq_withDensity measurable_cos.aemeasurable _
    (measurable_phaseCosinePDF L).ennreal_ofReal.aemeasurable hmap, hmap⟩

/-! ### Rayleigh-phase product density (Eqs. (11)–(12)) -/

/-- Shared change-of-variables identity `v ↦ x * √(1 - v ^ 2) / v` on `Ioo a 1` for `0 ≤ a`. -/
theorem integral_Ioo_exp_div_sq_sqrt {a x : ℝ} (ha0 : 0 ≤ a) (hx : 0 < x)
    {T : Set ℝ} (himg_eq : (fun v : ℝ ↦ x * Real.sqrt (1 - v ^ 2) / v) '' Set.Ioo a 1 = T) :
    ∫ v in Set.Ioo a 1, x * (Real.exp (-x ^ 2 / v ^ 2) / (v ^ 2 * Real.sqrt (1 - v ^ 2))) =
      Real.exp (-x ^ 2) * ∫ t in T, Real.exp (-t ^ 2) := by
  let s : Set ℝ := Set.Ioo a 1
  let φ : ℝ → ℝ := fun v ↦ x * Real.sqrt (1 - v ^ 2) / v
  have hs : MeasurableSet s := measurableSet_Ioo
  have hderiv_at : ∀ v ∈ s, HasDerivAt φ (-x / (v ^ 2 * Real.sqrt (1 - v ^ 2))) v := by
    intro v hv
    have hv0 : 0 < v := ha0.trans_lt hv.1
    have h1v : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * v) v := by
      have h0 := (hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_pow 2 v)
      exact h0.congr_deriv (by norm_num)
    have hsqrt : HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 - u ^ 2))
        (-v / Real.sqrt (1 - v ^ 2)) v := by
      refine (hsub.sqrt h1v.ne').congr_deriv ?_
      ring
    have hquot0 := (hsqrt.const_mul x).div (hasDerivAt_id v) hv0.ne'
    refine hquot0.congr_deriv ?_
    have hsq : Real.sqrt (1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt h1v.le
    have hsqrt_ne : Real.sqrt (1 - v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1v).ne'
    rw [id_eq]
    field_simp [hv0.ne', hsqrt_ne]
    rw [hsq]
    ring
  have hanti : StrictAntiOn φ s := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo a 1)
      (ContinuousOn.div (continuousOn_const.mul
        (continuous_const.sub (continuous_pow 2)).sqrt.continuousOn)
        continuousOn_id fun v hv ↦ (ha0.trans_lt hv.1).ne') ?_
    intro v hv
    rw [interior_Ioo] at hv
    have hv0 : 0 < v := ha0.trans_lt hv.1
    have h1v : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    rw [(hderiv_at v hv).deriv]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hx)
      (mul_pos (sq_pos_of_pos hv0) (Real.sqrt_pos.mpr h1v))
  let g : ℝ → ℝ := fun t ↦ Real.exp (-x ^ 2) * Real.exp (-t ^ 2)
  have hcongr : Set.EqOn (fun v ↦ |-x / (v ^ 2 * Real.sqrt (1 - v ^ 2))| * g (φ v))
      (fun v ↦ x * (Real.exp (-x ^ 2 / v ^ 2) / (v ^ 2 * Real.sqrt (1 - v ^ 2)))) s := by
    intro v hv
    have hv0 : 0 < v := ha0.trans_lt hv.1
    have h1v : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
    have hsqrt_pos : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.mpr h1v
    have hpos : 0 < x / (v ^ 2 * Real.sqrt (1 - v ^ 2)) := by positivity
    have habs : |-x / (v ^ 2 * Real.sqrt (1 - v ^ 2))| =
        x / (v ^ 2 * Real.sqrt (1 - v ^ 2)) := by rw [neg_div, abs_neg, abs_of_pos hpos]
    dsimp only
    rw [habs]
    have hexp : Real.exp (-x ^ 2) * Real.exp (-(φ v) ^ 2) = Real.exp (-x ^ 2 / v ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      simp only [φ, div_pow, mul_pow]
      rw [Real.sq_sqrt h1v.le]
      field_simp [hv0.ne']
      ring
    simp only [g]
    calc x / (v ^ 2 * Real.sqrt (1 - v ^ 2)) * (Real.exp (-x ^ 2) * Real.exp (-(φ v) ^ 2))
        = x * ((Real.exp (-x ^ 2) * Real.exp (-(φ v) ^ 2)) /
            (v ^ 2 * Real.sqrt (1 - v ^ 2))) := by ring
      _ = x * (Real.exp (-x ^ 2 / v ^ 2) / (v ^ 2 * Real.sqrt (1 - v ^ 2))) := by rw [hexp]
  have hint_eq := integral_image_eq_integral_abs_deriv_smul hs
    (fun v hv ↦ (hderiv_at v hv).hasDerivWithinAt) hanti.injOn g
  rw [himg_eq] at hint_eq
  simp_rw [smul_eq_mul] at hint_eq
  rw [← setIntegral_congr_fun hs hcongr, ← hint_eq]
  simp [g, integral_const_mul]

/-- **Integral representation of `rayleighPhaseProductPDF`** (with factor `x`):
for `2 < L` and `0 < x`,
`rayleighPhaseProductPDF L x =
  (2 * L * x / π) * ∫ v in cos (π / L)..1, exp (-x ^ 2 / v ^ 2) / (v ^ 2 * √(1 - v ^ 2))`. -/
theorem rayleighPhaseProductPDF_eq_integral {L x : ℝ} (hL : 2 < L) (hx : 0 < x) :
    rayleighPhaseProductPDF L x =
      (2 * L * x / Real.pi) *
        ∫ v in Real.cos (Real.pi / L)..1,
          Real.exp (-x ^ 2 / v ^ 2) / (v ^ 2 * Real.sqrt (1 - v ^ 2)) := by
  have hpiL : 0 < Real.pi / L := div_pos Real.pi_pos (by linarith)
  have hpiL2 : Real.pi / L < Real.pi / 2 := div_lt_div_of_pos_left Real.pi_pos zero_lt_two hL
  have hcos_pos : 0 < Real.cos (Real.pi / L) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hpiL2⟩
  have hcos_lt : Real.cos (Real.pi / L) < 1 := by
    simpa only [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hpiL.le, by linarith [Real.pi_pos]⟩ hpiL
  have htan_pos : 0 < Real.tan (Real.pi / L) := Real.tan_pos_of_pos_of_lt_pi_div_two hpiL hpiL2
  have himg : (fun v : ℝ ↦ x * Real.sqrt (1 - v ^ 2) / v) '' Set.Ioo (Real.cos (Real.pi / L)) 1 =
      Set.Ioo 0 (x * Real.tan (Real.pi / L)) := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨v, ⟨hvL, hv1⟩, rfl⟩
      have hv0 : 0 < v := hcos_pos.trans hvL
      have h1v : 0 < 1 - v ^ 2 := by nlinarith
      refine ⟨div_pos (mul_pos hx (Real.sqrt_pos.mpr h1v)) hv0, ?_⟩
      have hsq_lt : (1 - v ^ 2) / v ^ 2 < Real.tan (Real.pi / L) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos, div_pow, Real.sin_sq]
        rw [show (1 - v ^ 2) / v ^ 2 = 1 / v ^ 2 - 1 by field_simp [hv0.ne'],
          show (1 - Real.cos (Real.pi / L) ^ 2) / Real.cos (Real.pi / L) ^ 2 =
            1 / Real.cos (Real.pi / L) ^ 2 - 1 by field_simp [hcos_pos.ne'] ]
        have hcos_lt_v2 : Real.cos (Real.pi / L) ^ 2 < v ^ 2 :=
          sq_lt_sq.mpr (by rw [abs_of_pos hcos_pos, abs_of_pos hv0]; exact hvL)
        exact sub_lt_sub_right (one_div_lt_one_div_of_lt (sq_pos_of_pos hcos_pos) hcos_lt_v2) 1
      have hdiv : Real.sqrt (1 - v ^ 2) / v = Real.sqrt ((1 - v ^ 2) / v ^ 2) := by
        rw [Real.sqrt_div h1v.le, Real.sqrt_sq hv0.le]
      have hlt : Real.sqrt (1 - v ^ 2) / v < Real.tan (Real.pi / L) :=
        hdiv ▸ (Real.sqrt_lt' htan_pos).mpr hsq_lt
      calc x * Real.sqrt (1 - v ^ 2) / v = x * (Real.sqrt (1 - v ^ 2) / v) := mul_div_assoc _ _ _
        _ < x * Real.tan (Real.pi / L) := mul_lt_mul_of_pos_left hlt hx
    · rintro ⟨ht0, htL⟩
      let r : ℝ := Real.sqrt (x ^ 2 + t ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hr_sq : r ^ 2 = x ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
      let v : ℝ := x / r
      have hv1 : v < 1 := by
        rw [div_lt_one hr_pos, ← Real.sqrt_sq hx.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith [sq_pos_of_pos ht0])
      have hvL : Real.cos (Real.pi / L) < v := by
        have htan_eq : Real.tan (Real.pi / L) ^ 2 =
            (1 - Real.cos (Real.pi / L) ^ 2) / Real.cos (Real.pi / L) ^ 2 := by
          rw [Real.tan_eq_sin_div_cos, div_pow, Real.sin_sq]
        have hr_lt : r < x / Real.cos (Real.pi / L) := by
          rw [← Real.sqrt_sq (div_pos hx hcos_pos).le, div_pow]
          refine Real.sqrt_lt_sqrt (by positivity) ?_
          have ht_sq : t ^ 2 < (x * Real.tan (Real.pi / L)) ^ 2 :=
            sq_lt_sq.mpr (by rw [abs_of_pos ht0, abs_of_pos (mul_pos hx htan_pos)]; exact htL)
          rw [mul_pow, htan_eq] at ht_sq
          have hcos2 : 0 < Real.cos (Real.pi / L) ^ 2 := sq_pos_of_pos hcos_pos
          calc x ^ 2 + t ^ 2 < x ^ 2 + x ^ 2 * ((1 - Real.cos (Real.pi / L) ^ 2) /
                Real.cos (Real.pi / L) ^ 2) := by linarith
            _ = x ^ 2 / Real.cos (Real.pi / L) ^ 2 := by field_simp; ring
        rw [lt_div_iff₀ hr_pos, ← lt_div_iff₀' hcos_pos]
        exact hr_lt
      refine ⟨v, ⟨hvL, hv1⟩, ?_⟩
      have h1v : 1 - v ^ 2 = (t / r) ^ 2 := by
        simp only [v, div_pow, hr_sq]
        field_simp [hr_pos.ne']
        ring
      rw [h1v, Real.sqrt_sq (div_pos ht0 hr_pos).le]
      simp only [v]
      field_simp [hr_pos.ne']
  have hcov := integral_Ioo_exp_div_sq_sqrt hcos_pos.le hx himg
  rw [integral_const_mul] at hcov
  have hgauss : ∫ t in (0 : ℝ)..(x * Real.tan (Real.pi / L)), Real.exp (-t ^ 2) =
      ∫ t in Set.Ioo 0 (x * Real.tan (Real.pi / L)), Real.exp (-t ^ 2) := by
    rw [intervalIntegral.integral_of_le (mul_pos hx htan_pos).le,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [intervalIntegral.integral_of_le hcos_lt.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    rayleighPhaseProductPDF_of_pos hx, TauCeti.Real.erf_def]
  have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  calc (L / Real.sqrt Real.pi) * Real.exp (-x ^ 2) *
        (2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..(x * Real.tan (Real.pi / L)), Real.exp (-t ^ 2))
      = (2 * L / (Real.sqrt Real.pi * Real.sqrt Real.pi)) *
          (Real.exp (-x ^ 2) *
            ∫ t in Set.Ioo 0 (x * Real.tan (Real.pi / L)), Real.exp (-t ^ 2)) := by
        rw [hgauss]
        ring
    _ = (2 * L / Real.pi) *
          (x * ∫ v in Set.Ioo (Real.cos (Real.pi / L)) 1,
            Real.exp (-x ^ 2 / v ^ 2) / (v ^ 2 * Real.sqrt (1 - v ^ 2))) := by
        rw [hpi_sq, ← hcov]
    _ = (2 * L * x / Real.pi) *
          ∫ v in Set.Ioo (Real.cos (Real.pi / L)) 1,
            Real.exp (-x ^ 2 / v ^ 2) / (v ^ 2 * Real.sqrt (1 - v ^ 2)) := by ring

/-- Counterexample to the literal printed prefactor `2 * L / π` in Eq. (11) omitting the factor
`x`: for any `L > 2` and `x > 0` with `x ≠ 1`, the integral with prefactor `2 * L / π` differs
strictly from `rayleighPhaseProductPDF L x`. -/
theorem literal_eq11_ne_rayleighPhaseProductPDF {L x : ℝ} (hL : 2 < L) (hx : 0 < x)
    (hx1 : x ≠ 1) :
    (2 * L / Real.pi) *
      (∫ v in Real.cos (Real.pi / L)..1,
        Real.exp (-x ^ 2 / v ^ 2) / (v ^ 2 * Real.sqrt (1 - v ^ 2))) ≠
      rayleighPhaseProductPDF L x := by
  intro heq
  have hrep := rayleighPhaseProductPDF_eq_integral hL hx
  have hpiL : 0 < Real.pi / L := div_pos Real.pi_pos (by linarith)
  have hpiL2 : Real.pi / L < Real.pi / 2 := div_lt_div_of_pos_left Real.pi_pos zero_lt_two hL
  have htan : 0 < Real.tan (Real.pi / L) := Real.tan_pos_of_pos_of_lt_pi_div_two hpiL hpiL2
  have hpdf_pos : 0 < rayleighPhaseProductPDF L x := by
    rw [rayleighPhaseProductPDF_of_pos hx]
    have herf_pos : 0 < TauCeti.Real.erf (x * Real.tan (Real.pi / L)) :=
      TauCeti.Real.erf_pos (mul_pos hx htan)
    positivity
  have hmul : x * ((2 * L / Real.pi) *
      ∫ v in Real.cos (Real.pi / L)..1,
        Real.exp (-x ^ 2 / v ^ 2) / (v ^ 2 * Real.sqrt (1 - v ^ 2))) =
      rayleighPhaseProductPDF L x := by
    rw [hrep]
    ring
  rw [heq] at hmul
  have hsub : (x - 1) * rayleighPhaseProductPDF L x = 0 := by linarith
  rcases mul_eq_zero.mp hsub with h | h
  · exact hx1 (sub_eq_zero.mp h)
  · exact hpdf_pos.ne' h

/-! ### Product-of-independent-positive-RVs density pipelines -/

private lemma map_mul_withDensity_ofReal {fY fV fProd : ℝ → ℝ}
    (hfY_meas : Measurable fY) (hfV_meas : Measurable fV)
    (hfY_nonpos : ∀ y ≤ 0, fY y = 0) (hfV_nonpos : ∀ v ≤ 0, fV v = 0)
    (hfProd_nonpos : ∀ x ≤ 0, fProd x = 0)
    (hfY_nonneg : ∀ y, 0 ≤ fY y) (hfV_nonneg : ∀ v, 0 ≤ fV v)
    (hint : ∀ x, 0 < x → Integrable (fun v ↦ v⁻¹ * fY (x / v) * fV v))
    (heq : ∀ x, 0 < x → ∫ v, v⁻¹ * fY (x / v) * fV v = fProd x)
    [SFinite (volume.withDensity fun y ↦ ENNReal.ofReal (fY y))]
    [SFinite (volume.withDensity fun v ↦ ENNReal.ofReal (fV v))] :
    ((volume.withDensity fun y ↦ ENNReal.ofReal (fY y)).prod
      (volume.withDensity fun v ↦ ENNReal.ofReal (fV v))).map (fun p : ℝ × ℝ ↦ p.1 * p.2) =
      volume.withDensity fun x ↦ ENNReal.ofReal (fProd x) := by
  classical
  let μY := volume.withDensity fun y ↦ ENNReal.ofReal (fY y)
  let μV := volume.withDensity fun v ↦ ENNReal.ofReal (fV v)
  ext A hA
  have hL_eq : ((μY.prod μV).map (fun p : ℝ × ℝ ↦ p.1 * p.2)) A =
      ∫⁻ p, (if p.1 * p.2 ∈ A then (1 : ℝ≥0∞) else 0) ∂(μY.prod μV) := by
    rw [Measure.map_apply measurable_mul hA, ← lintegral_indicator_one (measurable_mul hA)]
    refine lintegral_congr fun p ↦ ?_
    rw [Set.indicator_apply, Pi.one_apply, Set.mem_preimage]
  have hR_eq : (volume.withDensity fun x ↦ ENNReal.ofReal (fProd x)) A =
      ∫⁻ x, (if x ∈ A then ENNReal.ofReal (fProd x) else 0) := by
    rw [withDensity_apply _ hA, ← lintegral_indicator hA (fun x ↦ ENNReal.ofReal (fProd x))]
    refine lintegral_congr fun x ↦ ?_
    rw [Set.indicator_apply]
  rw [hL_eq, hR_eq]
  have hprod : ∫⁻ p, (if p.1 * p.2 ∈ A then (1 : ℝ≥0∞) else 0) ∂(μY.prod μV) =
      ∫⁻ v, ENNReal.ofReal (fV v) *
        (∫⁻ y, ENNReal.ofReal (fY y) * (if y * v ∈ A then (1 : ℝ≥0∞) else 0)) := by
    rw [lintegral_prod_symm _ (Measurable.ite (measurable_mul hA)
      measurable_const measurable_const).aemeasurable,
      lintegral_withDensity_eq_lintegral_mul _ hfV_meas.ennreal_ofReal]
    · refine lintegral_congr fun v ↦ ?_
      change ENNReal.ofReal (fV v) *
          (∫⁻ y, (if y * v ∈ A then (1 : ℝ≥0∞) else 0) ∂μY) =
        ENNReal.ofReal (fV v) *
          (∫⁻ y, ENNReal.ofReal (fY y) * (if y * v ∈ A then (1 : ℝ≥0∞) else 0))
      congr 1
      dsimp only [μY]
      rw [lintegral_withDensity_eq_lintegral_mul _ hfY_meas.ennreal_ofReal]
      · refine lintegral_congr fun y ↦ ?_
        rfl
      · exact Measurable.ite (hA.preimage (measurable_id.mul_const v))
          measurable_const measurable_const
    · exact Measurable.lintegral_prod_left'
        (Measurable.ite (hA.preimage (measurable_mul : Measurable fun p : ℝ × ℝ ↦ p.1 * p.2))
          measurable_const measurable_const)
  have hinner : ∀ v : ℝ,
      ENNReal.ofReal (fV v) *
        (∫⁻ y, ENNReal.ofReal (fY y) * (if y * v ∈ A then (1 : ℝ≥0∞) else 0)) =
      ∫⁻ x, (if x ∈ A then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (v⁻¹ * fY (x / v) * fV v) := by
    intro v
    rcases le_or_gt v 0 with hv | hv
    · simp [hfV_nonpos v hv]
    · let g : ℝ → ℝ≥0∞ := fun x ↦
        ENNReal.ofReal (v⁻¹ * fY (x / v)) * (if x ∈ A then (1 : ℝ≥0∞) else 0)
      have hg_meas : Measurable g :=
        ((hfY_meas.comp (measurable_id.div_const v)).const_mul _ |>.ennreal_ofReal).mul
          (Measurable.ite hA measurable_const measurable_const)
      have himg : (fun y : ℝ ↦ y * v) '' Set.univ = Set.univ := by
        ext x
        simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
        exact ⟨x / v, div_mul_cancel₀ x hv.ne'⟩
      have hinj : Set.InjOn (fun y : ℝ ↦ y * v) Set.univ :=
        fun y₁ _ y₂ _ h ↦ mul_right_cancel₀ hv.ne' h
      have hderiv : ∀ y ∈ Set.univ, HasDerivWithinAt (fun y : ℝ ↦ y * v) v Set.univ y :=
        fun y _ ↦ ((hasDerivAt_id y).mul_const v).congr_deriv (one_mul v) |>.hasDerivWithinAt
      have hcov := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hderiv hinj g
      rw [himg, setLIntegral_univ, setLIntegral_univ] at hcov
      have hy_eq : ∫⁻ y, ENNReal.ofReal (fY y) * (if y * v ∈ A then (1 : ℝ≥0∞) else 0) =
          ∫⁻ x, g x := by
        rw [hcov]
        refine lintegral_congr fun y ↦ ?_
        simp only [g, abs_of_pos hv, mul_div_cancel_right₀ y hv.ne', ← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_mul hv.le, mul_inv_cancel_left₀ hv.ne']
      rw [hy_eq, ← lintegral_const_mul _ hg_meas]
      refine lintegral_congr fun x ↦ ?_
      simp only [g]
      rw [mul_comm (ENNReal.ofReal (fV v)), mul_assoc, mul_comm (if x ∈ A then (1 : ℝ≥0∞) else 0),
        ← mul_assoc (ENNReal.ofReal (v⁻¹ * fY (x / v))),
        ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hv.le) (hfY_nonneg (x / v))),
        mul_comm (ENNReal.ofReal _)]
  rw [hprod]
  simp_rw [hinner]
  rw [lintegral_lintegral_swap
    ((Measurable.ite (measurable_snd hA) measurable_const measurable_const).mul
      (((measurable_fst.inv.mul (hfY_meas.comp (measurable_snd.div measurable_fst))).mul
        (hfV_meas.comp measurable_fst)).ennreal_ofReal)).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  by_cases hxA : x ∈ A
  · simp only [hxA, ↓reduceIte, one_mul]
    rcases le_or_gt x 0 with hx | hx
    · rw [hfProd_nonpos x hx, ENNReal.ofReal_zero]
      have hzero : ∀ v : ℝ, ENNReal.ofReal (v⁻¹ * fY (x / v) * fV v) = 0 := by
        intro v
        rcases le_or_gt v 0 with hv | hv
        · simp [hfV_nonpos v hv]
        · simp [hfY_nonpos (x / v) (div_nonpos_of_nonpos_of_nonneg hx hv.le)]
      simp [hzero]
    · have hnonneg : ∀ v : ℝ, 0 ≤ v⁻¹ * fY (x / v) * fV v := by
        intro v
        rcases le_or_gt v 0 with hv | hv
        · simp [hfV_nonpos v hv]
        · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hv.le) (hfY_nonneg (x / v))) (hfV_nonneg v)
      rw [← ofReal_integral_eq_lintegral_ofReal (hint x hx) (ae_of_all _ hnonneg), heq x hx]
  · simp [hxA]

/-- Shared pipeline computing the PDF of `g * cos θ` when `g ~ weibullMeasure 2 1` and
`θ ~ uniformMeasure (-π / L) (π / L)` are independent (`2 ≤ L`). -/
private lemma hasPDF_mul_cos_weibull {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g θ : Ω → ℝ} {L : ℝ} (hL : 2 ≤ L) (hind : ProbabilityTheory.IndepFun g θ P)
    (hg : ProbabilityTheory.HasLaw g (TauCeti.Probability.weibullMeasure 2 1) P)
    (hθ : ProbabilityTheory.HasLaw θ
      (TauCeti.Probability.uniformMeasure (-Real.pi / L) (Real.pi / L)) P)
    {fMid : ℝ → ℝ} (hfMid_meas : Measurable fMid) (hfMid_nonpos : ∀ x ≤ 0, fMid x = 0)
    (hint1 : ∀ x, 0 < x → Integrable
      (fun v ↦ v⁻¹ * TauCeti.Probability.weibullPDFReal 2 1 (x / v) * phaseCosinePDF L v))
    (heq1 : ∀ x, 0 < x →
      ∫ v, v⁻¹ * TauCeti.Probability.weibullPDFReal 2 1 (x / v) * phaseCosinePDF L v = fMid x) :
    MeasureTheory.HasPDF (fun ω ↦ g ω * Real.cos (θ ω)) P ∧
      P.map (fun ω ↦ g ω * Real.cos (θ ω)) =
        volume.withDensity fun x ↦ ENNReal.ofReal (fMid x) := by
  have hLpos : 0 < L := by linarith
  have hpiL : 0 < Real.pi / L := div_pos Real.pi_pos hLpos
  have hind_cos : ProbabilityTheory.IndepFun g (fun ω ↦ Real.cos (θ ω)) P :=
    hind.comp measurable_id measurable_cos
  have hcos_law : ProbabilityTheory.HasLaw (fun ω ↦ Real.cos (θ ω))
      (volume.withDensity fun v ↦ ENNReal.ofReal (phaseCosinePDF L v)) P :=
    (hasLaw_cos_uniformMeasure hL).comp hθ
  have hprob_w : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure 2 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure two_pos one_pos
  have hprob_P : IsProbabilityMeasure P := hg.isProbabilityMeasure
  have hweib_eq : TauCeti.Probability.weibullMeasure 2 1 =
      volume.withDensity fun y ↦ ENNReal.ofReal (TauCeti.Probability.weibullPDFReal 2 1 y) := by
    rw [TauCeti.Probability.weibullMeasure_def]
    congr 1
    exact funext (TauCeti.Probability.weibullPDF_eq_ofReal 2 1)
  have hprob_wy : IsProbabilityMeasure
      (volume.withDensity fun y ↦ ENNReal.ofReal (TauCeti.Probability.weibullPDFReal 2 1 y)) := by
    rwa [← hweib_eq]
  have hprob_cos : IsProbabilityMeasure
      (volume.withDensity fun v ↦ ENNReal.ofReal (phaseCosinePDF L v)) := by
    rw [← map_cos_uniformMeasure hL]
    have hprob_u : IsProbabilityMeasure
        (TauCeti.Probability.uniformMeasure (-Real.pi / L) (Real.pi / L)) :=
      TauCeti.Probability.isProbabilityMeasure_uniformMeasure
        (div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hLpos)
    infer_instance
  have hpair : P.map (fun ω ↦ (g ω, Real.cos (θ ω))) =
      (volume.withDensity fun y ↦ ENNReal.ofReal (TauCeti.Probability.weibullPDFReal 2 1 y)).prod
        (volume.withDensity fun v ↦ ENNReal.ofReal (phaseCosinePDF L v)) := by
    rw [hind_cos.map_prod_eq_prod_map_map hg.aemeasurable hcos_law.aemeasurable,
      hg.map_eq, hcos_law.map_eq, hweib_eq]
  have hmap : P.map (fun ω ↦ g ω * Real.cos (θ ω)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (fMid x) := by
    have hcomp : (fun ω ↦ g ω * Real.cos (θ ω)) =
        (fun p : ℝ × ℝ ↦ p.1 * p.2) ∘ (fun ω ↦ (g ω, Real.cos (θ ω))) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_mul.aemeasurable
      (hg.aemeasurable.prodMk hcos_law.aemeasurable), hpair]
    exact map_mul_withDensity_ofReal
      (TauCeti.Probability.measurable_weibullPDFReal 2 1) (measurable_phaseCosinePDF L)
      (fun y hy ↦ TauCeti.Probability.weibullPDFReal_of_nonpos hy 2 1)
      (fun v hv ↦ phaseCosinePDF_of_notMem fun h ↦ by
        have hcos_nn : 0 ≤ Real.cos (Real.pi / L) :=
          Real.cos_nonneg_of_mem_Icc
            ⟨le_trans (by linarith [Real.pi_pos]) (div_nonneg Real.pi_pos.le hLpos.le),
              div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two hL⟩
        linarith [h.1])
      hfMid_nonpos (fun y ↦ TauCeti.Probability.weibullPDFReal_nonneg 2 1 y)
      (fun v ↦ phaseCosinePDF_nonneg hLpos.le v) hint1 heq1
  exact ⟨hasPDF_of_map_eq_withDensity (hg.aemeasurable.mul hcos_law.aemeasurable) _
    hfMid_meas.ennreal_ofReal.aemeasurable hmap, hmap⟩

/-- Shared pipeline computing the PDF of `h * g * cos θ` from `iIndepFun ![h, g, θ] P`. -/
theorem hasPDF_prod_weibull_cos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h g θ : Ω → ℝ} {L : ℝ} (hL : 2 ≤ L)
    (hind : ProbabilityTheory.iIndepFun ![h, g, θ] P)
    (hh : ProbabilityTheory.HasLaw h (TauCeti.Probability.weibullMeasure 2 1) P)
    (hg : ProbabilityTheory.HasLaw g (TauCeti.Probability.weibullMeasure 2 1) P)
    (hθ : ProbabilityTheory.HasLaw θ
      (TauCeti.Probability.uniformMeasure (-Real.pi / L) (Real.pi / L)) P)
    {fMid fOut : ℝ → ℝ}
    (hfMid_meas : Measurable fMid) (hfOut_meas : Measurable fOut)
    (hfMid_nonpos : ∀ x ≤ 0, fMid x = 0) (hfOut_nonpos : ∀ z ≤ 0, fOut z = 0)
    (hfMid_nonneg : ∀ x, 0 ≤ fMid x)
    (hint1 : ∀ x, 0 < x → Integrable
      (fun v ↦ v⁻¹ * TauCeti.Probability.weibullPDFReal 2 1 (x / v) * phaseCosinePDF L v))
    (heq1 : ∀ x, 0 < x →
      ∫ v, v⁻¹ * TauCeti.Probability.weibullPDFReal 2 1 (x / v) * phaseCosinePDF L v = fMid x)
    (hint2 : ∀ z, 0 < z → Integrable
      (fun x ↦ x⁻¹ * fMid (z / x) * TauCeti.Probability.weibullPDFReal 2 1 x))
    (heq2 : ∀ z, 0 < z →
      ∫ x, x⁻¹ * fMid (z / x) * TauCeti.Probability.weibullPDFReal 2 1 x = fOut z) :
    MeasureTheory.HasPDF (fun ω ↦ h ω * g ω * Real.cos (θ ω)) P ∧
      P.map (fun ω ↦ h ω * g ω * Real.cos (θ ω)) =
        volume.withDensity fun z ↦ ENNReal.ofReal (fOut z) := by
  have hprob_w : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure 2 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure two_pos one_pos
  have hprob_P : IsProbabilityMeasure P := hh.isProbabilityMeasure
  have hgθ : ProbabilityTheory.IndepFun g θ P := by
    simpa using hind.indepFun (by decide : (1 : Fin 3) ≠ 2)
  have hgcos := hasPDF_mul_cos_weibull hL hgθ hg hθ hfMid_meas hfMid_nonpos hint1 heq1
  let maps : Fin 3 → ℝ → ℝ := ![id, id, Real.cos]
  have hmaps_meas : ∀ i : Fin 3, Measurable (maps i)
    | 0 => measurable_id
    | 1 => measurable_id
    | 2 => measurable_cos
  have hind_mul := (hind.comp maps hmaps_meas).indepFun_mul_left₀ (fun i ↦ by
    fin_cases i
    · exact hh.aemeasurable
    · exact hg.aemeasurable
    · exact measurable_cos.comp_aemeasurable hθ.aemeasurable) 1 2 0 (by decide) (by decide)
  have hind_gcos_h : ProbabilityTheory.IndepFun (fun ω ↦ g ω * Real.cos (θ ω)) h P :=
    hind_mul.congr (ae_of_all _ fun _ ↦ rfl) (ae_of_all _ fun _ ↦ rfl)
  have hweib_eq : TauCeti.Probability.weibullMeasure 2 1 =
      volume.withDensity fun y ↦ ENNReal.ofReal (TauCeti.Probability.weibullPDFReal 2 1 y) := by
    rw [TauCeti.Probability.weibullMeasure_def]
    congr 1
    exact funext (TauCeti.Probability.weibullPDF_eq_ofReal 2 1)
  have hprob_mid : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (fMid x)) := by
    rw [← hgcos.2]
    have := hgcos.1.aemeasurable
    infer_instance
  have hprob_wy : IsProbabilityMeasure
      (volume.withDensity fun y ↦ ENNReal.ofReal (TauCeti.Probability.weibullPDFReal 2 1 y)) := by
    rwa [← hweib_eq]
  have hpair : P.map (fun ω ↦ (g ω * Real.cos (θ ω), h ω)) =
      (volume.withDensity fun x ↦ ENNReal.ofReal (fMid x)).prod
        (volume.withDensity fun y ↦ ENNReal.ofReal (TauCeti.Probability.weibullPDFReal 2 1 y)) := by
    rw [hind_gcos_h.map_prod_eq_prod_map_map hgcos.1.aemeasurable hh.aemeasurable,
      hgcos.2, hh.map_eq, hweib_eq]
  have hmap : P.map (fun ω ↦ h ω * g ω * Real.cos (θ ω)) =
      volume.withDensity fun z ↦ ENNReal.ofReal (fOut z) := by
    have hcomp : (fun ω ↦ h ω * g ω * Real.cos (θ ω)) =
        (fun p : ℝ × ℝ ↦ p.1 * p.2) ∘ (fun ω ↦ (g ω * Real.cos (θ ω), h ω)) := by
      ext ω
      simp only [Function.comp_apply]
      ring
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable measurable_mul.aemeasurable
      (hgcos.1.aemeasurable.prodMk hh.aemeasurable), hpair]
    exact map_mul_withDensity_ofReal hfMid_meas (TauCeti.Probability.measurable_weibullPDFReal 2 1)
      hfMid_nonpos (fun y hy ↦ TauCeti.Probability.weibullPDFReal_of_nonpos hy 2 1)
      hfOut_nonpos hfMid_nonneg (fun y ↦ TauCeti.Probability.weibullPDFReal_nonneg 2 1 y)
      hint2 heq2
  exact ⟨hasPDF_of_map_eq_withDensity
    ((hh.aemeasurable.mul hg.aemeasurable).mul (measurable_cos.comp_aemeasurable hθ.aemeasurable)) _
    hfOut_meas.ennreal_ofReal.aemeasurable hmap, hmap⟩

/-- Integrability of the Rayleigh-cosine product convolution integrand for `2 ≤ L` and `0 < x`. -/
theorem integrable_rayleigh_cos_conv {L x : ℝ} (hL : 2 ≤ L) (hx : 0 < x) :
    Integrable (fun v ↦ v⁻¹ * TauCeti.Probability.weibullPDFReal 2 1 (x / v) *
      phaseCosinePDF L v) := by
  have hLpos : 0 < L := by linarith
  have hcos_nn : 0 ≤ Real.cos (Real.pi / L) := Real.cos_nonneg_of_mem_Icc
    ⟨le_trans (by linarith [Real.pi_pos]) (div_nonneg Real.pi_pos.le hLpos.le),
      div_le_div_of_nonneg_left Real.pi_pos.le zero_lt_two hL⟩
  refine Integrable.mono' ((integrable_phaseCosinePDF hL).const_mul (2 / x))
    (by fun_prop : Measurable fun v ↦ v⁻¹ * TauCeti.Probability.weibullPDFReal 2 1 (x / v) *
      phaseCosinePDF L v).aestronglyMeasurable ?_
  filter_upwards with v
  rw [Real.norm_eq_abs]
  by_cases hv : Real.cos (Real.pi / L) < v ∧ v < 1
  · have hv0 : 0 < v := hcos_nn.trans_lt hv.1
    have hxv : 0 < x / v := div_pos hx hv0
    have hnn1 : 0 ≤ v⁻¹ * TauCeti.Probability.weibullPDFReal 2 1 (x / v) := by
      rw [TauCeti.Probability.weibullPDFReal_of_pos two_pos one_pos hxv]
      positivity
    have hnn2 : 0 ≤ phaseCosinePDF L v := phaseCosinePDF_nonneg hLpos.le v
    rw [abs_of_nonneg (mul_nonneg hnn1 hnn2)]
    have hbound : v⁻¹ * TauCeti.Probability.weibullPDFReal 2 1 (x / v) ≤ 2 / x := by
      rw [TauCeti.Probability.weibullPDFReal_of_pos two_pos one_pos hxv]
      have h1 : (x / v) ^ 2 * Real.exp (-(x / v) ^ 2) ≤ 1 := mul_exp_neg_le_one ((x / v) ^ 2)
      have h2 : v⁻¹ *
          (2 / 1 * (x / v / 1) ^ ((2 : ℝ) - 1) * Real.exp (-((x / v / 1) ^ (2 : ℝ)))) =
          (2 / x) * ((x / v) ^ 2 * Real.exp (-(x / v) ^ 2)) := by
        rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one, div_one, div_one, Real.rpow_two]
        field_simp [hv0.ne', hx.ne']
      rw [h2]
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_one _)
    exact mul_le_mul_of_nonneg_right hbound hnn2
  · simp [phaseCosinePDF_of_notMem hv]

/-- Integrability of the outer Weibull convolution integrand for bounded product densities. -/
theorem integrable_conv_weibull {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ y, 0 ≤ f y) (M : ℝ) {z : ℝ} (hM : 0 ≤ M) (hz : 0 < z)
    (hf_le : ∀ y, 0 < y → f y ≤ M) :
    Integrable (fun x ↦ x⁻¹ * f (z / x) * TauCeti.Probability.weibullPDFReal 2 1 x) := by
  refine Integrable.mono' ((integrable_exp_neg_mul_sq one_pos).const_mul (2 * M))
    (by fun_prop : Measurable fun x ↦ x⁻¹ * f (z / x) *
      TauCeti.Probability.weibullPDFReal 2 1 x).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  rcases le_or_gt x 0 with hx | hx
  · rw [TauCeti.Probability.weibullPDFReal_of_nonpos hx 2 1, mul_zero, abs_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hM) (Real.exp_pos _).le
  · have hzx : 0 < z / x := div_pos hz hx
    have hnn : 0 ≤ x⁻¹ * f (z / x) * TauCeti.Probability.weibullPDFReal 2 1 x :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hx.le) (hf_nonneg _))
        (TauCeti.Probability.weibullPDFReal_nonneg 2 1 x)
    rw [abs_of_nonneg hnn, TauCeti.Probability.weibullPDFReal_of_pos two_pos one_pos hx]
    have hrew : x⁻¹ * f (z / x) *
        (2 / 1 * (x / 1) ^ ((2 : ℝ) - 1) * Real.exp (-((x / 1) ^ (2 : ℝ)))) =
        2 * f (z / x) * Real.exp (-x ^ 2) := by
      rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one, div_one, div_one, Real.rpow_two]
      field_simp [hx.ne']
    rw [hrew]
    calc 2 * f (z / x) * Real.exp (-x ^ 2)
        ≤ 2 * M * Real.exp (-x ^ 2) := by gcongr; exact hf_le (z / x) hzx
      _ = 2 * M * Real.exp (-1 * x ^ 2) := by congr 2; ring

/-- Exact convolution evaluation for `g * cos θ` when `2 < L`. -/
theorem integral_rayleigh_cos_gt_two {L x : ℝ} (hL : 2 < L) (hx : 0 < x) :
    ∫ v, v⁻¹ * TauCeti.Probability.weibullPDFReal 2 1 (x / v) * phaseCosinePDF L v =
      rayleighPhaseProductPDF L x := by
  have hpiL : 0 < Real.pi / L := div_pos Real.pi_pos (by linarith)
  have hpiL2 : Real.pi / L < Real.pi / 2 := div_lt_div_of_pos_left Real.pi_pos zero_lt_two hL
  have hcos_pos : 0 < Real.cos (Real.pi / L) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hpiL2⟩
  rw [rayleighPhaseProductPDF_eq_integral hL hx, intervalIntegral.integral_of_le
    (Real.cos_le_one _), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← integral_const_mul,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    have hv0 : 0 < v := hcos_pos.trans hv.1
    rw [phaseCosinePDF_of_mem hv,
      TauCeti.Probability.weibullPDFReal_of_pos two_pos one_pos (div_pos hx hv0)]
    norm_num
    field_simp [hv0.ne', Real.pi_ne_zero]
  · intro v hv
    simp [phaseCosinePDF_of_notMem hv]

/-- **Product of Rayleigh and quantized phase cosine**:
for `2 < L`, if `g ~ weibullMeasure 2 1` and `θ ~ uniformMeasure (-π / L) (π / L)` are independent,
then `g * cos θ` has PDF `rayleighPhaseProductPDF L`. -/
theorem integral_mul_cos_weibull_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g θ : Ω → ℝ} {L : ℝ} (hL : 2 < L) (hind : ProbabilityTheory.IndepFun g θ P)
    (hg : ProbabilityTheory.HasLaw g (TauCeti.Probability.weibullMeasure 2 1) P)
    (hθ : ProbabilityTheory.HasLaw θ
      (TauCeti.Probability.uniformMeasure (-Real.pi / L) (Real.pi / L)) P) :
    MeasureTheory.HasPDF (fun ω ↦ g ω * Real.cos (θ ω)) P ∧
      P.map (fun ω ↦ g ω * Real.cos (θ ω)) =
        volume.withDensity fun x ↦ ENNReal.ofReal (rayleighPhaseProductPDF L x) :=
  hasPDF_mul_cos_weibull (g := g) (θ := θ) hL.le hind hg hθ
    (measurable_rayleighPhaseProductPDF L)
    (fun _ hx ↦ rayleighPhaseProductPDF_of_nonpos hx)
    (fun _ hx ↦ integrable_rayleigh_cos_conv hL.le hx)
    (fun _ hx ↦ integral_rayleigh_cos_gt_two hL hx)

end Papers.arxiv_2101_03162
