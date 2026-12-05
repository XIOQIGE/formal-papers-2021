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

public import Papers.arxiv_2101_03162.IntegralIdentities
public import Papers.arxiv_2101_03162.ProductDensity
public import Papers.arxiv_2101_03162.SystemModel
public import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Single-Element Channel Gain Density for Quantized RIS

This module formalizes the exact probability density function (PDF) of the single-element
effective channel gain $z_i = h_i g_i \cos(\theta_i^{\mathcal{E}})$ from Section 3
(Proposition 1, Eqs. (8) and (10), and Remark 1, Eq. (14)) of Trigui, Agbogla, Benjillali,
Ajib, and Zhu, *Bit Error Rate Analysis for Reconfigurable Intelligent Surfaces with Phase Errors*
(`arXiv:2101.03162v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.03162».elementGainPDF` — exact PDF of $z_i$ for $L > 2$ (Proposition 1,
  Eq. (8)).
* `Papers.«arxiv-2101.03162».oneBitElementGainPDF` — exact PDF of $z_i$ for $L = 2$ (Remark 1,
  Eq. (14)).
* `Papers.«arxiv-2101.03162».elementGainPDF_eq_convolution` — Mellin-type convolution identity
  (Eq. (10) $\to$ Eq. (8)).
* `Papers.«arxiv-2101.03162».proposition1_hasPDF_elementGain` and
  `Papers.«arxiv-2101.03162».proposition1_hasPDF_channel_elementGain` — Proposition 1.
* `Papers.«arxiv-2101.03162».elementGainPDF_le_mul_exp`,
  `Papers.«arxiv-2101.03162».elementGainPDF_nonneg`,
  `Papers.«arxiv-2101.03162».integrable_elementGainPDF`,
  `Papers.«arxiv-2101.03162».integral_Ioi_elementGainPDF_eq_one` — global exponential bound,
  nonnegativity, integrability, and unit normalization.
* `Papers.«arxiv-2101.03162».remark1_oneBit_hasPDF_elementGain`,
  `Papers.«arxiv-2101.03162».remark1_oneBit_hasLaw_expMeasure`,
  `Papers.«arxiv-2101.03162».remark1_oneBit_channel_hasLaw_expMeasure`,
  `Papers.«arxiv-2101.03162».tendsto_elementGainPDF_nhdsGT_two` — Remark 1 ($L = 2$ gives
  $\mathrm{Exp}(2)$) and the right-hand limit $L \to 2^+$.

## Source correspondence

Formalizes Proposition 1 (Eqs. (8) and (10)) and Remark 1 (Eq. (14)) in
`RIS_TWCL.tex` (`arXiv:2101.03162v1`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2101_03162

private lemma ae_mem_Ioo_of_mem_uIoc_pi_div_two :
    ∀ᵐ ψ ∂volume, ψ ∈ Ι 0 (Real.pi / 2) → ψ ∈ Set.Ioo 0 (Real.pi / 2) := by
  rw [uIoc_of_le Real.pi_div_two_pos.le]
  have hdiff : (Set.Ioc (0 : ℝ) (Real.pi / 2) \ Set.Ioo (0 : ℝ) (Real.pi / 2)) ⊆ {Real.pi / 2} :=
    fun ψ hψ ↦ le_antisymm hψ.1.2 (not_lt.mp fun h ↦ hψ.2 ⟨hψ.1.1, h⟩)
  filter_upwards [compl_mem_ae_iff.mpr (measure_mono_null hdiff (measure_singleton _))]
    with ψ hψ hmem
  by_contra hnot
  exact hψ ⟨hmem, hnot⟩

private lemma intervalIntegrable_of_meas_bound_pi_div_two {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (h1 : ∀ ψ ∈ Set.Ioo 0 (Real.pi / 2), |f ψ| ≤ C) :
    IntervalIntegrable f volume 0 (Real.pi / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_div_two_pos.le]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hf.aestronglyMeasurable C ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ψ hψ
  simpa [Real.norm_eq_abs] using h1 ψ hψ

/-! ### Element gain density definitions -/

/-- Exact PDF of the single-element effective channel gain
$z_i = h_i g_i \cos(\theta_i^{\mathcal{E}})$ for $L > 2$. -/
def elementGainPDF (L z : ℝ) : ℝ :=
  if 0 < z then
    L * Real.exp (-2 * z) - (2 * L / Real.pi) *
      ∫ ψ in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-2 * z * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2))
  else 0

/-- Defining equation for `elementGainPDF`. -/
theorem elementGainPDF_def (L z : ℝ) :
    elementGainPDF L z =
      if 0 < z then
        L * Real.exp (-2 * z) - (2 * L / Real.pi) *
          ∫ ψ in (0 : ℝ)..(Real.pi / 2),
            Real.exp (-2 * z * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2))
      else 0 :=
  (rfl)

/-- Evaluation of `elementGainPDF` on `(0, ∞)`. -/
@[simp]
theorem elementGainPDF_of_pos {L z : ℝ} (hz : 0 < z) :
    elementGainPDF L z =
      L * Real.exp (-2 * z) - (2 * L / Real.pi) *
        ∫ ψ in (0 : ℝ)..(Real.pi / 2),
          Real.exp (-2 * z * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2)) := by
  rw [elementGainPDF_def, ite_eq_left hz]

/-- Evaluation of `elementGainPDF` on `(-∞, 0]`. -/
@[simp]
theorem elementGainPDF_of_nonpos {L z : ℝ} (hz : z ≤ 0) :
    elementGainPDF L z = 0 := by
  rw [elementGainPDF_def, ite_eq_right (not_lt.mpr hz)]

/-- Continuity of `elementGainPDF L` on `(0, ∞)` and measurability on `ℝ`. -/
@[fun_prop]
theorem measurable_elementGainPDF (L : ℝ) : Measurable (elementGainPDF L) := by
  let F : ℝ → ℝ := fun z ↦ L * Real.exp (-2 * z) - (2 * L / Real.pi) *
    ∫ ψ in (0 : ℝ)..(Real.pi / 2),
      Real.exp (-2 * z * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2))
  have hcont : ContinuousOn F (Set.Ioi 0) := by
    intro z₀ hz₀
    rw [continuousWithinAt_iff_continuousAt (isOpen_Ioi.mem_nhds hz₀)]
    have hint_lim : Tendsto (fun z : ℝ ↦ ∫ ψ in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-2 * z * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2)))
        (𝓝 z₀) (𝓝 (∫ ψ in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-2 * z₀ * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2)))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ (1 : ℝ)) ?_ ?_ intervalIntegrable_const ?_
      · exact Eventually.of_forall fun z ↦ (by fun_prop : Measurable fun ψ ↦
          Real.exp (-2 * z * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 /
            (Real.sin ψ) ^ 2))).aestronglyMeasurable
      · filter_upwards [Ioi_mem_nhds hz₀] with z hz
        refine Eventually.of_forall fun ψ _ ↦ ?_
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        have h2z : -2 * z ≤ 0 := by linarith [Set.mem_Ioi.mp hz]
        exact mul_nonpos_of_nonpos_of_nonneg h2z (Real.sqrt_nonneg _)
      · filter_upwards with ψ _
        exact (Real.continuous_exp.comp
          ((continuous_const.mul continuous_id).mul continuous_const)).continuousAt.tendsto
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.const_mul
      L).sub (tendsto_const_nhds.mul hint_lim)
  have heq : elementGainPDF L = (Set.Ioi 0).piecewise F 0 := by
    ext z
    by_cases hz : 0 < z
    · have hmem : z ∈ Set.Ioi (0 : ℝ) := hz
      rw [Set.piecewise_eq_of_mem _ _ _ hmem, elementGainPDF_of_pos hz]
    · have hnot : z ∉ Set.Ioi (0 : ℝ) := hz
      rw [Set.piecewise_eq_of_notMem _ _ _ hnot, elementGainPDF_of_nonpos (not_lt.mp hz)]
      rfl
  rw [heq]
  exact ContinuousOn.measurable_piecewise hcont continuous_zero.continuousOn measurableSet_Ioi

/-- Exact PDF of $z_i = h_i g_i \cos(\theta_i^{\mathcal{E}})$ for 1-bit quantization
$L = 2$. -/
def oneBitElementGainPDF (z : ℝ) : ℝ :=
  if 0 < z then 2 * Real.exp (-2 * z) else 0

/-- Defining equation for `oneBitElementGainPDF`. -/
theorem oneBitElementGainPDF_def (z : ℝ) :
    oneBitElementGainPDF z = if 0 < z then 2 * Real.exp (-2 * z) else 0 :=
  (rfl)

/-- Evaluation of `oneBitElementGainPDF` on `(0, ∞)`. -/
@[simp]
theorem oneBitElementGainPDF_of_pos {z : ℝ} (hz : 0 < z) :
    oneBitElementGainPDF z = 2 * Real.exp (-2 * z) := by
  rw [oneBitElementGainPDF_def, ite_eq_left hz]

/-- Evaluation of `oneBitElementGainPDF` on `(-∞, 0]`. -/
@[simp]
theorem oneBitElementGainPDF_of_nonpos {z : ℝ} (hz : z ≤ 0) :
    oneBitElementGainPDF z = 0 := by
  rw [oneBitElementGainPDF_def, ite_eq_right (not_lt.mpr hz)]

/-- Nonnegativity of `oneBitElementGainPDF`. -/
theorem oneBitElementGainPDF_nonneg (z : ℝ) : 0 ≤ oneBitElementGainPDF z := by
  rw [oneBitElementGainPDF_def]
  split_ifs <;> positivity

/-- Borel measurability of `oneBitElementGainPDF`. -/
@[fun_prop]
theorem measurable_oneBitElementGainPDF : Measurable oneBitElementGainPDF := by
  rw [show oneBitElementGainPDF = fun z ↦ if 0 < z then 2 * Real.exp (-2 * z) else 0
    from funext oneBitElementGainPDF_def]
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-! ### Proposition 1: Convolution identity and single-element PDF -/

/-- **Convolution formula for `elementGainPDF`**: for `2 < L` and `0 < z`,
`elementGainPDF L z =
  ∫ x in Ioi 0, (1 / x) * (2 * x * exp (-x ^ 2)) * rayleighPhaseProductPDF L (z / x)`. -/
theorem elementGainPDF_eq_convolution {L z : ℝ} (hL : 2 < L) (hz : 0 < z) :
    elementGainPDF L z =
      ∫ x in Set.Ioi (0 : ℝ),
        (1 / x) * (2 * x * Real.exp (-x ^ 2)) * rayleighPhaseProductPDF L (z / x) := by
  have hpiL : 0 < Real.pi / L := div_pos Real.pi_pos (by linarith)
  have hpiL2 : Real.pi / L < Real.pi / 2 := div_lt_div_of_pos_left Real.pi_pos zero_lt_two hL
  have htan : 0 < Real.tan (Real.pi / L) := Real.tan_pos_of_pos_of_lt_pi_div_two hpiL hpiL2
  let t : ℝ := Real.tan (Real.pi / L)
  have hrewrite : Set.EqOn
      (fun x : ℝ ↦ (1 / x) * (2 * x * Real.exp (-x ^ 2)) * rayleighPhaseProductPDF L (z / x))
      (fun x : ℝ ↦ (2 * L / Real.sqrt Real.pi) * Real.exp (-x ^ 2 - z ^ 2 / x ^ 2) -
        (4 * L / (Real.pi * Real.sqrt Real.pi)) *
          ∫ ψ in (0 : ℝ)..(Real.pi / 2),
            Real.exp (-x ^ 2 - z ^ 2 * (1 + t ^ 2 / (Real.sin ψ) ^ 2) / x ^ 2))
      (Set.Ioi 0) := by
    intro x hx
    have hzx : 0 < z / x := div_pos hz hx
    dsimp only
    rw [rayleighPhaseProductPDF_of_pos hzx, erf_eq_one_sub_craig_integral (mul_pos hzx htan).le]
    have hsub : (2 * L / Real.sqrt Real.pi *
        (Real.exp (-x ^ 2) * Real.exp (-(z / x) ^ 2))) *
        (2 / Real.pi * ∫ ψ in (0 : ℝ)..(Real.pi / 2),
          Real.exp (-(z / x * t) ^ 2 / (Real.sin ψ) ^ 2)) =
        (4 * L / (Real.pi * Real.sqrt Real.pi)) *
          ∫ ψ in (0 : ℝ)..(Real.pi / 2),
            Real.exp (-x ^ 2 - z ^ 2 * (1 + t ^ 2 / (Real.sin ψ) ^ 2) / x ^ 2) := by
      have hmul_int :
          (2 * L / Real.sqrt Real.pi * (Real.exp (-x ^ 2) * Real.exp (-(z / x) ^ 2))) *
            (2 / Real.pi * ∫ ψ in (0 : ℝ)..(Real.pi / 2),
              Real.exp (-(z / x * t) ^ 2 / (Real.sin ψ) ^ 2)) =
          (4 * L / (Real.pi * Real.sqrt Real.pi)) *
            ((Real.exp (-x ^ 2) * Real.exp (-(z / x) ^ 2)) *
              ∫ ψ in (0 : ℝ)..(Real.pi / 2),
                Real.exp (-(z / x * t) ^ 2 / (Real.sin ψ) ^ 2)) := by ring
      rw [hmul_int, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun ψ _ ↦ ?_
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h1 : (1 / x) * (2 * x * Real.exp (-x ^ 2)) *
        ((L / Real.sqrt Real.pi) * Real.exp (-(z / x) ^ 2) *
          (1 - 2 / Real.pi * ∫ ψ in (0 : ℝ)..(Real.pi / 2),
            Real.exp (-(z / x * t) ^ 2 / (Real.sin ψ) ^ 2))) =
        (2 * L / Real.sqrt Real.pi) * (Real.exp (-x ^ 2) * Real.exp (-(z / x) ^ 2)) -
        (2 * L / Real.sqrt Real.pi * (Real.exp (-x ^ 2) * Real.exp (-(z / x) ^ 2))) *
          (2 / Real.pi * ∫ ψ in (0 : ℝ)..(Real.pi / 2),
            Real.exp (-(z / x * t) ^ 2 / (Real.sin ψ) ^ 2)) := by field_simp [hx.ne']
    have hexp1 : Real.exp (-x ^ 2) * Real.exp (-(z / x) ^ 2) =
        Real.exp (-x ^ 2 - z ^ 2 / x ^ 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h1, hsub, hexp1]
  have hgauss_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2)) (Set.Ioi 0) := by
    simpa using (integrable_exp_neg_mul_sq one_pos).integrableOn
  have hint1 : IntegrableOn (fun x : ℝ ↦ (2 * L / Real.sqrt Real.pi) *
      Real.exp (-x ^ 2 - z ^ 2 / x ^ 2)) (Set.Ioi 0) := by
    refine Integrable.mono' (hgauss_int.const_mul (2 * L / Real.sqrt Real.pi))
      (by fun_prop : Measurable fun x : ℝ ↦ (2 * L / Real.sqrt Real.pi) *
        Real.exp (-x ^ 2 - z ^ 2 / x ^ 2)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnn : 0 ≤ z ^ 2 / x ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  let F : ℝ → ℝ → ℝ := fun x ψ ↦
    Real.exp (-x ^ 2 - z ^ 2 * (1 + t ^ 2 / (Real.sin ψ) ^ 2) / x ^ 2)
  have hfin_Ioo : IsFiniteMeasure (volume.restrict (Set.Ioo 0 (Real.pi / 2))) := ⟨by simp⟩
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioo 0 (Real.pi / 2)))) := by
    refine Integrable.mono' (hgauss_int.comp_fst (volume.restrict (Set.Ioo 0 (Real.pi / 2))))
      (by fun_prop : Measurable fun q : ℝ × ℝ ↦ F q.1 q.2).aestronglyMeasurable ?_
    filter_upwards with q
    dsimp only [Function.uncurry, F]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have hnn : 0 ≤ z ^ 2 * (1 + t ^ 2 / (Real.sin q.2) ^ 2) / q.1 ^ 2 := by positivity
    linarith
  have hswap : ∫ x in Set.Ioi 0, (∫ ψ in (0 : ℝ)..(Real.pi / 2), F x ψ) =
      ∫ ψ in (0 : ℝ)..(Real.pi / 2), (∫ x in Set.Ioi 0, F x ψ) := by
    simp_rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact integral_integral_swap hF_int
  have hint2 : IntegrableOn (fun x : ℝ ↦ (4 * L / (Real.pi * Real.sqrt Real.pi)) *
      ∫ ψ in (0 : ℝ)..(Real.pi / 2), F x ψ) (Set.Ioi 0) := by
    have hmeas_F : Measurable (Function.uncurry F) := by fun_prop
    refine Integrable.mono' (hgauss_int.const_mul ((4 * L / (Real.pi * Real.sqrt Real.pi)) *
        (Real.pi / 2)))
      (by
        simp_rw [intervalIntegral.integral_of_le Real.pi_div_two_pos.le]
        exact (hmeas_F.stronglyMeasurable.integral_prod_right'.const_mul _).aestronglyMeasurable)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    have hint_ψ : IntervalIntegrable (fun ψ ↦ F x ψ) volume 0 (Real.pi / 2) :=
      intervalIntegrable_of_meas_bound_pi_div_two (C := 1) (by fun_prop) fun ψ _ ↦ by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        have hnn : 0 ≤ x ^ 2 + z ^ 2 * (1 + t ^ 2 / (Real.sin ψ) ^ 2) / x ^ 2 := by positivity
        linarith
    have hle : ∫ ψ in (0 : ℝ)..(Real.pi / 2), F x ψ ≤
        ∫ _ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2) :=
      intervalIntegral.integral_mono Real.pi_div_two_pos.le hint_ψ intervalIntegrable_const
        fun ψ ↦ Real.exp_le_exp.mpr
          (by have hnn : 0 ≤ z ^ 2 * (1 + t ^ 2 / (Real.sin ψ) ^ 2) / x ^ 2 := by positivity
              linarith)
    have hnonneg : 0 ≤ ∫ ψ in (0 : ℝ)..(Real.pi / 2), F x ψ :=
      intervalIntegral.integral_nonneg Real.pi_div_two_pos.le fun _ _ ↦ (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hnonneg]
    calc (4 * L / (Real.pi * Real.sqrt Real.pi)) * ∫ ψ in (0 : ℝ)..(Real.pi / 2), F x ψ
        ≤ (4 * L / (Real.pi * Real.sqrt Real.pi)) *
            ∫ _ in (0 : ℝ)..(Real.pi / 2), Real.exp (-x ^ 2) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (4 * L / (Real.pi * Real.sqrt Real.pi)) * (Real.pi / 2) * Real.exp (-x ^ 2) := by
          simp [intervalIntegral.integral_const, smul_eq_mul]
          ring
  rw [setIntegral_congr_fun measurableSet_Ioi hrewrite, integral_sub hint1 hint2,
    integral_const_mul, integral_const_mul, integral_Ioi_exp_neg_sq_sub_div_sq hz.le, hswap]
  have hinner_ψ : ∀ ψ : ℝ, (∫ x in Set.Ioi 0, F x ψ) =
      (Real.sqrt Real.pi / 2) * Real.exp (-2 * z * Real.sqrt (1 + t ^ 2 / (Real.sin ψ) ^ 2)) := by
    intro ψ
    let c : ℝ := z * Real.sqrt (1 + t ^ 2 / (Real.sin ψ) ^ 2)
    have hsq : c ^ 2 = z ^ 2 * (1 + t ^ 2 / (Real.sin ψ) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [show (fun x : ℝ ↦ F x ψ) = (fun x : ℝ ↦ Real.exp (-x ^ 2 - c ^ 2 / x ^ 2)) by
      ext x
      simp only [F, hsq], integral_Ioi_exp_neg_sq_sub_div_sq (by positivity)]
    congr 2
    dsimp only [c]
    ring
  simp_rw [hinner_ψ, intervalIntegral.integral_const_mul]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hpi_pos := Real.pi_pos
  symm
  calc 2 * L / Real.sqrt Real.pi * (Real.sqrt Real.pi / 2 * Real.exp (-2 * z)) -
        4 * L / (Real.pi * Real.sqrt Real.pi) *
          (Real.sqrt Real.pi / 2 * ∫ ψ in (0 : ℝ)..(Real.pi / 2),
            Real.exp (-2 * z * Real.sqrt (1 + t ^ 2 / (Real.sin ψ) ^ 2)))
      = L * Real.exp (-2 * z) - (2 * L / Real.pi) *
          ∫ ψ in (0 : ℝ)..(Real.pi / 2),
            Real.exp (-2 * z * Real.sqrt (1 + Real.tan (Real.pi / L) ^ 2 / (Real.sin ψ) ^ 2)) := by
        simp only [t]
        field_simp [hpi_ne, Real.pi_ne_zero]
        ring
    _ = elementGainPDF L z := (elementGainPDF_of_pos hz).symm

/-- **PDF of single-element RIS channel gain**: for `2 < L`, if `h, g, θ` on `(Ω, P)` are
mutually independent with `HasLaw h (weibullMeasure 2 1) P`, `HasLaw g (weibullMeasure 2 1) P`,
and `HasLaw θ (uniformMeasure (-π / L) (π / L)) P`, then `fun ω ↦ h ω * g ω * Real.cos (θ ω)`
has PDF `fun z ↦ ENNReal.ofReal (elementGainPDF L z)`. -/
theorem proposition1_hasPDF_elementGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h g θ : Ω → ℝ} {L : ℝ} (hL : 2 < L)
    (hind : ProbabilityTheory.iIndepFun ![h, g, θ] P)
    (hh : ProbabilityTheory.HasLaw h (TauCeti.Probability.weibullMeasure 2 1) P)
    (hg : ProbabilityTheory.HasLaw g (TauCeti.Probability.weibullMeasure 2 1) P)
    (hθ : ProbabilityTheory.HasLaw θ
      (TauCeti.Probability.uniformMeasure (-Real.pi / L) (Real.pi / L)) P) :
    MeasureTheory.HasPDF (fun ω ↦ h ω * g ω * Real.cos (θ ω)) P ∧
      P.map (fun ω ↦ h ω * g ω * Real.cos (θ ω)) =
        volume.withDensity fun z ↦ ENNReal.ofReal (elementGainPDF L z) := by
  have hpiL : 0 < Real.pi / L := div_pos Real.pi_pos (by linarith)
  have hpiL2 : Real.pi / L < Real.pi / 2 := div_lt_div_of_pos_left Real.pi_pos zero_lt_two hL
  have htan : 0 < Real.tan (Real.pi / L) := Real.tan_pos_of_pos_of_lt_pi_div_two hpiL hpiL2
  refine hasPDF_prod_weibull_cos hL.le hind hh hg hθ
    (measurable_rayleighPhaseProductPDF L) (measurable_elementGainPDF L)
    (fun _ hx ↦ rayleighPhaseProductPDF_of_nonpos hx) (fun _ hz ↦ elementGainPDF_of_nonpos hz)
    (rayleighPhaseProductPDF_nonneg hL) (fun _ hx ↦ integrable_rayleigh_cos_conv hL.le hx)
    (fun _ hx ↦ integral_rayleigh_cos_gt_two hL hx)
    (fun z hz ↦ integrable_conv_weibull (measurable_rayleighPhaseProductPDF L)
      (rayleighPhaseProductPDF_nonneg hL) (L / Real.sqrt Real.pi) (by positivity) hz fun y hy ↦ by
        rw [rayleighPhaseProductPDF_of_pos hy]
        have hexp : Real.exp (-y ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
        have herf : TauCeti.Real.erf (y * Real.tan (Real.pi / L)) ≤ 1 :=
          (TauCeti.Real.abs_erf_lt_one _).le.trans' (le_abs_self _)
        have herf_nn : 0 ≤ TauCeti.Real.erf (y * Real.tan (Real.pi / L)) :=
          TauCeti.Real.erf_nonneg (mul_nonneg hy.le htan.le)
        calc (L / Real.sqrt Real.pi) * Real.exp (-y ^ 2) *
              TauCeti.Real.erf (y * Real.tan (Real.pi / L))
            ≤ (L / Real.sqrt Real.pi) * 1 * 1 := by gcongr
          _ = L / Real.sqrt Real.pi := by ring)
    fun z hz ↦ ?_
  rw [elementGainPDF_eq_convolution hL hz, ← setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [TauCeti.Probability.weibullPDFReal_of_pos two_pos one_pos hx]
    norm_num
    exact mul_right_comm _ _ _
  · intro x hx
    rw [TauCeti.Probability.weibullPDFReal_of_nonpos (not_lt.mp hx) 2 1, mul_zero]

/-- Channel-typeclass specialization of the single-element gain PDF: for any `i : Fin N` in an RIS
phase-error channel with `2 < L`, `ω ↦ elementGain ... i` has PDF `elementGainPDF L`. -/
theorem proposition1_hasPDF_channel_elementGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {L : ℝ} {h g θ : Fin N → Ω → ℝ} (hL : 2 < L) (i : Fin N)
    [ch : IsRISPhaseErrorChannel P L h g θ] :
    MeasureTheory.HasPDF
      (fun ω ↦ elementGain (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i) P ∧
      P.map (fun ω ↦ elementGain (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i) =
        volume.withDensity fun z ↦ ENNReal.ofReal (elementGainPDF L z) := by
  have hind := iIndepFun_h_g_theta_element (P := P) (h := h) (g := g) (θ := θ) i
  have hfun : (fun ω ↦ elementGain (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i) =
      fun ω ↦ h i ω * g i ω * Real.cos (θ i ω) :=
    funext fun ω ↦ elementGain_def (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i
  rw [hfun]
  exact proposition1_hasPDF_elementGain hL hind
    (rayleighUnitMeasure_def ▸ ch.law_h i)
    (rayleighUnitMeasure_def ▸ ch.law_g i)
    (phaseErrorMeasure_def L ▸ ch.law_theta i)

/-! ### Normalization, bounds, and 1-bit specialization (Remark 1) -/

/-- Global exponential upper bound: for `2 < L` and `0 < z`,
`elementGainPDF L z ≤ L * exp (-2 * z)`. -/
theorem elementGainPDF_le_mul_exp {L z : ℝ} (hL : 2 < L) (hz : 0 < z) :
    elementGainPDF L z ≤ L * Real.exp (-2 * z) := by
  have hLpos : 0 < L := by linarith
  rw [elementGainPDF_of_pos hz]
  have hnonneg : 0 ≤ (2 * L / Real.pi) * ∫ ψ in (0 : ℝ)..(Real.pi / 2),
      Real.exp (-2 * z * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2)) :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg Real.pi_div_two_pos.le fun _ _ ↦ (Real.exp_pos _).le)
  linarith

/-- Nonnegativity of `elementGainPDF L` everywhere on `ℝ` for `2 < L`. -/
theorem elementGainPDF_nonneg {L : ℝ} (hL : 2 < L) (z : ℝ) : 0 ≤ elementGainPDF L z := by
  have hLpos : 0 < L := by linarith
  have hpi := Real.pi_pos
  rcases le_or_gt z 0 with hz | hz
  · rw [elementGainPDF_of_nonpos hz]
  · rw [elementGainPDF_of_pos hz]
    have hint : IntervalIntegrable (fun ψ : ℝ ↦ Real.exp (-2 * z *
        Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2)))
        volume 0 (Real.pi / 2) :=
      intervalIntegrable_of_meas_bound_pi_div_two (C := 1) (by fun_prop) fun ψ _ ↦ by
        rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hle : ∫ ψ in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-2 * z * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2)) ≤
        ∫ _ in (0 : ℝ)..(Real.pi / 2), Real.exp (-2 * z) := by
      refine intervalIntegral.integral_mono Real.pi_div_two_pos.le hint intervalIntegrable_const
        fun ψ ↦ Real.exp_le_exp.mpr ?_
      have hsqrt : 1 ≤ Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2) :=
        Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
      have h1 : 2 * z * 1 ≤
          2 * z * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
      linarith
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
    have hmul := mul_le_mul_of_nonneg_left hle
      (show 0 ≤ 2 * L / Real.pi from div_nonneg (by positivity) Real.pi_pos.le)
    have hsimp : (2 * L / Real.pi) * ((Real.pi / 2) * Real.exp (-2 * z)) =
        L * Real.exp (-2 * z) := by field_simp
    linarith

/-- Global Lebesgue integrability of `elementGainPDF L` for `2 < L`. -/
theorem integrable_elementGainPDF {L : ℝ} (hL : 2 < L) : Integrable (elementGainPDF L) := by
  have hexp_int : IntegrableOn (fun z : ℝ ↦ L * Real.exp (-2 * z)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).const_mul L
  have hioi : IntegrableOn (elementGainPDF L) (Set.Ioi 0) := by
    refine Integrable.mono' hexp_int (measurable_elementGainPDF L).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (elementGainPDF_nonneg hL z)]
    exact elementGainPDF_le_mul_exp hL hz
  refine (integrableOn_iff_integrable_of_support_subset (s := Set.Ioi 0) fun z hz ↦ ?_).mp hioi
  by_contra hle
  exact hz (elementGainPDF_of_nonpos (not_lt.mp hle))

/-- Total integral of `elementGainPDF L` over `(0, ∞)` is `1` for `2 < L`. -/
theorem integral_Ioi_elementGainPDF_eq_one {L : ℝ} (hL : 2 < L) :
    ∫ z in Set.Ioi (0 : ℝ), elementGainPDF L z = 1 := by
  have hLpos : 0 < L := by linarith
  let P := canonicalRISMeasure 1 L
  have hP : IsProbabilityMeasure P := instIsProbabilityMeasureCanonicalRISMeasure 1 hLpos
  let ch : IsRISPhaseErrorChannel P L (canonicalChannelH 1) (canonicalChannelG 1)
      (canonicalPhaseErr 1) := isRISPhaseErrorChannel_canonical 1 hLpos
  have hprop1 := proposition1_hasPDF_channel_elementGain (P := P) hL (0 : Fin 1)
  have hZ_meas : Measurable (fun ω : Fin 1 ⊕ Fin 1 ⊕ Fin 1 → ℝ ↦
      elementGain (fun j ↦ canonicalChannelH 1 j ω) (fun j ↦ canonicalChannelG 1 j ω)
        (fun j ↦ canonicalPhaseErr 1 j ω) 0) := by
    simp only [elementGain_def, canonicalChannelH_apply, canonicalChannelG_apply,
      canonicalPhaseErr_apply]
    fun_prop
  have huniv : ENNReal.ofReal (∫ z, elementGainPDF L z) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_elementGainPDF hL)
      (ae_of_all _ (elementGainPDF_nonneg hL)),
      ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hprop1.2,
      Measure.map_apply hZ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hint_all : ∫ z, elementGainPDF L z = 1 := by
    rw [← ENNReal.ofReal_one] at huniv
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (elementGainPDF_nonneg hL))
      zero_le_one).mp huniv
  have hzero : ∀ z ∉ Set.Ioi (0 : ℝ), elementGainPDF L z = 0 := fun z hz ↦
    elementGainPDF_of_nonpos (not_lt.mp hz)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero, hint_all]

private def halfNormalPDF (x : ℝ) : ℝ :=
  if 0 < x then (2 / Real.sqrt Real.pi) * Real.exp (-x ^ 2) else 0

private lemma halfNormalPDF_nonneg (x : ℝ) : 0 ≤ halfNormalPDF x := by
  dsimp only [halfNormalPDF]
  split_ifs <;> positivity

@[fun_prop]
private lemma measurable_halfNormalPDF : Measurable halfNormalPDF := by
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma integral_rayleigh_cos_two {x : ℝ} (hx : 0 < x) :
    ∫ v, v⁻¹ * TauCeti.Probability.weibullPDFReal 2 1 (x / v) * phaseCosinePDF 2 v =
      halfNormalPDF x := by
  have hpi := Real.pi_pos
  have hcos2 : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have hcongr_supp : ∀ v ∉ Set.Ioo (0 : ℝ) 1,
      v⁻¹ * TauCeti.Probability.weibullPDFReal 2 1 (x / v) * phaseCosinePDF 2 v = 0 := by
    intro v hv
    by_cases hv0 : 0 < v
    · rw [phaseCosinePDF_of_notMem (fun h ↦ hv ⟨hv0, h.2⟩), mul_zero]
    · rw [TauCeti.Probability.weibullPDFReal_of_nonpos
        (div_nonpos_of_nonneg_of_nonpos hx.le (not_lt.mp hv0)) 2 1, mul_zero, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcongr_supp]
  have himg : (fun v : ℝ ↦ x * Real.sqrt (1 - v ^ 2) / v) '' Set.Ioo 0 1 = Set.Ioi 0 := by
    ext t
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨v, ⟨hv0, hv1⟩, rfl⟩
      exact div_pos (mul_pos hx (Real.sqrt_pos.mpr (by nlinarith))) hv0
    · intro ht
      let r : ℝ := Real.sqrt (x ^ 2 + t ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hr_sq : r ^ 2 = x ^ 2 + t ^ 2 := Real.sq_sqrt (by positivity)
      let v : ℝ := x / r
      have hv1 : v < 1 := by
        rw [div_lt_one hr_pos, ← Real.sqrt_sq hx.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg x) (by linarith [sq_pos_of_pos ht])
      refine ⟨v, ⟨div_pos hx hr_pos, hv1⟩, ?_⟩
      have h1v : 1 - v ^ 2 = (t / r) ^ 2 := by
        simp only [v, div_pow, hr_sq]
        field_simp [hr_pos.ne']
        ring
      rw [h1v, Real.sqrt_sq (div_pos ht hr_pos).le]
      simp only [v]
      field_simp [hr_pos.ne']
  have hcongr : Set.EqOn
      (fun v ↦ v⁻¹ * TauCeti.Probability.weibullPDFReal 2 1 (x / v) * phaseCosinePDF 2 v)
      (fun v ↦ (4 / Real.pi) *
        (x * (Real.exp (-x ^ 2 / v ^ 2) / (v ^ 2 * Real.sqrt (1 - v ^ 2)))))
      (Set.Ioo 0 1) := by
    intro v hv
    rcases hv with ⟨hv0, hv1⟩
    have hmem : Real.cos (Real.pi / 2) < v ∧ v < 1 := by simpa [hcos2] using ⟨hv0, hv1⟩
    dsimp only
    rw [phaseCosinePDF_of_mem hmem,
      TauCeti.Probability.weibullPDFReal_of_pos two_pos one_pos (div_pos hx hv0)]
    norm_num
    field_simp [hv0.ne', Real.pi_ne_zero]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    integral_Ioo_exp_div_sq_sqrt le_rfl hx himg,
    show ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 by
      simpa using integral_gaussian_Ioi 1,
    halfNormalPDF, ite_eq_left hx]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  calc (4 / Real.pi) * (Real.exp (-x ^ 2) * (Real.sqrt Real.pi / 2))
      = (2 * Real.sqrt Real.pi / Real.pi) * Real.exp (-x ^ 2) := by ring
    _ = (2 * Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi)) *
          Real.exp (-x ^ 2) := by rw [Real.mul_self_sqrt Real.pi_pos.le]
    _ = 2 / Real.sqrt Real.pi * Real.exp (-x ^ 2) := by field_simp [hpi_ne]

/-- **1-bit quantization (`L = 2`) single-element PDF**: for `L = 2`, if `h, g, θ` on `(Ω, P)` are
mutually independent with `HasLaw h (weibullMeasure 2 1) P`, `HasLaw g (weibullMeasure 2 1) P`,
and `HasLaw θ (uniformMeasure (-π / L) (π / L)) P`, then `fun ω ↦ h ω * g ω * Real.cos (θ ω)`
has PDF `fun z ↦ ENNReal.ofReal (oneBitElementGainPDF z)`. -/
theorem remark1_oneBit_hasPDF_elementGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h g θ : Ω → ℝ} {L : ℝ} (hL : L = 2)
    (hind : ProbabilityTheory.iIndepFun ![h, g, θ] P)
    (hh : ProbabilityTheory.HasLaw h (TauCeti.Probability.weibullMeasure 2 1) P)
    (hg : ProbabilityTheory.HasLaw g (TauCeti.Probability.weibullMeasure 2 1) P)
    (hθ : ProbabilityTheory.HasLaw θ
      (TauCeti.Probability.uniformMeasure (-Real.pi / L) (Real.pi / L)) P) :
    MeasureTheory.HasPDF (fun ω ↦ h ω * g ω * Real.cos (θ ω)) P ∧
      P.map (fun ω ↦ h ω * g ω * Real.cos (θ ω)) =
        volume.withDensity fun z ↦ ENNReal.ofReal (oneBitElementGainPDF z) := by
  subst hL
  refine hasPDF_prod_weibull_cos le_rfl hind hh hg hθ
    measurable_halfNormalPDF measurable_oneBitElementGainPDF
    (fun _ hx ↦ ite_eq_right (not_lt.mpr hx)) (fun _ hz ↦ oneBitElementGainPDF_of_nonpos hz)
    halfNormalPDF_nonneg (fun _ hx ↦ integrable_rayleigh_cos_conv le_rfl hx)
    (fun _ hx ↦ integral_rayleigh_cos_two hx)
    (fun z hz ↦ integrable_conv_weibull measurable_halfNormalPDF halfNormalPDF_nonneg
      (2 / Real.sqrt Real.pi) (by positivity) hz fun y hy ↦ by
        simp only [halfNormalPDF, ite_eq_left hy]
        exact (mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))) (by positivity)).trans_eq
          (mul_one (2 / Real.sqrt Real.pi)))
    fun z hz ↦ ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi 0)]
  · have hcongr : Set.EqOn
        (fun x ↦ x⁻¹ * halfNormalPDF (z / x) * TauCeti.Probability.weibullPDFReal 2 1 x)
        (fun x ↦ (4 / Real.sqrt Real.pi) * Real.exp (-x ^ 2 - z ^ 2 / x ^ 2))
        (Set.Ioi 0) := by
      intro x hx
      have hzx : 0 < z / x := div_pos hz hx
      dsimp only [halfNormalPDF]
      rw [ite_eq_left hzx, TauCeti.Probability.weibullPDFReal_of_pos two_pos one_pos hx]
      have hexp : Real.exp (-(z / x) ^ 2) * Real.exp (-x ^ 2) =
          Real.exp (-x ^ 2 - z ^ 2 / x ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one, div_one, div_one, Real.rpow_two]
      calc x⁻¹ * ((2 / Real.sqrt Real.pi) * Real.exp (-(z / x) ^ 2)) *
            (2 * x * Real.exp (-x ^ 2))
          = (x * x⁻¹) * (4 / Real.sqrt Real.pi) *
              (Real.exp (-(z / x) ^ 2) * Real.exp (-x ^ 2)) := by ring
        _ = (4 / Real.sqrt Real.pi) * Real.exp (-x ^ 2 - z ^ 2 / x ^ 2) := by
            rw [mul_inv_cancel₀ hx.ne', one_mul, hexp]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_Ioi_exp_neg_sq_sub_div_sq hz.le, oneBitElementGainPDF_of_pos hz]
    have hsqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp
    ring
  · intro x hx
    rw [TauCeti.Probability.weibullPDFReal_of_nonpos (not_lt.mp hx) 2 1, mul_zero]

/-- **Exponential law for 1-bit quantization (`L = 2`)**: for `L = 2`,
`fun ω ↦ h ω * g ω * Real.cos (θ ω)` has law `ProbabilityTheory.expMeasure 2`. -/
theorem remark1_oneBit_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h g θ : Ω → ℝ} {L : ℝ} (hL : L = 2)
    (hind : ProbabilityTheory.iIndepFun ![h, g, θ] P)
    (hh : ProbabilityTheory.HasLaw h (TauCeti.Probability.weibullMeasure 2 1) P)
    (hg : ProbabilityTheory.HasLaw g (TauCeti.Probability.weibullMeasure 2 1) P)
    (hθ : ProbabilityTheory.HasLaw θ
      (TauCeti.Probability.uniformMeasure (-Real.pi / L) (Real.pi / L)) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ h ω * g ω * Real.cos (θ ω))
      (ProbabilityTheory.expMeasure 2) P := by
  have hpdf := remark1_oneBit_hasPDF_elementGain hL hind hh hg hθ
  refine ⟨hpdf.1.aemeasurable, ?_⟩
  rw [hpdf.2, TauCeti.Probability.expMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  have hne : ∀ᵐ z ∂volume, z ≠ (0 : ℝ) := ae_iff.mpr (by simp)
  filter_upwards [hne] with z hz
  rw [ProbabilityTheory.exponentialPDF_eq]
  congr 1
  rcases lt_or_gt_of_ne hz with hz0 | hz0
  · rw [oneBitElementGainPDF_of_nonpos hz0.le, ite_eq_right (not_le.mpr hz0)]
  · rw [oneBitElementGainPDF_of_pos hz0, ite_eq_left hz0.le, neg_mul]

/-- Channel-typeclass exponential law for 1-bit quantization: in a 1-bit (`L = 2`) RIS
phase-error channel, each element gain `ω ↦ elementGain ... i` follows `expMeasure 2`. -/
theorem remark1_oneBit_channel_hasLaw_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {h g θ : Fin N → Ω → ℝ} (i : Fin N)
    [ch : IsRISPhaseErrorChannel P 2 h g θ] :
    ProbabilityTheory.HasLaw
      (fun ω ↦ elementGain (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i)
      (ProbabilityTheory.expMeasure 2) P := by
  have hind := iIndepFun_h_g_theta_element (P := P) (h := h) (g := g) (θ := θ) i
  have hfun : (fun ω ↦ elementGain (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i) =
      fun ω ↦ h i ω * g i ω * Real.cos (θ i ω) :=
    funext fun ω ↦ elementGain_def (fun j ↦ h j ω) (fun j ↦ g j ω) (fun j ↦ θ j ω) i
  rw [hfun]
  exact remark1_oneBit_hasLaw_expMeasure rfl hind
    (rayleighUnitMeasure_def ▸ ch.law_h i)
    (rayleighUnitMeasure_def ▸ ch.law_g i)
    (phaseErrorMeasure_def 2 ▸ ch.law_theta i)

/-- **1-bit limit as `L → 2+`**: for `0 < z`, `elementGainPDF L z → oneBitElementGainPDF z`
as `L → 𝓝[>] 2`. -/
theorem tendsto_elementGainPDF_nhdsGT_two {z : ℝ} (hz : 0 < z) :
    Filter.Tendsto (fun L ↦ elementGainPDF L z) (𝓝[>] 2) (𝓝 (oneBitElementGainPDF z)) := by
  have hpi_tend : Tendsto (fun L : ℝ ↦ Real.pi / L) (𝓝[>] 2) (𝓝[<] (Real.pi / 2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuousAt_const.div continuousAt_id two_ne_zero).tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with L hL
          exact div_lt_div_of_pos_left Real.pi_pos zero_lt_two hL)
  have htan_tend : Tendsto (fun L : ℝ ↦ Real.tan (Real.pi / L)) (𝓝[>] 2) atTop := by
    have hsin : Tendsto Real.sin (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
      simpa [Real.sin_pi_div_two] using
        (ContinuousAt.tendsto (x := Real.pi / 2) Real.continuous_sin.continuousAt).mono_left
          nhdsWithin_le_nhds
    have hcos_gt : Tendsto Real.cos (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.cos ?_ ?_
      · simpa [Real.cos_pi_div_two] using
          (ContinuousAt.tendsto (x := Real.pi / 2) Real.continuous_cos.continuousAt).mono_left
            nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT
          (by linarith [Real.pi_pos] : -(Real.pi / 2) < Real.pi / 2)] with x hx
        exact Real.cos_pos_of_mem_Ioo hx
    have htan_eq : Real.tan = fun x ↦ Real.sin x * (Real.cos x)⁻¹ := by
      ext x
      rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
    rw [htan_eq]
    exact (hsin.pos_mul_atTop zero_lt_one (tendsto_inv_nhdsGT_zero.comp hcos_gt)).comp hpi_tend
  have hzero : (0 : ℝ) = ∫ _ in (0 : ℝ)..(Real.pi / 2), (0 : ℝ) := by simp
  have hint_lim : Tendsto
      (fun L : ℝ ↦ ∫ ψ in (0 : ℝ)..(Real.pi / 2),
        Real.exp (-2 * z * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2)))
      (𝓝[>] 2) (𝓝 0) := by
    nth_rw 2 [hzero]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (1 : ℝ)) ?_ ?_ intervalIntegrable_const ?_
    · exact Eventually.of_forall fun L ↦
        (by fun_prop : Measurable fun ψ ↦
          Real.exp (-2 * z * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 /
            (Real.sin ψ) ^ 2))).aestronglyMeasurable
    · refine Eventually.of_forall fun L ↦ Eventually.of_forall fun ψ _ ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have h2z : -2 * z ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg h2z (Real.sqrt_nonneg _)
    · filter_upwards [ae_mem_Ioo_of_mem_uIoc_pi_div_two] with ψ hψ hmem
      have hsin : 0 < Real.sin ψ :=
        Real.sin_pos_of_pos_of_lt_pi (hψ hmem).1 (by linarith [(hψ hmem).2, Real.pi_pos])
      have hsqrt_top : Tendsto
          (fun L : ℝ ↦ Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2))
          (𝓝[>] 2) atTop :=
        Real.tendsto_sqrt_atTop.comp (tendsto_const_nhds.add_atTop
          (((tendsto_pow_atTop two_ne_zero).comp htan_tend).atTop_div_const (sq_pos_of_pos hsin)))
      exact Real.tendsto_exp_atBot.comp (hsqrt_top.const_mul_atTop_of_neg (by linarith))
  have hmain : Tendsto
      (fun L : ℝ ↦ L * Real.exp (-2 * z) - (2 * L / Real.pi) *
        ∫ ψ in (0 : ℝ)..(Real.pi / 2),
          Real.exp (-2 * z * Real.sqrt (1 + (Real.tan (Real.pi / L)) ^ 2 / (Real.sin ψ) ^ 2)))
      (𝓝[>] 2) (𝓝 (2 * Real.exp (-2 * z) - (2 * 2 / Real.pi) * 0)) :=
    ((continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub
      ((((continuous_const.mul continuous_id).div_const Real.pi).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).mul hint_lim)
  rw [oneBitElementGainPDF_of_pos hz]
  simpa only [mul_zero, sub_zero, elementGainPDF_of_pos hz] using hmain

end Papers.arxiv_2101_03162
