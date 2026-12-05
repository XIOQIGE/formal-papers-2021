module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bassel Al Homssi, Akram Al-Hourani,
   Sathyanarayanan Chandrasekharan, Karina Mabell Gomez, Sithamparanathan Kandeepan, "On the
   Bound of Energy Consumption in Cellular IoT Networks", arXiv:2106.06008 (v1),
   https://arxiv.org/abs/2106.06008, DOI: https://doi.org/10.1109/TGCN.2019.2960061. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.ContactDistribution.Basic
public import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Probability.PointProcess.Poisson.Construction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Contact Distance Distributions and Moments for PPP and MHC Networks

Formalizes contact distance CDFs, PDFs, normalization, monotonicity, asymptotic intensity limit,
lens overlap bounds, Gamma/MHC moments, and the Eq. `(23)` underestimation erratum for PPP and
MHC gateway models in `arXiv:2106.06008v1` (`Energy_Bounds.tex`).

## Main declarations and source correspondence

- PPP (`Eqn_CDFContact`, `Eqn_PPP_CDF`, `Eqn_PPP_PDF`, `Eqn_Expect_CDP`): `pppContactCDF`,
  `pppContactPDF`, `sphericalContact_eq_pppContactCDF`, `poissonLaw_ppp_witness`,
  `hasDerivAt_pppContactCDF`, `pppContactCDF_mono`, `pppContactCDF_mono_lam`,
  `pppContactCDF_tendsto_atTop`, `integral_pppContactPDF_eq_one`,
  `integrableOn_rpow_mul_pppContactPDF`, `integral_rpow_mul_pppContactPDF`,
  `ppp_moment_strictAnti_lam`.
- MHC (`intensity`, `Eqn_MHC_CDF_3`, `Eqn_MHC_CDF_2`, `Eqn_Expect_CDM`): `tendsto_mhc_intensity`,
  `mhcThreshold`, `mhcLensArea`, `continuousOn_mhcLensArea`, `mhcLensArea_nonneg`,
  `mhcLensArea_lt_half_inv`, `mhcLensArea_le_pi_mul_sq`, `tendsto_mhcLensArea_atTop`, `mhcThinning`,
  `lam_le_mhcThinning`, `mhcThinning_lt_two_mul`, `continuousOn_mhcThinning`, `mhcIntegralHazard`,
  `mhcContactCDF`, `mhcContactPDF`, `hasDerivAt_mhcContactCDF`, `mhcContactCDF_mono`,
  `mhcContactCDF_tendsto_atTop`, `integral_mhcContactPDF_eq_one`, `pppContactCDF_le_mhcContactCDF`,
  `integrableOn_rpow_mul_mhcContactPDF`, `integral_rpow_mul_mhcContactPDF`, `mhcLiteralEq23`,
  `mhc_literal_eq23_lt_true_moment`.

## Formalization Notes

- `Eqn_Expect_CDM` sets the finite upper limit `R` on both outer and inner hazard integrals,
  strictly underestimating the true moment for all `R ≥ 0` (`mhc_literal_eq23_lt_true_moment`);
  likewise Section 5.1.2's prose `f_{MHC}` writes `R` for `r` in the hazard upper limit.
-/

namespace Papers.arxiv_2106_06008

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Planar PPP contact distance distribution and Gamma moments -/

/-- Planar homogeneous PPP contact distance CDF `1 - exp (-lam * π * r ^ 2)` (`0` for `r < 0`). -/
def pppContactCDF (lam r : ℝ) : ℝ :=
  if 0 ≤ r then 1 - Real.exp (-lam * Real.pi * r ^ 2) else 0

/-- Defining equation for `pppContactCDF`. -/
theorem pppContactCDF_def (lam r : ℝ) :
    pppContactCDF lam r = if 0 ≤ r then 1 - Real.exp (-lam * Real.pi * r ^ 2) else 0 := (rfl)

/-- Planar homogeneous PPP contact distance PDF `2 * lam * π * r * exp (-lam * π * r ^ 2)`. -/
def pppContactPDF (lam r : ℝ) : ℝ :=
  if 0 ≤ r then 2 * lam * Real.pi * r * Real.exp (-lam * Real.pi * r ^ 2) else 0

/-- Defining equation for `pppContactPDF`. -/
theorem pppContactPDF_def (lam r : ℝ) : pppContactPDF lam r =
    if 0 ≤ r then 2 * lam * Real.pi * r * Real.exp (-lam * Real.pi * r ^ 2) else 0 := (rfl)

/-- For any planar homogeneous Poisson random measure on `EuclideanSpace ℝ (Fin 2)` with intensity
`(lam : ℝ≥0∞) • volume`, `(P.sphericalContact N x r).toReal = pppContactCDF (lam : ℝ) r`. -/
theorem sphericalContact_eq_pppContactCDF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam : ℝ≥0}
    (hP : TauCeti.Probability.IsPoissonRandomMeasure P N
      ((lam : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    (P.sphericalContact N x r).toReal = pppContactCDF (lam : ℝ) r := by
  by_cases hr : 0 ≤ r
  · have hvol : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
      simp [Measure.real_def, EuclideanSpace.volume_closedBall_fin_two, Real.pi_nonneg]
    rw [hP.toReal_sphericalContact_smul_volume x hr, hvol, pppContactCDF_def, ite_eq_left hr,
      show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 by simp]
  · rw [Measure.sphericalContact_of_lt_zero P N x (lt_of_not_ge hr), ENNReal.toReal_zero,
      pppContactCDF_def, ite_eq_right hr]

/-- Concrete canonical realization of a planar homogeneous PPP with intensity `lam • volume`. -/
theorem poissonLaw_ppp_witness (lam : ℝ≥0) (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    TauCeti.Probability.IsPoissonRandomMeasure
        ((lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).poissonLaw) id
        ((lam : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      (((lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).poissonLaw).sphericalContact
        id x r).toReal = pppContactCDF (lam : ℝ) r := by
  have heq : lam • (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      (lam : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
    ext s _; simp [Measure.nnreal_smul_coe_apply]
  have hP : TauCeti.Probability.IsPoissonRandomMeasure
      ((lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).poissonLaw) id
      ((lam : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
    rw [← heq]; exact TauCeti.Probability.isPoissonRandomMeasure_poissonLaw _
  exact ⟨hP, sphericalContact_eq_pppContactCDF hP x r⟩

/-- On `(0, ∞)`, `pppContactCDF lam` is differentiable with derivative `pppContactPDF lam r`. -/
theorem hasDerivAt_pppContactCDF (lam : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (pppContactCDF lam) (pppContactPDF lam r) r := by
  have hev : pppContactCDF lam =ᶠ[𝓝 r] fun s ↦ 1 - Real.exp (-lam * Real.pi * s ^ 2) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hr) fun s hs ↦ by
      rw [pppContactCDF_def, ite_eq_left (mem_Ioi.mp hs).le]
  have hpoly : HasDerivAt (fun s : ℝ ↦ -lam * Real.pi * s ^ 2) (-lam * Real.pi * (2 * r)) r :=
    ((hasDerivAt_pow 2 r).const_mul (-lam * Real.pi)).congr_deriv (by norm_num)
  rw [pppContactPDF_def, ite_eq_left hr.le]
  exact (((hasDerivAt_const r (1 : ℝ)).sub hpoly.exp).congr_deriv (by ring)).congr_of_eventuallyEq
    hev

/-- For positive intensity `0 < lam`, `pppContactCDF lam` is monotone on `ℝ`. -/
theorem pppContactCDF_mono {lam : ℝ} (hlam : 0 < lam) : Monotone (pppContactCDF lam) := by
  intro r₁ r₂ hr
  by_cases hr₂ : 0 ≤ r₂
  · by_cases hr₁ : 0 ≤ r₁
    · simp only [pppContactCDF_def, ite_eq_left hr₁, ite_eq_left hr₂, sub_le_sub_iff_left,
        Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hr)
        (mul_nonneg hlam.le Real.pi_pos.le)]
    · simp only [pppContactCDF_def, ite_eq_right hr₁, ite_eq_left hr₂, sub_nonneg,
        Real.exp_le_one_iff]; linarith [show 0 ≤ lam * Real.pi * r₂ ^ 2 by positivity]
  · simp [pppContactCDF_def, show ¬0 ≤ r₁ from fun h ↦ hr₂ (h.trans hr), hr₂]

/-- For `0 < lam`, `pppContactCDF lam R → 1` as `R → +∞`. -/
theorem pppContactCDF_tendsto_atTop {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (pppContactCDF lam) atTop (𝓝 1) := by
  have hev : (fun r ↦ 1 - Real.exp (-lam * Real.pi * r ^ 2)) =ᶠ[atTop] pppContactCDF lam :=
    Filter.eventually_of_mem (Ici_mem_atTop (0 : ℝ)) fun r hr ↦ by
      rw [pppContactCDF_def, ite_eq_left (mem_Ici.mp hr)]
  have harg : Tendsto (fun r : ℝ ↦ -lam * Real.pi * r ^ 2) atTop atBot := by
    simpa only [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop (mul_pos hlam Real.pi_pos) (tendsto_pow_atTop (by norm_num)))
  exact Tendsto.congr' hev
    (by simpa [Function.comp_def] using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp harg))

/-- For `0 < lam`, `pppContactPDF lam` integrates to `1` over `(0, ∞)`. -/
theorem integral_pppContactPDF_eq_one {lam : ℝ} (hlam : 0 < lam) :
    ∫ r in Ioi (0 : ℝ), pppContactPDF lam r = 1 := by
  have hcont : ContinuousWithinAt (pppContactCDF lam) (Ici 0) 0 :=
    ((by fun_prop : Continuous fun r : ℝ ↦ 1 - Real.exp (-lam * Real.pi * r ^ 2))
      |>.continuousWithinAt).congr
      (fun r hr ↦ by rw [pppContactCDF_def, ite_eq_left (mem_Ici.mp hr)])
      (by simp [pppContactCDF_def])
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hcont
    (fun r hr ↦ hasDerivAt_pppContactCDF lam hr) (fun r hr ↦ by
      rw [pppContactPDF_def, ite_eq_left (mem_Ioi.mp hr).le]
      positivity [Real.pi_pos, hlam, mem_Ioi.mp hr]) (pppContactCDF_tendsto_atTop hlam)]
  simp [pppContactCDF_def]

/-- For `0 < lam` and `-2 < α`, `r ↦ r ^ α * pppContactPDF lam r` is integrable on `(0, ∞)`. -/
theorem integrableOn_rpow_mul_pppContactPDF {lam α : ℝ} (hlam : 0 < lam) (hα : -2 < α) :
    IntegrableOn (fun r : ℝ ↦ r ^ α * pppContactPDF lam r) (Ioi 0) := by
  have hbase : IntegrableOn (fun r : ℝ ↦ (2 * lam * Real.pi) *
      (r ^ (α + 1) * Real.exp (-(Real.pi * lam) * r ^ 2))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (mul_pos Real.pi_pos hlam) (by linarith)).const_mul _
  refine hbase.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  dsimp only; have hrp : 0 < r := mem_Ioi.mp hr
  rw [pppContactPDF_def, ite_eq_left hrp.le, Real.rpow_add hrp, Real.rpow_one]; ring

/-- For `0 < lam` and `-2 < α`, the `α`-th moment of the planar PPP contact distance is
`Real.Gamma ((α + 2) / 2) / (Real.pi * lam) ^ (α / 2)`. -/
theorem integral_rpow_mul_pppContactPDF {lam α : ℝ} (hlam : 0 < lam) (hα : -2 < α) :
    ∫ r in Ioi (0 : ℝ), r ^ α * pppContactPDF lam r =
      Real.Gamma ((α + 2) / 2) / (Real.pi * lam) ^ (α / 2) := by
  have hcongr : ∫ r in Ioi (0 : ℝ), r ^ α * pppContactPDF lam r = (2 * lam * Real.pi) *
      ∫ r in Ioi (0 : ℝ), r ^ (α + 1) * Real.exp (-(Real.pi * lam) * r ^ (2 : ℝ)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hrp : 0 < r := mem_Ioi.mp hr
    rw [pppContactPDF_def, ite_eq_left hrp.le, Real.rpow_add hrp, Real.rpow_one, Real.rpow_two]
    ring
  have hpl : 0 < Real.pi * lam := mul_pos Real.pi_pos hlam
  rw [hcongr, integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith) hpl]
  have hpow : (Real.pi * lam) ^ (1 : ℝ) * (Real.pi * lam) ^ (-((α + 1) + 1) / 2) =
      ((Real.pi * lam) ^ (α / 2))⁻¹ := by
    rw [← Real.rpow_add hpl, ← Real.rpow_neg hpl.le]; congr 1; ring
  rw [show (2 * lam * Real.pi) * ((Real.pi * lam) ^ (-((α + 1) + 1) / 2) * (1 / 2) *
      Real.Gamma (((α + 1) + 1) / 2)) = (Real.pi * lam) ^ (1 : ℝ) *
        (Real.pi * lam) ^ (-((α + 1) + 1) / 2) * Real.Gamma ((α + 2) / 2) by
      rw [Real.rpow_one]; ring_nf, hpow, ← div_eq_inv_mul]

/-! ### MHC intensity limit and asymmetrical lens overlap area -/

/-- As the parent PPP intensity `lam_b → +∞`, the MHC type-II thinned intensity
`(1 - Real.exp (-lam_b * Real.pi * δ ^ 2)) / (Real.pi * δ ^ 2)` converges to
`1 / (Real.pi * δ ^ 2)` for any hard-core distance `0 < δ`. -/
theorem tendsto_mhc_intensity {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun lam_b : ℝ ↦ (1 - Real.exp (-lam_b * Real.pi * δ ^ 2)) / (Real.pi * δ ^ 2))
      atTop (𝓝 (1 / (Real.pi * δ ^ 2))) := by
  simpa only [Function.comp_def, sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (Real.tendsto_exp_atBot.comp (by simpa only [Function.comp_def, id_eq, neg_mul, mul_assoc]
      using tendsto_neg_atTop_atBot.comp (Tendsto.atTop_mul_const
        (mul_pos Real.pi_pos (sq_pos_of_pos hδ)) tendsto_id)))).div_const _

/-- Critical contact radius `1 / (2 * Real.sqrt (Real.pi * lam))` separating the disk-inclusion
regime from the asymmetrical lens regime in the MHC thinning probability. -/
def mhcThreshold (lam : ℝ) : ℝ := 1 / (2 * Real.sqrt (Real.pi * lam))

/-- Defining equation for `mhcThreshold`. -/
theorem mhcThreshold_def (lam : ℝ) :
    mhcThreshold lam = 1 / (2 * Real.sqrt (Real.pi * lam)) := (rfl)

/-- Asymmetrical lens overlap area in the MHC type-II conditional thinning probability: `0` for
`r < 0`, `Real.pi * r ^ 2` for `0 ≤ r < mhcThreshold lam`, and the two-circle lens intersection
formula for `mhcThreshold lam ≤ r`. -/
def mhcLensArea (lam r : ℝ) : ℝ :=
  if r < 0 then 0
  else if r < mhcThreshold lam then Real.pi * r ^ 2
  else
    r ^ 2 * Real.arccos ((2 * Real.pi * lam * r ^ 2 - 1) / (2 * Real.pi * lam * r ^ 2)) +
      1 / (Real.pi * lam) * Real.arccos (1 / (2 * Real.sqrt (Real.pi * lam) * r)) -
      1 / (2 * Real.sqrt (Real.pi * lam)) * Real.sqrt (4 * r ^ 2 - 1 / (Real.pi * lam))

/-- Defining equation for `mhcLensArea`. -/
theorem mhcLensArea_def (lam r : ℝ) : mhcLensArea lam r =
    if r < 0 then 0 else if r < mhcThreshold lam then Real.pi * r ^ 2 else
      r ^ 2 * Real.arccos ((2 * Real.pi * lam * r ^ 2 - 1) / (2 * Real.pi * lam * r ^ 2)) +
        1 / (Real.pi * lam) * Real.arccos (1 / (2 * Real.sqrt (Real.pi * lam) * r)) -
        1 / (2 * Real.sqrt (Real.pi * lam)) * Real.sqrt (4 * r ^ 2 - 1 / (Real.pi * lam)) :=
  (rfl)

private lemma hasDerivAt_sin_sub_mul_cos (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sin y - y * Real.cos y) (x * Real.sin x) x :=
  ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))).congr_deriv
    (by dsimp; ring)

private lemma sin_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.sin u ≤ u := by
  simpa using (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by fun_prop)
    (fun x _ ↦ ((hasDerivAt_id x).sub (Real.hasDerivAt_sin x)).hasDerivWithinAt)
    (fun x _ ↦ sub_nonneg.mpr (Real.cos_le_one x))) self_mem_Ici hu hu

private lemma half_mul_le_sin_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 3) :
    t / 2 ≤ Real.sin t := by
  have hmono : MonotoneOn (fun x : ℝ ↦ Real.sin x - x / 2) (Icc 0 (Real.pi / 3)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (Real.pi / 3)) (by fun_prop)
      (fun x _ ↦ ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).div_const 2)).hasDerivWithinAt)
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hcos : 1 / 2 ≤ Real.cos x := Real.cos_pi_div_three ▸
      Real.strictAntiOn_cos.antitoneOn ⟨hx.1.le, hx.2.le.trans (by linarith [Real.pi_pos])⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx.2.le
    linarith
  simpa using hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨ht0, ht1⟩ ht0

private lemma sin_sub_mul_cos_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ Real.pi) :
    0 < Real.sin u - u * Real.cos u := by
  have hmono : StrictMonoOn (fun x : ℝ ↦ Real.sin x - x * Real.cos x) (Icc 0 Real.pi) :=
    strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x : ℝ ↦ x * Real.sin x) (convex_Icc 0 Real.pi)
      (by fun_prop) (fun x _ ↦ (hasDerivAt_sin_sub_mul_cos x).hasDerivWithinAt) fun x hx ↦ by
        rw [interior_Icc] at hx; exact mul_pos hx.1 (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2)
  simpa using hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu0.le, hu1⟩ hu0

private lemma sin_sub_mul_cos_le_cube {u : ℝ} (hu : 0 ≤ u) :
    Real.sin u - u * Real.cos u ≤ u ^ 3 / 3 := by
  have hmono : MonotoneOn (fun x : ℝ ↦ x ^ 3 / 3 - (Real.sin x - x * Real.cos x)) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x : ℝ ↦ x * (x - Real.sin x)) (convex_Ici 0)
      (by fun_prop) (fun x _ ↦ by
        have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x ^ 2) x :=
          ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by norm_num)
        exact ((h1.sub (hasDerivAt_sin_sub_mul_cos x)).congr_deriv (by ring)).hasDerivWithinAt)
      fun x hx ↦ by
        rw [interior_Ici] at hx
        exact mul_nonneg hx.le (sub_nonneg.mpr (sin_le_self_of_nonneg hx.le))
  simpa using hmono self_mem_Ici hu hu

private lemma lensRatio_le_pi {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ Real.pi / 2) :
    (Real.sin (2 * t) - 2 * t * Real.cos (2 * t)) / Real.sin t ^ 2 ≤ Real.pi := by
  let g : ℝ → ℝ := fun s ↦ (Real.sin (2 * s) - 2 * s * Real.cos (2 * s)) / Real.sin s ^ 2
  let g' : ℝ → ℝ :=
    fun s ↦ 2 * Real.sin s * Real.cos s * (2 * s - Real.sin (2 * s)) / (Real.sin s ^ 2) ^ 2
  have hsin_pos : ∀ s ∈ Ioc (0 : ℝ) (Real.pi / 2), 0 < Real.sin s := fun s hs ↦
    Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, Real.pi_pos])
  have hmono : MonotoneOn g (Ioc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Ioc 0 (Real.pi / 2))
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ pow_ne_zero 2 (hsin_pos s hs).ne')
      (fun s hs ↦ ?_) fun s hs ↦ ?_
    · rw [interior_Ioc] at hs
      have h2s : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
      have hnum : HasDerivAt (fun y : ℝ ↦ Real.sin (2 * y) - 2 * y * Real.cos (2 * y))
          (4 * s * Real.sin (2 * s)) s :=
        (((Real.hasDerivAt_sin (2 * s)).comp s h2s).sub
          (h2s.mul ((Real.hasDerivAt_cos (2 * s)).comp s h2s))).congr_deriv
          (by dsimp [Function.comp_def]; ring)
      have hden : HasDerivAt (fun y : ℝ ↦ Real.sin y ^ 2) (2 * Real.sin s * Real.cos s) s := by
        convert (Real.hasDerivAt_sin s).pow 2 using 1; norm_num
      refine ((hnum.div hden (pow_ne_zero 2 (hsin_pos s (Ioo_subset_Ioc_self hs)).ne')).congr_deriv
        ?_).hasDerivWithinAt
      dsimp [g']; rw [Real.sin_two_mul, Real.cos_two_mul']
      linear_combination 4 * s * Real.sin s * Real.cos s *
        (Real.sin_sq_add_cos_sq s) / (Real.sin s ^ 2) ^ 2
    · rw [interior_Ioc] at hs
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (hsin_pos s (Ioo_subset_Ioc_self hs)).le) (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [hs.1, Real.pi_pos], hs.2.le⟩))
        (sub_nonneg.mpr (sin_le_self_of_nonneg (by linarith [hs.1])))) (sq_nonneg _)
  exact (hmono ⟨ht0, ht1⟩ ⟨by positivity [Real.pi_pos], le_rfl⟩ ht1).trans_eq
    (by simp [g, show 2 * (Real.pi / 2) = Real.pi by ring])

private lemma mhcLensArea_trig_eq {lam r : ℝ} (hlam : 0 < lam) (hr : mhcThreshold lam ≤ r) :
    0 < Real.arcsin (1 / (2 * Real.sqrt (Real.pi * lam) * r)) ∧
      Real.arcsin (1 / (2 * Real.sqrt (Real.pi * lam) * r)) ≤ Real.pi / 2 ∧
      4 * Real.pi * lam * mhcLensArea lam r = 2 * Real.pi -
        (Real.sin (2 * Real.arcsin (1 / (2 * Real.sqrt (Real.pi * lam) * r))) -
          2 * Real.arcsin (1 / (2 * Real.sqrt (Real.pi * lam) * r)) *
            Real.cos (2 * Real.arcsin (1 / (2 * Real.sqrt (Real.pi * lam) * r)))) /
          Real.sin (Real.arcsin (1 / (2 * Real.sqrt (Real.pi * lam) * r))) ^ 2 := by
  set a := Real.sqrt (Real.pi * lam)
  have ha : 0 < a := Real.sqrt_pos.mpr (mul_pos Real.pi_pos hlam)
  have ha2 : a ^ 2 = Real.pi * lam := Real.sq_sqrt (mul_pos Real.pi_pos hlam).le
  set x := 2 * a * r
  have hx1 : 1 ≤ x := by
    rw [mhcThreshold_def] at hr
    have h1 : 2 * a * (1 / (2 * a)) = 1 := by field_simp [ha.ne']
    linarith [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 2 * a)]
  have hinv_pos : 0 < 1 / x := one_div_pos.mpr (by linarith)
  set t := Real.arcsin (1 / x)
  have ht0 : 0 < t := Real.arcsin_pos.mpr hinv_pos
  have ht1 : t ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsint : Real.sin t = 1 / x :=
    Real.sin_arcsin (by linarith) (div_le_one_of_le₀ hx1 (by linarith))
  have hsin_pos : 0 < Real.sin t := hsint.symm ▸ hinv_pos
  have hr_pos : 0 < r := lt_of_lt_of_le (by rw [mhcThreshold_def]; positivity) hr
  have hr_sin : r = 1 / (2 * a * Real.sin t) := by rw [hsint]; simp only [x]; field_simp
  have harccos1 : Real.arccos ((2 * Real.pi * lam * r ^ 2 - 1) / (2 * Real.pi * lam * r ^ 2)) =
      2 * t := by
    have h2 : 2 * Real.pi * lam * r ^ 2 = 1 / (2 * Real.sin t ^ 2) := by
      rw [show 2 * Real.pi * lam * r ^ 2 = 2 * a ^ 2 * r ^ 2 by rw [ha2]; ring, hr_sin]
      field_simp [ha.ne', hsin_pos.ne']
    have heq : (1 / (2 * Real.sin t ^ 2) - 1) / (1 / (2 * Real.sin t ^ 2)) = Real.cos (2 * t) := by
      rw [Real.cos_two_mul']; have := Real.sin_sq_add_cos_sq t; field_simp [hsin_pos.ne']; linarith
    rw [h2, heq, Real.arccos_cos (by linarith) (by linarith)]
  have hsqrt : Real.sqrt (4 * r ^ 2 - 1 / (Real.pi * lam)) = Real.cos t / (a * Real.sin t) := by
    have hsq : 4 * r ^ 2 - 1 / (Real.pi * lam) = (Real.cos t / (a * Real.sin t)) ^ 2 := by
      rw [div_pow, Real.cos_sq' t, hsint, ← ha2]
      simp only [x]; field_simp [ha.ne', hr_pos.ne']; ring
    rw [hsq, Real.sqrt_sq (div_nonneg (Real.cos_arcsin_nonneg _) (mul_nonneg ha.le hsin_pos.le))]
  have hmhc : mhcLensArea lam r = r ^ 2 * (2 * t) + 1 / a ^ 2 * (Real.pi / 2 - t) -
      1 / (2 * a) * (Real.cos t / (a * Real.sin t)) := by
    rw [mhcLensArea_def, ite_eq_right hr_pos.not_gt, ite_eq_right hr.not_gt, harccos1, hsqrt,
      ← ha2, Real.sqrt_sq ha.le]; simp only [t, x, a, Real.arccos_eq_pi_div_two_sub_arcsin]
  refine ⟨ht0, ht1, ?_⟩
  rw [show 4 * Real.pi * lam * mhcLensArea lam r = 4 * a ^ 2 * mhcLensArea lam r by
    rw [ha2]; ring, hmhc, hr_sin, Real.sin_two_mul t, Real.cos_two_mul' t]
  field_simp [ha.ne', hsin_pos.ne']; linear_combination -4 * t * Real.sin_sq_add_cos_sq t

/-- For `0 < lam`, `mhcLensArea lam` is continuous on `[0, ∞)`. -/
theorem continuousOn_mhcLensArea {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (mhcLensArea lam) (Ici 0) := by
  have hthr_pos : 0 < mhcThreshold lam := by rw [mhcThreshold_def]; positivity [Real.pi_pos, hlam]
  have hleft : ContinuousOn (mhcLensArea lam) (Icc 0 (mhcThreshold lam)) := by
    refine ContinuousOn.congr (by fun_prop : ContinuousOn (fun r : ℝ ↦ Real.pi * r ^ 2) _)
      fun r hr ↦ ?_
    rcases hr.2.eq_or_lt with rfl | hrlt
    · have ha := Real.sqrt_pos.mpr (mul_pos Real.pi_pos hlam)
      have harg : 1 / (2 * Real.sqrt (Real.pi * lam) * mhcThreshold lam) = 1 := by
        rw [mhcThreshold_def]; field_simp [ha.ne']
      have h4 := (mhcLensArea_trig_eq hlam le_rfl).2.2
      rw [harg, Real.arcsin_one, show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi,
        Real.cos_pi, Real.sin_pi_div_two] at h4
      have h4' : 4 * Real.pi * lam * (Real.pi * (mhcThreshold lam) ^ 2) = Real.pi := by
        rw [mhcThreshold_def]; field_simp [Real.pi_pos.ne', hlam.ne']
        nlinarith [Real.sq_sqrt (mul_pos Real.pi_pos hlam).le]
      exact mul_left_cancel₀ (by positivity) (by norm_num at h4; linarith :
        4 * Real.pi * lam * mhcLensArea lam (mhcThreshold lam) =
          4 * Real.pi * lam * (Real.pi * (mhcThreshold lam) ^ 2))
    · rw [mhcLensArea_def, ite_eq_right hr.1.not_gt, ite_eq_left hrlt]
  have hright : ContinuousOn (mhcLensArea lam) (Ici (mhcThreshold lam)) := by
    refine ContinuousOn.congr ?_ fun r hr ↦ by
      rw [mhcLensArea_def, ite_eq_right (hthr_pos.trans_le hr).not_gt, ite_eq_right hr.not_gt]
    exact (((by fun_prop : ContinuousOn (fun r : ℝ ↦ r ^ 2) _).mul
        (Real.continuous_arccos.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop)
          fun r hr ↦ by have := hthr_pos.trans_le hr; positivity [Real.pi_pos, hlam]))).add
      (continuousOn_const.mul (Real.continuous_arccos.comp_continuousOn
        (ContinuousOn.div continuousOn_const (by fun_prop) fun r hr ↦ by
          have := hthr_pos.trans_le hr; positivity [Real.pi_pos, hlam])))).sub
      (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn (by fun_prop)))
  rw [← Icc_union_Ici_eq_Ici hthr_pos.le]
  exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Ici

/-- For `0 < lam`, `mhcLensArea lam r` is nonnegative for all `r : ℝ`. -/
theorem mhcLensArea_nonneg {lam : ℝ} (hlam : 0 < lam) (r : ℝ) : 0 ≤ mhcLensArea lam r := by
  by_cases hr0 : r < 0
  · simp [mhcLensArea_def, hr0]
  · by_cases hr1 : r < mhcThreshold lam
    · simp only [mhcLensArea_def, ite_eq_right hr0, ite_eq_left hr1]; positivity [Real.pi_pos]
    · obtain ⟨ht0, ht1, heq⟩ := mhcLensArea_trig_eq hlam (not_lt.mp hr1)
      have hpos : 0 < 4 * Real.pi * lam * mhcLensArea lam r := by
        linarith [lensRatio_le_pi ht0 ht1, Real.pi_pos]
      exact (mul_pos_iff_of_pos_left (by positivity [Real.pi_pos, hlam])).mp hpos |>.le

/-- For `0 < lam`, `mhcLensArea lam r < 1 / (2 * lam)` for all `r : ℝ`. -/
theorem mhcLensArea_lt_half_inv {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    mhcLensArea lam r < 1 / (2 * lam) := by
  by_cases hr0 : r < 0
  · rw [mhcLensArea_def, ite_eq_left hr0]; positivity
  · by_cases hr1 : r < mhcThreshold lam
    · rw [mhcLensArea_def, ite_eq_right hr0, ite_eq_left hr1]
      have hthr2 : (mhcThreshold lam) ^ 2 = 1 / (4 * Real.pi * lam) := by
        rw [mhcThreshold_def, div_pow, mul_pow, Real.sq_sqrt (mul_pos Real.pi_pos hlam).le]; ring
      have h1 : Real.pi * r ^ 2 < 1 / (4 * lam) :=
        (mul_lt_mul_of_pos_left (hthr2 ▸ sq_lt_sq' (by linarith [not_lt.mp hr0, hr1]) hr1)
          Real.pi_pos).trans_eq (by field_simp [Real.pi_pos.ne', hlam.ne'])
      exact h1.trans (one_div_lt_one_div_of_lt (by positivity) (by linarith))
    · set t := Real.arcsin (1 / (2 * Real.sqrt (Real.pi * lam) * r))
      obtain ⟨ht0, ht1, heq⟩ := mhcLensArea_trig_eq hlam (not_lt.mp hr1)
      have hfrac : 0 < (Real.sin (2 * t) - 2 * t * Real.cos (2 * t)) / Real.sin t ^ 2 :=
        div_pos (sin_sub_mul_cos_pos (by linarith) (by linarith))
          (sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])))
      have h4lt : 4 * Real.pi * lam * mhcLensArea lam r < 4 * Real.pi * lam * (1 / (2 * lam)) := by
        rw [show 4 * Real.pi * lam * (1 / (2 * lam)) = 2 * Real.pi by
          field_simp [Real.pi_pos.ne', hlam.ne']; norm_num]; linarith
      exact lt_of_mul_lt_mul_left h4lt (by positivity)

/-- For `0 < lam`, `mhcLensArea lam r → 1 / (2 * lam)` as `r → +∞`. -/
theorem tendsto_mhcLensArea_atTop {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (mhcLensArea lam) atTop (𝓝 (1 / (2 * lam))) := by
  let tFn : ℝ → ℝ := fun r ↦ Real.arcsin (1 / (2 * Real.sqrt (Real.pi * lam) * r))
  have ht_lim : Tendsto tFn atTop (𝓝 0) := by
    have hinv : Tendsto (fun r ↦ 1 / (2 * Real.sqrt (Real.pi * lam) * r)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Tendsto.const_mul_atTop (by positivity) tendsto_id)
    simpa only [tFn, Function.comp_def, Real.arcsin_zero] using
      Real.continuous_arcsin.continuousAt.tendsto.comp hinv
  have hev_bnd : ∀ᶠ r in atTop,
      (0 : ℝ) ≤ (Real.sin (2 * tFn r) - 2 * tFn r * Real.cos (2 * tFn r)) / Real.sin (tFn r) ^ 2 ∧
      (Real.sin (2 * tFn r) - 2 * tFn r * Real.cos (2 * tFn r)) / Real.sin (tFn r) ^ 2 ≤
        32 / 3 * tFn r := by
    filter_upwards [Ici_mem_atTop (mhcThreshold lam),
      ht_lim.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 3))] with r hr1 ht1
    have ht0 := (mhcLensArea_trig_eq hlam hr1).1
    have hpos := sin_sub_mul_cos_pos (by linarith : 0 < 2 * tFn r) (by linarith [Real.pi_pos])
    have hsq : (tFn r / 2) ^ 2 ≤ Real.sin (tFn r) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (half_mul_le_sin_of_mem_Icc ht0.le ht1) 2
    exact ⟨div_nonneg hpos.le (sq_nonneg _), (div_le_div₀ (by positivity)
      (sin_sub_mul_cos_le_cube (by linarith)) (sq_pos_of_pos (by linarith)) hsq).trans_eq
      (by field_simp [ht0.ne']; ring)⟩
  have hratio : Tendsto (fun r ↦ (Real.sin (2 * tFn r) - 2 * tFn r * Real.cos (2 * tFn r)) /
      Real.sin (tFn r) ^ 2) atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa using (tendsto_const_nhds (x := (32 / 3 : ℝ))).mul ht_lim)
    (hev_bnd.mono fun _ h ↦ h.1) (hev_bnd.mono fun _ h ↦ h.2)
  have hev_eq : ∀ᶠ r in atTop, 2 * Real.pi - (Real.sin (2 * tFn r) - 2 * tFn r *
      Real.cos (2 * tFn r)) / Real.sin (tFn r) ^ 2 = 4 * Real.pi * lam * mhcLensArea lam r :=
    Filter.eventually_of_mem (Ici_mem_atTop (mhcThreshold lam)) fun r hr ↦
      (mhcLensArea_trig_eq hlam hr).2.2.symm
  have h4lim : Tendsto (fun r ↦ 4 * Real.pi * lam * mhcLensArea lam r) atTop (𝓝 (2 * Real.pi)) :=
    Tendsto.congr' hev_eq (by simpa using (tendsto_const_nhds (x := 2 * Real.pi)).sub hratio)
  simpa [show (2 * Real.pi) / (4 * Real.pi * lam) = 1 / (2 * lam) by
    field_simp [Real.pi_pos.ne', hlam.ne']; norm_num] using
      (h4lim.div_const (4 * Real.pi * lam)).congr fun r ↦ by field_simp [Real.pi_pos.ne', hlam.ne']

/-! ### MHC thinning probability, hazard integral, CDF, PDF, and PPP comparison -/

/-- Conditional thinning density $\xi(r) = \lambda / (1 - \lambda \, l(r))$ for the MHC type-II
contact distance distribution. -/
def mhcThinning (lam r : ℝ) : ℝ := lam / (1 - lam * mhcLensArea lam r)

/-- Defining equation for `mhcThinning`. -/
theorem mhcThinning_def (lam r : ℝ) :
    mhcThinning lam r = lam / (1 - lam * mhcLensArea lam r) := (rfl)

private lemma one_sub_lam_mhcLensArea_bounds {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    1 / 2 < 1 - lam * mhcLensArea lam r ∧ 1 - lam * mhcLensArea lam r ≤ 1 := by
  have hlt : lam * mhcLensArea lam r < 1 / 2 := by
    simpa [mul_one_div, mul_comm, hlam.ne'] using
      mul_lt_mul_of_pos_left (mhcLensArea_lt_half_inv hlam r) hlam
  exact ⟨by linarith, by linarith [mul_nonneg hlam.le (mhcLensArea_nonneg hlam r)]⟩

/-- For `0 < lam`, the MHC thinning probability satisfies `lam ≤ mhcThinning lam r` for all
`r : ℝ`. -/
theorem lam_le_mhcThinning {lam : ℝ} (hlam : 0 < lam) (r : ℝ) : lam ≤ mhcThinning lam r := by
  obtain ⟨hlow, hup⟩ := one_sub_lam_mhcLensArea_bounds hlam r
  rw [mhcThinning_def, le_div_iff₀ (by linarith)]
  exact mul_le_of_le_one_right hlam.le hup

/-- For `0 < lam`, the MHC thinning probability satisfies `mhcThinning lam r < 2 * lam` for all
`r : ℝ`. -/
theorem mhcThinning_lt_two_mul {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    mhcThinning lam r < 2 * lam := by
  obtain ⟨hlow, _⟩ := one_sub_lam_mhcLensArea_bounds hlam r
  rw [mhcThinning_def, div_lt_iff₀ (by linarith)]
  linarith [mul_lt_mul_of_pos_left hlow (by positivity : 0 < 2 * lam)]

/-- For `0 < lam`, `mhcThinning lam` is continuous on `[0, ∞)`. -/
theorem continuousOn_mhcThinning {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (mhcThinning lam) (Ici 0) :=
  ContinuousOn.div continuousOn_const
    (continuousOn_const.sub (continuousOn_const.mul (continuousOn_mhcLensArea hlam)))
    fun r _ ↦ by linarith [(one_sub_lam_mhcLensArea_bounds hlam r).1]

/-- Cumulative MHC hazard function $H_{\mathrm{MHC}}(R) = 2\pi \int_0^R r\,\xi(r)\,dr$. -/
def mhcIntegralHazard (lam R : ℝ) : ℝ :=
  2 * Real.pi * ∫ r in (0 : ℝ)..R, r * mhcThinning lam r

/-- Defining equation for `mhcIntegralHazard`. -/
theorem mhcIntegralHazard_def (lam R : ℝ) :
    mhcIntegralHazard lam R = 2 * Real.pi * ∫ r in (0 : ℝ)..R, r * mhcThinning lam r := (rfl)

/-- MHC contact distance cumulative distribution function
$F_{\mathrm{MHC}}(R) = 1 - \exp(-2\pi \int_0^R r\,\xi(r)\,dr)$ for $R \ge 0$, and $0$ for
$R < 0$. -/
def mhcContactCDF (lam R : ℝ) : ℝ :=
  if 0 ≤ R then 1 - Real.exp (-mhcIntegralHazard lam R) else 0

/-- Defining equation for `mhcContactCDF`. -/
theorem mhcContactCDF_def (lam R : ℝ) :
    mhcContactCDF lam R = if 0 ≤ R then 1 - Real.exp (-mhcIntegralHazard lam R) else 0 := (rfl)

/-- MHC contact distance probability density function
$f_{\mathrm{MHC}}(r) = 2\pi r\,\xi(r) \exp(-2\pi \int_0^r u\,\xi(u)\,du)$ for $r \ge 0$, and $0$
for $r < 0$. -/
def mhcContactPDF (lam r : ℝ) : ℝ := if 0 ≤ r then
  2 * Real.pi * r * mhcThinning lam r * Real.exp (-mhcIntegralHazard lam r) else 0

/-- Defining equation for `mhcContactPDF`. -/
theorem mhcContactPDF_def (lam r : ℝ) : mhcContactPDF lam r = if 0 ≤ r then
    2 * Real.pi * r * mhcThinning lam r * Real.exp (-mhcIntegralHazard lam r) else 0 := (rfl)

private lemma mhcContactPDF_nonneg {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    0 ≤ mhcContactPDF lam r := by
  by_cases hr : 0 ≤ r
  · rw [mhcContactPDF_def, ite_eq_left hr]
    positivity [Real.pi_pos, hr, hlam.le.trans (lam_le_mhcThinning hlam r)]
  · simp [mhcContactPDF_def, hr]

private lemma intervalIntegrable_mul_mhcThinning {lam : ℝ} (hlam : 0 < lam) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun u : ℝ ↦ u * mhcThinning lam u) volume a b :=
  ((continuousOn_id.mul (continuousOn_mhcThinning hlam)).mono fun _
    (hx : _ ∈ Icc (min a b) (max a b)) ↦ (le_min ha hb).trans hx.1).intervalIntegrable

private lemma ppp_hazard_le_mhcIntegralHazard {lam : ℝ} (hlam : 0 < lam) {r : ℝ} (hr : 0 ≤ r) :
    lam * Real.pi * r ^ 2 ≤ mhcIntegralHazard lam r := by
  have hmono := intervalIntegral.integral_mono_on hr
    ((continuous_id.mul continuous_const : Continuous fun u : ℝ ↦ u * lam).intervalIntegrable
      0 r) (intervalIntegrable_mul_mhcThinning hlam le_rfl hr) fun u hu ↦
        mul_le_mul_of_nonneg_left (lam_le_mhcThinning hlam u) hu.1
  simp only [Pi.mul_apply, id_eq, intervalIntegral.integral_mul_const, integral_id] at hmono
  rw [mhcIntegralHazard_def]
  linarith [mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 2 * Real.pi)]

private lemma mhcIntegralHazard_nonneg {lam : ℝ} (hlam : 0 < lam) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ mhcIntegralHazard lam R :=
  (by positivity : 0 ≤ lam * Real.pi * R ^ 2).trans (ppp_hazard_le_mhcIntegralHazard hlam hR)

private lemma mhcIntegralHazard_monoOn {lam : ℝ} (hlam : 0 < lam) :
    MonotoneOn (mhcIntegralHazard lam) (Ici 0) := fun r₁ hr₁ r₂ hr₂ hr ↦ by
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_mul_mhcThinning hlam le_rfl hr₁)
    (intervalIntegrable_mul_mhcThinning hlam hr₁ hr₂)
  have hnn : 0 ≤ ∫ r in r₁..r₂, r * mhcThinning lam r := intervalIntegral.integral_nonneg hr
    fun r hu ↦ mul_nonneg (hr₁.trans hu.1) (hlam.le.trans (lam_le_mhcThinning hlam r))
  rw [mhcIntegralHazard_def, mhcIntegralHazard_def]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma hasDerivAt_mhcIntegralHazard {lam : ℝ} (hlam : 0 < lam) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (mhcIntegralHazard lam) (2 * Real.pi * (r * mhcThinning lam r)) r := by
  have hg : ContinuousOn (fun u : ℝ ↦ u * mhcThinning lam u) (Ici 0) :=
    continuousOn_id.mul (continuousOn_mhcThinning hlam)
  exact (intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_mul_mhcThinning hlam
    le_rfl hr.le) ((hg.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi r hr)
    (hg.continuousAt (Ici_mem_nhds hr))).const_mul (2 * Real.pi)

private lemma continuousOn_mhcIntegralHazard {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (mhcIntegralHazard lam) (Ici 0) := fun R hR ↦ by
  rcases (mem_Ici.mp hR).eq_or_lt with rfl | hR_pos
  · have h0 : mhcIntegralHazard lam 0 = 0 := by simp [mhcIntegralHazard_def]
    have hup : ∀ᶠ s in 𝓝[≥] (0 : ℝ), mhcIntegralHazard lam s ≤ 2 * Real.pi * (lam * s ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
      have hle := intervalIntegral.integral_mono_on hs
        (intervalIntegrable_mul_mhcThinning hlam le_rfl hs)
        ((continuous_id.mul continuous_const : Continuous fun u : ℝ ↦ u * (2 * lam))
          |>.intervalIntegrable 0 s) fun u hu ↦
            mul_le_mul_of_nonneg_left (mhcThinning_lt_two_mul hlam u).le hu.1
      rw [mhcIntegralHazard_def]
      exact mul_le_mul_of_nonneg_left (hle.trans_eq
        (by simp [intervalIntegral.integral_mul_const, integral_id]; ring)) (by positivity)
    have hlow : ∀ᶠ s in 𝓝[≥] (0 : ℝ), 0 ≤ mhcIntegralHazard lam s :=
      eventually_nhdsWithin_of_forall fun _ h ↦ mhcIntegralHazard_nonneg hlam h
    simpa [ContinuousWithinAt, h0] using tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using ((by fun_prop : Continuous fun s : ℝ ↦
        2 * Real.pi * (lam * s ^ 2)).continuousWithinAt (s := Ici 0) (x := 0)).tendsto)
      hlow hup
  · exact (hasDerivAt_mhcIntegralHazard hlam hR_pos).continuousAt.continuousWithinAt

/-- On `(0, ∞)`, `mhcContactCDF lam` is differentiable with derivative `mhcContactPDF lam r`. -/
theorem hasDerivAt_mhcContactCDF {lam : ℝ} (hlam : 0 < lam) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (mhcContactCDF lam) (mhcContactPDF lam r) r := by
  have hcdf : HasDerivAt (fun R : ℝ ↦ 1 - Real.exp (-mhcIntegralHazard lam R))
      (2 * Real.pi * r * mhcThinning lam r * Real.exp (-mhcIntegralHazard lam r)) r :=
    ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_mhcIntegralHazard hlam hr).neg.exp).congr_deriv
      (by dsimp; ring)
  rw [mhcContactPDF_def, ite_eq_left hr.le]
  exact hcdf.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hr) fun R hR ↦ by
    rw [mhcContactCDF_def, ite_eq_left (mem_Ioi.mp hR).le])

/-- For `0 < lam`, `mhcContactCDF lam` is monotone on `ℝ`. -/
theorem mhcContactCDF_mono {lam : ℝ} (hlam : 0 < lam) : Monotone (mhcContactCDF lam) := by
  intro R₁ R₂ hR
  by_cases hR₂ : 0 ≤ R₂
  · by_cases hR₁ : 0 ≤ R₁
    · simp only [mhcContactCDF_def, ite_eq_left hR₁, ite_eq_left hR₂, sub_le_sub_iff_left,
        Real.exp_le_exp, neg_le_neg_iff]; exact mhcIntegralHazard_monoOn hlam hR₁ hR₂ hR
    · simp only [mhcContactCDF_def, ite_eq_right hR₁, ite_eq_left hR₂, sub_nonneg,
        Real.exp_le_one_iff]; linarith [mhcIntegralHazard_nonneg hlam hR₂]
  · simp [mhcContactCDF_def, show ¬0 ≤ R₁ from fun h ↦ hR₂ (h.trans hR), hR₂]

/-- First-order stochastic dominance: for `0 < lam` and every `r : ℝ`,
`pppContactCDF lam r ≤ mhcContactCDF lam r`. -/
theorem pppContactCDF_le_mhcContactCDF {lam : ℝ} (hlam : 0 < lam) (r : ℝ) :
    pppContactCDF lam r ≤ mhcContactCDF lam r := by
  by_cases hr : 0 ≤ r
  · rw [pppContactCDF_def, mhcContactCDF_def, ite_eq_left hr, ite_eq_left hr,
      sub_le_sub_iff_left, Real.exp_le_exp]; linarith [ppp_hazard_le_mhcIntegralHazard hlam hr]
  · simp [pppContactCDF_def, mhcContactCDF_def, hr]

/-- For `0 < lam`, `mhcContactCDF lam R → 1` as `R → +∞`. -/
theorem mhcContactCDF_tendsto_atTop {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (mhcContactCDF lam) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (pppContactCDF_tendsto_atTop hlam)
    tendsto_const_nhds (Eventually.of_forall (pppContactCDF_le_mhcContactCDF hlam))
    (Filter.eventually_of_mem (Ici_mem_atTop (0 : ℝ)) fun R hR ↦ by
      rw [mhcContactCDF_def, ite_eq_left (mem_Ici.mp hR)]
      linarith [Real.exp_pos (-mhcIntegralHazard lam R)])

/-- For `0 < lam`, `mhcContactPDF lam` integrates to `1` over `(0, ∞)`. -/
theorem integral_mhcContactPDF_eq_one {lam : ℝ} (hlam : 0 < lam) :
    ∫ r in Ioi (0 : ℝ), mhcContactPDF lam r = 1 := by
  have h1 : ContinuousWithinAt (fun R : ℝ ↦ 1 - Real.exp (-mhcIntegralHazard lam R)) (Ici 0) 0 :=
    continuousWithinAt_const.sub (Real.continuous_exp.continuousAt.comp_continuousWithinAt
      (continuousOn_mhcIntegralHazard hlam 0 self_mem_Ici).neg)
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg (h1.congr
    (fun R hR ↦ by rw [mhcContactCDF_def, ite_eq_left (mem_Ici.mp hR)])
    (by simp [mhcContactCDF_def, mhcIntegralHazard_def]))
    (fun r hr ↦ hasDerivAt_mhcContactCDF hlam hr) (fun r _ ↦ mhcContactPDF_nonneg hlam r)
    (mhcContactCDF_tendsto_atTop hlam)]
  simp [mhcContactCDF_def, mhcIntegralHazard_def]

/-! ### MHC fractional moments and Eq (23) fixed-limit underestimation erratum -/

private lemma mhcContactPDF_le_two_mul_pppContactPDF {lam : ℝ} (hlam : 0 < lam) {r : ℝ}
    (hr : 0 ≤ r) : mhcContactPDF lam r ≤ 2 * pppContactPDF lam r := by
  rw [mhcContactPDF_def, pppContactPDF_def, ite_eq_left hr, ite_eq_left hr]
  have hthin : mhcThinning lam r ≤ 2 * lam := (mhcThinning_lt_two_mul hlam r).le
  have hexp : Real.exp (-mhcIntegralHazard lam r) ≤ Real.exp (-lam * Real.pi * r ^ 2) :=
    Real.exp_le_exp.mpr (by linarith [ppp_hazard_le_mhcIntegralHazard hlam hr])
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul hthin hexp (Real.exp_pos _).le
    (by positivity)) (by positivity : 0 ≤ 2 * Real.pi * r)]

/-- For `0 < lam` and `-2 < α`, `r ↦ r ^ α * mhcContactPDF lam r` is integrable on `(0, ∞)`. -/
theorem integrableOn_rpow_mul_mhcContactPDF {lam α : ℝ} (hlam : 0 < lam) (hα : -2 < α) :
    IntegrableOn (fun r : ℝ ↦ r ^ α * mhcContactPDF lam r) (Ioi 0) := by
  have hici : ContinuousOn (fun r : ℝ ↦
      2 * Real.pi * r * mhcThinning lam r * Real.exp (-mhcIntegralHazard lam r)) (Ici 0) :=
    ((continuousOn_const.mul continuousOn_id).mul (continuousOn_mhcThinning hlam)).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_mhcIntegralHazard hlam).neg)
  have hpdf : ContinuousOn (mhcContactPDF lam) (Ioi 0) := (hici.mono Ioi_subset_Ici_self).congr
    fun r hr ↦ by rw [mhcContactPDF_def, ite_eq_left (mem_Ioi.mp hr).le]
  refine ((integrableOn_rpow_mul_pppContactPDF hlam hα).const_mul 2).mono'
    (((ContinuousOn.rpow continuousOn_id continuousOn_const fun r hr ↦
      Or.inl (mem_Ioi.mp hr).ne').mul hpdf).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hrp : 0 ≤ r := (mem_Ioi.mp hr).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hrp α)
    (mhcContactPDF_nonneg hlam r))]
  linarith [mul_le_mul_of_nonneg_left (mhcContactPDF_le_two_mul_pppContactPDF hlam hrp)
    (Real.rpow_nonneg hrp α)]

/-- Integral formula for the `α`-th moment of the MHC contact distance using the hazard
integral `∫ u in 0..r, u * mhcThinning lam u` up to the integration variable `r`. -/
theorem integral_rpow_mul_mhcContactPDF (lam α : ℝ) :
    ∫ r in Ioi (0 : ℝ), r ^ α * mhcContactPDF lam r =
      2 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ (α + 1) * mhcThinning lam r *
        Real.exp (-2 * Real.pi * ∫ u in (0 : ℝ)..r, u * mhcThinning lam u) := by
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [mhcContactPDF_def, ite_eq_left (mem_Ioi.mp hr).le, mhcIntegralHazard_def,
    Real.rpow_add (mem_Ioi.mp hr), Real.rpow_one]; ring_nf

/-- Finite-horizon hazard-integral moment expression where both the outer integral and the inner
exponential hazard integral share the same finite upper limit `R`. -/
def mhcLiteralEq23 (lam α R : ℝ) : ℝ :=
  2 * Real.pi * ∫ r in (0 : ℝ)..R, r ^ (α + 1) * mhcThinning lam r *
    Real.exp (-2 * Real.pi * ∫ u in (0 : ℝ)..R, u * mhcThinning lam u)

/-- Defining equation for `mhcLiteralEq23`. -/
theorem mhcLiteralEq23_def (lam α R : ℝ) : mhcLiteralEq23 lam α R = 2 * Real.pi *
    ∫ r in (0 : ℝ)..R, r ^ (α + 1) * mhcThinning lam r *
      Real.exp (-2 * Real.pi * ∫ u in (0 : ℝ)..R, u * mhcThinning lam u) := (rfl)

/-- For every `0 < lam`, `-2 < α`, and finite `0 ≤ R`, `mhcLiteralEq23 lam α R` strictly
underestimates the true MHC contact distance moment `∫ r in Ioi 0, r ^ α * mhcContactPDF lam r`. -/
theorem mhc_literal_eq23_lt_true_moment {lam α R : ℝ} (hlam : 0 < lam) (hα : -2 < α)
    (hR : 0 ≤ R) :
    mhcLiteralEq23 lam α R < ∫ r in Ioi (0 : ℝ), r ^ α * mhcContactPDF lam r := by
  have hint_full := integrableOn_rpow_mul_mhcContactPDF hlam hα
  have hint_ioc : IntegrableOn (fun r : ℝ ↦ r ^ α * mhcContactPDF lam r) (Ioc 0 R) :=
    hint_full.mono_set Ioc_subset_Ioi_self
  have hint_ioi := hint_full.mono_set (Ioi_subset_Ioi hR)
  let g : ℝ → ℝ := fun r ↦
    2 * Real.pi * (r ^ (α + 1) * mhcThinning lam r * Real.exp (-mhcIntegralHazard lam R))
  have hg_le : ∀ r ∈ Ioc (0 : ℝ) R, 0 ≤ g r ∧ g r ≤ r ^ α * mhcContactPDF lam r := fun r hr ↦ by
    have hthin := hlam.le.trans (lam_le_mhcThinning hlam r)
    have hexp := Real.exp_le_exp.mpr (neg_le_neg (mhcIntegralHazard_monoOn hlam hr.1.le hR hr.2))
    dsimp [g]; refine ⟨by positivity [Real.pi_pos, hr.1, hthin], ?_⟩
    rw [mhcContactPDF_def, ite_eq_left hr.1.le, Real.rpow_add hr.1, Real.rpow_one]
    linarith [mul_le_mul_of_nonneg_left hexp (by positivity [Real.pi_pos, hr.1, hthin] :
      0 ≤ 2 * Real.pi * r ^ α * r * mhcThinning lam r)]
  have hint_g : IntegrableOn g (Ioc 0 R) := by
    refine hint_ioc.mono' ((ContinuousOn.mul continuousOn_const <| ContinuousOn.mul
      ((ContinuousOn.rpow continuousOn_id continuousOn_const fun r hr ↦
        Or.inl (mem_Ioc.mp hr).1.ne').mul ((continuousOn_mhcThinning hlam).mono fun r hr ↦
        (mem_Ioc.mp hr).1.le)) continuousOn_const).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_le r hr).1]; exact (hg_le r hr).2
  have heq_lit : mhcLiteralEq23 lam α R = ∫ r in Ioc 0 R, g r := by
    rw [mhcLiteralEq23_def, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hR]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by
      dsimp [g]; rw [mhcIntegralHazard_def]; ring_nf
  have htail_pos : 0 < ∫ r in Ioi R, r ^ α * mhcContactPDF lam r := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem
      measurableSet_Ioi fun r hr ↦ mul_nonneg (Real.rpow_nonneg
        (hR.trans_lt (mem_Ioi.mp hr)).le α) (mhcContactPDF_nonneg hlam r)) hint_ioi]
    refine lt_of_lt_of_le (by simp) (measure_mono fun r hr ↦ ⟨?_, hr⟩)
    have hrp : 0 < r := hR.trans_lt (mem_Ioi.mp hr)
    rw [Function.mem_support, mhcContactPDF_def, ite_eq_left hrp.le]
    positivity [Real.pi_pos, hrp, hlam.trans_le (lam_le_mhcThinning hlam r)]
  linarith [MeasureTheory.setIntegral_mono_on hint_g hint_ioc measurableSet_Ioc
    fun r hr ↦ (hg_le r hr).2, (MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi hint_ioc hint_ioi).symm.trans (by rw [Set.Ioc_union_Ioi_eq_Ioi hR])]

/-- For `0 < lam` and every `0 ≤ r`, the MHC lens overlap area is bounded above by the full
disk area `Real.pi * r ^ 2`. -/
theorem mhcLensArea_le_pi_mul_sq {lam r : ℝ} (hlam : 0 < lam) (hr : 0 ≤ r) :
    mhcLensArea lam r ≤ Real.pi * r ^ 2 := by
  by_cases hr1 : r < mhcThreshold lam
  · rw [mhcLensArea_def, ite_eq_right hr.not_gt, ite_eq_left hr1]
  · set a := Real.sqrt (Real.pi * lam)
    have ha : 0 < a := Real.sqrt_pos.mpr (mul_pos Real.pi_pos hlam)
    have ha2 : a ^ 2 = Real.pi * lam := Real.sq_sqrt (mul_pos Real.pi_pos hlam).le
    set t := Real.arcsin (1 / (2 * a * r))
    obtain ⟨ht0, ht1, heq⟩ := mhcLensArea_trig_eq hlam (not_lt.mp hr1)
    have hx1 : 1 ≤ 2 * a * r := by
      have hthr := not_lt.mp hr1
      rw [mhcThreshold_def] at hthr
      have h1 : 2 * a * (1 / (2 * a)) = 1 := by field_simp [ha.ne']
      linarith [mul_le_mul_of_nonneg_left hthr (by positivity : 0 ≤ 2 * a)]
    have hsint : Real.sin t = 1 / (2 * a * r) := by
      have hpos : 0 < 1 / (2 * a * r) := one_div_pos.mpr (by positivity)
      exact Real.sin_arcsin (by linarith) (div_le_one_of_le₀ hx1 (by positivity))
    have hsin_pos : 0 < Real.sin t := hsint.symm ▸ one_div_pos.mpr (by positivity)
    have hpi_r : 4 * Real.pi * lam * (Real.pi * r ^ 2) = Real.pi / Real.sin t ^ 2 := by
      rw [show 4 * Real.pi * lam * (Real.pi * r ^ 2) = Real.pi * (2 * a * r) ^ 2 by
        rw [mul_pow, mul_pow, ha2]; ring, hsint]
      field_simp [hsin_pos.ne']
    have hdiff_nn : 0 ≤ Real.pi / Real.sin t ^ 2 -
        (2 * Real.pi - (Real.sin (2 * t) - 2 * t * Real.cos (2 * t)) / Real.sin t ^ 2) := by
      have hu : 0 ≤ Real.pi - 2 * t ∧ Real.pi - 2 * t ≤ Real.pi :=
        ⟨by linarith, by linarith⟩
      have hu_sin : 0 ≤ Real.sin (Real.pi - 2 * t) - (Real.pi - 2 * t) *
          Real.cos (Real.pi - 2 * t) := by
        rcases hu.1.eq_or_lt with heq0 | hpos
        · rw [← heq0, Real.sin_zero, zero_mul, sub_zero]
        · exact (sin_sub_mul_cos_pos hpos hu.2).le
      rw [Real.sin_pi_sub, Real.cos_pi_sub] at hu_sin
      have hcos2 : 1 - 2 * Real.sin t ^ 2 = Real.cos (2 * t) := by
        rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq t]
      have hnum : 0 ≤ Real.pi - 2 * Real.pi * Real.sin t ^ 2 + Real.sin (2 * t) -
          2 * t * Real.cos (2 * t) := by
        have hstep : Real.pi - 2 * Real.pi * Real.sin t ^ 2 = Real.pi * Real.cos (2 * t) := by
          rw [← hcos2]; ring
        linarith
      rw [show Real.pi / Real.sin t ^ 2 -
          (2 * Real.pi - (Real.sin (2 * t) - 2 * t * Real.cos (2 * t)) / Real.sin t ^ 2) =
          (Real.pi - 2 * Real.pi * Real.sin t ^ 2 + Real.sin (2 * t) -
            2 * t * Real.cos (2 * t)) / Real.sin t ^ 2 by
          field_simp [hsin_pos.ne']; ring]
      exact div_nonneg hnum (sq_nonneg _)
    have h4le : 4 * Real.pi * lam * mhcLensArea lam r ≤ 4 * Real.pi * lam * (Real.pi * r ^ 2) := by
      linarith
    exact le_of_mul_le_mul_left h4le (by positivity)

/-- Intensity monotonicity of the PPP contact distance CDF: for `lam₁ ≤ lam₂` and every `r : ℝ`,
`pppContactCDF lam₁ r ≤ pppContactCDF lam₂ r`. -/
theorem pppContactCDF_mono_lam {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) (r : ℝ) :
    pppContactCDF lam₁ r ≤ pppContactCDF lam₂ r := by
  by_cases hr : 0 ≤ r
  · simp only [pppContactCDF_def, ite_eq_left hr, sub_le_sub_iff_left, Real.exp_le_exp]
    have hpi_r : 0 ≤ Real.pi * r ^ 2 := mul_nonneg Real.pi_pos.le (sq_nonneg r)
    nlinarith
  · simp [pppContactCDF_def, hr]

/-- Strict intensity anti-monotonicity of PPP fractional moments: for `0 < lam₁ < lam₂` and
`0 < α`,
`∫ r in Ioi 0, r ^ α * pppContactPDF lam₂ r < ∫ r in Ioi 0, r ^ α * pppContactPDF lam₁ r`. -/
theorem ppp_moment_strictAnti_lam {lam₁ lam₂ α : ℝ} (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam₂)
    (hα : 0 < α) :
    ∫ r in Ioi (0 : ℝ), r ^ α * pppContactPDF lam₂ r <
      ∫ r in Ioi (0 : ℝ), r ^ α * pppContactPDF lam₁ r := by
  rw [integral_rpow_mul_pppContactPDF hlam₁ (by linarith),
    integral_rpow_mul_pppContactPDF (hlam₁.trans hlam) (by linarith)]
  exact div_lt_div_of_pos_left (Real.Gamma_pos_of_pos (by linarith))
    (Real.rpow_pos_of_pos (mul_pos Real.pi_pos hlam₁) _)
    (Real.rpow_lt_rpow (mul_pos Real.pi_pos hlam₁).le (by nlinarith [Real.pi_pos]) (by linarith))

private lemma mhcLensArea_scaling {lam : ℝ} (hlam : 0 < lam) {r : ℝ} (hr : 0 ≤ r) :
    mhcLensArea lam r = lam⁻¹ * mhcLensArea 1 (Real.sqrt lam * r) := by
  set s := Real.sqrt lam
  have hs : 0 < s := Real.sqrt_pos.mpr hlam
  have hs2 : s ^ 2 = lam := Real.sq_sqrt hlam.le
  have hsqrt_lam : Real.sqrt (Real.pi * lam) = Real.sqrt (Real.pi * 1) * s := by
    rw [mul_one, Real.sqrt_mul Real.pi_pos.le lam]
  have hthr : mhcThreshold 1 = s * mhcThreshold lam := by
    rw [mhcThreshold_def, mhcThreshold_def, hsqrt_lam]; field_simp [hs.ne',
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos one_pos)).ne']
  have hsr0 : 0 ≤ s * r := mul_nonneg hs.le hr
  by_cases h1 : r < mhcThreshold lam
  · have hs1 : s * r < mhcThreshold 1 := hthr ▸ mul_lt_mul_of_pos_left h1 hs
    rw [mhcLensArea_def, mhcLensArea_def, ite_eq_right hr.not_gt, ite_eq_right hsr0.not_gt,
      ite_eq_left h1, ite_eq_left hs1, mul_pow, hs2]
    field_simp [hlam.ne']
  · have hs1 : mhcThreshold 1 ≤ s * r := hthr ▸ mul_le_mul_of_nonneg_left (not_lt.mp h1) hs.le
    rw [mhcLensArea_def, mhcLensArea_def, ite_eq_right hr.not_gt, ite_eq_right hsr0.not_gt,
      ite_eq_right h1, ite_eq_right hs1.not_gt]
    have hlamr : lam * r ^ 2 = (s * r) ^ 2 := by rw [mul_pow, hs2]
    have hsqrt_rad : Real.sqrt (4 * (s * r) ^ 2 - 1 / (Real.pi * 1)) =
        s * Real.sqrt (4 * r ^ 2 - 1 / (Real.pi * lam)) := by
      rw [← Real.sqrt_sq hs.le, ← Real.sqrt_mul (sq_nonneg s)]
      congr 1
      rw [mul_pow, hs2]
      field_simp [Real.pi_pos.ne', hlam.ne']
      rw [Real.sq_sqrt hlam.le]
      ring
    have ht1 : lam⁻¹ * (s * r) ^ 2 = r ^ 2 := by
      rw [mul_pow, hs2, inv_mul_cancel_left₀ hlam.ne']
    have ht2 : lam⁻¹ * (1 / (Real.pi * 1)) = 1 / (Real.pi * lam) := by
      field_simp [Real.pi_pos.ne', hlam.ne']
    have ht3 : lam⁻¹ * (1 / (2 * Real.sqrt (Real.pi * 1)) * s) =
        1 / (2 * Real.sqrt (Real.pi * lam)) := by
      rw [hsqrt_lam, ← hs2]
      field_simp [hs.ne', (Real.sqrt_pos.mpr (mul_pos Real.pi_pos one_pos)).ne']
    rw [show 2 * Real.pi * lam * r ^ 2 = 2 * Real.pi * 1 * (s * r) ^ 2 by
        rw [mul_assoc (2 * Real.pi), hlamr]; ring,
      show 2 * Real.sqrt (Real.pi * lam) * r = 2 * Real.sqrt (Real.pi * 1) * (s * r) by
        rw [hsqrt_lam]; ring,
      hsqrt_rad]
    set A := Real.arccos ((2 * Real.pi * 1 * (s * r) ^ 2 - 1) / (2 * Real.pi * 1 * (s * r) ^ 2))
    set B := Real.arccos (1 / (2 * Real.sqrt (Real.pi * 1) * (s * r)))
    set C := Real.sqrt (4 * r ^ 2 - 1 / (Real.pi * lam))
    calc r ^ 2 * A + 1 / (Real.pi * lam) * B - 1 / (2 * Real.sqrt (Real.pi * lam)) * C
        = (lam⁻¹ * (s * r) ^ 2) * A + (lam⁻¹ * (1 / (Real.pi * 1))) * B -
            (lam⁻¹ * (1 / (2 * Real.sqrt (Real.pi * 1)) * s)) * C := by rw [ht1, ht2, ht3]
      _ = lam⁻¹ * ((s * r) ^ 2 * A + 1 / (Real.pi * 1) * B -
            1 / (2 * Real.sqrt (Real.pi * 1)) * (s * C)) := by ring

private lemma mhcThinning_scaling {lam : ℝ} (hlam : 0 < lam) {r : ℝ} (hr : 0 ≤ r) :
    mhcThinning lam r = lam * mhcThinning 1 (Real.sqrt lam * r) := by
  rw [mhcThinning_def, mhcThinning_def, mhcLensArea_scaling hlam hr, one_mul, mul_div_assoc',
    mul_inv_cancel_left₀ hlam.ne', mul_one]

private lemma mhcIntegralHazard_scaling {lam : ℝ} (hlam : 0 < lam) {R : ℝ} (hR : 0 ≤ R) :
    mhcIntegralHazard lam R = mhcIntegralHazard 1 (Real.sqrt lam * R) := by
  set s := Real.sqrt lam
  have hs : 0 < s := Real.sqrt_pos.mpr hlam
  have hs2 : s ^ 2 = lam := Real.sq_sqrt hlam.le
  rw [mhcIntegralHazard_def, mhcIntegralHazard_def]
  have hcongr : ∫ r in (0 : ℝ)..R, r * mhcThinning lam r =
      ∫ r in (0 : ℝ)..R, s * ((s * r) * mhcThinning 1 (s * r)) := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hR] at hr
    rw [mhcThinning_scaling hlam hr.1]
    calc r * (lam * mhcThinning 1 (s * r)) = (s ^ 2 * r) * mhcThinning 1 (s * r) := by
          rw [hs2]; ring
      _ = s * ((s * r) * mhcThinning 1 (s * r)) := by ring
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ u * mhcThinning 1 u) hs.ne',
    mul_zero, smul_eq_mul, mul_inv_cancel_left₀ hs.ne']

private lemma mhcContactCDF_scaling {lam : ℝ} (hlam : 0 < lam) {r : ℝ} (hr : 0 ≤ r) :
    mhcContactCDF lam r = mhcContactCDF 1 (Real.sqrt lam * r) := by
  rw [mhcContactCDF_def, mhcContactCDF_def, ite_eq_left hr,
    ite_eq_left (mul_nonneg (Real.sqrt_nonneg _) hr), mhcIntegralHazard_scaling hlam hr]

/-- Intensity monotonicity of the MHC contact distance CDF: for `0 < lam₁ ≤ lam₂` and every
`r : ℝ`, `mhcContactCDF lam₁ r ≤ mhcContactCDF lam₂ r`. -/
theorem mhcContactCDF_mono_lam {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂) (r : ℝ) :
    mhcContactCDF lam₁ r ≤ mhcContactCDF lam₂ r := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [mhcContactCDF_def, mhcContactCDF_def, ite_eq_right hr.not_ge, ite_eq_right hr.not_ge]
  · have hlam₂ : 0 < lam₂ := hlam₁.trans_le hlam
    rw [mhcContactCDF_scaling hlam₁ hr, mhcContactCDF_scaling hlam₂ hr]
    exact (mhcContactCDF_mono one_pos)
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlam) hr)

private lemma mhcContactPDF_scaling {lam : ℝ} (hlam : 0 < lam) {r : ℝ} (hr : 0 ≤ r) :
    mhcContactPDF lam r = Real.sqrt lam * mhcContactPDF 1 (Real.sqrt lam * r) := by
  set s := Real.sqrt lam
  have hs2 : s ^ 2 = lam := Real.sq_sqrt hlam.le
  rw [mhcContactPDF_def, mhcContactPDF_def, ite_eq_left hr,
    ite_eq_left (mul_nonneg (Real.sqrt_nonneg _) hr), mhcThinning_scaling hlam hr,
    mhcIntegralHazard_scaling hlam hr]
  calc 2 * Real.pi * r * (lam * mhcThinning 1 (s * r)) *
        Real.exp (-mhcIntegralHazard 1 (s * r))
      = s * (2 * Real.pi * (s * r) * mhcThinning 1 (s * r) *
          Real.exp (-mhcIntegralHazard 1 (s * r))) := by
        calc _ = 2 * Real.pi * (s ^ 2 * r) * mhcThinning 1 (s * r) *
              Real.exp (-mhcIntegralHazard 1 (s * r)) := by rw [hs2]; ring
          _ = _ := by ring

/-- Exact scaling law for MHC contact-distance moments: for `0 < lam`,
`∫ r in Ioi 0, r ^ α * mhcContactPDF lam r` equals
`lam ^ (-(α / 2)) * ∫ u in Ioi 0, u ^ α * mhcContactPDF 1 u`. -/
theorem integral_rpow_mul_mhcContactPDF_scaling {lam : ℝ} (hlam : 0 < lam) (α : ℝ) :
    ∫ r in Ioi (0 : ℝ), r ^ α * mhcContactPDF lam r =
      lam ^ (-(α / 2)) * ∫ u in Ioi (0 : ℝ), u ^ α * mhcContactPDF 1 u := by
  set s := Real.sqrt lam
  have hs : 0 < s := Real.sqrt_pos.mpr hlam
  have hcongr : ∫ r in Ioi (0 : ℝ), r ^ α * mhcContactPDF lam r =
      ∫ r in Ioi (0 : ℝ), (s ^ (-α) * s) * ((s * r) ^ α * mhcContactPDF 1 (s * r)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : 0 < r := mem_Ioi.mp hr
    rw [mhcContactPDF_scaling hlam hr0.le, Real.mul_rpow hs.le hr0.le]
    have hpow : s ^ (-α) * s ^ α = 1 := by
      rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]
    calc r ^ α * (s * mhcContactPDF 1 (s * r))
        = (s ^ (-α) * s ^ α) * r ^ α * s * mhcContactPDF 1 (s * r) := by rw [hpow, one_mul]; ring
      _ = _ := by ring
  rw [hcongr, integral_const_mul,
    integral_comp_mul_left_Ioi (fun u : ℝ ↦ u ^ α * mhcContactPDF 1 u) 0 hs,
    mul_zero, smul_eq_mul]
  have hs_pow : s ^ (-α) = lam ^ (-(α / 2)) := by
    dsimp only [s]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam.le]; congr 1; ring
  have hinv : (s ^ (-α) * s) * s⁻¹ = lam ^ (-(α / 2)) := by
    rw [mul_assoc, mul_inv_cancel₀ hs.ne', mul_one, hs_pow]
  rw [← mul_assoc, hinv]

/-- Strict intensity anti-monotonicity of MHC fractional moments: for `0 < lam₁ < lam₂` and
`0 < α`,
`∫ r in Ioi 0, r ^ α * mhcContactPDF lam₂ r < ∫ r in Ioi 0, r ^ α * mhcContactPDF lam₁ r`. -/
theorem mhc_moment_strictAnti_lam {lam₁ lam₂ α : ℝ} (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam₂)
    (hα : 0 < α) :
    ∫ r in Ioi (0 : ℝ), r ^ α * mhcContactPDF lam₂ r <
      ∫ r in Ioi (0 : ℝ), r ^ α * mhcContactPDF lam₁ r := by
  have hlam₂ := hlam₁.trans hlam
  rw [integral_rpow_mul_mhcContactPDF_scaling hlam₁ α,
    integral_rpow_mul_mhcContactPDF_scaling hlam₂ α]
  have hpos1 : 0 < ∫ u in Ioi (0 : ℝ), u ^ α * mhcContactPDF 1 u := by
    have hint1 := integrableOn_rpow_mul_mhcContactPDF one_pos (by linarith : -2 < α)
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi
      fun u hu ↦ mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp hu).le α)
        (mhcContactPDF_nonneg one_pos u)) hint1]
    refine lt_of_lt_of_le (by simp) (measure_mono fun u hu ↦ ⟨?_, hu⟩)
    have hu0 : 0 < u := mem_Ioi.mp hu
    rw [Function.mem_support, mhcContactPDF_def, ite_eq_left hu0.le]
    positivity [Real.pi_pos, hu0, one_pos.trans_le (lam_le_mhcThinning one_pos u)]
  have hpow : lam₂ ^ (-(α / 2)) < lam₁ ^ (-(α / 2)) := by
    rw [Real.rpow_neg hlam₁.le, Real.rpow_neg hlam₂.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hlam₁ _)
      (Real.rpow_lt_rpow hlam₁.le hlam (by linarith))
  exact mul_lt_mul_of_pos_right hpow hpos1

end

end

end Papers.arxiv_2106_06008
