module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard H. Yang, Ahmed Arafa, Tony Q. S.
   Quek, H. Vincent Poor, "Spatiotemporal Analysis for Age of Information in Random Access
   Networks under Last-Come First-Serve with Replacement Protocol", arXiv:2109.08825 (v1),
   https://arxiv.org/abs/2109.08825. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import PaperLib.Probability.StochasticGeometry.PlanarShotNoise
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2109_08825.Defs
public import TauCeti.Probability.Distributions.Beta.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Basic
import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Network Average AoI and Limiting-Regime Insights (Section III.C.1)

This module formalizes Section III.C.1 (`AoI_RAN_TWC_v3.tex`, lines 452–530, eqs. (18)–(27)) of
`arXiv:2109.08825v1` (Yang, Arafa, Quek, Poor): network-level average AoI deconditioning,
limiting-regime insights, and favorable-system optimization. (Peak AoI outage analysis for
Theorem 3 / eqs. (28)–(32) lives in `Papers.arxiv_2109_08825.PeakAoIOutage`.) All proofs rely
solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

* **Theorem 2 (`thm:AoI_LCFS`, eqs. (18)–(19))**: requires `Integrable (fun t ↦ 1 / (p * t)) F`
  (`1 < a` for `betaMeasure a b`, shown necessary and sufficient in
  `integrable_one_div_mul_betaMeasure_iff`), reflecting the source footnote at line 454.

## Main declarations

* `networkAvgAoIOfLaw`, `integral_condAvgAoIFormula_eq_networkAvgAoIOfLaw`,
  `networkAvgAoIOfLaw_betaMeasure`: network average AoI deconditioning and Beta specialization.
* `noiseLimitedAvgAoI`, `strictAntiOn_noiseLimitedAvgAoI`: noise-limited AoI monotonicity.
* `spatialInterfIntegral`, `favorableAvgAoILowerBound`, `xi_le_bufferActiveProb`,
  `inv_mul_integral_le_integral_inv_mul`, `integral_favProduct_ppp`,
  `favorableAvgAoILowerBound_le_integral_condAvgAoIFormula`,
  `exists_favorableAvgAoILowerBound_nonvacuous_witness`: favorable-system dominance, Jensen,
  spatial interference evaluation, Poisson PGFL lower bound, and non-vacuity witness.
* `aoiDensityThreshold`, `strictAntiOn_favorableAvgAoILowerBound_of_le_threshold`,
  `not_antitoneOn_favorableAvgAoILowerBound_of_threshold_lt`, `approxOptimalAccessProb`,
  `approxOptimalAccessProb_unique_min`: critical density threshold and access optimization.

## Source correspondence

* `AoI_RAN_TWC_v3.tex`:
  - Section III.C.1, Theorem 2 (`thm:AoI_LCFS`, lines 452–468, eqs. (18)–(19)).
  - Section III.C.1, Remark 1 (lines 473–482, eqs. (20)–(21)).
  - Section III.C.1, favorable system (lines 485–499, eqs. (22)–(23)).
  - Section III.C.1, Remark 2 (lines 501–516, eqs. (24)–(25)).
  - Section III.C.1, Remark 3 (lines 518–529, eqs. (26)–(27)).
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08825

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### Network average AoI deconditioning and Beta-law formula -/

/-- Network average AoI obtained by deconditioning the conditional Geo/Geo/1/2 LCFS-R average
AoI formula against the probability distribution `F` of the conditional transmission success
probability. -/
def networkAvgAoIOfLaw (xi p : ℝ) (F : Measure ℝ) : ℝ :=
  1 / xi + ∫ t, 1 / (p * t) ∂F - 1

/-- Defining equation for `networkAvgAoIOfLaw`. -/
theorem networkAvgAoIOfLaw_def (xi p : ℝ) (F : Measure ℝ) :
    networkAvgAoIOfLaw xi p F = 1 / xi + ∫ t, 1 / (p * t) ∂F - 1 := (rfl)

/-- Applied formula for `networkAvgAoIOfLaw`. -/
@[simp]
theorem networkAvgAoIOfLaw_apply (xi p : ℝ) (F : Measure ℝ) :
    networkAvgAoIOfLaw xi p F = 1 / xi + ∫ t, 1 / (p * t) ∂F - 1 := (rfl)

/-- When `F` is concentrated on `(0, 1)`, the deconditioning integral in `networkAvgAoIOfLaw`
restricts to `Set.Ioo 0 1`. -/
theorem networkAvgAoIOfLaw_eq_setIntegral_Ioo {xi p : ℝ} {F : Measure ℝ}
    (hF : ∀ᵐ t ∂F, t ∈ Set.Ioo (0 : ℝ) 1) :
    networkAvgAoIOfLaw xi p F = 1 / xi + ∫ t in Set.Ioo (0 : ℝ) 1, 1 / (p * t) ∂F - 1 := by
  rw [networkAvgAoIOfLaw_def, Measure.restrict_eq_self_of_ae_mem hF]

private lemma integrable_one_div_mul_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {mu0 : Ω → ℝ} {F : Measure ℝ} (hF : HasLaw mu0 F P) {p : ℝ}
    (hint : Integrable (fun t : ℝ ↦ 1 / (p * t)) F) :
    Integrable (fun ω ↦ 1 / (p * mu0 ω)) P := by
  rw [← hF.map_eq] at hint
  exact (integrable_map_measure hint.aestronglyMeasurable hF.aemeasurable).mp hint

/-- Integrability of `ω ↦ condAvgAoIFormula xi p (mu0 ω)` when `mu0` has law `F` under a
probability measure `P` and `t ↦ 1 / (p * t)` is `F`-integrable. -/
theorem integrable_condAvgAoIFormula {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {mu0 : Ω → ℝ} {F : Measure ℝ} (hF : HasLaw mu0 F P)
    {xi p : ℝ} (hint : Integrable (fun t : ℝ ↦ 1 / (p * t)) F) :
    Integrable (fun ω ↦ condAvgAoIFormula xi p (mu0 ω)) P := by
  rw [show (fun ω ↦ condAvgAoIFormula xi p (mu0 ω)) =
    fun ω ↦ (1 / xi - 1) + 1 / (p * mu0 ω) by ext ω; simp only [condAvgAoIFormula_apply]; ring]
  exact (integrable_const (1 / xi - 1)).add (integrable_one_div_mul_of_hasLaw hF hint)

/-- Deconditioning identity for the network average AoI: if `mu0` has law `F` under a
probability measure `P` and `t ↦ 1 / (p * t)` is `F`-integrable, then the expected conditional
average AoI equals `networkAvgAoIOfLaw xi p F`. -/
theorem integral_condAvgAoIFormula_eq_networkAvgAoIOfLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {mu0 : Ω → ℝ} {F : Measure ℝ}
    (hF : HasLaw mu0 F P) {xi p : ℝ} (hint : Integrable (fun t : ℝ ↦ 1 / (p * t)) F) :
    ∫ ω, condAvgAoIFormula xi p (mu0 ω) ∂P = networkAvgAoIOfLaw xi p F := by
  have hcomp : ∫ ω, 1 / (p * mu0 ω) ∂P = ∫ t, 1 / (p * t) ∂F := by
    simpa [Function.comp_def] using hF.integral_comp hint.aestronglyMeasurable
  rw [show (fun ω ↦ condAvgAoIFormula xi p (mu0 ω)) =
      fun ω ↦ (1 / xi - 1) + 1 / (p * mu0 ω) by ext ω; simp only [condAvgAoIFormula_apply]; ring,
    integral_add (integrable_const _) (integrable_one_div_mul_of_hasLaw hF hint),
    integral_const, probReal_univ, one_smul, hcomp, networkAvgAoIOfLaw_def]; ring

private lemma one_div_mul_ae_eq_rpow_betaMeasure (a b p : ℝ) :
    (fun t : ℝ ↦ 1 / (p * t)) =ᵐ[betaMeasure a b]
      fun t : ℝ ↦ p⁻¹ * (t ^ (-1 : ℝ) * (1 - t) ^ (0 : ℝ)) := by
  filter_upwards [ae_mem_Ioo_betaMeasure a b] with t _
  rw [Real.rpow_zero, mul_one, Real.rpow_neg_one, one_div, mul_inv]

/-- Integrability of `t ↦ 1 / (p * t)` under `betaMeasure a b` (`0 < a`, `0 < b`, `p ≠ 0`)
holds if and only if `1 < a`. -/
theorem integrable_one_div_mul_betaMeasure_iff {a b p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp : p ≠ 0) :
    Integrable (fun t : ℝ ↦ 1 / (p * t)) (betaMeasure a b) ↔ 1 < a := by
  rw [integrable_congr (one_div_mul_ae_eq_rpow_betaMeasure a b p),
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (inv_ne_zero hp)),
    integrable_rpow_mul_one_sub_rpow_betaMeasure_iff ha hb]
  exact ⟨fun ⟨h1, _⟩ ↦ by linarith, fun h1 ↦ ⟨by linarith, by linarith⟩⟩

/-- For `1 < a`, `0 < b`, and `0 < p`, `t ↦ 1 / (p * t)` is integrable under `betaMeasure a b`.
-/
theorem integrable_one_div_mul_betaMeasure {a b p : ℝ} (ha : 1 < a) (hb : 0 < b) (hp : 0 < p) :
    Integrable (fun t : ℝ ↦ 1 / (p * t)) (betaMeasure a b) :=
  (integrable_one_div_mul_betaMeasure_iff (zero_lt_one.trans ha) hb hp.ne').mpr ha

/-- Closed-form Beta-law specialization of network average AoI: for `1 < a`, `0 < b`, and
`0 < p`, `networkAvgAoIOfLaw xi p (betaMeasure a b) = 1 / xi + (a + b - 1) / (p * (a - 1)) - 1`.
-/
theorem networkAvgAoIOfLaw_betaMeasure {xi p a b : ℝ} (ha : 1 < a) (hb : 0 < b) (hp : 0 < p) :
    networkAvgAoIOfLaw xi p (betaMeasure a b) =
      1 / xi + (a + b - 1) / (p * (a - 1)) - 1 := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have ha1 : 0 < a - 1 := sub_pos.mpr ha
  have hab1 : 0 < (a - 1) + b := add_pos ha1 hb
  have hbeta_ratio : beta (a + (-1 : ℝ)) (b + 0) / beta a b = (a + b - 1) / (a - 1) := by
    rw [add_zero, show a + (-1 : ℝ) = a - 1 by ring]
    have hstep := beta_add_one_left ha1.ne' hab1.ne'
    rw [show (a - 1) + 1 = a by ring] at hstep
    rw [hstep]; field_simp [ha1.ne', hab1.ne', (beta_pos ha1 hb).ne']; ring
  rw [networkAvgAoIOfLaw_def, integral_congr_ae (one_div_mul_ae_eq_rpow_betaMeasure a b p),
    integral_const_mul,
    integral_rpow_mul_one_sub_rpow_betaMeasure ha0 hb (by linarith) (by linarith), hbeta_ratio,
    show p⁻¹ * ((a + b - 1) / (a - 1)) = (a + b - 1) / (p * (a - 1)) by
      field_simp [hp.ne', ha1.ne']]

/-- Deconditioned Beta-law average AoI: if `mu0` has law `betaMeasure a b` (`1 < a`, `0 < b`)
and `0 < p`, then `∫ ω, condAvgAoIFormula xi p (mu0 ω) ∂P` equals
`1 / xi + (a + b - 1) / (p * (a - 1)) - 1`. -/
theorem integral_condAvgAoIFormula_hasLaw_betaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {mu0 : Ω → ℝ} {xi p a b : ℝ} (ha : 1 < a) (hb : 0 < b) (hp : 0 < p)
    (hF : HasLaw mu0 (betaMeasure a b) P) :
    ∫ ω, condAvgAoIFormula xi p (mu0 ω) ∂P =
      1 / xi + (a + b - 1) / (p * (a - 1)) - 1 := by
  let _ : IsProbabilityMeasure (betaMeasure a b) :=
    isProbabilityMeasureBeta (zero_lt_one.trans ha) hb
  let _ : IsProbabilityMeasure P := hF.isProbabilityMeasure
  rw [integral_condAvgAoIFormula_eq_networkAvgAoIOfLaw hF
    (integrable_one_div_mul_betaMeasure ha hb hp), networkAvgAoIOfLaw_betaMeasure ha hb hp]

/-! ### Noise-limited regime -/

/-- Network average AoI in the noise-limited regime (`lam = 0`), given by
`1 / xi - 1 + exp (theta * r ^ alpha / rho) / p`. -/
def noiseLimitedAvgAoI (xi p theta r alpha rho : ℝ) : ℝ :=
  1 / xi - 1 + Real.exp (theta * r ^ alpha / rho) / p

/-- Defining equation for `noiseLimitedAvgAoI`. -/
theorem noiseLimitedAvgAoI_def (xi p theta r alpha rho : ℝ) :
    noiseLimitedAvgAoI xi p theta r alpha rho =
      1 / xi - 1 + Real.exp (theta * r ^ alpha / rho) / p := (rfl)

/-- Applied formula for `noiseLimitedAvgAoI`. -/
@[simp]
theorem noiseLimitedAvgAoI_apply (xi p theta r alpha rho : ℝ) :
    noiseLimitedAvgAoI xi p theta r alpha rho =
      1 / xi - 1 + Real.exp (theta * r ^ alpha / rho) / p := (rfl)

/-- In the noise-limited regime, evaluating `condAvgAoIFormula` at
`mu0 = exp (-(theta * r ^ alpha / rho))` gives `noiseLimitedAvgAoI`. -/
theorem condAvgAoIFormula_noiseLimited (xi p theta r alpha rho : ℝ) :
    condAvgAoIFormula xi p (Real.exp (-(theta * r ^ alpha / rho))) =
      noiseLimitedAvgAoI xi p theta r alpha rho := by
  rw [condAvgAoIFormula_apply, noiseLimitedAvgAoI_apply, Real.exp_neg, one_div, one_div,
    mul_inv, inv_inv, div_eq_mul_inv]; ring

/-- On `(0, ∞)`, `xi ↦ noiseLimitedAvgAoI xi p theta r alpha rho` is strictly decreasing. -/
theorem strictAntiOn_noiseLimitedAvgAoI_Ioi (p theta r alpha rho : ℝ) :
    StrictAntiOn (fun xi ↦ noiseLimitedAvgAoI xi p theta r alpha rho) (Set.Ioi 0) := by
  intro x hx y _ hxy
  simp only [noiseLimitedAvgAoI_apply]
  linarith [one_div_lt_one_div_of_lt hx hxy]

/-- On `(0, 1]`, `xi ↦ noiseLimitedAvgAoI xi p theta r alpha rho` is strictly decreasing. -/
theorem strictAntiOn_noiseLimitedAvgAoI (p theta r alpha rho : ℝ) :
    StrictAntiOn (fun xi ↦ noiseLimitedAvgAoI xi p theta r alpha rho) (Set.Ioc 0 1) :=
  (strictAntiOn_noiseLimitedAvgAoI_Ioi p theta r alpha rho).mono fun _ hx ↦ hx.1

/-! ### Favorable-system lower bound and spatial interference integral -/

/-- Spatial interference constant
`C(r, alpha, theta) = π * r ^ 2 * theta ^ (2 / alpha) * ∫ v in (0, ∞), (1 + v ^ (alpha / 2))⁻¹`.
-/
def spatialInterfIntegral (r alpha theta : ℝ) : ℝ :=
  Real.pi * r ^ 2 * theta ^ (2 / alpha) * ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2))⁻¹

/-- Defining equation for `spatialInterfIntegral`. -/
theorem spatialInterfIntegral_def (r alpha theta : ℝ) :
    spatialInterfIntegral r alpha theta =
      Real.pi * r ^ 2 * theta ^ (2 / alpha) *
        ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2))⁻¹ := (rfl)

/-- Applied formula for `spatialInterfIntegral`. -/
@[simp]
theorem spatialInterfIntegral_apply (r alpha theta : ℝ) :
    spatialInterfIntegral r alpha theta =
      Real.pi * r ^ 2 * theta ^ (2 / alpha) *
        ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2))⁻¹ := (rfl)

private lemma image_rpow_two_div_Ioi {alpha : ℝ} (halpha : 2 < alpha) :
    (fun x : ℝ ↦ x ^ (2 / alpha)) '' Set.Ioi 0 = Set.Ioi 0 := by
  have hα0 : 0 < alpha := by linarith
  ext v
  refine ⟨fun ⟨_, hx, h⟩ ↦ h ▸ Real.rpow_pos_of_pos (mem_Ioi.mp hx) _, fun hv ↦ ?_⟩
  refine ⟨v ^ (alpha / 2), Real.rpow_pos_of_pos (mem_Ioi.mp hv) _, ?_⟩
  dsimp only
  rw [← Real.rpow_mul (mem_Ioi.mp hv).le,
    show alpha / 2 * (2 / alpha) = 1 by field_simp [hα0.ne'], Real.rpow_one]

private lemma injOn_rpow_two_div_Ioi {alpha : ℝ} (halpha : 2 < alpha) :
    InjOn (fun x : ℝ ↦ x ^ (2 / alpha)) (Set.Ioi 0) := by
  have h2α : 0 < 2 / alpha := div_pos two_pos (by linarith)
  intro x hx y hy hxy
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact absurd hxy (Real.rpow_lt_rpow (mem_Ioi.mp hx).le hlt h2α).ne
  · exact heq
  · exact absurd hxy.symm (Real.rpow_lt_rpow (mem_Ioi.mp hy).le hgt h2α).ne

private lemma rpow_two_div_change_var_eq {alpha : ℝ} (halpha : 2 < alpha) :
    EqOn
      (fun x : ℝ ↦ |2 / alpha * x ^ (2 / alpha - 1)| • (1 + (x ^ (2 / alpha)) ^ (alpha / 2))⁻¹)
      (fun x : ℝ ↦
        (2 / alpha) * (x ^ (2 / alpha - 1) * (1 + x) ^ (-(2 / alpha + (1 - 2 / alpha)))))
      (Set.Ioi 0) := by
  intro x hx; dsimp only
  have hx0 : 0 < x := mem_Ioi.mp hx
  have hα0 : 0 < alpha := by linarith
  have hder_pos : 0 < 2 / alpha * x ^ (2 / alpha - 1) :=
    mul_pos (div_pos two_pos hα0) (Real.rpow_pos_of_pos hx0 _)
  have hpow : (x ^ (2 / alpha)) ^ (alpha / 2) = x := by
    rw [← Real.rpow_mul hx0.le, show 2 / alpha * (alpha / 2) = 1 by field_simp [hα0.ne'],
      Real.rpow_one]
  rw [smul_eq_mul, abs_of_pos hder_pos, hpow,
    show -(2 / alpha + (1 - 2 / alpha)) = -1 by ring, Real.rpow_neg_one]
  ring

private lemma hasDerivWithinAt_rpow_two_div (alpha : ℝ) :
    ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ t ^ (2 / alpha)) (2 / alpha * x ^ (2 / alpha - 1))
        (Set.Ioi 0) x := fun _ hx ↦
  (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hx).ne')).hasDerivWithinAt

/-- Integrability of `v ↦ (1 + v ^ (alpha / 2))⁻¹` on `(0, ∞)` when `2 < alpha`. -/
theorem integrableOn_one_add_rpow_inv {alpha : ℝ} (halpha : 2 < alpha) :
    IntegrableOn (fun v : ℝ ↦ (1 + v ^ (alpha / 2))⁻¹) (Set.Ioi 0) := by
  have hα0 : 0 < alpha := by linarith
  have hint := (integrableOn_rpow_mul_one_add_rpow (div_pos two_pos hα0)
    (sub_pos.mpr ((div_lt_one hα0).mpr halpha))).const_mul (2 / alpha)
  have hint_mul : IntegrableOn
      (fun x : ℝ ↦ |2 / alpha * x ^ (2 / alpha - 1)| • (1 + (x ^ (2 / alpha)) ^ (alpha / 2))⁻¹)
      (Set.Ioi 0) :=
    IntegrableOn.congr_fun hint (rpow_two_div_change_var_eq halpha).symm measurableSet_Ioi
  rw [← image_rpow_two_div_Ioi halpha]
  exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (hasDerivWithinAt_rpow_two_div alpha) (injOn_rpow_two_div_Ioi halpha) _).mpr hint_mul

/-- Exact beta-function evaluation of `∫ v in (0, ∞), (1 + v ^ (alpha / 2))⁻¹` for `2 < alpha`.
-/
theorem integral_one_add_rpow_inv_eq_beta {alpha : ℝ} (halpha : 2 < alpha) :
    ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2))⁻¹ =
      (2 / alpha) * ProbabilityTheory.beta (2 / alpha) (1 - 2 / alpha) := by
  have hα0 : 0 < alpha := by linarith
  rw [← image_rpow_two_div_Ioi halpha,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (hasDerivWithinAt_rpow_two_div alpha) (injOn_rpow_two_div_Ioi halpha),
    setIntegral_congr_fun measurableSet_Ioi (rpow_two_div_change_var_eq halpha),
    integral_const_mul,
    integral_rpow_mul_one_add_rpow (div_pos two_pos hα0)
      (sub_pos.mpr ((div_lt_one hα0).mpr halpha))]

/-- Beta-function representation of `spatialInterfIntegral` for `2 < alpha`. -/
theorem spatialInterfIntegral_eq_beta {r alpha theta : ℝ} (halpha : 2 < alpha) :
    spatialInterfIntegral r alpha theta =
      Real.pi * r ^ 2 * theta ^ (2 / alpha) * (2 / alpha) *
        ProbabilityTheory.beta (2 / alpha) (1 - 2 / alpha) := by
  rw [spatialInterfIntegral_def, integral_one_add_rpow_inv_eq_beta halpha]; ring

/-- Gamma-function representation of `spatialInterfIntegral` for `2 < alpha`. -/
theorem spatialInterfIntegral_eq_gamma {r alpha theta : ℝ} (halpha : 2 < alpha) :
    spatialInterfIntegral r alpha theta =
      Real.pi * r ^ 2 * theta ^ (2 / alpha) *
        Real.Gamma (1 + 2 / alpha) * Real.Gamma (1 - 2 / alpha) := by
  have h2α : (2 / alpha : ℝ) ≠ 0 := (div_pos two_pos (by linarith)).ne'
  rw [spatialInterfIntegral_eq_beta halpha, ProbabilityTheory.beta,
    show (2 / alpha : ℝ) + (1 - 2 / alpha) = 1 by ring, Real.Gamma_one, div_one,
    add_comm (1 : ℝ) (2 / alpha), Real.Gamma_add_one h2α]
  ring

/-- Normalized-sinc representation of `spatialInterfIntegral` for `2 < alpha`. -/
theorem spatialInterfIntegral_eq_div_normalizedSinc {r alpha theta : ℝ} (halpha : 2 < alpha) :
    spatialInterfIntegral r alpha theta =
      Real.pi * r ^ 2 * theta ^ (2 / alpha) / ProbabilityTheory.normalizedSinc (2 / alpha) := by
  have hα0 : 0 < alpha := by linarith
  rw [spatialInterfIntegral_eq_gamma halpha, mul_assoc (Real.pi * r ^ 2 * theta ^ (2 / alpha)),
    Gamma_one_add_mul_Gamma_one_sub_eq_inv_normalizedSinc (div_pos two_pos hα0)
      ((div_lt_one hα0).mpr halpha), ← div_eq_mul_inv]

/-- Strict positivity of `spatialInterfIntegral r alpha theta` when `0 < r`, `2 < alpha`, and
`0 < theta`. -/
theorem spatialInterfIntegral_pos {r alpha theta : ℝ} (hr : 0 < r) (halpha : 2 < alpha)
    (htheta : 0 < theta) : 0 < spatialInterfIntegral r alpha theta := by
  have h1 : 0 < Real.Gamma (1 - 2 / alpha) :=
    Real.Gamma_pos_of_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr halpha))
  have h2 : 0 < Real.Gamma (1 + 2 / alpha) := Real.Gamma_pos_of_pos (by positivity)
  rw [spatialInterfIntegral_eq_gamma halpha]; positivity

/-- Nonnegativity of `spatialInterfIntegral r alpha theta` when `2 < alpha` and `0 ≤ theta`. -/
theorem spatialInterfIntegral_nonneg {r alpha theta : ℝ} (halpha : 2 < alpha)
    (htheta : 0 ≤ theta) : 0 ≤ spatialInterfIntegral r alpha theta := by
  have h1 : 0 < Real.Gamma (1 - 2 / alpha) :=
    Real.Gamma_pos_of_pos (sub_pos.mpr ((div_lt_one (by linarith)).mpr halpha))
  have h2 : 0 < Real.Gamma (1 + 2 / alpha) := Real.Gamma_pos_of_pos (by positivity)
  rw [spatialInterfIntegral_eq_gamma halpha]; positivity

/-- Favorable-system lower bound `Z(xi, p)` on the network average AoI in the
interference-limited regime. -/
def favorableAvgAoILowerBound (xi p lam r alpha theta : ℝ) : ℝ :=
  1 / xi - 1 + Real.exp (lam * spatialInterfIntegral r alpha theta * p * xi) / p

/-- Defining equation for `favorableAvgAoILowerBound`. -/
theorem favorableAvgAoILowerBound_def (xi p lam r alpha theta : ℝ) :
    favorableAvgAoILowerBound xi p lam r alpha theta =
      1 / xi - 1 + Real.exp (lam * spatialInterfIntegral r alpha theta * p * xi) / p := (rfl)

/-- Applied formula for `favorableAvgAoILowerBound`. -/
@[simp]
theorem favorableAvgAoILowerBound_apply (xi p lam r alpha theta : ℝ) :
    favorableAvgAoILowerBound xi p lam r alpha theta =
      1 / xi - 1 + Real.exp (lam * spatialInterfIntegral r alpha theta * p * xi) / p := (rfl)

/-- Buffer non-empty probability comparison: `xi <= bufferActiveProb xi p mu` whenever
`0 < xi <= 1`, `0 <= p`, `0 <= mu`, and `p * mu <= 1`. -/
theorem xi_le_bufferActiveProb {xi p mu : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hp0 : 0 ≤ p) (hmu0 : 0 ≤ mu) (hpmu : p * mu ≤ 1) :
    xi ≤ bufferActiveProb xi p mu := by
  rw [bufferActiveProb_apply]
  have hnn : 0 ≤ (1 - xi) * p * mu := mul_nonneg (mul_nonneg (by linarith) hp0) hmu0
  have hle : (1 - xi) * (p * mu) ≤ (1 - xi) * 1 := mul_le_mul_of_nonneg_left hpmu (by linarith)
  exact (le_div_iff₀ (by linarith)).mpr (mul_le_of_le_one_right hxi0.le (by linarith))

/-- Positivity and upper bound `bufferActiveProb xi p mu ∈ (0, 1]` whenever `0 < xi <= 1`,
`0 <= p`, and `0 <= mu`. -/
theorem bufferActiveProb_pos_le_one {xi p mu : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hp0 : 0 ≤ p) (hmu0 : 0 ≤ mu) :
    0 < bufferActiveProb xi p mu ∧ bufferActiveProb xi p mu ≤ 1 := by
  rw [bufferActiveProb_apply]
  have hnn : 0 ≤ (1 - xi) * p * mu := mul_nonneg (mul_nonneg (by linarith) hp0) hmu0
  exact ⟨div_pos hxi0 (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

/-- Conditional average AoI `condAvgAoIFormula xi p mu` is antitone in `mu > 0` for `0 < p`. -/
theorem condAvgAoIFormula_antitone_mu {xi p mu₁ mu₂ : ℝ} (hp : 0 < p) (hmu₁ : 0 < mu₁)
    (hle : mu₁ ≤ mu₂) :
    condAvgAoIFormula xi p mu₂ ≤ condAvgAoIFormula xi p mu₁ := by
  simp only [condAvgAoIFormula_apply]
  have hinv := one_div_le_one_div_of_le (mul_pos hp hmu₁) (mul_le_mul_of_nonneg_left hle hp.le)
  linarith

private lemma single_factor_le_fav {theta r alpha p xi a : ℝ} (htheta : 0 < theta) (hr : 0 < r)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hxi0 : 0 ≤ xi) (hxa : xi ≤ a) (ha1 : a ≤ 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ 1 - p * a / (1 + ‖x‖ ^ alpha / (theta * r ^ alpha)) ∧
      1 - p * a / (1 + ‖x‖ ^ alpha / (theta * r ^ alpha)) ≤
        1 - p * xi / (1 + ‖x‖ ^ alpha / (theta * r ^ alpha)) := by
  have hrp : 0 < theta * r ^ alpha := mul_pos htheta (Real.rpow_pos_of_pos hr alpha)
  have hden1 : 1 ≤ 1 + ‖x‖ ^ alpha / (theta * r ^ alpha) := by
    linarith [div_nonneg (Real.rpow_nonneg (norm_nonneg x) alpha) hrp.le]
  have hpa : p * a ≤ 1 := (mul_le_mul hp1 ha1 (hxi0.trans hxa) zero_le_one).trans (by norm_num)
  refine ⟨sub_nonneg.mpr (div_le_one_of_le₀ (hpa.trans hden1) (by linarith)), ?_⟩
  rw [sub_le_sub_iff_left]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hxa hp0) (by linarith)

private lemma exp_neg_thermal_le_one {theta r alpha rho : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho) :
    Real.exp (-(theta * r ^ alpha / rho)) ≤ 1 := by
  rw [Real.exp_le_one_iff, neg_nonpos]
  exact div_nonneg (mul_nonneg htheta.le (Real.rpow_nonneg hr.le alpha)) hrho.le

/-- Pointwise finite-product favorable-system dominance: replacing buffer active probabilities
`a j >= xi` by `xi` (and dropping thermal noise `exp (-theta * r ^ alpha / rho) <= 1`)
increases the conditional transmission success probability. -/
theorem finset_prod_sucProb_le_favorable {ι : Type*} {theta r alpha rho p xi : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hxi0 : 0 ≤ xi) (S : Finset ι) (X : ι → EuclideanSpace ℝ (Fin 2)) {a : ι → ℝ}
    (hxa : ∀ j ∈ S, xi ≤ a j) (ha1 : ∀ j ∈ S, a j ≤ 1) :
    Real.exp (-(theta * r ^ alpha / rho)) *
        ∏ j ∈ S, (1 - p * a j / (1 + ‖X j‖ ^ alpha / (theta * r ^ alpha))) ≤
      ∏ j ∈ S, (1 - p * xi / (1 + ‖X j‖ ^ alpha / (theta * r ^ alpha))) := by
  have hfac (j : ι) (hj : j ∈ S) :=
    single_factor_le_fav (alpha := alpha) htheta hr hp0 hp1 hxi0 (hxa j hj) (ha1 j hj) (X j)
  exact (mul_le_of_le_one_left (Finset.prod_nonneg fun j hj ↦ (hfac j hj).1)
    (exp_neg_thermal_le_one htheta hr hrho)).trans
    (Finset.prod_le_prod₀ (fun j hj ↦ (hfac j hj).1) (fun j hj ↦ (hfac j hj).2))

/-- Pointwise countable-product favorable-system dominance under summable path-loss weights. -/
theorem tprod_sucProb_le_favorable {theta r alpha rho p xi : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1) {X : ℕ → EuclideanSpace ℝ (Fin 2)} (hX : ∀ j, X j ≠ 0)
    {a : ℕ → ℝ} (hxa : ∀ j, xi ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    (hsum : Summable fun j : ℕ ↦ ‖X j‖ ^ (-alpha)) :
    Real.exp (-(theta * r ^ alpha / rho)) *
        ∏' j : ℕ, (1 - p * a j / (1 + ‖X j‖ ^ alpha / (theta * r ^ alpha))) ≤
      ∏' j : ℕ, (1 - p * xi / (1 + ‖X j‖ ^ alpha / (theta * r ^ alpha))) := by
  have hmult : ∀ (b : ℕ → ℝ), (∀ j, 0 ≤ b j) → (∀ j, b j ≤ 1) →
      Multipliable fun j : ℕ ↦ 1 - p * b j / (1 + ‖X j‖ ^ alpha / (theta * r ^ alpha)) := by
    intro b hb0 hb1
    let g : ℕ → ℝ := fun j ↦ p * b j / (1 + ‖X j‖ ^ alpha / (theta * r ^ alpha))
    have hrp : 0 < theta * r ^ alpha := mul_pos htheta (Real.rpow_pos_of_pos hr alpha)
    have hg_nn (j : ℕ) : 0 ≤ g j := div_nonneg (mul_nonneg hp0 (hb0 j)) (by positivity)
    have hg_le (j : ℕ) : g j ≤ theta * r ^ alpha * ‖X j‖ ^ (-alpha) := by
      have hq : 0 < ‖X j‖ ^ alpha / (theta * r ^ alpha) :=
        div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hX j)) alpha) hrp
      calc g j ≤ 1 / (‖X j‖ ^ alpha / (theta * r ^ alpha)) :=
            div_le_div₀ zero_le_one
              ((mul_le_mul hp1 (hb1 j) (hb0 j) zero_le_one).trans (by norm_num)) hq (by linarith)
        _ = theta * r ^ alpha * ‖X j‖ ^ (-alpha) := by
            rw [Real.rpow_neg (norm_nonneg _), one_div, inv_div, div_eq_mul_inv]
    exact multipliable_one_sub_of_summable
      ((Summable.of_nonneg_of_le hg_nn hg_le (hsum.mul_left _)).congr
        fun j ↦ (Real.norm_of_nonneg (hg_nn j)).symm)
  have hm_a := hmult a (fun j ↦ hxi0.trans (hxa j)) ha1
  have hm_xi := hmult (fun _ ↦ xi) (fun _ ↦ hxi0) (fun _ ↦ hxi1)
  have hfac (j : ℕ) :=
    single_factor_le_fav (alpha := alpha) htheta hr hp0 hp1 hxi0 (hxa j) (ha1 j) (X j)
  have hprod := le_of_tendsto_of_tendsto hm_a.hasProd hm_xi.hasProd (Eventually.of_forall fun _ ↦
    Finset.prod_le_prod₀ (fun j _ ↦ (hfac j).1) (fun j _ ↦ (hfac j).2))
  have hnn := ge_of_tendsto hm_a.hasProd
    (Eventually.of_forall fun _ ↦ Finset.prod_nonneg fun j _ ↦ (hfac j).1)
  exact (mul_le_of_le_one_left hnn (exp_neg_thermal_le_one htheta hr hrho)).trans hprod

/-- Jensen's inequality for `x ↦ (p * x)⁻¹` on positive random variables: for any probability
measure `P`, `0 < p`, `∀ᵐ ω ∂P, 0 < mu_fav ω`, `0 < ∫ ω, mu_fav ω ∂P`, and
`Integrable (fun ω ↦ (mu_fav ω)⁻¹) P`, `(p * ∫ ω, mu_fav ω ∂P)⁻¹ ≤ ∫ ω, (p * mu_fav ω)⁻¹ ∂P`.
-/
theorem inv_mul_integral_le_integral_inv_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {mu_fav : Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hpos : ∀ᵐ ω ∂P, 0 < mu_fav ω) (hm : 0 < ∫ ω, mu_fav ω ∂P)
    (hinv : Integrable (fun ω ↦ (mu_fav ω)⁻¹) P) :
    (p * ∫ ω, mu_fav ω ∂P)⁻¹ ≤ ∫ ω, (p * mu_fav ω)⁻¹ ∂P := by
  set m : ℝ := ∫ ω, mu_fav ω ∂P
  have hint_mu : Integrable mu_fav P := by
    by_contra hni; dsimp only [m] at hm; rw [integral_undef hni] at hm; exact (lt_irrefl 0) hm
  have hmono_ae : (fun ω ↦ 2 / m - mu_fav ω / m ^ 2) ≤ᵐ[P] fun ω ↦ (mu_fav ω)⁻¹ := by
    filter_upwards [hpos] with ω hω
    have hsq : 0 ≤ (mu_fav ω - m) ^ 2 / (m ^ 2 * mu_fav ω) :=
      div_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg m) hω.le)
    have hid : (mu_fav ω)⁻¹ - (2 / m - mu_fav ω / m ^ 2) =
        (mu_fav ω - m) ^ 2 / (m ^ 2 * mu_fav ω) := by field_simp [hω.ne', hm.ne']; ring
    linarith
  have haff_val : ∫ ω, (2 / m - mu_fav ω / m ^ 2) ∂P = m⁻¹ := by
    rw [integral_sub (integrable_const (2 / m)) (hint_mu.div_const (m ^ 2)),
      integral_const, probReal_univ, one_smul, integral_div]
    change 2 / m - m / m ^ 2 = m⁻¹; field_simp [hm.ne']; ring
  have hjensen : m⁻¹ ≤ ∫ ω, (mu_fav ω)⁻¹ ∂P := haff_val ▸ integral_mono_ae
    ((integrable_const (2 / m)).sub (hint_mu.div_const (m ^ 2))) hinv hmono_ae
  calc (p * ∫ ω, mu_fav ω ∂P)⁻¹ = p⁻¹ * m⁻¹ := by rw [mul_inv]
    _ ≤ p⁻¹ * ∫ ω, (mu_fav ω)⁻¹ ∂P := mul_le_mul_of_nonneg_left hjensen (inv_pos.mpr hp).le
    _ = ∫ ω, p⁻¹ * (mu_fav ω)⁻¹ ∂P := (integral_const_mul _ _).symm
    _ = ∫ ω, (p * mu_fav ω)⁻¹ ∂P := integral_congr_ae (ae_of_all P fun ω ↦ (mul_inv p _).symm)

/-- Jensen lower bound expressed in terms of `condAvgAoIFormula`:
`condAvgAoIFormula xi p (∫ ω, mu_fav ω ∂P) ≤ ∫ ω, condAvgAoIFormula xi p (mu_fav ω) ∂P`. -/
theorem condAvgAoIFormula_integral_le_integral_condAvgAoIFormula {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {mu_fav : Ω → ℝ} {xi p : ℝ} (hp : 0 < p)
    (hpos : ∀ᵐ ω ∂P, 0 < mu_fav ω) (hm : 0 < ∫ ω, mu_fav ω ∂P)
    (hinv : Integrable (fun ω ↦ (mu_fav ω)⁻¹) P) :
    condAvgAoIFormula xi p (∫ ω, mu_fav ω ∂P) ≤ ∫ ω, condAvgAoIFormula xi p (mu_fav ω) ∂P := by
  have hinv_p : Integrable (fun ω ↦ 1 / (p * mu_fav ω)) P := by
    rw [show (fun ω ↦ 1 / (p * mu_fav ω)) = fun ω ↦ p⁻¹ * (mu_fav ω)⁻¹ by
      ext ω; rw [one_div, mul_inv]]
    exact hinv.const_mul p⁻¹
  rw [show (fun ω ↦ condAvgAoIFormula xi p (mu_fav ω)) =
      fun ω ↦ (1 / xi - 1) + 1 / (p * mu_fav ω) by
      ext ω; simp only [condAvgAoIFormula_apply]; ring,
    integral_add (integrable_const _) hinv_p, integral_const, probReal_univ, one_smul,
    condAvgAoIFormula_apply]
  have hj := inv_mul_integral_le_integral_inv_mul hp hpos hm hinv
  simp only [one_div]; linarith

/-- Interference-only favorable-system success probability over a spatial point measure `ν`,
encoded cleanly via `ENNReal.expNeg`. -/
def favProduct (theta r alpha p xi : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (ENNReal.expNeg
    (∫⁻ x, if 1 - p * xi / (1 + ‖x‖ ^ alpha / (theta * r ^ alpha)) ≤ 0 then (⊤ : ℝ≥0∞)
      else ENNReal.ofReal (-Real.log (1 - p * xi / (1 + ‖x‖ ^ alpha / (theta * r ^ alpha))))
      ∂ν) : ℝ)

/-- Defining equation for `favProduct`. -/
theorem favProduct_def (theta r alpha p xi : ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    favProduct theta r alpha p xi ν =
      (ENNReal.expNeg
        (∫⁻ x, if 1 - p * xi / (1 + ‖x‖ ^ alpha / (theta * r ^ alpha)) ≤ 0 then (⊤ : ℝ≥0∞)
          else ENNReal.ofReal (-Real.log (1 - p * xi / (1 + ‖x‖ ^ alpha / (theta * r ^ alpha))))
          ∂ν) : ℝ) := (rfl)

/-- Measurability of `ν ↦ favProduct theta r alpha p xi ν`. -/
@[fun_prop]
theorem measurable_favProduct (theta r alpha p xi : ℝ) :
    Measurable (favProduct theta r alpha p xi) := by
  have hfac : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      1 - p * xi / (1 + ‖x‖ ^ alpha / (theta * r ^ alpha)) :=
    measurable_const.sub (measurable_const.div
      (measurable_const.add ((continuous_norm.measurable.pow_const alpha).div_const _)))
  have hint : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
      if 1 - p * xi / (1 + ‖x‖ ^ alpha / (theta * r ^ alpha)) ≤ 0 then (⊤ : ℝ≥0∞)
      else ENNReal.ofReal (-Real.log (1 - p * xi / (1 + ‖x‖ ^ alpha / (theta * r ^ alpha)))) :=
    Measurable.ite (measurableSet_le hfac measurable_const) measurable_const
      hfac.log.neg.ennreal_ofReal
  change Measurable fun ν ↦ (ENNReal.expNeg (∫⁻ x, _ ∂ν) : ℝ)
  exact NNReal.continuous_coe.measurable.comp
    (ENNReal.measurable_expNeg.comp (Measure.measurable_lintegral hint))

/-- Pointwise bounds `0 ≤ favProduct` and `favProduct ≤ 1`. -/
theorem favProduct_nonneg_le_one (theta r alpha p xi : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ favProduct theta r alpha p xi ν ∧ favProduct theta r alpha p xi ν ≤ 1 :=
  ⟨NNReal.coe_nonneg _, NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)⟩

private lemma image_sqrt_scale_Ioi {c : ℝ} (hc : 0 < c) :
    (fun v : ℝ ↦ c * Real.sqrt v) '' Set.Ioi 0 = Set.Ioi 0 := by
  ext u
  refine ⟨fun ⟨_, hv, h⟩ ↦ h ▸ mul_pos hc (Real.sqrt_pos.mpr (mem_Ioi.mp hv)), fun hu ↦ ?_⟩
  refine ⟨(u / c) ^ 2, sq_pos_of_pos (div_pos (mem_Ioi.mp hu) hc), ?_⟩
  dsimp only; rw [Real.sqrt_sq (div_pos (mem_Ioi.mp hu) hc).le]; field_simp [hc.ne']

private lemma injOn_sqrt_scale_Ioi {c : ℝ} (hc : 0 < c) :
    InjOn (fun v : ℝ ↦ c * Real.sqrt v) (Set.Ioi 0) := fun _ hu _ hv huv ↦
  (Real.sqrt_inj (mem_Ioi.mp hu).le (mem_Ioi.mp hv).le).mp (mul_left_cancel₀ hc.ne' huv)

private lemma radial_absorption_eqOn {theta r alpha q : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (halpha : 2 < alpha) :
    let c : ℝ := r * theta ^ (1 / alpha)
    EqOn (fun v : ℝ ↦ |c * (2 * Real.sqrt v)⁻¹| • ((c * Real.sqrt v) *
        (q / (1 + (c * Real.sqrt v) ^ alpha / (theta * r ^ alpha)))))
      (fun v : ℝ ↦ (1 / 2 * c ^ 2 * q) * (1 + v ^ (alpha / 2))⁻¹) (Set.Ioi 0) := by
  intro c v hv; dsimp only
  have hv0 : 0 < v := mem_Ioi.mp hv
  have hα0 : 0 < alpha := by linarith
  have hc : 0 < c := mul_pos hr (Real.rpow_pos_of_pos htheta _)
  have hsq : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
  have hcα : c ^ alpha = theta * r ^ alpha := by
    dsimp [c]; rw [Real.mul_rpow hr.le (Real.rpow_nonneg htheta.le _), ← Real.rpow_mul htheta.le,
      one_div_mul_cancel hα0.ne', Real.rpow_one, mul_comm]
  have hpow : (c * Real.sqrt v) ^ alpha / (theta * r ^ alpha) = v ^ (alpha / 2) := by
    rw [Real.mul_rpow hc.le hsq.le, hcα, Real.sqrt_eq_rpow, ← Real.rpow_mul hv0.le,
      one_div_mul_eq_div]
    field_simp [(mul_pos htheta (Real.rpow_pos_of_pos hr alpha)).ne']
  rw [smul_eq_mul, abs_of_pos (by positivity), hpow]; field_simp [hsq.ne']

private lemma radial_absorption_integral_and_integrable {theta r alpha q : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (halpha : 2 < alpha) :
    IntegrableOn (fun u : ℝ ↦ u * (q / (1 + u ^ alpha / (theta * r ^ alpha)))) (Set.Ioi 0) ∧
      2 * Real.pi * ∫ u in Set.Ioi (0 : ℝ), u * (q / (1 + u ^ alpha / (theta * r ^ alpha))) =
        spatialInterfIntegral r alpha theta * q := by
  let c : ℝ := r * theta ^ (1 / alpha)
  have hc : 0 < c := mul_pos hr (Real.rpow_pos_of_pos htheta _)
  have hc2 : c ^ 2 = r ^ 2 * theta ^ (2 / alpha) := by
    dsimp [c]; rw [mul_pow, ← Real.rpow_natCast (theta ^ (1 / alpha)) 2, Nat.cast_ofNat,
      ← Real.rpow_mul htheta.le, one_div_mul_eq_div]
  have hderiv : ∀ v ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ c * Real.sqrt t) (c * (2 * Real.sqrt v)⁻¹)
        (Set.Ioi 0) v := fun _ hv ↦ by
    convert ((Real.hasDerivAt_sqrt (mem_Ioi.mp hv).ne').const_mul c).hasDerivWithinAt using 1
    simp [one_div]
  have heq := radial_absorption_eqOn (q := q) htheta hr halpha; dsimp only at heq
  refine ⟨?_, ?_⟩
  · rw [← image_sqrt_scale_Ioi hc]
    exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv
      (injOn_sqrt_scale_Ioi hc) _).mpr (IntegrableOn.congr_fun
      ((integrableOn_one_add_rpow_inv halpha).const_mul (1 / 2 * c ^ 2 * q))
      heq.symm measurableSet_Ioi)
  · rw [← image_sqrt_scale_Ioi hc,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv
        (injOn_sqrt_scale_Ioi hc),
      setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, hc2,
      spatialInterfIntegral_def]
    ring

private lemma coe_expNeg_eq_ofReal_exp {y : ℝ} (hy : 0 ≤ y) :
    (ENNReal.expNeg (ENNReal.ofReal y) : ℝ) = Real.exp (-y) := by
  rw [ENNReal.ofReal_eq_coe_nnreal hy, ENNReal.expNeg_coe]
  exact Real.coe_toNNReal _ (Real.exp_pos _).le

/-- Exact PGFL expectation identity for the favorable-system success probability `favProduct`
driven by a homogeneous planar Poisson point process of intensity `lam`. -/
theorem integral_favProduct_ppp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {lam theta r alpha p xi : ℝ}
    (hN : IsPoissonRandomMeasure P N
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (hlam : 0 ≤ lam) (htheta : 0 < theta) (hr : 0 < r) (halpha : 2 < alpha)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1) :
    ∫ ω, favProduct theta r alpha p xi (N ω) ∂P =
      Real.exp (-(lam * spatialInterfIntegral r alpha theta * p * xi)) := by
  let _ := hN.isProbabilityMeasure
  let fac : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    1 - p * xi / (1 + ‖x‖ ^ alpha / (theta * r ^ alpha))
  let f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x ↦
    if fac x ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log (fac x))
  have hfac_m : Measurable fac := measurable_const.sub (measurable_const.div
    (measurable_const.add ((continuous_norm.measurable.pow_const alpha).div_const _)))
  have hf_meas : Measurable f := Measurable.ite (measurableSet_le hfac_m measurable_const)
    measurable_const hfac_m.log.neg.ennreal_ofReal
  have hlap := hN.laplaceFunctional_eq_expNeg hf_meas
  rw [Measure.laplaceFunctional_def, show (fun ω ↦ (ENNReal.expNeg (∫⁻ x, f x ∂N ω) : ℝ≥0∞)) =
    fun ω ↦ ENNReal.ofReal (favProduct theta r alpha p xi (N ω)) by
      ext ω; rw [favProduct_def, ENNReal.ofReal_coe_nnreal]] at hlap
  have hvol_eq : (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 2)))) =
      ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (p * xi / (1 + ‖x‖ ^ alpha / (theta * r ^ alpha))) := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      {x | ¬ x ≠ 0} = 0)] with x hx
    have hrp : 0 < theta * r ^ alpha := by positivity
    have hden1 : 1 < 1 + ‖x‖ ^ alpha / (theta * r ^ alpha) :=
      lt_add_of_pos_right 1 (div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) alpha) hrp)
    have hpxi : p * xi ≤ 1 := (mul_le_mul hp1 hxi1 hxi0 zero_le_one).trans (by norm_num)
    have hfac_pos : 0 < fac x := by
      dsimp only [fac]; rw [sub_pos, div_lt_one (by linarith)]; exact hpxi.trans_lt hden1
    have hfac_le1 : fac x ≤ 1 := sub_le_self 1 (div_nonneg (mul_nonneg hp0 hxi0) (by linarith))
    have hf_val : f x = ENNReal.ofReal (-Real.log (fac x)) :=
      ite_eq_right_iff.mpr fun h ↦ absurd hfac_pos h.not_gt
    have hexp_val : (ENNReal.expNeg (f x) : ℝ≥0∞) = ENNReal.ofReal (fac x) := by
      rw [hf_val, ENNReal.ofReal_eq_coe_nnreal
        (neg_nonneg.mpr (Real.log_nonpos hfac_pos.le hfac_le1)), ENNReal.expNeg_coe]
      change (Real.toNNReal (Real.exp (-(-Real.log (fac x)))) : ℝ≥0∞) = ENNReal.ofReal (fac x)
      rw [neg_neg, Real.exp_log hfac_pos, ENNReal.ofReal]
    rw [hexp_val, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hfac_pos.le]
    dsimp only [fac]; ring_nf
  let g_rad : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (p * xi / (1 + u ^ alpha / (theta * r ^ alpha)))
  have hg_meas : Measurable g_rad := ENNReal.measurable_ofReal.comp
    (measurable_const.div (measurable_const.add ((measurable_id.pow_const alpha).div_const _)))
  have hrad := radial_absorption_integral_and_integrable (q := p * xi) htheta hr halpha
  have hradial : (∫⁻ x : EuclideanSpace ℝ (Fin 2),
      ENNReal.ofReal (p * xi / (1 + ‖x‖ ^ alpha / (theta * r ^ alpha)))) =
      ENNReal.ofReal (spatialInterfIntegral r alpha theta * (p * xi)) := by
    change ∫⁻ x : EuclideanSpace ℝ (Fin 2), g_rad ‖x‖ = _
    rw [lintegral_comp_norm_euclideanTwo hg_meas]
    have hmul_eq : (fun u : ℝ ↦ ENNReal.ofReal u * g_rad u) =ᵐ[volume.restrict (Set.Ioi 0)]
        fun u : ℝ ↦ ENNReal.ofReal (u * (p * xi / (1 + u ^ alpha / (theta * r ^ alpha)))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      dsimp only [g_rad]; rw [ENNReal.ofReal_mul hu.le]
    have hnn_rad : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)]
        fun u : ℝ ↦ u * (p * xi / (1 + u ^ alpha / (theta * r ^ alpha))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      exact mul_nonneg hu.le (div_nonneg (mul_nonneg hp0 hxi0) (by positivity))
    rw [lintegral_congr_ae hmul_eq, ← ofReal_integral_eq_lintegral_ofReal hrad.1 hnn_rad,
      ← ENNReal.ofReal_mul (by positivity), hrad.2]
  have harg_eq : (∫⁻ x, 1 - (ENNReal.expNeg (f x) : ℝ≥0∞)
      ∂(ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2))))) =
      ENNReal.ofReal (lam * spatialInterfIntegral r alpha theta * p * xi) := by
    rw [lintegral_smul_measure, hvol_eq, hradial, smul_eq_mul, ← ENNReal.ofReal_mul hlam]
    congr 1; ring
  have hC_nn := spatialInterfIntegral_nonneg (r := r) halpha htheta.le
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all P fun ω ↦ (favProduct_nonneg_le_one theta r alpha p xi (N ω)).1)
    ((measurable_favProduct theta r alpha p xi).comp hN.measurable).aestronglyMeasurable,
    hlap, harg_eq, ENNReal.coe_toReal, coe_expNeg_eq_ofReal_exp (by positivity)]

/-- Thinned Rayleigh-fading planar Poisson shot-noise PGFL expectation identity: when the active
interferers form a marked PPP with thinned intensity `lam * p * xi` and unit-rate exponential
marks `expMeasure 1`, the Laplace transform at `theta * r ^ alpha` equals
`exp (-(lam * spatialInterfIntegral r alpha theta * p * xi))`. -/
theorem integral_exp_neg_planarPowerLawShotNoise_thinned {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam theta r alpha p xi : ℝ}
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal (lam * p * xi) • volume).prod (expMeasure 1)))
    (hlam : 0 ≤ lam) (htheta : 0 < theta) (hr : 0 < r) (halpha : 2 < alpha)
    (hp0 : 0 ≤ p) (hxi0 : 0 ≤ xi) :
    ∫ ω, Real.exp (-(theta * r ^ alpha * (planarPowerLawShotNoise M alpha ω).toReal)) ∂P =
      Real.exp (-(lam * spatialInterfIntegral r alpha theta * p * xi)) := by
  have hα0 : 0 < alpha := by linarith
  have hs0 : 0 ≤ theta * r ^ alpha := mul_nonneg htheta.le (Real.rpow_nonneg hr.le alpha)
  have hlap := hM.integral_exp_neg_planarPowerLawShotNoise_expMeasure
    (mul_nonneg (mul_nonneg hlam hp0) hxi0) halpha hs0
  dsimp only at hlap
  have hrpow : (theta * r ^ alpha) ^ (2 / alpha) = r ^ 2 * theta ^ (2 / alpha) := by
    rw [Real.mul_rpow htheta.le (Real.rpow_nonneg hr.le alpha), ← Real.rpow_mul hr.le,
      mul_div_cancel₀ 2 hα0.ne', ← Real.rpow_natCast r 2, Nat.cast_ofNat, mul_comm]
  rw [hlap, hrpow, spatialInterfIntegral_eq_div_normalizedSinc halpha]; congr 2; ring

private lemma favorable_lower_bound_of_dom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {mu_orig mu_fav : Ω → ℝ} {lam r alpha theta p xi : ℝ}
    (hp : 0 < p) (hpos : ∀ᵐ ω ∂P, 0 < mu_orig ω) (hle : ∀ᵐ ω ∂P, mu_orig ω ≤ mu_fav ω)
    (hinv : Integrable (fun ω ↦ (mu_orig ω)⁻¹) P) (hmeas : AEStronglyMeasurable mu_fav P)
    (hm_eq : ∫ ω, mu_fav ω ∂P =
      Real.exp (-(lam * spatialInterfIntegral r alpha theta * p * xi))) :
    favorableAvgAoILowerBound xi p lam r alpha theta ≤
      ∫ ω, condAvgAoIFormula xi p (mu_orig ω) ∂P := by
  have hfav_pos : ∀ᵐ ω ∂P, 0 < mu_fav ω := (hpos.and hle).mono fun _ ⟨h1, h2⟩ ↦ h1.trans_le h2
  have hfav_inv : Integrable (fun ω ↦ (mu_fav ω)⁻¹) P := by
    refine hinv.mono' hmeas.aemeasurable.inv.aestronglyMeasurable ?_
    filter_upwards [hpos, hle] with ω h1 h2
    rw [Real.norm_of_nonneg (inv_pos.mpr (h1.trans_le h2)).le]; exact inv_anti₀ h1 h2
  have hint_aoi : ∀ {f : Ω → ℝ}, Integrable (fun ω ↦ (f ω)⁻¹) P →
      Integrable (fun ω ↦ condAvgAoIFormula xi p (f ω)) P := fun {f} hf ↦ by
    rw [show (fun ω ↦ condAvgAoIFormula xi p (f ω)) = fun ω ↦ (1 / xi - 1) + p⁻¹ * (f ω)⁻¹ by
      ext ω; simp only [condAvgAoIFormula_apply]; ring]
    exact (integrable_const _).add (hf.const_mul p⁻¹)
  calc favorableAvgAoILowerBound xi p lam r alpha theta
      = condAvgAoIFormula xi p (∫ ω, mu_fav ω ∂P) := by
          rw [hm_eq, favorableAvgAoILowerBound_apply, condAvgAoIFormula_apply,
            Real.exp_neg, one_div, one_div, mul_inv, inv_inv, div_eq_mul_inv]; ring
    _ ≤ ∫ ω, condAvgAoIFormula xi p (mu_fav ω) ∂P :=
        condAvgAoIFormula_integral_le_integral_condAvgAoIFormula hp hfav_pos
          (hm_eq.symm ▸ Real.exp_pos _) hfav_inv
    _ ≤ ∫ ω, condAvgAoIFormula xi p (mu_orig ω) ∂P :=
        integral_mono_ae (hint_aoi hfav_inv) (hint_aoi hinv)
          ((hpos.and hle).mono fun _ ⟨h1, h2⟩ ↦ condAvgAoIFormula_antitone_mu hp h1 h2)

/-- Combined favorable-system lower bound on the expected conditional average AoI via
`favProduct`: whenever `0 < mu_orig ω <= favProduct theta r alpha p xi (N ω)` a.e. under a
planar PPP `N` of intensity `lam`, `favorableAvgAoILowerBound xi p lam r alpha theta <=
∫ ω, condAvgAoIFormula xi p (mu_orig ω) ∂P`. -/
theorem favorableAvgAoILowerBound_le_integral_condAvgAoIFormula {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (EuclideanSpace ℝ (Fin 2))} {mu_orig : Ω → ℝ}
    {lam theta r alpha p xi : ℝ}
    (hN : IsPoissonRandomMeasure P N
      (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))))
    (hlam : 0 ≤ lam) (htheta : 0 < theta) (hr : 0 < r) (halpha : 2 < alpha)
    (hp : 0 < p) (hp1 : p ≤ 1) (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hpos : ∀ᵐ ω ∂P, 0 < mu_orig ω)
    (hle : ∀ᵐ ω ∂P, mu_orig ω ≤ favProduct theta r alpha p xi (N ω))
    (hinv : Integrable (fun ω ↦ (mu_orig ω)⁻¹) P) :
    favorableAvgAoILowerBound xi p lam r alpha theta ≤
      ∫ ω, condAvgAoIFormula xi p (mu_orig ω) ∂P := by
  let _ := hN.isProbabilityMeasure
  exact favorable_lower_bound_of_dom hp hpos hle hinv
    ((measurable_favProduct theta r alpha p xi).comp hN.measurable).aestronglyMeasurable
    (integral_favProduct_ppp hN hlam htheta hr halpha hp.le hp1 hxi0.le hxi1)

/-- Non-vacuity witness for `favorableAvgAoILowerBound_le_integral_condAvgAoIFormula` at
`(lam, theta, r, alpha, p, xi) = (1, 1, 1, 4, 1 / 2, 1 / 2)` with `mu_orig = favProduct`, showing
`0 < mu_orig` a.e. and `Integrable (fun ω ↦ (mu_orig ω)⁻¹) P` under the unit planar PPP. -/
theorem exists_favorableAvgAoILowerBound_nonvacuous_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (N : Ω → Measure (EuclideanSpace ℝ (Fin 2))) (mu_orig : Ω → ℝ),
      IsPoissonRandomMeasure P N
        (ENNReal.ofReal 1 • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ᵐ ω ∂P, 0 < mu_orig ω) ∧
      (∀ᵐ ω ∂P, mu_orig ω ≤ favProduct 1 1 4 (1 / 2) (1 / 2) (N ω)) ∧
      Integrable (fun ω ↦ (mu_orig ω)⁻¹) P ∧
      favorableAvgAoILowerBound (1 / 2) (1 / 2) 1 1 4 1 ≤
        ∫ ω, condAvgAoIFormula (1 / 2) (1 / 2) (mu_orig ω) ∂P := by
  classical
  let Λ : Measure (EuclideanSpace ℝ (Fin 2)) := ENNReal.ofReal 1 • volume
  have hΛ : Λ = volume := by simp [Λ]
  have _ : SigmaFinite Λ := hΛ ▸ inferInstance
  let P : Measure (Measure (EuclideanSpace ℝ (Fin 2))) := Λ.poissonLaw
  have hN : IsPoissonRandomMeasure P id Λ := isPoissonRandomMeasure_poissonLaw Λ
  let _ : IsProbabilityMeasure P := hN.isProbabilityMeasure
  let mu_orig := favProduct 1 1 4 (1 / 2) (1 / 2)
  let g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x ↦
    if 1 - (1 / 2 : ℝ) * (1 / 2) / (1 + ‖x‖ ^ (4 : ℝ) / (1 * (1 : ℝ) ^ (4 : ℝ))) ≤ 0
    then (⊤ : ℝ≥0∞)
    else ENNReal.ofReal (-Real.log
      (1 - (1 / 2 : ℝ) * (1 / 2) / (1 + ‖x‖ ^ (4 : ℝ) / (1 * (1 : ℝ) ^ (4 : ℝ)))))
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦
    {x | (k : ℝ) ≤ ‖x‖ ∧ ‖x‖ < (k : ℝ) + 1}
  let c : ℕ → ℝ := fun k ↦ 1 / (3 * (max (k : ℝ) 1) ^ 4)
  have hc_pos (k : ℕ) : 0 < c k := by positivity
  have hS_meas (k : ℕ) : MeasurableSet (S k) :=
    (measurableSet_le measurable_const continuous_norm.measurable).inter
      (measurableSet_lt continuous_norm.measurable measurable_const)
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    have hlt {m n : ℕ} (hmn : m < n) : Disjoint (S m) (S n) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by
        have hmn' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
        linarith [hx1.2, hx2.1]
    exact fun _ _ hij ↦ (lt_or_gt_of_ne hij).elim hlt fun h ↦ (hlt h).symm
  have hS_cov : ⋃ k : ℕ, S k = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦
    Set.mem_iUnion.mpr ⟨⌊‖x‖⌋₊, Nat.floor_le (norm_nonneg x), Nat.lt_floor_add_one ‖x‖⟩
  have hg_le (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ S k) :
      g x ≤ ENNReal.ofReal (c k) := by
    have hnorm4 : (0 : ℝ) ≤ ‖x‖ ^ (4 : ℝ) := Real.rpow_nonneg (norm_nonneg x) 4
    let t : ℝ := (1 / 4 : ℝ) / (1 + ‖x‖ ^ (4 : ℝ))
    have ht0 : 0 < t := by positivity
    have ht14 : t ≤ 1 / 4 := div_le_self (by norm_num) (by linarith)
    have hu_eq : 1 - (1 / 2 : ℝ) * (1 / 2) / (1 + ‖x‖ ^ (4 : ℝ) / (1 * (1 : ℝ) ^ (4 : ℝ))) =
        1 - t := by norm_num [t]
    have hg_eq : g x = ENNReal.ofReal (-Real.log (1 - t)) := by
      dsimp only [g]; rw [hu_eq, ite_eq_right (by linarith : ¬ (1 - t ≤ 0))]
    rw [hg_eq]; refine ENNReal.ofReal_le_ofReal ?_
    have hlog : -Real.log (1 - t) ≤ (1 - t)⁻¹ - 1 := by
      rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith))
    have hdiv : (1 - t)⁻¹ - 1 ≤ 1 / (3 * (1 + ‖x‖ ^ (4 : ℝ))) := by
      have hid : (1 - t)⁻¹ - 1 = t / (1 - t) := by
        field_simp [(by linarith : 1 - t ≠ 0)]; ring
      have ht_le : t / (1 - t) ≤ t / (3 / 4) :=
        div_le_div_of_nonneg_left ht0.le (by norm_num) (by linarith)
      have heq3 : t / (3 / 4) = 1 / (3 * (1 + ‖x‖ ^ (4 : ℝ))) := by
        dsimp only [t]; field_simp
      linarith
    refine hlog.trans (hdiv.trans ?_)
    by_cases hk : k = 0
    · subst hk; simp only [c, Nat.cast_zero, max_eq_right zero_le_one, one_pow, mul_one]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      have hpow : (k : ℝ) ^ 4 ≤ ‖x‖ ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact pow_le_pow_left₀ (by linarith) hx.1 4
      simp only [c, max_eq_left hk1]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hS_sub (k : ℕ) : S k ⊆ Metric.closedBall 0 ((k : ℝ) + 1) := fun _ hx ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx.2.le
  have hΛ_lt (k : ℕ) : Λ (S k) < ∞ := by
    refine (measure_mono (hS_sub k)).trans_lt ?_
    rw [hΛ, EuclideanSpace.volume_closedBall_fin_two]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  let r : ℕ → ℝ≥0 := fun k ↦ (Λ (S k)).toNNReal
  have hr_eq (k : ℕ) : (r k : ℝ≥0∞) = Λ (S k) := ENNReal.coe_toNNReal (hΛ_lt k).ne
  let a : Measure (EuclideanSpace ℝ (Fin 2)) → ℕ → ℝ≥0∞ := fun ν k ↦ ENNReal.ofReal (c k) * ν (S k)
  have hlint_le (ν : Measure (EuclideanSpace ℝ (Fin 2))) :
      ∫⁻ x, g x ∂ν ≤ ∑' k : ℕ, a ν k := by
    have hpt : g ≤ fun x ↦ ∑' k : ℕ, (S k).indicator (fun _ ↦ ENNReal.ofReal (c k)) x := fun x ↦ by
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hS_cov ▸ Set.mem_univ x)
      exact (hg_le k x hk).trans (by
        simpa [Set.indicator_of_mem hk] using
          le_tsum (fun m ↦ (S m).indicator (fun _ ↦ ENNReal.ofReal (c m)) x) k)
    calc ∫⁻ x, g x ∂ν
        ≤ ∫⁻ x, ∑' k : ℕ, (S k).indicator (fun _ ↦ ENNReal.ofReal (c k)) x ∂ν :=
          lintegral_mono hpt
      _ = ∑' k : ℕ, ∫⁻ x, (S k).indicator (fun _ ↦ ENNReal.ofReal (c k)) x ∂ν :=
          lintegral_tsum fun k ↦ (measurable_const.indicator (hS_meas k)).aemeasurable
      _ = ∑' k : ℕ, a ν k := tsum_congr fun k ↦ by
          rw [lintegral_indicator (hS_meas k), lintegral_const, Measure.restrict_apply_univ]
  let F : ℕ → Measure (EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞ :=
    fun n ν ↦ (ENNReal.expNeg (∑ k ∈ Finset.range n, a ν k) : ℝ≥0∞)⁻¹
  let F_lim : Measure (EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞ :=
    fun ν ↦ (ENNReal.expNeg (∑' k : ℕ, a ν k) : ℝ≥0∞)⁻¹
  have hF_mono : Monotone F := fun _ _ hmn ν ↦ by
    dsimp only [F]; rw [ENNReal.inv_le_inv, ENNReal.coe_le_coe]
    exact ENNReal.antitone_expNeg (Finset.sum_le_sum_of_subset (Finset.range_mono hmn))
  have hF_sup (ν : Measure (EuclideanSpace ℝ (Fin 2))) : ⨆ n, F n ν = F_lim ν :=
    tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hmn ↦ hF_mono hmn ν)
      (tendsto_inv_iff.mpr ((ENNReal.continuous_coe.comp
        ENNReal.continuous_expNeg).continuousAt.tendsto.comp
        (CompleteLattice.summable (f := a ν)).hasSum.tendsto_sum_nat))
  have hF_meas (n : ℕ) : Measurable (F n) := by
    dsimp only [F]
    exact Measurable.inv (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (Finset.measurable_fun_sum _ fun k _ ↦ measurable_const.mul (Measure.measurable_coe
        (hS_meas k)))))
  let φ : ℕ → ℝ≥0∞ → ℝ≥0∞ := fun k v ↦ ENNReal.ofReal (Real.exp (c k * (⌊v.toNNReal⌋₊ : ℝ)))
  have hφ_meas (k : ℕ) : Measurable (φ k) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul
      (measurable_from_top.comp (Measurable.nat_floor ENNReal.measurable_toNNReal))))
  let b : ℕ → ℝ := fun k ↦ (Real.exp (c k) - 1) * (r k : ℝ)
  have hb_nn (k : ℕ) : 0 ≤ b k :=
    mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (hc_pos k).le)) (NNReal.coe_nonneg _)
  have hsum_b : Summable b := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun k ↦ hb_nn (k + 1)) (fun k ↦ ?_)
      (((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective
        Nat.succ_injective).mul_left (8 * Real.pi / 3))
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hc_le12 : c (k + 1) ≤ 1 / 2 := by
      have hmax : (1 : ℝ) ≤ (max ((k + 1 : ℕ) : ℝ) 1) ^ 4 := one_le_pow₀ (le_max_right _ _)
      calc c (k + 1) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        _ ≤ 1 / 2 := by norm_num
    have hexp_sub : Real.exp (c (k + 1)) - 1 ≤ 2 * c (k + 1) := by
      have h1 : 1 - c (k + 1) ≤ (Real.exp (c (k + 1)))⁻¹ := by
        simpa only [Real.exp_neg, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-c (k + 1))
      have h2 : Real.exp (c (k + 1)) ≤ (1 - c (k + 1))⁻¹ := by
        simpa using inv_anti₀ (by linarith) h1
      have h3 : Real.exp (c (k + 1)) - 1 ≤ c (k + 1) / (1 - c (k + 1)) :=
        (sub_le_sub_right h2 1).trans_eq
          (by field_simp [(by linarith : 1 - c (k + 1) ≠ 0)]; ring)
      exact h3.trans ((div_le_div_of_nonneg_left (hc_pos _).le (by norm_num)
        (by linarith : (1 / 2 : ℝ) ≤ 1 - c (k + 1))).trans_eq (by ring))
    have hr_le : (r (k + 1) : ℝ) ≤ 4 * Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have hsub : Λ (S (k + 1)) ≤
          (volume : Measure (EuclideanSpace ℝ (Fin 2)))
            (Metric.closedBall 0 (((k + 1 : ℕ) : ℝ) + 1)) := by
        rw [hΛ]; exact measure_mono (hS_sub (k + 1))
      have htoReal : (r (k + 1) : ℝ) ≤
          ((volume : Measure (EuclideanSpace ℝ (Fin 2)))
            (Metric.closedBall 0 (((k + 1 : ℕ) : ℝ) + 1))).toReal := by
        rw [← ENNReal.coe_toReal, hr_eq]
        exact ENNReal.toReal_mono
          (by rw [EuclideanSpace.volume_closedBall_fin_two]; finiteness) hsub
      rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
        ← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal Real.pi_pos.le] at htoReal
      refine htoReal.trans ?_
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hk2 : (((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ (2 * ((k + 1 : ℕ) : ℝ)) ^ 2 :=
        sq_le_sq' (by linarith) (by linarith)
      nlinarith [Real.pi_pos]
    have hck_eq : c (k + 1) = 1 / (3 * ((k + 1 : ℕ) : ℝ) ^ 4) := by simp [c]
    calc b (k + 1)
        ≤ (2 * c (k + 1)) * (4 * Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul hexp_sub hr_le (NNReal.coe_nonneg _) (by linarith [hc_pos (k + 1)])
      _ = (8 * Real.pi / 3) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
          rw [hck_eq]; field_simp [hk1_pos.ne']; ring
  have hF_int_le (n : ℕ) : ∫⁻ ν, F n ν ∂P ≤ ENNReal.ofReal (Real.exp (∑' k : ℕ, b k)) := by
    have hae_fin : ∀ᵐ ν ∂P, ∀ k ∈ Finset.range n, (⌊(ν (S k)).toNNReal⌋₊ : ℝ≥0∞) = ν (S k) :=
      (ae_ball_iff (Finset.finite_toSet (Finset.range n)).countable).mpr fun k _ ↦
        hN.ae_natCast_natFloor_eq (hS_meas k) (hΛ_lt k)
    have hFeq : F n =ᵐ[P] fun ν ↦ ∏ k ∈ Finset.range n, φ k (ν (S k)) := by
      filter_upwards [hae_fin] with ν hν
      have ha_eq (k : ℕ) (hk : k ∈ Finset.range n) :
          a ν k = ENNReal.ofReal (c k * (⌊(ν (S k)).toNNReal⌋₊ : ℝ)) := by
        dsimp only [a]; rw [← hν k hk, ENNReal.ofReal_mul (hc_pos k).le]; congr 1; simp
      let y : ℝ := ∑ k ∈ Finset.range n, c k * (⌊(ν (S k)).toNNReal⌋₊ : ℝ)
      have hy : 0 ≤ y := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hc_pos k).le (Nat.cast_nonneg _)
      have hsum_a : ∑ k ∈ Finset.range n, a ν k = ENNReal.ofReal y := by
        rw [Finset.sum_congr rfl ha_eq, ← ENNReal.ofReal_sum_of_nonneg
          fun k _ ↦ mul_nonneg (hc_pos k).le (Nat.cast_nonneg _)]
      have hexp_inv :
          (ENNReal.expNeg (ENNReal.ofReal y) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (Real.exp y) := by
        rw [← ENNReal.ofReal_coe_nnreal, coe_expNeg_eq_ofReal_exp hy, Real.exp_neg,
          ENNReal.ofReal_inv_of_pos (Real.exp_pos y), inv_inv]
      rw [show F n ν = (ENNReal.expNeg (ENNReal.ofReal y) : ℝ≥0∞)⁻¹ from by simp [F, hsum_a],
        hexp_inv, show Real.exp y =
          ∏ k ∈ Finset.range n, Real.exp (c k * (⌊(ν (S k)).toNNReal⌋₊ : ℝ))
          from Real.exp_sum _ _,
        ENNReal.ofReal_prod_of_nonneg fun k _ ↦ (Real.exp_pos _).le]
    have hind : iIndepFun (fun (k : Fin n) ν ↦ φ k.1 (ν (S k.1))) P :=
      (hN.iIndepFun (fun k : Fin n ↦ hS_meas k.1) (fun k : Fin n ↦ hΛ_lt k.1)
        (fun _ _ hij ↦ hS_disj (Fin.val_ne_of_ne hij))).comp (fun k : Fin n ↦ φ k.1)
        (fun k : Fin n ↦ hφ_meas k.1)
    have hprod_int : ∫⁻ ν, ∏ k ∈ Finset.range n, φ k (ν (S k)) ∂P =
        ∏ k ∈ Finset.range n, ∫⁻ ν, φ k (ν (S k)) ∂P := by
      have hfin :
          (fun ν : Measure (EuclideanSpace ℝ (Fin 2)) ↦ ∏ k ∈ Finset.range n, φ k (ν (S k))) =
          fun ν : Measure (EuclideanSpace ℝ (Fin 2)) ↦ ∏ k : Fin n, φ k.1 (ν (S k.1)) :=
        funext fun _ ↦ (Fin.prod_univ_eq_prod_range _ n).symm
      rw [hfin, lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
        (fun (k : Fin n) (ν : Measure (EuclideanSpace ℝ (Fin 2))) ↦ φ k.1 (ν (S k.1))) hind
        (fun k ↦ (hφ_meas k.1).comp (Measure.measurable_coe (hS_meas k.1))),
        Fin.prod_univ_eq_prod_range (fun k ↦ ∫⁻ ν, φ k (ν (S k)) ∂P) n]
    have hfac_eq (k : ℕ) : ∫⁻ ν, φ k (ν (S k)) ∂P = ENNReal.ofReal (Real.exp (b k)) := by
      have hcomp : (fun ν : Measure (EuclideanSpace ℝ (Fin 2)) ↦ φ k (ν (S k))) =
          fun ν ↦ ENNReal.ofReal ((Real.exp (c k)) ^ ⌊(ν (S k)).toNNReal⌋₊) := by
        ext ν; simp [φ, ← Real.exp_nat_mul, mul_comm]
      have hlaw := (hN.hasLaw_natFloor (hS_meas k) (hΛ_lt k)).lintegral_comp
        (ENNReal.measurable_ofReal.comp ((measurable_const.pow measurable_id) :
          Measurable fun m : ℕ ↦ (Real.exp (c k)) ^ m)).aemeasurable
      simp only [Function.comp_def, id_eq] at hlaw
      rw [hcomp, hlaw]
      exact lintegral_ofReal_poissonMeasure (fun _ ↦ by positivity) (Λ (S k)).toNNReal
        (hasSum_pow_poissonMeasure _ (Real.exp (c k)))
    rw [lintegral_congr_ae hFeq, hprod_int, Finset.prod_congr rfl fun k _ ↦ hfac_eq k,
      ← ENNReal.ofReal_prod_of_nonneg fun k _ ↦ (Real.exp_pos _).le, ← Real.exp_sum]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (hsum_b.sum_le_tsum (Finset.range n) (fun _ _ ↦ hb_nn _)))
  have hlim_lt : ∫⁻ ν, F_lim ν ∂P < ⊤ := by
    rw [show F_lim = fun ν ↦ ⨆ n, F n ν from funext fun ν ↦ (hF_sup ν).symm,
      lintegral_iSup hF_meas hF_mono]
    exact (iSup_le hF_int_le).trans_lt ENNReal.ofReal_lt_top
  have htot_lt : ∫⁻ ν, (ENNReal.expNeg (∫⁻ x, g x ∂ν) : ℝ≥0∞)⁻¹ ∂P < ⊤ :=
    (lintegral_mono fun ν ↦ by
      dsimp only [F_lim]; rw [ENNReal.inv_le_inv, ENNReal.coe_le_coe]
      exact ENNReal.antitone_expNeg (hlint_le ν)).trans_lt hlim_lt
  have hg_meas : Measurable g := by
    have hfac : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦
        1 - (1 / 2 : ℝ) * (1 / 2) / (1 + ‖x‖ ^ (4 : ℝ) / (1 * (1 : ℝ) ^ (4 : ℝ))) :=
      measurable_const.sub (measurable_const.div
        (measurable_const.add ((continuous_norm.measurable.pow_const 4).div_const _)))
    exact Measurable.ite (measurableSet_le hfac measurable_const) measurable_const
      hfac.log.neg.ennreal_ofReal
  have hpos : ∀ᵐ ν ∂P, 0 < mu_orig ν := by
    filter_upwards [ae_lt_top (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (Measure.measurable_lintegral hg_meas))).inv htot_lt.ne] with ν hν
    by_contra hle; push Not at hle
    have h0 : ENNReal.expNeg (∫⁻ x, g x ∂ν) = 0 :=
      NNReal.coe_eq_zero.mp (le_antisymm hle (NNReal.coe_nonneg _))
    simp [h0] at hν
  have hinv : Integrable (fun ν ↦ (mu_orig ν)⁻¹) P := by
    refine ⟨((measurable_favProduct 1 1 4 (1 / 2) (1 / 2)).comp
      measurable_id).inv.aestronglyMeasurable, (lintegral_mono fun ν ↦ ?_).trans_lt htot_lt⟩
    have hmu_nn : 0 ≤ mu_orig ν := (favProduct_nonneg_le_one 1 1 4 (1 / 2) (1 / 2) ν).1
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr hmu_nn)]
    by_cases hz : mu_orig ν = 0
    · simp [hz]
    · have hmu_pos : 0 < mu_orig ν := lt_of_le_of_ne hmu_nn (Ne.symm hz)
      have h_eq : ENNReal.ofReal (mu_orig ν) = (ENNReal.expNeg (∫⁻ x, g x ∂ν) : ℝ≥0∞) := by
        dsimp only [mu_orig, favProduct, g]; exact ENNReal.ofReal_coe_nnreal
      rw [ENNReal.ofReal_inv_of_pos hmu_pos, h_eq]
  exact ⟨Measure (EuclideanSpace ℝ (Fin 2)), inferInstance, P, id, mu_orig, hN, hpos,
    ae_of_all _ fun _ ↦ le_rfl, hinv, favorableAvgAoILowerBound_le_integral_condAvgAoIFormula
      hN (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hpos (ae_of_all _ fun _ ↦ le_rfl) hinv⟩

/-! ### Critical deployment density threshold and ALOHA optimization -/

/-- Critical deployment density threshold
`lam0 = lambertW p / (p * spatialInterfIntegral r alpha theta)` characterizing when the
favorable-system lower bound ceases to be monotonically decreasing in `xi`. -/
def aoiDensityThreshold (p r alpha theta : ℝ) : ℝ :=
  Real.lambertW p / (p * spatialInterfIntegral r alpha theta)

/-- Defining equation for `aoiDensityThreshold`. -/
theorem aoiDensityThreshold_def (p r alpha theta : ℝ) :
    aoiDensityThreshold p r alpha theta =
      Real.lambertW p / (p * spatialInterfIntegral r alpha theta) := (rfl)

/-- Applied formula for `aoiDensityThreshold`. -/
@[simp]
theorem aoiDensityThreshold_apply (p r alpha theta : ℝ) :
    aoiDensityThreshold p r alpha theta =
      Real.lambertW p / (p * spatialInterfIntegral r alpha theta) := (rfl)

/-- Positivity of `aoiDensityThreshold` for `0 < p`, `0 < r`, `2 < alpha`, `0 < theta`. -/
theorem aoiDensityThreshold_pos {p r alpha theta : ℝ} (hp : 0 < p) (hr : 0 < r)
    (halpha : 2 < alpha) (htheta : 0 < theta) :
    0 < aoiDensityThreshold p r alpha theta := by
  rw [aoiDensityThreshold_def]
  exact div_pos (Real.lambertW_pos hp) (mul_pos hp (spatialInterfIntegral_pos hr halpha htheta))

/-- Derivative of `xi ↦ favorableAvgAoILowerBound xi p lam r alpha theta` for `p ≠ 0` and
`xi ≠ 0`. -/
theorem hasDerivAt_favorableAvgAoILowerBound_xi {xi p lam r alpha theta : ℝ}
    (hp : p ≠ 0) (hxi : xi ≠ 0) :
    HasDerivAt (fun t ↦ favorableAvgAoILowerBound t p lam r alpha theta)
      (-1 / xi ^ 2 + lam * spatialInterfIntegral r alpha theta *
        Real.exp (lam * spatialInterfIntegral r alpha theta * p * xi)) xi := by
  let C : ℝ := spatialInterfIntegral r alpha theta
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 / t - 1) (-1 / xi ^ 2) xi := by
    simpa only [one_div, neg_div] using (hasDerivAt_inv hxi).sub_const (1 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (lam * C * p * t) / p)
      (lam * C * Real.exp (lam * C * p * xi)) xi := by
    have hlin : HasDerivAt (fun t : ℝ ↦ lam * C * p * t) (lam * C * p) xi := by
      simpa using (hasDerivAt_id' xi).const_mul (lam * C * p)
    convert hlin.exp.div_const p using 1; field_simp [hp]
  exact h1.add h2

/-- Strict monotonicity of `xi ↦ ∂Z/∂xi` on `(0, ∞)` for `0 < p`, `0 ≤ lam`, `0 < r`,
`2 < alpha`, `0 < theta`. -/
theorem strictMonoOn_deriv_favorableAvgAoILowerBound_xi {p lam r alpha theta : ℝ}
    (hp : 0 < p) (hlam : 0 ≤ lam) (hr : 0 < r) (halpha : 2 < alpha) (htheta : 0 < theta) :
    StrictMonoOn
      (fun xi ↦ -1 / xi ^ 2 + lam * spatialInterfIntegral r alpha theta *
        Real.exp (lam * spatialInterfIntegral r alpha theta * p * xi))
      (Set.Ioi 0) := by
  let C : ℝ := spatialInterfIntegral r alpha theta
  have hC : 0 < C := spatialInterfIntegral_pos hr halpha htheta
  intro x hx y _ hxy
  have hinv : -1 / x ^ 2 < -1 / y ^ 2 := by
    rw [neg_div, neg_div, neg_lt_neg_iff]
    exact one_div_lt_one_div_of_lt (sq_pos_of_pos hx)
      (sq_lt_sq' (by linarith [mem_Ioi.mp hx]) hxy)
  have hexp : lam * C * Real.exp (lam * C * p * x) ≤ lam * C * Real.exp (lam * C * p * y) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hxy.le (by positivity))) (mul_nonneg hlam hC.le)
  linarith

/-- At `xi = 1`, `∂Z/∂xi ≤ 0` if and only if `lam ≤ aoiDensityThreshold p r alpha theta`. -/
theorem deriv_at_one_favorableAvgAoILowerBound_le_zero_iff {p lam r alpha theta : ℝ}
    (hp : 0 < p) (hlam : 0 ≤ lam) (hr : 0 < r) (halpha : 2 < alpha) (htheta : 0 < theta) :
    -1 + lam * spatialInterfIntegral r alpha theta *
        Real.exp (lam * spatialInterfIntegral r alpha theta * p) ≤ 0 ↔
      lam ≤ aoiDensityThreshold p r alpha theta := by
  let C : ℝ := spatialInterfIntegral r alpha theta
  have hC : 0 < C := spatialInterfIntegral_pos hr halpha htheta
  calc -1 + lam * C * Real.exp (lam * C * p) ≤ 0
      ↔ lam * C * Real.exp (lam * C * p) ≤ 1 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    _ ↔ (lam * C * p) * Real.exp (lam * C * p) ≤ p := by
        rw [← mul_le_mul_iff_left₀ hp]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    _ ↔ lam * C * p ≤ Real.lambertW p :=
        (Real.le_lambertW_iff (by linarith [Real.exp_pos (-1)])
          (by linarith [mul_nonneg (mul_nonneg hlam hC.le) hp.le])).symm
    _ ↔ lam * (p * C) ≤ Real.lambertW p := by ring_nf
    _ ↔ lam ≤ Real.lambertW p / (p * C) := (le_div_iff₀ (mul_pos hp hC)).symm
    _ ↔ lam ≤ aoiDensityThreshold p r alpha theta := by rw [aoiDensityThreshold_def]

/-- Strict inequality characterization at `xi = 1`: `0 < ∂Z/∂xi|_{xi=1}` if and only if
`aoiDensityThreshold p r alpha theta < lam`. -/
theorem zero_lt_deriv_at_one_favorableAvgAoILowerBound_iff {p lam r alpha theta : ℝ}
    (hp : 0 < p) (hlam : 0 ≤ lam) (hr : 0 < r) (halpha : 2 < alpha) (htheta : 0 < theta) :
    0 < -1 + lam * spatialInterfIntegral r alpha theta *
        Real.exp (lam * spatialInterfIntegral r alpha theta * p) ↔
      aoiDensityThreshold p r alpha theta < lam := by
  rw [← not_le, ← not_le]
  exact not_congr (deriv_at_one_favorableAvgAoILowerBound_le_zero_iff hp hlam hr halpha htheta)

/-- When `0 ≤ lam ≤ aoiDensityThreshold p r alpha theta`, `xi ↦ favorableAvgAoILowerBound xi p
lam r alpha theta` is strictly decreasing on `(0, 1]`. -/
theorem strictAntiOn_favorableAvgAoILowerBound_of_le_threshold {p lam r alpha theta : ℝ}
    (hp : 0 < p) (hlam : 0 ≤ lam) (hr : 0 < r) (halpha : 2 < alpha) (htheta : 0 < theta)
    (hlam_le : lam ≤ aoiDensityThreshold p r alpha theta) :
    StrictAntiOn (fun xi ↦ favorableAvgAoILowerBound xi p lam r alpha theta) (Set.Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) (fun _ hxi ↦
    (hasDerivAt_favorableAvgAoILowerBound_xi hp.ne' hxi.1.ne').continuousAt.continuousWithinAt)
    fun xi hxi ↦ ?_
  rw [interior_Ioc] at hxi; rw [(hasDerivAt_favorableAvgAoILowerBound_xi hp.ne' hxi.1.ne').deriv]
  have h1 := (deriv_at_one_favorableAvgAoILowerBound_le_zero_iff hp hlam hr halpha htheta).mpr
    hlam_le
  have hlt := (strictMonoOn_deriv_favorableAvgAoILowerBound_xi hp hlam hr halpha htheta)
    hxi.1 (mem_Ioi.mpr zero_lt_one) hxi.2
  simp only [one_pow, div_one, mul_one] at hlt h1; linarith

/-- When `aoiDensityThreshold p r alpha theta < lam`, the derivative `∂Z/∂xi` has a unique root
in `(0, 1)`. -/
theorem existsUnique_zero_deriv_favorableAvgAoILowerBound_of_threshold_lt
    {p lam r alpha theta : ℝ} (hp : 0 < p) (hr : 0 < r) (halpha : 2 < alpha)
    (htheta : 0 < theta) (hlam_gt : aoiDensityThreshold p r alpha theta < lam) :
    ∃! xiStar : ℝ, xiStar ∈ Set.Ioo (0 : ℝ) 1 ∧
      deriv (fun xi ↦ favorableAvgAoILowerBound xi p lam r alpha theta) xiStar = 0 := by
  have hlam : 0 < lam := (aoiDensityThreshold_pos hp hr halpha htheta).trans hlam_gt
  let C : ℝ := spatialInterfIntegral r alpha theta
  have hC : 0 < C := spatialInterfIntegral_pos hr halpha htheta
  let g : ℝ → ℝ := fun xi ↦ -1 / xi ^ 2 + lam * C * Real.exp (lam * C * p * xi)
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    (continuousOn_const.div (continuous_pow 2).continuousOn fun _ hx ↦
      pow_ne_zero 2 (mem_Ioi.mp hx).ne').add ((continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn)
  have hg_one : 0 < g 1 := by
    simpa [g, C] using (zero_lt_deriv_at_one_favorableAvgAoILowerBound_iff
      hp hlam.le hr halpha htheta).mpr hlam_gt
  let K : ℝ := lam * C * Real.exp (lam * C * p); let xi0 : ℝ := 1 / (K + 2)
  have hK : 0 ≤ K := by positivity
  have hxi0_pos : 0 < xi0 := one_div_pos.mpr (by linarith)
  have hxi0_lt : xi0 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hg_xi0 : g xi0 < 0 := by
    have hexp_le : lam * C * Real.exp (lam * C * p * xi0) ≤ K := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hxi0_lt.le)) (by positivity)
    have hinv_gt : K < 1 / xi0 ^ 2 := by
      rw [show (1 / xi0 ^ 2 : ℝ) = (K + 2) ^ 2 by simp [xi0, one_div]]; nlinarith
    dsimp [g]; rw [neg_div]; linarith
  obtain ⟨xiStar, hxiStar_mem, hxiStar_eq⟩ := intermediate_value_Icc hxi0_lt.le
    (hg_cont.mono fun _ hx ↦ hxi0_pos.trans_le hx.1) ⟨hg_xi0.le, hg_one.le⟩
  have hxiStar_pos : 0 < xiStar := hxi0_pos.trans_le hxiStar_mem.1
  have hmono := strictMonoOn_deriv_favorableAvgAoILowerBound_xi hp hlam.le hr halpha htheta
  refine ⟨xiStar, ⟨⟨hxiStar_pos, (eq_or_lt_of_le hxiStar_mem.2).elim
    (fun h ↦ absurd (h ▸ hxiStar_eq) hg_one.ne') id⟩, ?_⟩, ?_⟩
  · rwa [(hasDerivAt_favorableAvgAoILowerBound_xi hp.ne' hxiStar_pos.ne').deriv]
  · rintro y ⟨hy_mem, hy_eq⟩
    rw [(hasDerivAt_favorableAvgAoILowerBound_xi hp.ne' hy_mem.1.ne').deriv] at hy_eq
    rcases lt_trichotomy y xiStar with hlt | rfl | hgt <;>
      [exact absurd (hy_eq.trans hxiStar_eq.symm) (hmono hy_mem.1 hxiStar_pos hlt).ne; rfl;
       exact absurd (hxiStar_eq.trans hy_eq.symm) (hmono hxiStar_pos hy_mem.1 hgt).ne]

/-- When `aoiDensityThreshold p r alpha theta < lam`, the unique interior stationary point
`xiStar ∈ (0, 1)` strictly beats `xi = 1`, so `xi ↦ favorableAvgAoILowerBound xi p lam r alpha
theta` is not antitone on `(0, 1]`. -/
theorem not_antitoneOn_favorableAvgAoILowerBound_of_threshold_lt
    {p lam r alpha theta : ℝ} (hp : 0 < p) (hr : 0 < r) (halpha : 2 < alpha)
    (htheta : 0 < theta) (hlam_gt : aoiDensityThreshold p r alpha theta < lam) :
    ∃ xiStar ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fun xi ↦ favorableAvgAoILowerBound xi p lam r alpha theta) xiStar = 0 ∧
      (∀ xi ∈ Set.Ioc (0 : ℝ) 1, xi ≠ xiStar →
        favorableAvgAoILowerBound xiStar p lam r alpha theta <
          favorableAvgAoILowerBound xi p lam r alpha theta) ∧
      ¬ AntitoneOn (fun xi ↦ favorableAvgAoILowerBound xi p lam r alpha theta) (Set.Ioc 0 1) := by
  have hlam : 0 < lam := (aoiDensityThreshold_pos hp hr halpha htheta).trans hlam_gt
  obtain ⟨xiStar, ⟨hxiStar_mem, hxiStar_deriv⟩, _⟩ :=
    existsUnique_zero_deriv_favorableAvgAoILowerBound_of_threshold_lt hp hr halpha htheta hlam_gt
  let C : ℝ := spatialInterfIntegral r alpha theta
  have hmono := strictMonoOn_deriv_favorableAvgAoILowerBound_xi hp hlam.le hr halpha htheta
  have hgx : -1 / xiStar ^ 2 + lam * C * Real.exp (lam * C * p * xiStar) = 0 := by
    simpa only [(hasDerivAt_favorableAvgAoILowerBound_xi hp.ne' hxiStar_mem.1.ne').deriv, C] using
      hxiStar_deriv
  have hanti : StrictAntiOn (fun xi ↦ favorableAvgAoILowerBound xi p lam r alpha theta)
      (Set.Ioc 0 xiStar) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 xiStar) (fun _ hxi ↦
      (hasDerivAt_favorableAvgAoILowerBound_xi hp.ne' hxi.1.ne').continuousAt.continuousWithinAt)
      fun xi hxi ↦ ?_
    rw [interior_Ioc] at hxi
    rw [(hasDerivAt_favorableAvgAoILowerBound_xi hp.ne' hxi.1.ne').deriv]
    have hlt := hmono hxi.1 hxiStar_mem.1 hxi.2; dsimp only [C] at hgx; linarith
  have hstr : StrictMonoOn (fun xi ↦ favorableAvgAoILowerBound xi p lam r alpha theta)
      (Set.Icc xiStar 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc xiStar 1) (fun _ hxi ↦
      (hasDerivAt_favorableAvgAoILowerBound_xi hp.ne'
        (hxiStar_mem.1.trans_le hxi.1).ne').continuousAt.continuousWithinAt) fun xi hxi ↦ ?_
    rw [interior_Icc] at hxi; have hxi0 : 0 < xi := hxiStar_mem.1.trans hxi.1
    rw [(hasDerivAt_favorableAvgAoILowerBound_xi hp.ne' hxi0.ne').deriv]
    have hlt := hmono hxiStar_mem.1 hxi0 hxi.1; dsimp only [C] at hgx; linarith
  refine ⟨xiStar, hxiStar_mem, hxiStar_deriv, fun xi hxi hne ↦ ?_, fun hanti_all ↦ ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hanti ⟨hxi.1, hlt.le⟩ ⟨hxiStar_mem.1, le_rfl⟩ hlt
    · exact hstr ⟨le_rfl, hxiStar_mem.2.le⟩ ⟨hgt.le, hxi.2⟩ hgt
  · have hlt1 := hstr ⟨le_rfl, hxiStar_mem.2.le⟩ ⟨hxiStar_mem.2.le, le_rfl⟩ hxiStar_mem.2
    linarith [hanti_all ⟨hxiStar_mem.1, hxiStar_mem.2.le⟩ ⟨zero_lt_one, le_rfl⟩ hxiStar_mem.2.le]

/-- Approximately optimal channel access probability
`p* = min 1 (1 / (xi * lam * spatialInterfIntegral r alpha theta))` minimizing the
favorable-system lower bound `Z(xi, p)`. -/
def approxOptimalAccessProb (xi lam r alpha theta : ℝ) : ℝ :=
  min 1 (1 / (xi * lam * spatialInterfIntegral r alpha theta))

/-- Defining equation for `approxOptimalAccessProb`. -/
theorem approxOptimalAccessProb_def (xi lam r alpha theta : ℝ) :
    approxOptimalAccessProb xi lam r alpha theta =
      min 1 (1 / (xi * lam * spatialInterfIntegral r alpha theta)) := (rfl)

/-- Applied formula for `approxOptimalAccessProb`. -/
@[simp]
theorem approxOptimalAccessProb_apply (xi lam r alpha theta : ℝ) :
    approxOptimalAccessProb xi lam r alpha theta =
      min 1 (1 / (xi * lam * spatialInterfIntegral r alpha theta)) := (rfl)

/-- Membership of `approxOptimalAccessProb xi lam r alpha theta` in `(0, 1]` when `0 < xi`,
`0 < lam`, `0 < r`, `2 < alpha`, `0 < theta`. -/
theorem approxOptimalAccessProb_mem_Ioc {xi lam r alpha theta : ℝ} (hxi : 0 < xi)
    (hlam : 0 < lam) (hr : 0 < r) (halpha : 2 < alpha) (htheta : 0 < theta) :
    approxOptimalAccessProb xi lam r alpha theta ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨lt_min zero_lt_one (one_div_pos.mpr
    (mul_pos (mul_pos hxi hlam) (spatialInterfIntegral_pos hr halpha htheta))), min_le_left 1 _⟩

/-- Derivative of `p ↦ favorableAvgAoILowerBound xi p lam r alpha theta` for `p ≠ 0`. -/
theorem hasDerivAt_favorableAvgAoILowerBound_p {xi p lam r alpha theta : ℝ} (hp : p ≠ 0) :
    HasDerivAt (fun q ↦ favorableAvgAoILowerBound xi q lam r alpha theta)
      ((lam * spatialInterfIntegral r alpha theta * xi * p - 1) *
        Real.exp (lam * spatialInterfIntegral r alpha theta * p * xi) / p ^ 2) p := by
  let C : ℝ := spatialInterfIntegral r alpha theta
  have hnum : HasDerivAt (fun q : ℝ ↦ Real.exp (lam * C * q * xi))
      (Real.exp (lam * C * p * xi) * (lam * C * xi)) p := by
    have harg : HasDerivAt (fun q : ℝ ↦ (lam * C * xi) * q) (lam * C * xi) p := by
      simpa using (hasDerivAt_id' p).const_mul (lam * C * xi)
    convert harg.exp using 1 <;> [ext q; skip] <;> ring_nf
  have hdiv := hnum.div (hasDerivAt_id' p) hp
  change HasDerivAt (fun q ↦ (1 / xi - 1) + Real.exp (lam * C * q * xi) / q) _ p
  convert (hasDerivAt_const p (1 / xi - 1)).add hdiv using 1
  dsimp [C]; field_simp [hp]; ring

/-- Unique minimization of `p ↦ favorableAvgAoILowerBound xi p lam r alpha theta` over
`p ∈ (0, 1]` at `p* = approxOptimalAccessProb xi lam r alpha theta`. -/
theorem approxOptimalAccessProb_unique_min {xi lam r alpha theta : ℝ} (hxi : 0 < xi)
    (hlam : 0 < lam) (hr : 0 < r) (halpha : 2 < alpha) (htheta : 0 < theta) :
    ∀ p ∈ Set.Ioc (0 : ℝ) 1, p ≠ approxOptimalAccessProb xi lam r alpha theta →
      favorableAvgAoILowerBound xi (approxOptimalAccessProb xi lam r alpha theta)
          lam r alpha theta <
        favorableAvgAoILowerBound xi p lam r alpha theta := by
  let C : ℝ := spatialInterfIntegral r alpha theta
  have hK : 0 < xi * lam * C :=
    mul_pos (mul_pos hxi hlam) (spatialInterfIntegral_pos hr halpha htheta)
  let pstar : ℝ := approxOptimalAccessProb xi lam r alpha theta
  have hpstar_mem := approxOptimalAccessProb_mem_Ioc hxi hlam hr halpha htheta
  have hanti : StrictAntiOn (fun q ↦ favorableAvgAoILowerBound xi q lam r alpha theta)
      (Set.Ioc 0 pstar) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 pstar) (fun _ hq ↦
      (hasDerivAt_favorableAvgAoILowerBound_p hq.1.ne').continuousAt.continuousWithinAt)
      fun q hq ↦ ?_
    rw [interior_Ioc] at hq; rw [(hasDerivAt_favorableAvgAoILowerBound_p hq.1.ne').deriv]
    have hmul : lam * C * xi * q < 1 := by
      linarith [(lt_div_iff₀ hK).mp (hq.2.trans_le (min_le_right _ _))]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (sub_neg.mpr hmul) (Real.exp_pos _)) (sq_pos_of_pos hq.1)
  intro p hp hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hanti ⟨hp.1, hlt.le⟩ ⟨hpstar_mem.1, le_rfl⟩ hlt
  · have hpstar_eq : pstar = 1 / (xi * lam * C) := min_eq_right
      (not_le.mp fun hle ↦ by have : pstar = 1 := min_eq_left hle; linarith [hp.2]).le
    have hstr : StrictMonoOn (fun q ↦ favorableAvgAoILowerBound xi q lam r alpha theta)
        (Set.Icc pstar 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc pstar 1) (fun _ hq ↦
        (hasDerivAt_favorableAvgAoILowerBound_p
          (hpstar_mem.1.trans_le hq.1).ne').continuousAt.continuousWithinAt) fun q hq ↦ ?_
      rw [interior_Icc] at hq; have hq0 : 0 < q := hpstar_mem.1.trans hq.1
      rw [(hasDerivAt_favorableAvgAoILowerBound_p hq0.ne').deriv]
      have hmul : 1 < lam * C * xi * q := by linarith [(div_lt_iff₀ hK).mp (hpstar_eq ▸ hq.1)]
      exact div_pos (mul_pos (sub_pos.mpr hmul) (Real.exp_pos _)) (sq_pos_of_pos hq0)
    exact hstr ⟨le_rfl, (hgt.trans_le hp.2).le⟩ ⟨hgt.le, hp.2⟩ hgt

/-- In the noise-limited case `lam = 0`, `p ↦ favorableAvgAoILowerBound xi p 0 r alpha theta`
is strictly decreasing on `(0, 1]`, so `p = 1` minimizes it. -/
theorem strictAntiOn_favorableAvgAoILowerBound_p_zero (xi r alpha theta : ℝ) :
    StrictAntiOn (fun p ↦ favorableAvgAoILowerBound xi p 0 r alpha theta) (Set.Ioc 0 1) := by
  intro p hp q _ hpq
  simp only [favorableAvgAoILowerBound_apply, zero_mul, Real.exp_zero]
  linarith [one_div_lt_one_div_of_lt hp.1 hpq]

end Papers.arxiv_2109_08825
