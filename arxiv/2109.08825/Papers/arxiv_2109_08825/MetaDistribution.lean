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

public import PaperLib.Probability.Cdf.GilPelaez
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2109_08825.Defs
public import Papers.arxiv_2109_08825.SpatialNetwork
public import TauCeti.Probability.Distributions.Beta.Basic

import PaperLib.Probability.PointProcess.KingmanCharacteristic
import PaperLib.Probability.StochasticGeometry.PlanarShotNoise
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Meta-Distribution Fixed Point and Beta Approximation (Theorem 1 and Corollary 1)

Formalizes Section III.B (`thm:Meta_SINR`, `cor:beta_approx`, eqs. (11)–(17)) and Appendices D–E
(`equ:MY_moment`, `equ:MY_reduce`; eqs. (54)–(55), lines 948–999) of `arXiv:2109.08825v1`
(Yang, Arafa, Quek, Poor) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

* **Theorem 1 (`thm:Meta_SINR`, eq. (11))**: proves the exact complex/integer Mellin moment
  formulas (`integral_metaCondSuccessProb_cpow_eq`, `integral_metaCondSuccessProb_pow_eq`) and
  Gil–Pelaez inversion (`tendsto_metaDist_cdf_of_continuousAt`, `metaDist_fixedPoint_eq`)
  characterizing any fixed point `F` (`HasLaw ... F P`); fixed-point existence for all `λ ≥ 0`
  is proved in `MetaDistFixedPoint.lean` (`exists_metaDist_fixedPoint`).
* **Corollary 1 (`cor:beta_approx`, eqs. (12)–(17))**: defines `betaApproxMeasureSeq` /
  `betaApproxPDFSeq` and proves positivity, moment matching, and density equivalence for every
  `n : ℕ`; exact convergence for `ξ = 1`, contraction convergence for small `λ > 0`, and
  subsequential convergence for all `λ > 0` are proved in `BetaApproxConv.lean`.

## Main declarations

* `metaCondSuccessProbFactor`, `metaCondSuccessProb`, `metaCondSuccessProb_finsetSum_dirac`,
  `metaCondSuccessProb_map_mk`: marked-point conditional success probability and network links.
* `metaCharSeriesTerm`, `metaCharFunTransform`, `metaMoment`,
  `integral_metaCondSuccessProb_cpow_eq`, `integral_metaCondSuccessProb_pow_eq`,
  `integral_metaCondSuccessProb_cpow_I_mul_eq`, `tendsto_metaDist_gilPelaezSymmetricCdf`,
  `tendsto_metaDist_cdf_of_continuousAt`, `metaDist_fixedPoint_eq`,
  `exists_metaDist_nonvacuity_witnesses`: Appendix D moments, Campbell series, Theorem 1,
  and non-vacuity witnesses.
* `betaApproxAlpha`, `betaApproxBetaRepaired`, `betaApprox_moment_match`, `etaIterTerm`,
  `betaApproxMoment`, `betaApproxStep`, `etaInitTermRepaired`, `betaApproxInitMeasure`,
  `betaApproxMeasureSeq`, `betaApproxPDFSeq`, `betaApproxMeasureSeq_moments_and_density`,
  `radialCoeff_eq_prod_sin`, `etaInitTermRepaired_eq_integral`,
  `errata_betaApproxBeta_counterexample`, `errata_etaInitTerm_counterexample`:
  repaired Corollary 1 Beta approximation recursion, closed forms, and errata witnesses.

## Source correspondence

* `AoI_RAN_TWC_v3.tex`: Section III.B (lines 389–440,
  eqs. (11)–(17)) and Appendices D–E (`equ:MY_moment`, `equ:MY_reduce`; eqs. (54)–(55),
  lines 948–999).

## Formalization Notes

* Eq. (14) (`L425`): prints `c_n^{(1)} - κ_n²` instead of `c_n^{(2)} - κ_n²` in denominator.
* Eq. (16) (`L433`): prints `η_{n-1}^{(k)}` against `f_n`; aligned via `etaIterTerm`.
* Eq. (17) (`L437`): includes spurious `(-1)^{k+1} π θ^δ` factor; repaired and falsified.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08825

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### Marked conditional transmission success probability and network links -/

/-- Single-interferer conditional success factor for a marked point `(x, t)`. -/
def metaCondSuccessProbFactor (theta r alpha p xi : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  condTxSucProbFactor theta r alpha p (bufferActiveProb xi p z.2) z.1
/-- Defining equation for `metaCondSuccessProbFactor`. -/
theorem metaCondSuccessProbFactor_def (theta r alpha p xi : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × ℝ) : metaCondSuccessProbFactor theta r alpha p xi z =
    condTxSucProbFactor theta r alpha p (bufferActiveProb xi p z.2) z.1 := (rfl)
/-- Applied formula for `metaCondSuccessProbFactor`. -/
@[simp] theorem metaCondSuccessProbFactor_apply (theta r alpha p xi : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × ℝ) : metaCondSuccessProbFactor theta r alpha p xi z =
    condTxSucProbFactor theta r alpha p (bufferActiveProb xi p z.2) z.1 := (rfl)

/-- Explicit rational expansion of `metaCondSuccessProbFactor`. -/
theorem metaCondSuccessProbFactor_eq (theta r alpha p xi : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × ℝ) : metaCondSuccessProbFactor theta r alpha p xi z =
    1 - p * (xi / (xi + (1 - xi) * p * z.2)) / (1 + ‖z.1‖ ^ alpha / (theta * r ^ alpha)) := by
  rw [metaCondSuccessProbFactor_def, condTxSucProbFactor_apply, bufferActiveProb_apply]

/-- Measurability of `z ↦ metaCondSuccessProbFactor theta r alpha p xi z`. -/
@[fun_prop] theorem measurable_metaCondSuccessProbFactor (theta r alpha p xi : ℝ) :
    Measurable (metaCondSuccessProbFactor theta r alpha p xi) := by
  rw [funext (metaCondSuccessProbFactor_eq theta r alpha p xi)]; fun_prop

private lemma bufferActiveProb_pos_and_le_one {xi p t : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hp0 : 0 ≤ p) (ht0 : 0 ≤ t) :
    0 < bufferActiveProb xi p t ∧ bufferActiveProb xi p t ≤ 1 := by
  rw [bufferActiveProb_apply]
  have hnn : 0 ≤ (1 - xi) * p * t := mul_nonneg (mul_nonneg (by linarith) hp0) ht0
  exact ⟨div_pos hxi0 (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩

private lemma one_le_pathLossDenom {theta r alpha : ℝ} (htheta : 0 < theta) (hr : 0 < r)
    (x : EuclideanSpace ℝ (Fin 2)) : 1 ≤ 1 + ‖x‖ ^ alpha / (theta * r ^ alpha) :=
  le_add_of_nonneg_right (div_nonneg (Real.rpow_nonneg (norm_nonneg x) alpha) (by positivity))

/-- Lower bound `1 - p ≤ metaCondSuccessProbFactor` (`0 < θ, r`, `0 < ξ ≤ 1`, `0 ≤ p`, `0 ≤ z.2`).
-/
theorem one_sub_p_le_metaCondSuccessProbFactor {theta r alpha p xi : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p)
    {z : EuclideanSpace ℝ (Fin 2) × ℝ} (hz2 : 0 ≤ z.2) :
    1 - p ≤ metaCondSuccessProbFactor theta r alpha p xi z := by
  have hact := bufferActiveProb_pos_and_le_one hxi0 hxi1 hp0 hz2
  rw [metaCondSuccessProbFactor_def, condTxSucProbFactor_apply, sub_le_sub_iff_left]
  exact (div_le_self (mul_nonneg hp0 hact.1.le)
    (one_le_pathLossDenom htheta hr z.1)).trans (mul_le_of_le_one_right hp0 hact.2)

/-- Upper bound `metaCondSuccessProbFactor ≤ 1`. -/
theorem metaCondSuccessProbFactor_le_one {theta r alpha p xi : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p)
    {z : EuclideanSpace ℝ (Fin 2) × ℝ} (hz2 : 0 ≤ z.2) :
    metaCondSuccessProbFactor theta r alpha p xi z ≤ 1 :=
  condTxSucProbFactor_le_one htheta hr hp0
    (bufferActiveProb_pos_and_le_one hxi0 hxi1 hp0 hz2).1.le z.1

/-- Strict positivity `0 < metaCondSuccessProbFactor` when `0 ≤ p < 1` and `0 ≤ z.2`. -/
theorem metaCondSuccessProbFactor_pos {theta r alpha p xi : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hp1 : p < 1)
    {z : EuclideanSpace ℝ (Fin 2) × ℝ} (hz2 : 0 ≤ z.2) :
    0 < metaCondSuccessProbFactor theta r alpha p xi z :=
  lt_of_lt_of_le (sub_pos.mpr hp1)
    (one_sub_p_le_metaCondSuccessProbFactor htheta hr hxi0 hxi1 hp0 hz2)

/-- Conditional transmission success probability functional on a marked point measure `ν` over
`EuclideanSpace ℝ (Fin 2) × ℝ`, guarded via `ENNReal.expNeg`. -/
def metaCondSuccessProb (theta r alpha rho p xi : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) : ℝ :=
  Real.exp (-(theta * r ^ alpha / rho)) *
    (ENNReal.expNeg (∫⁻ z, if metaCondSuccessProbFactor theta r alpha p xi z ≤ 0 then (⊤ : ℝ≥0∞)
      else ENNReal.ofReal (-Real.log (metaCondSuccessProbFactor theta r alpha p xi z)) ∂ν) : ℝ)
/-- Defining equation for `metaCondSuccessProb`. -/
theorem metaCondSuccessProb_def (theta r alpha rho p xi : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    metaCondSuccessProb theta r alpha rho p xi ν = Real.exp (-(theta * r ^ alpha / rho)) *
      (ENNReal.expNeg (∫⁻ z, if metaCondSuccessProbFactor theta r alpha p xi z ≤ 0 then (⊤ : ℝ≥0∞)
        else ENNReal.ofReal
          (-Real.log (metaCondSuccessProbFactor theta r alpha p xi z)) ∂ν) : ℝ) := (rfl)
/-- Applied formula for `metaCondSuccessProb`. -/
@[simp] theorem metaCondSuccessProb_apply (theta r alpha rho p xi : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    metaCondSuccessProb theta r alpha rho p xi ν = Real.exp (-(theta * r ^ alpha / rho)) *
      (ENNReal.expNeg (∫⁻ z, if metaCondSuccessProbFactor theta r alpha p xi z ≤ 0 then (⊤ : ℝ≥0∞)
        else ENNReal.ofReal
          (-Real.log (metaCondSuccessProbFactor theta r alpha p xi z)) ∂ν) : ℝ) := (rfl)

/-- Giry measurability of `ν ↦ metaCondSuccessProb theta r alpha rho p xi ν`. -/
@[fun_prop] theorem measurable_metaCondSuccessProb (theta r alpha rho p xi : ℝ) :
    Measurable (metaCondSuccessProb theta r alpha rho p xi) := by
  have hfac := measurable_metaCondSuccessProbFactor theta r alpha p xi
  rw [funext (metaCondSuccessProb_def theta r alpha rho p xi)]
  exact measurable_const.mul (NNReal.continuous_coe.measurable.comp
    (ENNReal.measurable_expNeg.comp (Measure.measurable_lintegral (Measurable.ite
      (measurableSet_le hfac measurable_const) measurable_const hfac.log.neg.ennreal_ofReal))))

/-- Nonnegativity `0 ≤ metaCondSuccessProb`. -/
theorem metaCondSuccessProb_nonneg (theta r alpha rho p xi : ℝ)
    (ν : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    0 ≤ metaCondSuccessProb theta r alpha rho p xi ν :=
  mul_nonneg (Real.exp_pos _).le (NNReal.coe_nonneg _)

/-- Upper bound `metaCondSuccessProb ≤ 1` when `0 < θ, r, ρ`. -/
theorem metaCondSuccessProb_le_one {theta r alpha rho : ℝ} (p xi : ℝ)
    (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho)
    (ν : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) :
    metaCondSuccessProb theta r alpha rho p xi ν ≤ 1 := by
  rw [metaCondSuccessProb_def]; have hsn : 0 ≤ theta * r ^ alpha / rho := by positivity
  have hexp : Real.exp (-(theta * r ^ alpha / rho)) ≤ 1 := by
    rw [Real.exp_neg]; exact inv_le_one_of_one_le₀ (Real.one_le_exp hsn)
  have hlint : (ENNReal.expNeg (∫⁻ z,
      if metaCondSuccessProbFactor theta r alpha p xi z ≤ 0 then (⊤ : ℝ≥0∞)
      else ENNReal.ofReal (-Real.log (metaCondSuccessProbFactor theta r alpha p xi z))
        ∂ν) : ℝ) ≤ 1 := NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)
  exact (mul_le_mul hexp hlint (NNReal.coe_nonneg _) zero_le_one).trans (by norm_num)

/-- Zero-measure evaluation of `metaCondSuccessProb`. -/
theorem metaCondSuccessProb_zero (theta r alpha rho p xi : ℝ) :
    metaCondSuccessProb theta r alpha rho p xi 0 = Real.exp (-(theta * r ^ alpha / rho)) := by
  rw [metaCondSuccessProb_def]; simp

private lemma coe_expNeg_ofReal {y : ℝ} (hy : 0 ≤ y) :
    (ENNReal.expNeg (ENNReal.ofReal y) : ℝ) = Real.exp (-y) := by
  rw [ENNReal.ofReal_eq_coe_nnreal hy, ENNReal.expNeg_coe]
  exact Real.coe_toNNReal _ (Real.exp_pos _).le

/-- Compatibility of `metaCondSuccessProb` with finite marked point measures
`∑ j ∈ S, Measure.dirac (X j, mu j)`, matching `condTxSucProbFinset`. -/
theorem metaCondSuccessProb_finsetSum_dirac {ι : Type*} {theta r alpha rho p xi : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p)
    (S : Finset ι) (X : ι → EuclideanSpace ℝ (Fin 2)) {mu : ι → ℝ} (hmu0 : ∀ j ∈ S, 0 ≤ mu j)
    (hpos : ∀ j ∈ S, 0 < metaCondSuccessProbFactor theta r alpha p xi (X j, mu j)) :
    metaCondSuccessProb theta r alpha rho p xi (∑ j ∈ S, Measure.dirac (X j, mu j)) =
      condTxSucProbFinset theta r alpha rho p S X (fun j ↦ bufferActiveProb xi p (mu j)) := by
  classical
  rw [metaCondSuccessProb_def, condTxSucProbFinset_def]; congr 1; rw [lintegral_finsetSum_measure]
  have hnn (j : ι) (hj : j ∈ S) :
      0 ≤ -Real.log (metaCondSuccessProbFactor theta r alpha p xi (X j, mu j)) :=
    neg_nonneg.mpr (Real.log_nonpos (hpos j hj).le
      (metaCondSuccessProbFactor_le_one htheta hr hxi0 hxi1 hp0 (hmu0 j hj)))
  rw [Finset.sum_congr rfl (fun j hj ↦ by rw [lintegral_dirac, ite_eq_right (hpos j hj).not_ge]),
    ← ENNReal.ofReal_sum_of_nonneg hnn, coe_expNeg_ofReal (Finset.sum_nonneg hnn),
    ← Finset.sum_neg_distrib]
  simp_rw [neg_neg, Real.exp_sum]
  exact Finset.prod_congr rfl fun j hj ↦ (Real.exp_log (hpos j hj)).trans
    (metaCondSuccessProbFactor_def theta r alpha p xi (X j, mu j))

/-- Compatibility of `metaCondSuccessProb` with deterministic spatial marks `x ↦ (x, mu x)`,
matching `condTxSucProbMeasure`. -/
theorem metaCondSuccessProb_map_mk (theta r alpha rho p xi : ℝ)
    {mu : EuclideanSpace ℝ (Fin 2) → ℝ} (hmu : Measurable mu)
    (ν : Measure (EuclideanSpace ℝ (Fin 2))) :
    metaCondSuccessProb theta r alpha rho p xi (ν.map fun x ↦ (x, mu x)) =
      condTxSucProbMeasure theta r alpha rho p (fun x ↦ bufferActiveProb xi p (mu x)) ν := by
  rw [metaCondSuccessProb_def, condTxSucProbMeasure_def]; congr 3
  have hfac := measurable_metaCondSuccessProbFactor theta r alpha p xi
  have hg : Measurable fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      if metaCondSuccessProbFactor theta r alpha p xi z ≤ 0 then (⊤ : ℝ≥0∞)
      else ENNReal.ofReal (-Real.log (metaCondSuccessProbFactor theta r alpha p xi z)) :=
    Measurable.ite (measurableSet_le hfac measurable_const) measurable_const
      hfac.log.neg.ennreal_ofReal
  rw [lintegral_map hg (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ (x, mu x))]
  exact lintegral_congr fun x ↦ by rw [metaCondSuccessProbFactor_apply]

/-- Exponential-integral formula for `metaCondSuccessProb` when `-log (factor)` is integrable. -/
theorem metaCondSuccessProb_eq_exp_neg_integral {theta r alpha rho p xi : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p)
    {ν : Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    (hae : ∀ᵐ z ∂ν, 0 ≤ z.2 ∧ 0 < metaCondSuccessProbFactor theta r alpha p xi z)
    (hint : Integrable
      (fun z ↦ -Real.log (metaCondSuccessProbFactor theta r alpha p xi z)) ν) :
    metaCondSuccessProb theta r alpha rho p xi ν = Real.exp (-(theta * r ^ alpha / rho) -
      ∫ z, -Real.log (metaCondSuccessProbFactor theta r alpha p xi z) ∂ν) := by
  rw [metaCondSuccessProb_def, sub_eq_add_neg, Real.exp_add]; congr 1
  have hnn : 0 ≤ᵐ[ν] fun z ↦ -Real.log (metaCondSuccessProbFactor theta r alpha p xi z) :=
    hae.mono fun _ hz ↦ neg_nonneg.mpr (Real.log_nonpos hz.2.le
      (metaCondSuccessProbFactor_le_one htheta hr hxi0 hxi1 hp0 hz.1))
  rw [lintegral_congr_ae (hae.mono fun _ hz ↦ ite_eq_right hz.2.not_ge),
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, coe_expNeg_ofReal (integral_nonneg_of_ae hnn)]

/-! ### Radial and Beta-integral evaluations for path-loss powers -/

private lemma rpow_two_div_bijOn {alpha : ℝ} (halpha : 2 < alpha) :
    Set.BijOn (fun u : ℝ ↦ u ^ (2 / alpha)) (Set.Ioi 0) (Set.Ioi 0) :=
  have hα0 : 0 < alpha := by linarith
  have h1 : 2 / alpha * (alpha / 2) = 1 := by field_simp [hα0.ne']
  ⟨fun _ hu ↦ Real.rpow_pos_of_pos (mem_Ioi.mp hu) _, fun _ hx _ hy h ↦ by
    simpa [← Real.rpow_mul (mem_Ioi.mp hx).le, ← Real.rpow_mul (mem_Ioi.mp hy).le, h1]
      using congrArg (· ^ (alpha / 2)) h,
   fun v hv ↦ ⟨v ^ (alpha / 2), Real.rpow_pos_of_pos (mem_Ioi.mp hv) _, by
    simp [← Real.rpow_mul (mem_Ioi.mp hv).le, mul_comm (alpha / 2), h1]⟩⟩

private lemma rpow_two_div_change_var_eq {alpha τ : ℝ} (halpha : 2 < alpha) :
    EqOn (fun u : ℝ ↦ |2 / alpha * u ^ (2 / alpha - 1)| •
        (1 + (u ^ (2 / alpha)) ^ (alpha / 2)) ^ (-τ))
      (fun u : ℝ ↦ (2 / alpha) *
        (u ^ (2 / alpha - 1) * (1 + u) ^ (-(2 / alpha + (τ - 2 / alpha))))) (Set.Ioi 0) := by
  intro u hu; have hu0 : 0 < u := mem_Ioi.mp hu; have hα0 : 0 < alpha := by linarith
  have hpow : (u ^ (2 / alpha)) ^ (alpha / 2) = u := by
    rw [← Real.rpow_mul hu0.le, show 2 / alpha * (alpha / 2) = 1 by field_simp [hα0.ne'],
      Real.rpow_one]
  dsimp only; rw [smul_eq_mul, abs_of_pos (mul_pos (div_pos two_pos hα0)
    (Real.rpow_pos_of_pos hu0 _)), hpow, show -(2 / alpha + (τ - 2 / alpha)) = -τ by ring]; ring

/-- Integrability of `v ↦ (1 + v ^ (alpha / 2)) ^ (-τ)` on `(0, ∞)` (`2 < α`, `2 / α < τ`). -/
theorem integrableOn_one_add_rpow_rpow_neg {alpha τ : ℝ} (halpha : 2 < alpha)
    (hτ : 2 / alpha < τ) :
    IntegrableOn (fun v : ℝ ↦ (1 + v ^ (alpha / 2)) ^ (-τ)) (Set.Ioi 0) := by
  have hint := (integrableOn_rpow_mul_one_add_rpow (div_pos two_pos (by linarith : 0 < alpha))
    (sub_pos.mpr hτ)).const_mul (2 / alpha)
  have hbij := rpow_two_div_bijOn halpha; rw [← hbij.image_eq]
  exact (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (f' := fun u : ℝ ↦ 2 / alpha * u ^ (2 / alpha - 1))
    (fun _ hu ↦ (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hu).ne')).hasDerivWithinAt)
    hbij.injOn _).mpr (IntegrableOn.congr_fun hint (rpow_two_div_change_var_eq halpha).symm
      measurableSet_Ioi)

/-- Beta evaluation of `∫ v in Ioi 0, (1 + v ^ (alpha / 2)) ^ (-τ)` (`2 < α`, `2 / α < τ`). -/
theorem integral_one_add_rpow_rpow_neg_eq_beta {alpha τ : ℝ} (halpha : 2 < alpha)
    (hτ : 2 / alpha < τ) :
    ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2)) ^ (-τ) =
      (2 / alpha) * ProbabilityTheory.beta (2 / alpha) (τ - 2 / alpha) := by
  have hbij := rpow_two_div_bijOn halpha
  rw [← hbij.image_eq, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (f' := fun u : ℝ ↦ 2 / alpha * u ^ (2 / alpha - 1))
    (fun _ hu ↦ (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hu).ne')).hasDerivWithinAt)
    hbij.injOn, setIntegral_congr_fun measurableSet_Ioi (rpow_two_div_change_var_eq halpha),
    integral_const_mul,
    integral_rpow_mul_one_add_rpow (div_pos two_pos (by linarith : 0 < alpha)) (sub_pos.mpr hτ)]

private lemma radial_change_var_eq {theta r alpha : ℝ} {k : ℕ}
    (htheta : 0 < theta) (hr : 0 < r) (halpha : 2 < alpha) :
    let c : ℝ := r ^ 2 * theta ^ (2 / alpha)
    EqOn (fun s : ℝ ↦ |2 * s / c| • (1 + (s ^ 2 / c) ^ (alpha / 2)) ^ (-(k : ℝ)))
      (fun s : ℝ ↦ (2 / c) * (s * (1 + s ^ alpha / (theta * r ^ alpha)) ^ (-(k : ℝ))))
      (Set.Ioi 0) := by
  intro c s hs; have hs0 : 0 < s := mem_Ioi.mp hs; have hα0 : 0 < alpha := by linarith
  have hc0 : 0 < c := by positivity
  have hc_pow : c ^ (alpha / 2) = theta * r ^ alpha := by
    dsimp only [c]; rw [Real.mul_rpow (pow_nonneg hr.le 2) (Real.rpow_pos_of_pos htheta _).le,
      ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_mul htheta.le, Nat.cast_ofNat,
      show (2 : ℝ) * (alpha / 2) = alpha by ring,
      show 2 / alpha * (alpha / 2) = 1 by field_simp [hα0.ne'], Real.rpow_one, mul_comm]
  have hbase : (s ^ 2 / c) ^ (alpha / 2) = s ^ alpha / (theta * r ^ alpha) := by
    rw [Real.div_rpow (sq_nonneg s) hc0.le, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le,
      Nat.cast_ofNat, show (2 : ℝ) * (alpha / 2) = alpha by ring, hc_pow]
  dsimp only; rw [smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * s / c), hbase]; ring

private lemma sq_div_bijOn {c : ℝ} (hc : 0 < c) :
    Set.BijOn (fun s : ℝ ↦ s ^ 2 / c) (Set.Ioi 0) (Set.Ioi 0) :=
  ⟨fun _ hs ↦ div_pos (pow_pos (mem_Ioi.mp hs) 2) hc,
   fun _ hx _ hy h ↦ (sq_eq_sq₀ (mem_Ioi.mp hx).le (mem_Ioi.mp hy).le).mp
     (by simpa [div_mul_cancel₀ _ hc.ne'] using congrArg (· * c) h),
   fun v hv ↦ ⟨Real.sqrt (c * v), Real.sqrt_pos.mpr (mul_pos hc (mem_Ioi.mp hv)), by
     simp [Real.sq_sqrt (mul_pos hc (mem_Ioi.mp hv)).le, mul_div_cancel_left₀ _ hc.ne']⟩⟩

/-- Bochner integrability of the planar path-loss kernel on `EuclideanSpace ℝ (Fin 2)` (`2 < α`,
`1 ≤ k`). -/
theorem integrable_one_add_norm_rpow_div_rpow_neg_euclideanTwo {theta r alpha : ℝ} {k : ℕ}
    (htheta : 0 < theta) (hr : 0 < r) (halpha : 2 < alpha) (hk : 1 ≤ k) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 + ‖x‖ ^ alpha / (theta * r ^ alpha)) ^ (-(k : ℝ))) := by
  let c : ℝ := r ^ 2 * theta ^ (2 / alpha); have hc0 : 0 < c := by positivity
  have hbij := sq_div_bijOn hc0
  have hint_v := integrableOn_one_add_rpow_rpow_neg halpha (τ := (k : ℝ))
    (((div_lt_one (by linarith : 0 < alpha)).mpr halpha).trans_le (by exact_mod_cast hk))
  rw [← hbij.image_eq] at hint_v
  have hint_mul := (IntegrableOn.congr_fun ((integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi (f' := fun s : ℝ ↦ 2 * s / c)
    (fun s _ ↦ (((hasDerivAt_pow 2 s).div_const c).congr_deriv (by ring)).hasDerivWithinAt)
    hbij.injOn _).mp hint_v) (radial_change_var_eq htheta hr halpha)
    measurableSet_Ioi).const_mul (c / 2)
  exact (integrable_comp_norm_euclideanTwo
    (f := fun s : ℝ ↦ (1 + s ^ alpha / (theta * r ^ alpha)) ^ (-(k : ℝ)))).mpr
    (IntegrableOn.congr_fun hint_mul (fun s _ ↦ by
      rw [smul_eq_mul, ← mul_assoc, show c / 2 * (2 / c) = 1 by field_simp [hc0.ne'], one_mul])
      measurableSet_Ioi)

/-- Polar evaluation of the `k`-th spatial path-loss moment on `EuclideanSpace ℝ (Fin 2)`
(`2 < α`, `1 ≤ k`). -/
theorem integral_one_add_norm_rpow_div_rpow_neg_euclideanTwo {theta r alpha : ℝ} {k : ℕ}
    (htheta : 0 < theta) (hr : 0 < r) (halpha : 2 < alpha) (hk : 1 ≤ k) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
        (1 + ‖x‖ ^ alpha / (theta * r ^ alpha)) ^ (-(k : ℝ)) =
      Real.pi * r ^ 2 * theta ^ (2 / alpha) *
        ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2)) ^ (-(k : ℝ)) := by
  let c := r ^ 2 * theta ^ (2 / alpha); have hc0 : 0 < c := by positivity
  have hnnR : 0 ≤ᵐ[volume.restrict (Set.Ioi 0)] fun v : ℝ ↦ (1 + v ^ (alpha / 2)) ^ (-(k : ℝ)) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun v (hv : 0 < v) ↦ (by positivity); have hbij :=
    sq_div_bijOn hc0; refine (ENNReal.ofReal_eq_ofReal_iff (by positivity) (mul_nonneg
    (by positivity) (setIntegral_nonneg_of_ae_restrict hnnR))).mp ?_; let φ s := ENNReal.ofReal
    ((1 + s ^ alpha / (theta * r ^ alpha)) ^ (-(k : ℝ))); rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_one_add_norm_rpow_div_rpow_neg_euclideanTwo htheta hr halpha hk) (ae_of_all _
    fun _ ↦ by positivity), ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal
    (integrableOn_one_add_rpow_rpow_neg halpha (τ := (k : ℝ)) (((div_lt_one (by linarith)).mpr
    halpha).trans_le (by exact_mod_cast hk))) hnnR, ← hbij.image_eq,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (f' := fun s ↦ 2 * s / c) (fun s
    _ ↦ (((hasDerivAt_pow 2 s).div_const c).congr_deriv (by ring)).hasDerivWithinAt) hbij.injOn,
    setLIntegral_congr_fun measurableSet_Ioi (g := fun s ↦ ENNReal.ofReal (2 / c) * (ENNReal.ofReal
    s * φ s)) (fun s hs ↦ by
      dsimp only [φ]; rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul
        (mem_Ioi.mp hs).le, ← ENNReal.ofReal_mul (div_nonneg two_pos.le hc0.le)]
      exact congrArg ENNReal.ofReal (radial_change_var_eq (k := k) htheta hr halpha hs)),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; change ∫⁻ x, φ ‖x‖ = _
  rw [lintegral_comp_norm_euclideanTwo (by dsimp only [φ]; fun_prop : Measurable φ), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]; congr 2; have hne := hc0.ne'
  dsimp only [c] at hne ⊢; field_simp [hne]

/-! ### Moment generating series, Appendix D, complex transform, and Theorem 1 -/

private lemma sigmaFinite_ofReal_smul_volume (lam : ℝ) :
    SigmaFinite (ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
  rw [ENNReal.ofReal]; infer_instance
private def clampUnit (t : ℝ) : ℝ := max 0 (min 1 t)
private lemma clampUnit_mem_Icc (t : ℝ) : clampUnit t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
private lemma clampUnit_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clampUnit t = t := by
  simp [clampUnit, min_eq_right ht.2, max_eq_right ht.1]
private noncomputable def metaClampedLogKernel (theta r alpha p xi : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × ℝ) : ℝ :=
  -Real.log (metaCondSuccessProbFactor theta r alpha p xi (z.1, clampUnit z.2))
private lemma measurable_metaClampedLogKernel (theta r alpha p xi : ℝ) :
    Measurable (metaClampedLogKernel theta r alpha p xi) :=
  ((measurable_metaCondSuccessProbFactor theta r alpha p xi).comp (measurable_fst.prodMk
    ((continuous_const.max (continuous_const.min continuous_id)).measurable.comp
      measurable_snd))).log.neg

private lemma metaClampedLogKernel_nonneg_and_le {theta r alpha p xi : ℝ}
    (htheta : 0 < theta) (hr : 0 < r) (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p)
    (hp1 : p < 1) (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
    0 ≤ metaClampedLogKernel theta r alpha p xi z ∧ metaClampedLogKernel theta r alpha p xi z ≤
      (p / (1 - p)) * (1 + ‖z.1‖ ^ alpha / (theta * r ^ alpha))⁻¹ := by
  have hact := bufferActiveProb_pos_and_le_one hxi0 hxi1 hp0 (clampUnit_mem_Icc z.2).1
  have hden := one_le_pathLossDenom (alpha := alpha) htheta hr z.1
  let u := p * bufferActiveProb xi p (clampUnit z.2) / (1 + ‖z.1‖ ^ alpha / (theta * r ^ alpha))
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg hp0 hact.1.le) (by linarith)
  have hu_le : u ≤ p * (1 + ‖z.1‖ ^ alpha / (theta * r ^ alpha))⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp0 hact.2) (by positivity)
  have hu_p : u ≤ p := hu_le.trans (mul_le_of_le_one_right hp0 (inv_le_one_of_one_le₀ hden))
  have h1p : 0 < 1 - p := sub_pos.mpr hp1; have h1u : 0 < 1 - u := by linarith
  rw [metaClampedLogKernel, show metaCondSuccessProbFactor theta r alpha p xi
    (z.1, clampUnit z.2) = 1 - u by rw [metaCondSuccessProbFactor_def, condTxSucProbFactor_apply]]
  refine ⟨neg_nonneg.mpr (Real.log_nonpos h1u.le (by linarith)), ?_⟩
  rw [← Real.log_inv (1 - u)]
  calc Real.log (1 - u)⁻¹ ≤ (1 - u)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
    _ = u / (1 - u) := by field_simp [h1u.ne']; ring
    _ ≤ (p * (1 + ‖z.1‖ ^ alpha / (theta * r ^ alpha))⁻¹) / (1 - p) :=
      div_le_div₀ (by positivity) hu_le h1p (by linarith)
    _ = _ := by ring

private lemma integrable_metaClampedLogKernel {theta r alpha lam p xi : ℝ}
    {F_t : Measure ℝ} [IsProbabilityMeasure F_t] (htheta : 0 < theta) (hr : 0 < r)
    (halpha : 2 < alpha) (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Integrable (metaClampedLogKernel theta r alpha p xi)
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod F_t) := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 + ‖x‖ ^ alpha / (theta * r ^ alpha))⁻¹) volume := by
    simpa only [Nat.cast_one, Real.rpow_neg_one] using
      integrable_one_add_norm_rpow_div_rpow_neg_euclideanTwo htheta hr halpha (k := 1) le_rfl
  refine (((hint.smul_measure ENNReal.ofReal_ne_top).comp_fst F_t).const_mul (p / (1 - p))).mono'
    (measurable_metaClampedLogKernel theta r alpha p xi).aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  have hbd := metaClampedLogKernel_nonneg_and_le (alpha := alpha) htheta hr hxi0 hxi1 hp0 hp1 z
  rw [Real.norm_of_nonneg hbd.1]; exact hbd.2

private lemma ae_zero_measure_of_intensity_zero {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {M : Ω → Measure X} {Λ : Measure X}
    (hM : IsPoissonRandomMeasure P M Λ) {B : Set X} (hB : MeasurableSet B) (hΛB : Λ B = 0) :
    ∀ᵐ ω ∂P, M ω B = 0 := by
  have hlaw := hM.hasLaw hB (by simp [hΛB])
  rw [hΛB, ENNReal.toNNReal_zero, show ((poissonMeasure 0).map (Nat.cast : ℕ → ℝ≥0∞)) =
    Measure.dirac 0 by simp [poissonMeasure_zero]] at hlaw
  exact (ae_map_iff hlaw.aemeasurable (measurableSet_singleton 0)).mp (by rw [hlaw.map_eq]; simp)

private lemma ae_mem_mark_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {lam : ℝ} {F_t : Measure ℝ}
    [IsProbabilityMeasure F_t] (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod F_t))
    (hF : ∀ᵐ t ∂F_t, t ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂(M ω), z.2 ∈ Set.Icc (0 : ℝ) 1 := by
  let Λx : Measure (EuclideanSpace ℝ (Fin 2)) := ENNReal.ofReal lam • volume
  have _ : SigmaFinite Λx := sigmaFinite_ofReal_smul_volume lam
  filter_upwards [ae_zero_measure_of_intensity_zero hM (MeasurableSet.univ.prod
    measurableSet_Icc.compl) (by rw [Measure.prod_prod, show F_t (Set.Icc (0 : ℝ) 1)ᶜ = 0 from
      ae_iff.mp hF, mul_zero])] with ω hω
  rw [ae_iff, show {z : EuclideanSpace ℝ (Fin 2) × ℝ | z.2 ∉ Set.Icc (0 : ℝ) 1} =
    Set.univ ×ˢ (Set.Icc (0 : ℝ) 1)ᶜ by ext z; simp]; exact hω

/-- `k`-th series term in the Poisson characteristic transform of `metaCondSuccessProb`. -/
def metaCharSeriesTerm (alpha xi p : ℝ) (F_t : Measure ℝ) (s : ℂ) (k : ℕ) : ℂ :=
  if k = 0 then 0 else Ring.choose s k * ((((-1 : ℝ) ^ (k + 1) *
    ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2)) ^ (-(k : ℝ))) *
    ∫ t, (p * xi / (xi + (1 - xi) * p * t)) ^ k ∂F_t : ℝ) : ℂ)
/-- Defining equation for `metaCharSeriesTerm`. -/
theorem metaCharSeriesTerm_def (alpha xi p : ℝ) (F_t : Measure ℝ) (s : ℂ) (k : ℕ) :
    metaCharSeriesTerm alpha xi p F_t s k = if k = 0 then 0 else Ring.choose s k *
      ((((-1 : ℝ) ^ (k + 1) * ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2)) ^ (-(k : ℝ))) *
        ∫ t, (p * xi / (xi + (1 - xi) * p * t)) ^ k ∂F_t : ℝ) : ℂ) := (rfl)

/-- Base case `k = 0` for `metaCharSeriesTerm`. -/
@[simp] theorem metaCharSeriesTerm_zero (alpha xi p : ℝ) (F_t : Measure ℝ) (s : ℂ) :
    metaCharSeriesTerm alpha xi p F_t s 0 = 0 := by simp [metaCharSeriesTerm_def]

/-- Successor case `k = n + 1` for `metaCharSeriesTerm`. -/
@[simp] theorem metaCharSeriesTerm_succ (alpha xi p : ℝ) (F_t : Measure ℝ) (s : ℂ) (n : ℕ) :
    metaCharSeriesTerm alpha xi p F_t s (n + 1) = Ring.choose s (n + 1) * ((((-1 : ℝ) ^ (n + 2) *
      ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2)) ^ (-((n + 1 : ℕ) : ℝ))) *
      ∫ t, (p * xi / (xi + (1 - xi) * p * t)) ^ (n + 1) ∂F_t : ℝ) : ℂ) := by
  simp [metaCharSeriesTerm_def]

/-- Complex imaginary-order transform $\mathcal{M}_{Y_0^\Phi}(i\omega)$ in Theorem 1, eq. (11). -/
def metaCharFunTransform (theta r alpha rho lam xi p : ℝ) (F_t : Measure ℝ) (omega : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (omega : ℂ) * ((theta * r ^ alpha / rho : ℝ) : ℂ)) -
    ((lam * Real.pi * r ^ 2 * theta ^ (2 / alpha) : ℝ) : ℂ) *
      ∑' k : ℕ, metaCharSeriesTerm alpha xi p F_t (Complex.I * (omega : ℂ)) k)

/-- Defining equation for `metaCharFunTransform`. -/
theorem metaCharFunTransform_def (theta r alpha rho lam xi p : ℝ) (F_t : Measure ℝ)
    (omega : ℝ) : metaCharFunTransform theta r alpha rho lam xi p F_t omega =
    Complex.exp (-(Complex.I * (omega : ℂ) * ((theta * r ^ alpha / rho : ℝ) : ℂ)) -
      ((lam * Real.pi * r ^ 2 * theta ^ (2 / alpha) : ℝ) : ℂ) *
        ∑' k : ℕ, metaCharSeriesTerm alpha xi p F_t (Complex.I * (omega : ℂ)) k) := (rfl)

/-- Applied formula for `metaCharFunTransform`. -/
@[simp] theorem metaCharFunTransform_apply (theta r alpha rho lam xi p : ℝ) (F_t : Measure ℝ)
    (omega : ℝ) : metaCharFunTransform theta r alpha rho lam xi p F_t omega =
    Complex.exp (-(Complex.I * (omega : ℂ) * ((theta * r ^ alpha / rho : ℝ) : ℂ)) -
      ((lam * Real.pi * r ^ 2 * theta ^ (2 / alpha) : ℝ) : ℂ) *
        ∑' k : ℕ, metaCharSeriesTerm alpha xi p F_t (Complex.I * (omega : ℂ)) k) := (rfl)

/-- `m`-th integer moment operator of `metaCondSuccessProb` matching Appendix D (`equ:MY_moment`,
`equ:MY_reduce`; eqs. (54)–(55), lines 950–975). -/
def metaMoment (theta r alpha rho lam xi p : ℝ) (F_t : Measure ℝ) (m : ℕ) : ℝ :=
  Real.exp (-(m * theta * r ^ alpha / rho) - lam * Real.pi * r ^ 2 * theta ^ (2 / alpha) *
    ∑ k ∈ Finset.Icc 1 m, (Nat.choose m k : ℝ) * ((-1 : ℝ) ^ (k + 1) *
      ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2)) ^ (-(k : ℝ))) *
      ∫ t, (p * xi / (xi + (1 - xi) * p * t)) ^ k ∂F_t)

/-- Defining equation for `metaMoment`. -/
theorem metaMoment_def (theta r alpha rho lam xi p : ℝ) (F_t : Measure ℝ) (m : ℕ) :
    metaMoment theta r alpha rho lam xi p F_t m = Real.exp (-(m * theta * r ^ alpha / rho) -
      lam * Real.pi * r ^ 2 * theta ^ (2 / alpha) * ∑ k ∈ Finset.Icc 1 m,
        (Nat.choose m k : ℝ) * ((-1 : ℝ) ^ (k + 1) *
          ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2)) ^ (-(k : ℝ))) *
          ∫ t, (p * xi / (xi + (1 - xi) * p * t)) ^ k ∂F_t) := (rfl)

/-- Applied formula for `metaMoment`. -/
@[simp] theorem metaMoment_apply (theta r alpha rho lam xi p : ℝ) (F_t : Measure ℝ) (m : ℕ) :
    metaMoment theta r alpha rho lam xi p F_t m = Real.exp (-(m * theta * r ^ alpha / rho) -
      lam * Real.pi * r ^ 2 * theta ^ (2 / alpha) * ∑ k ∈ Finset.Icc 1 m,
        (Nat.choose m k : ℝ) * ((-1 : ℝ) ^ (k + 1) *
          ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2)) ^ (-(k : ℝ))) *
          ∫ t, (p * xi / (xi + (1 - xi) * p * t)) ^ k ∂F_t) := (rfl)

private lemma ofReal_exp_cpow (a : ℝ) (s : ℂ) :
    ((Real.exp a : ℝ) : ℂ) ^ s = Complex.exp ((a : ℂ) * s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos a).ne'),
    ← Complex.ofReal_log (Real.exp_pos a).le, Real.log_exp]
private lemma binomialSeries_eval_eq (s x : ℂ) (k : ℕ) :
    binomialSeries ℂ s k (fun _ : Fin k ↦ x) = Ring.choose s k * x ^ k := by
  rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
private lemma summable_norm_ringChoose_mul_pow (s : ℂ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    Summable fun k : ℕ ↦ ‖Ring.choose s k‖ * p ^ k := by
  have hp_mem : (p : ℂ) ∈ Metric.eball (0 : ℂ) (binomialSeries ℂ s).radius :=
    (Metric.mem_eball.trans (by rw [edist_zero_right])).mpr (lt_of_lt_of_le (by
      rw [eNorm_eq_nnNorm, Complex.nnNorm_real, Real.nnNorm_of_nonneg hp0]; exact_mod_cast hp1)
      binomialSeries_radius_ge_one)
  exact ((binomialSeries ℂ s).summable_norm_apply hp_mem).congr fun k ↦ by
    rw [binomialSeries_eval_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hp0]
private lemma integral_mark_factor_pow_eq {xi p : ℝ} (F_t : Measure ℝ)
    (hF : ∀ᵐ t ∂F_t, t ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    ∫ t, (p * bufferActiveProb xi p (clampUnit t)) ^ k ∂F_t =
      ∫ t, (p * xi / (xi + (1 - xi) * p * t)) ^ k ∂F_t :=
  integral_congr_ae (hF.mono fun t ht ↦ by
    dsimp only; rw [clampUnit_of_mem_Icc ht, bufferActiveProb_apply]; congr 1; ring)

private lemma summable_metaCharSeriesTerm {alpha xi p : ℝ} (F_t : Measure ℝ)
    [IsProbabilityMeasure F_t] (halpha : 2 < alpha) (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hF : ∀ᵐ t ∂F_t, t ∈ Set.Icc (0 : ℝ) 1) (s : ℂ) :
    Summable fun k : ℕ ↦ metaCharSeriesTerm alpha xi p F_t s k := by
  have h1_gt : 2 / alpha < (1 : ℝ) := (div_lt_one (by linarith)).mpr halpha
  let C : ℝ := ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2)) ^ (-1 : ℝ)
  have hC_nn : 0 ≤ C := setIntegral_nonneg measurableSet_Ioi fun v hv ↦
    Real.rpow_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (mem_Ioi.mp hv).le _)) _
  refine ((summable_norm_ringChoose_mul_pow s hp0 hp1).mul_left C).of_norm_bounded fun k ↦ ?_
  cases k with
  | zero => rw [metaCharSeriesTerm_zero, norm_zero]; positivity
  | succ n =>
    have hrad_le :
        |∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2)) ^ (-((n + 1 : ℕ) : ℝ))| ≤ C := by
      rw [abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun v hv ↦
        Real.rpow_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (mem_Ioi.mp hv).le _)) _)]
      exact setIntegral_mono_on (integrableOn_one_add_rpow_rpow_neg halpha
        (h1_gt.trans_le (by exact_mod_cast Nat.succ_pos n)))
        (integrableOn_one_add_rpow_rpow_neg halpha h1_gt) measurableSet_Ioi fun v (hv : 0 < v) ↦
        Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (Real.rpow_nonneg hv.le _))
          (by push_cast; linarith)
    have hmark_le : |∫ t, (p * xi / (xi + (1 - xi) * p * t)) ^ (n + 1) ∂F_t| ≤ p ^ (n + 1) := by
      rw [← integral_mark_factor_pow_eq F_t hF (n + 1), ← Real.norm_eq_abs]
      exact (norm_integral_le_of_norm_le_const (μ := F_t) (C := p ^ (n + 1)) (ae_of_all _ fun t ↦
        by
          have hact := bufferActiveProb_pos_and_le_one hxi0 hxi1 hp0 (clampUnit_mem_Icc t).1
          have hmul0 : 0 ≤ p * bufferActiveProb xi p (clampUnit t) := mul_nonneg hp0 hact.1.le
          rw [Real.norm_of_nonneg (pow_nonneg hmul0 _)]
          exact pow_le_pow_left₀ hmul0 (mul_le_of_le_one_right hp0 hact.2) _)).trans_eq (by simp)
    rw [metaCharSeriesTerm_succ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      show |(-1 : ℝ) ^ (n + 2)| = 1 by simp, one_mul, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hrad_le hmark_le (abs_nonneg _) hC_nn)
      (norm_nonneg _)

section MarkedPPP

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {lam theta r alpha rho p xi : ℝ}
  {F_t : Measure ℝ} [IsProbabilityMeasure F_t]

private lemma ae_metaCondSuccessProb_eq_exp_clamped
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod F_t))
    (htheta : 0 < theta) (hr : 0 < r) (halpha : 2 < alpha) (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hF : ∀ᵐ t ∂F_t, t ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, metaCondSuccessProb theta r alpha rho p xi (M ω) = Real.exp
      (-(theta * r ^ alpha / rho) - ∫ z, metaClampedLogKernel theta r alpha p xi z ∂(M ω)) ∧
      (fun z ↦ -Real.log (metaCondSuccessProbFactor theta r alpha p xi z)) =ᵐ[M ω]
        metaClampedLogKernel theta r alpha p xi := by
  have hmin_Λ : Integrable (fun z ↦ min |metaClampedLogKernel theta r alpha p xi z| 1)
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod F_t) :=
    (integrable_metaClampedLogKernel (F_t := F_t) (lam := lam) htheta hr halpha hxi0 hxi1 hp0
      hp1).mono' ((continuous_abs.measurable.comp
      (measurable_metaClampedLogKernel theta r alpha p xi)).min
        measurable_const).aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (le_min (abs_nonneg _) zero_le_one),
          abs_of_nonneg (metaClampedLogKernel_nonneg_and_le (alpha := alpha)
            htheta hr hxi0 hxi1 hp0 hp1 z).1]; exact min_le_left _ _)
  filter_upwards [hM.ae_integrable_of_integrable_min
    (measurable_metaClampedLogKernel theta r alpha p xi) hmin_Λ, ae_mem_mark_Icc hM hF]
    with ω hω_int hω_supp
  have hcongr : (fun z ↦ -Real.log (metaCondSuccessProbFactor theta r alpha p xi z)) =ᵐ[M ω]
      metaClampedLogKernel theta r alpha p xi :=
    hω_supp.mono fun _ hz ↦ by simp only [metaClampedLogKernel, clampUnit_of_mem_Icc hz]
  exact ⟨(metaCondSuccessProb_eq_exp_neg_integral htheta hr hxi0 hxi1 hp0
    (hω_supp.mono fun _ hz ↦ ⟨hz.1, metaCondSuccessProbFactor_pos htheta hr hxi0 hxi1 hp0 hp1
      hz.1⟩) (hω_int.congr hcongr.symm)).trans (by rw [integral_congr_ae hcongr]), hcongr⟩

/-- Almost-sure positivity and exponential-integral representation of `metaCondSuccessProb`
under a homogeneous planar marked PPP (`2 < α`, `0 < ξ ≤ 1`, `0 ≤ p < 1`). -/
theorem ae_metaCondSuccessProb_pos_and_eq_exp
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod F_t))
    (htheta : 0 < theta) (hr : 0 < r) (halpha : 2 < alpha) (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hF : ∀ᵐ t ∂F_t, t ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, 0 < metaCondSuccessProb theta r alpha rho p xi (M ω) ∧
      metaCondSuccessProb theta r alpha rho p xi (M ω) = Real.exp (-(theta * r ^ alpha / rho) -
        ∫ z, -Real.log (metaCondSuccessProbFactor theta r alpha p xi z) ∂(M ω)) :=
  (ae_metaCondSuccessProb_eq_exp_clamped (rho := rho) hM htheta hr halpha
    hxi0 hxi1 hp0 hp1 hF).mono fun _ hω ↦
    have heq := hω.1.trans (by rw [integral_congr_ae hω.2.symm]); ⟨heq ▸ Real.exp_pos _, heq⟩

/-- Almost-sure membership `metaCondSuccessProb ∈ (0, 1]` under a homogeneous planar marked PPP.
-/
theorem ae_metaCondSuccessProb_mem_Ioc
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod F_t))
    (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho) (halpha : 2 < alpha)
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hF : ∀ᵐ t ∂F_t, t ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, metaCondSuccessProb theta r alpha rho p xi (M ω) ∈ Set.Ioc (0 : ℝ) 1 :=
  (ae_metaCondSuccessProb_pos_and_eq_exp (rho := rho) hM htheta hr halpha hxi0 hxi1 hp0 hp1
    hF).mono fun ω hω ↦ ⟨hω.1, metaCondSuccessProb_le_one p xi htheta hr hrho (M ω)⟩

/-- **Unified complex moment identity** for `metaCondSuccessProb`: for `0 ≤ s.re` under a
planar marked PPP (`2 < α`, `0 ≤ λ`, `0 < ξ ≤ 1`, `0 ≤ p < 1`, marks in `[0, 1]`),
`metaCharSeriesTerm` is summable and `∫ ω, (metaCondSuccessProb ... (M ω) : ℂ) ^ s ∂P` equals
the Campbell-series exponential. -/
theorem integral_metaCondSuccessProb_cpow_eq
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod F_t))
    (hlam : 0 ≤ lam) (htheta : 0 < theta) (hr : 0 < r) (halpha : 2 < alpha)
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hF : ∀ᵐ t ∂F_t, t ∈ Set.Icc (0 : ℝ) 1) {s : ℂ} (hs : 0 ≤ s.re) :
    Summable (fun k : ℕ ↦ metaCharSeriesTerm alpha xi p F_t s k) ∧
      ∫ ω, (metaCondSuccessProb theta r alpha rho p xi (M ω) : ℂ) ^ s ∂P =
        Complex.exp (-(s * ((theta * r ^ alpha / rho : ℝ) : ℂ)) -
          ((lam * Real.pi * r ^ 2 * theta ^ (2 / alpha) : ℝ) : ℂ) *
            ∑' k : ℕ, metaCharSeriesTerm alpha xi p F_t s k) := by
  refine ⟨summable_metaCharSeriesTerm F_t halpha hxi0 hxi1 hp0 hp1 hF s, ?_⟩
  let _ := hM.isProbabilityMeasure
  let Λx : Measure (EuclideanSpace ℝ (Fin 2)) := ENNReal.ofReal lam • volume
  let Λ := Λx.prod F_t; have _ : SigmaFinite Λx := sigmaFinite_ofReal_smul_volume lam
  let g_real := metaClampedLogKernel theta r alpha p xi
  let g : EuclideanSpace ℝ (Fin 2) × ℝ → ℂ := fun z ↦ s * (g_real z : ℂ)
  have hg_meas : Measurable g :=
    measurable_const.mul (measurable_metaClampedLogKernel theta r alpha p xi).complex_ofReal
  have hg_re (z) : 0 ≤ (g z).re := by
    simpa [g] using mul_nonneg hs (metaClampedLogKernel_nonneg_and_le (alpha := alpha)
      htheta hr hxi0 hxi1 hp0 hp1 z).1
  have hg_int : Integrable (fun z ↦ min ‖g z‖ 1) Λ :=
    ((integrable_metaClampedLogKernel (F_t := F_t) (lam := lam) htheta hr halpha hxi0 hxi1 hp0
      hp1).const_mul ‖s‖).mono' (hg_meas.norm.min measurable_const).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        have hnn := (metaClampedLogKernel_nonneg_and_le (alpha := alpha)
          htheta hr hxi0 hxi1 hp0 hp1 z).1
        rw [Real.norm_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
        exact (min_le_left _ _).trans_eq (by
          simp [g, g_real, Complex.norm_real, Real.norm_of_nonneg hnn]))
  have hlhs_ae : (fun ω ↦ (metaCondSuccessProb theta r alpha rho p xi (M ω) : ℂ) ^ s) =ᵐ[P]
      fun ω ↦ Complex.exp (-(s * ((theta * r ^ alpha / rho : ℝ) : ℂ))) *
        Complex.exp (- ∫ z, g z ∂(M ω)) :=
    (ae_metaCondSuccessProb_eq_exp_clamped (rho := rho) hM htheta hr halpha
      hxi0 hxi1 hp0 hp1 hF).mono fun ω hω ↦ by
        dsimp only; rw [hω.1, ofReal_exp_cpow, ← Complex.exp_add]; congr 1
        simp only [g, integral_const_mul, integral_complex_ofReal]; push_cast; ring
  rw [integral_congr_ae hlhs_ae, integral_const_mul,
    hM.complex_campbell_eq hg_meas hg_re hg_int, ← Complex.exp_add]
  congr 1; rw [sub_eq_add_neg, add_right_inj]
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 + ‖x‖ ^ alpha / (theta * r ^ alpha))⁻¹
  let a' : ℝ → ℝ := fun t ↦ bufferActiveProb xi p (clampUnit t)
  let u : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun z ↦ p * a' z.2 * q z.1
  have hu_bd (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
      0 ≤ u z ∧ u z ≤ p * q z.1 ∧ q z.1 ≤ 1 ∧ 0 < q z.1 :=
    let ha := bufferActiveProb_pos_and_le_one hxi0 hxi1 hp0 (clampUnit_mem_Icc z.2).1
    let hden := one_le_pathLossDenom (alpha := alpha) htheta hr z.1
    have hq0 : 0 < q z.1 := inv_pos.mpr (by linarith)
    ⟨mul_nonneg (mul_nonneg hp0 ha.1.le) hq0.le, mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hp0 ha.2) hq0.le, inv_le_one_of_one_le₀ hden, hq0⟩
  have hexp_eq (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
      Complex.exp (-g z) = (1 + -(u z : ℂ)) ^ s := by
    have hpos := metaCondSuccessProbFactor_pos (alpha := alpha) htheta hr hxi0 hxi1 hp0 hp1
      (clampUnit_mem_Icc z.2).1 (z := (z.1, clampUnit z.2))
    rw [show -g z = (Real.log (metaCondSuccessProbFactor theta r alpha p xi
      (z.1, clampUnit z.2)) : ℂ) * s by simp [g, g_real, metaClampedLogKernel]; ring,
      Complex.ofReal_log hpos.le,
      ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne')]
    congr 1; rw [metaCondSuccessProbFactor_def, condTxSucProbFactor_apply]
    push_cast [u, a', q, div_eq_mul_inv]; ring
  let F : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ → ℂ :=
    fun n z ↦ Ring.choose s (n + 1) * (-(u z : ℂ)) ^ (n + 1)
  have hF_lim (z : EuclideanSpace ℝ (Fin 2) × ℝ) :
      HasSum (fun n ↦ F n z) (Complex.exp (- g z) - 1) := by
    have hmem : -(u z : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ← ENNReal.coe_one,
        ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (hu_bd z).1]
      exact (hu_bd z).2.1.trans_lt ((mul_le_of_le_one_right hp0 (hu_bd z).2.2.1).trans_lt hp1)
    simpa only [zero_add, binomialSeries_eval_eq, ← hexp_eq z, Finset.sum_range_one,
      show Ring.choose s 0 * (-(u z : ℂ)) ^ 0 = 1 by simp, add_comm 1] using
      (hasSum_nat_add_iff' 1).mpr
        ((Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := s)).hasSum hmem)
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) Λ := Measurable.aestronglyMeasurable (by
    unfold F u a' q clampUnit; simp only [bufferActiveProb_apply]; fun_prop)
  let bound : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
    fun n z ↦ (‖Ring.choose s (n + 1)‖ * p ^ (n + 1)) * q z.1
  have h_bound (n : ℕ) : ∀ᵐ z ∂Λ, ‖F n z‖ ≤ bound n z := ae_of_all _ fun z ↦ by
    have hz := hu_bd z
    have hqpow : q z.1 ^ (n + 1) ≤ q z.1 := by rw [pow_succ]; exact (mul_le_mul_of_nonneg_right
      (pow_le_one₀ hz.2.2.2.le hz.2.2.1) hz.2.2.2.le).trans_eq (one_mul _)
    rw [show ‖F n z‖ = ‖Ring.choose s (n + 1)‖ * u z ^ (n + 1) by
      simp [F, Real.norm_of_nonneg hz.1]]
    exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hz.1 hz.2.1 _).trans_eq (mul_pow _ _ _))
      (norm_nonneg _)).trans ((mul_assoc _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left hqpow (by positivity)))
  have hsum_coeff : Summable fun n : ℕ ↦ ‖Ring.choose s (n + 1)‖ * p ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr (summable_norm_ringChoose_mul_pow s hp0 hp1)
  have bound_integrable : Integrable (fun z ↦ ∑' n, bound n z) Λ := by
    have hint_q : Integrable q volume := by simpa only [q, Nat.cast_one, Real.rpow_neg_one] using
      integrable_one_add_norm_rpow_div_rpow_neg_euclideanTwo htheta hr halpha (k := 1) le_rfl
    rw [show (fun z ↦ ∑' n, bound n z) = fun z ↦
      (∑' n, ‖Ring.choose s (n + 1)‖ * p ^ (n + 1)) * q z.1 from funext fun _ ↦ tsum_mul_right]
    exact ((hint_q.smul_measure ENNReal.ofReal_ne_top).comp_fst F_t).const_mul _
  have hdct := hasSum_integral_of_dominated_convergence bound hF_meas h_bound
    (ae_of_all _ fun z ↦ hsum_coeff.mul_right (q z.1)) bound_integrable (ae_of_all _ hF_lim)
  have hterm (n : ℕ) : ∫ z, F n z ∂Λ = -(((lam * Real.pi * r ^ 2 *
      theta ^ (2 / alpha) : ℝ) : ℂ) * metaCharSeriesTerm alpha xi p F_t s (n + 1)) := by
    have hqx : ∫ x, q x ^ (n + 1) ∂Λx = lam * (Real.pi * r ^ 2 * theta ^ (2 / alpha) *
        ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2)) ^ (-((n + 1 : ℕ) : ℝ))) := by
      simp_rw [show ∀ x, q x ^ (n + 1) = (1 + ‖x‖ ^ alpha / (theta * r ^ alpha)) ^
        (-((n + 1 : ℕ) : ℝ)) from fun x ↦ by rw [Real.rpow_neg (by positivity), Real.rpow_natCast,
          inv_pow]]
      rw [integral_smul_measure, ENNReal.toReal_ofReal hlam, smul_eq_mul,
        integral_one_add_norm_rpow_div_rpow_neg_euclideanTwo htheta hr halpha (Nat.succ_pos n)]
    simp_rw [show ∀ z, F n z = (Ring.choose s (n + 1) * (-1 : ℂ) ^ (n + 1)) *
      (((q z.1 ^ (n + 1) : ℝ) : ℂ) * (((p * a' z.2) ^ (n + 1) : ℝ) : ℂ)) from fun z ↦ by
        dsimp only [F, u]; rw [neg_eq_neg_one_mul]; push_cast; simp only [mul_pow]; ring]
    rw [integral_const_mul, integral_prod_mul (μ := Λx) (ν := F_t)
      (fun x ↦ ((q x ^ (n + 1) : ℝ) : ℂ)) (fun t ↦ (((p * a' t) ^ (n + 1) : ℝ) : ℂ)),
      integral_complex_ofReal, integral_complex_ofReal, hqx,
      integral_mark_factor_pow_eq F_t hF (n + 1), metaCharSeriesTerm_succ,
      show (-1 : ℂ) ^ (n + 1) = -((-1 : ℂ) ^ (n + 2)) by rw [pow_succ _ (n + 1)]; ring]
    push_cast; ring
  simp_rw [hterm] at hdct
  have hshift := (hasSum_nat_add_iff' 1).mpr
    (summable_metaCharSeriesTerm F_t halpha hxi0 hxi1 hp0 hp1 hF s).hasSum
  simp only [Finset.sum_range_one, metaCharSeriesTerm_zero, sub_zero] at hshift
  exact hdct.unique (by simpa only [add_comm 1] using (hshift.mul_left
    ((lam * Real.pi * r ^ 2 * theta ^ (2 / alpha) : ℝ) : ℂ)).neg)

/-- **Appendix D (`equ:MY_moment`, `equ:MY_reduce`; eqs. (54)–(55), lines 950–975)**: for any
integer `m : ℕ` (`2 < α`, `0 ≤ λ`, `0 < θ, r`, `0 < ξ ≤ 1`, `0 ≤ p < 1`, marks in `[0, 1]`), the
`m`-th moment of `metaCondSuccessProb` equals `metaMoment theta r alpha rho lam xi p F_t m`. -/
theorem integral_metaCondSuccessProb_pow_eq
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod F_t))
    (hlam : 0 ≤ lam) (htheta : 0 < theta) (hr : 0 < r) (halpha : 2 < alpha)
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hF : ∀ᵐ t ∂F_t, t ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    ∫ ω, (metaCondSuccessProb theta r alpha rho p xi (M ω)) ^ m ∂P =
      metaMoment theta r alpha rho lam xi p F_t m := by
  have hcp := (integral_metaCondSuccessProb_cpow_eq (rho := rho) hM hlam htheta hr halpha
    hxi0 hxi1 hp0 hp1 hF (s := (m : ℂ)) (by simp)).2
  have hcol : ∑' k : ℕ, metaCharSeriesTerm alpha xi p F_t (m : ℂ) k =
      ((∑ k ∈ Finset.Icc 1 m, (Nat.choose m k : ℝ) * ((-1 : ℝ) ^ (k + 1) *
        ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2)) ^ (-(k : ℝ))) *
        ∫ t, (p * xi / (xi + (1 - xi) * p * t)) ^ k ∂F_t : ℝ) : ℂ) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 m) fun k hk ↦ by
      simp only [Finset.mem_Icc, not_and, not_le] at hk
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · simp [metaCharSeriesTerm_def, hk0, Ring.choose_natCast,
          Nat.choose_eq_zero_of_lt (hk (Nat.pos_of_ne_zero hk0))]]
    push_cast; refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [metaCharSeriesTerm_def, Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1,
      ↓reduceIte, Ring.choose_natCast]; push_cast; ring
  have hlhs : (∫ ω, (metaCondSuccessProb theta r alpha rho p xi (M ω) : ℂ) ^ (m : ℂ) ∂P) =
      ((∫ ω, (metaCondSuccessProb theta r alpha rho p xi (M ω)) ^ m ∂P : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [Complex.cpow_natCast])
  rw [hlhs, hcol] at hcp; rw [metaMoment_def]
  exact Complex.ofReal_injective (hcp.trans (by rw [Complex.ofReal_exp]; congr 1; push_cast; ring))

/-- Complex imaginary-order transform identity (`s = Complex.I * omega`) matching eq. (11). -/
theorem integral_metaCondSuccessProb_cpow_I_mul_eq
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod F_t))
    (hlam : 0 ≤ lam) (htheta : 0 < theta) (hr : 0 < r) (halpha : 2 < alpha)
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hF : ∀ᵐ t ∂F_t, t ∈ Set.Icc (0 : ℝ) 1) (omega : ℝ) :
    ∫ ω, (metaCondSuccessProb theta r alpha rho p xi (M ω) : ℂ) ^ (Complex.I * (omega : ℂ)) ∂P =
      metaCharFunTransform theta r alpha rho lam xi p F_t omega := by
  simpa only [metaCharFunTransform_def] using (integral_metaCondSuccessProb_cpow_eq (rho := rho)
    hM hlam htheta hr halpha hxi0 hxi1 hp0 hp1 hF (s := Complex.I * (omega : ℂ)) (by simp)).2

private lemma isProb_and_ae_pos_map_metaCondSuccessProb
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod F_t))
    (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho) (halpha : 2 < alpha)
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hF : ∀ᵐ t ∂F_t, t ∈ Set.Icc (0 : ℝ) 1) :
    let ν := P.map fun ω ↦ metaCondSuccessProb theta r alpha rho p xi (M ω)
    IsProbabilityMeasure ν ∧ ∀ᵐ t ∂ν, 0 < t := by
  let _ := hM.isProbabilityMeasure
  have hm : Measurable fun ω ↦ metaCondSuccessProb theta r alpha rho p xi (M ω) :=
    (measurable_metaCondSuccessProb theta r alpha rho p xi).comp hM.measurable
  exact ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance,
    (ae_map_iff hm.aemeasurable measurableSet_Ioi).mpr ((ae_metaCondSuccessProb_mem_Ioc hM htheta hr
      hrho halpha hxi0 hxi1 hp0 hp1 hF).mono fun _ hω ↦ hω.1)⟩

/-- Pushforward form of `integral_metaCondSuccessProb_cpow_I_mul_eq` on
`ν := P.map (fun ω ↦ metaCondSuccessProb theta r alpha rho p xi (M ω))`. -/
theorem integral_map_metaCondSuccessProb_cpow_I_mul_eq
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod F_t))
    (hlam : 0 ≤ lam) (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho) (halpha : 2 < alpha)
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hF : ∀ᵐ t ∂F_t, t ∈ Set.Icc (0 : ℝ) 1) (omega : ℝ) :
    ∫ t, (t : ℂ) ^ (Complex.I * (omega : ℂ)) ∂(P.map
        fun ω ↦ metaCondSuccessProb theta r alpha rho p xi (M ω)) =
      metaCharFunTransform theta r alpha rho lam xi p F_t omega := by
  have hν_pos := (isProb_and_ae_pos_map_metaCondSuccessProb (rho := rho) hM htheta hr hrho halpha
    hxi0 hxi1 hp0 hp1 hF).2
  have hm : AEMeasurable (fun ω ↦ metaCondSuccessProb theta r alpha rho p xi (M ω)) P :=
    ((measurable_metaCondSuccessProb theta r alpha rho p xi).comp hM.measurable).aemeasurable
  have hcp_meas : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (Complex.I * (omega : ℂ)))
      (P.map fun ω ↦ metaCondSuccessProb theta r alpha rho p xi (M ω)) :=
    (Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
      Real.measurable_log).mul measurable_const)).aestronglyMeasurable.congr (hν_pos.mono fun t ht ↦
        by simp only [Function.comp_apply, Pi.mul_apply]; rw [Complex.cpow_def_of_ne_zero
          (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.ofReal_log ht.le])
  rw [integral_map hm hcp_meas]; exact integral_metaCondSuccessProb_cpow_I_mul_eq (rho := rho) hM
    hlam htheta hr halpha hxi0 hxi1 hp0 hp1 hF omega

/-- **Theorem 1 (`thm:Meta_SINR`, eq. (11), symmetric CDF form)**: Gil–Pelaez inversion recovers
`gilPelaezSymmetricCdf ν u` for `ν := P.map (metaCondSuccessProb ... ∘ M)` at every `u > 0`. -/
theorem tendsto_metaDist_gilPelaezSymmetricCdf
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod F_t))
    (hlam : 0 ≤ lam) (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho) (halpha : 2 < alpha)
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hF : ∀ᵐ t ∂F_t, t ∈ Set.Icc (0 : ℝ) 1) {u : ℝ} (hu : 0 < u) :
    let ν := P.map fun ω ↦ metaCondSuccessProb theta r alpha rho p xi (M ω)
    Tendsto (fun q : ℝ × ℝ ↦ 1 / 2 - (∫ omega in q.1..q.2,
        ((u : ℂ) ^ (-(Complex.I * (omega : ℂ))) *
          metaCharFunTransform theta r alpha rho lam xi p F_t omega).im / omega) / Real.pi)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (gilPelaezSymmetricCdf ν u)) := by
  intro ν
  obtain ⟨_, hν_pos⟩ := isProb_and_ae_pos_map_metaCondSuccessProb (rho := rho) hM htheta hr hrho
    halpha hxi0 hxi1 hp0 hp1 hF
  refine (tendsto_gilPelaez_rpow_of_pos ν hν_pos hu).congr fun q ↦ ?_; congr 2
  exact intervalIntegral.integral_congr fun omega _ ↦ by rw [
    integral_map_metaCondSuccessProb_cpow_I_mul_eq (rho := rho) hM hlam htheta hr hrho halpha
      hxi0 hxi1 hp0 hp1 hF omega]

/-- **Theorem 1 (`thm:Meta_SINR`, eq. (11), continuity-point CDF form)**: at every continuity
point `u > 0` of `cdf ν`, the Gil–Pelaez inversion integral converges to `cdf ν u`. -/
theorem tendsto_metaDist_cdf_of_continuousAt
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod F_t))
    (hlam : 0 ≤ lam) (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho) (halpha : 2 < alpha)
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hF : ∀ᵐ t ∂F_t, t ∈ Set.Icc (0 : ℝ) 1) {u : ℝ} (hu : 0 < u)
    (hcont : ContinuousAt (cdf (P.map fun ω ↦ metaCondSuccessProb theta r alpha rho p xi (M ω)))
      u) :
    Tendsto (fun q : ℝ × ℝ ↦ 1 / 2 - (∫ omega in q.1..q.2,
        ((u : ℂ) ^ (-(Complex.I * (omega : ℂ))) *
          metaCharFunTransform theta r alpha rho lam xi p F_t omega).im / omega) / Real.pi)
      (𝓝[>] (0 : ℝ) ×ˢ atTop)
      (𝓝 (cdf (P.map fun ω ↦ metaCondSuccessProb theta r alpha rho p xi (M ω)) u)) := by
  let ν := P.map fun ω ↦ metaCondSuccessProb theta r alpha rho p xi (M ω)
  have _ := (isProb_and_ae_pos_map_metaCondSuccessProb (rho := rho) hM htheta hr hrho halpha
    hxi0 hxi1 hp0 hp1 hF).1
  rw [← gilPelaezSymmetricCdf_eq_cdf_of_continuousAt ν hcont]
  exact tendsto_metaDist_gilPelaezSymmetricCdf hM hlam htheta hr hrho halpha hxi0 hxi1 hp0 hp1
    hF hu

end MarkedPPP

/-- **Theorem 1 (`thm:Meta_SINR`, eq. (11), fixed-point equation)**: when `F` is a stationary
fixed point (`HasLaw (metaCondSuccessProb ... ∘ M) F P`), Gil–Pelaez inversion recovers
`gilPelaezSymmetricCdf F u` for `u > 0`, and `cdf F u` at continuity points. -/
theorem metaDist_fixedPoint_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {lam theta r alpha rho p xi : ℝ}
    {F : Measure ℝ} [IsProbabilityMeasure F]
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod F))
    (hlam : 0 ≤ lam) (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho) (halpha : 2 < alpha)
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hF : ∀ᵐ t ∂F, t ∈ Set.Icc (0 : ℝ) 1)
    (hLaw : HasLaw (fun ω ↦ metaCondSuccessProb theta r alpha rho p xi (M ω)) F P)
    {u : ℝ} (hu : 0 < u) :
    Tendsto (fun q : ℝ × ℝ ↦ 1 / 2 - (∫ omega in q.1..q.2,
        ((u : ℂ) ^ (-(Complex.I * (omega : ℂ))) *
          metaCharFunTransform theta r alpha rho lam xi p F omega).im / omega) / Real.pi)
      (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (gilPelaezSymmetricCdf F u)) ∧
      (ContinuousAt (cdf F) u →
        Tendsto (fun q : ℝ × ℝ ↦ 1 / 2 - (∫ omega in q.1..q.2,
            ((u : ℂ) ^ (-(Complex.I * (omega : ℂ))) *
              metaCharFunTransform theta r alpha rho lam xi p F omega).im / omega) / Real.pi)
          (𝓝[>] (0 : ℝ) ×ˢ atTop) (𝓝 (cdf F u))) := by
  have hsym := tendsto_metaDist_gilPelaezSymmetricCdf hM hlam htheta hr hrho halpha
    hxi0 hxi1 hp0 hp1 hF hu
  dsimp only at hsym; rw [hLaw.map_eq] at hsym
  exact ⟨hsym, fun hcont ↦ by rwa [gilPelaezSymmetricCdf_eq_cdf_of_continuousAt F hcont] at hsym⟩

/-- Non-vacuity witnesses for Theorem 1 (`λ = 0` exact fixed point and `λ = 1` positive-density
marked PPP moment identity). -/
theorem exists_metaDist_nonvacuity_witnesses :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (F : Measure ℝ),
      IsProbabilityMeasure F ∧ IsPoissonRandomMeasure P M
        ((ENNReal.ofReal 0 • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod F) ∧
      (∀ᵐ t ∂F, t ∈ Set.Icc (0 : ℝ) 1) ∧
      HasLaw (fun ω ↦ metaCondSuccessProb 1 1 4 1 (1 / 2) (1 / 2) (M ω)) F P) ∧
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)), IsPoissonRandomMeasure P M
        ((ENNReal.ofReal 1 • (volume : Measure (EuclideanSpace ℝ (Fin 2)))).prod
          (betaMeasure 1 1)) ∧ (∀ᵐ t ∂betaMeasure 1 1, t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ m : ℕ, ∫ ω, (metaCondSuccessProb 1 1 4 1 (1 / 2) (1 / 2) (M ω)) ^ m ∂P =
        metaMoment 1 1 4 1 1 (1 / 2) (1 / 2) (betaMeasure 1 1) m)) := by
  refine ⟨?_, ?_⟩
  · let F : Measure ℝ := Measure.dirac (Real.exp (-1))
    let Λx : Measure (EuclideanSpace ℝ (Fin 2)) := ENNReal.ofReal 0 • volume
    have _ : SigmaFinite Λx := sigmaFinite_ofReal_smul_volume 0
    have hM := isPoissonRandomMeasure_poissonLaw (Λx.prod F); have _ := hM.isProbabilityMeasure
    have hae : (fun ω ↦ metaCondSuccessProb 1 1 4 1 (1 / 2) (1 / 2) (id ω)) =ᵐ[
        (Λx.prod F).poissonLaw] fun _ ↦ Real.exp (-1) :=
      (ae_zero_measure_of_intensity_zero hM MeasurableSet.univ (by simp [Λx])).mono
        fun _ hω ↦ by
          dsimp only; rw [Measure.measure_univ_eq_zero.mp hω, metaCondSuccessProb_zero]; norm_num
    have hFs : ∀ᵐ t ∂F, t ∈ Set.Icc (0 : ℝ) 1 := by
      simp only [F, ae_dirac_eq, eventually_pure, Set.mem_Icc]
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by norm_num)⟩
    exact ⟨Measure (EuclideanSpace ℝ (Fin 2) × ℝ), inferInstance, (Λx.prod F).poissonLaw, id, F,
      inferInstance, hM, hFs, ⟨((measurable_metaCondSuccessProb 1 1 4 1 (1 / 2) (1 / 2)).comp
        hM.measurable).aemeasurable,
        by rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]⟩⟩
  · let _ := isProbabilityMeasureBeta one_pos one_pos
    obtain ⟨Ω, mΩ, P, M, _, hM⟩ := exists_isPoissonRandomMeasure_prod
      ((1 : ℝ≥0) • (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (betaMeasure 1 1)
    exact ⟨Ω, mΩ, P, M, by simpa using hM, ae_mem_Icc_betaMeasure 1 1, fun m ↦
      integral_metaCondSuccessProb_pow_eq (by simpa using hM) zero_le_one one_pos one_pos
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (ae_mem_Icc_betaMeasure 1 1) m⟩

/-! ### Corollary 1: Repaired Beta approximation and errata counterexamples -/

/-- Beta first shape parameter $a = \kappa \beta / (1 - \kappa)$ from eqs. (12)–(13). -/
def betaApproxAlpha (kappa beta : ℝ) : ℝ := kappa * beta / (1 - kappa)
/-- Defining equation for `betaApproxAlpha`. -/
theorem betaApproxAlpha_def (kappa beta : ℝ) :
    betaApproxAlpha kappa beta = kappa * beta / (1 - kappa) := (rfl)
/-- Applied formula for `betaApproxAlpha`. -/
@[simp] theorem betaApproxAlpha_apply (kappa beta : ℝ) :
    betaApproxAlpha kappa beta = kappa * beta / (1 - kappa) := (rfl)

/-- Repaired Beta second shape parameter $\beta = (1 - c_1)(c_1 - c_2) / (c_2 - c_1^2)$ fixing
eq. (14) (`AoI_RAN_TWC_v3.tex:425`). -/
def betaApproxBetaRepaired (c1 c2 : ℝ) : ℝ := (1 - c1) * (c1 - c2) / (c2 - c1 ^ 2)
/-- Defining equation for `betaApproxBetaRepaired`. -/
theorem betaApproxBetaRepaired_def (c1 c2 : ℝ) :
    betaApproxBetaRepaired c1 c2 = (1 - c1) * (c1 - c2) / (c2 - c1 ^ 2) := (rfl)
/-- Applied formula for `betaApproxBetaRepaired`. -/
@[simp] theorem betaApproxBetaRepaired_apply (c1 c2 : ℝ) :
    betaApproxBetaRepaired c1 c2 = (1 - c1) * (c1 - c2) / (c2 - c1 ^ 2) := (rfl)

/-- `betaPDFReal` form matching eq. (12) (`AoI_RAN_TWC_v3.tex:420`) on `(0, 1)`. -/
theorem betaPDFReal_betaApprox_eq {kappa beta u : ℝ} (hk : kappa ≠ 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    betaPDFReal (betaApproxAlpha kappa beta) beta u =
      u ^ ((kappa * (beta + 1) - 1) / (1 - kappa)) * (1 - u) ^ (beta - 1) /
        ProbabilityTheory.beta (kappa * beta / (1 - kappa)) beta := by
  have hk1 : 1 - kappa ≠ 0 := sub_ne_zero.mpr hk.symm
  rw [betaPDFReal, ite_eq_left ⟨hu.1, hu.2⟩, betaApproxAlpha_apply,
    show kappa * beta / (1 - kappa) - 1 = (kappa * (beta + 1) - 1) / (1 - kappa) by
      field_simp [hk1]; ring]; ring

/-- **Exact Beta moment-matching theorem** (Corollary 1 / Appendix E): when `0 < c1` and
`c1 ^ 2 < c2 < c1`, `betaMeasure a b` matches mean `c1`, variance `c2 - c1 ^ 2`, and second
moment `c2`. -/
theorem betaApprox_moment_match {c1 c2 : ℝ} (hc1 : 0 < c1) (hc12 : c1 ^ 2 < c2)
    (hc21 : c2 < c1) :
    let b := betaApproxBetaRepaired c1 c2; let a := betaApproxAlpha c1 b
    0 < a ∧ 0 < b ∧ c1 < 1 ∧ ∫ x, x ∂betaMeasure a b = c1 ∧
      variance id (betaMeasure a b) = c2 - c1 ^ 2 ∧ ∫ x, x ^ 2 ∂betaMeasure a b = c2 := by
  intro b a
  have hc1_lt : c1 < 1 := by by_contra hge; push Not at hge; nlinarith
  have h1c : 0 < 1 - c1 := sub_pos.mpr hc1_lt
  have hdiff : 0 < c1 - c2 := sub_pos.mpr hc21; have hvar : 0 < c2 - c1 ^ 2 := sub_pos.mpr hc12
  have hb_pos : 0 < b := by dsimp only [b, betaApproxBetaRepaired]; positivity
  have ha_pos : 0 < a := by dsimp only [a, betaApproxAlpha]; positivity
  have hmean : ∫ x, x ∂betaMeasure a b = c1 := by
    rw [integral_id_betaMeasure ha_pos hb_pos, show a + b = b / (1 - c1) by
      dsimp only [a, betaApproxAlpha]; field_simp [h1c.ne']; ring]
    dsimp only [a, betaApproxAlpha]; field_simp [h1c.ne', hb_pos.ne']
  have hvar_eq : variance id (betaMeasure a b) = c2 - c1 ^ 2 := by
    rw [variance_id_betaMeasure ha_pos hb_pos]; have hden : a + b + 1 ≠ 0 := by positivity
    dsimp only [a, b, betaApproxAlpha, betaApproxBetaRepaired]
    field_simp [h1c.ne', hvar.ne', hdiff.ne']; ring
  let _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha_pos hb_pos
  have hv := variance_eq_sub (memLp_of_bounded (ae_mem_Icc_betaMeasure a b)
    measurable_id.aestronglyMeasurable 2 : MemLp id 2 (betaMeasure a b))
  have hvar' : variance (fun x : ℝ ↦ x) (betaMeasure a b) = c2 - c1 ^ 2 := hvar_eq
  rw [hvar', hmean] at hv; simp only [Pi.pow_apply] at hv
  exact ⟨ha_pos, hb_pos, hc1_lt, hmean, hvar_eq, by linarith⟩

/-- Iterative interference coefficient `η^{(k)}` matching Appendix D (`equ:MY_reduce`; eq. (55),
lines 967–975) and repaired eq. (16). -/
def etaIterTerm (alpha xi p : ℝ) (F : Measure ℝ) (k : ℕ) : ℝ :=
  ((-1 : ℝ) ^ (k + 1) * ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2)) ^ (-(k : ℝ))) *
    ∫ t, (p * xi / (xi + (1 - xi) * p * t)) ^ k ∂F
/-- Defining equation for `etaIterTerm`. -/
theorem etaIterTerm_def (alpha xi p : ℝ) (F : Measure ℝ) (k : ℕ) :
    etaIterTerm alpha xi p F k = ((-1 : ℝ) ^ (k + 1) *
      ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2)) ^ (-(k : ℝ))) *
      ∫ t, (p * xi / (xi + (1 - xi) * p * t)) ^ k ∂F := (rfl)
/-- Applied formula for `etaIterTerm`. -/
@[simp] theorem etaIterTerm_apply (alpha xi p : ℝ) (F : Measure ℝ) (k : ℕ) :
    etaIterTerm alpha xi p F k = ((-1 : ℝ) ^ (k + 1) *
      ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2)) ^ (-(k : ℝ))) *
      ∫ t, (p * xi / (xi + (1 - xi) * p * t)) ^ k ∂F := (rfl)

/-- Beta-PDF integral representation of `etaIterTerm` matching eq. (16). -/
theorem etaIterTerm_betaMeasure {alpha xi p a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    etaIterTerm alpha xi p (betaMeasure a b) k =
      ((-1 : ℝ) ^ (k + 1) * ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2)) ^ (-(k : ℝ))) *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          betaPDFReal a b t * (p * xi / (xi + (1 - xi) * p * t)) ^ k := by
  rw [etaIterTerm_def, integral_betaMeasure_eq ha hb]; congr 1
  simp_rw [smul_eq_mul]; rw [← integral_indicator measurableSet_Ioo]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by
    by_cases ht : 0 < t ∧ t < 1 <;> simp [betaPDFReal, Set.mem_Ioo, ht])

/-- Moment update formula `c_n^{(m)}` from eq. (15) using the coefficient sequence `eta`. -/
def betaApproxMoment (theta r alpha rho lam : ℝ) (eta : ℕ → ℝ) (m : ℕ) : ℝ :=
  Real.exp (-(m * theta * r ^ alpha / rho) - lam * Real.pi * r ^ 2 * theta ^ (2 / alpha) *
    ∑ k ∈ Finset.Icc 1 m, (Nat.choose m k : ℝ) * eta k)
/-- Defining equation for `betaApproxMoment`. -/
theorem betaApproxMoment_def (theta r alpha rho lam : ℝ) (eta : ℕ → ℝ) (m : ℕ) :
    betaApproxMoment theta r alpha rho lam eta m = Real.exp (-(m * theta * r ^ alpha / rho) -
      lam * Real.pi * r ^ 2 * theta ^ (2 / alpha) *
        ∑ k ∈ Finset.Icc 1 m, (Nat.choose m k : ℝ) * eta k) := (rfl)
/-- Applied formula for `betaApproxMoment`. -/
@[simp] theorem betaApproxMoment_apply (theta r alpha rho lam : ℝ) (eta : ℕ → ℝ) (m : ℕ) :
    betaApproxMoment theta r alpha rho lam eta m = Real.exp (-(m * theta * r ^ alpha / rho) -
      lam * Real.pi * r ^ 2 * theta ^ (2 / alpha) *
        ∑ k ∈ Finset.Icc 1 m, (Nat.choose m k : ℝ) * eta k) := (rfl)

/-- Identification between `metaMoment` (Appendix D `equ:MY_moment`, `equ:MY_reduce`; eqs.
(54)–(55), lines 950–975) and `betaApproxMoment`. -/
theorem metaMoment_eq_betaApproxMoment (theta r alpha rho lam xi p : ℝ) (F_t : Measure ℝ)
    (m : ℕ) : metaMoment theta r alpha rho lam xi p F_t m =
    betaApproxMoment theta r alpha rho lam (etaIterTerm alpha xi p F_t) m := by
  rw [metaMoment_def, betaApproxMoment_def]; simp only [etaIterTerm_apply, mul_assoc]

/-- One iteration step of the repaired Beta approximation recursion (13)–(16). -/
def betaApproxStep (theta r alpha rho lam xi p : ℝ) (F : Measure ℝ) : Measure ℝ :=
  let c1 := betaApproxMoment theta r alpha rho lam (etaIterTerm alpha xi p F) 1
  let c2 := betaApproxMoment theta r alpha rho lam (etaIterTerm alpha xi p F) 2
  let b := betaApproxBetaRepaired c1 c2
  betaMeasure (betaApproxAlpha c1 b) b
/-- Defining equation for `betaApproxStep`. -/
theorem betaApproxStep_def (theta r alpha rho lam xi p : ℝ) (F : Measure ℝ) :
    betaApproxStep theta r alpha rho lam xi p F =
      let c1 := betaApproxMoment theta r alpha rho lam (etaIterTerm alpha xi p F) 1
      let c2 := betaApproxMoment theta r alpha rho lam (etaIterTerm alpha xi p F) 2
      let b := betaApproxBetaRepaired c1 c2; betaMeasure (betaApproxAlpha c1 b) b := (rfl)
/-- Applied formula for `betaApproxStep`. -/
@[simp] theorem betaApproxStep_apply (theta r alpha rho lam xi p : ℝ) (F : Measure ℝ) :
    betaApproxStep theta r alpha rho lam xi p F =
      let c1 := betaApproxMoment theta r alpha rho lam (etaIterTerm alpha xi p F) 1
      let c2 := betaApproxMoment theta r alpha rho lam (etaIterTerm alpha xi p F) 2
      let b := betaApproxBetaRepaired c1 c2; betaMeasure (betaApproxAlpha c1 b) b := (rfl)

/-- Repaired initial interference term $\eta_0^{(k)}$ from eq. (17) (`AoI_RAN_TWC_v3.tex:437`),
without the spurious `(-1)^{k+1}` sign or `π * θ ^ δ` factor. -/
def etaInitTermRepaired (alpha xi p : ℝ) (k : ℕ) : ℝ :=
  (∏ j ∈ Finset.range (k - 1), (2 / alpha - 1 - (j : ℝ)) / ((j : ℝ) + 1)) *
    (2 * Real.pi / (alpha * Real.sin (Real.pi * (2 / alpha)))) * (p * xi) ^ k
/-- Defining equation for `etaInitTermRepaired`. -/
theorem etaInitTermRepaired_def (alpha xi p : ℝ) (k : ℕ) :
    etaInitTermRepaired alpha xi p k =
      (∏ j ∈ Finset.range (k - 1), (2 / alpha - 1 - (j : ℝ)) / ((j : ℝ) + 1)) *
        (2 * Real.pi / (alpha * Real.sin (Real.pi * (2 / alpha)))) * (p * xi) ^ k := (rfl)
/-- Applied formula for `etaInitTermRepaired`. -/
@[simp] theorem etaInitTermRepaired_apply (alpha xi p : ℝ) (k : ℕ) :
    etaInitTermRepaired alpha xi p k =
      (∏ j ∈ Finset.range (k - 1), (2 / alpha - 1 - (j : ℝ)) / ((j : ℝ) + 1)) *
        (2 * Real.pi / (alpha * Real.sin (Real.pi * (2 / alpha)))) * (p * xi) ^ k := (rfl)

/-- Product expansion of `Ring.choose r m` on `ℝ`. -/
theorem ringChoose_real_eq_prod_range (r : ℝ) (m : ℕ) :
    Ring.choose r m = ∏ j ∈ Finset.range m, (r - (j : ℝ)) / ((j : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsmul := Ring.descPochhammer_eq_factorial_smul_choose r (m + 1)
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast, pow_zero, pow_one, nsmul_eq_mul,
      nsmul_eq_mul, mul_one, Ring.descPochhammer_eq_factorial_smul_choose r m, nsmul_eq_mul,
      Nat.factorial_succ] at hsmul; push_cast at hsmul
    have hrec : Ring.choose r (m + 1) = Ring.choose r m * ((r - (m : ℝ)) / ((m : ℝ) + 1)) :=
      mul_left_cancel₀ (by positivity : ((m : ℝ) + 1) * (m.factorial : ℝ) ≠ 0)
        (by rw [← mul_assoc]; exact hsmul.symm.trans (by field_simp))
    rw [hrec, ih, Finset.prod_range_succ]

private lemma gamma_sub_ratio_eq_prod_range {δ : ℝ} (hδ1 : δ < 1) (m : ℕ) :
    (-1 : ℝ) ^ (m + 2) * Real.Gamma ((m : ℝ) + 1 - δ) / Real.Gamma ((m : ℝ) + 1) =
      (∏ j ∈ Finset.range m, (δ - 1 - (j : ℝ)) / ((j : ℝ) + 1)) * Real.Gamma (1 - δ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hnum : 0 < (m : ℝ) + 1 - δ := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hden : 0 < (m : ℝ) + 1 := by positivity
    rw [show ((m + 1 : ℕ) : ℝ) + 1 - δ = ((m : ℝ) + 1 - δ) + 1 by push_cast; ring,
      show ((m + 1 : ℕ) : ℝ) + 1 = ((m : ℝ) + 1) + 1 by push_cast; ring,
      Real.Gamma_add_one hnum.ne', Real.Gamma_add_one hden.ne', pow_succ (-1 : ℝ) (m + 2),
      Finset.prod_range_succ, mul_right_comm (∏ j ∈ Finset.range m, _), ← ih]
    field_simp [hden.ne', (Real.Gamma_pos_of_pos hden).ne']; ring

/-- **Exact Euler Beta / Reflection closed form** for the radial factor in eq. (17) (`2 < α`,
`1 ≤ k`). -/
theorem radialCoeff_eq_prod_sin {alpha : ℝ} {k : ℕ} (halpha : 2 < alpha) (hk : 1 ≤ k) :
    (-1 : ℝ) ^ (k + 1) * ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2)) ^ (-(k : ℝ)) =
      (∏ j ∈ Finset.range (k - 1), (2 / alpha - 1 - (j : ℝ)) / ((j : ℝ) + 1)) *
        (2 * Real.pi / (alpha * Real.sin (Real.pi * (2 / alpha)))) := by
  have hα0 : 0 < alpha := by linarith
  have hδ1 : 2 / alpha < 1 := (div_lt_one hα0).mpr halpha
  have hsin : 0 < Real.sin (Real.pi * (2 / alpha)) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (div_pos two_pos hα0)) (mul_lt_of_lt_one_right Real.pi_pos hδ1)
  rw [integral_one_add_rpow_rpow_neg_eq_beta halpha (hδ1.trans_le (by exact_mod_cast hk)),
    ProbabilityTheory.beta, show 2 / alpha + ((k : ℝ) - 2 / alpha) = (k : ℝ) by ring]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [Nat.add_sub_cancel]
  calc (-1 : ℝ) ^ (m + 1 + 1) * (2 / alpha * (Real.Gamma (2 / alpha) *
        Real.Gamma (((m + 1 : ℕ) : ℝ) - 2 / alpha) / Real.Gamma ((m + 1 : ℕ) : ℝ)))
      = (2 / alpha) * Real.Gamma (2 / alpha) * ((-1 : ℝ) ^ (m + 2) *
          Real.Gamma ((m : ℝ) + 1 - 2 / alpha) / Real.Gamma ((m : ℝ) + 1)) := by push_cast; ring
    _ = (∏ j ∈ Finset.range m, (2 / alpha - 1 - (j : ℝ)) / ((j : ℝ) + 1)) *
          ((2 / alpha) * (Real.Gamma (2 / alpha) * Real.Gamma (1 - 2 / alpha))) := by
        rw [gamma_sub_ratio_eq_prod_range hδ1 m]; ring
    _ = _ := by
        rw [Real.Gamma_mul_Gamma_one_sub (2 / alpha)]; congr 1; field_simp [hα0.ne', hsin.ne']

/-- Exact integral formula for `etaInitTermRepaired` when `2 < alpha` and `1 ≤ k`. -/
theorem etaInitTermRepaired_eq_integral {alpha xi p : ℝ} {k : ℕ}
    (halpha : 2 < alpha) (hk : 1 ≤ k) :
    etaInitTermRepaired alpha xi p k = ((-1 : ℝ) ^ (k + 1) *
      ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2)) ^ (-(k : ℝ))) * (p * xi) ^ k := by
  rw [etaInitTermRepaired_def, radialCoeff_eq_prod_sin halpha hk]

/-- Binomial-coefficient form of `etaInitTermRepaired` matching repaired eq. (17). -/
theorem etaInitTermRepaired_eq_ringChoose (alpha xi p : ℝ) (k : ℕ) :
    etaInitTermRepaired alpha xi p k = Ring.choose (2 / alpha - 1) (k - 1) *
      (2 * Real.pi / (alpha * Real.sin (Real.pi * (2 / alpha)))) * (p * xi) ^ k := by
  rw [etaInitTermRepaired_def, ringChoose_real_eq_prod_range]

/-- Initial Beta approximation measure (`n = 1` stage in Corollary 1, built from
`etaInitTermRepaired`). -/
def betaApproxInitMeasure (theta r alpha rho lam xi p : ℝ) : Measure ℝ :=
  let c1 := betaApproxMoment theta r alpha rho lam (etaInitTermRepaired alpha xi p) 1
  let c2 := betaApproxMoment theta r alpha rho lam (etaInitTermRepaired alpha xi p) 2
  let b := betaApproxBetaRepaired c1 c2; betaMeasure (betaApproxAlpha c1 b) b
/-- Defining equation for `betaApproxInitMeasure`. -/
theorem betaApproxInitMeasure_def (theta r alpha rho lam xi p : ℝ) :
    betaApproxInitMeasure theta r alpha rho lam xi p =
      let c1 := betaApproxMoment theta r alpha rho lam (etaInitTermRepaired alpha xi p) 1
      let c2 := betaApproxMoment theta r alpha rho lam (etaInitTermRepaired alpha xi p) 2
      let b := betaApproxBetaRepaired c1 c2; betaMeasure (betaApproxAlpha c1 b) b := (rfl)
/-- Applied formula for `betaApproxInitMeasure`. -/
@[simp] theorem betaApproxInitMeasure_apply (theta r alpha rho lam xi p : ℝ) :
    betaApproxInitMeasure theta r alpha rho lam xi p =
      let c1 := betaApproxMoment theta r alpha rho lam (etaInitTermRepaired alpha xi p) 1
      let c2 := betaApproxMoment theta r alpha rho lam (etaInitTermRepaired alpha xi p) 2
      let b := betaApproxBetaRepaired c1 c2; betaMeasure (betaApproxAlpha c1 b) b := (rfl)

/-- Full `ℕ`-indexed Beta approximation measure sequence `(F_{n+1})_{n ≥ 0}` of Corollary 1,
starting at `betaApproxInitMeasure` and iterating `betaApproxStep`. -/
def betaApproxMeasureSeq (theta r alpha rho lam xi p : ℝ) : ℕ → Measure ℝ
  | 0 => betaApproxInitMeasure theta r alpha rho lam xi p
  | n + 1 => betaApproxStep theta r alpha rho lam xi p
      (betaApproxMeasureSeq theta r alpha rho lam xi p n)
/-- Base step of `betaApproxMeasureSeq`. -/
@[simp] theorem betaApproxMeasureSeq_zero (theta r alpha rho lam xi p : ℝ) :
    betaApproxMeasureSeq theta r alpha rho lam xi p 0 =
      betaApproxInitMeasure theta r alpha rho lam xi p := (rfl)
/-- Recursive step of `betaApproxMeasureSeq`. -/
@[simp] theorem betaApproxMeasureSeq_succ (theta r alpha rho lam xi p : ℝ) (n : ℕ) :
    betaApproxMeasureSeq theta r alpha rho lam xi p (n + 1) =
      betaApproxStep theta r alpha rho lam xi p
        (betaApproxMeasureSeq theta r alpha rho lam xi p n) := (rfl)

/-- Iterative interference coefficient sequence `η_n^{(k)}` matching `betaApproxMeasureSeq`
(`η_0^{(k)} = etaInitTermRepaired` at `n = 0`, and `etaIterTerm ... (F_n)` at `n + 1`). -/
def betaApproxEtaSeq (theta r alpha rho lam xi p : ℝ) : ℕ → ℕ → ℝ
  | 0 => etaInitTermRepaired alpha xi p
  | n + 1 => etaIterTerm alpha xi p (betaApproxMeasureSeq theta r alpha rho lam xi p n)
/-- Base case of `betaApproxEtaSeq`. -/
@[simp] theorem betaApproxEtaSeq_zero (theta r alpha rho lam xi p : ℝ) :
    betaApproxEtaSeq theta r alpha rho lam xi p 0 = etaInitTermRepaired alpha xi p := (rfl)
/-- Recursive step of `betaApproxEtaSeq`. -/
@[simp] theorem betaApproxEtaSeq_succ (theta r alpha rho lam xi p : ℝ) (n : ℕ) :
    betaApproxEtaSeq theta r alpha rho lam xi p (n + 1) =
      etaIterTerm alpha xi p (betaApproxMeasureSeq theta r alpha rho lam xi p n) := (rfl)

/-- Full `ℕ`-indexed Beta PDF sequence `f_n(u)` of Corollary 1 (`AoI_RAN_TWC_v3.tex:420`),
paired with `betaApproxMeasureSeq`. -/
def betaApproxPDFSeq (theta r alpha rho lam xi p : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  let eta := betaApproxEtaSeq theta r alpha rho lam xi p n
  let c1 := betaApproxMoment theta r alpha rho lam eta 1
  let c2 := betaApproxMoment theta r alpha rho lam eta 2
  let b := betaApproxBetaRepaired c1 c2; betaPDFReal (betaApproxAlpha c1 b) b u
/-- Defining equation for `betaApproxPDFSeq`. -/
theorem betaApproxPDFSeq_def (theta r alpha rho lam xi p : ℝ) (n : ℕ) (u : ℝ) :
    betaApproxPDFSeq theta r alpha rho lam xi p n u =
      let eta := betaApproxEtaSeq theta r alpha rho lam xi p n
      let c1 := betaApproxMoment theta r alpha rho lam eta 1
      let c2 := betaApproxMoment theta r alpha rho lam eta 2
      let b := betaApproxBetaRepaired c1 c2; betaPDFReal (betaApproxAlpha c1 b) b u := (rfl)
/-- Base case of `betaApproxPDFSeq`. -/
@[simp] theorem betaApproxPDFSeq_zero (theta r alpha rho lam xi p : ℝ) (u : ℝ) :
    betaApproxPDFSeq theta r alpha rho lam xi p 0 u =
      let c1 := betaApproxMoment theta r alpha rho lam (etaInitTermRepaired alpha xi p) 1
      let c2 := betaApproxMoment theta r alpha rho lam (etaInitTermRepaired alpha xi p) 2
      let b := betaApproxBetaRepaired c1 c2; betaPDFReal (betaApproxAlpha c1 b) b u := (rfl)
/-- Recursive step of `betaApproxPDFSeq`. -/
@[simp] theorem betaApproxPDFSeq_succ (theta r alpha rho lam xi p : ℝ) (n : ℕ) (u : ℝ) :
    betaApproxPDFSeq theta r alpha rho lam xi p (n + 1) u =
      let eta := etaIterTerm alpha xi p (betaApproxMeasureSeq theta r alpha rho lam xi p n)
      let c1 := betaApproxMoment theta r alpha rho lam eta 1
      let c2 := betaApproxMoment theta r alpha rho lam eta 2
      let b := betaApproxBetaRepaired c1 c2; betaPDFReal (betaApproxAlpha c1 b) b u := (rfl)

private lemma betaApproxMoments_order_of_eta {theta r alpha rho lam : ℝ} (hlam : 0 < lam)
    (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho) {eta : ℕ → ℝ} (h1 : 0 < eta 1)
    (h2 : eta 2 < 0) (h12 : 0 < eta 1 + eta 2) :
    let c1 := betaApproxMoment theta r alpha rho lam eta 1
    let c2 := betaApproxMoment theta r alpha rho lam eta 2
    0 < c1 ∧ c1 ^ 2 < c2 ∧ c2 < c1 ∧ c1 < 1 := by
  intro c1 c2
  set D : ℝ := theta * r ^ alpha / rho; set C : ℝ := lam * Real.pi * r ^ 2 * theta ^ (2 / alpha)
  have ⟨hD, hC⟩ : 0 < D ∧ 0 < C := ⟨by positivity, by positivity⟩
  have hc1_eq : c1 = Real.exp (-D - C * eta 1) := by
    simp only [c1, betaApproxMoment_apply, Nat.cast_one, one_mul, Finset.Icc_self,
      Finset.sum_singleton, Nat.choose_self, Nat.cast_one, D, C]
  have hc2_eq : c2 = Real.exp (-(2 * D) - C * (2 * eta 1 + eta 2)) := by
    have hs : ∑ k ∈ Finset.Icc 1 2, (Nat.choose 2 k : ℝ) * eta k = 2 * eta 1 + eta 2 := by
      rw [show (Finset.Icc 1 2 : Finset ℕ) = {1, 2} by decide]; simp
    simp only [c2, betaApproxMoment_apply, Nat.cast_ofNat, hs, D, C]; ring_nf
  have hC2 := mul_neg_of_pos_of_neg hC h2; have hC1 := mul_pos hC h1; have hC12 := mul_pos hC h12
  refine ⟨Real.exp_pos _, ?_, ?_, ?_⟩
  · rw [hc1_eq, hc2_eq, ← Real.exp_nat_mul]; apply Real.exp_lt_exp.mpr; push_cast; linarith
  · rw [hc1_eq, hc2_eq]; apply Real.exp_lt_exp.mpr; linarith
  · rw [hc1_eq, Real.exp_lt_one_iff]; linarith

private lemma betaApproxStep_eta_pos {alpha xi p : ℝ} (halpha : 2 < alpha) (hxi0 : 0 < xi)
    (hxi1 : xi ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) {F : Measure ℝ} [IsProbabilityMeasure F]
    (hFIcc : ∀ᵐ t ∂F, t ∈ Set.Icc (0 : ℝ) 1) :
    0 < etaIterTerm alpha xi p F 1 ∧ etaIterTerm alpha xi p F 2 < 0 ∧
      0 < etaIterTerm alpha xi p F 1 + etaIterTerm alpha xi p F 2 := by
  have hα0 : 0 < alpha := zero_lt_two.trans halpha
  have hδ1 : 2 / alpha < 1 := (div_lt_one hα0).mpr halpha
  have hsin : 0 < Real.sin (Real.pi * (2 / alpha)) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (div_pos two_pos hα0)) (mul_lt_of_lt_one_right Real.pi_pos hδ1)
  let I1 : ℝ := ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2)) ^ (-((1 : ℕ) : ℝ))
  let I2 : ℝ := ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ (alpha / 2)) ^ (-((2 : ℕ) : ℝ))
  have hI1 : I1 = 2 * Real.pi / (alpha * Real.sin (Real.pi * (2 / alpha))) := by
    simpa [I1] using radialCoeff_eq_prod_sin halpha (k := 1) le_rfl
  have hI1_pos : 0 < I1 := by rw [hI1]; positivity
  have hI2 : I2 = (1 - 2 / alpha) * I1 := by
    have hr2 := radialCoeff_eq_prod_sin halpha (k := 2) (by decide)
    rw [show (2 : ℕ) - 1 = 1 by rfl, Finset.prod_range_one] at hr2
    dsimp [I2]; rw [← hI1] at hr2; norm_num at hr2 ⊢; linarith
  have hI2_pos : 0 < I2 := by rw [hI2]; exact mul_pos (sub_pos.mpr hδ1) hI1_pos
  have hI2_lt : I2 < I1 := by rw [hI2]; nlinarith [div_pos two_pos hα0, hI1_pos]
  let q : ℝ → ℝ := fun t ↦ p * xi / (xi + (1 - xi) * p * t)
  let q0 : ℝ := p * xi / (xi + (1 - xi) * p)
  have h1xi : 0 ≤ (1 - xi) * p := mul_nonneg (sub_nonneg.mpr hxi1) hp0.le
  have hq0_pos : 0 < q0 := div_pos (mul_pos hp0 hxi0) (by linarith)
  have hq_bd : ∀ᵐ t ∂F, q0 ≤ q t ∧ q t ≤ p := by
    filter_upwards [hFIcc] with t ht
    have hmul_le : (1 - xi) * p * t ≤ (1 - xi) * p := mul_le_of_le_one_right h1xi ht.2
    have hnn := mul_nonneg h1xi ht.1; have hden0 : 0 < xi + (1 - xi) * p * t := by linarith
    exact ⟨div_le_div_of_nonneg_left (mul_nonneg hp0.le hxi0.le) hden0 (by linarith),
      (div_le_iff₀ hden0).mpr (by nlinarith)⟩
  have hq_meas : Measurable q :=
    measurable_const.div (measurable_const.add (measurable_const.mul measurable_id))
  have hq_int : Integrable q F := (integrable_const (1 : ℝ)).mono' hq_meas.aestronglyMeasurable
    (hq_bd.mono fun t ht ↦ by rw [Real.norm_of_nonneg (hq0_pos.le.trans ht.1)]; linarith [ht.2])
  have hq2_int : Integrable (fun t ↦ q t ^ 2) F := (integrable_const (1 : ℝ)).mono'
    (hq_meas.pow_const 2).aestronglyMeasurable (hq_bd.mono fun t ht ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hq1 : q t ≤ 1 := ht.2.trans hp1.le; nlinarith [hq0_pos.le.trans ht.1])
  have hIq1_pos : 0 < ∫ t, q t ∂F := lt_of_lt_of_le hq0_pos <| by
    simpa using integral_mono_ae (integrable_const q0) hq_int (hq_bd.mono fun _ ht ↦ ht.1)
  have hIq2_pos : 0 < ∫ t, q t ^ 2 ∂F := lt_of_lt_of_le (sq_pos_of_pos hq0_pos) <| by
    simpa using integral_mono_ae (integrable_const (q0 ^ 2)) hq2_int (hq_bd.mono fun _ ht ↦
      sq_le_sq' (by linarith [hq0_pos.le.trans ht.1]) ht.1)
  have hIq2_le : ∫ t, q t ^ 2 ∂F ≤ p * ∫ t, q t ∂F := by
    rw [← integral_const_mul]; exact integral_mono_ae hq2_int (hq_int.const_mul p)
      (hq_bd.mono fun t ht ↦ by have := hq0_pos.le.trans ht.1; nlinarith [ht.2])
  have he1 : etaIterTerm alpha xi p F 1 = I1 * ∫ t, q t ∂F := by
    rw [etaIterTerm_apply]; simp [I1, q]
  have he2 : etaIterTerm alpha xi p F 2 = -I2 * ∫ t, q t ^ 2 ∂F := by
    rw [etaIterTerm_apply]; simp [I2, q]; ring
  have hmul := mul_lt_mul' hI2_lt.le (hIq2_le.trans_lt (mul_lt_of_lt_one_left hIq1_pos hp1))
    (integral_nonneg fun _ ↦ sq_nonneg _) hI1_pos
  exact ⟨he1 ▸ mul_pos hI1_pos hIq1_pos,
    he2 ▸ mul_neg_of_neg_of_pos (neg_lt_zero.mpr hI2_pos) hIq2_pos, by rw [he1, he2]; linarith⟩

/-- **Full `ℕ`-indexed Corollary 1 Beta-approximation well-posedness and moment-matching**:
whenever `0 < lam`, `0 < theta`, `0 < r`, `0 < rho`, `2 < alpha`, `0 < xi ≤ 1`, and `0 < p < 1`,
for **every** iteration `n : ℕ`, the moments satisfy `0 < c1_n ^ 2 < c2_n < c1_n < 1`, the Beta
shape parameters satisfy `0 < a_n` and `0 < b_n`, `betaApproxMeasureSeq ... n` is a probability
measure matching `(c1_n, c2_n - c1_n ^ 2, c2_n)`, and `betaApproxPDFSeq ... n` is its exact
Lebesgue density on `(0, 1)`. -/
theorem betaApproxMeasureSeq_moments_and_density {theta r alpha rho lam xi p : ℝ}
    (hlam : 0 < lam) (htheta : 0 < theta) (hr : 0 < r) (hrho : 0 < rho) (halpha : 2 < alpha)
    (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    let eta := betaApproxEtaSeq theta r alpha rho lam xi p n
    let c1 := betaApproxMoment theta r alpha rho lam eta 1
    let c2 := betaApproxMoment theta r alpha rho lam eta 2
    let b := betaApproxBetaRepaired c1 c2; let a := betaApproxAlpha c1 b
    0 < eta 1 ∧ eta 2 < 0 ∧ 0 < eta 1 + eta 2 ∧
      0 < c1 ∧ c1 ^ 2 < c2 ∧ c2 < c1 ∧ c1 < 1 ∧ 0 < a ∧ 0 < b ∧
      betaApproxMeasureSeq theta r alpha rho lam xi p n = betaMeasure a b ∧
      IsProbabilityMeasure (betaApproxMeasureSeq theta r alpha rho lam xi p n) ∧
      (∫ x, x ∂betaApproxMeasureSeq theta r alpha rho lam xi p n = c1) ∧
      (variance id (betaApproxMeasureSeq theta r alpha rho lam xi p n) = c2 - c1 ^ 2) ∧
      (∫ x, x ^ 2 ∂betaApproxMeasureSeq theta r alpha rho lam xi p n = c2) ∧
      (∀ g : ℝ → ℝ, ∫ x, g x ∂betaApproxMeasureSeq theta r alpha rho lam xi p n =
        ∫ x in Set.Ioo (0 : ℝ) 1,
          betaApproxPDFSeq theta r alpha rho lam xi p n x • g x) := by
  have hη₀ : 0 < etaInitTermRepaired alpha xi p 1 ∧ etaInitTermRepaired alpha xi p 2 < 0 ∧
      0 < etaInitTermRepaired alpha xi p 1 + etaInitTermRepaired alpha xi p 2 := by
    have hα0 : 0 < alpha := zero_lt_two.trans halpha
    have hδ1 : 2 / alpha < 1 := (div_lt_one hα0).mpr halpha
    have hsin : 0 < Real.sin (Real.pi * (2 / alpha)) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (div_pos two_pos hα0)) (mul_lt_of_lt_one_right Real.pi_pos hδ1)
    let C := 2 * Real.pi / (alpha * Real.sin (Real.pi * (2 / alpha)))
    have hC : 0 < C := by positivity
    have hpxi : 0 < p * xi ∧ p * xi < 1 :=
      ⟨mul_pos hp0 hxi0, (mul_le_of_le_one_right hp0.le hxi1).trans_lt hp1⟩
    have he1 : etaInitTermRepaired alpha xi p 1 = C * (p * xi) := by
      simp [etaInitTermRepaired_apply, C]
    have he2 : etaInitTermRepaired alpha xi p 2 = (2 / alpha - 1) * C * (p * xi) ^ 2 := by
      rw [etaInitTermRepaired_apply, show (2 : ℕ) - 1 = 1 by rfl, Finset.prod_range_one]; simp [C]
    refine ⟨he1 ▸ mul_pos hC hpxi.1, he2 ▸ mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by linarith) hC) (sq_pos_of_pos hpxi.1), ?_⟩
    rw [he1, he2]; have h1 : (p * xi) ^ 2 < p * xi := by nlinarith [hpxi.1, hpxi.2]
    have h2 : 0 < (2 / alpha) * C * (p * xi) := by positivity
    nlinarith [mul_lt_mul_of_pos_left h1 hC, mul_pos (div_pos two_pos hα0) hC]
  have h_core : ∀ m : ℕ,
      let eta := betaApproxEtaSeq theta r alpha rho lam xi p m
      let c1 := betaApproxMoment theta r alpha rho lam eta 1
      let c2 := betaApproxMoment theta r alpha rho lam eta 2
      let b := betaApproxBetaRepaired c1 c2; let a := betaApproxAlpha c1 b
      0 < eta 1 ∧ eta 2 < 0 ∧ 0 < eta 1 + eta 2 ∧
        0 < c1 ∧ c1 ^ 2 < c2 ∧ c2 < c1 ∧ c1 < 1 ∧ 0 < a ∧ 0 < b ∧
        betaApproxMeasureSeq theta r alpha rho lam xi p m = betaMeasure a b ∧
        IsProbabilityMeasure (betaApproxMeasureSeq theta r alpha rho lam xi p m) := by
    intro m; induction m with
    | zero =>
      obtain ⟨hc1, hc12, hc21, hc1_lt⟩ :=
        betaApproxMoments_order_of_eta hlam htheta hr hrho hη₀.1 hη₀.2.1 hη₀.2.2
      have hmm := betaApprox_moment_match hc1 hc12 hc21
      exact ⟨hη₀.1, hη₀.2.1, hη₀.2.2, hc1, hc12, hc21, hc1_lt, hmm.1, hmm.2.1, rfl,
        isProbabilityMeasureBeta hmm.1 hmm.2.1⟩
    | succ m ih =>
      rcases ih with ⟨_, _, _, _, _, _, _, ha_m, hb_m, hseq_m, hprob_m⟩
      obtain ⟨h1, h2, h12⟩ := betaApproxStep_eta_pos halpha hxi0 hxi1 hp0 hp1
        (hseq_m ▸ ae_mem_Icc_betaMeasure _ _)
      obtain ⟨hc1, hc12, hc21, hc1_lt⟩ :=
        betaApproxMoments_order_of_eta hlam htheta hr hrho h1 h2 h12
      have hmm := betaApprox_moment_match hc1 hc12 hc21
      exact ⟨h1, h2, h12, hc1, hc12, hc21, hc1_lt, hmm.1, hmm.2.1, rfl,
        isProbabilityMeasureBeta hmm.1 hmm.2.1⟩
  intro eta c1 c2 b a
  obtain ⟨h1, h2, h12, hc1, hc12, hc21, hc1_lt, ha_pos, hb_pos, hseq, hprob⟩ := h_core n
  obtain ⟨_, _, _, hmean, hvar, hm2⟩ := betaApprox_moment_match hc1 hc12 hc21
  refine ⟨h1, h2, h12, hc1, hc12, hc21, hc1_lt, ha_pos, hb_pos, hseq, hprob,
    hseq ▸ hmean, hseq ▸ hvar, hseq ▸ hm2, fun g ↦ ?_⟩
  rw [hseq, integral_betaMeasure_eq ha_pos hb_pos g, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · simp [Set.indicator_of_mem hx, betaApproxPDFSeq_def]
  · dsimp only; rw [Set.indicator_of_notMem hx, betaPDFReal,
      ite_eq_right (by simpa [Set.mem_Ioo] using hx), zero_smul]

/-- Un-repaired Beta shape parameter printed in eq. (14) (`AoI_RAN_TWC_v3.tex:425`). -/
def paperBetaApproxBeta (c1 c2 : ℝ) : ℝ := (1 - c1) * (c1 - c2) / (c1 - c1 ^ 2)
/-- Defining equation for `paperBetaApproxBeta`. -/
theorem paperBetaApproxBeta_def (c1 c2 : ℝ) :
    paperBetaApproxBeta c1 c2 = (1 - c1) * (c1 - c2) / (c1 - c1 ^ 2) := (rfl)
/-- Applied formula for `paperBetaApproxBeta`. -/
@[simp] theorem paperBetaApproxBeta_apply (c1 c2 : ℝ) :
    paperBetaApproxBeta c1 c2 = (1 - c1) * (c1 - c2) / (c1 - c1 ^ 2) := (rfl)

/-- **Erratum counterexample for eq. (14)**: at `(c1, c2) = (1 / 2, 1 / 3)`, the un-repaired
denominator gives `a = b = 1 / 3`, variance `3 / 20 ≠ 1 / 12`, and second moment `2 / 5 ≠ 1 / 3`.
-/
theorem errata_betaApproxBeta_counterexample :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ^ 2 < 1 / 3 ∧ (1 / 3 : ℝ) < 1 / 2 ∧
      let b_paper := paperBetaApproxBeta (1 / 2) (1 / 3)
      let a_paper := betaApproxAlpha (1 / 2) b_paper
      0 < a_paper ∧ 0 < b_paper ∧
        variance id (betaMeasure a_paper b_paper) ≠ 1 / 3 - (1 / 2) ^ 2 ∧
        ∫ x, x ^ 2 ∂betaMeasure a_paper b_paper ≠ 1 / 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩; intro b_p a_p
  have hb : b_p = 1 / 3 := by dsimp only [b_p, paperBetaApproxBeta]; norm_num
  have ha : a_p = 1 / 3 := by dsimp only [a_p, betaApproxAlpha]; rw [hb]; norm_num
  rw [ha, hb, variance_id_betaMeasure (by norm_num) (by norm_num),
    integral_pow_betaMeasure_eq_prod (by norm_num) (by norm_num) 2, Finset.prod_range_succ,
    Finset.prod_range_one]; exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Un-repaired initial term printed in eq. (17) (`AoI_RAN_TWC_v3.tex:437`). -/
def paperEtaInitTerm (alpha theta xi p : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k + 1) * Ring.choose (2 / alpha - 1) (k - 1) *
    (2 * Real.pi ^ 2 * theta ^ (2 / alpha) * xi ^ k * p ^ k /
      (alpha * Real.sin (Real.pi * (2 / alpha))))
/-- Defining equation for `paperEtaInitTerm`. -/
theorem paperEtaInitTerm_def (alpha theta xi p : ℝ) (k : ℕ) :
    paperEtaInitTerm alpha theta xi p k = (-1 : ℝ) ^ (k + 1) *
      Ring.choose (2 / alpha - 1) (k - 1) * (2 * Real.pi ^ 2 * theta ^ (2 / alpha) *
        xi ^ k * p ^ k / (alpha * Real.sin (Real.pi * (2 / alpha)))) := (rfl)
/-- Applied formula for `paperEtaInitTerm`. -/
@[simp] theorem paperEtaInitTerm_apply (alpha theta xi p : ℝ) (k : ℕ) :
    paperEtaInitTerm alpha theta xi p k = (-1 : ℝ) ^ (k + 1) *
      Ring.choose (2 / alpha - 1) (k - 1) * (2 * Real.pi ^ 2 * theta ^ (2 / alpha) *
        xi ^ k * p ^ k / (alpha * Real.sin (Real.pi * (2 / alpha)))) := (rfl)

/-- **Erratum counterexample for eq. (17)**: at `(α, θ, ξ, p, k) = (4, 2, 1 / 2, 1 / 2, 2)`,
`etaInitTermRepaired 4 (1 / 2) (1 / 2) 2 = -π / 64 < 0` whereas
`paperEtaInitTerm 4 2 (1 / 2) (1 / 2) 2 = π ^ 2 * √2 / 64 > 0`. -/
theorem errata_etaInitTerm_counterexample :
    (2 : ℝ) < 4 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (1 : ℕ) ≤ 2 ∧
      etaInitTermRepaired 4 (1 / 2) (1 / 2) 2 = -Real.pi / 64 ∧
      etaInitTermRepaired 4 (1 / 2) (1 / 2) 2 < 0 ∧
      0 < paperEtaInitTerm 4 2 (1 / 2) (1 / 2) 2 ∧
      paperEtaInitTerm 4 2 (1 / 2) (1 / 2) 2 ≠
        (-1 : ℝ) ^ (2 + 1) * ((1 / 2 : ℝ) * (1 / 2)) ^ 2 *
          ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ ((4 : ℝ) / 2)) ^ (-((2 : ℕ) : ℝ)) := by
  have hsin : Real.sin (Real.pi * (2 / (4 : ℝ))) = 1 := by
    rw [show Real.pi * (2 / (4 : ℝ)) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have htrue : etaInitTermRepaired 4 (1 / 2) (1 / 2) 2 = -Real.pi / 64 := by
    rw [etaInitTermRepaired_def, show (2 : ℕ) - 1 = 1 by rfl, Finset.prod_range_one, hsin]
    norm_num; ring
  have hpaper : paperEtaInitTerm 4 2 (1 / 2) (1 / 2) 2 =
      Real.pi ^ 2 * (2 : ℝ) ^ (1 / 2 : ℝ) / 64 := by
    rw [paperEtaInitTerm_def, show (2 : ℕ) - 1 = 1 by rfl, ringChoose_real_eq_prod_range,
      Finset.prod_range_one, hsin, show (2 : ℝ) / 4 = 1 / 2 by norm_num]; norm_num; ring
  have hpos : 0 < paperEtaInitTerm 4 2 (1 / 2) (1 / 2) 2 := by
    rw [hpaper]; have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / 2); positivity
  have hint : (-1 : ℝ) ^ (2 + 1) * ((1 / 2 : ℝ) * (1 / 2)) ^ 2 *
      ∫ v in Set.Ioi (0 : ℝ), (1 + v ^ ((4 : ℝ) / 2)) ^ (-((2 : ℕ) : ℝ)) = -Real.pi / 64 := by
    rw [mul_assoc, mul_comm (((1 / 2 : ℝ) * (1 / 2)) ^ 2), ← mul_assoc,
      ← etaInitTermRepaired_eq_integral (by norm_num) (by norm_num), htrue]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, htrue,
    by rw [htrue]; linarith [Real.pi_pos], hpos,
    by rw [hint]; exact ne_of_gt (by linarith [Real.pi_pos, hpos])⟩

end Papers.arxiv_2109_08825
