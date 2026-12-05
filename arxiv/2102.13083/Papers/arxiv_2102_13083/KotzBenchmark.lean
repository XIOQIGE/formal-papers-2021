module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lahoucine Hobbad, Éric Marchand, and Idir Ouassou, "On shrinkage estimation of a spherically
symmetric distribution for balanced loss functions", arXiv:2102.13083,
https://arxiv.org/abs/2102.13083. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2102_13083.AdditiveBalancedLoss
public import Papers.arxiv_2102_13083.Defs
public import Papers.arxiv_2102_13083.KariyaEaton
public import Papers.arxiv_2102_13083.KotzModel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Probability.Distributions.Gamma
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Six-Dimensional Kotz Density Benchmark and Cutoff Evaluation

This module formalizes the six-dimensional Kotz density benchmark
$f(u) = \frac{u e^{-u}}{3\pi^3} \mathbf{1}_{(0, \infty)}(u)$ from Section 4.3 of Hobbad,
Marchand, and Ouassou (`arXiv:2102.13083`) under balanced log-loss $\rho(t) = \log(1 + t)$ with
weight $\omega = 1 / 2$. It establishes normalization of the spatial and Kariya–Eaton densities,
exact log-loss moment integrals $I_k$, refutation of the printed $w^{k-1}$ exponent in
`manuscrit.tex` line 523, the closed-form cutoff $a_0 / 2$ together with $1 < a_0$ and
$a_0 / 2 < 1$, constant frequentist risk of $\delta_0(X) = X$, and moment integrability bounds used
in `Papers.arxiv_2102_13083.KotzMinimax`.

## Main declarations

* `Papers.arxiv_2102_13083.kotzSixDimDensity`,
  `Papers.arxiv_2102_13083.kotzSixDimDensity_eq_kotzDensity`: the six-dimensional Kotz density
  profile `f(u) = u * exp(-u) / (3 * π ^ 3)` and identification with `kotzDensity 6 1 1 4`.
* `Papers.arxiv_2102_13083.isProbabilityMeasure_withDensity_kotzSixDimDensity`,
  `Papers.arxiv_2102_13083.integral_kariyaEatonDensity_kotzSixDimDensity_eq_one`: unit total
  mass on `EuclideanSpace ℝ (Fin 6)` and on the two-dimensional Kariya–Eaton plane.
* `Papers.arxiv_2102_13083.additiveMomentIntegral_kotzSixDimDensity_log`,
  `Papers.arxiv_2102_13083.not_additiveMomentIntegral_kotzSixDimDensity_log_printed`: exact
  moment integral formula $I_k$ and refutation of the printed $w^{k-1}$ exponent.
* `Papers.arxiv_2102_13083.half_additiveCutoff₄_kotzSixDimDensity_log`,
  `Papers.arxiv_2102_13083.one_lt_additiveCutoff₄_kotzSixDimDensity_log`,
  `Papers.arxiv_2102_13083.half_additiveCutoff₄_kotzSixDimDensity_log_lt_one`: closed-form
  cutoff $a_0 / 2$ and strict inequalities $1 / 2 < a_0 / 2 < 1$.
* `Papers.arxiv_2102_13083.additiveBalancedRisk_kotzSixDim_id_eq`: constant balanced risk of
  $\delta_0(X) = X$.
* `Papers.arxiv_2102_13083.isSphericalLocationDensity_kotzSixDimDensity`,
  `Papers.arxiv_2102_13083.integrable_norm_sq_kotzSixDimDensity`,
  `Papers.arxiv_2102_13083.integrable_inv_norm_sq_kotzSixDimDensity`,
  `Papers.arxiv_2102_13083.integrable_log_one_add_norm_sq_kotzSixDimDensity`: spherical model
  membership and moment integrability properties on `EuclideanSpace ℝ (Fin 6)`.

## Source correspondence

* `manuscrit.tex`, Section 4.3 (lines 519–526):
  `kotzSixDimDensity`, `kotzSixDimDensity_eq_kotzDensity`,
  `isProbabilityMeasure_withDensity_kotzSixDimDensity`,
  `additiveMomentIntegral_kotzSixDimDensity_log`,
  `not_additiveMomentIntegral_kotzSixDimDensity_log_printed`,
  `half_additiveCutoff₄_kotzSixDimDensity_log`,
  `one_lt_additiveCutoff₄_kotzSixDimDensity_log`,
  `half_additiveCutoff₄_kotzSixDimDensity_log_lt_one`,
  `additiveBalancedRisk_kotzSixDim_id_eq`.

## Formalization notes

* Section 4.3 line 523 of `manuscrit.tex` prints
  $I_k = \frac{1}{3\pi^3} \int_0^\infty \frac{w^{k-1} e^{-w}}{1+w}\,dw$ with exponent $k - 1$
  instead of $k$: since $I_k = \int_0^\infty w^{k-1} \rho'(w) f(w)\,dw$ with
  $\rho'(w) = (1+w)^{-1}$ and $f(w) = w e^{-w} / (3\pi^3)$, the true integrand has $w^{k-1} \cdot w
  = w^k$. `additiveMomentIntegral_kotzSixDimDensity_log` establishes the exact formula with $w^k$,
  and `not_additiveMomentIntegral_kotzSixDimDensity_log_printed` proves that the printed $k = 3$
  formula disagrees with `additiveMomentIntegral kotzSixDimDensity (fun t ↦ Real.log (1 + t)) 3`.
-/

public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2102_13083

open ProbabilityTheory

/-! ### Concrete six-dimensional Kotz density benchmark -/

section KotzBenchmark

/-- The six-dimensional Kotz radial density profile `f(u) = u * exp(-u) / (3 * π ^ 3)` on `(0, ∞)`
and `0` on `(-∞, 0]`, used for numerical risk evaluation on `ℝ^6` where
`‖X - θ‖ ^ 2 ∼ Gamma(4, 1)`. -/
def kotzSixDimDensity (u : ℝ) : ℝ :=
  if 0 < u then u * Real.exp (-u) / (3 * Real.pi ^ 3) else 0

/-- Unfolding identity for `kotzSixDimDensity`. -/
theorem kotzSixDimDensity_def (u : ℝ) :
    kotzSixDimDensity u = if 0 < u then u * Real.exp (-u) / (3 * Real.pi ^ 3) else 0 := by
  rw [kotzSixDimDensity]

/-- `kotzSixDimDensity` is Borel measurable. -/
@[fun_prop]
theorem measurable_kotzSixDimDensity : Measurable kotzSixDimDensity := by
  unfold kotzSixDimDensity
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- `kotzSixDimDensity` is everywhere nonnegative. -/
theorem kotzSixDimDensity_nonneg (u : ℝ) : 0 ≤ kotzSixDimDensity u := by
  rw [kotzSixDimDensity_def]
  split_ifs with hu
  · positivity
  · exact le_rfl

/-- For every location parameter `θ : EuclideanSpace ℝ (Fin 6)`, the Kotz model density
`x ↦ kotzSixDimDensity (‖x - θ‖ ^ 2)` defines a genuine probability measure on `ℝ^6`. -/
theorem isProbabilityMeasure_withDensity_kotzSixDimDensity
    (θ : EuclideanSpace ℝ (Fin 6)) :
    IsProbabilityMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin 6))).withDensity fun x ↦
        ENNReal.ofReal (kotzSixDimDensity (‖x - θ‖ ^ 2))) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  -- Translate by `θ` to center at the origin.
  have hshift :
      (∫⁻ x : EuclideanSpace ℝ (Fin 6), ENNReal.ofReal (kotzSixDimDensity (‖x - θ‖ ^ 2))) =
      ∫⁻ y : EuclideanSpace ℝ (Fin 6), ENNReal.ofReal (kotzSixDimDensity (‖y‖ ^ 2)) :=
    lintegral_sub_right_eq_self
      (fun y : EuclideanSpace ℝ (Fin 6) ↦ ENNReal.ofReal (kotzSixDimDensity (‖y‖ ^ 2))) θ
  rw [hshift, TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
    (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin 6) ↦
      ENNReal.ofReal (kotzSixDimDensity (‖y‖ ^ 2)))]
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 6)) = 6 :=
    finrank_euclideanSpace_fin
  -- Along every unit ray, substitute `w = r ^ 2` to obtain `(1 / (2 * π ^ 3)) * gammaPDF 4 1`.
  have hray : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 6)) 1,
      (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 6)) - 1)) *
          ENNReal.ofReal (kotzSixDimDensity (‖r • (u : EuclideanSpace ℝ (Fin 6))‖ ^ 2))) =
      ENNReal.ofReal (Real.pi ^ 3)⁻¹ := fun u ↦ by
    have hu : ‖(u : EuclideanSpace ℝ (Fin 6))‖ = 1 := norm_eq_of_mem_sphere u
    have hcongr :
        (∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 6)) - 1)) *
            ENNReal.ofReal (kotzSixDimDensity (‖r • (u : EuclideanSpace ℝ (Fin 6))‖ ^ 2))) =
        ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (6 - 1)) * ENNReal.ofReal (kotzSixDimDensity (r ^ 2)) := by
      rw [hfinrank]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le]
    rw [hcongr, setLIntegral_Ioi_pow_comp_sq (by norm_num : 1 ≤ 6)
      (fun w ↦ ENNReal.ofReal (kotzSixDimDensity w))]
    have hΓ4 : Real.Gamma 4 = 6 := by
      rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 3]
      norm_num [Nat.factorial]
    have hgamma_int : ∫⁻ w in Ioi (0 : ℝ), gammaPDF 4 1 w = 1 := by
      have htot : ∫⁻ w : ℝ, gammaPDF 4 1 w = 1 :=
        lintegral_gammaPDF_eq_one (by norm_num) (by norm_num)
      have hneg : ∫⁻ w in Iio (0 : ℝ), gammaPDF 4 1 w = 0 := by
        rw [setLIntegral_congr_fun measurableSet_Iio
          (fun w (hw : w < 0) ↦ gammaPDF_of_neg hw), lintegral_zero]
      rw [← lintegral_add_compl _ measurableSet_Ici, compl_Ici, hneg, add_zero,
        ← Measure.restrict_congr_set Ioi_ae_eq_Ici] at htot
      exact htot
    calc
      ∫⁻ w in Ioi (0 : ℝ),
          ENNReal.ofReal ((1 / 2 : ℝ) * w ^ (((6 : ℕ) : ℝ) / 2 - 1)) *
            ENNReal.ofReal (kotzSixDimDensity w)
        = ∫⁻ w in Ioi (0 : ℝ), ENNReal.ofReal (Real.pi ^ 3)⁻¹ * gammaPDF 4 1 w := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
          rw [kotzSixDimDensity_def, ite_eq_left hw, gammaPDF_of_nonneg hw.le, hΓ4,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hw2 : w ^ (((6 : ℕ) : ℝ) / 2 - 1) = w ^ 2 := by
            rw [show ((6 : ℕ) : ℝ) / 2 - 1 = 2 by norm_num, Real.rpow_two]
          have hw3 : w ^ ((4 : ℝ) - 1) = w ^ 3 := by
            rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          rw [hw2, hw3, Real.one_rpow]
          ring_nf
      _ = ENNReal.ofReal (Real.pi ^ 3)⁻¹ * ∫⁻ w in Ioi (0 : ℝ), gammaPDF 4 1 w :=
          lintegral_const_mul _ (measurable_gammaPDFReal 4 1).ennreal_ofReal
      _ = ENNReal.ofReal (Real.pi ^ 3)⁻¹ := by rw [hgamma_int, mul_one]
  simp_rw [hray]
  rw [lintegral_const, TauCeti.toSphere_volume_apply_univ, hfinrank]
  have hΓ3 : Real.Gamma (((6 : ℕ) : ℝ) / 2) = 2 := by
    rw [show ((6 : ℕ) : ℝ) / 2 = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 2]
    norm_num [Nat.factorial]
  have hpi3 : Real.pi ^ (((6 : ℕ) : ℝ) / 2) = Real.pi ^ 3 := by
    rw [show ((6 : ℕ) : ℝ) / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hΓ3, hpi3, ← ENNReal.ofReal_mul (by positivity)]
  have hcancel : (Real.pi ^ 3)⁻¹ * (2 * Real.pi ^ 3 / 2) = 1 := by
    field_simp [Real.pi_pos.ne']
  rw [hcancel, ENNReal.ofReal_one]

/-- For every nonzero parameter `θ : EuclideanSpace ℝ (Fin 6)`, the two-dimensional Kariya–Eaton
joint density of `kotzSixDimDensity` integrates to `1` over `ℝ × ℝ`. -/
theorem integral_kariyaEatonDensity_kotzSixDimDensity_eq_one
    {θ : EuclideanSpace ℝ (Fin 6)} (hθ : θ ≠ 0) :
    ∫ p : ℝ × ℝ, kariyaEatonDensity 6 kotzSixDimDensity ‖θ‖ p.1 p.2 = 1 := by
  let _ := isProbabilityMeasure_withDensity_kotzSixDimDensity θ
  have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 6)) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have h := integral_kariyaEatonDensity_eq_one hd hθ measurable_kotzSixDimDensity
    (fun u _ ↦ kotzSixDimDensity_nonneg u)
  rwa [finrank_euclideanSpace_fin] at h

/-- The six-dimensional Kotz density `kotzSixDimDensity` coincides with the general Kotz radial
profile `kotzDensity 6 1 1 4` (`r = s = 1`, `ν = 4`, `d = 6`) from Section 2.3.4
(``). -/
theorem kotzSixDimDensity_eq_kotzDensity : kotzSixDimDensity = kotzDensity 6 1 1 4 := by
  ext u
  rw [kotzSixDimDensity_def, kotzDensity_def]
  split_ifs with hu
  · have hΓ3 : Real.Gamma (((6 : ℕ) : ℝ) / 2) = 2 := by
      rw [show ((6 : ℕ) : ℝ) / 2 = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 2]
      norm_num [Nat.factorial]
    have hΓ4 : Real.Gamma 4 = 6 := by
      rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 3]
      norm_num [Nat.factorial]
    have hpi3 : Real.pi ^ (((6 : ℕ) : ℝ) / 2) = Real.pi ^ 3 := by
      rw [show ((6 : ℕ) : ℝ) / 2 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hu1 : u ^ ((1 : ℝ) * 4 - ((6 : ℕ) : ℝ) / 2) = u := by
      rw [show (1 : ℝ) * 4 - ((6 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    have hu2 : u ^ (1 : ℝ) = u := Real.rpow_one u
    rw [hΓ3, hΓ4, hpi3, hu1, hu2, Real.one_rpow]
    ring
  · rfl

/-- Exact formula for the moment integral $I_k = \int_0^\infty w^{k-1} \rho'(w) f(w)\,dw$
for the six-dimensional Kotz density and $\rho(t) = \log(1 + t)$:
$$I_k = \frac{1}{3\pi^3} \int_0^\infty \frac{w^k e^{-w}}{1 + w}\,dw,$$
repairing the printed exponent $w^{k-1}$ in Section 4.3 (`manuscrit.tex` line 523). -/
theorem additiveMomentIntegral_kotzSixDimDensity_log (k : ℝ) :
    additiveMomentIntegral kotzSixDimDensity (fun t : ℝ ↦ Real.log (1 + t)) k =
      (3 * Real.pi ^ 3)⁻¹ * ∫ w in Set.Ioi (0 : ℝ), w ^ k * Real.exp (-w) / (1 + w) := by
  rw [additiveMomentIntegral_def, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
  have hderiv : deriv (fun t : ℝ ↦ Real.log (1 + t)) w = (1 + w)⁻¹ := by
    have hpos : (1 + w : ℝ) ≠ 0 := by linarith
    simpa using ((hasDerivAt_id w).const_add 1).log hpos |>.deriv
  rw [Set.indicator_of_mem hw, hderiv, kotzSixDimDensity_def, ite_eq_left hw]
  have hwk : w ^ (k - 1) * w = w ^ k := by
    conv_rhs => rw [show k = (k - 1) + 1 by ring]
    exact (Real.rpow_add_one hw.ne' (k - 1)).symm
  calc w ^ (k - 1) * (1 + w)⁻¹ * (w * Real.exp (-w) / (3 * Real.pi ^ 3))
      = (3 * Real.pi ^ 3)⁻¹ * ((w ^ (k - 1) * w) * Real.exp (-w) / (1 + w)) := by ring
    _ = (3 * Real.pi ^ 3)⁻¹ * (w ^ k * Real.exp (-w) / (1 + w)) := by rw [hwk]

/-- Auxiliary integer-power Kotz log-loss moment integral
$J_n = \int_0^\infty \frac{w^n e^{-w}}{1 + w}\,dw$. -/
private def kotzLogMomentAux (n : ℕ) : ℝ :=
  ∫ w in Set.Ioi (0 : ℝ), w ^ n * Real.exp (-w) / (1 + w)

private lemma integrableOn_kotzLogMomentAux (n : ℕ) :
    IntegrableOn (fun w : ℝ ↦ w ^ n * Real.exp (-w) / (1 + w)) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun w : ℝ ↦ w ^ (((n : ℝ) + 1) - 1) * Real.exp (-(1 * w)))
      (Set.Ioi 0) :=
    TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by positivity) zero_lt_one
  have hmeas : Measurable fun w : ℝ ↦ w ^ n * Real.exp (-w) / (1 + w) :=
    ((measurable_id.pow_const n).mul (Real.measurable_exp.comp measurable_neg)).div
      (measurable_const.add measurable_id)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
  have h1 : (1 : ℝ) ≤ 1 + w := by linarith
  have hnn : 0 ≤ w ^ n * Real.exp (-w) / (1 + w) := by positivity
  rw [Real.norm_of_nonneg hnn, show ((n : ℝ) + 1) - 1 = (n : ℝ) by ring, Real.rpow_natCast,
    one_mul]
  exact div_le_self (by positivity) h1

private lemma kotzLogMomentAux_add_succ (n : ℕ) :
    kotzLogMomentAux n + kotzLogMomentAux (n + 1) = (Nat.factorial n : ℝ) := by
  unfold kotzLogMomentAux
  rw [← integral_add (integrableOn_kotzLogMomentAux n) (integrableOn_kotzLogMomentAux (n + 1))]
  have hcongr : EqOn (fun w : ℝ ↦ w ^ n * Real.exp (-w) / (1 + w) +
      w ^ (n + 1) * Real.exp (-w) / (1 + w))
      (fun w : ℝ ↦ w ^ (((n : ℝ) + 1) - 1) * Real.exp (-(1 * w))) (Set.Ioi 0) := by
    intro w (hw : 0 < w)
    dsimp only
    have h1w : (1 + w : ℝ) ≠ 0 := by linarith
    rw [show ((n : ℝ) + 1) - 1 = (n : ℝ) by ring, Real.rpow_natCast, one_mul, pow_succ]
    field_simp [h1w]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) zero_lt_one,
    Real.Gamma_nat_eq_factorial n]
  simp

private lemma kotzLogMomentAux_two_eq_zero : kotzLogMomentAux 2 = kotzLogMomentAux 0 := by
  have h01 := kotzLogMomentAux_add_succ 0
  have h12 := kotzLogMomentAux_add_succ 1
  norm_num [Nat.factorial] at h01 h12
  linarith

private lemma kotzLogMomentAux_zero_pos : 0 < kotzLogMomentAux 0 := by
  unfold kotzLogMomentAux
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioi 0)]
      fun w : ℝ ↦ w ^ 0 * Real.exp (-w) / (1 + w) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
    change (0 : ℝ) ≤ w ^ 0 * Real.exp (-w) / (1 + w)
    positivity
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn (integrableOn_kotzLogMomentAux 0)]
  have hsub : Set.Ioi (0 : ℝ) ⊆
      Function.support (fun w : ℝ ↦ w ^ 0 * Real.exp (-w) / (1 + w)) ∩ Set.Ioi 0 := by
    intro w (hw : 0 < w)
    refine ⟨?_, hw⟩
    rw [Function.mem_support]
    positivity
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

private lemma integral_Ioc_zero_one_linear_exp :
    ∫ w in Set.Ioc (0 : ℝ) 1, (1 - (1 / 2 : ℝ) * w) * Real.exp (-w) = 1 / 2 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  let F : ℝ → ℝ := fun w ↦ ((w - 1) / 2) * Real.exp (-w)
  have hderiv : ∀ w ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 - (1 / 2 : ℝ) * w) * Real.exp (-w)) w := fun w _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x - 1) / 2) (1 / 2) w := by
      simpa using ((hasDerivAt_id w).sub_const 1).div_const 2
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-w)) w := by
      simpa using (hasDerivAt_id w).neg.exp
    convert h1.mul h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
  dsimp [F]
  norm_num

private lemma integral_Ioc_one_two_linear_exp :
    ∫ w in Set.Ioc (1 : ℝ) 2, (2 / 3 - (1 / 6 : ℝ) * w) * Real.exp (-w) =
      (1 / 3 : ℝ) * Real.exp (-1) - (1 / 6 : ℝ) * Real.exp (-2) := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  let F : ℝ → ℝ := fun w ↦ ((w - 3) / 6) * Real.exp (-w)
  have hderiv : ∀ w ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt F ((2 / 3 - (1 / 6 : ℝ) * w) * Real.exp (-w)) w := fun w _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x - 3) / 6) (1 / 6) w := by
      simpa using ((hasDerivAt_id w).sub_const 3).div_const 6
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-w)) w := by
      simpa using (hasDerivAt_id w).neg.exp
    convert h1.mul h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable 1 2)]
  dsimp [F]
  ring

private lemma integral_Ioi_two_exp_neg :
    ∫ w in Set.Ioi (2 : ℝ), Real.exp (-w) = Real.exp (-2) := by
  have hmap : Measure.map (fun u : ℝ ↦ u + 2) (volume.restrict (Set.Ioi 0)) =
      volume.restrict (Set.Ioi 2) := by
    have hpre : (fun u : ℝ ↦ u + 2) ⁻¹' Set.Ioi (2 : ℝ) = Set.Ioi 0 := by
      ext u; simp
    rw [← hpre, ← Measure.restrict_map (measurable_add_const 2) measurableSet_Ioi,
      (measurePreserving_add_right volume 2).map_eq]
  rw [← hmap, integral_map (measurable_add_const 2).aemeasurable
    (by fun_prop : Continuous fun w : ℝ ↦ Real.exp (-w)).aestronglyMeasurable]
  have hcongr : (fun u : ℝ ↦ Real.exp (-(u + 2))) =
      fun u : ℝ ↦ Real.exp (-2) * (u ^ ((1 : ℝ) - 1) * Real.exp (-(1 * u))) := by
    ext u
    simp only [sub_self, Real.rpow_zero, one_mul]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hcongr, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one zero_lt_one]
  simp

private lemma kotzLogMomentAux_zero_le : kotzLogMomentAux 0 ≤ 2827 / 4374 := by
  have hint_all := integrableOn_kotzLogMomentAux 0
  have hsplit1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hsplit2 : Set.Ioi (1 : ℝ) = Set.Ioc 1 2 ∪ Set.Ioi 2 :=
    (Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 2)).symm
  have hd1 : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) := Set.Ioc_disjoint_Ioi le_rfl
  have hd2 : Disjoint (Set.Ioc (1 : ℝ) 2) (Set.Ioi 2) := Set.Ioc_disjoint_Ioi le_rfl
  have h_decomp : kotzLogMomentAux 0 =
      (∫ w in Set.Ioc (0 : ℝ) 1, Real.exp (-w) / (1 + w)) +
        ((∫ w in Set.Ioc (1 : ℝ) 2, Real.exp (-w) / (1 + w)) +
          ∫ w in Set.Ioi (2 : ℝ), Real.exp (-w) / (1 + w)) := by
    unfold kotzLogMomentAux
    have hsimp : (fun w : ℝ ↦ w ^ 0 * Real.exp (-w) / (1 + w)) =
        fun w : ℝ ↦ Real.exp (-w) / (1 + w) := by ext w; simp
    rw [hsimp] at hint_all ⊢
    rw [hsplit1, setIntegral_union hd1 measurableSet_Ioi
      (hint_all.mono_set Set.Ioc_subset_Ioi_self)
      (hint_all.mono_set (Set.Ioi_subset_Ioi zero_le_one)),
      hsplit2, setIntegral_union hd2 measurableSet_Ioi
      ((hint_all.mono_set (Set.Ioi_subset_Ioi zero_le_one)).mono_set Set.Ioc_subset_Ioi_self)
      ((hint_all.mono_set (Set.Ioi_subset_Ioi zero_le_one)).mono_set
        (Set.Ioi_subset_Ioi (by norm_num)))]
  have hp1 : (∫ w in Set.Ioc (0 : ℝ) 1, Real.exp (-w) / (1 + w)) ≤ 1 / 2 := by
    rw [← integral_Ioc_zero_one_linear_exp]
    refine setIntegral_mono_on
      ((hint_all.mono_set Set.Ioc_subset_Ioi_self).congr_fun
        (fun w _ ↦ by simp) measurableSet_Ioc)
      ((by fun_prop : Continuous _).integrableOn_Ioc) measurableSet_Ioc fun w hw ↦ ?_
    have hw0 : 0 < w := hw.1
    have hw1 : w ≤ 1 := hw.2
    rw [div_le_iff₀ (by linarith)]
    have hpoly : 1 ≤ (1 - (1 / 2 : ℝ) * w) * (1 + w) := by nlinarith
    nlinarith [Real.exp_pos (-w)]
  have hp2 : (∫ w in Set.Ioc (1 : ℝ) 2, Real.exp (-w) / (1 + w)) ≤
      (1 / 3 : ℝ) * Real.exp (-1) - (1 / 6 : ℝ) * Real.exp (-2) := by
    rw [← integral_Ioc_one_two_linear_exp]
    refine setIntegral_mono_on
      (((hint_all.mono_set (Set.Ioi_subset_Ioi zero_le_one)).mono_set
        Set.Ioc_subset_Ioi_self).congr_fun (fun w _ ↦ by simp) measurableSet_Ioc)
      ((by fun_prop : Continuous _).integrableOn_Ioc) measurableSet_Ioc fun w hw ↦ ?_
    have hw1 : 1 < w := hw.1
    have hw2 : w ≤ 2 := hw.2
    rw [div_le_iff₀ (by linarith)]
    have hpoly : 1 ≤ (2 / 3 - (1 / 6 : ℝ) * w) * (1 + w) := by nlinarith
    nlinarith [Real.exp_pos (-w)]
  have hp3 : (∫ w in Set.Ioi (2 : ℝ), Real.exp (-w) / (1 + w)) ≤ (1 / 3 : ℝ) * Real.exp (-2) := by
    have hint2 : IntegrableOn (fun w : ℝ ↦ Real.exp (-w)) (Set.Ioi 2) := by
      have h0 : IntegrableOn (fun u : ℝ ↦ u ^ ((1 : ℝ) - 1) * Real.exp (-(1 * u))) (Set.Ioi 0) :=
        TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one zero_lt_one
      refine (h0.mono_set (Set.Ioi_subset_Ioi zero_le_two)).congr_fun ?_ measurableSet_Ioi
      intro w _
      simp
    calc (∫ w in Set.Ioi (2 : ℝ), Real.exp (-w) / (1 + w))
        ≤ ∫ w in Set.Ioi (2 : ℝ), (1 / 3 : ℝ) * Real.exp (-w) := by
          refine setIntegral_mono_on
            ((hint_all.mono_set (Set.Ioi_subset_Ioi zero_le_two)).congr_fun
              (fun w _ ↦ by simp) measurableSet_Ioi)
            (hint2.const_mul (1 / 3)) measurableSet_Ioi fun w hw ↦ ?_
          have hw2 : 2 < w := hw
          rw [div_le_iff₀ (by linarith)]
          nlinarith [Real.exp_pos (-w)]
      _ = (1 / 3 : ℝ) * Real.exp (-2) := by
          rw [integral_const_mul, integral_Ioi_two_exp_neg]
  have hexp1 : Real.exp (-1) ≤ 10 / 27 := by
    rw [Real.exp_neg]
    have he := Real.exp_one_gt_d9
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hexp2 : Real.exp (-2) ≤ 100 / 729 := by
    have hsq : Real.exp (-2) = (Real.exp (-1)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hsq]
    nlinarith [Real.exp_pos (-1)]
  linarith

/-- **Section 4.3 Formalization Counterexample (`manuscrit.tex` line 523)**: the printed formula
$\frac{1}{3\pi^3} \int_0^\infty \frac{w^{k-1} e^{-w}}{1 + w}\,dw$ at $k = 3$ differs from the
actual moment integral `additiveMomentIntegral kotzSixDimDensity (fun t ↦ Real.log (1 + t)) 3`. -/
theorem not_additiveMomentIntegral_kotzSixDimDensity_log_printed :
    additiveMomentIntegral kotzSixDimDensity (fun t : ℝ ↦ Real.log (1 + t)) 3 ≠
      (3 * Real.pi ^ 3)⁻¹ *
        ∫ w in Set.Ioi (0 : ℝ), w ^ ((3 : ℝ) - 1) * Real.exp (-w) / (1 + w) := by
  rw [additiveMomentIntegral_kotzSixDimDensity_log 3]
  intro heq
  have hpi : (3 * Real.pi ^ 3)⁻¹ ≠ 0 := by positivity
  have hint_eq := mul_left_cancel₀ hpi heq
  have hJ3 : (∫ w in Set.Ioi (0 : ℝ), w ^ (3 : ℝ) * Real.exp (-w) / (1 + w)) =
      kotzLogMomentAux 3 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hJ2 : (∫ w in Set.Ioi (0 : ℝ), w ^ ((3 : ℝ) - 1) * Real.exp (-w) / (1 + w)) =
      kotzLogMomentAux 2 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
    rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hJ3, hJ2] at hint_eq
  have h23 := kotzLogMomentAux_add_succ 2
  have h20 := kotzLogMomentAux_two_eq_zero
  have h0_le := kotzLogMomentAux_zero_le
  norm_num [Nat.factorial] at h23
  linarith

private lemma additiveCutoff₄_kotzSixDimDensity_log_eq :
    let I₃ := additiveMomentIntegral kotzSixDimDensity (fun t : ℝ ↦ Real.log (1 + t)) 3
    let I₂ := additiveMomentIntegral kotzSixDimDensity (fun t : ℝ ↦ Real.log (1 + t)) 2
    additiveCutoff₄ (1 / 2) kotzSixDimDensity (fun t : ℝ ↦ Real.log (1 + t))
        (EuclideanSpace ℝ (Fin 6)) =
      (8 / 3 : ℝ) * I₃ ^ 2 / ((2 / Real.pi ^ 3 + I₃) * I₂) := by
  dsimp only
  rw [additiveCutoff₄_def]
  dsimp only
  rw [finrank_euclideanSpace_fin]
  have h3 : (((6 : ℕ) : ℝ) / 2) = 3 := by norm_num
  have h2 : (((6 : ℕ) : ℝ) / 2 - 1) = 2 := by norm_num
  have hΓ3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 2]
    norm_num [Nat.factorial]
  have hpi3 : Real.pi ^ (3 : ℝ) = Real.pi ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h2, h3, hΓ3, hpi3]
  set I₃ := additiveMomentIntegral kotzSixDimDensity (fun t : ℝ ↦ Real.log (1 + t)) 3
  set I₂ := additiveMomentIntegral kotzSixDimDensity (fun t : ℝ ↦ Real.log (1 + t)) 2
  have hI₃_pos : 0 < I₃ := by
    rw [show I₃ = (3 * Real.pi ^ 3)⁻¹ * kotzLogMomentAux 3 by
      dsimp only [I₃]
      rw [additiveMomentIntegral_kotzSixDimDensity_log 3]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    have h23 := kotzLogMomentAux_add_succ 2
    norm_num [Nat.factorial] at h23
    have hJ3_pos : 0 < kotzLogMomentAux 3 := by
      linarith [kotzLogMomentAux_two_eq_zero, kotzLogMomentAux_zero_le]
    positivity
  have hI₂_pos : 0 < I₂ := by
    rw [show I₂ = (3 * Real.pi ^ 3)⁻¹ * kotzLogMomentAux 2 by
      dsimp only [I₂]
      rw [additiveMomentIntegral_kotzSixDimDensity_log 2]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    rw [kotzLogMomentAux_two_eq_zero]
    exact mul_pos (by positivity) kotzLogMomentAux_zero_pos
  have hpi_ne : Real.pi ^ 3 ≠ 0 := by positivity
  have hden1 : (1 / 2 : ℝ) * (2 / Real.pi ^ 3) + (1 - 1 / 2) * I₃ ≠ 0 := by positivity
  have hden2 : 2 / Real.pi ^ 3 + I₃ ≠ 0 := by positivity
  field_simp [hI₂_pos.ne', hpi_ne, hden1, hden2]
  ring

/-- **Section 4.3 displayed cutoff formula (`manuscrit.tex` line 521)**:
$$\frac{a_0}{2} = \frac{1}{2} \frac{\frac{8}{3} I_3^2}{\left(\frac{2}{\pi^3} + I_3\right) I_2}.$$ -/
theorem half_additiveCutoff₄_kotzSixDimDensity_log :
    let I₃ := additiveMomentIntegral kotzSixDimDensity (fun t : ℝ ↦ Real.log (1 + t)) 3
    let I₂ := additiveMomentIntegral kotzSixDimDensity (fun t : ℝ ↦ Real.log (1 + t)) 2
    (1 / 2 : ℝ) * additiveCutoff₄ (1 / 2) kotzSixDimDensity (fun t : ℝ ↦ Real.log (1 + t))
        (EuclideanSpace ℝ (Fin 6)) =
      (1 / 2 : ℝ) * ((8 / 3 : ℝ) * I₃ ^ 2 / ((2 / Real.pi ^ 3 + I₃) * I₂)) := by
  dsimp only
  rw [additiveCutoff₄_kotzSixDimDensity_log_eq]

private lemma integral_Ioc_zero_three_linear_exp :
    ∫ w in Set.Ioc (0 : ℝ) 3, ((3 - w) / 4) * Real.exp (-w) =
      (1 / 4 : ℝ) * Real.exp (-3) + 1 / 2 := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3)]
  let F : ℝ → ℝ := fun w ↦ ((w - 2) / 4) * Real.exp (-w)
  have hderiv : ∀ w ∈ Set.uIcc (0 : ℝ) 3,
      HasDerivAt F (((3 - w) / 4) * Real.exp (-w)) w := fun w _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x - 2) / 4) (1 / 4) w := by
      simpa using ((hasDerivAt_id w).sub_const 2).div_const 4
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-w)) w := by
      simpa using (hasDerivAt_id w).neg.exp
    convert h1.mul h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable 0 3)]
  dsimp [F]
  norm_num

private lemma kotzLogMomentAux_zero_gt_half : 1 / 2 < kotzLogMomentAux 0 := by
  have hint_all := integrableOn_kotzLogMomentAux 0
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 3 ∪ Set.Ioi 3 :=
    (Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 3)).symm
  have hd : Disjoint (Set.Ioc (0 : ℝ) 3) (Set.Ioi 3) := Set.Ioc_disjoint_Ioi le_rfl
  have h_decomp : kotzLogMomentAux 0 =
      (∫ w in Set.Ioc (0 : ℝ) 3, Real.exp (-w) / (1 + w)) +
        ∫ w in Set.Ioi (3 : ℝ), Real.exp (-w) / (1 + w) := by
    unfold kotzLogMomentAux
    have hsimp : (fun w : ℝ ↦ w ^ 0 * Real.exp (-w) / (1 + w)) =
        fun w : ℝ ↦ Real.exp (-w) / (1 + w) := by ext w; simp
    rw [hsimp] at hint_all ⊢
    rw [hsplit, setIntegral_union hd measurableSet_Ioi
      (hint_all.mono_set Set.Ioc_subset_Ioi_self)
      (hint_all.mono_set (Set.Ioi_subset_Ioi (by norm_num)))]
  have hp1 : (1 / 4 : ℝ) * Real.exp (-3) + 1 / 2 ≤
      ∫ w in Set.Ioc (0 : ℝ) 3, Real.exp (-w) / (1 + w) := by
    rw [← integral_Ioc_zero_three_linear_exp]
    refine setIntegral_mono_on
      ((by fun_prop : Continuous _).integrableOn_Ioc)
      ((hint_all.mono_set Set.Ioc_subset_Ioi_self).congr_fun
        (fun w _ ↦ by simp) measurableSet_Ioc) measurableSet_Ioc fun w hw ↦ ?_
    have hw0 : 0 < w := hw.1
    rw [le_div_iff₀ (by linarith)]
    have hpoly : ((3 - w) / 4) * (1 + w) ≤ 1 := by nlinarith [sq_nonneg (w - 1)]
    nlinarith [Real.exp_pos (-w)]
  have hp2 : 0 ≤ ∫ w in Set.Ioi (3 : ℝ), Real.exp (-w) / (1 + w) := by
    refine setIntegral_nonneg measurableSet_Ioi fun w hw ↦ ?_
    have : 3 < w := hw
    positivity
  linarith [Real.exp_pos (-3)]

private lemma additiveCutoff₄_kotzSixDimDensity_log_eq_J0 :
    let J₀ := kotzLogMomentAux 0
    additiveCutoff₄ (1 / 2) kotzSixDimDensity (fun t : ℝ ↦ Real.log (1 + t))
        (EuclideanSpace ℝ (Fin 6)) =
      8 * (2 - J₀) ^ 2 / (3 * (8 - J₀) * J₀) := by
  dsimp only
  rw [additiveCutoff₄_kotzSixDimDensity_log_eq]
  have hI₃ : additiveMomentIntegral kotzSixDimDensity (fun t : ℝ ↦ Real.log (1 + t)) 3 =
      (3 * Real.pi ^ 3)⁻¹ * kotzLogMomentAux 3 := by
    rw [additiveMomentIntegral_kotzSixDimDensity_log 3]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hI₂ : additiveMomentIntegral kotzSixDimDensity (fun t : ℝ ↦ Real.log (1 + t)) 2 =
      (3 * Real.pi ^ 3)⁻¹ * kotzLogMomentAux 2 := by
    rw [additiveMomentIntegral_kotzSixDimDensity_log 2]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ ↦ ?_
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hI₃, hI₂, kotzLogMomentAux_two_eq_zero]
  have h23 := kotzLogMomentAux_add_succ 2
  rw [kotzLogMomentAux_two_eq_zero] at h23
  norm_num [Nat.factorial] at h23
  have hJ₀_pos : 0 < kotzLogMomentAux 0 := kotzLogMomentAux_zero_pos
  have hJ₀_le : kotzLogMomentAux 0 ≤ 2827 / 4374 := kotzLogMomentAux_zero_le
  have hJ₃_eq : kotzLogMomentAux 3 = 2 - kotzLogMomentAux 0 := by linarith
  rw [hJ₃_eq]
  set J₀ := kotzLogMomentAux 0
  have hpi_ne : Real.pi ^ 3 ≠ 0 := by positivity
  have hden1 : (2 / Real.pi ^ 3 + (3 * Real.pi ^ 3)⁻¹ * (2 - J₀)) *
      ((3 * Real.pi ^ 3)⁻¹ * J₀) ≠ 0 := by
    have : 0 < 2 - J₀ := by linarith
    positivity
  have h8 : 3 * (8 - J₀) * J₀ ≠ 0 := by nlinarith
  field_simp [hpi_ne, hden1, h8]
  ring

/-- In the Section 4.3 benchmark (`d = 6`, `ω = 1 / 2`, Kotz density with `r = s = 1`, `ν = 4`,
and `ρ(t) = log(1 + t)`), the cutoff satisfies `1 < a₀` (equivalently `1 / 2 < a₀ / 2`), so
`b = 1 / 2` (`a = 1`) falls strictly inside the Theorem 2.1 dominance range. -/
theorem one_lt_additiveCutoff₄_kotzSixDimDensity_log :
    1 < additiveCutoff₄ (1 / 2) kotzSixDimDensity (fun t : ℝ ↦ Real.log (1 + t))
      (EuclideanSpace ℝ (Fin 6)) := by
  rw [additiveCutoff₄_kotzSixDimDensity_log_eq_J0]
  set J₀ := kotzLogMomentAux 0
  have hJ₀_pos : 0 < J₀ := kotzLogMomentAux_zero_pos
  have hJ₀_le : J₀ ≤ 2827 / 4374 := kotzLogMomentAux_zero_le
  rw [one_lt_div (by nlinarith)]
  nlinarith [sq_nonneg (J₀ - 2827 / 4374)]

/-- In the Section 4.3 benchmark (`d = 6`, `ω = 1 / 2`, Kotz density with `r = s = 1`, `ν = 4`,
and `ρ(t) = log(1 + t)`), the cutoff satisfies `a₀ / 2 < 1` (`manuscrit.tex` lines 521, 525), so
the second Baranchik estimator (`b = 1`) exceeds the Theorem 2.1 dominance threshold `a₀ / 2`. -/
theorem half_additiveCutoff₄_kotzSixDimDensity_log_lt_one :
    (1 / 2 : ℝ) * additiveCutoff₄ (1 / 2) kotzSixDimDensity (fun t : ℝ ↦ Real.log (1 + t))
      (EuclideanSpace ℝ (Fin 6)) < 1 := by
  rw [additiveCutoff₄_kotzSixDimDensity_log_eq_J0]
  set J₀ := kotzLogMomentAux 0
  have hJ₀_gt : 1 / 2 < J₀ := kotzLogMomentAux_zero_gt_half
  have hJ₀_le : J₀ ≤ 2827 / 4374 := kotzLogMomentAux_zero_le
  rw [show (1 / 2 : ℝ) * (8 * (2 - J₀) ^ 2 / (3 * (8 - J₀) * J₀)) =
      4 * (2 - J₀) ^ 2 / (3 * (8 - J₀) * J₀) by ring,
    div_lt_one (by nlinarith)]
  have h1 : (2 - J₀) ^ 2 < (3 / 2) ^ 2 := by nlinarith
  have h2 : 3 * 7 * (1 / 2 : ℝ) < 3 * (8 - J₀) * J₀ := by nlinarith
  linarith

/-- **Section 4.3 constant risk of $\delta_0(X) = X$ (`manuscrit.tex` line 525)**:
for every $\theta \in \mathbb{R}^6$,
$R(\theta, \delta_0) = \frac{1}{2}\,\mathbb{E}_0[\log(1 + \|X\|^2)]$. -/
theorem additiveBalancedRisk_kotzSixDim_id_eq (θ : EuclideanSpace ℝ (Fin 6)) :
    additiveBalancedRisk (1 / 2) (fun t : ℝ ↦ Real.log (1 + t)) id id
        (sphericalLocationMeasure kotzSixDimDensity) id θ =
      (1 / 2 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 6),
        Real.log (1 + ‖x‖ ^ 2) ∂sphericalLocationMeasure kotzSixDimDensity 0 := by
  rw [additiveBalancedRisk_target (by simp : (fun t : ℝ ↦ Real.log (1 + t)) 0 = 0),
    unbalancedRisk_def, integral_sphericalLocationMeasure_eq_integral_zero]
  simp only [id_eq, add_sub_cancel_right]
  ring

/-- The six-dimensional Kotz density `kotzSixDimDensity` is a spherical location density on
`EuclideanSpace ℝ (Fin 6)`. -/
theorem isSphericalLocationDensity_kotzSixDimDensity :
    IsSphericalLocationDensity kotzSixDimDensity (EuclideanSpace ℝ (Fin 6)) := by
  rw [kotzSixDimDensity_eq_kotzDensity]
  have h := isSphericalLocationDensity_kotzDensity (E := EuclideanSpace ℝ (Fin 6))
    (r := 1) (s := 1) (ν := 4) zero_lt_one zero_lt_one (by norm_num)
  rwa [finrank_euclideanSpace_fin] at h

/-- The squared norm `x ↦ ‖x‖ ^ 2` is integrable under the centered six-dimensional Kotz
measure `sphericalLocationMeasure kotzSixDimDensity 0`. -/
theorem integrable_norm_sq_kotzSixDimDensity :
    Integrable (fun x : EuclideanSpace ℝ (Fin 6) ↦ ‖x‖ ^ 2)
      (sphericalLocationMeasure kotzSixDimDensity 0) := by
  rw [kotzSixDimDensity_eq_kotzDensity]
  have h := (integrable_rpow_sq_norm_kotzDensity_iff (E := EuclideanSpace ℝ (Fin 6))
    (r := 1) (s := 1) (ν := 4) (p := 1) zero_lt_one zero_lt_one (by norm_num)).mpr (by norm_num)
  rw [finrank_euclideanSpace_fin] at h
  simpa only [Real.rpow_one] using h

/-- The inverse squared norm `x ↦ (‖x‖ ^ 2)⁻¹` is integrable under the centered six-dimensional
Kotz measure `sphericalLocationMeasure kotzSixDimDensity 0`. -/
theorem integrable_inv_norm_sq_kotzSixDimDensity :
    Integrable (fun x : EuclideanSpace ℝ (Fin 6) ↦ (‖x‖ ^ 2)⁻¹)
      (sphericalLocationMeasure kotzSixDimDensity 0) := by
  rw [kotzSixDimDensity_eq_kotzDensity]
  have h := (integrable_rpow_sq_norm_kotzDensity_iff (E := EuclideanSpace ℝ (Fin 6))
    (r := 1) (s := 1) (ν := 4) (p := -1) zero_lt_one zero_lt_one (by norm_num)).mpr (by norm_num)
  rw [finrank_euclideanSpace_fin] at h
  simpa only [Real.rpow_neg_one] using h

/-- The log-loss integrand `x ↦ Real.log (1 + ‖x‖ ^ 2)` is integrable under the centered
six-dimensional Kotz measure `sphericalLocationMeasure kotzSixDimDensity 0`. -/
theorem integrable_log_one_add_norm_sq_kotzSixDimDensity :
    Integrable (fun x : EuclideanSpace ℝ (Fin 6) ↦ Real.log (1 + ‖x‖ ^ 2))
      (sphericalLocationMeasure kotzSixDimDensity 0) := by
  have hmeas : Measurable fun x : EuclideanSpace ℝ (Fin 6) ↦ Real.log (1 + ‖x‖ ^ 2) :=
    Real.measurable_log.comp (measurable_const.add (measurable_norm.pow_const 2))
  refine integrable_norm_sq_kotzSixDimDensity.mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hnn : 0 ≤ Real.log (1 + ‖x‖ ^ 2) := Real.log_nonneg (by linarith [sq_nonneg ‖x‖])
  rw [Real.norm_of_nonneg hnn]
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)

end KotzBenchmark

end Papers.arxiv_2102_13083
