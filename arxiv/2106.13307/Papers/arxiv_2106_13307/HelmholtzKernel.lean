module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Koralov, B. Vainberg, "Global Limit
   Theorem for Parabolic Equations with a Potential", arXiv:2106.13307,
   https://arxiv.org/abs/2106.13307, DOI: https://doi.org/10.1137/21m1429370. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.Analysis.WholeSpaceSchrodinger.H2Graph
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2106_13307.Basic
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.LaplacianResolvent
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity

/-!
# Screened Poisson / Helmholtz Green's Function and `L²` Resolvent Identification

Screened Poisson (Helmholtz) Green's function `K_μ(x) = ∫_{0}^{∞} e^{-μ t} p₀(t, x) dt` of
`(-(1/2) Δ + μ)⁻¹` (`μ > 0`) on `ℝᵈ`, its Macdonald `Real.besselK` representation, large-`‖x‖`
asymptotic error and two-sided bounds, spatial convolution `K_μ ⋆ g`, and `TauCeti.LaplacianH2Space`
resolvent identification from Koralov and Vainberg, *Global Limit Theorem for Parabolic Equations
with a Potential* (`arXiv:2106.13307v2`).

## Main declarations

* `Papers.«arxiv-2106.13307».helmholtzKernel`, `helmholtzKernel_eq_besselK`,
  `integrable_helmholtzKernel`, `integral_helmholtzKernel`: Green's function, Bessel formula,
  `L¹` integrability, and mass `μ⁻¹`.
* `Papers.«arxiv-2106.13307».exists_abs_helmholtzKernel_sub_leading_le`,
  `exists_helmholtzKernel_le_of_norm_ge`, `exists_le_helmholtzKernel_of_norm_ge`,
  `intervalIntegral_exp_neg_mul_p0_le_helmholtzKernel`: large-`‖x‖` asymptotics, two-sided
  bounds, and partial-time integral bound.
* `Papers.«arxiv-2106.13307».helmholtzConv`, `helmholtzConv_eq_integral_p0_conv`,
  `continuous_helmholtzConv`, `toL2CLM_ae_eq_helmholtzConv`: Helmholtz convolution, Fubini
  identity, continuity, and `TauCeti.LaplacianH2Space` resolvent identification.

## Source correspondence

* `main.tex` (`arXiv:2106.13307v2`), Sections 1–2 (`\label{ppsi}`,
  `\label{dst0}`).

## Formalization notes

No source adjustments were needed in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13307

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped ContDiff Convolution RealInnerProductSpace SchwartzMap

section KernelAndBessel

variable {d : ℕ}

/-- The screened Poisson (Helmholtz) Green's function
`K_μ(x) = ∫_{0}^{∞} exp(-μ t) p₀(t, x) dt` for `μ > 0`, extended by `0` for `μ ≤ 0`. -/
def helmholtzKernel (mu : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < mu then ∫ t in Set.Ioi (0 : ℝ), Real.exp (-mu * t) * p0 t x else 0

/-- Defining formula for `helmholtzKernel`. -/
theorem helmholtzKernel_def (mu : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    helmholtzKernel mu x =
      if 0 < mu then ∫ t in Set.Ioi (0 : ℝ), Real.exp (-mu * t) * p0 t x else 0 := by rfl

/-- Evaluation of `helmholtzKernel mu x` as a Laplace integral when `0 < mu`. -/
theorem helmholtzKernel_of_pos {mu : ℝ} (hmu : 0 < mu) (x : EuclideanSpace ℝ (Fin d)) :
    helmholtzKernel mu x = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-mu * t) * p0 t x := by
  simp [helmholtzKernel, hmu]

/-- Vanishing of `helmholtzKernel mu x` for `mu ≤ 0`. -/
@[simp]
theorem helmholtzKernel_of_nonpos {mu : ℝ} (hmu : mu ≤ 0) (x : EuclideanSpace ℝ (Fin d)) :
    helmholtzKernel mu x = 0 := by
  simp [helmholtzKernel, not_lt.mpr hmu]

/-- Radial symmetry `helmholtzKernel mu x = helmholtzKernel mu y` whenever `‖x‖ = ‖y‖`. -/
theorem helmholtzKernel_eq_of_norm_eq (mu : ℝ) {x y : EuclideanSpace ℝ (Fin d)}
    (hxy : ‖x‖ = ‖y‖) : helmholtzKernel mu x = helmholtzKernel mu y := by
  simp only [helmholtzKernel_def, p0_eq, hxy]

/-- Reflection symmetry `K_μ(-x) = K_μ(x)`. -/
@[simp]
theorem helmholtzKernel_neg (mu : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    helmholtzKernel mu (-x) = helmholtzKernel mu x :=
  helmholtzKernel_eq_of_norm_eq mu (norm_neg x)

/-- Nonnegativity `0 ≤ K_μ(x)` for all `μ` and `x`. -/
theorem helmholtzKernel_nonneg (mu : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ helmholtzKernel mu x := by
  by_cases hmu : 0 < mu
  · rw [helmholtzKernel_of_pos hmu]
    exact setIntegral_nonneg measurableSet_Ioi fun _ ht ↦
      mul_nonneg (Real.exp_pos _).le (p0_pos ht x).le
  · rw [helmholtzKernel_of_nonpos (le_of_not_gt hmu)]

private lemma image_mul_Ioi {a : ℝ} (ha : 0 < a) :
    (fun u : ℝ ↦ a * u) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
  ext t; simp only [Set.mem_image, Set.mem_Ioi]
  exact ⟨fun ⟨u, hu, htu⟩ ↦ htu ▸ mul_pos ha hu,
    fun ht ↦ ⟨a⁻¹ * t, mul_pos (inv_pos.mpr ha) ht, mul_inv_cancel_left₀ ha.ne' t⟩⟩

private lemma basset_change_of_vars_pointwise {mu : ℝ} (hmu : 0 < mu)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {u : ℝ} (hu : 0 < u) :
    let a := ‖x‖ / Real.sqrt (2 * mu)
    let z := Real.sqrt (2 * mu) * ‖x‖
    |a| • (Real.exp (-mu * (a * u)) * p0 (a * u) x) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * a ^ (1 - (d : ℝ) / 2) *
        (u ^ ((1 - (d : ℝ) / 2) - 1) * Real.exp (-(z / 2) * (u + u⁻¹))) := by
  intro a z
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set s := Real.sqrt (2 * mu)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have ha : 0 < a := div_pos hnx hs
  have hexp_arg : -mu * (a * u) + (-‖x‖ ^ 2 / (2 * (a * u))) = -(z / 2) * (u + u⁻¹) := by
    change -mu * ((‖x‖ / s) * u) + (-‖x‖ ^ 2 / (2 * ((‖x‖ / s) * u))) =
      -((s * ‖x‖) / 2) * (u + u⁻¹)
    field_simp [hs.ne', hnx.ne', hu.ne']; rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * mu)]; ring
  have hpow : a * (2 * Real.pi * (a * u)) ^ (-(d : ℝ) / 2) =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * a ^ (1 - (d : ℝ) / 2) * u ^ ((1 - (d : ℝ) / 2) - 1) := by
    rw [show 2 * Real.pi * (a * u) = (2 * Real.pi) * (a * u) by ring,
      Real.mul_rpow (by positivity) (mul_pos ha hu).le, Real.mul_rpow ha.le hu.le]
    have ha_pow : a * a ^ (-(d : ℝ) / 2) = a ^ (1 - (d : ℝ) / 2) := by
      nth_rw 1 [← Real.rpow_one a]; rw [← Real.rpow_add ha]; congr 1; ring
    rw [show u ^ (-(d : ℝ) / 2) = u ^ ((1 - (d : ℝ) / 2) - 1) by congr 1; ring]
    linear_combination (2 * Real.pi) ^ (-(d : ℝ) / 2) * u ^ ((1 - (d : ℝ) / 2) - 1) * ha_pow
  rw [smul_eq_mul, abs_of_pos ha, p0_eq,
    show a * (Real.exp (-mu * (a * u)) *
        ((2 * Real.pi * (a * u)) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * (a * u))))) =
      (a * (2 * Real.pi * (a * u)) ^ (-(d : ℝ) / 2)) *
        (Real.exp (-mu * (a * u)) * Real.exp (-‖x‖ ^ 2 / (2 * (a * u)))) by ring,
    hpow, ← Real.exp_add, hexp_arg]; ring

/-- For `0 < mu` and `x ≠ 0`, `t ↦ exp(-mu * t) * p₀(t, x)` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_p0 {mu : ℝ} (hmu : 0 < mu)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-mu * t) * p0 t x) (Set.Ioi 0) := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs : 0 < Real.sqrt (2 * mu) := Real.sqrt_pos.mpr (by positivity)
  set a := ‖x‖ / Real.sqrt (2 * mu)
  have ha : 0 < a := div_pos hnx hs
  rw [← image_mul_Ioi ha, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ ((hasDerivAt_id' u).const_mul a).congr_deriv (mul_one a) |>.hasDerivWithinAt)
    (mul_right_injective₀ ha.ne').injOn]
  exact IntegrableOn.congr_fun ((Real.integrableOn_bassetMacdonald (1 - (d : ℝ) / 2)
    (mul_pos hs hnx)).const_mul ((2 * Real.pi) ^ (-(d : ℝ) / 2) * a ^ (1 - (d : ℝ) / 2)))
    (fun u (hu : 0 < u) ↦ (basset_change_of_vars_pointwise hmu hx hu).symm) measurableSet_Ioi

/-- Exact representation of `helmholtzKernel` via Macdonald's modified Bessel function `besselK`:
for `0 < mu` and `x ≠ 0`,
`K_μ(x) = 2 (2π)^{-d/2} (‖x‖ / √(2μ))^{1 - d/2} K_{d/2 - 1}(√(2μ) ‖x‖)`. -/
theorem helmholtzKernel_eq_besselK {mu : ℝ} (hmu : 0 < mu)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    helmholtzKernel mu x =
      2 * (2 * Real.pi) ^ (-(d : ℝ) / 2) * (‖x‖ / Real.sqrt (2 * mu)) ^ (1 - (d : ℝ) / 2) *
        Real.besselK ((d : ℝ) / 2 - 1) (Real.sqrt (2 * mu) * ‖x‖) := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs : 0 < Real.sqrt (2 * mu) := Real.sqrt_pos.mpr (by positivity)
  set a := ‖x‖ / Real.sqrt (2 * mu)
  set z := Real.sqrt (2 * mu) * ‖x‖
  have ha : 0 < a := div_pos hnx hs
  rw [helmholtzKernel_of_pos hmu, ← image_mul_Ioi ha,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ ↦ ((hasDerivAt_id' u).const_mul a).congr_deriv (mul_one a) |>.hasDerivWithinAt)
      (mul_right_injective₀ ha.ne').injOn]
  have hcongr : (∫ u in Set.Ioi (0 : ℝ), |a| • (Real.exp (-mu * (a * u)) * p0 (a * u) x)) =
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) * a ^ (1 - (d : ℝ) / 2)) *
        ∫ u in Set.Ioi (0 : ℝ), u ^ ((1 - (d : ℝ) / 2) - 1) * Real.exp (-(z / 2) * (u + u⁻¹)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ hu ↦
      basset_change_of_vars_pointwise hmu hx hu
  have hbasset := Real.besselK_eq_basset_integral (1 - (d : ℝ) / 2) (mul_pos hs hnx)
  have hsymm : Real.besselK (1 - (d : ℝ) / 2) z = Real.besselK ((d : ℝ) / 2 - 1) z := by
    rw [← Real.besselK_neg_left (1 - (d : ℝ) / 2) z]; congr 1; ring
  rw [hcongr]; linear_combination ((2 * Real.pi) ^ (-(d : ℝ) / 2) * a ^ (1 - (d : ℝ) / 2)) * 2 *
    (hsymm.symm.trans hbasset).symm

/-- Strict positivity `0 < K_μ(x)` for `0 < mu` and `x ≠ 0`. -/
theorem helmholtzKernel_pos {mu : ℝ} (hmu : 0 < mu)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) : 0 < helmholtzKernel mu x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs : 0 < Real.sqrt (2 * mu) := Real.sqrt_pos.mpr (by positivity)
  rw [helmholtzKernel_eq_besselK hmu hx]
  exact mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos (div_pos hnx hs) _))
    (Real.besselK_pos _ (mul_pos hs hnx))

private lemma measurable_p0_uncurry :
    Measurable fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ p0 q.1 q.2 := by
  rw [show (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ p0 q.1 q.2) =
      fun q ↦ (2 * Real.pi * q.1) ^ (-(d : ℝ) / 2) * Real.exp (-‖q.2‖ ^ 2 / (2 * q.1)) from
    funext fun q ↦ p0_eq q.1 q.2]; fun_prop

/-- Measurability of `helmholtzKernel mu` on `ℝᵈ`. -/
theorem measurable_helmholtzKernel (mu : ℝ) :
    Measurable (helmholtzKernel (d := d) mu) := by
  by_cases hmu : 0 < mu
  · rw [funext (helmholtzKernel_of_pos hmu)]
    exact (((measurable_fst.const_mul (-mu)).exp).mul
      measurable_p0_uncurry).stronglyMeasurable.integral_prod_left.measurable
  · rw [funext (helmholtzKernel_of_nonpos (le_of_not_gt hmu))]; exact measurable_const

private lemma integrable_exp_neg_mul_p0_prod {mu : ℝ} (hmu : 0 < mu) :
    Integrable
      (Function.uncurry fun (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) ↦ Real.exp (-mu * t) * p0 t x)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  have hmeas : Measurable (Function.uncurry fun (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) ↦
      Real.exp (-mu * t) * p0 t x) :=
    ((measurable_fst.const_mul (-mu)).exp).mul measurable_p0_uncurry
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨?_, IntegrableOn.congr_fun (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hmu) 0)
    (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact (TauCeti.integrable_heatKernel (half_pos ht)).const_mul (Real.exp (-mu * t))
  · dsimp only [Function.uncurry]
    simp_rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (p0_pos ht _).le)]
    rw [integral_const_mul, integral_p0 ht, mul_one]

private lemma tendsto_const_mul_exp_neg_mul_atTop {c s : ℝ} (hs : 0 < s) :
    Tendsto (fun t : ℝ ↦ c * Real.exp (-s * t)) atTop (𝓝 0) := by
  simpa [neg_mul] using (tendsto_exp_neg_atTop_nhds_zero.comp
    (Filter.Tendsto.const_mul_atTop hs tendsto_id)).const_mul c

private lemma tendsto_const_mul_exp_neg_mul_norm_cocompact {c s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ c * Real.exp (-s * ‖x‖))
      (Filter.cocompact _) (𝓝 0) := by
  simpa [neg_mul] using (tendsto_exp_neg_atTop_nhds_zero.comp
    (Filter.Tendsto.const_mul_atTop hs tendsto_norm_cocompact_atTop)).const_mul c

/-- Global `L¹` integrability of `helmholtzKernel mu` on `ℝᵈ` for `0 < mu`. -/
theorem integrable_helmholtzKernel {mu : ℝ} (hmu : 0 < mu) :
    Integrable (helmholtzKernel (d := d) mu) :=
  (integrable_exp_neg_mul_p0_prod (d := d) hmu).integral_prod_right.congr
    (Eventually.of_forall fun x ↦ (helmholtzKernel_of_pos hmu x).symm)

/-- Total spatial mass `∫ x, K_μ(x) dx = μ⁻¹` for `0 < mu`. -/
@[simp]
theorem integral_helmholtzKernel {mu : ℝ} (hmu : 0 < mu) :
    ∫ x : EuclideanSpace ℝ (Fin d), helmholtzKernel mu x = mu⁻¹ := by
  have hswap := (integral_integral_swap (integrable_exp_neg_mul_p0_prod (d := d) hmu)).symm
  simp_rw [← helmholtzKernel_of_pos hmu] at hswap
  rw [hswap, setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ by
    rw [integral_const_mul, integral_p0 ht, mul_one]]
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ ((((hasDerivAt_id' t).const_mul (-mu)).exp).const_mul (-mu⁻¹)).congr_deriv
      (by field_simp [hmu.ne']))
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hmu) 0) (tendsto_const_mul_exp_neg_mul_atTop hmu)

end KernelAndBessel

section LargeNormAsymptotics

variable {d : ℕ}

private lemma helmholtz_bessel_prefactor_identities {mu r : ℝ} (hmu : 0 < mu) (hr : 0 < r) :
    let s := Real.sqrt (2 * mu)
    (2 * (2 * Real.pi) ^ (-(d : ℝ) / 2) * (r / s) ^ (1 - (d : ℝ) / 2) *
        Real.sqrt (Real.pi / (2 * (s * r))) =
      (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 * mu) ^ (((d : ℝ) - 3) / 4) *
        r ^ ((1 - (d : ℝ)) / 2)) ∧
    (2 * (2 * Real.pi) ^ (-(d : ℝ) / 2) * (r / s) ^ (1 - (d : ℝ) / 2) *
        (s * r) ^ (-(3 : ℝ) / 2) =
      (2 * (2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ ((d : ℝ) / 2 - 5 / 2)) *
        r ^ ((1 - (d : ℝ)) / 2 - 1)) := by
  intro s
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_rpow : ∀ p : ℝ, s ^ p = (2 * mu) ^ (p / 2) := fun p ↦ by
    dsimp [s]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ 2 * mu)]; congr 1; ring
  refine ⟨?_, ?_⟩
  · have hsqrt : Real.sqrt (Real.pi / (2 * (s * r))) =
        (2 * Real.pi) ^ ((1 : ℝ) / 2) * 2⁻¹ * s ^ (-(1 : ℝ) / 2) * r ^ (-(1 : ℝ) / 2) := by
      have hdiv : Real.pi / (2 * (s * r)) = (2 * Real.pi) / (4 * (s * r)) := by
        field_simp [hs.ne', hr.ne']; ring
      have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [hdiv, Real.sqrt_eq_rpow, Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (x := 4) (y := s * r) (by norm_num) (by positivity),
        Real.mul_rpow hs.le hr.le, h4, div_eq_mul_inv, mul_inv, mul_inv,
        ← Real.rpow_neg hs.le, ← Real.rpow_neg hr.le, neg_div]; ring
    rw [hsqrt, Real.div_rpow hr.le hs.le, div_eq_mul_inv (r ^ _), ← Real.rpow_neg hs.le]
    have hpi : (2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ ((1 : ℝ) / 2) =
        (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    have hs_prod : s ^ (-(1 - (d : ℝ) / 2)) * s ^ (-(1 : ℝ) / 2) =
        (2 * mu) ^ (((d : ℝ) - 3) / 4) := by rw [← Real.rpow_add hs, hs_rpow]; congr 1; ring
    have hr_prod : r ^ (1 - (d : ℝ) / 2) * r ^ (-(1 : ℝ) / 2) = r ^ ((1 - (d : ℝ)) / 2) := by
      rw [← Real.rpow_add hr]; congr 1; ring
    linear_combination (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 * mu) ^ (((d : ℝ) - 3) / 4) *
      hr_prod + (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * r ^ (1 - (d : ℝ) / 2) * r ^ (-(1 : ℝ) / 2) *
      hs_prod + s ^ (-(1 - (d : ℝ) / 2)) * s ^ (-(1 : ℝ) / 2) * r ^ (1 - (d : ℝ) / 2) *
      r ^ (-(1 : ℝ) / 2) * hpi
  · rw [Real.div_rpow hr.le hs.le, div_eq_mul_inv (r ^ _), ← Real.rpow_neg hs.le,
      Real.mul_rpow hs.le hr.le]
    have hs_prod : s ^ (-(1 - (d : ℝ) / 2)) * s ^ (-(3 : ℝ) / 2) =
        s ^ ((d : ℝ) / 2 - 5 / 2) := by rw [← Real.rpow_add hs]; congr 1; ring
    have hr_prod : r ^ (1 - (d : ℝ) / 2) * r ^ (-(3 : ℝ) / 2) =
        r ^ ((1 - (d : ℝ)) / 2 - 1) := by rw [← Real.rpow_add hr]; congr 1; ring
    linear_combination 2 * (2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ ((d : ℝ) / 2 - 5 / 2) * hr_prod +
      2 * (2 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ (1 - (d : ℝ) / 2) * r ^ (-(3 : ℝ) / 2) * hs_prod

/-- Leading-order large-argument asymptotic error bound for `helmholtzKernel`: for `0 < mu`, there
exists `C > 0` such that whenever `1 ≤ √(2μ) ‖x‖`,
`|K_μ(x) - (2π)^{(1-d)/2} (2μ)^{(d-3)/4} ‖x‖^{(1-d)/2} exp(-√(2μ) ‖x‖)|` is bounded by
`C ‖x‖^{(1-d)/2 - 1} exp(-√(2μ) ‖x‖)`. -/
theorem exists_abs_helmholtzKernel_sub_leading_le {mu : ℝ} (hmu : 0 < mu) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin d), 1 ≤ Real.sqrt (2 * mu) * ‖x‖ →
      |helmholtzKernel mu x -
          (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 * mu) ^ (((d : ℝ) - 3) / 4) *
            ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-Real.sqrt (2 * mu) * ‖x‖)| ≤
        C * ‖x‖ ^ ((1 - (d : ℝ)) / 2 - 1) * Real.exp (-Real.sqrt (2 * mu) * ‖x‖) := by
  obtain ⟨C₀, hC₀, hbd⟩ := Real.exists_abs_besselK_sub_leading_le ((d : ℝ) / 2 - 1)
  set s := Real.sqrt (2 * mu)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  refine ⟨(2 * (2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ ((d : ℝ) / 2 - 5 / 2)) * C₀,
    by positivity, fun x hx1 ↦ ?_⟩
  have hnx : 0 < ‖x‖ := pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one hx1) hs.le
  obtain ⟨hid1, hid2⟩ := helmholtz_bessel_prefactor_identities (d := d) hmu hnx
  set P := 2 * (2 * Real.pi) ^ (-(d : ℝ) / 2) * (‖x‖ / s) ^ (1 - (d : ℝ) / 2)
  have hP : 0 < P := mul_pos (by positivity) (Real.rpow_pos_of_pos (div_pos hnx hs) _)
  rw [helmholtzKernel_eq_besselK hmu (norm_pos_iff.mp hnx), show
    P * Real.besselK ((d : ℝ) / 2 - 1) (s * ‖x‖) -
      (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 * mu) ^ (((d : ℝ) - 3) / 4) *
        ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s * ‖x‖) =
    P * (Real.besselK ((d : ℝ) / 2 - 1) (s * ‖x‖) -
      Real.sqrt (Real.pi / (2 * (s * ‖x‖))) * Real.exp (-(s * ‖x‖))) by
    rw [mul_sub, ← mul_assoc P, hid1, neg_mul], abs_mul, abs_of_pos hP]
  calc P * |Real.besselK ((d : ℝ) / 2 - 1) (s * ‖x‖) -
          Real.sqrt (Real.pi / (2 * (s * ‖x‖))) * Real.exp (-(s * ‖x‖))|
      ≤ P * (C₀ * (s * ‖x‖) ^ (-(3 : ℝ) / 2) * Real.exp (-(s * ‖x‖))) :=
        mul_le_mul_of_nonneg_left (hbd (s * ‖x‖) hx1) hP.le
    _ = (2 * (2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ ((d : ℝ) / 2 - 5 / 2)) * C₀ *
          ‖x‖ ^ ((1 - (d : ℝ)) / 2 - 1) * Real.exp (-s * ‖x‖) := by
        rw [← neg_mul s ‖x‖]; linear_combination C₀ * Real.exp (-s * ‖x‖) * hid2

/-- Global exterior upper bound for `helmholtzKernel`: for `0 < mu` and `0 < r0`, there exists
`C > 0` such that `K_μ(x) ≤ C ‖x‖^{(1-d)/2} exp(-√(2μ) ‖x‖)` for all `‖x‖ ≥ r0`. -/
theorem exists_helmholtzKernel_le_of_norm_ge {mu r0 : ℝ} (hmu : 0 < mu) (hr0 : 0 < r0) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin d), r0 ≤ ‖x‖ →
      helmholtzKernel mu x ≤
        C * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-Real.sqrt (2 * mu) * ‖x‖) := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_abs_helmholtzKernel_sub_leading_le (d := d) hmu
  set s := Real.sqrt (2 * mu)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  set A₀ := (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 * mu) ^ (((d : ℝ) - 3) / 4)
  have hA₀ : 0 < A₀ := by positivity
  set M_pow := (max r0 s⁻¹) ^ (1 / 2 : ℝ)
  set C_mid := 2 * (2 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ ((d : ℝ) / 2 - 1) * M_pow *
    Real.besselK ((d : ℝ) / 2 - 1) (s * r0) * Real.exp 1
  have hK_pos : 0 < Real.besselK ((d : ℝ) / 2 - 1) (s * r0) := Real.besselK_pos _ (mul_pos hs hr0)
  have hM_pos : 0 < M_pow := Real.rpow_pos_of_pos (lt_max_of_lt_left hr0) _
  refine ⟨max (A₀ + C₁ * s) C_mid, by positivity, fun x hx_ge ↦ ?_⟩
  have hnx : 0 < ‖x‖ := hr0.trans_le hx_ge
  by_cases hlarge : 1 ≤ s * ‖x‖
  · have hsub := (abs_le.mp (hbd x hlarge)).2
    rw [show (1 - (d : ℝ)) / 2 - 1 = (1 - (d : ℝ)) / 2 + -1 by ring,
      Real.rpow_add hnx, Real.rpow_neg_one] at hsub
    have hx_inv : ‖x‖⁻¹ ≤ s := (inv_le_iff_one_le_mul₀ hnx).mpr hlarge
    calc helmholtzKernel mu x
        ≤ (A₀ + C₁ * ‖x‖⁻¹) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s * ‖x‖) := by linarith
      _ ≤ max (A₀ + C₁ * s) C_mid * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s * ‖x‖) := by
          gcongr; exact (add_le_add_right (mul_le_mul_of_nonneg_left hx_inv hC₁.le) A₀).trans
            (le_max_left _ _)
  · push Not at hlarge
    have hx_hi : ‖x‖ ≤ max r0 s⁻¹ := ((le_div_iff₀' hs).mpr hlarge.le).trans
      (by rw [one_div]; exact le_max_right _ _)
    have hK_nn : 0 ≤ Real.besselK ((d : ℝ) / 2 - 1) (s * ‖x‖) :=
      (Real.besselK_pos _ (mul_pos hs hnx)).le
    have hK_le := Real.besselK_anti_right ((d : ℝ) / 2 - 1) (mul_pos hs hr0)
      (mul_le_mul_of_nonneg_left hx_ge hs.le)
    have hexp_le : 1 ≤ Real.exp 1 * Real.exp (-s * ‖x‖) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have hrpow_id : (‖x‖ / s) ^ (1 - (d : ℝ) / 2) =
        s ^ ((d : ℝ) / 2 - 1) * ‖x‖ ^ (1 / 2 : ℝ) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) := by
      rw [Real.div_rpow hnx.le hs.le, div_eq_mul_inv, ← Real.rpow_neg hs.le,
        show -(1 - (d : ℝ) / 2) = (d : ℝ) / 2 - 1 by ring, mul_comm (‖x‖ ^ _),
        mul_assoc, ← Real.rpow_add hnx]; congr 2; ring
    have hrpow_bd : ‖x‖ ^ (1 / 2 : ℝ) ≤ M_pow := Real.rpow_le_rpow hnx.le hx_hi (by norm_num)
    rw [helmholtzKernel_eq_besselK hmu (norm_pos_iff.mp hnx), hrpow_id]
    have hprod1 : 2 * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          (s ^ ((d : ℝ) / 2 - 1) * ‖x‖ ^ (1 / 2 : ℝ) * ‖x‖ ^ ((1 - (d : ℝ)) / 2)) *
          Real.besselK ((d : ℝ) / 2 - 1) (s * ‖x‖) ≤
        2 * (2 * Real.pi) ^ (-(d : ℝ) / 2) *
          (s ^ ((d : ℝ) / 2 - 1) * M_pow * ‖x‖ ^ ((1 - (d : ℝ)) / 2)) *
          Real.besselK ((d : ℝ) / 2 - 1) (s * r0) := by gcongr
    calc _ ≤ C_mid * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s * ‖x‖) := by
          have := mul_le_mul hprod1 hexp_le zero_le_one (by positivity); dsimp [C_mid]; linarith
      _ ≤ max (A₀ + C₁ * s) C_mid * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s * ‖x‖) := by
          gcongr; exact le_max_right _ _

/-- Large-norm asymptotic lower bound for `helmholtzKernel`: for `0 < mu` and `0 < r0`, there exist
`c > 0` and `R1 ≥ r0` such that `c ‖x‖^{(1-d)/2} exp(-√(2μ) ‖x‖) ≤ K_μ(x)` for all `‖x‖ ≥ R1`. -/
theorem exists_le_helmholtzKernel_of_norm_ge {mu r0 : ℝ} (hmu : 0 < mu) (hr0 : 0 < r0) :
    ∃ c > 0, ∃ R1 ≥ r0, ∀ x : EuclideanSpace ℝ (Fin d), R1 ≤ ‖x‖ →
      c * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-Real.sqrt (2 * mu) * ‖x‖) ≤
        helmholtzKernel mu x := by
  obtain ⟨C₁, hC₁, hbd⟩ := exists_abs_helmholtzKernel_sub_leading_le (d := d) hmu
  set s := Real.sqrt (2 * mu)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  set A₀ := (2 * Real.pi) ^ ((1 - (d : ℝ)) / 2) * (2 * mu) ^ (((d : ℝ) - 3) / 4)
  have hA₀ : 0 < A₀ := by positivity
  set R1 := max r0 (max s⁻¹ (2 * C₁ / A₀))
  refine ⟨A₀ / 2, half_pos hA₀, R1, le_max_left _ _, fun x hx_ge ↦ ?_⟩
  have hnx : 0 < ‖x‖ := hr0.trans_le ((le_max_left _ _).trans hx_ge)
  have hsx : 1 ≤ s * ‖x‖ := (inv_le_iff_one_le_mul₀' hs).mp
    (((le_max_left _ _).trans (le_max_right _ _)).trans hx_ge)
  have hC_le : C₁ * ‖x‖⁻¹ ≤ A₀ / 2 := by
    have h2 : 2 * C₁ / A₀ ≤ ‖x‖ := ((le_max_right _ _).trans (le_max_right _ _)).trans hx_ge
    rw [div_le_iff₀ hA₀] at h2; rw [← div_eq_mul_inv, div_le_iff₀ hnx]; linarith
  have hlow := (abs_le.mp (hbd x hsx)).1
  rw [sub_eq_add_neg, Real.rpow_add hnx, Real.rpow_neg_one] at hlow
  have hstep : (A₀ / 2) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s * ‖x‖) ≤
      (A₀ - C₁ * ‖x‖⁻¹) * ‖x‖ ^ ((1 - (d : ℝ)) / 2) * Real.exp (-s * ‖x‖) := by gcongr; linarith
  linarith

/-- Vanishing of `helmholtzKernel mu` along the cocompact filter on `ℝᵈ`. -/
theorem tendsto_helmholtzKernel_cocompact (mu : ℝ) :
    Tendsto (helmholtzKernel (d := d) mu) (Filter.cocompact _) (𝓝 0) := by
  by_cases hd : d = 0
  · subst hd; rw [Filter.cocompact_eq_bot]; exact tendsto_bot
  · by_cases hmu : 0 < mu
    · obtain ⟨C, hC, hbd⟩ := exists_helmholtzKernel_le_of_norm_ge (d := d) hmu zero_lt_one
      set s := Real.sqrt (2 * mu)
      have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
      refine squeeze_zero' (Eventually.of_forall fun x ↦ helmholtzKernel_nonneg mu x) ?_
        (tendsto_const_mul_exp_neg_mul_norm_cocompact (c := C) hs)
      filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
        with x hx1
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
      have hrpow : ‖x‖ ^ ((1 - (d : ℝ)) / 2) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq (Real.rpow_zero _)
      exact (hbd x hx1).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le hrpow) (Real.exp_pos _).le)
    · rw [show helmholtzKernel (d := d) mu = fun _ ↦ 0 from
        funext (helmholtzKernel_of_nonpos (le_of_not_gt hmu))]
      exact tendsto_const_nhds

/-- Interval integrability of `r ↦ exp(-mu * r) * p₀(r, x)` on `[0, t]` for `0 < mu`, `0 ≤ t`,
and `x ≠ 0`. -/
theorem intervalIntegrable_exp_neg_mul_p0 {mu t : ℝ} (hmu : 0 < mu) (ht : 0 ≤ t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    IntervalIntegrable (fun r : ℝ ↦ Real.exp (-mu * r) * p0 r x) volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    ((integrableOn_exp_neg_mul_p0 hmu hx).mono_set Ioc_subset_Ioi_self)

/-- Partial-time Laplace integral bound: for `0 < mu`, `0 ≤ t`, and `x ≠ 0`,
`∫_{0}^{t} exp(-mu * r) p₀(r, x) dr ≤ K_μ(x)`. -/
theorem intervalIntegral_exp_neg_mul_p0_le_helmholtzKernel {mu t : ℝ} (hmu : 0 < mu) (ht : 0 ≤ t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    (∫ r in (0 : ℝ)..t, Real.exp (-mu * r) * p0 r x) ≤ helmholtzKernel mu x := by
  rw [intervalIntegral.integral_of_le ht, helmholtzKernel_of_pos hmu]
  refine setIntegral_mono_set (integrableOn_exp_neg_mul_p0 hmu hx) ?_
    Ioc_subset_Ioi_self.eventuallySubset
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  exact mul_nonneg (Real.exp_pos _).le (p0_pos hr x).le

end LargeNormAsymptotics

section ConvolutionAndH2Bridge

variable {d : ℕ}

/-- Spatial convolution `(K_μ ⋆ g)(x) = ∫ z, K_μ(x - z) g(z) dz` against the Helmholtz Green's
function. -/
def helmholtzConv (mu : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, helmholtzKernel mu (x - z) * g z

/-- Defining formula for `helmholtzConv`. -/
theorem helmholtzConv_def (mu : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    helmholtzConv mu g x = ∫ z, helmholtzKernel mu (x - z) * g z := by rfl

private lemma p0_conv_eq_integral_sub (t : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (TauCeti.heatKernel (t / 2) ⋆ g) x = ∫ z, p0 t (x - z) * g z := by
  rw [convolution_def, ← integral_sub_left_eq_self _ volume x]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [p0_def, sub_sub_cancel])

private lemma integrable_exp_neg_mul_p0_mul_prod {mu M : ℝ} (hmu : 0 < mu)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hM : ∀ z, |g z| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (Function.uncurry fun (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) ↦
        Real.exp (-mu * t) * (p0 t (x - z) * g z))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  have hmeas : Measurable (Function.uncurry fun (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) ↦
      Real.exp (-mu * t) * (p0 t (x - z) * g z)) :=
    ((measurable_fst.const_mul (-mu)).exp).mul
      ((measurable_p0_uncurry.comp
        (measurable_fst.prodMk (measurable_const.sub measurable_snd))).mul
          (hg.comp measurable_snd))
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hp0 := (TauCeti.integrable_heatKernel (half_pos ht)).comp_sub_left x
    refine ((hp0.const_mul M).mono' (hp0.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)).const_mul (Real.exp (-mu * t))
    dsimp only [Pi.mul_apply]
    rw [← p0_def, Real.norm_eq_abs, abs_mul, abs_of_pos (p0_pos ht _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM z) (p0_pos ht _).le
  · refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hmu) 0).const_mul M).mono'
      hmeas.norm.aestronglyMeasurable.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    dsimp only [Function.uncurry]
    have hp0 := (TauCeti.integrable_heatKernel (half_pos ht)).comp_sub_left x
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    calc (∫ z, ‖Real.exp (-mu * t) * (p0 t (x - z) * g z)‖)
        ≤ ∫ z, (M * Real.exp (-mu * t)) * p0 t (x - z) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hp0.const_mul _) (Eventually.of_forall fun z ↦ ?_)
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_pos (p0_pos ht _)]
          have hle := mul_le_mul_of_nonneg_left (hM z)
            (mul_nonneg (Real.exp_pos (-mu * t)).le (p0_pos ht (x - z)).le)
          linarith
      _ = M * Real.exp (-mu * t) := by
          rw [integral_const_mul, integral_sub_left_eq_self _ volume x, integral_p0 ht, mul_one]

/-- Integrability of `z ↦ K_μ(x - z) g(z)` for `0 < mu` and measurable bounded `g`. -/
theorem integrable_helmholtzKernel_mul {mu M : ℝ} (hmu : 0 < mu)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hM : ∀ z, |g z| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable fun z ↦ helmholtzKernel mu (x - z) * g z := by
  refine (integrable_exp_neg_mul_p0_mul_prod hmu hg hM x).integral_prod_right.congr
    (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Function.uncurry]; simp_rw [← mul_assoc]
  rw [integral_mul_const, helmholtzKernel_of_pos hmu]

/-- Fubini representation `(K_μ ⋆ g)(x) = ∫_{0}^{∞} exp(-μ t) (∫ z, p₀(t, x - z) g(z) dz) dt`
for `0 < mu` and measurable bounded `g`. -/
theorem helmholtzConv_eq_integral_p0_conv {mu M : ℝ} (hmu : 0 < mu)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hM : ∀ z, |g z| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    helmholtzConv mu g x =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-mu * t) * ∫ z, p0 t (x - z) * g z := by
  have hswap := (integral_integral_swap (integrable_exp_neg_mul_p0_mul_prod hmu hg hM x)).symm
  have hlhs : (∫ z, ∫ t in Set.Ioi (0 : ℝ), Real.exp (-mu * t) * (p0 t (x - z) * g z)) =
      helmholtzConv mu g x := by
    rw [helmholtzConv_def]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only; simp_rw [← mul_assoc]; rw [integral_mul_const, helmholtzKernel_of_pos hmu]
  rw [← hlhs, hswap]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ integral_const_mul _ _

/-- Global continuity of `helmholtzConv mu g` for `0 < mu` and measurable bounded `g`. -/
theorem continuous_helmholtzConv {mu M : ℝ} (hmu : 0 < mu)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hM : ∀ z, |g z| ≤ M) :
    Continuous (helmholtzConv mu g) := by
  have hM' : ∀ z, ‖g z‖ ≤ M := fun z ↦ (Real.norm_eq_abs (g z)).trans_le (hM z)
  have hrep : helmholtzConv mu g = fun x ↦
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-mu * t) * (TauCeti.heatKernel (t / 2) ⋆ g) x := by
    ext x; rw [helmholtzConv_eq_integral_p0_conv hmu hg hM x]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [p0_conv_eq_integral_sub]
  rw [hrep]
  refine MeasureTheory.continuous_of_dominated
    (bound := fun t ↦ M * Real.exp (-mu * t)) (fun x ↦ ?_) (fun x ↦ ?_)
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hmu) 0).const_mul M) ?_
  · refine (integrable_exp_neg_mul_p0_mul_prod hmu hg hM x).integral_prod_left.aestronglyMeasurable
      |>.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Function.uncurry]; rw [integral_const_mul, p0_conv_eq_integral_sub]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (TauCeti.norm_heatKernel_convolution_le (half_pos ht) (Eventually.of_forall hM') x)
      (Real.exp_pos _).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact continuous_const.mul (TauCeti.contDiff_heatKernel_convolution (half_pos ht)
      (Eventually.of_forall hM')).continuous

private lemma helmholtzConv_cpt_eq {mu : ℝ} (hmu : 0 < mu)
    {χ : EuclideanSpace ℝ (Fin d) → ℝ} (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (z : EuclideanSpace ℝ (Fin d)) :
    helmholtzConv mu (fun y ↦ -(1 / 2 : ℝ) * Δ χ y + mu * χ y) z = χ z := by
  let E := EuclideanSpace ℝ (Fin d)
  set ψ : E → ℝ := fun y ↦ -(1 / 2 : ℝ) * Δ χ y + mu * χ y
  obtain ⟨M₀, hM₀⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  obtain ⟨M₂, hM₂⟩ := hχ.continuous_laplacian.bounded_above_of_compact_support hχc.laplacian
  set Mψ := (1 / 2 : ℝ) * M₂ + mu * M₀
  have hψ_meas : Measurable ψ :=
    ((hχ.continuous_laplacian.const_mul _).add (hχ.continuous.const_mul _)).measurable
  have hψ_bd : ∀ y : E, |ψ y| ≤ Mψ := fun y ↦ by
    calc |-(1 / 2 : ℝ) * Δ χ y + mu * χ y|
        ≤ |-(1 / 2 : ℝ) * Δ χ y| + |mu * χ y| := abs_add_le _ _
      _ = (1 / 2 : ℝ) * ‖Δ χ y‖ + mu * ‖χ y‖ := by
          rw [abs_mul, abs_mul, abs_of_pos hmu, ← Real.norm_eq_abs, ← Real.norm_eq_abs]; norm_num
      _ ≤ Mψ := add_le_add (mul_le_mul_of_nonneg_left (hM₂ y) (by positivity))
          (mul_le_mul_of_nonneg_left (hM₀ y) hmu.le)
  set F : ℝ → ℝ := fun t ↦
    if 0 < t then Real.exp (-mu * t) * (TauCeti.heatKernel (t / 2) ⋆ χ) z else χ z
  have hF_cont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, show F 0 = χ z by simp [F]]
    have hhalf : Tendsto (fun t : ℝ ↦ (t / 2, z)) (𝓝[>] 0) (𝓝[>] 0 ×ˢ 𝓝 z) :=
      Tendsto.prodMk (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using ((continuous_id.div_const (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) using half_pos ht))
        tendsto_const_nhds
    have hconv := (TauCeti.tendsto_heatKernel_convolution hχ.continuous.aestronglyMeasurable
      (Eventually.of_forall hM₀) hχ.continuous.continuousAt).comp hhalf
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-mu * t)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous fun t : ℝ ↦ Real.exp (-mu * t) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine (by simpa using hexp.mul hconv :
      Tendsto (fun t : ℝ ↦ Real.exp (-mu * t) * (TauCeti.heatKernel (t / 2) ⋆ χ) z)
        (𝓝[>] 0) (𝓝 (χ z))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); simp [F, ht]
  have hF_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt F (-Real.exp (-mu * t) * ∫ y, p0 t (z - y) * ψ y) t := by
    intro t (ht : 0 < t)
    have hev : F =ᶠ[𝓝 t] fun s ↦ Real.exp (-mu * s) * (TauCeti.heatKernel (s / 2) ⋆ χ) z := by
      filter_upwards [eventually_gt_nhds ht] with s hs; simp [F, hs]
    have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-mu * s)) (-mu * Real.exp (-mu * t)) t :=
      (((hasDerivAt_id' t).const_mul (-mu)).exp).congr_deriv (by ring)
    have hk := TauCeti.hasDerivAt_heatKernel_convolution_of_hasCompactSupport
      hχ hχc (half_pos ht) z
    have hd2 : HasDerivAt (fun s : ℝ ↦ (TauCeti.heatKernel (s / 2) ⋆ χ) z)
        ((1 / 2 : ℝ) * (TauCeti.heatKernel (t / 2) ⋆ Δ χ) z) t := by
      have hd2' := hk.comp t ((hasDerivAt_id' t).div_const 2)
      exact (hd2'.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
        (mul_comm _ _)
    refine ((hd1.mul hd2).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [p0_conv_eq_integral_sub, p0_conv_eq_integral_sub]
    have hi_Δ : Integrable fun y : E ↦ p0 t (z - y) * Δ χ y :=
      (((TauCeti.integrable_heatKernel (half_pos ht)).comp_sub_left z).bdd_mul
        hχ.continuous_laplacian.aestronglyMeasurable (Eventually.of_forall hM₂)).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hi_χ : Integrable fun y : E ↦ p0 t (z - y) * χ y :=
      (((TauCeti.integrable_heatKernel (half_pos ht)).comp_sub_left z).bdd_mul
        hχ.continuous.aestronglyMeasurable (Eventually.of_forall hM₀)).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [show (fun y : E ↦ p0 t (z - y) * ψ y) = fun y ↦
        (-(1 / 2 : ℝ)) * (p0 t (z - y) * Δ χ y) + mu * (p0 t (z - y) * χ y) from
      funext fun y ↦ by dsimp [ψ]; ring,
      integral_add (hi_Δ.const_mul _) (hi_χ.const_mul _), integral_const_mul, integral_const_mul]
    ring
  have hF_int : IntegrableOn
      (fun t : ℝ ↦ -Real.exp (-mu * t) * ∫ y, p0 t (z - y) * ψ y) (Set.Ioi 0) :=
    (integrable_exp_neg_mul_p0_mul_prod hmu hψ_meas hψ_bd z).integral_prod_left.neg.congr
      (Eventually.of_forall fun t ↦ by
        dsimp only [Function.uncurry]; rw [Pi.neg_apply, integral_const_mul]; ring)
  have hF_top : Tendsto F atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (tendsto_const_mul_exp_neg_mul_atTop (c := M₀) hmu))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [F, ht, ↓reduceIte, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [mul_comm (Real.exp (-mu * t))]
    exact mul_le_mul_of_nonneg_right
      (TauCeti.norm_heatKernel_convolution_le (half_pos ht) (Eventually.of_forall hM₀) z)
      (Real.exp_pos _).le
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hF_int hF_top
  rw [show F 0 = χ z by simp [F], zero_sub] at hftc
  rw [helmholtzConv_eq_integral_p0_conv hmu hψ_meas hψ_bd z]
  have hneg : (∫ t in Set.Ioi (0 : ℝ), -Real.exp (-mu * t) * ∫ y, p0 t (z - y) * ψ y) =
      -∫ t in Set.Ioi (0 : ℝ), Real.exp (-mu * t) * ∫ y, p0 t (z - y) * ψ y := by
    simp_rw [neg_mul]; exact integral_neg _
  linarith

private lemma memLp_helmholtzConv_of_compact {mu M R : ℝ} (hmu : 0 < mu)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hM : ∀ z, |g z| ≤ M)
    (hsupp : ∀ z, R < ‖z‖ → g z = 0) :
    Integrable g volume ∧ MemLp (helmholtzConv mu g) 2 volume := by
  let E := EuclideanSpace ℝ (Fin d)
  have hg_L1 : Integrable g volume := by
    have hsub : Function.support g ⊆ Metric.closedBall (0 : E) (max R 0) := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; by_contra hlt
      exact hz (hsupp z ((le_max_left R 0).trans_lt (not_le.mp hlt)))
    refine ((integrableOn_const (s := Metric.closedBall (0 : E) (max R 0)) (C := M)
      (measure_closedBall_lt_top (x := (0 : E)) (r := max R 0)).ne).integrable_indicator
      measurableSet_closedBall).mono' hg.aestronglyMeasurable (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Metric.closedBall (0 : E) (max R 0)
    · rw [Set.indicator_of_mem hz, Real.norm_eq_abs]; exact hM z
    · rw [Set.indicator_of_notMem hz, Function.notMem_support.mp (fun h ↦ hz (hsub h)), norm_zero]
  have hconv_L1 : Integrable (helmholtzConv mu g) volume := by
    have hmeas : Measurable (Function.uncurry fun (z x : E) ↦
        helmholtzKernel mu (x - z) * g z) :=
      ((measurable_helmholtzKernel mu).comp (measurable_snd.sub measurable_fst)).mul
        (hg.comp measurable_fst)
    refine ((integrable_prod_iff (μ := volume) (ν := volume) hmeas.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun z ↦ ((integrable_helmholtzKernel hmu).comp_sub_right z
        |>.mul_const (g z)), ?_⟩).integral_prod_right
    refine (hg_L1.norm.const_mul mu⁻¹).mono'
      hmeas.norm.aestronglyMeasurable.integral_prod_right' (Eventually.of_forall fun z ↦ ?_)
    dsimp only [Function.uncurry]; rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have heq : (∫ x : E, ‖helmholtzKernel mu (x - z) * g z‖) =
        (∫ x : E, helmholtzKernel mu (x - z)) * ‖g z‖ := by
      simp_rw [norm_mul, Real.norm_of_nonneg (helmholtzKernel_nonneg mu _)]
      exact integral_mul_const _ _
    rw [heq, integral_sub_right_eq_self _ z, integral_helmholtzKernel hmu]
  have hbd : ∀ x : E, ‖helmholtzConv mu g x‖ ≤ mu⁻¹ * M := fun x ↦ by
    rw [helmholtzConv_def]
    calc ‖∫ z : E, helmholtzKernel mu (x - z) * g z‖
        ≤ ∫ z : E, ‖helmholtzKernel mu (x - z) * g z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z : E, helmholtzKernel mu (x - z) * M := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (((integrable_helmholtzKernel hmu).comp_sub_left x).mul_const M)
            (Eventually.of_forall fun z ↦ ?_)
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (helmholtzKernel_nonneg mu _)]
          exact mul_le_mul_of_nonneg_left (hM z) (helmholtzKernel_nonneg mu _)
      _ = mu⁻¹ * M := by
          rw [integral_mul_const, integral_sub_left_eq_self _ volume x,
            integral_helmholtzKernel hmu]
  refine ⟨hg_L1, (memLp_two_iff_integrable_sq
    (continuous_helmholtzConv hmu hg hM).aestronglyMeasurable).mpr ?_⟩
  refine (hconv_L1.norm.const_mul (mu⁻¹ * M)).mono'
    ((continuous_helmholtzConv hmu hg hM).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.norm_eq_abs, sq]
  exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)

/-- Identification of the `TauCeti.LaplacianH2Space` resolvent `(-Δ + 2μ)⁻¹ (2g)` with
`helmholtzConv mu g` almost everywhere for measurable bounded compactly supported `g`. -/
theorem toL2CLM_ae_eq_helmholtzConv_of_negLaplacianAddConstCLM {mu M R : ℝ} (hmu : 0 < mu)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hM : ∀ z, |g z| ≤ M)
    (hsupp : ∀ z, R < ‖z‖ → g z = 0)
    {u : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d))}
    {g_L2 : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      ((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) : Set _))}
    (hg_ae : (g_L2 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] g)
    (hu : TauCeti.LaplacianH2Space.negLaplacianAddConstCLM (2 * mu) u = (2 : ℝ) • g_L2) :
    (TauCeti.LaplacianH2Space.toL2CLM u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      helmholtzConv mu g := by
  let E := EuclideanSpace ℝ (Fin d)
  have hvol : (volume : Measure E).restrict ((⊤ : TopologicalSpace.Opens E) : Set E) = volume := by
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  have ae_top : ∀ {f₁ f₂ : E → ℝ},
      f₁ =ᵐ[(volume : Measure E).restrict ((⊤ : TopologicalSpace.Opens E) : Set E)] f₂ →
      f₁ =ᵐ[volume] f₂ := fun h ↦ by rwa [hvol] at h
  have memLp_top : ∀ v : Lp ℝ 2
      ((volume : Measure E).restrict ((⊤ : TopologicalSpace.Opens E) : Set E)),
      MemLp (v : E → ℝ) 2 volume := fun v ↦
    (Lp.memLp (TauCeti.castLpₗᵢ (𝕜 := ℝ) hvol v)).ae_eq
      (Eventually.of_forall fun x ↦ TauCeti.coeFn_castLpₗᵢ hvol v x)
  obtain ⟨hg_L1, hconv_L2⟩ := memLp_helmholtzConv_of_compact hmu hg hM hsupp
  let u_vol : Lp ℝ 2 volume :=
    TauCeti.castLpₗᵢ (𝕜 := ℝ) hvol (TauCeti.LaplacianH2Space.toL2CLM u)
  let w_vol : Lp ℝ 2 volume := hconv_L2.toLp (helmholtzConv mu g)
  let diff_L2 : Lp ℝ 2 volume := u_vol - w_vol
  have horth_cpt : ∀ ψ : 𝓢(E, ℝ), HasCompactSupport (ψ : E → ℝ) →
      ∫ x : E, ((-Δ ψ + (2 * mu) • ψ : 𝓢(E, ℝ)) : E → ℝ) x * diff_L2 x = 0 := by
    intro ψ hψc
    have hψ_smooth : ContDiff ℝ 2 (ψ : E → ℝ) := (ψ.smooth ⊤).of_le (by norm_num)
    have hpt_op : ∀ x : E, ((-Δ ψ + (2 * mu) • ψ : 𝓢(E, ℝ)) : E → ℝ) x =
        2 * (-(1 / 2 : ℝ) * Δ (ψ : E → ℝ) x + mu * ψ x) := fun x ↦ by
      simp only [add_apply, neg_apply, smul_apply, SchwartzMap.laplacian_apply, smul_eq_mul]; ring
    set χ : E → ℝ := ((-Δ ψ + (2 * mu) • ψ : 𝓢(E, ℝ)) : E → ℝ)
    have hχc : HasCompactSupport χ := by
      refine HasCompactSupport.of_support_subset_isCompact hψc fun x hx ↦ ?_
      by_contra hnot
      have hfd : fderiv ℝ (ψ : E → ℝ) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
        rw [(Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(tsupport (ψ : E → ℝ))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hy,
            fun _ hz ↦ image_eq_zero_of_notMem_tsupport hz⟩).fderiv_eq]; simp
      have hΔ0 : Δ (ψ : E → ℝ) x = 0 := by
        rw [TauCeti.laplacian_eq_traceL, hfd.fderiv_eq]; simp
      exact hx (by
        rw [show χ x = _ from hpt_op x, hΔ0, image_eq_zero_of_notMem_tsupport hnot]; ring)
    obtain ⟨Cχ, hCχ⟩ :=
      (-Δ ψ + (2 * mu) • ψ : 𝓢(E, ℝ)).continuous.bounded_above_of_compact_support hχc
    have hlhs : (∫ x : E, χ x * u_vol x) = 2 * ∫ z : E, ψ z * g z := by
      have hΔeq : Δ (ψ : E → ℝ) = ((Δ ψ : 𝓢(E, ℝ)) : E → ℝ) :=
        funext fun x ↦ (SchwartzMap.laplacian_apply ψ x).symm
      have hi1 : Integrable (fun x : E ↦
          (2 * mu) * (ψ x * TauCeti.LaplacianH2Space.toL2CLM u x)) volume :=
        ((ψ.memLp 2 volume).integrable_mul (memLp_top _)).const_mul _
      have hi2 : Integrable (fun x : E ↦
          Δ (ψ : E → ℝ) x * TauCeti.LaplacianH2Space.toL2CLM u x) volume :=
        (hΔeq ▸ (Δ ψ : 𝓢(E, ℝ)).memLp 2 volume).integrable_mul (memLp_top _)
      have hi3 : Integrable (fun x : E ↦
          ψ x * TauCeti.LaplacianH2Space.laplacianCLM u x) volume :=
        (ψ.memLp 2 volume).integrable_mul (memLp_top _)
      have hexp : (∫ x : E, χ x * u_vol x) = ∫ x : E,
          (2 * mu) * (ψ x * TauCeti.LaplacianH2Space.toL2CLM u x) -
            Δ (ψ : E → ℝ) x * TauCeti.LaplacianH2Space.toL2CLM u x :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [TauCeti.coeFn_castLpₗᵢ hvol, show χ x = _ from hpt_op x]; ring)
      rw [hexp, integral_sub hi1 hi2, integral_const_mul,
        TauCeti.LaplacianH2Space.integral_schwartz_laplacian_mul_eq u ψ,
        ← integral_const_mul, ← integral_sub hi1 hi3]
      have hcongr : (∫ x : E, (2 * mu) * (ψ x * TauCeti.LaplacianH2Space.toL2CLM u x) -
            ψ x * TauCeti.LaplacianH2Space.laplacianCLM u x) = ∫ z : E, 2 * (ψ z * g z) := by
        have h1 := congrArg (fun w : Lp ℝ 2 _ ↦ (w : E → ℝ)) hu
        rw [TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply] at h1
        refine integral_congr_ae ?_
        filter_upwards [ae_top (Lp.coeFn_add (-TauCeti.LaplacianH2Space.laplacianCLM u)
            ((2 * mu) • TauCeti.LaplacianH2Space.toL2CLM u)),
          ae_top (Lp.coeFn_neg (TauCeti.LaplacianH2Space.laplacianCLM u)),
          ae_top (Lp.coeFn_smul (2 * mu) (TauCeti.LaplacianH2Space.toL2CLM u)),
          ae_top (Lp.coeFn_smul (2 : ℝ) g_L2), hg_ae] with z ha hn hs1 hs2 hxg
        have hpt := congrFun h1 z
        simp only [ha, hn, hs1, hs2, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hpt
        rw [hxg] at hpt; linear_combination ψ z * hpt
      rw [hcongr, integral_const_mul]
    have hrhs : (∫ x : E, χ x * w_vol x) = 2 * ∫ z : E, ψ z * g z := by
      have hw_eq : (∫ x : E, χ x * w_vol x) = ∫ x : E, χ x * helmholtzConv mu g x :=
        integral_congr_ae (hconv_L2.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
      have hmeas : Measurable (Function.uncurry fun (z x : E) ↦
          χ x * (helmholtzKernel mu (x - z) * g z)) :=
        ((-Δ ψ + (2 * mu) • ψ : 𝓢(E, ℝ)).continuous.measurable.comp measurable_snd).mul
          (((measurable_helmholtzKernel mu).comp (measurable_snd.sub measurable_fst)).mul
            (hg.comp measurable_fst))
      have hprod : Integrable (Function.uncurry fun (z x : E) ↦
          χ x * (helmholtzKernel mu (x - z) * g z)) (volume.prod volume) := by
        rw [integrable_prod_iff hmeas.aestronglyMeasurable]
        refine ⟨Eventually.of_forall fun z ↦ ?_, (hg_L1.norm.const_mul (Cχ * mu⁻¹)).mono'
          hmeas.norm.aestronglyMeasurable.integral_prod_right' (Eventually.of_forall fun z ↦ ?_)⟩
        · have hk := (integrable_helmholtzKernel hmu).comp_sub_right z
          refine (hk.const_mul (Cχ * ‖g z‖)).mono'
            ((-Δ ψ + (2 * mu) • ψ : 𝓢(E, ℝ)).continuous.aestronglyMeasurable.mul
              (hk.aestronglyMeasurable.mul (aestronglyMeasurable_const (b := g z))))
            (Eventually.of_forall fun x ↦ ?_)
          dsimp only [Function.uncurry]
          rw [norm_mul, norm_mul, Real.norm_of_nonneg (helmholtzKernel_nonneg mu _)]
          exact (mul_le_mul_of_nonneg_right (hCχ x)
            (mul_nonneg (helmholtzKernel_nonneg mu _) (norm_nonneg _))).trans_eq (by ring)
        · dsimp only [Function.uncurry]
          have hk := (integrable_helmholtzKernel hmu).comp_sub_right z
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          calc (∫ x : E, ‖χ x * (helmholtzKernel mu (x - z) * g z)‖)
              ≤ ∫ x : E, (Cχ * ‖g z‖) * helmholtzKernel mu (x - z) := by
                refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
                  (hk.const_mul _) (Eventually.of_forall fun x ↦ ?_)
                dsimp only
                rw [norm_mul, norm_mul, Real.norm_of_nonneg (helmholtzKernel_nonneg mu _)]
                exact (mul_le_mul_of_nonneg_right (hCχ x)
                  (mul_nonneg (helmholtzKernel_nonneg mu _) (norm_nonneg _))).trans_eq (by ring)
            _ = Cχ * mu⁻¹ * ‖g z‖ := by
                rw [integral_const_mul, integral_sub_right_eq_self _ z,
                  integral_helmholtzKernel hmu]; ring
      have h1 : (∫ x : E, χ x * helmholtzConv mu g x) =
          ∫ x : E, ∫ z : E, χ x * (helmholtzKernel mu (x - z) * g z) :=
        integral_congr_ae (Eventually.of_forall fun x ↦ by
          dsimp only; rw [helmholtzConv_def, integral_const_mul])
      rw [hw_eq, h1, (integral_integral_swap hprod).symm, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [show (fun x : E ↦ χ x * (helmholtzKernel mu (x - z) * g z)) = fun x ↦
          (2 * g z) * (helmholtzKernel mu (z - x) *
            (-(1 / 2 : ℝ) * Δ (ψ : E → ℝ) x + mu * ψ x)) from funext fun x ↦ by
          rw [← helmholtzKernel_neg mu (x - z), neg_sub, show χ x = _ from hpt_op x]; ring,
        integral_const_mul, ← helmholtzConv_def, helmholtzConv_cpt_eq hmu hψ_smooth hψc z]
      ring
    have hsub_ae : (fun x : E ↦ χ x * diff_L2 x) =ᵐ[volume]
        fun x ↦ χ x * u_vol x - χ x * w_vol x := by
      filter_upwards [Lp.coeFn_sub u_vol w_vol] with x hx
      change χ x * (u_vol - w_vol : Lp ℝ 2 volume) x = _; rw [hx, Pi.sub_apply, mul_sub]
    have hi_u : Integrable (fun x : E ↦ χ x * u_vol x) volume :=
      ((-Δ ψ + (2 * mu) • ψ : 𝓢(E, ℝ)).memLp 2 volume).integrable_mul (Lp.memLp u_vol)
    have hi_w : Integrable (fun x : E ↦ χ x * w_vol x) volume :=
      ((-Δ ψ + (2 * mu) • ψ : 𝓢(E, ℝ)).memLp 2 volume).integrable_mul (Lp.memLp w_vol)
    rw [integral_congr_ae hsub_ae, integral_sub hi_u hi_w, hlhs, hrhs, sub_self]
  have horth_schwartz : ∀ ψ : 𝓢(E, ℝ),
      ∫ x : E, ((-Δ ψ + (2 * mu) • ψ : 𝓢(E, ℝ)) : E → ℝ) x * diff_L2 x = 0 := by
    have hΔc : Continuous fun ψ : 𝓢(E, ℝ) ↦ Δ ψ := by
      rw [show (fun ψ : 𝓢(E, ℝ) ↦ Δ ψ) = ⇑(LineDeriv.laplacianCLM ℝ E 𝓢(E, ℝ)) from
        funext fun ψ ↦ (SchwartzMap.laplacianCLM_eq (𝕜 := ℝ) ψ).symm]
      exact (LineDeriv.laplacianCLM ℝ E 𝓢(E, ℝ)).continuous
    have hcont_L : Continuous fun ψ : 𝓢(E, ℝ) ↦
        ∫ x : E, ((-Δ ψ + (2 * mu) • ψ : 𝓢(E, ℝ)) : E → ℝ) x * diff_L2 x := by
      rw [show (fun ψ : 𝓢(E, ℝ) ↦
            ∫ x : E, ((-Δ ψ + (2 * mu) • ψ : 𝓢(E, ℝ)) : E → ℝ) x * diff_L2 x) =
          fun ψ : 𝓢(E, ℝ) ↦
            ⟪SchwartzMap.toLpCLM ℝ ℝ 2 volume (-Δ ψ + (2 * mu) • ψ), diff_L2⟫_ℝ from
        funext fun ψ ↦ by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [(-Δ ψ + (2 * mu) • ψ : 𝓢(E, ℝ)).coeFn_toLp 2 volume] with x hx
          rw [SchwartzMap.toLpCLM_apply, hx, RCLike.inner_apply, conj_trivial, mul_comm]]
      exact continuous_inner.comp (((SchwartzMap.toLpCLM ℝ ℝ 2 volume).continuous.comp
        (hΔc.neg.add (continuous_const_smul (2 * mu)))).prodMk continuous_const)
    exact (SchwartzMap.dense_hasCompactSupport (E := E) (F := ℝ)).induction
      horth_cpt (isClosed_eq hcont_L continuous_const)
  have hdiff_zero : (diff_L2 : E → ℝ) =ᵐ[volume] 0 := by
    refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp diff_L2).locallyIntegrable one_le_two)
      (locallyIntegrable_const 0) fun χ hχ hχc ↦ ?_
    let fS : 𝓢(E, ℝ) := hχc.toSchwartzMap hχ
    have h0 := horth_schwartz (SchwartzMap.laplacianResolvent (2 * mu) fS)
    rw [SchwartzMap.neg_laplacian_laplacianResolvent_add_smul (c := 2 * mu) (by positivity) fS]
      at h0
    simpa [smul_eq_mul, fS] using h0
  filter_upwards [hdiff_zero, Lp.coeFn_sub u_vol w_vol, hconv_L2.coeFn_toLp] with x hx1 hx2 hx3
  have hsub0 : (u_vol - w_vol : Lp ℝ 2 volume) x = 0 := hx1
  rw [hx2, Pi.sub_apply, sub_eq_zero, TauCeti.coeFn_castLpₗᵢ hvol, hx3] at hsub0
  exact hsub0

/-- Parabolic-resolvent form of `toL2CLM_ae_eq_helmholtzConv_of_negLaplacianAddConstCLM`: if
`u ∈ LaplacianH2Space` solves `(1/2) Δu - μ u = -g_L2` for measurable bounded compactly supported
`g`, then `u = K_μ ⋆ g` almost everywhere. -/
theorem toL2CLM_ae_eq_helmholtzConv {mu M R : ℝ} (hmu : 0 < mu)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hM : ∀ z, |g z| ≤ M)
    (hsupp : ∀ z, R < ‖z‖ → g z = 0)
    {u : TauCeti.LaplacianH2Space (EuclideanSpace ℝ (Fin d))}
    {g_L2 : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      ((⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) : Set _))}
    (hg_ae : (g_L2 : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] g)
    (hu : (1 / 2 : ℝ) • TauCeti.LaplacianH2Space.laplacianCLM u -
      mu • TauCeti.LaplacianH2Space.toL2CLM u = -g_L2) :
    (TauCeti.LaplacianH2Space.toL2CLM u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      helmholtzConv mu g := by
  refine toL2CLM_ae_eq_helmholtzConv_of_negLaplacianAddConstCLM hmu hg hM hsupp hg_ae ?_
  rw [TauCeti.LaplacianH2Space.negLaplacianAddConstCLM_apply]
  have h2 := congrArg ((-2 : ℝ) • ·) hu
  simp only [smul_sub, smul_smul, smul_neg] at h2; norm_num at h2; exact h2

end ConvolutionAndH2Bridge

end Papers.arxiv_2106_13307
