module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beenu Thomas, Chacko V M, "On a generalized
   Birnbaum Saunders Distribution", arXiv:2109.00880, https://arxiv.org/abs/2109.00880. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw

import Mathlib.Analysis.SpecialFunctions.Artanh
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Univariate $\nu$-Birnbaum–Saunders Distribution

Formalization under standard Lean axioms of Sections 2.1 and 3 of Beenu Thomas and Chacko V. M.,
*On a generalized Birnbaum Saunders Distribution* (`arXiv:2109.00880v1`, lines 109–256), covering
the univariate $\nu$-Birnbaum–Saunders forward/inverse diffeomorphism on $(0, \infty)$, canonical
probability measure, CDF, PDF, classical $\nu = 1/2$ specialization, strict unimodality on
$(0, \infty)$ for $0 < \nu \le 1$, moment transformation and finite real-order moments, reciprocal
invariance, and maximum likelihood score equations with closed-form $\alpha$-estimator.

## Main declarations

- Transforms: `xiNu`, `nuBSTransform`, `nuBSInvTransform`, `nuBSTransform_nuBSInvTransform`,
  `nuBSInvTransform_nuBSTransform`, `hasDerivAt_nuBSTransform`.
- Laws & densities: `nuBSMeasure`, `nuBSPDFReal`, `nuBSPDF`, `cdf_nuBSMeasure_eq`,
  `nuBSMeasure_eq_withDensity`, `bsMeasure`, `bsPDFReal`, `unimodal_nuBSPDFReal`,
  `existsUnique_mode_nuBSPDFReal`.
- Moments & reciprocal law: `nuBSMomentTransform`, `map_nuBSMomentTransform_nuBSMeasure`,
  `nuBSMomentTransform_quadratic_eq_zero`, `integrable_rpow_nuBSMeasure`,
  `integral_div_rpow_two_mul_nuBSMeasure`, `map_inv_nuBSMeasure`, `HasLaw.inv_nuBSMeasure`.
- Estimation: `nuBSLikelihood`, `nuBSLogLikelihood`, `nuBSMLEAlpha`,
  `hasDerivAt_nuBSLogLikelihood_alpha`, `hasDerivAt_nuBSLogLikelihood_beta`,
  `hasDerivAt_nuBSLogLikelihood_nu`, `nuBSLogLikelihood_lt_at_nuBSMLEAlpha`.

## Source correspondence

- `main.tex` (`arXiv:2109.00880v1`):
  - Section 2.1, lines 110–126: `bsMeasure`, `bsPDFReal`, `cdf_bsMeasure`, `bsPDFReal_of_pos`.
  - Section 3, lines 172–193, Equations `\label{1}` and `\label{2}`: `xiNu`, `nuBSTransform`,
    `nuBSInvTransform`, `nuBSMeasure`, `cdf_nuBSMeasure_of_pos`, `nuBSPDFReal`,
    `nuBSMeasure_eq_withDensity`, `unimodal_nuBSPDFReal`.
  - Section 3.1, lines 194–200: `nuBSMomentTransform`, `nuBSMomentTransform_sq`,
    `four_mul_nuBSMomentTransform_sq_add_two`, `nuBSMomentTransform_quadratic_eq_zero`.
  - Section 3.2, Theorem 1, lines 202–218: `map_inv_nuBSMeasure`, `HasLaw.inv_nuBSMeasure`,
    `nuBSPDFReal_inv_mul_jac`.
  - Section 3.3.1, lines 223–255: `nuBSLikelihood`, `nuBSLogLikelihood`, `nuBSMLEAlpha`,
    `hasDerivAt_nuBSLogLikelihood_alpha`, `hasDerivAt_nuBSLogLikelihood_beta`,
    `hasDerivAt_nuBSLogLikelihood_nu`.

## Formalization Notes

Four discrepancies in Sections 3, 3.1, 3.2, and 3.3.1 of `arXiv:2109.00880v1` are repaired and
accompanied by concrete counterexamples under $\alpha > 0$, $\beta > 0$, $0 < \nu < 1$, $t_i > 0$:

1. **Equation (2) exponent grouping (lines 189–190)**: places the Jacobian factor inside `e^{...}`
   rather than outside (cf. lines 212, 228, 317); witnessed in `eq2_literal_ne_deriv_cdf`.
2. **Section 3.1 squared transformation sign (lines 197–198)**: writes $-(T/\beta)^{-2\nu}$ instead
   of $+(T/\beta)^{-2\nu}$ (cf. lines 198–199); witnessed in
   `nuBSMomentTransform_sq_paper_minus_false`.
3. **Theorem 1 reciprocal exponent parameter (line 204)**: states parameter $\nu^{-1}$ instead of
   $\nu$ (`map_inv_nuBSMeasure`); witnessed in `map_inv_nuBSMeasure_ne_inv_nu`.
4. **Section 3.3.1 $\beta$-score equation (line 247)**: flips signs on the first two terms and
   writes $(\nu + 1)$ instead of $(\nu - 1)$ on the second numerator term
   (`hasDerivAt_nuBSLogLikelihood_beta`); witnessed in `beta_score_paper_line247_false`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2109_00880

/-! ### 1. Univariate $\nu$-BS forward and inverse diffeomorphisms -/

private lemma rpow_neg_div_eq {t β : ℝ} (ht : 0 < t) (hβ : 0 < β) (c : ℝ) :
    (t / β) ^ (-c) = (β / t) ^ c := by
  rw [Real.rpow_neg (div_pos ht hβ).le, ← Real.inv_rpow (div_pos ht hβ).le, inv_div]

/-- Auxiliary power-difference kernel $\xi_\nu(u) = u^\nu - u^{-\nu}$ on $(0, \infty)$. -/
def xiNu (u ν : ℝ) : ℝ := u ^ ν - u ^ (-ν)

/-- Definitional expansion of `xiNu`. -/
theorem xiNu_def (u ν : ℝ) : xiNu u ν = u ^ ν - u ^ (-ν) := by rfl

@[simp]
theorem xiNu_one (ν : ℝ) : xiNu 1 ν = 0 := by simp [xiNu]

/-- Reciprocal antisymmetry $\xi_\nu(u^{-1}) = -\xi_\nu(u)$ for $u \ge 0$. -/
theorem xiNu_inv {u : ℝ} (hu : 0 ≤ u) (ν : ℝ) : xiNu u⁻¹ ν = -xiNu u ν := by
  rw [xiNu, xiNu, Real.rpow_neg (inv_nonneg.mpr hu), Real.inv_rpow hu, inv_inv,
    ← Real.rpow_neg hu]; ring

/-- Quotient identity $\xi_\nu(t / \beta) = (t / \beta)^\nu - (\beta / t)^\nu$ for
$t, \beta > 0$. -/
theorem xiNu_div_eq {t β : ℝ} (ht : 0 < t) (hβ : 0 < β) (ν : ℝ) :
    xiNu (t / β) ν = (t / β) ^ ν - (β / t) ^ ν := by
  rw [xiNu, rpow_neg_div_eq ht hβ]

/-- Hyperbolic-sine representation $\xi_\nu(u) = 2 \sinh(\nu \log u)$ for $u > 0$. -/
theorem xiNu_eq_two_mul_sinh_mul_log {u : ℝ} (hu : 0 < u) (ν : ℝ) :
    xiNu u ν = 2 * Real.sinh (ν * Real.log u) := by
  rw [xiNu, Real.sinh_eq, Real.rpow_def_of_pos hu, Real.rpow_def_of_pos hu]; ring_nf

/-- Standardized univariate $\nu$-Birnbaum–Saunders forward transformation
$t \mapsto ((t / \beta)^\nu - (\beta / t)^\nu) / \alpha$. -/
def nuBSTransform (α β ν t : ℝ) : ℝ := ((t / β) ^ ν - (β / t) ^ ν) / α

/-- Definitional expansion of `nuBSTransform`. -/
theorem nuBSTransform_def (α β ν t : ℝ) :
    nuBSTransform α β ν t = ((t / β) ^ ν - (β / t) ^ ν) / α := by rfl

@[fun_prop]
theorem measurable_nuBSTransform (α β ν : ℝ) : Measurable (nuBSTransform α β ν) := by
  unfold nuBSTransform; fun_prop

/-- Agreement of `nuBSTransform` with $\xi_\nu(t / \beta) / \alpha$ for $t, \beta > 0$. -/
theorem nuBSTransform_eq_xiNu {α β ν t : ℝ} (ht : 0 < t) (hβ : 0 < β) :
    nuBSTransform α β ν t = xiNu (t / β) ν / α := by rw [nuBSTransform, xiNu_div_eq ht hβ]

/-- Negative-exponent power form of `nuBSTransform` for $t, \beta > 0$. -/
theorem nuBSTransform_eq_rpow_neg {α β ν t : ℝ} (ht : 0 < t) (hβ : 0 < β) :
    nuBSTransform α β ν t = ((t / β) ^ ν - (t / β) ^ (-ν)) / α := by
  rw [nuBSTransform_eq_xiNu ht hβ, xiNu]

/-- Hyperbolic-sine representation of `nuBSTransform` for $t, \beta > 0$. -/
theorem nuBSTransform_eq_sinh {α β ν t : ℝ} (ht : 0 < t) (hβ : 0 < β) :
    nuBSTransform α β ν t = 2 * Real.sinh (ν * Real.log (t / β)) / α := by
  rw [nuBSTransform_eq_xiNu ht hβ, xiNu_eq_two_mul_sinh_mul_log (div_pos ht hβ)]

@[simp]
theorem nuBSTransform_self {α β ν : ℝ} (hβ : 0 < β) : nuBSTransform α β ν β = 0 := by
  simp [nuBSTransform, div_self hβ.ne']

/-- Exact reciprocal antisymmetry of `nuBSTransform`. -/
@[simp]
theorem nuBSTransform_inv (α β ν t : ℝ) :
    nuBSTransform α β ν t⁻¹ = -nuBSTransform α β⁻¹ ν t := by
  have h1 : t⁻¹ / β = β⁻¹ / t := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm]
  have h2 : β / t⁻¹ = t / β⁻¹ := by rw [div_inv_eq_mul, div_inv_eq_mul, mul_comm]
  rw [nuBSTransform, nuBSTransform, h1, h2]; ring

/-- Inverse univariate $\nu$-Birnbaum–Saunders transformation
$z \mapsto \beta (\alpha z / 2 + \sqrt{(\alpha z / 2)^2 + 1})^{1 / \nu}$ mapping $\mathbb{R}$ onto
$(0, \infty)$. -/
def nuBSInvTransform (α β ν z : ℝ) : ℝ :=
  β * (α * z / 2 + Real.sqrt ((α * z / 2) ^ 2 + 1)) ^ (1 / ν)

/-- Definitional expansion of `nuBSInvTransform`. -/
theorem nuBSInvTransform_def (α β ν z : ℝ) :
    nuBSInvTransform α β ν z =
      β * (α * z / 2 + Real.sqrt ((α * z / 2) ^ 2 + 1)) ^ (1 / ν) := by rfl

/-- Exact exponential-`arsinh` representation of `nuBSInvTransform`, valid for all real parameters
and arguments. -/
theorem nuBSInvTransform_eq_exp_arsinh (α β ν z : ℝ) :
    nuBSInvTransform α β ν z = β * Real.exp (Real.arsinh (α * z / 2) / ν) := by
  rw [nuBSInvTransform, add_comm ((α * z / 2) ^ 2) 1, ← Real.exp_arsinh (α * z / 2),
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_one_div]

@[simp]
theorem nuBSInvTransform_zero (α β ν : ℝ) : nuBSInvTransform α β ν 0 = β := by
  simp [nuBSInvTransform_eq_exp_arsinh]

@[fun_prop]
theorem continuous_nuBSInvTransform (α β ν : ℝ) : Continuous (nuBSInvTransform α β ν) := by
  have h : nuBSInvTransform α β ν = fun z ↦ β * Real.exp (Real.arsinh (α * z / 2) / ν) :=
    funext (nuBSInvTransform_eq_exp_arsinh α β ν)
  exact h ▸ continuous_const.mul (Real.continuous_exp.comp
    ((Real.continuous_arsinh.comp ((continuous_const.mul continuous_id).div_const 2)).div_const ν))

@[fun_prop]
theorem measurable_nuBSInvTransform (α β ν : ℝ) : Measurable (nuBSInvTransform α β ν) :=
  (continuous_nuBSInvTransform α β ν).measurable

/-- `nuBSInvTransform α β ν` takes strictly positive values whenever $\beta > 0$. -/
theorem nuBSInvTransform_pos {α β ν : ℝ} (hβ : 0 < β) (z : ℝ) :
    0 < nuBSInvTransform α β ν z := by
  rw [nuBSInvTransform_eq_exp_arsinh]; exact mul_pos hβ (Real.exp_pos _)

/-- Reciprocal reflection identity for `nuBSInvTransform`. -/
@[simp]
theorem nuBSInvTransform_neg (α β ν z : ℝ) :
    nuBSInvTransform α β ν (-z) = (nuBSInvTransform α β⁻¹ ν z)⁻¹ := by
  rw [nuBSInvTransform_eq_exp_arsinh, nuBSInvTransform_eq_exp_arsinh, mul_neg, neg_div,
    Real.arsinh_neg, neg_div, Real.exp_neg, mul_inv, inv_inv]

/-- Right-inverse identity `nuBSTransform α β ν (nuBSInvTransform α β ν z) = z`. -/
@[simp]
theorem nuBSTransform_nuBSInvTransform {α β ν : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν)
    (z : ℝ) : nuBSTransform α β ν (nuBSInvTransform α β ν z) = z := by
  rw [nuBSTransform_eq_sinh (nuBSInvTransform_pos hβ z) hβ, nuBSInvTransform_eq_exp_arsinh,
    mul_div_cancel_left₀ _ hβ.ne', Real.log_exp, mul_div_cancel₀ _ hν.ne', Real.sinh_arsinh]
  field_simp [hα.ne']

/-- Left-inverse identity `nuBSInvTransform α β ν (nuBSTransform α β ν t) = t` on $(0, \infty)$. -/
@[simp]
theorem nuBSInvTransform_nuBSTransform {α β ν t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν)
    (ht : 0 < t) : nuBSInvTransform α β ν (nuBSTransform α β ν t) = t := by
  rw [nuBSInvTransform_eq_exp_arsinh, nuBSTransform_eq_sinh ht hβ]
  have harg : α * (2 * Real.sinh (ν * Real.log (t / β)) / α) / 2 =
      Real.sinh (ν * Real.log (t / β)) := by field_simp [hα.ne']
  rw [harg, Real.arsinh_sinh, mul_div_cancel_left₀ _ hν.ne', Real.exp_log (div_pos ht hβ),
    mul_div_cancel₀ _ hβ.ne']

/-- `nuBSInvTransform α β ν` is strictly increasing on $\mathbb{R}$ for $\alpha, \beta, \nu > 0$. -/
theorem strictMono_nuBSInvTransform {α β ν : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) :
    StrictMono (nuBSInvTransform α β ν) := fun _ _ hz ↦ by
  rw [nuBSInvTransform_eq_exp_arsinh, nuBSInvTransform_eq_exp_arsinh]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right
    (Real.arsinh_lt_arsinh.mpr (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hz hα)
      zero_lt_two)) hν)) hβ

/-- `nuBSTransform α β ν` is strictly increasing on $(0, \infty)$ for $\alpha, \beta, \nu > 0$. -/
theorem strictMonoOn_nuBSTransform {α β ν : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) :
    StrictMonoOn (nuBSTransform α β ν) (Ioi 0) := fun _ ht₁ _ ht₂ ht ↦ by
  rw [nuBSTransform_eq_sinh ht₁ hβ, nuBSTransform_eq_sinh ht₂ hβ]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr
    (mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos ht₁ hβ) (div_lt_div_of_pos_right ht hβ))
      hν)) zero_lt_two) hα

/-- Closed-form derivative of `nuBSTransform α β ν` on $(0, \infty)$. -/
theorem hasDerivAt_nuBSTransform {α β ν t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    HasDerivAt (nuBSTransform α β ν)
      ((ν / (α * β)) * ((t / β) ^ (ν - 1) + (β / t) ^ (ν + 1))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s / β) (1 / β) t := by
    simpa [one_div] using (hasDerivAt_id' t).div_const β
  have h1 := hlin.rpow_const (p := ν) (Or.inl (div_pos ht hβ).ne')
  have h2_neg := hlin.rpow_const (p := -ν) (Or.inl (div_pos ht hβ).ne')
  have h2 : HasDerivAt (fun s : ℝ ↦ (β / s) ^ ν) (-(ν / β) * (β / t) ^ (ν + 1)) t := by
    have heq : (fun s : ℝ ↦ (s / β) ^ (-ν)) =ᶠ[𝓝 t] fun s : ℝ ↦ (β / s) ^ ν := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      rw [Real.rpow_neg (div_pos hs hβ).le, ← Real.inv_rpow (div_pos hs hβ).le, inv_div]
    refine (h2_neg.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    have hpow : (t / β) ^ (-ν - 1) = (β / t) ^ (ν + 1) := by
      rw [show -ν - 1 = -(ν + 1) by ring, Real.rpow_neg (div_pos ht hβ).le,
        ← Real.inv_rpow (div_pos ht hβ).le, inv_div]
    rw [hpow]; ring
  convert (h1.sub h2).div_const α using 1
  · ext s; rfl
  · ring

/-- Negative-exponent power form of `HasDerivAt (nuBSTransform α β ν)` on $(0, \infty)$. -/
theorem hasDerivAt_nuBSTransform_rpow_neg {α β ν t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    HasDerivAt (nuBSTransform α β ν)
      ((ν / (α * β)) * ((t / β) ^ (ν - 1) + (t / β) ^ (-(ν + 1)))) t := by
  rw [rpow_neg_div_eq ht hβ (ν + 1)]
  exact hasDerivAt_nuBSTransform hβ ht

private lemma nuBSTransform_deriv_pos {α β ν t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν)
    (ht : 0 < t) :
    0 < (ν / (α * β)) * ((t / β) ^ (ν - 1) + (β / t) ^ (ν + 1)) := by
  have := Real.rpow_pos_of_pos (div_pos ht hβ) (ν - 1)
  have := Real.rpow_pos_of_pos (div_pos hβ ht) (ν + 1)
  positivity

/-- Strict positivity of `deriv (nuBSTransform α β ν)` for $\alpha, \beta, \nu, t > 0$. -/
theorem deriv_nuBSTransform_pos {α β ν t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν)
    (ht : 0 < t) : 0 < deriv (nuBSTransform α β ν) t := by
  rw [(hasDerivAt_nuBSTransform hβ ht).deriv]
  exact nuBSTransform_deriv_pos hα hβ hν ht

/-! ### 2. Probability measure, CDF, PDF, standard BS specialization, and unimodality -/

/-- Canonical Borel probability measure of the univariate $\nu$-Birnbaum–Saunders distribution,
defined as the pushforward of $\mathcal{N}(0, 1)$ under `nuBSInvTransform α β ν`. -/
def nuBSMeasure (α β ν : ℝ) : Measure ℝ :=
  (gaussianReal 0 1).map (nuBSInvTransform α β ν)

/-- Definitional expansion of `nuBSMeasure`. -/
theorem nuBSMeasure_def (α β ν : ℝ) :
    nuBSMeasure α β ν = (gaussianReal 0 1).map (nuBSInvTransform α β ν) := by rfl

instance isProbabilityMeasure_nuBSMeasure (α β ν : ℝ) :
    IsProbabilityMeasure (nuBSMeasure α β ν) := by
  rw [nuBSMeasure_def]; infer_instance

/-- `nuBSMeasure α β ν` is concentrated on $(0, \infty)$ whenever $\beta > 0$. -/
theorem ae_pos_nuBSMeasure {α β ν : ℝ} (hβ : 0 < β) : ∀ᵐ t ∂nuBSMeasure α β ν, 0 < t := by
  rw [nuBSMeasure_def, ae_map_iff (measurable_nuBSInvTransform α β ν).aemeasurable
    measurableSet_Ioi]
  exact Eventually.of_forall (nuBSInvTransform_pos hβ)

/-- `nuBSMeasure α β ν` assigns zero mass to $(-\infty, 0]$ whenever $\beta > 0$. -/
@[simp]
theorem nuBSMeasure_Iic_zero {α β ν : ℝ} (hβ : 0 < β) : nuBSMeasure α β ν (Iic 0) = 0 := by
  rw [nuBSMeasure_def, Measure.map_apply (measurable_nuBSInvTransform α β ν) measurableSet_Iic]
  have hemp : nuBSInvTransform α β ν ⁻¹' Iic 0 = ∅ := by
    ext z; simp [not_le_of_gt (nuBSInvTransform_pos hβ z)]
  simp [hemp]

/-- Cumulative distribution function of `nuBSMeasure α β ν` on $(0, \infty)$:
$F(t; \alpha, \beta, \nu) = \Phi(\mathrm{nuBSTransform}(\alpha, \beta, \nu, t))$. -/
theorem cdf_nuBSMeasure_of_pos {α β ν t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν)
    (ht : 0 < t) :
    cdf (nuBSMeasure α β ν) t = cdf (gaussianReal 0 1) (nuBSTransform α β ν t) := by
  rw [cdf_eq_real, cdf_eq_real, nuBSMeasure_def,
    map_measureReal_apply (measurable_nuBSInvTransform α β ν) measurableSet_Iic]
  congr 1; ext z; simp only [mem_preimage, mem_Iic]
  refine Iff.trans ?_ ((strictMono_nuBSInvTransform hα hβ hν).le_iff_le)
  rw [nuBSInvTransform_nuBSTransform hα hβ hν ht]

/-- Cumulative distribution function of `nuBSMeasure α β ν` in terms of `xiNu` on $(0, \infty)$. -/
theorem cdf_nuBSMeasure_eq_xiNu {α β ν t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν)
    (ht : 0 < t) :
    cdf (nuBSMeasure α β ν) t = cdf (gaussianReal 0 1) (xiNu (t / β) ν / α) := by
  rw [cdf_nuBSMeasure_of_pos hα hβ hν ht, nuBSTransform_eq_xiNu ht hβ]

/-- Cumulative distribution function of `nuBSMeasure α β ν` vanishes on $(-\infty, 0]$. -/
theorem cdf_nuBSMeasure_of_nonpos {α β ν t : ℝ} (hβ : 0 < β) (ht : t ≤ 0) :
    cdf (nuBSMeasure α β ν) t = 0 := by
  rw [cdf_eq_real, nuBSMeasure_def,
    map_measureReal_apply (measurable_nuBSInvTransform α β ν) measurableSet_Iic]
  have hemp : nuBSInvTransform α β ν ⁻¹' Iic t = ∅ := by
    ext z; simp [not_le_of_gt (ht.trans_lt (nuBSInvTransform_pos hβ z))]
  simp [hemp]

/-- Piecewise formula for the cumulative distribution function of `nuBSMeasure α β ν` on all of
$\mathbb{R}$. -/
theorem cdf_nuBSMeasure_eq {α β ν : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (t : ℝ) :
    cdf (nuBSMeasure α β ν) t =
      if 0 < t then cdf (gaussianReal 0 1) (nuBSTransform α β ν t) else 0 := by
  by_cases ht : 0 < t
  · rw [ite_eq_left ht, cdf_nuBSMeasure_of_pos hα hβ hν ht]
  · rw [ite_eq_right ht, cdf_nuBSMeasure_of_nonpos hβ (not_lt.mp ht)]

/-- Real-valued probability density function of the univariate $\nu$-Birnbaum–Saunders
distribution, set to $0$ on $(-\infty, 0]$. -/
def nuBSPDFReal (α β ν t : ℝ) : ℝ :=
  if 0 < t then
    (ν / (α * β * Real.sqrt (2 * Real.pi))) * ((t / β) ^ (ν - 1) + (β / t) ^ (ν + 1)) *
      Real.exp (-(1 / (2 * α ^ 2)) * ((t / β) ^ (2 * ν) + (β / t) ^ (2 * ν) - 2))
  else 0

/-- `ℝ≥0∞`-valued probability density function of the univariate $\nu$-Birnbaum–Saunders
distribution. -/
def nuBSPDF (α β ν t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (nuBSPDFReal α β ν t)

/-- Definitional expansion of `nuBSPDFReal`. -/
theorem nuBSPDFReal_def (α β ν t : ℝ) :
    nuBSPDFReal α β ν t =
      if 0 < t then
        (ν / (α * β * Real.sqrt (2 * Real.pi))) * ((t / β) ^ (ν - 1) + (β / t) ^ (ν + 1)) *
          Real.exp (-(1 / (2 * α ^ 2)) * ((t / β) ^ (2 * ν) + (β / t) ^ (2 * ν) - 2))
      else 0 := by rfl

/-- Definitional expansion of `nuBSPDF`. -/
theorem nuBSPDF_def (α β ν t : ℝ) :
    nuBSPDF α β ν t = ENNReal.ofReal (nuBSPDFReal α β ν t) := by rfl

theorem nuBSPDFReal_of_pos {α β ν t : ℝ} (ht : 0 < t) :
    nuBSPDFReal α β ν t =
      (ν / (α * β * Real.sqrt (2 * Real.pi))) * ((t / β) ^ (ν - 1) + (β / t) ^ (ν + 1)) *
        Real.exp (-(1 / (2 * α ^ 2)) * ((t / β) ^ (2 * ν) + (β / t) ^ (2 * ν) - 2)) := by
  rw [nuBSPDFReal_def, ite_eq_left ht]

theorem nuBSPDFReal_of_nonpos {α β ν t : ℝ} (ht : t ≤ 0) :
    nuBSPDFReal α β ν t = 0 := by
  rw [nuBSPDFReal_def, ite_eq_right (not_lt.mpr ht)]

@[simp]
theorem nuBSPDFReal_zero (α β ν : ℝ) : nuBSPDFReal α β ν 0 = 0 :=
  nuBSPDFReal_of_nonpos le_rfl

/-- Alternative negative-exponent power form of `nuBSPDFReal` on $(0, \infty)$ with the Jacobian
factor placed outside the exponential. -/
theorem nuBSPDFReal_eq_rpow_neg {α β ν t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    nuBSPDFReal α β ν t =
      (ν / (α * β * Real.sqrt (2 * Real.pi))) *
        Real.exp (-(1 / (2 * α ^ 2)) * ((t / β) ^ (2 * ν) + (t / β) ^ (-(2 * ν)) - 2)) *
        ((t / β) ^ (ν - 1) + (t / β) ^ (-(ν + 1))) := by
  have h1 : (β / t) ^ (2 * ν) = (t / β) ^ (-(2 * ν)) := by
    rw [Real.rpow_neg (div_pos ht hβ).le, ← Real.inv_rpow (div_pos ht hβ).le, inv_div]
  have h2 : (β / t) ^ (ν + 1) = (t / β) ^ (-(ν + 1)) := by
    rw [Real.rpow_neg (div_pos ht hβ).le, ← Real.inv_rpow (div_pos ht hβ).le, inv_div]
  rw [nuBSPDFReal_of_pos ht, h1, h2]; ring

@[fun_prop]
theorem measurable_nuBSPDFReal (α β ν : ℝ) : Measurable (nuBSPDFReal α β ν) := by
  unfold nuBSPDFReal
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

@[fun_prop]
theorem measurable_nuBSPDF (α β ν : ℝ) : Measurable (nuBSPDF α β ν) :=
  (measurable_nuBSPDFReal α β ν).ennreal_ofReal

theorem nuBSPDFReal_pos {α β ν t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (ht : 0 < t) :
    0 < nuBSPDFReal α β ν t := by
  rw [nuBSPDFReal_of_pos ht]
  have := Real.rpow_pos_of_pos (div_pos ht hβ) (ν - 1)
  have := Real.rpow_pos_of_pos (div_pos hβ ht) (ν + 1)
  positivity

theorem nuBSPDFReal_nonneg {α β ν : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (t : ℝ) :
    0 ≤ nuBSPDFReal α β ν t := by
  by_cases ht : 0 < t
  · exact (nuBSPDFReal_pos hα hβ hν ht).le
  · rw [nuBSPDFReal_of_nonpos (not_lt.mp ht)]

private lemma sq_rpow_sub_rpow_eq {u : ℝ} (hu : 0 < u) (ν : ℝ) :
    (u ^ ν - u⁻¹ ^ ν) ^ 2 = u ^ (2 * ν) + u⁻¹ ^ (2 * ν) - 2 := by
  have hprod : u ^ ν * u⁻¹ ^ ν = 1 := by
    rw [← Real.mul_rpow hu.le (inv_pos.mpr hu).le, mul_inv_cancel₀ hu.ne', Real.one_rpow]
  have hsq1 : (u ^ ν) ^ 2 = u ^ (2 * ν) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu.le, Nat.cast_ofNat, mul_comm]
  have hsq2 : (u⁻¹ ^ ν) ^ 2 = u⁻¹ ^ (2 * ν) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (inv_pos.mpr hu).le, Nat.cast_ofNat, mul_comm]
  calc (u ^ ν - u⁻¹ ^ ν) ^ 2
      = (u ^ ν) ^ 2 + (u⁻¹ ^ ν) ^ 2 - 2 * (u ^ ν * u⁻¹ ^ ν) := by ring
    _ = u ^ (2 * ν) + u⁻¹ ^ (2 * ν) - 2 := by rw [hsq1, hsq2, hprod, mul_one]

/-- Change-of-variables factorization of `nuBSPDFReal` into the standard Gaussian density times the
derivative of `nuBSTransform` on $(0, \infty)$. -/
theorem nuBSPDFReal_eq_gaussianPDFReal_mul_deriv {α β ν t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : 0 < t) :
    nuBSPDFReal α β ν t =
      gaussianPDFReal 0 1 (nuBSTransform α β ν t) *
        ((ν / (α * β)) * ((t / β) ^ (ν - 1) + (β / t) ^ (ν + 1))) := by
  rw [nuBSPDFReal_of_pos ht, TauCeti.Probability.gaussianPDFReal_zero_one, nuBSTransform]
  have hinv : β / t = (t / β)⁻¹ := (inv_div t β).symm
  have hsq : (((t / β) ^ ν - (β / t) ^ ν) / α) ^ 2 / 2 =
      (1 / (2 * α ^ 2)) * ((t / β) ^ (2 * ν) + (β / t) ^ (2 * ν) - 2) := by
    rw [div_pow, hinv, sq_rpow_sub_rpow_eq (div_pos ht hβ)]; ring
  rw [hsq, neg_mul]
  field_simp [hα.ne', hβ.ne', (Real.sqrt_pos.mpr Real.two_pi_pos).ne']

/-- Exact Lebesgue density representation `nuBSMeasure α β ν = volume.withDensity (nuBSPDF α β ν)`.
-/
theorem nuBSMeasure_eq_withDensity {α β ν : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) :
    nuBSMeasure α β ν = volume.withDensity (nuBSPDF α β ν) := by
  ext s hs
  let g := nuBSInvTransform α β ν
  let h := nuBSTransform α β ν
  have hg_meas : Measurable g := measurable_nuBSInvTransform α β ν
  rw [nuBSMeasure_def, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    Measure.map_apply hg_meas hs, withDensity_apply _ (hg_meas hs), withDensity_apply _ hs]
  have himg : h '' (s ∩ Ioi 0) = g ⁻¹' s := by
    ext z; constructor
    · rintro ⟨t, ⟨hts, ht0⟩, rfl⟩
      simpa [g, h, nuBSInvTransform_nuBSTransform hα hβ hν ht0] using hts
    · exact fun hzs ↦ ⟨g z, ⟨hzs, nuBSInvTransform_pos hβ z⟩,
        nuBSTransform_nuBSInvTransform hα hβ hν z⟩
  rw [← himg, gaussianPDF_def,
    lintegral_image_eq_lintegral_abs_deriv_mul (hs.inter measurableSet_Ioi)
      (fun t ht ↦ (hasDerivAt_nuBSTransform hβ ht.2).hasDerivWithinAt)
      ((strictMonoOn_nuBSTransform hα hβ hν).injOn.mono inter_subset_right)]
  have hunion : (s ∩ Ioi (0 : ℝ)) ∪ (s \ Ioi 0) = s := inter_union_sdiff s (Ioi 0)
  conv_rhs =>
    rw [← hunion, lintegral_union (hs.diff measurableSet_Ioi)
      (disjoint_sdiff_self_right.mono_left inter_subset_right)]
  have hzero : ∫⁻ t in s \ Ioi (0 : ℝ), nuBSPDF α β ν t = 0 :=
    setLIntegral_eq_zero (hs.diff measurableSet_Ioi) fun t ht ↦ by
      simp [nuBSPDF, nuBSPDFReal_of_nonpos (not_lt.mp ht.2)]
  rw [hzero, add_zero]
  refine setLIntegral_congr_fun (hs.inter measurableSet_Ioi) fun t ht ↦ ?_
  rw [abs_of_pos (nuBSTransform_deriv_pos hα hβ hν ht.2),
    ← ENNReal.ofReal_mul (nuBSTransform_deriv_pos hα hβ hν ht.2).le,
    mul_comm, ← nuBSPDFReal_eq_gaussianPDFReal_mul_deriv hα hβ ht.2, nuBSPDF]

/-- Any random variable with law `nuBSMeasure α β ν` admits a Lebesgue probability density. -/
theorem HasLaw.hasPDF_of_nuBSMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → ℝ}
    {α β ν : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν)
    (hT : HasLaw T (nuBSMeasure α β ν) P) : HasPDF T P :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity (measurable_nuBSPDF α β ν).aemeasurable
    (nuBSMeasure_eq_withDensity hα hβ hν ▸ hT)

/-- Almost-everywhere identification of `pdf T P` with `nuBSPDF α β ν`. -/
theorem HasLaw.pdf_ae_eq_nuBSPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → ℝ}
    {α β ν : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν)
    (hT : HasLaw T (nuBSMeasure α β ν) P) : pdf T P =ᵐ[volume] nuBSPDF α β ν :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity (measurable_nuBSPDF α β ν).aemeasurable
    (nuBSMeasure_eq_withDensity hα hβ hν ▸ hT)

/-- Normalization `∫⁻ t, nuBSPDF α β ν t = 1` for $\alpha, \beta, \nu > 0$. -/
@[simp]
theorem lintegral_nuBSPDF_eq_one {α β ν : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) :
    ∫⁻ t, nuBSPDF α β ν t = 1 := by
  have h := measure_univ (μ := nuBSMeasure α β ν)
  rwa [nuBSMeasure_eq_withDensity hα hβ hν, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h

/-- Lebesgue integrability of `nuBSPDFReal α β ν` for $\alpha, \beta, \nu > 0$. -/
theorem integrable_nuBSPDFReal {α β ν : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) :
    Integrable (nuBSPDFReal α β ν) :=
  TauCeti.Probability.integrable_of_eq_withDensity (nuBSMeasure_eq_withDensity hα hβ hν)
    (measurable_nuBSPDFReal α β ν).aemeasurable (ae_of_all _ (nuBSPDFReal_nonneg hα hβ hν))

/-- Bochner integral normalization `∫ t, nuBSPDFReal α β ν t = 1` for $\alpha, \beta, \nu > 0$. -/
@[simp]
theorem integral_nuBSPDFReal_eq_one {α β ν : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) :
    ∫ t, nuBSPDFReal α β ν t = 1 := by
  have h := lintegral_nuBSPDF_eq_one hα hβ hν
  simp_rw [nuBSPDF_def] at h
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_nuBSPDFReal hα hβ hν)
    (ae_of_all _ (nuBSPDFReal_nonneg hα hβ hν)), ← ENNReal.ofReal_one] at h
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (nuBSPDFReal_nonneg hα hβ hν)) zero_le_one).mp h

/-- On $(0, \infty)$, `nuBSPDFReal α β ν` is the exact derivative of `cdf (nuBSMeasure α β ν)`. -/
theorem hasDerivAt_cdf_nuBSMeasure {α β ν t : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν)
    (ht : 0 < t) :
    HasDerivAt (cdf (nuBSMeasure α β ν)) (nuBSPDFReal α β ν t) t := by
  have hcomp : HasDerivAt (fun s ↦ cdf (gaussianReal 0 1) (nuBSTransform α β ν s))
      (nuBSPDFReal α β ν t) t := by
    rw [nuBSPDFReal_eq_gaussianPDFReal_mul_deriv hα hβ ht]
    exact (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
      (nuBSTransform α β ν t)).comp t (hasDerivAt_nuBSTransform hβ ht)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact cdf_nuBSMeasure_of_pos hα hβ hν hs

/-- Discrepancy witness for the misplaced exponent bracket: placing the Jacobian factor inside
$\exp(\cdots)$ yields $1 / (2 \sqrt{2\pi})$ at $(\alpha, \beta, \nu, t) = (1, 1, 1/2, 1)$, whereas
the derivative of the CDF is $1 / \sqrt{2\pi}$. -/
theorem eq2_literal_ne_deriv_cdf :
    let α : ℝ := 1
    let β : ℝ := 1
    let ν : ℝ := 1 / 2
    let t : ℝ := 1
    (ν / (α * β * Real.sqrt (2 * Real.pi))) *
      Real.exp (-(1 / (2 * α ^ 2)) * ((t / β) ^ (2 * ν) + (t / β) ^ (-(2 * ν)) - 2) *
        ((t / β) ^ (ν - 1) + (t / β) ^ (-(ν + 1)))) ≠
      deriv (cdf (nuBSMeasure α β ν)) t := by
  intro α β ν t
  have hd : deriv (cdf (nuBSMeasure α β ν)) t = nuBSPDFReal α β ν t :=
    (hasDerivAt_cdf_nuBSMeasure (by norm_num) (by norm_num) (by norm_num) (by norm_num)).deriv
  rw [hd, nuBSPDFReal_of_pos (by norm_num : (0 : ℝ) < t)]
  have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
  intro hEq
  have hmul := congrArg (· * Real.sqrt (2 * Real.pi)) hEq
  dsimp only [α, β, ν, t] at hmul
  norm_num [Real.zero_rpow, Real.one_rpow] at hmul
  have hne : (Real.sqrt (2 * Real.pi)) ≠ 0 := hpos.ne'
  field_simp [hne] at hmul
  rcases hmul with h12 | hpi
  · norm_num at h12
  · exact (Real.sqrt_pos.mpr Real.pi_pos).ne' hpi

/-- Classical two-parameter Birnbaum–Saunders measure, obtained as the $\nu = 1/2$ specialization
of `nuBSMeasure`. -/
def bsMeasure (α β : ℝ) : Measure ℝ := nuBSMeasure α β (1 / 2)

/-- Classical two-parameter Birnbaum–Saunders density, obtained as the $\nu = 1/2$ specialization
of `nuBSPDFReal`. -/
def bsPDFReal (α β t : ℝ) : ℝ := nuBSPDFReal α β (1 / 2) t

/-- Definitional expansion of `bsMeasure`. -/
theorem bsMeasure_def (α β : ℝ) : bsMeasure α β = nuBSMeasure α β (1 / 2) := by rfl

/-- Definitional expansion of `bsPDFReal`. -/
theorem bsPDFReal_def (α β t : ℝ) : bsPDFReal α β t = nuBSPDFReal α β (1 / 2) t := by rfl

instance isProbabilityMeasure_bsMeasure (α β : ℝ) : IsProbabilityMeasure (bsMeasure α β) := by
  rw [bsMeasure_def]; infer_instance

/-- Cumulative distribution function of the classical two-parameter Birnbaum–Saunders
distribution on $(0, \infty)$. -/
theorem cdf_bsMeasure {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β) (ht : 0 < t) :
    cdf (bsMeasure α β) t =
      cdf (gaussianReal 0 1) (((t / β) ^ ((1 : ℝ) / 2) - (β / t) ^ ((1 : ℝ) / 2)) / α) := by
  rw [bsMeasure_def, cdf_nuBSMeasure_of_pos hα hβ one_half_pos ht, nuBSTransform]

/-- Classical Birnbaum–Saunders probability density formula on $(0, \infty)$. -/
theorem bsPDFReal_of_pos {α β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    bsPDFReal α β t =
      (1 / (2 * Real.sqrt (2 * Real.pi) * α * β)) *
        ((β / t) ^ ((1 : ℝ) / 2) + (β / t) ^ ((3 : ℝ) / 2)) *
        Real.exp (-(1 / (2 * α ^ 2)) * (t / β + β / t - 2)) := by
  rw [bsPDFReal_def, nuBSPDFReal_of_pos ht]
  have h1 : (t / β) ^ ((1 : ℝ) / 2 - 1) = (β / t) ^ ((1 : ℝ) / 2) := by
    rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (div_pos ht hβ).le,
      ← Real.inv_rpow (div_pos ht hβ).le, inv_div]
  rw [h1, show (1 : ℝ) / 2 + 1 = 3 / 2 by ring, show (2 : ℝ) * (1 / 2) = 1 by ring,
    Real.rpow_one, Real.rpow_one]
  ring

/-! #### Unimodality of `nuBSPDFReal` on `(0, ∞)` for `0 < ν ≤ 1` -/

private def logKernel (α ν u : ℝ) : ℝ :=
  Real.log (Real.cosh u) - (2 / α ^ 2) * Real.sinh u ^ 2 - u / ν

private def scoreU (α ν u : ℝ) : ℝ :=
  Real.tanh u - (2 / α ^ 2) * Real.sinh (2 * u) - 1 / ν

private lemma nuBSPDFReal_eq_exp_logKernel {α β ν t : ℝ} (hβ : 0 < β) (hν : ν ≠ 0)
    (ht : 0 < t) :
    nuBSPDFReal α β ν t =
      (2 * ν / (α * β * Real.sqrt (2 * Real.pi))) *
        Real.exp (logKernel α ν (ν * Real.log (t / β))) := by
  set u := ν * Real.log (t / β)
  have htb : 0 < t / β := div_pos ht hβ
  have hbt : 0 < β / t := div_pos hβ ht
  have hlog_bt : Real.log (β / t) = -Real.log (t / β) := by rw [← inv_div, Real.log_inv]
  have huν : u / ν = Real.log (t / β) := mul_div_cancel_left₀ _ hν
  have hjac : (t / β) ^ (ν - 1) + (β / t) ^ (ν + 1) =
      2 * Real.cosh u * Real.exp (-(u / ν)) := by
    rw [Real.rpow_def_of_pos htb, Real.rpow_def_of_pos hbt, hlog_bt, Real.cosh_eq, huν]
    have he1 : Real.log (t / β) * (ν - 1) = u - Real.log (t / β) := by simp [u]; ring
    have he2 : -Real.log (t / β) * (ν + 1) = -u - Real.log (t / β) := by simp [u]; ring
    rw [he1, he2, sub_eq_add_neg u, sub_eq_add_neg (-u), Real.exp_add, Real.exp_add]; ring
  have hexp : (t / β) ^ (2 * ν) + (β / t) ^ (2 * ν) - 2 = 4 * Real.sinh u ^ 2 := by
    rw [Real.rpow_def_of_pos htb, Real.rpow_def_of_pos hbt, hlog_bt, Real.sinh_eq]
    have he1 : Real.log (t / β) * (2 * ν) = u + u := by simp [u]; ring
    have he2 : -Real.log (t / β) * (2 * ν) = -u + -u := by simp [u]; ring
    have hprod : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [he1, he2, Real.exp_add, Real.exp_add]
    calc Real.exp u * Real.exp u + Real.exp (-u) * Real.exp (-u) - 2
        = Real.exp u * Real.exp u + Real.exp (-u) * Real.exp (-u) -
            2 * (Real.exp u * Real.exp (-u)) := by rw [hprod, mul_one]
      _ = 4 * ((Real.exp u - Real.exp (-u)) / 2) ^ 2 := by ring
  rw [nuBSPDFReal_of_pos ht, hjac, hexp, logKernel, sub_eq_add_neg, sub_eq_add_neg,
    Real.exp_add, Real.exp_add, Real.exp_log (Real.cosh_pos u),
    show -(1 / (2 * α ^ 2)) * (4 * Real.sinh u ^ 2) = -((2 / α ^ 2) * Real.sinh u ^ 2) by ring]
  ring

private lemma hasDerivAt_logKernel (α ν u : ℝ) :
    HasDerivAt (logKernel α ν) (scoreU α ν u) u := by
  have h1 : HasDerivAt (fun x ↦ Real.log (Real.cosh x)) (Real.tanh u) u := by
    convert (Real.hasDerivAt_cosh u).log (Real.cosh_pos u).ne' using 1
    rw [Real.tanh_eq_sinh_div_cosh]
  have h2 : HasDerivAt (fun x ↦ (2 / α ^ 2) * Real.sinh x ^ 2)
      ((2 / α ^ 2) * Real.sinh (2 * u)) u := by
    have hsq : HasDerivAt (fun x ↦ Real.sinh x ^ 2) (Real.sinh (2 * u)) u := by
      convert (Real.hasDerivAt_sinh u).pow 2 using 1
      rw [two_mul u, Real.sinh_add]; ring
    exact hsq.const_mul (2 / α ^ 2)
  have h3 : HasDerivAt (fun x ↦ x / ν) (1 / ν) u := by
    simpa [one_div] using (hasDerivAt_id' u).div_const ν
  exact (h1.sub h2).sub h3

private lemma hasDerivAt_tanh_real (x : ℝ) :
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  rw [funext Real.tanh_eq_sinh_div_cosh]
  convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
  rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq]

private lemma scoreU_neg_of_nonneg {α ν u : ℝ} (hα : 0 < α) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hu : 0 ≤ u) : scoreU α ν u < 0 := by
  rw [scoreU]
  have := Real.tanh_lt_one u
  have := one_le_one_div hν hν1
  have : 0 ≤ (2 / α ^ 2) * Real.sinh (2 * u) :=
    mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr (by linarith))
  linarith

private lemma exists_unique_neg_root_scoreU {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ u₀ < 0, scoreU α ν u₀ = 0 ∧ (∀ u < u₀, 0 < scoreU α ν u) ∧
      (∀ u > u₀, scoreU α ν u < 0) := by
  let h : ℝ → ℝ := fun w ↦ (2 / α ^ 2) * Real.sinh (2 * w) - Real.tanh w - 1 / ν
  let h' : ℝ → ℝ := fun w ↦ (4 / α ^ 2) * Real.cosh (2 * w) - 1 / Real.cosh w ^ 2
  have hν_inv : 0 < 1 / ν := one_div_pos.mpr hν
  have hh_eq : ∀ u, scoreU α ν u = h (-u) := fun u ↦ by
    simp only [scoreU, h, mul_neg, Real.sinh_neg, Real.tanh_neg]; ring
  have hh_deriv : ∀ w, HasDerivAt h (h' w) w := fun w ↦ by
    have h1 : HasDerivAt (fun x ↦ (2 / α ^ 2) * Real.sinh (2 * x))
        ((4 / α ^ 2) * Real.cosh (2 * w)) w := by
      convert (((hasDerivAt_id' w).const_mul (2 : ℝ)).sinh).const_mul (2 / α ^ 2) using 1
      ring
    exact (h1.sub (hasDerivAt_tanh_real w)).sub_const (1 / ν)
  have hh'_mono : StrictMonoOn h' (Ici 0) := fun w₁ hw₁ w₂ hw₂ hw ↦ by
    have hc1 : Real.cosh (2 * w₁) < Real.cosh (2 * w₂) := by
      rw [Real.cosh_lt_cosh, abs_of_nonneg (by linarith [mem_Ici.mp hw₁]),
        abs_of_nonneg (by linarith [mem_Ici.mp hw₂])]
      linarith
    have hc2 : 1 / Real.cosh w₂ ^ 2 < 1 / Real.cosh w₁ ^ 2 :=
      one_div_lt_one_div_of_lt (by positivity) (sq_lt_sq.mpr <| by
        rw [abs_of_pos (Real.cosh_pos _), abs_of_pos (Real.cosh_pos _), Real.cosh_lt_cosh,
          abs_of_nonneg hw₁, abs_of_nonneg hw₂]; exact hw)
    dsimp only [h']
    linarith [mul_lt_mul_of_pos_left hc1 (show 0 < 4 / α ^ 2 by positivity)]
  have hh0 : h 0 = -(1 / ν) := by simp [h]
  have hh_pos_step : ∀ {w₁ w₂ : ℝ}, 0 < w₁ → w₁ < w₂ → 0 ≤ h w₁ → 0 < h w₂ := by
    intro w₁ w₂ hw₁ hw12 hhw₁
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_hasDerivAt_eq_slope h h' hw₁
      (fun x _ ↦ (hh_deriv x).continuousAt.continuousWithinAt) (fun x _ ↦ hh_deriv x)
    obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_hasDerivAt_eq_slope h h' hw12
      (fun x _ ↦ (hh_deriv x).continuousAt.continuousWithinAt) (fun x _ ↦ hh_deriv x)
    have hc₁_pos : 0 < h' c₁ := by
      rw [hc₁_eq, hh0, sub_zero]; exact div_pos (by linarith) hw₁
    have hc₂_pos : 0 < h' c₂ := hc₁_pos.trans
      (hh'_mono hc₁.1.le (hw₁.trans hc₂.1).le (hc₁.2.trans hc₂.1))
    rw [hc₂_eq, lt_div_iff₀ (sub_pos.mpr hw12), zero_mul, sub_pos] at hc₂_pos
    exact hhw₁.trans_lt hc₂_pos
  let w_hi : ℝ := (α ^ 2 / 4) * (2 + 1 / ν)
  have hw_hi_pos : 0 < w_hi := by positivity
  have hhw_hi : 0 < h w_hi := by
    have hsinh_ge : 2 * w_hi ≤ Real.sinh (2 * w_hi) := Real.self_le_sinh_iff.mpr (by positivity)
    have hmul_ge : (2 / α ^ 2) * (2 * w_hi) ≤ (2 / α ^ 2) * Real.sinh (2 * w_hi) :=
      mul_le_mul_of_nonneg_left hsinh_ge (by positivity)
    have hval : (2 / α ^ 2) * (2 * w_hi) = 2 + 1 / ν := by dsimp [w_hi]; field_simp [hα.ne']; ring
    have htanh : Real.tanh w_hi < 1 := Real.tanh_lt_one w_hi
    dsimp [h]; linarith
  obtain ⟨w₀, hw₀_mem, hw₀_eq⟩ := intermediate_value_Icc hw_hi_pos.le
    (fun x _ ↦ (hh_deriv x).continuousAt.continuousWithinAt)
    ⟨by rw [hh0]; linarith, hhw_hi.le⟩
  have hw₀_pos : 0 < w₀ := (eq_or_lt_of_le hw₀_mem.1).resolve_left fun hEq0 ↦ by
    rw [← hEq0, hh0] at hw₀_eq; linarith
  refine ⟨-w₀, by linarith, by rw [hh_eq, neg_neg, hw₀_eq],
    fun u hu ↦ hh_eq u ▸ hh_pos_step hw₀_pos (by linarith) hw₀_eq.ge, fun u hu ↦ ?_⟩
  by_cases hu0 : 0 ≤ u
  · exact scoreU_neg_of_nonneg hα hν hν1 hu0
  · push Not at hu0; rw [hh_eq]; by_contra hge; push Not at hge
    linarith [hh_pos_step (by linarith : 0 < -u) (by linarith : -u < w₀) hge]

/-- Unimodality of `nuBSPDFReal α β ν` for $\alpha > 0$, $\beta > 0$, and $0 < \nu \le 1$:
there exists a mode $m \in (0, \beta)$ such that the density is strictly increasing on $(0, m]$,
strictly decreasing on $[m, \infty)$, stationary at $m$, and strictly maximized at $m$ over all of
$\mathbb{R}$. -/
theorem unimodal_nuBSPDFReal {α β ν : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν)
    (hν1 : ν ≤ 1) :
    ∃ m ∈ Ioo 0 β,
      StrictMonoOn (nuBSPDFReal α β ν) (Ioc 0 m) ∧
      StrictAntiOn (nuBSPDFReal α β ν) (Ici m) ∧
      deriv (nuBSPDFReal α β ν) m = 0 ∧
      ∀ t, t ≠ m → nuBSPDFReal α β ν t < nuBSPDFReal α β ν m := by
  obtain ⟨u₀, hu₀_neg, hu₀_zero, hu₀_pos_left, hu₀_neg_right⟩ :=
    exists_unique_neg_root_scoreU hα hν hν1
  let m := β * Real.exp (u₀ / ν)
  have hm_pos : 0 < m := mul_pos hβ (Real.exp_pos _)
  have hm_lt : m < β := by
    calc β * Real.exp (u₀ / ν) < β * Real.exp 0 :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (div_neg_of_neg_of_pos hu₀_neg hν)) hβ
      _ = β := by simp
  have hlog_m : ν * Real.log (m / β) = u₀ := by
    dsimp [m]; rw [mul_div_cancel_left₀ _ hβ.ne', Real.log_exp, mul_div_cancel₀ _ hν.ne']
  have hk_mono : StrictMonoOn (logKernel α ν) (Iic u₀) :=
    strictMonoOn_of_deriv_pos (convex_Iic u₀)
      (fun u _ ↦ (hasDerivAt_logKernel α ν u).continuousAt.continuousWithinAt)
      (fun u hu ↦ by
        rw [interior_Iic, mem_Iio] at hu
        exact (hasDerivAt_logKernel α ν u).deriv ▸ hu₀_pos_left u hu)
  have hk_anti : StrictAntiOn (logKernel α ν) (Ici u₀) :=
    strictAntiOn_of_deriv_neg (convex_Ici u₀)
      (fun u _ ↦ (hasDerivAt_logKernel α ν u).continuousAt.continuousWithinAt)
      (fun u hu ↦ by
        rw [interior_Ici, mem_Ioi] at hu
        exact (hasDerivAt_logKernel α ν u).deriv ▸ hu₀_neg_right u hu)
  let C := 2 * ν / (α * β * Real.sqrt (2 * Real.pi))
  have hC : 0 < C := by have := Real.sqrt_pos.mpr Real.two_pi_pos; positivity
  have hu_le : ∀ {t : ℝ}, 0 < t → (t ≤ m ↔ ν * Real.log (t / β) ≤ u₀) := fun {t} ht ↦ by
    rw [← hlog_m, mul_le_mul_iff_right₀ hν,
      Real.log_le_log_iff (div_pos ht hβ) (div_pos hm_pos hβ), div_le_div_iff_of_pos_right hβ]
  have hu_lt : ∀ {t₁ t₂ : ℝ}, 0 < t₁ → 0 < t₂ → t₁ < t₂ →
      ν * Real.log (t₁ / β) < ν * Real.log (t₂ / β) := fun ht₁ ht₂ hlt ↦
    mul_lt_mul_of_pos_left
      (Real.log_lt_log (div_pos ht₁ hβ) (div_lt_div_of_pos_right hlt hβ)) hν
  have hmono : StrictMonoOn (nuBSPDFReal α β ν) (Ioc 0 m) := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
    rw [nuBSPDFReal_eq_exp_logKernel hβ hν.ne' ht₁.1,
      nuBSPDFReal_eq_exp_logKernel hβ hν.ne' ht₂.1]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
      (hk_mono ((hu_le ht₁.1).mp ht₁.2) ((hu_le ht₂.1).mp ht₂.2) (hu_lt ht₁.1 ht₂.1 hlt))) hC
  have hanti : StrictAntiOn (nuBSPDFReal α β ν) (Ici m) := fun t₁ ht₁ t₂ _ hlt ↦ by
    have ht₁_pos : 0 < t₁ := hm_pos.trans_le ht₁
    have ht₂_pos : 0 < t₂ := ht₁_pos.trans hlt
    have hu₁ : u₀ ≤ ν * Real.log (t₁ / β) := by
      rwa [← hlog_m, mul_le_mul_iff_right₀ hν,
        Real.log_le_log_iff (div_pos hm_pos hβ) (div_pos ht₁_pos hβ),
        div_le_div_iff_of_pos_right hβ]
    rw [nuBSPDFReal_eq_exp_logKernel hβ hν.ne' ht₁_pos,
      nuBSPDFReal_eq_exp_logKernel hβ hν.ne' ht₂_pos]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
      (hk_anti hu₁ (hu₁.trans (hu_lt ht₁_pos ht₂_pos hlt).le) (hu_lt ht₁_pos ht₂_pos hlt))) hC
  have hderiv_m : deriv (nuBSPDFReal α β ν) m = 0 := by
    have hu_deriv : HasDerivAt (fun t ↦ ν * Real.log (t / β)) (ν / m) m := by
      have hd : HasDerivAt (fun t ↦ t / β) (1 / β) m := by
        simpa [one_div] using (hasDerivAt_id' m).div_const β
      convert (hd.log (div_pos hm_pos hβ).ne').const_mul ν using 1
      field_simp [hβ.ne', hm_pos.ne']
    have hk0 : HasDerivAt (logKernel α ν) (scoreU α ν u₀) (ν * Real.log (m / β)) :=
      hlog_m.symm ▸ hasDerivAt_logKernel α ν u₀
    have hk_deriv : HasDerivAt
        (fun t ↦ C * Real.exp (logKernel α ν (ν * Real.log (t / β)))) 0 m := by
      have hc := (hk0.comp m hu_deriv).exp.const_mul C
      rwa [hu₀_zero, zero_mul, mul_zero, mul_zero] at hc
    refine (hk_deriv.congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioi_mem_nhds hm_pos] with t ht
    exact nuBSPDFReal_eq_exp_logKernel hβ hν.ne' ht
  refine ⟨m, ⟨hm_pos, hm_lt⟩, hmono, hanti, hderiv_m, fun t htm ↦ ?_⟩
  by_cases ht0 : 0 < t
  · rcases lt_trichotomy t m with hlt | rfl | hgt
    · exact hmono ⟨ht0, hlt.le⟩ ⟨hm_pos, le_rfl⟩ hlt
    · exact (htm rfl).elim
    · exact hanti (le_refl m) hgt.le hgt
  · rw [nuBSPDFReal_of_nonpos (not_lt.mp ht0)]
    exact nuBSPDFReal_pos hα hβ hν hm_pos

/-- Existence and uniqueness of the positive mode of `nuBSPDFReal α β ν` for $0 < \nu \le 1$. -/
theorem existsUnique_mode_nuBSPDFReal {α β ν : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν)
    (hν1 : ν ≤ 1) :
    ∃! m : ℝ, 0 < m ∧ StrictMonoOn (nuBSPDFReal α β ν) (Ioc 0 m) ∧
      StrictAntiOn (nuBSPDFReal α β ν) (Ici m) := by
  obtain ⟨m, ⟨hm_pos, _⟩, hmono, hanti, _, _⟩ := unimodal_nuBSPDFReal hα hβ hν hν1
  refine ⟨m, ⟨hm_pos, hmono, hanti⟩, fun m' ⟨hm'_pos, hmono', hanti'⟩ ↦ ?_⟩
  rcases lt_trichotomy m' m with hlt | rfl | hgt
  · linarith [hmono ⟨hm'_pos, hlt.le⟩ ⟨hm_pos, le_rfl⟩ hlt, hanti' (le_refl m') hlt.le hlt]
  · rfl
  · linarith [hmono' ⟨hm_pos, hgt.le⟩ ⟨hm'_pos, le_rfl⟩ hgt, hanti (le_refl m) hgt.le hgt]

/-! ### 3. Moments transformation, finite raw moments, and quadratic erratum -/

/-- Auxiliary moment transformation $X = \frac{1}{2} ((T / \beta)^\nu - (T / \beta)^{-\nu})$. -/
def nuBSMomentTransform (β ν t : ℝ) : ℝ := ((t / β) ^ ν - (t / β) ^ (-ν)) / 2

/-- Definitional expansion of `nuBSMomentTransform`. -/
theorem nuBSMomentTransform_def (β ν t : ℝ) :
    nuBSMomentTransform β ν t = ((t / β) ^ ν - (t / β) ^ (-ν)) / 2 := by rfl

@[fun_prop]
theorem measurable_nuBSMomentTransform (β ν : ℝ) : Measurable (nuBSMomentTransform β ν) := by
  unfold nuBSMomentTransform; fun_prop

theorem nuBSMomentTransform_eq_xiNu (β ν t : ℝ) :
    nuBSMomentTransform β ν t = xiNu (t / β) ν / 2 := by rfl

theorem nuBSMomentTransform_eq_mul_nuBSTransform {α β ν t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ht : 0 < t) :
    nuBSMomentTransform β ν t = (α / 2) * nuBSTransform α β ν t := by
  rw [nuBSMomentTransform, nuBSTransform_eq_rpow_neg ht hβ]; field_simp [hα.ne']

/-- Under `nuBSMeasure α β ν`, `nuBSMomentTransform β ν` has centered Gaussian law
$\mathcal{N}(0, (\alpha / 2)^2)$. -/
theorem map_nuBSMomentTransform_nuBSMeasure {α β ν : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hν : 0 < ν) :
    (nuBSMeasure α β ν).map (nuBSMomentTransform β ν) =
      gaussianReal 0 ((α / 2) ^ 2).toNNReal := by
  rw [nuBSMeasure_def,
    Measure.map_map (measurable_nuBSMomentTransform β ν) (measurable_nuBSInvTransform α β ν)]
  have hcomp : nuBSMomentTransform β ν ∘ nuBSInvTransform α β ν = fun z ↦ (α / 2) * z := by
    ext z
    simp [Function.comp_apply, nuBSMomentTransform_eq_mul_nuBSTransform hα hβ
      (nuBSInvTransform_pos hβ z), nuBSTransform_nuBSInvTransform hα hβ hν z]
  rw [hcomp, gaussianReal_map_const_mul]
  congr 1
  · ring
  · ext; simp [Real.coe_toNNReal _ (sq_nonneg _)]

/-- Random-variable version of `map_nuBSMomentTransform_nuBSMeasure`. -/
theorem HasLaw.nuBSMomentTransform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → ℝ}
    {α β ν : ℝ} (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν)
    (hT : HasLaw T (nuBSMeasure α β ν) P) :
    HasLaw (fun ω ↦ nuBSMomentTransform β ν (T ω))
      (gaussianReal 0 ((α / 2) ^ 2).toNNReal) P :=
  map_nuBSMomentTransform_nuBSMeasure hα hβ hν ▸
    (hasLaw_map (measurable_nuBSMomentTransform β ν).aemeasurable).comp hT

/-- Repaired squared identity $X^2 = \frac{1}{4}((t/\beta)^{2\nu} + (t/\beta)^{-2\nu} - 2)$ for
$t, \beta > 0$. -/
theorem nuBSMomentTransform_sq {β ν t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    nuBSMomentTransform β ν t ^ 2 =
      ((t / β) ^ (2 * ν) + (t / β) ^ (-(2 * ν)) - 2) / 4 := by
  have hu : 0 < t / β := div_pos ht hβ
  have h1 : (t / β) ^ (-ν) = (t / β)⁻¹ ^ ν := by
    rw [Real.rpow_neg hu.le, ← Real.inv_rpow hu.le]
  have h2 : (t / β) ^ (-(2 * ν)) = (t / β)⁻¹ ^ (2 * ν) := by
    rw [Real.rpow_neg hu.le, ← Real.inv_rpow hu.le]
  rw [nuBSMomentTransform, div_pow, h1, h2, sq_rpow_sub_rpow_eq hu]; ring

/-- Repaired identity $4 X^2 + 2 = (t/\beta)^{2\nu} + (t/\beta)^{-2\nu}$ for $t, \beta > 0$. -/
theorem four_mul_nuBSMomentTransform_sq_add_two {β ν t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    4 * nuBSMomentTransform β ν t ^ 2 + 2 =
      (t / β) ^ (2 * ν) + (t / β) ^ (-(2 * ν)) := by
  rw [nuBSMomentTransform_sq hβ ht]; ring

/-- Factored identity $4 X^2 + 2 = (\beta / t)^{2\nu} (1 + (t / \beta)^{4\nu})$ for
$t, \beta > 0$. -/
theorem four_mul_nuBSMomentTransform_sq_add_two_eq_mul {β ν t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    4 * nuBSMomentTransform β ν t ^ 2 + 2 =
      (β / t) ^ (2 * ν) * (1 + (t / β) ^ (4 * ν)) := by
  have hu : 0 < t / β := div_pos ht hβ
  have hinv : (β / t) ^ (2 * ν) = (t / β) ^ (-(2 * ν)) := by
    rw [Real.rpow_neg hu.le, ← Real.inv_rpow hu.le, inv_div]
  have hprod : (t / β) ^ (-(2 * ν)) * (t / β) ^ (4 * ν) = (t / β) ^ (2 * ν) := by
    rw [← Real.rpow_add hu]; congr 1; ring
  rw [four_mul_nuBSMomentTransform_sq_add_two hβ ht, hinv, mul_add, mul_one, hprod, add_comm]

/-- Quartic moment relation $(t / \beta)^{4\nu} - (4 X^2 + 2)(t / \beta)^{2\nu} + 1 = 0$ for
$t, \beta > 0$. -/
theorem nuBSMomentTransform_quadratic_eq_zero {β ν t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    (t / β) ^ (4 * ν) -
      (4 * nuBSMomentTransform β ν t ^ 2 + 2) * (t / β) ^ (2 * ν) + 1 = 0 := by
  have hu : 0 < t / β := div_pos ht hβ
  have h4 : (t / β) ^ (4 * ν) = ((t / β) ^ (2 * ν)) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu.le, Nat.cast_ofNat]; congr 1; ring
  have hprod : (t / β) ^ (-(2 * ν)) * (t / β) ^ (2 * ν) = 1 := by
    rw [← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero]
  rw [four_mul_nuBSMomentTransform_sq_add_two hβ ht, h4]
  calc ((t / β) ^ (2 * ν)) ^ 2 -
        ((t / β) ^ (2 * ν) + (t / β) ^ (-(2 * ν))) * (t / β) ^ (2 * ν) + 1
      = -((t / β) ^ (-(2 * ν)) * (t / β) ^ (2 * ν)) + 1 := by ring
    _ = 0 := by rw [hprod]; ring

/-- Exact inversion $(t / \beta)^\nu = X + \sqrt{X^2 + 1}$ in terms of
$X = \mathrm{nuBSMomentTransform}(\beta, \nu, t)$ for $t, \beta > 0$. -/
theorem rpow_nu_eq_nuBSMomentTransform {β ν t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    (t / β) ^ ν =
      nuBSMomentTransform β ν t + Real.sqrt (nuBSMomentTransform β ν t ^ 2 + 1) := by
  have hu : 0 < t / β := div_pos ht hβ
  have hX : nuBSMomentTransform β ν t = Real.sinh (ν * Real.log (t / β)) := by
    rw [nuBSMomentTransform_eq_xiNu, xiNu_eq_two_mul_sinh_mul_log hu]; ring
  rw [hX, add_comm (Real.sinh _ ^ 2) 1, ← Real.exp_arsinh, Real.arsinh_sinh,
    Real.rpow_def_of_pos hu, mul_comm]

/-- Counterexample to the minus sign in $X^2 = \frac{1}{4}[(T/\beta)^{2\nu} - (T/\beta)^{-2\nu} -
2]$ at $(\beta, \nu, t) = (1, 1/2, 1)$ (where $\beta > 0$, $0 < \nu < 1$, $t > 0$). -/
theorem nuBSMomentTransform_sq_paper_minus_false :
    let β : ℝ := 1
    let ν : ℝ := 1 / 2
    let t : ℝ := 1
    nuBSMomentTransform β ν t ^ 2 ≠
      ((t / β) ^ (2 * ν) - (t / β) ^ (-(2 * ν)) - 2) / 4 ∧
    4 * nuBSMomentTransform β ν t ^ 2 + 2 ≠
      (t / β) ^ (2 * ν) - (t / β) ^ (-(2 * ν)) := by
  norm_num [nuBSMomentTransform]

private lemma abs_arsinh_le (x : ℝ) : |Real.arsinh x| ≤ |x| := by
  calc |Real.arsinh x|
      ≤ Real.sinh |Real.arsinh x| := Real.self_le_sinh_iff.mpr (abs_nonneg _)
    _ = |Real.sinh (Real.arsinh x)| := (Real.abs_sinh _).symm
    _ = |x| := by rw [Real.sinh_arsinh]

/-- All real-order power moments $t \mapsto t^r$ ($r \in \mathbb{R}$) are integrable under
`nuBSMeasure α β ν` when $\beta > 0$. -/
theorem integrable_rpow_nuBSMeasure {α β ν : ℝ} (hβ : 0 < β) (r : ℝ) :
    Integrable (fun t ↦ t ^ r) (nuBSMeasure α β ν) := by
  have hm_pow : Measurable fun t : ℝ ↦ t ^ r := by fun_prop
  rw [nuBSMeasure_def, integrable_map_measure hm_pow.aestronglyMeasurable
    (measurable_nuBSInvTransform α β ν).aemeasurable]
  let c : ℝ := |r / ν| * (|α| / 2)
  have hdom : Integrable (fun z ↦ β ^ r * (Real.exp (c * z) + Real.exp (-c * z)))
      (gaussianReal 0 1) :=
    ((integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))).const_mul _
  refine hdom.mono' (hm_pow.comp (measurable_nuBSInvTransform α β ν)).aestronglyMeasurable
    (Eventually.of_forall fun z ↦ ?_)
  have hval : (nuBSInvTransform α β ν z) ^ r =
      β ^ r * Real.exp ((r / ν) * Real.arsinh (α * z / 2)) := by
    rw [nuBSInvTransform_eq_exp_arsinh, Real.mul_rpow hβ.le (Real.exp_pos _).le,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    congr 2; ring
  rw [Function.comp_apply, hval, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hβ r), abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hβ r).le
  have hbound : (r / ν) * Real.arsinh (α * z / 2) ≤ c * |z| := by
    calc (r / ν) * Real.arsinh (α * z / 2)
        ≤ |(r / ν) * Real.arsinh (α * z / 2)| := le_abs_self _
      _ = |r / ν| * |Real.arsinh (α * z / 2)| := abs_mul _ _
      _ ≤ |r / ν| * |α * z / 2| := mul_le_mul_of_nonneg_left (abs_arsinh_le _) (abs_nonneg _)
      _ = c * |z| := by
          rw [abs_div (α * z) 2, abs_mul α z, show |(2 : ℝ)| = 2 by norm_num]; dsimp [c]; ring
  calc Real.exp ((r / ν) * Real.arsinh (α * z / 2))
      ≤ Real.exp (c * |z|) := Real.exp_le_exp.mpr hbound
    _ ≤ Real.exp (c * z) + Real.exp (-c * z) := by
        rcases le_total 0 z with hz | hz
        · rw [abs_of_nonneg hz]; linarith [Real.exp_pos (-c * z)]
        · rw [abs_of_nonpos hz, mul_neg, ← neg_mul]; linarith [Real.exp_pos (c * z)]

/-- Scaled power moments $t \mapsto (t / \beta)^r$ ($r \in \mathbb{R}$) are integrable under
`nuBSMeasure α β ν` when $\beta > 0$. -/
theorem integrable_div_rpow_nuBSMeasure {α β ν : ℝ} (hβ : 0 < β) (r : ℝ) :
    Integrable (fun t ↦ (t / β) ^ r) (nuBSMeasure α β ν) := by
  have heq : (fun t ↦ (t / β) ^ r) =ᵐ[nuBSMeasure α β ν] fun t ↦ β ^ (-r) * t ^ r := by
    filter_upwards [ae_pos_nuBSMeasure hβ] with t ht
    rw [Real.div_rpow ht.le hβ.le, Real.rpow_neg hβ.le, div_eq_inv_mul]
  exact Integrable.congr ((integrable_rpow_nuBSMeasure hβ r).const_mul _) heq.symm

/-- Reciprocal scaled moments $(t / \beta)^r$ and $(\beta / t)^r$ have equal expectations under
`nuBSMeasure α β ν` for every real order $r \in \mathbb{R}$. -/
theorem integral_div_rpow_eq_inv_nuBSMeasure {α β ν : ℝ} (hβ : 0 < β) (r : ℝ) :
    ∫ t, (t / β) ^ r ∂nuBSMeasure α β ν = ∫ t, (β / t) ^ r ∂nuBSMeasure α β ν := by
  have hneg : (gaussianReal 0 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  have hm1 : Measurable fun t : ℝ ↦ (t / β) ^ r := by fun_prop
  have hm2 : Measurable fun t : ℝ ↦ (β / t) ^ r := by fun_prop
  rw [nuBSMeasure_def,
    integral_map (measurable_nuBSInvTransform α β ν).aemeasurable hm1.aestronglyMeasurable,
    integral_map (measurable_nuBSInvTransform α β ν).aemeasurable hm2.aestronglyMeasurable]
  have hcomp := integral_map (μ := gaussianReal 0 1) (φ := fun z : ℝ ↦ -z) (by fun_prop)
    (f := fun z ↦ (nuBSInvTransform α β ν z / β) ^ r)
    (hm1.comp (measurable_nuBSInvTransform α β ν)).aestronglyMeasurable
  rw [hneg] at hcomp; rw [hcomp]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp only [nuBSInvTransform_eq_exp_arsinh, mul_neg, neg_div, Real.arsinh_neg,
    mul_div_cancel_left₀ _ hβ.ne', Real.exp_neg]
  congr 1; field_simp [(Real.exp_pos _).ne']

/-- Mean of `nuBSMomentTransform β ν` under `nuBSMeasure α β ν` vanishes. -/
@[simp]
theorem integral_nuBSMomentTransform_nuBSMeasure {α β ν : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hν : 0 < ν) :
    ∫ t, nuBSMomentTransform β ν t ∂nuBSMeasure α β ν = 0 := by
  have h := integral_id_gaussianReal (μ := (0 : ℝ)) (v := ((α / 2) ^ 2).toNNReal)
  rwa [← map_nuBSMomentTransform_nuBSMeasure hα hβ hν,
    integral_map (measurable_nuBSMomentTransform β ν).aemeasurable (by fun_prop)] at h

/-- Second moment of `nuBSMomentTransform β ν` under `nuBSMeasure α β ν` equals $(\alpha / 2)^2$. -/
@[simp]
theorem integral_sq_nuBSMomentTransform_nuBSMeasure {α β ν : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hν : 0 < ν) :
    ∫ t, nuBSMomentTransform β ν t ^ 2 ∂nuBSMeasure α β ν = (α / 2) ^ 2 := by
  have hvar := variance_fun_id_gaussianReal (μ := (0 : ℝ)) (v := ((α / 2) ^ 2).toNNReal)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
    Real.coe_toNNReal _ (sq_nonneg _)] at hvar
  simp only [sub_zero] at hvar
  rwa [← map_nuBSMomentTransform_nuBSMeasure hα hβ hν,
    integral_map (measurable_nuBSMomentTransform β ν).aemeasurable (by fun_prop)] at hvar

/-- Closed-form scaled $(2\nu)$-th moment $\mathbb{E}[(T / \beta)^{2\nu}] = 1 + \alpha^2 / 2$. -/
theorem integral_div_rpow_two_mul_nuBSMeasure {α β ν : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hν : 0 < ν) :
    ∫ t, (t / β) ^ (2 * ν) ∂nuBSMeasure α β ν = 1 + α ^ 2 / 2 := by
  have hi1 := integrable_div_rpow_nuBSMeasure (α := α) (ν := ν) hβ (2 * ν)
  have hi2 := integrable_div_rpow_nuBSMeasure (α := α) (ν := ν) hβ (-(2 * ν))
  have hae : (fun t ↦ 4 * nuBSMomentTransform β ν t ^ 2 + 2) =ᵐ[nuBSMeasure α β ν]
      fun t ↦ (t / β) ^ (2 * ν) + (t / β) ^ (-(2 * ν)) := by
    filter_upwards [ae_pos_nuBSMeasure hβ] with t ht
    exact four_mul_nuBSMomentTransform_sq_add_two hβ ht
  have hae_inv : (fun t ↦ (t / β) ^ (-(2 * ν))) =ᵐ[nuBSMeasure α β ν]
      fun t ↦ (β / t) ^ (2 * ν) := by
    filter_upwards [ae_pos_nuBSMeasure hβ] with t ht
    rw [Real.rpow_neg (div_pos ht hβ).le, ← Real.inv_rpow (div_pos ht hβ).le, inv_div]
  have hsum : ∫ t, (4 * nuBSMomentTransform β ν t ^ 2 + 2) ∂nuBSMeasure α β ν =
      2 * ∫ t, (t / β) ^ (2 * ν) ∂nuBSMeasure α β ν := by
    rw [integral_congr_ae hae, integral_add hi1 hi2, integral_congr_ae hae_inv,
      ← integral_div_rpow_eq_inv_nuBSMeasure hβ (2 * ν), ← two_mul]
  have hsq_int : Integrable (fun t ↦ nuBSMomentTransform β ν t ^ 2) (nuBSMeasure α β ν) := by
    have hmem := (memLp_id_gaussianReal (μ := 0) (v := ((α / 2) ^ 2).toNNReal) 2).integrable_sq
    rwa [← map_nuBSMomentTransform_nuBSMeasure hα hβ hν,
      integrable_map_measure (by fun_prop) (measurable_nuBSMomentTransform β ν).aemeasurable]
      at hmem
  rw [integral_add (hsq_int.const_mul 4) (integrable_const 2), integral_const_mul,
    integral_sq_nuBSMomentTransform_nuBSMeasure hα hβ hν, integral_const, probReal_univ,
    one_smul] at hsum
  linarith

/-- Closed-form raw $(2\nu)$-th moment $\mathbb{E}[T^{2\nu}] = \beta^{2\nu}(1 + \alpha^2 / 2)$,
recovering $\mathbb{E}[T] = \beta(1 + \alpha^2 / 2)$ at $\nu = 1/2$. -/
theorem integral_rpow_two_mul_nuBSMeasure {α β ν : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hν : 0 < ν) :
    ∫ t, t ^ (2 * ν) ∂nuBSMeasure α β ν = β ^ (2 * ν) * (1 + α ^ 2 / 2) := by
  have hae : (fun t ↦ t ^ (2 * ν)) =ᵐ[nuBSMeasure α β ν]
      fun t ↦ β ^ (2 * ν) * (t / β) ^ (2 * ν) := by
    filter_upwards [ae_pos_nuBSMeasure hβ] with t ht
    rw [Real.div_rpow ht.le hβ.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hβ _).ne']
  rw [integral_congr_ae hae, integral_const_mul, integral_div_rpow_two_mul_nuBSMeasure hα hβ hν]

/-! ### 4. Reciprocal invariance property and `ν⁻¹` erratum -/

/-- Exact reciprocal invariance of `nuBSMeasure`: pushing forward by $t \mapsto t^{-1}$ maps
parameters $(\alpha, \beta, \nu)$ to $(\alpha, \beta^{-1}, \nu)$ (preserving $\nu$). -/
@[simp]
theorem map_inv_nuBSMeasure (α β ν : ℝ) :
    (nuBSMeasure α β ν).map Inv.inv = nuBSMeasure α β⁻¹ ν := by
  have hneg : (gaussianReal 0 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
  rw [nuBSMeasure_def, nuBSMeasure_def,
    Measure.map_map measurable_inv (measurable_nuBSInvTransform α β ν)]
  conv_rhs => rw [← hneg, Measure.map_map (measurable_nuBSInvTransform α β⁻¹ ν) (by fun_prop)]
  congr 1; ext z; simp [Function.comp_apply, nuBSInvTransform_neg]

/-- Repaired reciprocal theorem for random variables: if $T$ has law `nuBSMeasure α β ν`, then
$T^{-1}$ has law `nuBSMeasure α β⁻¹ ν`. -/
theorem HasLaw.inv_nuBSMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → ℝ}
    {α β ν : ℝ} (hT : HasLaw T (nuBSMeasure α β ν) P) :
    HasLaw (fun ω ↦ (T ω)⁻¹) (nuBSMeasure α β⁻¹ ν) P :=
  map_inv_nuBSMeasure α β ν ▸ (hasLaw_map measurable_inv.aemeasurable).comp hT

/-- Density change-of-variables identity $f_T(y^{-1}; \alpha, \beta, \nu) \cdot y^{-2} =
f_T(y; \alpha, \beta^{-1}, \nu)$ for $\beta > 0$ and $y > 0$. -/
theorem nuBSPDFReal_inv_mul_jac {α β ν y : ℝ} (hβ : 0 < β) (hy : 0 < y) :
    nuBSPDFReal α β ν y⁻¹ * (1 / y ^ 2) = nuBSPDFReal α β⁻¹ ν y := by
  rw [nuBSPDFReal_of_pos (inv_pos.mpr hy), nuBSPDFReal_of_pos hy]
  have hby : 0 < β * y := mul_pos hβ hy
  have h1 : y⁻¹ / β = (β * y)⁻¹ := by field_simp
  have h2 : β / y⁻¹ = β * y := div_inv_eq_mul β y
  have h3 : y / β⁻¹ = β * y := by rw [div_inv_eq_mul, mul_comm]
  have h4 : β⁻¹ / y = (β * y)⁻¹ := by field_simp
  rw [h1, h2, h3, h4, add_comm (((β * y)⁻¹) ^ (2 * ν))]
  let w := Real.log (β * y)
  have hew : Real.exp w = β * y := Real.exp_log hby
  have hjac : (((β * y)⁻¹) ^ (ν - 1) + (β * y) ^ (ν + 1)) / (β * y ^ 2) =
      ((β * y) ^ (ν - 1) + ((β * y)⁻¹) ^ (ν + 1)) / β⁻¹ := by
    rw [Real.rpow_def_of_pos (inv_pos.mpr hby), Real.rpow_def_of_pos hby,
      Real.rpow_def_of_pos hby, Real.rpow_def_of_pos (inv_pos.mpr hby), Real.log_inv]
    change (Real.exp (-w * (ν - 1)) + Real.exp (w * (ν + 1))) / (β * y ^ 2) =
      (Real.exp (w * (ν - 1)) + Real.exp (-w * (ν + 1))) / β⁻¹
    have h2w : Real.exp (-w - w) = 1 / (β ^ 2 * y ^ 2) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, hew]; field_simp [hβ.ne', hy.ne']
    have ha : Real.exp (-w * (ν - 1)) * Real.exp (-w - w) = Real.exp (-w * (ν + 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hb : Real.exp (w * (ν + 1)) * Real.exp (-w - w) = Real.exp (w * (ν - 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← ha, ← hb, h2w]; field_simp [hβ.ne', hy.ne']; ring
  have hrew : (ν / (α * β * Real.sqrt (2 * Real.pi))) *
      (((β * y)⁻¹) ^ (ν - 1) + (β * y) ^ (ν + 1)) * (1 / y ^ 2) =
      (ν / (α * β⁻¹ * Real.sqrt (2 * Real.pi))) *
      ((β * y) ^ (ν - 1) + ((β * y)⁻¹) ^ (ν + 1)) := by
    calc (ν / (α * β * Real.sqrt (2 * Real.pi))) *
          (((β * y)⁻¹) ^ (ν - 1) + (β * y) ^ (ν + 1)) * (1 / y ^ 2)
        = (ν / (α * Real.sqrt (2 * Real.pi))) *
            ((((β * y)⁻¹) ^ (ν - 1) + (β * y) ^ (ν + 1)) / (β * y ^ 2)) := by ring
      _ = (ν / (α * Real.sqrt (2 * Real.pi))) *
            (((β * y) ^ (ν - 1) + ((β * y)⁻¹) ^ (ν + 1)) / β⁻¹) := by rw [hjac]
      _ = (ν / (α * β⁻¹ * Real.sqrt (2 * Real.pi))) *
            ((β * y) ^ (ν - 1) + ((β * y)⁻¹) ^ (ν + 1)) := by ring
  linear_combination Real.exp (-(1 / (2 * α ^ 2)) *
    ((β * y) ^ (2 * ν) + ((β * y)⁻¹) ^ (2 * ν) - 2)) * hrew

/-- Counterexample to the literal $\nu^{-1}$ exponent in the reciprocal statement: at
$(\alpha, \beta, \nu) = (1, 1, 1/2)$ (satisfying $\alpha > 0$, $\beta > 0$, $0 < \nu < 1$), the
pushforward of `nuBSMeasure 1 1 (1/2)` under $t \mapsto t^{-1}$ does not equal
`nuBSMeasure 1 1⁻¹ (1/2)⁻¹`. -/
theorem map_inv_nuBSMeasure_ne_inv_nu :
    (nuBSMeasure 1 1 (1 / 2)).map Inv.inv ≠ nuBSMeasure 1 (1 : ℝ)⁻¹ ((1 : ℝ) / 2)⁻¹ := by
  rw [map_inv_nuBSMeasure, inv_one, one_div, inv_inv]
  intro hEq
  have hcdf := congrArg (fun μ ↦ cdf μ 2) hEq
  rw [cdf_nuBSMeasure_of_pos zero_lt_one zero_lt_one (by norm_num) zero_lt_two,
    cdf_nuBSMeasure_of_pos zero_lt_one zero_lt_one zero_lt_two zero_lt_two] at hcdf
  have hinj := (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).injective hcdf
  have hlhs : nuBSTransform 1 1 (2⁻¹) 2 < 2 := by
    rw [nuBSTransform, div_one, div_one]
    have hlt : (2 : ℝ) ^ (2⁻¹ : ℝ) < (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num)
    have hpos : 0 < ((1 : ℝ) / 2) ^ (2⁻¹ : ℝ) := by positivity
    rw [Real.rpow_one] at hlt; linarith
  have hrhs : nuBSTransform 1 1 2 2 = 15 / 4 := by rw [nuBSTransform]; norm_num
  linarith

/-! ### 5. Maximum likelihood estimation and $\beta$-score erratum -/

/-- Sample likelihood function $L(\alpha, \beta, \nu) = \prod_{i=1}^n f(t_i; \alpha, \beta, \nu)$
for an $n$-observation sample `t : Fin n → ℝ`. -/
def nuBSLikelihood (n : ℕ) (t : Fin n → ℝ) (α β ν : ℝ) : ℝ :=
  ∏ i, nuBSPDFReal α β ν (t i)

/-- Definitional expansion of `nuBSLikelihood`. -/
theorem nuBSLikelihood_def (n : ℕ) (t : Fin n → ℝ) (α β ν : ℝ) :
    nuBSLikelihood n t α β ν = ∏ i, nuBSPDFReal α β ν (t i) := by rfl

/-- Expanded product-exponential form of `nuBSLikelihood` for positive observations $t_i > 0$. -/
theorem nuBSLikelihood_eq_of_pos {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) (α β ν : ℝ) :
    nuBSLikelihood n t α β ν =
      (ν / (α * β * Real.sqrt (2 * Real.pi))) ^ n *
        Real.exp (-(1 / (2 * α ^ 2)) *
          ∑ i, ((t i / β) ^ (2 * ν) + (β / t i) ^ (2 * ν) - 2)) *
        ∏ i, ((t i / β) ^ (ν - 1) + (β / t i) ^ (ν + 1)) := by
  rw [nuBSLikelihood]
  have hterm : ∀ i, nuBSPDFReal α β ν (t i) =
      (ν / (α * β * Real.sqrt (2 * Real.pi))) *
        Real.exp (-(1 / (2 * α ^ 2)) * ((t i / β) ^ (2 * ν) + (β / t i) ^ (2 * ν) - 2)) *
        ((t i / β) ^ (ν - 1) + (β / t i) ^ (ν + 1)) := fun i ↦ by
    rw [nuBSPDFReal_of_pos (ht i)]; ring
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.mul_sum]

/-- Negative-exponent power form of `nuBSLikelihood` for $\beta > 0$ and $t_i > 0$. -/
theorem nuBSLikelihood_eq_rpow_neg {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) {β : ℝ}
    (hβ : 0 < β) (α ν : ℝ) :
    nuBSLikelihood n t α β ν =
      (ν / (α * β * Real.sqrt (2 * Real.pi))) ^ n *
        Real.exp (-(1 / (2 * α ^ 2)) *
          ∑ i, ((t i / β) ^ (2 * ν) + (t i / β) ^ (-(2 * ν)) - 2)) *
        ∏ i, ((t i / β) ^ (ν - 1) + (t i / β) ^ (-(ν + 1))) := by
  rw [nuBSLikelihood_eq_of_pos ht]
  simp_rw [rpow_neg_div_eq (ht _) hβ]

/-- Sample log-likelihood function $\ell(\alpha, \beta, \nu)$ for an $n$-observation sample
`t : Fin n → ℝ`. -/
def nuBSLogLikelihood (n : ℕ) (t : Fin n → ℝ) (α β ν : ℝ) : ℝ :=
  (n : ℝ) * Real.log ν - (n : ℝ) * Real.log α - (n : ℝ) * Real.log β -
    ((n : ℝ) / 2) * Real.log (2 * Real.pi) -
    (1 / (2 * α ^ 2)) * ∑ i, ((t i / β) ^ (2 * ν) + (β / t i) ^ (2 * ν) - 2) +
    ∑ i, Real.log ((t i / β) ^ (ν - 1) + (β / t i) ^ (ν + 1))

/-- Definitional expansion of `nuBSLogLikelihood`. -/
theorem nuBSLogLikelihood_def (n : ℕ) (t : Fin n → ℝ) (α β ν : ℝ) :
    nuBSLogLikelihood n t α β ν =
      (n : ℝ) * Real.log ν - (n : ℝ) * Real.log α - (n : ℝ) * Real.log β -
        ((n : ℝ) / 2) * Real.log (2 * Real.pi) -
        (1 / (2 * α ^ 2)) * ∑ i, ((t i / β) ^ (2 * ν) + (β / t i) ^ (2 * ν) - 2) +
        ∑ i, Real.log ((t i / β) ^ (ν - 1) + (β / t i) ^ (ν + 1)) := by rfl

/-- Negative-exponent power form of `nuBSLogLikelihood` for $\beta > 0$ and $t_i > 0$. -/
theorem nuBSLogLikelihood_eq_rpow_neg {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, 0 < t i) {β : ℝ}
    (hβ : 0 < β) (α ν : ℝ) :
    nuBSLogLikelihood n t α β ν =
      (n : ℝ) * Real.log ν - (n : ℝ) * Real.log α - (n : ℝ) * Real.log β -
        ((n : ℝ) / 2) * Real.log (2 * Real.pi) -
        (1 / (2 * α ^ 2)) * ∑ i, ((t i / β) ^ (2 * ν) + (t i / β) ^ (-(2 * ν)) - 2) +
        ∑ i, Real.log ((t i / β) ^ (ν - 1) + (t i / β) ^ (-(ν + 1))) := by
  rw [nuBSLogLikelihood]; simp_rw [rpow_neg_div_eq (ht _) hβ]

/-- Exact agreement `Real.log (nuBSLikelihood n t α β ν) = nuBSLogLikelihood n t α β ν` for
$\alpha, \beta, \nu > 0$ and positive sample points $t_i > 0$. -/
theorem log_nuBSLikelihood_eq {n : ℕ} {t : Fin n → ℝ} {α β ν : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hν : 0 < ν) (ht : ∀ i, 0 < t i) :
    Real.log (nuBSLikelihood n t α β ν) = nuBSLogLikelihood n t α β ν := by
  have hs_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
  have hc_pos : 0 < ν / (α * β * Real.sqrt (2 * Real.pi)) := by positivity
  have hj_pos : ∀ i, 0 < (t i / β) ^ (ν - 1) + (β / t i) ^ (ν + 1) := fun i ↦
    add_pos (Real.rpow_pos_of_pos (div_pos (ht i) hβ) _)
      (Real.rpow_pos_of_pos (div_pos hβ (ht i)) _)
  have hp_pos : 0 < ∏ i, ((t i / β) ^ (ν - 1) + (β / t i) ^ (ν + 1)) :=
    Finset.prod_pos fun i _ ↦ hj_pos i
  rw [nuBSLikelihood_eq_of_pos ht, Real.log_mul (mul_pos (pow_pos hc_pos n) (Real.exp_pos _)).ne'
    hp_pos.ne', Real.log_mul (pow_pos hc_pos n).ne' (Real.exp_pos _).ne', Real.log_pow,
    Real.log_exp, Real.log_prod (fun i _ ↦ (hj_pos i).ne'),
    Real.log_div hν.ne' (by positivity), Real.log_mul (mul_pos hα hβ).ne' hs_pos.ne',
    Real.log_mul hα.ne' hβ.ne', Real.log_sqrt Real.two_pi_pos.le, nuBSLogLikelihood]
  ring

/-- Partial derivative of `nuBSLogLikelihood` with respect to $\alpha > 0$. -/
theorem hasDerivAt_nuBSLogLikelihood_alpha {n : ℕ} (t : Fin n → ℝ) {α : ℝ} (hα : 0 < α)
    (β ν : ℝ) :
    HasDerivAt (fun a ↦ nuBSLogLikelihood n t a β ν)
      (-(n : ℝ) / α +
        (1 / α ^ 3) * ∑ i, ((t i / β) ^ (2 * ν) + (β / t i) ^ (2 * ν) - 2)) α := by
  let S := ∑ i, ((t i / β) ^ (2 * ν) + (β / t i) ^ (2 * ν) - 2)
  have hlog : HasDerivAt (fun a ↦ (n : ℝ) * Real.log a) ((n : ℝ) / α) α := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hα.ne').const_mul (n : ℝ)
  have hinv2 : HasDerivAt (fun a : ℝ ↦ (1 / (2 * a ^ 2)) * S) (-(1 / α ^ 3) * S) α := by
    have hsq : HasDerivAt (fun a : ℝ ↦ 2 * a ^ 2) (4 * α) α :=
      (((hasDerivAt_id' α).pow 2).const_mul (2 : ℝ)).congr_deriv (by ring)
    convert (hsq.inv (by positivity : (2 : ℝ) * α ^ 2 ≠ 0)).mul_const S using 1
    · ext a; simp [one_div]
    · field_simp [hα.ne']; ring
  have hsub1 := (((hasDerivAt_const α ((n : ℝ) * Real.log ν)).sub hlog).sub_const
    ((n : ℝ) * Real.log β)).sub_const (((n : ℝ) / 2) * Real.log (2 * Real.pi))
  convert (hsub1.sub hinv2).add_const
      (∑ i, Real.log ((t i / β) ^ (ν - 1) + (β / t i) ^ (ν + 1))) using 1
  · ext a; rfl
  · dsimp [S]; ring

/-- Closed-form maximum likelihood estimator for $\alpha$ at fixed $(\beta, \nu)$:
$\hat{\alpha}(\beta, \nu) =
\sqrt{\frac{1}{n} \sum_{i=1}^n ((t_i / \beta)^{2\nu} + (\beta / t_i)^{2\nu} - 2)}$. -/
def nuBSMLEAlpha (n : ℕ) (t : Fin n → ℝ) (β ν : ℝ) : ℝ :=
  Real.sqrt ((1 / (n : ℝ)) * ∑ i, ((t i / β) ^ (2 * ν) + (β / t i) ^ (2 * ν) - 2))

/-- Definitional expansion of `nuBSMLEAlpha`. -/
theorem nuBSMLEAlpha_def (n : ℕ) (t : Fin n → ℝ) (β ν : ℝ) :
    nuBSMLEAlpha n t β ν =
      Real.sqrt ((1 / (n : ℝ)) * ∑ i, ((t i / β) ^ (2 * ν) + (β / t i) ^ (2 * ν) - 2)) := by rfl

private lemma sum_alpha_term_eq_sq {n : ℕ} {t : Fin n → ℝ} {β ν : ℝ} (hβ : 0 < β)
    (ht : ∀ i, 0 < t i) :
    ∑ i, ((t i / β) ^ (2 * ν) + (β / t i) ^ (2 * ν) - 2) =
      ∑ i, ((t i / β) ^ ν - (β / t i) ^ ν) ^ 2 :=
  Finset.sum_congr rfl fun i _ ↦ by
    rw [show β / t i = (t i / β)⁻¹ from (inv_div (t i) β).symm,
      sq_rpow_sub_rpow_eq (div_pos (ht i) hβ)]

/-- Strict positivity of `nuBSMLEAlpha n t β ν` whenever at least one observation satisfies
$t_i \ne \beta$. -/
theorem nuBSMLEAlpha_pos {n : ℕ} {t : Fin n → ℝ} {β ν : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (ht : ∀ i, 0 < t i) (hne : ∃ i, t i ≠ β) :
    0 < nuBSMLEAlpha n t β ν := by
  obtain ⟨i₀, hi₀⟩ := hne
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i₀)
  rw [nuBSMLEAlpha, sum_alpha_term_eq_sq hβ ht, Real.sqrt_pos]
  refine mul_pos (by positivity)
    (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ _, ?_⟩)
  refine sq_pos_of_ne_zero (sub_ne_zero.mpr fun hEq ↦ hi₀ ?_)
  have hlog := congrArg Real.log hEq
  rw [Real.log_rpow (div_pos (ht i₀) hβ), Real.log_rpow (div_pos hβ (ht i₀)),
    show β / t i₀ = (t i₀ / β)⁻¹ from (inv_div (t i₀) β).symm, Real.log_inv, mul_neg] at hlog
  have hlog0 : Real.log (t i₀ / β) = 0 :=
    (mul_eq_zero.mp (by linarith : ν * Real.log (t i₀ / β) = 0)).resolve_left hν.ne'
  have hdiv1 : t i₀ / β = 1 := by
    rw [← Real.exp_log (div_pos (ht i₀) hβ), hlog0, Real.exp_zero]
  exact (div_eq_one_iff_eq hβ.ne').mp hdiv1

/-- Critical-point equivalence for the $\alpha$-score equation on $(0, \infty)$: the partial
derivative of `nuBSLogLikelihood` with respect to $\alpha > 0$ vanishes if and only if
$\alpha = \mathrm{nuBSMLEAlpha}(n, t, \beta, \nu)$. -/
theorem nuBSLogLikelihood_alpha_deriv_eq_zero_iff {n : ℕ} {t : Fin n → ℝ} {α β ν : ℝ}
    (hn : 0 < n) (hα : 0 < α) (hβ : 0 < β) (ht : ∀ i, 0 < t i) :
    deriv (fun a ↦ nuBSLogLikelihood n t a β ν) α = 0 ↔ α = nuBSMLEAlpha n t β ν := by
  rw [(hasDerivAt_nuBSLogLikelihood_alpha t hα β ν).deriv]
  let S := ∑ i, ((t i / β) ^ (2 * ν) + (β / t i) ^ (2 * ν) - 2)
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]; rw [sum_alpha_term_eq_sq hβ ht]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hiff1 : -(n : ℝ) / α + (1 / α ^ 3) * S = 0 ↔ α ^ 2 = (1 / (n : ℝ)) * S := by
    constructor
    · intro h
      have h1 : (-(n : ℝ) * α ^ 2 + S) / α ^ 3 = 0 := by rw [← h]; field_simp [hα.ne']
      have h2 : -(n : ℝ) * α ^ 2 + S = 0 := (div_eq_zero_iff.mp h1).resolve_right (by positivity)
      field_simp [hn_pos.ne']; linarith
    · intro h
      have hS : S = (n : ℝ) * α ^ 2 := by field_simp [hn_pos.ne'] at h; linarith
      rw [hS]; field_simp [hα.ne']; ring
  rw [hiff1, nuBSMLEAlpha]
  change α ^ 2 = (1 / (n : ℝ)) * S ↔ α = Real.sqrt ((1 / (n : ℝ)) * S)
  refine ⟨fun h ↦ by rw [← Real.sqrt_sq hα.le, h], fun h ↦ ?_⟩
  rw [h, Real.sq_sqrt (mul_nonneg (by positivity) hS_nonneg)]

/-- Unique global maximization of `nuBSLogLikelihood` over $\alpha \in (0, \infty)$ at
`nuBSMLEAlpha n t β ν` whenever at least one observation satisfies $t_i \ne \beta$. -/
theorem nuBSLogLikelihood_lt_at_nuBSMLEAlpha {n : ℕ} {t : Fin n → ℝ} {α β ν : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hν : 0 < ν) (ht : ∀ i, 0 < t i) (hne : ∃ i, t i ≠ β)
    (hα_ne : α ≠ nuBSMLEAlpha n t β ν) :
    nuBSLogLikelihood n t α β ν < nuBSLogLikelihood n t (nuBSMLEAlpha n t β ν) β ν := by
  have hα₀ : 0 < nuBSMLEAlpha n t β ν := nuBSMLEAlpha_pos hβ hν ht hne
  obtain ⟨i₀, _⟩ := hne
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ i₀)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set α₀ := nuBSMLEAlpha n t β ν
  let S := ∑ i, ((t i / β) ^ (2 * ν) + (β / t i) ^ (2 * ν) - 2)
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]; rw [sum_alpha_term_eq_sq hβ ht]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_eq : S = (n : ℝ) * α₀ ^ 2 := by
    have hsq : α₀ ^ 2 = (1 / (n : ℝ)) * S :=
      Real.sq_sqrt (mul_nonneg (by positivity) hS_nonneg)
    field_simp [hn_pos.ne'] at hsq; linarith
  have hdiff : nuBSLogLikelihood n t α₀ β ν - nuBSLogLikelihood n t α β ν =
      ((n : ℝ) / 2) * (Real.log (α ^ 2 / α₀ ^ 2) + α₀ ^ 2 / α ^ 2 - 1) := by
    unfold nuBSLogLikelihood
    change ((n : ℝ) * Real.log ν - (n : ℝ) * Real.log α₀ - (n : ℝ) * Real.log β -
        ((n : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / (2 * α₀ ^ 2)) * S + _) -
      ((n : ℝ) * Real.log ν - (n : ℝ) * Real.log α - (n : ℝ) * Real.log β -
        ((n : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / (2 * α ^ 2)) * S + _) = _
    rw [hS_eq, Real.log_div (pow_pos hα 2).ne' (pow_pos hα₀ 2).ne', Real.log_pow, Real.log_pow]
    field_simp [hα.ne', hα₀.ne']; ring
  have hratio_ne : α₀ ^ 2 / α ^ 2 ≠ 1 := fun h1 ↦ hα_ne <| by
    have := (div_eq_one_iff_eq (pow_pos hα 2).ne').mp h1; nlinarith
  have hlog_lt := Real.log_lt_sub_one_of_pos (by positivity : 0 < α₀ ^ 2 / α ^ 2) hratio_ne
  have hlog_inv : Real.log (α ^ 2 / α₀ ^ 2) = -Real.log (α₀ ^ 2 / α ^ 2) := by
    rw [← inv_div, Real.log_inv]
  have hpos : 0 < nuBSLogLikelihood n t α₀ β ν - nuBSLogLikelihood n t α β ν := by
    rw [hdiff]; exact mul_pos (by positivity) (by rw [hlog_inv]; linarith)
  linarith

/-- Repaired partial derivative of `nuBSLogLikelihood` with respect to $\beta > 0$ for positive
observations $t_i > 0$. -/
theorem hasDerivAt_nuBSLogLikelihood_beta {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, 0 < t i)
    (α : ℝ) {β : ℝ} (hβ : 0 < β) (ν : ℝ) :
    HasDerivAt (fun b ↦ nuBSLogLikelihood n t α b ν)
      (-(n : ℝ) / β -
        (ν / α ^ 2) * ∑ i, (β ^ (2 * ν - 1) / (t i) ^ (2 * ν) -
          (t i) ^ (2 * ν) / β ^ (2 * ν + 1)) +
        ∑ i, (((ν + 1) * β ^ ν / (t i) ^ (ν + 1) -
          (ν - 1) * (t i) ^ (ν - 1) / β ^ ν) /
          ((t i / β) ^ (ν - 1) + (β / t i) ^ (ν + 1)))) β := by
  have hlog_b : HasDerivAt (fun b ↦ (n : ℝ) * Real.log b) ((n : ℝ) / β) β := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hβ.ne').const_mul (n : ℝ)
  have hterm_q : ∀ i, HasDerivAt
      (fun b ↦ (t i / b) ^ (2 * ν) + (b / t i) ^ (2 * ν) - 2)
      (2 * ν * (β ^ (2 * ν - 1) / (t i) ^ (2 * ν) -
        (t i) ^ (2 * ν) / β ^ (2 * ν + 1))) β := fun i ↦ by
    have hd1 : HasDerivAt (fun b : ℝ ↦ (t i) ^ (2 * ν) * b ^ (-(2 * ν)))
        (-(2 * ν) * (t i) ^ (2 * ν) / β ^ (2 * ν + 1)) β := by
      refine (((hasDerivAt_id' β).rpow_const (p := -(2 * ν)) (Or.inl hβ.ne')).const_mul
        ((t i) ^ (2 * ν))).congr_deriv ?_
      rw [show -(2 * ν) - 1 = -(2 * ν + 1) by ring, Real.rpow_neg hβ.le]; ring
    have hd2 : HasDerivAt (fun b : ℝ ↦ ((t i) ^ (2 * ν))⁻¹ * b ^ (2 * ν))
        (2 * ν * β ^ (2 * ν - 1) / (t i) ^ (2 * ν)) β :=
      (((hasDerivAt_id' β).rpow_const (p := 2 * ν) (Or.inl hβ.ne')).const_mul
        (((t i) ^ (2 * ν))⁻¹)).congr_deriv (by ring)
    refine (((hd1.add hd2).sub_const 2).congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    simp only [Pi.add_apply]
    rw [Real.div_rpow (ht i).le hb.le, Real.div_rpow hb.le (ht i).le, Real.rpow_neg hb.le,
      div_eq_mul_inv, div_eq_inv_mul]
  have hsum_q : HasDerivAt
      (fun b ↦ (1 / (2 * α ^ 2)) * ∑ i, ((t i / b) ^ (2 * ν) + (b / t i) ^ (2 * ν) - 2))
      ((ν / α ^ 2) * ∑ i, (β ^ (2 * ν - 1) / (t i) ^ (2 * ν) -
        (t i) ^ (2 * ν) / β ^ (2 * ν + 1))) β := by
    refine ((HasDerivAt.fun_sum fun i _ ↦ hterm_q i).const_mul
      (1 / (2 * α ^ 2))).congr_deriv ?_
    rw [← Finset.mul_sum]; ring
  have hterm_j : ∀ i, HasDerivAt
      (fun b ↦ Real.log ((t i / b) ^ (ν - 1) + (b / t i) ^ (ν + 1)))
      (((ν + 1) * β ^ ν / (t i) ^ (ν + 1) - (ν - 1) * (t i) ^ (ν - 1) / β ^ ν) /
        ((t i / β) ^ (ν - 1) + (β / t i) ^ (ν + 1))) β := fun i ↦ by
    have hd1 : HasDerivAt (fun b : ℝ ↦ (t i) ^ (ν - 1) * b ^ (1 - ν))
        (-(ν - 1) * (t i) ^ (ν - 1) / β ^ ν) β := by
      refine (((hasDerivAt_id' β).rpow_const (p := 1 - ν) (Or.inl hβ.ne')).const_mul
        ((t i) ^ (ν - 1))).congr_deriv ?_
      rw [show 1 - ν - 1 = -ν by ring, Real.rpow_neg hβ.le]; ring
    have hd2 : HasDerivAt (fun b : ℝ ↦ ((t i) ^ (ν + 1))⁻¹ * b ^ (ν + 1))
        ((ν + 1) * β ^ ν / (t i) ^ (ν + 1)) β := by
      refine (((hasDerivAt_id' β).rpow_const (p := ν + 1) (Or.inl hβ.ne')).const_mul
        (((t i) ^ (ν + 1))⁻¹)).congr_deriv ?_
      rw [add_sub_cancel_right]; ring
    have hinner : HasDerivAt (fun b ↦ (t i / b) ^ (ν - 1) + (b / t i) ^ (ν + 1))
        ((ν + 1) * β ^ ν / (t i) ^ (ν + 1) - (ν - 1) * (t i) ^ (ν - 1) / β ^ ν) β := by
      refine ((hd1.add hd2).congr_of_eventuallyEq ?_).congr_deriv (by ring)
      filter_upwards [Ioi_mem_nhds hβ] with b hb
      simp only [Pi.add_apply]
      rw [Real.div_rpow (ht i).le hb.le, Real.div_rpow hb.le (ht i).le,
        div_eq_mul_inv, div_eq_inv_mul, ← Real.rpow_neg hb.le, show -(ν - 1) = 1 - ν by ring]
    have hj_pos : 0 < (t i / β) ^ (ν - 1) + (β / t i) ^ (ν + 1) :=
      add_pos (Real.rpow_pos_of_pos (div_pos (ht i) hβ) _)
        (Real.rpow_pos_of_pos (div_pos hβ (ht i)) _)
    exact hinner.log hj_pos.ne'
  have hsum_j := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm_j i
  have hconst := hasDerivAt_const β ((n : ℝ) * Real.log ν - (n : ℝ) * Real.log α)
  have hsub := ((hconst.sub hlog_b).sub_const (((n : ℝ) / 2) * Real.log (2 * Real.pi))).sub hsum_q
  convert hsub.add hsum_j using 1
  · ext b; rfl
  · ring

/-- Counterexample to the literal $\beta$-score equation: at $n = 1$, $t_1 = 1$,
$(\alpha, \beta, \nu) = (1, 1, 1/2)$ (satisfying $\alpha > 0$, $\beta > 0$, $0 < \nu < 1$,
$t_1 > 0$), the true $\beta$-derivative of `nuBSLogLikelihood` vanishes, whereas the paper's
score expression evaluates to $1 \ne 0$. -/
theorem beta_score_paper_line247_false :
    let t : Fin 1 → ℝ := fun _ ↦ 1
    let α : ℝ := 1
    let β : ℝ := 1
    let ν : ℝ := 1 / 2
    let paperExpr : ℝ :=
      (1 : ℝ) / β +
        (ν / α ^ 2) * ∑ i : Fin 1, (β ^ (2 * ν - 1) / (t i) ^ (2 * ν) -
          (t i) ^ (2 * ν) / β ^ (2 * ν + 1)) +
        (ν + 1) * ∑ i : Fin 1, (((β ^ ν / (t i) ^ (ν + 1) -
          (t i) ^ (ν - 1) / β ^ ν)) /
          ((t i / β) ^ (ν - 1) + (β / t i) ^ (ν + 1)))
    deriv (fun b ↦ nuBSLogLikelihood 1 t α b ν) β = 0 ∧ paperExpr = 1 ∧
      ¬ (deriv (fun b ↦ nuBSLogLikelihood 1 t α b ν) β = 0 → paperExpr = 0) := by
  intro t α β ν paperExpr
  have hd := (hasDerivAt_nuBSLogLikelihood_beta (t := t) (fun _ ↦ zero_lt_one) α
    (by norm_num : (0 : ℝ) < β) ν).deriv
  have hd0 : deriv (fun b ↦ nuBSLogLikelihood 1 t α b ν) β = 0 := by
    rw [hd]; norm_num [t, α, β, ν]
  have hp1 : paperExpr = 1 := by simp [paperExpr, t, α, β, ν]
  exact ⟨hd0, hp1, by rw [hd0, hp1]; norm_num⟩

/-- Partial derivative of `nuBSLogLikelihood` with respect to $\nu > 0$ for $\beta > 0$ and
positive observations $t_i > 0$. -/
theorem hasDerivAt_nuBSLogLikelihood_nu {n : ℕ} {t : Fin n → ℝ} (ht : ∀ i, 0 < t i)
    (α : ℝ) {β : ℝ} (hβ : 0 < β) {ν : ℝ} (hν : 0 < ν) :
    HasDerivAt (fun v ↦ nuBSLogLikelihood n t α β v)
      ((n : ℝ) / ν -
        (1 / α ^ 2) * ∑ i, ((t i / β) ^ (2 * ν) * Real.log (t i / β) +
          (β / t i) ^ (2 * ν) * Real.log (β / t i)) +
        ∑ i, (((t i / β) ^ (ν - 1) * Real.log (t i / β) +
          (β / t i) ^ (ν + 1) * Real.log (β / t i)) /
          ((t i / β) ^ (ν - 1) + (β / t i) ^ (ν + 1)))) ν := by
  have hlog_v : HasDerivAt (fun v ↦ (n : ℝ) * Real.log v) ((n : ℝ) / ν) ν := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hν.ne').const_mul (n : ℝ)
  have hterm_q : ∀ i, HasDerivAt
      (fun v ↦ (t i / β) ^ (2 * v) + (β / t i) ^ (2 * v) - 2)
      (2 * ((t i / β) ^ (2 * ν) * Real.log (t i / β) +
        (β / t i) ^ (2 * ν) * Real.log (β / t i))) ν := fun i ↦ by
    have h2v : HasDerivAt (fun v : ℝ ↦ 2 * v) 2 ν := by
      simpa using (hasDerivAt_id' ν).const_mul (2 : ℝ)
    exact (((h2v.const_rpow (div_pos (ht i) hβ)).add
      (h2v.const_rpow (div_pos hβ (ht i)))).sub_const 2).congr_deriv (by ring)
  have hsum_q : HasDerivAt
      (fun v ↦ (1 / (2 * α ^ 2)) * ∑ i, ((t i / β) ^ (2 * v) + (β / t i) ^ (2 * v) - 2))
      ((1 / α ^ 2) * ∑ i, ((t i / β) ^ (2 * ν) * Real.log (t i / β) +
        (β / t i) ^ (2 * ν) * Real.log (β / t i))) ν := by
    refine ((HasDerivAt.fun_sum fun i _ ↦ hterm_q i).const_mul
      (1 / (2 * α ^ 2))).congr_deriv ?_
    rw [← Finset.mul_sum]; ring
  have hterm_j : ∀ i, HasDerivAt
      (fun v ↦ Real.log ((t i / β) ^ (v - 1) + (β / t i) ^ (v + 1)))
      (((t i / β) ^ (ν - 1) * Real.log (t i / β) +
        (β / t i) ^ (ν + 1) * Real.log (β / t i)) /
        ((t i / β) ^ (ν - 1) + (β / t i) ^ (ν + 1))) ν := fun i ↦ by
    have hd1 := ((hasDerivAt_id' ν).sub_const 1).const_rpow (div_pos (ht i) hβ)
    have hd2 := ((hasDerivAt_id' ν).add_const 1).const_rpow (div_pos hβ (ht i))
    have hj_pos : 0 < (t i / β) ^ (ν - 1) + (β / t i) ^ (ν + 1) :=
      add_pos (Real.rpow_pos_of_pos (div_pos (ht i) hβ) _)
        (Real.rpow_pos_of_pos (div_pos hβ (ht i)) _)
    exact ((hd1.add hd2).log hj_pos.ne').congr_deriv (by simp only [Pi.add_apply]; ring)
  have hsum_j := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm_j i
  have hsub := (((hlog_v.sub_const ((n : ℝ) * Real.log α)).sub_const
    ((n : ℝ) * Real.log β)).sub_const (((n : ℝ) / 2) * Real.log (2 * Real.pi))).sub hsum_q
  exact (hsub.add hsum_j).congr_deriv (by ring)

end Papers.arxiv_2109_00880
