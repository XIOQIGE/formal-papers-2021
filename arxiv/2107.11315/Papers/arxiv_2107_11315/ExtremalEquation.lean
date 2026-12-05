/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Llinares, "Norms of inclusions
   between some spaces of analytic functions", arXiv:2107.11315,
   https://arxiv.org/abs/2107.11315, DOI: https://doi.org/10.1007/s43037-021-00161-7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Bloch
public import Papers.arxiv_2107_11315.WeightedBergman
public import Papers.arxiv_2107_11315.BlochCompactness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Strict Conformal Invariance and the Extremal Integral Equation

Formalizes strict conformal invariance of the Bloch seminorm under involutive unit-disc Möbius
automorphisms $\varphi_a(z) = (a - z)/(1 - \bar{a} z)$ (`Complex.diskMoebius`), the weighted
Bergman change-of-variables formula for $g_a = f \circ \varphi_a - f(a)$, and the Euler–Lagrange
integral equation satisfied by extremal functions $f \in \mathscr{B}$ with $f(0) = 0$ and
$\|f\|_{A_\alpha^p} = \tilde{C}_\alpha(p) \|f\|_{\mathscr{B}}$ for $\alpha > -1$ and $p > 1$.

## Main declarations

* `Papers.arxiv_2107_11315.compDiskMoebius`,
  `Papers.arxiv_2107_11315.compDiskMoebius_def`,
  `Papers.arxiv_2107_11315.compDiskMoebius_apply_of_mem`,
  `Papers.arxiv_2107_11315.seminorm_compDiskMoebius`:
  composition with `Complex.diskMoebius a` on `Complex.DiskBlochSpace` and strict conformal
  invariance of `Complex.DiskBlochSpace.seminorm`.
* `Papers.arxiv_2107_11315.extremalVariation`,
  `Papers.arxiv_2107_11315.extremalVariation_def`,
  `Papers.arxiv_2107_11315.extremalVariation_apply_of_mem`,
  `Papers.arxiv_2107_11315.extremalVariation_zero`,
  `Papers.arxiv_2107_11315.norm_extremalVariation`:
  the extremal variation $g_a(z) = f(\varphi_a(z)) - f(a)$ vanishing at $0$ with norm equal to
  `f.seminorm`.
* `Papers.arxiv_2107_11315.integral_norm_rpow_extremalVariation`:
  weighted Bergman change-of-variables identity for $g_a$ against
  `Complex.normalizedWeightedDiskAreaMeasure α`.
* `Papers.arxiv_2107_11315.extremal_integral_equation`:
  the integral functional equation satisfied by normalized extremal Bloch functions
  (`blochToNormalizedBergman`) for $\alpha > -1$ and $p > 1$.

## Source correspondence

* `NormsOfInclusionsBetweenSomeSpacesOfAnalyticFunctions.tex`
  (`arXiv:2107.11315`, lines 607--674): strict conformal invariance of the Bloch seminorm,
  variation $g_a = f \circ \varphi_a - f(a)$, change of variables in $A_\alpha^p(\mathbb{D})$,
  and the extremal integral equation (Theorem 3.10).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate

namespace Papers.arxiv_2107_11315

/-! ### 1. Strict Conformal Invariance of the Bloch Seminorm -/

section ConformalInvariance

private lemma one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]

private lemma norm_deriv_diskMoebius {a z : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (Complex.diskMoebius a) z‖ = (1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ^ 2 := by
  rw [deriv_diskMoebius ha hz, norm_div, norm_neg, norm_pow,
    Complex.norm_of_nonneg (one_sub_norm_sq_pos ha).le]

private lemma one_sub_sq_mul_norm_deriv_diskMoebius {a z : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv (Complex.diskMoebius a) z‖ =
      1 - ‖Complex.diskMoebius a z‖ ^ 2 := by
  rw [norm_deriv_diskMoebius ha hz,
    Complex.one_sub_norm_diskMoebius_sq (Complex.one_sub_star_mul_ne_zero_of_mem_ball ha hz)]
  ring

private lemma one_sub_sq_mul_norm_deriv_comp_diskMoebius
    (f : Complex.DiskBlochSpace) {a z : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv (fun w ↦ f (Complex.diskMoebius a w)) z‖ =
      (1 - ‖Complex.diskMoebius a z‖ ^ 2) * ‖deriv f (Complex.diskMoebius a z)‖ := by
  have hφ_at : DifferentiableAt ℂ (Complex.diskMoebius a) z :=
    (Complex.differentiableOn_diskMoebius ha).differentiableAt (isOpen_ball.mem_nhds hz)
  have hf_at : DifferentiableAt ℂ f (Complex.diskMoebius a z) :=
    f.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (Complex.mapsTo_ball_diskMoebius ha hz))
  have hd : deriv (fun w ↦ f (Complex.diskMoebius a w)) z =
      deriv f (Complex.diskMoebius a z) * deriv (Complex.diskMoebius a) z :=
    (hf_at.hasDerivAt.comp z hφ_at.hasDerivAt).deriv
  rw [hd, norm_mul, mul_left_comm, one_sub_sq_mul_norm_deriv_diskMoebius ha hz, mul_comm]

private lemma differentiableOn_comp_diskMoebius (f : Complex.DiskBlochSpace)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (fun z ↦ f (Complex.diskMoebius a z)) (ball (0 : ℂ) 1) :=
  f.differentiableOn.comp (Complex.differentiableOn_diskMoebius ha)
    (Complex.mapsTo_ball_diskMoebius ha)

private lemma satisfiesBlochBound_comp_diskMoebius (f : Complex.DiskBlochSpace)
    {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    Complex.SatisfiesBlochBound (fun z ↦ f (Complex.diskMoebius a z)) := by
  refine ⟨f.seminorm, fun z hz ↦ ?_⟩
  rw [one_sub_sq_mul_norm_deriv_comp_diskMoebius f ha hz]
  exact f.one_sub_sq_mul_norm_deriv_le_seminorm (Complex.mapsTo_ball_diskMoebius ha hz)

/-- Composition of `f : Complex.DiskBlochSpace` with the unit-disc Möbius automorphism
`Complex.diskMoebius a`. -/
def compDiskMoebius (f : Complex.DiskBlochSpace) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) : Complex.DiskBlochSpace :=
  Complex.DiskBlochSpace.mkOfDifferentiableOn (fun z ↦ f (Complex.diskMoebius a z))
    (differentiableOn_comp_diskMoebius f ha)
    (satisfiesBlochBound_comp_diskMoebius f ha)

/-- Definitional pointwise evaluation of `compDiskMoebius`. -/
theorem compDiskMoebius_def (f : Complex.DiskBlochSpace) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (z : ℂ) :
    compDiskMoebius f ha z =
      by classical exact if z ∈ ball (0 : ℂ) 1 then f (Complex.diskMoebius a z) else 0 := by
  rw [compDiskMoebius, Complex.DiskBlochSpace.mkOfDifferentiableOn_def]

/-- On `Metric.ball (0 : ℂ) 1`, `compDiskMoebius f ha` evaluates to
`f (Complex.diskMoebius a z)`. -/
@[simp]
theorem compDiskMoebius_apply_of_mem (f : Complex.DiskBlochSpace) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    compDiskMoebius f ha z = f (Complex.diskMoebius a z) :=
  Complex.DiskBlochSpace.mkOfDifferentiableOn_of_mem _ _ _ hz

private lemma deriv_compDiskMoebius_of_mem (f : Complex.DiskBlochSpace) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (compDiskMoebius f ha) z = deriv (fun w ↦ f (Complex.diskMoebius a w)) z :=
  Complex.DiskBlochSpace.deriv_mkOfDifferentiableOn_of_mem _ _ _ hz

/-- Strict conformal invariance of the Bloch seminorm:
`(compDiskMoebius f ha).seminorm = f.seminorm`. -/
theorem seminorm_compDiskMoebius (f : Complex.DiskBlochSpace) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    (compDiskMoebius f ha).seminorm = f.seminorm := by
  refine le_antisymm ?_ ?_
  · rw [Complex.DiskBlochSpace.seminorm_le_iff]
    intro z hz
    rw [deriv_compDiskMoebius_of_mem f ha hz,
      one_sub_sq_mul_norm_deriv_comp_diskMoebius f ha hz]
    exact f.one_sub_sq_mul_norm_deriv_le_seminorm (Complex.mapsTo_ball_diskMoebius ha hz)
  · rw [Complex.DiskBlochSpace.seminorm_le_iff]
    intro w hw
    set z : ℂ := Complex.diskMoebius a w
    have hz : z ∈ ball (0 : ℂ) 1 := Complex.mapsTo_ball_diskMoebius ha hw
    have heq : (1 - ‖w‖ ^ 2) * ‖deriv f w‖ =
        (1 - ‖z‖ ^ 2) * ‖deriv (compDiskMoebius f ha) z‖ := by
      rw [deriv_compDiskMoebius_of_mem f ha hz,
        one_sub_sq_mul_norm_deriv_comp_diskMoebius f ha hz,
        Complex.diskMoebius_invol ha hw]
    rw [heq]
    exact (compDiskMoebius f ha).one_sub_sq_mul_norm_deriv_le_seminorm hz

/-- The extremal variation $g_a(z) = f(\varphi_a(z)) - f(a)$ in `Complex.DiskBlochSpace`. -/
def extremalVariation (f : Complex.DiskBlochSpace) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) : Complex.DiskBlochSpace :=
  compDiskMoebius f ha - (f a) • Complex.DiskBlochSpace.monomial 0

/-- Definitional expansion of `extremalVariation`. -/
theorem extremalVariation_def (f : Complex.DiskBlochSpace) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    extremalVariation f ha =
      compDiskMoebius f ha - (f a) • Complex.DiskBlochSpace.monomial 0 := by
  rw [extremalVariation]

/-- On `Metric.ball (0 : ℂ) 1`, `extremalVariation f ha z = f (Complex.diskMoebius a z) - f a`. -/
@[simp]
theorem extremalVariation_apply_of_mem (f : Complex.DiskBlochSpace) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    extremalVariation f ha z = f (Complex.diskMoebius a z) - f a := by
  rw [extremalVariation_def, Complex.DiskBlochSpace.sub_apply,
    Complex.DiskBlochSpace.smul_apply, compDiskMoebius_apply_of_mem f ha hz,
    Complex.DiskBlochSpace.monomial_apply_of_mem 0 hz, pow_zero, mul_one]

/-- `extremalVariation f ha` vanishes at `0`. -/
theorem extremalVariation_zero (f : Complex.DiskBlochSpace) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    extremalVariation f ha 0 = 0 := by
  rw [extremalVariation_apply_of_mem f ha (mem_ball_self one_pos),
    Complex.diskMoebius_apply_zero a, sub_self]

/-- The Bloch norm of `extremalVariation f ha` equals `f.seminorm`. -/
theorem norm_extremalVariation (f : Complex.DiskBlochSpace) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    ‖extremalVariation f ha‖ = f.seminorm := by
  have hderiv : ∀ z ∈ ball (0 : ℂ) 1,
      deriv (extremalVariation f ha) z = deriv (compDiskMoebius f ha) z := by
    intro z hz
    have hev : (extremalVariation f ha : ℂ → ℂ) =ᶠ[𝓝 z]
        fun w ↦ compDiskMoebius f ha w - f a :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz, fun w hw ↦ by
          simp only [extremalVariation_apply_of_mem f ha hw,
            compDiskMoebius_apply_of_mem f ha hw]⟩
    rw [hev.deriv_eq, deriv_sub_const]
  have hsem : (extremalVariation f ha).seminorm = (compDiskMoebius f ha).seminorm := by
    refine le_antisymm ?_ ?_
    · rw [Complex.DiskBlochSpace.seminorm_le_iff]
      intro z hz
      rw [hderiv z hz]
      exact (compDiskMoebius f ha).one_sub_sq_mul_norm_deriv_le_seminorm hz
    · rw [Complex.DiskBlochSpace.seminorm_le_iff]
      intro z hz
      rw [← hderiv z hz]
      exact (extremalVariation f ha).one_sub_sq_mul_norm_deriv_le_seminorm hz
  rw [Complex.DiskBlochSpace.norm_eq_norm_zero_add_seminorm, extremalVariation_zero,
    norm_zero, zero_add, hsem, seminorm_compDiskMoebius]

end ConformalInvariance

/-! ### 2. Weighted Bergman Change of Variables -/

section ChangeOfVariables

private lemma extremalVariation_pullback_integrand_eq {α p : ℝ}
    (f : Complex.DiskBlochSpace) {a ζ : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ ball (0 : ℂ) 1) :
    ‖deriv (Complex.diskMoebius a) ζ‖ ^ 2 *
        (‖extremalVariation f ha (Complex.diskMoebius a ζ)‖ ^ p *
          (1 - ‖Complex.diskMoebius a ζ‖ ^ 2) ^ α) =
      ‖f ζ - f a‖ ^ p * ‖deriv (Complex.diskMoebius a) ζ‖ ^ (α + 2) * (1 - ‖ζ‖ ^ 2) ^ α := by
  have hd_pos : 0 < ‖deriv (Complex.diskMoebius a) ζ‖ := by
    rw [norm_deriv_diskMoebius ha hζ]
    exact div_pos (one_sub_norm_sq_pos ha)
      (sq_pos_of_pos (norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero_of_mem_ball ha hζ)))
  rw [extremalVariation_apply_of_mem f ha (Complex.mapsTo_ball_diskMoebius ha hζ),
    Complex.diskMoebius_invol ha hζ, ← one_sub_sq_mul_norm_deriv_diskMoebius ha hζ,
    Real.mul_rpow (one_sub_norm_sq_pos hζ).le hd_pos.le]
  have hpow : ‖deriv (Complex.diskMoebius a) ζ‖ ^ 2 * ‖deriv (Complex.diskMoebius a) ζ‖ ^ α =
      ‖deriv (Complex.diskMoebius a) ζ‖ ^ (α + 2) := by
    rw [← Real.rpow_natCast ‖deriv (Complex.diskMoebius a) ζ‖ 2, ← Real.rpow_add hd_pos]
    congr 1; push_cast; ring
  calc ‖deriv (Complex.diskMoebius a) ζ‖ ^ 2 *
        (‖f ζ - f a‖ ^ p * ((1 - ‖ζ‖ ^ 2) ^ α * ‖deriv (Complex.diskMoebius a) ζ‖ ^ α))
      = ‖f ζ - f a‖ ^ p *
          (‖deriv (Complex.diskMoebius a) ζ‖ ^ 2 * ‖deriv (Complex.diskMoebius a) ζ‖ ^ α) *
          (1 - ‖ζ‖ ^ 2) ^ α := by ring
    _ = _ := by rw [hpow]

/-- Weighted Bergman change-of-variables formula for `extremalVariation f ha`: pulling back via
`Complex.diskMoebius a` multiplies the integrand by
`‖deriv (Complex.diskMoebius a) ζ‖ ^ (α + 2)`. -/
theorem integral_norm_rpow_extremalVariation {α p : ℝ} (hα : -1 < α)
    (f : Complex.DiskBlochSpace) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ∫ z, ‖extremalVariation f ha z‖ ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α =
      ∫ ζ, ‖f ζ - f a‖ ^ p * ‖deriv (Complex.diskMoebius a) ζ‖ ^ (α + 2)
        ∂Complex.normalizedWeightedDiskAreaMeasure α := by
  let H : ℂ → ℝ := fun z ↦ ‖extremalVariation f ha z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α
  have hφ_diff := Complex.differentiableOn_diskMoebius ha
  have hφ_bij := Complex.bijOn_ball_diskMoebius ha
  have hL : ∫ z, ‖extremalVariation f ha z‖ ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α =
      (α + 1) * Real.pi⁻¹ * ∫ z in ball (0 : ℂ) 1, H z := by
    rw [integral_normalizedWeightedDiskAreaMeasure_eq hα, smul_eq_mul,
      Complex.integral_weightedDiskAreaMeasure_eq, Complex.integral_diskAreaMeasure_eq,
      smul_eq_mul, mul_assoc]
    congr 2
    exact setIntegral_congr_fun isOpen_ball.measurableSet fun z _ ↦ by
      dsimp only [H]; rw [smul_eq_mul, mul_comm]
  have hR : ∫ ζ, ‖f ζ - f a‖ ^ p * ‖deriv (Complex.diskMoebius a) ζ‖ ^ (α + 2)
      ∂Complex.normalizedWeightedDiskAreaMeasure α =
      (α + 1) * Real.pi⁻¹ *
        ∫ ζ in ball (0 : ℂ) 1,
          ‖f ζ - f a‖ ^ p * ‖deriv (Complex.diskMoebius a) ζ‖ ^ (α + 2) * (1 - ‖ζ‖ ^ 2) ^ α := by
    rw [integral_normalizedWeightedDiskAreaMeasure_eq hα, smul_eq_mul,
      Complex.integral_weightedDiskAreaMeasure_eq, Complex.integral_diskAreaMeasure_eq,
      smul_eq_mul, mul_assoc]
    congr 2
    exact setIntegral_congr_fun isOpen_ball.measurableSet fun ζ _ ↦ by
      rw [smul_eq_mul, mul_comm]
  rw [hL, hR]
  congr 1
  conv_lhs => rw [← hφ_bij.image_eq]
  rw [TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
    (fun ζ hζ ↦ hφ_diff.differentiableAt (isOpen_ball.mem_nhds hζ))
    isOpen_ball.measurableSet hφ_bij.injOn H]
  refine setIntegral_congr_fun isOpen_ball.measurableSet fun ζ hζ ↦ ?_
  rw [smul_eq_mul]
  exact extremalVariation_pullback_integrand_eq f ha hζ

end ChangeOfVariables

/-! ### 3. Auxiliary Analytic, Power, and Möbius Derivative Bounds -/

section AnalyticBounds

private lemma abs_rpow_sub_rpow_le {q x y : ℝ} (hq : 1 < q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x ^ q - y ^ q| ≤ q * max x y ^ (q - 1) * |x - y| := by
  have haux : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      v ^ q - u ^ q ≤ q * v ^ (q - 1) * (v - u) := by
    intro u v hu huv
    rcases huv.eq_or_lt with rfl | hlt
    · simp
    · have hcont : ContinuousOn (fun t : ℝ ↦ t ^ q) (Icc u v) :=
        continuousOn_id.rpow_const fun _ _ ↦ Or.inr (zero_lt_one.trans hq).le
      have hderiv : ∀ t ∈ Ioo u v, HasDerivAt (fun t : ℝ ↦ t ^ q) (q * t ^ (q - 1)) t := by
        intro t ht
        have ht0 : t ≠ 0 := (lt_of_le_of_lt hu ht.1).ne'
        simpa [mul_comm] using Real.hasDerivAt_rpow_const (p := q) (Or.inl ht0)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q)
        (fun t : ℝ ↦ q * t ^ (q - 1)) hlt hcont hderiv
      have hsub_pos : 0 < v - u := sub_pos.mpr hlt
      have heq : v ^ q - u ^ q = q * c ^ (q - 1) * (v - u) := by
        rw [hslope, div_mul_cancel₀ _ hsub_pos.ne']
      have hpow_le : c ^ (q - 1) ≤ v ^ (q - 1) :=
        Real.rpow_le_rpow (lt_of_le_of_lt hu hc.1).le hc.2.le (sub_nonneg.mpr hq.le)
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le (zero_lt_one.trans hq).le) hsub_pos.le
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy hyx (zero_lt_one.trans hq).le)),
      abs_of_nonneg (sub_nonneg.mpr hyx), max_eq_left hyx]
    exact haux hy hyx
  · rw [abs_sub_comm x y, abs_sub_comm (x ^ q) (y ^ q),
      abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hx hxy (zero_lt_one.trans hq).le)),
      abs_of_nonneg (sub_nonneg.mpr hxy), max_eq_right hxy]
    exact haux hx hxy

private lemma norm_apply_le_mul_of_mem_ball_half (f : Complex.DiskBlochSpace)
    (hf0 : f 0 = 0) {a : ℂ} (ha : a ∈ ball (0 : ℂ) (1 / 2)) :
    ‖f a‖ ≤ (4 / 3 : ℝ) * f.seminorm * ‖a‖ := by
  have hdiff : ∀ w ∈ ball (0 : ℂ) (1 / 2 : ℝ), DifferentiableAt ℂ f w := fun w hw ↦
    f.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hw))
  have hbd : ∀ w ∈ ball (0 : ℂ) (1 / 2 : ℝ), ‖deriv f w‖ ≤ (4 / 3 : ℝ) * f.seminorm := by
    intro w hw
    have hw1 : w ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hw
    have hw_half : ‖w‖ < 1 / 2 := mem_ball_zero_iff.mp hw
    have hwt : 3 / 4 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hmul : (3 / 4 : ℝ) * ‖deriv f w‖ ≤ f.seminorm :=
      (mul_le_mul_of_nonneg_right hwt (norm_nonneg _)).trans
        (f.one_sub_sq_mul_norm_deriv_le_seminorm hw1)
    linarith
  simpa [hf0] using (convex_ball (0 : ℂ) (1 / 2 : ℝ)).norm_image_sub_le_of_norm_deriv_le
    hdiff hbd (mem_ball_self (by norm_num)) ha

private lemma norm_deriv_diskMoebius_le_four {a ζ : ℂ}
    (ha : ‖a‖ < 1 / 2) (hζ : ζ ∈ ball (0 : ℂ) 1) :
    ‖deriv (Complex.diskMoebius a) ζ‖ ≤ 4 := by
  have ha1 : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (ha.trans (by norm_num))
  have hmul : ‖star a * ζ‖ < 1 / 2 := by
    rw [norm_mul, norm_star]
    nlinarith [norm_nonneg a, norm_nonneg ζ, mem_ball_zero_iff.mp hζ]
  have hden : (1 / 2 : ℝ) ≤ ‖1 - star a * ζ‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (star a * ζ)
    rw [norm_one] at htri; linarith
  have hden_sq : (1 / 4 : ℝ) ≤ ‖1 - star a * ζ‖ ^ 2 := by nlinarith
  rw [norm_deriv_diskMoebius ha1 hζ, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖a‖]

private lemma abs_norm_deriv_rpow_sub_one_le {α : ℝ} (hα : -1 < α) {a ζ : ℂ}
    (ha : ‖a‖ < 1 / 2) (hζ : ζ ∈ ball (0 : ℂ) 1) :
    |‖deriv (Complex.diskMoebius a) ζ‖ ^ (α + 2) - 1| ≤
      (12 * (α + 2) * (4 : ℝ) ^ (α + 1)) * ‖a‖ := by
  have ha1 : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (ha.trans (by norm_num))
  have hmul : ‖star a * ζ‖ ≤ ‖a‖ := by
    rw [norm_mul, norm_star]
    exact mul_le_of_le_one_right (norm_nonneg a) (mem_ball_zero_iff.mp hζ).le
  have hden_lo : (1 / 2 : ℝ) ≤ ‖1 - star a * ζ‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (star a * ζ); rw [norm_one] at htri; linarith
  have hden_hi : ‖1 - star a * ζ‖ ≤ 3 / 2 := by
    have htri := norm_sub_le (1 : ℂ) (star a * ζ); rw [norm_one] at htri; linarith
  have hden_sq_lo : (1 / 4 : ℝ) ≤ ‖1 - star a * ζ‖ ^ 2 := by nlinarith
  have habs_den : |1 - ‖1 - star a * ζ‖| ≤ ‖a‖ := by
    have h := abs_norm_sub_norm_le (1 : ℂ) (1 - star a * ζ)
    rw [norm_one, sub_sub_cancel] at h
    exact h.trans hmul
  have habs_sq : |1 - ‖1 - star a * ζ‖ ^ 2| ≤ (5 / 2 : ℝ) * ‖a‖ := by
    have hfac : 1 - ‖1 - star a * ζ‖ ^ 2 =
        (1 - ‖1 - star a * ζ‖) * (1 + ‖1 - star a * ζ‖) := by ring
    have hhi : 1 + ‖1 - star a * ζ‖ ≤ 5 / 2 := by linarith
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg zero_le_one (norm_nonneg _))]
    exact (mul_le_mul habs_den hhi (add_nonneg zero_le_one (norm_nonneg _))
      (norm_nonneg a)).trans_eq (by ring)
  have ha_sq : ‖a‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖a‖ := by nlinarith [norm_nonneg a]
  have hnum : |1 - ‖a‖ ^ 2 - ‖1 - star a * ζ‖ ^ 2| ≤ 3 * ‖a‖ := by
    calc |1 - ‖a‖ ^ 2 - ‖1 - star a * ζ‖ ^ 2|
        = |(1 - ‖1 - star a * ζ‖ ^ 2) - ‖a‖ ^ 2| := by ring_nf
      _ ≤ |1 - ‖1 - star a * ζ‖ ^ 2| + |‖a‖ ^ 2| := abs_sub _ _
      _ = |1 - ‖1 - star a * ζ‖ ^ 2| + ‖a‖ ^ 2 := by rw [abs_of_nonneg (sq_nonneg ‖a‖)]
      _ ≤ (5 / 2 : ℝ) * ‖a‖ + (1 / 2 : ℝ) * ‖a‖ := add_le_add habs_sq ha_sq
      _ = 3 * ‖a‖ := by ring
  set d : ℝ := ‖deriv (Complex.diskMoebius a) ζ‖
  have hd_diff : |d - 1| ≤ 12 * ‖a‖ := by
    have hd_pos : 0 < ‖1 - star a * ζ‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero_of_mem_ball ha1 hζ))
    have hsub : d - 1 = (1 - ‖a‖ ^ 2 - ‖1 - star a * ζ‖ ^ 2) / ‖1 - star a * ζ‖ ^ 2 := by
      rw [show d = (1 - ‖a‖ ^ 2) / ‖1 - star a * ζ‖ ^ 2 from norm_deriv_diskMoebius ha1 hζ,
        div_sub_one hd_pos.ne']
    rw [hsub, abs_div, abs_of_nonneg (sq_nonneg ‖1 - star a * ζ‖), div_le_iff₀ hd_pos]
    nlinarith
  have hmax : max d 1 ≤ 4 := max_le (norm_deriv_diskMoebius_le_four ha hζ) (by norm_num)
  have hpow := abs_rpow_sub_rpow_le (q := α + 2) (by linarith)
    (norm_nonneg (deriv (Complex.diskMoebius a) ζ)) zero_le_one
  rw [Real.one_rpow, show α + 2 - 1 = α + 1 by ring] at hpow
  have hmax_pow : max d 1 ^ (α + 1) ≤ (4 : ℝ) ^ (α + 1) :=
    Real.rpow_le_rpow (le_max_of_le_right zero_le_one) hmax (by linarith)
  calc |d ^ (α + 2) - 1|
      ≤ (α + 2) * max d 1 ^ (α + 1) * |d - 1| := hpow
    _ ≤ (α + 2) * (4 : ℝ) ^ (α + 1) * (12 * ‖a‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmax_pow (by linarith)) hd_diff
          (abs_nonneg _) (mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _))
    _ = (12 * (α + 2) * (4 : ℝ) ^ (α + 1)) * ‖a‖ := by ring

end AnalyticBounds

/-! ### 4. Dominated Convergence and the Extremal Integral Equation -/

section ExtremalIntegralEquation

private def variationQuotientIntegrand (α p : ℝ) (f : Complex.DiskBlochSpace)
    (a ζ : ℂ) : ℝ :=
  ‖f ζ - f a‖ ^ p * ‖deriv (Complex.diskMoebius a) ζ‖ ^ (α + 2) - ‖f ζ‖ ^ p

private def extremalEquationLimit (α p : ℝ) (f : Complex.DiskBlochSpace)
    (u ζ : ℂ) : ℝ :=
  ‖f ζ‖ ^ (p - 2) *
    ((2 * (α + 2) * ((‖f ζ‖ ^ 2 : ℝ) : ℂ) * ζ - (p : ℂ) * f ζ * star (deriv f 0)) *
      star u).re

private def extremalEquationKernel (α p : ℝ) (f : Complex.DiskBlochSpace)
    (ζ : ℂ) : ℂ :=
  ((2 * (α + 2) : ℝ) : ℂ) * ((‖f ζ‖ ^ p : ℝ) : ℂ) * ζ -
    (p : ℂ) * star (deriv f 0) * (((‖f ζ‖ ^ (p - 2) : ℝ) : ℂ) * f ζ)

private lemma extremalEquationLimit_eq_re (α p : ℝ) (hp : 1 < p)
    (f : Complex.DiskBlochSpace) (u ζ : ℂ) :
    extremalEquationLimit α p f u ζ = (extremalEquationKernel α p f ζ * star u).re := by
  dsimp only [extremalEquationLimit, extremalEquationKernel]
  by_cases hfz : f ζ = 0
  · simp [hfz, Real.zero_rpow (by linarith : p ≠ 0)]
  · have hnz : 0 < ‖f ζ‖ := norm_pos_iff.mpr hfz
    have hpow : ‖f ζ‖ ^ (p - 2) * ‖f ζ‖ ^ 2 = ‖f ζ‖ ^ p := by
      rw [← Real.rpow_natCast ‖f ζ‖ 2, ← Real.rpow_add hnz]
      congr 1; push_cast; ring
    have hpow_c : ((‖f ζ‖ ^ (p - 2) : ℝ) : ℂ) * ((‖f ζ‖ ^ 2 : ℝ) : ℂ) =
        ((‖f ζ‖ ^ p : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hpow]
    calc ‖f ζ‖ ^ (p - 2) *
          ((2 * (α + 2) * ((‖f ζ‖ ^ 2 : ℝ) : ℂ) * ζ - (p : ℂ) * f ζ * star (deriv f 0)) *
            star u).re
        = (((‖f ζ‖ ^ (p - 2) : ℝ) : ℂ) *
            ((2 * (α + 2) * ((‖f ζ‖ ^ 2 : ℝ) : ℂ) * ζ - (p : ℂ) * f ζ * star (deriv f 0)) *
              star u)).re := (Complex.re_ofReal_mul _ _).symm
      _ = _ := by
          congr 1
          calc ((‖f ζ‖ ^ (p - 2) : ℝ) : ℂ) *
                ((2 * (α + 2) * ((‖f ζ‖ ^ 2 : ℝ) : ℂ) * ζ -
                  (p : ℂ) * f ζ * star (deriv f 0)) * star u)
              = (2 * (α + 2) * (((‖f ζ‖ ^ (p - 2) : ℝ) : ℂ) * ((‖f ζ‖ ^ 2 : ℝ) : ℂ)) * ζ -
                  (p : ℂ) * star (deriv f 0) * (((‖f ζ‖ ^ (p - 2) : ℝ) : ℂ) * f ζ)) *
                star u := by ring
            _ = _ := by rw [hpow_c]; push_cast; ring

private lemma integrable_norm_rpow_add_const {α q : ℝ} (hq : 0 < q) (hα : -1 < α)
    (f : Complex.DiskBlochSpace) (C : ℝ) (hC : 0 ≤ C) :
    Integrable (fun ζ ↦ (‖f ζ‖ + C) ^ q) (Complex.normalizedWeightedDiskAreaMeasure α) := by
  let _ : Fact (-1 < α) := ⟨hα⟩
  have hmeas : AEStronglyMeasurable (fun ζ ↦ (‖f ζ‖ + C) ^ q)
      (Complex.normalizedWeightedDiskAreaMeasure α) :=
    aestronglyMeasurable_normalizedWeightedDiskAreaMeasure_of_continuousOn
      ((f.differentiableOn.continuousOn.norm.add continuousOn_const).rpow_const
        fun _ _ ↦ Or.inr hq.le)
  have hdom : Integrable (fun ζ ↦ (2 : ℝ) ^ q * (‖f ζ‖ ^ q + C ^ q))
      (Complex.normalizedWeightedDiskAreaMeasure α) :=
    ((integrable_norm_rpow_of_bloch hq hα f).add (integrable_const (C ^ q))).const_mul
      ((2 : ℝ) ^ q)
  refine hdom.mono' hmeas (Eventually.of_forall fun ζ ↦ ?_)
  have hnn : 0 ≤ ‖f ζ‖ + C := add_nonneg (norm_nonneg _) hC
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn q)]
  have hmax : ‖f ζ‖ + C ≤ 2 * max ‖f ζ‖ C := by
    linarith [le_max_left ‖f ζ‖ C, le_max_right ‖f ζ‖ C]
  have hmax_pow : max ‖f ζ‖ C ^ q ≤ ‖f ζ‖ ^ q + C ^ q := by
    rcases le_total ‖f ζ‖ C with hle | hle
    · rw [max_eq_right hle]; linarith [Real.rpow_nonneg (norm_nonneg (f ζ)) q]
    · rw [max_eq_left hle]; linarith [Real.rpow_nonneg hC q]
  calc (‖f ζ‖ + C) ^ q
      ≤ (2 * max ‖f ζ‖ C) ^ q := Real.rpow_le_rpow hnn hmax hq.le
    _ = (2 : ℝ) ^ q * max ‖f ζ‖ C ^ q := Real.mul_rpow zero_le_two (le_max_of_le_right hC)
    _ ≤ (2 : ℝ) ^ q * (‖f ζ‖ ^ q + C ^ q) :=
        mul_le_mul_of_nonneg_left hmax_pow (Real.rpow_nonneg zero_le_two q)

private lemma integrable_norm_rpow_sub_two_mul_self {α p : ℝ} (hp : 1 < p) (hα : -1 < α)
    (f : Complex.DiskBlochSpace) :
    Integrable (fun ζ ↦ ((‖f ζ‖ ^ (p - 2) : ℝ) : ℂ) * f ζ)
      (Complex.normalizedWeightedDiskAreaMeasure α) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnorm_eq : ∀ w : ℂ, ‖((‖f w‖ ^ (p - 2) : ℝ) : ℂ) * f w‖ = ‖f w‖ ^ (p - 1) := by
    intro w
    by_cases hfw : f w = 0
    · simp [hfw, Real.zero_rpow hp1.ne']
    · have hnw : 0 < ‖f w‖ := norm_pos_iff.mpr hfw
      calc ‖((‖f w‖ ^ (p - 2) : ℝ) : ℂ) * f w‖
          = ‖f w‖ ^ (p - 2) * ‖f w‖ := by
              rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        _ = ‖f w‖ ^ (p - 2) * ‖f w‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ‖f w‖ ^ (p - 1) := by rw [← Real.rpow_add hnw]; congr 1; ring
  have hcont : ContinuousOn (fun ζ ↦ ((‖f ζ‖ ^ (p - 2) : ℝ) : ℂ) * f ζ) (ball (0 : ℂ) 1) := by
    intro ζ hζ
    have hf_at : ContinuousAt f ζ :=
      f.differentiableOn.continuousOn.continuousAt (isOpen_ball.mem_nhds hζ)
    by_cases hfz : f ζ = 0
    · have h0 : ContinuousAt (fun w ↦ ‖f w‖ ^ (p - 1)) ζ := by
        simpa [hfz, Real.zero_rpow hp1.ne'] using (hf_at.norm.rpow_const (Or.inr hp1.le))
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp h0 ε hε
      refine ⟨δ, hδ, fun w _ hw ↦ ?_⟩
      have hlt := hball hw
      rw [hfz, norm_zero, Real.zero_rpow hp1.ne', Real.dist_eq, sub_zero,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] at hlt
      rw [dist_eq_norm, show ((‖f ζ‖ ^ (p - 2) : ℝ) : ℂ) * f ζ = 0 by rw [hfz, mul_zero],
        sub_zero, hnorm_eq w]
      exact hlt
    · exact ((Complex.continuous_ofReal.continuousAt.comp
        (hf_at.norm.rpow_const (Or.inl (norm_ne_zero_iff.mpr hfz)))).mul hf_at).continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun ζ ↦ ((‖f ζ‖ ^ (p - 2) : ℝ) : ℂ) * f ζ)
      (Complex.normalizedWeightedDiskAreaMeasure α) :=
    aestronglyMeasurable_normalizedWeightedDiskAreaMeasure_of_continuousOn hcont
  exact (integrable_norm_rpow_of_bloch hp1 hα f).mono' hmeas
    (Eventually.of_forall fun ζ ↦ (hnorm_eq ζ).le)

private lemma integrable_norm_rpow_mul_id {α p : ℝ} (hp : 0 < p) (hα : -1 < α)
    (f : Complex.DiskBlochSpace) :
    Integrable (fun ζ ↦ ((‖f ζ‖ ^ p : ℝ) : ℂ) * ζ)
      (Complex.normalizedWeightedDiskAreaMeasure α) := by
  have hcont : ContinuousOn (fun ζ ↦ ((‖f ζ‖ ^ p : ℝ) : ℂ) * ζ) (ball (0 : ℂ) 1) :=
    (Complex.continuous_ofReal.comp_continuousOn
      (f.differentiableOn.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le)).mul
      continuousOn_id
  have hmeas : AEStronglyMeasurable (fun ζ ↦ ((‖f ζ‖ ^ p : ℝ) : ℂ) * ζ)
      (Complex.normalizedWeightedDiskAreaMeasure α) :=
    aestronglyMeasurable_normalizedWeightedDiskAreaMeasure_of_continuousOn hcont
  refine (integrable_norm_rpow_of_bloch hp hα f).mono' hmeas
    ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun ζ hζ ↦ ?_)
  rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (norm_nonneg _) p) (mem_ball_zero_iff.mp hζ).le

private lemma norm_variationQuotientIntegrand_le {α p : ℝ} (hα : -1 < α) (hp : 1 < p)
    {f : Complex.DiskBlochSpace} (hf0 : f 0 = 0) {u : ℂ} (hu : ‖u‖ = 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    r⁻¹ * |variationQuotientIntegrand α p f ((r : ℂ) * u) ζ| ≤
      (p * ((4 / 3 : ℝ) * f.seminorm) * (4 : ℝ) ^ (α + 2)) *
          (‖f ζ‖ + (4 / 3 : ℝ) * f.seminorm) ^ (p - 1) +
        (12 * (α + 2) * (4 : ℝ) ^ (α + 1)) * ‖f ζ‖ ^ p := by
  set a : ℂ := (r : ℂ) * u
  have ha_norm : ‖a‖ = r := by rw [norm_mul, Complex.norm_of_nonneg hr0.le, hu, mul_one]
  have ha_lt : ‖a‖ < 1 / 2 := ha_norm.symm ▸ hr1
  have hfa_le : ‖f a‖ ≤ (4 / 3 : ℝ) * f.seminorm * r := by
    simpa [ha_norm] using norm_apply_le_mul_of_mem_ball_half f hf0 (mem_ball_zero_iff.mpr ha_lt)
  have hfa_const : ‖f a‖ ≤ (4 / 3 : ℝ) * f.seminorm := by
    have hle1 : (4 / 3 : ℝ) * f.seminorm * r ≤ (4 / 3 : ℝ) * f.seminorm * 1 :=
      mul_le_mul_of_nonneg_left (hr1.le.trans (by norm_num))
        (mul_nonneg (by norm_num) f.seminorm_nonneg)
    linarith
  set B : ℝ := ‖deriv (Complex.diskMoebius a) ζ‖ ^ (α + 2)
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (norm_nonneg _) _
  have hB_le : B ≤ (4 : ℝ) ^ (α + 2) :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_deriv_diskMoebius_le_four ha_lt hζ) (by linarith)
  have hB_sub : |B - 1| ≤ (12 * (α + 2) * (4 : ℝ) ^ (α + 1)) * r := by
    simpa [B, ha_norm] using abs_norm_deriv_rpow_sub_one_le hα ha_lt hζ
  have hnn_p1 : 0 ≤ p * (‖f ζ‖ + (4 / 3 : ℝ) * f.seminorm) ^ (p - 1) :=
    mul_nonneg (zero_lt_one.trans hp).le
      (Real.rpow_nonneg (add_nonneg (norm_nonneg _)
        (mul_nonneg (by norm_num) f.seminorm_nonneg)) _)
  have hdiff_rpow : |‖f ζ - f a‖ ^ p - ‖f ζ‖ ^ p| ≤
      p * (‖f ζ‖ + (4 / 3 : ℝ) * f.seminorm) ^ (p - 1) * ((4 / 3 : ℝ) * f.seminorm * r) := by
    have h1 := abs_rpow_sub_rpow_le hp (norm_nonneg (f ζ - f a)) (norm_nonneg (f ζ))
    have hmax : max ‖f ζ - f a‖ ‖f ζ‖ ≤ ‖f ζ‖ + (4 / 3 : ℝ) * f.seminorm :=
      max_le (by linarith [norm_sub_le (f ζ) (f a), hfa_const])
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) f.seminorm_nonneg))
    have hmax_pow : max ‖f ζ - f a‖ ‖f ζ‖ ^ (p - 1) ≤
        (‖f ζ‖ + (4 / 3 : ℝ) * f.seminorm) ^ (p - 1) :=
      Real.rpow_le_rpow (le_max_of_le_right (norm_nonneg _)) hmax (sub_nonneg.mpr hp.le)
    have hnorm_diff : |‖f ζ - f a‖ - ‖f ζ‖| ≤ (4 / 3 : ℝ) * f.seminorm * r := by
      have h := abs_norm_sub_norm_le (f ζ - f a) (f ζ)
      rw [sub_sub_cancel_left, norm_neg] at h
      exact h.trans hfa_le
    exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hmax_pow (zero_lt_one.trans hp).le)
      hnorm_diff (abs_nonneg _) hnn_p1)
  have hnn_diff : 0 ≤ p * (‖f ζ‖ + (4 / 3 : ℝ) * f.seminorm) ^ (p - 1) *
      ((4 / 3 : ℝ) * f.seminorm * r) :=
    mul_nonneg hnn_p1 (mul_nonneg (mul_nonneg (by norm_num) f.seminorm_nonneg) hr0.le)
  have hterm1 : |‖f ζ - f a‖ ^ p - ‖f ζ‖ ^ p| * B ≤
      (p * ((4 / 3 : ℝ) * f.seminorm) * (4 : ℝ) ^ (α + 2)) *
        (‖f ζ‖ + (4 / 3 : ℝ) * f.seminorm) ^ (p - 1) * r :=
    (mul_le_mul hdiff_rpow hB_le hB_nn hnn_diff).trans_eq (by ring)
  have hterm2 : ‖f ζ‖ ^ p * |B - 1| ≤
      (12 * (α + 2) * (4 : ℝ) ^ (α + 1)) * ‖f ζ‖ ^ p * r :=
    (mul_le_mul_of_nonneg_left hB_sub (Real.rpow_nonneg (norm_nonneg _) p)).trans_eq (by ring)
  have htri : |variationQuotientIntegrand α p f a ζ| ≤
      ((p * ((4 / 3 : ℝ) * f.seminorm) * (4 : ℝ) ^ (α + 2)) *
          (‖f ζ‖ + (4 / 3 : ℝ) * f.seminorm) ^ (p - 1) +
        (12 * (α + 2) * (4 : ℝ) ^ (α + 1)) * ‖f ζ‖ ^ p) * r := by
    rw [show variationQuotientIntegrand α p f a ζ =
        (‖f ζ - f a‖ ^ p - ‖f ζ‖ ^ p) * B + ‖f ζ‖ ^ p * (B - 1) by
      dsimp only [variationQuotientIntegrand, B]; ring]
    calc |(‖f ζ - f a‖ ^ p - ‖f ζ‖ ^ p) * B + ‖f ζ‖ ^ p * (B - 1)|
        ≤ |‖f ζ - f a‖ ^ p - ‖f ζ‖ ^ p| * B + ‖f ζ‖ ^ p * |B - 1| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hB_nn,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
      _ ≤ _ := (add_le_add hterm1 hterm2).trans_eq (by ring)
  rw [inv_mul_le_iff₀ hr0, mul_comm]
  exact htri

private lemma tendsto_variationQuotientIntegrand {α p : ℝ} (hα : -1 < α) (hp : 1 < p)
    {f : Complex.DiskBlochSpace} (hf0 : f 0 = 0) {u : ℂ} (hu : ‖u‖ = 1)
    {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    Tendsto (fun r : ℝ ↦ r⁻¹ * variationQuotientIntegrand α p f ((r : ℂ) * u) ζ)
      (𝓝[>] 0) (𝓝 (extremalEquationLimit α p f u ζ)) := by
  by_cases hfz : f ζ = 0
  · rw [show extremalEquationLimit α p f u ζ = 0 by simp [extremalEquationLimit, hfz]]
    have hupper : ∀ᶠ (r : ℝ) in 𝓝[>] (0 : ℝ),
        r⁻¹ * variationQuotientIntegrand α p f ((↑r : ℂ) * u) ζ ≤
          (((4 / 3 : ℝ) * f.seminorm) ^ p * (4 : ℝ) ^ (α + 2)) * r ^ (p - 1) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r ⟨hr0, hr1⟩
      set a : ℂ := (r : ℂ) * u
      have ha_norm : ‖a‖ = r := by rw [norm_mul, Complex.norm_of_nonneg hr0.le, hu, mul_one]
      have ha_lt : ‖a‖ < 1 / 2 := ha_norm.symm ▸ hr1
      have hfa : ‖f a‖ ≤ (4 / 3 : ℝ) * f.seminorm * r := by
        simpa [ha_norm] using
          norm_apply_le_mul_of_mem_ball_half f hf0 (mem_ball_zero_iff.mpr ha_lt)
      have hfa_pow : ‖f a‖ ^ p ≤ ((4 / 3 : ℝ) * f.seminorm) ^ p * r ^ p := by
        rw [← Real.mul_rpow (mul_nonneg (by norm_num) f.seminorm_nonneg) hr0.le]
        exact Real.rpow_le_rpow (norm_nonneg _) hfa (zero_lt_one.trans hp).le
      have hB_le : ‖deriv (Complex.diskMoebius a) ζ‖ ^ (α + 2) ≤ (4 : ℝ) ^ (α + 2) :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_deriv_diskMoebius_le_four ha_lt hζ)
          (by linarith)
      rw [show variationQuotientIntegrand α p f a ζ =
          ‖f a‖ ^ p * ‖deriv (Complex.diskMoebius a) ζ‖ ^ (α + 2) by
        simp [variationQuotientIntegrand, hfz, Real.zero_rpow (by linarith : p ≠ 0)]]
      have hrp : r⁻¹ * r ^ p = r ^ (p - 1) := by
        rw [← Real.rpow_neg_one r, ← Real.rpow_add hr0, neg_add_eq_sub]
      have hnn_fap : 0 ≤ ((4 / 3 : ℝ) * f.seminorm) ^ p * r ^ p :=
        mul_nonneg (Real.rpow_nonneg (mul_nonneg (by norm_num) f.seminorm_nonneg) _)
          (Real.rpow_nonneg hr0.le _)
      calc r⁻¹ * (‖f a‖ ^ p * ‖deriv (Complex.diskMoebius a) ζ‖ ^ (α + 2))
          ≤ r⁻¹ * ((((4 / 3 : ℝ) * f.seminorm) ^ p * r ^ p) * (4 : ℝ) ^ (α + 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hfa_pow hB_le (Real.rpow_nonneg (norm_nonneg _) _) hnn_fap)
              (inv_nonneg.mpr hr0.le)
        _ = (((4 / 3 : ℝ) * f.seminorm) ^ p * (4 : ℝ) ^ (α + 2)) * r ^ (p - 1) := by
            rw [← hrp]; ring
    have hlower : ∀ᶠ (r : ℝ) in 𝓝[>] (0 : ℝ),
        (0 : ℝ) ≤ r⁻¹ * variationQuotientIntegrand α p f ((↑r : ℂ) * u) ζ := by
      filter_upwards [self_mem_nhdsWithin] with r (hr0 : 0 < r)
      rw [show variationQuotientIntegrand α p f ((r : ℂ) * u) ζ =
          ‖f ((r : ℂ) * u)‖ ^ p *
            ‖deriv (Complex.diskMoebius ((r : ℂ) * u)) ζ‖ ^ (α + 2) by
        simp [variationQuotientIntegrand, hfz, Real.zero_rpow (by linarith : p ≠ 0)]]
      positivity
    have htend0 : Tendsto
        (fun r : ℝ ↦ (((4 / 3 : ℝ) * f.seminorm) ^ p * (4 : ℝ) ^ (α + 2)) * r ^ (p - 1))
        (𝓝[>] 0) (𝓝 0) := by
      have hp1 : 0 < p - 1 := sub_pos.mpr hp
      have hpow : Tendsto (fun r : ℝ ↦ r ^ (p - 1)) (𝓝[>] 0) (𝓝 0) := by
        simpa [Real.zero_rpow hp1.ne'] using
          ((continuousAt_id.rpow_const (Or.inr hp1.le)).tendsto.mono_left nhdsWithin_le_nhds :
            Tendsto (fun r : ℝ ↦ r ^ (p - 1)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (p - 1))))
      simpa only [mul_zero] using hpow.const_mul _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0 hlower hupper
  · have hf_at : HasDerivAt f (deriv f 0) (((0 : ℝ) : ℂ) * u) := by
      simpa using (f.differentiableOn.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
    have hline : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * u) u 0 := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_id (0 : ℝ))).mul_const u
    have hfc : HasDerivAt (fun r : ℝ ↦ f ((r : ℂ) * u)) (deriv f 0 * u) 0 := by
      simpa [Function.comp_def] using (hf_at.scomp (0 : ℝ) hline).congr_deriv (mul_comm _ _)
    set φ : ℝ → ℂ := fun r ↦ f ζ - f ((r : ℂ) * u)
    have hφ : HasDerivAt φ (-(deriv f 0 * u)) 0 :=
      ((hasDerivAt_const (0 : ℝ) (f ζ)).fun_sub hfc).congr_deriv (zero_sub _)
    have hφ_re : HasDerivAt (fun r ↦ (φ r).re) (-(deriv f 0 * u)).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hφ
    have hφ_im : HasDerivAt (fun r ↦ (φ r).im) (-(deriv f 0 * u)).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hφ
    have hφ_sq : HasDerivAt (fun r ↦ ‖φ r‖ ^ 2)
        (-2 * (f ζ * star (deriv f 0) * star u).re) 0 := by
      rw [show (fun r ↦ ‖φ r‖ ^ 2) = fun r ↦ (φ r).re ^ 2 + (φ r).im ^ 2 by
        funext r; rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]]
      refine ((hφ_re.fun_pow 2).fun_add (hφ_im.fun_pow 2)).congr_deriv ?_
      rw [show φ 0 = f ζ by simp [φ, hf0]]
      simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    set F₁ : ℝ → ℝ := fun r ↦ ‖φ r‖ ^ p
    have hφ0_sq_pos : ‖φ 0‖ ^ 2 ≠ 0 := by
      rw [show φ 0 = f ζ by simp [φ, hf0]]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hfz)
    have hF₁ : HasDerivAt F₁
        (-p * ‖f ζ‖ ^ (p - 2) * (f ζ * star (deriv f 0) * star u).re) 0 := by
      rw [show F₁ = fun r ↦ (‖φ r‖ ^ 2) ^ (p / 2) by
        funext r; dsimp only [F₁]
        rw [← Real.rpow_natCast ‖φ r‖ 2, ← Real.rpow_mul (norm_nonneg _),
          show (2 : ℕ) * (p / 2) = p by push_cast; ring]]
      refine (hφ_sq.rpow_const (Or.inl hφ0_sq_pos) (p := p / 2)).congr_deriv ?_
      have hnz : 0 < ‖f ζ‖ := norm_pos_iff.mpr hfz
      rw [show φ 0 = f ζ by simp [φ, hf0], ← Real.rpow_natCast ‖f ζ‖ 2, ← Real.rpow_mul hnz.le,
        show (2 : ℕ) * (p / 2 - 1) = p - 2 by push_cast; ring]
      ring
    set c₁ : ℝ := 2 * (star u * ζ).re
    set c₂ : ℝ := ‖ζ‖ ^ 2
    set G : ℝ → ℝ := fun r ↦ (1 - r ^ 2) / (1 - c₁ * r + c₂ * r ^ 2)
    set F₂ : ℝ → ℝ := fun r ↦ (G r) ^ (α + 2)
    have hG_num : HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2) 0 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub ((hasDerivAt_id (0 : ℝ)).fun_pow 2)).congr_deriv
        (by simp)
    have hG_den : HasDerivAt (fun r : ℝ ↦ 1 - c₁ * r + c₂ * r ^ 2) (-c₁) 0 :=
      (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
        ((hasDerivAt_id (0 : ℝ)).const_mul c₁)).fun_add
        (((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_mul c₂)).congr_deriv (by simp)
    have hG : HasDerivAt G c₁ 0 :=
      (hG_num.fun_div hG_den (by norm_num : (1 - c₁ * 0 + c₂ * 0 ^ 2 : ℝ) ≠ 0)).congr_deriv
        (by simp)
    have hF₂ : HasDerivAt F₂ (2 * (α + 2) * (ζ * star u).re) 0 := by
      refine (hG.rpow_const (Or.inl (by simp [G])) (p := α + 2)).congr_deriv ?_
      rw [show G 0 = 1 by simp [G], Real.one_rpow]
      dsimp only [c₁]; rw [mul_comm (star u) ζ]; ring
    have hF₁0 : F₁ 0 = ‖f ζ‖ ^ p := by simp [F₁, φ, hf0]
    have hF₂0 : F₂ 0 = 1 := by simp [F₂, G]
    have hder_eq : (-p * ‖f ζ‖ ^ (p - 2) * (f ζ * star (deriv f 0) * star u).re) * F₂ 0 +
        F₁ 0 * (2 * (α + 2) * (ζ * star u).re) = extremalEquationLimit α p f u ζ := by
      have hnz : 0 < ‖f ζ‖ := norm_pos_iff.mpr hfz
      have hpow : ‖f ζ‖ ^ p = ‖f ζ‖ ^ (p - 2) * ‖f ζ‖ ^ 2 := by
        rw [← Real.rpow_natCast ‖f ζ‖ 2, ← Real.rpow_add hnz]; congr 1; push_cast; ring
      rw [hF₁0, hF₂0, hpow]
      dsimp only [extremalEquationLimit]
      have hre_eq : ((2 * (α + 2) * ((‖f ζ‖ ^ 2 : ℝ) : ℂ) * ζ -
            (p : ℂ) * f ζ * star (deriv f 0)) * star u).re =
          2 * (α + 2) * ‖f ζ‖ ^ 2 * (ζ * star u).re -
            p * (f ζ * star (deriv f 0) * star u).re := by
        have h1 : (2 * (α + 2) * ((‖f ζ‖ ^ 2 : ℝ) : ℂ) * ζ -
              (p : ℂ) * f ζ * star (deriv f 0)) * star u =
            ((2 * (α + 2) * ‖f ζ‖ ^ 2 : ℝ) : ℂ) * (ζ * star u) -
              ((p : ℝ) : ℂ) * (f ζ * star (deriv f 0) * star u) := by
          push_cast; ring
        rw [h1, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      rw [hre_eq]; ring
    have hslope := ((hF₁.mul hF₂).congr_deriv hder_eq).tendsto_slope_zero_right
    have hevent : (fun r : ℝ ↦ r⁻¹ • (F₁ (0 + r) * F₂ (0 + r) - F₁ 0 * F₂ 0)) =ᶠ[𝓝[>] (0 : ℝ)]
        fun r : ℝ ↦ r⁻¹ * variationQuotientIntegrand α p f ((↑r : ℂ) * u) ζ := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with r ⟨hr0, hr1⟩
      set a : ℂ := (r : ℂ) * u
      have ha1 : a ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le, hu, mul_one]
        exact hr1.trans (by norm_num)
      have ha_norm : ‖a‖ ^ 2 = r ^ 2 := by
        rw [norm_mul, Complex.norm_of_nonneg hr0.le, hu, mul_one]
      have hden_eq : ‖1 - star a * ζ‖ ^ 2 = 1 - c₁ * r + c₂ * r ^ 2 := by
        set w : ℂ := star u * ζ
        have hw_norm : ‖w‖ = ‖ζ‖ := by rw [norm_mul, norm_star, hu, one_mul]
        have h1 : 1 - star a * ζ = 1 - (r : ℂ) * w := by
          simp [a, w, mul_assoc]
        rw [h1, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
          zero_sub]
        have hw_sq : w.re * w.re + w.im * w.im = c₂ := by
          rw [← Complex.normSq_apply, ← Complex.sq_norm, hw_norm]
        dsimp only [c₁]; nlinarith [hw_sq]
      have hderiv_norm : ‖deriv (Complex.diskMoebius a) ζ‖ = G r := by
        rw [norm_deriv_diskMoebius ha1 hζ, ha_norm, hden_eq]
      rw [zero_add, smul_eq_mul, hF₁0, hF₂0, mul_one]
      simp [variationQuotientIntegrand, F₁, φ, F₂, hderiv_norm, a]
    exact hslope.congr' hevent

private lemma continuousOn_deriv_diskMoebius {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ContinuousOn (fun ζ ↦ deriv (Complex.diskMoebius a) ζ) (ball (0 : ℂ) 1) := by
  have hcont : ContinuousOn (fun ζ ↦ -((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - star a * ζ) ^ 2)
      (ball (0 : ℂ) 1) :=
    continuousOn_const.div
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2)
      fun ζ hζ ↦ pow_ne_zero 2 (Complex.one_sub_star_mul_ne_zero_of_mem_ball ha hζ)
  exact hcont.congr fun ζ hζ ↦ deriv_diskMoebius ha hζ

/-- Integral equation for extremal normalized functions in `Complex.DiskBlochSpace`:
for `-1 < α`, `1 < p`, `f 0 = 0`, and
`‖blochToNormalizedBergman p α (zero_lt_one.trans hp) hα f‖ = blochBergmanNormZero α p * ‖f‖`
(including trivially `f = 0`, generalizing the nonzero assumption),
`∫ z, ((‖f z‖ ^ p : ℝ) : ℂ) * z ∂Complex.normalizedWeightedDiskAreaMeasure α =`
`((p / (2 * (α + 2)) : ℝ) : ℂ) * star (deriv f 0) *`
`∫ z, ((‖f z‖ ^ (p - 2) : ℝ) : ℂ) * f z ∂Complex.normalizedWeightedDiskAreaMeasure α`. -/
theorem extremal_integral_equation {α p : ℝ} (hα : -1 < α) (hp : 1 < p)
    {f : Complex.DiskBlochSpace} (hf0 : f 0 = 0)
    (hext : ‖blochToNormalizedBergman p α (zero_lt_one.trans hp) hα f‖ =
      blochBergmanNormZero α p * ‖f‖) :
    ∫ z, ((‖f z‖ ^ p : ℝ) : ℂ) * z ∂Complex.normalizedWeightedDiskAreaMeasure α =
      ((p / (2 * (α + 2)) : ℝ) : ℂ) * star (deriv f 0) *
        ∫ z, ((‖f z‖ ^ (p - 2) : ℝ) : ℂ) * f z
          ∂Complex.normalizedWeightedDiskAreaMeasure α := by
  let _ : Fact (-1 < α) := ⟨hα⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hα2 : 0 < 2 * (α + 2) := by linarith
  have hf_int_p : Integrable (fun ζ ↦ ‖f ζ‖ ^ p)
      (Complex.normalizedWeightedDiskAreaMeasure α) :=
    integrable_norm_rpow_of_bloch hp0 hα f
  have hvar_nonpos : ∀ {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1),
      ∫ ζ, variationQuotientIntegrand α p f a ζ
        ∂Complex.normalizedWeightedDiskAreaMeasure α ≤ 0 := by
    intro a ha
    have hpull_meas : AEStronglyMeasurable
        (fun ζ ↦ ‖f ζ - f a‖ ^ p * ‖deriv (Complex.diskMoebius a) ζ‖ ^ (α + 2))
        (Complex.normalizedWeightedDiskAreaMeasure α) := by
      have hd_cont := continuousOn_deriv_diskMoebius ha
      have hcont : ContinuousOn
          (fun ζ ↦ ‖f ζ - f a‖ ^ p * ‖deriv (Complex.diskMoebius a) ζ‖ ^ (α + 2))
          (ball (0 : ℂ) 1) :=
        ((f.differentiableOn.continuousOn.sub continuousOn_const).norm.rpow_const
          fun _ _ ↦ Or.inr hp0.le).mul (hd_cont.norm.rpow_const fun _ _ ↦ Or.inr (by linarith))
      exact aestronglyMeasurable_normalizedWeightedDiskAreaMeasure_of_continuousOn hcont
    have hden_bound : ∀ ζ ∈ ball (0 : ℂ) 1,
        ‖deriv (Complex.diskMoebius a) ζ‖ ^ (α + 2) ≤ ((1 + ‖a‖) / (1 - ‖a‖)) ^ (α + 2) := by
      intro ζ hζ
      have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
      have hden_lo : 1 - ‖a‖ ≤ ‖1 - star a * ζ‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (star a * ζ)
        have hmul : ‖star a * ζ‖ ≤ ‖a‖ := by
          rw [norm_mul, norm_star]
          exact mul_le_of_le_one_right (norm_nonneg a) (mem_ball_zero_iff.mp hζ).le
        rw [norm_one] at htri; linarith
      have hd_le : ‖deriv (Complex.diskMoebius a) ζ‖ ≤ (1 + ‖a‖) / (1 - ‖a‖) := by
        rw [norm_deriv_diskMoebius ha hζ, div_le_div_iff₀
          (sq_pos_of_pos (norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero_of_mem_ball ha hζ)))
          (by linarith)]
        have hsq : (1 - ‖a‖) ^ 2 ≤ ‖1 - star a * ζ‖ ^ 2 := by nlinarith [norm_nonneg a]
        calc (1 - ‖a‖ ^ 2) * (1 - ‖a‖)
            = (1 + ‖a‖) * (1 - ‖a‖) ^ 2 := by ring
          _ ≤ (1 + ‖a‖) * ‖1 - star a * ζ‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by linarith [norm_nonneg a])
      exact Real.rpow_le_rpow (norm_nonneg _) hd_le (by linarith)
    have hpull_int : Integrable
        (fun ζ ↦ ‖f ζ - f a‖ ^ p * ‖deriv (Complex.diskMoebius a) ζ‖ ^ (α + 2))
        (Complex.normalizedWeightedDiskAreaMeasure α) := by
      refine ((integrable_norm_rpow_add_const hp0 hα f ‖f a‖ (norm_nonneg _)).mul_const
        (((1 + ‖a‖) / (1 - ‖a‖)) ^ (α + 2))).mono' hpull_meas
        ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun ζ hζ ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _))]
      exact mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp0.le)
        (hden_bound ζ hζ) (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _)
    have hsub_int : ∫ ζ, variationQuotientIntegrand α p f a ζ
          ∂Complex.normalizedWeightedDiskAreaMeasure α =
        ‖blochToNormalizedBergman p α hp0 hα (extremalVariation f ha)‖ ^ p -
          ‖blochToNormalizedBergman p α hp0 hα f‖ ^ p := by
      have hg_eq : ∫ ζ, ‖extremalVariation f ha ζ‖ ^ p
            ∂Complex.normalizedWeightedDiskAreaMeasure α =
          ‖blochToNormalizedBergman p α hp0 hα (extremalVariation f ha)‖ ^ p := by
        rw [norm_normalizedBergman_rpow_eq_integral hp0]
        refine integral_congr_ae
          ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun ζ hζ ↦ ?_)
        dsimp only
        rw [blochToNormalizedBergman_apply_of_mem p α hp0 hα (extremalVariation f ha) hζ]
      have hf_eq : ∫ ζ, ‖f ζ‖ ^ p ∂Complex.normalizedWeightedDiskAreaMeasure α =
          ‖blochToNormalizedBergman p α hp0 hα f‖ ^ p := by
        rw [norm_normalizedBergman_rpow_eq_integral hp0]
        refine integral_congr_ae
          ((ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun ζ hζ ↦ ?_)
        dsimp only
        rw [blochToNormalizedBergman_apply_of_mem p α hp0 hα f hζ]
      dsimp only [variationQuotientIntegrand]
      rw [integral_sub hpull_int hf_int_p, ← integral_norm_rpow_extremalVariation hα f ha,
        hg_eq, hf_eq]
    have hnorm_le : ‖blochToNormalizedBergman p α hp0 hα (extremalVariation f ha)‖ ≤
        ‖blochToNormalizedBergman p α hp0 hα f‖ := by
      have hf_norm : f.seminorm = ‖f‖ := by
        rw [Complex.DiskBlochSpace.norm_eq_norm_zero_add_seminorm, hf0, norm_zero, zero_add]
      calc ‖blochToNormalizedBergman p α hp0 hα (extremalVariation f ha)‖
          ≤ blochBergmanNormZero α p * ‖extremalVariation f ha‖ :=
            bergmanNorm_le_blochBergmanNormZero_mul hp0 hα (extremalVariation f ha)
              (extremalVariation_zero f ha)
        _ = blochBergmanNormZero α p * ‖f‖ := by rw [norm_extremalVariation, hf_norm]
        _ = ‖blochToNormalizedBergman p α hp0 hα f‖ := hext.symm
    linarith [Real.rpow_le_rpow
      (blochToNormalizedBergman p α hp0 hα (extremalVariation f ha)).norm_nonneg
      hnorm_le hp0.le]
  have hunit_nonpos : ∀ u : ℂ, ‖u‖ = 1 →
      ((∫ ζ, extremalEquationKernel α p f ζ
        ∂Complex.normalizedWeightedDiskAreaMeasure α) * star u).re ≤ 0 := by
    intro u hu
    let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 3)⁻¹
    have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by dsimp only [r]; positivity
    have hr_lt : ∀ n : ℕ, r n < 1 / 2 := fun n ↦ by
      dsimp only [r]
      rw [← one_div, div_lt_div_iff₀ (by positivity) two_pos]
      linarith
    have hr_tend : Tendsto r atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall hr_pos)
      refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 2)).congr fun n ↦ ?_
      dsimp only [Function.comp_apply, r]
      rw [one_div]; push_cast; ring_nf
    let C₀ : ℝ := (4 / 3 : ℝ) * f.seminorm
    let C₁ : ℝ := p * C₀ * (4 : ℝ) ^ (α + 2)
    let C₂ : ℝ := 12 * (α + 2) * (4 : ℝ) ^ (α + 1)
    let bound : ℂ → ℝ := fun ζ ↦ C₁ * (‖f ζ‖ + C₀) ^ (p - 1) + C₂ * ‖f ζ‖ ^ p
    have hbound_int : Integrable bound (Complex.normalizedWeightedDiskAreaMeasure α) :=
      ((integrable_norm_rpow_add_const hp1 hα f C₀
        (mul_nonneg (by norm_num) f.seminorm_nonneg)).const_mul C₁).add
        (hf_int_p.const_mul C₂)
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable
        (fun ζ ↦ (r n)⁻¹ * variationQuotientIntegrand α p f ((r n : ℂ) * u) ζ)
        (Complex.normalizedWeightedDiskAreaMeasure α) := fun n ↦ by
      have ha_mem : (r n : ℂ) * u ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr_pos n).le, hu, mul_one]
        exact (hr_lt n).trans (by norm_num)
      have hd_cont := continuousOn_deriv_diskMoebius ha_mem
      have hcont : ContinuousOn
          (fun ζ ↦ (r n)⁻¹ * variationQuotientIntegrand α p f ((r n : ℂ) * u) ζ)
          (ball (0 : ℂ) 1) :=
        continuousOn_const.mul (ContinuousOn.sub
          (((f.differentiableOn.continuousOn.sub continuousOn_const).norm.rpow_const
            fun _ _ ↦ Or.inr hp0.le).mul (hd_cont.norm.rpow_const fun _ _ ↦ Or.inr (by linarith)))
          (f.differentiableOn.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp0.le))
      exact aestronglyMeasurable_normalizedWeightedDiskAreaMeasure_of_continuousOn hcont
    have hF_bound : ∀ n : ℕ, ∀ᵐ ζ ∂Complex.normalizedWeightedDiskAreaMeasure α,
        ‖(r n)⁻¹ * variationQuotientIntegrand α p f ((r n : ℂ) * u) ζ‖ ≤ bound ζ := fun n ↦
      (ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun ζ hζ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hr_pos n).le)]
        exact norm_variationQuotientIntegrand_le hα hp hf0 hu (hr_pos n) (hr_lt n) hζ
    have hF_lim : ∀ᵐ ζ ∂Complex.normalizedWeightedDiskAreaMeasure α,
        Tendsto (fun n ↦ (r n)⁻¹ * variationQuotientIntegrand α p f ((r n : ℂ) * u) ζ)
          atTop (𝓝 (extremalEquationLimit α p f u ζ)) :=
      (ae_mem_ball_normalizedWeightedDiskAreaMeasure α).mono fun ζ hζ ↦
        (tendsto_variationQuotientIntegrand hα hp hf0 hu hζ).comp hr_tend
    have hint_lim := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int
      hF_bound hF_lim
    have hint_le : ∀ n : ℕ,
        ∫ ζ, (r n)⁻¹ * variationQuotientIntegrand α p f ((r n : ℂ) * u) ζ
          ∂Complex.normalizedWeightedDiskAreaMeasure α ≤ 0 := fun n ↦ by
      have ha_mem : (r n : ℂ) * u ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr_pos n).le, hu, mul_one]
        exact (hr_lt n).trans (by norm_num)
      rw [integral_const_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hr_pos n).le) (hvar_nonpos ha_mem)
    have hlim_nonpos : ∫ ζ, extremalEquationLimit α p f u ζ
        ∂Complex.normalizedWeightedDiskAreaMeasure α ≤ 0 :=
      le_of_tendsto hint_lim (Eventually.of_forall hint_le)
    have hker_int : Integrable (extremalEquationKernel α p f)
        (Complex.normalizedWeightedDiskAreaMeasure α) := by
      refine (((integrable_norm_rpow_mul_id hp0 hα f).const_mul ((2 * (α + 2) : ℝ) : ℂ)).sub
        ((integrable_norm_rpow_sub_two_mul_self hp hα f).const_mul
          ((p : ℂ) * star (deriv f 0)))).congr (Eventually.of_forall fun ζ ↦ ?_)
      dsimp only [Pi.sub_apply, extremalEquationKernel]; push_cast; ring
    have heq_int : ∫ ζ, extremalEquationLimit α p f u ζ
          ∂Complex.normalizedWeightedDiskAreaMeasure α =
        ((∫ ζ, extremalEquationKernel α p f ζ
          ∂Complex.normalizedWeightedDiskAreaMeasure α) * star u).re := by
      simp_rw [extremalEquationLimit_eq_re α p hp f u, ← Complex.reCLM_apply]
      rw [Complex.reCLM.integral_comp_comm (hker_int.mul_const (star u)), integral_mul_const]
    rwa [heq_int] at hlim_nonpos
  set W : ℂ := ∫ ζ, extremalEquationKernel α p f ζ ∂Complex.normalizedWeightedDiskAreaMeasure α
  have hW0 : W = 0 := by
    by_contra hW_ne
    have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW_ne
    set u : ℂ := W / (‖W‖ : ℂ)
    have hu : ‖u‖ = 1 := by
      rw [norm_div, Complex.norm_of_nonneg hW_pos.le, div_self hW_pos.ne']
    have hre_le := hunit_nonpos u hu
    have hmul : W * star u = (‖W‖ : ℂ) := by
      have hconj : W * (starRingEnd ℂ) W = ((‖W‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj']; push_cast; rfl
      dsimp only [u]
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← mul_div_assoc, hconj,
        Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hW_pos.ne')]
    rw [hmul, Complex.ofReal_re] at hre_le
    linarith
  have h1c := (integrable_norm_rpow_mul_id hp0 hα f).const_mul ((2 * (α + 2) : ℝ) : ℂ)
  have h2c := (integrable_norm_rpow_sub_two_mul_self hp hα f).const_mul
    ((p : ℂ) * star (deriv f 0))
  have hW_expand :
      ((2 * (α + 2) : ℝ) : ℂ) *
          (∫ z, ((‖f z‖ ^ p : ℝ) : ℂ) * z ∂Complex.normalizedWeightedDiskAreaMeasure α) -
        (p : ℂ) * star (deriv f 0) *
          (∫ z, ((‖f z‖ ^ (p - 2) : ℝ) : ℂ) * f z
            ∂Complex.normalizedWeightedDiskAreaMeasure α) = 0 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub h1c h2c]
    convert hW0 using 1
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only [extremalEquationKernel]; push_cast; ring
  have hc_ne : ((2 * (α + 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα2.ne'
  have hsolve : ((2 * (α + 2) : ℝ) : ℂ) *
      (∫ z, ((‖f z‖ ^ p : ℝ) : ℂ) * z ∂Complex.normalizedWeightedDiskAreaMeasure α) =
      (p : ℂ) * star (deriv f 0) *
        (∫ z, ((‖f z‖ ^ (p - 2) : ℝ) : ℂ) * f z
          ∂Complex.normalizedWeightedDiskAreaMeasure α) :=
    sub_eq_zero.mp hW_expand
  calc ∫ z, ((‖f z‖ ^ p : ℝ) : ℂ) * z ∂Complex.normalizedWeightedDiskAreaMeasure α
      = ((p : ℂ) * star (deriv f 0) *
          (∫ z, ((‖f z‖ ^ (p - 2) : ℝ) : ℂ) * f z
            ∂Complex.normalizedWeightedDiskAreaMeasure α)) /
          ((2 * (α + 2) : ℝ) : ℂ) :=
        eq_div_of_mul_eq hc_ne (by rw [mul_comm]; exact hsolve)
    _ = ((p / (2 * (α + 2)) : ℝ) : ℂ) * star (deriv f 0) *
          ∫ z, ((‖f z‖ ^ (p - 2) : ℝ) : ℂ) * f z
            ∂Complex.normalizedWeightedDiskAreaMeasure α := by
        push_cast; ring

end ExtremalIntegralEquation

end Papers.arxiv_2107_11315
