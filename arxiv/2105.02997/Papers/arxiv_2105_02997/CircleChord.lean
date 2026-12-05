module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brad Osgood, "A Note on the Convolution of
   Circle Impulses", arXiv:2105.02997 (v1), https://arxiv.org/abs/2105.02997. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2105_02997.DeltaZeros

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Trigonometric.HalfAngle

/-!
# Circle-Chord Roots, Distributional $\delta(\rho - \Psi(\theta))$, and Angular Substitution

This module formalizes the circle-chord geometry and root analysis from Section III.A ("$\delta$
and Zeros") of Brad Osgood, *A Note on the Convolution of Circle Impulses* (`arXiv:2105.02997v1`).

We study $\Psi(\theta) = \sqrt{R_1^2 + R_2^2 - 2 R_1 R_2 \cos\theta}$ and
$\Phi(\theta) = \rho - \Psi(\theta)$, prove the derivative formula and endpoint corner
counterexamples when $R_1 = R_2$, characterize the zeros $\theta_1, \theta_2$ inside the open
annulus $|R_1 - R_2| < \rho < R_1 + R_2$, simplify $|\Phi'(\theta)|$, evaluate
$\delta(\rho - \Psi(\theta))$ on $(0, 2\pi)$, and prove the angular-to-radial substitution
identity `integral_circleChordDist_zero_two_pi`.

## Main declarations

* `Papers.arxiv_2105_02997.circleChordDist`, `Papers.arxiv_2105_02997.circleChordDist_def`,
  `Papers.arxiv_2105_02997.circleChordZeroFun`,
  `Papers.arxiv_2105_02997.circleChordZeroFun_def`:
  chord length $\Psi(\theta)$ and mismatch function $\Phi(\theta) = \rho - \Psi(\theta)$, with
  symmetry, periodicity, triangle bounds, and exact extrema.
* `Papers.arxiv_2105_02997.hasDerivAt_circleChordZeroFun_of_ne`,
  `Papers.arxiv_2105_02997.hasDerivAt_circleChordZeroFun_of_mem_Ioo`,
  `Papers.arxiv_2105_02997.deriv_circleChordZeroFun_eq_zero_iff_of_ne`,
  `Papers.arxiv_2105_02997.deriv_circleChordZeroFun_eq_zero_iff_of_mem_Ioo`:
  derivative formula and critical points of $\Phi(\theta)$.
* `Papers.arxiv_2105_02997.circleChordDist_same`,
  `Papers.arxiv_2105_02997.hasDerivWithinAt_circleChordZeroFun_same_Ici_zero`,
  `Papers.arxiv_2105_02997.hasDerivWithinAt_circleChordZeroFun_same_Iic_zero`,
  `Papers.arxiv_2105_02997.not_differentiableAt_circleChordZeroFun_same_zero`,
  `Papers.arxiv_2105_02997.not_differentiableAt_circleChordZeroFun_same_two_pi`,
  `Papers.arxiv_2105_02997.not_differentiableAt_circleChordZeroFun_one`:
  equal-radii half-angle identity and corner non-differentiability witnesses at $\theta = 0$ and
  $\theta = 2\pi$.
* `Papers.arxiv_2105_02997.circleChordZeroFun_eq_zero_iff_cos`,
  `Papers.arxiv_2105_02997.circleZeroAngle₁`, `Papers.arxiv_2105_02997.circleZeroAngle₁_def`,
  `Papers.arxiv_2105_02997.circleZeroAngle₂`, `Papers.arxiv_2105_02997.circleZeroAngle₂_def`,
  `Papers.arxiv_2105_02997.sq_deriv_circleChordZeroFun_of_eq_zero`,
  `Papers.arxiv_2105_02997.abs_deriv_circleChordZeroFun_of_eq_zero`:
  cosine root characterization, explicit intersection angles in $(0, \pi)$ and $(\pi, 2\pi)$, and
  simplification of $\Phi'(\theta)^2$ and $|\Phi'(\theta)|$ at zeros.
* `Papers.arxiv_2105_02997.pullbackDiracZero1D_circleChordZeroFun_annulus`,
  `Papers.arxiv_2105_02997.pullbackDiracZero1D_circleChordZeroFun_eq_zero_of_not_mem_annulus`:
  explicit distributional evaluation of $\delta(\rho - \Psi(\theta))$ on $(0, 2\pi)$ inside and
  outside the open annulus $|R_1 - R_2| < \rho < R_1 + R_2$.
* `Papers.arxiv_2105_02997.integral_circleChordDist_zero_two_pi`:
  angular-to-radial integral substitution identity on $[0, 2\pi]$.

## Source correspondence

* `circle_convolution.tex` Section III, unlabelled definitions of $\Psi(\theta)$ and
  $\Phi(\theta)$: `circleChordDist`, `circleChordZeroFun`.
* `circle_convolution.tex` Section III.A (``):
  `hasDerivAt_circleChordZeroFun_of_ne`, `hasDerivAt_circleChordZeroFun_of_mem_Ioo`,
  `deriv_circleChordZeroFun_eq_zero_iff_of_ne`, `deriv_circleChordZeroFun_eq_zero_iff_of_mem_Ioo`.
* `circle_convolution.tex` Section III.A (``):
  `circleZeroAngle₁_mem_Ioo`, `circleZeroAngle₂_mem_Ioo`,
  `setOf_mem_Icc_circleChordZeroFun_eq_zero`, `setOf_mem_Ioo_circleChordZeroFun_eq_zero`,
  `circleChordZeroFun_ne_zero_of_not_mem_annulus`.
* `circle_convolution.tex` Section III.A (`` and $\Phi'(\theta)^2$
  simplification): `circleChordZeroFun_eq_zero_iff_cos`, `sq_deriv_circleChordZeroFun_of_eq_zero`,
  `abs_deriv_circleChordZeroFun_of_eq_zero`.
* `circle_convolution.tex` Section III.A (explicit $\delta(\Phi(\theta))$ and $[0, 2\pi]$
  integral evaluation): `pullbackDiracZero1D_circleChordZeroFun_annulus`,
  `pullbackDiracZero1D_circleChordZeroFun_eq_zero_of_not_mem_annulus`,
  `integral_circleChordDist_zero_two_pi`.

## Formalization Notes

* Statement discrepancy on `` at endpoints when $R_1 = R_2$: Section III.A
  writes $\Phi'(\theta) = -R_1 R_2 \sin\theta / (R_1^2 + R_2^2 - 2 R_1 R_2 \cos\theta)^{1/2}$ and
  remarks that this derivative is zero at $\theta = 0, \pi, 2\pi$ and only there. For distinct
  radii $R_1 \neq R_2$ (`hasDerivAt_circleChordZeroFun_of_ne`), $\Phi$ is indeed differentiable on
  all of $\mathbb{R}$ and $\Phi'(\theta) = 0 \iff \theta \in \{0, \pi, 2\pi\}$ on $[0, 2\pi]$. When
  $R_1 = R_2 = R > 0$, however, $\Psi(\theta) = 2 R |\sin(\theta/2)|$ has distinct one-sided
  derivatives $\mp R$ and $\pm R$ at $\theta = 0$ and $\theta = 2\pi$, so $\Phi$ is not
  differentiable at $\theta = 0$ or $\theta = 2\pi$
  (`not_differentiableAt_circleChordZeroFun_same_zero`,
  `not_differentiableAt_circleChordZeroFun_same_two_pi`). On the open period $(0, 2\pi)$, $\Phi$
  is differentiable for all $R_1, R_2 > 0$ (`hasDerivAt_circleChordZeroFun_of_mem_Ioo`), and the
  annulus condition $|R_1 - R_2| < \rho < R_1 + R_2$ already restricts all zeros strictly inside
  $(0, \pi) \cup (\pi, 2\pi)$.
-/

public section

namespace Papers.arxiv_2105_02997

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions Topology

/-! ### Circle-chord function $\Psi(\theta)$ and mismatch function $\Phi(\theta)$ -/

/-- Euclidean chord distance $\Psi(\theta) = \sqrt{R_1^2 + R_2^2 - 2 R_1 R_2 \cos\theta}$
associated with radii $R_1, R_2$ at angle $\theta$. -/
def circleChordDist (R₁ R₂ θ : ℝ) : ℝ :=
  Real.sqrt (R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ)

/-- Unfolding equation for `circleChordDist`. -/
theorem circleChordDist_def (R₁ R₂ θ : ℝ) :
    circleChordDist R₁ R₂ θ = Real.sqrt (R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ) := by
  rfl

/-- `circleChordDist` is everywhere nonnegative. -/
theorem circleChordDist_nonneg (R₁ R₂ θ : ℝ) : 0 ≤ circleChordDist R₁ R₂ θ :=
  Real.sqrt_nonneg _

/-- Symmetry of `circleChordDist` in the two radii $R_1$ and $R_2$. -/
theorem circleChordDist_comm (R₁ R₂ θ : ℝ) :
    circleChordDist R₁ R₂ θ = circleChordDist R₂ R₁ θ := by
  rw [circleChordDist_def, circleChordDist_def]
  congr 1
  ring

@[simp, grind =]
theorem circleChordDist_neg (R₁ R₂ θ : ℝ) :
    circleChordDist R₁ R₂ (-θ) = circleChordDist R₁ R₂ θ := by
  simp [circleChordDist_def]

/-- Reflection symmetry $\Psi(2\pi - \theta) = \Psi(\theta)$ of `circleChordDist`. -/
@[simp, grind =]
theorem circleChordDist_two_pi_sub (R₁ R₂ θ : ℝ) :
    circleChordDist R₁ R₂ (2 * Real.pi - θ) = circleChordDist R₁ R₂ θ := by
  simp [circleChordDist_def, Real.cos_two_pi_sub]

/-- Periodicity of `circleChordDist` with period $2\pi$. -/
theorem periodic_circleChordDist (R₁ R₂ : ℝ) :
    Function.Periodic (circleChordDist R₁ R₂) (2 * Real.pi) := fun θ ↦ by
  simp [circleChordDist_def, Real.cos_add_two_pi]

@[simp, grind =]
theorem circleChordDist_zero (R₁ R₂ : ℝ) : circleChordDist R₁ R₂ 0 = |R₁ - R₂| := by
  rw [circleChordDist_def, Real.cos_zero,
    show R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * 1 = (R₁ - R₂) ^ 2 by ring, Real.sqrt_sq_eq_abs]

@[simp, grind =]
theorem circleChordDist_two_pi (R₁ R₂ : ℝ) : circleChordDist R₁ R₂ (2 * Real.pi) = |R₁ - R₂| := by
  simpa using periodic_circleChordDist R₁ R₂ 0

@[simp, grind =]
theorem circleChordDist_pi (R₁ R₂ : ℝ) : circleChordDist R₁ R₂ Real.pi = |R₁ + R₂| := by
  rw [circleChordDist_def, Real.cos_pi,
    show R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * (-1) = (R₁ + R₂) ^ 2 by ring, Real.sqrt_sq_eq_abs]

/-- `circleChordDist` is continuous in $\theta$. -/
theorem continuous_circleChordDist (R₁ R₂ : ℝ) : Continuous (circleChordDist R₁ R₂) := by
  rw [show circleChordDist R₁ R₂ =
      fun θ ↦ Real.sqrt (R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ) from
    funext (circleChordDist_def R₁ R₂)]
  fun_prop

/-- Radial chord-mismatch function $\Phi(\theta) = \rho - \Psi(\theta)$ whose zeros locate the
intersection angles of circles of radii $R_1, R_2$ at radial offset $\rho$. -/
def circleChordZeroFun (R₁ R₂ ρ θ : ℝ) : ℝ :=
  ρ - circleChordDist R₁ R₂ θ

/-- Unfolding equation for `circleChordZeroFun`. -/
theorem circleChordZeroFun_def (R₁ R₂ ρ θ : ℝ) :
    circleChordZeroFun R₁ R₂ ρ θ = ρ - circleChordDist R₁ R₂ θ := by
  rfl

@[simp, grind =]
theorem circleChordZeroFun_two_pi_sub (R₁ R₂ ρ θ : ℝ) :
    circleChordZeroFun R₁ R₂ ρ (2 * Real.pi - θ) = circleChordZeroFun R₁ R₂ ρ θ := by
  simp [circleChordZeroFun_def]

/-- Periodicity of `circleChordZeroFun` with period $2\pi$. -/
theorem periodic_circleChordZeroFun (R₁ R₂ ρ : ℝ) :
    Function.Periodic (circleChordZeroFun R₁ R₂ ρ) (2 * Real.pi) := fun θ ↦ by
  simp [circleChordZeroFun_def, periodic_circleChordDist R₁ R₂ θ]

/-! ### Bounds and extrema of $\Psi(\theta)$ on $[0, 2\pi]$ -/

private lemma rad_chord_sq_nonneg {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (θ : ℝ) :
    0 ≤ R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ := by
  have h1 : 0 ≤ 1 - Real.cos θ := sub_nonneg.2 (Real.cos_le_one θ)
  have hmul : 0 ≤ 2 * R₁ * R₂ * (1 - Real.cos θ) := by positivity
  linarith [sq_nonneg (R₁ - R₂), show R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ =
    (R₁ - R₂) ^ 2 + 2 * R₁ * R₂ * (1 - Real.cos θ) by ring]

/-- Lower triangle bound $|R_1 - R_2| \le \Psi(\theta)$ for nonnegative radii $R_1, R_2 \ge 0$. -/
theorem abs_sub_le_circleChordDist {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (θ : ℝ) :
    |R₁ - R₂| ≤ circleChordDist R₁ R₂ θ := by
  rw [circleChordDist_def, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h1 : 0 ≤ 1 - Real.cos θ := sub_nonneg.2 (Real.cos_le_one θ)
  have hmul : 0 ≤ 2 * R₁ * R₂ * (1 - Real.cos θ) := by positivity
  linarith [show R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ - (R₁ - R₂) ^ 2 =
    2 * R₁ * R₂ * (1 - Real.cos θ) by ring]

/-- Upper triangle bound $\Psi(\theta) \le R_1 + R_2$ for nonnegative radii $R_1, R_2 \ge 0$. -/
theorem circleChordDist_le_add {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (θ : ℝ) :
    circleChordDist R₁ R₂ θ ≤ R₁ + R₂ := by
  rw [circleChordDist_def, ← Real.sqrt_sq (by positivity : 0 ≤ R₁ + R₂)]
  refine Real.sqrt_le_sqrt ?_
  have h1 : 0 ≤ 1 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
  have hmul : 0 ≤ 2 * R₁ * R₂ * (1 + Real.cos θ) := by positivity
  linarith [show (R₁ + R₂) ^ 2 - (R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ) =
    2 * R₁ * R₂ * (1 + Real.cos θ) by ring]

/-- For $R_1, R_2 > 0$ and $\theta \in [0, 2\pi]$, $\Psi(\theta)$ attains its minimum value
$|R_1 - R_2|$ if and only if $\theta = 0$ or $\theta = 2\pi$. -/
theorem circleChordDist_eq_abs_sub_iff {R₁ R₂ θ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    circleChordDist R₁ R₂ θ = |R₁ - R₂| ↔ θ = 0 ∨ θ = 2 * Real.pi := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · rw [circleChordDist_def, Real.sqrt_eq_iff_eq_sq (rad_chord_sq_nonneg hR₁.le hR₂.le θ)
      (abs_nonneg _), sq_abs] at heq
    have hcos : Real.cos θ = 1 := by
      have hprod : 2 * R₁ * R₂ * (1 - Real.cos θ) = 0 := by linarith
      have hne : 2 * R₁ * R₂ ≠ 0 := by positivity
      linarith [(mul_eq_zero.1 hprod).resolve_left hne]
    by_contra hnot; push Not at hnot
    linarith [TauCeti.one_sub_cos_pos (lt_of_le_of_ne hθ.1 hnot.1.symm)
      (lt_of_le_of_ne hθ.2 hnot.2)]
  · rintro (rfl | rfl) <;> simp

/-- For $R_1, R_2 > 0$ and $\theta \in [0, 2\pi]$, $\Psi(\theta)$ attains its maximum value
$R_1 + R_2$ if and only if $\theta = \pi$. -/
theorem circleChordDist_eq_add_iff {R₁ R₂ θ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    circleChordDist R₁ R₂ θ = R₁ + R₂ ↔ θ = Real.pi := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by simp [h, abs_of_pos (add_pos hR₁ hR₂)]⟩
  rw [circleChordDist_def, Real.sqrt_eq_iff_eq_sq (rad_chord_sq_nonneg hR₁.le hR₂.le θ)
    (by positivity)] at heq
  have hcos : Real.cos θ = -1 := by
    have hprod : 2 * R₁ * R₂ * (1 + Real.cos θ) = 0 := by linarith
    have hne : 2 * R₁ * R₂ ≠ 0 := by positivity
    linarith [(mul_eq_zero.1 hprod).resolve_left hne]
  rcases lt_trichotomy θ Real.pi with hlt | rfl | hgt
  · linarith [TauCeti.one_add_cos_pos (by linarith [hθ.1, Real.pi_pos]) hlt]
  · rfl
  · have hpos := TauCeti.one_add_cos_pos (θ := 2 * Real.pi - θ)
      (by linarith [hθ.2, Real.pi_pos]) (by linarith)
    rw [Real.cos_two_pi_sub] at hpos; linarith

/-! ### Derivative of $\Phi(\theta)$ and equal-radii endpoint corner counterexamples -/

private lemma rad_chord_pos_of_ne {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hne : R₁ ≠ R₂)
    (θ : ℝ) : 0 < R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ := by
  have hsq_pos : 0 < (R₁ - R₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
  have h1 : 0 ≤ 1 - Real.cos θ := sub_nonneg.2 (Real.cos_le_one θ)
  have hmul : 0 ≤ 2 * R₁ * R₂ * (1 - Real.cos θ) := by positivity
  linarith [show R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ =
    (R₁ - R₂) ^ 2 + 2 * R₁ * R₂ * (1 - Real.cos θ) by ring]

private lemma rad_chord_pos_of_mem_Ioo {R₁ R₂ θ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    0 < R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ := by
  have h1 : 0 < 1 - Real.cos θ := TauCeti.one_sub_cos_pos hθ.1 hθ.2
  have hmul : 0 < 2 * R₁ * R₂ * (1 - Real.cos θ) := by positivity
  linarith [sq_nonneg (R₁ - R₂), show R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ =
    (R₁ - R₂) ^ 2 + 2 * R₁ * R₂ * (1 - Real.cos θ) by ring]

private lemma circleChordDist_pos_of_mem_Ioo {R₁ R₂ θ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) : 0 < circleChordDist R₁ R₂ θ :=
  Real.sqrt_pos.2 (rad_chord_pos_of_mem_Ioo hR₁ hR₂ hθ)

private lemma hasDerivAt_circleChordZeroFun_of_rad_pos {R₁ R₂ ρ θ : ℝ}
    (hpos : 0 < R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ) :
    HasDerivAt (circleChordZeroFun R₁ R₂ ρ)
      (-(R₁ * R₂ * Real.sin θ) / Real.sqrt (R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ)) θ := by
  have hinner : HasDerivAt (fun t ↦ R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos t)
      (2 * R₁ * R₂ * Real.sin θ) θ :=
    ((hasDerivAt_const θ (R₁ ^ 2 + R₂ ^ 2)).sub
      ((Real.hasDerivAt_cos θ).const_mul (2 * R₁ * R₂))).congr_deriv (by ring)
  refine ((hasDerivAt_const θ ρ).sub (hinner.sqrt hpos.ne')).congr_deriv ?_
  have h2 : Real.sqrt (R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ) ≠ 0 :=
    (Real.sqrt_pos.2 hpos).ne'
  field_simp [h2]; ring

/-- For distinct positive radii $R_1 \neq R_2$, $\Phi(\theta) = \rho - \Psi(\theta)$ is
differentiable at every $\theta \in \mathbb{R}$ with derivative
$-R_1 R_2 \sin\theta / \sqrt{R_1^2 + R_2^2 - 2 R_1 R_2 \cos\theta}$
(``). -/
theorem hasDerivAt_circleChordZeroFun_of_ne {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hne : R₁ ≠ R₂) (ρ θ : ℝ) :
    HasDerivAt (circleChordZeroFun R₁ R₂ ρ)
      (-(R₁ * R₂ * Real.sin θ) / Real.sqrt (R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ)) θ :=
  hasDerivAt_circleChordZeroFun_of_rad_pos (rad_chord_pos_of_ne hR₁ hR₂ hne θ)

private lemma sin_eq_zero_iff_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    Real.sin θ = 0 ↔ θ = 0 ∨ θ = Real.pi ∨ θ = 2 * Real.pi := by
  refine ⟨fun hsin ↦ ?_, ?_⟩
  · by_cases h0 : θ = 0
    · exact Or.inl h0
    by_cases hpi : θ = Real.pi
    · exact Or.inr (Or.inl hpi)
    by_cases h2pi : θ = 2 * Real.pi
    · exact Or.inr (Or.inr h2pi)
    rcases lt_or_gt_of_ne hpi with hlt | hgt
    · linarith [Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hθ.1 (Ne.symm h0)) hlt]
    · have hpos := Real.sin_pos_of_pos_of_lt_pi (x := 2 * Real.pi - θ)
        (by linarith [lt_of_le_of_ne hθ.2 h2pi]) (by linarith)
      rw [Real.sin_two_pi_sub] at hpos; linarith
  · rintro (rfl | rfl | rfl) <;> simp

/-- For distinct positive radii $R_1 \neq R_2$ and $\theta \in [0, 2\pi]$, $\Phi'(\theta) = 0$ if
and only if $\theta \in \{0, \pi, 2\pi\}$. -/
theorem deriv_circleChordZeroFun_eq_zero_iff_of_ne {R₁ R₂ ρ θ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hne : R₁ ≠ R₂) (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    deriv (circleChordZeroFun R₁ R₂ ρ) θ = 0 ↔ θ = 0 ∨ θ = Real.pi ∨ θ = 2 * Real.pi := by
  rw [(hasDerivAt_circleChordZeroFun_of_ne hR₁ hR₂ hne ρ θ).deriv]
  have hpos : 0 < Real.sqrt (R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ) :=
    Real.sqrt_pos.2 (rad_chord_pos_of_ne hR₁ hR₂ hne θ)
  rw [div_eq_zero_iff, neg_eq_zero, mul_eq_zero, mul_eq_zero]
  simp [hR₁.ne', hR₂.ne', hpos.ne', sin_eq_zero_iff_of_mem_Icc hθ]

/-- For arbitrary positive radii $R_1, R_2 > 0$ (including $R_1 = R_2$) and
$\theta \in (0, 2\pi)$, $\Phi(\theta) = \rho - \Psi(\theta)$ has derivative
$-R_1 R_2 \sin\theta / \sqrt{R_1^2 + R_2^2 - 2 R_1 R_2 \cos\theta}$. -/
theorem hasDerivAt_circleChordZeroFun_of_mem_Ioo {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (ρ : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    HasDerivAt (circleChordZeroFun R₁ R₂ ρ)
      (-(R₁ * R₂ * Real.sin θ) / Real.sqrt (R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ)) θ :=
  hasDerivAt_circleChordZeroFun_of_rad_pos (rad_chord_pos_of_mem_Ioo hR₁ hR₂ hθ)

/-- For arbitrary positive radii $R_1, R_2 > 0$ and $\theta \in (0, 2\pi)$, $\Phi'(\theta) = 0$ if
and only if $\theta = \pi$. -/
theorem deriv_circleChordZeroFun_eq_zero_iff_of_mem_Ioo {R₁ R₂ ρ θ : ℝ} (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    deriv (circleChordZeroFun R₁ R₂ ρ) θ = 0 ↔ θ = Real.pi := by
  rw [(hasDerivAt_circleChordZeroFun_of_mem_Ioo hR₁ hR₂ ρ hθ).deriv]
  have hpos : 0 < Real.sqrt (R₁ ^ 2 + R₂ ^ 2 - 2 * R₁ * R₂ * Real.cos θ) :=
    circleChordDist_pos_of_mem_Ioo hR₁ hR₂ hθ
  rw [div_eq_zero_iff, neg_eq_zero, mul_eq_zero, mul_eq_zero]
  simp only [hR₁.ne', hR₂.ne', hpos.ne', false_or, or_false,
    sin_eq_zero_iff_of_mem_Icc (Ioo_subset_Icc_self hθ)]
  exact ⟨fun h ↦ h.resolve_left hθ.1.ne' |>.resolve_right hθ.2.ne, fun h ↦ Or.inr (Or.inl h)⟩

/-- Equal-radii half-angle identity: for $R > 0$, $\Psi(\theta) = 2 R |\sin(\theta / 2)|$. -/
theorem circleChordDist_same {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    circleChordDist R R θ = 2 * R * |Real.sin (θ / 2)| := by
  rw [circleChordDist_def]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    nth_rw 1 [show θ = 2 * (θ / 2) by ring]
    rw [Real.cos_two_mul, Real.sin_sq]; ring
  rw [show R ^ 2 + R ^ 2 - 2 * R * R * Real.cos θ = (2 * R * Real.sin (θ / 2)) ^ 2 by
    rw [hcos]; ring, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by positivity)]

/-- Right-hand derivative of $\Phi(\theta) = \rho - \Psi(\theta)$ at $\theta = 0$ for equal radii
$R_1 = R_2 = R > 0$ equals $-R$. -/
theorem hasDerivWithinAt_circleChordZeroFun_same_Ici_zero {R : ℝ} (hR : 0 < R) (ρ : ℝ) :
    HasDerivWithinAt (circleChordZeroFun R R ρ) (-R) (Set.Ici 0) 0 := by
  have hg : HasDerivWithinAt (fun θ : ℝ ↦ ρ - 2 * R * Real.sin (θ / 2)) (-R) (Set.Ici 0) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ ↦ θ / 2) (1 / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const 2
    exact (((hasDerivAt_const (0 : ℝ) ρ).sub
      (((Real.hasDerivAt_sin (0 / 2)).comp 0 h1).const_mul (2 * R))).hasDerivWithinAt).congr_deriv
      (by simp; ring)
  refine hg.congr_of_eventuallyEq ?_ (by simp [circleChordZeroFun_def])
  filter_upwards [Icc_mem_nhdsGE Real.pi_pos] with θ hθ
  have hsin : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  rw [circleChordZeroFun_def, circleChordDist_same hR, abs_of_nonneg hsin]

/-- Left-hand derivative of $\Phi(\theta) = \rho - \Psi(\theta)$ at $\theta = 0$ for equal radii
$R_1 = R_2 = R > 0$ equals $+R$. -/
theorem hasDerivWithinAt_circleChordZeroFun_same_Iic_zero {R : ℝ} (hR : 0 < R) (ρ : ℝ) :
    HasDerivWithinAt (circleChordZeroFun R R ρ) R (Set.Iic 0) 0 := by
  have hg : HasDerivWithinAt (fun θ : ℝ ↦ ρ + 2 * R * Real.sin (θ / 2)) R (Set.Iic 0) 0 := by
    have h1 : HasDerivAt (fun θ : ℝ ↦ θ / 2) (1 / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const 2
    exact (((hasDerivAt_const (0 : ℝ) ρ).add
      (((Real.hasDerivAt_sin (0 / 2)).comp 0 h1).const_mul (2 * R))).hasDerivWithinAt).congr_deriv
      (by simp; ring)
  refine hg.congr_of_eventuallyEq ?_ (by simp [circleChordZeroFun_def])
  filter_upwards [Icc_mem_nhdsLE (neg_lt_zero.2 Real.pi_pos)] with θ hθ
  have hsin : Real.sin (θ / 2) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hθ.2]) (by linarith [hθ.1, Real.pi_pos])
  rw [circleChordZeroFun_def, circleChordDist_same hR, abs_of_nonpos hsin]; ring

/-- For equal radii $R_1 = R_2 = R > 0$, $\Phi(\theta) = \rho - \Psi(\theta)$ has a corner at
$\theta = 0$ and is not differentiable there. -/
theorem not_differentiableAt_circleChordZeroFun_same_zero {R : ℝ} (hR : 0 < R) (ρ : ℝ) :
    ¬ DifferentiableAt ℝ (circleChordZeroFun R R ρ) 0 := by
  intro hd
  have hIci : UniqueDiffWithinAt ℝ (Set.Ici (0 : ℝ)) (0 : ℝ) :=
    uniqueDiffOn_Ici (0 : ℝ) (0 : ℝ) (le_rfl : (0 : ℝ) ≤ 0)
  have hIic : UniqueDiffWithinAt ℝ (Set.Iic (0 : ℝ)) (0 : ℝ) :=
    uniqueDiffOn_Iic (0 : ℝ) (0 : ℝ) (le_rfl : (0 : ℝ) ≤ 0)
  have hr1 := (hasDerivWithinAt_circleChordZeroFun_same_Ici_zero hR ρ).derivWithin hIci
  have hr2 := (hd.hasDerivAt.hasDerivWithinAt (s := Set.Ici (0 : ℝ))).derivWithin hIci
  have hl1 := (hasDerivWithinAt_circleChordZeroFun_same_Iic_zero hR ρ).derivWithin hIic
  have hl2 := (hd.hasDerivAt.hasDerivWithinAt (s := Set.Iic (0 : ℝ))).derivWithin hIic
  linarith

/-- For equal radii $R_1 = R_2 = R > 0$, $\Phi(\theta) = \rho - \Psi(\theta)$ is not
differentiable at $\theta = 2\pi$. -/
theorem not_differentiableAt_circleChordZeroFun_same_two_pi {R : ℝ} (hR : 0 < R) (ρ : ℝ) :
    ¬ DifferentiableAt ℝ (circleChordZeroFun R R ρ) (2 * Real.pi) := by
  intro hd
  have hd0 : DifferentiableAt ℝ (circleChordZeroFun R R ρ) ((0 : ℝ) + 2 * Real.pi) := by
    simpa using hd
  have hcomp : DifferentiableAt ℝ (fun θ ↦ circleChordZeroFun R R ρ (θ + 2 * Real.pi)) 0 :=
    DifferentiableAt.comp (f := fun θ : ℝ ↦ θ + 2 * Real.pi) (g := circleChordZeroFun R R ρ) 0 hd0
      (differentiableAt_id.add_const (2 * Real.pi))
  rw [funext (periodic_circleChordZeroFun R R ρ)] at hcomp
  exact not_differentiableAt_circleChordZeroFun_same_zero hR ρ hcomp

/-- Concrete equal-radii non-differentiability witness at $R_1 = R_2 = \rho = 1$, $\theta = 0$. -/
theorem not_differentiableAt_circleChordZeroFun_one :
    ¬ DifferentiableAt ℝ (circleChordZeroFun 1 1 1) 0 :=
  not_differentiableAt_circleChordZeroFun_same_zero zero_lt_one 1

/-! ### Cosine root formula, annulus intersection angles, and $\Phi'(\theta)^2$ simplification -/

/-- For $R_1, R_2 > 0$ and $\rho \ge 0$, $\Phi(\theta) = 0$ if and only if
$\cos\theta = \frac{R_1^2 + R_2^2 - \rho^2}{2 R_1 R_2}$ (``). -/
theorem circleChordZeroFun_eq_zero_iff_cos {R₁ R₂ ρ θ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hρ : 0 ≤ ρ) :
    circleChordZeroFun R₁ R₂ ρ θ = 0 ↔
      Real.cos θ = (R₁ ^ 2 + R₂ ^ 2 - ρ ^ 2) / (2 * R₁ * R₂) := by
  rw [circleChordZeroFun_def, sub_eq_zero, eq_comm, circleChordDist_def,
    Real.sqrt_eq_iff_eq_sq (rad_chord_sq_nonneg hR₁.le hR₂.le θ) hρ]
  have hne : 2 * R₁ * R₂ ≠ 0 := by positivity
  rw [eq_div_iff hne]
  constructor <;> intro h <;> linarith

/-- Principal intersection angle
$\theta_1 = \arccos\!\left(\frac{R_1^2 + R_2^2 - \rho^2}{2 R_1 R_2}\right) \in [0, \pi]$. -/
def circleZeroAngle₁ (R₁ R₂ ρ : ℝ) : ℝ :=
  Real.arccos ((R₁ ^ 2 + R₂ ^ 2 - ρ ^ 2) / (2 * R₁ * R₂))

/-- Unfolding equation for `circleZeroAngle₁`. -/
theorem circleZeroAngle₁_def (R₁ R₂ ρ : ℝ) :
    circleZeroAngle₁ R₁ R₂ ρ = Real.arccos ((R₁ ^ 2 + R₂ ^ 2 - ρ ^ 2) / (2 * R₁ * R₂)) := by
  rfl

/-- Reflected intersection angle $\theta_2 = 2\pi - \theta_1 \in [\pi, 2\pi]$. -/
def circleZeroAngle₂ (R₁ R₂ ρ : ℝ) : ℝ :=
  2 * Real.pi - circleZeroAngle₁ R₁ R₂ ρ

/-- Unfolding equation for `circleZeroAngle₂`. -/
theorem circleZeroAngle₂_def (R₁ R₂ ρ : ℝ) :
    circleZeroAngle₂ R₁ R₂ ρ = 2 * Real.pi - circleZeroAngle₁ R₁ R₂ ρ := by
  rfl

private lemma cos_ratio_mem_Ioo_of_annulus {R₁ R₂ ρ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hρ₁ : |R₁ - R₂| < ρ) (hρ₂ : ρ < R₁ + R₂) :
    (R₁ ^ 2 + R₂ ^ 2 - ρ ^ 2) / (2 * R₁ * R₂) ∈ Set.Ioo (-1) 1 := by
  have hden : 0 < 2 * R₁ * R₂ := by positivity
  have hρ_pos : 0 < ρ := (abs_nonneg _).trans_lt hρ₁
  have hsq₁ : (R₁ - R₂) ^ 2 < ρ ^ 2 := by
    rw [← sq_abs (R₁ - R₂)]
    exact sq_lt_sq.2 (by rwa [abs_abs, abs_of_pos hρ_pos])
  have hsq₂ : ρ ^ 2 < (R₁ + R₂) ^ 2 :=
    sq_lt_sq.2 (by rw [abs_of_pos hρ_pos, abs_of_pos (add_pos hR₁ hR₂)]; exact hρ₂)
  exact ⟨(lt_div_iff₀ hden).2 (by linarith), (div_lt_iff₀ hden).2 (by linarith)⟩

/-- When $|R_1 - R_2| < \rho < R_1 + R_2$, the principal zero $\theta_1$ lies strictly in
$(0, \pi)$. -/
theorem circleZeroAngle₁_mem_Ioo {R₁ R₂ ρ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hρ₁ : |R₁ - R₂| < ρ) (hρ₂ : ρ < R₁ + R₂) :
    circleZeroAngle₁ R₁ R₂ ρ ∈ Set.Ioo 0 Real.pi := by
  obtain ⟨hl, hu⟩ := cos_ratio_mem_Ioo_of_annulus hR₁ hR₂ hρ₁ hρ₂
  exact ⟨Real.arccos_pos.2 hu, Real.arccos_lt_pi.2 hl⟩

/-- When $|R_1 - R_2| < \rho < R_1 + R_2$, the reflected zero $\theta_2 = 2\pi - \theta_1$ lies
strictly in $(\pi, 2\pi)$. -/
theorem circleZeroAngle₂_mem_Ioo {R₁ R₂ ρ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hρ₁ : |R₁ - R₂| < ρ) (hρ₂ : ρ < R₁ + R₂) :
    circleZeroAngle₂ R₁ R₂ ρ ∈ Set.Ioo Real.pi (2 * Real.pi) := by
  obtain ⟨hl, hu⟩ := circleZeroAngle₁_mem_Ioo hR₁ hR₂ hρ₁ hρ₂
  rw [circleZeroAngle₂_def]
  exact ⟨by linarith, by linarith⟩

/-- When $|R_1 - R_2| < \rho < R_1 + R_2$, the two intersection angles $\theta_1$ and $\theta_2$
are distinct. -/
theorem circleZeroAngle₁_ne_circleZeroAngle₂ {R₁ R₂ ρ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hρ₁ : |R₁ - R₂| < ρ) (hρ₂ : ρ < R₁ + R₂) :
    circleZeroAngle₁ R₁ R₂ ρ ≠ circleZeroAngle₂ R₁ R₂ ρ := by
  linarith [(circleZeroAngle₁_mem_Ioo hR₁ hR₂ hρ₁ hρ₂).2,
    (circleZeroAngle₂_mem_Ioo hR₁ hR₂ hρ₁ hρ₂).1]

/-- On $[0, 2\pi]$, for $|R_1 - R_2| < \rho < R_1 + R_2$, the zero set of $\Phi(\theta)$ consists
of the two angles $\{\theta_1, \theta_2\}$. -/
theorem setOf_mem_Icc_circleChordZeroFun_eq_zero {R₁ R₂ ρ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hρ₁ : |R₁ - R₂| < ρ) (hρ₂ : ρ < R₁ + R₂) :
    {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | circleChordZeroFun R₁ R₂ ρ θ = 0} =
      {circleZeroAngle₁ R₁ R₂ ρ, circleZeroAngle₂ R₁ R₂ ρ} := by
  have hρ_nonneg : 0 ≤ ρ := (abs_nonneg _).trans hρ₁.le
  obtain ⟨hcl, hcu⟩ := cos_ratio_mem_Ioo_of_annulus hR₁ hR₂ hρ₁ hρ₂
  have hθ₁ := circleZeroAngle₁_mem_Ioo hR₁ hR₂ hρ₁ hρ₂
  have hθ₂ := circleZeroAngle₂_mem_Ioo hR₁ hR₂ hρ₁ hρ₂
  ext θ
  simp only [Set.mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hθ, hz⟩ ↦ ?_, ?_⟩
  · rw [circleChordZeroFun_eq_zero_iff_cos hR₁ hR₂ hρ_nonneg] at hz
    rcases le_total θ Real.pi with hle | hge
    · exact Or.inl <| Real.injOn_cos ⟨hθ.1, hle⟩ ⟨hθ₁.1.le, hθ₁.2.le⟩
        (by rw [hz, circleZeroAngle₁_def, Real.cos_arccos hcl.le hcu.le])
    · right
      have heq := Real.injOn_cos (x₁ := 2 * Real.pi - θ) ⟨by linarith [hθ.2], by linarith⟩
        ⟨hθ₁.1.le, hθ₁.2.le⟩
        (by rw [Real.cos_two_pi_sub, hz, circleZeroAngle₁_def, Real.cos_arccos hcl.le hcu.le])
      rw [circleZeroAngle₂_def]; linarith
  · rintro (rfl | rfl)
    · refine ⟨⟨hθ₁.1.le, by linarith [hθ₁.2, Real.pi_pos]⟩, ?_⟩
      rw [circleChordZeroFun_eq_zero_iff_cos hR₁ hR₂ hρ_nonneg, circleZeroAngle₁_def,
        Real.cos_arccos hcl.le hcu.le]
    · refine ⟨⟨by linarith [hθ₂.1, Real.pi_pos], hθ₂.2.le⟩, ?_⟩
      rw [circleZeroAngle₂_def, circleChordZeroFun_two_pi_sub,
        circleChordZeroFun_eq_zero_iff_cos hR₁ hR₂ hρ_nonneg, circleZeroAngle₁_def,
        Real.cos_arccos hcl.le hcu.le]

/-- On the open period $(0, 2\pi)$, for $|R_1 - R_2| < \rho < R_1 + R_2$, the zero set of
$\Phi(\theta)$ consists of the two angles $\{\theta_1, \theta_2\}$. -/
theorem setOf_mem_Ioo_circleChordZeroFun_eq_zero {R₁ R₂ ρ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hρ₁ : |R₁ - R₂| < ρ) (hρ₂ : ρ < R₁ + R₂) :
    {θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | circleChordZeroFun R₁ R₂ ρ θ = 0} =
      {circleZeroAngle₁ R₁ R₂ ρ, circleZeroAngle₂ R₁ R₂ ρ} := by
  have hθ₁ := circleZeroAngle₁_mem_Ioo hR₁ hR₂ hρ₁ hρ₂
  have hθ₂ := circleZeroAngle₂_mem_Ioo hR₁ hR₂ hρ₁ hρ₂
  ext θ
  refine ⟨fun ⟨hθ, hz⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · have hmem_Icc : θ ∈ {t ∈ Set.Icc 0 (2 * Real.pi) | circleChordZeroFun R₁ R₂ ρ t = 0} :=
      ⟨Ioo_subset_Icc_self hθ, hz⟩
    rwa [setOf_mem_Icc_circleChordZeroFun_eq_zero hR₁ hR₂ hρ₁ hρ₂] at hmem_Icc
  · have hmem_Icc : θ ∈ {t ∈ Set.Icc 0 (2 * Real.pi) | circleChordZeroFun R₁ R₂ ρ t = 0} := by
      rwa [setOf_mem_Icc_circleChordZeroFun_eq_zero hR₁ hR₂ hρ₁ hρ₂]
    rcases hmem with rfl | rfl
    · exact ⟨⟨hθ₁.1, by linarith [hθ₁.2, Real.pi_pos]⟩, hmem_Icc.2⟩
    · exact ⟨⟨by linarith [hθ₂.1, Real.pi_pos], hθ₂.2⟩, hmem_Icc.2⟩

/-- At any zero $\theta \in (0, 2\pi)$ of $\Phi(\theta) = \rho - \Psi(\theta)$ (with
$R_1, R_2 > 0$), $\Phi'(\theta)^2$ simplifies to
$\frac{(\rho^2 - (R_1 - R_2)^2)((R_1 + R_2)^2 - \rho^2)}{4 \rho^2}$. -/
theorem sq_deriv_circleChordZeroFun_of_eq_zero {R₁ R₂ ρ θ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) (hzero : circleChordZeroFun R₁ R₂ ρ θ = 0) :
    (deriv (circleChordZeroFun R₁ R₂ ρ) θ) ^ 2 =
      ((ρ ^ 2 - (R₁ - R₂) ^ 2) * ((R₁ + R₂) ^ 2 - ρ ^ 2)) / (4 * ρ ^ 2) := by
  have hρ_eq : ρ = circleChordDist R₁ R₂ θ := sub_eq_zero.1 hzero
  have hρ_pos : 0 < ρ := hρ_eq ▸ circleChordDist_pos_of_mem_Ioo hR₁ hR₂ hθ
  have hcos : Real.cos θ = (R₁ ^ 2 + R₂ ^ 2 - ρ ^ 2) / (2 * R₁ * R₂) :=
    (circleChordZeroFun_eq_zero_iff_cos hR₁ hR₂ hρ_pos.le).1 hzero
  rw [(hasDerivAt_circleChordZeroFun_of_mem_Ioo hR₁ hR₂ ρ hθ).deriv, ← circleChordDist_def,
    ← hρ_eq]
  have hR₁_ne : R₁ ≠ 0 := hR₁.ne'
  have hR₂_ne : R₂ ≠ 0 := hR₂.ne'
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  calc
    (-(R₁ * R₂ * Real.sin θ) / ρ) ^ 2 = R₁ ^ 2 * R₂ ^ 2 * Real.sin θ ^ 2 / ρ ^ 2 := by ring
    _ = R₁ ^ 2 * R₂ ^ 2 * (1 - Real.cos θ ^ 2) / ρ ^ 2 := by rw [Real.sin_sq]
    _ = ((ρ ^ 2 - (R₁ - R₂) ^ 2) * ((R₁ + R₂) ^ 2 - ρ ^ 2)) / (4 * ρ ^ 2) := by
      rw [hcos]; field_simp; ring

/-- At any zero $\theta \in (0, 2\pi)$ of $\Phi(\theta) = \rho - \Psi(\theta)$ (with
$R_1, R_2 > 0$), $|\Phi'(\theta)| = \frac{\sqrt{(\rho^2 - (R_1 - R_2)^2)((R_1 + R_2)^2 - \rho^2)}}
{2 \rho}$. -/
theorem abs_deriv_circleChordZeroFun_of_eq_zero {R₁ R₂ ρ θ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) (hzero : circleChordZeroFun R₁ R₂ ρ θ = 0) :
    |deriv (circleChordZeroFun R₁ R₂ ρ) θ| =
      Real.sqrt ((ρ ^ 2 - (R₁ - R₂) ^ 2) * ((R₁ + R₂) ^ 2 - ρ ^ 2)) / (2 * ρ) := by
  have hρ_pos : 0 < ρ := (sub_eq_zero.1 hzero) ▸ circleChordDist_pos_of_mem_Ioo hR₁ hR₂ hθ
  have hsq := sq_deriv_circleChordZeroFun_of_eq_zero hR₁ hR₂ hθ hzero
  have hnum_nonneg : 0 ≤ (ρ ^ 2 - (R₁ - R₂) ^ 2) * ((R₁ + R₂) ^ 2 - ρ ^ 2) := by
    have h1 : 0 ≤ (deriv (circleChordZeroFun R₁ R₂ ρ) θ) ^ 2 := sq_nonneg _
    rw [hsq, div_nonneg_iff] at h1
    rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩
    · exact hnum
    · linarith [show 0 < 4 * ρ ^ 2 by positivity]
  rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_div hnum_nonneg,
    show (4 * ρ ^ 2 : ℝ) = (2 * ρ) ^ 2 by ring, Real.sqrt_sq (by positivity)]

/-- Strictly outside the annulus ($0 < \rho < |R_1 - R_2|$ or $\rho > R_1 + R_2$),
$\Phi(\theta) = \rho - \Psi(\theta)$ has no real zeros. -/
theorem circleChordZeroFun_ne_zero_of_not_mem_annulus {R₁ R₂ ρ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hρ : (0 < ρ ∧ ρ < |R₁ - R₂|) ∨ R₁ + R₂ < ρ) (θ : ℝ) :
    circleChordZeroFun R₁ R₂ ρ θ ≠ 0 := by
  rw [circleChordZeroFun_def, sub_ne_zero]
  rcases hρ with ⟨_, hlt⟩ | hgt
  · exact (hlt.trans_le (abs_sub_le_circleChordDist hR₁.le hR₂.le θ)).ne
  · exact ((circleChordDist_le_add hR₁.le hR₂.le θ).trans_lt hgt).ne'

/-- Angular-to-radial integral substitution formula connecting the $[0, 2\pi]$ angular integral of
$h(\Psi(\theta))$ with the radial integral against the circle-impulse convolution kernel on
$[|R_1 - R_2|, R_1 + R_2]$. -/
theorem integral_circleChordDist_zero_two_pi {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    {h : ℝ → ℝ} (hh : Continuous h) :
    R₁ * R₂ * ∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleChordDist R₁ R₂ θ) =
      ∫ ρ in (|R₁ - R₂|)..(R₁ + R₂),
        h ρ * (4 * R₁ * R₂ * ρ /
          Real.sqrt ((ρ ^ 2 - (R₁ - R₂) ^ 2) * ((R₁ + R₂) ^ 2 - ρ ^ 2))) := by
  let f : ℝ → ℝ := circleChordDist R₁ R₂
  let f' : ℝ → ℝ := fun θ ↦ R₁ * R₂ * Real.sin θ / f θ
  let g : ℝ → ℝ := fun ρ ↦
    h ρ * (4 * R₁ * R₂ * ρ / Real.sqrt ((ρ ^ 2 - (R₁ - R₂) ^ 2) * ((R₁ + R₂) ^ 2 - ρ ^ 2)))
  have hf_cont : Continuous f := continuous_circleChordDist R₁ R₂
  have hhf_cont : Continuous (fun θ ↦ h (f θ)) := hh.comp hf_cont
  have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), h (f θ) =
      (∫ θ in (0 : ℝ)..Real.pi, h (f θ)) + ∫ θ in Real.pi..(2 * Real.pi), h (f θ) :=
    (intervalIntegral.integral_add_adjacent_intervals (hhf_cont.intervalIntegrable 0 Real.pi)
      (hhf_cont.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hrefl : ∫ θ in Real.pi..(2 * Real.pi), h (f θ) = ∫ θ in (0 : ℝ)..Real.pi, h (f θ) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun θ ↦ h (f θ)) (2 * Real.pi)
      (a := Real.pi) (b := 2 * Real.pi)
    rw [show (2 * Real.pi - 2 * Real.pi : ℝ) = 0 by ring,
      show (2 * Real.pi - Real.pi : ℝ) = Real.pi by ring] at hcomp
    exact (intervalIntegral.integral_congr fun θ _ ↦ by simp [f, circleChordDist_two_pi_sub]).trans
      hcomp
  have hderiv_f : ∀ x ∈ Set.Ioo (min (0 : ℝ) Real.pi) (max (0 : ℝ) Real.pi),
      HasDerivAt f (f' x) x := by
    rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le]
    intro θ hθ
    have hθ2 : θ ∈ Set.Ioo 0 (2 * Real.pi) := ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
    have h0 := (hasDerivAt_circleChordZeroFun_of_mem_Ioo hR₁ hR₂ 0 hθ2).neg
    have heq_fn : -circleChordZeroFun R₁ R₂ 0 = f := by ext t; simp [f, circleChordZeroFun_def]
    rw [heq_fn] at h0
    exact h0.congr_deriv (by simp [f, f', circleChordDist_def]; ring)
  have hf'_nonneg : ∀ x ∈ Set.Ioo (min (0 : ℝ) Real.pi) (max (0 : ℝ) Real.pi), 0 ≤ f' x := by
    rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le]
    intro θ hθ
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hf0 : 0 ≤ f θ := circleChordDist_nonneg R₁ R₂ θ
    dsimp [f']; positivity
  have hsubst : ∫ θ in (0 : ℝ)..Real.pi, f' θ • (g ∘ f) θ = ∫ ρ in f 0..f Real.pi, g ρ :=
    intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg hf_cont.continuousOn hderiv_f
      hf'_nonneg
  have hf0_eq : f 0 = |R₁ - R₂| := circleChordDist_zero R₁ R₂
  have hfpi_eq : f Real.pi = R₁ + R₂ := by
    dsimp [f]
    rw [circleChordDist_pi, abs_of_pos (add_pos hR₁ hR₂)]
  rw [hf0_eq, hfpi_eq] at hsubst
  rw [hsplit, hrefl, ← two_mul, ← mul_assoc, show R₁ * R₂ * 2 = 2 * R₁ * R₂ by ring,
    ← intervalIntegral.integral_const_mul, ← hsubst]
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ θ : ℝ, θ ≠ Real.pi := by rw [ae_iff]; simp
  filter_upwards [hae] with θ hθ_ne hθ_mem
  rw [uIoc_of_le Real.pi_pos.le] at hθ_mem
  have hθ_Ioo : θ ∈ Set.Ioo 0 Real.pi := ⟨hθ_mem.1, lt_of_le_of_ne hθ_mem.2 hθ_ne⟩
  have hθ_2pi : θ ∈ Set.Ioo 0 (2 * Real.pi) := ⟨hθ_Ioo.1, by linarith [hθ_Ioo.2, Real.pi_pos]⟩
  let ρ := f θ
  have hzero : circleChordZeroFun R₁ R₂ ρ θ = 0 := by simp [ρ, f, circleChordZeroFun_def]
  have habs_d := abs_deriv_circleChordZeroFun_of_eq_zero hR₁ hR₂ hθ_2pi hzero
  have hd_eq : deriv (circleChordZeroFun R₁ R₂ ρ) θ = -f' θ := by
    rw [(hasDerivAt_circleChordZeroFun_of_mem_Ioo hR₁ hR₂ ρ hθ_2pi).deriv]
    simp [f, f', circleChordDist_def]; ring
  have hρ_pos : 0 < ρ := circleChordDist_pos_of_mem_Ioo hR₁ hR₂ hθ_2pi
  have hf'_pos : 0 < f' θ := by
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_Ioo.1 hθ_Ioo.2
    change 0 < R₁ * R₂ * Real.sin θ / ρ; positivity
  have hf'_val : f' θ =
      Real.sqrt ((ρ ^ 2 - (R₁ - R₂) ^ 2) * ((R₁ + R₂) ^ 2 - ρ ^ 2)) / (2 * ρ) := by
    rwa [hd_eq, abs_neg, abs_of_pos hf'_pos] at habs_d
  have hsqrt_ne : Real.sqrt ((ρ ^ 2 - (R₁ - R₂) ^ 2) * ((R₁ + R₂) ^ 2 - ρ ^ 2)) ≠ 0 := by
    intro h0; rw [h0, zero_div] at hf'_val; linarith
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  simp only [Function.comp_apply, smul_eq_mul]
  change 2 * R₁ * R₂ * h ρ = f' θ * g ρ
  dsimp [g]; rw [hf'_val]; field_simp [hsqrt_ne, hρ_ne]; ring

/-! ### Explicit distributional pullback of $\Phi(\theta) = \rho - \Psi(\theta)$ on $(0, 2\pi)$ -/

/-- Inside the open annulus $|R_1 - R_2| < \rho < R_1 + R_2$, the distributional pullback
$\delta(\rho - \Psi(\theta))$ on $(0, 2\pi)$ equals
$\frac{2\rho}{\sqrt{(\rho^2 - (R_1 - R_2)^2)((R_1 + R_2)^2 - \rho^2)}}
(\delta_{\theta_1} + \delta_{\theta_2})$. -/
theorem pullbackDiracZero1D_circleChordZeroFun_annulus {R₁ R₂ ρ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hρ₁ : |R₁ - R₂| < ρ) (hρ₂ : ρ < R₁ + R₂) :
    pullbackDiracZero1D ⟨Set.Ioo (0 : ℝ) (2 * Real.pi), isOpen_Ioo⟩
        (circleChordZeroFun R₁ R₂ ρ) =
      (2 * ρ / Real.sqrt ((ρ ^ 2 - (R₁ - R₂) ^ 2) * ((R₁ + R₂) ^ 2 - ρ ^ 2))) •
        (Distribution.delta (circleZeroAngle₁ R₁ R₂ ρ) +
          Distribution.delta (circleZeroAngle₂ R₁ R₂ ρ)) := by
  let U₀ : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (0 : ℝ) (2 * Real.pi), isOpen_Ioo⟩
  let θ₁ := circleZeroAngle₁ R₁ R₂ ρ
  let θ₂ := circleZeroAngle₂ R₁ R₂ ρ
  have hset : (U₀ : Set ℝ) ∩ circleChordZeroFun R₁ R₂ ρ ⁻¹' {0} = {θ₁, θ₂} :=
    setOf_mem_Ioo_circleChordZeroFun_eq_zero hR₁ hR₂ hρ₁ hρ₂
  have hZ : ((U₀ : Set ℝ) ∩ circleChordZeroFun R₁ R₂ ρ ⁻¹' {0}).Finite := by
    rw [hset]; exact Set.toFinite _
  have hρ_pos : 0 < ρ := (abs_nonneg _).trans_lt hρ₁
  have hrad_pos : 0 < (ρ ^ 2 - (R₁ - R₂) ^ 2) * ((R₁ + R₂) ^ 2 - ρ ^ 2) := by
    have hsq₁ : (R₁ - R₂) ^ 2 < ρ ^ 2 := by
      rw [← sq_abs (R₁ - R₂)]; exact sq_lt_sq.2 (by rwa [abs_abs, abs_of_pos hρ_pos])
    have hsq₂ : ρ ^ 2 < (R₁ + R₂) ^ 2 :=
      sq_lt_sq.2 (by rw [abs_of_pos hρ_pos, abs_of_pos (add_pos hR₁ hR₂)]; exact hρ₂)
    exact mul_pos (sub_pos.2 hsq₁) (sub_pos.2 hsq₂)
  have hdiff : ∀ θ ∈ (U₀ : Set ℝ) ∩ circleChordZeroFun R₁ R₂ ρ ⁻¹' {0},
      DifferentiableAt ℝ (circleChordZeroFun R₁ R₂ ρ) θ := fun θ hθ ↦
    (hasDerivAt_circleChordZeroFun_of_mem_Ioo hR₁ hR₂ ρ hθ.1).differentiableAt
  have hderiv : ∀ θ ∈ (U₀ : Set ℝ) ∩ circleChordZeroFun R₁ R₂ ρ ⁻¹' {0},
      deriv (circleChordZeroFun R₁ R₂ ρ) θ ≠ 0 := by
    intro θ hθ
    rw [← abs_ne_zero, abs_deriv_circleChordZeroFun_of_eq_zero hR₁ hR₂ hθ.1 hθ.2]
    have hsqrt_pos := Real.sqrt_pos.2 hrad_pos
    positivity
  rw [pullbackDiracZero1D_eq_sum_delta U₀ _ hZ hdiff hderiv]
  have hfin : hZ.toFinset = {θ₁, θ₂} := by ext θ; simp [hset]
  have hne : θ₁ ≠ θ₂ := circleZeroAngle₁_ne_circleZeroAngle₂ hR₁ hR₂ hρ₁ hρ₂
  have hθ₁_mem : θ₁ ∈ (U₀ : Set ℝ) ∩ circleChordZeroFun R₁ R₂ ρ ⁻¹' {0} := by
    rw [hset]; simp
  have hθ₂_mem : θ₂ ∈ (U₀ : Set ℝ) ∩ circleChordZeroFun R₁ R₂ ρ ⁻¹' {0} := by
    rw [hset]; simp
  rw [hfin, Finset.sum_pair hne,
    abs_deriv_circleChordZeroFun_of_eq_zero hR₁ hR₂ hθ₁_mem.1 hθ₁_mem.2,
    abs_deriv_circleChordZeroFun_of_eq_zero hR₁ hR₂ hθ₂_mem.1 hθ₂_mem.2, inv_div, smul_add]

/-- Strictly outside the annulus ($0 < \rho < |R_1 - R_2|$ or $\rho > R_1 + R_2$), the
distributional pullback $\delta(\rho - \Psi(\theta))$ on $(0, 2\pi)$ vanishes. -/
theorem pullbackDiracZero1D_circleChordZeroFun_eq_zero_of_not_mem_annulus {R₁ R₂ ρ : ℝ}
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hρ : (0 < ρ ∧ ρ < |R₁ - R₂|) ∨ R₁ + R₂ < ρ) :
    pullbackDiracZero1D ⟨Set.Ioo (0 : ℝ) (2 * Real.pi), isOpen_Ioo⟩
      (circleChordZeroFun R₁ R₂ ρ) = 0 :=
  pullbackDiracZero1D_eq_zero_of_forall_ne_zero fun θ _ ↦
    circleChordZeroFun_ne_zero_of_not_mem_annulus hR₁ hR₂ hρ θ

end

end Papers.arxiv_2105_02997
