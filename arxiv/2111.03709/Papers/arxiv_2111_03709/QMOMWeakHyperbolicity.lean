module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica R. Johnson, James A. Rossmanith,
   Christine Vaughan, "Positivity-Preserving Lax–Wendroff Discontinuous Galerkin Schemes for
   Quadrature-Based Moment-Closure Approximations of Kinetic Models", arXiv:2111.03709,
   https://arxiv.org/abs/2111.03709, DOI: https://doi.org/10.1007/s10915-023-02117-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrixUniversality.BBP.ConfluentVandermonde
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import TauCeti.LinearAlgebra.Matrix.ToLinearEquiv

import all PaperLib.Probability.RandomMatrixUniversality.BBP.ConfluentVandermonde

/-!
# Weak Hyperbolicity and Linear Degeneracy of Classical QMOM

Formalizes `equation_intro.tex:5-118` and `appendix.tex:4-310` of Johnson, Rossmanith, and
Vaughan (`arXiv:2111.03709`): $N = 2$ inversion (`qmomTwoPoly`, `qmomTwoNodes`, `qmomTwoWeights`),
multi-Gaussian ansatz (`multiGaussianAnsatz`), Hermite interpolation (`hermiteInterpMatrix`,
`hermiteMonomialInterpPoly`), moment gradients (`momentParamMatrix`, `qmomMomentLocalInv`,
`moment_grad_eq_inv_mulVec`, `moment_grad_node_eq_hermiteLagrange`), and weak hyperbolicity for
$N \ge 1$ (`qmomCompanionMatrix`, `qmomFluxLastRow`, `qmom_weak_hyperbolicity`).

## Formalization Notes
- `\label{lemma:gradient1}`, `\label{lemma:gradient2}`, `\label{theorem:weakhyp}` omit
  `∀ j, ω j ≠ 0` and `StrictMono μ` (`counterexample_momentParamMatrix_singular`,
  `counterexample_momentParamMatrix_singular_colliding`, `counterexample_weakhyp_repeated_root`);
  `appendix.tex:176` writes $\mom^{\star}_{2N-2}$ for $\mom_{2N-2}$.
-/

@[expose] public section
noncomputable section

open scoped Matrix NNReal Polynomial Topology
open Finset MeasureTheory ProbabilityTheory ContinuousLinearMap
open Polynomial (C X eval degree natDegree derivative Monic IsRoot rootMultiplicity
  evalRingHom)

namespace Papers.arxiv_2111_03709

/-! ### 1. Classical QMOM, `N = 2` inversion, and multi-Gaussian ansatz -/
section ClassicalQMOM

/-- The `l`-th moment `∑ j, ω j * μ j ^ l` of an `N`-point Dirac-delta ansatz. -/
def qmomMoment {N : ℕ} (ω μ : Fin N → ℝ) (l : ℕ) : ℝ := ∑ j : Fin N, ω j * μ j ^ l
/-- Definitional expansion of `qmomMoment`. -/
theorem qmomMoment_def {N : ℕ} (ω μ : Fin N → ℝ) (l : ℕ) :
    qmomMoment ω μ l = ∑ j : Fin N, ω j * μ j ^ l := rfl
@[simp, grind =] theorem qmomMoment_zero {N : ℕ} (ω μ : Fin N → ℝ) :
    qmomMoment ω μ 0 = ∑ j : Fin N, ω j := by simp [qmomMoment]
/-- The QMOM closure moment `M*_{2N} = ∑ j, ω j * μ j ^ (2 * N)`. -/
def qmomClosureMoment {N : ℕ} (ω μ : Fin N → ℝ) : ℝ := qmomMoment ω μ (2 * N)
/-- Definitional expansion of `qmomClosureMoment`. -/
theorem qmomClosureMoment_def {N : ℕ} (ω μ : Fin N → ℝ) :
    qmomClosureMoment ω μ = ∑ j : Fin N, ω j * μ j ^ (2 * N) := rfl
@[simp, grind =] theorem qmomClosureMoment_eq_qmomMoment {N : ℕ} (ω μ : Fin N → ℝ) :
    qmomClosureMoment ω μ = qmomMoment ω μ (2 * N) := rfl
/-- Vector `(M_0, ..., M_{2N-1})` of the first `2 * N` QMOM moments. -/
def qmomMomentVec {N : ℕ} (ω μ : Fin N → ℝ) : Fin (2 * N) → ℝ := fun l ↦ qmomMoment ω μ l.1
/-- Definitional expansion of `qmomMomentVec`. -/
theorem qmomMomentVec_def {N : ℕ} (ω μ : Fin N → ℝ) :
    qmomMomentVec ω μ = fun l : Fin (2 * N) ↦ qmomMoment ω μ l.1 := rfl
@[simp, grind =] theorem qmomMomentVec_apply {N : ℕ} (ω μ : Fin N → ℝ) (l : Fin (2 * N)) :
    qmomMomentVec ω μ l = qmomMoment ω μ l.1 := rfl
/-- Orthogonal quadratic polynomial `ψ₂(v) = p² - p ρ (v - u)² + ρ h (v - u)` (`N = 2`). -/
def qmomTwoPoly (ρ u p h : ℝ) : ℝ[X] :=
  C (p ^ 2) - C (p * ρ) * (X - C u) ^ 2 + C (ρ * h) * (X - C u)
/-- Definitional expansion of `qmomTwoPoly`. -/
theorem qmomTwoPoly_def (ρ u p h : ℝ) : qmomTwoPoly ρ u p h =
    C (p ^ 2) - C (p * ρ) * (X - C u) ^ 2 + C (ρ * h) * (X - C u) := rfl
@[simp, grind =] theorem eval_qmomTwoPoly (ρ u p h v : ℝ) :
    (qmomTwoPoly ρ u p h).eval v = p ^ 2 - p * ρ * (v - u) ^ 2 + ρ * h * (v - u) := by
  simp [qmomTwoPoly]
/-- Explicit abscissas `(μ₀, μ₁)` for `N = 2` QMOM inversion. -/
def qmomTwoNodes (ρ u p h : ℝ) : Fin 2 → ℝ := fun j ↦
  if j = 0 then u + h / (2 * p) - Real.sqrt (p / ρ + (h / (2 * p)) ^ 2)
  else u + h / (2 * p) + Real.sqrt (p / ρ + (h / (2 * p)) ^ 2)
/-- Definitional expansion of `qmomTwoNodes`. -/
theorem qmomTwoNodes_def (ρ u p h : ℝ) : qmomTwoNodes ρ u p h = fun j ↦
    if j = 0 then u + h / (2 * p) - Real.sqrt (p / ρ + (h / (2 * p)) ^ 2)
    else u + h / (2 * p) + Real.sqrt (p / ρ + (h / (2 * p)) ^ 2) := rfl
@[simp, grind =] theorem qmomTwoNodes_zero (ρ u p h : ℝ) : qmomTwoNodes ρ u p h 0 =
    u + h / (2 * p) - Real.sqrt (p / ρ + (h / (2 * p)) ^ 2) := by simp [qmomTwoNodes]
@[simp, grind =] theorem qmomTwoNodes_one (ρ u p h : ℝ) : qmomTwoNodes ρ u p h 1 =
    u + h / (2 * p) + Real.sqrt (p / ρ + (h / (2 * p)) ^ 2) := by simp [qmomTwoNodes]
/-- Explicit weights `(ω₀, ω₁)` for `N = 2` QMOM inversion. -/
def qmomTwoWeights (ρ p h : ℝ) : Fin 2 → ℝ := fun j ↦
  if j = 0 then (ρ / 2) * (1 + (h / (2 * p)) / Real.sqrt (p / ρ + (h / (2 * p)) ^ 2))
  else (ρ / 2) * (1 - (h / (2 * p)) / Real.sqrt (p / ρ + (h / (2 * p)) ^ 2))
/-- Definitional expansion of `qmomTwoWeights`. -/
theorem qmomTwoWeights_def (ρ p h : ℝ) : qmomTwoWeights ρ p h = fun j ↦
    if j = 0 then (ρ / 2) * (1 + (h / (2 * p)) / Real.sqrt (p / ρ + (h / (2 * p)) ^ 2))
    else (ρ / 2) * (1 - (h / (2 * p)) / Real.sqrt (p / ρ + (h / (2 * p)) ^ 2)) := rfl
@[simp, grind =] theorem qmomTwoWeights_zero (ρ p h : ℝ) : qmomTwoWeights ρ p h 0 =
    (ρ / 2) * (1 + (h / (2 * p)) / Real.sqrt (p / ρ + (h / (2 * p)) ^ 2)) := by
  simp [qmomTwoWeights]
@[simp, grind =] theorem qmomTwoWeights_one (ρ p h : ℝ) : qmomTwoWeights ρ p h 1 =
    (ρ / 2) * (1 - (h / (2 * p)) / Real.sqrt (p / ρ + (h / (2 * p)) ^ 2)) := by
  simp [qmomTwoWeights]
private lemma qmomTwo_rad_pos {ρ p : ℝ} (hρ : 0 < ρ) (hp : 0 < p) (h : ℝ) :
    0 < Real.sqrt (p / ρ + (h / (2 * p)) ^ 2) :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (div_pos hp hρ) (sq_nonneg _))
private lemma qmomTwo_rad_sq {ρ p : ℝ} (hρ : 0 < ρ) (hp : 0 < p) (h : ℝ) :
    Real.sqrt (p / ρ + (h / (2 * p)) ^ 2) ^ 2 = p / ρ + (h / (2 * p)) ^ 2 :=
  Real.sq_sqrt (add_nonneg (div_pos hp hρ).le (sq_nonneg _))
/-- When `0 < ρ` and `0 < p`, `qmomTwoNodes` is strictly increasing. -/
theorem strictMono_qmomTwoNodes {ρ u p h : ℝ} (hρ : 0 < ρ) (hp : 0 < p) :
    StrictMono (qmomTwoNodes ρ u p h) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  have hr := qmomTwo_rad_pos hρ hp h; change qmomTwoNodes ρ u p h 0 < qmomTwoNodes ρ u p h 1
  simp only [qmomTwoNodes_zero, qmomTwoNodes_one]; linarith
/-- When `0 < ρ` and `0 < p`, both `qmomTwoWeights` are strictly positive. -/
theorem qmomTwoWeights_pos {ρ p h : ℝ} (hρ : 0 < ρ) (hp : 0 < p) (j : Fin 2) :
    0 < qmomTwoWeights ρ p h j := by
  set d := h / (2 * p); set r := Real.sqrt (p / ρ + d ^ 2); have hr := qmomTwo_rad_pos hρ hp h
  have hsq : d ^ 2 < r ^ 2 := by rw [qmomTwo_rad_sq hρ hp h]; linarith [div_pos hp hρ]
  have habs : |d| < r := by nlinarith [sq_abs d, abs_nonneg d]
  fin_cases j
  · exact mul_pos (half_pos hρ)
      (by rw [one_add_div hr.ne']; exact div_pos (by linarith [(abs_lt.mp habs).1]) hr)
  · exact mul_pos (half_pos hρ) (by rw [sub_pos, div_lt_one hr]; exact (abs_lt.mp habs).2)
/-- `qmomTwoPoly` vanishes at both `qmomTwoNodes` when `0 < ρ` and `0 < p`. -/
theorem eval_qmomTwoPoly_qmomTwoNodes {ρ u p h : ℝ} (hρ : 0 < ρ) (hp : 0 < p) (j : Fin 2) :
    (qmomTwoPoly ρ u p h).eval (qmomTwoNodes ρ u p h j) = 0 := by
  set d := h / (2 * p); set r := Real.sqrt (p / ρ + d ^ 2)
  have hr2 := qmomTwo_rad_sq hρ hp h; have hρ0 := hρ.ne'; have hp0 := hp.ne'
  fin_cases j <;> simp only [eval_qmomTwoPoly, show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
    show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, qmomTwoNodes_zero, qmomTwoNodes_one]
  · rw [show p ^ 2 - p * ρ * (u + d - r - u) ^ 2 + ρ * h * (u + d - r - u) =
      p ^ 2 - p * ρ * (r ^ 2 - d ^ 2) + ρ * (h - 2 * p * d) * (d - r) by ring, hr2]
    dsimp [d]; field_simp; ring
  · rw [show p ^ 2 - p * ρ * (u + d + r - u) ^ 2 + ρ * h * (u + d + r - u) =
      p ^ 2 - p * ρ * (r ^ 2 - d ^ 2) + ρ * (h - 2 * p * d) * (d + r) by ring, hr2]
    dsimp [d]; field_simp; ring
/-- The `N = 2` QMOM quadrature reproduces `(ρ, ρ u, ρ u² + p, ρ u³ + 3 p u + h)`. -/
theorem qmomMoment_qmomTwo {ρ u p h : ℝ} (hρ : 0 < ρ) (hp : 0 < p) (l : Fin 4) :
    qmomMoment (qmomTwoWeights ρ p h) (qmomTwoNodes ρ u p h) l.1 = match l with
      | 0 => ρ | 1 => ρ * u | 2 => ρ * u ^ 2 + p | 3 => ρ * u ^ 3 + 3 * p * u + h := by
  set d := h / (2 * p); set r := Real.sqrt (p / ρ + d ^ 2)
  have hr : r ≠ 0 := (qmomTwo_rad_pos hρ hp h).ne'
  have hr2 := qmomTwo_rad_sq hρ hp h; have hρ0 := hρ.ne'; have hp0 := hp.ne'
  have hsum : qmomTwoWeights ρ p h 0 + qmomTwoWeights ρ p h 1 = ρ := by
    simp only [qmomTwoWeights_zero, qmomTwoWeights_one]; ring
  have hdiff : qmomTwoWeights ρ p h 1 - qmomTwoWeights ρ p h 0 = -ρ * d / r := by
    simp only [qmomTwoWeights_zero, qmomTwoWeights_one]; ring
  fin_cases l
  · rw [qmomMoment_zero, Fin.sum_univ_two, hsum]
  · simp only [qmomMoment_def, Fin.sum_univ_two, pow_one, qmomTwoNodes_zero, qmomTwoNodes_one]
    rw [show qmomTwoWeights ρ p h 0 * (u + d - r) + qmomTwoWeights ρ p h 1 * (u + d + r) =
      (qmomTwoWeights ρ p h 0 + qmomTwoWeights ρ p h 1) * (u + d) + (qmomTwoWeights ρ p h 1 -
        qmomTwoWeights ρ p h 0) * r by ring, hsum, hdiff]; dsimp [d]; field_simp; ring
  · simp only [qmomMoment_def, Fin.sum_univ_two, qmomTwoNodes_zero, qmomTwoNodes_one]
    rw [show qmomTwoWeights ρ p h 0 * (u + d - r) ^ 2 + qmomTwoWeights ρ p h 1 * (u + d + r) ^ 2 =
      (qmomTwoWeights ρ p h 0 + qmomTwoWeights ρ p h 1) * ((u + d) ^ 2 + r ^ 2) + 2 * (u + d) *
        (qmomTwoWeights ρ p h 1 - qmomTwoWeights ρ p h 0) * r by ring, hsum, hdiff, hr2]
    dsimp [d]; field_simp; ring
  · simp only [qmomMoment_def, Fin.sum_univ_two, qmomTwoNodes_zero, qmomTwoNodes_one]
    rw [show qmomTwoWeights ρ p h 0 * (u + d - r) ^ 3 + qmomTwoWeights ρ p h 1 * (u + d + r) ^ 3 =
      (qmomTwoWeights ρ p h 0 + qmomTwoWeights ρ p h 1) * ((u + d) ^ 3 + 3 * (u + d) * r ^ 2) +
        (qmomTwoWeights ρ p h 1 - qmomTwoWeights ρ p h 0) * (3 * (u + d) ^ 2 + r ^ 2) * r by ring,
      hsum, hdiff, hr2]; dsimp [d]; field_simp; ring
private lemma integral_cubic_combo {ν : Measure ℝ} {g : ℕ → ℝ → ℝ} {c3 c2 c1 c0 : ℝ}
    (hg : ∀ l ≤ 3, Integrable (g l) ν) :
    ∫ v : ℝ, c3 * g 3 v + c2 * g 2 v + c1 * g 1 v + c0 * g 0 v ∂ν =
      c3 * (∫ v, g 3 v ∂ν) + c2 * (∫ v, g 2 v ∂ν) +
        c1 * (∫ v, g 1 v ∂ν) + c0 * (∫ v, g 0 v ∂ν) := by
  have i32 : Integrable (fun v ↦ c3 * g 3 v + c2 * g 2 v) ν :=
    ((hg 3 (by omega)).const_mul c3).add ((hg 2 (by omega)).const_mul c2)
  have i321 : Integrable (fun v ↦ c3 * g 3 v + c2 * g 2 v + c1 * g 1 v) ν :=
    i32.add ((hg 1 (by omega)).const_mul c1)
  rw [integral_add i321 ((hg 0 (by omega)).const_mul c0),
    integral_add i32 ((hg 1 (by omega)).const_mul c1),
    integral_add ((hg 3 (by omega)).const_mul c3) ((hg 2 (by omega)).const_mul c2),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
/-- Weighted $L^2$ orthogonality of `qmomTwoPoly` against `1` for a moment-matching measure. -/
theorem qmomTwoPoly_orthogonal_one_measure {ν : Measure ℝ} {ρ u p h : ℝ}
    (hint : ∀ l ≤ 3, Integrable (fun v : ℝ ↦ v ^ l) ν) (hm0 : ∫ v : ℝ, v ^ 0 ∂ν = ρ)
    (hm1 : ∫ v : ℝ, v ^ 1 ∂ν = ρ * u) (hm2 : ∫ v : ℝ, v ^ 2 ∂ν = ρ * u ^ 2 + p) :
    ∫ v : ℝ, (qmomTwoPoly ρ u p h).eval v * 1 ∂ν = 0 := by
  rw [show (fun v : ℝ ↦ (qmomTwoPoly ρ u p h).eval v * 1) = fun v ↦ 0 * v ^ 3 + (-p * ρ) * v ^ 2 +
      (2 * p * ρ * u + ρ * h) * v ^ 1 + (p ^ 2 - p * ρ * u ^ 2 - ρ * h * u) * v ^ 0 by
      ext v; simp only [eval_qmomTwoPoly]; ring,
    integral_cubic_combo (g := fun l v ↦ v ^ l) hint, hm0, hm1, hm2]; ring
/-- Weighted $L^2$ orthogonality of `qmomTwoPoly` against `v - u` for a moment-matching measure. -/
theorem qmomTwoPoly_orthogonal_sub_u_measure {ν : Measure ℝ} {ρ u p h : ℝ}
    (hint : ∀ l ≤ 3, Integrable (fun v : ℝ ↦ v ^ l) ν) (hm0 : ∫ v : ℝ, v ^ 0 ∂ν = ρ)
    (hm1 : ∫ v : ℝ, v ^ 1 ∂ν = ρ * u) (hm2 : ∫ v : ℝ, v ^ 2 ∂ν = ρ * u ^ 2 + p)
    (hm3 : ∫ v : ℝ, v ^ 3 ∂ν = ρ * u ^ 3 + 3 * p * u + h) :
    ∫ v : ℝ, (qmomTwoPoly ρ u p h).eval v * (v - u) ∂ν = 0 := by
  rw [show (fun v : ℝ ↦ (qmomTwoPoly ρ u p h).eval v * (v - u)) = fun v ↦ (-p * ρ) * v ^ 3 +
      (3 * p * ρ * u + ρ * h) * v ^ 2 + (p ^ 2 - 3 * p * ρ * u ^ 2 - 2 * ρ * h * u) * v ^ 1 +
      (p * ρ * u ^ 3 + ρ * h * u ^ 2 - p ^ 2 * u) * v ^ 0 by
      ext v; simp only [eval_qmomTwoPoly]; ring,
    integral_cubic_combo (g := fun l v ↦ v ^ l) hint, hm0, hm1, hm2, hm3]; ring
/-- Weighted $L^2$ orthogonality of `qmomTwoPoly` against `1` for a moment-matching density `f`. -/
theorem qmomTwoPoly_orthogonal_one_density {f : ℝ → ℝ} {ρ u p h : ℝ}
    (hint : ∀ l ≤ 3, Integrable (fun v : ℝ ↦ v ^ l * f v)) (hm0 : ∫ v : ℝ, v ^ 0 * f v = ρ)
    (hm1 : ∫ v : ℝ, v ^ 1 * f v = ρ * u) (hm2 : ∫ v : ℝ, v ^ 2 * f v = ρ * u ^ 2 + p) :
    ∫ v : ℝ, (qmomTwoPoly ρ u p h).eval v * 1 * f v = 0 := by
  rw [show (fun v : ℝ ↦ (qmomTwoPoly ρ u p h).eval v * 1 * f v) = fun v ↦ 0 * (v ^ 3 * f v) +
      (-p * ρ) * (v ^ 2 * f v) + (2 * p * ρ * u + ρ * h) * (v ^ 1 * f v) +
      (p ^ 2 - p * ρ * u ^ 2 - ρ * h * u) * (v ^ 0 * f v) by
      ext v; simp only [eval_qmomTwoPoly]; ring,
    integral_cubic_combo (g := fun l v ↦ v ^ l * f v) hint, hm0, hm1, hm2]; ring
/-- Weighted $L^2$ orthogonality of `qmomTwoPoly` against `v - u` for a density `f`. -/
theorem qmomTwoPoly_orthogonal_sub_u_density {f : ℝ → ℝ} {ρ u p h : ℝ}
    (hint : ∀ l ≤ 3, Integrable (fun v : ℝ ↦ v ^ l * f v)) (hm0 : ∫ v : ℝ, v ^ 0 * f v = ρ)
    (hm1 : ∫ v : ℝ, v ^ 1 * f v = ρ * u) (hm2 : ∫ v : ℝ, v ^ 2 * f v = ρ * u ^ 2 + p)
    (hm3 : ∫ v : ℝ, v ^ 3 * f v = ρ * u ^ 3 + 3 * p * u + h) :
    ∫ v : ℝ, (qmomTwoPoly ρ u p h).eval v * (v - u) * f v = 0 := by
  rw [show (fun v : ℝ ↦ (qmomTwoPoly ρ u p h).eval v * (v - u) * f v) = fun v ↦
      (-p * ρ) * (v ^ 3 * f v) + (3 * p * ρ * u + ρ * h) * (v ^ 2 * f v) +
      (p ^ 2 - 3 * p * ρ * u ^ 2 - 2 * ρ * h * u) * (v ^ 1 * f v) +
      (p * ρ * u ^ 3 + ρ * h * u ^ 2 - p ^ 2 * u) * (v ^ 0 * f v) by
      ext v; simp only [eval_qmomTwoPoly]; ring,
    integral_cubic_combo (g := fun l v ↦ v ^ l * f v) hint, hm0, hm1, hm2, hm3]; ring
/-- Multi-Gaussian QMOM ansatz `(2 π σ)^{-1/2} ∑ ω_j exp(-(v - μ_j)² / (2 σ))`. -/
def multiGaussianAnsatz {N : ℕ} (ω μ : Fin N → ℝ) (σ v : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * σ))⁻¹ * ∑ j : Fin N, ω j * Real.exp (-((v - μ j) ^ 2) / (2 * σ))
/-- Definitional expansion of `multiGaussianAnsatz`. -/
theorem multiGaussianAnsatz_def {N : ℕ} (ω μ : Fin N → ℝ) (σ v : ℝ) :
    multiGaussianAnsatz ω μ σ v = (Real.sqrt (2 * Real.pi * σ))⁻¹ *
      ∑ j : Fin N, ω j * Real.exp (-((v - μ j) ^ 2) / (2 * σ)) := rfl
/-- For `0 ≤ σ`, `multiGaussianAnsatz` equals `∑ j, ω j * gaussianPDFReal (μ j) ⟨σ, hσ⟩ v`. -/
theorem multiGaussianAnsatz_eq_sum_gaussianPDFReal {N : ℕ} (ω μ : Fin N → ℝ)
    {σ : ℝ} (hσ : 0 ≤ σ) (v : ℝ) : multiGaussianAnsatz ω μ σ v =
      ∑ j : Fin N, ω j * gaussianPDFReal (μ j) (⟨σ, hσ⟩ : ℝ≥0) v := by
  simp only [multiGaussianAnsatz_def, mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
  rw [gaussianPDFReal_def (μ j) (⟨σ, hσ⟩ : ℝ≥0)]; dsimp only
  change (Real.sqrt (2 * Real.pi * σ))⁻¹ * (ω j * Real.exp (-((v - μ j) ^ 2) / (2 * σ))) =
    ω j * ((Real.sqrt (2 * Real.pi * σ))⁻¹ * Real.exp (-((v - μ j) ^ 2) / (2 * σ))); ring
/-- At equilibrium (`σ = T`, `μ_j = u`, `∑ ω_j = ρ`), `multiGaussianAnsatz` is Maxwellian. -/
theorem multiGaussianAnsatz_equilibrium {N : ℕ} {ω μ : Fin N → ℝ} {ρ u T σ v : ℝ}
    (hσ : σ = T) (hμ : ∀ j, μ j = u) (hω : ∑ j : Fin N, ω j = ρ) : multiGaussianAnsatz ω μ σ v =
      (ρ / Real.sqrt (2 * Real.pi * T)) * Real.exp (-((v - u) ^ 2) / (2 * T)) := by
  simp only [multiGaussianAnsatz_def, hσ, hμ, ← sum_mul, hω]; ring
/-- The Lebesgue integral of `multiGaussianAnsatz` over velocity equals `∑ j, ω j` for `0 < σ`. -/
theorem integral_multiGaussianAnsatz {N : ℕ} (ω μ : Fin N → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ v : ℝ, multiGaussianAnsatz ω μ σ v = ∑ j : Fin N, ω j := by
  have hσ0 : 0 ≤ σ := hσ.le
  have hne : (⟨σ, hσ0⟩ : ℝ≥0) ≠ 0 := fun h ↦ hσ.ne' (congrArg NNReal.toReal h)
  rw [show (fun v ↦ multiGaussianAnsatz ω μ σ v) = fun v ↦
      ∑ j : Fin N, ω j * gaussianPDFReal (μ j) (⟨σ, hσ0⟩ : ℝ≥0) v from
      funext (multiGaussianAnsatz_eq_sum_gaussianPDFReal ω μ hσ0),
    integral_finsetSum _ fun j _ ↦
      (integrable_gaussianPDFReal (μ j) (⟨σ, hσ0⟩ : ℝ≥0)).const_mul (ω j)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one (μ j) hne, mul_one]

end ClassicalQMOM

/-! ### 2. Hermite interpolation via `ProbabilityTheory.confluentMat` -/
section HermiteInterpolation

/-- The `(2 * N) × (2 * N)` Hermite interpolation matrix `(A.5)`. -/
def hermiteInterpMatrix {N : ℕ} (μ : Fin N → ℝ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  Matrix.of fun r c ↦ if hr : r.1 < N then μ ⟨r.1, hr⟩ ^ c.1
    else if c.1 = 0 then 0 else (c.1 : ℝ) * μ ⟨r.1 - N, by omega⟩ ^ (c.1 - 1)
/-- Definitional expansion of `hermiteInterpMatrix`. -/
theorem hermiteInterpMatrix_def {N : ℕ} (μ : Fin N → ℝ) :
    hermiteInterpMatrix μ = Matrix.of fun r c ↦ if hr : r.1 < N then μ ⟨r.1, hr⟩ ^ c.1
      else if c.1 = 0 then 0 else (c.1 : ℝ) * μ ⟨r.1 - N, by omega⟩ ^ (c.1 - 1) := rfl
@[simp, grind =] theorem hermiteInterpMatrix_top_apply {N : ℕ} (μ : Fin N → ℝ) (i : Fin N)
    (c : Fin (2 * N)) : hermiteInterpMatrix μ ⟨i.1, by omega⟩ c = μ i ^ c.1 := by
  simp [hermiteInterpMatrix, i.isLt]
@[simp, grind =] theorem hermiteInterpMatrix_bot_apply {N : ℕ} (μ : Fin N → ℝ) (i : Fin N)
    (c : Fin (2 * N)) : hermiteInterpMatrix μ ⟨N + i.1, by omega⟩ c =
      if c.1 = 0 then 0 else (c.1 : ℝ) * μ i ^ (c.1 - 1) := by
  simp [hermiteInterpMatrix, show ¬ N + i.1 < N by omega]
private def hermiteRowPerm (N : ℕ) : Equiv.Perm (Fin (2 * N)) where
  toFun r := if hr : r.1 < N then ⟨2 * r.1, by omega⟩ else ⟨2 * (r.1 - N) + 1, by omega⟩
  invFun s := if hs : s.1 % 2 = 0 then ⟨s.1 / 2, by omega⟩ else ⟨N + s.1 / 2, by omega⟩
  left_inv r := by
    by_cases hr : r.1 < N
    · simp only [hr, ↓reduceDIte, show (2 * r.1) % 2 = 0 by omega]; exact Fin.ext (by dsimp; omega)
    · simp only [hr, ↓reduceDIte, show ¬ (2 * (r.1 - N) + 1) % 2 = 0 by omega]
      exact Fin.ext (by dsimp; omega)
  right_inv s := by
    by_cases hs : s.1 % 2 = 0
    · simp only [hs, ↓reduceDIte, show s.1 / 2 < N by omega]; exact Fin.ext (by dsimp; omega)
    · simp only [hs, ↓reduceDIte, show ¬ N + s.1 / 2 < N by omega]; exact Fin.ext (by dsimp; omega)
private lemma confluentMat_apply_eq {N : ℕ} (μ : Fin N → ℝ) (r c : Fin (2 * N)) :
    confluentMat μ r c = if c.1 % 2 = 0 then (μ ⟨c.1 / 2, by omega⟩) ^ r.1
      else if r.1 = 0 then 0 else (r.1 : ℝ) * (μ ⟨c.1 / 2, by omega⟩) ^ (r.1 - 1) := rfl
private lemma hermiteInterpMatrix_eq_confluentMat_transpose_submatrix {N : ℕ} (μ : Fin N → ℝ) :
    hermiteInterpMatrix μ = (confluentMat μ)ᵀ.submatrix (hermiteRowPerm N) id := by
  ext r c; rw [Matrix.submatrix_apply, Matrix.transpose_apply, id_eq, confluentMat_apply_eq]
  simp only [hermiteInterpMatrix, Matrix.of_apply, hermiteRowPerm, Equiv.coe_fn_mk]
  by_cases hr : r.1 < N
  · simp only [hr, ↓reduceDIte, show (2 * r.1) % 2 = 0 by omega, ↓reduceIte]
    congr 2; exact Fin.ext (by dsimp; omega)
  · simp only [hr, ↓reduceDIte, show ¬ (2 * (r.1 - N) + 1) % 2 = 0 by omega, ↓reduceIte]
    split_ifs with hc0 <;> [rfl; exact congr_arg _ (by congr 2; exact Fin.ext (by dsimp; omega))]
private lemma sign_hermiteRowPerm : ∀ (N : ℕ),
    Equiv.Perm.sign (hermiteRowPerm N) = (-1 : ℤˣ) ^ (N * (N - 1) / 2)
  | 0 => by have h1 : hermiteRowPerm 0 = 1 := by ext r; exact r.elim0
            rw [h1, Equiv.Perm.sign_one]; simp
  | N + 1 => by
      classical
      let ι₀ : Fin (2 * N) ↪ Fin (2 * (N + 1)) :=
        ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
      let ι₁ : Fin (N + 1) ↪ Fin (2 * (N + 1)) :=
        ⟨fun i ↦ ⟨N + i.1, by omega⟩, fun a b h ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))⟩
      let f₀ := ι₀.toEquivRange; let f₁ := ι₁.toEquivRange
      have hf₀ : ∀ x, (f₀ x : Fin (2 * (N + 1))) = ⟨x.1, by omega⟩ := fun _ ↦ rfl
      have hf₁ : ∀ x, (f₁ x : Fin (2 * (N + 1))) = ⟨N + x.1, by omega⟩ := fun _ ↦ rfl
      have not0 : ∀ {x : Fin (2 * (N + 1))}, 2 * N ≤ x.1 → ¬ x ∈ Set.range ι₀ := by
        rintro x hx ⟨j, hj⟩; have := j.isLt; have hv : j.1 = x.1 := congrArg Fin.val hj; omega
      have not1 : ∀ {x : Fin (2 * (N + 1))}, x.1 < N ∨ x.1 = 2 * N + 1 → ¬ x ∈ Set.range ι₁ := by
        rintro x hx ⟨j, hj⟩; have := j.isLt; have hv : N + j.1 = x.1 := congrArg Fin.val hj; omega
      have hfact : hermiteRowPerm (N + 1) = Equiv.Perm.extendDomain (hermiteRowPerm N) f₀ *
          Equiv.Perm.extendDomain (Fin.cycleRange (Fin.last N))⁻¹ f₁ := by
        let q := Equiv.Perm.extendDomain (Fin.cycleRange (Fin.last N))⁻¹ f₁
        ext r; rw [Equiv.Perm.mul_apply]; by_cases hr0 : r.1 < N
        · rw [show q r = f₀ ⟨r.1, by omega⟩ from Fin.ext (by
            rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ (not1 (Or.inl hr0)), hf₀]),
            Equiv.Perm.extendDomain_apply_image, hf₀]
          simp only [hermiteRowPerm, Equiv.coe_fn_mk, hr0, hr0.trans (Nat.lt_succ_self N),
            ↓reduceDIte]
        · by_cases hrL : r.1 = 2 * N + 1
          · rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ (not1 (Or.inr hrL)),
              Equiv.Perm.extendDomain_apply_not_subtype _ _ (not0 (by omega))]
            simp only [hermiteRowPerm, Equiv.coe_fn_mk, show ¬ r.1 < N + 1 by omega, ↓reduceDIte]
            omega
          · by_cases hrN : r.1 = N
            · have hc : (Fin.cycleRange (Fin.last N))⁻¹ 0 = Fin.last N := by
                rw [Equiv.Perm.inv_eq_iff_eq]; simp
              have hq : q r = ⟨2 * N, by omega⟩ := by
                rw [congrArg q (Fin.ext (by rw [hf₁]; simp [hrN]) : r = f₁ 0),
                  Equiv.Perm.extendDomain_apply_image, hc, hf₁]; exact Fin.ext (by simp; omega)
              rw [hq, Equiv.Perm.extendDomain_apply_not_subtype _ _ (not0 (by dsimp; omega))]
              simp only [hermiteRowPerm, Equiv.coe_fn_mk, show r.1 < N + 1 by omega, ↓reduceDIte]
              omega
            · set j : Fin N := ⟨r.1 - (N + 1), by omega⟩
              have hc : (Fin.cycleRange (Fin.last N))⁻¹ j.succ = j.castSucc := by
                rw [Equiv.Perm.inv_eq_iff_eq, Fin.cycleRange_of_lt j.castSucc_lt_last]
                exact Fin.ext (by simp)
              have hq : q r = f₀ ⟨N + j.1, by omega⟩ := by
                rw [congrArg q (Fin.ext (by rw [hf₁]; dsimp [j]; omega) : r = f₁ j.succ),
                  Equiv.Perm.extendDomain_apply_image, hc]; exact Fin.ext (by rw [hf₁, hf₀]; simp)
              rw [hq, Equiv.Perm.extendDomain_apply_image, hf₀]
              simp only [hermiteRowPerm, Equiv.coe_fn_mk, show ¬ r.1 < N + 1 by omega,
                show ¬ N + j.1 < N by omega, ↓reduceDIte]; dsimp [j]; omega
      rw [hfact, Equiv.Perm.sign_mul, Equiv.Perm.sign_extendDomain, Equiv.Perm.sign_extendDomain,
        Equiv.Perm.sign_inv, Fin.sign_cycleRange, Fin.val_last, sign_hermiteRowPerm N, ← pow_add]
      congr 1; cases N with | zero => simp | succ m =>
        simp only [Nat.add_sub_cancel, show (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1)
          by ring, Nat.add_mul_div_left ((m + 1) * m) (m + 1) two_pos]
/-- Exact determinant: `det (hermiteInterpMatrix μ) = (-1)^{N(N-1)/2} (bbpVandermondeP μ)^4`. -/
theorem det_hermiteInterpMatrix {N : ℕ} (μ : Fin N → ℝ) : (hermiteInterpMatrix μ).det =
    (-1 : ℝ) ^ (N * (N - 1) / 2) * (bbpVandermondeP μ) ^ 4 := by
  rw [hermiteInterpMatrix_eq_confluentMat_transpose_submatrix, Matrix.det_permute,
    Matrix.det_transpose, det_confluentMat, sign_hermiteRowPerm]; simp
private lemma isUnit_hermiteInterpMatrix_of_injective {N : ℕ} {μ : Fin N → ℝ}
    (hμ : Function.Injective μ) : IsUnit (hermiteInterpMatrix μ) := by
  rw [Matrix.isUnit_iff_isUnit_det]; refine Ne.isUnit ?_
  rw [det_hermiteInterpMatrix, vandermondeProd_def]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _
    (prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr (hμ.ne (mem_Ioi.mp hj).ne')))
/-- `hermiteInterpMatrix μ` is invertible whenever `StrictMono μ`. -/
theorem isUnit_hermiteInterpMatrix {N : ℕ} {μ : Fin N → ℝ} (hμ : StrictMono μ) :
    IsUnit (hermiteInterpMatrix μ) := isUnit_hermiteInterpMatrix_of_injective hμ.injective
/-- Polynomial `∑ j : Fin n, a j * X ^ j` associated to coefficient vector `a : Fin n → ℝ`. -/
def coeffToPoly {n : ℕ} (a : Fin n → ℝ) : ℝ[X] := ∑ j : Fin n, C (a j) * X ^ j.1
/-- Definitional expansion of `coeffToPoly`. -/
theorem coeffToPoly_def {n : ℕ} (a : Fin n → ℝ) :
    coeffToPoly a = ∑ j : Fin n, C (a j) * X ^ j.1 := rfl
@[simp, grind =] theorem eval_coeffToPoly {n : ℕ} (a : Fin n → ℝ) (s : ℝ) :
    (coeffToPoly a).eval s = ∑ j : Fin n, a j * s ^ j.1 := by
  change evalRingHom s (coeffToPoly a) = _; rw [coeffToPoly, map_sum]; simp
@[simp, grind =] theorem coeff_coeffToPoly {n : ℕ} (a : Fin n → ℝ) (k : ℕ) :
    (coeffToPoly a).coeff k = if hk : k < n then a ⟨k, hk⟩ else 0 := by
  simp only [coeffToPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · rw [sum_eq_single ⟨k, hk⟩] <;>
      [simp; (intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hj);
        (intro hmem; exact absurd (mem_univ _) hmem)]
  · exact sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ j.isLt) hk
/-- Degree bound `(coeffToPoly a).degree < n`. -/
theorem degree_coeffToPoly_lt {n : ℕ} (a : Fin n → ℝ) : (coeffToPoly a).degree < (n : ℕ) := by
  refine (Polynomial.degree_sum_le univ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ ↦ ?_)
  have h1 : (0 : WithBot ℕ) + (j.1 : ℕ) < (n : ℕ) := by rw [zero_add]; exact Nat.cast_lt.mpr j.isLt
  exact (Polynomial.degree_mul_le _ _).trans_lt
    ((add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le j.1)).trans_lt h1)
/-- Any polynomial of degree `< n` equals `coeffToPoly` of its first `n` coefficients. -/
theorem coeffToPoly_coeff_eq_self {n : ℕ} {P : ℝ[X]} (hP : P.degree < (n : ℕ)) :
    coeffToPoly (fun j : Fin n ↦ P.coeff j.1) = P := by
  ext k; rw [coeff_coeffToPoly]; split_ifs with hk
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le hP (by exact_mod_cast Nat.not_lt.mp hk))).symm
/-- `hermiteInterpMatrix μ *ᵥ coeff P` holds `P(μ_i)` and `P'(μ_i)` for `P.degree < 2 * N`. -/
theorem hermiteInterpMatrix_mulVec_coeff {N : ℕ} (μ : Fin N → ℝ) {P : ℝ[X]}
    (hP : P.degree < (2 * N : ℕ)) :
    (∀ i : Fin N, (hermiteInterpMatrix μ *ᵥ (fun j ↦ P.coeff j.1)) ⟨i.1, by omega⟩ =
      P.eval (μ i)) ∧
    (∀ i : Fin N, (hermiteInterpMatrix μ *ᵥ (fun j ↦ P.coeff j.1)) ⟨N + i.1, by omega⟩ =
      (derivative P).eval (μ i)) := by
  have hPeq := (coeffToPoly_coeff_eq_self hP).symm; constructor
  · intro i; rw [Matrix.mulVec, dotProduct]; simp_rw [hermiteInterpMatrix_top_apply]
    conv_rhs => rw [hPeq, eval_coeffToPoly]; exact sum_congr rfl fun j _ ↦ mul_comm _ _
  · intro i; rw [Matrix.mulVec, dotProduct]; simp_rw [hermiteInterpMatrix_bot_apply]
    have hderiv : derivative P = ∑ j : Fin (2 * N), C (P.coeff j.1) * derivative (X ^ j.1) := by
      conv_lhs => rw [hPeq, coeffToPoly]; simp [map_sum]
    change _ = evalRingHom (μ i) (derivative P); rw [hderiv, map_sum]
    simp only [Polynomial.coe_evalRingHom]; refine sum_congr rfl fun j _ ↦ ?_
    cases hj : j.1 with | zero => simp | succ m => simp; ring
/-- Uniqueness of Hermite interpolation of degree `< 2 * N` at injective nodes `μ`. -/
theorem hermiteInterp_unique {N : ℕ} {μ : Fin N → ℝ} (hμ : Function.Injective μ)
    {P Q : ℝ[X]} (hP : P.degree < (2 * N : ℕ)) (hQ : Q.degree < (2 * N : ℕ))
    (heval : ∀ i : Fin N, P.eval (μ i) = Q.eval (μ i)) (hderiv : ∀ i : Fin N,
      (derivative P).eval (μ i) = (derivative Q).eval (μ i)) : P = Q := by
  have hM := hermiteInterpMatrix_mulVec_coeff μ hP; have hN := hermiteInterpMatrix_mulVec_coeff μ hQ
  have hmul : hermiteInterpMatrix μ *ᵥ (fun j : Fin (2 * N) ↦ P.coeff j.1) =
      hermiteInterpMatrix μ *ᵥ (fun j : Fin (2 * N) ↦ Q.coeff j.1) := by
    ext r; by_cases hr : r.1 < N
    · exact (hM.1 ⟨r.1, hr⟩).trans ((heval ⟨r.1, hr⟩).trans (hN.1 ⟨r.1, hr⟩).symm)
    · set i : Fin N := ⟨r.1 - N, by omega⟩
      rw [show r = ⟨N + i.1, by omega⟩ from Fin.ext (by dsimp [i]; omega), hM.2 i, hN.2 i, hderiv i]
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_hermiteInterpMatrix_of_injective hμ)
  have hvec : (fun j : Fin (2 * N) ↦ P.coeff j.1) = (fun j : Fin (2 * N) ↦ Q.coeff j.1) := by
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu] using
      congrArg ((hermiteInterpMatrix μ)⁻¹ *ᵥ ·) hmul
  rw [← coeffToPoly_coeff_eq_self hP, ← coeffToPoly_coeff_eq_self hQ, hvec]
/-- Monomial Hermite polynomial `X^{2N} - ∏ (X - μ_j)^2` of `\label{lemma:hermite}`. -/
def hermiteMonomialInterpPoly {N : ℕ} (μ : Fin N → ℝ) : ℝ[X] :=
  X ^ (2 * N) - ∏ j : Fin N, (X - C (μ j)) ^ 2
/-- Definitional expansion of `hermiteMonomialInterpPoly`. -/
theorem hermiteMonomialInterpPoly_def {N : ℕ} (μ : Fin N → ℝ) : hermiteMonomialInterpPoly μ =
    X ^ (2 * N) - ∏ j : Fin N, (X - C (μ j)) ^ 2 := rfl
@[simp, grind =] theorem eval_hermiteMonomialInterpPoly {N : ℕ} (μ : Fin N → ℝ) (v : ℝ) :
    (hermiteMonomialInterpPoly μ).eval v = v ^ (2 * N) - ∏ j : Fin N, (v - μ j) ^ 2 := by
  simp [hermiteMonomialInterpPoly, Polynomial.eval_prod]
/-- Degree bound `(hermiteMonomialInterpPoly μ).degree < 2 * N` for all `N : ℕ`. -/
theorem degree_hermiteMonomialInterpPoly_lt {N : ℕ} (μ : Fin N → ℝ) :
    (hermiteMonomialInterpPoly μ).degree < (2 * N : ℕ) := by
  let Q : ℝ[X] := ∏ j : Fin N, (X - C (μ j)) ^ 2
  have hQmon : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ (Polynomial.monic_X_sub_C (μ j)).pow 2
  have hQdeg : Q.natDegree = 2 * N := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ (Polynomial.monic_X_sub_C (μ j)).pow 2]
    simp [Polynomial.natDegree_pow, mul_comm]
  have hlt := Polynomial.degree_sub_lt_left
    (by rw [Polynomial.degree_eq_natDegree hQmon.ne_zero, hQdeg, Polynomial.degree_X_pow])
    (Polynomial.monic_X_pow (2 * N)).ne_zero
    (by rw [(Polynomial.monic_X_pow (2 * N)).leadingCoeff, hQmon.leadingCoeff])
  rwa [Polynomial.degree_X_pow] at hlt
/-- Natural-degree bound `(hermiteMonomialInterpPoly μ).natDegree < 2 * N` for `1 ≤ N`. -/
theorem natDegree_hermiteMonomialInterpPoly_lt {N : ℕ} (hN : 1 ≤ N) (μ : Fin N → ℝ) :
    (hermiteMonomialInterpPoly μ).natDegree < 2 * N := by
  by_cases hp : hermiteMonomialInterpPoly μ = 0
  · rw [hp, Polynomial.natDegree_zero]; omega
  · exact (Polynomial.natDegree_lt_iff_degree_lt hp).mpr (degree_hermiteMonomialInterpPoly_lt μ)
private lemma deriv_eval_prod_sq_of_mem {ι : Type*} (s : Finset ι)
    (μ : ι → ℝ) {l : ι} (hl : l ∈ s) :
    (derivative (∏ j ∈ s, (X - C (μ j)) ^ 2)).eval (μ l) = 0 := by
  classical
  rw [Polynomial.derivative_prod_finset, show eval (μ l) = evalRingHom (μ l) from rfl, map_sum]
  refine sum_eq_zero fun j _ ↦ ?_
  change eval (μ l) _ = 0; rw [Polynomial.eval_mul, Polynomial.eval_prod]
  by_cases hjl : j = l
  · subst hjl; simp [Polynomial.derivative_pow]
  · rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm hjl, hl⟩) (by simp), zero_mul]
/-- Value condition `(A.2)`: `P_{2N-1}(μ_l) = μ_l^{2N}`. -/
theorem eval_hermiteMonomialInterpPoly_node {N : ℕ} (μ : Fin N → ℝ) (l : Fin N) :
    (hermiteMonomialInterpPoly μ).eval (μ l) = μ l ^ (2 * N) := by
  rw [eval_hermiteMonomialInterpPoly, prod_eq_zero (mem_univ l) (by simp), sub_zero]
/-- Derivative condition `(A.2)`: `P'_{2N-1}(μ_l) = 2 N μ_l^{2N - 1}`. -/
theorem deriv_eval_hermiteMonomialInterpPoly_node {N : ℕ} (μ : Fin N → ℝ) (l : Fin N) :
    (derivative (hermiteMonomialInterpPoly μ)).eval (μ l) =
      (2 * N : ℝ) * μ l ^ (2 * N - 1) := by
  rw [hermiteMonomialInterpPoly_def, map_sub, Polynomial.eval_sub,
    deriv_eval_prod_sq_of_mem univ μ (mem_univ l), sub_zero,
    Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]; push_cast; rfl
/-- Right-hand side `[μ_0^{2N}, ..., μ_{N-1}^{2N}, 2N μ_0^{2N-1}, ..., 2N μ_{N-1}^{2N-1}]`. -/
def rhsHermite {N : ℕ} (μ : Fin N → ℝ) : Fin (2 * N) → ℝ := fun r ↦
  if hr : r.1 < N then μ ⟨r.1, hr⟩ ^ (2 * N)
  else (2 * N : ℝ) * μ ⟨r.1 - N, by omega⟩ ^ (2 * N - 1)
/-- Definitional expansion of `rhsHermite`. -/
theorem rhsHermite_def {N : ℕ} (μ : Fin N → ℝ) : rhsHermite μ = fun r ↦
    if hr : r.1 < N then μ ⟨r.1, hr⟩ ^ (2 * N)
    else (2 * N : ℝ) * μ ⟨r.1 - N, by omega⟩ ^ (2 * N - 1) := rfl
@[simp, grind =] theorem rhsHermite_top_apply {N : ℕ} (μ : Fin N → ℝ) (i : Fin N) :
    rhsHermite μ ⟨i.1, by omega⟩ = μ i ^ (2 * N) := by simp [rhsHermite, i.isLt]
@[simp, grind =] theorem rhsHermite_bot_apply {N : ℕ} (μ : Fin N → ℝ) (i : Fin N) :
    rhsHermite μ ⟨N + i.1, by omega⟩ = (2 * N : ℝ) * μ i ^ (2 * N - 1) := by
  simp [rhsHermite, show ¬ N + i.1 < N by omega]
/-- Formula `(A.5)` (`\label{lemma:hermite}`): coefficients equal `H⁻¹ *ᵥ rhsHermite μ`. -/
theorem hermiteMonomialInterpPoly_coeff_eq_inv_mulVec {N : ℕ} {μ : Fin N → ℝ}
    (hμ : StrictMono μ) : (fun j : Fin (2 * N) ↦ (hermiteMonomialInterpPoly μ).coeff j.1) =
      (hermiteInterpMatrix μ)⁻¹ *ᵥ rhsHermite μ := by
  have hM := hermiteInterpMatrix_mulVec_coeff μ (degree_hermiteMonomialInterpPoly_lt μ)
  have hmul : hermiteInterpMatrix μ *ᵥ
      (fun j : Fin (2 * N) ↦ (hermiteMonomialInterpPoly μ).coeff j.1) = rhsHermite μ := by
    ext r; by_cases hr : r.1 < N
    · set i : Fin N := ⟨r.1, hr⟩
      rw [show r = ⟨i.1, by omega⟩ from rfl, hM.1 i, rhsHermite_top_apply]
      exact eval_hermiteMonomialInterpPoly_node μ i
    · set i : Fin N := ⟨r.1 - N, by omega⟩
      rw [show r = ⟨N + i.1, by omega⟩ from Fin.ext (by dsimp [i]; omega), hM.2 i,
        rhsHermite_bot_apply]; exact deriv_eval_hermiteMonomialInterpPoly_node μ i
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_hermiteInterpMatrix hμ)
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu] using
    congrArg ((hermiteInterpMatrix μ)⁻¹ *ᵥ ·) hmul

end HermiteInterpolation

/-! ### 3. Moment gradient operators and nondegeneracy errata -/
section MomentGradients

/-- Pack quadrature weights `ω` and abscissas `μ` into `(ω₀, ..., ω_{N-1}, μ₀, ..., μ_{N-1})`. -/
def packParam {N : ℕ} (ω μ : Fin N → ℝ) : Fin (2 * N) → ℝ :=
  fun r ↦ if hr : r.1 < N then ω ⟨r.1, hr⟩ else μ ⟨r.1 - N, by omega⟩
/-- Definitional expansion of `packParam`. -/
theorem packParam_def {N : ℕ} (ω μ : Fin N → ℝ) : packParam ω μ = fun r ↦
    if hr : r.1 < N then ω ⟨r.1, hr⟩ else μ ⟨r.1 - N, by omega⟩ := rfl
/-- Extract quadrature weights `ω` from `p : Fin (2 * N) → ℝ`. -/
def unpackOmega {N : ℕ} (p : Fin (2 * N) → ℝ) : Fin N → ℝ := fun j ↦ p ⟨j.1, by omega⟩
/-- Definitional expansion of `unpackOmega`. -/
theorem unpackOmega_def {N : ℕ} (p : Fin (2 * N) → ℝ) :
    unpackOmega p = fun j : Fin N ↦ p ⟨j.1, by omega⟩ := rfl
/-- Extract quadrature abscissas `μ` from `p : Fin (2 * N) → ℝ`. -/
def unpackMu {N : ℕ} (p : Fin (2 * N) → ℝ) : Fin N → ℝ := fun j ↦ p ⟨N + j.1, by omega⟩
/-- Definitional expansion of `unpackMu`. -/
theorem unpackMu_def {N : ℕ} (p : Fin (2 * N) → ℝ) :
    unpackMu p = fun j : Fin N ↦ p ⟨N + j.1, by omega⟩ := rfl
@[simp, grind =] theorem unpackOmega_packParam {N : ℕ} (ω μ : Fin N → ℝ) :
    unpackOmega (packParam ω μ) = ω := by ext j; simp [unpackOmega, packParam, j.isLt]
@[simp, grind =] theorem unpackMu_packParam {N : ℕ} (ω μ : Fin N → ℝ) :
    unpackMu (packParam ω μ) = μ := by
  ext j; simp [unpackMu, packParam, show ¬ N + j.1 < N by omega]
@[simp, grind =] theorem packParam_unpack {N : ℕ} (p : Fin (2 * N) → ℝ) :
    packParam (unpackOmega p) (unpackMu p) = p := by
  ext r; by_cases hr : r.1 < N
  · simp [packParam, unpackOmega, hr]
  · simp only [packParam, unpackMu, hr, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
/-- The QMOM moment map `(ω, μ) ↦ (M_0, ..., M_{2N-1})`. -/
def qmomMomentMap {N : ℕ} (p : Fin (2 * N) → ℝ) : Fin (2 * N) → ℝ :=
  qmomMomentVec (unpackOmega p) (unpackMu p)
/-- Definitional expansion of `qmomMomentMap`. -/
theorem qmomMomentMap_def {N : ℕ} (p : Fin (2 * N) → ℝ) :
    qmomMomentMap p = qmomMomentVec (unpackOmega p) (unpackMu p) := rfl
@[simp, grind =] theorem qmomMomentMap_packParam {N : ℕ} (ω μ : Fin N → ℝ) :
    qmomMomentMap (packParam ω μ) = qmomMomentVec ω μ := by simp [qmomMomentMap]
@[simp, grind =] theorem qmomMomentMap_apply {N : ℕ} (p : Fin (2 * N) → ℝ) (l : Fin (2 * N)) :
    qmomMomentMap p l = ∑ j : Fin N, unpackOmega p j * unpackMu p j ^ l.1 := rfl
/-- Gradient vector `(∂_0 g, ..., ∂_{n-1} g)` via `fderiv ℝ g x (Pi.single r 1)`. -/
def momentGrad {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun r ↦ fderiv ℝ g x (Pi.single r 1)
/-- Definitional expansion of `momentGrad`. -/
theorem momentGrad_def {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    momentGrad g x = fun r ↦ fderiv ℝ g x (Pi.single r 1) := rfl
@[simp, grind =] theorem momentGrad_apply {n : ℕ} (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (r : Fin n) : momentGrad g x r = fderiv ℝ g x (Pi.single r 1) := rfl
/-- The parameter-to-moment matrix `B = ∂M / ∂(ω, μ)` of `(A.9)` (`appendix.tex:71-79`). -/
def momentParamMatrix {N : ℕ} (ω μ : Fin N → ℝ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  Matrix.of fun r c ↦ if hr : r.1 < N then μ ⟨r.1, hr⟩ ^ c.1 else if c.1 = 0 then 0
    else (c.1 : ℝ) * ω ⟨r.1 - N, by omega⟩ * μ ⟨r.1 - N, by omega⟩ ^ (c.1 - 1)
/-- Definitional expansion of `momentParamMatrix`. -/
theorem momentParamMatrix_def {N : ℕ} (ω μ : Fin N → ℝ) :
    momentParamMatrix ω μ = Matrix.of fun r c ↦ if hr : r.1 < N then μ ⟨r.1, hr⟩ ^ c.1
      else if c.1 = 0 then 0
      else (c.1 : ℝ) * ω ⟨r.1 - N, by omega⟩ * μ ⟨r.1 - N, by omega⟩ ^ (c.1 - 1) := rfl
@[simp, grind =] theorem momentParamMatrix_top_apply {N : ℕ} (ω μ : Fin N → ℝ) (i : Fin N)
    (c : Fin (2 * N)) : momentParamMatrix ω μ ⟨i.1, by omega⟩ c = μ i ^ c.1 := by
  simp [momentParamMatrix, i.isLt]
@[simp, grind =] theorem momentParamMatrix_bot_apply {N : ℕ} (ω μ : Fin N → ℝ) (i : Fin N)
    (c : Fin (2 * N)) : momentParamMatrix ω μ ⟨N + i.1, by omega⟩ c =
      if c.1 = 0 then 0 else (c.1 : ℝ) * ω i * μ i ^ (c.1 - 1) := by
  simp [momentParamMatrix, show ¬ N + i.1 < N by omega]
private def weightDiagVec {N : ℕ} (ω : Fin N → ℝ) : Fin (2 * N) → ℝ :=
  fun r ↦ if r.1 < N then 1 else ω ⟨r.1 - N, by omega⟩
private lemma momentParamMatrix_eq_diagonal_mul_hermiteInterpMatrix {N : ℕ} (ω μ : Fin N → ℝ) :
    momentParamMatrix ω μ = Matrix.diagonal (weightDiagVec ω) * hermiteInterpMatrix μ := by
  ext r c; rw [Matrix.diagonal_mul]; by_cases hr : r.1 < N
  · set i : Fin N := ⟨r.1, hr⟩; rw [show r = ⟨i.1, by omega⟩ from rfl]; simp [weightDiagVec, i.isLt]
  · set i : Fin N := ⟨r.1 - N, by omega⟩
    rw [show r = ⟨N + i.1, by omega⟩ from Fin.ext (by dsimp [i]; omega)]
    simp only [momentParamMatrix_bot_apply, weightDiagVec, show ¬ N + i.1 < N by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, hermiteInterpMatrix_bot_apply]; split_ifs with hc0 <;> [simp; ring]
private lemma prod_weightDiagVec {N : ℕ} (ω : Fin N → ℝ) :
    ∏ r : Fin (2 * N), weightDiagVec ω r = ∏ j : Fin N, ω j := by
  let e := (finSumFinEquiv (m := N) (n := N)).trans (finCongr (by omega : N + N = 2 * N))
  rw [← Fintype.prod_equiv e (fun s ↦ weightDiagVec ω (e s)) (weightDiagVec ω) (fun _ ↦ rfl),
    Fintype.prod_sum_type, prod_eq_one (f := fun j : Fin N ↦ weightDiagVec ω (e (Sum.inl j)))
      fun j _ ↦ by simp [weightDiagVec, e, j.isLt], one_mul]
  exact prod_congr rfl fun j _ ↦ by simp [weightDiagVec, e]
/-- Determinant: `det (momentParamMatrix ω μ) = (-1)^{N(N-1)/2} (∏ ω_j) (bbpVandermondeP μ)^4`. -/
theorem det_momentParamMatrix {N : ℕ} (ω μ : Fin N → ℝ) : (momentParamMatrix ω μ).det =
    (-1 : ℝ) ^ (N * (N - 1) / 2) * (∏ j : Fin N, ω j) * (bbpVandermondeP μ) ^ 4 := by
  rw [momentParamMatrix_eq_diagonal_mul_hermiteInterpMatrix, Matrix.det_mul, Matrix.det_diagonal,
    prod_weightDiagVec, det_hermiteInterpMatrix]; ring
private lemma det_momentParamMatrix_ne_zero_of_injective {N : ℕ} {ω μ : Fin N → ℝ}
    (hω : ∀ j : Fin N, ω j ≠ 0) (hμ : Function.Injective μ) :
    (momentParamMatrix ω μ).det ≠ 0 := by
  rw [momentParamMatrix_eq_diagonal_mul_hermiteInterpMatrix, Matrix.det_mul, Matrix.det_diagonal,
    prod_weightDiagVec]
  exact mul_ne_zero (prod_ne_zero_iff.mpr fun j _ ↦ hω j)
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_hermiteInterpMatrix_of_injective hμ)).ne_zero
/-- Repaired invertibility of `momentParamMatrix ω μ` under `∀ j, ω j ≠ 0` and `StrictMono μ`. -/
theorem isUnit_momentParamMatrix {N : ℕ} {ω μ : Fin N → ℝ}
    (hω : ∀ j : Fin N, ω j ≠ 0) (hμ : StrictMono μ) : IsUnit (momentParamMatrix ω μ) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Ne.isUnit (det_momentParamMatrix_ne_zero_of_injective hω hμ.injective))
/-- **Erratum counterexample for `\label{lemma:gradient1}` and `\label{lemma:gradient2}`**:
for `N = 1`, `ω = 0`, `μ = 0`, `momentParamMatrix ω μ` is singular (`det = 0`, not a unit). -/
theorem counterexample_momentParamMatrix_singular :
    let ω : Fin 1 → ℝ := fun _ ↦ 0; let μ : Fin 1 → ℝ := fun _ ↦ 0
    StrictMono μ ∧ (momentParamMatrix ω μ).det = 0 ∧ ¬ IsUnit (momentParamMatrix ω μ) := by
  refine ⟨fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij, ?_, ?_⟩ <;>
    [rw [det_momentParamMatrix]; rw [Matrix.isUnit_iff_isUnit_det, det_momentParamMatrix]] <;> simp
/-- **Colliding-abscissa erratum counterexample**: for `N = 2`, `ω = 1`, `μ = 0`, `det = 0`. -/
theorem counterexample_momentParamMatrix_singular_colliding :
    let ω : Fin 2 → ℝ := fun _ ↦ 1; let μ : Fin 2 → ℝ := fun _ ↦ 0
    (∀ j, ω j ≠ 0) ∧ (momentParamMatrix ω μ).det = 0 ∧ ¬ IsUnit (momentParamMatrix ω μ) := by
  refine ⟨fun _ ↦ one_ne_zero, ?_, ?_⟩ <;>
    [rw [det_momentParamMatrix, vandermondeProd_def];
      rw [Matrix.isUnit_iff_isUnit_det, det_momentParamMatrix, vandermondeProd_def]] <;> simp
/-- `qmomMomentMap` is `C^∞` everywhere. -/
theorem contDiff_qmomMomentMap {N : ℕ} :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (qmomMomentMap (N := N)) := by
  rw [contDiff_pi]; intro l
  change ContDiff ℝ _ (fun p : Fin (2 * N) → ℝ ↦ ∑ j : Fin N, p ⟨j.1, _⟩ * p ⟨N + j.1, _⟩ ^ l.1)
  exact ContDiff.sum fun j _ ↦ (contDiff_apply (𝕜 := ℝ) (n := (⊤ : WithTop ℕ∞))
    (F' := fun _ : Fin (2 * N) ↦ ℝ) ⟨j.1, by omega⟩).mul ((contDiff_apply (𝕜 := ℝ)
      (n := (⊤ : WithTop ℕ∞)) (F' := fun _ : Fin (2 * N) ↦ ℝ) ⟨N + j.1, by omega⟩).pow l.1)
/-- `qmomMomentMap` has Fréchet derivative `(momentParamMatrix ω μ)ᵀ` at `packParam ω μ`. -/
theorem hasFDerivAt_qmomMomentMap {N : ℕ} (ω μ : Fin N → ℝ) : HasFDerivAt (qmomMomentMap (N := N))
    (Matrix.toLin' (momentParamMatrix ω μ)ᵀ).toContinuousLinearMap (packParam ω μ) := by
  refine hasFDerivAt_pi'' fun l ↦ ?_
  change HasFDerivAt (fun p : Fin (2 * N) → ℝ ↦ ∑ j : Fin N, p ⟨j.1, _⟩ * p ⟨N + j.1, _⟩ ^ l.1)
    _ (packParam ω μ)
  let dTerm : Fin N → (Fin (2 * N) → ℝ) →L[ℝ] ℝ := fun j ↦
    (ω j • (((l.1 : ℕ) • μ j ^ (l.1 - 1)) • proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨N + j.1, by omega⟩))
      + (μ j ^ l.1) • proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨j.1, by omega⟩
  have hsum : HasFDerivAt (fun p : Fin (2 * N) → ℝ ↦ ∑ j : Fin N,
      p ⟨j.1, by omega⟩ * p ⟨N + j.1, by omega⟩ ^ l.1) (∑ j : Fin N, dTerm j) (packParam ω μ) :=
    HasFDerivAt.fun_sum fun j _ ↦ by
      have h1 := hasFDerivAt_apply (𝕜 := ℝ) (⟨j.1, by omega⟩ : Fin (2 * N)) (packParam ω μ)
      have h2 := (hasFDerivAt_apply (𝕜 := ℝ) (⟨N + j.1, by omega⟩ : Fin (2 * N))
        (packParam ω μ)).pow l.1
      have hωj : packParam ω μ ⟨j.1, by omega⟩ = ω j := congrFun (unpackOmega_packParam ω μ) j
      have hμj : packParam ω μ ⟨N + j.1, by omega⟩ = μ j := congrFun (unpackMu_packParam ω μ) j
      convert h1.fun_mul h2 using 1; simp [dTerm, hωj, hμj]
  convert hsum using 1; ext v
  simp only [comp_apply, proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, sum_apply, add_apply, smul_apply,
    smul_eq_mul, dTerm]
  let e := (finSumFinEquiv (m := N) (n := N)).trans (finCongr (by omega : N + N = 2 * N))
  rw [← Fintype.sum_equiv e (fun s ↦ momentParamMatrix ω μ (e s) l * v (e s))
    (fun r ↦ momentParamMatrix ω μ r l * v r) (fun _ ↦ rfl), Fintype.sum_sum_type,
    sum_add_distrib, add_comm]
  congr 1
  · refine sum_congr rfl fun j _ ↦ ?_
    rw [show e (Sum.inr j) = ⟨N + j.1, by omega⟩ from Fin.ext (by simp [e, Nat.add_comm]),
      momentParamMatrix_bot_apply]; cases hl : l.1 with | zero => simp | succ m => simp; ring
  · exact sum_congr rfl fun j _ ↦ by
      rw [show e (Sum.inl j) = ⟨j.1, by omega⟩ from Fin.ext (by simp [e]),
        momentParamMatrix_top_apply]
/-- Invertible Jacobian linear equivalence `(momentParamMatrix ω μ)ᵀ` on `Fin (2 * N) → ℝ`. -/
noncomputable def momentJacEquiv {N : ℕ} {ω μ : Fin N → ℝ}
    (hω : ∀ j, ω j ≠ 0) (hμ : Function.Injective μ) : (Fin (2 * N) → ℝ) ≃L[ℝ] (Fin (2 * N) → ℝ) :=
  ((momentParamMatrix ω μ)ᵀ.toLinearEquiv (Pi.basisFun ℝ (Fin (2 * N))) (by
    rw [Matrix.det_transpose]
    exact Ne.isUnit (det_momentParamMatrix_ne_zero_of_injective hω hμ))).toContinuousLinearEquiv
private lemma momentJacEquiv_coe {N : ℕ} {ω μ : Fin N → ℝ}
    (hω : ∀ j, ω j ≠ 0) (hμ : Function.Injective μ) :
    (momentJacEquiv hω hμ : (Fin (2 * N) → ℝ) →L[ℝ] (Fin (2 * N) → ℝ)) =
      (Matrix.toLin' (momentParamMatrix ω μ)ᵀ).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h1 : (momentJacEquiv hω hμ) v =
      (momentParamMatrix ω μ)ᵀ.toLinearEquiv (Pi.basisFun ℝ (Fin (2 * N))) (by
        rw [Matrix.det_transpose]
        exact Ne.isUnit (det_momentParamMatrix_ne_zero_of_injective hω hμ)) v := rfl
  exact h1.trans ((Matrix.toLinearEquiv_basisFun_apply _ _ v).trans (Matrix.toLin'_apply _ v).symm)
/-- Canonical smooth local inverse `M_inv` of `qmomMomentMap` around `qmomMomentVec ω μ`. -/
noncomputable def qmomMomentLocalInv {N : ℕ} (ω μ : Fin N → ℝ) :
    (Fin (2 * N) → ℝ) → (Fin (2 * N) → ℝ) := by
  classical
  exact if h : (∀ j, ω j ≠ 0) ∧ Function.Injective μ then
    @ContDiffAt.localInverse ℝ _ (Fin (2 * N) → ℝ) _ _ (Fin (2 * N) → ℝ) _ _ _
      (qmomMomentMap (N := N)) (momentJacEquiv h.1 h.2) (packParam ω μ) (⊤ : WithTop ℕ∞)
      (contDiff_qmomMomentMap (N := N)).contDiffAt
      (by rw [momentJacEquiv_coe h.1 h.2]; exact hasFDerivAt_qmomMomentMap ω μ) (by simp)
  else fun _ ↦ 0
private lemma qmomMomentLocalInv_eq {N : ℕ} {ω μ : Fin N → ℝ}
    (hω : ∀ j, ω j ≠ 0) (hμ : Function.Injective μ) : qmomMomentLocalInv ω μ =
      @ContDiffAt.localInverse ℝ _ (Fin (2 * N) → ℝ) _ _ (Fin (2 * N) → ℝ) _ _ _
        (qmomMomentMap (N := N)) (momentJacEquiv hω hμ) (packParam ω μ) (⊤ : WithTop ℕ∞)
        (contDiff_qmomMomentMap (N := N)).contDiffAt
        (by rw [momentJacEquiv_coe hω hμ]; exact hasFDerivAt_qmomMomentMap ω μ) (by simp) := by
  classical
  rw [qmomMomentLocalInv]; split_ifs with h1 <;> [rfl; exact absurd ⟨hω, hμ⟩ h1]
/-- `qmomMomentLocalInv ω μ (qmomMomentVec ω μ) = packParam ω μ`. -/
theorem qmomMomentLocalInv_apply_image {N : ℕ} {ω μ : Fin N → ℝ}
    (hω : ∀ j, ω j ≠ 0) (hμ : Function.Injective μ) :
    qmomMomentLocalInv ω μ (qmomMomentVec ω μ) = packParam ω μ := by
  rw [qmomMomentLocalInv_eq hω hμ, ← qmomMomentMap_packParam ω μ]
  exact ContDiffAt.localInverse_apply_image _ _ _
/-- `qmomMomentLocalInv ω μ` is `C^∞` at `qmomMomentVec ω μ`. -/
theorem contDiffAt_qmomMomentLocalInv {N : ℕ} {ω μ : Fin N → ℝ}
    (hω : ∀ j, ω j ≠ 0) (hμ : Function.Injective μ) :
    ContDiffAt ℝ (⊤ : WithTop ℕ∞) (qmomMomentLocalInv ω μ) (qmomMomentVec ω μ) := by
  rw [qmomMomentLocalInv_eq hω hμ, ← qmomMomentMap_packParam ω μ]
  exact ContDiffAt.to_localInverse _ _ _
/-- `qmomMomentLocalInv ω μ` is a local right inverse of `qmomMomentMap` near `qmomMomentVec`. -/
theorem eventually_right_inverse_qmomMomentLocalInv {N : ℕ} {ω μ : Fin N → ℝ}
    (hω : ∀ j, ω j ≠ 0) (hμ : Function.Injective μ) :
    ∀ᶠ y in 𝓝 (qmomMomentVec ω μ), qmomMomentMap (qmomMomentLocalInv ω μ y) = y := by
  rw [qmomMomentLocalInv_eq hω hμ, ← qmomMomentMap_packParam ω μ]
  exact ((contDiff_qmomMomentMap (N := N)).contDiffAt.hasStrictFDerivAt
    (f' := momentJacEquiv hω hμ)
    (by rw [momentJacEquiv_coe hω hμ]; exact hasFDerivAt_qmomMomentMap ω μ)
    (by simp)).eventually_right_inverse
private lemma pi_eq_sum_single {n : ℕ} (v : Fin n → ℝ) :
    v = ∑ r : Fin n, v r • Pi.single r (1 : ℝ) := by ext i; simp [Pi.single_apply]
/-- **Moment gradient I (`\label{lemma:gradient1}`, general local inverse)**:
`momentGrad (f ∘ M_inv) (qmomMomentVec ω μ) = B⁻¹ *ᵥ momentGrad f (packParam ω μ)`. -/
theorem moment_grad_eq_inv_mulVec_of_localInverse {N : ℕ} {ω μ : Fin N → ℝ}
    (hω : ∀ j : Fin N, ω j ≠ 0) (hμ : Function.Injective μ)
    {M_inv : (Fin (2 * N) → ℝ) → (Fin (2 * N) → ℝ)}
    (hinv_at : M_inv (qmomMomentVec ω μ) = packParam ω μ)
    (hinv_right : ∀ᶠ y in 𝓝 (qmomMomentVec ω μ), qmomMomentMap (M_inv y) = y)
    (hinv_diff : DifferentiableAt ℝ M_inv (qmomMomentVec ω μ))
    {f : (Fin (2 * N) → ℝ) → ℝ} (hf : DifferentiableAt ℝ f (packParam ω μ)) :
    momentGrad (f ∘ M_inv) (qmomMomentVec ω μ) =
      (momentParamMatrix ω μ)⁻¹ *ᵥ momentGrad f (packParam ω μ) := by
  set q := qmomMomentVec ω μ; set B := momentParamMatrix ω μ
  have hcomp : HasFDerivAt (qmomMomentMap ∘ M_inv)
      ((Matrix.toLin' Bᵀ).toContinuousLinearMap.comp (fderiv ℝ M_inv q)) q := by
    have hmap := hasFDerivAt_qmomMomentMap ω μ
    rw [show packParam ω μ = M_inv q from hinv_at.symm] at hmap
    exact hmap.comp q hinv_diff.hasFDerivAt
  have hlin := hcomp.unique ((hasFDerivAt_id q).congr_of_eventuallyEq hinv_right)
  have huBT : IsUnit Bᵀ.det := by
    simpa [Matrix.det_transpose] using Ne.isUnit (det_momentParamMatrix_ne_zero_of_injective hω hμ)
  have hDM : ∀ w : Fin (2 * N) → ℝ, fderiv ℝ M_inv q w = B⁻¹ᵀ *ᵥ w := fun w ↦ by
    have hw := congrArg (fun L : (Fin (2 * N) → ℝ) →L[ℝ] (Fin (2 * N) → ℝ) ↦ L w) hlin
    simp only [comp_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      id_apply] at hw
    have hw2 := congrArg (Bᵀ⁻¹ *ᵥ ·) hw
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ huBT, Matrix.one_mulVec,
      ← Matrix.transpose_nonsing_inv] at hw2
  rw [← hinv_at] at hf
  have hfderiv : fderiv ℝ (f ∘ M_inv) q = (fderiv ℝ f (M_inv q)).comp (fderiv ℝ M_inv q) :=
    (hf.hasFDerivAt.comp q hinv_diff.hasFDerivAt).fderiv
  ext c; simp only [momentGrad_apply, hfderiv, comp_apply, hDM]
  rw [pi_eq_sum_single (B⁻¹ᵀ *ᵥ Pi.single c 1), map_sum]
  simp_rw [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
    mul_zero, sum_ite_eq', mem_univ, ite_true, Matrix.transpose_apply, hinv_at]; rfl
/-- **Repaired Moment Gradient I (`\label{lemma:gradient1}`)**:
under `∀ j, ω j ≠ 0` and `StrictMono μ`, `momentGrad (f ∘ qmomMomentLocalInv ω μ) = B⁻¹ *ᵥ ∇f`. -/
theorem moment_grad_eq_inv_mulVec {N : ℕ} {ω μ : Fin N → ℝ}
    (hω : ∀ j : Fin N, ω j ≠ 0) (hμ : StrictMono μ)
    {f : (Fin (2 * N) → ℝ) → ℝ} (hf : DifferentiableAt ℝ f (packParam ω μ)) :
    momentGrad (f ∘ qmomMomentLocalInv ω μ) (qmomMomentVec ω μ) =
      (momentParamMatrix ω μ)⁻¹ *ᵥ momentGrad f (packParam ω μ) :=
  moment_grad_eq_inv_mulVec_of_localInverse hω hμ.injective
    (qmomMomentLocalInv_apply_image hω hμ.injective)
    (eventually_right_inverse_qmomMomentLocalInv hω hμ.injective)
    ((contDiffAt_qmomMomentLocalInv hω hμ.injective).differentiableAt (by simp)) hf
/-- Vector `b := B⁻¹ *ᵥ e_{N + l}` (`\label{eqn:lemma_bvec}`) giving `∇_M μ_l`. -/
def qmomNodeGradVec {N : ℕ} (ω μ : Fin N → ℝ) (l : Fin N) : Fin (2 * N) → ℝ :=
  (momentParamMatrix ω μ)⁻¹ *ᵥ Pi.single ⟨N + l.1, by omega⟩ (1 : ℝ)
/-- Definitional expansion of `qmomNodeGradVec`. -/
theorem qmomNodeGradVec_def {N : ℕ} (ω μ : Fin N → ℝ) (l : Fin N) : qmomNodeGradVec ω μ l =
    (momentParamMatrix ω μ)⁻¹ *ᵥ Pi.single ⟨N + l.1, by omega⟩ (1 : ℝ) := rfl
/-- Moment gradient of `q ↦ unpackMu (qmomMomentLocalInv ω μ q) l` is `qmomNodeGradVec ω μ l`. -/
theorem moment_grad_unpackMu_eq {N : ℕ} {ω μ : Fin N → ℝ} (hω : ∀ j : Fin N, ω j ≠ 0)
    (hμ : StrictMono μ) (l : Fin N) : momentGrad (fun q ↦ unpackMu (qmomMomentLocalInv ω μ q) l)
      (qmomMomentVec ω μ) = qmomNodeGradVec ω μ l := by
  let f : (Fin (2 * N) → ℝ) → ℝ := fun p ↦ p ⟨N + l.1, by omega⟩
  have hf := hasFDerivAt_apply (𝕜 := ℝ) (⟨N + l.1, by omega⟩ : Fin (2 * N)) (packParam ω μ)
  have hgradf : momentGrad f (packParam ω μ) = Pi.single ⟨N + l.1, by omega⟩ (1 : ℝ) := by
    ext r; rw [momentGrad_apply, hf.fderiv, proj_apply, Pi.single_apply, Pi.single_apply]
    simp [eq_comm]
  exact (moment_grad_eq_inv_mulVec hω hμ hf.differentiableAt).trans (by rw [hgradf]; rfl)
/-- Explicit Hermite-Lagrange polynomial `Q_{2N-1}(v)` of `(A.13)` (`appendix.tex:117-118`). -/
def hermiteLagrangePoly {N : ℕ} (ω μ : Fin N → ℝ) (l : Fin N) : ℝ[X] :=
  C ((ω l)⁻¹ * (∏ j ∈ univ.erase l, (μ l - μ j) ^ 2)⁻¹) *
    ((X - C (μ l)) * ∏ j ∈ univ.erase l, (X - C (μ j)) ^ 2)
/-- Definitional expansion of `hermiteLagrangePoly`. -/
theorem hermiteLagrangePoly_def {N : ℕ} (ω μ : Fin N → ℝ) (l : Fin N) :
    hermiteLagrangePoly ω μ l = C ((ω l)⁻¹ * (∏ j ∈ univ.erase l, (μ l - μ j) ^ 2)⁻¹) *
      ((X - C (μ l)) * ∏ j ∈ univ.erase l, (X - C (μ j)) ^ 2) := rfl
@[simp, grind =] theorem eval_hermiteLagrangePoly {N : ℕ} (ω μ : Fin N → ℝ) (l : Fin N)
    (s : ℝ) : (hermiteLagrangePoly ω μ l).eval s = ((s - μ l) / ω l) *
      ((∏ j ∈ univ.erase l, (s - μ j) ^ 2) / ∏ j ∈ univ.erase l, (μ l - μ j) ^ 2) := by
  simp only [hermiteLagrangePoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_pow]; ring
private lemma degree_hermiteLagrangePoly_lt {N : ℕ} (ω μ : Fin N → ℝ) (l : Fin N) :
    (hermiteLagrangePoly ω μ l).degree < (2 * N : ℕ) := by
  let P : ℝ[X] := ∏ j ∈ univ.erase l, (X - C (μ j)) ^ 2
  have hPmon : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ (Polynomial.monic_X_sub_C (μ j)).pow 2
  have hPdeg : P.natDegree = 2 * (N - 1) := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ (Polynomial.monic_X_sub_C (μ j)).pow 2]
    simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, sum_const,
      card_erase_of_mem (mem_univ l), card_fin, smul_eq_mul]; ring
  have hQmon := (Polynomial.monic_X_sub_C (μ l)).mul hPmon; have hN : 1 ≤ N := Fin.pos l
  have hQdeg : ((X - C (μ l)) * P).natDegree = 2 * N - 1 := by
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C (μ l)).ne_zero hPmon.ne_zero,
      Polynomial.natDegree_X_sub_C, hPdeg]; omega
  have hlt : ((X - C (μ l)) * P).degree < ((2 * N : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hQmon.ne_zero, hQdeg]; exact Nat.cast_lt.mpr (by omega)
  exact ((Polynomial.degree_mul_le _ _).trans
    (add_le_add Polynomial.degree_C_le le_rfl)).trans_lt (by simpa using hlt)
private lemma deriv_eval_hermiteLagrangePoly_node {N : ℕ} {ω μ : Fin N → ℝ}
    (hμ : Function.Injective μ) (l m : Fin N) :
    (derivative (hermiteLagrangePoly ω μ l)).eval (μ m) = (ω l)⁻¹ * (if m = l then 1 else 0) := by
  let P : ℝ[X] := ∏ j ∈ univ.erase l, (X - C (μ j)) ^ 2
  rw [show derivative (hermiteLagrangePoly ω μ l) =
      C ((ω l)⁻¹ * (∏ j ∈ univ.erase l, (μ l - μ j) ^ 2)⁻¹) *
        (P + (X - C (μ l)) * derivative P) by
      rw [hermiteLagrangePoly_def, Polynomial.derivative_C_mul, Polynomial.derivative_mul,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
        one_mul], Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  by_cases hml : m = l
  · subst hml; simp only [↓reduceIte, sub_self, zero_mul, add_zero, mul_one]
    have hne : ∏ j ∈ univ.erase m, (μ m - μ j) ^ 2 ≠ 0 := prod_ne_zero_iff.mpr
      fun j hj ↦ pow_ne_zero 2 (sub_ne_zero.mpr (hμ.ne (mem_erase.mp hj).1.symm))
    rw [show P.eval (μ m) = ∏ j ∈ univ.erase m, (μ m - μ j) ^ 2 by
      simp [P, Polynomial.eval_prod], mul_assoc, inv_mul_cancel₀ hne, mul_one]
  · simp only [hml, ↓reduceIte, mul_zero]
    have hm : m ∈ univ.erase l := mem_erase.mpr ⟨hml, mem_univ m⟩
    rw [show P.eval (μ m) = 0 by simp [P, Polynomial.eval_prod, prod_eq_zero hm],
      deriv_eval_prod_sq_of_mem (univ.erase l) μ hm, mul_zero, add_zero, mul_zero]
/-- Hermite interpolation conditions `(A.12)` for `coeffToPoly (qmomNodeGradVec ω μ l)`. -/
theorem moment_grad_node_hermite_conditions {N : ℕ} {ω μ : Fin N → ℝ}
    (hω : ∀ j : Fin N, ω j ≠ 0) (hμ : StrictMono μ) (l m : Fin N) :
    (coeffToPoly (qmomNodeGradVec ω μ l)).eval (μ m) = 0 ∧
      (derivative (coeffToPoly (qmomNodeGradVec ω μ l))).eval (μ m) =
        (ω l)⁻¹ * (if m = l then 1 else 0) := by
  let Q := coeffToPoly (qmomNodeGradVec ω μ l)
  have hQcoeff : (fun j : Fin (2 * N) ↦ Q.coeff j.1) = qmomNodeGradVec ω μ l := by ext j; simp [Q]
  have hM := hermiteInterpMatrix_mulVec_coeff μ (degree_coeffToPoly_lt (qmomNodeGradVec ω μ l))
  have hmulB : momentParamMatrix ω μ *ᵥ qmomNodeGradVec ω μ l =
      Pi.single ⟨N + l.1, by omega⟩ (1 : ℝ) := by rw [qmomNodeGradVec_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (Ne.isUnit (det_momentParamMatrix_ne_zero_of_injective hω
      hμ.injective)), Matrix.one_mulVec]
  constructor
  · have hrow := congrFun hmulB ⟨m.1, by omega⟩
    rw [Pi.single_eq_of_ne (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)] at hrow
    rw [← hrow, ← hM.1 m, hQcoeff]; simp [Matrix.mulVec, dotProduct]
  · have hrow := congrFun hmulB ⟨N + m.1, by omega⟩
    have hbot : (momentParamMatrix ω μ *ᵥ qmomNodeGradVec ω μ l) ⟨N + m.1, by omega⟩ =
        ω m * (derivative Q).eval (μ m) := by
      have hderiv := (hM.2 m).symm; rw [hQcoeff] at hderiv; rw [hderiv]
      simp only [Matrix.mulVec, dotProduct, hermiteInterpMatrix_bot_apply,
        momentParamMatrix_bot_apply, mul_sum]
      refine sum_congr rfl fun c _ ↦ ?_; split_ifs with hc0 <;> ring
    rw [hbot] at hrow; by_cases hml : m = l
    · subst hml; simp only [Pi.single_eq_same, ↓reduceIte] at hrow ⊢
      exact (eq_inv_mul_iff_mul_eq₀ (hω m)).mpr (by simpa [mul_comm] using hrow)
    · rw [Pi.single_eq_of_ne (fun h ↦ hml (Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))))] at hrow
      simp only [hml, ↓reduceIte, mul_zero]; exact (mul_eq_zero.mp hrow).resolve_left (hω m)
/-- **Repaired Moment Gradient II (`\label{lemma:gradient2}`, `(A.13)`)**:
`coeffToPoly (qmomNodeGradVec ω μ l) = hermiteLagrangePoly ω μ l`. -/
theorem moment_grad_node_eq_hermiteLagrange {N : ℕ} {ω μ : Fin N → ℝ}
    (hω : ∀ j : Fin N, ω j ≠ 0) (hμ : StrictMono μ) (l : Fin N) :
    coeffToPoly (qmomNodeGradVec ω μ l) = hermiteLagrangePoly ω μ l :=
  hermiteInterp_unique hμ.injective (degree_coeffToPoly_lt _) (degree_hermiteLagrangePoly_lt ω μ l)
    (fun m ↦ by
      rw [(moment_grad_node_hermite_conditions hω hμ l m).1, eval_hermiteLagrangePoly]
      by_cases hml : m = l
      · subst hml; simp
      · rw [prod_eq_zero (mem_erase.mpr ⟨hml, mem_univ m⟩) (by simp)]; simp)
    (fun m ↦ by
      rw [(moment_grad_node_hermite_conditions hω hμ l m).2,
        deriv_eval_hermiteLagrangePoly_node hμ.injective l m])
/-- Vandermonde moment-basis vector `R(s) = (1, s, s², ..., s^{n-1})`. -/
def qmomVandermondeVec (n : ℕ) (s : ℝ) : Fin n → ℝ := fun r ↦ s ^ r.1
/-- Definitional expansion of `qmomVandermondeVec`. -/
theorem qmomVandermondeVec_def (n : ℕ) (s : ℝ) :
    qmomVandermondeVec n s = fun r : Fin n ↦ s ^ r.1 := rfl
@[simp, grind =] theorem qmomVandermondeVec_apply (n : ℕ) (s : ℝ) (r : Fin n) :
    qmomVandermondeVec n s r = s ^ r.1 := rfl
/-- Dot product `(A.15)`: `b ⬝ᵥ R(s) = ((s - μ_l)/ω_l) * ∏(s - μ_j)² / ∏(μ_l - μ_j)²`. -/
theorem dotProduct_qmomNodeGradVec_vandermonde {N : ℕ} {ω μ : Fin N → ℝ}
    (hω : ∀ j : Fin N, ω j ≠ 0) (hμ : StrictMono μ) (l : Fin N) (s : ℝ) :
    dotProduct (qmomNodeGradVec ω μ l) (qmomVandermondeVec (2 * N) s) = ((s - μ l) / ω l) *
      ((∏ j ∈ univ.erase l, (s - μ j) ^ 2) / ∏ j ∈ univ.erase l, (μ l - μ j) ^ 2) := by
  simpa [dotProduct, qmomVandermondeVec_apply, eval_coeffToPoly, eval_hermiteLagrangePoly] using
    congrArg (eval s) (moment_grad_node_eq_hermiteLagrange hω hμ l)

end MomentGradients

/-! ### 4. Weak hyperbolicity and linear degeneracy of QMOM -/
section WeakHyperbolicity

/-- The `(2 * N) × (2 * N)` QMOM flux Jacobian companion matrix `\mat{A}` of `(A.17)`. -/
def qmomCompanionMatrix {N : ℕ} (a : Fin (2 * N) → ℝ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  Matrix.of fun i j ↦ if i.1 + 1 < 2 * N then (if j.1 = i.1 + 1 then 1 else 0) else a j
/-- Definitional expansion of `qmomCompanionMatrix`. -/
theorem qmomCompanionMatrix_def {N : ℕ} (a : Fin (2 * N) → ℝ) :
    qmomCompanionMatrix a = Matrix.of fun i j ↦
      if i.1 + 1 < 2 * N then (if j.1 = i.1 + 1 then 1 else 0) else a j := rfl
@[simp, grind =] theorem qmomCompanionMatrix_row_lt {N : ℕ} (a : Fin (2 * N) → ℝ)
    {i : Fin (2 * N)} (hi : i.1 + 1 < 2 * N) (j : Fin (2 * N)) :
    qmomCompanionMatrix a i j = if j.1 = i.1 + 1 then 1 else 0 := by simp [qmomCompanionMatrix, hi]
@[simp, grind =] theorem qmomCompanionMatrix_last {N : ℕ} (a : Fin (2 * N) → ℝ)
    {i : Fin (2 * N)} (hi : ¬ i.1 + 1 < 2 * N) (j : Fin (2 * N)) :
    qmomCompanionMatrix a i j = a j := by simp [qmomCompanionMatrix, hi]
private def companionTop (n : ℕ) (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.1 + 1 < n then (if j.1 = i.1 + 1 then 1 else 0) else a j
private lemma charpoly_companionTop : ∀ (n : ℕ) (a : Fin n → ℝ),
    (companionTop n a).charpoly = X ^ n - ∑ j : Fin n, C (a j) * X ^ j.1
  | 0, _ => by simp [Matrix.charpoly, companionTop]
  | 1, a => by rw [show (companionTop 1 a).charpoly = X - C (a 0) by
      rw [Matrix.charpoly, Matrix.det_fin_one]; simp [companionTop]]; simp
  | k + 2, a => by
      let M := companionTop (k + 2) a
      rw [← Matrix.charpoly_transpose, Matrix.charpoly, Matrix.det_succ_row_zero]
      have hrow0 : ∀ j : Fin (k + 2), Mᵀ.charmatrix 0 j =
          if j = 0 then X else if j = Fin.last (k + 1) then -C (a 0) else 0 := fun j ↦ by
        by_cases hj0 : j = 0
        · subst hj0; rw [Matrix.charmatrix_apply_eq]; simp [M, companionTop]
        · rw [Matrix.charmatrix_apply_ne _ _ _ (Ne.symm hj0)]
          by_cases hjlast : j = Fin.last (k + 1)
          · subst hjlast; simp [hj0, M, companionTop]
          · have hjlt : j.1 + 1 < k + 2 := by
              have hne : j.1 ≠ k + 1 := fun h ↦ hjlast (Fin.ext h); omega
            dsimp only [Matrix.transpose_apply, M, companionTop, Matrix.of_apply]
            rw [ite_eq_right hj0, ite_eq_right hjlast, ite_eq_left hjlt, Fin.val_zero,
              ite_eq_right (show (0 : ℕ) ≠ j.1 + 1 by omega), map_zero, neg_zero]
      have hM_eq : ∀ r s : Fin (k + 1),
          Mᵀ r.succ s.succ = (companionTop (k + 1) fun j ↦ a j.succ)ᵀ r s := fun r s ↦ by
        simp only [Matrix.transpose_apply, M, companionTop, Matrix.of_apply, Fin.val_succ]
        by_cases hs : s.1 + 1 < k + 1 <;> [simp [hs, show s.1 + 1 + 1 < k + 2 by omega];
          simp [hs, show ¬ s.1 + 1 + 1 < k + 2 by omega]]
      have hsub : Mᵀ.charmatrix.submatrix Fin.succ (0 : Fin (k + 2)).succAbove =
          (companionTop (k + 1) (fun j ↦ a j.succ))ᵀ.charmatrix := by
        ext r s; rw [Matrix.submatrix_apply, Fin.succAbove_zero]; by_cases hrs : r = s
        · rw [hrs, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq, hM_eq]
        · rw [Matrix.charmatrix_apply_ne _ _ _ (Fin.succ_inj.ne.mpr hrs),
            Matrix.charmatrix_apply_ne _ _ _ hrs, hM_eq]
      have h0 : (-1 : ℝ[X]) ^ (0 : Fin (k + 2)).1 * Mᵀ.charmatrix 0 0 *
          (Mᵀ.charmatrix.submatrix Fin.succ (0 : Fin (k + 2)).succAbove).det =
            X * (companionTop (k + 1) (fun j ↦ a j.succ)).charpoly := by
        rw [hrow0 0, ite_eq_left rfl, Fin.val_zero, pow_zero, one_mul, hsub, ← Matrix.charpoly,
          Matrix.charpoly_transpose]
      have hmid : ∑ j : Fin k, (-1 : ℝ[X]) ^ j.castSucc.succ.1 * Mᵀ.charmatrix 0 j.castSucc.succ *
          (Mᵀ.charmatrix.submatrix Fin.succ j.castSucc.succ.succAbove).det = 0 :=
        sum_eq_zero fun j _ ↦ by
          have hjlast : j.castSucc.succ ≠ Fin.last (k + 1) :=
            fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega
          rw [hrow0 _, ite_eq_right (Fin.succ_ne_zero _), ite_eq_right hjlast, mul_zero, zero_mul]
      have htri : (Mᵀ.charmatrix.submatrix Fin.succ Fin.castSucc).IsUpperTriangular := by
        intro r s hsr; have hlt : s.1 < r.1 := hsr
        rw [Matrix.submatrix_apply, Matrix.charmatrix_apply_ne _ _ _ (fun h ↦ by
          have hv := congrArg Fin.val h; dsimp at hv; omega)]
        simp only [Matrix.transpose_apply, M, companionTop, Matrix.of_apply]
        rw [ite_eq_left (by simp; omega), ite_eq_right (by simp; omega), map_zero, neg_zero]
      have hdet : (Mᵀ.charmatrix.submatrix Fin.succ Fin.castSucc).det = (-1 : ℝ[X]) ^ (k + 1) := by
        rw [Matrix.det_of_isUpperTriangular htri]
        have hdiag : ∀ r : Fin (k + 1),
            (Mᵀ.charmatrix.submatrix Fin.succ Fin.castSucc) r r = -1 := fun r ↦ by
          rw [Matrix.submatrix_apply, Matrix.charmatrix_apply_ne _ _ _ Fin.castSucc_lt_succ.ne.symm]
          simp only [Matrix.transpose_apply, M, companionTop, Matrix.of_apply]
          rw [ite_eq_left (by simp; omega), ite_eq_left (by simp), map_one]
        simp_rw [hdiag, prod_const, card_fin]
      have hlast : (-1 : ℝ[X]) ^ (Fin.last k).succ.1 * Mᵀ.charmatrix 0 (Fin.last k).succ *
          (Mᵀ.charmatrix.submatrix Fin.succ (Fin.last k).succ.succAbove).det = -C (a 0) := by
        rw [Fin.succ_last k, hrow0 _, ite_eq_right Fin.last_pos.ne', ite_eq_left rfl,
          Fin.succAbove_last, hdet, Fin.val_last, mul_comm ((-1 : ℝ[X]) ^ (k + 1)) (-C (a 0)),
          mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, h0, hmid, zero_add, hlast,
        charpoly_companionTop (k + 1) (fun j ↦ a j.succ), mul_sub, mul_sum,
        show ∑ i : Fin (k + 1), X * (C (a i.succ) * X ^ i.1) =
          ∑ i : Fin (k + 1), C (a i.succ) * X ^ (i.1 + 1) from
          sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring]
      conv_rhs => rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
      rw [← pow_succ']; ring
/-- Characteristic polynomial `(A.20)` of `qmomCompanionMatrix a`. -/
theorem charpoly_qmomCompanionMatrix {N : ℕ} (a : Fin (2 * N) → ℝ) :
    (qmomCompanionMatrix a).charpoly = X ^ (2 * N) - coeffToPoly a := by
  have heq : qmomCompanionMatrix a = companionTop (2 * N) a := rfl
  rw [heq, charpoly_companionTop, coeffToPoly_def]
/-- The closure moment `M*_{2N}` expressed as a function of packed parameters `(ω, μ)`. -/
def qmomClosureMap {N : ℕ} (p : Fin (2 * N) → ℝ) : ℝ :=
  qmomClosureMoment (unpackOmega p) (unpackMu p)
/-- Definitional expansion of `qmomClosureMap`. -/
theorem qmomClosureMap_def {N : ℕ} (p : Fin (2 * N) → ℝ) :
    qmomClosureMap p = ∑ j : Fin N, unpackOmega p j * unpackMu p j ^ (2 * N) := rfl
@[simp, grind =] theorem qmomClosureMap_packParam {N : ℕ} (ω μ : Fin N → ℝ) :
    qmomClosureMap (packParam ω μ) = qmomClosureMoment ω μ := by simp [qmomClosureMap]
private lemma hasFDerivAt_qmomClosureMap {N : ℕ} (ω μ : Fin N → ℝ) :
    HasFDerivAt (qmomClosureMap (N := N))
      (∑ j : Fin N, ((ω j • (((2 * N : ℕ) • μ j ^ (2 * N - 1)) •
          proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨N + j.1, by omega⟩)) +
        (μ j ^ (2 * N)) • proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨j.1, by omega⟩)) (packParam ω μ) := by
  change HasFDerivAt (fun p : Fin (2 * N) → ℝ ↦ ∑ j : Fin N, p ⟨j.1, _⟩ * p ⟨N + j.1, _⟩ ^ (2 * N))
    _ (packParam ω μ)
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (⟨j.1, by omega⟩ : Fin (2 * N)) (packParam ω μ)
  have h2 := (hasFDerivAt_apply (𝕜 := ℝ) (⟨N + j.1, by omega⟩ : Fin (2 * N))
    (packParam ω μ)).pow (2 * N)
  have hωj : packParam ω μ ⟨j.1, by omega⟩ = ω j := congrFun (unpackOmega_packParam ω μ) j
  have hμj : packParam ω μ ⟨N + j.1, by omega⟩ = μ j := congrFun (unpackMu_packParam ω μ) j
  convert h1.fun_mul h2 using 1; simp [hωj, hμj]
/-- Last row `(∂M*_{2N} / ∂M_0, ..., ∂M*_{2N} / ∂M_{2N-1})` of the QMOM flux Jacobian. -/
def qmomFluxLastRow {N : ℕ} (ω μ : Fin N → ℝ) : Fin (2 * N) → ℝ :=
  momentGrad (qmomClosureMap ∘ qmomMomentLocalInv ω μ) (qmomMomentVec ω μ)
/-- Definitional expansion of `qmomFluxLastRow`. -/
theorem qmomFluxLastRow_def {N : ℕ} (ω μ : Fin N → ℝ) : qmomFluxLastRow ω μ =
    momentGrad (qmomClosureMap ∘ qmomMomentLocalInv ω μ) (qmomMomentVec ω μ) := rfl
/-- Canonical right eigenvector `r^l = (1, μ_l, μ_l^2, ..., μ_l^{2N-1})` for wave `l`. -/
def qmomRightEigvec {N : ℕ} (μ : Fin N → ℝ) (l : Fin N) : Fin (2 * N) → ℝ :=
  qmomVandermondeVec (2 * N) (μ l)
/-- Definitional expansion of `qmomRightEigvec`. -/
theorem qmomRightEigvec_def {N : ℕ} (μ : Fin N → ℝ) (l : Fin N) :
    qmomRightEigvec μ l = fun r : Fin (2 * N) ↦ μ l ^ r.1 := rfl
@[simp, grind =] theorem qmomRightEigvec_apply {N : ℕ} (μ : Fin N → ℝ) (l : Fin N)
    (r : Fin (2 * N)) : qmomRightEigvec μ l r = μ l ^ r.1 := rfl
/-- Formula `(A.18)` (`\label{theorem:weakhyp}`): last row of QMOM flux Jacobian. -/
theorem qmomFluxLastRow_eq_inv_mulVec {N : ℕ} {ω μ : Fin N → ℝ}
    (hω : ∀ j : Fin N, ω j ≠ 0) (hμ : StrictMono μ) :
    qmomFluxLastRow ω μ = (hermiteInterpMatrix μ)⁻¹ *ᵥ rhsHermite μ ∧
      qmomFluxLastRow ω μ = fun j : Fin (2 * N) ↦ (hermiteMonomialInterpPoly μ).coeff j.1 := by
  have hfd := hasFDerivAt_qmomClosureMap ω μ
  have hgrad := moment_grad_eq_inv_mulVec hω hμ hfd.differentiableAt
  have hgradP : momentGrad (qmomClosureMap (N := N)) (packParam ω μ) =
      Matrix.diagonal (weightDiagVec ω) *ᵥ rhsHermite μ := by
    have ne_add : ∀ a b : Fin N, (⟨N + a.1, by omega⟩ : Fin (2 * N)) ≠ ⟨b.1, by omega⟩ :=
      fun a b h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega
    ext r; rw [momentGrad_apply, hfd.fderiv]
    simp only [sum_apply, add_apply, smul_apply, proj_apply, smul_eq_mul,
      Matrix.mulVec_diagonal, weightDiagVec]
    by_cases hr : r.1 < N
    · set i : Fin N := ⟨r.1, hr⟩
      rw [show r = ⟨i.1, by omega⟩ from rfl, rhsHermite_top_apply, ite_eq_left i.isLt, one_mul,
        sum_eq_single i]
      · simp [Pi.single_eq_of_ne (ne_add i i)]
      · intro j _ hji; simp [Pi.single_eq_of_ne (ne_add j i),
          Pi.single_eq_of_ne (fun h ↦ hji (Fin.ext (Fin.mk.inj h)))]
      · intro hi; exact absurd (mem_univ i) hi
    · set i : Fin N := ⟨r.1 - N, by omega⟩; have hnot : ¬ N + i.1 < N := by omega
      rw [show r = ⟨N + i.1, by omega⟩ from Fin.ext (by dsimp [i]; omega), rhsHermite_bot_apply,
        ite_eq_right hnot, sum_eq_single i]
      · simp [Pi.single_eq_same, Pi.single_eq_of_ne (ne_add i i).symm, nsmul_eq_mul]
      · intro j _ hji; simp [Pi.single_eq_of_ne (fun h ↦ hji (Fin.ext (Nat.add_left_cancel
          (Fin.mk.inj h)))), Pi.single_eq_of_ne (ne_add i j).symm]
      · intro hi; exact absurd (mem_univ i) hi
  have huB := Ne.isUnit (det_momentParamMatrix_ne_zero_of_injective hω hμ.injective)
  have huH := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_hermiteInterpMatrix hμ)
  have hD : Matrix.diagonal (weightDiagVec ω) = momentParamMatrix ω μ * (hermiteInterpMatrix μ)⁻¹ :=
    by rw [momentParamMatrix_eq_diagonal_mul_hermiteInterpMatrix, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ huH, Matrix.mul_one]
  have hres : qmomFluxLastRow ω μ = (hermiteInterpMatrix μ)⁻¹ *ᵥ rhsHermite μ := by
    rw [qmomFluxLastRow_def, hgrad, hgradP, Matrix.mulVec_mulVec, hD, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ huB, Matrix.one_mul]
  exact ⟨hres, hres.trans (hermiteMonomialInterpPoly_coeff_eq_inv_mulVec hμ).symm⟩
/-- Characteristic polynomial `(A.20)`: `charpoly A = ∏ j, (X - C (μ j))^2`. -/
theorem charpoly_qmomCompanionMatrix_flux {N : ℕ} {ω μ : Fin N → ℝ}
    (hω : ∀ j : Fin N, ω j ≠ 0) (hμ : StrictMono μ) :
    (qmomCompanionMatrix (qmomFluxLastRow ω μ)).charpoly = ∏ j : Fin N, (X - C (μ j)) ^ 2 := by
  rw [charpoly_qmomCompanionMatrix, (qmomFluxLastRow_eq_inv_mulVec hω hμ).2,
    coeffToPoly_coeff_eq_self (degree_hermiteMonomialInterpPoly_lt μ),
    hermiteMonomialInterpPoly_def, sub_sub_cancel]
/-- Real eigenvalues of `qmomCompanionMatrix (qmomFluxLastRow ω μ)` are precisely `μ j`. -/
theorem isRoot_charpoly_qmomCompanionMatrix_iff {N : ℕ} {ω μ : Fin N → ℝ}
    (hω : ∀ j : Fin N, ω j ≠ 0) (hμ : StrictMono μ) (v : ℝ) :
    (qmomCompanionMatrix (qmomFluxLastRow ω μ)).charpoly.IsRoot v ↔ ∃ j : Fin N, v = μ j := by
  rw [charpoly_qmomCompanionMatrix_flux hω hμ, IsRoot, Polynomial.eval_prod, prod_eq_zero_iff]
  simp [sub_eq_zero]
/-- Every eigenvalue `μ l` has algebraic multiplicity exact `2`. -/
theorem rootMultiplicity_charpoly_qmomCompanionMatrix {N : ℕ} {ω μ : Fin N → ℝ}
    (hω : ∀ j : Fin N, ω j ≠ 0) (hμ : StrictMono μ) (l : Fin N) :
    rootMultiplicity (μ l) (qmomCompanionMatrix (qmomFluxLastRow ω μ)).charpoly = 2 := by
  rw [charpoly_qmomCompanionMatrix_flux hω hμ, ← mul_prod_erase _ _ (mem_univ l)]
  let Q : ℝ[X] := ∏ j ∈ univ.erase l, (X - C (μ j)) ^ 2
  have hQeval : Q.eval (μ l) ≠ 0 := by
    simp only [Q, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    exact prod_ne_zero_iff.mpr fun j hj ↦
      pow_ne_zero 2 (sub_ne_zero.mpr (hμ.injective.ne (mem_erase.mp hj).1.symm))
  have hLne := ((Polynomial.monic_X_sub_C (μ l)).pow 2).ne_zero
  rw [Polynomial.rootMultiplicity_mul
      (mul_ne_zero hLne (fun h ↦ hQeval (by rw [show Q = 0 from h, Polynomial.eval_zero]))),
    Polynomial.rootMultiplicity_X_sub_C_pow, Polynomial.rootMultiplicity_eq_zero hQeval, add_zero]
/-- `qmomRightEigvec μ l` is nonzero. -/
theorem qmomRightEigvec_ne_zero {N : ℕ} {μ : Fin N → ℝ} (l : Fin N) : qmomRightEigvec μ l ≠ 0 :=
  fun h ↦ by have h0 := congrFun h ⟨0, by have := l.isLt; omega⟩; simp at h0
/-- Right eigenvector identity for `qmomCompanionMatrix a`. -/
theorem qmomCompanionMatrix_mulVec_rightEigvec {N : ℕ} {a : Fin (2 * N) → ℝ} {lam : ℝ}
    (hroot : (X ^ (2 * N) - coeffToPoly a).IsRoot lam) : qmomCompanionMatrix a *ᵥ
      qmomVandermondeVec (2 * N) lam = lam • qmomVandermondeVec (2 * N) lam := by
  have hsum : lam ^ (2 * N) = ∑ j : Fin (2 * N), a j * lam ^ j.1 := by
    simpa [IsRoot, sub_eq_zero] using hroot
  ext i; rw [Matrix.mulVec, dotProduct]; by_cases hi : i.1 + 1 < 2 * N
  · simp_rw [qmomCompanionMatrix_row_lt a hi]; rw [sum_eq_single ⟨i.1 + 1, hi⟩]
    · simp [pow_succ']
    · intro j _ hj; have hne : j.1 ≠ i.1 + 1 := fun h ↦ hj (Fin.ext h); simp [hne]
    · intro hmem; exact absurd (mem_univ _) hmem
  · simp_rw [qmomCompanionMatrix_last a hi]; have h2N : i.1 + 1 = 2 * N := by omega
    simp only [qmomVandermondeVec_apply, Pi.smul_apply, smul_eq_mul]
    calc ∑ j : Fin (2 * N), a j * lam ^ j.1 = lam ^ (2 * N) := hsum.symm
      _ = lam * lam ^ i.1 := by rw [← pow_succ', h2N]
/-- The eigenspace `ker (qmomCompanionMatrix a - lam I)` is spanned by `qmomVandermondeVec`. -/
theorem ker_qmomCompanionMatrix_sub_smul_eq_span {N : ℕ} (hN : 1 ≤ N) {a : Fin (2 * N) → ℝ}
    {lam : ℝ} (hroot : (X ^ (2 * N) - coeffToPoly a).IsRoot lam) :
    LinearMap.ker (qmomCompanionMatrix a -
        lam • (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)).toLin' =
      Submodule.span ℝ {qmomVandermondeVec (2 * N) lam} := by
  apply le_antisymm
  · intro v hv; rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at hv
    have hvcoord : ∀ k : ℕ, ∀ hk : k < 2 * N, v ⟨k, hk⟩ = v ⟨0, by omega⟩ * lam ^ k := by
      intro k; induction k with
      | zero => intro hk; simp
      | succ m ih =>
          intro hm; have hrow := congrFun hv ⟨m, by omega⟩
          have hlt : (⟨m, by omega⟩ : Fin (2 * N)).1 + 1 < 2 * N := hm
          rw [Matrix.mulVec, dotProduct] at hrow; simp_rw [qmomCompanionMatrix_row_lt a hlt] at hrow
          rw [sum_eq_single ⟨m + 1, hm⟩] at hrow
          · simp only [↓reduceIte, one_mul, Pi.smul_apply, smul_eq_mul] at hrow
            rw [hrow, ih (by omega), pow_succ']; ring
          · intro j _ hj; have hne : j.1 ≠ m + 1 := fun h ↦ hj (Fin.ext h); simp [hne]
          · intro hmem; exact absurd (mem_univ _) hmem
    rw [show v = v ⟨0, by omega⟩ • qmomVandermondeVec (2 * N) lam from
      funext fun r ↦ by simp [hvcoord r.1 r.isLt]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.toLin'_apply,
      Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      qmomCompanionMatrix_mulVec_rightEigvec hroot, sub_self]
/-- Every eigenvalue `μ l` of `qmomCompanionMatrix (qmomFluxLastRow ω μ)` has geometric mult `1`. -/
theorem finrank_ker_qmomCompanionMatrix_sub_smul {N : ℕ} {ω μ : Fin N → ℝ}
    (hω : ∀ j : Fin N, ω j ≠ 0) (hμ : StrictMono μ) (l : Fin N) :
    Module.finrank ℝ (LinearMap.ker (qmomCompanionMatrix (qmomFluxLastRow ω μ) -
      μ l • (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)).toLin') = 1 := by
  have hroot : (X ^ (2 * N) - coeffToPoly (qmomFluxLastRow ω μ)).IsRoot (μ l) := by
    rw [← charpoly_qmomCompanionMatrix]
    exact (isRoot_charpoly_qmomCompanionMatrix_iff hω hμ (μ l)).mpr ⟨l, rfl⟩
  rw [ker_qmomCompanionMatrix_sub_smul_eq_span (Fin.pos l) hroot]
  exact finrank_span_singleton (qmomRightEigvec_ne_zero l)
/-- **Linear degeneracy (`\label{theorem:weakhyp}`)**: `(∇_q μ_l) · r^l = 0` for all `l`. -/
theorem qmom_linear_degeneracy {N : ℕ} {ω μ : Fin N → ℝ} (hω : ∀ j : Fin N, ω j ≠ 0)
    (hμ : StrictMono μ) (l : Fin N) : ∑ r : Fin (2 * N), momentGrad (fun q ↦ unpackMu
      (qmomMomentLocalInv ω μ q) l) (qmomMomentVec ω μ) r * qmomRightEigvec μ l r = 0 := by
  rw [moment_grad_unpackMu_eq hω hμ l]
  change dotProduct (qmomNodeGradVec ω μ l) (qmomVandermondeVec (2 * N) (μ l)) = 0
  rw [dotProduct_qmomNodeGradVec_vandermonde hω hμ l (μ l), sub_self, zero_div, zero_mul]
/-- **Weak hyperbolicity and linear degeneracy of QMOM (`\label{theorem:weakhyp}`)**:
for `N ≥ 1`, `∀ j, ω j ≠ 0`, `StrictMono μ`, `A` has real eigenvalues `μ_l` (algebraic mult `2`,
geometric mult `1`) and all waves linearly degenerate. -/
theorem qmom_weak_hyperbolicity {N : ℕ} (hN : 1 ≤ N) {ω μ : Fin N → ℝ}
    (hω : ∀ j : Fin N, ω j ≠ 0) (hμ : StrictMono μ) :
    let a := qmomFluxLastRow ω μ; let A := qmomCompanionMatrix a
    (a = (hermiteInterpMatrix μ)⁻¹ *ᵥ rhsHermite μ) ∧
      (A.charpoly = ∏ j : Fin N, (X - C (μ j)) ^ 2) ∧
      (∀ v : ℝ, A.charpoly.IsRoot v ↔ ∃ j : Fin N, v = μ j) ∧
      (∀ l : Fin N, rootMultiplicity (μ l) A.charpoly = 2) ∧
      (∀ l : Fin N, A *ᵥ qmomRightEigvec μ l = μ l • qmomRightEigvec μ l ∧
        Module.finrank ℝ (LinearMap.ker (A - μ l • 1).toLin') = 1) ∧
      (∃ l : Fin N, Module.finrank ℝ (LinearMap.ker (A - μ l • 1).toLin') <
        rootMultiplicity (μ l) A.charpoly) ∧
      (∀ l : Fin N, ∑ r : Fin (2 * N), momentGrad (fun q ↦ unpackMu (qmomMomentLocalInv ω μ q) l)
        (qmomMomentVec ω μ) r * qmomRightEigvec μ l r = 0) := by
  refine ⟨(qmomFluxLastRow_eq_inv_mulVec hω hμ).1, charpoly_qmomCompanionMatrix_flux hω hμ,
    isRoot_charpoly_qmomCompanionMatrix_iff hω hμ,
    rootMultiplicity_charpoly_qmomCompanionMatrix hω hμ, fun l ↦ ⟨?_, ?_⟩, ?_,
    qmom_linear_degeneracy hω hμ⟩
  · refine qmomCompanionMatrix_mulVec_rightEigvec ?_
    rw [← charpoly_qmomCompanionMatrix]
    exact (isRoot_charpoly_qmomCompanionMatrix_iff hω hμ (μ l)).mpr ⟨l, rfl⟩
  · exact finrank_ker_qmomCompanionMatrix_sub_smul hω hμ l
  · refine ⟨⟨0, hN⟩, ?_⟩
    rw [finrank_ker_qmomCompanionMatrix_sub_smul hω hμ ⟨0, hN⟩,
      rootMultiplicity_charpoly_qmomCompanionMatrix hω hμ ⟨0, hN⟩]; omega
/-- **Colliding-abscissa erratum for `\label{theorem:weakhyp}`**: at `N = 2`, `μ = 0`,
characteristic polynomial is `X^4` so `0` has algebraic multiplicity `4 ≠ 2`. -/
theorem counterexample_weakhyp_repeated_root :
    let μ : Fin 2 → ℝ := fun _ ↦ 0
    let a : Fin 4 → ℝ := fun j ↦ (hermiteMonomialInterpPoly μ).coeff j.1
    let A := qmomCompanionMatrix (N := 2) a
    A.charpoly = ∏ j : Fin 2, (X - C (μ j)) ^ 2 ∧
      rootMultiplicity (μ 0) A.charpoly = 4 ∧ rootMultiplicity (μ 0) A.charpoly ≠ 2 := by
  dsimp only
  have hchar : (qmomCompanionMatrix (N := 2)
      (fun j : Fin 4 ↦ (hermiteMonomialInterpPoly (fun _ : Fin 2 ↦ (0 : ℝ))).coeff j.1)).charpoly =
      ∏ j : Fin 2, (X - C ((fun _ : Fin 2 ↦ (0 : ℝ)) j)) ^ 2 := by
    rw [charpoly_qmomCompanionMatrix,
      coeffToPoly_coeff_eq_self (degree_hermiteMonomialInterpPoly_lt (fun _ : Fin 2 ↦ (0 : ℝ))),
      hermiteMonomialInterpPoly_def, sub_sub_cancel]
  have hchar4 : (qmomCompanionMatrix (N := 2)
      (fun j : Fin 4 ↦ (hermiteMonomialInterpPoly (fun _ : Fin 2 ↦ (0 : ℝ))).coeff j.1)).charpoly =
      (X - C (0 : ℝ)) ^ 4 := by rw [hchar, Fin.prod_univ_two]; ring
  refine ⟨hchar, ?_, ?_⟩ <;> rw [hchar4, Polynomial.rootMultiplicity_X_sub_C_pow]; omega
/-- **Joint non-vacuity witness**: `(qmomTwoWeights, qmomTwoNodes)` satisfies all hypotheses. -/
theorem qmom_weak_hyperbolicity_nonvacuous {ρ u p h : ℝ} (hρ : 0 < ρ) (hp : 0 < p) :
    (1 ≤ (2 : ℕ)) ∧ (∀ j : Fin 2, qmomTwoWeights ρ p h j ≠ 0) ∧
      StrictMono (qmomTwoNodes ρ u p h) :=
  ⟨by omega, fun j ↦ (qmomTwoWeights_pos hρ hp j).ne', strictMono_qmomTwoNodes hρ hp⟩
end WeakHyperbolicity
end Papers.arxiv_2111_03709
