module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krasimir Kanchev, Ognian Kassabov, Velichka
   Milousheva, "Explicit Solving of the System of Natural PDEs of Minimal Lorentz Surfaces in
   $\mathbb R^4_2$", arXiv:2108.00585v1, https://arxiv.org/abs/2108.00585. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2108_00585.CanonicalCoordinates
public import Papers.arxiv_2108_00585.LiouvilleSolver
public import Papers.arxiv_2108_00585.NullCurveWeierstrass

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weierstrass Representations of Minimal Lorentz Surfaces in $\mathbb{R}^4_2$

This module formalizes Section 6 of `arXiv:2108.00585v1` under standard Lean axioms:

1. **Direction-vector and curve-level Gram-minor and $4 \times 4$ determinant identities**:
   evaluates $\langle a_1, a_2 \rangle \langle a_1', a_2' \rangle - \langle a_1, a_2' \rangle
   \langle a_1', a_2 \rangle = 4 (g_1' g_2' (h_1 - h_2)^2 + h_1' h_2' (g_1 - g_2)^2)$ and
   $\det(a_1, a_2, a_1', a_2') = 4 (g_1' g_2' (h_1 - h_2)^2 - h_1' h_2' (g_1 - g_2)^2)$ together
   with the $(f_1 f_2)^2$ and $(f_1 f_2)^3$ curve-level scaling laws along Weierstrass null
   curves (combining with `r42Inner_weierstrassDirVec` from `NullCurveWeierstrass`).
2. **General Weierstrass representation of minimal Lorentz surfaces**: characterizes admissible
   six-tuples `IsWeierstrassSurfaceData`, proves forward extraction and uniqueness, proves the
   local motion-free version via `SO⁺(2,2,ℝ)`, proves converse surface integration, and derives
   the Weierstrass formulas `weierstrassSurfaceK` and `weierstrassSurfaceKappa` for the null-curve
   curvature quotients.
3. **Canonical Weierstrass representation of general-type surfaces**: characterizes admissible
   quadruples `IsCanWeierstrassQuad`, proves forward extraction and uniqueness (including the
   Type I, II, III derivative-sign criteria and local `SO⁺(2,2,ℝ)` version), proves converse
   canonical surface construction realizing either sign of $E$, and establishes the canonical
   metric and curvature identities `canWeierstrassK` and `canWeierstrassKappa` together with
   their `liouvilleFrac` factorization and sign-flip symmetries.
4. **Enneper-type minimal Lorentz surfaces**: constructs `enneperSurface` and the concrete
   Type I, Type II, and Type III examples `enneperSurface1`, `enneperSurface2`, and
   `enneperSurface3`, proving smoothness, minimality, canonical coordinates, $E < 0$, surface
   type, and explicit rational curvature formulas.

## Main declarations

- `Papers.arxiv_2108_00585.gramMinor_weierstrassDirVec`, `det_weierstrassDirVec`,
  `r42Inner_deriv_of_weierstrass`, `gramMinor_deriv_of_weierstrass`,
  `det_deriv_of_weierstrass`
- `Papers.arxiv_2108_00585.IsWeierstrassSurfaceData`,
  `existsUnique_weierstrass_of_minimalSurface`,
  `exists_isSO22Plus_weierstrass_of_minimalSurface_local`,
  `exists_minimalSurface_of_weierstrass`, `weierstrassSurfaceK`, `weierstrassSurfaceKappa`,
  `weierstrassSurfaceK_eq_nullCurve_quot`, `weierstrassSurfaceKappa_eq_nullCurve_quot`
- `Papers.arxiv_2108_00585.IsCanWeierstrassQuad`,
  `existsUnique_canWeierstrass_of_minimalSurface`,
  `exists_isSO22Plus_canWeierstrass_of_minimalSurface_local`,
  `exists_minimalSurface_of_canWeierstrass_natParam`,
  `exists_minimalSurface_of_canWeierstrass`, `canWeierstrassK`, `canWeierstrassKappa`,
  `weierstrassSurfaceK_eq_canWeierstrassK`, `weierstrassSurfaceKappa_eq_canWeierstrassKappa`,
  `canWeierstrassK_eq_liouville`, `canWeierstrassKappa_eq_liouville`,
  `canWeierstrassK_neg_h`, `canWeierstrassKappa_neg_h`,
  `canWeierstrassK_neg_g`, `canWeierstrassKappa_neg_g`
- `Papers.arxiv_2108_00585.enneperSurface`, `enneperSurface1`, `enneperSurface2`,
  `enneperSurface3`, `isMinimalSurfaceOn_enneperSurface1`, `isMinimalSurfaceOn_enneperSurface2`,
  `isMinimalSurfaceOn_enneperSurface3`, `enneperSurface1_curvatures`,
  `enneperSurface2_curvatures`, `enneperSurface3_curvatures`

## Source correspondence

- `main.tex` (`arXiv:2108.00585v1`), §6 (lines 757–925):
  - `(6.1)`–`(6.3)` & ``: `IsWeierstrassSurfaceData`,
    `existsUnique_weierstrass_of_minimalSurface`,
    `exists_isSO22Plus_weierstrass_of_minimalSurface_local`,
    `exists_minimalSurface_of_weierstrass`
  - `(6.4)` (``): `gramMinor_weierstrassDirVec`,
    `det_weierstrassDirVec`, `weierstrassSurfaceK`, `weierstrassSurfaceKappa`,
    `weierstrassSurfaceK_eq_nullCurve_quot`, `weierstrassSurfaceKappa_eq_nullCurve_quot`
  - `(6.5)`–`(6.9)` & ``: `IsCanWeierstrassQuad`,
    `existsUnique_canWeierstrass_of_minimalSurface`,
    `exists_minimalSurface_of_canWeierstrass_natParam`,
    `exists_minimalSurface_of_canWeierstrass`,
    `canWeierstrassK`, `canWeierstrassKappa`
  - `(6.10)` & ``–``:
    `enneperSurface`, `enneperSurface1`, `enneperSurface2`, `enneperSurface3`

## Formalization Notes

See `README.md#formalization-notes` for the Proposition 6.2 converse sign-ordering erratum
(formalized as `prop6_2_converse_counterexample` in `WeierstrassCurvatureBridge.lean`).
-/

@[expose] public section

open Filter Set
open scoped BigOperators ContDiff Matrix Topology

namespace Papers.arxiv_2108_00585

/-! ### 1. Direction-Vector Gram-Minor, Determinant, and Scaling Identities -/

section AlgebraicAndCurveScaling

private lemma det_fin_four_rows (r₀ r₁ r₂ r₃ : Fin 4 → ℝ) :
    Matrix.det ![r₀, r₁, r₂, r₃] =
      r₀ 0 * (r₁ 1 * (r₂ 2 * r₃ 3 - r₂ 3 * r₃ 2) - r₁ 2 * (r₂ 1 * r₃ 3 - r₂ 3 * r₃ 1) +
        r₁ 3 * (r₂ 1 * r₃ 2 - r₂ 2 * r₃ 1)) -
      r₀ 1 * (r₁ 0 * (r₂ 2 * r₃ 3 - r₂ 3 * r₃ 2) - r₁ 2 * (r₂ 0 * r₃ 3 - r₂ 3 * r₃ 0) +
        r₁ 3 * (r₂ 0 * r₃ 2 - r₂ 2 * r₃ 0)) +
      r₀ 2 * (r₁ 0 * (r₂ 1 * r₃ 3 - r₂ 3 * r₃ 1) - r₁ 1 * (r₂ 0 * r₃ 3 - r₂ 3 * r₃ 0) +
        r₁ 3 * (r₂ 0 * r₃ 1 - r₂ 1 * r₃ 0)) -
      r₀ 3 * (r₁ 0 * (r₂ 1 * r₃ 2 - r₂ 2 * r₃ 1) - r₁ 1 * (r₂ 0 * r₃ 2 - r₂ 2 * r₃ 0) +
        r₁ 2 * (r₂ 0 * r₃ 1 - r₂ 1 * r₃ 0)) := by
  change Matrix.det (Matrix.of ![r₀, r₁, r₂, r₃]) = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove]
  ring

/-- Gram-minor identity for Weierstrass direction vectors and their formal derivatives:
`⟨a₁, a₂⟩ ⟨a₁', a₂'⟩ - ⟨a₁, a₂'⟩ ⟨a₁', a₂⟩ = 4 (g₁' g₂' (h₁ - h₂)² + h₁' h₂' (g₁ - g₂)²)`. -/
theorem gramMinor_weierstrassDirVec (g₁ h₁ g₁' h₁' g₂ h₂ g₂' h₂' : ℝ) :
    r42Inner (weierstrassDirVec g₁ h₁) (weierstrassDirVec g₂ h₂) *
        r42Inner (weierstrassDirVecDeriv g₁ h₁ g₁' h₁') (weierstrassDirVecDeriv g₂ h₂ g₂' h₂') -
      r42Inner (weierstrassDirVec g₁ h₁) (weierstrassDirVecDeriv g₂ h₂ g₂' h₂') *
        r42Inner (weierstrassDirVecDeriv g₁ h₁ g₁' h₁') (weierstrassDirVec g₂ h₂) =
      4 * (g₁' * g₂' * (h₁ - h₂) ^ 2 + h₁' * h₂' * (g₁ - g₂) ^ 2) := by
  simp only [r42Inner_apply, weierstrassDirVec_zero, weierstrassDirVec_one,
    weierstrassDirVec_two, weierstrassDirVec_three, weierstrassDirVecDeriv_zero,
    weierstrassDirVecDeriv_one, weierstrassDirVecDeriv_two, weierstrassDirVecDeriv_three]
  ring

/-- Determinant identity for Weierstrass direction vectors and their formal derivatives:
`det(a₁, a₂, a₁', a₂') = 4 (g₁' g₂' (h₁ - h₂)² - h₁' h₂' (g₁ - g₂)²)`. -/
theorem det_weierstrassDirVec (g₁ h₁ g₁' h₁' g₂ h₂ g₂' h₂' : ℝ) :
    Matrix.det ![weierstrassDirVec g₁ h₁, weierstrassDirVec g₂ h₂,
        weierstrassDirVecDeriv g₁ h₁ g₁' h₁', weierstrassDirVecDeriv g₂ h₂ g₂' h₂'] =
      4 * (g₁' * g₂' * (h₁ - h₂) ^ 2 - h₁' * h₂' * (g₁ - g₂) ^ 2) := by
  rw [det_fin_four_rows]
  simp only [weierstrassDirVec_zero, weierstrassDirVec_one, weierstrassDirVec_two,
    weierstrassDirVec_three, weierstrassDirVecDeriv_zero, weierstrassDirVecDeriv_one,
    weierstrassDirVecDeriv_two, weierstrassDirVecDeriv_three]
  ring

/-- Inner product `⟨α₁'(t₁), α₂'(t₂)⟩ = -2 f₁(t₁) f₂(t₂) (g₁(t₁) - g₂(t₂)) (h₁(t₁) - h₂(t₂))`
for two curves in Weierstrass form. -/
theorem r42Inner_deriv_of_weierstrass {α₁ α₂ : ℝ → Fin 4 → ℝ} {f₁ g₁ h₁ f₂ g₂ h₂ : ℝ → ℝ}
    {t₁ t₂ : ℝ}
    (hrep₁ : deriv α₁ t₁ = weierstrassNullDeriv (f₁ t₁) (g₁ t₁) (h₁ t₁))
    (hrep₂ : deriv α₂ t₂ = weierstrassNullDeriv (f₂ t₂) (g₂ t₂) (h₂ t₂)) :
    r42Inner (deriv α₁ t₁) (deriv α₂ t₂) =
      -2 * f₁ t₁ * f₂ t₂ * (g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂) := by
  rw [hrep₁, hrep₂, r42Inner_weierstrassNullDeriv]

/-- Cube of `⟨α₁'(t₁), α₂'(t₂)⟩` along two Weierstrass curves:
`⟨α₁', α₂'⟩³ = (f₁ f₂)³ ⟨a₁, a₂⟩³`. -/
theorem cube_r42Inner_deriv_of_weierstrass {α₁ α₂ : ℝ → Fin 4 → ℝ} {f₁ g₁ h₁ f₂ g₂ h₂ : ℝ → ℝ}
    {t₁ t₂ : ℝ}
    (hrep₁ : deriv α₁ t₁ = weierstrassNullDeriv (f₁ t₁) (g₁ t₁) (h₁ t₁))
    (hrep₂ : deriv α₂ t₂ = weierstrassNullDeriv (f₂ t₂) (g₂ t₂) (h₂ t₂)) :
    r42Inner (deriv α₁ t₁) (deriv α₂ t₂) ^ 3 =
      (f₁ t₁ * f₂ t₂) ^ 3 *
        r42Inner (weierstrassDirVec (g₁ t₁) (h₁ t₁)) (weierstrassDirVec (g₂ t₂) (h₂ t₂)) ^ 3 := by
  rw [hrep₁, hrep₂, weierstrassNullDeriv_def, weierstrassNullDeriv_def,
    r42Inner_smul_left, r42Inner_smul_right]
  ring

/-- Curve-level Gram-minor identity along smooth Weierstrass curves:
`⟨α₁', α₂'⟩ ⟨α₁'', α₂''⟩ - ⟨α₁', α₂''⟩ ⟨α₁'', α₂'⟩ =
  4 (f₁ f₂)² (g₁' g₂' (h₁ - h₂)² + h₁' h₂' (g₁ - g₂)²)`. -/
theorem gramMinor_deriv_of_weierstrass {α₁ α₂ : ℝ → Fin 4 → ℝ} {f₁ g₁ h₁ f₂ g₂ h₂ : ℝ → ℝ}
    {t₁ t₂ : ℝ}
    (hrep₁ : ∀ᶠ s in 𝓝 t₁, deriv α₁ s = weierstrassNullDeriv (f₁ s) (g₁ s) (h₁ s))
    (hrep₂ : ∀ᶠ s in 𝓝 t₂, deriv α₂ s = weierstrassNullDeriv (f₂ s) (g₂ s) (h₂ s))
    (hf₁ : DifferentiableAt ℝ f₁ t₁) (hg₁ : DifferentiableAt ℝ g₁ t₁)
    (hh₁ : DifferentiableAt ℝ h₁ t₁) (hf₂ : DifferentiableAt ℝ f₂ t₂)
    (hg₂ : DifferentiableAt ℝ g₂ t₂) (hh₂ : DifferentiableAt ℝ h₂ t₂) :
    r42Inner (deriv α₁ t₁) (deriv α₂ t₂) *
        r42Inner (deriv (deriv α₁) t₁) (deriv (deriv α₂) t₂) -
      r42Inner (deriv α₁ t₁) (deriv (deriv α₂) t₂) *
        r42Inner (deriv (deriv α₁) t₁) (deriv α₂ t₂) =
      4 * (f₁ t₁ * f₂ t₂) ^ 2 *
        (deriv g₁ t₁ * deriv g₂ t₂ * (h₁ t₁ - h₂ t₂) ^ 2 +
          deriv h₁ t₁ * deriv h₂ t₂ * (g₁ t₁ - g₂ t₂) ^ 2) := by
  rw [hrep₁.self_of_nhds, hrep₂.self_of_nhds,
    second_deriv_weierstrassNullDeriv hrep₁ hf₁ hg₁ hh₁,
    second_deriv_weierstrassNullDeriv hrep₂ hf₂ hg₂ hh₂,
    weierstrassNullDeriv_def, weierstrassNullDeriv_def]
  simp only [r42Inner_add_left, r42Inner_add_right, r42Inner_smul_left, r42Inner_smul_right]
  have hgram := gramMinor_weierstrassDirVec (g₁ t₁) (h₁ t₁) (deriv g₁ t₁) (deriv h₁ t₁)
    (g₂ t₂) (h₂ t₂) (deriv g₂ t₂) (deriv h₂ t₂)
  linear_combination (f₁ t₁ * f₂ t₂) ^ 2 * hgram

/-- Curve-level $4 \times 4$ determinant identity along smooth Weierstrass curves:
`det(α₁', α₂', α₁'', α₂'') = 4 (f₁ f₂)² (g₁' g₂' (h₁ - h₂)² - h₁' h₂' (g₁ - g₂)²)`. -/
theorem det_deriv_of_weierstrass {α₁ α₂ : ℝ → Fin 4 → ℝ} {f₁ g₁ h₁ f₂ g₂ h₂ : ℝ → ℝ}
    {t₁ t₂ : ℝ}
    (hrep₁ : ∀ᶠ s in 𝓝 t₁, deriv α₁ s = weierstrassNullDeriv (f₁ s) (g₁ s) (h₁ s))
    (hrep₂ : ∀ᶠ s in 𝓝 t₂, deriv α₂ s = weierstrassNullDeriv (f₂ s) (g₂ s) (h₂ s))
    (hf₁ : DifferentiableAt ℝ f₁ t₁) (hg₁ : DifferentiableAt ℝ g₁ t₁)
    (hh₁ : DifferentiableAt ℝ h₁ t₁) (hf₂ : DifferentiableAt ℝ f₂ t₂)
    (hg₂ : DifferentiableAt ℝ g₂ t₂) (hh₂ : DifferentiableAt ℝ h₂ t₂) :
    Matrix.det ![deriv α₁ t₁, deriv α₂ t₂, deriv (deriv α₁) t₁, deriv (deriv α₂) t₂] =
      4 * (f₁ t₁ * f₂ t₂) ^ 2 *
        (deriv g₁ t₁ * deriv g₂ t₂ * (h₁ t₁ - h₂ t₂) ^ 2 -
          deriv h₁ t₁ * deriv h₂ t₂ * (g₁ t₁ - g₂ t₂) ^ 2) := by
  rw [hrep₁.self_of_nhds, hrep₂.self_of_nhds,
    second_deriv_weierstrassNullDeriv hrep₁ hf₁ hg₁ hh₁,
    second_deriv_weierstrassNullDeriv hrep₂ hf₂ hg₂ hh₂,
    weierstrassNullDeriv_def, weierstrassNullDeriv_def, det_fin_four_rows]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, weierstrassDirVec_zero,
    weierstrassDirVec_one, weierstrassDirVec_two, weierstrassDirVec_three,
    weierstrassDirVecDeriv_zero, weierstrassDirVecDeriv_one, weierstrassDirVecDeriv_two,
    weierstrassDirVecDeriv_three]
  ring

end AlgebraicAndCurveScaling

/-! ### 2. General Weierstrass Representation of Minimal Lorentz Surfaces -/

section GeneralWeierstrassRepresentation

/-- Admissibility conditions for the six smooth real functions `(f₁, g₁, h₁, f₂, g₂, h₂)` on
`I₁, I₂` in the general surface Weierstrass representation: smoothness, `f₁ ≠ 0`, `f₂ ≠ 0`,
`g₁(t₁) ≠ g₂(t₂)`, and `h₁(t₁) ≠ h₂(t₂)`. -/
def IsWeierstrassSurfaceData (f₁ g₁ h₁ f₂ g₂ h₂ : ℝ → ℝ) (I₁ I₂ : Set ℝ) : Prop :=
  ContDiffOn ℝ ∞ f₁ I₁ ∧ ContDiffOn ℝ ∞ g₁ I₁ ∧ ContDiffOn ℝ ∞ h₁ I₁ ∧
    ContDiffOn ℝ ∞ f₂ I₂ ∧ ContDiffOn ℝ ∞ g₂ I₂ ∧ ContDiffOn ℝ ∞ h₂ I₂ ∧
    (∀ t₁ ∈ I₁, f₁ t₁ ≠ 0) ∧ (∀ t₂ ∈ I₂, f₂ t₂ ≠ 0) ∧
    (∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, g₁ t₁ ≠ g₂ t₂ ∧ h₁ t₁ ≠ h₂ t₂)

theorem isWeierstrassSurfaceData_def (f₁ g₁ h₁ f₂ g₂ h₂ : ℝ → ℝ) (I₁ I₂ : Set ℝ) :
    IsWeierstrassSurfaceData f₁ g₁ h₁ f₂ g₂ h₂ I₁ I₂ =
      (ContDiffOn ℝ ∞ f₁ I₁ ∧ ContDiffOn ℝ ∞ g₁ I₁ ∧ ContDiffOn ℝ ∞ h₁ I₁ ∧
        ContDiffOn ℝ ∞ f₂ I₂ ∧ ContDiffOn ℝ ∞ g₂ I₂ ∧ ContDiffOn ℝ ∞ h₂ I₂ ∧
        (∀ t₁ ∈ I₁, f₁ t₁ ≠ 0) ∧ (∀ t₂ ∈ I₂, f₂ t₂ ≠ 0) ∧
        (∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, g₁ t₁ ≠ g₂ t₂ ∧ h₁ t₁ ≠ h₂ t₂)) := rfl

@[simp, grind =] theorem isWeierstrassSurfaceData_iff
    (f₁ g₁ h₁ f₂ g₂ h₂ : ℝ → ℝ) (I₁ I₂ : Set ℝ) :
    IsWeierstrassSurfaceData f₁ g₁ h₁ f₂ g₂ h₂ I₁ I₂ ↔
      ContDiffOn ℝ ∞ f₁ I₁ ∧ ContDiffOn ℝ ∞ g₁ I₁ ∧ ContDiffOn ℝ ∞ h₁ I₁ ∧
        ContDiffOn ℝ ∞ f₂ I₂ ∧ ContDiffOn ℝ ∞ g₂ I₂ ∧ ContDiffOn ℝ ∞ h₂ I₂ ∧
        (∀ t₁ ∈ I₁, f₁ t₁ ≠ 0) ∧ (∀ t₂ ∈ I₂, f₂ t₂ ≠ 0) ∧
        (∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, g₁ t₁ ≠ g₂ t₂ ∧ h₁ t₁ ≠ h₂ t₂) := Iff.rfl

/-- First fundamental form coefficient `E = -f₁ f₂ (g₁ - g₂) (h₁ - h₂)` for `isoSplitting α₁ α₂`
when `α₁, α₂` have Weierstrass tangents. -/
theorem coeffE_isoSplitting_of_weierstrass {α₁ α₂ : ℝ → Fin 4 → ℝ} {f₁ g₁ h₁ f₂ g₂ h₂ : ℝ → ℝ}
    {p : ℝ × ℝ}
    (hd₁ : DifferentiableAt ℝ α₁ (p.1 + p.2)) (hd₂ : DifferentiableAt ℝ α₂ (p.1 - p.2))
    (hrep₁ : deriv α₁ (p.1 + p.2) =
      weierstrassNullDeriv (f₁ (p.1 + p.2)) (g₁ (p.1 + p.2)) (h₁ (p.1 + p.2)))
    (hrep₂ : deriv α₂ (p.1 - p.2) =
      weierstrassNullDeriv (f₂ (p.1 - p.2)) (g₂ (p.1 - p.2)) (h₂ (p.1 - p.2))) :
    coeffE (isoSplitting α₁ α₂) p =
      -f₁ (p.1 + p.2) * f₂ (p.1 - p.2) *
        (g₁ (p.1 + p.2) - g₂ (p.1 - p.2)) * (h₁ (p.1 + p.2) - h₂ (p.1 - p.2)) := by
  have hn₁ : r42Quad (deriv α₁ (p.1 + p.2)) = 0 := by
    rw [hrep₁]; exact r42Quad_weierstrassNullDeriv _ _ _
  have hn₂ : r42Quad (deriv α₂ (p.1 - p.2)) = 0 := by
    rw [hrep₂]; exact r42Quad_weierstrassNullDeriv _ _ _
  rcases p with ⟨u, v⟩
  rw [coeffE_isoSplitting_of_null hd₁ hd₂ hn₁ hn₂, r42Inner_deriv_of_weierstrass hrep₁ hrep₂]
  ring

private lemma isMinimalSurfaceOn_congr {x y : ℝ × ℝ → Fin 4 → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hxy : Set.EqOn x y D) (hmin : IsMinimalSurfaceOn x D) :
    IsMinimalSurfaceOn y D := by
  refine ⟨⟨hD, hmin.1.2.1.congr hxy.symm, fun p hp ↦ ?_⟩, fun p hp ↦ ?_⟩
  · simp only [isIsothermalAt_def, coeffE_def, coeffF_def, coeffG_def,
      ← partialU_congr hD hxy hp, ← partialV_congr hD hxy hp]
    exact hmin.1.2.2 p hp
  · rw [← hypLaplacian_congr hD hxy hp]
    exact hmin.2 p hp

/-- Forward direction and uniqueness of the surface Weierstrass representation: if `α₁, α₂` are
smooth curves on nonempty open sets `I₁, I₂` whose isotropic splitting `isoSplitting α₁ α₂` is a
minimal Lorentz surface on `isotropDiamond I₁ I₂` and whose tangents satisfy `ξ₀ - ξ₁ ≠ 0`, then
there exist unique functions `(f₁, g₁, h₁, f₂, g₂, h₂)` satisfying `IsWeierstrassSurfaceData`,
the Weierstrass derivative equations, and `E = -f₁ f₂ (g₁ - g₂) (h₁ - h₂)`. -/
theorem existsUnique_weierstrass_of_minimalSurface {I₁ I₂ : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hI₁ne : I₁.Nonempty) (hI₂ne : I₂.Nonempty)
    {α₁ α₂ : ℝ → Fin 4 → ℝ} (hα₁ : ContDiffOn ℝ ∞ α₁ I₁) (hα₂ : ContDiffOn ℝ ∞ α₂ I₂)
    (hmin : IsMinimalSurfaceOn (isoSplitting α₁ α₂) (isotropDiamond I₁ I₂))
    (hξ₁ : ∀ t₁ ∈ I₁, deriv α₁ t₁ 0 - deriv α₁ t₁ 1 ≠ 0)
    (hξ₂ : ∀ t₂ ∈ I₂, deriv α₂ t₂ 0 - deriv α₂ t₂ 1 ≠ 0) :
    ∃ f₁ g₁ h₁ f₂ g₂ h₂ : ℝ → ℝ,
      IsWeierstrassSurfaceData f₁ g₁ h₁ f₂ g₂ h₂ I₁ I₂ ∧
      (∀ t₁ ∈ I₁, deriv α₁ t₁ = weierstrassNullDeriv (f₁ t₁) (g₁ t₁) (h₁ t₁)) ∧
      (∀ t₂ ∈ I₂, deriv α₂ t₂ = weierstrassNullDeriv (f₂ t₂) (g₂ t₂) (h₂ t₂)) ∧
      (∀ p ∈ isotropDiamond I₁ I₂,
        coeffE (isoSplitting α₁ α₂) p =
          -f₁ (p.1 + p.2) * f₂ (p.1 - p.2) *
            (g₁ (p.1 + p.2) - g₂ (p.1 - p.2)) * (h₁ (p.1 + p.2) - h₂ (p.1 - p.2))) ∧
      (∀ f₁' g₁' h₁' f₂' g₂' h₂' : ℝ → ℝ,
        (∀ t₁ ∈ I₁, deriv α₁ t₁ = weierstrassNullDeriv (f₁' t₁) (g₁' t₁) (h₁' t₁)) →
        (∀ t₂ ∈ I₂, deriv α₂ t₂ = weierstrassNullDeriv (f₂' t₂) (g₂' t₂) (h₂' t₂)) →
        (∀ t₁ ∈ I₁, f₁' t₁ = f₁ t₁ ∧ g₁' t₁ = g₁ t₁ ∧ h₁' t₁ = h₁ t₁) ∧
          (∀ t₂ ∈ I₂, f₂' t₂ = f₂ t₂ ∧ g₂' t₂ = g₂ t₂ ∧ h₂' t₂ = h₂ t₂)) := by
  obtain ⟨hn₁, hn₂, hinn⟩ := (isMinimalSurfaceOn_isoSplitting_iff hI₁ hI₂ hI₁ne hI₂ne
    (hα₁.of_le (by simp)) (hα₂.of_le (by simp))).mp hmin
  obtain ⟨hf₁, hg₁, hh₁, hf₁_ne, hrep₁, huniq₁⟩ :=
    existsUnique_weierstrass_of_nullCurve hI₁ hα₁ (fun t ht ↦ (hn₁.2.2 t ht).1) hξ₁
  obtain ⟨hf₂, hg₂, hh₂, hf₂_ne, hrep₂, huniq₂⟩ :=
    existsUnique_weierstrass_of_nullCurve hI₂ hα₂ (fun t ht ↦ (hn₂.2.2 t ht).1) hξ₂
  let f₁ := fun t ↦ weierstrassF (deriv α₁ t)
  let g₁ := fun t ↦ weierstrassG (deriv α₁ t)
  let h₁ := fun t ↦ weierstrassH (deriv α₁ t)
  let f₂ := fun t ↦ weierstrassF (deriv α₂ t)
  let g₂ := fun t ↦ weierstrassG (deriv α₂ t)
  let h₂ := fun t ↦ weierstrassH (deriv α₂ t)
  have hsep : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, g₁ t₁ ≠ g₂ t₂ ∧ h₁ t₁ ≠ h₂ t₂ := by
    intro t₁ ht₁ t₂ ht₂
    have hne := hinn t₁ ht₁ t₂ ht₂
    rw [hrep₁ t₁ ht₁, hrep₂ t₂ ht₂, r42Inner_weierstrassNullDeriv] at hne
    dsimp only at hne
    refine ⟨fun hg ↦ hne (by dsimp only [g₁, g₂] at hg; rw [hg]; ring),
      fun hh ↦ hne (by dsimp only [h₁, h₂] at hh; rw [hh]; ring)⟩
  refine ⟨f₁, g₁, h₁, f₂, g₂, h₂,
    ⟨hf₁, hg₁, hh₁, hf₂, hg₂, hh₂, hf₁_ne, hf₂_ne, hsep⟩, hrep₁, hrep₂, ?_, ?_⟩
  · intro p hp
    have hd₁ : DifferentiableAt ℝ α₁ (p.1 + p.2) :=
      (hα₁.differentiableOn (by simp)).differentiableAt (hI₁.mem_nhds hp.1)
    have hd₂ : DifferentiableAt ℝ α₂ (p.1 - p.2) :=
      (hα₂.differentiableOn (by simp)).differentiableAt (hI₂.mem_nhds hp.2)
    exact coeffE_isoSplitting_of_weierstrass (f₁ := f₁) (g₁ := g₁) (h₁ := h₁)
      (f₂ := f₂) (g₂ := g₂) (h₂ := h₂) hd₁ hd₂ (hrep₁ _ hp.1) (hrep₂ _ hp.2)
  · intro f₁' g₁' h₁' f₂' g₂' h₂' hr₁ hr₂
    exact ⟨huniq₁ f₁' g₁' h₁' hr₁, huniq₂ f₂' g₂' h₂' hr₂⟩

/-- Motion-free local forward surface Weierstrass representation: around any point `p₀ ∈ D` of ANY
smooth minimal Lorentz surface `x` in isothermal coordinates on an open set `D`, there exist a
proper orthochronous motion `A ∈ SO⁺(2,2,ℝ)`, open intervals `I₁, I₂` with
`p₀ ∈ isotropDiamond I₁ I₂ ⊆ D`, smooth null curves `α₁, α₂` splitting `A *ᵥ x`, and admissible
Weierstrass functions `(f₁, g₁, h₁, f₂, g₂, h₂)`. -/
theorem exists_isSO22Plus_weierstrass_of_minimalSurface_local {D : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ}
    {x : ℝ × ℝ → Fin 4 → ℝ} (hD : IsOpen D) (hp₀ : p₀ ∈ D) (hx : ContDiffOn ℝ ∞ x D)
    (hmin : IsMinimalSurfaceOn x D) :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (I₁ I₂ : Set ℝ) (α₁ α₂ : ℝ → Fin 4 → ℝ)
      (f₁ g₁ h₁ f₂ g₂ h₂ : ℝ → ℝ),
      IsSO22Plus A ∧ IsOpen I₁ ∧ IsPreconnected I₁ ∧ IsOpen I₂ ∧ IsPreconnected I₂ ∧
      p₀ ∈ isotropDiamond I₁ I₂ ∧ isotropDiamond I₁ I₂ ⊆ D ∧
      ContDiffOn ℝ ∞ α₁ I₁ ∧ ContDiffOn ℝ ∞ α₂ I₂ ∧
      IsNullCurveOn α₁ I₁ ∧ IsNullCurveOn α₂ I₂ ∧
      Set.EqOn (fun p ↦ A *ᵥ x p) (isoSplitting α₁ α₂) (isotropDiamond I₁ I₂) ∧
      IsWeierstrassSurfaceData f₁ g₁ h₁ f₂ g₂ h₂ I₁ I₂ ∧
      (∀ t₁ ∈ I₁, deriv α₁ t₁ = weierstrassNullDeriv (f₁ t₁) (g₁ t₁) (h₁ t₁)) ∧
      (∀ t₂ ∈ I₂, deriv α₂ t₂ = weierstrassNullDeriv (f₂ t₂) (g₂ t₂) (h₂ t₂)) ∧
      (∀ p ∈ isotropDiamond I₁ I₂,
        coeffE (isoSplitting α₁ α₂) p =
          -f₁ (p.1 + p.2) * f₂ (p.1 - p.2) *
            (g₁ (p.1 + p.2) - g₂ (p.1 - p.2)) * (h₁ (p.1 + p.2) - h₂ (p.1 - p.2))) := by
  obtain ⟨δ, hδ, hsub, β₁, β₂, hβ₁, hβ₂, hsplit⟩ :=
    exists_isoSplitting_local hD hp₀ (by simp) hx hmin.2
  let J₁ := Set.Ioo (p₀.1 + p₀.2 - δ) (p₀.1 + p₀.2 + δ)
  let J₂ := Set.Ioo (p₀.1 - p₀.2 - δ) (p₀.1 - p₀.2 + δ)
  have ht₁₀ : p₀.1 + p₀.2 ∈ J₁ := ⟨by linarith, by linarith⟩
  have ht₂₀ : p₀.1 - p₀.2 ∈ J₂ := ⟨by linarith, by linarith⟩
  have hmin_J : IsMinimalSurfaceOn (isoSplitting β₁ β₂) (isotropDiamond J₁ J₂) :=
    isMinimalSurfaceOn_congr (isOpen_isotropDiamond isOpen_Ioo isOpen_Ioo) hsplit
      ⟨⟨isOpen_isotropDiamond isOpen_Ioo isOpen_Ioo, hmin.1.2.1.mono hsub,
        fun p hp ↦ hmin.1.2.2 p (hsub hp)⟩, fun p hp ↦ hmin.2 p (hsub hp)⟩
  obtain ⟨hnβ₁, hnβ₂, _⟩ := (isMinimalSurfaceOn_isoSplitting_iff isOpen_Ioo isOpen_Ioo
    ⟨_, ht₁₀⟩ ⟨_, ht₂₀⟩ (hβ₁.of_le (by simp)) (hβ₂.of_le (by simp))).mp hmin_J
  obtain ⟨A, I₁, I₂, hA, hI₁, hI₁c, ht₁I, hI₁_sub, hI₂, hI₂c, ht₂I, hI₂_sub, hξ₁, hξ₂⟩ :=
    exists_isSO22Plus_deriv_sub_ne_zero_pair_nhds isOpen_Ioo isOpen_Ioo ht₁₀ ht₂₀
      (hβ₁.of_le (by simp)) (hβ₂.of_le (by simp)) (hnβ₁.2.2 _ ht₁₀).2 (hnβ₂.2.2 _ ht₂₀).2
  let α₁ : ℝ → Fin 4 → ℝ := fun s ↦ A *ᵥ β₁ s
  let α₂ : ℝ → Fin 4 → ℝ := fun s ↦ A *ᵥ β₂ s
  have hα₁ : ContDiffOn ℝ ∞ α₁ I₁ :=
    A.mulVecLin.toContinuousLinearMap.contDiff.comp_contDiffOn (hβ₁.mono hI₁_sub)
  have hα₂ : ContDiffOn ℝ ∞ α₂ I₂ :=
    A.mulVecLin.toContinuousLinearMap.contDiff.comp_contDiffOn (hβ₂.mono hI₂_sub)
  have hdiam_sub : isotropDiamond I₁ I₂ ⊆ D :=
    fun p hp ↦ hsub ⟨hI₁_sub hp.1, hI₂_sub hp.2⟩
  have heq_on : Set.EqOn (fun p ↦ A *ᵥ x p) (isoSplitting α₁ α₂) (isotropDiamond I₁ I₂) := by
    intro p hp
    dsimp only
    rw [hsplit p ⟨hI₁_sub hp.1, hI₂_sub hp.2⟩, isoSplitting_def, isoSplitting_def,
      Matrix.mulVec_smul, Matrix.mulVec_add]
  have hmin_Ax_D : IsMinimalSurfaceOn (fun p ↦ A *ᵥ x p) D := by
    simpa [r42Affine_def] using isMinimalSurfaceOn_r42Affine hA.1.1 0 hmin
  have hmin_I : IsMinimalSurfaceOn (isoSplitting α₁ α₂) (isotropDiamond I₁ I₂) :=
    isMinimalSurfaceOn_congr (isOpen_isotropDiamond hI₁ hI₂) heq_on
      ⟨⟨isOpen_isotropDiamond hI₁ hI₂, hmin_Ax_D.1.2.1.mono hdiam_sub,
        fun p hp ↦ hmin_Ax_D.1.2.2 p (hdiam_sub hp)⟩,
        fun p hp ↦ hmin_Ax_D.2 p (hdiam_sub hp)⟩
  obtain ⟨hnα₁, hnα₂, _⟩ := (isMinimalSurfaceOn_isoSplitting_iff hI₁ hI₂ ⟨_, ht₁I⟩ ⟨_, ht₂I⟩
    (hα₁.of_le (by simp)) (hα₂.of_le (by simp))).mp hmin_I
  obtain ⟨f₁, g₁, h₁, f₂, g₂, h₂, hdata, hrep₁, hrep₂, hE, _⟩ :=
    existsUnique_weierstrass_of_minimalSurface hI₁ hI₂ ⟨_, ht₁I⟩ ⟨_, ht₂I⟩
      hα₁ hα₂ hmin_I hξ₁ hξ₂
  exact ⟨A, I₁, I₂, α₁, α₂, f₁, g₁, h₁, f₂, g₂, h₂, hA, hI₁, hI₁c, hI₂, hI₂c,
    ⟨ht₁I, ht₂I⟩, hdiam_sub, hα₁, hα₂, hnα₁, hnα₂, heq_on, hdata, hrep₁, hrep₂, hE⟩

/-- Converse surface Weierstrass integration: any admissible six-tuple `(f₁, g₁, h₁, f₂, g₂, h₂)`
satisfying `IsWeierstrassSurfaceData` on nonempty open preconnected intervals `I₁, I₂` integrates
to smooth null curves `α₁, α₂` whose isotropic splitting `isoSplitting α₁ α₂` is a smooth minimal
Lorentz surface on `isotropDiamond I₁ I₂`. -/
theorem exists_minimalSurface_of_weierstrass {I₁ I₂ : Set ℝ}
    (hI₁_open : IsOpen I₁) (hI₁_conn : IsPreconnected I₁) (hI₁_ne : I₁.Nonempty)
    (hI₂_open : IsOpen I₂) (hI₂_conn : IsPreconnected I₂) (hI₂_ne : I₂.Nonempty)
    {f₁ g₁ h₁ f₂ g₂ h₂ : ℝ → ℝ}
    (hdata : IsWeierstrassSurfaceData f₁ g₁ h₁ f₂ g₂ h₂ I₁ I₂) :
    ∃ α₁ α₂ : ℝ → Fin 4 → ℝ,
      ContDiffOn ℝ ∞ α₁ I₁ ∧ ContDiffOn ℝ ∞ α₂ I₂ ∧
      IsNullCurveOn α₁ I₁ ∧ IsNullCurveOn α₂ I₂ ∧
      ContDiffOn ℝ ∞ (isoSplitting α₁ α₂) (isotropDiamond I₁ I₂) ∧
      IsMinimalSurfaceOn (isoSplitting α₁ α₂) (isotropDiamond I₁ I₂) ∧
      (∀ t₁ ∈ I₁, deriv α₁ t₁ = weierstrassNullDeriv (f₁ t₁) (g₁ t₁) (h₁ t₁)) ∧
      (∀ t₂ ∈ I₂, deriv α₂ t₂ = weierstrassNullDeriv (f₂ t₂) (g₂ t₂) (h₂ t₂)) ∧
      (∀ p ∈ isotropDiamond I₁ I₂,
        coeffE (isoSplitting α₁ α₂) p =
          -f₁ (p.1 + p.2) * f₂ (p.1 - p.2) *
            (g₁ (p.1 + p.2) - g₂ (p.1 - p.2)) * (h₁ (p.1 + p.2) - h₂ (p.1 - p.2))) := by
  obtain ⟨t₁₀, ht₁₀⟩ := hI₁_ne
  obtain ⟨t₂₀, ht₂₀⟩ := hI₂_ne
  rcases hdata with ⟨hf₁, hg₁, hh₁, hf₂, hg₂, hh₂, hf₁_ne, hf₂_ne, hsep⟩
  obtain ⟨α₁, hα₁, hnull₁, hrep₁, _⟩ :=
    exists_nullCurve_of_weierstrass hI₁_open hI₁_conn ht₁₀ hf₁ hg₁ hh₁ hf₁_ne
  obtain ⟨α₂, hα₂, hnull₂, hrep₂, _⟩ :=
    exists_nullCurve_of_weierstrass hI₂_open hI₂_conn ht₂₀ hf₂ hg₂ hh₂ hf₂_ne
  have hn₁ : IsNullCurveOn α₁ I₁ := ⟨hI₁_open, hα₁.of_le (by simp), fun t₁ ht₁ ↦
    ⟨hnull₁ t₁ ht₁, by rw [hrep₁ t₁ ht₁, weierstrassNullDeriv_ne_zero_iff]; exact hf₁_ne t₁ ht₁⟩⟩
  have hn₂ : IsNullCurveOn α₂ I₂ := ⟨hI₂_open, hα₂.of_le (by simp), fun t₂ ht₂ ↦
    ⟨hnull₂ t₂ ht₂, by rw [hrep₂ t₂ ht₂, weierstrassNullDeriv_ne_zero_iff]; exact hf₂_ne t₂ ht₂⟩⟩
  have hinn : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, r42Inner (deriv α₁ t₁) (deriv α₂ t₂) ≠ 0 := by
    intro t₁ ht₁ t₂ ht₂
    rw [r42Inner_deriv_of_weierstrass (hrep₁ t₁ ht₁) (hrep₂ t₂ ht₂)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hf₁_ne t₁ ht₁))
      (hf₂_ne t₂ ht₂)) (sub_ne_zero.mpr (hsep t₁ ht₁ t₂ ht₂).1))
      (sub_ne_zero.mpr (hsep t₁ ht₁ t₂ ht₂).2)
  have hmin : IsMinimalSurfaceOn (isoSplitting α₁ α₂) (isotropDiamond I₁ I₂) :=
    (isMinimalSurfaceOn_isoSplitting_iff hI₁_open hI₂_open ⟨t₁₀, ht₁₀⟩ ⟨t₂₀, ht₂₀⟩
      (hα₁.of_le (by simp)) (hα₂.of_le (by simp))).mpr ⟨hn₁, hn₂, hinn⟩
  refine ⟨α₁, α₂, hα₁, hα₂, hn₁, hn₂, contDiffOn_isoSplitting hα₁ hα₂, hmin, hrep₁, hrep₂, ?_⟩
  intro p hp
  have hd₁ : DifferentiableAt ℝ α₁ (p.1 + p.2) :=
    (hα₁.differentiableOn (by simp)).differentiableAt (hI₁_open.mem_nhds hp.1)
  have hd₂ : DifferentiableAt ℝ α₂ (p.1 - p.2) :=
    (hα₂.differentiableOn (by simp)).differentiableAt (hI₂_open.mem_nhds hp.2)
  exact coeffE_isoSplitting_of_weierstrass hd₁ hd₂ (hrep₁ _ hp.1) (hrep₂ _ hp.2)

/-- Gauss curvature expression in terms of general Weierstrass functions
`(f₁, g₁, h₁, f₂, g₂, h₂)`:
`K = (2 / (f₁ f₂ (g₁ - g₂) (h₁ - h₂))) * (liouvilleFrac g₁ g₂ + liouvilleFrac h₁ h₂)`. -/
noncomputable def weierstrassSurfaceK (f₁ g₁ h₁ f₂ g₂ h₂ : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  (2 / (f₁ t₁ * f₂ t₂ * (g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂))) *
    (liouvilleFrac g₁ g₂ t₁ t₂ + liouvilleFrac h₁ h₂ t₁ t₂)

theorem weierstrassSurfaceK_def (f₁ g₁ h₁ f₂ g₂ h₂ : ℝ → ℝ) (t₁ t₂ : ℝ) :
    weierstrassSurfaceK f₁ g₁ h₁ f₂ g₂ h₂ t₁ t₂ =
      (2 / (f₁ t₁ * f₂ t₂ * (g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂))) *
        (liouvilleFrac g₁ g₂ t₁ t₂ + liouvilleFrac h₁ h₂ t₁ t₂) := rfl

/-- Normal curvature expression in terms of general Weierstrass functions
`(f₁, g₁, h₁, f₂, g₂, h₂)`:
`κ = (2 / (f₁ f₂ (g₁ - g₂) (h₁ - h₂))) * (liouvilleFrac g₁ g₂ - liouvilleFrac h₁ h₂)`. -/
noncomputable def weierstrassSurfaceKappa (f₁ g₁ h₁ f₂ g₂ h₂ : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  (2 / (f₁ t₁ * f₂ t₂ * (g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂))) *
    (liouvilleFrac g₁ g₂ t₁ t₂ - liouvilleFrac h₁ h₂ t₁ t₂)

theorem weierstrassSurfaceKappa_def (f₁ g₁ h₁ f₂ g₂ h₂ : ℝ → ℝ) (t₁ t₂ : ℝ) :
    weierstrassSurfaceKappa f₁ g₁ h₁ f₂ g₂ h₂ t₁ t₂ =
      (2 / (f₁ t₁ * f₂ t₂ * (g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂))) *
        (liouvilleFrac g₁ g₂ t₁ t₂ - liouvilleFrac h₁ h₂ t₁ t₂) := rfl

/-- Null-curve Gram-minor curvature quotient equals `weierstrassSurfaceK` along smooth
Weierstrass curves. -/
theorem weierstrassSurfaceK_eq_nullCurve_quot {α₁ α₂ : ℝ → Fin 4 → ℝ}
    {f₁ g₁ h₁ f₂ g₂ h₂ : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hrep₁ : ∀ᶠ s in 𝓝 t₁, deriv α₁ s = weierstrassNullDeriv (f₁ s) (g₁ s) (h₁ s))
    (hrep₂ : ∀ᶠ s in 𝓝 t₂, deriv α₂ s = weierstrassNullDeriv (f₂ s) (g₂ s) (h₂ s))
    (hf₁ : DifferentiableAt ℝ f₁ t₁) (hg₁ : DifferentiableAt ℝ g₁ t₁)
    (hh₁ : DifferentiableAt ℝ h₁ t₁) (hf₂ : DifferentiableAt ℝ f₂ t₂)
    (hg₂ : DifferentiableAt ℝ g₂ t₂) (hh₂ : DifferentiableAt ℝ h₂ t₂)
    (hf₁_ne : f₁ t₁ ≠ 0) (hf₂_ne : f₂ t₂ ≠ 0)
    (hg_ne : g₁ t₁ ≠ g₂ t₂) (hh_ne : h₁ t₁ ≠ h₂ t₂) :
    -4 * (r42Inner (deriv α₁ t₁) (deriv α₂ t₂) *
          r42Inner (deriv (deriv α₁) t₁) (deriv (deriv α₂) t₂) -
        r42Inner (deriv α₁ t₁) (deriv (deriv α₂) t₂) *
          r42Inner (deriv (deriv α₁) t₁) (deriv α₂ t₂)) /
        r42Inner (deriv α₁ t₁) (deriv α₂ t₂) ^ 3 =
      weierstrassSurfaceK f₁ g₁ h₁ f₂ g₂ h₂ t₁ t₂ := by
  have hg_sub : g₁ t₁ - g₂ t₂ ≠ 0 := sub_ne_zero.mpr hg_ne
  have hh_sub : h₁ t₁ - h₂ t₂ ≠ 0 := sub_ne_zero.mpr hh_ne
  rw [gramMinor_deriv_of_weierstrass hrep₁ hrep₂ hf₁ hg₁ hh₁ hf₂ hg₂ hh₂,
    r42Inner_deriv_of_weierstrass hrep₁.self_of_nhds hrep₂.self_of_nhds,
    weierstrassSurfaceK_def, liouvilleFrac_def, liouvilleFrac_def]
  field_simp [hf₁_ne, hf₂_ne, hg_sub, hh_sub]
  ring

/-- Null-curve $4 \times 4$ determinant curvature quotient equals `weierstrassSurfaceKappa` along
smooth Weierstrass curves. -/
theorem weierstrassSurfaceKappa_eq_nullCurve_quot {α₁ α₂ : ℝ → Fin 4 → ℝ}
    {f₁ g₁ h₁ f₂ g₂ h₂ : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hrep₁ : ∀ᶠ s in 𝓝 t₁, deriv α₁ s = weierstrassNullDeriv (f₁ s) (g₁ s) (h₁ s))
    (hrep₂ : ∀ᶠ s in 𝓝 t₂, deriv α₂ s = weierstrassNullDeriv (f₂ s) (g₂ s) (h₂ s))
    (hf₁ : DifferentiableAt ℝ f₁ t₁) (hg₁ : DifferentiableAt ℝ g₁ t₁)
    (hh₁ : DifferentiableAt ℝ h₁ t₁) (hf₂ : DifferentiableAt ℝ f₂ t₂)
    (hg₂ : DifferentiableAt ℝ g₂ t₂) (hh₂ : DifferentiableAt ℝ h₂ t₂)
    (hf₁_ne : f₁ t₁ ≠ 0) (hf₂_ne : f₂ t₂ ≠ 0)
    (hg_ne : g₁ t₁ ≠ g₂ t₂) (hh_ne : h₁ t₁ ≠ h₂ t₂) :
    -4 * Matrix.det ![deriv α₁ t₁, deriv α₂ t₂, deriv (deriv α₁) t₁, deriv (deriv α₂) t₂] /
        r42Inner (deriv α₁ t₁) (deriv α₂ t₂) ^ 3 =
      weierstrassSurfaceKappa f₁ g₁ h₁ f₂ g₂ h₂ t₁ t₂ := by
  have hg_sub : g₁ t₁ - g₂ t₂ ≠ 0 := sub_ne_zero.mpr hg_ne
  have hh_sub : h₁ t₁ - h₂ t₂ ≠ 0 := sub_ne_zero.mpr hh_ne
  rw [det_deriv_of_weierstrass hrep₁ hrep₂ hf₁ hg₁ hh₁ hf₂ hg₂ hh₂,
    r42Inner_deriv_of_weierstrass hrep₁.self_of_nhds hrep₂.self_of_nhds,
    weierstrassSurfaceKappa_def, liouvilleFrac_def, liouvilleFrac_def]
  field_simp [hf₁_ne, hf₂_ne, hg_sub, hh_sub]
  ring

end GeneralWeierstrassRepresentation

/-! ### 3. Canonical Weierstrass Representation of General-Type Surfaces -/

section CanonicalWeierstrassRepresentation

/-- Admissibility conditions for a canonical Weierstrass quadruple `(g₁, h₁, g₂, h₂)` on `I₁, I₂`:
smoothness, `g₁' h₁' ≠ 0`, `g₂' h₂' ≠ 0`, `g₁(t₁) ≠ g₂(t₂)`, and `h₁(t₁) ≠ h₂(t₂)`. -/
def IsCanWeierstrassQuad (g₁ h₁ g₂ h₂ : ℝ → ℝ) (I₁ I₂ : Set ℝ) : Prop :=
  ContDiffOn ℝ ∞ g₁ I₁ ∧ ContDiffOn ℝ ∞ h₁ I₁ ∧ ContDiffOn ℝ ∞ g₂ I₂ ∧ ContDiffOn ℝ ∞ h₂ I₂ ∧
    (∀ t₁ ∈ I₁, deriv g₁ t₁ * deriv h₁ t₁ ≠ 0) ∧
    (∀ t₂ ∈ I₂, deriv g₂ t₂ * deriv h₂ t₂ ≠ 0) ∧
    (∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, g₁ t₁ ≠ g₂ t₂ ∧ h₁ t₁ ≠ h₂ t₂)

theorem isCanWeierstrassQuad_def (g₁ h₁ g₂ h₂ : ℝ → ℝ) (I₁ I₂ : Set ℝ) :
    IsCanWeierstrassQuad g₁ h₁ g₂ h₂ I₁ I₂ =
      (ContDiffOn ℝ ∞ g₁ I₁ ∧ ContDiffOn ℝ ∞ h₁ I₁ ∧ ContDiffOn ℝ ∞ g₂ I₂ ∧
        ContDiffOn ℝ ∞ h₂ I₂ ∧ (∀ t₁ ∈ I₁, deriv g₁ t₁ * deriv h₁ t₁ ≠ 0) ∧
        (∀ t₂ ∈ I₂, deriv g₂ t₂ * deriv h₂ t₂ ≠ 0) ∧
        (∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, g₁ t₁ ≠ g₂ t₂ ∧ h₁ t₁ ≠ h₂ t₂)) := rfl

@[simp, grind =] theorem isCanWeierstrassQuad_iff (g₁ h₁ g₂ h₂ : ℝ → ℝ) (I₁ I₂ : Set ℝ) :
    IsCanWeierstrassQuad g₁ h₁ g₂ h₂ I₁ I₂ ↔
      ContDiffOn ℝ ∞ g₁ I₁ ∧ ContDiffOn ℝ ∞ h₁ I₁ ∧ ContDiffOn ℝ ∞ g₂ I₂ ∧
        ContDiffOn ℝ ∞ h₂ I₂ ∧ (∀ t₁ ∈ I₁, deriv g₁ t₁ * deriv h₁ t₁ ≠ 0) ∧
        (∀ t₂ ∈ I₂, deriv g₂ t₂ * deriv h₂ t₂ ≠ 0) ∧
        (∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, g₁ t₁ ≠ g₂ t₂ ∧ h₁ t₁ ≠ h₂ t₂) := Iff.rfl

private lemma r42Quad_second_deriv_of_natNullDeriv {I : Set ℝ} (hI : IsOpen I)
    (hIc : IsPreconnected I) {α : ℝ → Fin 4 → ℝ} {g h : ℝ → ℝ} {ω₀ : ℝ}
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hgh' : ∀ t ∈ I, deriv g t * deriv h t ≠ 0) (hω : ω₀ = 1 ∨ ω₀ = -1)
    (hrep : ∀ t ∈ I, deriv α t = weierstrassNatNullDeriv ω₀ g h t) {t : ℝ} (ht : t ∈ I) :
    r42Quad (deriv (deriv α) t) = if 0 < deriv g t * deriv h t then 1 else -1 := by
  let f : ℝ → ℝ := fun s ↦ weierstrassNatF ω₀ (deriv g s) (deriv h s)
  have hf : ContDiffOn ℝ ∞ f I := contDiffOn_weierstrassNatF hI hIc hg hh hgh' ω₀
  have hq := r42Quad_second_deriv_weierstrassNullDeriv
    (Filter.Eventually.mono (hI.mem_nhds ht) hrep)
    ((hf.differentiableOn (by simp)).differentiableAt (hI.mem_nhds ht))
    ((hg.differentiableOn (by simp)).differentiableAt (hI.mem_nhds ht))
    ((hh.differentiableOn (by simp)).differentiableAt (hI.mem_nhds ht))
  rw [hq, four_mul_weierstrassNatF_sq hω (hgh' t ht)]

private lemma can_type_signs_of_natNullDeriv {I₁ I₂ : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₁c : IsPreconnected I₁) (hI₂ : IsOpen I₂) (hI₂c : IsPreconnected I₂)
    {α₁ α₂ : ℝ → Fin 4 → ℝ} {g₁ h₁ g₂ h₂ : ℝ → ℝ} {ω₁ ω₂ : ℝ}
    (hα₁ : ContDiffOn ℝ ∞ α₁ I₁) (hα₂ : ContDiffOn ℝ ∞ α₂ I₂)
    (hquad : IsCanWeierstrassQuad g₁ h₁ g₂ h₂ I₁ I₂)
    (hω₁ : ω₁ = 1 ∨ ω₁ = -1) (hω₂ : ω₂ = 1 ∨ ω₂ = -1)
    (hrep₁ : ∀ t₁ ∈ I₁, deriv α₁ t₁ = weierstrassNatNullDeriv ω₁ g₁ h₁ t₁)
    (hrep₂ : ∀ t₂ ∈ I₂, deriv α₂ t₂ = weierstrassNatNullDeriv ω₂ g₂ h₂ t₂)
    (hcan : IsCanonicalIsotropicOn α₁ α₂ I₁ I₂) {p : ℝ × ℝ} (hp : p ∈ isotropDiamond I₁ I₂) :
    (IsFirstTypeAt (isoSplitting α₁ α₂) p ↔
      0 < deriv g₁ (p.1 + p.2) * deriv h₁ (p.1 + p.2) ∧
        0 < deriv g₂ (p.1 - p.2) * deriv h₂ (p.1 - p.2)) ∧
    (IsSecondTypeAt (isoSplitting α₁ α₂) p ↔
      deriv g₁ (p.1 + p.2) * deriv h₁ (p.1 + p.2) < 0 ∧
        deriv g₂ (p.1 - p.2) * deriv h₂ (p.1 - p.2) < 0) ∧
    (IsThirdTypeAt (isoSplitting α₁ α₂) p ↔
      0 < deriv g₁ (p.1 + p.2) * deriv h₁ (p.1 + p.2) ∧
        deriv g₂ (p.1 - p.2) * deriv h₂ (p.1 - p.2) < 0) := by
  rcases p with ⟨u, v⟩
  rw [mem_isotropDiamond_iff] at hp
  dsimp only at hp ⊢
  rcases hquad with ⟨hg₁, hh₁, hg₂, hh₂, hgh₁', hgh₂', _⟩
  have hc₁ : ContDiffAt ℝ 2 α₁ (u + v) := (hα₁.of_le (by simp)).contDiffAt (hI₁.mem_nhds hp.1)
  have hc₂ : ContDiffAt ℝ 2 α₂ (u - v) := (hα₂.of_le (by simp)).contDiffAt (hI₂.mem_nhds hp.2)
  have hq₁ := r42Quad_second_deriv_of_natNullDeriv hI₁ hI₁c hg₁ hh₁ hgh₁' hω₁ hrep₁ hp.1
  have hq₂ := r42Quad_second_deriv_of_natNullDeriv hI₂ hI₂c hg₂ hh₂ hgh₂' hω₂ hrep₂ hp.2
  have hne₁ := hgh₁' (u + v) hp.1
  have hne₂ := hgh₂' (u - v) hp.2
  have hord := hcan.2.2 (u + v) hp.1 (u - v) hp.2
  rw [hq₁, hq₂] at hord
  rw [isFirstTypeAt_isoSplitting_iff hc₁ hc₂, isSecondTypeAt_isoSplitting_iff hc₁ hc₂,
    isThirdTypeAt_isoSplitting_iff hc₁ hc₂, hq₁, hq₂]
  split_ifs at hord ⊢ with hs₁ hs₂ hs₂
  · refine ⟨⟨fun _ ↦ ⟨hs₁, hs₂⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩,
      ⟨fun h ↦ absurd h.1 (by norm_num), fun h ↦ absurd h.1 hs₁.not_gt⟩,
      ⟨fun h ↦ absurd h (by norm_num), fun h ↦ absurd h.2 hs₂.not_gt⟩⟩
  · have hn₂ : deriv g₂ (u - v) * deriv h₂ (u - v) < 0 := lt_of_le_of_ne (not_lt.mp hs₂) hne₂
    refine ⟨⟨fun h ↦ absurd h.2 (by norm_num), fun h ↦ absurd h.2 hn₂.not_gt⟩,
      ⟨fun h ↦ absurd h.1 (by norm_num), fun h ↦ absurd h.1 hs₁.not_gt⟩,
      ⟨fun _ ↦ ⟨hs₁, hn₂⟩, fun _ ↦ by norm_num⟩⟩
  · exact absurd (hord rfl) (by norm_num)
  · have hn₁ : deriv g₁ (u + v) * deriv h₁ (u + v) < 0 := lt_of_le_of_ne (not_lt.mp hs₁) hne₁
    have hn₂ : deriv g₂ (u - v) * deriv h₂ (u - v) < 0 := lt_of_le_of_ne (not_lt.mp hs₂) hne₂
    refine ⟨⟨fun h ↦ absurd h.1 (by norm_num), fun h ↦ absurd h.1 hn₁.not_gt⟩,
      ⟨fun _ ↦ ⟨hn₁, hn₂⟩, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩,
      ⟨fun h ↦ absurd h (by norm_num), fun h ↦ absurd h.1 hn₁.not_gt⟩⟩

/-- Forward canonical Weierstrass representation and uniqueness: for a smooth minimal Lorentz
surface `isoSplitting α₁ α₂` in canonical isotropic coordinates on `isotropDiamond I₁ I₂` whose
null curves satisfy `ξ₀ - ξ₁ ≠ 0`, there exist unique `(g₁, h₁, g₂, h₂, ω₁, ω₂)` satisfying
`IsCanWeierstrassQuad`, the canonical derivative formulas, and the Type I–III derivative-sign
characterizations. -/
theorem existsUnique_canWeierstrass_of_minimalSurface {I₁ I₂ : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₁c : IsPreconnected I₁) (hI₁ne : I₁.Nonempty)
    (hI₂ : IsOpen I₂) (hI₂c : IsPreconnected I₂) (hI₂ne : I₂.Nonempty)
    {α₁ α₂ : ℝ → Fin 4 → ℝ} (hα₁ : ContDiffOn ℝ ∞ α₁ I₁) (hα₂ : ContDiffOn ℝ ∞ α₂ I₂)
    (hmin : IsMinimalSurfaceOn (isoSplitting α₁ α₂) (isotropDiamond I₁ I₂))
    (hcan : IsCanonicalIsotropicOn α₁ α₂ I₁ I₂)
    (hξ₁ : ∀ t₁ ∈ I₁, deriv α₁ t₁ 0 - deriv α₁ t₁ 1 ≠ 0)
    (hξ₂ : ∀ t₂ ∈ I₂, deriv α₂ t₂ 0 - deriv α₂ t₂ 1 ≠ 0) :
    ∃ (g₁ h₁ g₂ h₂ : ℝ → ℝ) (ω₁ ω₂ : ℝ),
      (ω₁ = 1 ∨ ω₁ = -1) ∧ (ω₂ = 1 ∨ ω₂ = -1) ∧
      IsCanWeierstrassQuad g₁ h₁ g₂ h₂ I₁ I₂ ∧
      (∀ t₁ ∈ I₁, deriv α₁ t₁ = weierstrassNatNullDeriv ω₁ g₁ h₁ t₁) ∧
      (∀ t₂ ∈ I₂, deriv α₂ t₂ = weierstrassNatNullDeriv ω₂ g₂ h₂ t₂) ∧
      (∀ p ∈ isotropDiamond I₁ I₂,
        (IsFirstTypeAt (isoSplitting α₁ α₂) p ↔
          0 < deriv g₁ (p.1 + p.2) * deriv h₁ (p.1 + p.2) ∧
            0 < deriv g₂ (p.1 - p.2) * deriv h₂ (p.1 - p.2)) ∧
        (IsSecondTypeAt (isoSplitting α₁ α₂) p ↔
          deriv g₁ (p.1 + p.2) * deriv h₁ (p.1 + p.2) < 0 ∧
            deriv g₂ (p.1 - p.2) * deriv h₂ (p.1 - p.2) < 0) ∧
        (IsThirdTypeAt (isoSplitting α₁ α₂) p ↔
          0 < deriv g₁ (p.1 + p.2) * deriv h₁ (p.1 + p.2) ∧
            deriv g₂ (p.1 - p.2) * deriv h₂ (p.1 - p.2) < 0)) ∧
      (∀ (g₁' h₁' g₂' h₂' : ℝ → ℝ) (ω₁' ω₂' : ℝ),
        (ω₁' = 1 ∨ ω₁' = -1) → (ω₂' = 1 ∨ ω₂' = -1) →
        (∀ t₁ ∈ I₁, deriv α₁ t₁ = weierstrassNatNullDeriv ω₁' g₁' h₁' t₁) →
        (∀ t₂ ∈ I₂, deriv α₂ t₂ = weierstrassNatNullDeriv ω₂' g₂' h₂' t₂) →
        (∀ t₁ ∈ I₁, g₁' t₁ = g₁ t₁ ∧ h₁' t₁ = h₁ t₁) ∧
          (∀ t₂ ∈ I₂, g₂' t₂ = g₂ t₂ ∧ h₂' t₂ = h₂ t₂) ∧ ω₁' = ω₁ ∧ ω₂' = ω₂) := by
  have hnat₁ := (isNaturalParamOn_iff_eq_one_or_neg_one.mp hcan.1).2
  have hnat₂ := (isNaturalParamOn_iff_eq_one_or_neg_one.mp hcan.2.1).2
  obtain ⟨hg₁, hh₁, hgh₁', ⟨ω₁, hω₁, hrep₁⟩, huniq₁⟩ :=
    existsUnique_natParam_weierstrass_of_nullCurve hI₁ hI₁c hI₁ne hα₁
      (fun t ht ↦ (hcan.1.1.1.2.2 t ht).1) hξ₁ hnat₁
  obtain ⟨hg₂, hh₂, hgh₂', ⟨ω₂, hω₂, hrep₂⟩, huniq₂⟩ :=
    existsUnique_natParam_weierstrass_of_nullCurve hI₂ hI₂c hI₂ne hα₂
      (fun t ht ↦ (hcan.2.1.1.1.2.2 t ht).1) hξ₂ hnat₂
  let g₁ := fun t ↦ weierstrassG (deriv α₁ t)
  let h₁ := fun t ↦ weierstrassH (deriv α₁ t)
  let g₂ := fun t ↦ weierstrassG (deriv α₂ t)
  let h₂ := fun t ↦ weierstrassH (deriv α₂ t)
  obtain ⟨_, _, hinn⟩ := (isMinimalSurfaceOn_isoSplitting_iff hI₁ hI₂ hI₁ne hI₂ne
    (hα₁.of_le (by simp)) (hα₂.of_le (by simp))).mp hmin
  have hsep : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, g₁ t₁ ≠ g₂ t₂ ∧ h₁ t₁ ≠ h₂ t₂ := by
    intro t₁ ht₁ t₂ ht₂
    have hne := hinn t₁ ht₁ t₂ ht₂
    rw [hrep₁ t₁ ht₁, hrep₂ t₂ ht₂, weierstrassNatNullDeriv_def, weierstrassNatNullDeriv_def,
      r42Inner_weierstrassNullDeriv] at hne
    refine ⟨fun hg ↦ hne (by dsimp only [g₁, g₂] at hg; rw [hg]; ring),
      fun hh ↦ hne (by dsimp only [h₁, h₂] at hh; rw [hh]; ring)⟩
  have hquad : IsCanWeierstrassQuad g₁ h₁ g₂ h₂ I₁ I₂ :=
    ⟨hg₁, hh₁, hg₂, hh₂, hgh₁', hgh₂', hsep⟩
  refine ⟨g₁, h₁, g₂, h₂, ω₁, ω₂, hω₁, hω₂, hquad, hrep₁, hrep₂,
    fun p hp ↦ can_type_signs_of_natNullDeriv hI₁ hI₁c hI₂ hI₂c hα₁ hα₂ hquad hω₁ hω₂
      hrep₁ hrep₂ hcan hp, ?_⟩
  intro g₁' h₁' g₂' h₂' ω₁' ω₂' hω₁' hω₂' hr₁ hr₂
  obtain ⟨hu₁, huω₁⟩ := huniq₁ g₁' h₁' ω₁' hω₁' hr₁
  obtain ⟨hu₂, huω₂⟩ := huniq₂ g₂' h₂' ω₂' hω₂' hr₂
  exact ⟨hu₁, hu₂, huω₁ ω₁ hω₁ hrep₁, huω₂ ω₂ hω₂ hrep₂⟩

/-- Motion-free local forward canonical Weierstrass representation: around any point `p₀ ∈ D` of
ANY smooth minimal Lorentz surface `x` in canonical isothermal coordinates on an open set `D`,
there exist `A ∈ SO⁺(2,2,ℝ)`, open intervals `I₁, I₂` with `p₀ ∈ isotropDiamond I₁ I₂ ⊆ D`, smooth
natural-parameter null curves `α₁, α₂` splitting `A *ᵥ x`, and canonical Weierstrass data
`(g₁, h₁, g₂, h₂, ω₁, ω₂)`. -/
theorem exists_isSO22Plus_canWeierstrass_of_minimalSurface_local {D : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ}
    {x : ℝ × ℝ → Fin 4 → ℝ} (hD : IsOpen D) (hp₀ : p₀ ∈ D) (hx : ContDiffOn ℝ ∞ x D)
    (hmin : IsMinimalSurfaceOn x D) (hcan : ∀ p ∈ D, IsCanonicalIsothermalAt x p) :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (I₁ I₂ : Set ℝ) (α₁ α₂ : ℝ → Fin 4 → ℝ)
      (g₁ h₁ g₂ h₂ : ℝ → ℝ) (ω₁ ω₂ : ℝ),
      IsSO22Plus A ∧ IsOpen I₁ ∧ IsPreconnected I₁ ∧ IsOpen I₂ ∧ IsPreconnected I₂ ∧
      p₀ ∈ isotropDiamond I₁ I₂ ∧ isotropDiamond I₁ I₂ ⊆ D ∧
      ContDiffOn ℝ ∞ α₁ I₁ ∧ ContDiffOn ℝ ∞ α₂ I₂ ∧
      IsCanonicalIsotropicOn α₁ α₂ I₁ I₂ ∧
      Set.EqOn (fun p ↦ A *ᵥ x p) (isoSplitting α₁ α₂) (isotropDiamond I₁ I₂) ∧
      (ω₁ = 1 ∨ ω₁ = -1) ∧ (ω₂ = 1 ∨ ω₂ = -1) ∧
      IsCanWeierstrassQuad g₁ h₁ g₂ h₂ I₁ I₂ ∧
      (∀ t₁ ∈ I₁, deriv α₁ t₁ = weierstrassNatNullDeriv ω₁ g₁ h₁ t₁) ∧
      (∀ t₂ ∈ I₂, deriv α₂ t₂ = weierstrassNatNullDeriv ω₂ g₂ h₂ t₂) ∧
      (∀ p ∈ isotropDiamond I₁ I₂,
        (IsFirstTypeAt (isoSplitting α₁ α₂) p ↔
          0 < deriv g₁ (p.1 + p.2) * deriv h₁ (p.1 + p.2) ∧
            0 < deriv g₂ (p.1 - p.2) * deriv h₂ (p.1 - p.2)) ∧
        (IsSecondTypeAt (isoSplitting α₁ α₂) p ↔
          deriv g₁ (p.1 + p.2) * deriv h₁ (p.1 + p.2) < 0 ∧
            deriv g₂ (p.1 - p.2) * deriv h₂ (p.1 - p.2) < 0) ∧
        (IsThirdTypeAt (isoSplitting α₁ α₂) p ↔
          0 < deriv g₁ (p.1 + p.2) * deriv h₁ (p.1 + p.2) ∧
            deriv g₂ (p.1 - p.2) * deriv h₂ (p.1 - p.2) < 0)) := by
  obtain ⟨A, I₁, I₂, α₁, α₂, _, _, _, _, _, _, hA, hI₁, hI₁c, hI₂, hI₂c, hp₀_diam, hdiam_sub,
    hα₁, hα₂, hnα₁, hnα₂, heq_on, hdata, hrep₁, hrep₂, _⟩ :=
    exists_isSO22Plus_weierstrass_of_minimalSurface_local hD hp₀ hx hmin
  have hdiam_open := isOpen_isotropDiamond hI₁ hI₂
  have hmin_Ax_D : IsMinimalSurfaceOn (fun p ↦ A *ᵥ x p) D := by
    simpa [r42Affine_def] using isMinimalSurfaceOn_r42Affine hA.1.1 0 hmin
  have hmin_I : IsMinimalSurfaceOn (isoSplitting α₁ α₂) (isotropDiamond I₁ I₂) :=
    isMinimalSurfaceOn_congr hdiam_open heq_on
      ⟨⟨hdiam_open, hmin_Ax_D.1.2.1.mono hdiam_sub,
        fun p hp ↦ hmin_Ax_D.1.2.2 p (hdiam_sub hp)⟩,
        fun p hp ↦ hmin_Ax_D.2 p (hdiam_sub hp)⟩
  have hcan_iso : ∀ p ∈ isotropDiamond I₁ I₂, IsCanonicalIsothermalAt (isoSplitting α₁ α₂) p := by
    intro p hp
    have hAx_can : IsCanonicalIsothermalAt (fun q ↦ A *ᵥ x q) p := by
      have h := (isCanonicalIsothermalAt_r42Affine hA.1.1 0 hD (hx.of_le (by simp))
        (hdiam_sub hp)).mpr (hcan p (hdiam_sub hp))
      simpa [r42Affine_def] using h
    have hgd : gaussPhiDeriv (fun q ↦ A *ᵥ x q) p = gaussPhiDeriv (isoSplitting α₁ α₂) p := by
      simp only [gaussPhiDeriv_def, partialUU_def, partialUV_def,
        partialU_congr hdiam_open (fun _ hq ↦ partialU_congr hdiam_open heq_on hq) hp,
        partialU_congr hdiam_open (fun _ hq ↦ partialV_congr hdiam_open heq_on hq) hp]
    rwa [isCanonicalIsothermalAt_def, ← hgd]
  have hcan_trop : IsCanonicalIsotropicOn α₁ α₂ I₁ I₂ :=
    (isCanonicalIsothermal_iff_isCanonicalIsotropic hI₁ hI₂ ⟨_, hp₀_diam.1⟩ ⟨_, hp₀_diam.2⟩
      hnα₁ hnα₂).mp hcan_iso
  have hξ₁ : ∀ t₁ ∈ I₁, deriv α₁ t₁ 0 - deriv α₁ t₁ 1 ≠ 0 := by
    intro t₁ ht₁; rw [hrep₁ t₁ ht₁, weierstrassNullDeriv_sub_zero_one]
    exact mul_ne_zero two_ne_zero (hdata.2.2.2.2.2.2.1 t₁ ht₁)
  have hξ₂ : ∀ t₂ ∈ I₂, deriv α₂ t₂ 0 - deriv α₂ t₂ 1 ≠ 0 := by
    intro t₂ ht₂; rw [hrep₂ t₂ ht₂, weierstrassNullDeriv_sub_zero_one]
    exact mul_ne_zero two_ne_zero (hdata.2.2.2.2.2.2.2.1 t₂ ht₂)
  obtain ⟨g₁, h₁, g₂, h₂, ω₁, ω₂, hω₁, hω₂, hquad, hnat₁, hnat₂, htypes, _⟩ :=
    existsUnique_canWeierstrass_of_minimalSurface hI₁ hI₁c ⟨_, hp₀_diam.1⟩ hI₂ hI₂c
      ⟨_, hp₀_diam.2⟩ hα₁ hα₂ hmin_I hcan_trop hξ₁ hξ₂
  exact ⟨A, I₁, I₂, α₁, α₂, g₁, h₁, g₂, h₂, ω₁, ω₂, hA, hI₁, hI₁c, hI₂, hI₂c,
    hp₀_diam, hdiam_sub, hα₁, hα₂, hcan_trop, heq_on, hω₁, hω₂, hquad, hnat₁, hnat₂, htypes⟩

/-- Converse canonical Weierstrass construction for fixed signs `ω₁, ω₂ ∈ {1, -1}`: any
`IsCanWeierstrassQuad` on nonempty open preconnected `I₁, I₂` integrates to smooth
natural-parameter null curves `α₁, α₂` generating a smooth general-type minimal Lorentz surface
`isoSplitting α₁ α₂`, which lies in canonical coordinates whenever `g₁' h₁' < 0 → g₂' h₂' < 0`. -/
theorem exists_minimalSurface_of_canWeierstrass_natParam {I₁ I₂ : Set ℝ}
    (hI₁_open : IsOpen I₁) (hI₁_conn : IsPreconnected I₁) (hI₁_ne : I₁.Nonempty)
    (hI₂_open : IsOpen I₂) (hI₂_conn : IsPreconnected I₂) (hI₂_ne : I₂.Nonempty)
    {g₁ h₁ g₂ h₂ : ℝ → ℝ} (hquad : IsCanWeierstrassQuad g₁ h₁ g₂ h₂ I₁ I₂)
    {ω₁ ω₂ : ℝ} (hω₁ : ω₁ = 1 ∨ ω₁ = -1) (hω₂ : ω₂ = 1 ∨ ω₂ = -1) :
    ∃ α₁ α₂ : ℝ → Fin 4 → ℝ,
      ContDiffOn ℝ ∞ α₁ I₁ ∧ ContDiffOn ℝ ∞ α₂ I₂ ∧
      IsNaturalParamOn α₁ I₁ ∧ IsNaturalParamOn α₂ I₂ ∧
      ContDiffOn ℝ ∞ (isoSplitting α₁ α₂) (isotropDiamond I₁ I₂) ∧
      IsMinimalSurfaceOn (isoSplitting α₁ α₂) (isotropDiamond I₁ I₂) ∧
      (∀ p ∈ isotropDiamond I₁ I₂, IsGeneralTypeAt (isoSplitting α₁ α₂) p) ∧
      (∀ t₁ ∈ I₁, deriv α₁ t₁ = weierstrassNatNullDeriv ω₁ g₁ h₁ t₁) ∧
      (∀ t₂ ∈ I₂, deriv α₂ t₂ = weierstrassNatNullDeriv ω₂ g₂ h₂ t₂) ∧
      ((∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂,
          deriv g₁ t₁ * deriv h₁ t₁ < 0 → deriv g₂ t₂ * deriv h₂ t₂ < 0) →
        IsCanonicalIsotropicOn α₁ α₂ I₁ I₂ ∧
          ∀ p ∈ isotropDiamond I₁ I₂, IsCanonicalIsothermalAt (isoSplitting α₁ α₂) p) := by
  obtain ⟨t₁₀, ht₁₀⟩ := hI₁_ne
  obtain ⟨t₂₀, ht₂₀⟩ := hI₂_ne
  rcases hquad with ⟨hg₁, hh₁, hg₂, hh₂, hgh₁', hgh₂', hsep⟩
  obtain ⟨α₁, hα₁, hnull₁, hrep₁, _, hqif₁, hqpm₁⟩ :=
    exists_natParam_nullCurve_of_weierstrass hI₁_open hI₁_conn ht₁₀ hg₁ hh₁ hgh₁' hω₁
  obtain ⟨α₂, hα₂, hnull₂, hrep₂, _, hqif₂, hqpm₂⟩ :=
    exists_natParam_nullCurve_of_weierstrass hI₂_open hI₂_conn ht₂₀ hg₂ hh₂ hgh₂' hω₂
  have hn₁ : IsNullCurveOn α₁ I₁ := ⟨hI₁_open, hα₁.of_le (by simp), fun t₁ ht₁ ↦
    ⟨hnull₁ t₁ ht₁, by
      rw [hrep₁ t₁ ht₁, weierstrassNatNullDeriv_def, weierstrassNullDeriv_ne_zero_iff]
      exact weierstrassNatF_ne_zero hω₁ (hgh₁' t₁ ht₁)⟩⟩
  have hn₂ : IsNullCurveOn α₂ I₂ := ⟨hI₂_open, hα₂.of_le (by simp), fun t₂ ht₂ ↦
    ⟨hnull₂ t₂ ht₂, by
      rw [hrep₂ t₂ ht₂, weierstrassNatNullDeriv_def, weierstrassNullDeriv_ne_zero_iff]
      exact weierstrassNatF_ne_zero hω₂ (hgh₂' t₂ ht₂)⟩⟩
  have hnd₁ : ∀ t₁ ∈ I₁, r42Quad (deriv (deriv α₁) t₁) ≠ 0 := fun t₁ ht₁ ↦ by
    rcases hqpm₁ t₁ ht₁ with h | h <;> (rw [h]; norm_num)
  have hnd₂ : ∀ t₂ ∈ I₂, r42Quad (deriv (deriv α₂) t₂) ≠ 0 := fun t₂ ht₂ ↦ by
    rcases hqpm₂ t₂ ht₂ with h | h <;> (rw [h]; norm_num)
  have hnat₁ : IsNaturalParamOn α₁ I₁ :=
    isNaturalParamOn_iff_eq_one_or_neg_one.mpr ⟨⟨hn₁, hnd₁⟩, hqpm₁⟩
  have hnat₂ : IsNaturalParamOn α₂ I₂ :=
    isNaturalParamOn_iff_eq_one_or_neg_one.mpr ⟨⟨hn₂, hnd₂⟩, hqpm₂⟩
  have hinn : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂, r42Inner (deriv α₁ t₁) (deriv α₂ t₂) ≠ 0 := by
    intro t₁ ht₁ t₂ ht₂
    rw [hrep₁ t₁ ht₁, hrep₂ t₂ ht₂, weierstrassNatNullDeriv_def, weierstrassNatNullDeriv_def,
      r42Inner_weierstrassNullDeriv]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (weierstrassNatF_ne_zero hω₁ (hgh₁' t₁ ht₁)))
      (weierstrassNatF_ne_zero hω₂ (hgh₂' t₂ ht₂)))
      (sub_ne_zero.mpr (hsep t₁ ht₁ t₂ ht₂).1)) (sub_ne_zero.mpr (hsep t₁ ht₁ t₂ ht₂).2)
  have hmin : IsMinimalSurfaceOn (isoSplitting α₁ α₂) (isotropDiamond I₁ I₂) :=
    (isMinimalSurfaceOn_isoSplitting_iff hI₁_open hI₂_open ⟨t₁₀, ht₁₀⟩ ⟨t₂₀, ht₂₀⟩
      (hα₁.of_le (by simp)) (hα₂.of_le (by simp))).mpr ⟨hn₁, hn₂, hinn⟩
  have hgen : ∀ p ∈ isotropDiamond I₁ I₂, IsGeneralTypeAt (isoSplitting α₁ α₂) p := fun p hp ↦ by
    rcases p with ⟨u, v⟩
    exact (isGeneralTypeAt_isoSplitting_iff
      ((hα₁.of_le (by simp)).contDiffAt (hI₁_open.mem_nhds hp.1))
      ((hα₂.of_le (by simp)).contDiffAt (hI₂_open.mem_nhds hp.2))).mpr
      ⟨hnd₁ _ hp.1, hnd₂ _ hp.2⟩
  refine ⟨α₁, α₂, hα₁, hα₂, hnat₁, hnat₂, contDiffOn_isoSplitting hα₁ hα₂, hmin, hgen,
    hrep₁, hrep₂, fun hord ↦ ?_⟩
  have hcan_trop : IsCanonicalIsotropicOn α₁ α₂ I₁ I₂ := ⟨hnat₁, hnat₂, fun t₁ ht₁ t₂ ht₂ h1 ↦ by
    rw [hqif₁ t₁ ht₁] at h1
    split_ifs at h1 with hs₁
    · norm_num at h1
    · have hn : deriv g₁ t₁ * deriv h₁ t₁ < 0 := lt_of_le_of_ne (not_lt.mp hs₁) (hgh₁' t₁ ht₁)
      have hn₂' := hord t₁ ht₁ t₂ ht₂ hn
      rw [hqif₂ t₂ ht₂, ite_eq_right_iff.mpr fun hp₂ ↦ absurd hp₂ hn₂'.not_gt]⟩
  exact ⟨hcan_trop, (isCanonicalIsothermal_iff_isCanonicalIsotropic hI₁_open hI₂_open
    ⟨t₁₀, ht₁₀⟩ ⟨t₂₀, ht₂₀⟩ hn₁ hn₂).mpr hcan_trop⟩

/-- Canonical metric formula for `E` along natural-parameter Weierstrass curves:
`E = -ω₁ ω₂ (g₁ - g₂) (h₁ - h₂) / (4 √|g₁' h₁' g₂' h₂'|)
   = δ |(g₁ - g₂) (h₁ - h₂)| / (4 √|g₁' h₁' g₂' h₂'|)` where `δ = +1` if `E > 0` and `-1` if
`E < 0`. -/
theorem coeffE_isoSplitting_of_canWeierstrass {α₁ α₂ : ℝ → Fin 4 → ℝ} {g₁ h₁ g₂ h₂ : ℝ → ℝ}
    {ω₁ ω₂ : ℝ} {p : ℝ × ℝ}
    (hω₁ : ω₁ = 1 ∨ ω₁ = -1) (hω₂ : ω₂ = 1 ∨ ω₂ = -1)
    (hd₁ : DifferentiableAt ℝ α₁ (p.1 + p.2)) (hd₂ : DifferentiableAt ℝ α₂ (p.1 - p.2))
    (hrep₁ : deriv α₁ (p.1 + p.2) = weierstrassNatNullDeriv ω₁ g₁ h₁ (p.1 + p.2))
    (hrep₂ : deriv α₂ (p.1 - p.2) = weierstrassNatNullDeriv ω₂ g₂ h₂ (p.1 - p.2))
    (hgh₁' : deriv g₁ (p.1 + p.2) * deriv h₁ (p.1 + p.2) ≠ 0)
    (hgh₂' : deriv g₂ (p.1 - p.2) * deriv h₂ (p.1 - p.2) ≠ 0)
    (hg_ne : g₁ (p.1 + p.2) ≠ g₂ (p.1 - p.2))
    (hh_ne : h₁ (p.1 + p.2) ≠ h₂ (p.1 - p.2)) :
    let t₁ := p.1 + p.2
    let t₂ := p.1 - p.2
    let δ := if 0 < coeffE (isoSplitting α₁ α₂) p then (1 : ℝ) else -1
    coeffE (isoSplitting α₁ α₂) p =
      -ω₁ * ω₂ * (g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂) /
        (4 * Real.sqrt |deriv g₁ t₁ * deriv h₁ t₁ * deriv g₂ t₂ * deriv h₂ t₂|) ∧
    -ω₁ * ω₂ * (g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂) = δ * |(g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)| ∧
    coeffE (isoSplitting α₁ α₂) p =
      δ * |(g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)| /
        (4 * Real.sqrt |deriv g₁ t₁ * deriv h₁ t₁ * deriv g₂ t₂ * deriv h₂ t₂|) := by
  intro t₁ t₂ δ
  have hE1 := coeffE_isoSplitting_of_weierstrass
    (f₁ := fun s ↦ weierstrassNatF ω₁ (deriv g₁ s) (deriv h₁ s)) (g₁ := g₁) (h₁ := h₁)
    (f₂ := fun s ↦ weierstrassNatF ω₂ (deriv g₂ s) (deriv h₂ s)) (g₂ := g₂) (h₂ := h₂)
    hd₁ hd₂ hrep₁ hrep₂
  have hsqrt : Real.sqrt |deriv g₁ t₁ * deriv h₁ t₁| * Real.sqrt |deriv g₂ t₂ * deriv h₂ t₂| =
      Real.sqrt |deriv g₁ t₁ * deriv h₁ t₁ * deriv g₂ t₂ * deriv h₂ t₂| := by
    rw [← Real.sqrt_mul (abs_nonneg _), ← abs_mul]; congr 2; ring
  have hden_pos : 0 < 4 * Real.sqrt |deriv g₁ t₁ * deriv h₁ t₁ * deriv g₂ t₂ * deriv h₂ t₂| :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (abs_pos.mpr (by
      rw [show deriv g₁ t₁ * deriv h₁ t₁ * deriv g₂ t₂ * deriv h₂ t₂ =
          (deriv g₁ t₁ * deriv h₁ t₁) * (deriv g₂ t₂ * deriv h₂ t₂) by ring]
      exact mul_ne_zero hgh₁' hgh₂')))
  have hE_eq : coeffE (isoSplitting α₁ α₂) p =
      -ω₁ * ω₂ * (g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂) /
        (4 * Real.sqrt |deriv g₁ t₁ * deriv h₁ t₁ * deriv g₂ t₂ * deriv h₂ t₂|) := by
    rw [hE1, weierstrassNatF_def, weierstrassNatF_def]
    change -(ω₁ / (2 * Real.sqrt |deriv g₁ t₁ * deriv h₁ t₁|)) *
        (ω₂ / (2 * Real.sqrt |deriv g₂ t₂ * deriv h₂ t₂|)) *
        (g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂) = _
    rw [← hsqrt]
    ring
  have hω_abs : |-ω₁ * ω₂| = 1 := by
    rcases hω₁ with rfl | rfl <;> rcases hω₂ with rfl | rfl <;> norm_num
  have hnum_abs : |-ω₁ * ω₂ * (g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)| =
      |(g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)| := by
    rw [show -ω₁ * ω₂ * (g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂) =
        (-ω₁ * ω₂) * ((g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)) by ring,
      abs_mul, hω_abs, one_mul]
  have hnum_ne : -ω₁ * ω₂ * (g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂) ≠ 0 := by
    intro h0
    have ha := congrArg abs h0
    rw [hnum_abs, abs_zero, abs_eq_zero] at ha
    exact mul_ne_zero (sub_ne_zero.mpr hg_ne) (sub_ne_zero.mpr hh_ne) ha
  have hδ_eq : -ω₁ * ω₂ * (g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂) =
      δ * |(g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)| := by
    dsimp only [δ]
    split_ifs with hEpos
    · rw [hE_eq, div_pos_iff_of_pos_right hden_pos] at hEpos
      rw [one_mul, ← hnum_abs, abs_of_pos hEpos]
    · have hle : -ω₁ * ω₂ * (g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂) ≤ 0 := by
        by_contra hgt
        push Not at hgt
        exact hEpos (by rw [hE_eq]; exact div_pos hgt hden_pos)
      have hlt := lt_of_le_of_ne hle hnum_ne
      rw [← hnum_abs, abs_of_neg hlt]
      ring
  exact ⟨hE_eq, hδ_eq, by rw [hE_eq, hδ_eq]⟩

/-- Full converse canonical Weierstrass representation realizing a prescribed metric sign
`δ ∈ {1, -1}`: given `IsCanWeierstrassQuad g₁ h₁ g₂ h₂ I₁ I₂` on nonempty open preconnected
intervals satisfying `g₁' h₁' < 0 → g₂' h₂' < 0` and any `δ ∈ {1, -1}`, there exist signs
`ω₁, ω₂ ∈ {1, -1}` and smooth natural-parameter null curves `α₁, α₂` such that
`isoSplitting α₁ α₂` is a smooth general-type minimal Lorentz surface in canonical coordinates
with `0 < δ * coeffE (isoSplitting α₁ α₂) p` (`E > 0` for `δ = 1`, `E < 0` for `δ = -1`). -/
theorem exists_minimalSurface_of_canWeierstrass {I₁ I₂ : Set ℝ}
    (hI₁_open : IsOpen I₁) (hI₁_conn : IsPreconnected I₁) (hI₁_ne : I₁.Nonempty)
    (hI₂_open : IsOpen I₂) (hI₂_conn : IsPreconnected I₂) (hI₂_ne : I₂.Nonempty)
    {g₁ h₁ g₂ h₂ : ℝ → ℝ} (hquad : IsCanWeierstrassQuad g₁ h₁ g₂ h₂ I₁ I₂)
    (hord : ∀ t₁ ∈ I₁, ∀ t₂ ∈ I₂,
      deriv g₁ t₁ * deriv h₁ t₁ < 0 → deriv g₂ t₂ * deriv h₂ t₂ < 0)
    {δ : ℝ} (hδ : δ = 1 ∨ δ = -1) :
    ∃ (ω₁ ω₂ : ℝ) (α₁ α₂ : ℝ → Fin 4 → ℝ),
      (ω₁ = 1 ∨ ω₁ = -1) ∧ (ω₂ = 1 ∨ ω₂ = -1) ∧
      ContDiffOn ℝ ∞ α₁ I₁ ∧ ContDiffOn ℝ ∞ α₂ I₂ ∧
      IsCanonicalIsotropicOn α₁ α₂ I₁ I₂ ∧
      IsMinimalSurfaceOn (isoSplitting α₁ α₂) (isotropDiamond I₁ I₂) ∧
      (∀ p ∈ isotropDiamond I₁ I₂, IsGeneralTypeAt (isoSplitting α₁ α₂) p ∧
        IsCanonicalIsothermalAt (isoSplitting α₁ α₂) p ∧
        0 < δ * coeffE (isoSplitting α₁ α₂) p) ∧
      (∀ t₁ ∈ I₁, deriv α₁ t₁ = weierstrassNatNullDeriv ω₁ g₁ h₁ t₁) ∧
      (∀ t₂ ∈ I₂, deriv α₂ t₂ = weierstrassNatNullDeriv ω₂ g₂ h₂ t₂) := by
  obtain ⟨t₁₀, ht₁₀⟩ := hI₁_ne
  obtain ⟨t₂₀, ht₂₀⟩ := hI₂_ne
  let P : ℝ × ℝ → ℝ := fun t ↦ (g₁ t.1 - g₂ t.2) * (h₁ t.1 - h₂ t.2)
  have hP_cont : ContinuousOn P (I₁ ×ˢ I₂) :=
    ((hquad.1.continuousOn.comp continuousOn_fst (fun _ (ht : _ ∈ I₁ ×ˢ I₂) ↦ ht.1)).sub
      (hquad.2.2.1.continuousOn.comp continuousOn_snd (fun _ (ht : _ ∈ I₁ ×ˢ I₂) ↦ ht.2))).mul
    ((hquad.2.1.continuousOn.comp continuousOn_fst (fun _ (ht : _ ∈ I₁ ×ˢ I₂) ↦ ht.1)).sub
      (hquad.2.2.2.1.continuousOn.comp continuousOn_snd (fun _ (ht : _ ∈ I₁ ×ˢ I₂) ↦ ht.2)))
  have hP_ne : ∀ t ∈ I₁ ×ˢ I₂, P t ≠ 0 := fun t ht ↦
    mul_ne_zero (sub_ne_zero.mpr (hquad.2.2.2.2.2.2 t.1 ht.1 t.2 ht.2).1)
      (sub_ne_zero.mpr (hquad.2.2.2.2.2.2 t.1 ht.1 t.2 ht.2).2)
  let sgnP : ℝ := if 0 < P (t₁₀, t₂₀) then 1 else -1
  have hsgnP : sgnP = 1 ∨ sgnP = -1 := by dsimp only [sgnP]; split_ifs <;> simp
  have hP_pos : ∀ t ∈ I₁ ×ˢ I₂, 0 < sgnP * P t := by
    have h0 : 0 < sgnP * P (t₁₀, t₂₀) := by
      dsimp only [sgnP]; split_ifs with h
      · simpa using h
      · have hlt := lt_of_le_of_ne (not_lt.mp h) (hP_ne (t₁₀, t₂₀) ⟨ht₁₀, ht₂₀⟩)
        linarith
    intro t ht
    by_contra hle
    have hne : sgnP * P t ≠ 0 := mul_ne_zero (by rcases hsgnP with h | h <;> norm_num [h])
      (hP_ne t ht)
    have hlt := lt_of_le_of_ne (not_lt.mp hle) hne
    have himg : IsPreconnected ((fun q ↦ sgnP * P q) '' (I₁ ×ˢ I₂)) :=
      (hI₁_conn.prod hI₂_conn).image _ (continuousOn_const.mul hP_cont)
    obtain ⟨q, hq, hq0⟩ := himg.ordConnected.out ⟨t, ht, rfl⟩
      ⟨(t₁₀, t₂₀), ⟨ht₁₀, ht₂₀⟩, rfl⟩ ⟨hlt.le, h0.le⟩
    exact mul_ne_zero (by rcases hsgnP with h | h <;> norm_num [h]) (hP_ne q hq) hq0
  let ω₁ : ℝ := 1
  let ω₂ : ℝ := -δ * sgnP
  have hω₁ : ω₁ = 1 ∨ ω₁ = -1 := Or.inl rfl
  have hω₂ : ω₂ = 1 ∨ ω₂ = -1 := by
    dsimp only [ω₂]; rcases hδ with rfl | rfl <;> rcases hsgnP with h | h <;> norm_num [h]
  obtain ⟨α₁, α₂, hα₁, hα₂, _, _, _, hmin, hgen, hrep₁, hrep₂, hcan_imp⟩ :=
    exists_minimalSurface_of_canWeierstrass_natParam hI₁_open hI₁_conn ⟨t₁₀, ht₁₀⟩
      hI₂_open hI₂_conn ⟨t₂₀, ht₂₀⟩ hquad hω₁ hω₂
  obtain ⟨hcan_trop, hcan_iso⟩ := hcan_imp hord
  refine ⟨ω₁, ω₂, α₁, α₂, hω₁, hω₂, hα₁, hα₂, hcan_trop, hmin, fun p hp ↦ ⟨hgen p hp,
    hcan_iso p hp, ?_⟩, hrep₁, hrep₂⟩
  have hd₁ : DifferentiableAt ℝ α₁ (p.1 + p.2) :=
    (hα₁.differentiableOn (by simp)).differentiableAt (hI₁_open.mem_nhds hp.1)
  have hd₂ : DifferentiableAt ℝ α₂ (p.1 - p.2) :=
    (hα₂.differentiableOn (by simp)).differentiableAt (hI₂_open.mem_nhds hp.2)
  have hE := (coeffE_isoSplitting_of_canWeierstrass hω₁ hω₂ hd₁ hd₂
    (hrep₁ _ hp.1) (hrep₂ _ hp.2) (hquad.2.2.2.2.1 _ hp.1) (hquad.2.2.2.2.2.1 _ hp.2)
    (hquad.2.2.2.2.2.2 _ hp.1 _ hp.2).1 (hquad.2.2.2.2.2.2 _ hp.1 _ hp.2).2).1
  rw [hE]
  have hδsq : δ ^ 2 = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have hnum : δ * (-ω₁ * ω₂ * (g₁ (p.1 + p.2) - g₂ (p.1 - p.2)) *
      (h₁ (p.1 + p.2) - h₂ (p.1 - p.2))) = sgnP * P (p.1 + p.2, p.1 - p.2) := by
    dsimp only [ω₁, ω₂, P]
    calc δ * (-1 * (-δ * sgnP) * (g₁ (p.1 + p.2) - g₂ (p.1 - p.2)) *
          (h₁ (p.1 + p.2) - h₂ (p.1 - p.2)))
        = δ ^ 2 * (sgnP * ((g₁ (p.1 + p.2) - g₂ (p.1 - p.2)) *
            (h₁ (p.1 + p.2) - h₂ (p.1 - p.2)))) := by ring
      _ = sgnP * ((g₁ (p.1 + p.2) - g₂ (p.1 - p.2)) *
            (h₁ (p.1 + p.2) - h₂ (p.1 - p.2))) := by rw [hδsq, one_mul]
  rw [mul_div_assoc', hnum]
  have hden_pos : 0 < 4 * Real.sqrt |deriv g₁ (p.1 + p.2) * deriv h₁ (p.1 + p.2) *
      deriv g₂ (p.1 - p.2) * deriv h₂ (p.1 - p.2)| :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (abs_pos.mpr (by
      rw [show deriv g₁ (p.1 + p.2) * deriv h₁ (p.1 + p.2) *
          deriv g₂ (p.1 - p.2) * deriv h₂ (p.1 - p.2) =
          (deriv g₁ (p.1 + p.2) * deriv h₁ (p.1 + p.2)) *
          (deriv g₂ (p.1 - p.2) * deriv h₂ (p.1 - p.2)) by ring]
      exact mul_ne_zero (hquad.2.2.2.2.1 _ hp.1) (hquad.2.2.2.2.2.1 _ hp.2))))
  exact div_pos (hP_pos (p.1 + p.2, p.1 - p.2) ⟨hp.1, hp.2⟩) hden_pos

/-- Canonical Weierstrass formula for the Gauss curvature `K`:
`(-δ 8 √|g₁' h₁' g₂' h₂'| / |(g₁ - g₂) (h₁ - h₂)|) * (liouvilleFrac g₁ g₂ + liouvilleFrac h₁ h₂)`.
-/
noncomputable def canWeierstrassK (δ : ℝ) (g₁ h₁ g₂ h₂ : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  (-δ * 8 * Real.sqrt |deriv g₁ t₁ * deriv h₁ t₁ * deriv g₂ t₂ * deriv h₂ t₂| /
    |(g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)|) *
    (liouvilleFrac g₁ g₂ t₁ t₂ + liouvilleFrac h₁ h₂ t₁ t₂)

theorem canWeierstrassK_def (δ : ℝ) (g₁ h₁ g₂ h₂ : ℝ → ℝ) (t₁ t₂ : ℝ) :
    canWeierstrassK δ g₁ h₁ g₂ h₂ t₁ t₂ =
      (-δ * 8 * Real.sqrt |deriv g₁ t₁ * deriv h₁ t₁ * deriv g₂ t₂ * deriv h₂ t₂| /
        |(g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)|) *
        (liouvilleFrac g₁ g₂ t₁ t₂ + liouvilleFrac h₁ h₂ t₁ t₂) := rfl

/-- Canonical Weierstrass formula for the normal connection curvature `κ`:
`(-δ 8 √|g₁' h₁' g₂' h₂'| / |(g₁ - g₂) (h₁ - h₂)|) * (liouvilleFrac g₁ g₂ - liouvilleFrac h₁ h₂)`.
-/
noncomputable def canWeierstrassKappa (δ : ℝ) (g₁ h₁ g₂ h₂ : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  (-δ * 8 * Real.sqrt |deriv g₁ t₁ * deriv h₁ t₁ * deriv g₂ t₂ * deriv h₂ t₂| /
    |(g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)|) *
    (liouvilleFrac g₁ g₂ t₁ t₂ - liouvilleFrac h₁ h₂ t₁ t₂)

theorem canWeierstrassKappa_def (δ : ℝ) (g₁ h₁ g₂ h₂ : ℝ → ℝ) (t₁ t₂ : ℝ) :
    canWeierstrassKappa δ g₁ h₁ g₂ h₂ t₁ t₂ =
      (-δ * 8 * Real.sqrt |deriv g₁ t₁ * deriv h₁ t₁ * deriv g₂ t₂ * deriv h₂ t₂| /
        |(g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)|) *
        (liouvilleFrac g₁ g₂ t₁ t₂ - liouvilleFrac h₁ h₂ t₁ t₂) := rfl

private lemma natF_prefactor_eq_can_prefactor {ω₁ ω₂ δ : ℝ} {g₁ h₁ g₂ h₂ : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hδ : δ = 1 ∨ δ = -1)
    (hsign : -ω₁ * ω₂ * (g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂) =
      δ * |(g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)|)
    (hgh₁' : deriv g₁ t₁ * deriv h₁ t₁ ≠ 0) (hgh₂' : deriv g₂ t₂ * deriv h₂ t₂ ≠ 0)
    (hg_ne : g₁ t₁ ≠ g₂ t₂) (hh_ne : h₁ t₁ ≠ h₂ t₂) :
    2 / (weierstrassNatF ω₁ (deriv g₁ t₁) (deriv h₁ t₁) *
          weierstrassNatF ω₂ (deriv g₂ t₂) (deriv h₂ t₂) *
          (g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)) =
      -δ * 8 * Real.sqrt |deriv g₁ t₁ * deriv h₁ t₁ * deriv g₂ t₂ * deriv h₂ t₂| /
        |(g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)| := by
  have hsqrt : Real.sqrt |deriv g₁ t₁ * deriv h₁ t₁| * Real.sqrt |deriv g₂ t₂ * deriv h₂ t₂| =
      Real.sqrt |deriv g₁ t₁ * deriv h₁ t₁ * deriv g₂ t₂ * deriv h₂ t₂| := by
    rw [← Real.sqrt_mul (abs_nonneg _), ← abs_mul]; congr 2; ring
  have hs₁ : Real.sqrt |deriv g₁ t₁ * deriv h₁ t₁| ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (abs_pos.mpr hgh₁')
  have hs₂ : Real.sqrt |deriv g₂ t₂ * deriv h₂ t₂| ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (abs_pos.mpr hgh₂')
  have habs_ne : |(g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)| ≠ 0 :=
    abs_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr hg_ne) (sub_ne_zero.mpr hh_ne))
  have hδ_ne : δ ≠ 0 := by rcases hδ with rfl | rfl <;> norm_num
  have hδsq : δ ^ 2 = 1 := by rcases hδ with rfl | rfl <;> norm_num
  have hprod_eq : ω₁ * ω₂ * (g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂) =
      -δ * |(g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)| := by linarith
  rw [weierstrassNatF_def, weierstrassNatF_def]
  have hlhs : 2 / ((ω₁ / (2 * Real.sqrt |deriv g₁ t₁ * deriv h₁ t₁|)) *
        (ω₂ / (2 * Real.sqrt |deriv g₂ t₂ * deriv h₂ t₂|)) *
        (g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)) =
      8 * (Real.sqrt |deriv g₁ t₁ * deriv h₁ t₁| * Real.sqrt |deriv g₂ t₂ * deriv h₂ t₂|) /
        (ω₁ * ω₂ * (g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)) := by
    have hprod_ne : ω₁ * ω₂ * (g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂) ≠ 0 := by
      rw [hprod_eq]; exact mul_ne_zero (neg_ne_zero.mpr hδ_ne) habs_ne
    field_simp [hs₁, hs₂, hprod_ne]
    ring
  rw [hlhs, hsqrt, hprod_eq]
  field_simp [habs_ne, hδ_ne]
  rw [hδsq, mul_one]

/-- Reduction of `weierstrassSurfaceK` to `canWeierstrassK` in canonical coordinates. -/
theorem weierstrassSurfaceK_eq_canWeierstrassK {ω₁ ω₂ δ : ℝ} {g₁ h₁ g₂ h₂ : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hδ : δ = 1 ∨ δ = -1)
    (hsign : -ω₁ * ω₂ * (g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂) =
      δ * |(g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)|)
    (hgh₁' : deriv g₁ t₁ * deriv h₁ t₁ ≠ 0) (hgh₂' : deriv g₂ t₂ * deriv h₂ t₂ ≠ 0)
    (hg_ne : g₁ t₁ ≠ g₂ t₂) (hh_ne : h₁ t₁ ≠ h₂ t₂) :
    weierstrassSurfaceK
        (fun s ↦ weierstrassNatF ω₁ (deriv g₁ s) (deriv h₁ s)) g₁ h₁
        (fun s ↦ weierstrassNatF ω₂ (deriv g₂ s) (deriv h₂ s)) g₂ h₂ t₁ t₂ =
      canWeierstrassK δ g₁ h₁ g₂ h₂ t₁ t₂ := by
  rw [weierstrassSurfaceK_def, canWeierstrassK_def,
    natF_prefactor_eq_can_prefactor hδ hsign hgh₁' hgh₂' hg_ne hh_ne]

/-- Reduction of `weierstrassSurfaceKappa` to `canWeierstrassKappa` in canonical coordinates. -/
theorem weierstrassSurfaceKappa_eq_canWeierstrassKappa {ω₁ ω₂ δ : ℝ} {g₁ h₁ g₂ h₂ : ℝ → ℝ}
    {t₁ t₂ : ℝ} (hδ : δ = 1 ∨ δ = -1)
    (hsign : -ω₁ * ω₂ * (g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂) =
      δ * |(g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)|)
    (hgh₁' : deriv g₁ t₁ * deriv h₁ t₁ ≠ 0) (hgh₂' : deriv g₂ t₂ * deriv h₂ t₂ ≠ 0)
    (hg_ne : g₁ t₁ ≠ g₂ t₂) (hh_ne : h₁ t₁ ≠ h₂ t₂) :
    weierstrassSurfaceKappa
        (fun s ↦ weierstrassNatF ω₁ (deriv g₁ s) (deriv h₁ s)) g₁ h₁
        (fun s ↦ weierstrassNatF ω₂ (deriv g₂ s) (deriv h₂ s)) g₂ h₂ t₁ t₂ =
      canWeierstrassKappa δ g₁ h₁ g₂ h₂ t₁ t₂ := by
  rw [weierstrassSurfaceKappa_def, canWeierstrassKappa_def,
    natF_prefactor_eq_can_prefactor hδ hsign hgh₁' hgh₂' hg_ne hh_ne]

private lemma sqrt_abs_liouvilleFrac_mul {g₁ h₁ g₂ h₂ : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hg_ne : g₁ t₁ ≠ g₂ t₂) (hh_ne : h₁ t₁ ≠ h₂ t₂) :
    Real.sqrt |liouvilleFrac g₁ g₂ t₁ t₂ * liouvilleFrac h₁ h₂ t₁ t₂| =
      Real.sqrt |deriv g₁ t₁ * deriv h₁ t₁ * deriv g₂ t₂ * deriv h₂ t₂| /
        |(g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)| := by
  have hg_sub : g₁ t₁ - g₂ t₂ ≠ 0 := sub_ne_zero.mpr hg_ne
  have hh_sub : h₁ t₁ - h₂ t₂ ≠ 0 := sub_ne_zero.mpr hh_ne
  rw [liouvilleFrac_def, liouvilleFrac_def,
    show (deriv g₁ t₁ * deriv g₂ t₂ / (g₁ t₁ - g₂ t₂) ^ 2) *
        (deriv h₁ t₁ * deriv h₂ t₂ / (h₁ t₁ - h₂ t₂) ^ 2) =
      (deriv g₁ t₁ * deriv h₁ t₁ * deriv g₂ t₂ * deriv h₂ t₂) /
        ((g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)) ^ 2 by field_simp [hg_sub, hh_sub],
    abs_div, Real.sqrt_div (abs_nonneg _), abs_sq, Real.sqrt_sq_eq_abs]

/-- Expression of `canWeierstrassK` purely in terms of `liouvilleFrac g₁ g₂` and
`liouvilleFrac h₁ h₂`. -/
theorem canWeierstrassK_eq_liouville (δ : ℝ) {g₁ h₁ g₂ h₂ : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hg_ne : g₁ t₁ ≠ g₂ t₂) (hh_ne : h₁ t₁ ≠ h₂ t₂) :
    canWeierstrassK δ g₁ h₁ g₂ h₂ t₁ t₂ =
      -8 * δ * Real.sqrt |liouvilleFrac g₁ g₂ t₁ t₂ * liouvilleFrac h₁ h₂ t₁ t₂| *
        (liouvilleFrac g₁ g₂ t₁ t₂ + liouvilleFrac h₁ h₂ t₁ t₂) := by
  rw [canWeierstrassK_def, sqrt_abs_liouvilleFrac_mul hg_ne hh_ne]
  ring

/-- Expression of `canWeierstrassKappa` purely in terms of `liouvilleFrac g₁ g₂` and
`liouvilleFrac h₁ h₂`. -/
theorem canWeierstrassKappa_eq_liouville (δ : ℝ) {g₁ h₁ g₂ h₂ : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hg_ne : g₁ t₁ ≠ g₂ t₂) (hh_ne : h₁ t₁ ≠ h₂ t₂) :
    canWeierstrassKappa δ g₁ h₁ g₂ h₂ t₁ t₂ =
      -8 * δ * Real.sqrt |liouvilleFrac g₁ g₂ t₁ t₂ * liouvilleFrac h₁ h₂ t₁ t₂| *
        (liouvilleFrac g₁ g₂ t₁ t₂ - liouvilleFrac h₁ h₂ t₁ t₂) := by
  rw [canWeierstrassKappa_def, sqrt_abs_liouvilleFrac_mul hg_ne hh_ne]
  ring

private lemma deriv_fun_neg (f : ℝ → ℝ) (t : ℝ) : deriv (fun s ↦ -f s) t = -deriv f t := by
  change deriv (-f) t = _; rw [deriv.neg]

private lemma liouvilleFrac_neg (f₁ f₂ : ℝ → ℝ) (t₁ t₂ : ℝ) :
    liouvilleFrac (fun t ↦ -f₁ t) (fun t ↦ -f₂ t) t₁ t₂ = liouvilleFrac f₁ f₂ t₁ t₂ := by
  simp only [liouvilleFrac_def, deriv_fun_neg]
  congr 1 <;> ring

/-- Replacing `(g_i, h_i)` with `(g_i, -h_i)` leaves `canWeierstrassK` unchanged. -/
theorem canWeierstrassK_neg_h (δ : ℝ) (g₁ h₁ g₂ h₂ : ℝ → ℝ) (t₁ t₂ : ℝ) :
    canWeierstrassK δ g₁ (fun t ↦ -h₁ t) g₂ (fun t ↦ -h₂ t) t₁ t₂ =
      canWeierstrassK δ g₁ h₁ g₂ h₂ t₁ t₂ := by
  simp only [canWeierstrassK_def, liouvilleFrac_neg, deriv_fun_neg]
  rw [show deriv g₁ t₁ * -deriv h₁ t₁ * deriv g₂ t₂ * -deriv h₂ t₂ =
      deriv g₁ t₁ * deriv h₁ t₁ * deriv g₂ t₂ * deriv h₂ t₂ by ring,
    show (g₁ t₁ - g₂ t₂) * (-h₁ t₁ - -h₂ t₂) = -((g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)) by ring,
    abs_neg]

/-- Replacing `(g_i, h_i)` with `(g_i, -h_i)` leaves `canWeierstrassKappa` unchanged. -/
theorem canWeierstrassKappa_neg_h (δ : ℝ) (g₁ h₁ g₂ h₂ : ℝ → ℝ) (t₁ t₂ : ℝ) :
    canWeierstrassKappa δ g₁ (fun t ↦ -h₁ t) g₂ (fun t ↦ -h₂ t) t₁ t₂ =
      canWeierstrassKappa δ g₁ h₁ g₂ h₂ t₁ t₂ := by
  simp only [canWeierstrassKappa_def, liouvilleFrac_neg, deriv_fun_neg]
  rw [show deriv g₁ t₁ * -deriv h₁ t₁ * deriv g₂ t₂ * -deriv h₂ t₂ =
      deriv g₁ t₁ * deriv h₁ t₁ * deriv g₂ t₂ * deriv h₂ t₂ by ring,
    show (g₁ t₁ - g₂ t₂) * (-h₁ t₁ - -h₂ t₂) = -((g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)) by ring,
    abs_neg]

/-- Replacing `(g_i, h_i)` with `(-g_i, h_i)` leaves `canWeierstrassK` unchanged. -/
theorem canWeierstrassK_neg_g (δ : ℝ) (g₁ h₁ g₂ h₂ : ℝ → ℝ) (t₁ t₂ : ℝ) :
    canWeierstrassK δ (fun t ↦ -g₁ t) h₁ (fun t ↦ -g₂ t) h₂ t₁ t₂ =
      canWeierstrassK δ g₁ h₁ g₂ h₂ t₁ t₂ := by
  simp only [canWeierstrassK_def, liouvilleFrac_neg, deriv_fun_neg]
  rw [show -deriv g₁ t₁ * deriv h₁ t₁ * -deriv g₂ t₂ * deriv h₂ t₂ =
      deriv g₁ t₁ * deriv h₁ t₁ * deriv g₂ t₂ * deriv h₂ t₂ by ring,
    show (-g₁ t₁ - -g₂ t₂) * (h₁ t₁ - h₂ t₂) = -((g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)) by ring,
    abs_neg]

/-- Replacing `(g_i, h_i)` with `(-g_i, h_i)` leaves `canWeierstrassKappa` unchanged. -/
theorem canWeierstrassKappa_neg_g (δ : ℝ) (g₁ h₁ g₂ h₂ : ℝ → ℝ) (t₁ t₂ : ℝ) :
    canWeierstrassKappa δ (fun t ↦ -g₁ t) h₁ (fun t ↦ -g₂ t) h₂ t₁ t₂ =
      canWeierstrassKappa δ g₁ h₁ g₂ h₂ t₁ t₂ := by
  simp only [canWeierstrassKappa_def, liouvilleFrac_neg, deriv_fun_neg]
  rw [show -deriv g₁ t₁ * deriv h₁ t₁ * -deriv g₂ t₂ * deriv h₂ t₂ =
      deriv g₁ t₁ * deriv h₁ t₁ * deriv g₂ t₂ * deriv h₂ t₂ by ring,
    show (-g₁ t₁ - -g₂ t₂) * (h₁ t₁ - h₂ t₂) = -((g₁ t₁ - g₂ t₂) * (h₁ t₁ - h₂ t₂)) by ring,
    abs_neg]

end CanonicalWeierstrassRepresentation

/-! ### 4. Enneper-Type Minimal Lorentz Surfaces -/

section EnneperSurfaces

/-- General Enneper-type Lorentz surface generated by `(enneperNullCurve ω₁ k₁ l₁,
enneperNullCurve ω₂ k₂ l₂)`. -/
noncomputable def enneperSurface (ω₁ k₁ l₁ ω₂ k₂ l₂ : ℝ) : ℝ × ℝ → Fin 4 → ℝ :=
  isoSplitting (enneperNullCurve ω₁ k₁ l₁) (enneperNullCurve ω₂ k₂ l₂)

theorem enneperSurface_def (ω₁ k₁ l₁ ω₂ k₂ l₂ : ℝ) :
    enneperSurface ω₁ k₁ l₁ ω₂ k₂ l₂ =
      isoSplitting (enneperNullCurve ω₁ k₁ l₁) (enneperNullCurve ω₂ k₂ l₂) := rfl

/-- Open domain in `(u, v)`-coordinates where `(ω₁, ω₂)` makes `coeffE < 0` for
`enneperSurface ω₁ k₁ l₁ ω₂ k₂ l₂`, namely
`0 < ω₁ * ω₂ * (k₁ * (u + v) - k₂ * (u - v)) * (l₁ * (u + v) - l₂ * (u - v))`. -/
def enneperNegEDomain (ω₁ k₁ l₁ ω₂ k₂ l₂ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ |
    0 < ω₁ * ω₂ * (k₁ * (p.1 + p.2) - k₂ * (p.1 - p.2)) *
      (l₁ * (p.1 + p.2) - l₂ * (p.1 - p.2))}

theorem enneperNegEDomain_def (ω₁ k₁ l₁ ω₂ k₂ l₂ : ℝ) :
    enneperNegEDomain ω₁ k₁ l₁ ω₂ k₂ l₂ =
      {p : ℝ × ℝ |
        0 < ω₁ * ω₂ * (k₁ * (p.1 + p.2) - k₂ * (p.1 - p.2)) *
          (l₁ * (p.1 + p.2) - l₂ * (p.1 - p.2))} := rfl

@[simp, grind =] theorem mem_enneperNegEDomain_iff {ω₁ k₁ l₁ ω₂ k₂ l₂ : ℝ} {p : ℝ × ℝ} :
    p ∈ enneperNegEDomain ω₁ k₁ l₁ ω₂ k₂ l₂ ↔
      0 < ω₁ * ω₂ * (k₁ * (p.1 + p.2) - k₂ * (p.1 - p.2)) *
        (l₁ * (p.1 + p.2) - l₂ * (p.1 - p.2)) := Iff.rfl

theorem isOpen_enneperNegEDomain (ω₁ k₁ l₁ ω₂ k₂ l₂ : ℝ) :
    IsOpen (enneperNegEDomain ω₁ k₁ l₁ ω₂ k₂ l₂) := by
  refine isOpen_lt continuous_const ?_
  have ht₁ : Continuous (fun p : ℝ × ℝ ↦ p.1 + p.2) := continuous_fst.add continuous_snd
  have ht₂ : Continuous (fun p : ℝ × ℝ ↦ p.1 - p.2) := continuous_fst.sub continuous_snd
  exact ((continuous_const.mul ((continuous_const.mul ht₁).sub (continuous_const.mul ht₂))).mul
    ((continuous_const.mul ht₁).sub (continuous_const.mul ht₂)))

/-- Concrete Type I Enneper minimal Lorentz surface corresponding to `(α_{2,1}, α_{1,2})`. -/
noncomputable def enneperSurface1 (ω₁ ω₂ : ℝ) : ℝ × ℝ → Fin 4 → ℝ :=
  enneperSurface ω₁ 2 1 ω₂ 1 2

/-- Concrete Type II Enneper minimal Lorentz surface corresponding to `(α_{2,-1}, α_{1,-2})`. -/
noncomputable def enneperSurface2 (ω₁ ω₂ : ℝ) : ℝ × ℝ → Fin 4 → ℝ :=
  enneperSurface ω₁ 2 (-1) ω₂ 1 (-2)

/-- Concrete Type III Enneper minimal Lorentz surface corresponding to `(α_{2,1}, α_{1,-2})`. -/
noncomputable def enneperSurface3 (ω₁ ω₂ : ℝ) : ℝ × ℝ → Fin 4 → ℝ :=
  enneperSurface ω₁ 2 1 ω₂ 1 (-2)

theorem enneperSurface1_def (ω₁ ω₂ : ℝ) :
    enneperSurface1 ω₁ ω₂ = enneperSurface ω₁ 2 1 ω₂ 1 2 := rfl
theorem enneperSurface2_def (ω₁ ω₂ : ℝ) :
    enneperSurface2 ω₁ ω₂ = enneperSurface ω₁ 2 (-1) ω₂ 1 (-2) := rfl
theorem enneperSurface3_def (ω₁ ω₂ : ℝ) :
    enneperSurface3 ω₁ ω₂ = enneperSurface ω₁ 2 1 ω₂ 1 (-2) := rfl

private lemma isNaturalParamOn_enneperNullCurve {ω₀ k l : ℝ} (hω : ω₀ = 1 ∨ ω₀ = -1)
    (hk : k ≠ 0) (hl : l ≠ 0) : IsNaturalParamOn (enneperNullCurve ω₀ k l) Set.univ := by
  have hcd := (contDiff_enneperNullCurve ω₀ k l).contDiffOn (s := Set.univ)
  have hn : IsNullCurveOn (enneperNullCurve ω₀ k l) Set.univ := ⟨isOpen_univ,
    hcd.of_le (by simp), fun t _ ↦ ⟨r42Quad_deriv_enneperNullCurve ω₀ k l t, by
      rw [deriv_enneperNullCurve, enneperNullCurveDeriv_eq_weierstrassNatNullDeriv,
        weierstrassNatNullDeriv_def, weierstrassNullDeriv_ne_zero_iff]
      have hdg : deriv (fun s ↦ k * s) t = k := by simp
      have hdh : deriv (fun s ↦ l * s) t = l := by simp
      rw [hdg, hdh]; exact weierstrassNatF_ne_zero hω (mul_ne_zero hk hl)⟩⟩
  refine ⟨⟨hn, fun t _ ↦ ?_⟩, fun t _ ↦ ?_⟩
  · rw [r42Quad_second_deriv_enneperNullCurve hω hk hl t]; split_ifs <;> norm_num
  · rw [r42Quad_second_deriv_enneperNullCurve hω hk hl t]; split_ifs <;> norm_num

/-- General properties of `enneperSurface ω₁ k₁ l₁ ω₂ k₂ l₂` on `enneperNegEDomain`: globally
`C^∞`, minimal Lorentz surface with `coeffE < 0` on `enneperNegEDomain`, and in canonical
isothermal coordinates whenever `k₁ * l₁ < 0 → k₂ * l₂ < 0`. -/
theorem isMinimalSurfaceOn_enneperSurface {ω₁ k₁ l₁ ω₂ k₂ l₂ : ℝ}
    (hω₁ : ω₁ = 1 ∨ ω₁ = -1) (hω₂ : ω₂ = 1 ∨ ω₂ = -1)
    (hk₁ : k₁ ≠ 0) (hl₁ : l₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hl₂ : l₂ ≠ 0) :
    let D := enneperNegEDomain ω₁ k₁ l₁ ω₂ k₂ l₂
    ContDiff ℝ ∞ (enneperSurface ω₁ k₁ l₁ ω₂ k₂ l₂) ∧
    IsMinimalSurfaceOn (enneperSurface ω₁ k₁ l₁ ω₂ k₂ l₂) D ∧
    (∀ p ∈ D, coeffE (enneperSurface ω₁ k₁ l₁ ω₂ k₂ l₂) p < 0) ∧
    ((k₁ * l₁ < 0 → k₂ * l₂ < 0) →
      ∀ p : ℝ × ℝ, IsCanonicalIsothermalAt (enneperSurface ω₁ k₁ l₁ ω₂ k₂ l₂) p) := by
  intro D
  have hcd₁ := contDiff_enneperNullCurve ω₁ k₁ l₁
  have hcd₂ := contDiff_enneperNullCurve ω₂ k₂ l₂
  have hcd_surf : ContDiff ℝ ∞ (enneperSurface ω₁ k₁ l₁ ω₂ k₂ l₂) :=
    (((hcd₁.comp (contDiff_fst.add contDiff_snd)).add
      (hcd₂.comp (contDiff_fst.sub contDiff_snd))).const_smul (2⁻¹ : ℝ))
  have hE_neg : ∀ p ∈ D, coeffE (enneperSurface ω₁ k₁ l₁ ω₂ k₂ l₂) p < 0 := by
    intro p hp
    rw [mem_enneperNegEDomain_iff] at hp
    have hd₁ := (hcd₁.differentiable (by simp)) (p.1 + p.2)
    have hd₂ := (hcd₂.differentiable (by simp)) (p.1 - p.2)
    have hr₁ : deriv (enneperNullCurve ω₁ k₁ l₁) (p.1 + p.2) =
        weierstrassNatNullDeriv ω₁ (fun s ↦ k₁ * s) (fun s ↦ l₁ * s) (p.1 + p.2) := by
      rw [deriv_enneperNullCurve, enneperNullCurveDeriv_eq_weierstrassNatNullDeriv]
    have hr₂ : deriv (enneperNullCurve ω₂ k₂ l₂) (p.1 - p.2) =
        weierstrassNatNullDeriv ω₂ (fun s ↦ k₂ * s) (fun s ↦ l₂ * s) (p.1 - p.2) := by
      rw [deriv_enneperNullCurve, enneperNullCurveDeriv_eq_weierstrassNatNullDeriv]
    have hdk₁ : deriv (fun s ↦ k₁ * s) (p.1 + p.2) = k₁ := by simp
    have hdl₁ : deriv (fun s ↦ l₁ * s) (p.1 + p.2) = l₁ := by simp
    have hdk₂ : deriv (fun s ↦ k₂ * s) (p.1 - p.2) = k₂ := by simp
    have hdl₂ : deriv (fun s ↦ l₂ * s) (p.1 - p.2) = l₂ := by simp
    have hg_ne : k₁ * (p.1 + p.2) ≠ k₂ * (p.1 - p.2) := fun heq ↦ by
      rw [heq, sub_self, mul_zero, zero_mul] at hp; exact lt_irrefl 0 hp
    have hh_ne : l₁ * (p.1 + p.2) ≠ l₂ * (p.1 - p.2) := fun heq ↦ by
      rw [heq, sub_self, mul_zero] at hp; exact lt_irrefl 0 hp
    have hE := (coeffE_isoSplitting_of_canWeierstrass hω₁ hω₂ hd₁ hd₂ hr₁ hr₂
      (by rw [hdk₁, hdl₁]; exact mul_ne_zero hk₁ hl₁)
      (by rw [hdk₂, hdl₂]; exact mul_ne_zero hk₂ hl₂) hg_ne hh_ne).1
    rw [enneperSurface_def, hE, hdk₁, hdl₁, hdk₂, hdl₂]
    have hnum_neg : -ω₁ * ω₂ * (k₁ * (p.1 + p.2) - k₂ * (p.1 - p.2)) *
        (l₁ * (p.1 + p.2) - l₂ * (p.1 - p.2)) < 0 := by linarith
    have hden_pos : 0 < 4 * Real.sqrt |k₁ * l₁ * k₂ * l₂| :=
      mul_pos (by norm_num) (Real.sqrt_pos.mpr (abs_pos.mpr
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hk₁ hl₁) hk₂) hl₂)))
    exact div_neg_of_neg_of_pos hnum_neg hden_pos
  have hmin : IsMinimalSurfaceOn (enneperSurface ω₁ k₁ l₁ ω₂ k₂ l₂) D := by
    refine ⟨⟨isOpen_enneperNegEDomain _ _ _ _ _ _,
      (hcd_surf.contDiffOn).of_le (by simp), fun p hp ↦ ?_⟩, fun p _ ↦ ?_⟩
    · rcases p with ⟨u, v⟩
      have hd₁ := (hcd₁.differentiable (by simp)) (u + v)
      have hd₂ := (hcd₂.differentiable (by simp)) (u - v)
      have hn₁ := r42Quad_deriv_enneperNullCurve ω₁ k₁ l₁ (u + v)
      have hn₂ := r42Quad_deriv_enneperNullCurve ω₂ k₂ l₂ (u - v)
      have hE := coeffE_isoSplitting_of_null hd₁ hd₂ hn₁ hn₂
      have hEnz : coeffE (enneperSurface ω₁ k₁ l₁ ω₂ k₂ l₂) (u, v) ≠ 0 := (hE_neg (u, v) hp).ne
      rw [enneperSurface_def] at hEnz ⊢
      exact (isIsothermalAt_isoSplitting_iff hd₁ hd₂).mpr
        ⟨hn₁, hn₂, fun h0 ↦ hEnz (by rw [hE, h0, mul_zero])⟩
    · rcases p with ⟨u, v⟩
      exact hypLaplacian_isoSplitting ((hcd₁.of_le (by simp)).contDiffAt)
        ((hcd₂.of_le (by simp)).contDiffAt)
  refine ⟨hcd_surf, hmin, hE_neg, fun hord p ↦ ?_⟩
  have hnat₁ := isNaturalParamOn_enneperNullCurve hω₁ hk₁ hl₁
  have hnat₂ := isNaturalParamOn_enneperNullCurve hω₂ hk₂ hl₂
  have hcan_trop : IsCanonicalIsotropicOn (enneperNullCurve ω₁ k₁ l₁)
      (enneperNullCurve ω₂ k₂ l₂) Set.univ Set.univ := ⟨hnat₁, hnat₂, fun t₁ _ t₂ _ h1 ↦ by
    rw [r42Quad_second_deriv_enneperNullCurve hω₁ hk₁ hl₁ t₁] at h1
    split_ifs at h1 with hs₁
    · norm_num at h1
    · have hn : k₁ * l₁ < 0 := lt_of_le_of_ne (not_lt.mp hs₁) (mul_ne_zero hk₁ hl₁)
      rw [r42Quad_second_deriv_enneperNullCurve hω₂ hk₂ hl₂ t₂,
        ite_eq_right_iff.mpr fun hp₂ ↦ absurd hp₂ (hord hn).not_gt]⟩
  exact (isCanonicalIsothermal_iff_isCanonicalIsotropic isOpen_univ isOpen_univ
    ⟨0, trivial⟩ ⟨0, trivial⟩ hnat₁.1.1 hnat₂.1.1).mpr hcan_trop p ⟨trivial, trivial⟩

/-- `enneperSurface1 ω₁ ω₂` (`ω_i = ±1`) is a smooth minimal Lorentz surface of **first type** in
canonical isothermal coordinates with `coeffE < 0` on `enneperNegEDomain ω₁ 2 1 ω₂ 1 2` (nonempty,
e.g. `(1, 1) ∈ enneperNegEDomain 1 2 1 1 1 2`). -/
theorem isMinimalSurfaceOn_enneperSurface1 {ω₁ ω₂ : ℝ}
    (hω₁ : ω₁ = 1 ∨ ω₁ = -1) (hω₂ : ω₂ = 1 ∨ ω₂ = -1) :
    let D := enneperNegEDomain ω₁ 2 1 ω₂ 1 2
    ((1 : ℝ), (1 : ℝ)) ∈ enneperNegEDomain 1 2 1 1 1 2 ∧
    ContDiff ℝ ∞ (enneperSurface1 ω₁ ω₂) ∧
    IsMinimalSurfaceOn (enneperSurface1 ω₁ ω₂) D ∧
    ∀ p ∈ D, coeffE (enneperSurface1 ω₁ ω₂) p < 0 ∧
      IsCanonicalIsothermalAt (enneperSurface1 ω₁ ω₂) p ∧
      IsFirstTypeAt (enneperSurface1 ω₁ ω₂) p := by
  obtain ⟨hcd, hmin, hE, hcan⟩ := isMinimalSurfaceOn_enneperSurface hω₁ hω₂
    (by norm_num : (2 : ℝ) ≠ 0) one_ne_zero one_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
  refine ⟨by simp [mem_enneperNegEDomain_iff], hcd, hmin, fun p hp ↦
    ⟨hE p hp, hcan (by norm_num) p, ?_⟩⟩
  rcases p with ⟨u, v⟩
  rw [enneperSurface1_def, enneperSurface_def, isFirstTypeAt_isoSplitting_iff
    (((contDiff_enneperNullCurve ω₁ 2 1).of_le (by simp)).contDiffAt)
    (((contDiff_enneperNullCurve ω₂ 1 2).of_le (by simp)).contDiffAt),
    r42Quad_second_deriv_enneperNullCurve hω₁ (by norm_num) one_ne_zero,
    r42Quad_second_deriv_enneperNullCurve hω₂ one_ne_zero (by norm_num)]
  norm_num

/-- `enneperSurface2 ω₁ ω₂` (`ω_i = ±1`) is a smooth minimal Lorentz surface of **second type** in
canonical isothermal coordinates with `coeffE < 0` on `enneperNegEDomain ω₁ 2 (-1) ω₂ 1 (-2)`
(nonempty, e.g. `(1, 0) ∈ enneperNegEDomain 1 2 (-1) 1 1 (-2)`). -/
theorem isMinimalSurfaceOn_enneperSurface2 {ω₁ ω₂ : ℝ}
    (hω₁ : ω₁ = 1 ∨ ω₁ = -1) (hω₂ : ω₂ = 1 ∨ ω₂ = -1) :
    let D := enneperNegEDomain ω₁ 2 (-1) ω₂ 1 (-2)
    ((1 : ℝ), (0 : ℝ)) ∈ enneperNegEDomain 1 2 (-1) 1 1 (-2) ∧
    ContDiff ℝ ∞ (enneperSurface2 ω₁ ω₂) ∧
    IsMinimalSurfaceOn (enneperSurface2 ω₁ ω₂) D ∧
    ∀ p ∈ D, coeffE (enneperSurface2 ω₁ ω₂) p < 0 ∧
      IsCanonicalIsothermalAt (enneperSurface2 ω₁ ω₂) p ∧
      IsSecondTypeAt (enneperSurface2 ω₁ ω₂) p := by
  obtain ⟨hcd, hmin, hE, hcan⟩ := isMinimalSurfaceOn_enneperSurface hω₁ hω₂
    (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (-1 : ℝ) ≠ 0)
    one_ne_zero (by norm_num : (-2 : ℝ) ≠ 0)
  refine ⟨by simp [mem_enneperNegEDomain_iff], hcd, hmin, fun p hp ↦
    ⟨hE p hp, hcan (by norm_num) p, ?_⟩⟩
  rcases p with ⟨u, v⟩
  rw [enneperSurface2_def, enneperSurface_def, isSecondTypeAt_isoSplitting_iff
    (((contDiff_enneperNullCurve ω₁ 2 (-1)).of_le (by simp)).contDiffAt)
    (((contDiff_enneperNullCurve ω₂ 1 (-2)).of_le (by simp)).contDiffAt),
    r42Quad_second_deriv_enneperNullCurve hω₁ (by norm_num) (by norm_num),
    r42Quad_second_deriv_enneperNullCurve hω₂ one_ne_zero (by norm_num)]
  norm_num

/-- `enneperSurface3 ω₁ ω₂` (`ω_i = ±1`) is a smooth minimal Lorentz surface of **third type** in
canonical isothermal coordinates with `coeffE < 0` on `enneperNegEDomain ω₁ 2 1 ω₂ 1 (-2)`
(nonempty, e.g. `(1, 1) ∈ enneperNegEDomain 1 2 1 1 1 (-2)`). -/
theorem isMinimalSurfaceOn_enneperSurface3 {ω₁ ω₂ : ℝ}
    (hω₁ : ω₁ = 1 ∨ ω₁ = -1) (hω₂ : ω₂ = 1 ∨ ω₂ = -1) :
    let D := enneperNegEDomain ω₁ 2 1 ω₂ 1 (-2)
    ((1 : ℝ), (1 : ℝ)) ∈ enneperNegEDomain 1 2 1 1 1 (-2) ∧
    ContDiff ℝ ∞ (enneperSurface3 ω₁ ω₂) ∧
    IsMinimalSurfaceOn (enneperSurface3 ω₁ ω₂) D ∧
    ∀ p ∈ D, coeffE (enneperSurface3 ω₁ ω₂) p < 0 ∧
      IsCanonicalIsothermalAt (enneperSurface3 ω₁ ω₂) p ∧
      IsThirdTypeAt (enneperSurface3 ω₁ ω₂) p := by
  obtain ⟨hcd, hmin, hE, hcan⟩ := isMinimalSurfaceOn_enneperSurface hω₁ hω₂
    (by norm_num : (2 : ℝ) ≠ 0) one_ne_zero one_ne_zero (by norm_num : (-2 : ℝ) ≠ 0)
  refine ⟨by simp [mem_enneperNegEDomain_iff], hcd, hmin, fun p hp ↦
    ⟨hE p hp, hcan (by norm_num) p, ?_⟩⟩
  rcases p with ⟨u, v⟩
  rw [enneperSurface3_def, enneperSurface_def, isThirdTypeAt_isoSplitting_iff
    (((contDiff_enneperNullCurve ω₁ 2 1).of_le (by simp)).contDiffAt)
    (((contDiff_enneperNullCurve ω₂ 1 (-2)).of_le (by simp)).contDiffAt),
    r42Quad_second_deriv_enneperNullCurve hω₁ (by norm_num) one_ne_zero,
    r42Quad_second_deriv_enneperNullCurve hω₂ one_ne_zero (by norm_num)]
  norm_num

private lemma abs_cube_eq_abs_mul_sq (a b : ℝ) :
    |b * a| ^ 3 = |a * b| * a ^ 2 * b ^ 2 := by
  calc |b * a| ^ 3 = |b * a| * |b * a| ^ 2 := by ring
    _ = |b * a| * (b * a) ^ 2 := by rw [sq_abs]
    _ = |a * b| * a ^ 2 * b ^ 2 := by rw [mul_comm b a]; ring

/-- Explicit curvatures `K` and `κ` of the Type I Enneper surface (`δ = -1`, `E < 0`). -/
theorem enneperSurface1_curvatures {t₁ t₂ : ℝ}
    (ha : 2 * t₁ - t₂ ≠ 0) (hb : t₁ - 2 * t₂ ≠ 0) :
    canWeierstrassK (-1) (fun s ↦ 2 * s) (fun s ↦ 1 * s)
        (fun s ↦ 1 * s) (fun s ↦ 2 * s) t₁ t₂ =
      (32 * (t₁ - 2 * t₂) ^ 2 + 32 * (2 * t₁ - t₂) ^ 2) /
        |(t₁ - 2 * t₂) * (2 * t₁ - t₂)| ^ 3 ∧
    canWeierstrassKappa (-1) (fun s ↦ 2 * s) (fun s ↦ 1 * s)
        (fun s ↦ 1 * s) (fun s ↦ 2 * s) t₁ t₂ =
      (32 * (t₁ - 2 * t₂) ^ 2 - 32 * (2 * t₁ - t₂) ^ 2) /
        |(t₁ - 2 * t₂) * (2 * t₁ - t₂)| ^ 3 := by
  have hd2 : ∀ t : ℝ, deriv (fun s : ℝ ↦ 2 * s) t = 2 := fun _ ↦ by simp
  have hab_abs : |(2 * t₁ - t₂) * (t₁ - 2 * t₂)| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero ha hb)
  have hsqrt4 : Real.sqrt |(2 : ℝ) * 1 * 1 * 2| = 2 := by
    rw [show |(2 : ℝ) * 1 * 1 * 2| = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [canWeierstrassK_def, canWeierstrassKappa_def, liouvilleFrac_def,
    one_mul, hd2, deriv_id'', hsqrt4, abs_cube_eq_abs_mul_sq (2 * t₁ - t₂) (t₁ - 2 * t₂)]
  constructor <;> field_simp [ha, hb, hab_abs] <;> ring

/-- Explicit curvatures `K` and `κ` of the Type II Enneper surface (`δ = -1`, `E < 0`), coinciding
with `enneperSurface1_curvatures` by the `(g_i, -h_i)` invariance of `canWeierstrassK` and
`canWeierstrassKappa`. -/
theorem enneperSurface2_curvatures {t₁ t₂ : ℝ}
    (ha : 2 * t₁ - t₂ ≠ 0) (hb : t₁ - 2 * t₂ ≠ 0) :
    canWeierstrassK (-1) (fun s ↦ 2 * s) (fun s ↦ (-1 : ℝ) * s)
        (fun s ↦ 1 * s) (fun s ↦ (-2 : ℝ) * s) t₁ t₂ =
      (32 * (t₁ - 2 * t₂) ^ 2 + 32 * (2 * t₁ - t₂) ^ 2) /
        |(t₁ - 2 * t₂) * (2 * t₁ - t₂)| ^ 3 ∧
    canWeierstrassKappa (-1) (fun s ↦ 2 * s) (fun s ↦ (-1 : ℝ) * s)
        (fun s ↦ 1 * s) (fun s ↦ (-2 : ℝ) * s) t₁ t₂ =
      (32 * (t₁ - 2 * t₂) ^ 2 - 32 * (2 * t₁ - t₂) ^ 2) /
        |(t₁ - 2 * t₂) * (2 * t₁ - t₂)| ^ 3 := by
  have hn1 : (fun s : ℝ ↦ (-1 : ℝ) * s) = fun s ↦ -(1 * s) := by ext s; ring
  have hn2 : (fun s : ℝ ↦ (-2 : ℝ) * s) = fun s ↦ -(2 * s) := by ext s; ring
  rw [hn1, hn2, canWeierstrassK_neg_h, canWeierstrassKappa_neg_h]
  exact enneperSurface1_curvatures ha hb

/-- Explicit curvatures `K` and `κ` of the Type III Enneper surface (`δ = -1`, `E < 0`). -/
theorem enneperSurface3_curvatures {t₁ t₂ : ℝ}
    (ha : 2 * t₁ - t₂ ≠ 0) (hc : t₁ + 2 * t₂ ≠ 0) :
    canWeierstrassK (-1) (fun s ↦ 2 * s) (fun s ↦ 1 * s)
        (fun s ↦ 1 * s) (fun s ↦ (-2 : ℝ) * s) t₁ t₂ =
      (32 * (t₁ + 2 * t₂) ^ 2 - 32 * (2 * t₁ - t₂) ^ 2) /
        |(t₁ + 2 * t₂) * (2 * t₁ - t₂)| ^ 3 ∧
    canWeierstrassKappa (-1) (fun s ↦ 2 * s) (fun s ↦ 1 * s)
        (fun s ↦ 1 * s) (fun s ↦ (-2 : ℝ) * s) t₁ t₂ =
      (32 * (t₁ + 2 * t₂) ^ 2 + 32 * (2 * t₁ - t₂) ^ 2) /
        |(t₁ + 2 * t₂) * (2 * t₁ - t₂)| ^ 3 := by
  have hd2 : ∀ t : ℝ, deriv (fun s : ℝ ↦ 2 * s) t = 2 := fun _ ↦ by simp
  have hdm2 : ∀ t : ℝ, deriv (fun s : ℝ ↦ (-2 : ℝ) * s) t = -2 := fun _ ↦ by simp
  have hsub : t₁ - (-2 : ℝ) * t₂ = t₁ + 2 * t₂ := by ring
  have hac_abs : |(2 * t₁ - t₂) * (t₁ + 2 * t₂)| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero ha hc)
  have hsqrt4 : Real.sqrt |(2 : ℝ) * 1 * 1 * (-2)| = 2 := by
    rw [show |(2 : ℝ) * 1 * 1 * (-2)| = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [canWeierstrassK_def, canWeierstrassKappa_def, liouvilleFrac_def,
    one_mul, hd2, hdm2, deriv_id'', hsub, hsqrt4,
    abs_cube_eq_abs_mul_sq (2 * t₁ - t₂) (t₁ + 2 * t₂)]
  constructor <;> field_simp [ha, hc, hac_abs] <;> ring

end EnneperSurfaces

end Papers.arxiv_2108_00585
