module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatma Almaz, Mihriban Alyamaç Külahcı, "The
   Clairaut's theorem on rotational surfaces in pseudo Euclidean 4-space with index 2",
   arXiv:2108.00224, https://arxiv.org/abs/2108.00224. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00224.RotationalSurfacesCore
public import Papers.arxiv_2108_00224.RotationalSurface14
public import Papers.arxiv_2108_00224.RotationalSurface23

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rotational Surfaces, Moving Frames, and Curvature in `E_2^4`

This module re-exports the Killing rotation generators, general rotational maps, shared
moving-frame curvature infrastructure, and planar surfaces `S_{14}` and `S_{23}`, and formalizes
Section 2, Theorem 3(3) of `arXiv:2108.00224` for the planar-profile elliptic rotational surface
`S_{56}(β(t), θ(t), s)` in `E_2^4`.

## Main declarations

- Re-exported from `RotationalSurfacesCore`, `RotationalSurface14`, `RotationalSurface23`:
  - `omega1`..`omega6`, `s14General`, `s23General`, `s56General`, and their `killingFlow24`
    characterizations
  - `surfaceHCoeff`, `surfaceSecondFFExt`, `surfaceCurvExt`, `satisfiesGaussEq_surfaceCurvExt`,
    `surfaceGaussianCurvature_surfaceCurvExt`, `meanCurvVec`
  - `s14Surface`, `s14Frame`, `s14GaussianCurvature_eq`, `s14MeanCurvVec_eq`
  - `s23Surface`, `s23E3Paper`, `s23E4Paper`, `s23Frame`, `s23GaussianCurvature_eq`,
    `s23MeanCurvVec_eq`
- Planar rotational surface `S_{56}` formalized in this file:
  - `s56Surface`, `s56Surface_eq_s56General`, `s56ScaleA`, `s56ScaleB`, `s56Scale`, `s56Frame`,
    `s56Sign`
  - `coordPartial_s56Surface`, `isPseudoOrthonormalFrame_s56Frame`, `isSymmetricSecondFF_s56HCoeff`,
    `e24Inner_coordPartial_s56UnitTangent_eq_surfaceHCoeff`
  - `s56GaussianCurvature_eq`, `s56MeanCurvVec_eq`, `s56_nonvacuity_witness`

## Source correspondence

- `main.tex` (`arXiv:2108.00224`, lines 408--454):
  Section 2, Theorem 3(3), curvature and adapted moving frame of `S_{56}`.

## Formalization notes

In `main.tex`, Section 2, Theorem 3(3) (`arXiv:2108.00224`,
lines 425--444), the printed `K` and `H` formulas omit the `A₃²`, `B₃²` scale factors (`K` prints
`A₃²` and `B₃²` in place of `A₃⁴ B₃²` and `A₃² B₃⁴`, and `H` prints `2 A₃`, `2 B₃` in place of
`2 A₃³`, `2 A₃² B₃`, `2 B₃³`), negate the first term of `K` and place a spurious square on
`(f₄' f₂ β̇² - f₂' f₄ θ̇²)` in the second term of `K`, and print the opposite sign on the first
`e_4` term `(f₄' f₂ β̇² - f₂' f₄ θ̇²)` of `H`. `s56GaussianCurvature_eq` and `s56MeanCurvVec_eq`
prove the exact repaired formulas.
-/

@[expose] public section

open Bundle Filter Function Manifold Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Matrix Topology

noncomputable section

namespace Papers.arxiv_2108_00224

section Surface56

open Internal

private lemma hasDerivAt_vec4 {f0 f1 f2 f3 : ℝ → ℝ} {d0 d1 d2 d3 t : ℝ}
    (h0 : HasDerivAt f0 d0 t) (h1 : HasDerivAt f1 d1 t)
    (h2 : HasDerivAt f2 d2 t) (h3 : HasDerivAt f3 d3 t) :
    HasDerivAt (fun s ↦ ![f0 s, f1 s, f2 s, f3 s]) ![d0, d1, d2, d3] t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma hasDerivAt_cos_comp {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t) :
    HasDerivAt (fun s ↦ Real.cos (f s)) (-Real.sin (f t) * d) t := by
  simpa [Function.comp_def, neg_mul] using (Real.hasDerivAt_cos (f t)).comp t hf

private lemma hasDerivAt_sin_comp {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t) :
    HasDerivAt (fun s ↦ Real.sin (f s)) (Real.cos (f t) * d) t :=
  (Real.hasDerivAt_sin (f t)).comp t hf

private lemma contDiffAt_two_slice_hasDerivAt {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    (∀ᶠ u in 𝓝 t, HasDerivAt f (deriv f u) u) ∧
      HasDerivAt (deriv f) (deriv (deriv f) t) t := by
  obtain ⟨f', ⟨u, hu, hf'⟩, hf'cd⟩ :=
    (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (n := 1)).mp hf
  have hev : ∀ᶠ y in 𝓝 t, HasDerivAt f (deriv f y) y := by
    filter_upwards [hu] with y hy
    have hd := (hf' y hy).hasDerivAt
    rwa [hd.deriv]
  have hdeq : deriv f =ᶠ[𝓝 t] fun y ↦ f' y 1 := by
    filter_upwards [hu] with y hy
    exact (hf' y hy).hasDerivAt.deriv
  have hdf'1 : DifferentiableAt ℝ (fun y ↦ f' y 1) t :=
    (hf'cd.differentiableAt_one).clm_apply (differentiableAt_const (1 : ℝ))
  exact ⟨hev, (hdf'1.congr_of_eventuallyEq hdeq).hasDerivAt⟩

/-- Planar rotational surface `S₅₆(β(t), θ(t), s)` in `E_2^4` generated by `(Ω₅, Ω₆)` acting on
`(0, f₂(s), 0, f₄(s))`, parametrized by `p = ![t, s]`. -/
def s56Surface (f₂ f₄ β θ : ℝ → ℝ) (p : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![f₂ (p 1) * Real.sin (β (p 0)),
    f₂ (p 1) * Real.cos (β (p 0)),
    f₄ (p 1) * Real.sin (θ (p 0)),
    f₄ (p 1) * Real.cos (θ (p 0))]

theorem s56Surface_def (f₂ f₄ β θ : ℝ → ℝ) (p : Fin 2 → ℝ) :
    s56Surface f₂ f₄ β θ p =
      ![f₂ (p 1) * Real.sin (β (p 0)),
        f₂ (p 1) * Real.cos (β (p 0)),
        f₄ (p 1) * Real.sin (θ (p 0)),
        f₄ (p 1) * Real.cos (θ (p 0))] := rfl

theorem s56Surface_eq_s56General (f₂ f₄ β θ : ℝ → ℝ) (p : Fin 2 → ℝ) :
    s56Surface f₂ f₄ β θ p =
      s56General (fun s ↦ ![0, f₂ s, 0, f₄ s]) (β (p 0)) (θ (p 0)) (p 1) := by
  ext i; fin_cases i <;> simp [s56Surface_def, s56General_def]

/-- Metric scale factor `A₃ = √(f₄² θ̇² - f₂² β̇²)` along `∂_t S₅₆`. -/
def s56ScaleA (f₂ f₄ β θ : ℝ → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (f₄ (p 1) ^ 2 * deriv θ (p 0) ^ 2 - f₂ (p 1) ^ 2 * deriv β (p 0) ^ 2)

theorem s56ScaleA_def (f₂ f₄ β θ : ℝ → ℝ) (p : Fin 2 → ℝ) :
    s56ScaleA f₂ f₄ β θ p =
      Real.sqrt (f₄ (p 1) ^ 2 * deriv θ (p 0) ^ 2 - f₂ (p 1) ^ 2 * deriv β (p 0) ^ 2) := rfl

/-- Metric scale factor `B₃ = √(f₄'² - f₂'²)` along `∂_s S₅₆`. -/
def s56ScaleB (f₂ f₄ : ℝ → ℝ) (p : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (deriv f₄ (p 1) ^ 2 - deriv f₂ (p 1) ^ 2)

theorem s56ScaleB_def (f₂ f₄ : ℝ → ℝ) (p : Fin 2 → ℝ) :
    s56ScaleB f₂ f₄ p = Real.sqrt (deriv f₄ (p 1) ^ 2 - deriv f₂ (p 1) ^ 2) := rfl

/-- Scale vector `![A₃, B₃]` for `s56Surface`. -/
def s56Scale (f₂ f₄ β θ : ℝ → ℝ) (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![s56ScaleA f₂ f₄ β θ p, s56ScaleB f₂ f₄ p]

theorem s56Scale_def (f₂ f₄ β θ : ℝ → ℝ) (p : Fin 2 → ℝ) :
    s56Scale f₂ f₄ β θ p = ![s56ScaleA f₂ f₄ β θ p, s56ScaleB f₂ f₄ p] := rfl

/-- Adapted pseudo-orthonormal moving frame `{e₁, e₂, e₃, e₄}` along `s56Surface`. -/
def s56Frame (f₂ f₄ β θ : ℝ → ℝ) (p : Fin 2 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![(s56ScaleA f₂ f₄ β θ p)⁻¹ • PseudoEuclidean.coordPartial 0 (s56Surface f₂ f₄ β θ) p,
    (s56ScaleB f₂ f₄ p)⁻¹ • PseudoEuclidean.coordPartial 1 (s56Surface f₂ f₄ β θ) p,
    (s56ScaleA f₂ f₄ β θ p)⁻¹ •
      ![-(f₄ (p 1) * deriv θ (p 0) * Real.cos (β (p 0))),
        f₄ (p 1) * deriv θ (p 0) * Real.sin (β (p 0)),
        -(f₂ (p 1) * deriv β (p 0) * Real.cos (θ (p 0))),
        f₂ (p 1) * deriv β (p 0) * Real.sin (θ (p 0))],
    (s56ScaleB f₂ f₄ p)⁻¹ •
      ![deriv f₄ (p 1) * Real.sin (β (p 0)),
        deriv f₄ (p 1) * Real.cos (β (p 0)),
        deriv f₂ (p 1) * Real.sin (θ (p 0)),
        deriv f₂ (p 1) * Real.cos (θ (p 0))]]

theorem s56Frame_def (f₂ f₄ β θ : ℝ → ℝ) (p : Fin 2 → ℝ) :
    s56Frame f₂ f₄ β θ p =
      ![(s56ScaleA f₂ f₄ β θ p)⁻¹ • PseudoEuclidean.coordPartial 0 (s56Surface f₂ f₄ β θ) p,
        (s56ScaleB f₂ f₄ p)⁻¹ • PseudoEuclidean.coordPartial 1 (s56Surface f₂ f₄ β θ) p,
        (s56ScaleA f₂ f₄ β θ p)⁻¹ •
          ![-(f₄ (p 1) * deriv θ (p 0) * Real.cos (β (p 0))),
            f₄ (p 1) * deriv θ (p 0) * Real.sin (β (p 0)),
            -(f₂ (p 1) * deriv β (p 0) * Real.cos (θ (p 0))),
            f₂ (p 1) * deriv β (p 0) * Real.sin (θ (p 0))],
        (s56ScaleB f₂ f₄ p)⁻¹ •
          ![deriv f₄ (p 1) * Real.sin (β (p 0)),
            deriv f₄ (p 1) * Real.cos (β (p 0)),
            deriv f₂ (p 1) * Real.sin (θ (p 0)),
            deriv f₂ (p 1) * Real.cos (θ (p 0))]] := rfl

/-- Frame causal signature `![1, 1, -1, -1]` for `s56Frame` in `E_2^4`. -/
def s56Sign : Fin 4 → ℝ := ![1, 1, -1, -1]

theorem s56Sign_def : s56Sign = ![1, 1, -1, -1] := rfl

theorem isCausalSignVec_s56Sign : PseudoEuclidean.IsCausalSignVec s56Sign := fun i ↦ by
  fin_cases i <;> norm_num [s56Sign]

private lemma coordPartial_s56Surface_zero {f₂ f₄ β θ : ℝ → ℝ} {p : Fin 2 → ℝ}
    (hβ : DifferentiableAt ℝ β (p 0)) (hθ : DifferentiableAt ℝ θ (p 0)) :
    PseudoEuclidean.coordPartial 0 (s56Surface f₂ f₄ β θ) p =
      ![f₂ (p 1) * deriv β (p 0) * Real.cos (β (p 0)),
        -(f₂ (p 1) * deriv β (p 0) * Real.sin (β (p 0))),
        f₄ (p 1) * deriv θ (p 0) * Real.cos (θ (p 0)),
        -(f₄ (p 1) * deriv θ (p 0) * Real.sin (θ (p 0)))] := by
  have heq : (fun t ↦ s56Surface f₂ f₄ β θ (Function.update p 0 t)) =
      fun t ↦ ![f₂ (p 1) * Real.sin (β t), f₂ (p 1) * Real.cos (β t),
        f₄ (p 1) * Real.sin (θ t), f₄ (p 1) * Real.cos (θ t)] := by
    ext t i; simp [s56Surface_def]
  rw [PseudoEuclidean.coordPartial_def, heq]
  exact (hasDerivAt_vec4
    (((hasDerivAt_sin_comp hβ.hasDerivAt).const_mul (f₂ (p 1))).congr_deriv (by ring))
    (((hasDerivAt_cos_comp hβ.hasDerivAt).const_mul (f₂ (p 1))).congr_deriv (by ring))
    (((hasDerivAt_sin_comp hθ.hasDerivAt).const_mul (f₄ (p 1))).congr_deriv (by ring))
    (((hasDerivAt_cos_comp hθ.hasDerivAt).const_mul (f₄ (p 1))).congr_deriv (by ring))).deriv

private lemma coordPartial_s56Surface_one {f₂ f₄ β θ : ℝ → ℝ} {p : Fin 2 → ℝ}
    (hf₂ : DifferentiableAt ℝ f₂ (p 1)) (hf₄ : DifferentiableAt ℝ f₄ (p 1)) :
    PseudoEuclidean.coordPartial 1 (s56Surface f₂ f₄ β θ) p =
      ![deriv f₂ (p 1) * Real.sin (β (p 0)),
        deriv f₂ (p 1) * Real.cos (β (p 0)),
        deriv f₄ (p 1) * Real.sin (θ (p 0)),
        deriv f₄ (p 1) * Real.cos (θ (p 0))] := by
  have heq : (fun t ↦ s56Surface f₂ f₄ β θ (Function.update p 1 t)) =
      fun t ↦ ![f₂ t * Real.sin (β (p 0)), f₂ t * Real.cos (β (p 0)),
        f₄ t * Real.sin (θ (p 0)), f₄ t * Real.cos (θ (p 0))] := by
    ext t i; simp [s56Surface_def]
  rw [PseudoEuclidean.coordPartial_def, heq]
  exact (hasDerivAt_vec4 (hf₂.hasDerivAt.mul_const _) (hf₂.hasDerivAt.mul_const _)
    (hf₄.hasDerivAt.mul_const _) (hf₄.hasDerivAt.mul_const _)).deriv

/-- Coordinate partial derivatives of `s56Surface`. -/
theorem coordPartial_s56Surface {f₂ f₄ β θ : ℝ → ℝ} {p : Fin 2 → ℝ}
    (hf₂ : DifferentiableAt ℝ f₂ (p 1)) (hf₄ : DifferentiableAt ℝ f₄ (p 1))
    (hβ : DifferentiableAt ℝ β (p 0)) (hθ : DifferentiableAt ℝ θ (p 0)) :
    PseudoEuclidean.coordPartial 0 (s56Surface f₂ f₄ β θ) p =
        ![f₂ (p 1) * deriv β (p 0) * Real.cos (β (p 0)),
          -(f₂ (p 1) * deriv β (p 0) * Real.sin (β (p 0))),
          f₄ (p 1) * deriv θ (p 0) * Real.cos (θ (p 0)),
          -(f₄ (p 1) * deriv θ (p 0) * Real.sin (θ (p 0)))] ∧
      PseudoEuclidean.coordPartial 1 (s56Surface f₂ f₄ β θ) p =
        ![deriv f₂ (p 1) * Real.sin (β (p 0)),
          deriv f₂ (p 1) * Real.cos (β (p 0)),
          deriv f₄ (p 1) * Real.sin (θ (p 0)),
          deriv f₄ (p 1) * Real.cos (θ (p 0))] :=
  ⟨coordPartial_s56Surface_zero hβ hθ, coordPartial_s56Surface_one hf₂ hf₄⟩

/-- `s56Frame` is an adapted pseudo-orthonormal frame with causal signature `s56Sign` in `E_2^4`. -/
theorem isPseudoOrthonormalFrame_s56Frame {f₂ f₄ β θ : ℝ → ℝ} {p : Fin 2 → ℝ}
    (hf₂ : DifferentiableAt ℝ f₂ (p 1)) (hf₄ : DifferentiableAt ℝ f₄ (p 1))
    (hβ : DifferentiableAt ℝ β (p 0)) (hθ : DifferentiableAt ℝ θ (p 0))
    (hA : 0 < f₄ (p 1) ^ 2 * deriv θ (p 0) ^ 2 - f₂ (p 1) ^ 2 * deriv β (p 0) ^ 2)
    (hB : 0 < deriv f₄ (p 1) ^ 2 - deriv f₂ (p 1) ^ 2) :
    PseudoEuclidean.IsPseudoOrthonormalFrame e24Sign s56Sign (s56Frame f₂ f₄ β θ p) := by
  have hA2 : s56ScaleA f₂ f₄ β θ p ^ 2 =
      f₄ (p 1) ^ 2 * deriv θ (p 0) ^ 2 - f₂ (p 1) ^ 2 * deriv β (p 0) ^ 2 :=
    Real.sq_sqrt hA.le
  have hB2 : s56ScaleB f₂ f₄ p ^ 2 = deriv f₄ (p 1) ^ 2 - deriv f₂ (p 1) ^ 2 :=
    Real.sq_sqrt hB.le
  have hAne : s56ScaleA f₂ f₄ β θ p ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hBne : s56ScaleB f₂ f₄ p ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
  have hcb : Real.cos (β (p 0)) ^ 2 + Real.sin (β (p 0)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hct : Real.cos (θ (p 0)) ^ 2 + Real.sin (θ (p 0)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have h0 := coordPartial_s56Surface_zero (f₂ := f₂) (f₄ := f₄) hβ hθ
  have h1 := coordPartial_s56Surface_one (β := β) (θ := θ) hf₂ hf₄
  have hs0 : s56Frame f₂ f₄ β θ p 0 = (s56ScaleA f₂ f₄ β θ p)⁻¹ •
      ![f₂ (p 1) * deriv β (p 0) * Real.cos (β (p 0)),
        -(f₂ (p 1) * deriv β (p 0) * Real.sin (β (p 0))),
        f₄ (p 1) * deriv θ (p 0) * Real.cos (θ (p 0)),
        -(f₄ (p 1) * deriv θ (p 0) * Real.sin (θ (p 0)))] := by
    change (s56ScaleA f₂ f₄ β θ p)⁻¹ •
      PseudoEuclidean.coordPartial 0 (s56Surface f₂ f₄ β θ) p = _
    rw [h0]
  have hs1 : s56Frame f₂ f₄ β θ p 1 = (s56ScaleB f₂ f₄ p)⁻¹ •
      ![deriv f₂ (p 1) * Real.sin (β (p 0)),
        deriv f₂ (p 1) * Real.cos (β (p 0)),
        deriv f₄ (p 1) * Real.sin (θ (p 0)),
        deriv f₄ (p 1) * Real.cos (θ (p 0))] := by
    change (s56ScaleB f₂ f₄ p)⁻¹ •
      PseudoEuclidean.coordPartial 1 (s56Surface f₂ f₄ β θ) p = _
    rw [h1]
  have hs2 : s56Frame f₂ f₄ β θ p 2 = (s56ScaleA f₂ f₄ β θ p)⁻¹ •
      ![-(f₄ (p 1) * deriv θ (p 0) * Real.cos (β (p 0))),
        f₄ (p 1) * deriv θ (p 0) * Real.sin (β (p 0)),
        -(f₂ (p 1) * deriv β (p 0) * Real.cos (θ (p 0))),
        f₂ (p 1) * deriv β (p 0) * Real.sin (θ (p 0))] := rfl
  have hs3 : s56Frame f₂ f₄ β θ p 3 = (s56ScaleB f₂ f₄ p)⁻¹ •
      ![deriv f₄ (p 1) * Real.sin (β (p 0)),
        deriv f₄ (p 1) * Real.cos (β (p 0)),
        deriv f₂ (p 1) * Real.sin (θ (p 0)),
        deriv f₂ (p 1) * Real.cos (θ (p 0))] := rfl
  refine isPseudoOrthonormalFrame_fin4 isCausalSignVec_s56Sign ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hs0, e24Inner_smul_vec4]; change _ = (1 : ℝ)
    field_simp [hAne]; rw [hA2]
    linear_combination (f₄ (p 1) ^ 2 * deriv θ (p 0) ^ 2) * hct -
      (f₂ (p 1) ^ 2 * deriv β (p 0) ^ 2) * hcb
  · rw [hs1, e24Inner_smul_vec4]; change _ = (1 : ℝ)
    field_simp [hBne]; rw [hB2]
    linear_combination (deriv f₄ (p 1) ^ 2) * hct - (deriv f₂ (p 1) ^ 2) * hcb
  · rw [hs2, e24Inner_smul_vec4]; change _ = (-1 : ℝ)
    field_simp [hAne]; rw [hA2]
    linear_combination -(f₄ (p 1) ^ 2 * deriv θ (p 0) ^ 2) * hcb +
      (f₂ (p 1) ^ 2 * deriv β (p 0) ^ 2) * hct
  · rw [hs3, e24Inner_smul_vec4]; change _ = (-1 : ℝ)
    field_simp [hBne]; rw [hB2]
    linear_combination -(deriv f₄ (p 1) ^ 2) * hcb + (deriv f₂ (p 1) ^ 2) * hct
  · rw [hs0, hs1, e24Inner_smul_vec4]; ring
  · rw [hs0, hs2, e24Inner_smul_vec4]
    field_simp [hAne]
    linear_combination (f₂ (p 1) * f₄ (p 1) * deriv β (p 0) * deriv θ (p 0)) * hcb -
      (f₂ (p 1) * f₄ (p 1) * deriv β (p 0) * deriv θ (p 0)) * hct
  · rw [hs0, hs3, e24Inner_smul_vec4]; ring
  · rw [hs1, hs2, e24Inner_smul_vec4]; ring
  · rw [hs1, hs3, e24Inner_smul_vec4]
    field_simp [hBne]
    linear_combination -(deriv f₂ (p 1) * deriv f₄ (p 1)) * hcb +
      (deriv f₂ (p 1) * deriv f₄ (p 1)) * hct
  · rw [hs2, hs3, e24Inner_smul_vec4]; ring

private lemma hasDerivAt_s56_cp00 {f₂ f₄ β θ : ℝ → ℝ} {p : Fin 2 → ℝ}
    (hβ : ContDiffAt ℝ 2 β (p 0)) (hθ : ContDiffAt ℝ 2 θ (p 0)) :
    HasDerivAt (fun t ↦ PseudoEuclidean.coordPartial 0 (s56Surface f₂ f₄ β θ)
        (Function.update p 0 t))
      ![f₂ (p 1) * (deriv (deriv β) (p 0) * Real.cos (β (p 0)) -
          deriv β (p 0) ^ 2 * Real.sin (β (p 0))),
        f₂ (p 1) * (-(deriv (deriv β) (p 0) * Real.sin (β (p 0))) -
          deriv β (p 0) ^ 2 * Real.cos (β (p 0))),
        f₄ (p 1) * (deriv (deriv θ) (p 0) * Real.cos (θ (p 0)) -
          deriv θ (p 0) ^ 2 * Real.sin (θ (p 0))),
        f₄ (p 1) * (-(deriv (deriv θ) (p 0) * Real.sin (θ (p 0))) -
          deriv θ (p 0) ^ 2 * Real.cos (θ (p 0)))] (p 0) := by
  obtain ⟨hβ_ev, hdβ⟩ := contDiffAt_two_slice_hasDerivAt hβ
  obtain ⟨hθ_ev, hdθ⟩ := contDiffAt_two_slice_hasDerivAt hθ
  have hβ0 := hβ.differentiableAt (by norm_num)
  have hθ0 := hθ.differentiableAt (by norm_num)
  have hev : (fun t ↦ PseudoEuclidean.coordPartial 0 (s56Surface f₂ f₄ β θ)
      (Function.update p 0 t)) =ᶠ[𝓝 (p 0)]
      fun t ↦ ![f₂ (p 1) * deriv β t * Real.cos (β t),
        -(f₂ (p 1) * deriv β t * Real.sin (β t)),
        f₄ (p 1) * deriv θ t * Real.cos (θ t),
        -(f₄ (p 1) * deriv θ t * Real.sin (θ t))] := by
    filter_upwards [hβ_ev, hθ_ev] with t hβt hθt
    have hp0 : Function.update p 0 t 0 = t := Function.update_self 0 t p
    have hp1 : Function.update p 0 t 1 = p 1 := Function.update_of_ne (by decide) t p
    rw [coordPartial_s56Surface_zero (hp0 ▸ hβt.differentiableAt) (hp0 ▸ hθt.differentiableAt),
      hp0, hp1]
  refine (hasDerivAt_vec4
    (((hdβ.const_mul (f₂ (p 1))).fun_mul (hasDerivAt_cos_comp hβ0.hasDerivAt)).congr_deriv
      (by ring))
    ((((hdβ.const_mul (f₂ (p 1))).fun_mul
      (hasDerivAt_sin_comp hβ0.hasDerivAt)).fun_neg).congr_deriv (by ring))
    (((hdθ.const_mul (f₄ (p 1))).fun_mul (hasDerivAt_cos_comp hθ0.hasDerivAt)).congr_deriv
      (by ring))
    ((((hdθ.const_mul (f₄ (p 1))).fun_mul
      (hasDerivAt_sin_comp hθ0.hasDerivAt)).fun_neg).congr_deriv (by ring))).congr_of_eventuallyEq
      hev

private lemma hasDerivAt_s56_cp01 {f₂ f₄ β θ : ℝ → ℝ} {p : Fin 2 → ℝ}
    (hf₂ : DifferentiableAt ℝ f₂ (p 1)) (hf₄ : DifferentiableAt ℝ f₄ (p 1))
    (hβ : DifferentiableAt ℝ β (p 0)) (hθ : DifferentiableAt ℝ θ (p 0)) :
    HasDerivAt (fun t ↦ PseudoEuclidean.coordPartial 1 (s56Surface f₂ f₄ β θ)
        (Function.update p 0 t))
      ![deriv f₂ (p 1) * deriv β (p 0) * Real.cos (β (p 0)),
        -(deriv f₂ (p 1) * deriv β (p 0) * Real.sin (β (p 0))),
        deriv f₄ (p 1) * deriv θ (p 0) * Real.cos (θ (p 0)),
        -(deriv f₄ (p 1) * deriv θ (p 0) * Real.sin (θ (p 0)))] (p 0) := by
  have heq : ∀ t, PseudoEuclidean.coordPartial 1 (s56Surface f₂ f₄ β θ) (Function.update p 0 t) =
      ![deriv f₂ (p 1) * Real.sin (β t), deriv f₂ (p 1) * Real.cos (β t),
        deriv f₄ (p 1) * Real.sin (θ t), deriv f₄ (p 1) * Real.cos (θ t)] := fun t ↦ by
    have hp0 : Function.update p 0 t 0 = t := Function.update_self 0 t p
    have hp1 : Function.update p 0 t 1 = p 1 := Function.update_of_ne (by decide) t p
    rw [coordPartial_s56Surface_one (hp1 ▸ hf₂) (hp1 ▸ hf₄), hp0, hp1]
  simp_rw [heq]
  exact hasDerivAt_vec4
    (((hasDerivAt_sin_comp hβ.hasDerivAt).const_mul (deriv f₂ (p 1))).congr_deriv (by ring))
    (((hasDerivAt_cos_comp hβ.hasDerivAt).const_mul (deriv f₂ (p 1))).congr_deriv (by ring))
    (((hasDerivAt_sin_comp hθ.hasDerivAt).const_mul (deriv f₄ (p 1))).congr_deriv (by ring))
    (((hasDerivAt_cos_comp hθ.hasDerivAt).const_mul (deriv f₄ (p 1))).congr_deriv (by ring))

private lemma hasDerivAt_s56_cp10 {f₂ f₄ β θ : ℝ → ℝ} {p : Fin 2 → ℝ}
    (hf₂ : DifferentiableAt ℝ f₂ (p 1)) (hf₄ : DifferentiableAt ℝ f₄ (p 1))
    (hβ : DifferentiableAt ℝ β (p 0)) (hθ : DifferentiableAt ℝ θ (p 0)) :
    HasDerivAt (fun t ↦ PseudoEuclidean.coordPartial 0 (s56Surface f₂ f₄ β θ)
        (Function.update p 1 t))
      ![deriv f₂ (p 1) * deriv β (p 0) * Real.cos (β (p 0)),
        -(deriv f₂ (p 1) * deriv β (p 0) * Real.sin (β (p 0))),
        deriv f₄ (p 1) * deriv θ (p 0) * Real.cos (θ (p 0)),
        -(deriv f₄ (p 1) * deriv θ (p 0) * Real.sin (θ (p 0)))] (p 1) := by
  have heq : ∀ t, PseudoEuclidean.coordPartial 0 (s56Surface f₂ f₄ β θ) (Function.update p 1 t) =
      ![f₂ t * deriv β (p 0) * Real.cos (β (p 0)),
        -(f₂ t * deriv β (p 0) * Real.sin (β (p 0))),
        f₄ t * deriv θ (p 0) * Real.cos (θ (p 0)),
        -(f₄ t * deriv θ (p 0) * Real.sin (θ (p 0)))] := fun t ↦ by
    have hp0 : Function.update p 1 t 0 = p 0 := Function.update_of_ne (by decide) t p
    have hp1 : Function.update p 1 t 1 = t := Function.update_self 1 t p
    rw [coordPartial_s56Surface_zero (hp0 ▸ hβ) (hp0 ▸ hθ), hp0, hp1]
  simp_rw [heq]
  exact hasDerivAt_vec4
    ((hf₂.hasDerivAt.mul_const _).mul_const _)
    ((hf₂.hasDerivAt.mul_const _).mul_const _).fun_neg
    ((hf₄.hasDerivAt.mul_const _).mul_const _)
    ((hf₄.hasDerivAt.mul_const _).mul_const _).fun_neg

private lemma hasDerivAt_s56_cp11 {f₂ f₄ β θ : ℝ → ℝ} {p : Fin 2 → ℝ}
    (hf₂ : ContDiffAt ℝ 2 f₂ (p 1)) (hf₄ : ContDiffAt ℝ 2 f₄ (p 1)) :
    HasDerivAt (fun t ↦ PseudoEuclidean.coordPartial 1 (s56Surface f₂ f₄ β θ)
        (Function.update p 1 t))
      ![deriv (deriv f₂) (p 1) * Real.sin (β (p 0)),
        deriv (deriv f₂) (p 1) * Real.cos (β (p 0)),
        deriv (deriv f₄) (p 1) * Real.sin (θ (p 0)),
        deriv (deriv f₄) (p 1) * Real.cos (θ (p 0))] (p 1) := by
  obtain ⟨hf₂_ev, hdf₂⟩ := contDiffAt_two_slice_hasDerivAt hf₂
  obtain ⟨hf₄_ev, hdf₄⟩ := contDiffAt_two_slice_hasDerivAt hf₄
  have hev : (fun t ↦ PseudoEuclidean.coordPartial 1 (s56Surface f₂ f₄ β θ)
      (Function.update p 1 t)) =ᶠ[𝓝 (p 1)]
      fun t ↦ ![deriv f₂ t * Real.sin (β (p 0)), deriv f₂ t * Real.cos (β (p 0)),
        deriv f₄ t * Real.sin (θ (p 0)), deriv f₄ t * Real.cos (θ (p 0))] := by
    filter_upwards [hf₂_ev, hf₄_ev] with t ht₂ ht₄
    have hp0 : Function.update p 1 t 0 = p 0 := Function.update_of_ne (by decide) t p
    have hp1 : Function.update p 1 t 1 = t := Function.update_self 1 t p
    rw [coordPartial_s56Surface_one (hp1 ▸ ht₂.differentiableAt) (hp1 ▸ ht₄.differentiableAt),
      hp0, hp1]
  refine (hasDerivAt_vec4 (hdf₂.mul_const _) (hdf₂.mul_const _)
    (hdf₄.mul_const _) (hdf₄.mul_const _)).congr_of_eventuallyEq hev

/-- Symmetry of `surfaceHCoeff` for `s56Surface` under `C²` regularity of the generating
functions. -/
theorem isSymmetricSecondFF_s56HCoeff {f₂ f₄ β θ : ℝ → ℝ} {p : Fin 2 → ℝ}
    (hf₂ : DifferentiableAt ℝ f₂ (p 1)) (hf₄ : DifferentiableAt ℝ f₄ (p 1))
    (hβ : DifferentiableAt ℝ β (p 0)) (hθ : DifferentiableAt ℝ θ (p 0)) :
    PseudoEuclidean.IsSymmetricSecondFF
      (surfaceHCoeff (s56Surface f₂ f₄ β θ) (s56Scale f₂ f₄ β θ p) (s56Frame f₂ f₄ β θ p) p) :=
  isSymmetricSecondFF_surfaceHCoeff
    ((hasDerivAt_s56_cp01 hf₂ hf₄ hβ hθ).secondPartial_eq.trans
      (hasDerivAt_s56_cp10 hf₂ hf₄ hβ hθ).secondPartial_eq.symm)

/-- The normal projection of `D_{e_i} e_j` along `s56Surface` equals `surfaceHCoeff`. -/
theorem e24Inner_coordPartial_s56UnitTangent_eq_surfaceHCoeff {f₂ f₄ β θ : ℝ → ℝ}
    {p : Fin 2 → ℝ} (hf₂ : ContDiffAt ℝ 2 f₂ (p 1)) (hf₄ : ContDiffAt ℝ 2 f₄ (p 1))
    (hβ : ContDiffAt ℝ 2 β (p 0)) (hθ : ContDiffAt ℝ 2 θ (p 0))
    (hA : 0 < f₄ (p 1) ^ 2 * deriv θ (p 0) ^ 2 - f₂ (p 1) ^ 2 * deriv β (p 0) ^ 2)
    (hB : 0 < deriv f₄ (p 1) ^ 2 - deriv f₂ (p 1) ^ 2) (i j r : Fin 2) :
    e24Inner (PseudoEuclidean.coordPartial i
        (fun q ↦ (s56Scale f₂ f₄ β θ q j)⁻¹ •
          PseudoEuclidean.coordPartial j (s56Surface f₂ f₄ β θ) q) p)
        (s56Frame f₂ f₄ β θ p (Fin.natAdd 2 r)) / s56Scale f₂ f₄ β θ p i =
      surfaceHCoeff (s56Surface f₂ f₄ β θ) (s56Scale f₂ f₄ β θ p) (s56Frame f₂ f₄ β θ p) p
        i j r := by
  have hf₂1 := hf₂.differentiableAt (by norm_num)
  have hf₄1 := hf₄.differentiableAt (by norm_num)
  have hβ1 := hβ.differentiableAt (by norm_num)
  have hθ1 := hθ.differentiableAt (by norm_num)
  obtain ⟨_, hdf₂⟩ := contDiffAt_two_slice_hasDerivAt hf₂
  obtain ⟨_, hdf₄⟩ := contDiffAt_two_slice_hasDerivAt hf₄
  obtain ⟨_, hdβ⟩ := contDiffAt_two_slice_hasDerivAt hβ
  obtain ⟨_, hdθ⟩ := contDiffAt_two_slice_hasDerivAt hθ
  have hframe := isPseudoOrthonormalFrame_s56Frame hf₂1 hf₄1 hβ1 hθ1 hA hB
  have hAne : s56ScaleA f₂ f₄ β θ p ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hBne : s56ScaleB f₂ f₄ p ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
  refine e24Inner_coordPartial_unitTangent_eq_surfaceHCoeff (scale := s56Scale f₂ f₄ β θ)
    ?_ ?_ ?_ ?_
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · have hupd : (fun t ↦ s56Scale f₂ f₄ β θ (Function.update p 0 t) 0) =
          fun t ↦ Real.sqrt (f₄ (p 1) ^ 2 * deriv θ t ^ 2 - f₂ (p 1) ^ 2 * deriv β t ^ 2) := by
        ext t
        have hp0 : Function.update p 0 t 0 = t := Function.update_self 0 t p
        have hp1 : Function.update p 0 t 1 = p 1 := Function.update_of_ne (by decide) t p
        change s56ScaleA f₂ f₄ β θ (Function.update p 0 t) = _
        rw [s56ScaleA, hp0, hp1]
      rw [hupd]
      have hsq : DifferentiableAt ℝ
          (fun t ↦ f₄ (p 1) ^ 2 * deriv θ t ^ 2 - f₂ (p 1) ^ 2 * deriv β t ^ 2) (p 0) :=
        ((hdθ.differentiableAt.pow 2).const_mul (f₄ (p 1) ^ 2)).sub
          ((hdβ.differentiableAt.pow 2).const_mul (f₂ (p 1) ^ 2))
      exact (hsq.hasDerivAt.sqrt hA.ne').differentiableAt
    · have hupd : (fun t ↦ s56Scale f₂ f₄ β θ (Function.update p 0 t) 1) =
          fun _ ↦ s56ScaleB f₂ f₄ p := by
        ext t
        have hp1 : Function.update p 0 t 1 = p 1 := Function.update_of_ne (by decide) t p
        change s56ScaleB f₂ f₄ (Function.update p 0 t) = _
        rw [s56ScaleB, hp1]; rfl
      rw [hupd]; exact differentiableAt_const _
    · have hupd : (fun t ↦ s56Scale f₂ f₄ β θ (Function.update p 1 t) 0) =
          fun t ↦ Real.sqrt (f₄ t ^ 2 * deriv θ (p 0) ^ 2 - f₂ t ^ 2 * deriv β (p 0) ^ 2) := by
        ext t
        have hp0 : Function.update p 1 t 0 = p 0 := Function.update_of_ne (by decide) t p
        have hp1 : Function.update p 1 t 1 = t := Function.update_self 1 t p
        change s56ScaleA f₂ f₄ β θ (Function.update p 1 t) = _
        rw [s56ScaleA, hp0, hp1]
      rw [hupd]
      have hsq : DifferentiableAt ℝ
          (fun t ↦ f₄ t ^ 2 * deriv θ (p 0) ^ 2 - f₂ t ^ 2 * deriv β (p 0) ^ 2) (p 1) :=
        ((hf₄1.pow 2).mul_const (deriv θ (p 0) ^ 2)).sub
          ((hf₂1.pow 2).mul_const (deriv β (p 0) ^ 2))
      exact (hsq.hasDerivAt.sqrt hA.ne').differentiableAt
    · have hupd : (fun t ↦ s56Scale f₂ f₄ β θ (Function.update p 1 t) 1) =
          fun t ↦ Real.sqrt (deriv f₄ t ^ 2 - deriv f₂ t ^ 2) := by
        ext t
        have hp1 : Function.update p 1 t 1 = t := Function.update_self 1 t p
        change s56ScaleB f₂ f₄ (Function.update p 1 t) = _
        rw [s56ScaleB, hp1]
      rw [hupd]
      have hsq : DifferentiableAt ℝ (fun t ↦ deriv f₄ t ^ 2 - deriv f₂ t ^ 2) (p 1) :=
        (hdf₄.differentiableAt.pow 2).sub (hdf₂.differentiableAt.pow 2)
      exact (hsq.hasDerivAt.sqrt hB.ne').differentiableAt
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hAne
    · exact hBne
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact (hasDerivAt_s56_cp00 (f₂ := f₂) (f₄ := f₄) hβ hθ).differentiableAt
    · exact (hasDerivAt_s56_cp01 hf₂1 hf₄1 hβ1 hθ1).differentiableAt
    · exact (hasDerivAt_s56_cp10 hf₂1 hf₄1 hβ1 hθ1).differentiableAt
    · exact (hasDerivAt_s56_cp11 (β := β) (θ := θ) hf₂ hf₄).differentiableAt
  · have horth_frame : e24Inner (s56Frame f₂ f₄ β θ p (Fin.castAdd 2 j))
        (s56Frame f₂ f₄ β θ p (Fin.natAdd 2 r)) = 0 := by
      rw [e24Inner_def, hframe.signedInner_of_ne]
      intro h; have hv := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
    have hmul_scale : s56Scale f₂ f₄ β θ p j • s56Frame f₂ f₄ β θ p (Fin.castAdd 2 j) =
        PseudoEuclidean.coordPartial j (s56Surface f₂ f₄ β θ) p := by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · have hAeq : s56Scale f₂ f₄ β θ p 0 = s56ScaleA f₂ f₄ β θ p := rfl
        have hf0 : s56Frame f₂ f₄ β θ p (Fin.castAdd 2 (0 : Fin 2)) =
            (s56ScaleA f₂ f₄ β θ p)⁻¹ •
              PseudoEuclidean.coordPartial 0 (s56Surface f₂ f₄ β θ) p := rfl
        rw [hAeq, hf0, smul_smul, mul_inv_cancel₀ hAne, one_smul]
      · have hBeq : s56Scale f₂ f₄ β θ p 1 = s56ScaleB f₂ f₄ p := rfl
        have hf1 : s56Frame f₂ f₄ β θ p (Fin.castAdd 2 (1 : Fin 2)) =
            (s56ScaleB f₂ f₄ p)⁻¹ •
              PseudoEuclidean.coordPartial 1 (s56Surface f₂ f₄ β θ) p := rfl
        rw [hBeq, hf1, smul_smul, mul_inv_cancel₀ hBne, one_smul]
    rw [← hmul_scale, e24Inner_def, PseudoEuclidean.signedInner_smul_left, ← e24Inner_def,
      horth_frame, mul_zero]

private lemma s56HCoeff_eval {f₂ f₄ β θ : ℝ → ℝ} {p : Fin 2 → ℝ}
    (hf₂ : ContDiffAt ℝ 2 f₂ (p 1)) (hf₄ : ContDiffAt ℝ 2 f₄ (p 1))
    (hβ : ContDiffAt ℝ 2 β (p 0)) (hθ : ContDiffAt ℝ 2 θ (p 0))
    (hA : 0 < f₄ (p 1) ^ 2 * deriv θ (p 0) ^ 2 - f₂ (p 1) ^ 2 * deriv β (p 0) ^ 2)
    (hB : 0 < deriv f₄ (p 1) ^ 2 - deriv f₂ (p 1) ^ 2) :
    let h := surfaceHCoeff (s56Surface f₂ f₄ β θ) (s56Scale f₂ f₄ β θ p) (s56Frame f₂ f₄ β θ p) p
    let A := s56ScaleA f₂ f₄ β θ p
    let B := s56ScaleB f₂ f₄ p
    h 0 0 0 = f₂ (p 1) * f₄ (p 1) *
        (deriv (deriv β) (p 0) * deriv θ (p 0) - deriv β (p 0) * deriv (deriv θ) (p 0)) / A ^ 3 ∧
      h 0 0 1 = (deriv f₄ (p 1) * f₂ (p 1) * deriv β (p 0) ^ 2 -
        deriv f₂ (p 1) * f₄ (p 1) * deriv θ (p 0) ^ 2) / (A ^ 2 * B) ∧
      h 0 1 0 = (deriv f₂ (p 1) * f₄ (p 1) - f₂ (p 1) * deriv f₄ (p 1)) *
        deriv β (p 0) * deriv θ (p 0) / (A ^ 2 * B) ∧
      h 0 1 1 = 0 ∧
      h 1 1 0 = 0 ∧
      h 1 1 1 = (deriv f₂ (p 1) * deriv (deriv f₄) (p 1) -
        deriv (deriv f₂) (p 1) * deriv f₄ (p 1)) / B ^ 3 := by
  have hf₂1 := hf₂.differentiableAt (by norm_num)
  have hf₄1 := hf₄.differentiableAt (by norm_num)
  have hβ1 := hβ.differentiableAt (by norm_num)
  have hθ1 := hθ.differentiableAt (by norm_num)
  have h00 := (hasDerivAt_s56_cp00 (f₂ := f₂) (f₄ := f₄) hβ hθ).secondPartial_eq
  have h01 := (hasDerivAt_s56_cp01 hf₂1 hf₄1 hβ1 hθ1).secondPartial_eq
  have h11 := (hasDerivAt_s56_cp11 (β := β) (θ := θ) hf₂ hf₄).secondPartial_eq
  have hAne : s56ScaleA f₂ f₄ β θ p ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hBne : s56ScaleB f₂ f₄ p ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
  have hcb : Real.cos (β (p 0)) ^ 2 + Real.sin (β (p 0)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hct : Real.cos (θ (p 0)) ^ 2 + Real.sin (θ (p 0)) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hs2 : s56Frame f₂ f₄ β θ p (Fin.natAdd 2 (0 : Fin 2)) = (s56ScaleA f₂ f₄ β θ p)⁻¹ •
      ![-(f₄ (p 1) * deriv θ (p 0) * Real.cos (β (p 0))),
        f₄ (p 1) * deriv θ (p 0) * Real.sin (β (p 0)),
        -(f₂ (p 1) * deriv β (p 0) * Real.cos (θ (p 0))),
        f₂ (p 1) * deriv β (p 0) * Real.sin (θ (p 0))] := rfl
  have hs3 : s56Frame f₂ f₄ β θ p (Fin.natAdd 2 (1 : Fin 2)) = (s56ScaleB f₂ f₄ p)⁻¹ •
      ![deriv f₄ (p 1) * Real.sin (β (p 0)),
        deriv f₄ (p 1) * Real.cos (β (p 0)),
        deriv f₂ (p 1) * Real.sin (θ (p 0)),
        deriv f₂ (p 1) * Real.cos (θ (p 0))] := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [surfaceHCoeff_def, h00, hs2, e24Inner_vec4_smul]
    change _ / (s56ScaleA f₂ f₄ β θ p * s56ScaleA f₂ f₄ β θ p) = _
    field_simp [hAne]
    linear_combination (f₂ (p 1) * f₄ (p 1) * deriv (deriv β) (p 0) * deriv θ (p 0)) * hcb -
      (f₂ (p 1) * f₄ (p 1) * deriv β (p 0) * deriv (deriv θ) (p 0)) * hct
  · rw [surfaceHCoeff_def, h00, hs3, e24Inner_vec4_smul]
    change _ / (s56ScaleA f₂ f₄ β θ p * s56ScaleA f₂ f₄ β θ p) = _
    field_simp [hAne, hBne]
    linear_combination (deriv f₄ (p 1) * f₂ (p 1) * deriv β (p 0) ^ 2) * hcb -
      (deriv f₂ (p 1) * f₄ (p 1) * deriv θ (p 0) ^ 2) * hct
  · rw [surfaceHCoeff_def, h01, hs2, e24Inner_vec4_smul]
    change _ / (s56ScaleA f₂ f₄ β θ p * s56ScaleB f₂ f₄ p) = _
    field_simp [hAne, hBne]
    linear_combination (deriv f₂ (p 1) * f₄ (p 1) * deriv β (p 0) * deriv θ (p 0)) * hcb -
      (f₂ (p 1) * deriv f₄ (p 1) * deriv β (p 0) * deriv θ (p 0)) * hct
  · rw [surfaceHCoeff_def, h01, hs3, e24Inner_vec4_smul]; ring
  · rw [surfaceHCoeff_def, h11, hs2, e24Inner_vec4_smul]; ring
  · rw [surfaceHCoeff_def, h11, hs3, e24Inner_vec4_smul]
    change _ / (s56ScaleB f₂ f₄ p * s56ScaleB f₂ f₄ p) = _
    field_simp [hBne]
    linear_combination (deriv f₂ (p 1) * deriv (deriv f₄) (p 1)) * hct -
      (deriv (deriv f₂) (p 1) * deriv f₄ (p 1)) * hcb

/-- Exact Gaussian curvature `K` of `s56Surface` computed via the Gauss equation
(`PseudoEuclidean.surfaceGaussianCurvature_secondFFVec_fin2`). -/
theorem s56GaussianCurvature_eq {f₂ f₄ β θ : ℝ → ℝ} {p : Fin 2 → ℝ}
    (hf₂ : ContDiffAt ℝ 2 f₂ (p 1)) (hf₄ : ContDiffAt ℝ 2 f₄ (p 1))
    (hβ : ContDiffAt ℝ 2 β (p 0)) (hθ : ContDiffAt ℝ 2 θ (p 0))
    (hA : 0 < f₄ (p 1) ^ 2 * deriv θ (p 0) ^ 2 - f₂ (p 1) ^ 2 * deriv β (p 0) ^ 2)
    (hB : 0 < deriv f₄ (p 1) ^ 2 - deriv f₂ (p 1) ^ 2) :
    let e := s56Frame f₂ f₄ β θ p
    let h := surfaceHCoeff (s56Surface f₂ f₄ β θ) (s56Scale f₂ f₄ β θ p) e p
    let A := s56ScaleA f₂ f₄ β θ p
    let B := s56ScaleB f₂ f₄ p
    PseudoEuclidean.surfaceGaussianCurvature e24Inner (surfaceCurvExt s56Sign e h)
        (s56Sign 0) (s56Sign 1) (e 0) (e 1) =
      (deriv f₂ (p 1) * f₄ (p 1) - f₂ (p 1) * deriv f₄ (p 1)) ^ 2 *
          (deriv β (p 0) * deriv θ (p 0)) ^ 2 / (A ^ 4 * B ^ 2) -
        (deriv f₄ (p 1) * f₂ (p 1) * deriv β (p 0) ^ 2 -
            deriv f₂ (p 1) * f₄ (p 1) * deriv θ (p 0) ^ 2) *
          (deriv f₂ (p 1) * deriv (deriv f₄) (p 1) -
            deriv (deriv f₂) (p 1) * deriv f₄ (p 1)) / (A ^ 2 * B ^ 4) := by
  dsimp only
  have hf₂1 := hf₂.differentiableAt (by norm_num)
  have hf₄1 := hf₄.differentiableAt (by norm_num)
  have hβ1 := hβ.differentiableAt (by norm_num)
  have hθ1 := hθ.differentiableAt (by norm_num)
  have hframe := isPseudoOrthonormalFrame_s56Frame hf₂1 hf₄1 hβ1 hθ1 hA hB
  have hsym := isSymmetricSecondFF_s56HCoeff hf₂1 hf₄1 hβ1 hθ1
  rw [surfaceGaussianCurvature_surfaceCurvExt hframe hsym]
  obtain ⟨_, h001, h010, h011, h110, h111⟩ := s56HCoeff_eval hf₂ hf₄ hβ hθ hA hB
  rw [h001, h010, h011, h110, h111]
  have hAne : s56ScaleA f₂ f₄ β θ p ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hBne : s56ScaleB f₂ f₄ p ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
  have hs0 : s56Sign 0 = 1 := rfl
  have hs1 : s56Sign 1 = 1 := rfl
  have hs2 : s56Sign 2 = -1 := rfl
  have hs3 : s56Sign 3 = -1 := rfl
  rw [hs0, hs1, hs2, hs3]
  field_simp [hAne, hBne]
  ring

/-- Exact mean curvature vector `H` of `s56Surface`. -/
theorem s56MeanCurvVec_eq {f₂ f₄ β θ : ℝ → ℝ} {p : Fin 2 → ℝ}
    (hf₂ : ContDiffAt ℝ 2 f₂ (p 1)) (hf₄ : ContDiffAt ℝ 2 f₄ (p 1))
    (hβ : ContDiffAt ℝ 2 β (p 0)) (hθ : ContDiffAt ℝ 2 θ (p 0))
    (hA : 0 < f₄ (p 1) ^ 2 * deriv θ (p 0) ^ 2 - f₂ (p 1) ^ 2 * deriv β (p 0) ^ 2)
    (hB : 0 < deriv f₄ (p 1) ^ 2 - deriv f₂ (p 1) ^ 2) :
    let e := s56Frame f₂ f₄ β θ p
    let h := surfaceHCoeff (s56Surface f₂ f₄ β θ) (s56Scale f₂ f₄ β θ p) e p
    let A := s56ScaleA f₂ f₄ β θ p
    let B := s56ScaleB f₂ f₄ p
    meanCurvVec s56Sign e h =
      (f₂ (p 1) * f₄ (p 1) *
          (deriv β (p 0) * deriv (deriv θ) (p 0) - deriv θ (p 0) * deriv (deriv β) (p 0)) /
          (2 * A ^ 3)) • e 2 +
        (-(deriv f₄ (p 1) * f₂ (p 1) * deriv β (p 0) ^ 2 -
            deriv f₂ (p 1) * f₄ (p 1) * deriv θ (p 0) ^ 2) / (2 * A ^ 2 * B) +
          (deriv (deriv f₂) (p 1) * deriv f₄ (p 1) -
            deriv f₂ (p 1) * deriv (deriv f₄) (p 1)) / (2 * B ^ 3)) • e 3 := by
  dsimp only
  rw [meanCurvVec_eq_smul_add_smul]
  obtain ⟨h000, h001, _, _, h110, h111⟩ := s56HCoeff_eval hf₂ hf₄ hβ hθ hA hB
  rw [h000, h001, h110, h111]
  have hs0 : s56Sign 0 = 1 := rfl
  have hs1 : s56Sign 1 = 1 := rfl
  have hs2 : s56Sign 2 = -1 := rfl
  have hs3 : s56Sign 3 = -1 := rfl
  rw [hs0, hs1, hs2, hs3]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- Non-vacuity witness showing the hypotheses of `S₅₆` are jointly inhabited by nondegenerate
`C²` curves with nonvanishing scale factors and adapted frame. -/
theorem s56_nonvacuity_witness :
    ∃ (f₂ f₄ β θ : ℝ → ℝ) (p : Fin 2 → ℝ),
      ContDiffAt ℝ 2 f₂ (p 1) ∧ ContDiffAt ℝ 2 f₄ (p 1) ∧
      ContDiffAt ℝ 2 β (p 0) ∧ ContDiffAt ℝ 2 θ (p 0) ∧
      0 < f₄ (p 1) ^ 2 * deriv θ (p 0) ^ 2 - f₂ (p 1) ^ 2 * deriv β (p 0) ^ 2 ∧
      0 < deriv f₄ (p 1) ^ 2 - deriv f₂ (p 1) ^ 2 ∧
      PseudoEuclidean.IsPseudoOrthonormalFrame e24Sign s56Sign (s56Frame f₂ f₄ β θ p) := by
  let f₂ : ℝ → ℝ := fun s ↦ s + 1
  let f₄ : ℝ → ℝ := fun s ↦ 2 * s + 1
  let β : ℝ → ℝ := fun t ↦ t
  let θ : ℝ → ℝ := fun t ↦ 2 * t
  let p : Fin 2 → ℝ := 0
  have hf₂ : ContDiffAt ℝ 2 f₂ (p 1) := (contDiff_id.add contDiff_const).contDiffAt
  have hf₄ : ContDiffAt ℝ 2 f₄ (p 1) :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffAt
  have hβ : ContDiffAt ℝ 2 β (p 0) := contDiff_id.contDiffAt
  have hθ : ContDiffAt ℝ 2 θ (p 0) := (contDiff_const.mul contDiff_id).contDiffAt
  have hdf₂ : deriv f₂ (p 1) = 1 := by simp [f₂]
  have hdf₄ : deriv f₄ (p 1) = 2 := by simp [f₄]
  have hdβ : deriv β (p 0) = 1 := (hasDerivAt_id (p 0)).deriv
  have hdθ : deriv θ (p 0) = 2 := by simp [θ]
  have hA : 0 < f₄ (p 1) ^ 2 * deriv θ (p 0) ^ 2 - f₂ (p 1) ^ 2 * deriv β (p 0) ^ 2 := by
    rw [hdβ, hdθ]; simp only [f₂, f₄, p, Pi.zero_apply]; norm_num
  have hB : 0 < deriv f₄ (p 1) ^ 2 - deriv f₂ (p 1) ^ 2 := by
    rw [hdf₂, hdf₄]; norm_num
  exact ⟨f₂, f₄, β, θ, p, hf₂, hf₄, hβ, hθ, hA, hB,
    isPseudoOrthonormalFrame_s56Frame (hf₂.differentiableAt (by norm_num))
      (hf₄.differentiableAt (by norm_num)) (hβ.differentiableAt (by norm_num))
      (hθ.differentiableAt (by norm_num)) hA hB⟩

end Surface56

end Papers.arxiv_2108_00224
