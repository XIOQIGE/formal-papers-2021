module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, Kazuyasu Shigemoto,
   Takuya Tsukioka, "Two Flows Kowalevski Top as the Full Genus Two Jacobi's Inversion Problem
   and Sp(4,$\mathbb{R}$) Lie Group Structure", arXiv:2111.10730 (v1),
   https://arxiv.org/abs/2111.10730, DOI: https://doi.org/10.1088/2399-6528/ac5161. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Kowalevski Top First Flow and Special Genus-Two Jacobi Inversion

This module formalizes Section 2.1 of Hayashi, Shigemoto, and Tsukioka (`arXiv:2111.10730v1`),
deriving the Kowalevski specialization of the Euler–Poisson rigid-body equations, the four
conserved integrals, the complex dynamical variables `(x₁, x₂, ξ₁, ξ₂)`, the polynomial
identities for `R(x)`, `R₁(x₁, x₂)`, `R(x₁, x₂)`, `φ(s)`, and `f₅(s)`, and the reduction of
the first flow of the Kowalevski top to a special genus-two Jacobi inversion problem.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_10730

/-! ### 1. Euler–Poisson Equations and Kowalevski Specialization -/

/-- Physical parameters of a heavy rigid body rotating around a fixed point: principal moments of
inertia `(A, B, C)`, gravitational torque scale `Mg`, and body-frame center-of-mass coordinates
`(ξ₀, η₀, ζ₀)`. -/
@[ext]
structure RigidBodyParams where
  /-- First principal moment of inertia. -/
  A : ℝ
  /-- Second principal moment of inertia. -/
  B : ℝ
  /-- Third principal moment of inertia. -/
  C : ℝ
  /-- Gravitational force magnitude `M g`. -/
  Mg : ℝ
  /-- First body-frame coordinate of the center of mass. -/
  ξ₀ : ℝ
  /-- Second body-frame coordinate of the center of mass. -/
  η₀ : ℝ
  /-- Third body-frame coordinate of the center of mass. -/
  ζ₀ : ℝ

/-- Dynamical state of a rigid body in the body-fixed principal frame: angular velocity
`(ω₁, ω₂, ω₃)` and downward vertical direction cosines `(γ₁, γ₂, γ₃)`. -/
@[ext]
structure TopState where
  /-- First component of angular velocity. -/
  ω₁ : ℝ
  /-- Second component of angular velocity. -/
  ω₂ : ℝ
  /-- Third component of angular velocity. -/
  ω₃ : ℝ
  /-- First direction cosine of the vertical axis. -/
  γ₁ : ℝ
  /-- Second direction cosine of the vertical axis. -/
  γ₂ : ℝ
  /-- Third direction cosine of the vertical axis. -/
  γ₃ : ℝ

/-- Integration parameters of the Kowalevski top: torque scale `c₀ = -M g ξ₀ / C` and the
constants `(ℓ₁, ℓ, k)` for energy, vertical angular momentum, and the Kowalevski invariant. -/
@[ext]
structure KowalevskiParams where
  /-- Gravitational torque parameter `c₀ = -M g ξ₀ / C`. -/
  c₀ : ℝ
  /-- Energy constant `ℓ₁` in `2 ω₁² + 2 ω₂² + ω₃² - 2 c₀ γ₁ = 6 ℓ₁`. -/
  ℓ₁ : ℝ
  /-- Vertical angular momentum constant `ℓ` in `2 ω₁ γ₁ + 2 ω₂ γ₂ + ω₃ γ₃ = 2 ℓ`. -/
  ℓ : ℝ
  /-- Kowalevski invariant constant `k` in `(c₀ γ̂₁)² + (c₀ γ̂₂)² = k²`. -/
  k : ℝ

/-- The Euler–Poisson differential equations at time `t` for a heavy rigid body with parameters
`p` and trajectory `s : ℝ → TopState`. -/
def IsEulerPoissonSolution (p : RigidBodyParams) (s : ℝ → TopState) (t : ℝ) : Prop :=
  HasDerivAt (fun τ ↦ (s τ).ω₁)
    (((p.B - p.C) * (s t).ω₂ * (s t).ω₃ - p.Mg * (p.η₀ * (s t).γ₃ - p.ζ₀ * (s t).γ₂)) / p.A) t ∧
  HasDerivAt (fun τ ↦ (s τ).ω₂)
    (((p.C - p.A) * (s t).ω₃ * (s t).ω₁ - p.Mg * (p.ζ₀ * (s t).γ₁ - p.ξ₀ * (s t).γ₃)) / p.B) t ∧
  HasDerivAt (fun τ ↦ (s τ).ω₃)
    (((p.A - p.B) * (s t).ω₁ * (s t).ω₂ - p.Mg * (p.ξ₀ * (s t).γ₂ - p.η₀ * (s t).γ₁)) / p.C) t ∧
  HasDerivAt (fun τ ↦ (s τ).γ₁) ((s t).ω₃ * (s t).γ₂ - (s t).ω₂ * (s t).γ₃) t ∧
  HasDerivAt (fun τ ↦ (s τ).γ₂) ((s t).ω₁ * (s t).γ₃ - (s t).ω₃ * (s t).γ₁) t ∧
  HasDerivAt (fun τ ↦ (s τ).γ₃) ((s t).ω₂ * (s t).γ₁ - (s t).ω₁ * (s t).γ₂) t

/-- Unfolding lemma for `IsEulerPoissonSolution`. -/
@[simp]
theorem isEulerPoissonSolution_iff (p : RigidBodyParams) (s : ℝ → TopState) (t : ℝ) :
    IsEulerPoissonSolution p s t ↔
      HasDerivAt (fun τ ↦ (s τ).ω₁)
        (((p.B - p.C) * (s t).ω₂ * (s t).ω₃ -
          p.Mg * (p.η₀ * (s t).γ₃ - p.ζ₀ * (s t).γ₂)) / p.A) t ∧
      HasDerivAt (fun τ ↦ (s τ).ω₂)
        (((p.C - p.A) * (s t).ω₃ * (s t).ω₁ -
          p.Mg * (p.ζ₀ * (s t).γ₁ - p.ξ₀ * (s t).γ₃)) / p.B) t ∧
      HasDerivAt (fun τ ↦ (s τ).ω₃)
        (((p.A - p.B) * (s t).ω₁ * (s t).ω₂ -
          p.Mg * (p.ξ₀ * (s t).γ₂ - p.η₀ * (s t).γ₁)) / p.C) t ∧
      HasDerivAt (fun τ ↦ (s τ).γ₁) ((s t).ω₃ * (s t).γ₂ - (s t).ω₂ * (s t).γ₃) t ∧
      HasDerivAt (fun τ ↦ (s τ).γ₂) ((s t).ω₁ * (s t).γ₃ - (s t).ω₃ * (s t).γ₁) t ∧
      HasDerivAt (fun τ ↦ (s τ).γ₃) ((s t).ω₂ * (s t).γ₁ - (s t).ω₁ * (s t).γ₂) t :=
  Iff.rfl

/-- Right-hand side vector field of the first flow of the Kowalevski top. -/
noncomputable def firstFlowRhs (c₀ : ℝ) (s : TopState) : TopState where
  ω₁ := (s.ω₂ * s.ω₃) / 2
  ω₂ := (-s.ω₃ * s.ω₁ - c₀ * s.γ₃) / 2
  ω₃ := c₀ * s.γ₂
  γ₁ := s.ω₃ * s.γ₂ - s.ω₂ * s.γ₃
  γ₂ := s.ω₁ * s.γ₃ - s.ω₃ * s.γ₁
  γ₃ := s.ω₂ * s.γ₁ - s.ω₁ * s.γ₂

/-- First angular-velocity component of `firstFlowRhs`. -/
@[simp]
theorem firstFlowRhs_ω₁ (c₀ : ℝ) (s : TopState) :
    (firstFlowRhs c₀ s).ω₁ = (s.ω₂ * s.ω₃) / 2 := by
  unfold firstFlowRhs; rfl

/-- Second angular-velocity component of `firstFlowRhs`. -/
@[simp]
theorem firstFlowRhs_ω₂ (c₀ : ℝ) (s : TopState) :
    (firstFlowRhs c₀ s).ω₂ = (-s.ω₃ * s.ω₁ - c₀ * s.γ₃) / 2 := by
  unfold firstFlowRhs; rfl

/-- Third angular-velocity component of `firstFlowRhs`. -/
@[simp]
theorem firstFlowRhs_ω₃ (c₀ : ℝ) (s : TopState) :
    (firstFlowRhs c₀ s).ω₃ = c₀ * s.γ₂ := by
  unfold firstFlowRhs; rfl

/-- First direction-cosine component of `firstFlowRhs`. -/
@[simp]
theorem firstFlowRhs_γ₁ (c₀ : ℝ) (s : TopState) :
    (firstFlowRhs c₀ s).γ₁ = s.ω₃ * s.γ₂ - s.ω₂ * s.γ₃ := by
  unfold firstFlowRhs; rfl

/-- Second direction-cosine component of `firstFlowRhs`. -/
@[simp]
theorem firstFlowRhs_γ₂ (c₀ : ℝ) (s : TopState) :
    (firstFlowRhs c₀ s).γ₂ = s.ω₁ * s.γ₃ - s.ω₃ * s.γ₁ := by
  unfold firstFlowRhs; rfl

/-- Third direction-cosine component of `firstFlowRhs`. -/
@[simp]
theorem firstFlowRhs_γ₃ (c₀ : ℝ) (s : TopState) :
    (firstFlowRhs c₀ s).γ₃ = s.ω₂ * s.γ₁ - s.ω₁ * s.γ₂ := by
  unfold firstFlowRhs; rfl

/-- Predicate stating that `s : ℝ → TopState` solves the first-flow ODEs of the Kowalevski top at
time `t`. -/
def IsFirstFlowAt (c₀ : ℝ) (s : ℝ → TopState) (t : ℝ) : Prop :=
  HasDerivAt (fun τ ↦ (s τ).ω₁) (firstFlowRhs c₀ (s t)).ω₁ t ∧
  HasDerivAt (fun τ ↦ (s τ).ω₂) (firstFlowRhs c₀ (s t)).ω₂ t ∧
  HasDerivAt (fun τ ↦ (s τ).ω₃) (firstFlowRhs c₀ (s t)).ω₃ t ∧
  HasDerivAt (fun τ ↦ (s τ).γ₁) (firstFlowRhs c₀ (s t)).γ₁ t ∧
  HasDerivAt (fun τ ↦ (s τ).γ₂) (firstFlowRhs c₀ (s t)).γ₂ t ∧
  HasDerivAt (fun τ ↦ (s τ).γ₃) (firstFlowRhs c₀ (s t)).γ₃ t

/-- Unfolding lemma for `IsFirstFlowAt`. -/
@[simp]
theorem isFirstFlowAt_iff (c₀ : ℝ) (s : ℝ → TopState) (t : ℝ) :
    IsFirstFlowAt c₀ s t ↔
      HasDerivAt (fun τ ↦ (s τ).ω₁) (((s t).ω₂ * (s t).ω₃) / 2) t ∧
      HasDerivAt (fun τ ↦ (s τ).ω₂) ((-(s t).ω₃ * (s t).ω₁ - c₀ * (s t).γ₃) / 2) t ∧
      HasDerivAt (fun τ ↦ (s τ).ω₃) (c₀ * (s t).γ₂) t ∧
      HasDerivAt (fun τ ↦ (s τ).γ₁) ((s t).ω₃ * (s t).γ₂ - (s t).ω₂ * (s t).γ₃) t ∧
      HasDerivAt (fun τ ↦ (s τ).γ₂) ((s t).ω₁ * (s t).γ₃ - (s t).ω₃ * (s t).γ₁) t ∧
      HasDerivAt (fun τ ↦ (s τ).γ₃) ((s t).ω₂ * (s t).γ₁ - (s t).ω₁ * (s t).γ₂) t := by
  unfold IsFirstFlowAt
  simp only [firstFlowRhs_ω₁, firstFlowRhs_ω₂, firstFlowRhs_ω₃,
    firstFlowRhs_γ₁, firstFlowRhs_γ₂, firstFlowRhs_γ₃]

/-- Under Kowalevski's specialization `A = B = 2 C`, `ζ₀ = η₀ = 0`, `C ≠ 0`, and
`c₀ = -Mg ξ₀ / C`, the Euler–Poisson equations are equivalent to the first-flow ODEs. -/
theorem isEulerPoissonSolution_iff_isFirstFlowAt (p : RigidBodyParams) (c₀ : ℝ)
    (hA : p.A = 2 * p.C) (hB : p.B = 2 * p.C) (hζ : p.ζ₀ = 0) (hη : p.η₀ = 0)
    (hC : p.C ≠ 0) (hc₀ : c₀ = -p.Mg * p.ξ₀ / p.C) (s : ℝ → TopState) (t : ℝ) :
    IsEulerPoissonSolution p s t ↔ IsFirstFlowAt c₀ s t := by
  have h1 : ((p.B - p.C) * (s t).ω₂ * (s t).ω₃ -
      p.Mg * (p.η₀ * (s t).γ₃ - p.ζ₀ * (s t).γ₂)) / p.A = ((s t).ω₂ * (s t).ω₃) / 2 := by
    rw [hA, hB, hη, hζ]
    field_simp
    ring
  have h2 : ((p.C - p.A) * (s t).ω₃ * (s t).ω₁ -
      p.Mg * (p.ζ₀ * (s t).γ₁ - p.ξ₀ * (s t).γ₃)) / p.B =
      (-(s t).ω₃ * (s t).ω₁ - c₀ * (s t).γ₃) / 2 := by
    rw [hA, hB, hζ, hc₀]
    field_simp
    ring
  have h3 : ((p.A - p.B) * (s t).ω₁ * (s t).ω₂ -
      p.Mg * (p.ξ₀ * (s t).γ₂ - p.η₀ * (s t).γ₁)) / p.C = c₀ * (s t).γ₂ := by
    rw [hA, hB, hη, hc₀]
    field_simp
    ring
  simp only [isEulerPoissonSolution_iff, isFirstFlowAt_iff, h1, h2, h3]

/-! ### 2. Kowalevski Auxiliary Variables and Four Conserved Quantities -/

/-- First auxiliary Kowalevski variable `γ̂₁ = γ₁ + (ω₁² - ω₂²) / c₀`. -/
noncomputable def gammaHat₁ (c₀ : ℝ) (s : TopState) : ℝ :=
  s.γ₁ + (s.ω₁ ^ 2 - s.ω₂ ^ 2) / c₀

/-- Evaluation lemma for `gammaHat₁`. -/
@[simp]
theorem gammaHat₁_apply (c₀ : ℝ) (s : TopState) :
    gammaHat₁ c₀ s = s.γ₁ + (s.ω₁ ^ 2 - s.ω₂ ^ 2) / c₀ := by
  unfold gammaHat₁; rfl

/-- Second auxiliary Kowalevski variable `γ̂₂ = γ₂ + 2 ω₁ ω₂ / c₀`. -/
noncomputable def gammaHat₂ (c₀ : ℝ) (s : TopState) : ℝ :=
  s.γ₂ + 2 * s.ω₁ * s.ω₂ / c₀

/-- Evaluation lemma for `gammaHat₂`. -/
@[simp]
theorem gammaHat₂_apply (c₀ : ℝ) (s : TopState) :
    gammaHat₂ c₀ s = s.γ₂ + 2 * s.ω₁ * s.ω₂ / c₀ := by
  unfold gammaHat₂; rfl

/-- Along the first flow with `c₀ ≠ 0`, the auxiliary variables `(γ̂₁, γ̂₂)` satisfy
`dγ̂₁/dt = ω₃ γ̂₂` and `dγ̂₂/dt = -ω₃ γ̂₁`. -/
theorem hasDerivAt_gammaHat {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {s : ℝ → TopState} {t : ℝ}
    (hs : IsFirstFlowAt c₀ s t) :
    HasDerivAt (fun τ ↦ gammaHat₁ c₀ (s τ)) ((s t).ω₃ * gammaHat₂ c₀ (s t)) t ∧
    HasDerivAt (fun τ ↦ gammaHat₂ c₀ (s τ)) (-(s t).ω₃ * gammaHat₁ c₀ (s t)) t := by
  rcases (isFirstFlowAt_iff c₀ s t).mp hs with ⟨hω₁, hω₂, _, hγ₁, hγ₂, _⟩
  refine ⟨?_, ?_⟩
  · have hd₁ : HasDerivAt (fun τ ↦ (s τ).γ₁ + ((s τ).ω₁ ^ 2 - (s τ).ω₂ ^ 2) / c₀)
        (((s t).ω₃ * (s t).γ₂ - (s t).ω₂ * (s t).γ₃) +
          ((2 * (s t).ω₁ ^ (2 - 1) * (((s t).ω₂ * (s t).ω₃) / 2)) -
            (2 * (s t).ω₂ ^ (2 - 1) * ((-(s t).ω₃ * (s t).ω₁ - c₀ * (s t).γ₃) / 2))) / c₀) t := by
      convert hγ₁.add (((hω₁.pow 2).sub (hω₂.pow 2)).div_const c₀) using 1
    convert hd₁ using 1
    · ext τ; exact gammaHat₁_apply c₀ (s τ)
    · simp only [gammaHat₂_apply]
      field_simp
      ring
  · have hd₂ : HasDerivAt (fun τ ↦ (s τ).γ₂ + 2 * (s τ).ω₁ * (s τ).ω₂ / c₀)
        (((s t).ω₁ * (s t).γ₃ - (s t).ω₃ * (s t).γ₁) +
          ((2 * (((s t).ω₂ * (s t).ω₃) / 2) * (s t).ω₂ +
            2 * (s t).ω₁ * ((-(s t).ω₃ * (s t).ω₁ - c₀ * (s t).γ₃) / 2)) / c₀)) t := by
      convert hγ₂.add ((((hω₁.const_mul 2).mul hω₂)).div_const c₀) using 1
    convert hd₂ using 1
    · ext τ; exact gammaHat₂_apply c₀ (s τ)
    · simp only [gammaHat₁_apply]
      field_simp
      ring

/-- Energy integral `2 ω₁² + 2 ω₂² + ω₃² - 2 c₀ γ₁`. -/
def energyIntegral (c₀ : ℝ) (s : TopState) : ℝ :=
  2 * s.ω₁ ^ 2 + 2 * s.ω₂ ^ 2 + s.ω₃ ^ 2 - 2 * c₀ * s.γ₁

/-- Evaluation lemma for `energyIntegral`. -/
@[simp]
theorem energyIntegral_apply (c₀ : ℝ) (s : TopState) :
    energyIntegral c₀ s = 2 * s.ω₁ ^ 2 + 2 * s.ω₂ ^ 2 + s.ω₃ ^ 2 - 2 * c₀ * s.γ₁ := by
  unfold energyIntegral; rfl

/-- Vertical component of angular momentum `2 ω₁ γ₁ + 2 ω₂ γ₂ + ω₃ γ₃`. -/
def angMomIntegral (s : TopState) : ℝ :=
  2 * s.ω₁ * s.γ₁ + 2 * s.ω₂ * s.γ₂ + s.ω₃ * s.γ₃

/-- Evaluation lemma for `angMomIntegral`. -/
@[simp]
theorem angMomIntegral_apply (s : TopState) :
    angMomIntegral s = 2 * s.ω₁ * s.γ₁ + 2 * s.ω₂ * s.γ₂ + s.ω₃ * s.γ₃ := by
  unfold angMomIntegral; rfl

/-- Squared Euclidean norm of the direction cosines `γ₁² + γ₂² + γ₃²`. -/
def dirCosineNorm (s : TopState) : ℝ :=
  s.γ₁ ^ 2 + s.γ₂ ^ 2 + s.γ₃ ^ 2

/-- Evaluation lemma for `dirCosineNorm`. -/
@[simp]
theorem dirCosineNorm_apply (s : TopState) :
    dirCosineNorm s = s.γ₁ ^ 2 + s.γ₂ ^ 2 + s.γ₃ ^ 2 := by
  unfold dirCosineNorm; rfl

/-- Kowalevski fourth conserved quantity `(c₀ γ̂₁)² + (c₀ γ̂₂)²`. -/
noncomputable def kowalevskiIntegral (c₀ : ℝ) (s : TopState) : ℝ :=
  (c₀ * gammaHat₁ c₀ s) ^ 2 + (c₀ * gammaHat₂ c₀ s) ^ 2

/-- Evaluation lemma for `kowalevskiIntegral`. -/
@[simp]
theorem kowalevskiIntegral_apply (c₀ : ℝ) (s : TopState) :
    kowalevskiIntegral c₀ s = (c₀ * gammaHat₁ c₀ s) ^ 2 + (c₀ * gammaHat₂ c₀ s) ^ 2 := by
  unfold kowalevskiIntegral; rfl

/-- Conservation of energy along the first flow. -/
theorem hasDerivAt_energyIntegral {c₀ : ℝ} {s : ℝ → TopState} {t : ℝ}
    (hs : IsFirstFlowAt c₀ s t) :
    HasDerivAt (fun τ ↦ energyIntegral c₀ (s τ)) 0 t := by
  rcases (isFirstFlowAt_iff c₀ s t).mp hs with ⟨hω₁, hω₂, hω₃, hγ₁, _, _⟩
  have hd := (((hω₁.pow 2).const_mul 2).add ((hω₂.pow 2).const_mul 2)).add
    (hω₃.pow 2) |>.sub (hγ₁.const_mul (2 * c₀))
  convert hd using 1
  · ext τ
    simp only [energyIntegral_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply]
  · norm_num; ring

/-- Conservation of vertical angular momentum along the first flow. -/
theorem hasDerivAt_angMomIntegral {c₀ : ℝ} {s : ℝ → TopState} {t : ℝ}
    (hs : IsFirstFlowAt c₀ s t) :
    HasDerivAt (fun τ ↦ angMomIntegral (s τ)) 0 t := by
  rcases (isFirstFlowAt_iff c₀ s t).mp hs with ⟨hω₁, hω₂, hω₃, hγ₁, hγ₂, hγ₃⟩
  have hd := (((hω₁.const_mul 2).mul hγ₁).add ((hω₂.const_mul 2).mul hγ₂)).add (hω₃.mul hγ₃)
  convert hd using 1
  · ext τ
    simp only [angMomIntegral_apply, Pi.add_apply, Pi.mul_apply]
  · ring

/-- Conservation of the direction-cosine norm along the first flow. -/
theorem hasDerivAt_dirCosineNorm {c₀ : ℝ} {s : ℝ → TopState} {t : ℝ}
    (hs : IsFirstFlowAt c₀ s t) :
    HasDerivAt (fun τ ↦ dirCosineNorm (s τ)) 0 t := by
  rcases (isFirstFlowAt_iff c₀ s t).mp hs with ⟨_, _, _, hγ₁, hγ₂, hγ₃⟩
  have hd := ((hγ₁.pow 2).add (hγ₂.pow 2)).add (hγ₃.pow 2)
  convert hd using 1
  · ext τ
    simp only [dirCosineNorm_apply, Pi.add_apply, Pi.pow_apply]
  · norm_num; ring

/-- Conservation of Kowalevski's fourth integral along the first flow when `c₀ ≠ 0`. -/
theorem hasDerivAt_kowalevskiIntegral {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {s : ℝ → TopState} {t : ℝ}
    (hs : IsFirstFlowAt c₀ s t) :
    HasDerivAt (fun τ ↦ kowalevskiIntegral c₀ (s τ)) 0 t := by
  rcases hasDerivAt_gammaHat hc₀ hs with ⟨h₁, h₂⟩
  have hd := ((h₁.const_mul c₀).pow 2).add ((h₂.const_mul c₀).pow 2)
  convert hd using 1
  · ext τ
    simp only [kowalevskiIntegral_apply, Pi.add_apply, Pi.pow_apply]
  · norm_num; ring

/-- Predicate asserting that a state `s` lies on the level set defined by the four integration
constants `(ℓ₁, ℓ, k)` of `p : KowalevskiParams`. -/
def HasConservedIntegrals (p : KowalevskiParams) (s : TopState) : Prop :=
  energyIntegral p.c₀ s = 6 * p.ℓ₁ ∧
  angMomIntegral s = 2 * p.ℓ ∧
  dirCosineNorm s = 1 ∧
  kowalevskiIntegral p.c₀ s = p.k ^ 2

/-- Unfolding lemma for `HasConservedIntegrals`. -/
@[simp]
theorem hasConservedIntegrals_iff (p : KowalevskiParams) (s : TopState) :
    HasConservedIntegrals p s ↔
      energyIntegral p.c₀ s = 6 * p.ℓ₁ ∧
      angMomIntegral s = 2 * p.ℓ ∧
      dirCosineNorm s = 1 ∧
      kowalevskiIntegral p.c₀ s = p.k ^ 2 := by
  unfold HasConservedIntegrals; rfl

/-! ### 3. Complex Dynamical Variables and Polynomial Identities -/

/-- First complex angular velocity variable `x₁ = ω₁ + i ω₂`. -/
def xVar₁ (s : TopState) : ℂ :=
  (s.ω₁ : ℂ) + Complex.I * (s.ω₂ : ℂ)

/-- Evaluation lemma for `xVar₁`. -/
@[simp]
theorem xVar₁_apply (s : TopState) :
    xVar₁ s = (s.ω₁ : ℂ) + Complex.I * (s.ω₂ : ℂ) := by
  unfold xVar₁; rfl

/-- Second complex angular velocity variable `x₂ = ω₁ - i ω₂`. -/
def xVar₂ (s : TopState) : ℂ :=
  (s.ω₁ : ℂ) - Complex.I * (s.ω₂ : ℂ)

/-- Evaluation lemma for `xVar₂`. -/
@[simp]
theorem xVar₂_apply (s : TopState) :
    xVar₂ s = (s.ω₁ : ℂ) - Complex.I * (s.ω₂ : ℂ) := by
  unfold xVar₂; rfl

/-- First complex Kowalevski variable `ξ₁ = c₀ (γ₁ + i γ₂) + x₁²`. -/
def xiVar₁ (c₀ : ℝ) (s : TopState) : ℂ :=
  (c₀ : ℂ) * ((s.γ₁ : ℂ) + Complex.I * (s.γ₂ : ℂ)) + (xVar₁ s) ^ 2

/-- Evaluation lemma for `xiVar₁`. -/
@[simp]
theorem xiVar₁_apply (c₀ : ℝ) (s : TopState) :
    xiVar₁ c₀ s = (c₀ : ℂ) * ((s.γ₁ : ℂ) + Complex.I * (s.γ₂ : ℂ)) + (xVar₁ s) ^ 2 := by
  unfold xiVar₁; rfl

/-- Second complex Kowalevski variable `ξ₂ = c₀ (γ₁ - i γ₂) + x₂²`. -/
def xiVar₂ (c₀ : ℝ) (s : TopState) : ℂ :=
  (c₀ : ℂ) * ((s.γ₁ : ℂ) - Complex.I * (s.γ₂ : ℂ)) + (xVar₂ s) ^ 2

/-- Evaluation lemma for `xiVar₂`. -/
@[simp]
theorem xiVar₂_apply (c₀ : ℝ) (s : TopState) :
    xiVar₂ c₀ s = (c₀ : ℂ) * ((s.γ₁ : ℂ) - Complex.I * (s.γ₂ : ℂ)) + (xVar₂ s) ^ 2 := by
  unfold xiVar₂; rfl

/-- Relation between `ξ₁` and `c₀ (γ̂₁ + i γ̂₂)` when `c₀ ≠ 0`. -/
theorem xiVar₁_eq_c₀_mul_gammaHat {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (s : TopState) :
    xiVar₁ c₀ s = (c₀ : ℂ) * ((gammaHat₁ c₀ s : ℂ) + Complex.I * (gammaHat₂ c₀ s : ℂ)) := by
  have hc₀C : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀
  simp only [xiVar₁_apply, xVar₁_apply, gammaHat₁_apply, gammaHat₂_apply,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp
  calc
    (c₀ : ℂ) * ((s.γ₁ : ℂ) + Complex.I * (s.γ₂ : ℂ)) +
        ((s.ω₁ : ℂ) + Complex.I * (s.ω₂ : ℂ)) ^ 2
      = (c₀ : ℂ) * (s.γ₁ : ℂ) + Complex.I * ((c₀ : ℂ) * (s.γ₂ : ℂ)) +
          ((s.ω₁ : ℂ) ^ 2 + (Complex.I ^ 2) * (s.ω₂ : ℂ) ^ 2 +
            2 * Complex.I * (s.ω₁ : ℂ) * (s.ω₂ : ℂ)) := by ring
    _ = (c₀ : ℂ) * (s.γ₁ : ℂ) + ((s.ω₁ : ℂ) ^ 2 - (s.ω₂ : ℂ) ^ 2) +
          Complex.I * ((c₀ : ℂ) * (s.γ₂ : ℂ) + (s.ω₁ : ℂ) * (s.ω₂ : ℂ) * 2) := by
        rw [Complex.I_sq]
        ring

/-- Relation between `ξ₂` and `c₀ (γ̂₁ - i γ̂₂)` when `c₀ ≠ 0`. -/
theorem xiVar₂_eq_c₀_mul_gammaHat {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (s : TopState) :
    xiVar₂ c₀ s = (c₀ : ℂ) * ((gammaHat₁ c₀ s : ℂ) - Complex.I * (gammaHat₂ c₀ s : ℂ)) := by
  have hc₀C : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀
  simp only [xiVar₂_apply, xVar₂_apply, gammaHat₁_apply, gammaHat₂_apply,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp
  calc
    (c₀ : ℂ) * ((s.γ₁ : ℂ) - Complex.I * (s.γ₂ : ℂ)) +
        ((s.ω₁ : ℂ) - Complex.I * (s.ω₂ : ℂ)) ^ 2
      = (c₀ : ℂ) * (s.γ₁ : ℂ) - Complex.I * ((c₀ : ℂ) * (s.γ₂ : ℂ)) +
          ((s.ω₁ : ℂ) ^ 2 + (Complex.I ^ 2) * (s.ω₂ : ℂ) ^ 2 -
            2 * Complex.I * (s.ω₁ : ℂ) * (s.ω₂ : ℂ)) := by ring
    _ = (c₀ : ℂ) * (s.γ₁ : ℂ) + ((s.ω₁ : ℂ) ^ 2 - (s.ω₂ : ℂ) ^ 2) -
          Complex.I * ((c₀ : ℂ) * (s.γ₂ : ℂ) + (s.ω₁ : ℂ) * (s.ω₂ : ℂ) * 2) := by
        rw [Complex.I_sq]
        ring

/-- Product identity `ξ₁ ξ₂ = k²` from Kowalevski's conserved integral when `c₀ ≠ 0`. -/
theorem xiVar₁_mul_xiVar₂ {c₀ k : ℝ} (hc₀ : c₀ ≠ 0) (s : TopState)
    (hk : kowalevskiIntegral c₀ s = k ^ 2) :
    xiVar₁ c₀ s * xiVar₂ c₀ s = (k : ℂ) ^ 2 := by
  rw [xiVar₁_eq_c₀_mul_gammaHat hc₀ s, xiVar₂_eq_c₀_mul_gammaHat hc₀ s]
  have hkC : ((kowalevskiIntegral c₀ s : ℝ) : ℂ) = ((k ^ 2 : ℝ) : ℂ) := congrArg _ hk
  simp only [kowalevskiIntegral_apply, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_mul] at hkC
  calc
    (c₀ : ℂ) * ((gammaHat₁ c₀ s : ℂ) + Complex.I * (gammaHat₂ c₀ s : ℂ)) *
        ((c₀ : ℂ) * ((gammaHat₁ c₀ s : ℂ) - Complex.I * (gammaHat₂ c₀ s : ℂ)))
      = ((c₀ : ℂ) * (gammaHat₁ c₀ s : ℂ)) ^ 2 -
          (Complex.I ^ 2) * ((c₀ : ℂ) * (gammaHat₂ c₀ s : ℂ)) ^ 2 := by ring
    _ = ((c₀ : ℂ) * (gammaHat₁ c₀ s : ℂ)) ^ 2 +
          ((c₀ : ℂ) * (gammaHat₂ c₀ s : ℂ)) ^ 2 := by rw [Complex.I_sq]; ring
    _ = (k : ℂ) ^ 2 := hkC

/-- Polynomial `𝒜(x₁, x₂) = 6 ℓ₁ - (x₁ + x₂)²`. -/
def polyA (p : KowalevskiParams) (x₁ x₂ : ℂ) : ℂ :=
  6 * (p.ℓ₁ : ℂ) - (x₁ + x₂) ^ 2

/-- Evaluation lemma for `polyA`. -/
@[simp]
theorem polyA_apply (p : KowalevskiParams) (x₁ x₂ : ℂ) :
    polyA p x₁ x₂ = 6 * (p.ℓ₁ : ℂ) - (x₁ + x₂) ^ 2 := by
  unfold polyA; rfl

/-- Polynomial `ℬ(x₁, x₂) = 2 ℓ c₀ + x₁ x₂ (x₁ + x₂)`. -/
def polyB (p : KowalevskiParams) (x₁ x₂ : ℂ) : ℂ :=
  2 * (p.ℓ : ℂ) * (p.c₀ : ℂ) + x₁ * x₂ * (x₁ + x₂)

/-- Evaluation lemma for `polyB`. -/
@[simp]
theorem polyB_apply (p : KowalevskiParams) (x₁ x₂ : ℂ) :
    polyB p x₁ x₂ = 2 * (p.ℓ : ℂ) * (p.c₀ : ℂ) + x₁ * x₂ * (x₁ + x₂) := by
  unfold polyB; rfl

/-- Polynomial `𝒞(x₁, x₂) = c₀² - k² - x₁² x₂²`. -/
def polyC (p : KowalevskiParams) (x₁ x₂ : ℂ) : ℂ :=
  (p.c₀ : ℂ) ^ 2 - (p.k : ℂ) ^ 2 - x₁ ^ 2 * x₂ ^ 2

/-- Evaluation lemma for `polyC`. -/
@[simp]
theorem polyC_apply (p : KowalevskiParams) (x₁ x₂ : ℂ) :
    polyC p x₁ x₂ = (p.c₀ : ℂ) ^ 2 - (p.k : ℂ) ^ 2 - x₁ ^ 2 * x₂ ^ 2 := by
  unfold polyC; rfl

/-- Univariate Kowalevski quartic polynomial `R(x) = -x⁴ + 6 ℓ₁ x² + 4 ℓ c₀ x + c₀² - k²`. -/
def polyR (p : KowalevskiParams) (x : ℂ) : ℂ :=
  -x ^ 4 + 6 * (p.ℓ₁ : ℂ) * x ^ 2 + 4 * (p.ℓ : ℂ) * (p.c₀ : ℂ) * x +
    (p.c₀ : ℂ) ^ 2 - (p.k : ℂ) ^ 2

/-- Evaluation lemma for `polyR`. -/
@[simp]
theorem polyR_apply (p : KowalevskiParams) (x : ℂ) :
    polyR p x = -x ^ 4 + 6 * (p.ℓ₁ : ℂ) * x ^ 2 + 4 * (p.ℓ : ℂ) * (p.c₀ : ℂ) * x +
      (p.c₀ : ℂ) ^ 2 - (p.k : ℂ) ^ 2 := by
  unfold polyR; rfl

/-- Discriminant polynomial `R₁(x₁, x₂) = 𝒜(x₁, x₂) 𝒞(x₁, x₂) - ℬ(x₁, x₂)²`. -/
def polyR₁ (p : KowalevskiParams) (x₁ x₂ : ℂ) : ℂ :=
  polyA p x₁ x₂ * polyC p x₁ x₂ - (polyB p x₁ x₂) ^ 2

/-- Evaluation lemma for `polyR₁`. -/
@[simp]
theorem polyR₁_apply (p : KowalevskiParams) (x₁ x₂ : ℂ) :
    polyR₁ p x₁ x₂ = polyA p x₁ x₂ * polyC p x₁ x₂ - (polyB p x₁ x₂) ^ 2 := by
  unfold polyR₁; rfl

/-- Symmetric biquadratic polynomial
`R(x₁, x₂) = -x₁² x₂² + 6 ℓ₁ x₁ x₂ + 2 ℓ c₀ (x₁ + x₂) + c₀² - k²`. -/
def polyR₂ (p : KowalevskiParams) (x₁ x₂ : ℂ) : ℂ :=
  -x₁ ^ 2 * x₂ ^ 2 + 6 * (p.ℓ₁ : ℂ) * x₁ * x₂ + 2 * (p.ℓ : ℂ) * (p.c₀ : ℂ) * (x₁ + x₂) +
    (p.c₀ : ℂ) ^ 2 - (p.k : ℂ) ^ 2

/-- Evaluation lemma for `polyR₂`. -/
@[simp]
theorem polyR₂_apply (p : KowalevskiParams) (x₁ x₂ : ℂ) :
    polyR₂ p x₁ x₂ = -x₁ ^ 2 * x₂ ^ 2 + 6 * (p.ℓ₁ : ℂ) * x₁ * x₂ +
      2 * (p.ℓ : ℂ) * (p.c₀ : ℂ) * (x₁ + x₂) + (p.c₀ : ℂ) ^ 2 - (p.k : ℂ) ^ 2 := by
  unfold polyR₂; rfl

/-- Quadratic representation `R(x₁) = 𝒜 x₁² + 2 ℬ x₁ + 𝒞`. -/
theorem polyR_eq_quadratic_left (p : KowalevskiParams) (x₁ x₂ : ℂ) :
    polyR p x₁ = polyA p x₁ x₂ * x₁ ^ 2 + 2 * polyB p x₁ x₂ * x₁ + polyC p x₁ x₂ := by
  simp only [polyR_apply, polyA_apply, polyB_apply, polyC_apply]
  ring

/-- Quadratic representation `R(x₂) = 𝒜 x₂² + 2 ℬ x₂ + 𝒞`. -/
theorem polyR_eq_quadratic_right (p : KowalevskiParams) (x₁ x₂ : ℂ) :
    polyR p x₂ = polyA p x₁ x₂ * x₂ ^ 2 + 2 * polyB p x₁ x₂ * x₂ + polyC p x₁ x₂ := by
  simp only [polyR_apply, polyA_apply, polyB_apply, polyC_apply]
  ring

/-- Bilinear representation `R(x₁, x₂) = 𝒜 x₁ x₂ + ℬ (x₁ + x₂) + 𝒞`. -/
theorem polyR₂_eq_bilinear (p : KowalevskiParams) (x₁ x₂ : ℂ) :
    polyR₂ p x₁ x₂ = polyA p x₁ x₂ * x₁ * x₂ + polyB p x₁ x₂ * (x₁ + x₂) + polyC p x₁ x₂ := by
  simp only [polyR₂_apply, polyA_apply, polyB_apply, polyC_apply]
  ring

/-- Diagonal identity `R(x, x) = R(x)`. -/
theorem polyR₂_self (p : KowalevskiParams) (x : ℂ) :
    polyR₂ p x x = polyR p x := by
  simp only [polyR₂_apply, polyR_apply]
  ring

/-- Expanded polynomial form of `R₁(x₁, x₂)`. -/
theorem polyR₁_expand (p : KowalevskiParams) (x₁ x₂ : ℂ) :
    polyR₁ p x₁ x₂ =
      -6 * (p.ℓ₁ : ℂ) * x₁ ^ 2 * x₂ ^ 2 -
      4 * (p.ℓ : ℂ) * (p.c₀ : ℂ) * (x₁ + x₂) * x₁ * x₂ -
      ((p.c₀ : ℂ) ^ 2 - (p.k : ℂ) ^ 2) * (x₁ + x₂) ^ 2 +
      6 * (p.ℓ₁ : ℂ) * ((p.c₀ : ℂ) ^ 2 - (p.k : ℂ) ^ 2) -
      4 * (p.ℓ : ℂ) ^ 2 * (p.c₀ : ℂ) ^ 2 := by
  simp only [polyR₁_apply, polyA_apply, polyB_apply, polyC_apply]
  ring

/-- Fundamental polynomial syzygy `R(x₁) R(x₂) - (x₁ - x₂)² R₁(x₁, x₂) = R(x₁, x₂)²`. -/
theorem polyR_mul_polyR_sub_sq (p : KowalevskiParams) (x₁ x₂ : ℂ) :
    polyR p x₁ * polyR p x₂ - (x₁ - x₂) ^ 2 * polyR₁ p x₁ x₂ = (polyR₂ p x₁ x₂) ^ 2 := by
  simp only [polyR_apply, polyR₁_apply, polyR₂_apply, polyA_apply, polyB_apply, polyC_apply]
  ring

/-- Expression of `ω₃²` in terms of `x₁, x₂, ξ₁, ξ₂` from the energy integral. -/
theorem omega₃_sq_eq {p : KowalevskiParams} {s : TopState}
    (hs : HasConservedIntegrals p s) :
    ((s.ω₃ : ℂ)) ^ 2 = polyA p (xVar₁ s) (xVar₂ s) + xiVar₁ p.c₀ s + xiVar₂ p.c₀ s := by
  have hE : ((energyIntegral p.c₀ s : ℝ) : ℂ) = ((6 * p.ℓ₁ : ℝ) : ℂ) :=
    congrArg _ hs.1
  simp only [energyIntegral_apply, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat] at hE
  simp only [polyA_apply, xiVar₁_apply, xiVar₂_apply, xVar₁_apply, xVar₂_apply]
  have halg :
      (6 * (p.ℓ₁ : ℂ) -
        (((s.ω₁ : ℂ) + Complex.I * (s.ω₂ : ℂ)) +
          ((s.ω₁ : ℂ) - Complex.I * (s.ω₂ : ℂ))) ^ 2 +
        ((p.c₀ : ℂ) * ((s.γ₁ : ℂ) + Complex.I * (s.γ₂ : ℂ)) +
          ((s.ω₁ : ℂ) + Complex.I * (s.ω₂ : ℂ)) ^ 2) +
        ((p.c₀ : ℂ) * ((s.γ₁ : ℂ) - Complex.I * (s.γ₂ : ℂ)) +
          ((s.ω₁ : ℂ) - Complex.I * (s.ω₂ : ℂ)) ^ 2)) -
      ((s.ω₃ : ℂ)) ^ 2 =
      (6 * (p.ℓ₁ : ℂ) -
        (2 * (s.ω₁ : ℂ) ^ 2 + 2 * (s.ω₂ : ℂ) ^ 2 + (s.ω₃ : ℂ) ^ 2 -
          2 * (p.c₀ : ℂ) * (s.γ₁ : ℂ))) +
        2 * (s.ω₂ : ℂ) ^ 2 * (Complex.I ^ 2 + 1) := by
    ring
  rw [Complex.I_sq] at halg
  linear_combination -halg + hE

/-- Expression of `c₀ ω₃ γ₃` in terms of `x₁, x₂, ξ₁, ξ₂` from vertical angular momentum. -/
theorem c₀_mul_omega₃_mul_gamma₃_eq {p : KowalevskiParams} {s : TopState}
    (hs : HasConservedIntegrals p s) :
    (p.c₀ : ℂ) * (s.ω₃ : ℂ) * (s.γ₃ : ℂ) =
      polyB p (xVar₁ s) (xVar₂ s) - xVar₁ s * xiVar₂ p.c₀ s - xVar₂ s * xiVar₁ p.c₀ s := by
  have hL : ((angMomIntegral s : ℝ) : ℂ) = ((2 * p.ℓ : ℝ) : ℂ) :=
    congrArg _ hs.2.1
  simp only [angMomIntegral_apply, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat] at hL
  simp only [polyB_apply, xiVar₁_apply, xiVar₂_apply, xVar₁_apply, xVar₂_apply]
  have halg :
      (2 * (p.ℓ : ℂ) * (p.c₀ : ℂ) +
        ((s.ω₁ : ℂ) + Complex.I * (s.ω₂ : ℂ)) * ((s.ω₁ : ℂ) - Complex.I * (s.ω₂ : ℂ)) *
          ((s.ω₁ : ℂ) + Complex.I * (s.ω₂ : ℂ) + ((s.ω₁ : ℂ) - Complex.I * (s.ω₂ : ℂ))) -
        ((s.ω₁ : ℂ) + Complex.I * (s.ω₂ : ℂ)) *
          ((p.c₀ : ℂ) * ((s.γ₁ : ℂ) - Complex.I * (s.γ₂ : ℂ)) +
            ((s.ω₁ : ℂ) - Complex.I * (s.ω₂ : ℂ)) ^ 2) -
        ((s.ω₁ : ℂ) - Complex.I * (s.ω₂ : ℂ)) *
          ((p.c₀ : ℂ) * ((s.γ₁ : ℂ) + Complex.I * (s.γ₂ : ℂ)) +
            ((s.ω₁ : ℂ) + Complex.I * (s.ω₂ : ℂ)) ^ 2)) -
      (p.c₀ : ℂ) * (s.ω₃ : ℂ) * (s.γ₃ : ℂ) =
      (p.c₀ : ℂ) * ((2 * (p.ℓ : ℂ)) -
        (2 * (s.ω₁ : ℂ) * (s.γ₁ : ℂ) + 2 * (s.ω₂ : ℂ) * (s.γ₂ : ℂ) +
          (s.ω₃ : ℂ) * (s.γ₃ : ℂ))) +
        2 * (p.c₀ : ℂ) * (s.ω₂ : ℂ) * (s.γ₂ : ℂ) * (Complex.I ^ 2 + 1) := by
    ring
  rw [Complex.I_sq] at halg
  linear_combination -halg + (p.c₀ : ℂ) * hL

/-- Expression of `c₀² γ₃²` in terms of `x₁, x₂, ξ₁, ξ₂` from direction cosines and
Kowalevski's conserved integral when `p.c₀ ≠ 0`. -/
theorem c₀_sq_mul_gamma₃_sq_eq {p : KowalevskiParams} (hc₀ : p.c₀ ≠ 0) {s : TopState}
    (hs : HasConservedIntegrals p s) :
    ((p.c₀ : ℂ) * (s.γ₃ : ℂ)) ^ 2 =
      polyC p (xVar₁ s) (xVar₂ s) + (xVar₁ s) ^ 2 * xiVar₂ p.c₀ s +
        (xVar₂ s) ^ 2 * xiVar₁ p.c₀ s := by
  have hc₀C : (p.c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀
  have hG : ((dirCosineNorm s : ℝ) : ℂ) = (1 : ℂ) := congrArg _ hs.2.2.1
  have hK : ((kowalevskiIntegral p.c₀ s : ℝ) : ℂ) = ((p.k ^ 2 : ℝ) : ℂ) :=
    congrArg _ hs.2.2.2
  simp only [dirCosineNorm_apply, Complex.ofReal_add, Complex.ofReal_pow] at hG
  simp only [kowalevskiIntegral_apply, gammaHat₁_apply, gammaHat₂_apply,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_ofNat] at hK
  simp only [polyC_apply, xiVar₁_apply, xiVar₂_apply, xVar₁_apply, xVar₂_apply]
  field_simp at hK
  have hLHS :
      (p.c₀ : ℂ) ^ 2 - (p.k : ℂ) ^ 2 -
        ((s.ω₁ : ℂ) + Complex.I * (s.ω₂ : ℂ)) ^ 2 * ((s.ω₁ : ℂ) - Complex.I * (s.ω₂ : ℂ)) ^ 2 +
        ((s.ω₁ : ℂ) + Complex.I * (s.ω₂ : ℂ)) ^ 2 *
          ((p.c₀ : ℂ) * ((s.γ₁ : ℂ) - Complex.I * (s.γ₂ : ℂ)) +
            ((s.ω₁ : ℂ) - Complex.I * (s.ω₂ : ℂ)) ^ 2) +
        ((s.ω₁ : ℂ) - Complex.I * (s.ω₂ : ℂ)) ^ 2 *
          ((p.c₀ : ℂ) * ((s.γ₁ : ℂ) + Complex.I * (s.γ₂ : ℂ)) +
            ((s.ω₁ : ℂ) + Complex.I * (s.ω₂ : ℂ)) ^ 2) -
        ((p.c₀ : ℂ) * (s.γ₃ : ℂ)) ^ 2 =
      ((p.c₀ : ℂ) * (s.γ₁ : ℂ) + ((s.ω₁ : ℂ) ^ 2 - (s.ω₂ : ℂ) ^ 2)) ^ 2 +
        ((p.c₀ : ℂ) * (s.γ₂ : ℂ) + 2 * (s.ω₁ : ℂ) * (s.ω₂ : ℂ)) ^ 2 - (p.k : ℂ) ^ 2 +
      (p.c₀ : ℂ) ^ 2 * (1 - ((s.γ₁ : ℂ) ^ 2 + (s.γ₂ : ℂ) ^ 2 + (s.γ₃ : ℂ) ^ 2)) := by
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq]; ring
    ring_nf
    rw [Complex.I_sq, hI4]
    ring
  linear_combination -hLHS - hK + (p.c₀ : ℂ) ^ 2 * hG

/-- Algebraic relation `R₁(x₁, x₂) + k² (x₁ - x₂)² + R(x₁) ξ₂ + R(x₂) ξ₁ = 0` derived from
`(𝒜 + ξ₁ + ξ₂)(𝒞 + x₁² ξ₂ + x₂² ξ₁) = (ℬ - x₁ ξ₂ - x₂ ξ₁)²` and `ξ₁ ξ₂ = k²`. -/
theorem fundamental_xi_rel (p : KowalevskiParams) {x₁ x₂ ξ₁ ξ₂ : ℂ}
    (hξ : ξ₁ * ξ₂ = (p.k : ℂ) ^ 2)
    (hdet : (polyA p x₁ x₂ + ξ₁ + ξ₂) * (polyC p x₁ x₂ + x₁ ^ 2 * ξ₂ + x₂ ^ 2 * ξ₁) =
      (polyB p x₁ x₂ - x₁ * ξ₂ - x₂ * ξ₁) ^ 2) :
    polyR₁ p x₁ x₂ + (p.k : ℂ) ^ 2 * (x₁ - x₂) ^ 2 +
      polyR p x₁ * ξ₂ + polyR p x₂ * ξ₁ = 0 := by
  have h1 := polyR_eq_quadratic_left p x₁ x₂
  have h2 := polyR_eq_quadratic_right p x₁ x₂
  simp only [polyR₁_apply]
  linear_combination hdet - (x₁ - x₂) ^ 2 * hξ + ξ₂ * h1 + ξ₁ * h2

/-- Specialization of `fundamental_xi_rel` to a state satisfying the four conserved integrals
with `p.c₀ ≠ 0`. -/
theorem fundamental_xi_rel_of_conserved {p : KowalevskiParams} (hc₀ : p.c₀ ≠ 0) {s : TopState}
    (hs : HasConservedIntegrals p s) :
    polyR₁ p (xVar₁ s) (xVar₂ s) + (p.k : ℂ) ^ 2 * (xVar₁ s - xVar₂ s) ^ 2 +
      polyR p (xVar₁ s) * xiVar₂ p.c₀ s + polyR p (xVar₂ s) * xiVar₁ p.c₀ s = 0 := by
  refine fundamental_xi_rel p (xiVar₁_mul_xiVar₂ hc₀ s hs.2.2.2) ?_
  rw [← omega₃_sq_eq hs, ← c₀_mul_omega₃_mul_gamma₃_eq hs, ← c₀_sq_mul_gamma₃_sq_eq hc₀ hs]
  ring

/-- Identity `(ξ₁ - x₁²)(ξ₂ - x₂²) = c₀² - (𝒞 + x₁² ξ₂ + x₂² ξ₁)` relating `ξ₁, ξ₂` to `x₁, x₂`
when `p.c₀ ≠ 0`. -/
theorem xi_sub_x_sq_rel {p : KowalevskiParams} (hc₀ : p.c₀ ≠ 0) {s : TopState}
    (hs : HasConservedIntegrals p s) :
    (xiVar₁ p.c₀ s - (xVar₁ s) ^ 2) * (xiVar₂ p.c₀ s - (xVar₂ s) ^ 2) =
      (p.c₀ : ℂ) ^ 2 -
        (polyC p (xVar₁ s) (xVar₂ s) + (xVar₁ s) ^ 2 * xiVar₂ p.c₀ s +
          (xVar₂ s) ^ 2 * xiVar₁ p.c₀ s) := by
  rw [← c₀_sq_mul_gamma₃_sq_eq hc₀ hs]
  have hG : ((dirCosineNorm s : ℝ) : ℂ) = (1 : ℂ) := congrArg _ hs.2.2.1
  simp only [dirCosineNorm_apply, Complex.ofReal_add, Complex.ofReal_pow] at hG
  simp only [xiVar₁_apply, xiVar₂_apply]
  have halg :
      ((p.c₀ : ℂ) * ((s.γ₁ : ℂ) + Complex.I * (s.γ₂ : ℂ))) *
        ((p.c₀ : ℂ) * ((s.γ₁ : ℂ) - Complex.I * (s.γ₂ : ℂ))) -
      ((p.c₀ : ℂ) ^ 2 - ((p.c₀ : ℂ) * (s.γ₃ : ℂ)) ^ 2) =
      (p.c₀ : ℂ) ^ 2 * (((s.γ₁ : ℂ) ^ 2 + (s.γ₂ : ℂ) ^ 2 + (s.γ₃ : ℂ) ^ 2) - 1) -
      (p.c₀ : ℂ) ^ 2 * (s.γ₂ : ℂ) ^ 2 * (Complex.I ^ 2 + 1) := by
    ring
  rw [Complex.I_sq] at halg
  linear_combination halg + (p.c₀ : ℂ) ^ 2 * hG

/-! ### 4. First-Flow Complex ODEs, Kowalevski Variables, and Special Jacobi Inversion -/

/-- First-flow differential equation for `x₁ = ω₁ + i ω₂`:
`dx₁/dt = -i (ω₃ x₁ + c₀ γ₃) / 2`. -/
theorem hasDerivAt_xVar₁ {c₀ : ℝ} {s : ℝ → TopState} {t : ℝ}
    (hs : IsFirstFlowAt c₀ s t) :
    HasDerivAt (fun τ ↦ xVar₁ (s τ))
      (-Complex.I * ((s t).ω₃ * xVar₁ (s t) + c₀ * (s t).γ₃) / 2) t := by
  rcases (isFirstFlowAt_iff c₀ s t).mp hs with ⟨hω₁, hω₂, _, _, _, _⟩
  have hω₁C : HasDerivAt (fun τ ↦ ((s τ).ω₁ : ℂ)) ((((s t).ω₂ * (s t).ω₃) / 2 : ℝ) : ℂ) t :=
    hω₁.ofReal_comp
  have hω₂C : HasDerivAt (fun τ ↦ ((s τ).ω₂ : ℂ))
      (((-(s t).ω₃ * (s t).ω₁ - c₀ * (s t).γ₃) / 2 : ℝ) : ℂ) t :=
    hω₂.ofReal_comp
  have hd : HasDerivAt (fun τ ↦ xVar₁ (s τ))
      ((((s t).ω₂ * (s t).ω₃) / 2 : ℝ) +
        Complex.I * (((-(s t).ω₃ * (s t).ω₁ - c₀ * (s t).γ₃) / 2 : ℝ) : ℂ)) t := by
    convert hω₁C.add (hω₂C.const_mul Complex.I) using 1
    ext τ
    simp only [xVar₁_apply, Pi.add_apply]
  convert hd using 1
  simp only [xVar₁_apply, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_ofNat]
  calc
    -Complex.I * ((s t).ω₃ * ((s t).ω₁ + Complex.I * (s t).ω₂) + c₀ * (s t).γ₃) / 2
      = -(Complex.I ^ 2) * ((s t).ω₂ * (s t).ω₃) / 2 +
          Complex.I * (-(s t).ω₃ * (s t).ω₁ - c₀ * (s t).γ₃) / 2 := by ring
    _ = ((s t).ω₂ * (s t).ω₃) / 2 +
          Complex.I * ((-(s t).ω₃ * (s t).ω₁ - c₀ * (s t).γ₃) / 2) := by
        rw [Complex.I_sq]
        ring

/-- First-flow differential equation for `x₂ = ω₁ - i ω₂`:
`dx₂/dt = i (ω₃ x₂ + c₀ γ₃) / 2`. -/
theorem hasDerivAt_xVar₂ {c₀ : ℝ} {s : ℝ → TopState} {t : ℝ}
    (hs : IsFirstFlowAt c₀ s t) :
    HasDerivAt (fun τ ↦ xVar₂ (s τ))
      (Complex.I * ((s t).ω₃ * xVar₂ (s t) + c₀ * (s t).γ₃) / 2) t := by
  rcases (isFirstFlowAt_iff c₀ s t).mp hs with ⟨hω₁, hω₂, _, _, _, _⟩
  have hω₁C : HasDerivAt (fun τ ↦ ((s τ).ω₁ : ℂ)) ((((s t).ω₂ * (s t).ω₃) / 2 : ℝ) : ℂ) t :=
    hω₁.ofReal_comp
  have hω₂C : HasDerivAt (fun τ ↦ ((s τ).ω₂ : ℂ))
      (((-(s t).ω₃ * (s t).ω₁ - c₀ * (s t).γ₃) / 2 : ℝ) : ℂ) t :=
    hω₂.ofReal_comp
  have hd : HasDerivAt (fun τ ↦ xVar₂ (s τ))
      ((((s t).ω₂ * (s t).ω₃) / 2 : ℝ) -
        Complex.I * (((-(s t).ω₃ * (s t).ω₁ - c₀ * (s t).γ₃) / 2 : ℝ) : ℂ)) t := by
    convert hω₁C.sub (hω₂C.const_mul Complex.I) using 1
    ext τ
    simp only [xVar₂_apply, Pi.sub_apply]
  convert hd using 1
  simp only [xVar₂_apply, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_ofNat]
  calc
    Complex.I * ((s t).ω₃ * ((s t).ω₁ - Complex.I * (s t).ω₂) + c₀ * (s t).γ₃) / 2
      = -(Complex.I ^ 2) * ((s t).ω₂ * (s t).ω₃) / 2 -
          Complex.I * (-(s t).ω₃ * (s t).ω₁ - c₀ * (s t).γ₃) / 2 := by ring
    _ = ((s t).ω₂ * (s t).ω₃) / 2 -
          Complex.I * ((-(s t).ω₃ * (s t).ω₁ - c₀ * (s t).γ₃) / 2) := by
        rw [Complex.I_sq]
        ring

/-- Identity `-4 (dx₁/dt)² = R(x₁) + (x₁ - x₂)² ξ₁` along the first flow when `p.c₀ ≠ 0`. -/
theorem neg_four_dx₁_sq {p : KowalevskiParams} (hc₀ : p.c₀ ≠ 0) {s : TopState}
    (hs : HasConservedIntegrals p s) :
    -4 * (-Complex.I * ((s.ω₃ : ℂ) * xVar₁ s + (p.c₀ : ℂ) * (s.γ₃ : ℂ)) / 2) ^ 2 =
      polyR p (xVar₁ s) + (xVar₁ s - xVar₂ s) ^ 2 * xiVar₁ p.c₀ s := by
  have h1 := omega₃_sq_eq hs
  have h2 := c₀_mul_omega₃_mul_gamma₃_eq hs
  have h3 := c₀_sq_mul_gamma₃_sq_eq hc₀ hs
  have hR := polyR_eq_quadratic_left p (xVar₁ s) (xVar₂ s)
  have hI : -4 * (-Complex.I * ((s.ω₃ : ℂ) * xVar₁ s + (p.c₀ : ℂ) * (s.γ₃ : ℂ)) / 2) ^ 2 =
      -(Complex.I ^ 2) * (((s.ω₃ : ℂ)) ^ 2 * (xVar₁ s) ^ 2 +
        2 * ((p.c₀ : ℂ) * (s.ω₃ : ℂ) * (s.γ₃ : ℂ)) * xVar₁ s +
        ((p.c₀ : ℂ) * (s.γ₃ : ℂ)) ^ 2) := by
    ring
  rw [Complex.I_sq] at hI
  linear_combination hI + (xVar₁ s) ^ 2 * h1 + (2 * xVar₁ s) * h2 + h3 - hR

/-- Identity `-4 (dx₂/dt)² = R(x₂) + (x₁ - x₂)² ξ₂` along the first flow when `p.c₀ ≠ 0`. -/
theorem neg_four_dx₂_sq {p : KowalevskiParams} (hc₀ : p.c₀ ≠ 0) {s : TopState}
    (hs : HasConservedIntegrals p s) :
    -4 * (Complex.I * ((s.ω₃ : ℂ) * xVar₂ s + (p.c₀ : ℂ) * (s.γ₃ : ℂ)) / 2) ^ 2 =
      polyR p (xVar₂ s) + (xVar₁ s - xVar₂ s) ^ 2 * xiVar₂ p.c₀ s := by
  have h1 := omega₃_sq_eq hs
  have h2 := c₀_mul_omega₃_mul_gamma₃_eq hs
  have h3 := c₀_sq_mul_gamma₃_sq_eq hc₀ hs
  have hR := polyR_eq_quadratic_right p (xVar₁ s) (xVar₂ s)
  have hI : -4 * (Complex.I * ((s.ω₃ : ℂ) * xVar₂ s + (p.c₀ : ℂ) * (s.γ₃ : ℂ)) / 2) ^ 2 =
      -(Complex.I ^ 2) * (((s.ω₃ : ℂ)) ^ 2 * (xVar₂ s) ^ 2 +
        2 * ((p.c₀ : ℂ) * (s.ω₃ : ℂ) * (s.γ₃ : ℂ)) * xVar₂ s +
        ((p.c₀ : ℂ) * (s.γ₃ : ℂ)) ^ 2) := by
    ring
  rw [Complex.I_sq] at hI
  linear_combination hI + (xVar₂ s) ^ 2 * h1 + (2 * xVar₂ s) * h2 + h3 - hR

/-- Cross-product identity `4 (dx₁/dt)(dx₂/dt) = R(x₁, x₂)` along the first flow when
`p.c₀ ≠ 0`. -/
theorem four_dx₁_mul_dx₂ {p : KowalevskiParams} (hc₀ : p.c₀ ≠ 0) {s : TopState}
    (hs : HasConservedIntegrals p s) :
    4 * (-Complex.I * ((s.ω₃ : ℂ) * xVar₁ s + (p.c₀ : ℂ) * (s.γ₃ : ℂ)) / 2) *
      (Complex.I * ((s.ω₃ : ℂ) * xVar₂ s + (p.c₀ : ℂ) * (s.γ₃ : ℂ)) / 2) =
      polyR₂ p (xVar₁ s) (xVar₂ s) := by
  have h1 := omega₃_sq_eq hs
  have h2 := c₀_mul_omega₃_mul_gamma₃_eq hs
  have h3 := c₀_sq_mul_gamma₃_sq_eq hc₀ hs
  have hR := polyR₂_eq_bilinear p (xVar₁ s) (xVar₂ s)
  have hI :
      4 * (-Complex.I * ((s.ω₃ : ℂ) * xVar₁ s + (p.c₀ : ℂ) * (s.γ₃ : ℂ)) / 2) *
        (Complex.I * ((s.ω₃ : ℂ) * xVar₂ s + (p.c₀ : ℂ) * (s.γ₃ : ℂ)) / 2) =
      -(Complex.I ^ 2) * (((s.ω₃ : ℂ)) ^ 2 * (xVar₁ s * xVar₂ s) +
        ((p.c₀ : ℂ) * (s.ω₃ : ℂ) * (s.γ₃ : ℂ)) * (xVar₁ s + xVar₂ s) +
        ((p.c₀ : ℂ) * (s.γ₃ : ℂ)) ^ 2) := by
    ring
  rw [Complex.I_sq] at hI
  linear_combination hI + (xVar₁ s * xVar₂ s) * h1 + (xVar₁ s + xVar₂ s) * h2 + h3 - hR

/-- First Kowalevski separating variable `s₁ = (R(x₁, x₂) - r₁ r₂) / (2 (x₁ - x₂)²)`. -/
noncomputable def kowalevskiVar₁ (p : KowalevskiParams) (x₁ x₂ r₁ r₂ : ℂ) : ℂ :=
  (polyR₂ p x₁ x₂ - r₁ * r₂) / (2 * (x₁ - x₂) ^ 2)

/-- Evaluation lemma for `kowalevskiVar₁`. -/
@[simp]
theorem kowalevskiVar₁_apply (p : KowalevskiParams) (x₁ x₂ r₁ r₂ : ℂ) :
    kowalevskiVar₁ p x₁ x₂ r₁ r₂ = (polyR₂ p x₁ x₂ - r₁ * r₂) / (2 * (x₁ - x₂) ^ 2) := by
  unfold kowalevskiVar₁; rfl

/-- Second Kowalevski separating variable `s₂ = (R(x₁, x₂) + r₁ r₂) / (2 (x₁ - x₂)²)`. -/
noncomputable def kowalevskiVar₂ (p : KowalevskiParams) (x₁ x₂ r₁ r₂ : ℂ) : ℂ :=
  (polyR₂ p x₁ x₂ + r₁ * r₂) / (2 * (x₁ - x₂) ^ 2)

/-- Evaluation lemma for `kowalevskiVar₂`. -/
@[simp]
theorem kowalevskiVar₂_apply (p : KowalevskiParams) (x₁ x₂ r₁ r₂ : ℂ) :
    kowalevskiVar₂ p x₁ x₂ r₁ r₂ = (polyR₂ p x₁ x₂ + r₁ * r₂) / (2 * (x₁ - x₂) ^ 2) := by
  unfold kowalevskiVar₂; rfl

/-- Difference `s₂ - s₁ = r₁ r₂ / (x₁ - x₂)²` when `x₁ ≠ x₂`. -/
theorem kowalevskiVar₂_sub_kowalevskiVar₁ (p : KowalevskiParams) {x₁ x₂ : ℂ} (hx : x₁ ≠ x₂)
    (r₁ r₂ : ℂ) :
    kowalevskiVar₂ p x₁ x₂ r₁ r₂ - kowalevskiVar₁ p x₁ x₂ r₁ r₂ = r₁ * r₂ / (x₁ - x₂) ^ 2 := by
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  simp only [kowalevskiVar₂_apply, kowalevskiVar₁_apply]
  field_simp
  ring

/-- Auxiliary identity combining `(dx₁/dt)²`, `(dx₂/dt)²`, and `(dx₁/dt)(dx₂/dt)` for both signs
`±` along the first flow. -/
private theorem firstFlow_combination_sq {p : KowalevskiParams} (hc₀ : p.c₀ ≠ 0) {s : TopState}
    (hs : HasConservedIntegrals p s) (hx : xVar₁ s ≠ xVar₂ s)
    {r₁ r₂ : ℂ} (hr₁ : r₁ ^ 2 = polyR p (xVar₁ s)) (hr₂ : r₂ ^ 2 = polyR p (xVar₂ s))
    (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) (σ : ℂ) (hσ : σ ^ 2 = 1) :
    let dx₁ := -Complex.I * ((s.ω₃ : ℂ) * xVar₁ s + (p.c₀ : ℂ) * (s.γ₃ : ℂ)) / 2
    let dx₂ := Complex.I * ((s.ω₃ : ℂ) * xVar₂ s + (p.c₀ : ℂ) * (s.γ₃ : ℂ)) / 2
    (dx₁ / r₁ + σ * (dx₂ / r₂)) ^ 2 =
      -((xVar₁ s - xVar₂ s) ^ 4 / (polyR p (xVar₁ s) * polyR p (xVar₂ s))) *
        (((polyR₂ p (xVar₁ s) (xVar₂ s) - σ * r₁ * r₂) /
          (2 * (xVar₁ s - xVar₂ s) ^ 2)) ^ 2 - (p.k : ℂ) ^ 2 / 4) := by
  intro dx₁ dx₂
  have hsub : xVar₁ s - xVar₂ s ≠ 0 := sub_ne_zero.mpr hx
  have hR₁0 : polyR p (xVar₁ s) ≠ 0 := by rw [← hr₁]; exact pow_ne_zero 2 hr₁0
  have hR₂0 : polyR p (xVar₂ s) ≠ 0 := by rw [← hr₂]; exact pow_ne_zero 2 hr₂0
  have hdx₁ : -4 * dx₁ ^ 2 =
      polyR p (xVar₁ s) + (xVar₁ s - xVar₂ s) ^ 2 * xiVar₁ p.c₀ s :=
    neg_four_dx₁_sq hc₀ hs
  have hdx₂ : -4 * dx₂ ^ 2 =
      polyR p (xVar₂ s) + (xVar₁ s - xVar₂ s) ^ 2 * xiVar₂ p.c₀ s :=
    neg_four_dx₂_sq hc₀ hs
  have hdx₁₂ : 4 * dx₁ * dx₂ = polyR₂ p (xVar₁ s) (xVar₂ s) :=
    four_dx₁_mul_dx₂ hc₀ hs
  have hfund := fundamental_xi_rel_of_conserved hc₀ hs
  have hsyz := polyR_mul_polyR_sub_sq p (xVar₁ s) (xVar₂ s)
  have hnum :
      4 * (dx₁ * r₂ + σ * dx₂ * r₁) ^ 2 =
      -((polyR₂ p (xVar₁ s) (xVar₂ s) - σ * r₁ * r₂) ^ 2 -
        (p.k : ℂ) ^ 2 * (xVar₁ s - xVar₂ s) ^ 4) := by
    calc
      4 * (dx₁ * r₂ + σ * dx₂ * r₁) ^ 2
        = -((-4 * dx₁ ^ 2) * r₂ ^ 2 + (-4 * dx₂ ^ 2) * r₁ ^ 2 * σ ^ 2 -
            2 * σ * (4 * dx₁ * dx₂) * r₁ * r₂) := by ring
      _ = -((polyR p (xVar₁ s) + (xVar₁ s - xVar₂ s) ^ 2 * xiVar₁ p.c₀ s) *
            polyR p (xVar₂ s) +
            (polyR p (xVar₂ s) + (xVar₁ s - xVar₂ s) ^ 2 * xiVar₂ p.c₀ s) *
            polyR p (xVar₁ s) * 1 -
            2 * σ * polyR₂ p (xVar₁ s) (xVar₂ s) * r₁ * r₂) := by
          rw [hdx₁, hdx₂, hdx₁₂, hr₁, hr₂, hσ]
      _ = -((polyR₂ p (xVar₁ s) (xVar₂ s) - σ * r₁ * r₂) ^ 2 -
            (p.k : ℂ) ^ 2 * (xVar₁ s - xVar₂ s) ^ 4) -
            (xVar₁ s - xVar₂ s) ^ 2 *
              (polyR₁ p (xVar₁ s) (xVar₂ s) + (p.k : ℂ) ^ 2 * (xVar₁ s - xVar₂ s) ^ 2 +
                polyR p (xVar₁ s) * xiVar₂ p.c₀ s + polyR p (xVar₂ s) * xiVar₁ p.c₀ s) -
            (polyR p (xVar₁ s) * polyR p (xVar₂ s) -
              (xVar₁ s - xVar₂ s) ^ 2 * polyR₁ p (xVar₁ s) (xVar₂ s) -
              (polyR₂ p (xVar₁ s) (xVar₂ s)) ^ 2) +
            (σ ^ 2 * r₁ ^ 2 * r₂ ^ 2 - polyR p (xVar₁ s) * polyR p (xVar₂ s)) := by
          ring
      _ = -((polyR₂ p (xVar₁ s) (xVar₂ s) - σ * r₁ * r₂) ^ 2 -
            (p.k : ℂ) ^ 2 * (xVar₁ s - xVar₂ s) ^ 4) := by
          rw [hr₁, hr₂, hσ, hfund, hsyz]
          ring
  calc
    (dx₁ / r₁ + σ * (dx₂ / r₂)) ^ 2
      = (4 * (dx₁ * r₂ + σ * dx₂ * r₁) ^ 2) / (4 * r₁ ^ 2 * r₂ ^ 2) := by
          field_simp
    _ = -((polyR₂ p (xVar₁ s) (xVar₂ s) - σ * r₁ * r₂) ^ 2 -
          (p.k : ℂ) ^ 2 * (xVar₁ s - xVar₂ s) ^ 4) /
          (4 * polyR p (xVar₁ s) * polyR p (xVar₂ s)) := by
          rw [hnum, hr₁, hr₂]
    _ = -((xVar₁ s - xVar₂ s) ^ 4 / (polyR p (xVar₁ s) * polyR p (xVar₂ s))) *
          (((polyR₂ p (xVar₁ s) (xVar₂ s) - σ * r₁ * r₂) /
            (2 * (xVar₁ s - xVar₂ s) ^ 2)) ^ 2 - (p.k : ℂ) ^ 2 / 4) := by
          field_simp
          ring

/-- First squared differential relation `((dx₁/dt)/r₁ + (dx₂/dt)/r₂)² = -(s₁² - k²/4)/(s₂ - s₁)²`
along the first flow. -/
theorem kowalevskiVar_firstFlow_sq_plus {p : KowalevskiParams} (hc₀ : p.c₀ ≠ 0) {s : TopState}
    (hs : HasConservedIntegrals p s) (hx : xVar₁ s ≠ xVar₂ s)
    {r₁ r₂ : ℂ} (hr₁ : r₁ ^ 2 = polyR p (xVar₁ s)) (hr₂ : r₂ ^ 2 = polyR p (xVar₂ s))
    (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) :
    let dx₁ := -Complex.I * ((s.ω₃ : ℂ) * xVar₁ s + (p.c₀ : ℂ) * (s.γ₃ : ℂ)) / 2
    let dx₂ := Complex.I * ((s.ω₃ : ℂ) * xVar₂ s + (p.c₀ : ℂ) * (s.γ₃ : ℂ)) / 2
    let s₁ := kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂
    let s₂ := kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂
    (dx₁ / r₁ + dx₂ / r₂) ^ 2 = -(1 / (s₂ - s₁) ^ 2) * (s₁ ^ 2 - (p.k : ℂ) ^ 2 / 4) := by
  intro dx₁ dx₂ s₁ s₂
  have hcomb := firstFlow_combination_sq hc₀ hs hx hr₁ hr₂ hr₁0 hr₂0 1 (one_pow 2)
  have hdiff := kowalevskiVar₂_sub_kowalevskiVar₁ p hx r₁ r₂
  have hsub : xVar₁ s - xVar₂ s ≠ 0 := sub_ne_zero.mpr hx
  have hR₁0 : polyR p (xVar₁ s) ≠ 0 := by rw [← hr₁]; exact pow_ne_zero 2 hr₁0
  have hR₂0 : polyR p (xVar₂ s) ≠ 0 := by rw [← hr₂]; exact pow_ne_zero 2 hr₂0
  dsimp only [s₁, s₂]; rw [hdiff, kowalevskiVar₁_apply]
  convert hcomb using 1
  · simp [dx₁, dx₂]
  · rw [← hr₁, ← hr₂]; field_simp

/-- Second squared differential relation `((dx₁/dt)/r₁ - (dx₂/dt)/r₂)² = -(s₂² - k²/4)/(s₂ - s₁)²`
along the first flow. -/
theorem kowalevskiVar_firstFlow_sq_minus {p : KowalevskiParams} (hc₀ : p.c₀ ≠ 0) {s : TopState}
    (hs : HasConservedIntegrals p s) (hx : xVar₁ s ≠ xVar₂ s)
    {r₁ r₂ : ℂ} (hr₁ : r₁ ^ 2 = polyR p (xVar₁ s)) (hr₂ : r₂ ^ 2 = polyR p (xVar₂ s))
    (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) :
    let dx₁ := -Complex.I * ((s.ω₃ : ℂ) * xVar₁ s + (p.c₀ : ℂ) * (s.γ₃ : ℂ)) / 2
    let dx₂ := Complex.I * ((s.ω₃ : ℂ) * xVar₂ s + (p.c₀ : ℂ) * (s.γ₃ : ℂ)) / 2
    let s₁ := kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂
    let s₂ := kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂
    (dx₁ / r₁ - dx₂ / r₂) ^ 2 = -(1 / (s₂ - s₁) ^ 2) * (s₂ ^ 2 - (p.k : ℂ) ^ 2 / 4) := by
  intro dx₁ dx₂ s₁ s₂
  have hcomb := firstFlow_combination_sq hc₀ hs hx hr₁ hr₂ hr₁0 hr₂0 (-1) (neg_one_sq)
  have hdiff := kowalevskiVar₂_sub_kowalevskiVar₁ p hx r₁ r₂
  have hsub : xVar₁ s - xVar₂ s ≠ 0 := sub_ne_zero.mpr hx
  have hR₁0 : polyR p (xVar₁ s) ≠ 0 := by rw [← hr₁]; exact pow_ne_zero 2 hr₁0
  have hR₂0 : polyR p (xVar₂ s) ≠ 0 := by rw [← hr₂]; exact pow_ne_zero 2 hr₂0
  dsimp only [s₁, s₂]; rw [hdiff, kowalevskiVar₂_apply]
  convert hcomb using 1
  · simp [dx₁, dx₂]; ring
  · rw [← hr₁, ← hr₂]; field_simp; ring

/-- Cubic Kowalevski resolvent polynomial
`φ(s) = 4 s³ + 6 ℓ₁ s² - (k² - c₀²) s - (3/2) ℓ₁ (k² - c₀²) - ℓ² c₀²`. -/
noncomputable def polyPhi (p : KowalevskiParams) (s : ℂ) : ℂ :=
  4 * s ^ 3 + 6 * (p.ℓ₁ : ℂ) * s ^ 2 - ((p.k : ℂ) ^ 2 - (p.c₀ : ℂ) ^ 2) * s -
    (3 / 2 : ℂ) * (p.ℓ₁ : ℂ) * ((p.k : ℂ) ^ 2 - (p.c₀ : ℂ) ^ 2) -
    (p.ℓ : ℂ) ^ 2 * (p.c₀ : ℂ) ^ 2

/-- Evaluation lemma for `polyPhi`. -/
@[simp]
theorem polyPhi_apply (p : KowalevskiParams) (s : ℂ) :
    polyPhi p s =
      4 * s ^ 3 + 6 * (p.ℓ₁ : ℂ) * s ^ 2 - ((p.k : ℂ) ^ 2 - (p.c₀ : ℂ) ^ 2) * s -
        (3 / 2 : ℂ) * (p.ℓ₁ : ℂ) * ((p.k : ℂ) ^ 2 - (p.c₀ : ℂ) ^ 2) -
        (p.ℓ : ℂ) ^ 2 * (p.c₀ : ℂ) ^ 2 := by
  unfold polyPhi; rfl

/-- Quintic hyperelliptic curve polynomial `f₅(s) = φ(s) (s² - k² / 4)`. -/
noncomputable def polyF₅ (p : KowalevskiParams) (s : ℂ) : ℂ :=
  polyPhi p s * (s ^ 2 - (p.k : ℂ) ^ 2 / 4)

/-- Evaluation lemma for `polyF₅`. -/
@[simp]
theorem polyF₅_apply (p : KowalevskiParams) (s : ℂ) :
    polyF₅ p s = polyPhi p s * (s ^ 2 - (p.k : ℂ) ^ 2 / 4) := by
  unfold polyF₅; rfl

/-- Derivative `R'(x) = -4 x³ + 12 ℓ₁ x + 4 ℓ c₀` of `polyR`. -/
def polyRDeriv (p : KowalevskiParams) (x : ℂ) : ℂ :=
  -4 * x ^ 3 + 12 * (p.ℓ₁ : ℂ) * x + 4 * (p.ℓ : ℂ) * (p.c₀ : ℂ)

/-- Evaluation lemma for `polyRDeriv`. -/
@[simp]
theorem polyRDeriv_apply (p : KowalevskiParams) (x : ℂ) :
    polyRDeriv p x = -4 * x ^ 3 + 12 * (p.ℓ₁ : ℂ) * x + 4 * (p.ℓ : ℂ) * (p.c₀ : ℂ) := by
  unfold polyRDeriv; rfl

/-- Partial derivative `∂R(x₁, x₂)/∂x₁ = -2 x₁ x₂² + 6 ℓ₁ x₂ + 2 ℓ c₀`. -/
def polyR₂Partial₁ (p : KowalevskiParams) (x₁ x₂ : ℂ) : ℂ :=
  -2 * x₁ * x₂ ^ 2 + 6 * (p.ℓ₁ : ℂ) * x₂ + 2 * (p.ℓ : ℂ) * (p.c₀ : ℂ)

/-- Evaluation lemma for `polyR₂Partial₁`. -/
@[simp]
theorem polyR₂Partial₁_apply (p : KowalevskiParams) (x₁ x₂ : ℂ) :
    polyR₂Partial₁ p x₁ x₂ =
      -2 * x₁ * x₂ ^ 2 + 6 * (p.ℓ₁ : ℂ) * x₂ + 2 * (p.ℓ : ℂ) * (p.c₀ : ℂ) := by
  unfold polyR₂Partial₁; rfl

/-- Partial derivative `∂R(x₁, x₂)/∂x₂ = -2 x₁² x₂ + 6 ℓ₁ x₁ + 2 ℓ c₀`. -/
def polyR₂Partial₂ (p : KowalevskiParams) (x₁ x₂ : ℂ) : ℂ :=
  -2 * x₁ ^ 2 * x₂ + 6 * (p.ℓ₁ : ℂ) * x₁ + 2 * (p.ℓ : ℂ) * (p.c₀ : ℂ)

/-- Evaluation lemma for `polyR₂Partial₂`. -/
@[simp]
theorem polyR₂Partial₂_apply (p : KowalevskiParams) (x₁ x₂ : ℂ) :
    polyR₂Partial₂ p x₁ x₂ =
      -2 * x₁ ^ 2 * x₂ + 6 * (p.ℓ₁ : ℂ) * x₁ + 2 * (p.ℓ : ℂ) * (p.c₀ : ℂ) := by
  unfold polyR₂Partial₂; rfl

/-- Partial derivative `∂s₁/∂x₁` with `r₁² = R(x₁)` and `r₂² = R(x₂)`. -/
noncomputable def kowalevskiVar₁Partial₁ (p : KowalevskiParams) (x₁ x₂ r₁ r₂ : ℂ) : ℂ :=
  ((x₁ - x₂) * (2 * r₁ * polyR₂Partial₁ p x₁ x₂ - polyRDeriv p x₁ * r₂) -
    4 * r₁ * (polyR₂ p x₁ x₂ - r₁ * r₂)) / (4 * r₁ * (x₁ - x₂) ^ 3)

/-- Evaluation lemma for `kowalevskiVar₁Partial₁`. -/
@[simp]
theorem kowalevskiVar₁Partial₁_apply (p : KowalevskiParams) (x₁ x₂ r₁ r₂ : ℂ) :
    kowalevskiVar₁Partial₁ p x₁ x₂ r₁ r₂ =
      ((x₁ - x₂) * (2 * r₁ * polyR₂Partial₁ p x₁ x₂ - polyRDeriv p x₁ * r₂) -
        4 * r₁ * (polyR₂ p x₁ x₂ - r₁ * r₂)) / (4 * r₁ * (x₁ - x₂) ^ 3) := by
  unfold kowalevskiVar₁Partial₁; rfl

/-- Partial derivative `∂s₁/∂x₂` with `r₁² = R(x₁)` and `r₂² = R(x₂)`. -/
noncomputable def kowalevskiVar₁Partial₂ (p : KowalevskiParams) (x₁ x₂ r₁ r₂ : ℂ) : ℂ :=
  ((x₁ - x₂) * (2 * r₂ * polyR₂Partial₂ p x₁ x₂ - polyRDeriv p x₂ * r₁) +
    4 * r₂ * (polyR₂ p x₁ x₂ - r₁ * r₂)) / (4 * r₂ * (x₁ - x₂) ^ 3)

/-- Evaluation lemma for `kowalevskiVar₁Partial₂`. -/
@[simp]
theorem kowalevskiVar₁Partial₂_apply (p : KowalevskiParams) (x₁ x₂ r₁ r₂ : ℂ) :
    kowalevskiVar₁Partial₂ p x₁ x₂ r₁ r₂ =
      ((x₁ - x₂) * (2 * r₂ * polyR₂Partial₂ p x₁ x₂ - polyRDeriv p x₂ * r₁) +
        4 * r₂ * (polyR₂ p x₁ x₂ - r₁ * r₂)) / (4 * r₂ * (x₁ - x₂) ^ 3) := by
  unfold kowalevskiVar₁Partial₂; rfl

/-- Partial derivative `∂s₂/∂x₁` with `r₁² = R(x₁)` and `r₂² = R(x₂)`. -/
noncomputable def kowalevskiVar₂Partial₁ (p : KowalevskiParams) (x₁ x₂ r₁ r₂ : ℂ) : ℂ :=
  ((x₁ - x₂) * (2 * r₁ * polyR₂Partial₁ p x₁ x₂ + polyRDeriv p x₁ * r₂) -
    4 * r₁ * (polyR₂ p x₁ x₂ + r₁ * r₂)) / (4 * r₁ * (x₁ - x₂) ^ 3)

/-- Evaluation lemma for `kowalevskiVar₂Partial₁`. -/
@[simp]
theorem kowalevskiVar₂Partial₁_apply (p : KowalevskiParams) (x₁ x₂ r₁ r₂ : ℂ) :
    kowalevskiVar₂Partial₁ p x₁ x₂ r₁ r₂ =
      ((x₁ - x₂) * (2 * r₁ * polyR₂Partial₁ p x₁ x₂ + polyRDeriv p x₁ * r₂) -
        4 * r₁ * (polyR₂ p x₁ x₂ + r₁ * r₂)) / (4 * r₁ * (x₁ - x₂) ^ 3) := by
  unfold kowalevskiVar₂Partial₁; rfl

/-- Partial derivative `∂s₂/∂x₂` with `r₁² = R(x₁)` and `r₂² = R(x₂)`. -/
noncomputable def kowalevskiVar₂Partial₂ (p : KowalevskiParams) (x₁ x₂ r₁ r₂ : ℂ) : ℂ :=
  ((x₁ - x₂) * (2 * r₂ * polyR₂Partial₂ p x₁ x₂ + polyRDeriv p x₂ * r₁) +
    4 * r₂ * (polyR₂ p x₁ x₂ + r₁ * r₂)) / (4 * r₂ * (x₁ - x₂) ^ 3)

/-- Evaluation lemma for `kowalevskiVar₂Partial₂`. -/
@[simp]
theorem kowalevskiVar₂Partial₂_apply (p : KowalevskiParams) (x₁ x₂ r₁ r₂ : ℂ) :
    kowalevskiVar₂Partial₂ p x₁ x₂ r₁ r₂ =
      ((x₁ - x₂) * (2 * r₂ * polyR₂Partial₂ p x₁ x₂ + polyRDeriv p x₂ * r₁) +
        4 * r₂ * (polyR₂ p x₁ x₂ + r₁ * r₂)) / (4 * r₂ * (x₁ - x₂) ^ 3) := by
  unfold kowalevskiVar₂Partial₂; rfl

/-- Cleared-denominator polynomial identity for `(∂s₁/∂x₁)² = φ(s₁) / R(x₁)` and
`(∂s₂/∂x₁)² = φ(s₂) / R(x₁)` (`σ = -1` for `s₁` and `σ = +1` for `s₂`). -/
private theorem partial₁_sq_num_eq (p : KowalevskiParams) (x₁ x₂ r₁ r₂ σ : ℂ)
    (hr₁ : r₁ ^ 2 = polyR p x₁) (hr₂ : r₂ ^ 2 = polyR p x₂) (hσ : σ ^ 2 = 1) :
    ((x₁ - x₂) * (2 * r₁ * polyR₂Partial₁ p x₁ x₂ + σ * polyRDeriv p x₁ * r₂) -
      4 * r₁ * (polyR₂ p x₁ x₂ + σ * r₁ * r₂)) ^ 2 =
    8 * (polyR₂ p x₁ x₂ + σ * r₁ * r₂) ^ 3 +
      24 * (p.ℓ₁ : ℂ) * (x₁ - x₂) ^ 2 * (polyR₂ p x₁ x₂ + σ * r₁ * r₂) ^ 2 -
      8 * ((p.k : ℂ) ^ 2 - (p.c₀ : ℂ) ^ 2) * (x₁ - x₂) ^ 4 * (polyR₂ p x₁ x₂ + σ * r₁ * r₂) -
      24 * (p.ℓ₁ : ℂ) * ((p.k : ℂ) ^ 2 - (p.c₀ : ℂ) ^ 2) * (x₁ - x₂) ^ 6 -
      16 * (p.ℓ : ℂ) ^ 2 * (p.c₀ : ℂ) ^ 2 * (x₁ - x₂) ^ 6 := by
  have hr₁_3 : r₁ ^ 3 = r₁ * polyR p x₁ := by
    calc r₁ ^ 3 = r₁ * r₁ ^ 2 := by ring
      _ = r₁ * polyR p x₁ := by rw [hr₁]
  have hr₁_4 : r₁ ^ 4 = (polyR p x₁) ^ 2 := by
    calc r₁ ^ 4 = (r₁ ^ 2) ^ 2 := by ring
      _ = (polyR p x₁) ^ 2 := by rw [hr₁]
  have hr₂_3 : r₂ ^ 3 = r₂ * polyR p x₂ := by
    calc r₂ ^ 3 = r₂ * r₂ ^ 2 := by ring
      _ = r₂ * polyR p x₂ := by rw [hr₂]
  have hσ_3 : σ ^ 3 = σ := by
    calc σ ^ 3 = σ * σ ^ 2 := by ring
      _ = σ := by rw [hσ, mul_one]
  ring_nf
  simp only [hr₁_4, hr₁_3, hr₁, hr₂_3, hr₂, hσ_3, hσ]
  simp only [polyR_apply, polyR₂_apply, polyRDeriv_apply, polyR₂Partial₁_apply]
  ring

/-- Cleared-denominator polynomial identity for `(∂s₁/∂x₂)² = φ(s₁) / R(x₂)` and
`(∂s₂/∂x₂)² = φ(s₂) / R(x₂)` (`σ = -1` for `s₁` and `σ = +1` for `s₂`). -/
private theorem partial₂_sq_num_eq (p : KowalevskiParams) (x₁ x₂ r₁ r₂ σ : ℂ)
    (hr₁ : r₁ ^ 2 = polyR p x₁) (hr₂ : r₂ ^ 2 = polyR p x₂) (hσ : σ ^ 2 = 1) :
    ((x₁ - x₂) * (2 * r₂ * polyR₂Partial₂ p x₁ x₂ + σ * polyRDeriv p x₂ * r₁) +
      4 * r₂ * (polyR₂ p x₁ x₂ + σ * r₁ * r₂)) ^ 2 =
    8 * (polyR₂ p x₁ x₂ + σ * r₁ * r₂) ^ 3 +
      24 * (p.ℓ₁ : ℂ) * (x₁ - x₂) ^ 2 * (polyR₂ p x₁ x₂ + σ * r₁ * r₂) ^ 2 -
      8 * ((p.k : ℂ) ^ 2 - (p.c₀ : ℂ) ^ 2) * (x₁ - x₂) ^ 4 * (polyR₂ p x₁ x₂ + σ * r₁ * r₂) -
      24 * (p.ℓ₁ : ℂ) * ((p.k : ℂ) ^ 2 - (p.c₀ : ℂ) ^ 2) * (x₁ - x₂) ^ 6 -
      16 * (p.ℓ : ℂ) ^ 2 * (p.c₀ : ℂ) ^ 2 * (x₁ - x₂) ^ 6 := by
  have hr₁_3 : r₁ ^ 3 = r₁ * polyR p x₁ := by
    calc r₁ ^ 3 = r₁ * r₁ ^ 2 := by ring
      _ = r₁ * polyR p x₁ := by rw [hr₁]
  have hr₂_3 : r₂ ^ 3 = r₂ * polyR p x₂ := by
    calc r₂ ^ 3 = r₂ * r₂ ^ 2 := by ring
      _ = r₂ * polyR p x₂ := by rw [hr₂]
  have hr₂_4 : r₂ ^ 4 = (polyR p x₂) ^ 2 := by
    calc r₂ ^ 4 = (r₂ ^ 2) ^ 2 := by ring
      _ = (polyR p x₂) ^ 2 := by rw [hr₂]
  have hσ_3 : σ ^ 3 = σ := by
    calc σ ^ 3 = σ * σ ^ 2 := by ring
      _ = σ := by rw [hσ, mul_one]
  ring_nf
  simp only [hr₁_3, hr₁, hr₂_4, hr₂_3, hr₂, hσ_3, hσ]
  simp only [polyR_apply, polyR₂_apply, polyRDeriv_apply, polyR₂Partial₂_apply]
  ring

/-- Cleared-denominator polynomial identity for `(∂s/∂x₁)(∂s/∂x₂) = -σ φ(s) / (r₁ r₂)`. -/
private theorem partial₁_mul_partial₂_num_eq (p : KowalevskiParams) (x₁ x₂ r₁ r₂ σ : ℂ)
    (hr₁ : r₁ ^ 2 = polyR p x₁) (hr₂ : r₂ ^ 2 = polyR p x₂) (hσ : σ ^ 2 = 1) :
    ((x₁ - x₂) * (2 * r₁ * polyR₂Partial₁ p x₁ x₂ + σ * polyRDeriv p x₁ * r₂) -
      4 * r₁ * (polyR₂ p x₁ x₂ + σ * r₁ * r₂)) *
    ((x₁ - x₂) * (2 * r₂ * polyR₂Partial₂ p x₁ x₂ + σ * polyRDeriv p x₂ * r₁) +
      4 * r₂ * (polyR₂ p x₁ x₂ + σ * r₁ * r₂)) =
    -σ * (8 * (polyR₂ p x₁ x₂ + σ * r₁ * r₂) ^ 3 +
      24 * (p.ℓ₁ : ℂ) * (x₁ - x₂) ^ 2 * (polyR₂ p x₁ x₂ + σ * r₁ * r₂) ^ 2 -
      8 * ((p.k : ℂ) ^ 2 - (p.c₀ : ℂ) ^ 2) * (x₁ - x₂) ^ 4 * (polyR₂ p x₁ x₂ + σ * r₁ * r₂) -
      24 * (p.ℓ₁ : ℂ) * ((p.k : ℂ) ^ 2 - (p.c₀ : ℂ) ^ 2) * (x₁ - x₂) ^ 6 -
      16 * (p.ℓ : ℂ) ^ 2 * (p.c₀ : ℂ) ^ 2 * (x₁ - x₂) ^ 6) := by
  have hr₁_3 : r₁ ^ 3 = r₁ * polyR p x₁ := by
    calc r₁ ^ 3 = r₁ * r₁ ^ 2 := by ring
      _ = r₁ * polyR p x₁ := by rw [hr₁]
  have hr₂_3 : r₂ ^ 3 = r₂ * polyR p x₂ := by
    calc r₂ ^ 3 = r₂ * r₂ ^ 2 := by ring
      _ = r₂ * polyR p x₂ := by rw [hr₂]
  have hσ_3 : σ ^ 3 = σ := by
    calc σ ^ 3 = σ * σ ^ 2 := by ring
      _ = σ := by rw [hσ, mul_one]
  have hσ_4 : σ ^ 4 = 1 := by
    calc σ ^ 4 = (σ ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hσ, one_pow]
  ring_nf
  simp only [hr₁_3, hr₁, hr₂_3, hr₂, hσ_4, hσ_3, hσ]
  simp only [polyR_apply, polyR₂_apply, polyRDeriv_apply, polyR₂Partial₁_apply,
    polyR₂Partial₂_apply]
  ring

/-- Partial derivative identity `(∂s₁/∂x₁)² = φ(s₁) / R(x₁)`. -/
theorem kowalevskiVar₁Partial₁_sq (p : KowalevskiParams) {x₁ x₂ r₁ r₂ : ℂ} (hx : x₁ ≠ x₂)
    (hr₁ : r₁ ^ 2 = polyR p x₁) (hr₂ : r₂ ^ 2 = polyR p x₂) (hr₁0 : r₁ ≠ 0) :
    (kowalevskiVar₁Partial₁ p x₁ x₂ r₁ r₂) ^ 2 =
      polyPhi p (kowalevskiVar₁ p x₁ x₂ r₁ r₂) / polyR p x₁ := by
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hR₁0 : polyR p x₁ ≠ 0 := by rw [← hr₁]; exact pow_ne_zero 2 hr₁0
  have hnum := partial₁_sq_num_eq p x₁ x₂ r₁ r₂ (-1) hr₁ hr₂ neg_one_sq
  simp only [kowalevskiVar₁Partial₁_apply, kowalevskiVar₁_apply, polyPhi_apply]
  rw [← hr₁]
  field_simp
  linear_combination 8 * hnum

/-- Partial derivative identity `(∂s₁/∂x₂)² = φ(s₁) / R(x₂)`. -/
theorem kowalevskiVar₁Partial₂_sq (p : KowalevskiParams) {x₁ x₂ r₁ r₂ : ℂ} (hx : x₁ ≠ x₂)
    (hr₁ : r₁ ^ 2 = polyR p x₁) (hr₂ : r₂ ^ 2 = polyR p x₂) (hr₂0 : r₂ ≠ 0) :
    (kowalevskiVar₁Partial₂ p x₁ x₂ r₁ r₂) ^ 2 =
      polyPhi p (kowalevskiVar₁ p x₁ x₂ r₁ r₂) / polyR p x₂ := by
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hR₂0 : polyR p x₂ ≠ 0 := by rw [← hr₂]; exact pow_ne_zero 2 hr₂0
  have hnum := partial₂_sq_num_eq p x₁ x₂ r₁ r₂ (-1) hr₁ hr₂ neg_one_sq
  simp only [kowalevskiVar₁Partial₂_apply, kowalevskiVar₁_apply, polyPhi_apply]
  rw [← hr₂]
  field_simp
  linear_combination 8 * hnum

/-- Partial derivative identity `(∂s₂/∂x₁)² = φ(s₂) / R(x₁)`. -/
theorem kowalevskiVar₂Partial₁_sq (p : KowalevskiParams) {x₁ x₂ r₁ r₂ : ℂ} (hx : x₁ ≠ x₂)
    (hr₁ : r₁ ^ 2 = polyR p x₁) (hr₂ : r₂ ^ 2 = polyR p x₂) (hr₁0 : r₁ ≠ 0) :
    (kowalevskiVar₂Partial₁ p x₁ x₂ r₁ r₂) ^ 2 =
      polyPhi p (kowalevskiVar₂ p x₁ x₂ r₁ r₂) / polyR p x₁ := by
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hR₁0 : polyR p x₁ ≠ 0 := by rw [← hr₁]; exact pow_ne_zero 2 hr₁0
  have hnum := partial₁_sq_num_eq p x₁ x₂ r₁ r₂ 1 hr₁ hr₂ (one_pow 2)
  simp only [kowalevskiVar₂Partial₁_apply, kowalevskiVar₂_apply, polyPhi_apply]
  rw [← hr₁]
  field_simp
  linear_combination 8 * hnum

/-- Partial derivative identity `(∂s₂/∂x₂)² = φ(s₂) / R(x₂)`. -/
theorem kowalevskiVar₂Partial₂_sq (p : KowalevskiParams) {x₁ x₂ r₁ r₂ : ℂ} (hx : x₁ ≠ x₂)
    (hr₁ : r₁ ^ 2 = polyR p x₁) (hr₂ : r₂ ^ 2 = polyR p x₂) (hr₂0 : r₂ ≠ 0) :
    (kowalevskiVar₂Partial₂ p x₁ x₂ r₁ r₂) ^ 2 =
      polyPhi p (kowalevskiVar₂ p x₁ x₂ r₁ r₂) / polyR p x₂ := by
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hR₂0 : polyR p x₂ ≠ 0 := by rw [← hr₂]; exact pow_ne_zero 2 hr₂0
  have hnum := partial₂_sq_num_eq p x₁ x₂ r₁ r₂ 1 hr₁ hr₂ (one_pow 2)
  simp only [kowalevskiVar₂Partial₂_apply, kowalevskiVar₂_apply, polyPhi_apply]
  rw [← hr₂]
  field_simp
  linear_combination 8 * hnum

/-- Product of partial derivatives `(∂s₁/∂x₁)(∂s₁/∂x₂) = φ(s₁) / (r₁ r₂)`. -/
theorem kowalevskiVar₁Partial₁_mul_partial₂ (p : KowalevskiParams) {x₁ x₂ r₁ r₂ : ℂ}
    (hx : x₁ ≠ x₂) (hr₁ : r₁ ^ 2 = polyR p x₁) (hr₂ : r₂ ^ 2 = polyR p x₂)
    (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) :
    kowalevskiVar₁Partial₁ p x₁ x₂ r₁ r₂ * kowalevskiVar₁Partial₂ p x₁ x₂ r₁ r₂ =
      polyPhi p (kowalevskiVar₁ p x₁ x₂ r₁ r₂) / (r₁ * r₂) := by
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hnum := partial₁_mul_partial₂_num_eq p x₁ x₂ r₁ r₂ (-1) hr₁ hr₂ neg_one_sq
  simp only [kowalevskiVar₁Partial₁_apply, kowalevskiVar₁Partial₂_apply,
    kowalevskiVar₁_apply, polyPhi_apply]
  field_simp
  linear_combination 8 * hnum

/-- Product of partial derivatives `(∂s₂/∂x₁)(∂s₂/∂x₂) = -φ(s₂) / (r₁ r₂)`. -/
theorem kowalevskiVar₂Partial₁_mul_partial₂ (p : KowalevskiParams) {x₁ x₂ r₁ r₂ : ℂ}
    (hx : x₁ ≠ x₂) (hr₁ : r₁ ^ 2 = polyR p x₁) (hr₂ : r₂ ^ 2 = polyR p x₂)
    (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) :
    kowalevskiVar₂Partial₁ p x₁ x₂ r₁ r₂ * kowalevskiVar₂Partial₂ p x₁ x₂ r₁ r₂ =
      -polyPhi p (kowalevskiVar₂ p x₁ x₂ r₁ r₂) / (r₁ * r₂) := by
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hnum := partial₁_mul_partial₂_num_eq p x₁ x₂ r₁ r₂ 1 hr₁ hr₂ (one_pow 2)
  simp only [kowalevskiVar₂Partial₁_apply, kowalevskiVar₂Partial₂_apply,
    kowalevskiVar₂_apply, polyPhi_apply]
  field_simp
  linear_combination 8 * hnum

/-- Resolvent coefficient identity
`φ(s₁) + φ(s₂) = r₁ r₂ ((∂s₁/∂x₁)(∂s₁/∂x₂) - (∂s₂/∂x₁)(∂s₂/∂x₂))`. -/
theorem polyPhi_add_polyPhi_eq (p : KowalevskiParams) {x₁ x₂ r₁ r₂ : ℂ} (hx : x₁ ≠ x₂)
    (hr₁ : r₁ ^ 2 = polyR p x₁) (hr₂ : r₂ ^ 2 = polyR p x₂)
    (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) :
    polyPhi p (kowalevskiVar₁ p x₁ x₂ r₁ r₂) + polyPhi p (kowalevskiVar₂ p x₁ x₂ r₁ r₂) =
      r₁ * r₂ *
        (kowalevskiVar₁Partial₁ p x₁ x₂ r₁ r₂ * kowalevskiVar₁Partial₂ p x₁ x₂ r₁ r₂ -
          kowalevskiVar₂Partial₁ p x₁ x₂ r₁ r₂ * kowalevskiVar₂Partial₂ p x₁ x₂ r₁ r₂) := by
  rw [kowalevskiVar₁Partial₁_mul_partial₂ p hx hr₁ hr₂ hr₁0 hr₂0,
    kowalevskiVar₂Partial₁_mul_partial₂ p hx hr₁ hr₂ hr₁0 hr₂0]
  field_simp
  ring

/-- Helper computing `dr/dt = R'(x) (dx/dt) / (2 r)` from `r(τ)² = R(x(τ))`. -/
private theorem deriv_sqrt_polyR (p : KowalevskiParams) {x r : ℝ → ℂ} {dx dr : ℂ} {t : ℝ}
    (hx : HasDerivAt x dx t) (hr : ∀ τ, (r τ) ^ 2 = polyR p (x τ))
    (hdr : HasDerivAt r dr t) (hr0 : r t ≠ 0) :
    dr = polyRDeriv p (x t) * dx / (2 * r t) := by
  have hlhs : HasDerivAt (fun τ ↦ (r τ) ^ 2) (2 * r t ^ (2 - 1) * dr) t := hdr.pow 2
  have hrhs0 : HasDerivAt (fun τ ↦ polyR p (x τ))
      (((-4 * x t ^ (4 - 1) * dx + (6 * (p.ℓ₁ : ℂ)) * (2 * x t ^ (2 - 1) * dx)) +
        (4 * (p.ℓ : ℂ) * (p.c₀ : ℂ)) * dx)) t := by
    simp only [polyR_apply]
    convert (((((hx.pow 4).neg).add ((hx.pow 2).const_mul (6 * (p.ℓ₁ : ℂ)))).add
      (hx.const_mul (4 * (p.ℓ : ℂ) * (p.c₀ : ℂ)))).add_const ((p.c₀ : ℂ) ^ 2)).sub_const
      ((p.k : ℂ) ^ 2) using 1
    norm_num
  have hfun : (fun τ ↦ (r τ) ^ 2) = (fun τ ↦ polyR p (x τ)) := funext hr
  rw [hfun] at hlhs
  have heq := hlhs.unique hrhs0
  simp only [polyRDeriv_apply]
  field_simp
  linear_combination heq

/-- Chain rule for `s₁(t) = kowalevskiVar₁ p (x₁ t) (x₂ t) (r₁ t) (r₂ t)`. -/
theorem hasDerivAt_kowalevskiVar₁ (p : KowalevskiParams) {x₁ x₂ r₁ r₂ : ℝ → ℂ}
    {dx₁ dx₂ dr₁ dr₂ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hr₁ : ∀ τ, (r₁ τ) ^ 2 = polyR p (x₁ τ)) (hr₂ : ∀ τ, (r₂ τ) ^ 2 = polyR p (x₂ τ))
    (hdr₁ : HasDerivAt r₁ dr₁ t) (hdr₂ : HasDerivAt r₂ dr₂ t)
    (hxne : x₁ t ≠ x₂ t) (hr₁0 : r₁ t ≠ 0) (hr₂0 : r₂ t ≠ 0) :
    HasDerivAt (fun τ ↦ kowalevskiVar₁ p (x₁ τ) (x₂ τ) (r₁ τ) (r₂ τ))
      (kowalevskiVar₁Partial₁ p (x₁ t) (x₂ t) (r₁ t) (r₂ t) * dx₁ +
        kowalevskiVar₁Partial₂ p (x₁ t) (x₂ t) (r₁ t) (r₂ t) * dx₂) t := by
  have hdr₁' := deriv_sqrt_polyR p hx₁ hr₁ hdr₁ hr₁0
  have hdr₂' := deriv_sqrt_polyR p hx₂ hr₂ hdr₂ hr₂0
  have hR₂ : HasDerivAt (fun τ ↦ polyR₂ p (x₁ τ) (x₂ τ))
      (((-2 * x₁ t ^ (2 - 1) * dx₁ * x₂ t ^ 2 + (-x₁ t ^ 2) * (2 * x₂ t ^ (2 - 1) * dx₂)) +
        ((6 * (p.ℓ₁ : ℂ)) * dx₁ * x₂ t + ((6 * (p.ℓ₁ : ℂ)) * x₁ t) * dx₂)) +
        (2 * (p.ℓ : ℂ) * (p.c₀ : ℂ)) * (dx₁ + dx₂)) t := by
    simp only [polyR₂_apply]
    convert ((((((hx₁.pow 2).neg.mul (hx₂.pow 2)).add
      ((hx₁.const_mul (6 * (p.ℓ₁ : ℂ))).mul hx₂)).add
      ((hx₁.add hx₂).const_mul (2 * (p.ℓ : ℂ) * (p.c₀ : ℂ)))).add_const
      ((p.c₀ : ℂ) ^ 2)).sub_const ((p.k : ℂ) ^ 2)) using 1
    norm_num
  have hden0 : 2 * (x₁ t - x₂ t) ^ 2 ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hxne))
  have hquot := (hR₂.sub (hdr₁.mul hdr₂)).div
    (((hx₁.sub hx₂).pow 2).const_mul 2) hden0
  convert hquot using 1
  · ext τ
    simp only [kowalevskiVar₁_apply, Pi.div_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  · simp only [kowalevskiVar₁Partial₁_apply, kowalevskiVar₁Partial₂_apply,
      polyR₂Partial₁_apply, polyR₂Partial₂_apply, polyRDeriv_apply, polyR₂_apply,
      Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, hdr₁', hdr₂']
    have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hxne
    field_simp
    ring

/-- Chain rule for `s₂(t) = kowalevskiVar₂ p (x₁ t) (x₂ t) (r₁ t) (r₂ t)`. -/
theorem hasDerivAt_kowalevskiVar₂ (p : KowalevskiParams) {x₁ x₂ r₁ r₂ : ℝ → ℂ}
    {dx₁ dx₂ dr₁ dr₂ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t)
    (hr₁ : ∀ τ, (r₁ τ) ^ 2 = polyR p (x₁ τ)) (hr₂ : ∀ τ, (r₂ τ) ^ 2 = polyR p (x₂ τ))
    (hdr₁ : HasDerivAt r₁ dr₁ t) (hdr₂ : HasDerivAt r₂ dr₂ t)
    (hxne : x₁ t ≠ x₂ t) (hr₁0 : r₁ t ≠ 0) (hr₂0 : r₂ t ≠ 0) :
    HasDerivAt (fun τ ↦ kowalevskiVar₂ p (x₁ τ) (x₂ τ) (r₁ τ) (r₂ τ))
      (kowalevskiVar₂Partial₁ p (x₁ t) (x₂ t) (r₁ t) (r₂ t) * dx₁ +
        kowalevskiVar₂Partial₂ p (x₁ t) (x₂ t) (r₁ t) (r₂ t) * dx₂) t := by
  have hdr₁' := deriv_sqrt_polyR p hx₁ hr₁ hdr₁ hr₁0
  have hdr₂' := deriv_sqrt_polyR p hx₂ hr₂ hdr₂ hr₂0
  have hR₂ : HasDerivAt (fun τ ↦ polyR₂ p (x₁ τ) (x₂ τ))
      (((-2 * x₁ t ^ (2 - 1) * dx₁ * x₂ t ^ 2 + (-x₁ t ^ 2) * (2 * x₂ t ^ (2 - 1) * dx₂)) +
        ((6 * (p.ℓ₁ : ℂ)) * dx₁ * x₂ t + ((6 * (p.ℓ₁ : ℂ)) * x₁ t) * dx₂)) +
        (2 * (p.ℓ : ℂ) * (p.c₀ : ℂ)) * (dx₁ + dx₂)) t := by
    simp only [polyR₂_apply]
    convert ((((((hx₁.pow 2).neg.mul (hx₂.pow 2)).add
      ((hx₁.const_mul (6 * (p.ℓ₁ : ℂ))).mul hx₂)).add
      ((hx₁.add hx₂).const_mul (2 * (p.ℓ : ℂ) * (p.c₀ : ℂ)))).add_const
      ((p.c₀ : ℂ) ^ 2)).sub_const ((p.k : ℂ) ^ 2)) using 1
    norm_num
  have hden0 : 2 * (x₁ t - x₂ t) ^ 2 ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hxne))
  have hquot := (hR₂.add (hdr₁.mul hdr₂)).div
    (((hx₁.sub hx₂).pow 2).const_mul 2) hden0
  convert hquot using 1
  · ext τ
    simp only [kowalevskiVar₂_apply, Pi.div_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply,
      Pi.pow_apply]
  · simp only [kowalevskiVar₂Partial₁_apply, kowalevskiVar₂Partial₂_apply,
      polyR₂Partial₁_apply, polyR₂Partial₂_apply, polyRDeriv_apply, polyR₂_apply,
      Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, hdr₁', hdr₂']
    have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hxne
    field_simp
    ring

/-- Squared special genus-two Jacobi inversion equations along the first flow:
`(ds₁/dt)² / f₅(s₁) = -1 / (s₁ - s₂)²` and `(ds₂/dt)² / f₅(s₂) = -1 / (s₁ - s₂)²`. -/
theorem kowalevskiVar_firstFlow_jacobi_sq {p : KowalevskiParams} (hc₀ : p.c₀ ≠ 0) {s : TopState}
    (hs : HasConservedIntegrals p s) (hx : xVar₁ s ≠ xVar₂ s)
    {r₁ r₂ : ℂ} (hr₁ : r₁ ^ 2 = polyR p (xVar₁ s)) (hr₂ : r₂ ^ 2 = polyR p (xVar₂ s))
    (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0)
    (hF₁ : polyF₅ p (kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂) ≠ 0)
    (hF₂ : polyF₅ p (kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) ≠ 0) :
    let dx₁ := -Complex.I * ((s.ω₃ : ℂ) * xVar₁ s + (p.c₀ : ℂ) * (s.γ₃ : ℂ)) / 2
    let dx₂ := Complex.I * ((s.ω₃ : ℂ) * xVar₂ s + (p.c₀ : ℂ) * (s.γ₃ : ℂ)) / 2
    let s₁ := kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂
    let s₂ := kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂
    let ds₁ := kowalevskiVar₁Partial₁ p (xVar₁ s) (xVar₂ s) r₁ r₂ * dx₁ +
      kowalevskiVar₁Partial₂ p (xVar₁ s) (xVar₂ s) r₁ r₂ * dx₂
    let ds₂ := kowalevskiVar₂Partial₁ p (xVar₁ s) (xVar₂ s) r₁ r₂ * dx₁ +
      kowalevskiVar₂Partial₂ p (xVar₁ s) (xVar₂ s) r₁ r₂ * dx₂
    ds₁ ^ 2 / polyF₅ p s₁ = -1 / (s₁ - s₂) ^ 2 ∧
    ds₂ ^ 2 / polyF₅ p s₂ = -1 / (s₁ - s₂) ^ 2 := by
  intro dx₁ dx₂ s₁ s₂ ds₁ ds₂
  have hR₁0 : polyR p (xVar₁ s) ≠ 0 := by rw [← hr₁]; exact pow_ne_zero 2 hr₁0
  have hR₂0 : polyR p (xVar₂ s) ≠ 0 := by rw [← hr₂]; exact pow_ne_zero 2 hr₂0
  have hdiff : s₂ - s₁ ≠ 0 := by
    dsimp only [s₁, s₂]
    rw [kowalevskiVar₂_sub_kowalevskiVar₁ p hx r₁ r₂]
    exact div_ne_zero (mul_ne_zero hr₁0 hr₂0) (pow_ne_zero 2 (sub_ne_zero.mpr hx))
  have hsdiff : (s₁ - s₂) ^ 2 = (s₂ - s₁) ^ 2 := by ring
  refine ⟨?_, ?_⟩
  · have hds₁_sq : ds₁ ^ 2 = polyPhi p s₁ * (dx₁ / r₁ + dx₂ / r₂) ^ 2 := by
      have hp₁ := kowalevskiVar₁Partial₁_sq p hx hr₁ hr₂ hr₁0
      have hp₂ := kowalevskiVar₁Partial₂_sq p hx hr₁ hr₂ hr₂0
      have hp₁₂ := kowalevskiVar₁Partial₁_mul_partial₂ p hx hr₁ hr₂ hr₁0 hr₂0
      dsimp only [ds₁, s₁]
      calc
        (kowalevskiVar₁Partial₁ p (xVar₁ s) (xVar₂ s) r₁ r₂ * dx₁ +
            kowalevskiVar₁Partial₂ p (xVar₁ s) (xVar₂ s) r₁ r₂ * dx₂) ^ 2
          = (kowalevskiVar₁Partial₁ p (xVar₁ s) (xVar₂ s) r₁ r₂) ^ 2 * dx₁ ^ 2 +
              (kowalevskiVar₁Partial₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) ^ 2 * dx₂ ^ 2 +
              2 * (kowalevskiVar₁Partial₁ p (xVar₁ s) (xVar₂ s) r₁ r₂ *
                kowalevskiVar₁Partial₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) * dx₁ * dx₂ := by ring
        _ = (polyPhi p (kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂) / r₁ ^ 2) * dx₁ ^ 2 +
              (polyPhi p (kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂) / r₂ ^ 2) * dx₂ ^ 2 +
              2 * (polyPhi p (kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂) / (r₁ * r₂)) *
                dx₁ * dx₂ := by
            rw [hp₁, hp₂, hp₁₂, hr₁, hr₂]
        _ = polyPhi p (kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂) *
              (dx₁ / r₁ + dx₂ / r₂) ^ 2 := by
            field_simp
            ring
    have hplus := kowalevskiVar_firstFlow_sq_plus hc₀ hs hx hr₁ hr₂ hr₁0 hr₂0
    dsimp only [s₁, s₂, dx₁, dx₂] at hds₁_sq hplus hsdiff hdiff ⊢
    rw [hds₁_sq, hplus, hsdiff, polyF₅_apply]
    have hphi₁ : polyPhi p (kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂) ≠ 0 :=
      left_ne_zero_of_mul (by simpa [polyF₅_apply] using hF₁)
    have hquad₁ : kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂ ^ 2 - (p.k : ℂ) ^ 2 / 4 ≠ 0 :=
      right_ne_zero_of_mul (by simpa [polyF₅_apply] using hF₁)
    have hquad₁' : kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂ ^ 2 * 4 - (p.k : ℂ) ^ 2 ≠ 0 := by
      intro h0
      apply hquad₁
      linear_combination h0 / 4
    field_simp
  · have hds₂_sq : ds₂ ^ 2 = polyPhi p s₂ * (dx₁ / r₁ - dx₂ / r₂) ^ 2 := by
      have hp₁ := kowalevskiVar₂Partial₁_sq p hx hr₁ hr₂ hr₁0
      have hp₂ := kowalevskiVar₂Partial₂_sq p hx hr₁ hr₂ hr₂0
      have hp₁₂ := kowalevskiVar₂Partial₁_mul_partial₂ p hx hr₁ hr₂ hr₁0 hr₂0
      dsimp only [ds₂, s₂]
      calc
        (kowalevskiVar₂Partial₁ p (xVar₁ s) (xVar₂ s) r₁ r₂ * dx₁ +
            kowalevskiVar₂Partial₂ p (xVar₁ s) (xVar₂ s) r₁ r₂ * dx₂) ^ 2
          = (kowalevskiVar₂Partial₁ p (xVar₁ s) (xVar₂ s) r₁ r₂) ^ 2 * dx₁ ^ 2 +
              (kowalevskiVar₂Partial₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) ^ 2 * dx₂ ^ 2 +
              2 * (kowalevskiVar₂Partial₁ p (xVar₁ s) (xVar₂ s) r₁ r₂ *
                kowalevskiVar₂Partial₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) * dx₁ * dx₂ := by ring
        _ = (polyPhi p (kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) / r₁ ^ 2) * dx₁ ^ 2 +
              (polyPhi p (kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) / r₂ ^ 2) * dx₂ ^ 2 +
              2 * (-polyPhi p (kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) / (r₁ * r₂)) *
                dx₁ * dx₂ := by
            rw [hp₁, hp₂, hp₁₂, hr₁, hr₂]
        _ = polyPhi p (kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) *
              (dx₁ / r₁ - dx₂ / r₂) ^ 2 := by
            field_simp
            ring
    have hminus := kowalevskiVar_firstFlow_sq_minus hc₀ hs hx hr₁ hr₂ hr₁0 hr₂0
    dsimp only [s₁, s₂, dx₁, dx₂] at hds₂_sq hminus hsdiff hdiff ⊢
    rw [hds₂_sq, hminus, hsdiff, polyF₅_apply]
    have hphi₂ : polyPhi p (kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) ≠ 0 :=
      left_ne_zero_of_mul (by simpa [polyF₅_apply] using hF₂)
    have hquad₂ : kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂ ^ 2 - (p.k : ℂ) ^ 2 / 4 ≠ 0 :=
      right_ne_zero_of_mul (by simpa [polyF₅_apply] using hF₂)
    have hquad₂' : kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂ ^ 2 * 4 - (p.k : ℂ) ^ 2 ≠ 0 := by
      intro h0
      apply hquad₂
      linear_combination h0 / 4
    field_simp

/-- Special genus-two Jacobi inversion equations along the first flow of the Kowalevski top:
`(ds₁/dt)/y₁ + (ds₂/dt)/y₂ = 0` and `(s₁ ds₁/dt)/y₁ + (s₂ ds₂/dt)/y₂ = i`. -/
theorem special_jacobi_inversion_firstFlow {s₁ s₂ ds₁ ds₂ y₁ y₂ : ℂ} (hs : s₁ ≠ s₂)
    (h1 : ds₁ / y₁ = Complex.I / (s₁ - s₂))
    (h2 : ds₂ / y₂ = -Complex.I / (s₁ - s₂)) :
    ds₁ / y₁ + ds₂ / y₂ = 0 ∧
    s₁ * ds₁ / y₁ + s₂ * ds₂ / y₂ = Complex.I := by
  have hsub : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hs
  refine ⟨?_, ?_⟩
  · rw [h1, h2]
    ring
  · have hsum : s₁ * (Complex.I / (s₁ - s₂)) + s₂ * (-Complex.I / (s₁ - s₂)) = Complex.I := by
      field_simp
      ring
    calc
      s₁ * ds₁ / y₁ + s₂ * ds₂ / y₂
        = s₁ * (ds₁ / y₁) + s₂ * (ds₂ / y₂) := by ring
      _ = Complex.I := by rw [h1, h2, hsum]

end Papers.arxiv_2111_10730
