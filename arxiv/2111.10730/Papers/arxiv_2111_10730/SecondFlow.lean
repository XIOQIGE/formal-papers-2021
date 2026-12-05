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

public import Papers.arxiv_2111_10730.FirstFlow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Kowalevski Top Second Flow and Full Genus-Two Jacobi Inversion

This module formalizes Section 2.2 (together with the general genus-two inversion formulas of
Section 2.1) of Hayashi, Shigemoto, and Tsukioka (`arXiv:2111.10730v1`), covering:

1. The second-flow differential equations of the Kowalevski top and conservation of energy,
   vertical angular momentum, direction-cosine norm, and Kowalevski's fourth integral along the
   second flow.
2. Commutativity (integrability conditions) of the first and second flows on all six phase-space
   variables `(ω₁, ω₂, ω₃, γ₁, γ₂, γ₃)`, proved both as an exact vanishing Lie bracket of the
   two vector fields and analytically for two-time trajectories `s : ℝ → ℝ → TopState`.
3. The genus-two hyperelliptic functions `℘₂₂ = s₁ + s₂` and `℘₂₁ = -s₁ s₂`, the complex
   second-flow velocities `∂x₁/∂r` and `∂x₂/∂r`, and the hyperelliptic PDE integrability relation
   `(c₀ / 2) ∂_r ℘₂₂ = ∂_t ℘₂₁`.
4. The general genus-two Jacobi inversion equivalence, the second-flow velocity identities for
   `(∂x₁/∂r)² / R(x₁) + (∂x₂/∂r)² / R(x₂)` and `(∂x₁/∂r)(∂x₂/∂r)`, the squared differential
   relations for `s₁` and `s₂`, and the full genus-two Jacobi inversion problem for the
   two-flows Kowalevski top.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_10730

/-! ### 1. Second Flow Vector Field, ODEs, and Conservation Laws -/

/-- Right-hand side vector field of the second flow of the Kowalevski top. -/
noncomputable def secondFlowRhs (c₀ : ℝ) (s : TopState) : TopState where
  ω₁ := (-c₀ * s.γ₂ * s.γ₃ + s.ω₃ * (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁) -
    2 * s.γ₃ * s.ω₁ * s.ω₂ - (s.ω₁ ^ 2 + s.ω₂ ^ 2) * s.ω₂ * s.ω₃ / c₀) / 2
  ω₂ := (c₀ * s.γ₁ * s.γ₃ + s.ω₃ * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂) +
    s.γ₃ * (s.ω₁ ^ 2 - s.ω₂ ^ 2) + (s.ω₁ ^ 2 + s.ω₂ ^ 2) * s.ω₁ * s.ω₃ / c₀) / 2
  ω₃ := s.γ₂ * (s.ω₁ ^ 2 - s.ω₂ ^ 2) - 2 * s.γ₁ * s.ω₁ * s.ω₂
  γ₁ := s.γ₃ * (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁ - (s.ω₁ ^ 2 + s.ω₂ ^ 2) * s.ω₂ / c₀)
  γ₂ := s.γ₃ * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂ + (s.ω₁ ^ 2 + s.ω₂ ^ 2) * s.ω₁ / c₀)
  γ₃ := -s.ω₂ * (s.γ₁ ^ 2 + s.γ₂ ^ 2) +
    (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁) * (s.ω₁ ^ 2 + s.ω₂ ^ 2) / c₀

/-- Unapplied definitional lemma for `secondFlowRhs`. -/
theorem secondFlowRhs_def (c₀ : ℝ) :
    secondFlowRhs c₀ = fun s ↦
      { ω₁ := (-c₀ * s.γ₂ * s.γ₃ + s.ω₃ * (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁) -
          2 * s.γ₃ * s.ω₁ * s.ω₂ - (s.ω₁ ^ 2 + s.ω₂ ^ 2) * s.ω₂ * s.ω₃ / c₀) / 2
        ω₂ := (c₀ * s.γ₁ * s.γ₃ + s.ω₃ * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂) +
          s.γ₃ * (s.ω₁ ^ 2 - s.ω₂ ^ 2) + (s.ω₁ ^ 2 + s.ω₂ ^ 2) * s.ω₁ * s.ω₃ / c₀) / 2
        ω₃ := s.γ₂ * (s.ω₁ ^ 2 - s.ω₂ ^ 2) - 2 * s.γ₁ * s.ω₁ * s.ω₂
        γ₁ := s.γ₃ * (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁ - (s.ω₁ ^ 2 + s.ω₂ ^ 2) * s.ω₂ / c₀)
        γ₂ := s.γ₃ * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂ + (s.ω₁ ^ 2 + s.ω₂ ^ 2) * s.ω₁ / c₀)
        γ₃ := -s.ω₂ * (s.γ₁ ^ 2 + s.γ₂ ^ 2) +
          (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁) * (s.ω₁ ^ 2 + s.ω₂ ^ 2) / c₀ } := by
  unfold secondFlowRhs; rfl

/-- First angular-velocity component of `secondFlowRhs`. -/
@[simp]
theorem secondFlowRhs_ω₁ (c₀ : ℝ) (s : TopState) :
    (secondFlowRhs c₀ s).ω₁ =
      (-c₀ * s.γ₂ * s.γ₃ + s.ω₃ * (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁) -
        2 * s.γ₃ * s.ω₁ * s.ω₂ - (s.ω₁ ^ 2 + s.ω₂ ^ 2) * s.ω₂ * s.ω₃ / c₀) / 2 := by
  unfold secondFlowRhs; rfl

/-- Second angular-velocity component of `secondFlowRhs`. -/
@[simp]
theorem secondFlowRhs_ω₂ (c₀ : ℝ) (s : TopState) :
    (secondFlowRhs c₀ s).ω₂ =
      (c₀ * s.γ₁ * s.γ₃ + s.ω₃ * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂) +
        s.γ₃ * (s.ω₁ ^ 2 - s.ω₂ ^ 2) + (s.ω₁ ^ 2 + s.ω₂ ^ 2) * s.ω₁ * s.ω₃ / c₀) / 2 := by
  unfold secondFlowRhs; rfl

/-- Third angular-velocity component of `secondFlowRhs`. -/
@[simp]
theorem secondFlowRhs_ω₃ (c₀ : ℝ) (s : TopState) :
    (secondFlowRhs c₀ s).ω₃ = s.γ₂ * (s.ω₁ ^ 2 - s.ω₂ ^ 2) - 2 * s.γ₁ * s.ω₁ * s.ω₂ := by
  unfold secondFlowRhs; rfl

/-- First direction-cosine component of `secondFlowRhs`. -/
@[simp]
theorem secondFlowRhs_γ₁ (c₀ : ℝ) (s : TopState) :
    (secondFlowRhs c₀ s).γ₁ =
      s.γ₃ * (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁ - (s.ω₁ ^ 2 + s.ω₂ ^ 2) * s.ω₂ / c₀) := by
  unfold secondFlowRhs; rfl

/-- Second direction-cosine component of `secondFlowRhs`. -/
@[simp]
theorem secondFlowRhs_γ₂ (c₀ : ℝ) (s : TopState) :
    (secondFlowRhs c₀ s).γ₂ =
      s.γ₃ * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂ + (s.ω₁ ^ 2 + s.ω₂ ^ 2) * s.ω₁ / c₀) := by
  unfold secondFlowRhs; rfl

/-- Third direction-cosine component of `secondFlowRhs`. -/
@[simp]
theorem secondFlowRhs_γ₃ (c₀ : ℝ) (s : TopState) :
    (secondFlowRhs c₀ s).γ₃ =
      -s.ω₂ * (s.γ₁ ^ 2 + s.γ₂ ^ 2) +
        (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁) * (s.ω₁ ^ 2 + s.ω₂ ^ 2) / c₀ := by
  unfold secondFlowRhs; rfl

/-- Predicate stating that `s : ℝ → TopState` solves the second-flow ODEs of the Kowalevski top
at second-flow time `r`. -/
def IsSecondFlowAt (c₀ : ℝ) (s : ℝ → TopState) (r : ℝ) : Prop :=
  HasDerivAt (fun ρ ↦ (s ρ).ω₁) (secondFlowRhs c₀ (s r)).ω₁ r ∧
  HasDerivAt (fun ρ ↦ (s ρ).ω₂) (secondFlowRhs c₀ (s r)).ω₂ r ∧
  HasDerivAt (fun ρ ↦ (s ρ).ω₃) (secondFlowRhs c₀ (s r)).ω₃ r ∧
  HasDerivAt (fun ρ ↦ (s ρ).γ₁) (secondFlowRhs c₀ (s r)).γ₁ r ∧
  HasDerivAt (fun ρ ↦ (s ρ).γ₂) (secondFlowRhs c₀ (s r)).γ₂ r ∧
  HasDerivAt (fun ρ ↦ (s ρ).γ₃) (secondFlowRhs c₀ (s r)).γ₃ r

/-- Unfolding lemma for `IsSecondFlowAt`. -/
@[simp]
theorem isSecondFlowAt_iff (c₀ : ℝ) (s : ℝ → TopState) (r : ℝ) :
    IsSecondFlowAt c₀ s r ↔
      HasDerivAt (fun ρ ↦ (s ρ).ω₁)
        ((-c₀ * (s r).γ₂ * (s r).γ₃ + (s r).ω₃ * ((s r).γ₁ * (s r).ω₂ - (s r).γ₂ * (s r).ω₁) -
          2 * (s r).γ₃ * (s r).ω₁ * (s r).ω₂ -
          ((s r).ω₁ ^ 2 + (s r).ω₂ ^ 2) * (s r).ω₂ * (s r).ω₃ / c₀) / 2) r ∧
      HasDerivAt (fun ρ ↦ (s ρ).ω₂)
        ((c₀ * (s r).γ₁ * (s r).γ₃ + (s r).ω₃ * ((s r).γ₁ * (s r).ω₁ + (s r).γ₂ * (s r).ω₂) +
          (s r).γ₃ * ((s r).ω₁ ^ 2 - (s r).ω₂ ^ 2) +
          ((s r).ω₁ ^ 2 + (s r).ω₂ ^ 2) * (s r).ω₁ * (s r).ω₃ / c₀) / 2) r ∧
      HasDerivAt (fun ρ ↦ (s ρ).ω₃)
        ((s r).γ₂ * ((s r).ω₁ ^ 2 - (s r).ω₂ ^ 2) - 2 * (s r).γ₁ * (s r).ω₁ * (s r).ω₂) r ∧
      HasDerivAt (fun ρ ↦ (s ρ).γ₁)
        ((s r).γ₃ * ((s r).γ₁ * (s r).ω₂ - (s r).γ₂ * (s r).ω₁ -
          ((s r).ω₁ ^ 2 + (s r).ω₂ ^ 2) * (s r).ω₂ / c₀)) r ∧
      HasDerivAt (fun ρ ↦ (s ρ).γ₂)
        ((s r).γ₃ * ((s r).γ₁ * (s r).ω₁ + (s r).γ₂ * (s r).ω₂ +
          ((s r).ω₁ ^ 2 + (s r).ω₂ ^ 2) * (s r).ω₁ / c₀)) r ∧
      HasDerivAt (fun ρ ↦ (s ρ).γ₃)
        (-(s r).ω₂ * ((s r).γ₁ ^ 2 + (s r).γ₂ ^ 2) +
          ((s r).γ₁ * (s r).ω₂ - (s r).γ₂ * (s r).ω₁) *
            ((s r).ω₁ ^ 2 + (s r).ω₂ ^ 2) / c₀) r := by
  unfold IsSecondFlowAt
  simp only [secondFlowRhs_ω₁, secondFlowRhs_ω₂, secondFlowRhs_ω₃,
    secondFlowRhs_γ₁, secondFlowRhs_γ₂, secondFlowRhs_γ₃]

/-- Along the second flow with `c₀ ≠ 0`, the auxiliary Kowalevski variables `(γ̂₁, γ̂₂)` satisfy
`dγ̂₁/dr = -(2 γ₃ ω₁ + (ω₁² + ω₂²) ω₃ / c₀) γ̂₂` and
`dγ̂₂/dr = (2 γ₃ ω₁ + (ω₁² + ω₂²) ω₃ / c₀) γ̂₁`. -/
theorem hasDerivAt_gammaHat_secondFlow {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {s : ℝ → TopState} {r : ℝ}
    (hs : IsSecondFlowAt c₀ s r) :
    HasDerivAt (fun ρ ↦ gammaHat₁ c₀ (s ρ))
      (-(2 * (s r).γ₃ * (s r).ω₁ + ((s r).ω₁ ^ 2 + (s r).ω₂ ^ 2) * (s r).ω₃ / c₀) *
        gammaHat₂ c₀ (s r)) r ∧
    HasDerivAt (fun ρ ↦ gammaHat₂ c₀ (s ρ))
      ((2 * (s r).γ₃ * (s r).ω₁ + ((s r).ω₁ ^ 2 + (s r).ω₂ ^ 2) * (s r).ω₃ / c₀) *
        gammaHat₁ c₀ (s r)) r := by
  rcases (isSecondFlowAt_iff c₀ s r).mp hs with ⟨hω₁, hω₂, _, hγ₁, hγ₂, _⟩
  refine ⟨?_, ?_⟩
  · have hd₁ := hγ₁.add (((hω₁.pow 2).sub (hω₂.pow 2)).div_const c₀)
    convert hd₁ using 1
    · ext ρ; exact gammaHat₁_apply c₀ (s ρ)
    · simp only [gammaHat₂_apply]
      field_simp
      ring
  · have hd₂ := hγ₂.add (((hω₁.const_mul 2).mul hω₂).div_const c₀)
    convert hd₂ using 1
    · ext ρ; exact gammaHat₂_apply c₀ (s ρ)
    · simp only [gammaHat₁_apply]
      field_simp
      ring

/-- Conservation of energy along the second flow when `c₀ ≠ 0`. -/
theorem hasDerivAt_energyIntegral_secondFlow {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {s : ℝ → TopState} {r : ℝ}
    (hs : IsSecondFlowAt c₀ s r) :
    HasDerivAt (fun ρ ↦ energyIntegral c₀ (s ρ)) 0 r := by
  rcases (isSecondFlowAt_iff c₀ s r).mp hs with ⟨hω₁, hω₂, hω₃, hγ₁, _, _⟩
  have hd := (((hω₁.pow 2).const_mul 2).add ((hω₂.pow 2).const_mul 2)).add
    (hω₃.pow 2) |>.sub (hγ₁.const_mul (2 * c₀))
  convert hd using 1
  · ext ρ
    simp only [energyIntegral_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply]
  · field_simp
    ring

/-- Conservation of vertical angular momentum along the second flow when `c₀ ≠ 0`. -/
theorem hasDerivAt_angMomIntegral_secondFlow {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {s : ℝ → TopState} {r : ℝ}
    (hs : IsSecondFlowAt c₀ s r) :
    HasDerivAt (fun ρ ↦ angMomIntegral (s ρ)) 0 r := by
  rcases (isSecondFlowAt_iff c₀ s r).mp hs with ⟨hω₁, hω₂, hω₃, hγ₁, hγ₂, hγ₃⟩
  have hd := (((hω₁.const_mul 2).mul hγ₁).add ((hω₂.const_mul 2).mul hγ₂)).add (hω₃.mul hγ₃)
  convert hd using 1
  · ext ρ
    simp only [angMomIntegral_apply, Pi.add_apply, Pi.mul_apply]
  · field_simp
    ring

/-- Conservation of the direction-cosine norm along the second flow when `c₀ ≠ 0`. -/
theorem hasDerivAt_dirCosineNorm_secondFlow {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {s : ℝ → TopState} {r : ℝ}
    (hs : IsSecondFlowAt c₀ s r) :
    HasDerivAt (fun ρ ↦ dirCosineNorm (s ρ)) 0 r := by
  rcases (isSecondFlowAt_iff c₀ s r).mp hs with ⟨_, _, _, hγ₁, hγ₂, hγ₃⟩
  have hd := ((hγ₁.pow 2).add (hγ₂.pow 2)).add (hγ₃.pow 2)
  convert hd using 1
  · ext ρ
    simp only [dirCosineNorm_apply, Pi.add_apply, Pi.pow_apply]
  · field_simp
    ring

/-- Conservation of Kowalevski's fourth integral along the second flow when `c₀ ≠ 0`. -/
theorem hasDerivAt_kowalevskiIntegral_secondFlow {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {s : ℝ → TopState}
    {r : ℝ} (hs : IsSecondFlowAt c₀ s r) :
    HasDerivAt (fun ρ ↦ kowalevskiIntegral c₀ (s ρ)) 0 r := by
  rcases hasDerivAt_gammaHat_secondFlow hc₀ hs with ⟨h₁, h₂⟩
  have hd := ((h₁.const_mul c₀).pow 2).add ((h₂.const_mul c₀).pow 2)
  convert hd using 1
  · ext ρ
    simp only [kowalevskiIntegral_apply, Pi.add_apply, Pi.pow_apply]
  · norm_num; ring

/-! ### 2. Integrability and Commutativity of the First and Second Flows -/

/-- Directional derivative `d(firstFlowRhs c₀)(s)[v]` of the first-flow vector field at `s`
along a tangent vector `v : TopState`. -/
noncomputable def firstFlowDirectionalDeriv (c₀ : ℝ) (s v : TopState) : TopState where
  ω₁ := (v.ω₂ * s.ω₃ + s.ω₂ * v.ω₃) / 2
  ω₂ := (-v.ω₃ * s.ω₁ - s.ω₃ * v.ω₁ - c₀ * v.γ₃) / 2
  ω₃ := c₀ * v.γ₂
  γ₁ := v.ω₃ * s.γ₂ + s.ω₃ * v.γ₂ - (v.ω₂ * s.γ₃ + s.ω₂ * v.γ₃)
  γ₂ := v.ω₁ * s.γ₃ + s.ω₁ * v.γ₃ - (v.ω₃ * s.γ₁ + s.ω₃ * v.γ₁)
  γ₃ := v.ω₂ * s.γ₁ + s.ω₂ * v.γ₁ - (v.ω₁ * s.γ₂ + s.ω₁ * v.γ₂)

/-- Directional derivative `d(secondFlowRhs c₀)(s)[v]` of the second-flow vector field at `s`
along a tangent vector `v : TopState`. -/
noncomputable def secondFlowDirectionalDeriv (c₀ : ℝ) (s v : TopState) : TopState where
  ω₁ := (-c₀ * (v.γ₂ * s.γ₃ + s.γ₂ * v.γ₃) +
    (v.ω₃ * (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁) +
      s.ω₃ * (v.γ₁ * s.ω₂ + s.γ₁ * v.ω₂ - (v.γ₂ * s.ω₁ + s.γ₂ * v.ω₁))) -
    2 * ((v.γ₃ * s.ω₁ + s.γ₃ * v.ω₁) * s.ω₂ + s.γ₃ * s.ω₁ * v.ω₂) -
    (((2 * s.ω₁ * v.ω₁ + 2 * s.ω₂ * v.ω₂) * s.ω₂ + (s.ω₁ ^ 2 + s.ω₂ ^ 2) * v.ω₂) * s.ω₃ +
      (s.ω₁ ^ 2 + s.ω₂ ^ 2) * s.ω₂ * v.ω₃) / c₀) / 2
  ω₂ := (c₀ * (v.γ₁ * s.γ₃ + s.γ₁ * v.γ₃) +
    (v.ω₃ * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂) +
      s.ω₃ * (v.γ₁ * s.ω₁ + s.γ₁ * v.ω₁ + (v.γ₂ * s.ω₂ + s.γ₂ * v.ω₂))) +
    (v.γ₃ * (s.ω₁ ^ 2 - s.ω₂ ^ 2) + s.γ₃ * (2 * s.ω₁ * v.ω₁ - 2 * s.ω₂ * v.ω₂)) +
    (((2 * s.ω₁ * v.ω₁ + 2 * s.ω₂ * v.ω₂) * s.ω₁ + (s.ω₁ ^ 2 + s.ω₂ ^ 2) * v.ω₁) * s.ω₃ +
      (s.ω₁ ^ 2 + s.ω₂ ^ 2) * s.ω₁ * v.ω₃) / c₀) / 2
  ω₃ := v.γ₂ * (s.ω₁ ^ 2 - s.ω₂ ^ 2) + s.γ₂ * (2 * s.ω₁ * v.ω₁ - 2 * s.ω₂ * v.ω₂) -
    2 * ((v.γ₁ * s.ω₁ + s.γ₁ * v.ω₁) * s.ω₂ + s.γ₁ * s.ω₁ * v.ω₂)
  γ₁ := v.γ₃ * (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁ - (s.ω₁ ^ 2 + s.ω₂ ^ 2) * s.ω₂ / c₀) +
    s.γ₃ * (v.γ₁ * s.ω₂ + s.γ₁ * v.ω₂ - (v.γ₂ * s.ω₁ + s.γ₂ * v.ω₁) -
      ((2 * s.ω₁ * v.ω₁ + 2 * s.ω₂ * v.ω₂) * s.ω₂ + (s.ω₁ ^ 2 + s.ω₂ ^ 2) * v.ω₂) / c₀)
  γ₂ := v.γ₃ * (s.γ₁ * s.ω₁ + s.γ₂ * s.ω₂ + (s.ω₁ ^ 2 + s.ω₂ ^ 2) * s.ω₁ / c₀) +
    s.γ₃ * (v.γ₁ * s.ω₁ + s.γ₁ * v.ω₁ + (v.γ₂ * s.ω₂ + s.γ₂ * v.ω₂) +
      ((2 * s.ω₁ * v.ω₁ + 2 * s.ω₂ * v.ω₂) * s.ω₁ + (s.ω₁ ^ 2 + s.ω₂ ^ 2) * v.ω₁) / c₀)
  γ₃ := -(v.ω₂ * (s.γ₁ ^ 2 + s.γ₂ ^ 2) + s.ω₂ * (2 * s.γ₁ * v.γ₁ + 2 * s.γ₂ * v.γ₂)) +
    ((v.γ₁ * s.ω₂ + s.γ₁ * v.ω₂ - (v.γ₂ * s.ω₁ + s.γ₂ * v.ω₁)) * (s.ω₁ ^ 2 + s.ω₂ ^ 2) +
      (s.γ₁ * s.ω₂ - s.γ₂ * s.ω₁) * (2 * s.ω₁ * v.ω₁ + 2 * s.ω₂ * v.ω₂)) / c₀

/-- Integrability condition `∂_r (ω₂ ω₃) = ∂_t (2 ∂_r ω₁)` for the first angular-velocity
component `ω₁`. -/
theorem secondFlow_commutator_ω₁ {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (s : TopState) :
    2 * (firstFlowDirectionalDeriv c₀ s (secondFlowRhs c₀ s)).ω₁ =
      2 * (secondFlowDirectionalDeriv c₀ s (firstFlowRhs c₀ s)).ω₁ := by
  unfold firstFlowDirectionalDeriv secondFlowDirectionalDeriv
  simp only [firstFlowRhs_ω₁, firstFlowRhs_ω₂, firstFlowRhs_ω₃,
    firstFlowRhs_γ₁, firstFlowRhs_γ₂, firstFlowRhs_γ₃,
    secondFlowRhs_ω₂, secondFlowRhs_ω₃]
  field_simp
  ring

/-- Exact vanishing Lie bracket `d(firstFlowRhs)[secondFlowRhs] = d(secondFlowRhs)[firstFlowRhs]`
on all six phase-space components `(ω₁, ω₂, ω₃, γ₁, γ₂, γ₃)` when `c₀ ≠ 0`. -/
theorem firstFlow_secondFlow_lieBracket_zero {c₀ : ℝ} (hc₀ : c₀ ≠ 0) (s : TopState) :
    firstFlowDirectionalDeriv c₀ s (secondFlowRhs c₀ s) =
      secondFlowDirectionalDeriv c₀ s (firstFlowRhs c₀ s) := by
  ext
  · unfold firstFlowDirectionalDeriv secondFlowDirectionalDeriv
    simp only [firstFlowRhs_ω₁, firstFlowRhs_ω₂, firstFlowRhs_ω₃,
      firstFlowRhs_γ₁, firstFlowRhs_γ₂, firstFlowRhs_γ₃, secondFlowRhs_ω₂, secondFlowRhs_ω₃]
    field_simp; ring
  · unfold firstFlowDirectionalDeriv secondFlowDirectionalDeriv
    simp only [firstFlowRhs_ω₁, firstFlowRhs_ω₂, firstFlowRhs_ω₃,
      firstFlowRhs_γ₁, firstFlowRhs_γ₂, firstFlowRhs_γ₃, secondFlowRhs_ω₁, secondFlowRhs_ω₃,
      secondFlowRhs_γ₃]
    field_simp; ring
  · unfold firstFlowDirectionalDeriv secondFlowDirectionalDeriv
    simp only [firstFlowRhs_ω₁, firstFlowRhs_ω₂, firstFlowRhs_γ₁, firstFlowRhs_γ₂,
      secondFlowRhs_γ₂]
    field_simp; ring
  · unfold firstFlowDirectionalDeriv secondFlowDirectionalDeriv
    simp only [firstFlowRhs_ω₁, firstFlowRhs_ω₂, firstFlowRhs_γ₁, firstFlowRhs_γ₂,
      firstFlowRhs_γ₃, secondFlowRhs_ω₂, secondFlowRhs_ω₃, secondFlowRhs_γ₂, secondFlowRhs_γ₃]
    field_simp; ring
  · unfold firstFlowDirectionalDeriv secondFlowDirectionalDeriv
    simp only [firstFlowRhs_ω₁, firstFlowRhs_ω₂, firstFlowRhs_γ₁, firstFlowRhs_γ₂,
      firstFlowRhs_γ₃, secondFlowRhs_ω₁, secondFlowRhs_ω₃, secondFlowRhs_γ₁, secondFlowRhs_γ₃]
    field_simp; ring
  · unfold firstFlowDirectionalDeriv secondFlowDirectionalDeriv
    simp only [firstFlowRhs_ω₁, firstFlowRhs_ω₂, firstFlowRhs_γ₁, firstFlowRhs_γ₂,
      secondFlowRhs_ω₁, secondFlowRhs_ω₂, secondFlowRhs_γ₁, secondFlowRhs_γ₂]
    field_simp; ring

/-- Chain rule connecting `firstFlowDirectionalDeriv` to derivatives along any trajectory
`s : ℝ → TopState`. -/
theorem hasDerivAt_firstFlowRhs (c₀ : ℝ) {s : ℝ → TopState} {v : TopState} {r : ℝ}
    (hω₁ : HasDerivAt (fun ρ ↦ (s ρ).ω₁) v.ω₁ r)
    (hω₂ : HasDerivAt (fun ρ ↦ (s ρ).ω₂) v.ω₂ r)
    (hω₃ : HasDerivAt (fun ρ ↦ (s ρ).ω₃) v.ω₃ r)
    (hγ₁ : HasDerivAt (fun ρ ↦ (s ρ).γ₁) v.γ₁ r)
    (hγ₂ : HasDerivAt (fun ρ ↦ (s ρ).γ₂) v.γ₂ r)
    (hγ₃ : HasDerivAt (fun ρ ↦ (s ρ).γ₃) v.γ₃ r) :
    let d := firstFlowDirectionalDeriv c₀ (s r) v
    HasDerivAt (fun ρ ↦ (firstFlowRhs c₀ (s ρ)).ω₁) d.ω₁ r ∧
    HasDerivAt (fun ρ ↦ (firstFlowRhs c₀ (s ρ)).ω₂) d.ω₂ r ∧
    HasDerivAt (fun ρ ↦ (firstFlowRhs c₀ (s ρ)).ω₃) d.ω₃ r ∧
    HasDerivAt (fun ρ ↦ (firstFlowRhs c₀ (s ρ)).γ₁) d.γ₁ r ∧
    HasDerivAt (fun ρ ↦ (firstFlowRhs c₀ (s ρ)).γ₂) d.γ₂ r ∧
    HasDerivAt (fun ρ ↦ (firstFlowRhs c₀ (s ρ)).γ₃) d.γ₃ r := by
  intro d
  dsimp only [d, firstFlowDirectionalDeriv]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert (hω₂.mul hω₃).div_const 2 using 1
    ext ρ; exact firstFlowRhs_ω₁ c₀ (s ρ)
  · convert ((hω₃.neg.mul hω₁).sub (hγ₃.const_mul c₀)).div_const 2 using 1
    · ext ρ; exact firstFlowRhs_ω₂ c₀ (s ρ)
    · simp only [Pi.neg_apply]; ring
  · convert hγ₂.const_mul c₀ using 1
    ext ρ; exact firstFlowRhs_ω₃ c₀ (s ρ)
  · convert (hω₃.mul hγ₂).sub (hω₂.mul hγ₃) using 1
    ext ρ; exact firstFlowRhs_γ₁ c₀ (s ρ)
  · convert (hω₁.mul hγ₃).sub (hω₃.mul hγ₁) using 1
    ext ρ; exact firstFlowRhs_γ₂ c₀ (s ρ)
  · convert (hω₂.mul hγ₁).sub (hω₁.mul hγ₂) using 1
    ext ρ; exact firstFlowRhs_γ₃ c₀ (s ρ)

/-- Chain rule connecting `secondFlowDirectionalDeriv` to derivatives along any trajectory
`s : ℝ → TopState`. -/
theorem hasDerivAt_secondFlowRhs (c₀ : ℝ) {s : ℝ → TopState} {v : TopState} {t : ℝ}
    (hω₁ : HasDerivAt (fun τ ↦ (s τ).ω₁) v.ω₁ t)
    (hω₂ : HasDerivAt (fun τ ↦ (s τ).ω₂) v.ω₂ t)
    (hω₃ : HasDerivAt (fun τ ↦ (s τ).ω₃) v.ω₃ t)
    (hγ₁ : HasDerivAt (fun τ ↦ (s τ).γ₁) v.γ₁ t)
    (hγ₂ : HasDerivAt (fun τ ↦ (s τ).γ₂) v.γ₂ t)
    (hγ₃ : HasDerivAt (fun τ ↦ (s τ).γ₃) v.γ₃ t) :
    let d := secondFlowDirectionalDeriv c₀ (s t) v
    HasDerivAt (fun τ ↦ (secondFlowRhs c₀ (s τ)).ω₁) d.ω₁ t ∧
    HasDerivAt (fun τ ↦ (secondFlowRhs c₀ (s τ)).ω₂) d.ω₂ t ∧
    HasDerivAt (fun τ ↦ (secondFlowRhs c₀ (s τ)).ω₃) d.ω₃ t ∧
    HasDerivAt (fun τ ↦ (secondFlowRhs c₀ (s τ)).γ₁) d.γ₁ t ∧
    HasDerivAt (fun τ ↦ (secondFlowRhs c₀ (s τ)).γ₂) d.γ₂ t ∧
    HasDerivAt (fun τ ↦ (secondFlowRhs c₀ (s τ)).γ₃) d.γ₃ t := by
  intro d
  dsimp only [d, secondFlowDirectionalDeriv]
  have hsq_plus := (hω₁.pow 2).add (hω₂.pow 2)
  have hsq_minus := (hω₁.pow 2).sub (hω₂.pow 2)
  have hcross_minus := (hγ₁.mul hω₂).sub (hγ₂.mul hω₁)
  have hcross_plus := (hγ₁.mul hω₁).add (hγ₂.mul hω₂)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hd := (((((hγ₂.const_mul (-c₀)).mul hγ₃).add (hω₃.mul hcross_minus)).sub
      (((hγ₃.const_mul 2).mul hω₁).mul hω₂)).sub
      (((hsq_plus.mul hω₂).mul hω₃).div_const c₀)).div_const 2
    convert hd using 1
    · ext τ; exact secondFlowRhs_ω₁ c₀ (s τ)
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; norm_num; ring
  · have hd := (((((hγ₁.const_mul c₀).mul hγ₃).add (hω₃.mul hcross_plus)).add
      (hγ₃.mul hsq_minus)).add
      (((hsq_plus.mul hω₁).mul hω₃).div_const c₀)).div_const 2
    convert hd using 1
    · ext τ; exact secondFlowRhs_ω₂ c₀ (s τ)
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; norm_num; ring
  · have hd := (hγ₂.mul hsq_minus).sub (((hγ₁.const_mul 2).mul hω₁).mul hω₂)
    convert hd using 1
    · ext τ; exact secondFlowRhs_ω₃ c₀ (s τ)
    · simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; norm_num; ring
  · have hd := hγ₃.mul (hcross_minus.sub ((hsq_plus.mul hω₂).div_const c₀))
    convert hd using 1
    · ext τ; exact secondFlowRhs_γ₁ c₀ (s τ)
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; norm_num
  · have hd := hγ₃.mul (hcross_plus.add ((hsq_plus.mul hω₁).div_const c₀))
    convert hd using 1
    · ext τ; exact secondFlowRhs_γ₂ c₀ (s τ)
    · simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; norm_num
  · have hd := (hω₂.neg.mul ((hγ₁.pow 2).add (hγ₂.pow 2))).add
      ((hcross_minus.mul hsq_plus).div_const c₀)
    convert hd using 1
    · ext τ; exact secondFlowRhs_γ₃ c₀ (s τ)
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply]
      norm_num; ring

/-- Analytical integrability theorem for a two-time family `s : ℝ → ℝ → TopState`: if `t ↦ s r t`
satisfies the first flow at `t` and `ρ ↦ s ρ t` satisfies the second flow at `r` with `c₀ ≠ 0`,
then on all six components `∂_r (firstFlowRhs c₀ (s r t))` and `∂_t (secondFlowRhs c₀ (s r t))`
have the exact same derivative vector. -/
theorem twoFlows_integrability_hasDerivAt {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {s : ℝ → ℝ → TopState}
    {r t : ℝ} (ht : IsFirstFlowAt c₀ (s r) t) (hr : IsSecondFlowAt c₀ (fun ρ ↦ s ρ t) r) :
    let d := firstFlowDirectionalDeriv c₀ (s r t) (secondFlowRhs c₀ (s r t))
    (HasDerivAt (fun ρ ↦ (firstFlowRhs c₀ (s ρ t)).ω₁) d.ω₁ r ∧
      HasDerivAt (fun τ ↦ (secondFlowRhs c₀ (s r τ)).ω₁) d.ω₁ t) ∧
    (HasDerivAt (fun ρ ↦ (firstFlowRhs c₀ (s ρ t)).ω₂) d.ω₂ r ∧
      HasDerivAt (fun τ ↦ (secondFlowRhs c₀ (s r τ)).ω₂) d.ω₂ t) ∧
    (HasDerivAt (fun ρ ↦ (firstFlowRhs c₀ (s ρ t)).ω₃) d.ω₃ r ∧
      HasDerivAt (fun τ ↦ (secondFlowRhs c₀ (s r τ)).ω₃) d.ω₃ t) ∧
    (HasDerivAt (fun ρ ↦ (firstFlowRhs c₀ (s ρ t)).γ₁) d.γ₁ r ∧
      HasDerivAt (fun τ ↦ (secondFlowRhs c₀ (s r τ)).γ₁) d.γ₁ t) ∧
    (HasDerivAt (fun ρ ↦ (firstFlowRhs c₀ (s ρ t)).γ₂) d.γ₂ r ∧
      HasDerivAt (fun τ ↦ (secondFlowRhs c₀ (s r τ)).γ₂) d.γ₂ t) ∧
    (HasDerivAt (fun ρ ↦ (firstFlowRhs c₀ (s ρ t)).γ₃) d.γ₃ r ∧
      HasDerivAt (fun τ ↦ (secondFlowRhs c₀ (s r τ)).γ₃) d.γ₃ t) := by
  intro d
  have hcomm := firstFlow_secondFlow_lieBracket_zero hc₀ (s r t)
  rcases hr with ⟨hr₁, hr₂, hr₃, hr₄, hr₅, hr₆⟩
  rcases (isFirstFlowAt_iff c₀ (s r) t).mp ht with ⟨ht₁, ht₂, ht₃, ht₄, ht₅, ht₆⟩
  have hdf := hasDerivAt_firstFlowRhs c₀ hr₁ hr₂ hr₃ hr₄ hr₅ hr₆
  have ht₁' : HasDerivAt (fun τ ↦ (s r τ).ω₁) (firstFlowRhs c₀ (s r t)).ω₁ t := by
    rwa [firstFlowRhs_ω₁]
  have ht₂' : HasDerivAt (fun τ ↦ (s r τ).ω₂) (firstFlowRhs c₀ (s r t)).ω₂ t := by
    rwa [firstFlowRhs_ω₂]
  have ht₃' : HasDerivAt (fun τ ↦ (s r τ).ω₃) (firstFlowRhs c₀ (s r t)).ω₃ t := by
    rwa [firstFlowRhs_ω₃]
  have ht₄' : HasDerivAt (fun τ ↦ (s r τ).γ₁) (firstFlowRhs c₀ (s r t)).γ₁ t := by
    rwa [firstFlowRhs_γ₁]
  have ht₅' : HasDerivAt (fun τ ↦ (s r τ).γ₂) (firstFlowRhs c₀ (s r t)).γ₂ t := by
    rwa [firstFlowRhs_γ₂]
  have ht₆' : HasDerivAt (fun τ ↦ (s r τ).γ₃) (firstFlowRhs c₀ (s r t)).γ₃ t := by
    rwa [firstFlowRhs_γ₃]
  have hds := hasDerivAt_secondFlowRhs c₀ ht₁' ht₂' ht₃' ht₄' ht₅' ht₆'
  dsimp only [d] at hdf hds ⊢
  rw [← hcomm] at hds
  exact ⟨⟨hdf.1, hds.1⟩, ⟨hdf.2.1, hds.2.1⟩, ⟨hdf.2.2.1, hds.2.2.1⟩,
    ⟨hdf.2.2.2.1, hds.2.2.2.1⟩, ⟨hdf.2.2.2.2.1, hds.2.2.2.2.1⟩, ⟨hdf.2.2.2.2.2, hds.2.2.2.2.2⟩⟩

/-! ### 3. Hyperelliptic `℘₂₂`, `℘₂₁` Functions and PDE Integrability Condition -/

/-- Genus-two hyperelliptic function `℘₂₂(x₁, x₂) = R(x₁, x₂) / (x₁ - x₂)²`. -/
noncomputable def wp22 (p : KowalevskiParams) (x₁ x₂ : ℂ) : ℂ :=
  polyR₂ p x₁ x₂ / (x₁ - x₂) ^ 2

/-- Evaluation lemma for `wp22`. -/
@[simp]
theorem wp22_apply (p : KowalevskiParams) (x₁ x₂ : ℂ) :
    wp22 p x₁ x₂ = polyR₂ p x₁ x₂ / (x₁ - x₂) ^ 2 := by
  unfold wp22; rfl

/-- Genus-two hyperelliptic function `℘₂₁(x₁, x₂) = R₁(x₁, x₂) / (4 (x₁ - x₂)²)`. -/
noncomputable def wp21 (p : KowalevskiParams) (x₁ x₂ : ℂ) : ℂ :=
  polyR₁ p x₁ x₂ / (4 * (x₁ - x₂) ^ 2)

/-- Evaluation lemma for `wp21`. -/
@[simp]
theorem wp21_apply (p : KowalevskiParams) (x₁ x₂ : ℂ) :
    wp21 p x₁ x₂ = polyR₁ p x₁ x₂ / (4 * (x₁ - x₂) ^ 2) := by
  unfold wp21; rfl

/-- Symmetric sum identity `℘₂₂ = s₁ + s₂` for the Kowalevski separating variables. -/
theorem wp22_eq_sum (p : KowalevskiParams) (x₁ x₂ r₁ r₂ : ℂ) :
    wp22 p x₁ x₂ = kowalevskiVar₁ p x₁ x₂ r₁ r₂ + kowalevskiVar₂ p x₁ x₂ r₁ r₂ := by
  simp only [wp22_apply, kowalevskiVar₁_apply, kowalevskiVar₂_apply, div_eq_mul_inv, mul_inv]
  ring

/-- Alternative rational form `℘₂₁ = (R(x₁) R(x₂) - R(x₁, x₂)²) / (4 (x₁ - x₂)⁴)` when
`x₁ ≠ x₂`. -/
theorem wp21_eq_polyR_sub_sq (p : KowalevskiParams) {x₁ x₂ : ℂ} (hx : x₁ ≠ x₂) :
    wp21 p x₁ x₂ =
      (polyR p x₁ * polyR p x₂ - (polyR₂ p x₁ x₂) ^ 2) / (4 * (x₁ - x₂) ^ 4) := by
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hsyz := polyR_mul_polyR_sub_sq p x₁ x₂
  simp only [wp21_apply]
  field_simp
  linear_combination -hsyz

/-- Symmetric product identity `℘₂₁ = -s₁ s₂` when `r₁² = R(x₁)`, `r₂² = R(x₂)`, and `x₁ ≠ x₂`. -/
theorem wp21_eq_neg_mul (p : KowalevskiParams) {x₁ x₂ r₁ r₂ : ℂ} (hx : x₁ ≠ x₂)
    (hr₁ : r₁ ^ 2 = polyR p x₁) (hr₂ : r₂ ^ 2 = polyR p x₂) :
    wp21 p x₁ x₂ = -(kowalevskiVar₁ p x₁ x₂ r₁ r₂ * kowalevskiVar₂ p x₁ x₂ r₁ r₂) := by
  rw [wp21_eq_polyR_sub_sq p hx, ← hr₁, ← hr₂]
  simp only [kowalevskiVar₁_apply, kowalevskiVar₂_apply]
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  field_simp
  ring

/-- Right-hand side `i ξ₁ (ω₃ x₂ + c₀ γ₃) / (2 c₀)` of the second-flow differential equation
for `x₁ = ω₁ + i ω₂`. -/
def secondFlowXVar₁Deriv (c₀ : ℝ) (s : TopState) : ℂ :=
  Complex.I * xiVar₁ c₀ s * ((s.ω₃ : ℂ) * xVar₂ s + (c₀ : ℂ) * (s.γ₃ : ℂ)) / (2 * (c₀ : ℂ))

/-- Pointwise evaluation of `secondFlowXVar₁Deriv`. -/
@[simp]
theorem secondFlowXVar₁Deriv_apply (c₀ : ℝ) (s : TopState) :
    secondFlowXVar₁Deriv c₀ s =
      Complex.I * xiVar₁ c₀ s *
        ((s.ω₃ : ℂ) * xVar₂ s + (c₀ : ℂ) * (s.γ₃ : ℂ)) / (2 * (c₀ : ℂ)) := by
  unfold secondFlowXVar₁Deriv; rfl

/-- Right-hand side `-i ξ₂ (ω₃ x₁ + c₀ γ₃) / (2 c₀)` of the second-flow differential equation
for `x₂ = ω₁ - i ω₂`. -/
def secondFlowXVar₂Deriv (c₀ : ℝ) (s : TopState) : ℂ :=
  -Complex.I * xiVar₂ c₀ s * ((s.ω₃ : ℂ) * xVar₁ s + (c₀ : ℂ) * (s.γ₃ : ℂ)) / (2 * (c₀ : ℂ))

/-- Pointwise evaluation of `secondFlowXVar₂Deriv`. -/
@[simp]
theorem secondFlowXVar₂Deriv_apply (c₀ : ℝ) (s : TopState) :
    secondFlowXVar₂Deriv c₀ s =
      -Complex.I * xiVar₂ c₀ s *
        ((s.ω₃ : ℂ) * xVar₁ s + (c₀ : ℂ) * (s.γ₃ : ℂ)) / (2 * (c₀ : ℂ)) := by
  unfold secondFlowXVar₂Deriv; rfl

/-- Second-flow differential equation for `x₁ = ω₁ + i ω₂` when `c₀ ≠ 0`:
`∂x₁/∂r = i ξ₁ (ω₃ x₂ + c₀ γ₃) / (2 c₀)`. -/
theorem hasDerivAt_xVar₁_secondFlow {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {s : ℝ → TopState} {r : ℝ}
    (hs : IsSecondFlowAt c₀ s r) :
    HasDerivAt (fun ρ ↦ xVar₁ (s ρ)) (secondFlowXVar₁Deriv c₀ (s r)) r := by
  have hc₀C : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀
  rcases (isSecondFlowAt_iff c₀ s r).mp hs with ⟨hω₁, hω₂, _, _, _, _⟩
  have hd : HasDerivAt (fun ρ ↦ xVar₁ (s ρ))
      ((((secondFlowRhs c₀ (s r)).ω₁ : ℝ) : ℂ) +
        Complex.I * (((secondFlowRhs c₀ (s r)).ω₂ : ℝ) : ℂ)) r := by
    convert hω₁.ofReal_comp.add (hω₂.ofReal_comp.const_mul Complex.I) using 1
    · ext ρ; simp only [xVar₁_apply, Pi.add_apply]
    · simp only [secondFlowRhs_ω₁, secondFlowRhs_ω₂]
  convert hd using 1
  simp only [secondFlowXVar₁Deriv_apply, secondFlowRhs_ω₁, secondFlowRhs_ω₂, xiVar₁_apply,
    xVar₁_apply, xVar₂_apply, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I * Complex.I ^ 2 := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; ring
  field_simp
  ring_nf
  rw [hI4, hI3, Complex.I_sq]
  ring

/-- Second-flow differential equation for `x₂ = ω₁ - i ω₂` when `c₀ ≠ 0`:
`∂x₂/∂r = -i ξ₂ (ω₃ x₁ + c₀ γ₃) / (2 c₀)`. -/
theorem hasDerivAt_xVar₂_secondFlow {c₀ : ℝ} (hc₀ : c₀ ≠ 0) {s : ℝ → TopState} {r : ℝ}
    (hs : IsSecondFlowAt c₀ s r) :
    HasDerivAt (fun ρ ↦ xVar₂ (s ρ)) (secondFlowXVar₂Deriv c₀ (s r)) r := by
  have hc₀C : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀
  rcases (isSecondFlowAt_iff c₀ s r).mp hs with ⟨hω₁, hω₂, _, _, _, _⟩
  have hd : HasDerivAt (fun ρ ↦ xVar₂ (s ρ))
      ((((secondFlowRhs c₀ (s r)).ω₁ : ℝ) : ℂ) -
        Complex.I * (((secondFlowRhs c₀ (s r)).ω₂ : ℝ) : ℂ)) r := by
    convert hω₁.ofReal_comp.sub (hω₂.ofReal_comp.const_mul Complex.I) using 1
    · ext ρ; simp only [xVar₂_apply, Pi.sub_apply]
    · simp only [secondFlowRhs_ω₁, secondFlowRhs_ω₂]
  convert hd using 1
  simp only [secondFlowXVar₂Deriv_apply, secondFlowRhs_ω₁, secondFlowRhs_ω₂, xiVar₂_apply,
    xVar₁_apply, xVar₂_apply, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I * Complex.I ^ 2 := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; ring
  field_simp
  ring_nf
  rw [hI4, hI3, Complex.I_sq]
  ring

/-- Partial derivative `∂R₁(x₁, x₂)/∂x₁` of `polyR₁`. -/
private def polyR₁Partial₁ (p : KowalevskiParams) (x₁ x₂ : ℂ) : ℂ :=
  -12 * (p.ℓ₁ : ℂ) * x₁ * x₂ ^ 2 -
    4 * (p.ℓ : ℂ) * (p.c₀ : ℂ) * (2 * x₁ * x₂ + x₂ ^ 2) -
    2 * ((p.c₀ : ℂ) ^ 2 - (p.k : ℂ) ^ 2) * (x₁ + x₂)

/-- Partial derivative `∂R₁(x₁, x₂)/∂x₂` of `polyR₁`. -/
private def polyR₁Partial₂ (p : KowalevskiParams) (x₁ x₂ : ℂ) : ℂ :=
  -12 * (p.ℓ₁ : ℂ) * x₁ ^ 2 * x₂ -
    4 * (p.ℓ : ℂ) * (p.c₀ : ℂ) * (x₁ ^ 2 + 2 * x₁ * x₂) -
    2 * ((p.c₀ : ℂ) ^ 2 - (p.k : ℂ) ^ 2) * (x₁ + x₂)

/-- Chain rule for `wp22 p (x₁ τ) (x₂ τ)`. -/
theorem hasDerivAt_wp22 (p : KowalevskiParams) {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ : ℂ} {r : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ r) (hx₂ : HasDerivAt x₂ dx₂ r) (hxne : x₁ r ≠ x₂ r) :
    HasDerivAt (fun ρ ↦ wp22 p (x₁ ρ) (x₂ ρ))
      (((polyR₂Partial₁ p (x₁ r) (x₂ r) * (x₁ r - x₂ r) -
          2 * polyR₂ p (x₁ r) (x₂ r)) * dx₁ +
        (polyR₂Partial₂ p (x₁ r) (x₂ r) * (x₁ r - x₂ r) +
          2 * polyR₂ p (x₁ r) (x₂ r)) * dx₂) / (x₁ r - x₂ r) ^ 3) r := by
  have hsub : x₁ r - x₂ r ≠ 0 := sub_ne_zero.mpr hxne
  have hR₂ : HasDerivAt (fun ρ ↦ polyR₂ p (x₁ ρ) (x₂ ρ))
      (polyR₂Partial₁ p (x₁ r) (x₂ r) * dx₁ + polyR₂Partial₂ p (x₁ r) (x₂ r) * dx₂) r := by
    simp only [polyR₂_apply, polyR₂Partial₁_apply, polyR₂Partial₂_apply]
    convert ((((((hx₁.pow 2).neg.mul (hx₂.pow 2)).add
      ((hx₁.const_mul (6 * (p.ℓ₁ : ℂ))).mul hx₂)).add
      ((hx₁.add hx₂).const_mul (2 * (p.ℓ : ℂ) * (p.c₀ : ℂ)))).add_const
      ((p.c₀ : ℂ) ^ 2)).sub_const ((p.k : ℂ) ^ 2)) using 1
    simp only [Pi.pow_apply, Pi.neg_apply]
    norm_num
    ring
  have hquot := hR₂.div ((hx₁.sub hx₂).pow 2) (pow_ne_zero 2 hsub)
  convert hquot using 1
  · ext ρ
    simp only [wp22_apply, Pi.div_apply, Pi.pow_apply, Pi.sub_apply]
  · simp only [Pi.pow_apply, Pi.sub_apply]
    field_simp
    ring

/-- Chain rule for `wp21 p (x₁ τ) (x₂ τ)`. -/
theorem hasDerivAt_wp21 (p : KowalevskiParams) {x₁ x₂ : ℝ → ℂ} {dx₁ dx₂ : ℂ} {t : ℝ}
    (hx₁ : HasDerivAt x₁ dx₁ t) (hx₂ : HasDerivAt x₂ dx₂ t) (hxne : x₁ t ≠ x₂ t) :
    HasDerivAt (fun τ ↦ wp21 p (x₁ τ) (x₂ τ))
      (((((-12 * (p.ℓ₁ : ℂ) * x₁ t * (x₂ t) ^ 2 -
            4 * (p.ℓ : ℂ) * (p.c₀ : ℂ) * (2 * x₁ t * x₂ t + (x₂ t) ^ 2) -
            2 * ((p.c₀ : ℂ) ^ 2 - (p.k : ℂ) ^ 2) * (x₁ t + x₂ t)) * (x₁ t - x₂ t) -
          2 * polyR₁ p (x₁ t) (x₂ t)) * dx₁ +
        ((-12 * (p.ℓ₁ : ℂ) * (x₁ t) ^ 2 * x₂ t -
            4 * (p.ℓ : ℂ) * (p.c₀ : ℂ) * ((x₁ t) ^ 2 + 2 * x₁ t * x₂ t) -
            2 * ((p.c₀ : ℂ) ^ 2 - (p.k : ℂ) ^ 2) * (x₁ t + x₂ t)) * (x₁ t - x₂ t) +
          2 * polyR₁ p (x₁ t) (x₂ t)) * dx₂) / (4 * (x₁ t - x₂ t) ^ 3))) t := by
  have hsub : x₁ t - x₂ t ≠ 0 := sub_ne_zero.mpr hxne
  have hden0 : 4 * (x₁ t - x₂ t) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hsub)
  have hA : HasDerivAt (fun τ ↦ polyA p (x₁ τ) (x₂ τ))
      (-2 * (x₁ t + x₂ t) * (dx₁ + dx₂)) t := by
    simp only [polyA_apply]
    convert ((((hx₁.add hx₂).pow 2).neg).const_add (6 * (p.ℓ₁ : ℂ))) using 1
    simp only [Pi.add_apply]
    norm_num
  have hB : HasDerivAt (fun τ ↦ polyB p (x₁ τ) (x₂ τ))
      ((dx₁ * x₂ t + x₁ t * dx₂) * (x₁ t + x₂ t) + x₁ t * x₂ t * (dx₁ + dx₂)) t := by
    simp only [polyB_apply]
    convert (((hx₁.mul hx₂).mul (hx₁.add hx₂)).const_add
      (2 * (p.ℓ : ℂ) * (p.c₀ : ℂ))) using 1
  have hC : HasDerivAt (fun τ ↦ polyC p (x₁ τ) (x₂ τ))
      (-(2 * x₁ t * dx₁ * (x₂ t) ^ 2 + (x₁ t) ^ 2 * (2 * x₂ t * dx₂))) t := by
    simp only [polyC_apply]
    convert ((((hx₁.pow 2).mul (hx₂.pow 2)).neg).const_add
      ((p.c₀ : ℂ) ^ 2 - (p.k : ℂ) ^ 2)) using 1
    simp only [Pi.pow_apply]
    norm_num
  have hR₁ : HasDerivAt (fun τ ↦ polyR₁ p (x₁ τ) (x₂ τ))
      (polyR₁Partial₁ p (x₁ t) (x₂ t) * dx₁ + polyR₁Partial₂ p (x₁ t) (x₂ t) * dx₂) t := by
    convert (hA.mul hC).sub (hB.pow 2) using 1
    · ext τ; exact polyR₁_apply p (x₁ τ) (x₂ τ)
    · unfold polyR₁Partial₁ polyR₁Partial₂
      simp only [polyA_apply, polyB_apply, polyC_apply]
      norm_num; ring
  have hquot := hR₁.div (((hx₁.sub hx₂).pow 2).const_mul 4) hden0
  convert hquot using 1
  · ext τ
    simp only [wp21_apply, Pi.div_apply, Pi.pow_apply, Pi.sub_apply]
  · unfold polyR₁Partial₁ polyR₁Partial₂
    simp only [Pi.pow_apply, Pi.sub_apply]
    field_simp
    ring

/-- Hyperelliptic PDE integrability identity `(c₀ / 2) ∂_r ℘₂₂ = ∂_t ℘₂₁` along any two-time
solution `(r, t) ↦ s r t` of the first and second flows on the conserved level set `p` with
`p.c₀ ≠ 0` and `x₁ ≠ x₂`. -/
theorem wp22_wp21_integrability {p : KowalevskiParams} (hc₀ : p.c₀ ≠ 0) {s : ℝ → ℝ → TopState}
    {r t : ℝ} (ht : IsFirstFlowAt p.c₀ (s r) t) (hr : IsSecondFlowAt p.c₀ (fun ρ ↦ s ρ t) r)
    (hs : HasConservedIntegrals p (s r t)) (hx : xVar₁ (s r t) ≠ xVar₂ (s r t))
    {dwp22_dr dwp21_dt : ℂ}
    (hwp22 : HasDerivAt (fun ρ ↦ wp22 p (xVar₁ (s ρ t)) (xVar₂ (s ρ t))) dwp22_dr r)
    (hwp21 : HasDerivAt (fun τ ↦ wp21 p (xVar₁ (s r τ)) (xVar₂ (s r τ))) dwp21_dt t) :
    ((p.c₀ : ℂ) / 2) * dwp22_dr = dwp21_dt := by
  have hc₀C : (p.c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀
  have hsub : xVar₁ (s r t) - xVar₂ (s r t) ≠ 0 := sub_ne_zero.mpr hx
  have hx₁_t := hasDerivAt_xVar₁ ht
  have hx₂_t := hasDerivAt_xVar₂ ht
  have hx₁_r := hasDerivAt_xVar₁_secondFlow hc₀ hr
  have hx₂_r := hasDerivAt_xVar₂_secondFlow hc₀ hr
  have heq22 := hwp22.unique (hasDerivAt_wp22 p hx₁_r hx₂_r hx)
  have heq21 := hwp21.unique (hasDerivAt_wp21 p hx₁_t hx₂_t hx)
  have hxi₁ := neg_four_dx₁_sq hc₀ hs
  have hxi₂ := neg_four_dx₂_sq hc₀ hs
  have hcross := four_dx₁_mul_dx₂ hc₀ hs
  rw [heq22, heq21]
  let x₁ := xVar₁ (s r t)
  let x₂ := xVar₂ (s r t)
  let dx₁ := -Complex.I * (((s r t).ω₃ : ℂ) * x₁ + (p.c₀ : ℂ) * ((s r t).γ₃ : ℂ)) / 2
  let dx₂ := Complex.I * (((s r t).ω₃ : ℂ) * x₂ + (p.c₀ : ℂ) * ((s r t).γ₃ : ℂ)) / 2
  have hdx₁_r :
      secondFlowXVar₁Deriv p.c₀ (s r t) = (xiVar₁ p.c₀ (s r t) / (p.c₀ : ℂ)) * dx₂ := by
    simp only [secondFlowXVar₁Deriv_apply, dx₂, x₂]; ring
  have hdx₂_r :
      secondFlowXVar₂Deriv p.c₀ (s r t) = (xiVar₂ p.c₀ (s r t) / (p.c₀ : ℂ)) * dx₁ := by
    simp only [secondFlowXVar₂Deriv_apply, dx₁, x₁]; ring
  change ((p.c₀ : ℂ) / 2) *
      (((polyR₂Partial₁ p x₁ x₂ * (x₁ - x₂) - 2 * polyR₂ p x₁ x₂) *
          secondFlowXVar₁Deriv p.c₀ (s r t) +
        (polyR₂Partial₂ p x₁ x₂ * (x₁ - x₂) + 2 * polyR₂ p x₁ x₂) *
          secondFlowXVar₂Deriv p.c₀ (s r t)) / (x₁ - x₂) ^ 3) =
      ((((-12 * (p.ℓ₁ : ℂ) * x₁ * x₂ ^ 2 -
            4 * (p.ℓ : ℂ) * (p.c₀ : ℂ) * (2 * x₁ * x₂ + x₂ ^ 2) -
            2 * ((p.c₀ : ℂ) ^ 2 - (p.k : ℂ) ^ 2) * (x₁ + x₂)) * (x₁ - x₂) -
          2 * polyR₁ p x₁ x₂) * dx₁ +
        ((-12 * (p.ℓ₁ : ℂ) * x₁ ^ 2 * x₂ -
            4 * (p.ℓ : ℂ) * (p.c₀ : ℂ) * (x₁ ^ 2 + 2 * x₁ * x₂) -
            2 * ((p.c₀ : ℂ) ^ 2 - (p.k : ℂ) ^ 2) * (x₁ + x₂)) * (x₁ - x₂) +
          2 * polyR₁ p x₁ x₂) * dx₂) / (4 * (x₁ - x₂) ^ 3))
  rw [hdx₁_r, hdx₂_r]
  have hxi₁' : -4 * dx₁ ^ 2 = polyR p x₁ + (x₁ - x₂) ^ 2 * xiVar₁ p.c₀ (s r t) := hxi₁
  have hxi₂' : -4 * dx₂ ^ 2 = polyR p x₂ + (x₁ - x₂) ^ 2 * xiVar₂ p.c₀ (s r t) := hxi₂
  have hcross' : 4 * dx₁ * dx₂ = polyR₂ p x₁ x₂ := hcross
  have hpde₁ :
      2 * ((polyR₂Partial₁ p x₁ x₂ * (x₁ - x₂) - 2 * polyR₂ p x₁ x₂) * polyR₂ p x₁ x₂ +
        (polyR₂Partial₂ p x₁ x₂ * (x₁ - x₂) + 2 * polyR₂ p x₁ x₂) * polyR p x₂) +
      (x₁ - x₂) ^ 2 *
        ((-12 * (p.ℓ₁ : ℂ) * x₁ * x₂ ^ 2 -
            4 * (p.ℓ : ℂ) * (p.c₀ : ℂ) * (2 * x₁ * x₂ + x₂ ^ 2) -
            2 * ((p.c₀ : ℂ) ^ 2 - (p.k : ℂ) ^ 2) * (x₁ + x₂)) * (x₁ - x₂) -
          2 * polyR₁ p x₁ x₂) = 0 := by
    simp only [polyR_apply, polyR₂_apply, polyR₁_expand,
      polyR₂Partial₁_apply, polyR₂Partial₂_apply]
    ring
  have hpde₂ :
      2 * ((polyR₂Partial₂ p x₁ x₂ * (x₁ - x₂) + 2 * polyR₂ p x₁ x₂) * polyR₂ p x₁ x₂ +
        (polyR₂Partial₁ p x₁ x₂ * (x₁ - x₂) - 2 * polyR₂ p x₁ x₂) * polyR p x₁) +
      (x₁ - x₂) ^ 2 *
        ((-12 * (p.ℓ₁ : ℂ) * x₁ ^ 2 * x₂ -
            4 * (p.ℓ : ℂ) * (p.c₀ : ℂ) * (x₁ ^ 2 + 2 * x₁ * x₂) -
            2 * ((p.c₀ : ℂ) ^ 2 - (p.k : ℂ) ^ 2) * (x₁ + x₂)) * (x₁ - x₂) +
          2 * polyR₁ p x₁ x₂) = 0 := by
    simp only [polyR_apply, polyR₂_apply, polyR₁_expand,
      polyR₂Partial₁_apply, polyR₂Partial₂_apply]
    ring
  have hlhs_simp :
      ((p.c₀ : ℂ) / 2) *
        (((polyR₂Partial₁ p x₁ x₂ * (x₁ - x₂) - 2 * polyR₂ p x₁ x₂) *
            ((xiVar₁ p.c₀ (s r t) / (p.c₀ : ℂ)) * dx₂) +
          (polyR₂Partial₂ p x₁ x₂ * (x₁ - x₂) + 2 * polyR₂ p x₁ x₂) *
            ((xiVar₂ p.c₀ (s r t) / (p.c₀ : ℂ)) * dx₁)) / (x₁ - x₂) ^ 3) =
      (2 * ((polyR₂Partial₁ p x₁ x₂ * (x₁ - x₂) - 2 * polyR₂ p x₁ x₂) *
          (x₁ - x₂) ^ 2 * xiVar₁ p.c₀ (s r t) * dx₂ +
        (polyR₂Partial₂ p x₁ x₂ * (x₁ - x₂) + 2 * polyR₂ p x₁ x₂) *
          (x₁ - x₂) ^ 2 * xiVar₂ p.c₀ (s r t) * dx₁)) /
        (4 * (x₁ - x₂) ^ 5) := by
    have hsub' : x₁ - x₂ ≠ 0 := hsub
    field_simp
    ring
  have hrhs_simp :
      ((((-12 * (p.ℓ₁ : ℂ) * x₁ * x₂ ^ 2 -
            4 * (p.ℓ : ℂ) * (p.c₀ : ℂ) * (2 * x₁ * x₂ + x₂ ^ 2) -
            2 * ((p.c₀ : ℂ) ^ 2 - (p.k : ℂ) ^ 2) * (x₁ + x₂)) * (x₁ - x₂) -
          2 * polyR₁ p x₁ x₂) * dx₁ +
        ((-12 * (p.ℓ₁ : ℂ) * x₁ ^ 2 * x₂ -
            4 * (p.ℓ : ℂ) * (p.c₀ : ℂ) * (x₁ ^ 2 + 2 * x₁ * x₂) -
            2 * ((p.c₀ : ℂ) ^ 2 - (p.k : ℂ) ^ 2) * (x₁ + x₂)) * (x₁ - x₂) +
          2 * polyR₁ p x₁ x₂) * dx₂) / (4 * (x₁ - x₂) ^ 3)) =
      ((x₁ - x₂) ^ 2 *
        (((-12 * (p.ℓ₁ : ℂ) * x₁ * x₂ ^ 2 -
            4 * (p.ℓ : ℂ) * (p.c₀ : ℂ) * (2 * x₁ * x₂ + x₂ ^ 2) -
            2 * ((p.c₀ : ℂ) ^ 2 - (p.k : ℂ) ^ 2) * (x₁ + x₂)) * (x₁ - x₂) -
          2 * polyR₁ p x₁ x₂) * dx₁ +
        ((-12 * (p.ℓ₁ : ℂ) * x₁ ^ 2 * x₂ -
            4 * (p.ℓ : ℂ) * (p.c₀ : ℂ) * (x₁ ^ 2 + 2 * x₁ * x₂) -
            2 * ((p.c₀ : ℂ) ^ 2 - (p.k : ℂ) ^ 2) * (x₁ + x₂)) * (x₁ - x₂) +
          2 * polyR₁ p x₁ x₂) * dx₂)) / (4 * (x₁ - x₂) ^ 5) := by
    have hsub' : x₁ - x₂ ≠ 0 := hsub
    field_simp
  rw [hlhs_simp, hrhs_simp]
  congr 1
  linear_combination
    -2 * ((polyR₂Partial₁ p x₁ x₂ * (x₁ - x₂) - 2 * polyR₂ p x₁ x₂) * dx₂) * hxi₁' -
    2 * ((polyR₂Partial₂ p x₁ x₂ * (x₁ - x₂) + 2 * polyR₂ p x₁ x₂) * dx₁) * hxi₂' -
    2 * (((polyR₂Partial₁ p x₁ x₂ * (x₁ - x₂) - 2 * polyR₂ p x₁ x₂) * dx₁ +
      (polyR₂Partial₂ p x₁ x₂ * (x₁ - x₂) + 2 * polyR₂ p x₁ x₂) * dx₂)) * hcross' -
    dx₁ * hpde₁ - dx₂ * hpde₂

/-- Equivalent Kowalevski-variable form `(c₀ / 2) ∂_r (s₁ + s₂) = -∂_t (s₁ s₂)` of the
hyperelliptic PDE integrability relation. -/
theorem kowalevskiVar_sum_mul_integrability {p : KowalevskiParams} (hc₀ : p.c₀ ≠ 0)
    {s : ℝ → ℝ → TopState} {r₁ r₂ : ℝ → ℝ → ℂ} {r t : ℝ}
    {ds₁_dr ds₂_dr ds₁_dt ds₂_dt : ℂ}
    (ht : IsFirstFlowAt p.c₀ (s r) t) (hr : IsSecondFlowAt p.c₀ (fun ρ ↦ s ρ t) r)
    (hs : HasConservedIntegrals p (s r t)) (hx : xVar₁ (s r t) ≠ xVar₂ (s r t))
    (hx_t : ∀ τ, xVar₁ (s r τ) ≠ xVar₂ (s r τ))
    (hr₁_t : ∀ τ, (r₁ r τ) ^ 2 = polyR p (xVar₁ (s r τ)))
    (hr₂_t : ∀ τ, (r₂ r τ) ^ 2 = polyR p (xVar₂ (s r τ)))
    (hs₁_r : HasDerivAt
      (fun ρ ↦ kowalevskiVar₁ p (xVar₁ (s ρ t)) (xVar₂ (s ρ t)) (r₁ ρ t) (r₂ ρ t)) ds₁_dr r)
    (hs₂_r : HasDerivAt
      (fun ρ ↦ kowalevskiVar₂ p (xVar₁ (s ρ t)) (xVar₂ (s ρ t)) (r₁ ρ t) (r₂ ρ t)) ds₂_dr r)
    (hs₁_t : HasDerivAt
      (fun τ ↦ kowalevskiVar₁ p (xVar₁ (s r τ)) (xVar₂ (s r τ)) (r₁ r τ) (r₂ r τ)) ds₁_dt t)
    (hs₂_t : HasDerivAt
      (fun τ ↦ kowalevskiVar₂ p (xVar₁ (s r τ)) (xVar₂ (s r τ)) (r₁ r τ) (r₂ r τ)) ds₂_dt t) :
    let s₁ := kowalevskiVar₁ p (xVar₁ (s r t)) (xVar₂ (s r t)) (r₁ r t) (r₂ r t)
    let s₂ := kowalevskiVar₂ p (xVar₁ (s r t)) (xVar₂ (s r t)) (r₁ r t) (r₂ r t)
    ((p.c₀ : ℂ) / 2) * (ds₁_dr + ds₂_dr) = -(ds₁_dt * s₂ + s₁ * ds₂_dt) := by
  intro s₁ s₂
  have hwp22 : HasDerivAt (fun ρ ↦ wp22 p (xVar₁ (s ρ t)) (xVar₂ (s ρ t))) (ds₁_dr + ds₂_dr) r := by
    convert hs₁_r.add hs₂_r using 1
    ext ρ
    exact wp22_eq_sum p (xVar₁ (s ρ t)) (xVar₂ (s ρ t)) (r₁ ρ t) (r₂ ρ t)
  have hwp21 : HasDerivAt (fun τ ↦ wp21 p (xVar₁ (s r τ)) (xVar₂ (s r τ)))
      (-(ds₁_dt * s₂ + s₁ * ds₂_dt)) t := by
    convert (hs₁_t.mul hs₂_t).neg using 1
    ext τ
    exact wp21_eq_neg_mul p (hx_t τ) (hr₁_t τ) (hr₂_t τ)
  exact wp22_wp21_integrability hc₀ ht hr hs hx hwp22 hwp21

/-! ### 4. Full Genus-Two Jacobi Inversion Problem -/

/-- General genus-two Jacobi inversion equivalence: for `X₁ ≠ X₂`, `Y₁ ≠ 0`, `Y₂ ≠ 0`, the
differential relation `du₁ = dX₁ / Y₁ + dX₂ / Y₂`, `du₂ = X₁ dX₁ / Y₁ + X₂ dX₂ / Y₂` holds if
and only if `dX₁ = (-X₂ Y₁ du₁ + Y₁ du₂) / (X₁ - X₂)` and
`dX₂ = (X₁ Y₂ du₁ - Y₂ du₂) / (X₁ - X₂)` (giving `∂X₁/∂u₂ = Y₁/(X₁ - X₂)`,
`∂X₂/∂u₂ = -Y₂/(X₁ - X₂)`, `∂X₁/∂u₁ = -X₂ Y₁/(X₁ - X₂)`, and `∂X₂/∂u₁ = X₁ Y₂/(X₁ - X₂)`). -/
theorem general_jacobi_inversion_equiv {X₁ X₂ Y₁ Y₂ dX₁ dX₂ du₁ du₂ : ℂ}
    (hX : X₁ ≠ X₂) (hY₁ : Y₁ ≠ 0) (hY₂ : Y₂ ≠ 0) :
    (du₁ = dX₁ / Y₁ + dX₂ / Y₂ ∧ du₂ = X₁ * dX₁ / Y₁ + X₂ * dX₂ / Y₂) ↔
      (dX₁ = -X₂ * Y₁ / (X₁ - X₂) * du₁ + Y₁ / (X₁ - X₂) * du₂ ∧
        dX₂ = X₁ * Y₂ / (X₁ - X₂) * du₁ - Y₂ / (X₁ - X₂) * du₂) := by
  have hsub : X₁ - X₂ ≠ 0 := sub_ne_zero.mpr hX
  constructor
  · rintro ⟨hu₁, hu₂⟩
    refine ⟨?_, ?_⟩
    · rw [hu₁, hu₂]
      field_simp
      ring
    · rw [hu₁, hu₂]
      field_simp
      ring
  · rintro ⟨hx₁, hx₂⟩
    refine ⟨?_, ?_⟩
    · rw [hx₁, hx₂]
      field_simp
      ring
    · rw [hx₁, hx₂]
      field_simp
      ring

/-- Second-flow cross-product velocity identity
`(∂x₁/∂r)(∂x₂/∂r) = (k² / (4 c₀²)) R(x₁, x₂)` along the conserved level set `p` when
`p.c₀ ≠ 0`. -/
theorem secondFlow_dx₁_mul_dx₂ {p : KowalevskiParams} (hc₀ : p.c₀ ≠ 0) {s : TopState}
    (hs : HasConservedIntegrals p s) :
    secondFlowXVar₁Deriv p.c₀ s * secondFlowXVar₂Deriv p.c₀ s =
      ((p.k : ℂ) ^ 2 / (4 * (p.c₀ : ℂ) ^ 2)) * polyR₂ p (xVar₁ s) (xVar₂ s) := by
  have hc₀C : (p.c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀
  rcases (hasConservedIntegrals_iff p s).mp hs with ⟨_, _, _, hk⟩
  have hxi := xiVar₁_mul_xiVar₂ hc₀ s hk
  have hcross := four_dx₁_mul_dx₂ hc₀ hs
  simp only [secondFlowXVar₁Deriv_apply, secondFlowXVar₂Deriv_apply]
  calc
    (Complex.I * xiVar₁ p.c₀ s * ((s.ω₃ : ℂ) * xVar₂ s + (p.c₀ : ℂ) * (s.γ₃ : ℂ)) /
        (2 * (p.c₀ : ℂ))) *
      (-Complex.I * xiVar₂ p.c₀ s * ((s.ω₃ : ℂ) * xVar₁ s + (p.c₀ : ℂ) * (s.γ₃ : ℂ)) /
        (2 * (p.c₀ : ℂ)))
      = ((xiVar₁ p.c₀ s * xiVar₂ p.c₀ s) / (4 * (p.c₀ : ℂ) ^ 2)) *
          (4 * (-Complex.I * ((s.ω₃ : ℂ) * xVar₁ s + (p.c₀ : ℂ) * (s.γ₃ : ℂ)) / 2) *
            (Complex.I * ((s.ω₃ : ℂ) * xVar₂ s + (p.c₀ : ℂ) * (s.γ₃ : ℂ)) / 2)) := by
          field_simp
    _ = ((p.k : ℂ) ^ 2 / (4 * (p.c₀ : ℂ) ^ 2)) * polyR₂ p (xVar₁ s) (xVar₂ s) := by
          rw [hxi, hcross]

/-- Second-flow sum-of-squares velocity identity
`(∂x₁/∂r)² / R(x₁) + (∂x₂/∂r)² / R(x₂) = -(1 / (4 c₀²)) R₁(x₁, x₂)² / (R(x₁) R(x₂)) +
(k² / (2 c₀²)) (R(x₁, x₂)² + (x₁ - x₂)² R₁(x₁, x₂) / 2) / (R(x₁) R(x₂))`. -/
theorem secondFlow_dx₁_sq_div_plus_dx₂_sq_div {p : KowalevskiParams} (hc₀ : p.c₀ ≠ 0)
    {s : TopState} (hs : HasConservedIntegrals p s)
    (hR₁ : polyR p (xVar₁ s) ≠ 0) (hR₂ : polyR p (xVar₂ s) ≠ 0) :
    let x₁ := xVar₁ s
    let x₂ := xVar₂ s
    secondFlowXVar₁Deriv p.c₀ s ^ 2 / polyR p x₁ +
      secondFlowXVar₂Deriv p.c₀ s ^ 2 / polyR p x₂ =
      -(1 / (4 * (p.c₀ : ℂ) ^ 2)) * (polyR₁ p x₁ x₂) ^ 2 / (polyR p x₁ * polyR p x₂) +
      ((p.k : ℂ) ^ 2 / (2 * (p.c₀ : ℂ) ^ 2)) *
        ((polyR₂ p x₁ x₂) ^ 2 + (x₁ - x₂) ^ 2 * polyR₁ p x₁ x₂ / 2) /
          (polyR p x₁ * polyR p x₂) := by
  intro x₁ x₂
  have hc₀C : (p.c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀
  rcases (hasConservedIntegrals_iff p s).mp hs with ⟨_, _, _, hk⟩
  have hxi := xiVar₁_mul_xiVar₂ hc₀ s hk
  have hdx₁ := neg_four_dx₁_sq hc₀ hs
  have hdx₂ := neg_four_dx₂_sq hc₀ hs
  have hfund := fundamental_xi_rel_of_conserved hc₀ hs
  have hsyz := polyR_mul_polyR_sub_sq p x₁ x₂
  have hnum₁ : 4 * (p.c₀ : ℂ) ^ 2 * secondFlowXVar₁Deriv p.c₀ s ^ 2 =
      -(xiVar₁ p.c₀ s) ^ 2 * (polyR p x₂ + (x₁ - x₂) ^ 2 * xiVar₂ p.c₀ s) := by
    have hrew : 4 * (p.c₀ : ℂ) ^ 2 * secondFlowXVar₁Deriv p.c₀ s ^ 2 =
        (xiVar₁ p.c₀ s) ^ 2 *
          (-(-4 * (Complex.I * ((s.ω₃ : ℂ) * x₂ + (p.c₀ : ℂ) * (s.γ₃ : ℂ)) / 2) ^ 2)) := by
      simp only [secondFlowXVar₁Deriv_apply, x₂]
      field_simp
    rw [hrew]; dsimp only [x₁, x₂] at hrew ⊢; rw [hdx₂]; ring
  have hnum₂ : 4 * (p.c₀ : ℂ) ^ 2 * secondFlowXVar₂Deriv p.c₀ s ^ 2 =
      -(xiVar₂ p.c₀ s) ^ 2 * (polyR p x₁ + (x₁ - x₂) ^ 2 * xiVar₁ p.c₀ s) := by
    have hrew : 4 * (p.c₀ : ℂ) ^ 2 * secondFlowXVar₂Deriv p.c₀ s ^ 2 =
        (xiVar₂ p.c₀ s) ^ 2 *
          (-(-4 * (-Complex.I * ((s.ω₃ : ℂ) * x₁ + (p.c₀ : ℂ) * (s.γ₃ : ℂ)) / 2) ^ 2)) := by
      simp only [secondFlowXVar₂Deriv_apply, x₁]
      field_simp
    rw [hrew]; dsimp only [x₁, x₂] at hrew ⊢; rw [hdx₁]; ring
  have hcomb :
      (4 * (p.c₀ : ℂ) ^ 2 * secondFlowXVar₁Deriv p.c₀ s ^ 2) * polyR p x₂ +
      (4 * (p.c₀ : ℂ) ^ 2 * secondFlowXVar₂Deriv p.c₀ s ^ 2) * polyR p x₁ =
      -(polyR₁ p x₁ x₂) ^ 2 +
      2 * (p.k : ℂ) ^ 2 * ((polyR₂ p x₁ x₂) ^ 2 + (x₁ - x₂) ^ 2 * polyR₁ p x₁ x₂ / 2) := by
    rw [hnum₁, hnum₂]
    dsimp only [x₁, x₂] at hsyz ⊢
    linear_combination
      -((xVar₁ s - xVar₂ s) ^ 2 * (xiVar₁ p.c₀ s * polyR p (xVar₂ s) +
          xiVar₂ p.c₀ s * polyR p (xVar₁ s)) -
        2 * polyR p (xVar₁ s) * polyR p (xVar₂ s)) * hxi -
      (polyR p (xVar₂ s) * xiVar₁ p.c₀ s + polyR p (xVar₁ s) * xiVar₂ p.c₀ s -
        polyR₁ p (xVar₁ s) (xVar₂ s)) * hfund +
      2 * (p.k : ℂ) ^ 2 * hsyz
  have hden : 4 * (p.c₀ : ℂ) ^ 2 * polyR p x₁ * polyR p x₂ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc₀C)) hR₁) hR₂
  have hlhs_q :
      secondFlowXVar₁Deriv p.c₀ s ^ 2 / polyR p x₁ +
        secondFlowXVar₂Deriv p.c₀ s ^ 2 / polyR p x₂ =
      ((4 * (p.c₀ : ℂ) ^ 2 * secondFlowXVar₁Deriv p.c₀ s ^ 2) * polyR p x₂ +
        (4 * (p.c₀ : ℂ) ^ 2 * secondFlowXVar₂Deriv p.c₀ s ^ 2) * polyR p x₁) /
        (4 * (p.c₀ : ℂ) ^ 2 * polyR p x₁ * polyR p x₂) := by
    have hR₁' : polyR p x₁ ≠ 0 := hR₁
    have hR₂' : polyR p x₂ ≠ 0 := hR₂
    field_simp
  rw [hlhs_q, hcomb]
  have hR₁' : polyR p x₁ ≠ 0 := hR₁
  have hR₂' : polyR p x₂ ≠ 0 := hR₂
  field_simp
  ring

/-- Auxiliary unified identity for `((∂x₁/∂r)/r₁ + σ (∂x₂/∂r)/r₂)²` (`σ = ±1`) along the second
flow. -/
private theorem secondFlow_combination_sq {p : KowalevskiParams} (hc₀ : p.c₀ ≠ 0) {s : TopState}
    (hs : HasConservedIntegrals p s) (hx : xVar₁ s ≠ xVar₂ s)
    {r₁ r₂ : ℂ} (hr₁ : r₁ ^ 2 = polyR p (xVar₁ s)) (hr₂ : r₂ ^ 2 = polyR p (xVar₂ s))
    (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) (σ : ℂ) (hσ : σ ^ 2 = 1) :
    let x₁ := xVar₁ s
    let x₂ := xVar₂ s
    let s_minus := (polyR₂ p x₁ x₂ - σ * r₁ * r₂) / (2 * (x₁ - x₂) ^ 2)
    let s_plus := (polyR₂ p x₁ x₂ + σ * r₁ * r₂) / (2 * (x₁ - x₂) ^ 2)
    let s₁ := kowalevskiVar₁ p x₁ x₂ r₁ r₂
    let s₂ := kowalevskiVar₂ p x₁ x₂ r₁ r₂
    (secondFlowXVar₁Deriv p.c₀ s / r₁ + σ * (secondFlowXVar₂Deriv p.c₀ s / r₂)) ^ 2 =
      -(4 / (p.c₀ : ℂ) ^ 2) * s_plus ^ 2 * (s_minus ^ 2 - (p.k : ℂ) ^ 2 / 4) / (s₁ - s₂) ^ 2 := by
  intro x₁ x₂ s_minus s_plus s₁ s₂
  have hc₀C : (p.c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀
  have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hR₁0 : polyR p x₁ ≠ 0 := by rw [← hr₁]; exact pow_ne_zero 2 hr₁0
  have hR₂0 : polyR p x₂ ≠ 0 := by rw [← hr₂]; exact pow_ne_zero 2 hr₂0
  have hsum := secondFlow_dx₁_sq_div_plus_dx₂_sq_div hc₀ hs hR₁0 hR₂0
  have hprod := secondFlow_dx₁_mul_dx₂ hc₀ hs
  have hsyz := polyR_mul_polyR_sub_sq p (xVar₁ s) (xVar₂ s)
  have hdiff := kowalevskiVar₂_sub_kowalevskiVar₁ p hx r₁ r₂
  have hsdiff : (s₁ - s₂) ^ 2 = r₁ ^ 2 * r₂ ^ 2 / (x₁ - x₂) ^ 4 := by
    have hneg : (s₁ - s₂) ^ 2 = (s₂ - s₁) ^ 2 := by ring
    rw [hneg]; dsimp only [s₁, s₂, x₁, x₂]; rw [hdiff]; field_simp
  have hlhs :
      (secondFlowXVar₁Deriv p.c₀ s / r₁ + σ * (secondFlowXVar₂Deriv p.c₀ s / r₂)) ^ 2 =
      (secondFlowXVar₁Deriv p.c₀ s ^ 2 / polyR p x₁ +
        secondFlowXVar₂Deriv p.c₀ s ^ 2 / polyR p x₂) +
      2 * σ * (secondFlowXVar₁Deriv p.c₀ s * secondFlowXVar₂Deriv p.c₀ s) / (r₁ * r₂) := by
    have hexp :
        (secondFlowXVar₁Deriv p.c₀ s / r₁ + σ * (secondFlowXVar₂Deriv p.c₀ s / r₂)) ^ 2 =
        secondFlowXVar₁Deriv p.c₀ s ^ 2 / r₁ ^ 2 +
          σ ^ 2 * (secondFlowXVar₂Deriv p.c₀ s ^ 2 / r₂ ^ 2) +
        2 * σ * (secondFlowXVar₁Deriv p.c₀ s * secondFlowXVar₂Deriv p.c₀ s) / (r₁ * r₂) := by
      field_simp
      ring
    rw [hexp, hr₁, hr₂, hσ, one_mul]
  have hpm : s_plus * s_minus =
      -polyR₁ p (xVar₁ s) (xVar₂ s) / (4 * (xVar₁ s - xVar₂ s) ^ 2) := by
    dsimp only [s_plus, s_minus, x₁, x₂]
    have hsub' : xVar₁ s - xVar₂ s ≠ 0 := sub_ne_zero.mpr hx
    field_simp
    have hnum_pm : (polyR₂ p (xVar₁ s) (xVar₂ s) + σ * r₁ * r₂) *
        (polyR₂ p (xVar₁ s) (xVar₂ s) - σ * r₁ * r₂) =
        polyR₂ p (xVar₁ s) (xVar₂ s) ^ 2 - σ ^ 2 * r₁ ^ 2 * r₂ ^ 2 := by ring
    rw [hnum_pm, hσ, hr₁, hr₂]
    linear_combination -4 * hsyz
  have hsp_sq : s_plus ^ 2 =
      (polyR₂ p (xVar₁ s) (xVar₂ s) ^ 2 + r₁ ^ 2 * r₂ ^ 2 +
        2 * σ * polyR₂ p (xVar₁ s) (xVar₂ s) * r₁ * r₂) /
        (4 * (xVar₁ s - xVar₂ s) ^ 4) := by
    dsimp only [s_plus, x₁, x₂]
    rw [div_pow]
    have hden_sq : (2 * (xVar₁ s - xVar₂ s) ^ 2) ^ 2 = 4 * (xVar₁ s - xVar₂ s) ^ 4 := by ring
    rw [hden_sq]
    congr 1
    linear_combination r₁ ^ 2 * r₂ ^ 2 * hσ
  have hrhs_rew :
      -(4 / (p.c₀ : ℂ) ^ 2) * s_plus ^ 2 * (s_minus ^ 2 - (p.k : ℂ) ^ 2 / 4) =
      -(4 / (p.c₀ : ℂ) ^ 2) * ((s_plus * s_minus) ^ 2 - ((p.k : ℂ) ^ 2 / 4) * s_plus ^ 2) := by
    ring
  rw [hlhs, hsdiff, hrhs_rew, hpm, hsp_sq]
  dsimp only [x₁, x₂] at hsum hprod ⊢
  rw [hsum, hprod, ← hr₁, ← hr₂]
  have hsub' : xVar₁ s - xVar₂ s ≠ 0 := sub_ne_zero.mpr hx
  have hsyz' : r₁ ^ 2 * r₂ ^ 2 - (xVar₁ s - xVar₂ s) ^ 2 * polyR₁ p (xVar₁ s) (xVar₂ s) =
      (polyR₂ p (xVar₁ s) (xVar₂ s)) ^ 2 := by
    rw [hr₁, hr₂]; exact hsyz
  have hcomm :
      -(1 / (4 * (p.c₀ : ℂ) ^ 2)) * (polyR₁ p (xVar₁ s) (xVar₂ s)) ^ 2 / (r₁ ^ 2 * r₂ ^ 2) +
        ((p.k : ℂ) ^ 2 / (2 * (p.c₀ : ℂ) ^ 2)) *
          ((polyR₂ p (xVar₁ s) (xVar₂ s)) ^ 2 +
            (xVar₁ s - xVar₂ s) ^ 2 * polyR₁ p (xVar₁ s) (xVar₂ s) / 2) /
          (r₁ ^ 2 * r₂ ^ 2) +
        2 * σ * (((p.k : ℂ) ^ 2 / (4 * (p.c₀ : ℂ) ^ 2)) * polyR₂ p (xVar₁ s) (xVar₂ s)) /
          (r₁ * r₂) =
      (-(polyR₁ p (xVar₁ s) (xVar₂ s)) ^ 2 +
        2 * (p.k : ℂ) ^ 2 * ((polyR₂ p (xVar₁ s) (xVar₂ s)) ^ 2 +
          (xVar₁ s - xVar₂ s) ^ 2 * polyR₁ p (xVar₁ s) (xVar₂ s) / 2) +
        2 * σ * (p.k : ℂ) ^ 2 * polyR₂ p (xVar₁ s) (xVar₂ s) * r₁ * r₂) /
        (4 * (p.c₀ : ℂ) ^ 2 * r₁ ^ 2 * r₂ ^ 2) := by
    field_simp
    ring
  have hrhs_comm :
      -(4 / (p.c₀ : ℂ) ^ 2) *
        ((-polyR₁ p (xVar₁ s) (xVar₂ s) / (4 * (xVar₁ s - xVar₂ s) ^ 2)) ^ 2 -
          ((p.k : ℂ) ^ 2 / 4) *
            ((polyR₂ p (xVar₁ s) (xVar₂ s) ^ 2 + r₁ ^ 2 * r₂ ^ 2 +
                2 * σ * polyR₂ p (xVar₁ s) (xVar₂ s) * r₁ * r₂) /
              (4 * (xVar₁ s - xVar₂ s) ^ 4))) /
        (r₁ ^ 2 * r₂ ^ 2 / (xVar₁ s - xVar₂ s) ^ 4) =
      (-(polyR₁ p (xVar₁ s) (xVar₂ s)) ^ 2 +
        (p.k : ℂ) ^ 2 * (polyR₂ p (xVar₁ s) (xVar₂ s) ^ 2 + r₁ ^ 2 * r₂ ^ 2 +
          2 * σ * polyR₂ p (xVar₁ s) (xVar₂ s) * r₁ * r₂)) /
        (4 * (p.c₀ : ℂ) ^ 2 * r₁ ^ 2 * r₂ ^ 2) := by
    field_simp
    ring
  rw [hcomm, hrhs_comm]
  congr 1
  linear_combination -(p.k : ℂ) ^ 2 * hsyz'

/-- First squared velocity combination along the second flow:
`((∂x₁/∂r)/r₁ + (∂x₂/∂r)/r₂)² = -(4 / c₀²) s₂² (s₁² - k²/4) / (s₁ - s₂)²`. -/
theorem kowalevskiVar_secondFlow_sq_plus {p : KowalevskiParams} (hc₀ : p.c₀ ≠ 0) {s : TopState}
    (hs : HasConservedIntegrals p s) (hx : xVar₁ s ≠ xVar₂ s)
    {r₁ r₂ : ℂ} (hr₁ : r₁ ^ 2 = polyR p (xVar₁ s)) (hr₂ : r₂ ^ 2 = polyR p (xVar₂ s))
    (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) :
    let s₁ := kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂
    let s₂ := kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂
    (secondFlowXVar₁Deriv p.c₀ s / r₁ + secondFlowXVar₂Deriv p.c₀ s / r₂) ^ 2 =
      -(4 / (p.c₀ : ℂ) ^ 2) * s₂ ^ 2 * (s₁ ^ 2 - (p.k : ℂ) ^ 2 / 4) / (s₁ - s₂) ^ 2 := by
  have hcomb := secondFlow_combination_sq hc₀ hs hx hr₁ hr₂ hr₁0 hr₂0 1 (one_pow 2)
  dsimp only at hcomb ⊢
  convert hcomb using 1
  · ring
  · simp only [kowalevskiVar₁_apply, kowalevskiVar₂_apply, one_mul]

/-- Second squared velocity combination along the second flow:
`(-(∂x₁/∂r)/r₁ + (∂x₂/∂r)/r₂)² = -(4 / c₀²) s₁² (s₂² - k²/4) / (s₁ - s₂)²`. -/
theorem kowalevskiVar_secondFlow_sq_minus {p : KowalevskiParams} (hc₀ : p.c₀ ≠ 0) {s : TopState}
    (hs : HasConservedIntegrals p s) (hx : xVar₁ s ≠ xVar₂ s)
    {r₁ r₂ : ℂ} (hr₁ : r₁ ^ 2 = polyR p (xVar₁ s)) (hr₂ : r₂ ^ 2 = polyR p (xVar₂ s))
    (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0) :
    let s₁ := kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂
    let s₂ := kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂
    (-secondFlowXVar₁Deriv p.c₀ s / r₁ + secondFlowXVar₂Deriv p.c₀ s / r₂) ^ 2 =
      -(4 / (p.c₀ : ℂ) ^ 2) * s₁ ^ 2 * (s₂ ^ 2 - (p.k : ℂ) ^ 2 / 4) / (s₁ - s₂) ^ 2 := by
  have hcomb := secondFlow_combination_sq hc₀ hs hx hr₁ hr₂ hr₁0 hr₂0 (-1) neg_one_sq
  have hneg_sq :
      (-secondFlowXVar₁Deriv p.c₀ s / r₁ + secondFlowXVar₂Deriv p.c₀ s / r₂) ^ 2 =
      (secondFlowXVar₁Deriv p.c₀ s / r₁ + -1 * (secondFlowXVar₂Deriv p.c₀ s / r₂)) ^ 2 := by
    ring
  rw [hneg_sq]
  convert hcomb using 1
  simp only [kowalevskiVar₁_apply, kowalevskiVar₂_apply]
  ring_nf

/-- Squared second-flow Jacobi inversion relations for `s₁` and `s₂`:
`(∂s₁/∂r)² / φ(s₁) = -(4 / c₀²) s₂² (s₁² - k²/4) / (s₁ - s₂)²`,
`(∂s₂/∂r)² / φ(s₂) = -(4 / c₀²) s₁² (s₂² - k²/4) / (s₁ - s₂)²`, and equivalently
`(∂s₁/∂r)² / f₅(s₁) = -(4 / c₀²) s₂² / (s₁ - s₂)²` and
`(∂s₂/∂r)² / f₅(s₂) = -(4 / c₀²) s₁² / (s₁ - s₂)²`. -/
theorem kowalevskiVar_secondFlow_jacobi_sq {p : KowalevskiParams} (hc₀ : p.c₀ ≠ 0) {s : TopState}
    (hs : HasConservedIntegrals p s) (hx : xVar₁ s ≠ xVar₂ s)
    {r₁ r₂ : ℂ} (hr₁ : r₁ ^ 2 = polyR p (xVar₁ s)) (hr₂ : r₂ ^ 2 = polyR p (xVar₂ s))
    (hr₁0 : r₁ ≠ 0) (hr₂0 : r₂ ≠ 0)
    (hF₁ : polyF₅ p (kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂) ≠ 0)
    (hF₂ : polyF₅ p (kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) ≠ 0) :
    let s₁ := kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂
    let s₂ := kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂
    let ds₁_dr := kowalevskiVar₁Partial₁ p (xVar₁ s) (xVar₂ s) r₁ r₂ *
      secondFlowXVar₁Deriv p.c₀ s +
      kowalevskiVar₁Partial₂ p (xVar₁ s) (xVar₂ s) r₁ r₂ * secondFlowXVar₂Deriv p.c₀ s
    let ds₂_dr := kowalevskiVar₂Partial₁ p (xVar₁ s) (xVar₂ s) r₁ r₂ *
      secondFlowXVar₁Deriv p.c₀ s +
      kowalevskiVar₂Partial₂ p (xVar₁ s) (xVar₂ s) r₁ r₂ * secondFlowXVar₂Deriv p.c₀ s
    ds₁_dr ^ 2 / polyPhi p s₁ =
      -(4 / (p.c₀ : ℂ) ^ 2) * s₂ ^ 2 * (s₁ ^ 2 - (p.k : ℂ) ^ 2 / 4) / (s₁ - s₂) ^ 2 ∧
    ds₂_dr ^ 2 / polyPhi p s₂ =
      -(4 / (p.c₀ : ℂ) ^ 2) * s₁ ^ 2 * (s₂ ^ 2 - (p.k : ℂ) ^ 2 / 4) / (s₁ - s₂) ^ 2 ∧
    ds₁_dr ^ 2 / polyF₅ p s₁ = -(4 / (p.c₀ : ℂ) ^ 2) * s₂ ^ 2 / (s₁ - s₂) ^ 2 ∧
    ds₂_dr ^ 2 / polyF₅ p s₂ = -(4 / (p.c₀ : ℂ) ^ 2) * s₁ ^ 2 / (s₁ - s₂) ^ 2 := by
  intro s₁ s₂ ds₁_dr ds₂_dr
  have hc₀C : (p.c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀
  have hF₁' : polyPhi p s₁ * (s₁ ^ 2 - (p.k : ℂ) ^ 2 / 4) ≠ 0 := by
    dsimp only [s₁]; rwa [← polyF₅_apply]
  have hF₂' : polyPhi p s₂ * (s₂ ^ 2 - (p.k : ℂ) ^ 2 / 4) ≠ 0 := by
    dsimp only [s₂]; rwa [← polyF₅_apply]
  have hphi₁ : polyPhi p s₁ ≠ 0 := left_ne_zero_of_mul hF₁'
  have hquad₁ : s₁ ^ 2 - (p.k : ℂ) ^ 2 / 4 ≠ 0 := right_ne_zero_of_mul hF₁'
  have hphi₂ : polyPhi p s₂ ≠ 0 := left_ne_zero_of_mul hF₂'
  have hquad₂ : s₂ ^ 2 - (p.k : ℂ) ^ 2 / 4 ≠ 0 := right_ne_zero_of_mul hF₂'
  have hdiff : s₁ - s₂ ≠ 0 := by
    intro h0
    have h21 : s₂ - s₁ = 0 := by linear_combination -h0
    dsimp only [s₁, s₂] at h21
    rw [kowalevskiVar₂_sub_kowalevskiVar₁ p hx r₁ r₂] at h21
    exact div_ne_zero (mul_ne_zero hr₁0 hr₂0) (pow_ne_zero 2 (sub_ne_zero.mpr hx)) h21
  have hds₁_sq : ds₁_dr ^ 2 =
      polyPhi p s₁ * (secondFlowXVar₁Deriv p.c₀ s / r₁ + secondFlowXVar₂Deriv p.c₀ s / r₂) ^ 2 := by
    have hp₁ := kowalevskiVar₁Partial₁_sq p hx hr₁ hr₂ hr₁0
    have hp₂ := kowalevskiVar₁Partial₂_sq p hx hr₁ hr₂ hr₂0
    have hp₁₂ := kowalevskiVar₁Partial₁_mul_partial₂ p hx hr₁ hr₂ hr₁0 hr₂0
    dsimp only [ds₁_dr, s₁]
    calc
      (kowalevskiVar₁Partial₁ p (xVar₁ s) (xVar₂ s) r₁ r₂ * secondFlowXVar₁Deriv p.c₀ s +
          kowalevskiVar₁Partial₂ p (xVar₁ s) (xVar₂ s) r₁ r₂ * secondFlowXVar₂Deriv p.c₀ s) ^ 2
        = (kowalevskiVar₁Partial₁ p (xVar₁ s) (xVar₂ s) r₁ r₂) ^ 2 *
            secondFlowXVar₁Deriv p.c₀ s ^ 2 +
          (kowalevskiVar₁Partial₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) ^ 2 *
            secondFlowXVar₂Deriv p.c₀ s ^ 2 +
          2 * (kowalevskiVar₁Partial₁ p (xVar₁ s) (xVar₂ s) r₁ r₂ *
            kowalevskiVar₁Partial₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) *
            secondFlowXVar₁Deriv p.c₀ s * secondFlowXVar₂Deriv p.c₀ s := by ring
      _ = (polyPhi p (kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂) / r₁ ^ 2) *
            secondFlowXVar₁Deriv p.c₀ s ^ 2 +
          (polyPhi p (kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂) / r₂ ^ 2) *
            secondFlowXVar₂Deriv p.c₀ s ^ 2 +
          2 * (polyPhi p (kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂) / (r₁ * r₂)) *
            secondFlowXVar₁Deriv p.c₀ s * secondFlowXVar₂Deriv p.c₀ s := by
          rw [hp₁, hp₂, hp₁₂, hr₁, hr₂]
      _ = polyPhi p (kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂) *
            (secondFlowXVar₁Deriv p.c₀ s / r₁ + secondFlowXVar₂Deriv p.c₀ s / r₂) ^ 2 := by
          field_simp
          ring
  have hds₂_sq : ds₂_dr ^ 2 =
      polyPhi p s₂ *
        (-secondFlowXVar₁Deriv p.c₀ s / r₁ + secondFlowXVar₂Deriv p.c₀ s / r₂) ^ 2 := by
    have hp₁ := kowalevskiVar₂Partial₁_sq p hx hr₁ hr₂ hr₁0
    have hp₂ := kowalevskiVar₂Partial₂_sq p hx hr₁ hr₂ hr₂0
    have hp₁₂ := kowalevskiVar₂Partial₁_mul_partial₂ p hx hr₁ hr₂ hr₁0 hr₂0
    dsimp only [ds₂_dr, s₂]
    calc
      (kowalevskiVar₂Partial₁ p (xVar₁ s) (xVar₂ s) r₁ r₂ * secondFlowXVar₁Deriv p.c₀ s +
          kowalevskiVar₂Partial₂ p (xVar₁ s) (xVar₂ s) r₁ r₂ * secondFlowXVar₂Deriv p.c₀ s) ^ 2
        = (kowalevskiVar₂Partial₁ p (xVar₁ s) (xVar₂ s) r₁ r₂) ^ 2 *
            secondFlowXVar₁Deriv p.c₀ s ^ 2 +
          (kowalevskiVar₂Partial₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) ^ 2 *
            secondFlowXVar₂Deriv p.c₀ s ^ 2 +
          2 * (kowalevskiVar₂Partial₁ p (xVar₁ s) (xVar₂ s) r₁ r₂ *
            kowalevskiVar₂Partial₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) *
            secondFlowXVar₁Deriv p.c₀ s * secondFlowXVar₂Deriv p.c₀ s := by ring
      _ = (polyPhi p (kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) / r₁ ^ 2) *
            secondFlowXVar₁Deriv p.c₀ s ^ 2 +
          (polyPhi p (kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) / r₂ ^ 2) *
            secondFlowXVar₂Deriv p.c₀ s ^ 2 +
          2 * (-polyPhi p (kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) / (r₁ * r₂)) *
            secondFlowXVar₁Deriv p.c₀ s * secondFlowXVar₂Deriv p.c₀ s := by
          rw [hp₁, hp₂, hp₁₂, hr₁, hr₂]
      _ = polyPhi p (kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) *
            (-secondFlowXVar₁Deriv p.c₀ s / r₁ + secondFlowXVar₂Deriv p.c₀ s / r₂) ^ 2 := by
          field_simp
          ring
  have hplus := kowalevskiVar_secondFlow_sq_plus hc₀ hs hx hr₁ hr₂ hr₁0 hr₂0
  have hminus := kowalevskiVar_secondFlow_sq_minus hc₀ hs hx hr₁ hr₂ hr₁0 hr₂0
  dsimp only [s₁, s₂] at hplus hminus hds₁_sq hds₂_sq hphi₁ hphi₂ hquad₁ hquad₂ hdiff ⊢
  have h₁ : ds₁_dr ^ 2 / polyPhi p (kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂) =
      -(4 / (p.c₀ : ℂ) ^ 2) * (kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) ^ 2 *
        ((kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂) ^ 2 - (p.k : ℂ) ^ 2 / 4) /
        (kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂ -
          kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) ^ 2 := by
    rw [hds₁_sq, mul_div_cancel_left₀ _ hphi₁, hplus]
  have h₂ : ds₂_dr ^ 2 / polyPhi p (kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) =
      -(4 / (p.c₀ : ℂ) ^ 2) * (kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂) ^ 2 *
        ((kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) ^ 2 - (p.k : ℂ) ^ 2 / 4) /
        (kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂ -
          kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂) ^ 2 := by
    rw [hds₂_sq, mul_div_cancel_left₀ _ hphi₂, hminus]
  refine ⟨h₁, h₂, ?_, ?_⟩
  · rw [polyF₅_apply, ← div_div, h₁]
    have hquad₁' : 4 * kowalevskiVar₁ p (xVar₁ s) (xVar₂ s) r₁ r₂ ^ 2 - (p.k : ℂ) ^ 2 ≠ 0 := by
      intro h0; apply hquad₁; linear_combination h0 / 4
    field_simp
  · rw [polyF₅_apply, ← div_div, h₂]
    have hquad₂' : 4 * kowalevskiVar₂ p (xVar₁ s) (xVar₂ s) r₁ r₂ ^ 2 - (p.k : ℂ) ^ 2 ≠ 0 := by
      intro h0; apply hquad₂; linear_combination h0 / 4
    field_simp

/-- Full genus-two Jacobi inversion theorem for the two-flows Kowalevski top: under the
compatible square-root branch equations for `(∂s₁/∂t, ∂s₂/∂t)` and `(∂s₁/∂r, ∂s₂/∂r)` with
`y₁² = f₅(s₁) ≠ 0`, `y₂² = f₅(s₂) ≠ 0`, `s₁ ≠ s₂`, and `c₀ ≠ 0`, the first and second flows
satisfy `(∂s₁/∂t)/y₁ + (∂s₂/∂t)/y₂ = 0`, `(s₁ ∂s₁/∂t)/y₁ + (s₂ ∂s₂/∂t)/y₂ = i`,
`(∂s₁/∂r)/y₁ + (∂s₂/∂r)/y₂ = 2 i / c₀`, and `(s₁ ∂s₁/∂r)/y₁ + (s₂ ∂s₂/∂r)/y₂ = 0`. -/
theorem full_jacobi_inversion_two_flows {p : KowalevskiParams} (hc₀ : p.c₀ ≠ 0)
    {s₁ s₂ ds₁_dt ds₂_dt ds₁_dr ds₂_dr y₁ y₂ : ℂ}
    (hs : s₁ ≠ s₂)
    (hF₁ : polyF₅ p s₁ ≠ 0) (hF₂ : polyF₅ p s₂ ≠ 0)
    (hy₁_sq : y₁ ^ 2 = polyF₅ p s₁) (hy₂_sq : y₂ ^ 2 = polyF₅ p s₂)
    (ht₁ : ds₁_dt / Complex.I = y₁ / (s₁ - s₂))
    (ht₂ : ds₂_dt / Complex.I = -y₂ / (s₁ - s₂))
    (hr₁ : (p.c₀ : ℂ) / (2 * Complex.I) * ds₁_dr = -s₂ * y₁ / (s₁ - s₂))
    (hr₂ : (p.c₀ : ℂ) / (2 * Complex.I) * ds₂_dr = s₁ * y₂ / (s₁ - s₂)) :
    (ds₁_dt / y₁ + ds₂_dt / y₂ = 0 ∧
      s₁ * ds₁_dt / y₁ + s₂ * ds₂_dt / y₂ = Complex.I) ∧
    (ds₁_dr / y₁ + ds₂_dr / y₂ = 2 * Complex.I / (p.c₀ : ℂ) ∧
      s₁ * ds₁_dr / y₁ + s₂ * ds₂_dr / y₂ = 0) := by
  have hy₁ : y₁ ≠ 0 := by
    intro h0; apply hF₁; rw [← hy₁_sq, h0]; norm_num
  have hy₂ : y₂ ≠ 0 := by
    intro h0; apply hF₂; rw [← hy₂_sq, h0]; norm_num
  have hc₀C : (p.c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc₀
  have hsub : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hs
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hdt₁ : ds₁_dt = -s₂ * y₁ / (s₁ - s₂) * 0 + y₁ / (s₁ - s₂) * Complex.I := by
    have ht₁' : ds₁_dt = (ds₁_dt / Complex.I) * Complex.I := (div_mul_cancel₀ _ hI).symm
    rw [ht₁', ht₁]; ring
  have hdt₂ : ds₂_dt = s₁ * y₂ / (s₁ - s₂) * 0 - y₂ / (s₁ - s₂) * Complex.I := by
    have ht₂' : ds₂_dt = (ds₂_dt / Complex.I) * Complex.I := (div_mul_cancel₀ _ hI).symm
    rw [ht₂', ht₂]; ring
  have hdr₁ : ds₁_dr =
      -s₂ * y₁ / (s₁ - s₂) * (2 * Complex.I / (p.c₀ : ℂ)) + y₁ / (s₁ - s₂) * 0 := by
    have hr₁' : ds₁_dr =
        ((p.c₀ : ℂ) / (2 * Complex.I) * ds₁_dr) * (2 * Complex.I / (p.c₀ : ℂ)) := by
      field_simp
    rw [hr₁', hr₁]; ring
  have hdr₂ : ds₂_dr =
      s₁ * y₂ / (s₁ - s₂) * (2 * Complex.I / (p.c₀ : ℂ)) - y₂ / (s₁ - s₂) * 0 := by
    have hr₂' : ds₂_dr =
        ((p.c₀ : ℂ) / (2 * Complex.I) * ds₂_dr) * (2 * Complex.I / (p.c₀ : ℂ)) := by
      field_simp
    rw [hr₂', hr₂]; ring
  have eqv_t := (general_jacobi_inversion_equiv hs hy₁ hy₂).mpr ⟨hdt₁, hdt₂⟩
  have eqv_r := (general_jacobi_inversion_equiv hs hy₁ hy₂).mpr ⟨hdr₁, hdr₂⟩
  exact ⟨⟨eqv_t.1.symm, eqv_t.2.symm⟩, ⟨eqv_r.1.symm, eqv_r.2.symm⟩⟩

end Papers.arxiv_2111_10730
