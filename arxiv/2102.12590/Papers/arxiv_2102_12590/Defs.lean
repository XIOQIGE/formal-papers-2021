module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamilu Hassan, Salim Messaoudi, Toufic
   Arwadi, Mohammad Hindi, "Theoretical and numerical study of the decay in a viscoelastic
   Bresse System", arXiv:2102.12590, https://arxiv.org/abs/2102.12590. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Physical Parameters and Relaxation Hypotheses for the Viscoelastic Bresse System

This module formalizes the physical parameters, wave propagation speeds, spatial mean-zero change
of variables, and relaxation kernel hypotheses `(A1)` and `(A2)` for the one-dimensional
finite-memory viscoelastic Bresse system (`arXiv:2102.12590v1`, Sections 1–2).

## Main declarations

- `Papers.«arxiv-2102.12590».BresseParams`: physical constants `(L, l, k₁, k₂, k₃, ρ₁, ρ₂)` with
  wave propagation speeds `speed1`, `speed2`, `speed3`, `EqualWaveSpeeds`, `UnequalWaveSpeeds`,
  and spatial-mean trajectories `meanTrajectoryPsi`, `meanTrajectoryW`, `shiftPsi`, `shiftW`.
- `Papers.«arxiv-2102.12590».RelaxationHypA1`, `Papers.«arxiv-2102.12590».RelaxationHypA2`:
  hypotheses `(A1)` and `(A2)` on the relaxation kernel `g` and decay rate function `ξ`.
- `Papers.«arxiv-2102.12590».kernelDeriv`, `Papers.«arxiv-2102.12590».kernelMass`.

## Formalization notes

- In Section 2 (`main.tex:400`, `arXiv:2102.12590v1`), the constant `a_4` is printed with a `+`
  sign before `(l k_1 / (ρ_2 a_0^2)) ∫_0^L w_0(x) dx`; compatibility with
  `y_1(0) = ∫_0^L ψ_0(x) dx` and `y_2(0) = ∫_0^L w_0(x) dx` requires `-` (implemented in
  `BresseParams.meanZeroCoeff4`; see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2102_12590

open MeasureTheory Set TopologicalSpace

/-! ### Physical Parameters and Spatial-Mean Trajectories -/

/-- Physical parameters of the one-dimensional viscoelastic Bresse system on `(0, L)`. -/
structure BresseParams where
  /-- Length `L > 0` of the spatial interval `(0, L)`. -/
  L : ℝ
  /-- Curvature coupling parameter `l > 0`. -/
  l : ℝ
  /-- Shear stiffness `k₁ > 0`. -/
  k₁ : ℝ
  /-- Bending stiffness `k₂ > 0`. -/
  k₂ : ℝ
  /-- Axial stiffness `k₃ > 0`. -/
  k₃ : ℝ
  /-- Linear mass density `ρ₁ > 0` for vertical and longitudinal displacements. -/
  ρ₁ : ℝ
  /-- Rotational inertia `ρ₂ > 0` for the shear angle. -/
  ρ₂ : ℝ
  /-- Positivity of the beam length `L`. -/
  hL : 0 < L
  /-- Positivity of the curvature parameter `l`. -/
  hl : 0 < l
  /-- Positivity of `k₁`. -/
  hk₁ : 0 < k₁
  /-- Positivity of `k₂`. -/
  hk₂ : 0 < k₂
  /-- Positivity of `k₃`. -/
  hk₃ : 0 < k₃
  /-- Positivity of `ρ₁`. -/
  hρ₁ : 0 < ρ₁
  /-- Positivity of `ρ₂`. -/
  hρ₂ : 0 < ρ₂

namespace BresseParams

/-- Copy of `P` with a replaced curvature parameter `l' > 0`. -/
def withCurvature (P : BresseParams) (l' : ℝ) (hl' : 0 < l') : BresseParams :=
  { P with l := l', hl := hl' }

@[simp]
lemma withCurvature_L (P : BresseParams) (l' : ℝ) (hl' : 0 < l') :
    (P.withCurvature l' hl').L = P.L := by rfl

@[simp]
lemma withCurvature_l (P : BresseParams) (l' : ℝ) (hl' : 0 < l') :
    (P.withCurvature l' hl').l = l' := by rfl

@[simp]
lemma withCurvature_k₁ (P : BresseParams) (l' : ℝ) (hl' : 0 < l') :
    (P.withCurvature l' hl').k₁ = P.k₁ := by rfl

@[simp]
lemma withCurvature_k₂ (P : BresseParams) (l' : ℝ) (hl' : 0 < l') :
    (P.withCurvature l' hl').k₂ = P.k₂ := by rfl

@[simp]
lemma withCurvature_k₃ (P : BresseParams) (l' : ℝ) (hl' : 0 < l') :
    (P.withCurvature l' hl').k₃ = P.k₃ := by rfl

@[simp]
lemma withCurvature_ρ₁ (P : BresseParams) (l' : ℝ) (hl' : 0 < l') :
    (P.withCurvature l' hl').ρ₁ = P.ρ₁ := by rfl

@[simp]
lemma withCurvature_ρ₂ (P : BresseParams) (l' : ℝ) (hl' : 0 < l') :
    (P.withCurvature l' hl').ρ₂ = P.ρ₂ := by rfl

/-- First wave propagation speed `s₁ = √(k₁ / ρ₁)` (`\label{e3s1}`). -/
noncomputable def speed1 (P : BresseParams) : ℝ := Real.sqrt (P.k₁ / P.ρ₁)

/-- Second wave propagation speed `s₂ = √(k₂ / ρ₂)` (`\label{e3s1}`). -/
noncomputable def speed2 (P : BresseParams) : ℝ := Real.sqrt (P.k₂ / P.ρ₂)

/-- Third wave propagation speed `s₃ = √(k₃ / ρ₁)` (`\label{e3s1}`). -/
noncomputable def speed3 (P : BresseParams) : ℝ := Real.sqrt (P.k₃ / P.ρ₁)

lemma speed1_def (P : BresseParams) : P.speed1 = Real.sqrt (P.k₁ / P.ρ₁) := by rfl

lemma speed2_def (P : BresseParams) : P.speed2 = Real.sqrt (P.k₂ / P.ρ₂) := by rfl

lemma speed3_def (P : BresseParams) : P.speed3 = Real.sqrt (P.k₃ / P.ρ₁) := by rfl

/-- Equal speeds of wave propagation (`\label{e1's4}`): `k₁ / ρ₁ = k₂ / ρ₂` and `k₁ = k₃`. -/
def EqualWaveSpeeds (P : BresseParams) : Prop :=
  P.k₁ / P.ρ₁ = P.k₂ / P.ρ₂ ∧ P.k₁ = P.k₃

@[simp]
lemma equalWaveSpeeds_iff (P : BresseParams) :
    P.EqualWaveSpeeds ↔ P.k₁ / P.ρ₁ = P.k₂ / P.ρ₂ ∧ P.k₁ = P.k₃ := by rfl

/-- Different speeds of wave propagation (Section 5): `ρ₁ / k₁ ≠ ρ₂ / k₂` and `k₁ = k₃`. -/
def UnequalWaveSpeeds (P : BresseParams) : Prop :=
  P.ρ₁ / P.k₁ ≠ P.ρ₂ / P.k₂ ∧ P.k₁ = P.k₃

@[simp]
lemma unequalWaveSpeeds_iff (P : BresseParams) :
    P.UnequalWaveSpeeds ↔ P.ρ₁ / P.k₁ ≠ P.ρ₂ / P.k₂ ∧ P.k₁ = P.k₃ := by rfl

/-- Positivity of the first wave speed `s₁`. -/
theorem speed1_pos (P : BresseParams) : 0 < P.speed1 :=
  Real.sqrt_pos.mpr (div_pos P.hk₁ P.hρ₁)

/-- Positivity of the second wave speed `s₂`. -/
theorem speed2_pos (P : BresseParams) : 0 < P.speed2 :=
  Real.sqrt_pos.mpr (div_pos P.hk₂ P.hρ₂)

/-- Positivity of the third wave speed `s₃`. -/
theorem speed3_pos (P : BresseParams) : 0 < P.speed3 :=
  Real.sqrt_pos.mpr (div_pos P.hk₃ P.hρ₁)

/-- Equivalence between `EqualWaveSpeeds` and equality of `speed1`, `speed2`, and `speed3`. -/
theorem equalWaveSpeeds_iff_speeds_eq (P : BresseParams) :
    P.EqualWaveSpeeds ↔ P.speed1 = P.speed2 ∧ P.speed1 = P.speed3 := by
  rw [equalWaveSpeeds_iff, speed1_def, speed2_def, speed3_def]
  refine ⟨fun ⟨h12, h13⟩ ↦ ⟨by rw [h12], by rw [h13]⟩, fun ⟨h12, h13⟩ ↦ ⟨?_, ?_⟩⟩
  · have h := congrArg (fun x ↦ x ^ 2) h12
    simpa [Real.sq_sqrt (le_of_lt (div_pos P.hk₁ P.hρ₁)),
      Real.sq_sqrt (le_of_lt (div_pos P.hk₂ P.hρ₂))] using h
  · have h := congrArg (fun x ↦ x ^ 2) h13
    rw [Real.sq_sqrt (le_of_lt (div_pos P.hk₁ P.hρ₁)),
      Real.sq_sqrt (le_of_lt (div_pos P.hk₃ P.hρ₁))] at h
    exact (div_left_inj₀ (ne_of_gt P.hρ₁)).mp h

/-- Characteristic frequency `a₀ = √(k₁ / ρ₂ + l² k₁ / ρ₁)` for the spatial-mean ODEs. -/
noncomputable def meanZeroFreq (P : BresseParams) : ℝ :=
  Real.sqrt (P.k₁ / P.ρ₂ + P.l ^ 2 * P.k₁ / P.ρ₁)

lemma meanZeroFreq_def (P : BresseParams) :
    P.meanZeroFreq = Real.sqrt (P.k₁ / P.ρ₂ + P.l ^ 2 * P.k₁ / P.ρ₁) := by rfl

/-- Positivity of `a₀`. -/
theorem meanZeroFreq_pos (P : BresseParams) : 0 < P.meanZeroFreq := by
  rw [meanZeroFreq_def]
  apply Real.sqrt_pos.mpr
  have h1 : 0 < P.k₁ / P.ρ₂ := div_pos P.hk₁ P.hρ₂
  have h2 : 0 ≤ P.l ^ 2 * P.k₁ / P.ρ₁ :=
    div_nonneg (mul_nonneg (sq_nonneg P.l) (le_of_lt P.hk₁)) (le_of_lt P.hρ₁)
  linarith

/-- Square identity `a₀² = k₁ / ρ₂ + l² k₁ / ρ₁`. -/
theorem meanZeroFreq_sq (P : BresseParams) :
    P.meanZeroFreq ^ 2 = P.k₁ / P.ρ₂ + P.l ^ 2 * P.k₁ / P.ρ₁ := by
  rw [meanZeroFreq_def]
  apply Real.sq_sqrt
  have h1 : 0 ≤ P.k₁ / P.ρ₂ := div_nonneg (le_of_lt P.hk₁) (le_of_lt P.hρ₂)
  have h2 : 0 ≤ P.l ^ 2 * P.k₁ / P.ρ₁ :=
    div_nonneg (mul_nonneg (sq_nonneg P.l) (le_of_lt P.hk₁)) (le_of_lt P.hρ₁)
  linarith

/-- Coefficient `a₁` in the spatial-mean change of variables. -/
noncomputable def meanZeroCoeff1 (P : BresseParams) (ψ₀ w₀ : ℝ → ℝ) : ℝ :=
  P.k₁ / (P.ρ₂ * P.meanZeroFreq ^ 2) * (∫ x in (0 : ℝ)..P.L, ψ₀ x) +
    P.l * P.k₁ / (P.ρ₂ * P.meanZeroFreq ^ 2) * (∫ x in (0 : ℝ)..P.L, w₀ x)

lemma meanZeroCoeff1_def (P : BresseParams) (ψ₀ w₀ : ℝ → ℝ) :
    P.meanZeroCoeff1 ψ₀ w₀ =
      P.k₁ / (P.ρ₂ * P.meanZeroFreq ^ 2) * (∫ x in (0 : ℝ)..P.L, ψ₀ x) +
        P.l * P.k₁ / (P.ρ₂ * P.meanZeroFreq ^ 2) * (∫ x in (0 : ℝ)..P.L, w₀ x) := by rfl

/-- Coefficient `a₂` in the spatial-mean change of variables. -/
noncomputable def meanZeroCoeff2 (P : BresseParams) (ψ₁ w₁ : ℝ → ℝ) : ℝ :=
  P.k₁ / (P.ρ₂ * P.meanZeroFreq ^ 3) * (∫ x in (0 : ℝ)..P.L, ψ₁ x) +
    P.l * P.k₁ / (P.ρ₂ * P.meanZeroFreq ^ 3) * (∫ x in (0 : ℝ)..P.L, w₁ x)

lemma meanZeroCoeff2_def (P : BresseParams) (ψ₁ w₁ : ℝ → ℝ) :
    P.meanZeroCoeff2 ψ₁ w₁ =
      P.k₁ / (P.ρ₂ * P.meanZeroFreq ^ 3) * (∫ x in (0 : ℝ)..P.L, ψ₁ x) +
        P.l * P.k₁ / (P.ρ₂ * P.meanZeroFreq ^ 3) * (∫ x in (0 : ℝ)..P.L, w₁ x) := by rfl

/-- Coefficient `a₃` in the spatial-mean change of variables. -/
noncomputable def meanZeroCoeff3 (P : BresseParams) (ψ₁ w₁ : ℝ → ℝ) : ℝ :=
  (1 - P.k₁ / (P.ρ₂ * P.meanZeroFreq ^ 2)) * (∫ x in (0 : ℝ)..P.L, ψ₁ x) -
    P.l * P.k₁ / (P.ρ₂ * P.meanZeroFreq ^ 2) * (∫ x in (0 : ℝ)..P.L, w₁ x)

lemma meanZeroCoeff3_def (P : BresseParams) (ψ₁ w₁ : ℝ → ℝ) :
    P.meanZeroCoeff3 ψ₁ w₁ =
      (1 - P.k₁ / (P.ρ₂ * P.meanZeroFreq ^ 2)) * (∫ x in (0 : ℝ)..P.L, ψ₁ x) -
        P.l * P.k₁ / (P.ρ₂ * P.meanZeroFreq ^ 2) * (∫ x in (0 : ℝ)..P.L, w₁ x) := by rfl

/-- Coefficient `a₄` in the spatial-mean change of variables (with repaired minus sign). -/
noncomputable def meanZeroCoeff4 (P : BresseParams) (ψ₀ w₀ : ℝ → ℝ) : ℝ :=
  (1 - P.k₁ / (P.ρ₂ * P.meanZeroFreq ^ 2)) * (∫ x in (0 : ℝ)..P.L, ψ₀ x) -
    P.l * P.k₁ / (P.ρ₂ * P.meanZeroFreq ^ 2) * (∫ x in (0 : ℝ)..P.L, w₀ x)

lemma meanZeroCoeff4_def (P : BresseParams) (ψ₀ w₀ : ℝ → ℝ) :
    P.meanZeroCoeff4 ψ₀ w₀ =
      (1 - P.k₁ / (P.ρ₂ * P.meanZeroFreq ^ 2)) * (∫ x in (0 : ℝ)..P.L, ψ₀ x) -
        P.l * P.k₁ / (P.ρ₂ * P.meanZeroFreq ^ 2) * (∫ x in (0 : ℝ)..P.L, w₀ x) := by rfl

/-- Spatial-mean trajectory `y₁(t)` of `ψ` solving the coupled mean ODEs. -/
noncomputable def meanTrajectoryPsi (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  P.meanZeroCoeff1 ψ₀ w₀ * Real.cos (P.meanZeroFreq * t) +
    P.meanZeroCoeff2 ψ₁ w₁ * Real.sin (P.meanZeroFreq * t) +
    P.meanZeroCoeff3 ψ₁ w₁ * t + P.meanZeroCoeff4 ψ₀ w₀

lemma meanTrajectoryPsi_def (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ) (t : ℝ) :
    P.meanTrajectoryPsi ψ₀ ψ₁ w₀ w₁ t =
      P.meanZeroCoeff1 ψ₀ w₀ * Real.cos (P.meanZeroFreq * t) +
        P.meanZeroCoeff2 ψ₁ w₁ * Real.sin (P.meanZeroFreq * t) +
        P.meanZeroCoeff3 ψ₁ w₁ * t + P.meanZeroCoeff4 ψ₀ w₀ := by rfl

/-- Spatial-mean trajectory `y₂(t)` of `w` solving the coupled mean ODEs. -/
noncomputable def meanTrajectoryW (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ) (t : ℝ) : ℝ :=
  let r := P.ρ₂ * P.meanZeroFreq ^ 2 / P.k₁ - 1
  (P.meanZeroCoeff1 ψ₀ w₀ / P.l) * r * Real.cos (P.meanZeroFreq * t) +
    (P.meanZeroCoeff2 ψ₁ w₁ / P.l) * r * Real.sin (P.meanZeroFreq * t) -
    (P.meanZeroCoeff3 ψ₁ w₁ / P.l) * t - P.meanZeroCoeff4 ψ₀ w₀ / P.l

lemma meanTrajectoryW_def (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ) (t : ℝ) :
    P.meanTrajectoryW ψ₀ ψ₁ w₀ w₁ t =
      (P.meanZeroCoeff1 ψ₀ w₀ / P.l) * (P.ρ₂ * P.meanZeroFreq ^ 2 / P.k₁ - 1) *
          Real.cos (P.meanZeroFreq * t) +
        (P.meanZeroCoeff2 ψ₁ w₁ / P.l) * (P.ρ₂ * P.meanZeroFreq ^ 2 / P.k₁ - 1) *
          Real.sin (P.meanZeroFreq * t) -
        (P.meanZeroCoeff3 ψ₁ w₁ / P.l) * t - P.meanZeroCoeff4 ψ₀ w₀ / P.l := by rfl

/-- Mean-zero shifted shear angle `ψ̃(x, t) = ψ(x, t) - y₁(t) / L`. -/
noncomputable def shiftPsi (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ)
    (ψ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ψ x t - P.meanTrajectoryPsi ψ₀ ψ₁ w₀ w₁ t / P.L

@[simp]
lemma shiftPsi_apply (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ)
    (ψ : ℝ → ℝ → ℝ) (x t : ℝ) :
    P.shiftPsi ψ₀ ψ₁ w₀ w₁ ψ x t = ψ x t - P.meanTrajectoryPsi ψ₀ ψ₁ w₀ w₁ t / P.L := by rfl

/-- Mean-zero shifted longitudinal displacement `w̃(x, t) = w(x, t) - y₂(t) / L`. -/
noncomputable def shiftW (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  w x t - P.meanTrajectoryW ψ₀ ψ₁ w₀ w₁ t / P.L

@[simp]
lemma shiftW_apply (P : BresseParams) (ψ₀ ψ₁ w₀ w₁ : ℝ → ℝ)
    (w : ℝ → ℝ → ℝ) (x t : ℝ) :
    P.shiftW ψ₀ ψ₁ w₀ w₁ w x t = w x t - P.meanTrajectoryW ψ₀ ψ₁ w₀ w₁ t / P.L := by rfl

end BresseParams

/-! ### Relaxation Kernel Hypotheses `(A1)` and `(A2)` -/

/-- Hypothesis `(A1)` on the viscoelastic relaxation function `g : ℝ → ℝ` (Section 2). -/
structure RelaxationHypA1 (P : BresseParams) (g : ℝ → ℝ) : Prop where
  /-- Non-negativity `g(t) ≥ 0` for `t ≥ 0`. -/
  nonneg : ∀ t ≥ 0, 0 ≤ g t
  /-- Differentiability of `g` on `[0, ∞)`. -/
  differentiableOn : DifferentiableOn ℝ g (Ici 0)
  /-- Non-increasing monotonicity of `g` on `[0, ∞)`. -/
  antitone : AntitoneOn g (Ici 0)
  /-- Strict positivity at `t = 0`: `g(0) > 0`. -/
  zero_pos : 0 < g 0
  /-- Integrability of `g` on `(0, ∞)`. -/
  integrable : IntegrableOn g (Ioi 0)
  /-- Sub-critical total kernel mass: `∫_0^∞ g(s) ds < k₂`. -/
  total_lt : ∫ s in Ioi (0 : ℝ), g s < P.k₂

/-- Right-sided derivative `g'(t)` of a function `g` on `[0, ∞)`. -/
noncomputable def kernelDeriv (g : ℝ → ℝ) (t : ℝ) : ℝ := derivWithin g (Ici 0) t

lemma kernelDeriv_def (g : ℝ → ℝ) (t : ℝ) : kernelDeriv g t = derivWithin g (Ici 0) t := by rfl

@[simp]
lemma kernelDeriv_eq_deriv_of_pos (g : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    kernelDeriv g t = deriv g t := by
  rw [kernelDeriv_def]
  exact derivWithin_of_mem_nhds (Ici_mem_nhds ht)

/-- Total relaxation kernel mass `g₀ = ∫_0^∞ g(s) ds`. -/
noncomputable def kernelMass (g : ℝ → ℝ) : ℝ := ∫ s in Ioi (0 : ℝ), g s

lemma kernelMass_def (g : ℝ → ℝ) : kernelMass g = ∫ s in Ioi (0 : ℝ), g s := by rfl

namespace RelaxationHypA1

/-- `RelaxationHypA1` is preserved under changing the curvature parameter `l`. -/
theorem withCurvature {P : BresseParams} {g : ℝ → ℝ} (hA1 : RelaxationHypA1 P g)
    (l' : ℝ) (hl' : 0 < l') : RelaxationHypA1 (P.withCurvature l' hl') g :=
  ⟨hA1.nonneg, hA1.differentiableOn, hA1.antitone, hA1.zero_pos, hA1.integrable, hA1.total_lt⟩

/-- Non-negativity of the total kernel mass `g₀`. -/
theorem kernelMass_nonneg {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) : 0 ≤ kernelMass g := by
  rw [kernelMass_def]
  exact setIntegral_nonneg measurableSet_Ioi fun s hs ↦ hA1.nonneg s (le_of_lt hs)

/-- Sub-criticality `g₀ < k₂`. -/
theorem kernelMass_lt {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) : kernelMass g < P.k₂ :=
  hA1.total_lt

/-- Continuity of `g` on `[0, ∞)`. -/
theorem continuousOn {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) : ContinuousOn g (Ici 0) :=
  hA1.differentiableOn.continuousOn

/-- Differentiability of `g` at every interior point `t > 0`. -/
theorem differentiableAt_of_pos {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {t : ℝ} (ht : 0 < t) : DifferentiableAt ℝ g t :=
  (hA1.differentiableOn t (le_of_lt ht)).differentiableAt (Ici_mem_nhds ht)

/-- `HasDerivWithinAt` of `g` on `[0, ∞)` with derivative `kernelDeriv g t`. -/
theorem hasDerivWithinAt {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt g (kernelDeriv g t) (Ici 0) t := by
  rw [kernelDeriv_def]
  exact (hA1.differentiableOn t ht).hasDerivWithinAt

/-- Non-positivity `g'(t) ≤ 0` for `t ≥ 0`. -/
theorem kernelDeriv_nonpos {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {t : ℝ} (ht : 0 ≤ t) : kernelDeriv g t ≤ 0 := by
  have hd : HasDerivWithinAt g (kernelDeriv g t) (Ioi t) t :=
    (hA1.hasDerivWithinAt ht).mono fun s (hs : t < s) ↦ le_of_lt (lt_of_le_of_lt ht hs)
  have hslope : Filter.Tendsto (slope g t) (nhdsWithin t (Ioi t)) (nhds (kernelDeriv g t)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hd
  refine le_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
  have hgs : g s ≤ g t := hA1.antitone ht (le_of_lt (lt_of_le_of_lt ht hs)) hs.le
  simpa [slope_def_field] using
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgs) (sub_nonneg.mpr hs.le)

/-- Fundamental theorem of calculus for `kernelDeriv g` on `[a, b] ⊆ [0, ∞)` without assuming
continuity of `g'`. -/
theorem integral_kernelDeriv_eq_sub {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ s in a..b, kernelDeriv g s = g b - g a := by
  have hneg : ∫ s in a..b, -kernelDeriv g s = (-g) b - (-g) a := by
    refine TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hab
      (hA1.continuousOn.neg.mono fun x hx ↦ le_trans ha hx.1)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hpos : 0 < x := lt_of_le_of_lt ha hx.1
      simpa [kernelDeriv_eq_deriv_of_pos g hpos] using
        (hA1.differentiableAt_of_pos hpos).hasDerivAt.neg
    · exact neg_nonneg.mpr (hA1.kernelDeriv_nonpos (le_trans ha (le_of_lt hx.1)))
  have hneg' : -(∫ s in a..b, kernelDeriv g s) = -g b + g a := by
    simpa [intervalIntegral.integral_neg] using hneg
  linarith

/-- Interval integrability of `kernelDeriv g` on `[a, b] ⊆ [0, ∞)`. -/
theorem intervalIntegrable_kernelDeriv {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (kernelDeriv g) volume a b := by
  have hInt : IntegrableOn (fun x ↦ -kernelDeriv g x) (Ioc a b) volume := by
    refine intervalIntegral.integrableOn_deriv_of_nonneg
      (hA1.continuousOn.neg.mono fun x hx ↦ le_trans ha hx.1) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · have hpos : 0 < x := lt_of_le_of_lt ha hx.1
      simpa [kernelDeriv_eq_deriv_of_pos g hpos] using
        (hA1.differentiableAt_of_pos hpos).hasDerivAt.neg
    · exact neg_nonneg.mpr (hA1.kernelDeriv_nonpos (le_trans ha (le_of_lt hx.1)))
  exact (((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hInt).neg).congr
    fun _ _ ↦ neg_neg _

/-- Interval integrability of `g` on `[a, b] ⊆ [0, ∞)`. -/
theorem intervalIntegrable_Icc {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable g volume a b :=
  (hA1.continuousOn.mono fun _ (hx : _ ∈ Icc a b) ↦ le_trans ha hx.1).intervalIntegrable_of_Icc hab

/-- Strict positivity `∫_0^{t₀} g(s) ds > 0` for every `t₀ > 0`. -/
theorem integral_pos_of_pos {P : BresseParams} {g : ℝ → ℝ}
    (hA1 : RelaxationHypA1 P g) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    0 < ∫ s in (0 : ℝ)..t₀, g s := by
  have hcont : ContinuousWithinAt g (Ici 0) 0 := hA1.continuousOn 0 (le_rfl : (0 : ℝ) ∈ Ici 0)
  have hev : {s : ℝ | g 0 / 2 ≤ g s} ∈ nhdsWithin (0 : ℝ) (Ici 0) :=
    hcont.eventually (Ici_mem_nhds (half_lt_self hA1.zero_pos))
  rw [Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  set r := min (t₀ / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (half_pos ht₀) (half_pos hδ)
  have hr_le : r ≤ t₀ := le_trans (min_le_left _ _) (by linarith)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hA1.intervalIntegrable_Icc le_rfl hr_pos.le) (hA1.intervalIntegrable_Icc hr_pos.le hr_le)
  have hleft : r * (g 0 / 2) ≤ ∫ s in (0 : ℝ)..r, g s := by
    have hc : ∫ _ in (0 : ℝ)..r, g 0 / 2 = r * (g 0 / 2) := by
      simp [mul_div_assoc]
    rw [← hc]
    refine intervalIntegral.integral_mono_on hr_pos.le intervalIntegrable_const
      (hA1.intervalIntegrable_Icc le_rfl hr_pos.le) fun s hs ↦ hball ⟨?_, hs.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt hs.2 (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hright : 0 ≤ ∫ s in r..t₀, g s :=
    intervalIntegral.integral_nonneg hr_le fun s hs ↦ hA1.nonneg s (le_trans hr_pos.le hs.1)
  have hpos : 0 < r * (g 0 / 2) := mul_pos hr_pos (half_pos hA1.zero_pos)
  linarith

end RelaxationHypA1

/-- Hypothesis `(A2)` on `g` (Section 2): `g'(t) ≤ -ξ(t) g(t)^p` for `1 ≤ p < 3 / 2`. -/
structure RelaxationHypA2 (g ξ : ℝ → ℝ) (p : ℝ) : Prop where
  /-- Lower exponent bound `1 ≤ p`. -/
  p_ge_one : 1 ≤ p
  /-- Upper exponent bound `p < 3 / 2`. -/
  p_lt_three_halves : p < 3 / 2
  /-- Positivity of `ξ(t)` on `[0, ∞)`. -/
  xi_pos : ∀ t ≥ 0, 0 < ξ t
  /-- Differentiability of `ξ` on `[0, ∞)`. -/
  xi_differentiableOn : DifferentiableOn ℝ ξ (Ici 0)
  /-- Non-increasing monotonicity of `ξ` on `[0, ∞)`. -/
  xi_antitone : AntitoneOn ξ (Ici 0)
  /-- Differential decay inequality `g'(t) ≤ -ξ(t) g(t)^p` for `t ≥ 0`. -/
  deriv_le : ∀ t ≥ 0, kernelDeriv g t ≤ -ξ t * (g t) ^ p

namespace RelaxationHypA2

/-- Continuity of `ξ` on `[0, ∞)`. -/
theorem xi_continuousOn {g ξ : ℝ → ℝ} {p : ℝ} (hA2 : RelaxationHypA2 g ξ p) :
    ContinuousOn ξ (Ici 0) :=
  hA2.xi_differentiableOn.continuousOn

/-- Non-positivity `ξ'(t) ≤ 0` for `t ≥ 0`. -/
theorem kernelDeriv_xi_nonpos {g ξ : ℝ → ℝ} {p : ℝ}
    (hA2 : RelaxationHypA2 g ξ p) {t : ℝ} (ht : 0 ≤ t) : kernelDeriv ξ t ≤ 0 := by
  have hd : HasDerivWithinAt ξ (kernelDeriv ξ t) (Ioi t) t := by
    rw [kernelDeriv_def]
    exact (hA2.xi_differentiableOn t ht).hasDerivWithinAt.mono
      fun s (hs : t < s) ↦ le_of_lt (lt_of_le_of_lt ht hs)
  have hslope : Filter.Tendsto (slope ξ t) (nhdsWithin t (Ioi t)) (nhds (kernelDeriv ξ t)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hd
  refine le_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
  have hxs : ξ s ≤ ξ t := hA2.xi_antitone ht (le_of_lt (lt_of_le_of_lt ht hs)) hs.le
  simpa [slope_def_field] using
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxs) (sub_nonneg.mpr hs.le)

end RelaxationHypA2

end Papers.arxiv_2102_12590
end
