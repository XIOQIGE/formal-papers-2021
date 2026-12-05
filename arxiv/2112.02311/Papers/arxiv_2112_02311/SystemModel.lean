module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, "Ergodic
   Capacity of IRS-Assisted MIMO Systems with Correlation and Practical Phase-Shift Modeling",
   arXiv:2112.02311 (v1), https://arxiv.org/abs/2112.02311. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrixUniversality.BBP.GaussianHouseholder
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# System Model for IRS-Assisted MIMO Channels

This module formalizes the system model, practical phase-shift response, reflecting
beamforming matrix, Kronecker correlated Rayleigh fading channel model, and large-scale
path-loss model under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2112_02311.practicalAmplitude`: phase-dependent IRS element amplitude
  response, together with range bounds, extrema, monotonicity, continuity, and derivatives.
* `Papers.arxiv_2112_02311.reflectingBeamformingMatrix`,
  `Papers.arxiv_2112_02311.practicalRBM`: diagonal reflecting beamforming matrix (RBM) and its
  practical phase-shift specialization, unitary reduction, Loewner-order bounds, and continuity.
* `Papers.arxiv_2112_02311.linkPathLoss`, `Papers.arxiv_2112_02311.cascadedPathLoss`:
  large-scale distance-dependent path loss for each link and the cascaded link, with positivity
  and monotonicity in distance and path-loss exponent.
* `Papers.arxiv_2112_02311.unitComplexMatrixMeasure`,
  `Papers.arxiv_2112_02311.kroneckerChannel`, `Papers.arxiv_2112_02311.cascadedChannel`,
  `Papers.arxiv_2112_02311.receivedSignal`: unit-variance circularly symmetric complex
  Gaussian fast-fading matrix law with left and right unitary invariance, Kronecker correlated
  channels via `CFC.sqrt`, cascaded channel product, Hermitian-sandwich congruences, and the
  received signal model.

## Source correspondence

Formalizes `CapacityIRS.tex` (`arXiv:2112.02311v1`),
Section II eqs. (1)--(3) and the Section IV path-loss equations.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2112_02311

/-! ### Practical phase-shift amplitude model -/

section PracticalPhaseShift

/-- Phase-dependent amplitude response of an IRS reflecting element as a function of the
minimum amplitude `κ_min`, steepness `ξ`, horizontal shift `ϑ`, and phase shift `φ`. -/
def practicalAmplitude (κ_min ξ ϑ φ : ℝ) : ℝ :=
  (1 - κ_min) * ((Real.sin (φ - ϑ) + 1) / 2) ^ ξ + κ_min

/-- Definitional expansion of `practicalAmplitude`. -/
theorem practicalAmplitude_def (κ_min ξ ϑ φ : ℝ) :
    practicalAmplitude κ_min ξ ϑ φ =
      (1 - κ_min) * ((Real.sin (φ - ϑ) + 1) / 2) ^ ξ + κ_min := (rfl)

private lemma sin_add_one_div_two_mem_Icc (θ : ℝ) :
    (Real.sin θ + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  constructor <;> linarith [Real.neg_one_le_sin θ, Real.sin_le_one θ]

/-- When `κ_min ≤ 1` and `0 ≤ ξ`, `practicalAmplitude κ_min ξ ϑ φ` lies in `[κ_min, 1]`. -/
theorem practicalAmplitude_mem_Icc {κ_min ξ ϑ φ : ℝ} (hκ : κ_min ≤ 1) (hξ : 0 ≤ ξ) :
    practicalAmplitude κ_min ξ ϑ φ ∈ Set.Icc κ_min 1 := by
  have hs : (Real.sin (φ - ϑ) + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    sin_add_one_div_two_mem_Icc (φ - ϑ)
  have hrpow_nonneg : 0 ≤ ((Real.sin (φ - ϑ) + 1) / 2) ^ ξ :=
    Real.rpow_nonneg hs.1 ξ
  have hrpow_le : ((Real.sin (φ - ϑ) + 1) / 2) ^ ξ ≤ 1 :=
    Real.rpow_le_one hs.1 hs.2 hξ
  have h1κ : 0 ≤ 1 - κ_min := sub_nonneg.mpr hκ
  rw [practicalAmplitude_def]
  constructor
  · linarith [mul_nonneg h1κ hrpow_nonneg]
  · nlinarith

/-- When `0 ≤ κ_min ≤ 1` and `0 ≤ ξ`, `practicalAmplitude κ_min ξ ϑ φ` lies in `[0, 1]`. -/
theorem practicalAmplitude_mem_unitInterval {κ_min ξ ϑ φ : ℝ}
    (hκ₀ : 0 ≤ κ_min) (hκ₁ : κ_min ≤ 1) (hξ : 0 ≤ ξ) :
    practicalAmplitude κ_min ξ ϑ φ ∈ Set.Icc (0 : ℝ) 1 := by
  have hmem := practicalAmplitude_mem_Icc (ϑ := ϑ) (φ := φ) hκ₁ hξ
  exact ⟨hκ₀.trans hmem.1, hmem.2⟩

/-- For `0 ≤ κ_min` and `0 ≤ ξ`, `practicalAmplitude κ_min ξ ϑ φ` is nonnegative. -/
theorem practicalAmplitude_nonneg {κ_min ξ ϑ φ : ℝ} (hκ : 0 ≤ κ_min) (hξ : 0 ≤ ξ) :
    0 ≤ practicalAmplitude κ_min ξ ϑ φ := by
  have hs : (Real.sin (φ - ϑ) + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    sin_add_one_div_two_mem_Icc (φ - ϑ)
  have hrpow_nonneg : 0 ≤ ((Real.sin (φ - ϑ) + 1) / 2) ^ ξ :=
    Real.rpow_nonneg hs.1 ξ
  have hrpow_le : ((Real.sin (φ - ϑ) + 1) / 2) ^ ξ ≤ 1 :=
    Real.rpow_le_one hs.1 hs.2 hξ
  rw [practicalAmplitude_def]
  rcases le_or_gt κ_min 1 with hκ₁ | hκ₁
  · linarith [mul_nonneg (sub_nonneg.mpr hκ₁) hrpow_nonneg]
  · have h1κ : 1 - κ_min < 0 := sub_neg.mpr hκ₁
    nlinarith

/-- For `κ_min ≤ 1` and `0 ≤ ξ`, `practicalAmplitude κ_min ξ ϑ φ ≤ 1`. -/
theorem practicalAmplitude_le_one {κ_min ξ ϑ φ : ℝ} (hκ : κ_min ≤ 1) (hξ : 0 ≤ ξ) :
    practicalAmplitude κ_min ξ ϑ φ ≤ 1 :=
  (practicalAmplitude_mem_Icc hκ hξ).2

/-- Setting `κ_min = 1` recovers unit amplitude. -/
@[simp]
theorem practicalAmplitude_one_left (ξ ϑ φ : ℝ) :
    practicalAmplitude 1 ξ ϑ φ = 1 := by
  simp [practicalAmplitude_def]

/-- Setting `ξ = 0` recovers unit amplitude. -/
@[simp]
theorem practicalAmplitude_zero_right (κ_min ϑ φ : ℝ) :
    practicalAmplitude κ_min 0 ϑ φ = 1 := by
  simp [practicalAmplitude_def]

/-- For `0 < ξ`, `practicalAmplitude` attains `κ_min` at `-π / 2 + ϑ`. -/
theorem practicalAmplitude_eq_min (κ_min : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (ϑ : ℝ) :
    practicalAmplitude κ_min ξ ϑ (-Real.pi / 2 + ϑ) = κ_min := by
  have harg : -Real.pi / 2 + ϑ - ϑ = -(Real.pi / 2) := by ring
  rw [practicalAmplitude_def, harg, Real.sin_neg, Real.sin_pi_div_two]
  norm_num [Real.zero_rpow hξ.ne']

/-- `practicalAmplitude` attains `1` at `π / 2 + ϑ`. -/
theorem practicalAmplitude_eq_max (κ_min ξ ϑ : ℝ) :
    practicalAmplitude κ_min ξ ϑ (Real.pi / 2 + ϑ) = 1 := by
  have harg : Real.pi / 2 + ϑ - ϑ = Real.pi / 2 := by ring
  rw [practicalAmplitude_def, harg, Real.sin_pi_div_two]
  norm_num

/-- `practicalAmplitude` is monotone increasing in the minimum amplitude `κ_min` when `0 ≤ ξ`. -/
theorem practicalAmplitude_mono_kappa {κ₁ κ₂ ξ ϑ φ : ℝ} (hκ : κ₁ ≤ κ₂) (hξ : 0 ≤ ξ) :
    practicalAmplitude κ₁ ξ ϑ φ ≤ practicalAmplitude κ₂ ξ ϑ φ := by
  have hs : (Real.sin (φ - ϑ) + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    sin_add_one_div_two_mem_Icc (φ - ϑ)
  have hrpow_le : ((Real.sin (φ - ϑ) + 1) / 2) ^ ξ ≤ 1 :=
    Real.rpow_le_one hs.1 hs.2 hξ
  rw [practicalAmplitude_def, practicalAmplitude_def]
  nlinarith

/-- `practicalAmplitude` is monotone decreasing in the steepness `ξ ≥ 0` when `κ_min ≤ 1`. -/
theorem practicalAmplitude_anti_xi {κ_min ξ₁ ξ₂ ϑ φ : ℝ}
    (hκ : κ_min ≤ 1) (hξ₁ : 0 ≤ ξ₁) (hξ : ξ₁ ≤ ξ₂) :
    practicalAmplitude κ_min ξ₂ ϑ φ ≤ practicalAmplitude κ_min ξ₁ ϑ φ := by
  have hs := sin_add_one_div_two_mem_Icc (φ - ϑ)
  have hrpow := Real.rpow_le_rpow_of_exponent_ge' hs.1 hs.2 hξ₁ hξ
  rw [practicalAmplitude_def, practicalAmplitude_def]
  nlinarith [sub_nonneg.mpr hκ]

/-- For `0 ≤ ξ`, `practicalAmplitude κ_min ξ ϑ` is continuous as a function of the phase shift. -/
theorem continuous_practicalAmplitude (κ_min : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (ϑ : ℝ) :
    Continuous (practicalAmplitude κ_min ξ ϑ) := by
  change Continuous fun φ ↦
    (1 - κ_min) * ((Real.sin (φ - ϑ) + 1) / 2) ^ ξ + κ_min
  have hbase : Continuous fun φ : ℝ ↦ (Real.sin (φ - ϑ) + 1) / 2 :=
    ((Real.continuous_sin.comp (continuous_id.sub continuous_const)).add
      continuous_const).div_const 2
  exact (continuous_const.mul (hbase.rpow_const fun _ ↦ Or.inr hξ)).add continuous_const

/-- Derivative of `practicalAmplitude κ_min ξ ϑ` with respect to the phase shift `φ`. -/
theorem hasDerivAt_practicalAmplitude (κ_min ξ ϑ φ : ℝ)
    (h : Real.sin (φ - ϑ) + 1 ≠ 0 ∨ 1 ≤ ξ) :
    HasDerivAt (practicalAmplitude κ_min ξ ϑ)
      ((1 - κ_min) * ξ / 2 * Real.cos (φ - ϑ) *
        ((Real.sin (φ - ϑ) + 1) / 2) ^ (ξ - 1)) φ := by
  have hinner : HasDerivAt (fun ψ : ℝ ↦ (Real.sin (ψ - ϑ) + 1) / 2)
      (Real.cos (φ - ϑ) / 2) φ := by
    have hsub : HasDerivAt (fun ψ : ℝ ↦ ψ - ϑ) 1 φ :=
      (hasDerivAt_id φ).sub_const ϑ
    have hsin : HasDerivAt (fun ψ : ℝ ↦ Real.sin (ψ - ϑ)) (Real.cos (φ - ϑ) * 1) φ :=
      (Real.hasDerivAt_sin (φ - ϑ)).comp (h := fun ψ : ℝ ↦ ψ - ϑ) φ hsub
    simpa using (hsin.add_const 1).div_const 2
  have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ ξ)
      (ξ * ((Real.sin (φ - ϑ) + 1) / 2) ^ (ξ - 1)) ((Real.sin (φ - ϑ) + 1) / 2) :=
    Real.hasDerivAt_rpow_const (h.imp (fun hs ↦ div_ne_zero hs two_ne_zero) id)
  have hcomp : HasDerivAt
      (fun ψ ↦ (1 - κ_min) * ((Real.sin (ψ - ϑ) + 1) / 2) ^ ξ + κ_min)
      ((1 - κ_min) * (ξ * ((Real.sin (φ - ϑ) + 1) / 2) ^ (ξ - 1) *
        (Real.cos (φ - ϑ) / 2))) φ :=
    ((hrpow.comp (h := fun ψ : ℝ ↦ (Real.sin (ψ - ϑ) + 1) / 2) φ hinner).const_mul
      (1 - κ_min)).add_const κ_min
  have heq : (fun ψ ↦ (1 - κ_min) * ((Real.sin (ψ - ϑ) + 1) / 2) ^ ξ + κ_min) =
      practicalAmplitude κ_min ξ ϑ := funext fun ψ ↦ (practicalAmplitude_def _ _ _ ψ).symm
  rw [heq] at hcomp
  convert hcomp using 1
  ring

/-- Derivative of `fun ψ ↦ (practicalAmplitude κ_min ξ ϑ ψ) ^ 2` with respect to `φ`. -/
theorem hasDerivAt_practicalAmplitude_sq (κ_min ξ ϑ φ : ℝ)
    (h : Real.sin (φ - ϑ) + 1 ≠ 0 ∨ 1 ≤ ξ) :
    HasDerivAt (fun ψ ↦ (practicalAmplitude κ_min ξ ϑ ψ) ^ 2)
      (practicalAmplitude κ_min ξ ϑ φ * (1 - κ_min) * ξ * Real.cos (φ - ϑ) *
        ((Real.sin (φ - ϑ) + 1) / 2) ^ (ξ - 1)) φ := by
  have hpow := (hasDerivAt_practicalAmplitude κ_min ξ ϑ φ h).pow 2
  convert hpow using 1
  simp only [Nat.cast_ofNat]
  ring

end PracticalPhaseShift

/-! ### Reflecting beamforming matrix -/

section ReflectingBeamformingMatrix

/-- Diagonal reflecting beamforming matrix (RBM) of an `N`-element IRS with amplitude profile
`α` and phase-shift profile `φ`. -/
def reflectingBeamformingMatrix {N : ℕ} (α φ : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun n ↦ (α n : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I)

/-- Definitional expansion of `reflectingBeamformingMatrix`. -/
theorem reflectingBeamformingMatrix_def {N : ℕ} (α φ : Fin N → ℝ) :
    reflectingBeamformingMatrix α φ =
      Matrix.diagonal fun n ↦ (α n : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I) := (rfl)

/-- Practical reflecting beamforming matrix with phase-dependent element amplitudes governed by
`practicalAmplitude κ_min ξ ϑ`. -/
def practicalRBM {N : ℕ} (κ_min ξ ϑ : ℝ) (φ : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  reflectingBeamformingMatrix (fun n ↦ practicalAmplitude κ_min ξ ϑ (φ n)) φ

/-- Definitional expansion of `practicalRBM`. -/
theorem practicalRBM_def {N : ℕ} (κ_min ξ ϑ : ℝ) (φ : Fin N → ℝ) :
    practicalRBM κ_min ξ ϑ φ =
      reflectingBeamformingMatrix (fun n ↦ practicalAmplitude κ_min ξ ϑ (φ n)) φ := (rfl)

private lemma star_complex_exp_mul_self (a φ : ℝ) :
    star ((a : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
        ((a : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
      ((a ^ 2 : ℝ) : ℂ) := by
  have hstar : star ((a : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
      (a : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I)) := by
    rw [star_mul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_comm, mul_neg]
  rw [hstar]
  calc ((a : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I))) *
        ((a : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
      = ((a : ℂ) * (a : ℂ)) *
          (Complex.exp (-((φ : ℂ) * Complex.I)) * Complex.exp ((φ : ℂ) * Complex.I)) := by ring
    _ = ((a ^ 2 : ℝ) : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I) + (φ : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; push_cast; ring
    _ = ((a ^ 2 : ℝ) : ℂ) := by simp

/-- The Hermitian Gram product `Θᴴ * Θ` of a reflecting beamforming matrix is the diagonal
matrix of squared element amplitudes. -/
theorem conjTranspose_mul_reflectingBeamformingMatrix {N : ℕ} (α φ : Fin N → ℝ) :
    (reflectingBeamformingMatrix α φ)ᴴ * reflectingBeamformingMatrix α φ =
      Matrix.diagonal fun n ↦ ((α n ^ 2 : ℝ) : ℂ) := by
  rw [reflectingBeamformingMatrix_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1
  funext n
  exact star_complex_exp_mul_self (α n) (φ n)

/-- The product `Θ * Θᴴ` of a reflecting beamforming matrix equals `Θᴴ * Θ`, the diagonal matrix
of squared element amplitudes. -/
theorem reflectingBeamformingMatrix_mul_conjTranspose {N : ℕ} (α φ : Fin N → ℝ) :
    reflectingBeamformingMatrix α φ * (reflectingBeamformingMatrix α φ)ᴴ =
      Matrix.diagonal fun n ↦ ((α n ^ 2 : ℝ) : ℂ) := by
  rw [reflectingBeamformingMatrix_def, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1
  funext n
  rw [mul_comm]
  exact star_complex_exp_mul_self (α n) (φ n)

/-- Under unit amplitudes `α = 1`, `reflectingBeamformingMatrix α φ` satisfies `Θᴴ * Θ = 1`. -/
theorem reflectingBeamformingMatrix_unitary_of_one {N : ℕ} {α : Fin N → ℝ} (φ : Fin N → ℝ)
    (hα : α = 1) :
    (reflectingBeamformingMatrix α φ)ᴴ * reflectingBeamformingMatrix α φ = 1 := by
  subst hα
  rw [conjTranspose_mul_reflectingBeamformingMatrix]
  simp

/-- Under unit amplitudes `α = 1`, `reflectingBeamformingMatrix α φ` satisfies `Θ * Θᴴ = 1`. -/
theorem reflectingBeamformingMatrix_mul_conjTranspose_eq_one_of_one {N : ℕ} {α : Fin N → ℝ}
    (φ : Fin N → ℝ) (hα : α = 1) :
    reflectingBeamformingMatrix α φ * (reflectingBeamformingMatrix α φ)ᴴ = 1 := by
  subst hα
  rw [reflectingBeamformingMatrix_mul_conjTranspose]
  simp

/-- Hermitian Gram matrix identity for `practicalRBM`. -/
theorem practicalRBM_conjTranspose_mul {N : ℕ} (κ_min ξ ϑ : ℝ) (φ : Fin N → ℝ) :
    (practicalRBM κ_min ξ ϑ φ)ᴴ * practicalRBM κ_min ξ ϑ φ =
      Matrix.diagonal fun n ↦ ((practicalAmplitude κ_min ξ ϑ (φ n) ^ 2 : ℝ) : ℂ) :=
  conjTranspose_mul_reflectingBeamformingMatrix _ φ

/-- Right Hermitian Gram matrix identity for `practicalRBM`. -/
theorem practicalRBM_mul_conjTranspose {N : ℕ} (κ_min ξ ϑ : ℝ) (φ : Fin N → ℝ) :
    practicalRBM κ_min ξ ϑ φ * (practicalRBM κ_min ξ ϑ φ)ᴴ =
      Matrix.diagonal fun n ↦ ((practicalAmplitude κ_min ξ ϑ (φ n) ^ 2 : ℝ) : ℂ) :=
  reflectingBeamformingMatrix_mul_conjTranspose _ φ

private lemma diagonal_ofReal_le_diagonal_ofReal {N : ℕ} {a b : Fin N → ℝ}
    (h : ∀ n, a n ≤ b n) :
    Matrix.diagonal (fun n ↦ (a n : ℂ)) ≤ Matrix.diagonal (fun n ↦ (b n : ℂ)) := by
  rw [Matrix.le_iff, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
  intro n
  rw [← Complex.ofReal_sub]
  exact_mod_cast sub_nonneg.mpr (h n)

/-- Under `0 ≤ κ_min ≤ 1` and `0 ≤ ξ`, `(practicalRBM κ_min ξ ϑ φ)ᴴ * practicalRBM κ_min ξ ϑ φ`
is bounded above by the identity matrix in the Loewner order. -/
theorem practicalRBM_conjTranspose_mul_le_one {N : ℕ} {κ_min ξ ϑ : ℝ}
    (hκ₀ : 0 ≤ κ_min) (hκ₁ : κ_min ≤ 1) (hξ : 0 ≤ ξ) (φ : Fin N → ℝ) :
    (practicalRBM κ_min ξ ϑ φ)ᴴ * practicalRBM κ_min ξ ϑ φ ≤ 1 := by
  rw [practicalRBM_conjTranspose_mul, ← Matrix.diagonal_one]
  refine diagonal_ofReal_le_diagonal_ofReal fun n ↦ ?_
  have hmem := practicalAmplitude_mem_unitInterval (ϑ := ϑ) (φ := φ n) hκ₀ hκ₁ hξ
  nlinarith [hmem.1, hmem.2]

/-- Under `0 ≤ κ_min ≤ 1` and `0 ≤ ξ`, `practicalRBM κ_min ξ ϑ φ * (practicalRBM κ_min ξ ϑ φ)ᴴ`
is bounded above by the identity matrix in the Loewner order. -/
theorem practicalRBM_mul_conjTranspose_le_one {N : ℕ} {κ_min ξ ϑ : ℝ}
    (hκ₀ : 0 ≤ κ_min) (hκ₁ : κ_min ≤ 1) (hξ : 0 ≤ ξ) (φ : Fin N → ℝ) :
    practicalRBM κ_min ξ ϑ φ * (practicalRBM κ_min ξ ϑ φ)ᴴ ≤ 1 := by
  rw [practicalRBM_mul_conjTranspose, ← practicalRBM_conjTranspose_mul]
  exact practicalRBM_conjTranspose_mul_le_one hκ₀ hκ₁ hξ φ

/-- Loewner-order monotonicity of `(practicalRBM κ_min ξ ϑ φ)ᴴ * practicalRBM κ_min ξ ϑ φ` in
`κ_min` when `0 ≤ κ₁ ≤ κ₂` and `0 ≤ ξ`. -/
theorem practicalRBM_conjTranspose_mul_mono_kappa {N : ℕ} {κ₁ κ₂ ξ ϑ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hκ : κ₁ ≤ κ₂) (hξ : 0 ≤ ξ) (φ : Fin N → ℝ) :
    (practicalRBM κ₁ ξ ϑ φ)ᴴ * practicalRBM κ₁ ξ ϑ φ ≤
      (practicalRBM κ₂ ξ ϑ φ)ᴴ * practicalRBM κ₂ ξ ϑ φ := by
  rw [practicalRBM_conjTranspose_mul, practicalRBM_conjTranspose_mul]
  refine diagonal_ofReal_le_diagonal_ofReal fun n ↦ ?_
  have h0 : 0 ≤ practicalAmplitude κ₁ ξ ϑ (φ n) := practicalAmplitude_nonneg hκ₁ hξ
  have hle : practicalAmplitude κ₁ ξ ϑ (φ n) ≤ practicalAmplitude κ₂ ξ ϑ (φ n) :=
    practicalAmplitude_mono_kappa hκ hξ
  nlinarith

/-- Loewner-order antitonicity of `(practicalRBM κ_min ξ ϑ φ)ᴴ * practicalRBM κ_min ξ ϑ φ` in
`ξ` when `0 ≤ κ_min ≤ 1` and `0 ≤ ξ₁ ≤ ξ₂`. -/
theorem practicalRBM_conjTranspose_mul_anti_xi {N : ℕ} {κ_min ξ₁ ξ₂ ϑ : ℝ}
    (hκ₀ : 0 ≤ κ_min) (hκ₁ : κ_min ≤ 1) (hξ₁ : 0 ≤ ξ₁) (hξ : ξ₁ ≤ ξ₂) (φ : Fin N → ℝ) :
    (practicalRBM κ_min ξ₂ ϑ φ)ᴴ * practicalRBM κ_min ξ₂ ϑ φ ≤
      (practicalRBM κ_min ξ₁ ϑ φ)ᴴ * practicalRBM κ_min ξ₁ ϑ φ := by
  rw [practicalRBM_conjTranspose_mul, practicalRBM_conjTranspose_mul]
  refine diagonal_ofReal_le_diagonal_ofReal fun n ↦ ?_
  have h0 : 0 ≤ practicalAmplitude κ_min ξ₂ ϑ (φ n) :=
    practicalAmplitude_nonneg hκ₀ (hξ₁.trans hξ)
  have hle : practicalAmplitude κ_min ξ₂ ϑ (φ n) ≤ practicalAmplitude κ_min ξ₁ ϑ (φ n) :=
    practicalAmplitude_anti_xi hκ₁ hξ₁ hξ
  nlinarith

/-- For `0 ≤ ξ`, `practicalRBM κ_min ξ ϑ` is continuous in the phase-shift profile `φ`. -/
theorem continuous_practicalRBM {N : ℕ} (κ_min : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ) (ϑ : ℝ) :
    Continuous (practicalRBM (N := N) κ_min ξ ϑ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hdiag : (fun φ : Fin N → ℝ ↦ practicalRBM κ_min ξ ϑ φ i i) =
        fun φ ↦ (practicalAmplitude κ_min ξ ϑ (φ i) : ℂ) *
          Complex.exp ((φ i : ℂ) * Complex.I) := by
      ext φ
      simp [practicalRBM_def, reflectingBeamformingMatrix_def]
    rw [hdiag]
    have hamp : Continuous fun φ : Fin N → ℝ ↦ (practicalAmplitude κ_min ξ ϑ (φ i) : ℂ) :=
      Complex.continuous_ofReal.comp
        ((continuous_practicalAmplitude κ_min hξ ϑ).comp (continuous_apply i))
    have hexp : Continuous fun φ : Fin N → ℝ ↦ Complex.exp ((φ i : ℂ) * Complex.I) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const)
    exact hamp.mul hexp
  · have hoff : (fun φ : Fin N → ℝ ↦ practicalRBM κ_min ξ ϑ φ i j) = 0 := by
      ext φ
      simp [practicalRBM_def, reflectingBeamformingMatrix_def, Matrix.diagonal_apply_ne _ hij]
    rw [hoff]
    exact continuous_const

end ReflectingBeamformingMatrix

/-! ### 3GPP Path-loss model -/

section PathLoss

/-- Single-link large-scale path loss `C * d ^ (-ν)` for reference loss `C`, distance `d`, and
path-loss exponent `ν`. -/
def linkPathLoss (C d ν : ℝ) : ℝ :=
  C * d ^ (-ν)

/-- Definitional expansion of `linkPathLoss`. -/
theorem linkPathLoss_def (C d ν : ℝ) :
    linkPathLoss C d ν = C * d ^ (-ν) := (rfl)

/-- Overall cascaded path loss across the transmitter-to-IRS and IRS-to-receiver links. -/
def cascadedPathLoss (C₁ d₁ ν₁ C₂ d₂ ν₂ : ℝ) : ℝ :=
  linkPathLoss C₁ d₁ ν₁ * linkPathLoss C₂ d₂ ν₂

/-- Definitional expansion of `cascadedPathLoss`. -/
theorem cascadedPathLoss_def (C₁ d₁ ν₁ C₂ d₂ ν₂ : ℝ) :
    cascadedPathLoss C₁ d₁ ν₁ C₂ d₂ ν₂ = linkPathLoss C₁ d₁ ν₁ * linkPathLoss C₂ d₂ ν₂ := (rfl)

/-- `linkPathLoss C d ν` is strictly positive whenever `0 < C` and `0 < d`. -/
theorem linkPathLoss_pos {C d ν : ℝ} (hC : 0 < C) (hd : 0 < d) :
    0 < linkPathLoss C d ν :=
  mul_pos hC (Real.rpow_pos_of_pos hd (-ν))

/-- `linkPathLoss C d ν` is nonnegative whenever `0 ≤ C` and `0 ≤ d`. -/
theorem linkPathLoss_nonneg {C d ν : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d) :
    0 ≤ linkPathLoss C d ν :=
  mul_nonneg hC (Real.rpow_nonneg hd (-ν))

/-- `cascadedPathLoss` is strictly positive when both reference gains and distances are
positive. -/
theorem cascadedPathLoss_pos {C₁ d₁ ν₁ C₂ d₂ ν₂ : ℝ}
    (hC₁ : 0 < C₁) (hd₁ : 0 < d₁) (hC₂ : 0 < C₂) (hd₂ : 0 < d₂) :
    0 < cascadedPathLoss C₁ d₁ ν₁ C₂ d₂ ν₂ :=
  mul_pos (linkPathLoss_pos hC₁ hd₁) (linkPathLoss_pos hC₂ hd₂)

/-- `cascadedPathLoss` is nonnegative when both reference gains and distances are
nonnegative. -/
theorem cascadedPathLoss_nonneg {C₁ d₁ ν₁ C₂ d₂ ν₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hd₁ : 0 ≤ d₁) (hC₂ : 0 ≤ C₂) (hd₂ : 0 ≤ d₂) :
    0 ≤ cascadedPathLoss C₁ d₁ ν₁ C₂ d₂ ν₂ :=
  mul_nonneg (linkPathLoss_nonneg hC₁ hd₁) (linkPathLoss_nonneg hC₂ hd₂)

/-- `linkPathLoss` is antitone in distance `d > 0` when `0 ≤ C` and `0 ≤ ν`. -/
theorem linkPathLoss_anti_distance {C d₁ d₂ ν : ℝ}
    (hC : 0 ≤ C) (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) (hν : 0 ≤ ν) :
    linkPathLoss C d₂ ν ≤ linkPathLoss C d₁ ν := by
  rw [linkPathLoss_def, linkPathLoss_def]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hd₁ hd (neg_nonpos.mpr hν)) hC

/-- `linkPathLoss` is antitone in the path-loss exponent `ν` when `0 ≤ C` and `1 ≤ d`. -/
theorem linkPathLoss_anti_exponent {C d ν₁ ν₂ : ℝ}
    (hC : 0 ≤ C) (hd : 1 ≤ d) (hν : ν₁ ≤ ν₂) :
    linkPathLoss C d ν₂ ≤ linkPathLoss C d ν₁ := by
  rw [linkPathLoss_def, linkPathLoss_def]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hd (neg_le_neg hν)) hC

/-- `cascadedPathLoss` is antitone in both link distances when `0 ≤ C₁, C₂`, `0 < d₁, d₂`,
and `0 ≤ ν₁, ν₂`. -/
theorem cascadedPathLoss_anti_distance {C₁ d₁ d₁' ν₁ C₂ d₂ d₂' ν₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hd₁ : 0 < d₁) (hd₁' : d₁ ≤ d₁') (hν₁ : 0 ≤ ν₁)
    (hC₂ : 0 ≤ C₂) (hd₂ : 0 < d₂) (hd₂' : d₂ ≤ d₂') (hν₂ : 0 ≤ ν₂) :
    cascadedPathLoss C₁ d₁' ν₁ C₂ d₂' ν₂ ≤ cascadedPathLoss C₁ d₁ ν₁ C₂ d₂ ν₂ :=
  mul_le_mul
    (linkPathLoss_anti_distance hC₁ hd₁ hd₁' hν₁)
    (linkPathLoss_anti_distance hC₂ hd₂ hd₂' hν₂)
    (linkPathLoss_nonneg hC₂ (hd₂.trans_le hd₂').le)
    (linkPathLoss_nonneg hC₁ hd₁.le)

/-- `cascadedPathLoss` is antitone in both path-loss exponents when `0 ≤ C₁, C₂` and
`1 ≤ d₁, d₂`. -/
theorem cascadedPathLoss_anti_exponent {C₁ d₁ ν₁ ν₁' C₂ d₂ ν₂ ν₂' : ℝ}
    (hC₁ : 0 ≤ C₁) (hd₁ : 1 ≤ d₁) (hν₁ : ν₁ ≤ ν₁')
    (hC₂ : 0 ≤ C₂) (hd₂ : 1 ≤ d₂) (hν₂ : ν₂ ≤ ν₂') :
    cascadedPathLoss C₁ d₁ ν₁' C₂ d₂ ν₂' ≤ cascadedPathLoss C₁ d₁ ν₁ C₂ d₂ ν₂ :=
  mul_le_mul
    (linkPathLoss_anti_exponent hC₁ hd₁ hν₁)
    (linkPathLoss_anti_exponent hC₂ hd₂ hν₂)
    (linkPathLoss_nonneg hC₂ (zero_le_one.trans hd₂))
    (linkPathLoss_nonneg hC₁ (zero_le_one.trans hd₁))

end PathLoss

/-! ### Kronecker correlated Rayleigh channels and received signal -/

section Channels

/-- Law of a `p × n` complex matrix with i.i.d. `C N(0, 1)` entries (unit variance per complex
entry), obtained by scaling `ProbabilityTheory.stdComplexMatrixMeasure p n` by `(√2)⁻¹`. -/
def unitComplexMatrixMeasure (p n : ℕ) : Measure (Matrix (Fin p) (Fin n) ℂ) :=
  (ProbabilityTheory.stdComplexMatrixMeasure p n).map fun X ↦ ((Real.sqrt 2)⁻¹ : ℂ) • X

/-- Definitional expansion of `unitComplexMatrixMeasure`. -/
theorem unitComplexMatrixMeasure_def (p n : ℕ) :
    unitComplexMatrixMeasure p n =
      (ProbabilityTheory.stdComplexMatrixMeasure p n).map fun X ↦
        ((Real.sqrt 2)⁻¹ : ℂ) • X := (rfl)

private lemma measurable_scale_unitComplexMatrix (p n : ℕ) :
    Measurable (fun X : Matrix (Fin p) (Fin n) ℂ ↦ ((Real.sqrt 2)⁻¹ : ℂ) • X) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  exact measurable_const.mul (measurable_matrix_entry i j)

private lemma measurable_mul_right_matrix {p n : ℕ} (V : Matrix (Fin n) (Fin n) ℂ) :
    Measurable fun A : Matrix (Fin p) (Fin n) ℂ ↦ A * V := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    (measurable_matrix_entry i k).mul measurable_const

private lemma measurable_mul_left_matrix {p n : ℕ} (U : Matrix (Fin p) (Fin p) ℂ) :
    Measurable fun A : Matrix (Fin p) (Fin n) ℂ ↦ U * A := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.mul (measurable_matrix_entry k j)

/-- `unitComplexMatrixMeasure p n` is a probability measure. -/
instance isProbabilityMeasure_unitComplexMatrixMeasure (p n : ℕ) :
    IsProbabilityMeasure (unitComplexMatrixMeasure p n) :=
  ⟨by rw [unitComplexMatrixMeasure_def,
      Measure.map_apply (measurable_scale_unitComplexMatrix p n) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Right unitary invariance of `unitComplexMatrixMeasure p n`: multiplying on the right by a
unitary matrix `V` (`Vᴴ * V = 1`) preserves the measure. -/
theorem unitComplexMatrixMeasure_map_mul_right {p n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : Vᴴ * V = 1) :
    (unitComplexMatrixMeasure p n).map (· * V) = unitComplexMatrixMeasure p n := by
  let s : Matrix (Fin p) (Fin n) ℂ → Matrix (Fin p) (Fin n) ℂ :=
    fun X ↦ ((Real.sqrt 2)⁻¹ : ℂ) • X
  have hs : Measurable s := measurable_scale_unitComplexMatrix p n
  have hcomm : (· * V) ∘ s = s ∘ (· * V) := funext fun X ↦ Matrix.smul_mul _ X V
  have hstd : (stdComplexMatrixMeasure p n).map (· * V) = stdComplexMatrixMeasure p n := by
    rw [stdComplexMatrixMeasure_eq_matMeasure]
    exact map_mul_right_matMeasure (μ₀ := stdComplexGaussian)
      (fun m U hU ↦ by rw [← stdComplexVecMeasure_def]; exact map_mulVec_stdComplexVecMeasure hU)
      hV
  rw [unitComplexMatrixMeasure_def, Measure.map_map (measurable_mul_right_matrix V) hs, hcomm,
    ← Measure.map_map hs (measurable_mul_right_matrix V), hstd]

/-- Left unitary invariance of `unitComplexMatrixMeasure p n`: multiplying on the left by a
unitary matrix `U` (`Uᴴ * U = 1`) preserves the measure. -/
theorem unitComplexMatrixMeasure_map_mul_left {p n : ℕ} {U : Matrix (Fin p) (Fin p) ℂ}
    (hU : Uᴴ * U = 1) :
    (unitComplexMatrixMeasure p n).map (U * ·) = unitComplexMatrixMeasure p n := by
  let s : Matrix (Fin p) (Fin n) ℂ → Matrix (Fin p) (Fin n) ℂ :=
    fun X ↦ ((Real.sqrt 2)⁻¹ : ℂ) • X
  have hs : Measurable s := measurable_scale_unitComplexMatrix p n
  have hcomm : (U * ·) ∘ s = s ∘ (U * ·) := funext fun X ↦ Matrix.mul_smul U _ X
  have hstd : (stdComplexMatrixMeasure p n).map (U * ·) = stdComplexMatrixMeasure p n := by
    rw [stdComplexMatrixMeasure_eq_matMeasure]
    exact map_mul_left_matMeasure (μ₀ := stdComplexGaussian)
      (fun m W hW ↦ by rw [← stdComplexVecMeasure_def]; exact map_mulVec_stdComplexVecMeasure hW)
      hU
  rw [unitComplexMatrixMeasure_def, Measure.map_map (measurable_mul_left_matrix U) hs, hcomm,
    ← Measure.map_map hs (measurable_mul_left_matrix U), hstd]

/-- Kronecker-correlated channel matrix `R^{1/2} X T^{1/2}` formed from receive correlation
`R`, transmit correlation `T`, and fast-fading matrix `X`. -/
def kroneckerChannel {p q : ℕ} (R : Matrix (Fin p) (Fin p) ℂ) (T : Matrix (Fin q) (Fin q) ℂ)
    (X : Matrix (Fin p) (Fin q) ℂ) : Matrix (Fin p) (Fin q) ℂ :=
  CFC.sqrt R * X * CFC.sqrt T

/-- Definitional expansion of `kroneckerChannel`. -/
theorem kroneckerChannel_def {p q : ℕ} (R : Matrix (Fin p) (Fin p) ℂ)
    (T : Matrix (Fin q) (Fin q) ℂ) (X : Matrix (Fin p) (Fin q) ℂ) :
    kroneckerChannel R T X = CFC.sqrt R * X * CFC.sqrt T := (rfl)

/-- Effective cascaded IRS-assisted MIMO channel `H₂ Θ H₁`. -/
def cascadedChannel {K N M : ℕ} (H₁ : Matrix (Fin N) (Fin M) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H₂ : Matrix (Fin K) (Fin N) ℂ) :
    Matrix (Fin K) (Fin M) ℂ :=
  H₂ * Θ * H₁

/-- Definitional expansion of `cascadedChannel`. -/
theorem cascadedChannel_def {K N M : ℕ} (H₁ : Matrix (Fin N) (Fin M) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H₂ : Matrix (Fin K) (Fin N) ℂ) :
    cascadedChannel H₁ Θ H₂ = H₂ * Θ * H₁ := (rfl)

/-- Received signal vector `y = H₂ Θ H₁ x + z` for transmit vector `x` and noise vector `z`. -/
def receivedSignal {K N M : ℕ} (H₁ : Matrix (Fin N) (Fin M) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H₂ : Matrix (Fin K) (Fin N) ℂ)
    (x : Fin M → ℂ) (z : Fin K → ℂ) : Fin K → ℂ :=
  (cascadedChannel H₁ Θ H₂).mulVec x + z

/-- Definitional expansion of `receivedSignal`. -/
theorem receivedSignal_def {K N M : ℕ} (H₁ : Matrix (Fin N) (Fin M) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H₂ : Matrix (Fin K) (Fin N) ℂ)
    (x : Fin M → ℂ) (z : Fin K → ℂ) :
    receivedSignal H₁ Θ H₂ x z = (cascadedChannel H₁ Θ H₂).mulVec x + z := (rfl)

/-- Expansion of `receivedSignal` as sequential matrix-vector multiplications. -/
theorem receivedSignal_eq {K N M : ℕ} (H₁ : Matrix (Fin N) (Fin M) ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (H₂ : Matrix (Fin K) (Fin N) ℂ)
    (x : Fin M → ℂ) (z : Fin K → ℂ) :
    receivedSignal H₁ Θ H₂ x z = H₂ *ᵥ (Θ *ᵥ (H₁ *ᵥ x)) + z := by
  rw [receivedSignal_def, cascadedChannel_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- For any inner matrix `Q`, `kroneckerChannel R T X * Q * (kroneckerChannel R T X)ᴴ` equals
the `CFC.sqrt R` sandwich of `X * (CFC.sqrt T * Q * CFC.sqrt T) * Xᴴ`. -/
theorem kroneckerChannel_mul_mul_conjTranspose {p q : ℕ}
    (R : Matrix (Fin p) (Fin p) ℂ) (T : Matrix (Fin q) (Fin q) ℂ)
    (X : Matrix (Fin p) (Fin q) ℂ) (Q : Matrix (Fin q) (Fin q) ℂ) :
    kroneckerChannel R T X * Q * (kroneckerChannel R T X)ᴴ =
      CFC.sqrt R * (X * (CFC.sqrt T * Q * CFC.sqrt T) * Xᴴ) * CFC.sqrt R := by
  have hR : (CFC.sqrt R)ᴴ = CFC.sqrt R :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg R)).isHermitian.eq
  have hT : (CFC.sqrt T)ᴴ = CFC.sqrt T :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg T)).isHermitian.eq
  rw [kroneckerChannel_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hR, hT]
  simp only [Matrix.mul_assoc]

/-- Hermitian-sandwich congruence for the Kronecker channel Gram matrix: when `T` is positive
semidefinite, `kroneckerChannel R T X * (kroneckerChannel R T X)ᴴ` equals
`CFC.sqrt R * (X * T * Xᴴ) * CFC.sqrt R`. -/
theorem kroneckerChannel_mul_conjTranspose {p q : ℕ}
    (R : Matrix (Fin p) (Fin p) ℂ) {T : Matrix (Fin q) (Fin q) ℂ}
    (hT : T.PosSemidef) (X : Matrix (Fin p) (Fin q) ℂ) :
    kroneckerChannel R T X * (kroneckerChannel R T X)ᴴ =
      CFC.sqrt R * (X * T * Xᴴ) * CFC.sqrt R := by
  have h := kroneckerChannel_mul_mul_conjTranspose R T X 1
  rw [Matrix.mul_one, Matrix.mul_one, CFC.sqrt_mul_sqrt_self T hT.nonneg] at h
  exact h

/-- Dual Hermitian-sandwich congruence for `(kroneckerChannel R T X)ᴴ * kroneckerChannel R T X`
when `R` is positive semidefinite. -/
theorem conjTranspose_mul_kroneckerChannel {p q : ℕ}
    {R : Matrix (Fin p) (Fin p) ℂ} (hR : R.PosSemidef)
    (T : Matrix (Fin q) (Fin q) ℂ) (X : Matrix (Fin p) (Fin q) ℂ) :
    (kroneckerChannel R T X)ᴴ * kroneckerChannel R T X =
      CFC.sqrt T * (Xᴴ * R * X) * CFC.sqrt T := by
  have hT : (CFC.sqrt T)ᴴ = CFC.sqrt T :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg T)).isHermitian.eq
  have hR_herm : (CFC.sqrt R)ᴴ = CFC.sqrt R :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg R)).isHermitian.eq
  rw [kroneckerChannel_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hT, hR_herm]
  calc CFC.sqrt T * (Xᴴ * CFC.sqrt R) * (CFC.sqrt R * X * CFC.sqrt T)
      = CFC.sqrt T * (Xᴴ * (CFC.sqrt R * CFC.sqrt R) * X) * CFC.sqrt T := by
          simp only [Matrix.mul_assoc]
    _ = CFC.sqrt T * (Xᴴ * R * X) * CFC.sqrt T := by
          rw [CFC.sqrt_mul_sqrt_self R hR.nonneg]

/-- `kroneckerChannel R T X * (kroneckerChannel R T X)ᴴ` is Hermitian. -/
theorem isHermitian_kroneckerChannel_mul_conjTranspose {p q : ℕ}
    (R : Matrix (Fin p) (Fin p) ℂ) (T : Matrix (Fin q) (Fin q) ℂ)
    (X : Matrix (Fin p) (Fin q) ℂ) :
    (kroneckerChannel R T X * (kroneckerChannel R T X)ᴴ).IsHermitian :=
  Matrix.isHermitian_mul_conjTranspose_self _

/-- `kroneckerChannel R T X * (kroneckerChannel R T X)ᴴ` is positive semidefinite. -/
theorem posSemidef_kroneckerChannel_mul_conjTranspose {p q : ℕ}
    (R : Matrix (Fin p) (Fin p) ℂ) (T : Matrix (Fin q) (Fin q) ℂ)
    (X : Matrix (Fin p) (Fin q) ℂ) :
    (kroneckerChannel R T X * (kroneckerChannel R T X)ᴴ).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

/-- `(kroneckerChannel R T X)ᴴ * kroneckerChannel R T X` is positive semidefinite. -/
theorem posSemidef_conjTranspose_mul_kroneckerChannel {p q : ℕ}
    (R : Matrix (Fin p) (Fin p) ℂ) (T : Matrix (Fin q) (Fin q) ℂ)
    (X : Matrix (Fin p) (Fin q) ℂ) :
    ((kroneckerChannel R T X)ᴴ * kroneckerChannel R T X).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

/-- If `Q` is Hermitian, then `kroneckerChannel R T X * Q * (kroneckerChannel R T X)ᴴ` is
Hermitian. -/
theorem isHermitian_kroneckerChannel_mul_mul_conjTranspose {p q : ℕ}
    (R : Matrix (Fin p) (Fin p) ℂ) (T : Matrix (Fin q) (Fin q) ℂ)
    (X : Matrix (Fin p) (Fin q) ℂ) {Q : Matrix (Fin q) (Fin q) ℂ}
    (hQ : Q.IsHermitian) :
    (kroneckerChannel R T X * Q * (kroneckerChannel R T X)ᴴ).IsHermitian :=
  Matrix.isHermitian_mul_mul_conjTranspose _ hQ

/-- If `Q` is positive semidefinite, then `kroneckerChannel R T X * Q * (kroneckerChannel R T X)ᴴ`
is positive semidefinite. -/
theorem posSemidef_kroneckerChannel_mul_mul_conjTranspose {p q : ℕ}
    (R : Matrix (Fin p) (Fin p) ℂ) (T : Matrix (Fin q) (Fin q) ℂ)
    (X : Matrix (Fin p) (Fin q) ℂ) {Q : Matrix (Fin q) (Fin q) ℂ}
    (hQ : Q.PosSemidef) :
    (kroneckerChannel R T X * Q * (kroneckerChannel R T X)ᴴ).PosSemidef :=
  hQ.mul_mul_conjTranspose_same _

/-- When `R = T` and `X` is Hermitian, `kroneckerChannel R R X` is Hermitian. -/
theorem isHermitian_kroneckerChannel_self {p : ℕ}
    (R : Matrix (Fin p) (Fin p) ℂ) {X : Matrix (Fin p) (Fin p) ℂ} (hX : X.IsHermitian) :
    (kroneckerChannel R R X).IsHermitian :=
  Matrix.isHermitian_sqrt_mul_mul_sqrt R hX

/-- When `R` is positive semidefinite, the Sylvester determinant identity moves `CFC.sqrt R` to a
single right factor `R` inside `det (1 + c • (kroneckerChannel R T X * Q * ...))`. -/
theorem det_one_add_smul_kroneckerChannel_mul_mul_conjTranspose {p q : ℕ}
    {R : Matrix (Fin p) (Fin p) ℂ} (hR : R.PosSemidef) (T : Matrix (Fin q) (Fin q) ℂ)
    (X : Matrix (Fin p) (Fin q) ℂ) (Q : Matrix (Fin q) (Fin q) ℂ) (c : ℂ) :
    (1 + c • (kroneckerChannel R T X * Q * (kroneckerChannel R T X)ᴴ)).det =
      (1 + c • (X * (CFC.sqrt T * Q * CFC.sqrt T) * Xᴴ * R)).det := by
  rw [kroneckerChannel_mul_mul_conjTranspose]
  have h := hR.det_one_sub_smul_sqrt_mul_mul_sqrt_eq_det_one_sub_smul_mul
    (X * (CFC.sqrt T * Q * CFC.sqrt T) * Xᴴ) (-c)
  simpa only [neg_smul, sub_neg_eq_add] using h

/-- `cascadedChannel H₁ Θ H₂ * (cascadedChannel H₁ Θ H₂)ᴴ` is Hermitian. -/
theorem isHermitian_cascadedChannel_mul_conjTranspose {K N M : ℕ}
    (H₁ : Matrix (Fin N) (Fin M) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H₂ : Matrix (Fin K) (Fin N) ℂ) :
    (cascadedChannel H₁ Θ H₂ * (cascadedChannel H₁ Θ H₂)ᴴ).IsHermitian :=
  Matrix.isHermitian_mul_conjTranspose_self _

/-- `cascadedChannel H₁ Θ H₂ * (cascadedChannel H₁ Θ H₂)ᴴ` is positive semidefinite. -/
theorem posSemidef_cascadedChannel_mul_conjTranspose {K N M : ℕ}
    (H₁ : Matrix (Fin N) (Fin M) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H₂ : Matrix (Fin K) (Fin N) ℂ) :
    (cascadedChannel H₁ Θ H₂ * (cascadedChannel H₁ Θ H₂)ᴴ).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

/-- If `Q` is positive semidefinite, then
`cascadedChannel H₁ Θ H₂ * Q * (cascadedChannel H₁ Θ H₂)ᴴ` is positive semidefinite. -/
theorem posSemidef_cascadedChannel_mul_mul_conjTranspose {K N M : ℕ}
    (H₁ : Matrix (Fin N) (Fin M) ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    (H₂ : Matrix (Fin K) (Fin N) ℂ) {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.PosSemidef) :
    (cascadedChannel H₁ Θ H₂ * Q * (cascadedChannel H₁ Θ H₂)ᴴ).PosSemidef :=
  hQ.mul_mul_conjTranspose_same _

/-- Under `0 ≤ κ_min ≤ 1` and `0 ≤ ξ`, inserting `practicalRBM` reduces `(Θ * H₁)ᴴ * (Θ * H₁)`
below `H₁ᴴ * H₁` in the Loewner order. -/
theorem conjTranspose_mul_practicalRBM_mul_le {N M : ℕ}
    (H₁ : Matrix (Fin N) (Fin M) ℂ) {κ_min ξ ϑ : ℝ}
    (hκ₀ : 0 ≤ κ_min) (hκ₁ : κ_min ≤ 1) (hξ : 0 ≤ ξ) (φ : Fin N → ℝ) :
    (practicalRBM κ_min ξ ϑ φ * H₁)ᴴ * (practicalRBM κ_min ξ ϑ φ * H₁) ≤ H₁ᴴ * H₁ := by
  have hle : (practicalRBM κ_min ξ ϑ φ)ᴴ * practicalRBM κ_min ξ ϑ φ ≤ 1 :=
    practicalRBM_conjTranspose_mul_le_one hκ₀ hκ₁ hξ φ
  rw [Matrix.le_iff] at hle ⊢
  have hsub : H₁ᴴ * H₁ - (practicalRBM κ_min ξ ϑ φ * H₁)ᴴ * (practicalRBM κ_min ξ ϑ φ * H₁) =
      H₁ᴴ * (1 - (practicalRBM κ_min ξ ϑ φ)ᴴ * practicalRBM κ_min ξ ϑ φ) * H₁ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hsub]
  exact hle.conjTranspose_mul_mul_same H₁

end Channels

end Papers.arxiv_2112_02311
