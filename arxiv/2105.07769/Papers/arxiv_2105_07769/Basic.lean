module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Milano, "Complex Frequency",
   arXiv:2105.07769 (v1), https://arxiv.org/abs/2105.07769, DOI:
   https://doi.org/10.1109/TPWRS.2021.3107501. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complex Frequency: Core Definitions and Static Power-Flow Identities

This module defines the fundamental mathematical quantities of Milano's complex-frequency
framework for AC transmission networks on canonical Mathlib types (`Fin n`, `ℝ`, `ℂ`,
`Matrix (Fin n) (Fin n) ℂ`), and establishes their static algebraic and differential identities.

## Main declarations

* `Papers.arxiv_2105_07769.rotatingFramePhase`,
  `Papers.arxiv_2105_07769.hasDerivAt_rotatingFramePhase`,
  `Papers.arxiv_2105_07769.ieee118Frequency`, and
  `Papers.arxiv_2105_07769.ieee118Frequency_eq_phase_shift`: the rotating $\mathrm{dq}$-frame
  phase difference $\theta_h(t) = \vartheta_h(t) - \theta_o(t)$, angular frequency deviation
  $\omega_h(t) = \dot{\theta}_h(t) = \dot{\vartheta}_h(t) - \omega_o(t)$, and IEC/IEEE 60255-118-1
  signal frequency $f_h(t) = \frac{1}{2\pi} \dot{\vartheta}_h(t) = \frac{1}{2\pi} \dot{\theta}_h(t)
  + f_o$.
* `Papers.arxiv_2105_07769.parkMatrix`: the three-phase $\mathrm{dqo}$ Park transformation
  matrix $\mathbf{P}(\theta_o) \in \mathbb{R}^{3 \times 3}$, together with orthogonality
  (`parkMatrix_mul_transpose`, `parkMatrix_transpose_mul`) and action on balanced three-phase
  signals (`parkMatrix_mul_balanced_zero_axis`).
* `Papers.arxiv_2105_07769.hadamardVec`: componentwise Hadamard product of vectors, with
  diagonal-matrix equivalence `hadamardVec_eq_diagonal_mulVec`.
* `Papers.arxiv_2105_07769.polarVoltage` and `Papers.arxiv_2105_07769.busVoltage`: polar Park
  voltage phasors $\bar{v}_h = v_h (\cos \theta_h + \jmath \sin \theta_h)$.
* `Papers.arxiv_2105_07769.branchPower`, `Papers.arxiv_2105_07769.branchPowerMatrix`, and
  `Papers.arxiv_2105_07769.busComplexPower`: branch complex power flows $\bar{s}_{hk}$ and bus
  complex power injections $\bar{s}_h = \sum_{k=1}^n \bar{s}_{hk}$ with trigonometric expansions.
* `Papers.arxiv_2105_07769.complexLogCoord`, `Papers.arxiv_2105_07769.complexFreq`, and
  `Papers.arxiv_2105_07769.complexFreqOfDeriv`: logarithmic voltage-phase coordinate
  $\bar{\zeta}_h = \ln v_h + \jmath \theta_h$ and complex frequency
  $\bar{\eta}_h = \dot{\bar{\zeta}}_h = \varrho_h + \jmath \omega_h$.

## Source correspondence

Formalizes Section I (`sec:intr`, equation `(1)` / `eq:IEEE118`), Section II (`sec:background`,
equations `(2)`–`(11)` / `eq:st`–`eq:s`), and the static and logarithmic-coordinate definitions of
Section III (`sec:derivation`, equations `(16)`–`(20)` / `eq:pf`–`eq:q`, `(25)`–`(26)` /
`eq:u`–`eq:du`, `(29)` / `eq:e`, and `(33)`–`(34)` / `eq:etadot0`–`eq:etadot`) of Federico Milano,
*Complex Frequency*, `arXiv:2105.07769v1` (`freqcomplex.tex`, lines 208–868).

## Formalization Notes

None for the definitions and static identities in this module.
-/

public section

namespace Papers.arxiv_2105_07769

open Complex Real Matrix Finset

/-! ### Three-Phase Park Transformation -/

/-- Entrywise formula for the three-phase $\mathrm{dqo}$ Park transformation matrix. -/
@[expose] noncomputable def parkEntry (θ₀ : ℝ) (i j : Fin 3) : ℝ :=
  let φ := match j with
    | ⟨0, _⟩ => θ₀
    | ⟨1, _⟩ => θ₀ - 2 * Real.pi / 3
    | ⟨2, _⟩ => θ₀ + 2 * Real.pi / 3
  match i with
  | ⟨0, _⟩ => Real.sqrt (2 / 3) * Real.cos φ
  | ⟨1, _⟩ => Real.sqrt (2 / 3) * Real.sin φ
  | ⟨2, _⟩ => Real.sqrt (2 / 3) * (1 / Real.sqrt 2)

/-- The three-phase $\mathrm{dqo}$ Park transformation matrix $\mathbf{P}(\theta_o)$ for reference
angle $\theta_o \in \mathbb{R}$. -/
@[expose] noncomputable def parkMatrix (θ₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (parkEntry θ₀)

/-- Unfolding lemma for `parkMatrix`. -/
theorem parkMatrix_def (θ₀ : ℝ) :
    parkMatrix θ₀ = Matrix.of (parkEntry θ₀) :=
  rfl

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma cos_three_phase_sum (θ : ℝ) :
    Real.cos θ + Real.cos (θ - 2 * Real.pi / 3) + Real.cos (θ + 2 * Real.pi / 3) = 0 := by
  have h1 : Real.cos (θ - 2 * Real.pi / 3) + Real.cos (θ + 2 * Real.pi / 3) =
      2 * Real.cos θ * Real.cos (2 * Real.pi / 3) := by
    rw [Real.cos_sub, Real.cos_add]; ring
  rw [add_assoc, h1, cos_two_pi_div_three]
  ring

private lemma sin_three_phase_sum (θ : ℝ) :
    Real.sin θ + Real.sin (θ - 2 * Real.pi / 3) + Real.sin (θ + 2 * Real.pi / 3) = 0 := by
  have h1 : Real.sin (θ - 2 * Real.pi / 3) + Real.sin (θ + 2 * Real.pi / 3) =
      2 * Real.sin θ * Real.cos (2 * Real.pi / 3) := by
    rw [Real.sin_sub, Real.sin_add]; ring
  rw [add_assoc, h1, cos_two_pi_div_three]
  ring

private lemma cos_sq_three_phase_sum (θ : ℝ) :
    Real.cos θ ^ 2 + Real.cos (θ - 2 * Real.pi / 3) ^ 2 +
      Real.cos (θ + 2 * Real.pi / 3) ^ 2 = 3 / 2 := by
  have h := cos_three_phase_sum (2 * θ)
  have hd0 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  have hd1 : Real.cos (2 * θ - 2 * Real.pi / 3) =
      2 * Real.cos (θ + 2 * Real.pi / 3) ^ 2 - 1 := by
    have heq : 2 * θ - 2 * Real.pi / 3 = 2 * (θ + 2 * Real.pi / 3) - 2 * Real.pi := by ring
    rw [heq, Real.cos_sub_two_pi, Real.cos_two_mul]
  have hd2 : Real.cos (2 * θ + 2 * Real.pi / 3) =
      2 * Real.cos (θ - 2 * Real.pi / 3) ^ 2 - 1 := by
    have heq : 2 * θ + 2 * Real.pi / 3 = 2 * (θ - 2 * Real.pi / 3) + 2 * Real.pi := by ring
    rw [heq, Real.cos_add_two_pi, Real.cos_two_mul]
  linarith

private lemma sin_sq_three_phase_sum (θ : ℝ) :
    Real.sin θ ^ 2 + Real.sin (θ - 2 * Real.pi / 3) ^ 2 +
      Real.sin (θ + 2 * Real.pi / 3) ^ 2 = 3 / 2 := by
  have hc := cos_sq_three_phase_sum θ
  have h0 := Real.sin_sq_add_cos_sq θ
  have h1 := Real.sin_sq_add_cos_sq (θ - 2 * Real.pi / 3)
  have h2 := Real.sin_sq_add_cos_sq (θ + 2 * Real.pi / 3)
  linarith

private lemma cos_sin_three_phase_sum (θ : ℝ) :
    Real.cos θ * Real.sin θ + Real.cos (θ - 2 * Real.pi / 3) * Real.sin (θ - 2 * Real.pi / 3) +
      Real.cos (θ + 2 * Real.pi / 3) * Real.sin (θ + 2 * Real.pi / 3) = 0 := by
  have h := sin_three_phase_sum (2 * θ)
  have hs0 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have hs1 : Real.sin (2 * θ - 2 * Real.pi / 3) =
      2 * Real.sin (θ + 2 * Real.pi / 3) * Real.cos (θ + 2 * Real.pi / 3) := by
    have heq : 2 * θ - 2 * Real.pi / 3 = 2 * (θ + 2 * Real.pi / 3) - 2 * Real.pi := by ring
    rw [heq, Real.sin_sub_two_pi, Real.sin_two_mul]
  have hs2 : Real.sin (2 * θ + 2 * Real.pi / 3) =
      2 * Real.sin (θ - 2 * Real.pi / 3) * Real.cos (θ - 2 * Real.pi / 3) := by
    have heq : 2 * θ + 2 * Real.pi / 3 = 2 * (θ - 2 * Real.pi / 3) + 2 * Real.pi := by ring
    rw [heq, Real.sin_add_two_pi, Real.sin_two_mul]
  linarith

/-- The Park transformation matrix $\mathbf{P}(\theta_o)$ has orthonormal rows:
$\mathbf{P}(\theta_o) \mathbf{P}(\theta_o)^T = \mathbf{I}_3$. -/
theorem parkMatrix_mul_transpose (θ₀ : ℝ) :
    parkMatrix θ₀ * (parkMatrix θ₀)ᵀ = 1 := by
  ext i j
  rw [parkMatrix_def]
  have hsq3 : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 :=
    Real.mul_self_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
      Matrix.of_apply, parkEntry, Matrix.one_apply, ↓reduceIte]
  · have h := cos_sq_three_phase_sum θ₀
    calc Real.sqrt (2 / 3) * Real.cos θ₀ * (Real.sqrt (2 / 3) * Real.cos θ₀) +
          Real.sqrt (2 / 3) * Real.cos (θ₀ - 2 * Real.pi / 3) *
            (Real.sqrt (2 / 3) * Real.cos (θ₀ - 2 * Real.pi / 3)) +
          Real.sqrt (2 / 3) * Real.cos (θ₀ + 2 * Real.pi / 3) *
            (Real.sqrt (2 / 3) * Real.cos (θ₀ + 2 * Real.pi / 3))
        = (Real.sqrt (2 / 3) * Real.sqrt (2 / 3)) *
            (Real.cos θ₀ ^ 2 + Real.cos (θ₀ - 2 * Real.pi / 3) ^ 2 +
              Real.cos (θ₀ + 2 * Real.pi / 3) ^ 2) := by ring
      _ = 1 := by rw [hsq3, h]; norm_num
  · have h := cos_sin_three_phase_sum θ₀
    calc Real.sqrt (2 / 3) * Real.cos θ₀ * (Real.sqrt (2 / 3) * Real.sin θ₀) +
          Real.sqrt (2 / 3) * Real.cos (θ₀ - 2 * Real.pi / 3) *
            (Real.sqrt (2 / 3) * Real.sin (θ₀ - 2 * Real.pi / 3)) +
          Real.sqrt (2 / 3) * Real.cos (θ₀ + 2 * Real.pi / 3) *
            (Real.sqrt (2 / 3) * Real.sin (θ₀ + 2 * Real.pi / 3))
        = (Real.sqrt (2 / 3) * Real.sqrt (2 / 3)) *
            (Real.cos θ₀ * Real.sin θ₀ +
              Real.cos (θ₀ - 2 * Real.pi / 3) * Real.sin (θ₀ - 2 * Real.pi / 3) +
              Real.cos (θ₀ + 2 * Real.pi / 3) * Real.sin (θ₀ + 2 * Real.pi / 3)) := by ring
      _ = 0 := by rw [h]; ring
  · have h := cos_three_phase_sum θ₀
    calc Real.sqrt (2 / 3) * Real.cos θ₀ * (Real.sqrt (2 / 3) * (1 / Real.sqrt 2)) +
          Real.sqrt (2 / 3) * Real.cos (θ₀ - 2 * Real.pi / 3) *
            (Real.sqrt (2 / 3) * (1 / Real.sqrt 2)) +
          Real.sqrt (2 / 3) * Real.cos (θ₀ + 2 * Real.pi / 3) *
            (Real.sqrt (2 / 3) * (1 / Real.sqrt 2))
        = (Real.sqrt (2 / 3) * Real.sqrt (2 / 3)) * (1 / Real.sqrt 2) *
            (Real.cos θ₀ + Real.cos (θ₀ - 2 * Real.pi / 3) +
              Real.cos (θ₀ + 2 * Real.pi / 3)) := by ring
      _ = 0 := by rw [h]; ring
  · have h := cos_sin_three_phase_sum θ₀
    calc Real.sqrt (2 / 3) * Real.sin θ₀ * (Real.sqrt (2 / 3) * Real.cos θ₀) +
          Real.sqrt (2 / 3) * Real.sin (θ₀ - 2 * Real.pi / 3) *
            (Real.sqrt (2 / 3) * Real.cos (θ₀ - 2 * Real.pi / 3)) +
          Real.sqrt (2 / 3) * Real.sin (θ₀ + 2 * Real.pi / 3) *
            (Real.sqrt (2 / 3) * Real.cos (θ₀ + 2 * Real.pi / 3))
        = (Real.sqrt (2 / 3) * Real.sqrt (2 / 3)) *
            (Real.cos θ₀ * Real.sin θ₀ +
              Real.cos (θ₀ - 2 * Real.pi / 3) * Real.sin (θ₀ - 2 * Real.pi / 3) +
              Real.cos (θ₀ + 2 * Real.pi / 3) * Real.sin (θ₀ + 2 * Real.pi / 3)) := by ring
      _ = 0 := by rw [h]; ring
  · have h := sin_sq_three_phase_sum θ₀
    calc Real.sqrt (2 / 3) * Real.sin θ₀ * (Real.sqrt (2 / 3) * Real.sin θ₀) +
          Real.sqrt (2 / 3) * Real.sin (θ₀ - 2 * Real.pi / 3) *
            (Real.sqrt (2 / 3) * Real.sin (θ₀ - 2 * Real.pi / 3)) +
          Real.sqrt (2 / 3) * Real.sin (θ₀ + 2 * Real.pi / 3) *
            (Real.sqrt (2 / 3) * Real.sin (θ₀ + 2 * Real.pi / 3))
        = (Real.sqrt (2 / 3) * Real.sqrt (2 / 3)) *
            (Real.sin θ₀ ^ 2 + Real.sin (θ₀ - 2 * Real.pi / 3) ^ 2 +
              Real.sin (θ₀ + 2 * Real.pi / 3) ^ 2) := by ring
      _ = 1 := by rw [hsq3, h]; norm_num
  · have h := sin_three_phase_sum θ₀
    calc Real.sqrt (2 / 3) * Real.sin θ₀ * (Real.sqrt (2 / 3) * (1 / Real.sqrt 2)) +
          Real.sqrt (2 / 3) * Real.sin (θ₀ - 2 * Real.pi / 3) *
            (Real.sqrt (2 / 3) * (1 / Real.sqrt 2)) +
          Real.sqrt (2 / 3) * Real.sin (θ₀ + 2 * Real.pi / 3) *
            (Real.sqrt (2 / 3) * (1 / Real.sqrt 2))
        = (Real.sqrt (2 / 3) * Real.sqrt (2 / 3)) * (1 / Real.sqrt 2) *
            (Real.sin θ₀ + Real.sin (θ₀ - 2 * Real.pi / 3) +
              Real.sin (θ₀ + 2 * Real.pi / 3)) := by ring
      _ = 0 := by rw [h]; ring
  · have h := cos_three_phase_sum θ₀
    calc Real.sqrt (2 / 3) * (1 / Real.sqrt 2) * (Real.sqrt (2 / 3) * Real.cos θ₀) +
          Real.sqrt (2 / 3) * (1 / Real.sqrt 2) *
            (Real.sqrt (2 / 3) * Real.cos (θ₀ - 2 * Real.pi / 3)) +
          Real.sqrt (2 / 3) * (1 / Real.sqrt 2) *
            (Real.sqrt (2 / 3) * Real.cos (θ₀ + 2 * Real.pi / 3))
        = (Real.sqrt (2 / 3) * Real.sqrt (2 / 3)) * (1 / Real.sqrt 2) *
            (Real.cos θ₀ + Real.cos (θ₀ - 2 * Real.pi / 3) +
              Real.cos (θ₀ + 2 * Real.pi / 3)) := by ring
      _ = 0 := by rw [h]; ring
  · have h := sin_three_phase_sum θ₀
    calc Real.sqrt (2 / 3) * (1 / Real.sqrt 2) * (Real.sqrt (2 / 3) * Real.sin θ₀) +
          Real.sqrt (2 / 3) * (1 / Real.sqrt 2) *
            (Real.sqrt (2 / 3) * Real.sin (θ₀ - 2 * Real.pi / 3)) +
          Real.sqrt (2 / 3) * (1 / Real.sqrt 2) *
            (Real.sqrt (2 / 3) * Real.sin (θ₀ + 2 * Real.pi / 3))
        = (Real.sqrt (2 / 3) * Real.sqrt (2 / 3)) * (1 / Real.sqrt 2) *
            (Real.sin θ₀ + Real.sin (θ₀ - 2 * Real.pi / 3) +
              Real.sin (θ₀ + 2 * Real.pi / 3)) := by ring
      _ = 0 := by rw [h]; ring
  · have hval : Real.sqrt (2 / 3) * (1 / Real.sqrt 2) * (Real.sqrt (2 / 3) * (1 / Real.sqrt 2)) +
          Real.sqrt (2 / 3) * (1 / Real.sqrt 2) * (Real.sqrt (2 / 3) * (1 / Real.sqrt 2)) +
          Real.sqrt (2 / 3) * (1 / Real.sqrt 2) * (Real.sqrt (2 / 3) * (1 / Real.sqrt 2))
        = 3 * (Real.sqrt (2 / 3) * Real.sqrt (2 / 3)) * (1 / (Real.sqrt 2 * Real.sqrt 2)) := by
      ring
    rw [hval, hsq3, hsq2]
    norm_num

/-- The Park transformation matrix is orthogonal:
$\mathbf{P}(\theta_o)^T \mathbf{P}(\theta_o) = \mathbf{I}_3$. -/
theorem parkMatrix_transpose_mul (θ₀ : ℝ) :
    (parkMatrix θ₀)ᵀ * parkMatrix θ₀ = 1 :=
  mul_eq_one_comm.mp (parkMatrix_mul_transpose θ₀)

/-- Under $\mathbf{P}(\theta_o)$, a balanced three-phase signal with amplitude $V$ and phase
$\vartheta$ maps to zero on the $\mathrm{o}$-axis (`Fin 2`). -/
theorem parkMatrix_mul_balanced_zero_axis (θ₀ V ϑ : ℝ) :
    (parkMatrix θ₀ *ᵥ ![V * Real.cos ϑ, V * Real.cos (ϑ - 2 * Real.pi / 3),
      V * Real.cos (ϑ + 2 * Real.pi / 3)]) 2 = 0 := by
  rw [parkMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.of_apply, parkEntry, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  have h := cos_three_phase_sum ϑ
  calc Real.sqrt (2 / 3) * (1 / Real.sqrt 2) * (V * Real.cos ϑ) +
        Real.sqrt (2 / 3) * (1 / Real.sqrt 2) * (V * Real.cos (ϑ - 2 * Real.pi / 3)) +
        Real.sqrt (2 / 3) * (1 / Real.sqrt 2) * (V * Real.cos (ϑ + 2 * Real.pi / 3))
      = Real.sqrt (2 / 3) * (1 / Real.sqrt 2) * V *
          (Real.cos ϑ + Real.cos (ϑ - 2 * Real.pi / 3) +
            Real.cos (ϑ + 2 * Real.pi / 3)) := by ring
    _ = 0 := by rw [h]; ring

/-! ### Hadamard Product and Polar Park Voltage Vectors -/

/-- Componentwise Hadamard product $\boldsymbol{x} \circ \boldsymbol{y}$ of two indexed
families. -/
@[expose] def hadamardVec {ι : Type*} {α : Type*} [Mul α] (x y : ι → α) : ι → α :=
  fun h ↦ x h * y h

/-- Unfolding lemma for `hadamardVec`. -/
theorem hadamardVec_def {ι : Type*} {α : Type*} [Mul α] (x y : ι → α) :
    hadamardVec x y = fun h ↦ x h * y h :=
  rfl

@[simp]
theorem hadamardVec_apply {ι : Type*} {α : Type*} [Mul α] (x y : ι → α) (h : ι) :
    hadamardVec x y h = x h * y h :=
  rfl

/-- Equivalence $\boldsymbol{x} \circ \boldsymbol{y} = \mathrm{diag}(\boldsymbol{x})
\boldsymbol{y}$ (footnote 1 of `freqcomplex.tex`). -/
theorem hadamardVec_eq_diagonal_mulVec {ι : Type*} {α : Type*} [Fintype ι] [DecidableEq ι]
    [NonUnitalNonAssocSemiring α] (x y : ι → α) :
    hadamardVec x y = Matrix.diagonal x *ᵥ y := by
  ext h
  simp [hadamardVec, Matrix.mulVec_diagonal]

/-- Polar Park voltage phasor $\bar{v} = v (\cos \theta + \jmath \sin \theta)$ for magnitude
$v \in \mathbb{R}$ and angle $\theta \in \mathbb{R}$. -/
@[expose] noncomputable def polarVoltage (v θ : ℝ) : ℂ :=
  (v : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)

/-- Unfolding lemma for `polarVoltage`. -/
theorem polarVoltage_def (v θ : ℝ) :
    polarVoltage v θ = (v : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I) :=
  rfl

@[simp]
theorem polarVoltage_re (v θ : ℝ) :
    (polarVoltage v θ).re = v * Real.cos θ := by
  simp only [polarVoltage_def, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

@[simp]
theorem polarVoltage_im (v θ : ℝ) :
    (polarVoltage v θ).im = v * Real.sin θ := by
  simp only [polarVoltage_def, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re]
  ring

/-- Exponential representation $\bar{v} = v e^{\jmath \theta}$. -/
theorem polarVoltage_eq_mul_exp (v θ : ℝ) :
    polarVoltage v θ = (v : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [polarVoltage_def, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- A polar voltage with nonzero magnitude $v \neq 0$ is nonzero in $\mathbb{C}$. -/
theorem polarVoltage_ne_zero {v : ℝ} (hv : v ≠ 0) (θ : ℝ) :
    polarVoltage v θ ≠ 0 := by
  rw [polarVoltage_eq_mul_exp]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hv) (Complex.exp_ne_zero _)

/-- Bus Park voltage vector $\bar{\boldsymbol{v}} \in \mathbb{C}^n$ formed from magnitude vector
$\boldsymbol{v}$ and angle vector $\boldsymbol{\theta}$. -/
@[expose] noncomputable def busVoltage {n : ℕ} (v θ : Fin n → ℝ) : Fin n → ℂ :=
  fun h ↦ polarVoltage (v h) (θ h)

/-- Unfolding lemma for `busVoltage`. -/
theorem busVoltage_def {n : ℕ} (v θ : Fin n → ℝ) :
    busVoltage v θ = fun h ↦ polarVoltage (v h) (θ h) :=
  rfl

@[simp]
theorem busVoltage_apply {n : ℕ} (v θ : Fin n → ℝ) (h : Fin n) :
    busVoltage v θ h = polarVoltage (v h) (θ h) :=
  rfl

/-! ### Branch and Bus Complex Power Flows -/

/-- Branch complex power term $\bar{s}_{hk} = \bar{v}_h (\bar{Y}_{hk} \bar{v}_k)^*$ between buses
$h$ and $k$. -/
@[expose] noncomputable def branchPower {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (v θ : Fin n → ℝ) (h k : Fin n) : ℂ :=
  busVoltage v θ h * star (Y h k * busVoltage v θ k)

/-- Unfolding lemma for `branchPower`. -/
theorem branchPower_def {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (v θ : Fin n → ℝ) (h k : Fin n) :
    branchPower Y v θ h k = busVoltage v θ h * star (Y h k * busVoltage v θ k) :=
  rfl

/-- Matrix $\bar{\mathbf{S}} \in \mathbb{C}^{n \times n}$ with $(h, k)$-entry $\bar{s}_{hk}$. -/
@[expose] noncomputable def branchPowerMatrix {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (v θ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (branchPower Y v θ)

/-- Unfolding lemma for `branchPowerMatrix`. -/
theorem branchPowerMatrix_def {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (v θ : Fin n → ℝ) :
    branchPowerMatrix Y v θ = Matrix.of (branchPower Y v θ) :=
  rfl

@[simp]
theorem branchPowerMatrix_apply {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (v θ : Fin n → ℝ) (h k : Fin n) :
    branchPowerMatrix Y v θ h k = branchPower Y v θ h k :=
  rfl

/-- Bus complex power injection vector $\bar{\boldsymbol{s}} = \bar{\boldsymbol{v}} \circ
(\bar{\mathbf{Y}} \bar{\boldsymbol{v}})^*$. -/
@[expose] noncomputable def busComplexPower {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (v θ : Fin n → ℝ) : Fin n → ℂ :=
  hadamardVec (busVoltage v θ) (star (Y *ᵥ busVoltage v θ))

/-- Unfolding lemma for `busComplexPower`. -/
theorem busComplexPower_def {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (v θ : Fin n → ℝ) :
    busComplexPower Y v θ = hadamardVec (busVoltage v θ) (star (Y *ᵥ busVoltage v θ)) :=
  rfl

/-- Branch active power flow $p_{hk} = v_h v_k (G_{hk} \cos \theta_{hk} + B_{hk} \sin \theta_{hk})$
with $\theta_{hk} = \theta_h - \theta_k$. -/
theorem branchPower_re {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (v θ : Fin n → ℝ) (h k : Fin n) :
    (branchPower Y v θ h k).re =
      v h * v k * ((Y h k).re * Real.cos (θ h - θ k) + (Y h k).im * Real.sin (θ h - θ k)) := by
  simp only [branchPower_def, busVoltage_apply, polarVoltage_def, star_mul, Complex.star_def,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Real.cos_sub, Real.sin_sub]
  ring

/-- Branch reactive power flow
$q_{hk} = v_h v_k (G_{hk} \sin \theta_{hk} - B_{hk} \cos \theta_{hk})$
with $\theta_{hk} = \theta_h - \theta_k$. -/
theorem branchPower_im {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (v θ : Fin n → ℝ) (h k : Fin n) :
    (branchPower Y v θ h k).im =
      v h * v k * ((Y h k).re * Real.sin (θ h - θ k) - (Y h k).im * Real.cos (θ h - θ k)) := by
  simp only [branchPower_def, busVoltage_apply, polarVoltage_def, star_mul, Complex.star_def,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Real.cos_sub, Real.sin_sub]
  ring

/-- Decomposition $\bar{s}_h = \sum_{k=1}^n \bar{s}_{hk}$ of bus complex power injection into branch
power flows. -/
theorem busComplexPower_eq_sum_branchPower {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (v θ : Fin n → ℝ) (h : Fin n) :
    busComplexPower Y v θ h = ∑ k : Fin n, branchPower Y v θ h k := by
  simp only [busComplexPower_def, hadamardVec_apply, Pi.star_apply, Matrix.mulVec, dotProduct,
    star_sum, Finset.mul_sum, branchPower_def]

/-- Bus active power injection $p_h = v_h \sum_{k=1}^n v_k (G_{hk} \cos \theta_{hk} +
B_{hk} \sin \theta_{hk})$. -/
theorem busComplexPower_re {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (v θ : Fin n → ℝ) (h : Fin n) :
    (busComplexPower Y v θ h).re =
      v h * ∑ k : Fin n,
        v k * ((Y h k).re * Real.cos (θ h - θ k) + (Y h k).im * Real.sin (θ h - θ k)) := by
  rw [busComplexPower_eq_sum_branchPower, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [branchPower_re]
  ring

/-- Bus reactive power injection $q_h = v_h \sum_{k=1}^n v_k (G_{hk} \sin \theta_{hk} -
B_{hk} \cos \theta_{hk})$. -/
theorem busComplexPower_im {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ)
    (v θ : Fin n → ℝ) (h : Fin n) :
    (busComplexPower Y v θ h).im =
      v h * ∑ k : Fin n,
        v k * ((Y h k).re * Real.sin (θ h - θ k) - (Y h k).im * Real.cos (θ h - θ k)) := by
  rw [busComplexPower_eq_sum_branchPower, Complex.im_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [branchPower_im]
  ring

/-! ### Rotating-Frame Phase and IEC/IEEE 60255-118-1 Frequency -/

/-- Bus phase angle vector $\boldsymbol{\theta}(t) = \boldsymbol{\vartheta}(t) - \theta_o(t)$
referred to a rotating $\mathrm{dq}$-axis reference frame with angle $\theta_o$. -/
@[expose] def rotatingFramePhase {n : ℕ} (ϑ : Fin n → ℝ) (θ₀ : ℝ) : Fin n → ℝ :=
  fun h ↦ ϑ h - θ₀

/-- Unfolding lemma for `rotatingFramePhase`. -/
theorem rotatingFramePhase_def {n : ℕ} (ϑ : Fin n → ℝ) (θ₀ : ℝ) :
    rotatingFramePhase ϑ θ₀ = fun h ↦ ϑ h - θ₀ :=
  rfl

@[simp]
theorem rotatingFramePhase_apply {n : ℕ} (ϑ : Fin n → ℝ) (θ₀ : ℝ) (h : Fin n) :
    rotatingFramePhase ϑ θ₀ h = ϑ h - θ₀ :=
  rfl

/-- Time derivative $\omega_h(t) = \dot{\theta}_h(t) = \dot{\vartheta}_h(t) - \omega_o(t)$ of the
rotating-frame bus phase angle when $\dot{\vartheta}_h(t) = \vartheta'_h$ and
$\dot{\theta}_o(t) = \omega_o$. -/
theorem hasDerivAt_rotatingFramePhase {n : ℕ} {ϑ : Fin n → ℝ → ℝ} {θ₀ : ℝ → ℝ}
    {ϑ' : Fin n → ℝ} {ω₀ t : ℝ} (h : Fin n)
    (hϑ : HasDerivAt (ϑ h) (ϑ' h) t) (hθ₀ : HasDerivAt θ₀ ω₀ t) :
    HasDerivAt (fun s ↦ rotatingFramePhase (fun i ↦ ϑ i s) (θ₀ s) h) (ϑ' h - ω₀) t :=
  hϑ.sub hθ₀

/-- Signal frequency $f(t) = \frac{1}{2\pi} \dot{\vartheta}(t)$ in Hz according to IEC/IEEE
60255-118-1. -/
@[expose] noncomputable def ieee118Frequency (ϑ' : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ϑ'

/-- Unfolding lemma for `ieee118Frequency`. -/
theorem ieee118Frequency_def (ϑ' : ℝ) :
    ieee118Frequency ϑ' = (1 / (2 * Real.pi)) * ϑ' :=
  rfl

/-- Equivalence $f(t) = \frac{1}{2\pi} \dot{\vartheta}(t) = \frac{1}{2\pi} \dot{\theta}(t) + f_o$
between stationary-frame angular rate $\dot{\vartheta}$ and rotating-frame frequency deviation
$\dot{\theta} = \dot{\vartheta} - \omega_o$ when $\omega_o = 2\pi f_o$. -/
theorem ieee118Frequency_eq_phase_shift {ϑ' θ' ω₀ f₀ : ℝ}
    (hθ' : θ' = ϑ' - ω₀) (hω₀ : ω₀ = 2 * Real.pi * f₀) :
    ieee118Frequency ϑ' = (1 / (2 * Real.pi)) * θ' + f₀ := by
  have h2pi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [ieee118Frequency_def, hθ', hω₀]
  field_simp [h2pi]
  ring

/-! ### Complex Frequency Definitions -/

/-- Logarithmic voltage-angle coordinate $\bar{\zeta}_h = \ln(v_h) + \jmath \theta_h$. -/
@[expose] noncomputable def complexLogCoord (v θ : ℝ) : ℂ :=
  (Real.log v : ℂ) + (θ : ℂ) * Complex.I

/-- Unfolding lemma for `complexLogCoord`. -/
theorem complexLogCoord_def (v θ : ℝ) :
    complexLogCoord v θ = (Real.log v : ℂ) + (θ : ℂ) * Complex.I :=
  rfl

@[simp]
theorem complexLogCoord_re (v θ : ℝ) :
    (complexLogCoord v θ).re = Real.log v := by
  simp [complexLogCoord]

@[simp]
theorem complexLogCoord_im (v θ : ℝ) :
    (complexLogCoord v θ).im = θ := by
  simp [complexLogCoord]

/-- Complex frequency $\bar{\eta} = \varrho + \jmath \omega$ with radial logarithmic rate
$\varrho = \dot{u} = \dot{v}/v$ and angular frequency deviation $\omega = \dot{\theta}$. -/
@[expose] noncomputable def complexFreq (ρ ω : ℝ) : ℂ :=
  (ρ : ℂ) + (ω : ℂ) * Complex.I

/-- Unfolding lemma for `complexFreq`. -/
theorem complexFreq_def (ρ ω : ℝ) :
    complexFreq ρ ω = (ρ : ℂ) + (ω : ℂ) * Complex.I :=
  rfl

@[simp]
theorem complexFreq_re (ρ ω : ℝ) :
    (complexFreq ρ ω).re = ρ := by
  simp [complexFreq]

@[simp]
theorem complexFreq_im (ρ ω : ℝ) :
    (complexFreq ρ ω).im = ω := by
  simp [complexFreq]

/-- Complex frequency computed from voltage magnitude $v$, magnitude derivative $v'$, and angle
derivative $\theta'$: $\bar{\eta} = (v'/v) + \jmath \theta'$. -/
@[expose] noncomputable def complexFreqOfDeriv (v v' θ' : ℝ) : ℂ :=
  complexFreq (v' / v) θ'

/-- Unfolding lemma for `complexFreqOfDeriv`. -/
theorem complexFreqOfDeriv_def (v v' θ' : ℝ) :
    complexFreqOfDeriv v v' θ' = complexFreq (v' / v) θ' :=
  rfl

@[simp]
theorem complexFreqOfDeriv_re (v v' θ' : ℝ) :
    (complexFreqOfDeriv v v' θ').re = v' / v := by
  simp [complexFreqOfDeriv]

@[simp]
theorem complexFreqOfDeriv_im (v v' θ' : ℝ) :
    (complexFreqOfDeriv v v' θ').im = θ' := by
  simp [complexFreqOfDeriv]

/-- For $v(t) \neq 0$, the time derivative of $\bar{\zeta}(t) = \ln v(t) + \jmath \theta(t)$
equals the complex frequency $\bar{\eta}(t) = \dot{v}(t)/v(t) + \jmath \dot{\theta}(t)$. -/
theorem hasDerivAt_complexLogCoord {v θ : ℝ → ℝ} {v' θ' t : ℝ}
    (hv : HasDerivAt v v' t) (hθ : HasDerivAt θ θ' t) (hv0 : v t ≠ 0) :
    HasDerivAt (fun s ↦ complexLogCoord (v s) (θ s)) (complexFreqOfDeriv (v t) v' θ') t := by
  have hlog : HasDerivAt (fun s ↦ Real.log (v s)) (v' / v t) t := by
    simpa [Function.comp_def, div_eq_inv_mul] using (Real.hasDerivAt_log hv0).comp t hv
  have hre : HasDerivAt (fun s ↦ ((Real.log (v s) : ℝ) : ℂ)) ((v' / v t : ℝ) : ℂ) t :=
    hlog.ofReal_comp
  have him : HasDerivAt (fun s ↦ ((θ s : ℝ) : ℂ) * Complex.I) ((θ' : ℂ) * Complex.I) t :=
    hθ.ofReal_comp.mul_const Complex.I
  convert hre.add him using 1
  · rfl
  · rw [complexFreqOfDeriv_def, complexFreq_def]

end Papers.arxiv_2105_07769
