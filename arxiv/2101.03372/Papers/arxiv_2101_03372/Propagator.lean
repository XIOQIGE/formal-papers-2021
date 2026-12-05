module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raffaele D'Ambrosio, Carmela Scalone, "On
   the numerical solution of stochastic oscillators driven by time-varying and random forces",
   arXiv:2101.03372, https://arxiv.org/abs/2101.03372. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.FilteredTrigonometric
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Harmonic Oscillator Propagator and Deterministic Variation-of-Constants Forcing

Deterministic propagator matrix $R(t\omega) = \exp(t A_\omega)$ and variation-of-constants forcing
integrals for the undamped linear harmonic oscillator $\ddot{x} = -\omega^2 x + g(t)$ from
Section 2 of R. D'Ambrosio and C. Scalone, *On the numerical solution of stochastic oscillators
driven by time-varying and random forces* (`arXiv:2101.03372v1`).

## Main declarations

* `Papers.«arxiv-2101.03372».oscillatorGenerator`: $2 \times 2$ linear oscillator generator
  matrix $\begin{pmatrix} 0 & 1 \\ -\omega^2 & 0 \end{pmatrix}$.
* `Papers.«arxiv-2101.03372».propagatorMatrix`: $2 \times 2$ rotation propagator $R(t\omega)$
  with `exp_smul_oscillatorGenerator_eq_propagatorMatrix`, `det_propagatorMatrix`,
  `propagatorMatrix_mul`, and `propagatorMatrix_pow`.
* `Papers.«arxiv-2101.03372».detPositionForce`, `Papers.«arxiv-2101.03372».detVelocityForce`,
  `Papers.«arxiv-2101.03372».detPosition`, `Papers.«arxiv-2101.03372».detVelocity`:
  deterministic variation-of-constants forcing integrals and trajectories, exact ODE verification
  (`hasDerivAt_detPosition`, `hasDerivAt_detVelocity`), FTC integral identities, continuity, and
  subinterval trigonometric decompositions (`detPositionForce_eq_sum_subintervals`,
  `detVelocityForce_eq_sum_subintervals`).

## Source correspondence

* `oscill_arxiv.tex` (`arXiv:2101.03372v1`):
  - Section 2 (`\label{var_const}`): Equations `\eqref{oscillator}`, `\eqref{syst_XV}`, and
    the deterministic part of `\eqref{var_constant}`.

## Formalization notes

None in the propagator matrix or deterministic variation-of-constants formulas; Section 4 proof
discrepancies (`d₁`, `d₂`, `d̂₁`, `d̂₂` scaling/signs) are noted under `## Formalization Notes` in
`Papers/arxiv-2101.03372/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_03372

open MeasureTheory Set
open scoped Matrix

/-! ### 1. Generator Matrix and Exponential Propagator $R(t\omega)$ -/

section Propagator

/-- The $2 \times 2$ linear harmonic oscillator generator matrix
$\begin{pmatrix} 0 & 1 \\ -\omega^2 & 0 \end{pmatrix}$. -/
def oscillatorGenerator (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => -ω ^ 2
    | 1, 1 => 0

theorem oscillatorGenerator_def (ω : ℝ) :
    oscillatorGenerator ω = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => -ω ^ 2
      | 1, 1 => 0 := by rfl

@[simp, grind =] lemma oscillatorGenerator_00 (ω : ℝ) : oscillatorGenerator ω 0 0 = 0 := by rfl
@[simp, grind =] lemma oscillatorGenerator_01 (ω : ℝ) : oscillatorGenerator ω 0 1 = 1 := by rfl
@[simp, grind =] lemma oscillatorGenerator_10 (ω : ℝ) :
    oscillatorGenerator ω 1 0 = -ω ^ 2 := by rfl
@[simp, grind =] lemma oscillatorGenerator_11 (ω : ℝ) : oscillatorGenerator ω 1 1 = 0 := by rfl

/-- The $2 \times 2$ harmonic oscillator propagation matrix $R(t\omega)$ from Section 2:
$\begin{pmatrix} \cos(t\omega) & \omega^{-1}\sin(t\omega) \\ -\omega\sin(t\omega) & \cos(t\omega)
\end{pmatrix}$ (agreeing with `NumericalAnalysis.trigOscillatorMatrix t ω` when $\omega \ne 0$). -/
def propagatorMatrix (t ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => Real.cos (t * ω)
    | 0, 1 => ω⁻¹ * Real.sin (t * ω)
    | 1, 0 => -ω * Real.sin (t * ω)
    | 1, 1 => Real.cos (t * ω)

theorem propagatorMatrix_def (t ω : ℝ) :
    propagatorMatrix t ω = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => Real.cos (t * ω)
      | 0, 1 => ω⁻¹ * Real.sin (t * ω)
      | 1, 0 => -ω * Real.sin (t * ω)
      | 1, 1 => Real.cos (t * ω) := by rfl

@[simp, grind =] lemma propagatorMatrix_00 (t ω : ℝ) :
    propagatorMatrix t ω 0 0 = Real.cos (t * ω) := by rfl
@[simp, grind =] lemma propagatorMatrix_01 (t ω : ℝ) :
    propagatorMatrix t ω 0 1 = ω⁻¹ * Real.sin (t * ω) := by rfl
@[simp, grind =] lemma propagatorMatrix_10 (t ω : ℝ) :
    propagatorMatrix t ω 1 0 = -ω * Real.sin (t * ω) := by rfl
@[simp, grind =] lemma propagatorMatrix_11 (t ω : ℝ) :
    propagatorMatrix t ω 1 1 = Real.cos (t * ω) := by rfl

/-- For $\omega \ne 0$, `propagatorMatrix t ω` coincides with
`NumericalAnalysis.trigOscillatorMatrix t ω`. -/
theorem propagatorMatrix_eq_trigOscillatorMatrix (t : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    propagatorMatrix t ω = NumericalAnalysis.trigOscillatorMatrix t ω := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [propagatorMatrix]
  · simp only [Fin.zero_eta, Fin.mk_one, propagatorMatrix_01,
      NumericalAnalysis.trigOscillatorMatrix_01]
    have hs : t * Real.sinc (t * ω) = Real.sin (t * ω) / ω := by
      simpa [mul_comm t ω] using Real.mul_sinc_mul_of_ne_zero hω t
    rw [hs, div_eq_inv_mul]
  · simp [propagatorMatrix]
  · simp [propagatorMatrix]

/-- At $t = 0$, `propagatorMatrix 0 ω` is the identity matrix. -/
@[simp, grind =] theorem propagatorMatrix_zero (ω : ℝ) : propagatorMatrix 0 ω = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [propagatorMatrix]

/-- Symplecticity $\det R(t\omega) = 1$ for every $\omega \ne 0$. -/
theorem det_propagatorMatrix (t : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    (propagatorMatrix t ω).det = 1 := by
  rw [propagatorMatrix_eq_trigOscillatorMatrix t hω]
  exact NumericalAnalysis.det_trigOscillatorMatrix t ω

/-- Semigroup law $R(t_1\omega) R(t_2\omega) = R((t_1 + t_2)\omega)$ for $\omega \ne 0$. -/
theorem propagatorMatrix_mul (t₁ t₂ : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    propagatorMatrix t₁ ω * propagatorMatrix t₂ ω = propagatorMatrix (t₁ + t₂) ω := by
  simp only [propagatorMatrix_eq_trigOscillatorMatrix _ hω]
  exact NumericalAnalysis.trigOscillatorMatrix_mul t₁ t₂ ω

/-- Power law $R(h\omega)^n = R(nh\omega)$ for $\omega \ne 0$ and $n \in \mathbb{N}$. -/
theorem propagatorMatrix_pow (h : ℝ) {ω : ℝ} (hω : ω ≠ 0) (n : ℕ) :
    propagatorMatrix h ω ^ n = propagatorMatrix (n * h) ω := by
  simp only [propagatorMatrix_eq_trigOscillatorMatrix _ hω]
  exact NumericalAnalysis.trigOscillatorMatrix_pow h ω n

private lemma oscGen_sq (ω : ℝ) :
    oscillatorGenerator ω ^ 2 = -(ω ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oscillatorGenerator, Matrix.mul_apply, Fin.sum_univ_two]

private lemma oscGen_pow_even (t ω : ℝ) (k : ℕ) :
    (t • oscillatorGenerator ω) ^ (2 * k) =
      ((-1 : ℝ) ^ k * (t * ω) ^ (2 * k)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, ih,
      show (t • oscillatorGenerator ω) ^ 2 = (t ^ 2) • (oscillatorGenerator ω ^ 2) by
        rw [smul_pow],
      oscGen_sq, smul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    congr 1
    rw [pow_succ, pow_add]
    ring

private lemma oscGen_pow_odd (t ω : ℝ) (k : ℕ) :
    (t • oscillatorGenerator ω) ^ (2 * k + 1) =
      ((-1 : ℝ) ^ k * (t * ω) ^ (2 * k) * t) • oscillatorGenerator ω := by
  rw [pow_succ, oscGen_pow_even, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]

private lemma exp_apply_hasSum_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i j : ι) :
    HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) * (M ^ k) i j) (NormedSpace.exp M i j) :=
  (Matrix.exp_series_hasSum_exp_apply M i j).congr_fun fun _ ↦ by simp [Rat.smul_def]

/-- Exact matrix exponential identity from Section 2:
$\exp\!\left(t \begin{pmatrix} 0 & 1 \\ -\omega^2 & 0 \end{pmatrix}\right) = R(t\omega)$
for all $t \in \mathbb{R}$ and $\omega \ne 0$. -/
theorem exp_smul_oscillatorGenerator_eq_propagatorMatrix (t : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    NormedSpace.exp (t • oscillatorGenerator ω) = propagatorMatrix t ω := by
  set M := t • oscillatorGenerator ω
  ext i j
  fin_cases i <;> fin_cases j
  · have heven : HasSum (fun k ↦ ((2 * k).factorial : ℝ)⁻¹ * (M ^ (2 * k)) 0 0)
        (Real.cos (t * ω)) :=
      (Real.hasSum_cos (t * ω)).congr_fun fun k ↦ by
        simp only [M, oscGen_pow_even, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one, div_eq_inv_mul]
    have hodd : HasSum (fun k ↦ ((2 * k + 1).factorial : ℝ)⁻¹ * (M ^ (2 * k + 1)) 0 0) 0 := by
      simp [M, oscGen_pow_odd]
    simpa [add_zero] using (exp_apply_hasSum_real M 0 0).unique (heven.even_add_odd hodd)
  · have heven : HasSum (fun k ↦ ((2 * k).factorial : ℝ)⁻¹ * (M ^ (2 * k)) 0 1) 0 := by
      simp [M, oscGen_pow_even]
    have hodd : HasSum (fun k ↦ ((2 * k + 1).factorial : ℝ)⁻¹ * (M ^ (2 * k + 1)) 0 1)
        (ω⁻¹ * Real.sin (t * ω)) :=
      ((Real.hasSum_sin (t * ω)).mul_left ω⁻¹).congr_fun fun k ↦ by
        simp only [M, oscGen_pow_odd, Matrix.smul_apply, oscillatorGenerator_01, smul_eq_mul,
          mul_one]
        rw [pow_succ]
        field_simp [hω]
    simpa [zero_add] using (exp_apply_hasSum_real M 0 1).unique (heven.even_add_odd hodd)
  · have heven : HasSum (fun k ↦ ((2 * k).factorial : ℝ)⁻¹ * (M ^ (2 * k)) 1 0) 0 := by
      simp [M, oscGen_pow_even]
    have hodd : HasSum (fun k ↦ ((2 * k + 1).factorial : ℝ)⁻¹ * (M ^ (2 * k + 1)) 1 0)
        (-ω * Real.sin (t * ω)) :=
      ((Real.hasSum_sin (t * ω)).mul_left (-ω)).congr_fun fun k ↦ by
        simp only [M, oscGen_pow_odd, Matrix.smul_apply, oscillatorGenerator_10, smul_eq_mul]
        rw [pow_succ]
        ring
    simpa [zero_add] using (exp_apply_hasSum_real M 1 0).unique (heven.even_add_odd hodd)
  · have heven : HasSum (fun k ↦ ((2 * k).factorial : ℝ)⁻¹ * (M ^ (2 * k)) 1 1)
        (Real.cos (t * ω)) :=
      (Real.hasSum_cos (t * ω)).congr_fun fun k ↦ by
        simp only [M, oscGen_pow_even, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
          mul_one, div_eq_inv_mul]
    have hodd : HasSum (fun k ↦ ((2 * k + 1).factorial : ℝ)⁻¹ * (M ^ (2 * k + 1)) 1 1) 0 := by
      simp [M, oscGen_pow_odd]
    simpa [add_zero] using (exp_apply_hasSum_real M 1 1).unique (heven.even_add_odd hodd)

end Propagator

/-! ### 2. Deterministic Variation-of-Constants Forcing and Exact ODE Verification -/

section DeterministicForcing

/-- Deterministic position forcing integral
$\omega^{-1} \int_0^t \sin((t - s)\omega)\,g(s)\,\mathrm{d}s$. -/
def detPositionForce (ω : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ω⁻¹ * ∫ s in (0 : ℝ)..t, Real.sin ((t - s) * ω) * g s

theorem detPositionForce_def (ω : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    detPositionForce ω g t = ω⁻¹ * ∫ s in (0 : ℝ)..t, Real.sin ((t - s) * ω) * g s := by rfl

/-- Deterministic velocity forcing integral
$\int_0^t \cos((t - s)\omega)\,g(s)\,\mathrm{d}s$. -/
def detVelocityForce (ω : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.cos ((t - s) * ω) * g s

theorem detVelocityForce_def (ω : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    detVelocityForce ω g t = ∫ s in (0 : ℝ)..t, Real.cos ((t - s) * ω) * g s := by rfl

@[simp, grind =] lemma detPositionForce_zero (ω : ℝ) (g : ℝ → ℝ) :
    detPositionForce ω g 0 = 0 := by simp [detPositionForce]

@[simp, grind =] lemma detVelocityForce_zero (ω : ℝ) (g : ℝ → ℝ) :
    detVelocityForce ω g 0 = 0 := by simp [detVelocityForce]

private lemma detPositionForce_eq_trig_split (ω : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    detPositionForce ω g t =
      ω⁻¹ * (Real.sin (t * ω) * (∫ s in (0 : ℝ)..t, Real.cos (s * ω) * g s) -
        Real.cos (t * ω) * (∫ s in (0 : ℝ)..t, Real.sin (s * ω) * g s)) := by
  rw [detPositionForce_def]
  congr 1
  have hsub : ∀ s : ℝ, Real.sin ((t - s) * ω) * g s =
      Real.sin (t * ω) * (Real.cos (s * ω) * g s) -
        Real.cos (t * ω) * (Real.sin (s * ω) * g s) := fun s ↦ by
    rw [sub_mul, Real.sin_sub]; ring
  simp_rw [hsub]
  have h1 : IntervalIntegrable (fun s ↦ Real.sin (t * ω) * (Real.cos (s * ω) * g s)) volume 0 t :=
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  have h2 : IntervalIntegrable (fun s ↦ Real.cos (t * ω) * (Real.sin (s * ω) * g s)) volume 0 t :=
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

private lemma detVelocityForce_eq_trig_split (ω : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    detVelocityForce ω g t =
      Real.cos (t * ω) * (∫ s in (0 : ℝ)..t, Real.cos (s * ω) * g s) +
        Real.sin (t * ω) * (∫ s in (0 : ℝ)..t, Real.sin (s * ω) * g s) := by
  rw [detVelocityForce_def]
  have hsub : ∀ s : ℝ, Real.cos ((t - s) * ω) * g s =
      Real.cos (t * ω) * (Real.cos (s * ω) * g s) +
        Real.sin (t * ω) * (Real.sin (s * ω) * g s) := fun s ↦ by
    rw [sub_mul, Real.cos_sub]; ring
  simp_rw [hsub]
  have h1 : IntervalIntegrable (fun s ↦ Real.cos (t * ω) * (Real.cos (s * ω) * g s)) volume 0 t :=
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  have h2 : IntervalIntegrable (fun s ↦ Real.sin (t * ω) * (Real.sin (s * ω) * g s)) volume 0 t :=
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]

/-- Exact deterministic variation-of-constants position trajectory
$X^{\mathrm{det}}_t = \cos(t\omega) X_0 + \omega^{-1}\sin(t\omega) V_0 +
\mathrm{detPositionForce}$. -/
def detPosition (ω X₀ V₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.cos (t * ω) * X₀ + ω⁻¹ * Real.sin (t * ω) * V₀ + detPositionForce ω g t

/-- Exact deterministic variation-of-constants velocity trajectory
$V^{\mathrm{det}}_t = -\omega\sin(t\omega) X_0 + \cos(t\omega) V_0 + \mathrm{detVelocityForce}$. -/
def detVelocity (ω X₀ V₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  -ω * Real.sin (t * ω) * X₀ + Real.cos (t * ω) * V₀ + detVelocityForce ω g t

theorem detPosition_def (ω X₀ V₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    detPosition ω X₀ V₀ g t =
      Real.cos (t * ω) * X₀ + ω⁻¹ * Real.sin (t * ω) * V₀ + detPositionForce ω g t := by rfl

theorem detVelocity_def (ω X₀ V₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    detVelocity ω X₀ V₀ g t =
      -ω * Real.sin (t * ω) * X₀ + Real.cos (t * ω) * V₀ + detVelocityForce ω g t := by rfl

@[simp, grind =] lemma detPosition_zero (ω X₀ V₀ : ℝ) (g : ℝ → ℝ) :
    detPosition ω X₀ V₀ g 0 = X₀ := by simp [detPosition]

@[simp, grind =] lemma detVelocity_zero (ω X₀ V₀ : ℝ) (g : ℝ → ℝ) :
    detVelocity ω X₀ V₀ g 0 = V₀ := by simp [detVelocity]

/-- Continuity of `detPosition` whenever $g$ is continuous (even at $\omega = 0$). -/
theorem continuous_detPosition (ω X₀ V₀ : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (detPosition ω X₀ V₀ g) := by
  have hfun : detPosition ω X₀ V₀ g = fun t ↦
      Real.cos (t * ω) * X₀ + ω⁻¹ * Real.sin (t * ω) * V₀ +
        ω⁻¹ * (Real.sin (t * ω) * (∫ s in (0 : ℝ)..t, Real.cos (s * ω) * g s) -
          Real.cos (t * ω) * (∫ s in (0 : ℝ)..t, Real.sin (s * ω) * g s)) :=
    funext fun t ↦ by rw [detPosition_def, detPositionForce_eq_trig_split ω hg t]
  rw [hfun]
  have hc_int : Continuous fun s ↦ Real.cos (s * ω) * g s := by fun_prop
  have hs_int : Continuous fun s ↦ Real.sin (s * ω) * g s := by fun_prop
  have hc : Continuous (fun t ↦ ∫ s in (0 : ℝ)..t, Real.cos (s * ω) * g s) :=
    intervalIntegral.continuous_primitive (μ := volume) (fun a b ↦ hc_int.intervalIntegrable a b) 0
  have hs : Continuous (fun t ↦ ∫ s in (0 : ℝ)..t, Real.sin (s * ω) * g s) :=
    intervalIntegral.continuous_primitive (μ := volume) (fun a b ↦ hs_int.intervalIntegrable a b) 0
  fun_prop

/-- Continuity of `detVelocity` whenever $g$ is continuous. -/
theorem continuous_detVelocity (ω X₀ V₀ : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (detVelocity ω X₀ V₀ g) := by
  have hfun : detVelocity ω X₀ V₀ g = fun t ↦
      -ω * Real.sin (t * ω) * X₀ + Real.cos (t * ω) * V₀ +
        (Real.cos (t * ω) * (∫ s in (0 : ℝ)..t, Real.cos (s * ω) * g s) +
          Real.sin (t * ω) * (∫ s in (0 : ℝ)..t, Real.sin (s * ω) * g s)) :=
    funext fun t ↦ by rw [detVelocity_def, detVelocityForce_eq_trig_split ω hg t]
  rw [hfun]
  have hc_int : Continuous fun s ↦ Real.cos (s * ω) * g s := by fun_prop
  have hs_int : Continuous fun s ↦ Real.sin (s * ω) * g s := by fun_prop
  have hc : Continuous (fun t ↦ ∫ s in (0 : ℝ)..t, Real.cos (s * ω) * g s) :=
    intervalIntegral.continuous_primitive (μ := volume) (fun a b ↦ hc_int.intervalIntegrable a b) 0
  have hs : Continuous (fun t ↦ ∫ s in (0 : ℝ)..t, Real.sin (s * ω) * g s) :=
    intervalIntegral.continuous_primitive (μ := volume) (fun a b ↦ hs_int.intervalIntegrable a b) 0
  fun_prop

/-- Exact ODE position equation
$\frac{\mathrm{d}}{\mathrm{d}t} X^{\mathrm{det}}_t = V^{\mathrm{det}}_t$
for any continuous forcing $g$ and $\omega \ne 0$. -/
theorem hasDerivAt_detPosition {ω : ℝ} (hω : ω ≠ 0) (X₀ V₀ : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    (t : ℝ) :
    HasDerivAt (detPosition ω X₀ V₀ g) (detVelocity ω X₀ V₀ g t) t := by
  have hc : Continuous fun s ↦ Real.cos (s * ω) * g s := by fun_prop
  have hs : Continuous fun s ↦ Real.sin (s * ω) * g s := by fun_prop
  have hd_Ic : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, Real.cos (s * ω) * g s)
      (Real.cos (t * ω) * g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter volume (nhds t)) hc.continuousAt
  have hd_Is : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, Real.sin (s * ω) * g s)
      (Real.sin (t * ω) * g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hs.intervalIntegrable 0 t)
      (hs.stronglyMeasurableAtFilter volume (nhds t)) hs.continuousAt
  have hd_lin : HasDerivAt (fun x : ℝ ↦ x * ω) ω t := by
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const ω
  have hd_sin : HasDerivAt (fun x ↦ Real.sin (x * ω)) (Real.cos (t * ω) * ω) t := hd_lin.sin
  have hd_cos : HasDerivAt (fun x ↦ Real.cos (x * ω)) (-Real.sin (t * ω) * ω) t := hd_lin.cos
  have hd_force : HasDerivAt (detPositionForce ω g) (detVelocityForce ω g t) t := by
    have hfun : detPositionForce ω g = fun x ↦
        ω⁻¹ * (Real.sin (x * ω) * (∫ s in (0 : ℝ)..x, Real.cos (s * ω) * g s) -
          Real.cos (x * ω) * (∫ s in (0 : ℝ)..x, Real.sin (s * ω) * g s)) :=
      funext (detPositionForce_eq_trig_split ω hg)
    rw [hfun, detVelocityForce_eq_trig_split ω hg t]
    have hcomb := ((hd_sin.mul hd_Ic).sub (hd_cos.mul hd_Is)).const_mul ω⁻¹
    refine hcomb.congr_deriv ?_
    field_simp [hω]
    ring
  have hd_hom := ((hd_cos.mul_const X₀).add ((hd_sin.const_mul ω⁻¹).mul_const V₀)).add hd_force
  refine hd_hom.congr_deriv ?_
  rw [detVelocity_def]
  field_simp [hω]

/-- Exact ODE velocity equation
$\frac{\mathrm{d}}{\mathrm{d}t} V^{\mathrm{det}}_t = -\omega^2 X^{\mathrm{det}}_t + g(t)$
for any continuous forcing $g$ and $\omega \ne 0$. -/
theorem hasDerivAt_detVelocity {ω : ℝ} (hω : ω ≠ 0) (X₀ V₀ : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    (t : ℝ) :
    HasDerivAt (detVelocity ω X₀ V₀ g) (-ω ^ 2 * detPosition ω X₀ V₀ g t + g t) t := by
  have hc : Continuous fun s ↦ Real.cos (s * ω) * g s := by fun_prop
  have hs : Continuous fun s ↦ Real.sin (s * ω) * g s := by fun_prop
  have hd_Ic : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, Real.cos (s * ω) * g s)
      (Real.cos (t * ω) * g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter volume (nhds t)) hc.continuousAt
  have hd_Is : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, Real.sin (s * ω) * g s)
      (Real.sin (t * ω) * g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hs.intervalIntegrable 0 t)
      (hs.stronglyMeasurableAtFilter volume (nhds t)) hs.continuousAt
  have hd_lin : HasDerivAt (fun x : ℝ ↦ x * ω) ω t := by
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const ω
  have hd_sin : HasDerivAt (fun x ↦ Real.sin (x * ω)) (Real.cos (t * ω) * ω) t := hd_lin.sin
  have hd_cos : HasDerivAt (fun x ↦ Real.cos (x * ω)) (-Real.sin (t * ω) * ω) t := hd_lin.cos
  have hd_force : HasDerivAt (detVelocityForce ω g) (-ω ^ 2 * detPositionForce ω g t + g t) t := by
    have hfun : detVelocityForce ω g = fun x ↦
        Real.cos (x * ω) * (∫ s in (0 : ℝ)..x, Real.cos (s * ω) * g s) +
          Real.sin (x * ω) * (∫ s in (0 : ℝ)..x, Real.sin (s * ω) * g s) :=
      funext (detVelocityForce_eq_trig_split ω hg)
    rw [hfun, detPositionForce_eq_trig_split ω hg t]
    have hcomb := (hd_cos.mul hd_Ic).add (hd_sin.mul hd_Is)
    refine hcomb.congr_deriv ?_
    have hcs := Real.cos_sq_add_sin_sq (t * ω)
    set Ic := ∫ s in (0 : ℝ)..t, Real.cos (s * ω) * g s
    set Is := ∫ s in (0 : ℝ)..t, Real.sin (s * ω) * g s
    have h1 : (-Real.sin (t * ω) * ω * Ic + Real.cos (t * ω) * (Real.cos (t * ω) * g t)) +
        (Real.cos (t * ω) * ω * Is + Real.sin (t * ω) * (Real.sin (t * ω) * g t)) =
        -ω * (Real.sin (t * ω) * Ic - Real.cos (t * ω) * Is) +
          (Real.cos (t * ω) ^ 2 + Real.sin (t * ω) ^ 2) * g t := by ring
    rw [h1, hcs, one_mul]
    field_simp [hω]
  have hd_hom := ((hd_sin.const_mul (-ω)).mul_const X₀).add (hd_cos.mul_const V₀) |>.add hd_force
  refine hd_hom.congr_deriv ?_
  rw [detPosition_def]
  field_simp [hω]
  ring

/-- Integrated position equation
$X^{\mathrm{det}}_t - X_0 = \int_0^t V^{\mathrm{det}}_s\,\mathrm{d}s$
for continuous forcing $g$ and $\omega \ne 0$. -/
theorem detPosition_eq_add_intervalIntegral_detVelocity {ω : ℝ} (hω : ω ≠ 0) (X₀ V₀ : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    detPosition ω X₀ V₀ g t - X₀ = ∫ s in (0 : ℝ)..t, detVelocity ω X₀ V₀ g s := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_detPosition hω X₀ V₀ hg s)
    ((continuous_detVelocity ω X₀ V₀ hg).intervalIntegrable 0 t)
  simpa only [detPosition_zero] using h.symm

/-- Integrated velocity equation
$V^{\mathrm{det}}_t - V_0 = -\omega^2 \int_0^t X^{\mathrm{det}}_s\,\mathrm{d}s +
\int_0^t g(s)\,\mathrm{d}s$ for continuous forcing $g$ and $\omega \ne 0$. -/
theorem detVelocity_eq_add_intervalIntegral_detPosition {ω : ℝ} (hω : ω ≠ 0) (X₀ V₀ : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    detVelocity ω X₀ V₀ g t - V₀ =
      -ω ^ 2 * (∫ s in (0 : ℝ)..t, detPosition ω X₀ V₀ g s) + ∫ s in (0 : ℝ)..t, g s := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_detVelocity hω X₀ V₀ hg s)
    (((continuous_const.mul (continuous_detPosition ω X₀ V₀ hg)).add hg).intervalIntegrable 0 t)
  have hint :
      ∫ s in (0 : ℝ)..t, (-ω ^ 2 * detPosition ω X₀ V₀ g s + g s) =
        -ω ^ 2 * (∫ s in (0 : ℝ)..t, detPosition ω X₀ V₀ g s) + ∫ s in (0 : ℝ)..t, g s := by
    rw [intervalIntegral.integral_add
        (f := fun s ↦ -ω ^ 2 * detPosition ω X₀ V₀ g s) (g := g)
        ((continuous_const.mul (continuous_detPosition ω X₀ V₀ hg)).intervalIntegrable 0 t)
        (hg.intervalIntegrable 0 t),
      intervalIntegral.integral_const_mul]
  simpa only [detVelocity_zero, hint] using h.symm

/-- Uniform-grid decomposition of `detPositionForce` into step-by-step subinterval sine and cosine
integrals (exact deterministic term $\hat{d}_1$ in Section 4, without the spurious
$\varepsilon$ factor). -/
theorem detPositionForce_eq_sum_subintervals (ω h : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) :
    detPositionForce ω g (n * h) =
      ω⁻¹ * ∑ j ∈ Finset.range n,
        (Real.cos (j * h * ω) *
            (∫ s in (((n - j - 1 : ℕ) : ℝ) * h)..(((n - j : ℕ) : ℝ) * h),
              Real.sin ((((n - j : ℕ) : ℝ) * h - s) * ω) * g s) +
          Real.sin (j * h * ω) *
            (∫ s in (((n - j - 1 : ℕ) : ℝ) * h)..(((n - j : ℕ) : ℝ) * h),
              Real.cos ((((n - j : ℕ) : ℝ) * h - s) * ω) * g s)) := by
  rw [detPositionForce_def]
  congr 1
  have hsplit : (∫ s in (0 : ℝ)..(n * h), Real.sin ((n * h - s) * ω) * g s) =
      ∑ m ∈ Finset.range n,
        ∫ s in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h), Real.sin ((n * h - s) * ω) * g s := by
    have h0 : (0 : ℝ) = ((0 : ℕ) : ℝ) * h := by simp
    conv_lhs => rw [h0]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (a := fun m : ℕ ↦ (m : ℝ) * h) fun m _ ↦
        (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
  rw [hsplit, ← Finset.sum_range_reflect (fun m ↦
    ∫ s in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h), Real.sin ((n * h - s) * ω) * g s) n]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  have hidx : n - 1 - j = n - j - 1 := by omega
  rw [hidx, show n - j - 1 + 1 = n - j by omega]
  have htrig : ∀ s : ℝ, Real.sin (((n : ℝ) * h - s) * ω) * g s =
      Real.cos (j * h * ω) * (Real.sin ((((n - j : ℕ) : ℝ) * h - s) * ω) * g s) +
        Real.sin (j * h * ω) * (Real.cos ((((n - j : ℕ) : ℝ) * h - s) * ω) * g s) := fun s ↦ by
    have hsub : ((n : ℝ) * h - s) * ω =
        j * h * ω + ((((n - j : ℕ) : ℝ) * h - s) * ω) := by
      rw [Nat.cast_sub hjn.le]; ring
    rw [hsub, Real.sin_add]; ring
  simp_rw [htrig]
  rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Uniform-grid decomposition of `detVelocityForce` into step-by-step subinterval sine and cosine
integrals (the exact deterministic velocity term $\hat{d}_2$, with the correct signs
$-\sin(jh\omega)\int\sin + \cos(jh\omega)\int\cos$). -/
theorem detVelocityForce_eq_sum_subintervals (ω h : ℝ) {g : ℝ → ℝ} (hg : Continuous g) (n : ℕ) :
    detVelocityForce ω g (n * h) =
      ∑ j ∈ Finset.range n,
        (-Real.sin (j * h * ω) *
            (∫ s in (((n - j - 1 : ℕ) : ℝ) * h)..(((n - j : ℕ) : ℝ) * h),
              Real.sin ((((n - j : ℕ) : ℝ) * h - s) * ω) * g s) +
          Real.cos (j * h * ω) *
            (∫ s in (((n - j - 1 : ℕ) : ℝ) * h)..(((n - j : ℕ) : ℝ) * h),
              Real.cos ((((n - j : ℕ) : ℝ) * h - s) * ω) * g s)) := by
  rw [detVelocityForce_def]
  have hsplit : (∫ s in (0 : ℝ)..(n * h), Real.cos ((n * h - s) * ω) * g s) =
      ∑ m ∈ Finset.range n,
        ∫ s in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h), Real.cos ((n * h - s) * ω) * g s := by
    have h0 : (0 : ℝ) = ((0 : ℕ) : ℝ) * h := by simp
    conv_lhs => rw [h0]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (a := fun m : ℕ ↦ (m : ℝ) * h) fun m _ ↦
        (Continuous.intervalIntegrable (by fun_prop) _ _)).symm
  rw [hsplit, ← Finset.sum_range_reflect (fun m ↦
    ∫ s in ((m : ℝ) * h)..(((m + 1 : ℕ) : ℝ) * h), Real.cos ((n * h - s) * ω) * g s) n]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  have hidx : n - 1 - j = n - j - 1 := by omega
  rw [hidx, show n - j - 1 + 1 = n - j by omega]
  have htrig : ∀ s : ℝ, Real.cos (((n : ℝ) * h - s) * ω) * g s =
      -Real.sin (j * h * ω) * (Real.sin ((((n - j : ℕ) : ℝ) * h - s) * ω) * g s) +
        Real.cos (j * h * ω) * (Real.cos ((((n - j : ℕ) : ℝ) * h - s) * ω) * g s) := fun s ↦ by
    have hsub : ((n : ℝ) * h - s) * ω =
        j * h * ω + ((((n - j : ℕ) : ℝ) * h - s) * ω) := by
      rw [Nat.cast_sub hjn.le]; ring
    rw [hsub, Real.cos_add]; ring
  simp_rw [htrig]
  rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

end DeterministicForcing

end Papers.arxiv_2101_03372
