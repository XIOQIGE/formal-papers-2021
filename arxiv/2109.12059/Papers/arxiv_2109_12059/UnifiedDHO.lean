module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "Effect of nonlocal
   transformations on the linearizability and exact solvability of the nonlinear generalized
   modified Emden type equations", arXiv:2109.12059 (v1), https://arxiv.org/abs/2109.12059, DOI:
   https://doi.org/10.1142/S0219887822501584. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_12059.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unified Damped and Anti-Damped Harmonic Oscillator Solutions and PDM Reduction

Formalizes Section 4 of Mustafa (`arXiv:2109.12059v1`), proving parameter absorption of the two
DHO solution branches into the unified general solution `dhoUnifiedSol`, real-valuedness and
explicit regime specializations (under-damped, critically damped, over-damped), ODE verification
for both damped and anti-damped oscillators, initial-value solvability, and the position-dependent
mass (PDM) coordinate transformation mapping mixed-type Liénard equations to the GMEE.

## Main declarations

- `dhoPlusSol_eq_dhoUnifiedSol`, `dhoMinusSol_eq_dhoUnifiedSol`:
  parameter absorption of `dhoPlusSol` and `dhoMinusSol` into `dhoUnifiedSol` (eqs. 32–34).
- `dhoUnifiedSolComplex_im_eq_zero`:
  real-valuedness of `dhoUnifiedSolComplex` for all real parameters and times.
- `dhoUnifiedSol_underdamped`, `dhoUnifiedSol_critical`, `dhoUnifiedSol_overdamped`:
  explicit real closed-form formulas across `η < 1`, `η = 1`, and `η ≥ 1`.
- `dhoUnifiedSol_solves_dhoSigned`, `dhoUnifiedSol_solves_dhoPlus`:
  verification that `dhoUnifiedSol` solves the damped/anti-damped DHO equations (eqs. 19, 35).
- `dhoUnifiedSol_initial_values`, `dhoUnifiedSol_critical_deriv_eq`,
  `erratum_dhoUnifiedSol_critical_initial_values_counterexample`:
  matching arbitrary initial position and velocity `(u₀, v₀)` at `t = 0` away from `η = ±1`,
  and critical-damping boundary obstruction at `η = ±1`.
- `hasDerivAt_pdmCoordMap`, `deriv_pdmCoordMap`, `gmeeResidual_pdmCoordMap`,
  `gmeeResidual_pdmCoordMap_eq_zero`:
  derivative of the PDM coordinate transformation `q(t) = √(Q(x(t))) x(t)` and reduction of the
  GMEE to a mixed-type Liénard equation.

## Source correspondence

- `U-DHO-Gsol`, `At`, `Bt` (`GMEE-PDM.tex:385-407`)
- `DHO1-eq`, `U1-DHO-Gsol`, regime specializations and initial conditions (`GMEE-PDM.tex:408-420`)
- PDM coordinate transformation `q(t) ↦ √(Q(x(t))) x(t)` (`GMEE-PDM.tex:422`)
-/

public section

namespace Papers.arxiv_2109_12059

open scoped ComplexOrder

/-! ### Parameter Absorption into the Unified DHO General Solution -/

/-- Parameter absorption for the first DHO branch (`GMEE2` linearization, eqs. 25, 32–34):
setting `A' = 2 A` and `B' = -A / (ω η)` identifies `dhoPlusSol A ω η` with
`dhoUnifiedSol 1 (2 * A) (-(A / (ω * η))) ω η`. -/
theorem dhoPlusSol_eq_dhoUnifiedSol {ω η : ℝ} (hω : ω ≠ 0) (hη : η ≠ 0) (A t : ℝ) :
    dhoPlusSol A ω η t = dhoUnifiedSol 1 (2 * A) (-(A / (ω * η))) ω η t := by
  simp only [dhoPlusSol_apply, dhoUnifiedSol_apply, dhoPlusSolComplex_apply,
    dhoUnifiedSolComplex_apply]
  congr 1
  push_cast
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  field_simp [hωc, hηc]
  ring

/-- Parameter absorption for the second DHO branch (`MEE1` linearization, eqs. 31–34):
setting `A' = A / α` and `B' = B / α` identifies `dhoMinusSol α A B ω η` with
`dhoUnifiedSol 1 (A / α) (B / α) ω η`. -/
theorem dhoMinusSol_eq_dhoUnifiedSol {α : ℝ} (hα : α ≠ 0) (A B ω η t : ℝ) :
    dhoMinusSol α A B ω η t = dhoUnifiedSol 1 (A / α) (B / α) ω η t := by
  simp only [dhoMinusSol_apply, dhoUnifiedSol_apply, dhoMinusSolComplex_apply,
    dhoUnifiedSolComplex_apply]
  congr 1
  push_cast
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  field_simp [hαc]

/-! ### Regime Reductions and Real-Valuedness of the Unified Solution -/

private lemma dhoCharRoot_of_one_le_sq {η : ℝ} (hη : 1 ≤ η ^ 2) (ω : ℝ) :
    dhoCharRoot ω η = ((ω * Real.sqrt (η ^ 2 - 1) : ℝ) : ℂ) := by
  have h0 : 0 ≤ η ^ 2 - 1 := sub_nonneg.mpr hη
  have h0c : (0 : ℂ) ≤ ((η ^ 2 - 1 : ℝ) : ℂ) := by exact_mod_cast h0
  simp only [dhoCharRoot_apply]
  have hcast : ((η : ℂ) ^ 2 - 1) = ((η ^ 2 - 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.sqrt_of_nonneg h0c, Complex.ofReal_re, Complex.ofReal_mul]

private lemma dhoCharRoot_of_sq_le_one {η : ℝ} (hη : η ^ 2 ≤ 1) (ω : ℝ) :
    dhoCharRoot ω η = Complex.I * ((ω * Real.sqrt (1 - η ^ 2) : ℝ) : ℂ) := by
  have h0 : 0 ≤ 1 - η ^ 2 := sub_nonneg.mpr hη
  have h0c : (0 : ℂ) ≤ ((1 - η ^ 2 : ℝ) : ℂ) := by exact_mod_cast h0
  simp only [dhoCharRoot_apply]
  have hcast : ((η : ℂ) ^ 2 - 1) = -((1 - η ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.sqrt_neg_of_nonneg h0c, Complex.sqrt_of_nonneg h0c, Complex.ofReal_re]
  push_cast
  ring

private lemma dhoCharRoot_sq (ω η : ℝ) :
    dhoCharRoot ω η ^ 2 = (ω : ℂ) ^ 2 * ((η : ℂ) ^ 2 - 1) := by
  rcases le_total 1 (η ^ 2) with hη | hη
  · rw [dhoCharRoot_of_one_le_sq hη ω]
    have hsq : Real.sqrt (η ^ 2 - 1) ^ 2 = η ^ 2 - 1 := Real.sq_sqrt (sub_nonneg.mpr hη)
    have hcast :
        (((ω * Real.sqrt (η ^ 2 - 1) : ℝ) : ℂ)) ^ 2 =
          ((ω ^ 2 * Real.sqrt (η ^ 2 - 1) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, hsq]
    push_cast
    ring
  · rw [dhoCharRoot_of_sq_le_one hη ω]
    have hsq : Real.sqrt (1 - η ^ 2) ^ 2 = 1 - η ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hη)
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      (Complex.I * ((ω * Real.sqrt (1 - η ^ 2) : ℝ) : ℂ)) ^ 2
          = Complex.I ^ 2 * ((ω ^ 2 * Real.sqrt (1 - η ^ 2) ^ 2 : ℝ) : ℂ) := by
            push_cast; ring
      _ = (-1) * ((ω ^ 2 * (1 - η ^ 2) : ℝ) : ℂ) := by rw [hI, hsq]
      _ = (ω : ℂ) ^ 2 * ((η : ℂ) ^ 2 - 1) := by push_cast; ring

private lemma dhoUnifiedSolComplex_eq_ofReal_over (s A B ω : ℝ) {η : ℝ} (hη : 1 ≤ η ^ 2) (t : ℝ) :
    dhoUnifiedSolComplex s A B ω η t =
      (((A * Real.cosh (ω * Real.sqrt (η ^ 2 - 1) * t) +
        B * (ω * Real.sqrt (η ^ 2 - 1)) * Real.sinh (ω * Real.sqrt (η ^ 2 - 1) * t)) *
        Real.exp (-s * ω * η * t) : ℝ) : ℂ) := by
  simp only [dhoUnifiedSolComplex_apply]
  rw [dhoCharRoot_of_one_le_sq hη ω]
  have hmul :
      ((ω * Real.sqrt (η ^ 2 - 1) : ℝ) : ℂ) * (t : ℂ) =
        ((ω * Real.sqrt (η ^ 2 - 1) * t : ℝ) : ℂ) := by push_cast; ring
  have hexp :
      -(s : ℂ) * (ω : ℂ) * (η : ℂ) * (t : ℂ) = ((-s * ω * η * t : ℝ) : ℂ) := by push_cast; ring
  rw [hmul, hexp, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_exp]
  push_cast
  ring

private lemma dhoUnifiedSolComplex_eq_ofReal_under (s A B ω : ℝ) {η : ℝ} (hη : η ^ 2 ≤ 1) (t : ℝ) :
    dhoUnifiedSolComplex s A B ω η t =
      (((A * Real.cos (ω * Real.sqrt (1 - η ^ 2) * t) -
        B * (ω * Real.sqrt (1 - η ^ 2)) * Real.sin (ω * Real.sqrt (1 - η ^ 2) * t)) *
        Real.exp (-s * ω * η * t) : ℝ) : ℂ) := by
  simp only [dhoUnifiedSolComplex_apply]
  rw [dhoCharRoot_of_sq_le_one hη ω]
  set θ : ℝ := ω * Real.sqrt (1 - η ^ 2) * t
  have hmul :
      Complex.I * ((ω * Real.sqrt (1 - η ^ 2) : ℝ) : ℂ) * (t : ℂ) = (θ : ℂ) * Complex.I := by
    simp only [θ]
    push_cast
    ring
  have hexp :
      -(s : ℂ) * (ω : ℂ) * (η : ℂ) * (t : ℂ) = ((-s * ω * η * t : ℝ) : ℂ) := by push_cast; ring
  rw [hmul, hexp, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_exp]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    ((A : ℂ) * (Real.cos θ : ℂ) +
        (B : ℂ) * (Complex.I * ((ω * Real.sqrt (1 - η ^ 2) : ℝ) : ℂ)) *
          ((Real.sin θ : ℂ) * Complex.I)) * (Real.exp (-s * ω * η * t) : ℂ)
      = ((A : ℂ) * (Real.cos θ : ℂ) +
          Complex.I ^ 2 * ((B : ℂ) * ((ω * Real.sqrt (1 - η ^ 2) : ℝ) : ℂ) *
            (Real.sin θ : ℂ))) * (Real.exp (-s * ω * η * t) : ℂ) := by ring
    _ = (((A * Real.cos (ω * Real.sqrt (1 - η ^ 2) * t) -
          B * (ω * Real.sqrt (1 - η ^ 2)) * Real.sin (ω * Real.sqrt (1 - η ^ 2) * t)) *
          Real.exp (-s * ω * η * t) : ℝ) : ℂ) := by
        rw [hI]
        simp only [θ]
        push_cast
        ring

/-- The complex unified DHO expression `dhoUnifiedSolComplex` has identically zero imaginary part
for all real parameters `(s, A, B, ω, η)` and all `t : ℝ` (`GMEE-PDM.tex:408`). -/
theorem dhoUnifiedSolComplex_im_eq_zero (s A B ω η t : ℝ) :
    (dhoUnifiedSolComplex s A B ω η t).im = 0 := by
  rcases le_total 1 (η ^ 2) with hη | hη
  · rw [dhoUnifiedSolComplex_eq_ofReal_over s A B ω hη t, Complex.ofReal_im]
  · rw [dhoUnifiedSolComplex_eq_ofReal_under s A B ω hη t, Complex.ofReal_im]

/-- Under-damped specialization (`0 ≤ η < 1`) of the unified DHO general solution, reducing
hyperbolic functions of imaginary frequency to real trigonometric functions (`GMEE-PDM.tex:408`). -/
theorem dhoUnifiedSol_underdamped (s A B ω : ℝ) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) (t : ℝ) :
    dhoUnifiedSol s A B ω η t =
      (A * Real.cos (ω * Real.sqrt (1 - η ^ 2) * t) -
        B * (ω * Real.sqrt (1 - η ^ 2)) * Real.sin (ω * Real.sqrt (1 - η ^ 2) * t)) *
        Real.exp (-s * ω * η * t) := by
  have hsq : η ^ 2 ≤ 1 := by nlinarith
  simp only [dhoUnifiedSol_apply]
  rw [dhoUnifiedSolComplex_eq_ofReal_under s A B ω hsq t, Complex.ofReal_re]

/-- Critically damped specialization (`η = 1`) of the unified DHO general solution
(`GMEE-PDM.tex:408`). -/
theorem dhoUnifiedSol_critical (s A B ω t : ℝ) :
    dhoUnifiedSol s A B ω 1 t = A * Real.exp (-s * ω * t) := by
  have h1 : (1 : ℝ) ^ 2 ≤ 1 := by norm_num
  simp only [dhoUnifiedSol_apply]
  rw [dhoUnifiedSolComplex_eq_ofReal_under s A B ω h1 t, Complex.ofReal_re]
  norm_num

/-- Over-damped specialization (`1 ≤ η`) of the unified DHO general solution
(`GMEE-PDM.tex:408`). -/
theorem dhoUnifiedSol_overdamped (s A B ω : ℝ) {η : ℝ} (hη : 1 ≤ η) (t : ℝ) :
    dhoUnifiedSol s A B ω η t =
      (A * Real.cosh (ω * Real.sqrt (η ^ 2 - 1) * t) +
        B * (ω * Real.sqrt (η ^ 2 - 1)) * Real.sinh (ω * Real.sqrt (η ^ 2 - 1) * t)) *
        Real.exp (-s * ω * η * t) := by
  have hsq : 1 ≤ η ^ 2 := by nlinarith
  simp only [dhoUnifiedSol_apply]
  rw [dhoUnifiedSolComplex_eq_ofReal_over s A B ω hsq t, Complex.ofReal_re]

/-! ### Derivatives, ODE Verification, and Initial Value Problem -/

private noncomputable def dhoUnifiedSolComplexDeriv (s A B ω η : ℝ) (t : ℝ) : ℂ :=
  let β := dhoCharRoot ω η
  let γ := -(s : ℂ) * (ω : ℂ) * (η : ℂ)
  (((A : ℂ) * γ + (B : ℂ) * β ^ 2) * Complex.cosh (β * (t : ℂ)) +
    ((A : ℂ) * β + (B : ℂ) * β * γ) * Complex.sinh (β * (t : ℂ))) *
    Complex.exp (γ * (t : ℂ))

private noncomputable def dhoUnifiedSolComplexSecondDeriv (s A B ω η : ℝ) (t : ℝ) : ℂ :=
  let β := dhoCharRoot ω η
  let γ := -(s : ℂ) * (ω : ℂ) * (η : ℂ)
  (((A : ℂ) * (γ ^ 2 + β ^ 2) + 2 * (B : ℂ) * β ^ 2 * γ) * Complex.cosh (β * (t : ℂ)) +
    (2 * (A : ℂ) * β * γ + (B : ℂ) * β * (γ ^ 2 + β ^ 2)) * Complex.sinh (β * (t : ℂ))) *
    Complex.exp (γ * (t : ℂ))

private lemma hasDerivAt_dhoUnifiedSolComplex (s A B ω η t : ℝ) :
    HasDerivAt (dhoUnifiedSolComplex s A B ω η) (dhoUnifiedSolComplexDeriv s A B ω η t) t := by
  rw [dhoUnifiedSolComplex_def]
  set β := dhoCharRoot ω η
  set γ := -(s : ℂ) * (ω : ℂ) * (η : ℂ)
  have ht : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have hβt : HasDerivAt (fun r : ℝ ↦ β * (r : ℂ)) β t := by
    simpa using ht.const_mul β
  have hγt : HasDerivAt (fun r : ℝ ↦ γ * (r : ℂ)) γ t := by
    simpa using ht.const_mul γ
  have hcosh : HasDerivAt (fun r : ℝ ↦ Complex.cosh (β * (r : ℂ)))
      (β • Complex.sinh (β * (t : ℂ))) t :=
    HasDerivAt.scomp (g₁ := Complex.cosh) t (Complex.hasDerivAt_cosh (β * (t : ℂ))) hβt
  have hsinh : HasDerivAt (fun r : ℝ ↦ Complex.sinh (β * (r : ℂ)))
      (β • Complex.cosh (β * (t : ℂ))) t :=
    HasDerivAt.scomp (g₁ := Complex.sinh) t (Complex.hasDerivAt_sinh (β * (t : ℂ))) hβt
  have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp (γ * (r : ℂ)))
      (γ • Complex.exp (γ * (t : ℂ))) t :=
    (Complex.hasDerivAt_exp (γ * (t : ℂ))).scomp t hγt
  have hlin : HasDerivAt
      (fun r : ℝ ↦ (A : ℂ) * Complex.cosh (β * (r : ℂ)) +
        (B : ℂ) * β * Complex.sinh (β * (r : ℂ)))
      ((A : ℂ) * (β • Complex.sinh (β * (t : ℂ))) +
        (B : ℂ) * β * (β • Complex.cosh (β * (t : ℂ)))) t :=
    (hcosh.const_mul (A : ℂ)).add (hsinh.const_mul ((B : ℂ) * β))
  exact (hlin.mul hexp).congr_deriv
    (by simp only [dhoUnifiedSolComplexDeriv, smul_eq_mul, β, γ]; ring)

private lemma hasDerivAt_dhoUnifiedSolComplexDeriv (s A B ω η t : ℝ) :
    HasDerivAt (dhoUnifiedSolComplexDeriv s A B ω η)
      (dhoUnifiedSolComplexSecondDeriv s A B ω η t) t := by
  set β := dhoCharRoot ω η
  set γ := -(s : ℂ) * (ω : ℂ) * (η : ℂ)
  set c₁ := (A : ℂ) * γ + (B : ℂ) * β ^ 2
  set c₂ := (A : ℂ) * β + (B : ℂ) * β * γ
  have ht : HasDerivAt (fun r : ℝ ↦ (r : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have hβt : HasDerivAt (fun r : ℝ ↦ β * (r : ℂ)) β t := by
    simpa using ht.const_mul β
  have hγt : HasDerivAt (fun r : ℝ ↦ γ * (r : ℂ)) γ t := by
    simpa using ht.const_mul γ
  have hcosh : HasDerivAt (fun r : ℝ ↦ Complex.cosh (β * (r : ℂ)))
      (β • Complex.sinh (β * (t : ℂ))) t :=
    HasDerivAt.scomp (g₁ := Complex.cosh) t (Complex.hasDerivAt_cosh (β * (t : ℂ))) hβt
  have hsinh : HasDerivAt (fun r : ℝ ↦ Complex.sinh (β * (r : ℂ)))
      (β • Complex.cosh (β * (t : ℂ))) t :=
    HasDerivAt.scomp (g₁ := Complex.sinh) t (Complex.hasDerivAt_sinh (β * (t : ℂ))) hβt
  have hexp : HasDerivAt (fun r : ℝ ↦ Complex.exp (γ * (r : ℂ)))
      (γ • Complex.exp (γ * (t : ℂ))) t :=
    (Complex.hasDerivAt_exp (γ * (t : ℂ))).scomp t hγt
  have hlin : HasDerivAt
      (fun r : ℝ ↦ c₁ * Complex.cosh (β * (r : ℂ)) + c₂ * Complex.sinh (β * (r : ℂ)))
      (c₁ * (β • Complex.sinh (β * (t : ℂ))) + c₂ * (β • Complex.cosh (β * (t : ℂ)))) t :=
    (hcosh.const_mul c₁).add (hsinh.const_mul c₂)
  exact (hlin.mul hexp).congr_deriv
    (by simp only [dhoUnifiedSolComplexSecondDeriv, smul_eq_mul, c₁, c₂, β, γ]; ring)

private lemma deriv_dhoUnifiedSol_eq (s A B ω η t : ℝ) :
    deriv (dhoUnifiedSol s A B ω η) t = (dhoUnifiedSolComplexDeriv s A B ω η t).re := by
  rw [dhoUnifiedSol_def]
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_dhoUnifiedSolComplex s A B ω η t)).deriv

private lemma secondDeriv_dhoUnifiedSol_eq (s A B ω η t : ℝ) :
    deriv (deriv (dhoUnifiedSol s A B ω η)) t =
      (dhoUnifiedSolComplexSecondDeriv s A B ω η t).re := by
  have hfun : deriv (dhoUnifiedSol s A B ω η) =
      fun r ↦ (dhoUnifiedSolComplexDeriv s A B ω η r).re :=
    funext (deriv_dhoUnifiedSol_eq s A B ω η)
  rw [hfun]
  exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_dhoUnifiedSolComplexDeriv s A B ω η t)).deriv

/-- The unified solution `dhoUnifiedSol s A B ω η` solves the signed damped/anti-damped harmonic
oscillator equation `U''(t) + 2 s ω η U'(t) + ω^2 U(t) = 0` (`DHO1-eq`, eq. 35) for every sign
`s` with `s^2 = 1` and all real parameters `A, B, ω, η`. -/
theorem dhoUnifiedSol_solves_dhoSigned {s : ℝ} (hs : s ^ 2 = 1) (A B ω η t : ℝ) :
    dhoSignedResidual s (ω * η) ω (dhoUnifiedSol s A B ω η) t = 0 := by
  simp only [dhoSignedResidual_apply, dhoUnifiedSol_apply, deriv_dhoUnifiedSol_eq,
    secondDeriv_dhoUnifiedSol_eq]
  have hre :
      (dhoUnifiedSolComplexSecondDeriv s A B ω η t).re +
        2 * s * (ω * η) * (dhoUnifiedSolComplexDeriv s A B ω η t).re +
        ω ^ 2 * (dhoUnifiedSolComplex s A B ω η t).re =
      (dhoUnifiedSolComplexSecondDeriv s A B ω η t +
        2 * (s : ℂ) * ((ω : ℂ) * (η : ℂ)) * dhoUnifiedSolComplexDeriv s A B ω η t +
        (ω : ℂ) ^ 2 * dhoUnifiedSolComplex s A B ω η t).re := by
    simp [Complex.add_re, Complex.mul_re, sq]
  rw [hre]
  have hβ2 : dhoCharRoot ω η ^ 2 = (ω : ℂ) ^ 2 * ((η : ℂ) ^ 2 - 1) := dhoCharRoot_sq ω η
  have hs2 : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hzero :
      dhoUnifiedSolComplexSecondDeriv s A B ω η t +
        2 * (s : ℂ) * ((ω : ℂ) * (η : ℂ)) * dhoUnifiedSolComplexDeriv s A B ω η t +
        (ω : ℂ) ^ 2 * dhoUnifiedSolComplex s A B ω η t = 0 := by
    simp only [dhoUnifiedSolComplexSecondDeriv, dhoUnifiedSolComplexDeriv,
      dhoUnifiedSolComplex_apply]
    linear_combination
      ((A : ℂ) * Complex.cosh (dhoCharRoot ω η * (t : ℂ)) +
        (B : ℂ) * dhoCharRoot ω η * Complex.sinh (dhoCharRoot ω η * (t : ℂ))) *
        Complex.exp (-(s : ℂ) * (ω : ℂ) * (η : ℂ) * (t : ℂ)) *
        (hβ2 - (ω : ℂ) ^ 2 * (η : ℂ) ^ 2 * hs2)
  rw [hzero, Complex.zero_re]

/-- Specialization of `dhoUnifiedSol_solves_dhoSigned` to `s = 1`, verifying that
`dhoUnifiedSol 1 A B ω η` solves `U''(t) + 2 ω η U'(t) + ω^2 U(t) = 0` (`DHO-eq`, eq. 19). -/
theorem dhoUnifiedSol_solves_dhoPlus (A B ω η t : ℝ) :
    dhoPlusResidual (ω * η) ω (dhoUnifiedSol 1 A B ω η) t = 0 := by
  have h := dhoUnifiedSol_solves_dhoSigned (s := 1) (by norm_num) A B ω η t
  simpa [dhoSignedResidual_apply, dhoPlusResidual_apply] using h

/-- Initial-value solvability for `dhoUnifiedSol` (`GMEE-PDM.tex:408`): for `ω ≠ 0` and
non-critical damping `η ≠ 1`, `η ≠ -1`, choosing `A = u₀` and
`B = (v₀ + s * ω * η * u₀) / (ω ^ 2 * (η ^ 2 - 1))` matches arbitrary initial data
`U(0) = u₀` and `U'(0) = v₀`. -/
theorem dhoUnifiedSol_initial_values (s : ℝ) {ω η : ℝ} (hω : ω ≠ 0) (hη1 : η ≠ 1) (hηm1 : η ≠ -1)
    (u₀ v₀ : ℝ) :
    let A := u₀
    let B := (v₀ + s * ω * η * u₀) / (ω ^ 2 * (η ^ 2 - 1))
    dhoUnifiedSol s A B ω η 0 = u₀ ∧ deriv (dhoUnifiedSol s A B ω η) 0 = v₀ := by
  dsimp only
  constructor
  · simp [dhoUnifiedSol_apply, dhoUnifiedSolComplex_apply]
  · rw [deriv_dhoUnifiedSol_eq]
    simp only [dhoUnifiedSolComplexDeriv, Complex.ofReal_zero, mul_zero, Complex.cosh_zero,
      Complex.sinh_zero, Complex.exp_zero, mul_one, add_zero]
    have hβ2 : dhoCharRoot ω η ^ 2 = (ω : ℂ) ^ 2 * ((η : ℂ) ^ 2 - 1) := dhoCharRoot_sq ω η
    rw [hβ2]
    have hcast :
        (u₀ : ℂ) * (-(s : ℂ) * (ω : ℂ) * (η : ℂ)) +
          (((v₀ + s * ω * η * u₀) / (ω ^ 2 * (η ^ 2 - 1)) : ℝ) : ℂ) *
            ((ω : ℂ) ^ 2 * ((η : ℂ) ^ 2 - 1)) =
        ((u₀ * (-s * ω * η) +
          ((v₀ + s * ω * η * u₀) / (ω ^ 2 * (η ^ 2 - 1))) * (ω ^ 2 * (η ^ 2 - 1)) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.ofReal_re]
    have hηsq : η ^ 2 - 1 ≠ 0 := by
      intro h0
      have hfac : (η - 1) * (η + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h | h
      · exact hη1 (sub_eq_zero.mp h)
      · exact hηm1 (eq_neg_of_add_eq_zero_left h)
    have hdenom : ω ^ 2 * (η ^ 2 - 1) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hω) hηsq
    field_simp [hdenom]
    ring

/-- At the critical-damping boundary `η ^ 2 = 1`, `dhoCharRoot ω η = 0`, so `dhoUnifiedSol`
satisfies `U'(0) = -s ω η U(0)` independently of `B`. Consequently, the `B β sinh(β t)` mode
vanishes identically and `(U(0), U'(0))` cannot be prescribed arbitrarily without a secular term
`t exp(-s ω η t)`. -/
theorem dhoUnifiedSol_critical_deriv_eq (s A B ω : ℝ) {η : ℝ} (hη : η ^ 2 = 1) :
    deriv (dhoUnifiedSol s A B ω η) 0 = -s * ω * η * dhoUnifiedSol s A B ω η 0 := by
  have hβ2 : dhoCharRoot ω η ^ 2 = 0 := by
    rw [dhoCharRoot_sq]
    have hηC : (η : ℂ) ^ 2 - 1 = 0 := by
      have : ((η ^ 2 - 1 : ℝ) : ℂ) = 0 := by simp [hη]
      simpa using this
    rw [hηC, mul_zero]
  rw [deriv_dhoUnifiedSol_eq]
  simp only [dhoUnifiedSolComplexDeriv, Complex.ofReal_zero, mul_zero, Complex.cosh_zero,
    Complex.sinh_zero, Complex.exp_zero, mul_one, add_zero, hβ2, mul_zero]
  simp only [dhoUnifiedSol_apply, dhoUnifiedSolComplex_apply, Complex.ofReal_zero, mul_zero,
    Complex.cosh_zero, Complex.sinh_zero, Complex.exp_zero, mul_one, add_zero,
    Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Counterexample to the overbroad critical-damping initial-value claim at `GMEE-PDM.tex:408`
for eqs. (32) and (36): at `s = 1, ω = 1, η = 1`, no choice of `(A, B)` in `dhoUnifiedSol`
matches `U(0) = 0` and `U'(0) = 1`. -/
theorem erratum_dhoUnifiedSol_critical_initial_values_counterexample :
    ∃ s ω η u₀ v₀ : ℝ, s ^ 2 = 1 ∧ 0 < ω ∧ 0 < η ∧
      ∀ A B : ℝ, ¬(dhoUnifiedSol s A B ω η 0 = u₀ ∧ deriv (dhoUnifiedSol s A B ω η) 0 = v₀) := by
  refine ⟨1, 1, 1, 0, 1, by norm_num, by norm_num, by norm_num, fun A B ⟨h0, h1⟩ ↦ ?_⟩
  have hrel := dhoUnifiedSol_critical_deriv_eq 1 A B 1 (η := 1) (by norm_num)
  rw [h0, h1] at hrel
  norm_num at hrel

/-! ### Position-Dependent Mass (PDM) Coordinate Transformation -/

/-- Derivative of the position-dependent mass coordinate transformation
`q(t) = √(Q(x(t))) x(t)` at any point where `Q(x(t)) > 0` (`GMEE-PDM.tex:422`). -/
theorem hasDerivAt_pdmCoordMap {Q x : ℝ → ℝ} {t : ℝ} (hQpos : 0 < Q (x t))
    (hQ : DifferentiableAt ℝ Q (x t)) (hx : DifferentiableAt ℝ x t) :
    HasDerivAt (pdmCoordMap Q x)
      ((Real.sqrt (Q (x t)) + deriv Q (x t) * x t / (2 * Real.sqrt (Q (x t)))) * deriv x t) t := by
  rw [pdmCoordMap_def]
  have hQx : HasDerivAt (fun s ↦ Q (x s)) (deriv Q (x t) * deriv x t) t :=
    hQ.hasDerivAt.comp t hx.hasDerivAt
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (Q (x s)))
      ((1 / (2 * Real.sqrt (Q (x t)))) * (deriv Q (x t) * deriv x t)) t :=
    (Real.hasDerivAt_sqrt hQpos.ne').comp t hQx
  have hprod := hsqrt.mul hx.hasDerivAt
  exact hprod.congr_deriv (by ring)

/-- `deriv` form of `hasDerivAt_pdmCoordMap` for `q(t) = √(Q(x(t))) x(t)`. -/
theorem deriv_pdmCoordMap {Q x : ℝ → ℝ} {t : ℝ} (hQpos : 0 < Q (x t))
    (hQ : DifferentiableAt ℝ Q (x t)) (hx : DifferentiableAt ℝ x t) :
    deriv (pdmCoordMap Q x) t =
      (Real.sqrt (Q (x t)) + deriv Q (x t) * x t / (2 * Real.sqrt (Q (x t)))) * deriv x t :=
  (hasDerivAt_pdmCoordMap hQpos hQ hx).deriv

/-- Under the position-dependent mass coordinate transformation `q(t) = √(Q(x(t))) x(t)`
(`GMEE-PDM.tex:422`), the GMEE differential residual `gmeeResidual k a₁ a₂ q t` transforms
explicitly into a mixed-type Liénard differential expression in `(x(t), x'(t), x''(t))`
featuring a quadratic-in-velocity `x'(t)^2` term. -/
theorem gmeeResidual_pdmCoordMap {Q x : ℝ → ℝ} (k a₁ a₂ : ℝ) {t : ℝ}
    (hQ : ContDiff ℝ 2 Q) (hx : ContDiff ℝ 2 x) (hQpos : 0 < Q (x t)) :
    gmeeResidual k a₁ a₂ (pdmCoordMap Q x) t =
      (Real.sqrt (Q (x t)) + deriv Q (x t) * x t / (2 * Real.sqrt (Q (x t)))) *
        deriv (deriv x) t +
      (deriv Q (x t) / Real.sqrt (Q (x t)) +
        deriv (deriv Q) (x t) * x t / (2 * Real.sqrt (Q (x t))) -
        deriv Q (x t) ^ 2 * x t / (4 * Q (x t) * Real.sqrt (Q (x t)))) *
        deriv x t ^ 2 +
      (3 * k * Real.sqrt (Q (x t)) * x t + a₁) *
        (Real.sqrt (Q (x t)) + deriv Q (x t) * x t / (2 * Real.sqrt (Q (x t)))) *
        deriv x t +
      (a₂ * Real.sqrt (Q (x t)) * x t + a₁ * k * Q (x t) * x t ^ 2 +
        k ^ 2 * Q (x t) * Real.sqrt (Q (x t)) * x t ^ 3) := by
  have hQdiff : Differentiable ℝ Q := hQ.differentiable (by norm_num)
  have hxdiff : Differentiable ℝ x := hx.differentiable (by norm_num)
  have hQ'diff : Differentiable ℝ (deriv Q) := hQ.differentiable_deriv_two
  have hx'diff : Differentiable ℝ (deriv x) := hx.differentiable_deriv_two
  have hcont : ContinuousAt (fun s ↦ Q (x s)) t :=
    (hQdiff.continuous.comp hxdiff.continuous).continuousAt
  have hev : ∀ᶠ s in nhds t, 0 < Q (x s) := hcont.eventually (lt_mem_nhds hQpos)
  have hderiv_ev :
      deriv (pdmCoordMap Q x) =ᶠ[nhds t]
        fun s ↦ (Real.sqrt (Q (x s)) + deriv Q (x s) * x s / (2 * Real.sqrt (Q (x s)))) *
          deriv x s := by
    filter_upwards [hev] with s hs
    exact deriv_pdmCoordMap hs (hQdiff (x s)) (hxdiff s)
  have hQx : HasDerivAt (fun s ↦ Q (x s)) (deriv Q (x t) * deriv x t) t :=
    (hQdiff (x t)).hasDerivAt.comp t (hxdiff t).hasDerivAt
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (Q (x s)))
      ((1 / (2 * Real.sqrt (Q (x t)))) * (deriv Q (x t) * deriv x t)) t :=
    (Real.hasDerivAt_sqrt hQpos.ne').comp t hQx
  have hQ'x : HasDerivAt (fun s ↦ deriv Q (x s)) (deriv (deriv Q) (x t) * deriv x t) t :=
    (hQ'diff (x t)).hasDerivAt.comp t (hxdiff t).hasDerivAt
  have hnum : HasDerivAt (fun s ↦ deriv Q (x s) * x s)
      ((deriv (deriv Q) (x t) * deriv x t) * x t + deriv Q (x t) * deriv x t) t :=
    hQ'x.mul (hxdiff t).hasDerivAt
  have hden_ne : 2 * Real.sqrt (Q (x t)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr hQpos)
  have hden : HasDerivAt (fun s ↦ 2 * Real.sqrt (Q (x s)))
      (2 * ((1 / (2 * Real.sqrt (Q (x t)))) * (deriv Q (x t) * deriv x t))) t :=
    hsqrt.const_mul 2
  have hquo : HasDerivAt (fun s ↦ deriv Q (x s) * x s / (2 * Real.sqrt (Q (x s))))
      ((((deriv (deriv Q) (x t) * deriv x t) * x t + deriv Q (x t) * deriv x t) *
        (2 * Real.sqrt (Q (x t))) -
        (deriv Q (x t) * x t) *
          (2 * ((1 / (2 * Real.sqrt (Q (x t)))) * (deriv Q (x t) * deriv x t)))) /
        (2 * Real.sqrt (Q (x t))) ^ 2) t :=
    hnum.div hden hden_ne
  have hfac : HasDerivAt
      (fun s ↦ Real.sqrt (Q (x s)) + deriv Q (x s) * x s / (2 * Real.sqrt (Q (x s))))
      ((1 / (2 * Real.sqrt (Q (x t)))) * (deriv Q (x t) * deriv x t) +
        (((deriv (deriv Q) (x t) * deriv x t) * x t + deriv Q (x t) * deriv x t) *
          (2 * Real.sqrt (Q (x t))) -
          (deriv Q (x t) * x t) *
            (2 * ((1 / (2 * Real.sqrt (Q (x t)))) * (deriv Q (x t) * deriv x t)))) /
          (2 * Real.sqrt (Q (x t))) ^ 2) t :=
    hsqrt.add hquo
  have h2nd : HasDerivAt
      (fun s ↦ (Real.sqrt (Q (x s)) + deriv Q (x s) * x s / (2 * Real.sqrt (Q (x s)))) *
        deriv x s)
      (((1 / (2 * Real.sqrt (Q (x t)))) * (deriv Q (x t) * deriv x t) +
        (((deriv (deriv Q) (x t) * deriv x t) * x t + deriv Q (x t) * deriv x t) *
          (2 * Real.sqrt (Q (x t))) -
          (deriv Q (x t) * x t) *
            (2 * ((1 / (2 * Real.sqrt (Q (x t)))) * (deriv Q (x t) * deriv x t)))) /
          (2 * Real.sqrt (Q (x t))) ^ 2) * deriv x t +
        (Real.sqrt (Q (x t)) + deriv Q (x t) * x t / (2 * Real.sqrt (Q (x t)))) *
          deriv (deriv x) t) t :=
    hfac.mul (hx'diff t).hasDerivAt
  have hderiv2 : deriv (deriv (pdmCoordMap Q x)) t =
      ((1 / (2 * Real.sqrt (Q (x t)))) * (deriv Q (x t) * deriv x t) +
        (((deriv (deriv Q) (x t) * deriv x t) * x t + deriv Q (x t) * deriv x t) *
          (2 * Real.sqrt (Q (x t))) -
          (deriv Q (x t) * x t) *
            (2 * ((1 / (2 * Real.sqrt (Q (x t)))) * (deriv Q (x t) * deriv x t)))) /
          (2 * Real.sqrt (Q (x t))) ^ 2) * deriv x t +
      (Real.sqrt (Q (x t)) + deriv Q (x t) * x t / (2 * Real.sqrt (Q (x t)))) *
        deriv (deriv x) t := by
    rw [hderiv_ev.deriv_eq]
    exact h2nd.deriv
  have hderiv1 : deriv (pdmCoordMap Q x) t =
      (Real.sqrt (Q (x t)) + deriv Q (x t) * x t / (2 * Real.sqrt (Q (x t)))) * deriv x t :=
    deriv_pdmCoordMap hQpos (hQdiff (x t)) (hxdiff t)
  simp only [gmeeResidual_apply, pdmCoordMap_apply]
  rw [hderiv2, hderiv1]
  have hR_ne : Real.sqrt (Q (x t)) ≠ 0 := Real.sqrt_ne_zero'.mpr hQpos
  have hR2 : Q (x t) = Real.sqrt (Q (x t)) ^ 2 := (Real.sq_sqrt hQpos.le).symm
  generalize Real.sqrt (Q (x t)) = R at hR_ne hR2 ⊢
  rw [hR2]
  field_simp [hR_ne]
  ring

/-- Whenever `x` satisfies the mixed-type Liénard equation induced by the PDM coordinate
transformation `q(t) = √(Q(x(t))) x(t)`, `q` solves the GMEE `gmeeResidual k a₁ a₂ q t = 0`. -/
theorem gmeeResidual_pdmCoordMap_eq_zero {Q x : ℝ → ℝ} (k a₁ a₂ : ℝ) {t : ℝ}
    (hQ : ContDiff ℝ 2 Q) (hx : ContDiff ℝ 2 x) (hQpos : 0 < Q (x t))
    (hlienard :
      (Real.sqrt (Q (x t)) + deriv Q (x t) * x t / (2 * Real.sqrt (Q (x t)))) *
        deriv (deriv x) t +
      (deriv Q (x t) / Real.sqrt (Q (x t)) +
        deriv (deriv Q) (x t) * x t / (2 * Real.sqrt (Q (x t))) -
        deriv Q (x t) ^ 2 * x t / (4 * Q (x t) * Real.sqrt (Q (x t)))) *
        deriv x t ^ 2 +
      (3 * k * Real.sqrt (Q (x t)) * x t + a₁) *
        (Real.sqrt (Q (x t)) + deriv Q (x t) * x t / (2 * Real.sqrt (Q (x t)))) *
        deriv x t +
      (a₂ * Real.sqrt (Q (x t)) * x t + a₁ * k * Q (x t) * x t ^ 2 +
        k ^ 2 * Q (x t) * Real.sqrt (Q (x t)) * x t ^ 3) = 0) :
    gmeeResidual k a₁ a₂ (pdmCoordMap Q x) t = 0 := by
  rw [gmeeResidual_pdmCoordMap k a₁ a₂ hQ hx hQpos, hlienard]

end Papers.arxiv_2109_12059
