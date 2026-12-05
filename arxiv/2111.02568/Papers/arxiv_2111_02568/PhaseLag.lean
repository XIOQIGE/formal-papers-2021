module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung T. Nguyen, Roberto C. Budzinski,
   Jacqueline Doan, Federico W. Pasini, Jan Minac, Lyle E. Muller, "Equilibria in Kuramoto
   oscillator networks: An algebraic approach", arXiv:2111.02568,
   https://arxiv.org/abs/2111.02568, DOI: https://doi.org/10.1137/21m1457321. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Papers.arxiv_2111_02568.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Equilibrium Points for Phase-Lag Coupled Kuramoto Oscillator Networks

This module formalizes Section 4 of `arXiv:2111.02568`
(`main_arXiv.tex`), generalizing the algebraic eigenvector
framework from homogeneous Kuramoto networks to phase-lag coupled Kuramoto networks (the
Sakaguchi--Kuramoto system) under standard Lean axioms:

1. **Classical phase-lag Kuramoto dynamics**: the rotating-frame phase-lag vector field
   $\dot{\theta}_i = \varepsilon \sum_j a_{ij} \sin(\theta_j - \theta_i - \phi)$, reduction to the
   homogeneous vector field at $\phi = 0$, uniform phase-shift invariance, co-rotating frame
   reduction, and the vanishing-sine-sum equilibrium characterization for $\varepsilon \neq 0$.
2. **Complexified analytical phase-lag model**: the complexified phase-lag vector field, complex
   coupling matrix $K = \varepsilon e^{-\mathrm{i}\phi} A$, equivalence between the nonlinear
   complex phase ODE and the linear matrix ODE $\dot{x} = K x$, closed-form matrix-exponential
   trajectories $x(t) = e^{t K} x_0$, and characterizations of phase-lag analytical equilibria.
3. **Complex-eigenvalue phase-lag equilibria**: scalar exponential evolution along right
   eigenvectors $A x_0 = \mu x_0$, analytical equilibria when $\mu e^{-\mathrm{i}\phi} \in
   \mathbb{R}$, argument congruence $-\phi + \arg(\mu) \in \pi \mathbb{Z}$ with nonzero-eigenvalue
   domain sharpness on the $4$-cycle, heterogeneous row-wise phase-lag equilibria via conjugation
   and Euler's formula, and uniform phase-lag classical equilibria as the constant-row case.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2111_02568`:

- `phaseLagKuramotoField`, `hasDerivAt_phaseLagKuramotoField_rotating_frame_iff`,
  `isEquilibriumPoint_phaseLagKuramotoField_of_sum_sin_eq_zero`,
  `isEquilibriumPoint_phaseLagKuramotoField_iff_of_ne_zero`: classical phase-lag Kuramoto vector
  field and sine-sum equilibrium criteria.
- `phaseLagMatrix`, `phaseLagAnalyticalKuramotoField`,
  `hasDerivAt_exp_I_mul_iff_phaseLagAnalyticalKuramotoField`, `phaseLagAnalyticalTrajectory`,
  `IsPhaseLagAnalyticalEquilibrium`: analytical phase-lag Kuramoto dynamics, closed-form
  trajectories, and equilibrium characterizations.
- `phaseLagAnalyticalTrajectory_eq_of_mulVec_phaseVec`,
  `isPhaseLagAnalyticalEquilibrium_of_mulVec_phaseVec`,
  `hasDerivAt_phaseLagAnalyticalKuramotoField_of_mulVec_phaseVec`,
  `im_mul_exp_neg_I_mul_eq_zero_of_exists_int_mul_pi`, `im_mul_exp_neg_I_mul_eq_zero_iff`,
  `zero_eigenvalue_phaseLag_arg_witness`, `heterogeneousPhaseLagKuramotoField`,
  `isEquilibriumPoint_heterogeneousPhaseLagKuramotoField`,
  `isEquilibriumPoint_phaseLagKuramotoField_of_mulVec_phaseVec`,
  `isEquilibriumPoint_phaseLagKuramotoField_of_arg_sub`,
  `isPhaseLagAnalyticalEquilibrium_of_arg_sub`: eigenvector and row-wise phase-lag equilibrium
  theorems and zero-eigenvalue sharpness witness.

## Source correspondence

Corresponds to Section 4 (`\label{sec:eq_points_phase_lag}`, lines 429--562) of `arXiv:2111.02568`
(`main_arXiv.tex`; `\label{exp:example_1}` is formalized in
`Papers.arxiv_2111_02568.GeneralizedCirculant`):
- `\label{eq:phase_lag}`: `phaseLagKuramotoField`,
  `hasDerivAt_phaseLagKuramotoField_rotating_frame_iff`,
  `isEquilibriumPoint_phaseLagKuramotoField_of_sum_sin_eq_zero`,
  `isEquilibriumPoint_phaseLagKuramotoField_iff_of_ne_zero`.
- `\label{eq:phase_lag_analytic}`, and
  `\label{def:equi_point_phase_lag}`: `phaseLagAnalyticalKuramotoField`, `phaseLagMatrix`,
  `hasDerivAt_exp_I_mul_iff_phaseLagAnalyticalKuramotoField`, `phaseLagAnalyticalTrajectory`,
  `IsPhaseLagAnalyticalEquilibrium`.
- `\label{prop:twisted_stated_phase_lag}`: `phaseLagAnalyticalTrajectory_eq_of_mulVec_phaseVec`,
  `isPhaseLagAnalyticalEquilibrium_of_mulVec_phaseVec`,
  `hasDerivAt_phaseLagAnalyticalKuramotoField_of_mulVec_phaseVec`.
- `\label{prop:twisted_stated_phase_lag_KM}`, and
  `\label{rem:relaxed_condition}`: `im_mul_exp_neg_I_mul_eq_zero_of_exists_int_mul_pi`,
  `im_mul_exp_neg_I_mul_eq_zero_iff`, `zero_eigenvalue_phaseLag_arg_witness`,
  `heterogeneousPhaseLagKuramotoField`, `sum_sin_sub_eq_zero_of_row_phaseVec`,
  `isEquilibriumPoint_heterogeneousPhaseLagKuramotoField`,
  `sum_sin_sub_eq_zero_of_mulVec_phaseVec`,
  `isEquilibriumPoint_phaseLagKuramotoField_of_mulVec_phaseVec`,
  `isEquilibriumPoint_phaseLagKuramotoField_of_arg_sub`,
  `isPhaseLagAnalyticalEquilibrium_of_arg_sub`.

## Formalization Notes

1. **Zero-eigenvalue guard on the argument characterization (`main_arXiv.tex`, lines 513--515)**:
   the parenthetical reformulation $\lambda e^{-\mathrm{i}\phi} \in \mathbb{R} \iff -\phi +
   \arg(\lambda) \in \pi\mathbb{Z}$ requires $\lambda \neq 0$ for the forward direction because
   `Complex.arg 0 = 0`, whereas the algebraic condition $\mathrm{Im}(\lambda e^{-\mathrm{i}\phi})
   = 0$ and the reverse implication hold for all $\lambda \in \mathbb{C}$
   (`im_mul_exp_neg_I_mul_eq_zero_of_exists_int_mul_pi`, `im_mul_exp_neg_I_mul_eq_zero_iff`,
   `zero_eigenvalue_phaseLag_arg_witness`).
-/

public section

namespace Papers.arxiv_2111_02568

open scoped BigOperators Matrix

/-! ### 1. Classical Phase-Lag Kuramoto Model -/

section ClassicalPhaseLag

variable {V : Type*} [Fintype V]

/-- The rotating-frame phase-lag Kuramoto vector field on a finite vertex type `V` with real
coupling matrix `A`, coupling strength `ε`, and uniform phase lag `ϕ`, assigning
`ε * ∑ j, A i j * sin (θ j - θ i - ϕ)` to oscillator `i`. -/
noncomputable def phaseLagKuramotoField (A : Matrix V V ℝ) (ε ϕ : ℝ) (θ : V → ℝ) (i : V) : ℝ :=
  ε * ∑ j : V, A i j * Real.sin (θ j - θ i - ϕ)

theorem phaseLagKuramotoField_def (A : Matrix V V ℝ) (ε ϕ : ℝ) (θ : V → ℝ) :
    phaseLagKuramotoField A ε ϕ θ =
      fun i ↦ ε * ∑ j : V, A i j * Real.sin (θ j - θ i - ϕ) := by rfl

@[simp, grind =]
theorem phaseLagKuramotoField_apply (A : Matrix V V ℝ) (ε ϕ : ℝ) (θ : V → ℝ) (i : V) :
    phaseLagKuramotoField A ε ϕ θ i =
      ε * ∑ j : V, A i j * Real.sin (θ j - θ i - ϕ) := by rfl

/-- At zero phase lag `ϕ = 0`, `phaseLagKuramotoField` reduces to `kuramotoField`. -/
@[simp]
theorem phaseLagKuramotoField_zero_lag (A : Matrix V V ℝ) (ε : ℝ) (θ : V → ℝ) :
    phaseLagKuramotoField A ε 0 θ = kuramotoField A ε θ := by ext i; simp

/-- At zero coupling strength `ε = 0`, `phaseLagKuramotoField` vanishes identically. -/
@[simp]
theorem phaseLagKuramotoField_zero_coupling (A : Matrix V V ℝ) (ϕ : ℝ) (θ : V → ℝ) :
    phaseLagKuramotoField A 0 ϕ θ = 0 := by ext i; simp

/-- Uniform phase-shift invariance of the phase-lag Kuramoto vector field. -/
theorem phaseLagKuramotoField_add_const (A : Matrix V V ℝ) (ε ϕ : ℝ) (θ : V → ℝ) (c : ℝ) :
    phaseLagKuramotoField A ε ϕ (fun i ↦ θ i + c) = phaseLagKuramotoField A ε ϕ θ := by
  ext i; simp [add_sub_add_right_eq_sub]

/-- Adding a uniform constant phase shift to all oscillators preserves classical equilibria of
the phase-lag Kuramoto vector field. -/
theorem isEquilibriumPoint_phaseLagKuramotoField_add_const_iff
    (A : Matrix V V ℝ) (ε ϕ : ℝ) (θ₀ : V → ℝ) (c : ℝ) :
    IsEquilibriumPoint (phaseLagKuramotoField A ε ϕ) (fun i ↦ θ₀ i + c) ↔
      IsEquilibriumPoint (phaseLagKuramotoField A ε ϕ) θ₀ := by
  simp [phaseLagKuramotoField_add_const]

/-- Rotating-frame reduction for the phase-lag Kuramoto model with common natural frequency `ω`:
`θ` satisfies `θ'_i(t) = ω + ε * ∑ j, A i j * sin (θ_j(t) - θ_i(t) - ϕ)` if and only if the
co-rotating phase trajectory `s ↦ θ s i - ω * s` satisfies
`(θ - ω · t)'_i(t) = phaseLagKuramotoField A ε ϕ (θ t - ω · t) i`. -/
theorem hasDerivAt_phaseLagKuramotoField_rotating_frame_iff (A : Matrix V V ℝ) (ω ε ϕ : ℝ)
    (θ : ℝ → V → ℝ) (t : ℝ) (i : V) :
    HasDerivAt (fun s ↦ θ s i) (ω + phaseLagKuramotoField A ε ϕ (θ t) i) t ↔
      HasDerivAt (fun s ↦ θ s i - ω * s)
        (phaseLagKuramotoField A ε ϕ (fun j ↦ θ t j - ω * t) i) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul ω
  have hshift : phaseLagKuramotoField A ε ϕ (fun j ↦ θ t j - ω * t) i =
      phaseLagKuramotoField A ε ϕ (θ t) i := by
    simpa only [sub_eq_add_neg] using
      congr_fun (phaseLagKuramotoField_add_const A ε ϕ (θ t) (-(ω * t))) i
  rw [hshift]
  exact ⟨fun hd ↦ ((hd.sub hlin).congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv
      (by ring),
    fun hd ↦ ((hd.add hlin).congr_of_eventuallyEq (.of_forall fun _ ↦ by simp)).congr_deriv
      (by ring)⟩

/-- Any phase configuration `θ₀` whose phase-shifted weighted sine sums vanish at every node is
an equilibrium point of `phaseLagKuramotoField A ε ϕ` for every coupling strength `ε : ℝ`. -/
theorem isEquilibriumPoint_phaseLagKuramotoField_of_sum_sin_eq_zero {A : Matrix V V ℝ} {ε ϕ : ℝ}
    {θ₀ : V → ℝ} (h : ∀ i : V, ∑ j : V, A i j * Real.sin (θ₀ j - θ₀ i - ϕ) = 0) :
    IsEquilibriumPoint (phaseLagKuramotoField A ε ϕ) θ₀ := by
  rw [isEquilibriumPoint_iff]; ext i; simp [h i]

/-- For nonzero coupling strength `ε ≠ 0`, `θ₀` is an equilibrium point of
`phaseLagKuramotoField A ε ϕ` if and only if `∑ j, A i j * sin (θ₀ j - θ₀ i - ϕ) = 0` for every
node `i : V`. -/
theorem isEquilibriumPoint_phaseLagKuramotoField_iff_of_ne_zero {A : Matrix V V ℝ} {ε ϕ : ℝ}
    {θ₀ : V → ℝ} (hε : ε ≠ 0) :
    IsEquilibriumPoint (phaseLagKuramotoField A ε ϕ) θ₀ ↔
      ∀ i : V, ∑ j : V, A i j * Real.sin (θ₀ j - θ₀ i - ϕ) = 0 := by
  rw [isEquilibriumPoint_iff, funext_iff]
  simp only [phaseLagKuramotoField_apply, Pi.zero_apply, mul_eq_zero, hε, false_or]

end ClassicalPhaseLag

/-! ### 2. Analytical Phase-Lag Kuramoto Model and Equilibria -/

private lemma I_mul_sin_sub_I_mul_cos_phaseLag (z : ℂ) :
    Complex.I * (Complex.sin z - Complex.I * Complex.cos z) = Complex.exp (Complex.I * z) := by
  rw [mul_comm Complex.I z, Complex.exp_mul_I]
  linear_combination -(Complex.cos z) * Complex.I_sq

section PhaseLagMatrix

/-- The complex phase-lag coupling matrix `K = (ε * exp (-I * ϕ)) • A` associated to a real
adjacency matrix `A : Matrix V V ℝ`, coupling strength `ε`, and phase lag `ϕ`. -/
noncomputable def phaseLagMatrix {V : Type*} (A : Matrix V V ℝ) (ε ϕ : ℝ) : Matrix V V ℂ :=
  ((ε : ℂ) * Complex.exp (-Complex.I * (ϕ : ℂ))) • A.map Complex.ofReal

theorem phaseLagMatrix_def {V : Type*} (A : Matrix V V ℝ) (ε ϕ : ℝ) :
    phaseLagMatrix A ε ϕ =
      ((ε : ℂ) * Complex.exp (-Complex.I * (ϕ : ℂ))) • A.map Complex.ofReal := by rfl

@[simp, grind =]
theorem phaseLagMatrix_apply {V : Type*} (A : Matrix V V ℝ) (ε ϕ : ℝ) (i j : V) :
    phaseLagMatrix A ε ϕ i j =
      ((ε : ℂ) * Complex.exp (-Complex.I * (ϕ : ℂ))) * (A i j : ℂ) := by rfl

/-- At zero phase lag `ϕ = 0`, `phaseLagMatrix` reduces to `(ε : ℂ) • A.map Complex.ofReal`. -/
@[simp]
theorem phaseLagMatrix_zero_lag {V : Type*} (A : Matrix V V ℝ) (ε : ℝ) :
    phaseLagMatrix A ε 0 = (ε : ℂ) • A.map Complex.ofReal := by
  ext i j; simp [phaseLagMatrix_apply]

end PhaseLagMatrix

section PhaseLagAnalyticalModel

variable {V : Type*} [Fintype V]

/-- The complexified phase-lag analytical Kuramoto vector field on `V → ℂ`, assigning
`ε * ∑ j, A i j * (sin (θ j - θ i - ϕ) - I * cos (θ j - θ i - ϕ))` to oscillator `i`. -/
noncomputable def phaseLagAnalyticalKuramotoField (A : Matrix V V ℝ) (ε ϕ : ℝ) (θ : V → ℂ)
    (i : V) : ℂ :=
  (ε : ℂ) * ∑ j : V, (A i j : ℂ) *
    (Complex.sin (θ j - θ i - (ϕ : ℂ)) - Complex.I * Complex.cos (θ j - θ i - (ϕ : ℂ)))

theorem phaseLagAnalyticalKuramotoField_def (A : Matrix V V ℝ) (ε ϕ : ℝ) (θ : V → ℂ) :
    phaseLagAnalyticalKuramotoField A ε ϕ θ = fun i ↦ (ε : ℂ) * ∑ j : V, (A i j : ℂ) *
      (Complex.sin (θ j - θ i - (ϕ : ℂ)) - Complex.I * Complex.cos (θ j - θ i - (ϕ : ℂ))) := by
  rfl

@[simp, grind =]
theorem phaseLagAnalyticalKuramotoField_apply (A : Matrix V V ℝ) (ε ϕ : ℝ) (θ : V → ℂ) (i : V) :
    phaseLagAnalyticalKuramotoField A ε ϕ θ i = (ε : ℂ) * ∑ j : V, (A i j : ℂ) *
      (Complex.sin (θ j - θ i - (ϕ : ℂ)) - Complex.I * Complex.cos (θ j - θ i - (ϕ : ℂ))) := by
  rfl

/-- At zero phase lag `ϕ = 0`, `phaseLagAnalyticalKuramotoField` reduces to
`analyticalKuramotoField`. -/
@[simp]
theorem phaseLagAnalyticalKuramotoField_zero_lag (A : Matrix V V ℝ) (ε : ℝ) (θ : V → ℂ) :
    phaseLagAnalyticalKuramotoField A ε 0 θ = analyticalKuramotoField A ε θ := by ext i; simp

/-- Under coordinatewise differentiability of `θ` at `t`, `θ` satisfies the complexified
phase-lag analytical Kuramoto ODE `θ'(t) = phaseLagAnalyticalKuramotoField A ε ϕ (θ t)` at `t`
if and only if `x_i(s) = exp (I * θ_i(s))` satisfies the linear matrix ODE
`x'(t) = phaseLagMatrix A ε ϕ *ᵥ x(t)` at `t`. -/
theorem hasDerivAt_exp_I_mul_iff_phaseLagAnalyticalKuramotoField
    (A : Matrix V V ℝ) (ε ϕ : ℝ) {θ : ℝ → V → ℂ} {t : ℝ}
    (hθ : ∀ i : V, DifferentiableAt ℝ (fun s ↦ θ s i) t) :
    (∀ i : V, HasDerivAt (fun s ↦ θ s i) (phaseLagAnalyticalKuramotoField A ε ϕ (θ t) i) t) ↔
      (∀ i : V, HasDerivAt (fun s ↦ Complex.exp (Complex.I * θ s i))
        ((phaseLagMatrix A ε ϕ *ᵥ (fun j ↦ Complex.exp (Complex.I * θ t j))) i) t) := by
  refine forall_congr' fun i ↦ ?_
  have hId : Complex.exp (Complex.I * θ t i) *
        (Complex.I * phaseLagAnalyticalKuramotoField A ε ϕ (θ t) i) =
      ((phaseLagMatrix A ε ϕ *ᵥ (fun j ↦ Complex.exp (Complex.I * θ t j))) i) := by
    rw [phaseLagAnalyticalKuramotoField_apply]
    simp only [Matrix.mulVec, dotProduct, phaseLagMatrix_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htrig : Complex.exp (Complex.I * θ t i) *
        (Complex.I * (Complex.sin (θ t j - θ t i - (ϕ : ℂ)) -
          Complex.I * Complex.cos (θ t j - θ t i - (ϕ : ℂ)))) =
        Complex.exp (-Complex.I * (ϕ : ℂ)) * Complex.exp (Complex.I * θ t j) := by
      rw [I_mul_sin_sub_I_mul_cos_phaseLag, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    linear_combination (ε : ℂ) * (A i j : ℂ) * htrig
  have hchain : HasDerivAt (fun s ↦ Complex.exp (Complex.I * θ s i))
      (Complex.exp (Complex.I * θ t i) * (Complex.I * deriv (fun s ↦ θ s i) t)) t := by
    simpa only [mul_comm] using ((hθ i).hasDerivAt.const_mul Complex.I).cexp
  refine ⟨fun hd ↦ by rw [← hId]; simpa only [mul_comm] using (hd.const_mul Complex.I).cexp,
    fun hexp ↦ ?_⟩
  have heq := hchain.unique hexp
  rw [← hId] at heq
  have hd_eq := mul_left_cancel₀ Complex.I_ne_zero (mul_left_cancel₀ (Complex.exp_ne_zero _) heq)
  exact hd_eq ▸ (hθ i).hasDerivAt

end PhaseLagAnalyticalModel

section PhaseLagAnalyticalTrajectory

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The closed-form matrix-exponential trajectory
`x(t) = exp (t • phaseLagMatrix A ε ϕ) *ᵥ phaseVec θ₀` of the phase-lag analytical Kuramoto
model starting from real initial phases `θ₀ : V → ℝ`. -/
noncomputable def phaseLagAnalyticalTrajectory (A : Matrix V V ℝ) (ε ϕ : ℝ) (θ₀ : V → ℝ)
    (t : ℝ) : V → ℂ :=
  NormedSpace.exp ((t : ℂ) • phaseLagMatrix A ε ϕ) *ᵥ phaseVec θ₀

theorem phaseLagAnalyticalTrajectory_def (A : Matrix V V ℝ) (ε ϕ : ℝ) (θ₀ : V → ℝ) (t : ℝ) :
    phaseLagAnalyticalTrajectory A ε ϕ θ₀ t =
      NormedSpace.exp ((t : ℂ) • phaseLagMatrix A ε ϕ) *ᵥ phaseVec θ₀ := by rfl

theorem phaseLagAnalyticalTrajectory_apply (A : Matrix V V ℝ) (ε ϕ : ℝ) (θ₀ : V → ℝ) (t : ℝ)
    (i : V) :
    phaseLagAnalyticalTrajectory A ε ϕ θ₀ t i =
      (NormedSpace.exp ((t : ℂ) • phaseLagMatrix A ε ϕ) *ᵥ phaseVec θ₀) i := by rfl

@[simp]
theorem phaseLagAnalyticalTrajectory_zero (A : Matrix V V ℝ) (ε ϕ : ℝ) (θ₀ : V → ℝ) :
    phaseLagAnalyticalTrajectory A ε ϕ θ₀ 0 = phaseVec θ₀ := by
  simp [phaseLagAnalyticalTrajectory_def]

/-- At zero phase lag `ϕ = 0`, `phaseLagAnalyticalTrajectory` coincides with
`analyticalTrajectory`. -/
@[simp]
theorem phaseLagAnalyticalTrajectory_zero_lag (A : Matrix V V ℝ) (ε : ℝ) (θ₀ : V → ℝ) (t : ℝ) :
    phaseLagAnalyticalTrajectory A ε 0 θ₀ t = analyticalTrajectory A ε θ₀ t := by
  rw [phaseLagAnalyticalTrajectory_def, phaseLagMatrix_zero_lag, analyticalTrajectory_def,
    smul_smul, Complex.ofReal_mul, mul_comm]

/-- Each coordinate of `phaseLagAnalyticalTrajectory A ε ϕ θ₀` solves the linear autonomous ODE
`x'(t) = phaseLagMatrix A ε ϕ *ᵥ x(t)`. -/
theorem hasDerivAt_phaseLagAnalyticalTrajectory (A : Matrix V V ℝ) (ε ϕ : ℝ) (θ₀ : V → ℝ)
    (t : ℝ) (i : V) :
    HasDerivAt (fun s : ℝ ↦ phaseLagAnalyticalTrajectory A ε ϕ θ₀ s i)
      ((phaseLagMatrix A ε ϕ *ᵥ phaseLagAnalyticalTrajectory A ε ϕ θ₀ t) i) t := by
  simpa only [phaseLagAnalyticalTrajectory_def, phaseLagAnalyticalTrajectory_apply] using
    hasDerivAt_exp_smul_mulVec_apply (phaseLagMatrix A ε ϕ) (phaseVec θ₀) t i

/-- Shifting all initial phases by `c` multiplies `phaseLagAnalyticalTrajectory` by
`exp (I * c)`. -/
theorem phaseLagAnalyticalTrajectory_add_const (A : Matrix V V ℝ) (ε ϕ : ℝ) (θ₀ : V → ℝ)
    (c t : ℝ) :
    phaseLagAnalyticalTrajectory A ε ϕ (fun i ↦ θ₀ i + c) t =
      Complex.exp (Complex.I * (c : ℂ)) • phaseLagAnalyticalTrajectory A ε ϕ θ₀ t := by
  rw [phaseLagAnalyticalTrajectory_def, phaseVec_add_const, Matrix.mulVec_smul,
    ← phaseLagAnalyticalTrajectory_def]

/-- A real phase configuration `θ₀ : V → ℝ` is an equilibrium of the phase-lag analytical
Kuramoto model if for all `t ≥ 0` and every node `i : V`, `phaseLagAnalyticalTrajectory` stays
nonzero at `i` and preserves the initial principal argument `arg (phaseVec θ₀ i)`. -/
def IsPhaseLagAnalyticalEquilibrium (A : Matrix V V ℝ) (ε ϕ : ℝ) (θ₀ : V → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ i : V,
    phaseLagAnalyticalTrajectory A ε ϕ θ₀ t i ≠ 0 ∧
      Complex.arg (phaseLagAnalyticalTrajectory A ε ϕ θ₀ t i) = Complex.arg (phaseVec θ₀ i)

theorem isPhaseLagAnalyticalEquilibrium_def (A : Matrix V V ℝ) (ε ϕ : ℝ) (θ₀ : V → ℝ) :
    IsPhaseLagAnalyticalEquilibrium A ε ϕ θ₀ =
      (∀ t : ℝ, 0 ≤ t → ∀ i : V,
        phaseLagAnalyticalTrajectory A ε ϕ θ₀ t i ≠ 0 ∧
          Complex.arg (phaseLagAnalyticalTrajectory A ε ϕ θ₀ t i) =
            Complex.arg (phaseVec θ₀ i)) := by rfl

@[grind =]
theorem isPhaseLagAnalyticalEquilibrium_iff {A : Matrix V V ℝ} {ε ϕ : ℝ} {θ₀ : V → ℝ} :
    IsPhaseLagAnalyticalEquilibrium A ε ϕ θ₀ ↔
      ∀ t : ℝ, 0 ≤ t → ∀ i : V,
        phaseLagAnalyticalTrajectory A ε ϕ θ₀ t i ≠ 0 ∧
          Complex.arg (phaseLagAnalyticalTrajectory A ε ϕ θ₀ t i) =
            Complex.arg (phaseVec θ₀ i) := by rfl

/-- `θ₀` is a phase-lag analytical equilibrium if and only if at every forward time `t ≥ 0` and
node `i`, `phaseLagAnalyticalTrajectory A ε ϕ θ₀ t i` is a strictly positive real multiple of
`phaseVec θ₀ i`. -/
theorem isPhaseLagAnalyticalEquilibrium_iff_exists_pos_real_mul {A : Matrix V V ℝ} {ε ϕ : ℝ}
    {θ₀ : V → ℝ} :
    IsPhaseLagAnalyticalEquilibrium A ε ϕ θ₀ ↔
      ∀ t : ℝ, 0 ≤ t → ∀ i : V,
        ∃ r : ℝ, 0 < r ∧ phaseLagAnalyticalTrajectory A ε ϕ θ₀ t i = (r : ℂ) * phaseVec θ₀ i := by
  rw [isPhaseLagAnalyticalEquilibrium_iff]
  exact forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦
    ne_zero_and_arg_eq_phaseVec_iff_exists_pos_real_mul

/-- `θ₀` is a phase-lag analytical equilibrium if and only if at every forward time `t ≥ 0` and
node `i`, `phaseLagAnalyticalTrajectory A ε ϕ θ₀ t i` admits a real imaginary-phase component
`θ_im` satisfying `x_i(t) = exp (I * θ₀ i - θ_im)`. -/
theorem isPhaseLagAnalyticalEquilibrium_iff_exists_im {A : Matrix V V ℝ} {ε ϕ : ℝ} {θ₀ : V → ℝ} :
    IsPhaseLagAnalyticalEquilibrium A ε ϕ θ₀ ↔
      ∀ t : ℝ, 0 ≤ t → ∀ i : V,
        ∃ θ_im : ℝ, phaseLagAnalyticalTrajectory A ε ϕ θ₀ t i =
          Complex.exp (Complex.I * (θ₀ i : ℂ) - (θ_im : ℂ)) := by
  rw [isPhaseLagAnalyticalEquilibrium_iff_exists_pos_real_mul]
  exact forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦ exists_pos_real_mul_phaseVec_iff_exists_im

/-- When every initial phase `θ₀ i` lies in the principal-branch interval `(-π, π]`, `θ₀` is a
phase-lag analytical equilibrium if and only if `phaseLagAnalyticalTrajectory A ε ϕ θ₀ t i` stays
nonzero with principal argument equal to `θ₀ i` for all `t ≥ 0` and `i : V`. -/
theorem isPhaseLagAnalyticalEquilibrium_iff_arg_eq_of_mem_Ioc {A : Matrix V V ℝ} {ε ϕ : ℝ}
    {θ₀ : V → ℝ} (hθ₀ : ∀ i : V, θ₀ i ∈ Set.Ioc (-Real.pi) Real.pi) :
    IsPhaseLagAnalyticalEquilibrium A ε ϕ θ₀ ↔
      ∀ t : ℝ, 0 ≤ t → ∀ i : V,
        phaseLagAnalyticalTrajectory A ε ϕ θ₀ t i ≠ 0 ∧
          Complex.arg (phaseLagAnalyticalTrajectory A ε ϕ θ₀ t i) = θ₀ i := by
  rw [isPhaseLagAnalyticalEquilibrium_iff]
  refine forall₂_congr fun _ _ ↦ forall_congr' fun i ↦ ?_
  rw [arg_phaseVec_apply_of_mem_Ioc (hθ₀ i)]

/-- At zero phase lag `ϕ = 0`, `IsPhaseLagAnalyticalEquilibrium` coincides with
`IsAnalyticalEquilibrium`. -/
@[simp]
theorem isPhaseLagAnalyticalEquilibrium_zero_lag_iff (A : Matrix V V ℝ) (ε : ℝ) (θ₀ : V → ℝ) :
    IsPhaseLagAnalyticalEquilibrium A ε 0 θ₀ ↔ IsAnalyticalEquilibrium A ε θ₀ := by
  simp [isPhaseLagAnalyticalEquilibrium_iff, isAnalyticalEquilibrium_iff]

/-- Adding a uniform real phase shift `c` to all oscillators preserves equilibria of the
phase-lag analytical Kuramoto model. -/
theorem isPhaseLagAnalyticalEquilibrium_add_const_iff (A : Matrix V V ℝ) (ε ϕ : ℝ) (θ₀ : V → ℝ)
    (c : ℝ) :
    IsPhaseLagAnalyticalEquilibrium A ε ϕ (fun i ↦ θ₀ i + c) ↔
      IsPhaseLagAnalyticalEquilibrium A ε ϕ θ₀ := by
  rw [isPhaseLagAnalyticalEquilibrium_iff_exists_pos_real_mul,
    isPhaseLagAnalyticalEquilibrium_iff_exists_pos_real_mul]
  refine forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦ exists_congr fun r ↦ and_congr_right' ?_
  rw [phaseLagAnalyticalTrajectory_add_const, phaseVec_add_const, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_left_comm (r : ℂ)]
  exact mul_right_inj' (Complex.exp_ne_zero _)

end PhaseLagAnalyticalTrajectory

/-! ### 3. Analytical Phase-Lag Eigenvector Equilibria -/

section PhaseLagAnalyticalEigenvectors

/-- If `phaseVec θ₀` is a right eigenvector of `A` with complex eigenvalue `μ`, then
`phaseLagAnalyticalTrajectory A ε ϕ θ₀ t` scales `phaseVec θ₀` by the scalar exponential
`exp (t * (ε * exp (-I * ϕ) * μ))`. -/
theorem phaseLagAnalyticalTrajectory_eq_of_mulVec_phaseVec {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {θ₀ : V → ℝ} {μ : ℂ}
    (h : (A.map Complex.ofReal) *ᵥ phaseVec θ₀ = μ • phaseVec θ₀) (ε ϕ t : ℝ) :
    phaseLagAnalyticalTrajectory A ε ϕ θ₀ t =
      Complex.exp ((t : ℂ) * ((ε : ℂ) * Complex.exp (-Complex.I * (ϕ : ℂ)) * μ)) •
        phaseVec θ₀ := by
  have hK : phaseLagMatrix A ε ϕ *ᵥ phaseVec θ₀ =
      ((ε : ℂ) * Complex.exp (-Complex.I * (ϕ : ℂ)) * μ) • phaseVec θ₀ := by
    rw [phaseLagMatrix_def, Matrix.smul_mulVec, h, smul_smul]
  rw [phaseLagAnalyticalTrajectory_def, exp_smul_mulVec_of_mulVec_eq_smul hK,
    ← Complex.exp_eq_exp_ℂ]

/-- If `phaseVec θ₀` is a right eigenvector of `A` associated with a complex eigenvalue `μ` such
that `μ * exp (-I * ϕ)` has zero imaginary part, then `θ₀` is an equilibrium of the phase-lag
analytical Kuramoto model for every coupling strength `ε : ℝ`. -/
theorem isPhaseLagAnalyticalEquilibrium_of_mulVec_phaseVec {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} {θ₀ : V → ℝ} {μ : ℂ} {ϕ : ℝ}
    (h : (A.map Complex.ofReal) *ᵥ phaseVec θ₀ = μ • phaseVec θ₀)
    (him : (μ * Complex.exp (-Complex.I * (ϕ : ℂ))).im = 0) (ε : ℝ) :
    IsPhaseLagAnalyticalEquilibrium A ε ϕ θ₀ := by
  rw [isPhaseLagAnalyticalEquilibrium_iff_exists_pos_real_mul]
  let r : ℝ := (μ * Complex.exp (-Complex.I * (ϕ : ℂ))).re
  have hreal : μ * Complex.exp (-Complex.I * (ϕ : ℂ)) = (r : ℂ) :=
    Complex.ext (by simp [r]) (by rw [him, Complex.ofReal_im])
  intro t _ i
  refine ⟨Real.exp (t * ε * r), Real.exp_pos _, ?_⟩
  rw [phaseLagAnalyticalTrajectory_eq_of_mulVec_phaseVec h ε ϕ t, Pi.smul_apply, smul_eq_mul]
  congr 1
  have hexp_arg : (t : ℂ) * ((ε : ℂ) * Complex.exp (-Complex.I * (ϕ : ℂ)) * μ) =
      ((t * ε * r : ℝ) : ℂ) := by
    calc (t : ℂ) * ((ε : ℂ) * Complex.exp (-Complex.I * (ϕ : ℂ)) * μ)
        = (t : ℂ) * (ε : ℂ) * (μ * Complex.exp (-Complex.I * (ϕ : ℂ))) := by ring
      _ = (t : ℂ) * (ε : ℂ) * (r : ℂ) := by rw [hreal]
      _ = ((t * ε * r : ℝ) : ℂ) := by push_cast; ring
  rw [hexp_arg, Complex.ofReal_exp]

/-- If `phaseVec θ₀` is a right eigenvector of `A` with eigenvalue `μ` and
`(μ * exp (-I * ϕ)).im = 0`, then the complex phase trajectory
`θ(t)_i = θ₀_i - I * (ε * Re(μ * exp (-I * ϕ)) * t)` has initial value `θ₀`, constant real part
`θ₀`, and solves `θ'(t) = phaseLagAnalyticalKuramotoField A ε ϕ (θ t)` for all `t : ℝ`. -/
theorem hasDerivAt_phaseLagAnalyticalKuramotoField_of_mulVec_phaseVec {V : Type*} [Fintype V]
    {A : Matrix V V ℝ} {θ₀ : V → ℝ} {μ : ℂ} {ϕ : ℝ}
    (h : (A.map Complex.ofReal) *ᵥ phaseVec θ₀ = μ • phaseVec θ₀)
    (him : (μ * Complex.exp (-Complex.I * (ϕ : ℂ))).im = 0) (ε : ℝ) :
    let r : ℝ := (μ * Complex.exp (-Complex.I * (ϕ : ℂ))).re
    let θ : ℝ → V → ℂ := fun t i ↦ (θ₀ i : ℂ) - Complex.I * ((ε * r * t : ℝ) : ℂ)
    (∀ i : V, θ 0 i = (θ₀ i : ℂ)) ∧
      (∀ t : ℝ, ∀ i : V, (θ t i).re = θ₀ i) ∧
      (∀ t : ℝ, ∀ i : V,
        HasDerivAt (fun s ↦ θ s i) (phaseLagAnalyticalKuramotoField A ε ϕ (θ t) i) t) := by
  intro r θ
  have hreal : μ * Complex.exp (-Complex.I * (ϕ : ℂ)) = (r : ℂ) :=
    Complex.ext (by simp [r]) (by rw [him, Complex.ofReal_im])
  have hlin (t : ℝ) (i : V) :
      HasDerivAt (fun s : ℝ ↦ θ s i) (-Complex.I * ((ε * r : ℝ) : ℂ)) t := by
    have hs : HasDerivAt (fun s : ℝ ↦ ((ε * r * s : ℝ) : ℂ)) ((ε * r : ℝ) : ℂ) t := by
      have hfn : (fun s : ℝ ↦ ((ε * r * s : ℝ) : ℂ)) =
          fun s : ℝ ↦ id s • ((ε * r : ℝ) : ℂ) := by ext s; simp [Complex.real_smul, mul_comm]
      rw [hfn]
      simpa only [one_smul] using (hasDerivAt_id t).smul_const ((ε * r : ℝ) : ℂ)
    simpa only [θ, neg_mul] using (hs.const_mul Complex.I).const_sub (θ₀ i : ℂ)
  refine ⟨fun i ↦ by simp [θ], fun t i ↦ by simp [θ], fun t ↦ ?_⟩
  rw [hasDerivAt_exp_I_mul_iff_phaseLagAnalyticalKuramotoField A ε ϕ
    (fun i ↦ (hlin t i).differentiableAt)]
  intro i
  have hexp_form (s : ℝ) (j : V) :
      Complex.exp (Complex.I * θ s j) = Complex.exp ((ε * r * s : ℝ) : ℂ) * phaseVec θ₀ j := by
    have harg : Complex.I * θ s j = ((ε * r * s : ℝ) : ℂ) + Complex.I * (θ₀ j : ℂ) := by
      dsimp only [θ]
      linear_combination -((ε * r * s : ℝ) : ℂ) * Complex.I_sq
    rw [harg, Complex.exp_add, phaseVec_apply]
  have hrhs : ((phaseLagMatrix A ε ϕ *ᵥ (fun j ↦ Complex.exp (Complex.I * θ t j))) i) =
      Complex.exp (Complex.I * θ t i) * ((ε * r : ℝ) : ℂ) := by
    have hvec : (fun j ↦ Complex.exp (Complex.I * θ t j)) =
        Complex.exp ((ε * r * t : ℝ) : ℂ) • phaseVec θ₀ := funext fun j ↦ hexp_form t j
    rw [hvec, phaseLagMatrix_def, Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply,
      Pi.smul_apply, congr_fun h i, Pi.smul_apply, hexp_form t i]
    simp only [smul_eq_mul]
    calc (ε : ℂ) * Complex.exp (-Complex.I * (ϕ : ℂ)) *
          (Complex.exp ((ε * r * t : ℝ) : ℂ) * (μ * phaseVec θ₀ i))
        = (Complex.exp ((ε * r * t : ℝ) : ℂ) * phaseVec θ₀ i) *
            ((ε : ℂ) * (μ * Complex.exp (-Complex.I * (ϕ : ℂ)))) := by ring
      _ = (Complex.exp ((ε * r * t : ℝ) : ℂ) * phaseVec θ₀ i) * ((ε : ℂ) * (r : ℂ)) := by
          rw [hreal]
      _ = (Complex.exp ((ε * r * t : ℝ) : ℂ) * phaseVec θ₀ i) * ((ε * r : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul ε r]
  rw [hrhs]
  convert ((hlin t i).const_mul Complex.I).cexp using 1
  calc Complex.exp (Complex.I * θ t i) * ((ε * r : ℝ) : ℂ)
      = Complex.exp (Complex.I * θ t i) * (-(Complex.I ^ 2) * ((ε * r : ℝ) : ℂ)) := by
        simp [Complex.I_sq]
    _ = Complex.exp (Complex.I * θ t i) * (Complex.I * (-Complex.I * ((ε * r : ℝ) : ℂ))) := by
        ring

end PhaseLagAnalyticalEigenvectors

/-! ### 4. Argument Congruence, Heterogeneous Row-Wise Equilibria, and Classical Phase-Lag -/

private lemma im_mul_exp_neg_I_mul_eq_norm_mul_sin (μ : ℂ) (ϕ : ℝ) :
    (μ * Complex.exp (-Complex.I * (ϕ : ℂ))).im = ‖μ‖ * Real.sin (-ϕ + Complex.arg μ) := by
  have hpolar : μ * Complex.exp (-Complex.I * (ϕ : ℂ)) =
      (‖μ‖ : ℂ) * Complex.exp (((-ϕ + Complex.arg μ : ℝ) : ℂ) * Complex.I) := by
    calc μ * Complex.exp (-Complex.I * (ϕ : ℂ))
        = ((‖μ‖ : ℂ) * Complex.exp ((Complex.arg μ : ℂ) * Complex.I)) *
            Complex.exp (-Complex.I * (ϕ : ℂ)) := by rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (‖μ‖ : ℂ) * (Complex.exp ((Complex.arg μ : ℂ) * Complex.I) *
            Complex.exp (-Complex.I * (ϕ : ℂ))) := by ring
      _ = (‖μ‖ : ℂ) * Complex.exp (((-ϕ + Complex.arg μ : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  rw [hpolar, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [mul_add, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add]

/-- Whenever `-ϕ + arg μ` is an integer multiple of `π`, the rotated complex scalar
`μ * exp (-I * ϕ)` has zero imaginary part (valid unconditionally for all `μ : ℂ`, including
`μ = 0`). -/
theorem im_mul_exp_neg_I_mul_eq_zero_of_exists_int_mul_pi {μ : ℂ} {ϕ : ℝ}
    (h : ∃ k : ℤ, -ϕ + Complex.arg μ = k * Real.pi) :
    (μ * Complex.exp (-Complex.I * (ϕ : ℂ))).im = 0 := by
  rcases h with ⟨k, hk⟩
  rw [im_mul_exp_neg_I_mul_eq_norm_mul_sin, hk, Real.sin_int_mul_pi, mul_zero]

/-- For a nonzero complex scalar `μ ≠ 0`, `μ * exp (-I * ϕ)` has zero imaginary part if and only
if `-ϕ + arg μ` is an integer multiple of `π`. -/
theorem im_mul_exp_neg_I_mul_eq_zero_iff {μ : ℂ} (hμ : μ ≠ 0) {ϕ : ℝ} :
    (μ * Complex.exp (-Complex.I * (ϕ : ℂ))).im = 0 ↔
      ∃ k : ℤ, -ϕ + Complex.arg μ = k * Real.pi := by
  rw [im_mul_exp_neg_I_mul_eq_norm_mul_sin, mul_eq_zero,
    or_iff_right (norm_ne_zero_iff.mpr hμ), Real.sin_eq_zero_iff]
  exact exists_congr fun _ ↦ eq_comm

section HeterogeneousPhaseLag

variable {V : Type*} [Fintype V]

/-- The node-dependent heterogeneous phase-lag Kuramoto vector field on `V → ℝ`, assigning
`ε * ∑ j, A i j * sin (θ j - θ i - ϕ i)` to oscillator `i` with local phase lag `ϕ i`. -/
noncomputable def heterogeneousPhaseLagKuramotoField (A : Matrix V V ℝ) (ε : ℝ) (ϕ : V → ℝ)
    (θ : V → ℝ) (i : V) : ℝ :=
  ε * ∑ j : V, A i j * Real.sin (θ j - θ i - ϕ i)

theorem heterogeneousPhaseLagKuramotoField_def (A : Matrix V V ℝ) (ε : ℝ) (ϕ : V → ℝ)
    (θ : V → ℝ) :
    heterogeneousPhaseLagKuramotoField A ε ϕ θ =
      fun i ↦ ε * ∑ j : V, A i j * Real.sin (θ j - θ i - ϕ i) := by rfl

@[simp, grind =]
theorem heterogeneousPhaseLagKuramotoField_apply (A : Matrix V V ℝ) (ε : ℝ) (ϕ : V → ℝ)
    (θ : V → ℝ) (i : V) :
    heterogeneousPhaseLagKuramotoField A ε ϕ θ i =
      ε * ∑ j : V, A i j * Real.sin (θ j - θ i - ϕ i) := by rfl

/-- The uniform phase-lag Kuramoto vector field is the specialization of
`heterogeneousPhaseLagKuramotoField` to the constant lag profile `fun _ ↦ ϕ`. -/
theorem phaseLagKuramotoField_eq_heterogeneousPhaseLagKuramotoField
    (A : Matrix V V ℝ) (ε ϕ : ℝ) :
    phaseLagKuramotoField A ε ϕ = heterogeneousPhaseLagKuramotoField A ε (fun _ ↦ ϕ) := by rfl

/-- If row `i` of `A` satisfies `∑ j, A i j * phaseVec θ₀ j = μ * phaseVec θ₀ i` for a complex
scalar `μ` whose phase-rotated product `μ * exp (-I * ϕᵢ)` is real, then the phase-lag sine sum
`∑ j, A i j * sin (θ₀ j - θ₀ i - ϕᵢ)` vanishes (proved via complex conjugation and Euler's
formula). -/
theorem sum_sin_sub_eq_zero_of_row_phaseVec {A : Matrix V V ℝ} {θ₀ : V → ℝ} {i : V} {μ : ℂ}
    {ϕᵢ : ℝ} (hrow : ∑ j : V, (A i j : ℂ) * phaseVec θ₀ j = μ * phaseVec θ₀ i)
    (him : (μ * Complex.exp (-Complex.I * (ϕᵢ : ℂ))).im = 0) :
    ∑ j : V, A i j * Real.sin (θ₀ j - θ₀ i - ϕᵢ) = 0 := by
  let uϕ : ℂ := Complex.exp (-Complex.I * (ϕᵢ : ℂ))
  have hstar_uϕ : star uϕ = Complex.exp (Complex.I * (ϕᵢ : ℂ)) := by
    dsimp only [uϕ]; rw [RCLike.star_def, ← Complex.exp_conj]; simp
  have hconj : ∑ j : V, (A i j : ℂ) * star (phaseVec θ₀ j) = star μ * star (phaseVec θ₀ i) := by
    simpa only [star_sum, star_mul', RCLike.star_def, Complex.conj_ofReal] using congrArg star hrow
  have heuler (j : V) : (2 * Complex.I) * Complex.sin ((θ₀ j - θ₀ i - ϕᵢ : ℝ) : ℂ) =
      star (phaseVec θ₀ i) * uϕ * phaseVec θ₀ j -
        phaseVec θ₀ i * star uϕ * star (phaseVec θ₀ j) := by
    rw [hstar_uϕ, star_phaseVec_apply, star_phaseVec_apply, phaseVec_apply, phaseVec_apply]
    dsimp only [uϕ]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : -Complex.I * (θ₀ i : ℂ) + -Complex.I * (ϕᵢ : ℂ) + Complex.I * (θ₀ j : ℂ) =
        ((θ₀ j - θ₀ i - ϕᵢ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : Complex.I * (θ₀ i : ℂ) + Complex.I * (ϕᵢ : ℂ) + -Complex.I * (θ₀ j : ℂ) =
        (-((θ₀ j - θ₀ i - ϕᵢ : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have hunit1 : star (phaseVec θ₀ i) * phaseVec θ₀ i = 1 := by
    rw [star_phaseVec_apply, phaseVec_apply, ← Complex.exp_add]; simp
  have hunit2 : phaseVec θ₀ i * star (phaseVec θ₀ i) = 1 := by rw [mul_comm, hunit1]
  have hself_conj : star (μ * uϕ) = μ * uϕ := by
    rw [RCLike.star_def, Complex.conj_eq_iff_im]; exact him
  have h2I_sum :
      (2 * Complex.I) * ((∑ j : V, A i j * Real.sin (θ₀ j - θ₀ i - ϕᵢ) : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    calc ∑ j : V, (2 * Complex.I) * ((A i j * Real.sin (θ₀ j - θ₀ i - ϕᵢ) : ℝ) : ℂ)
        = ∑ j : V, (A i j : ℂ) *
            ((2 * Complex.I) * Complex.sin ((θ₀ j - θ₀ i - ϕᵢ : ℝ) : ℂ)) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [Complex.ofReal_mul, Complex.ofReal_sin]; ring
      _ = ∑ j : V, (star (phaseVec θ₀ i) * uϕ * ((A i j : ℂ) * phaseVec θ₀ j) -
            phaseVec θ₀ i * star uϕ * ((A i j : ℂ) * star (phaseVec θ₀ j))) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [heuler j]; ring
      _ = star (phaseVec θ₀ i) * uϕ * (∑ j : V, (A i j : ℂ) * phaseVec θ₀ j) -
            phaseVec θ₀ i * star uϕ * (∑ j : V, (A i j : ℂ) * star (phaseVec θ₀ j)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (μ * uϕ) * (star (phaseVec θ₀ i) * phaseVec θ₀ i) -
            (star (μ * uϕ)) * (phaseVec θ₀ i * star (phaseVec θ₀ i)) := by
          rw [hrow, hconj, star_mul']; ring
      _ = 0 := by rw [hunit1, hunit2, hself_conj, sub_self]
  have h2I_ne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h2I_sum).resolve_left h2I_ne)

/-- Row-wise heterogeneous phase-lag equilibrium criterion: if for every node `i : V` there
exists a complex scalar `μ` such that `μ * exp (-I * ϕ i)` has zero imaginary part and
`∑ j, A i j * phaseVec θ₀ j = μ * phaseVec θ₀ i`, then `θ₀` is an equilibrium point of
`heterogeneousPhaseLagKuramotoField A ε ϕ` for every `ε : ℝ`. -/
theorem isEquilibriumPoint_heterogeneousPhaseLagKuramotoField
    {A : Matrix V V ℝ} {θ₀ ϕ : V → ℝ}
    (h : ∀ i : V, ∃ μ : ℂ,
      (μ * Complex.exp (-Complex.I * (ϕ i : ℂ))).im = 0 ∧
        ∑ j : V, (A i j : ℂ) * phaseVec θ₀ j = μ * phaseVec θ₀ i)
    (ε : ℝ) :
    IsEquilibriumPoint (heterogeneousPhaseLagKuramotoField A ε ϕ) θ₀ := by
  rw [isEquilibriumPoint_iff]; ext i
  rcases h i with ⟨μ, him, hrow⟩
  simp [sum_sin_sub_eq_zero_of_row_phaseVec hrow him]

/-- If `phaseVec θ₀` is a right eigenvector of `A` with complex eigenvalue `μ` such that
`μ * exp (-I * ϕ)` has zero imaginary part, then `∑ j, A i j * sin (θ₀ j - θ₀ i - ϕ) = 0` for
every node `i : V`. -/
theorem sum_sin_sub_eq_zero_of_mulVec_phaseVec {A : Matrix V V ℝ} {θ₀ : V → ℝ} {μ : ℂ} {ϕ : ℝ}
    (h : (A.map Complex.ofReal) *ᵥ phaseVec θ₀ = μ • phaseVec θ₀)
    (him : (μ * Complex.exp (-Complex.I * (ϕ : ℂ))).im = 0) :
    ∀ i : V, ∑ j : V, A i j * Real.sin (θ₀ j - θ₀ i - ϕ) = 0 := fun i ↦
  sum_sin_sub_eq_zero_of_row_phaseVec
    (by simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
      using congr_fun h i) him

/-- Uniform phase-lag classical equilibrium criterion derived as the constant-eigenvalue special
case of `isEquilibriumPoint_heterogeneousPhaseLagKuramotoField`: if `phaseVec θ₀` is a right
eigenvector of `A` with complex eigenvalue `μ` and `(μ * exp (-I * ϕ)).im = 0`, then `θ₀` is an
equilibrium point of `phaseLagKuramotoField A ε ϕ` for every `ε : ℝ`. -/
theorem isEquilibriumPoint_phaseLagKuramotoField_of_mulVec_phaseVec {A : Matrix V V ℝ}
    {θ₀ : V → ℝ} {μ : ℂ} {ϕ : ℝ}
    (h : (A.map Complex.ofReal) *ᵥ phaseVec θ₀ = μ • phaseVec θ₀)
    (him : (μ * Complex.exp (-Complex.I * (ϕ : ℂ))).im = 0) (ε : ℝ) :
    IsEquilibriumPoint (phaseLagKuramotoField A ε ϕ) θ₀ := by
  rw [phaseLagKuramotoField_eq_heterogeneousPhaseLagKuramotoField]
  refine isEquilibriumPoint_heterogeneousPhaseLagKuramotoField (fun i ↦ ⟨μ, him, ?_⟩) ε
  simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] using
    congr_fun h i

/-- If `phaseVec θ₀` is a right eigenvector of `A` with eigenvalue `μ` and `-ϕ + arg μ` is an
integer multiple of `π`, then `θ₀` is an equilibrium point of `phaseLagKuramotoField A ε ϕ` for
every `ε : ℝ`. -/
theorem isEquilibriumPoint_phaseLagKuramotoField_of_arg_sub {A : Matrix V V ℝ} {θ₀ : V → ℝ}
    {μ : ℂ} {ϕ : ℝ} (h : (A.map Complex.ofReal) *ᵥ phaseVec θ₀ = μ • phaseVec θ₀)
    (harg : ∃ k : ℤ, -ϕ + Complex.arg μ = k * Real.pi) (ε : ℝ) :
    IsEquilibriumPoint (phaseLagKuramotoField A ε ϕ) θ₀ :=
  isEquilibriumPoint_phaseLagKuramotoField_of_mulVec_phaseVec h
    (im_mul_exp_neg_I_mul_eq_zero_of_exists_int_mul_pi harg) ε

/-- If `phaseVec θ₀` is a right eigenvector of `A` with eigenvalue `μ` and `-ϕ + arg μ` is an
integer multiple of `π`, then `θ₀` is an equilibrium of the phase-lag analytical Kuramoto model
for every `ε : ℝ`. -/
theorem isPhaseLagAnalyticalEquilibrium_of_arg_sub [DecidableEq V] {A : Matrix V V ℝ}
    {θ₀ : V → ℝ} {μ : ℂ} {ϕ : ℝ}
    (h : (A.map Complex.ofReal) *ᵥ phaseVec θ₀ = μ • phaseVec θ₀)
    (harg : ∃ k : ℤ, -ϕ + Complex.arg μ = k * Real.pi) (ε : ℝ) :
    IsPhaseLagAnalyticalEquilibrium A ε ϕ θ₀ :=
  isPhaseLagAnalyticalEquilibrium_of_mulVec_phaseVec h
    (im_mul_exp_neg_I_mul_eq_zero_of_exists_int_mul_pi harg) ε

end HeterogeneousPhaseLag

/-- On the undirected `4`-cycle `A = circulant ![0, 1, 0, 1]` with twisted-state phases
`θ₀ = ![0, π / 2, π, -(π / 2)]`, `phaseVec θ₀` is a right eigenvector for eigenvalue `μ = 0`;
at phase lag `ϕ = π / 2`, `(0 * exp (-I * (π / 2))).im = 0` yields both classical and analytical
phase-lag equilibria while `-(π / 2) + arg 0 ∉ π ℤ`, proving domain sharpness of `μ ≠ 0` in
`im_mul_exp_neg_I_mul_eq_zero_iff`. -/
theorem zero_eigenvalue_phaseLag_arg_witness :
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.circulant (![0, 1, 0, 1] : Fin 4 → ℝ)
    let θ₀ : Fin 4 → ℝ := ![0, Real.pi / 2, Real.pi, -(Real.pi / 2)]
    Module.End.HasEigenvector (A.map Complex.ofReal).mulVecLin 0 (phaseVec θ₀) ∧
      ((0 : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ))).im = 0 ∧
      IsEquilibriumPoint (phaseLagKuramotoField A 1 (Real.pi / 2)) θ₀ ∧
      IsPhaseLagAnalyticalEquilibrium A 1 (Real.pi / 2) θ₀ ∧
      ¬ ∃ k : ℤ, -(Real.pi / 2) + Complex.arg (0 : ℂ) = k * Real.pi := by
  intro A θ₀
  have hphase : phaseVec θ₀ = ![1, Complex.I, -1, -Complex.I] := by
    ext k; fin_cases k <;> rw [phaseVec_eq_cos_add_I_mul_sin] <;> simp [θ₀]
  have hmul : (A.map Complex.ofReal) *ᵥ phaseVec θ₀ = (0 : ℂ) • phaseVec θ₀ := by
    rw [hphase]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, A]
  have him0 : ((0 : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ))).im = 0 := by simp
  refine ⟨⟨Module.End.mem_eigenspace_iff.mpr (by simpa only [Matrix.mulVecLin_apply] using hmul),
      fun hzero ↦ phaseVec_ne_zero θ₀ 0 (congr_fun hzero 0)⟩, him0,
    isEquilibriumPoint_phaseLagKuramotoField_of_mulVec_phaseVec hmul him0 1,
    isPhaseLagAnalyticalEquilibrium_of_mulVec_phaseVec hmul him0 1, ?_⟩
  rintro ⟨k, hk⟩
  rw [Complex.arg_zero, add_zero] at hk
  have htwo : ((2 * k : ℤ) : ℝ) * Real.pi = ((-1 : ℤ) : ℝ) * Real.pi := by push_cast; linarith
  have hk_eq : (2 * k : ℤ) = -1 := Int.cast_inj.mp (mul_right_cancel₀ Real.pi_ne_zero htwo)
  omega

end Papers.arxiv_2111_02568
