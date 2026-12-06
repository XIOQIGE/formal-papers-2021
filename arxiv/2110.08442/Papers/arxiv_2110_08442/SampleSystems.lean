module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Snyder and Zhuoyuan Song,
   "Koopman Operator Theory for Nonlinear Dynamic Modeling using Dynamic Mode Decomposition",
   arXiv:2110.08442v1 (2021-10-15), https://arxiv.org/abs/2110.08442v1.
   Original paper copyright (c) 2021 Gregory Snyder and Zhuoyuan Song, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Benchmark Nonlinear Dynamical Systems and EDMD Lifting Dictionaries

Formalization of the classical undamped inverted pendulum and frictionless cart-pole benchmark
systems, together with the concrete polynomial and Fourier lifting dictionaries used for
Extended Dynamic Mode Decomposition (EDMD) in Gregory Snyder and Zhuoyuan Song,
*Koopman Operator Theory for Nonlinear Dynamic Modeling using Dynamic Mode Decomposition*
(`arXiv:2110.08442v1`, 2021-10-15).

## Main declarations

- **Inverted pendulum**: `PendulumParams`, `paperPendulumParams`, `pendulumInitState`,
  `pendulumTargetState`, `pendulumLqrQ`, `pendulumLqrR`, `pendulumRHS`, `pendulumEnergy`,
  `hasDerivAt_pendulumEnergy`, `pendulumEnergy_eq_initial`, `pendulumRHS_upright`,
  `pendulumRHS_downward`, `pendulumLinearization`, `hasFDerivAt_pendulumRHS_upright`,
  `pendulumLinearization_mulVec_posEigenvector`,
  `pendulumLinearization_mulVec_negEigenvector`, `hasEigenvector_pendulumLinearization_pos`,
  `hasEigenvector_pendulumLinearization_neg`, `hasEigenvalue_pendulumLinearization_pos`,
  and `hasEigenvalue_pendulumLinearization_neg`.
- **Cart-pole system**: `CartPoleParams`, `paperCartPoleParams`, `cartPoleInitState`,
  `cartPoleTargetState`, `cartPoleLqrQ`, `cartPoleLqrR`, `cartPoleDenom`,
  `cartPoleDenom_pos`, `cartPoleRHS`, `cartPoleEnergy`, `cartPoleMomentum`,
  `hasDerivAt_cartPoleMomentum`, `cartPoleMomentum_eq_initial`,
  `hasDerivAt_cartPoleEnergy`, `cartPoleEnergy_eq_initial`, `cartPoleRHS_upright`,
  `cartPoleRHS_downward`, `cartPoleRHS_initState`, `cartPoleRHS_targetState`, and
  `cartPoleEnergy_downward_lt_upright`.
- **EDMD lifting dictionaries**: `polyBasis2`, `polyBasis3`, `fourierBasis1`,
  `fourierBasis2`, `linearIndependent_polyBasis2`, `linearIndependent_polyBasis3`,
  `linearIndependent_fourierBasis1`, and `linearIndependent_fourierBasis2`.

## Source correspondence

Corresponds to Section III-A (Figures 1–2), Section III-B, and Section III-C (Figures 5–14) of
`arXiv:2110.08442v1`.
-/

public section

namespace Papers.arxiv_2110_08442

/-! ### Inverted Pendulum -/

/-- Physical parameters of a planar undamped inverted pendulum: bob mass $m > 0$, rod length
$L > 0$, and gravitational acceleration $g > 0$. -/
@[ext]
structure PendulumParams where
  /-- Mass $m > 0$ of the pendulum bob. -/
  mass : ℝ
  /-- Arm length $L > 0$ from the pivot to the bob. -/
  length : ℝ
  /-- Gravitational acceleration $g > 0$. -/
  gravity : ℝ
  /-- Positivity of the bob mass. -/
  mass_pos : 0 < mass
  /-- Positivity of the rod length. -/
  length_pos : 0 < length
  /-- Positivity of gravitational acceleration. -/
  gravity_pos : 0 < gravity

attribute [nolint defsWithUnderscore]
  PendulumParams.mass PendulumParams.length PendulumParams.gravity

/-- Benchmark inverted pendulum parameters with $m = 1$, $L = 2$, and gravitational acceleration
$g > 0$. -/
@[expose, nolint defsWithUnderscore]
def paperPendulumParams (g : ℝ) (hg : 0 < g) : PendulumParams where
  mass := 1
  length := 2
  gravity := g
  mass_pos := zero_lt_one
  length_pos := zero_lt_two
  gravity_pos := hg

@[simp, grind =]
theorem paperPendulumParams_mass (g : ℝ) (hg : 0 < g) :
    (paperPendulumParams g hg).mass = 1 := rfl

@[simp, grind =]
theorem paperPendulumParams_length (g : ℝ) (hg : 0 < g) :
    (paperPendulumParams g hg).length = 2 := rfl

@[simp, grind =]
theorem paperPendulumParams_gravity (g : ℝ) (hg : 0 < g) :
    (paperPendulumParams g hg).gravity = g := rfl

/-- Initial state $[\pi / 4, 0]^{\mathsf{T}}$ for the inverted pendulum benchmark. -/
@[expose, nolint defsWithUnderscore]
noncomputable def pendulumInitState : Fin 2 → ℝ :=
  ![Real.pi / 4, 0]

theorem pendulumInitState_def :
    pendulumInitState = ![Real.pi / 4, 0] := rfl

@[simp, grind =]
theorem pendulumInitState_zero : pendulumInitState 0 = Real.pi / 4 := rfl

@[simp, grind =]
theorem pendulumInitState_one : pendulumInitState 1 = 0 := rfl

/-- Target upright equilibrium $[0, 0]^{\mathsf{T}}$ for the inverted pendulum benchmark. -/
@[expose, nolint defsWithUnderscore]
def pendulumTargetState : Fin 2 → ℝ :=
  ![0, 0]

theorem pendulumTargetState_def :
    pendulumTargetState = ![0, 0] := rfl

@[simp, grind =]
theorem pendulumTargetState_zero : pendulumTargetState 0 = 0 := rfl

@[simp, grind =]
theorem pendulumTargetState_one : pendulumTargetState 1 = 0 := rfl

/-- Diagonal LQR state weighting matrix $\mathrm{diag}(0, 10)$ for the inverted pendulum. -/
@[expose, nolint defsWithUnderscore]
def pendulumLqrQ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![0, 10]

theorem pendulumLqrQ_def :
    pendulumLqrQ = Matrix.diagonal ![0, 10] := rfl

@[simp, grind =]
theorem pendulumLqrQ_apply (i j : Fin 2) :
    pendulumLqrQ i j = if i = j then (![0, 10] : Fin 2 → ℝ) i else 0 := by
  simp [pendulumLqrQ, Matrix.diagonal]

/-- LQR scalar control cost weight $R = 1$ for the inverted pendulum. -/
@[expose, nolint defsWithUnderscore]
def pendulumLqrR : ℝ := 1

theorem pendulumLqrR_def : pendulumLqrR = 1 := rfl

/-- Vector field of the undamped inverted pendulum with state $x = (\theta, \dot{\theta})$
(where $\theta = 0$ is the upright equilibrium and $\theta = \pi$ is the downward equilibrium)
and control torque $u$:
$$\dot{\theta} = x_1, \qquad
\ddot{\theta} = \frac{g}{L} \sin(x_0) + \frac{u}{m L^2}.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def pendulumRHS (p : PendulumParams) (u : ℝ) (x : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  ![x 1, (p.gravity / p.length) * Real.sin (x 0) + u / (p.mass * p.length ^ 2)]

theorem pendulumRHS_def (p : PendulumParams) (u : ℝ) (x : Fin 2 → ℝ) :
    pendulumRHS p u x =
      ![x 1, (p.gravity / p.length) * Real.sin (x 0) + u / (p.mass * p.length ^ 2)] := rfl

@[simp, grind =]
theorem pendulumRHS_zero (p : PendulumParams) (u : ℝ) (x : Fin 2 → ℝ) :
    pendulumRHS p u x 0 = x 1 := rfl

@[simp, grind =]
theorem pendulumRHS_one (p : PendulumParams) (u : ℝ) (x : Fin 2 → ℝ) :
    pendulumRHS p u x 1 =
      (p.gravity / p.length) * Real.sin (x 0) + u / (p.mass * p.length ^ 2) := rfl

/-- Total mechanical energy of the undamped inverted pendulum:
$$E(\theta, \dot{\theta}) = \tfrac{1}{2} m L^2 \dot{\theta}^2 + m g L \cos\theta.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def pendulumEnergy (p : PendulumParams) (x : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * p.mass * p.length ^ 2 * (x 1) ^ 2 + p.mass * p.gravity * p.length * Real.cos (x 0)

theorem pendulumEnergy_def (p : PendulumParams) (x : Fin 2 → ℝ) :
    pendulumEnergy p x =
      (1 / 2) * p.mass * p.length ^ 2 * (x 1) ^ 2 +
        p.mass * p.gravity * p.length * Real.cos (x 0) := rfl

/-- Exact energy rate along an uncontrolled $C^1$ trajectory of the inverted pendulum:
$\frac{d}{dt} E(x(t)) = 0$ at every time $t$. -/
theorem hasDerivAt_pendulumEnergy (p : PendulumParams) (x : ℝ → Fin 2 → ℝ)
    (hx : ∀ t, HasDerivAt x (pendulumRHS p 0 (x t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ pendulumEnergy p (x s)) 0 t := by
  have hx0 : HasDerivAt (fun s ↦ x s 0) (x t 1) t := by
    simpa [pendulumRHS_zero] using (hasDerivAt_pi.mp (hx t) 0)
  have hx1 : HasDerivAt (fun s ↦ x s 1) ((p.gravity / p.length) * Real.sin (x t 0)) t := by
    simpa [pendulumRHS_one] using (hasDerivAt_pi.mp (hx t) 1)
  have hkin : HasDerivAt (fun s ↦ (1 / 2) * p.mass * p.length ^ 2 * (x s 1) ^ 2)
      ((1 / 2) * p.mass * p.length ^ 2 *
        (2 * (x t 1) ^ (2 - 1) * ((p.gravity / p.length) * Real.sin (x t 0)))) t :=
    (hx1.pow 2).const_mul ((1 / 2) * p.mass * p.length ^ 2)
  have hpot : HasDerivAt (fun s ↦ p.mass * p.gravity * p.length * Real.cos (x s 0))
      (p.mass * p.gravity * p.length * (-Real.sin (x t 0) * x t 1)) t :=
    (hx0.cos).const_mul (p.mass * p.gravity * p.length)
  have hsum : HasDerivAt (fun s ↦ pendulumEnergy p (x s))
      ((1 / 2) * p.mass * p.length ^ 2 *
        (2 * (x t 1) ^ (2 - 1) * ((p.gravity / p.length) * Real.sin (x t 0))) +
        p.mass * p.gravity * p.length * (-Real.sin (x t 0) * x t 1)) t :=
    hkin.add hpot
  have hzero :
      (1 / 2) * p.mass * p.length ^ 2 *
        (2 * (x t 1) ^ (2 - 1) * ((p.gravity / p.length) * Real.sin (x t 0))) +
        p.mass * p.gravity * p.length * (-Real.sin (x t 0) * x t 1) = 0 := by
    have hlen : p.length ≠ 0 := p.length_pos.ne'
    simp only [Nat.reduceSub, pow_one]
    field_simp [hlen]
    ring
  rwa [hzero] at hsum

/-- Exact conservation of mechanical energy along any uncontrolled $C^1$ trajectory of the
inverted pendulum: $E(x(t)) = E(x(0))$ for all $t \in \mathbb{R}$. -/
theorem pendulumEnergy_eq_initial (p : PendulumParams) (x : ℝ → Fin 2 → ℝ)
    (hx : ∀ t, HasDerivAt x (pendulumRHS p 0 (x t)) t) (t : ℝ) :
    pendulumEnergy p (x t) = pendulumEnergy p (x 0) := by
  have hderiv : ∀ s, HasDerivAt (fun u ↦ pendulumEnergy p (x u)) 0 s :=
    hasDerivAt_pendulumEnergy p x hx
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- The upright state $(0, 0)$ is an equilibrium of the uncontrolled inverted pendulum. -/
@[simp, grind =]
theorem pendulumRHS_upright (p : PendulumParams) :
    pendulumRHS p 0 ![0, 0] = 0 := by
  ext i
  fin_cases i
  · rfl
  · calc pendulumRHS p 0 ![0, 0] 1
        = (p.gravity / p.length) * Real.sin 0 + 0 / (p.mass * p.length ^ 2) := rfl
      _ = 0 := by simp

/-- The downward state $(\pi, 0)$ is an equilibrium of the uncontrolled inverted pendulum. -/
@[simp, grind =]
theorem pendulumRHS_downward (p : PendulumParams) :
    pendulumRHS p 0 ![Real.pi, 0] = 0 := by
  ext i
  fin_cases i
  · rfl
  · calc pendulumRHS p 0 ![Real.pi, 0] 1
        = (p.gravity / p.length) * Real.sin Real.pi + 0 / (p.mass * p.length ^ 2) := rfl
      _ = 0 := by simp

/-- Jacobian linearization of the uncontrolled inverted pendulum at the upright equilibrium
$(0, 0)$:
$$J = \begin{pmatrix} 0 & 1 \\ g/L & 0 \end{pmatrix}.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def pendulumLinearization (p : PendulumParams) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![p.gravity / p.length, 0]]

theorem pendulumLinearization_def (p : PendulumParams) :
    pendulumLinearization p = Matrix.of ![![0, 1], ![p.gravity / p.length, 0]] := rfl

@[simp, grind =]
theorem pendulumLinearization_zero_zero (p : PendulumParams) :
    pendulumLinearization p 0 0 = 0 := rfl

@[simp, grind =]
theorem pendulumLinearization_zero_one (p : PendulumParams) :
    pendulumLinearization p 0 1 = 1 := rfl

@[simp, grind =]
theorem pendulumLinearization_one_zero (p : PendulumParams) :
    pendulumLinearization p 1 0 = p.gravity / p.length := rfl

@[simp, grind =]
theorem pendulumLinearization_one_one (p : PendulumParams) :
    pendulumLinearization p 1 1 = 0 := rfl

/-- The Fréchet derivative of the uncontrolled inverted pendulum vector field at the upright
equilibrium $(0, 0)$ is multiplication by `pendulumLinearization p`. -/
theorem hasFDerivAt_pendulumRHS_upright (p : PendulumParams) :
    HasFDerivAt (pendulumRHS p 0)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (pendulumLinearization p)))
      ![0, 0] := by
  refine hasFDerivAt_pi'.mpr fun i ↦ ?_
  fin_cases i
  · dsimp only [Fin.zero_eta]
    have hproj :
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp
          (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (pendulumLinearization p))) =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2) := by
      ext v
      simp [pendulumLinearization, dotProduct, Fin.sum_univ_two]
    have hfun : (fun x : Fin 2 → ℝ ↦ pendulumRHS p 0 x 0) = fun x : Fin 2 → ℝ ↦ x 1 := rfl
    rw [hproj, hfun]
    exact hasFDerivAt_apply (1 : Fin 2) (![0, 0] : Fin 2 → ℝ)
  · dsimp only [Fin.mk_one]
    have h0 :
        HasFDerivAt (fun x : Fin 2 → ℝ ↦ x 0)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2))
          ![0, 0] :=
      hasFDerivAt_apply (0 : Fin 2) (![0, 0] : Fin 2 → ℝ)
    have hsin :
        HasFDerivAt (fun x : Fin 2 → ℝ ↦ Real.sin (x 0))
          ((Real.cos ((![0, 0] : Fin 2 → ℝ) 0)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2))
          ![0, 0] :=
      h0.sin
    have hmul := hsin.const_mul (p.gravity / p.length)
    have hfun : (fun x : Fin 2 → ℝ ↦ pendulumRHS p 0 x 1) =
        fun x : Fin 2 → ℝ ↦ (p.gravity / p.length) * Real.sin (x 0) := by
      ext x
      simp [pendulumRHS]
    have hlin :
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp
          (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (pendulumLinearization p))) =
        (p.gravity / p.length) •
          ((Real.cos ((![0, 0] : Fin 2 → ℝ) 0)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)) := by
      ext v
      simp [pendulumLinearization, dotProduct, Fin.sum_univ_two]
    rw [hfun, hlin]
    exact hmul

/-- Unstable eigenvector action: $J [1, \sqrt{g/L}]^{\mathsf{T}} =
\sqrt{g/L}\,[1, \sqrt{g/L}]^{\mathsf{T}}$. -/
theorem pendulumLinearization_mulVec_posEigenvector (p : PendulumParams) :
    Matrix.mulVec (pendulumLinearization p) ![1, Real.sqrt (p.gravity / p.length)] =
      Real.sqrt (p.gravity / p.length) • ![1, Real.sqrt (p.gravity / p.length)] := by
  have hnonneg : 0 ≤ p.gravity / p.length := div_nonneg p.gravity_pos.le p.length_pos.le
  ext i
  fin_cases i
  · simp [pendulumLinearization, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [pendulumLinearization, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Real.mul_self_sqrt hnonneg]

/-- Stable eigenvector action: $J [1, -\sqrt{g/L}]^{\mathsf{T}} =
-\sqrt{g/L}\,[1, -\sqrt{g/L}]^{\mathsf{T}}$. -/
theorem pendulumLinearization_mulVec_negEigenvector (p : PendulumParams) :
    Matrix.mulVec (pendulumLinearization p) ![1, -Real.sqrt (p.gravity / p.length)] =
      (-Real.sqrt (p.gravity / p.length)) • ![1, -Real.sqrt (p.gravity / p.length)] := by
  have hnonneg : 0 ≤ p.gravity / p.length := div_nonneg p.gravity_pos.le p.length_pos.le
  ext i
  fin_cases i
  · simp [pendulumLinearization, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [pendulumLinearization, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Real.mul_self_sqrt hnonneg]

/-- $[1, \sqrt{g/L}]^{\mathsf{T}}$ is an eigenvector of the upright pendulum linearization with
eigenvalue $+\sqrt{g/L}$. -/
theorem hasEigenvector_pendulumLinearization_pos (p : PendulumParams) :
    Module.End.HasEigenvector (Matrix.mulVecLin (pendulumLinearization p))
      (Real.sqrt (p.gravity / p.length)) ![1, Real.sqrt (p.gravity / p.length)] := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · simpa [Matrix.mulVecLin_apply] using pendulumLinearization_mulVec_posEigenvector p
  · intro h
    have h0 := congr_fun h 0
    simp at h0

/-- $[1, -\sqrt{g/L}]^{\mathsf{T}}$ is an eigenvector of the upright pendulum linearization with
eigenvalue $-\sqrt{g/L}$. -/
theorem hasEigenvector_pendulumLinearization_neg (p : PendulumParams) :
    Module.End.HasEigenvector (Matrix.mulVecLin (pendulumLinearization p))
      (-Real.sqrt (p.gravity / p.length)) ![1, -Real.sqrt (p.gravity / p.length)] := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · simpa [Matrix.mulVecLin_apply] using pendulumLinearization_mulVec_negEigenvector p
  · intro h
    have h0 := congr_fun h 0
    simp at h0

/-- $+\sqrt{g/L}$ is an eigenvalue of the upright pendulum linearization. -/
theorem hasEigenvalue_pendulumLinearization_pos (p : PendulumParams) :
    Module.End.HasEigenvalue (Matrix.mulVecLin (pendulumLinearization p))
      (Real.sqrt (p.gravity / p.length)) :=
  Module.End.hasEigenvalue_of_hasEigenvector (hasEigenvector_pendulumLinearization_pos p)

/-- $-\sqrt{g/L}$ is an eigenvalue of the upright pendulum linearization. -/
theorem hasEigenvalue_pendulumLinearization_neg (p : PendulumParams) :
    Module.End.HasEigenvalue (Matrix.mulVecLin (pendulumLinearization p))
      (-Real.sqrt (p.gravity / p.length)) :=
  Module.End.hasEigenvalue_of_hasEigenvector (hasEigenvector_pendulumLinearization_neg p)

/-! ### Cart-Pole System -/

/-- Physical parameters of a frictionless, undamped planar cart-pole system: pendulum bob mass
$m > 0$, cart mass $M > 0$, rod length $L > 0$, and gravitational acceleration $g > 0$. -/
@[ext]
structure CartPoleParams where
  /-- Pendulum end mass $m > 0$. -/
  pendMass : ℝ
  /-- Cart mass $M > 0$. -/
  cartMass : ℝ
  /-- Pendulum arm length $L > 0$. -/
  length : ℝ
  /-- Gravitational acceleration $g > 0$. -/
  gravity : ℝ
  /-- Positivity of the pendulum mass. -/
  pendMass_pos : 0 < pendMass
  /-- Positivity of the cart mass. -/
  cartMass_pos : 0 < cartMass
  /-- Positivity of the pendulum arm length. -/
  length_pos : 0 < length
  /-- Positivity of gravitational acceleration. -/
  gravity_pos : 0 < gravity

attribute [nolint defsWithUnderscore]
  CartPoleParams.pendMass CartPoleParams.cartMass CartPoleParams.length CartPoleParams.gravity

/-- Benchmark cart-pole parameters with $m = 1$, $M = 5$, $L = 2$, and gravitational acceleration
$g > 0$. -/
@[expose, nolint defsWithUnderscore]
def paperCartPoleParams (g : ℝ) (hg : 0 < g) : CartPoleParams where
  pendMass := 1
  cartMass := 5
  length := 2
  gravity := g
  pendMass_pos := zero_lt_one
  cartMass_pos := by norm_num
  length_pos := zero_lt_two
  gravity_pos := hg

@[simp, grind =]
theorem paperCartPoleParams_pendMass (g : ℝ) (hg : 0 < g) :
    (paperCartPoleParams g hg).pendMass = 1 := rfl

@[simp, grind =]
theorem paperCartPoleParams_cartMass (g : ℝ) (hg : 0 < g) :
    (paperCartPoleParams g hg).cartMass = 5 := rfl

@[simp, grind =]
theorem paperCartPoleParams_length (g : ℝ) (hg : 0 < g) :
    (paperCartPoleParams g hg).length = 2 := rfl

@[simp, grind =]
theorem paperCartPoleParams_gravity (g : ℝ) (hg : 0 < g) :
    (paperCartPoleParams g hg).gravity = g := rfl

/-- Initial state $[-1, 0, \pi, 0]^{\mathsf{T}}$ for the cart-pole benchmark. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cartPoleInitState : Fin 4 → ℝ :=
  ![-1, 0, Real.pi, 0]

theorem cartPoleInitState_def :
    cartPoleInitState = ![-1, 0, Real.pi, 0] := rfl

@[simp, grind =]
theorem cartPoleInitState_zero : cartPoleInitState 0 = -1 := rfl

@[simp, grind =]
theorem cartPoleInitState_one : cartPoleInitState 1 = 0 := rfl

@[simp, grind =]
theorem cartPoleInitState_two : cartPoleInitState 2 = Real.pi := rfl

@[simp, grind =]
theorem cartPoleInitState_three : cartPoleInitState 3 = 0 := rfl

/-- Target state $[1, 0, \pi, 0]^{\mathsf{T}}$ for the cart-pole benchmark. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cartPoleTargetState : Fin 4 → ℝ :=
  ![1, 0, Real.pi, 0]

theorem cartPoleTargetState_def :
    cartPoleTargetState = ![1, 0, Real.pi, 0] := rfl

@[simp, grind =]
theorem cartPoleTargetState_zero : cartPoleTargetState 0 = 1 := rfl

@[simp, grind =]
theorem cartPoleTargetState_one : cartPoleTargetState 1 = 0 := rfl

@[simp, grind =]
theorem cartPoleTargetState_two : cartPoleTargetState 2 = Real.pi := rfl

@[simp, grind =]
theorem cartPoleTargetState_three : cartPoleTargetState 3 = 0 := rfl

/-- Diagonal LQR state weighting matrix $\mathrm{diag}(5, 10, 0, 0)$ for the cart-pole system. -/
@[expose, nolint defsWithUnderscore]
def cartPoleLqrQ : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![5, 10, 0, 0]

theorem cartPoleLqrQ_def :
    cartPoleLqrQ = Matrix.diagonal ![5, 10, 0, 0] := rfl

@[simp, grind =]
theorem cartPoleLqrQ_apply (i j : Fin 4) :
    cartPoleLqrQ i j = if i = j then (![5, 10, 0, 0] : Fin 4 → ℝ) i else 0 := by
  simp [cartPoleLqrQ, Matrix.diagonal]

/-- LQR scalar control cost weight $R = 1$ for the cart-pole system. -/
@[expose, nolint defsWithUnderscore]
def cartPoleLqrR : ℝ := 1

theorem cartPoleLqrR_def : cartPoleLqrR = 1 := rfl

/-- Effective inertia denominator $D(\theta) = M + m \sin^2\theta$ appearing in the Euler–Lagrange
equations of the cart-pole system. -/
@[expose, nolint defsWithUnderscore]
noncomputable def cartPoleDenom (p : CartPoleParams) (θ : ℝ) : ℝ :=
  p.cartMass + p.pendMass * (Real.sin θ) ^ 2

theorem cartPoleDenom_def (p : CartPoleParams) (θ : ℝ) :
    cartPoleDenom p θ = p.cartMass + p.pendMass * (Real.sin θ) ^ 2 := rfl

/-- The cart-pole inertia denominator $M + m \sin^2\theta$ is strictly positive for all
$\theta \in \mathbb{R}$. -/
theorem cartPoleDenom_pos (p : CartPoleParams) (θ : ℝ) :
    0 < cartPoleDenom p θ := by
  rw [cartPoleDenom_def]
  have hnonneg : 0 ≤ p.pendMass * (Real.sin θ) ^ 2 :=
    mul_nonneg p.pendMass_pos.le (sq_nonneg _)
  linarith [p.cartMass_pos]

/-- Frictionless undamped Euler–Lagrange vector field of the cart-pole system for state
$x = (s, \dot{s}, \theta, \dot{\theta})$ (with $\theta = \pi$ upright and $\theta = 0$ downward,
bob at $(s + L\sin\theta, -L\cos\theta)$) and horizontal cart force $u$:
$$\dot{s} = x_1, \quad
\ddot{s} = \frac{u + m L \dot{\theta}^2 \sin\theta + m g \sin\theta \cos\theta}{D(\theta)}, \quad
\dot{\theta} = x_3, \quad
\ddot{\theta} = \frac{-(M + m) g \sin\theta - \cos\theta (u + m L \dot{\theta}^2 \sin\theta)}
{L D(\theta)}.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def cartPoleRHS (p : CartPoleParams) (u : ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → ℝ :=
  ![x 1,
    (u + p.pendMass * p.length * (x 3) ^ 2 * Real.sin (x 2) +
      p.pendMass * p.gravity * Real.sin (x 2) * Real.cos (x 2)) / cartPoleDenom p (x 2),
    x 3,
    (-(p.cartMass + p.pendMass) * p.gravity * Real.sin (x 2) -
      Real.cos (x 2) * (u + p.pendMass * p.length * (x 3) ^ 2 * Real.sin (x 2))) /
      (p.length * cartPoleDenom p (x 2))]

theorem cartPoleRHS_def (p : CartPoleParams) (u : ℝ) (x : Fin 4 → ℝ) :
    cartPoleRHS p u x =
      ![x 1,
        (u + p.pendMass * p.length * (x 3) ^ 2 * Real.sin (x 2) +
          p.pendMass * p.gravity * Real.sin (x 2) * Real.cos (x 2)) / cartPoleDenom p (x 2),
        x 3,
        (-(p.cartMass + p.pendMass) * p.gravity * Real.sin (x 2) -
          Real.cos (x 2) * (u + p.pendMass * p.length * (x 3) ^ 2 * Real.sin (x 2))) /
          (p.length * cartPoleDenom p (x 2))] := rfl

@[simp, grind =]
theorem cartPoleRHS_zero (p : CartPoleParams) (u : ℝ) (x : Fin 4 → ℝ) :
    cartPoleRHS p u x 0 = x 1 := rfl

@[simp, grind =]
theorem cartPoleRHS_one (p : CartPoleParams) (u : ℝ) (x : Fin 4 → ℝ) :
    cartPoleRHS p u x 1 =
      (u + p.pendMass * p.length * (x 3) ^ 2 * Real.sin (x 2) +
        p.pendMass * p.gravity * Real.sin (x 2) * Real.cos (x 2)) / cartPoleDenom p (x 2) := rfl

@[simp, grind =]
theorem cartPoleRHS_two (p : CartPoleParams) (u : ℝ) (x : Fin 4 → ℝ) :
    cartPoleRHS p u x 2 = x 3 := rfl

@[simp, grind =]
theorem cartPoleRHS_three (p : CartPoleParams) (u : ℝ) (x : Fin 4 → ℝ) :
    cartPoleRHS p u x 3 =
      (-(p.cartMass + p.pendMass) * p.gravity * Real.sin (x 2) -
        Real.cos (x 2) * (u + p.pendMass * p.length * (x 3) ^ 2 * Real.sin (x 2))) /
        (p.length * cartPoleDenom p (x 2)) := rfl

/-- Total horizontal linear momentum of the cart-pole system:
$$P(s, \dot{s}, \theta, \dot{\theta}) = (M + m)\dot{s} + m L \dot{\theta} \cos\theta.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def cartPoleMomentum (p : CartPoleParams) (x : Fin 4 → ℝ) : ℝ :=
  (p.cartMass + p.pendMass) * x 1 + p.pendMass * p.length * x 3 * Real.cos (x 2)

theorem cartPoleMomentum_def (p : CartPoleParams) (x : Fin 4 → ℝ) :
    cartPoleMomentum p x =
      (p.cartMass + p.pendMass) * x 1 + p.pendMass * p.length * x 3 * Real.cos (x 2) := rfl

/-- Total mechanical energy of the frictionless undamped cart-pole system (with $\theta = \pi$
upright and $\theta = 0$ downward):
$$E(s, \dot{s}, \theta, \dot{\theta}) =
\tfrac{1}{2}(M + m)\dot{s}^2 + m L \dot{s}\dot{\theta}\cos\theta +
\tfrac{1}{2} m L^2 \dot{\theta}^2 - m g L \cos\theta.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def cartPoleEnergy (p : CartPoleParams) (x : Fin 4 → ℝ) : ℝ :=
  (1 / 2) * (p.cartMass + p.pendMass) * (x 1) ^ 2 +
    p.pendMass * p.length * x 1 * x 3 * Real.cos (x 2) +
    (1 / 2) * p.pendMass * p.length ^ 2 * (x 3) ^ 2 -
    p.pendMass * p.gravity * p.length * Real.cos (x 2)

theorem cartPoleEnergy_def (p : CartPoleParams) (x : Fin 4 → ℝ) :
    cartPoleEnergy p x =
      (1 / 2) * (p.cartMass + p.pendMass) * (x 1) ^ 2 +
        p.pendMass * p.length * x 1 * x 3 * Real.cos (x 2) +
        (1 / 2) * p.pendMass * p.length ^ 2 * (x 3) ^ 2 -
        p.pendMass * p.gravity * p.length * Real.cos (x 2) := rfl

/-- Algebraic Euler–Lagrange horizontal momentum identity for the uncontrolled cart-pole RHS. -/
private lemma cartPole_momentum_algebra (p : CartPoleParams) (x : Fin 4 → ℝ) :
    (p.cartMass + p.pendMass) * cartPoleRHS p 0 x 1 +
      p.pendMass * p.length *
        (cartPoleRHS p 0 x 3 * Real.cos (x 2) + x 3 * (-Real.sin (x 2) * x 3)) = 0 := by
  have hD : cartPoleDenom p (x 2) ≠ 0 := (cartPoleDenom_pos p (x 2)).ne'
  have hL : p.length ≠ 0 := p.length_pos.ne'
  simp only [cartPoleRHS_one, cartPoleRHS_three, zero_add]
  have hsc : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
  have hDdef : cartPoleDenom p (x 2) = p.cartMass + p.pendMass * Real.sin (x 2) ^ 2 := rfl
  field_simp [hD, hL]
  rw [hDdef]
  linear_combination -(p.pendMass ^ 2 * p.length * x 3 ^ 2 * Real.sin (x 2)) * hsc

/-- Algebraic Euler–Lagrange angular acceleration identity for the uncontrolled cart-pole RHS. -/
private lemma cartPole_angular_algebra (p : CartPoleParams) (x : Fin 4 → ℝ) :
    cartPoleRHS p 0 x 1 * Real.cos (x 2) + p.length * cartPoleRHS p 0 x 3 +
      p.gravity * Real.sin (x 2) = 0 := by
  have hD : cartPoleDenom p (x 2) ≠ 0 := (cartPoleDenom_pos p (x 2)).ne'
  have hL : p.length ≠ 0 := p.length_pos.ne'
  simp only [cartPoleRHS_one, cartPoleRHS_three, zero_add]
  have hsc : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
  have hDdef : cartPoleDenom p (x 2) = p.cartMass + p.pendMass * Real.sin (x 2) ^ 2 := rfl
  field_simp [hD, hL]
  rw [hDdef]
  linear_combination (p.pendMass * p.gravity * Real.sin (x 2)) * hsc

/-- Exact horizontal momentum conservation rate along any uncontrolled $C^1$ trajectory of the
cart-pole system: $\frac{d}{dt} P(x(t)) = 0$. -/
theorem hasDerivAt_cartPoleMomentum (p : CartPoleParams) (x : ℝ → Fin 4 → ℝ)
    (hx : ∀ t, HasDerivAt x (cartPoleRHS p 0 (x t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ cartPoleMomentum p (x s)) 0 t := by
  have hx1 : HasDerivAt (fun s ↦ x s 1) (cartPoleRHS p 0 (x t) 1) t :=
    hasDerivAt_pi.mp (hx t) 1
  have hx2 : HasDerivAt (fun s ↦ x s 2) (x t 3) t := by
    simpa [cartPoleRHS_two] using (hasDerivAt_pi.mp (hx t) 2)
  have hx3 : HasDerivAt (fun s ↦ x s 3) (cartPoleRHS p 0 (x t) 3) t :=
    hasDerivAt_pi.mp (hx t) 3
  have h1 := hx1.const_mul (p.cartMass + p.pendMass)
  have h2 := (hx3.mul hx2.cos).const_mul (p.pendMass * p.length)
  have hsum : HasDerivAt (fun s ↦ cartPoleMomentum p (x s))
      ((p.cartMass + p.pendMass) * cartPoleRHS p 0 (x t) 1 +
        p.pendMass * p.length *
          (cartPoleRHS p 0 (x t) 3 * Real.cos (x t 2) +
            x t 3 * (-Real.sin (x t 2) * x t 3))) t := by
    convert h1.add h2 using 1
    ext s
    simp [cartPoleMomentum, mul_assoc]
  rw [cartPole_momentum_algebra p (x t)] at hsum
  exact hsum

/-- Exact conservation of horizontal momentum along any uncontrolled $C^1$ trajectory of the
cart-pole system: $P(x(t)) = P(x(0))$ for all $t \in \mathbb{R}$. -/
theorem cartPoleMomentum_eq_initial (p : CartPoleParams) (x : ℝ → Fin 4 → ℝ)
    (hx : ∀ t, HasDerivAt x (cartPoleRHS p 0 (x t)) t) (t : ℝ) :
    cartPoleMomentum p (x t) = cartPoleMomentum p (x 0) := by
  have hderiv : ∀ s, HasDerivAt (fun u ↦ cartPoleMomentum p (x u)) 0 s :=
    hasDerivAt_cartPoleMomentum p x hx
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Exact mechanical energy conservation rate along any uncontrolled $C^1$ trajectory of the
cart-pole system: $\frac{d}{dt} E(x(t)) = 0$. -/
theorem hasDerivAt_cartPoleEnergy (p : CartPoleParams) (x : ℝ → Fin 4 → ℝ)
    (hx : ∀ t, HasDerivAt x (cartPoleRHS p 0 (x t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ cartPoleEnergy p (x s)) 0 t := by
  have hx1 : HasDerivAt (fun s ↦ x s 1) (cartPoleRHS p 0 (x t) 1) t :=
    hasDerivAt_pi.mp (hx t) 1
  have hx2 : HasDerivAt (fun s ↦ x s 2) (x t 3) t := by
    simpa [cartPoleRHS_two] using (hasDerivAt_pi.mp (hx t) 2)
  have hx3 : HasDerivAt (fun s ↦ x s 3) (cartPoleRHS p 0 (x t) 3) t :=
    hasDerivAt_pi.mp (hx t) 3
  have h1 := (hx1.pow 2).const_mul ((1 / 2) * (p.cartMass + p.pendMass))
  have h2 := ((hx1.mul hx3).mul hx2.cos).const_mul (p.pendMass * p.length)
  have h3 := (hx3.pow 2).const_mul ((1 / 2) * p.pendMass * p.length ^ 2)
  have h4 := hx2.cos.const_mul (p.pendMass * p.gravity * p.length)
  have hsum : HasDerivAt (fun s ↦ cartPoleEnergy p (x s))
      ((1 / 2) * (p.cartMass + p.pendMass) * (2 * x t 1 ^ (2 - 1) * cartPoleRHS p 0 (x t) 1) +
        p.pendMass * p.length *
          ((cartPoleRHS p 0 (x t) 1 * x t 3 + x t 1 * cartPoleRHS p 0 (x t) 3) * Real.cos (x t 2) +
            x t 1 * x t 3 * (-Real.sin (x t 2) * x t 3)) +
        (1 / 2) * p.pendMass * p.length ^ 2 * (2 * x t 3 ^ (2 - 1) * cartPoleRHS p 0 (x t) 3) -
        p.pendMass * p.gravity * p.length * (-Real.sin (x t 2) * x t 3)) t := by
    convert ((h1.add h2).add h3).sub h4 using 1
    ext s
    simp [cartPoleEnergy, mul_assoc]
  have hzero :
      (1 / 2) * (p.cartMass + p.pendMass) * (2 * x t 1 ^ (2 - 1) * cartPoleRHS p 0 (x t) 1) +
        p.pendMass * p.length *
          ((cartPoleRHS p 0 (x t) 1 * x t 3 + x t 1 * cartPoleRHS p 0 (x t) 3) * Real.cos (x t 2) +
            x t 1 * x t 3 * (-Real.sin (x t 2) * x t 3)) +
        (1 / 2) * p.pendMass * p.length ^ 2 * (2 * x t 3 ^ (2 - 1) * cartPoleRHS p 0 (x t) 3) -
        p.pendMass * p.gravity * p.length * (-Real.sin (x t 2) * x t 3) = 0 := by
    have hmom := cartPole_momentum_algebra p (x t)
    have hang := cartPole_angular_algebra p (x t)
    simp only [Nat.reduceSub, pow_one]
    linear_combination x t 1 * hmom + p.pendMass * p.length * x t 3 * hang
  rwa [hzero] at hsum

/-- Exact conservation of mechanical energy along any uncontrolled $C^1$ trajectory of the
cart-pole system: $E(x(t)) = E(x(0))$ for all $t \in \mathbb{R}$. -/
theorem cartPoleEnergy_eq_initial (p : CartPoleParams) (x : ℝ → Fin 4 → ℝ)
    (hx : ∀ t, HasDerivAt x (cartPoleRHS p 0 (x t)) t) (t : ℝ) :
    cartPoleEnergy p (x t) = cartPoleEnergy p (x 0) := by
  have hderiv : ∀ s, HasDerivAt (fun u ↦ cartPoleEnergy p (x u)) 0 s :=
    hasDerivAt_cartPoleEnergy p x hx
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Every upright stationary configuration $(s_0, 0, \pi, 0)$ is an equilibrium of the uncontrolled
cart-pole system. -/
@[simp, grind =]
theorem cartPoleRHS_upright (p : CartPoleParams) (s₀ : ℝ) :
    cartPoleRHS p 0 ![s₀, 0, Real.pi, 0] = 0 := by
  ext i
  fin_cases i
  · rfl
  · calc cartPoleRHS p 0 ![s₀, 0, Real.pi, 0] 1
        = (0 + p.pendMass * p.length * 0 ^ 2 * Real.sin Real.pi +
            p.pendMass * p.gravity * Real.sin Real.pi * Real.cos Real.pi) /
            cartPoleDenom p Real.pi := rfl
      _ = 0 := by simp
  · rfl
  · calc cartPoleRHS p 0 ![s₀, 0, Real.pi, 0] 3
        = (-(p.cartMass + p.pendMass) * p.gravity * Real.sin Real.pi -
            Real.cos Real.pi * (0 + p.pendMass * p.length * 0 ^ 2 * Real.sin Real.pi)) /
            (p.length * cartPoleDenom p Real.pi) := rfl
      _ = 0 := by simp

/-- Every downward stationary configuration $(s_0, 0, 0, 0)$ is an equilibrium of the uncontrolled
cart-pole system. -/
@[simp, grind =]
theorem cartPoleRHS_downward (p : CartPoleParams) (s₀ : ℝ) :
    cartPoleRHS p 0 ![s₀, 0, 0, 0] = 0 := by
  ext i
  fin_cases i
  · rfl
  · calc cartPoleRHS p 0 ![s₀, 0, 0, 0] 1
        = (0 + p.pendMass * p.length * 0 ^ 2 * Real.sin 0 +
            p.pendMass * p.gravity * Real.sin 0 * Real.cos 0) / cartPoleDenom p 0 := rfl
      _ = 0 := by simp
  · rfl
  · calc cartPoleRHS p 0 ![s₀, 0, 0, 0] 3
        = (-(p.cartMass + p.pendMass) * p.gravity * Real.sin 0 -
            Real.cos 0 * (0 + p.pendMass * p.length * 0 ^ 2 * Real.sin 0)) /
            (p.length * cartPoleDenom p 0) := rfl
      _ = 0 := by simp

/-- The benchmark initial state `[-1, 0, π, 0]` is an upright equilibrium of the uncontrolled
cart-pole system. -/
theorem cartPoleRHS_initState (p : CartPoleParams) :
    cartPoleRHS p 0 cartPoleInitState = 0 :=
  cartPoleRHS_upright p (-1)

/-- The benchmark target state `[1, 0, π, 0]` is an upright equilibrium of the uncontrolled
cart-pole system. -/
theorem cartPoleRHS_targetState (p : CartPoleParams) :
    cartPoleRHS p 0 cartPoleTargetState = 0 :=
  cartPoleRHS_upright p 1

/-- The downward equilibrium $(s_0, 0, 0, 0)$ has strictly lower mechanical energy ($-mgL$) than
the upright equilibrium $(s_0, 0, \pi, 0)$ ($+mgL$). -/
theorem cartPoleEnergy_downward_lt_upright (p : CartPoleParams) (s₀ : ℝ) :
    cartPoleEnergy p ![s₀, 0, 0, 0] < cartPoleEnergy p ![s₀, 0, Real.pi, 0] := by
  have hpos : 0 < p.pendMass * p.gravity * p.length :=
    mul_pos (mul_pos p.pendMass_pos p.gravity_pos) p.length_pos
  simp [cartPoleEnergy]
  linarith

/-! ### Polynomial and Fourier EDMD Lifting Dictionaries -/

/-- Second-order polynomial EDMD lifting dictionary on $\mathbb{R}^2$:
$(x_0, x_1, x_0^2, x_0 x_1, x_1^2)$. -/
@[expose, nolint defsWithUnderscore]
def polyBasis2 : Fin 5 → (Fin 2 → ℝ) → ℝ :=
  ![fun x ↦ x 0, fun x ↦ x 1, fun x ↦ (x 0) ^ 2, fun x ↦ x 0 * x 1, fun x ↦ (x 1) ^ 2]

theorem polyBasis2_def :
    polyBasis2 =
      ![fun x ↦ x 0, fun x ↦ x 1, fun x ↦ (x 0) ^ 2, fun x ↦ x 0 * x 1, fun x ↦ (x 1) ^ 2] := rfl

@[simp, grind =] theorem polyBasis2_zero (x : Fin 2 → ℝ) : polyBasis2 0 x = x 0 := rfl
@[simp, grind =] theorem polyBasis2_one (x : Fin 2 → ℝ) : polyBasis2 1 x = x 1 := rfl
@[simp, grind =] theorem polyBasis2_two (x : Fin 2 → ℝ) : polyBasis2 2 x = (x 0) ^ 2 := rfl
@[simp, grind =] theorem polyBasis2_three (x : Fin 2 → ℝ) : polyBasis2 3 x = x 0 * x 1 := rfl
@[simp, grind =] theorem polyBasis2_four (x : Fin 2 → ℝ) : polyBasis2 4 x = (x 1) ^ 2 := rfl

/-- Third-order polynomial EDMD lifting dictionary on $\mathbb{R}^2$:
$(x_0, x_1, x_0^2, x_0 x_1, x_1^2, x_0^3, x_0^2 x_1, x_0 x_1^2, x_1^3)$. -/
@[expose, nolint defsWithUnderscore]
def polyBasis3 : Fin 9 → (Fin 2 → ℝ) → ℝ :=
  ![fun x ↦ x 0, fun x ↦ x 1, fun x ↦ (x 0) ^ 2, fun x ↦ x 0 * x 1, fun x ↦ (x 1) ^ 2,
    fun x ↦ (x 0) ^ 3, fun x ↦ (x 0) ^ 2 * x 1, fun x ↦ x 0 * (x 1) ^ 2, fun x ↦ (x 1) ^ 3]

theorem polyBasis3_def :
    polyBasis3 =
      ![fun x ↦ x 0, fun x ↦ x 1, fun x ↦ (x 0) ^ 2, fun x ↦ x 0 * x 1, fun x ↦ (x 1) ^ 2,
        fun x ↦ (x 0) ^ 3, fun x ↦ (x 0) ^ 2 * x 1, fun x ↦ x 0 * (x 1) ^ 2,
        fun x ↦ (x 1) ^ 3] := rfl

@[simp, grind =] theorem polyBasis3_zero (x : Fin 2 → ℝ) : polyBasis3 0 x = x 0 := rfl
@[simp, grind =] theorem polyBasis3_one (x : Fin 2 → ℝ) : polyBasis3 1 x = x 1 := rfl
@[simp, grind =] theorem polyBasis3_two (x : Fin 2 → ℝ) : polyBasis3 2 x = (x 0) ^ 2 := rfl
@[simp, grind =] theorem polyBasis3_three (x : Fin 2 → ℝ) : polyBasis3 3 x = x 0 * x 1 := rfl
@[simp, grind =] theorem polyBasis3_four (x : Fin 2 → ℝ) : polyBasis3 4 x = (x 1) ^ 2 := rfl
@[simp, grind =] theorem polyBasis3_five (x : Fin 2 → ℝ) : polyBasis3 5 x = (x 0) ^ 3 := rfl
@[simp, grind =] theorem polyBasis3_six (x : Fin 2 → ℝ) : polyBasis3 6 x = (x 0) ^ 2 * x 1 := rfl
@[simp, grind =] theorem polyBasis3_seven (x : Fin 2 → ℝ) : polyBasis3 7 x = x 0 * (x 1) ^ 2 := rfl
@[simp, grind =] theorem polyBasis3_eight (x : Fin 2 → ℝ) : polyBasis3 8 x = (x 1) ^ 3 := rfl

/-- First-order Fourier EDMD lifting dictionary on $\mathbb{R}^2$:
$(x_0, x_1, \sin x_0, \cos x_0)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fourierBasis1 : Fin 4 → (Fin 2 → ℝ) → ℝ :=
  ![fun x ↦ x 0, fun x ↦ x 1, fun x ↦ Real.sin (x 0), fun x ↦ Real.cos (x 0)]

theorem fourierBasis1_def :
    fourierBasis1 =
      ![fun x ↦ x 0, fun x ↦ x 1, fun x ↦ Real.sin (x 0), fun x ↦ Real.cos (x 0)] := rfl

@[simp, grind =] theorem fourierBasis1_zero (x : Fin 2 → ℝ) : fourierBasis1 0 x = x 0 := rfl
@[simp, grind =] theorem fourierBasis1_one (x : Fin 2 → ℝ) : fourierBasis1 1 x = x 1 := rfl
@[simp, grind =] theorem fourierBasis1_two (x : Fin 2 → ℝ) :
    fourierBasis1 2 x = Real.sin (x 0) := rfl
@[simp, grind =] theorem fourierBasis1_three (x : Fin 2 → ℝ) :
    fourierBasis1 3 x = Real.cos (x 0) := rfl

/-- Second-order Fourier EDMD lifting dictionary on $\mathbb{R}^2$:
$(x_0, x_1, \sin x_0, \cos x_0, \sin(2 x_0), \cos(2 x_0))$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fourierBasis2 : Fin 6 → (Fin 2 → ℝ) → ℝ :=
  ![fun x ↦ x 0, fun x ↦ x 1, fun x ↦ Real.sin (x 0), fun x ↦ Real.cos (x 0),
    fun x ↦ Real.sin (2 * x 0), fun x ↦ Real.cos (2 * x 0)]

theorem fourierBasis2_def :
    fourierBasis2 =
      ![fun x ↦ x 0, fun x ↦ x 1, fun x ↦ Real.sin (x 0), fun x ↦ Real.cos (x 0),
        fun x ↦ Real.sin (2 * x 0), fun x ↦ Real.cos (2 * x 0)] := rfl

@[simp, grind =] theorem fourierBasis2_zero (x : Fin 2 → ℝ) : fourierBasis2 0 x = x 0 := rfl
@[simp, grind =] theorem fourierBasis2_one (x : Fin 2 → ℝ) : fourierBasis2 1 x = x 1 := rfl
@[simp, grind =] theorem fourierBasis2_two (x : Fin 2 → ℝ) :
    fourierBasis2 2 x = Real.sin (x 0) := rfl
@[simp, grind =] theorem fourierBasis2_three (x : Fin 2 → ℝ) :
    fourierBasis2 3 x = Real.cos (x 0) := rfl
@[simp, grind =] theorem fourierBasis2_four (x : Fin 2 → ℝ) :
    fourierBasis2 4 x = Real.sin (2 * x 0) := rfl
@[simp, grind =] theorem fourierBasis2_five (x : Fin 2 → ℝ) :
    fourierBasis2 5 x = Real.cos (2 * x 0) := rfl

/-- The five observables of the second-order polynomial EDMD dictionary are linearly independent
over $\mathbb{R}$. -/
theorem linearIndependent_polyBasis2 : LinearIndependent ℝ polyBasis2 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have heval : ∀ x : Fin 2 → ℝ,
      c 0 * x 0 + c 1 * x 1 + c 2 * (x 0) ^ 2 + c 3 * (x 0 * x 1) + c 4 * (x 1) ^ 2 = 0 := by
    intro x
    have hx := congr_fun hc x
    simpa [Fin.sum_univ_five, polyBasis2, smul_eq_mul, add_assoc] using hx
  have h10 := heval ![1, 0]
  have hm10 := heval ![-1, 0]
  have h01 := heval ![0, 1]
  have h0m1 := heval ![0, -1]
  have h11 := heval ![1, 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h10 hm10
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01 h0m1 h11
  norm_num at h10 hm10 h01 h0m1 h11
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  have hc3 : c 3 = 0 := by linarith
  have hc4 : c 4 = 0 := by linarith
  intro i
  fin_cases i <;> assumption

/-- The nine observables of the third-order polynomial EDMD dictionary are linearly independent
over $\mathbb{R}$. -/
theorem linearIndependent_polyBasis3 : LinearIndependent ℝ polyBasis3 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have heval : ∀ x : Fin 2 → ℝ,
      c 0 * x 0 + c 1 * x 1 + c 2 * (x 0) ^ 2 + c 3 * (x 0 * x 1) + c 4 * (x 1) ^ 2 +
        c 5 * (x 0) ^ 3 + c 6 * ((x 0) ^ 2 * x 1) + c 7 * (x 0 * (x 1) ^ 2) +
        c 8 * (x 1) ^ 3 = 0 := by
    intro x
    have hx := congr_fun hc x
    simpa [Fin.sum_univ_eight, Fin.sum_univ_succ, polyBasis3, smul_eq_mul, add_assoc] using hx
  have h10 := heval ![1, 0]
  have hm10 := heval ![-1, 0]
  have h20 := heval ![2, 0]
  have h01 := heval ![0, 1]
  have h0m1 := heval ![0, -1]
  have h02 := heval ![0, 2]
  have h11 := heval ![1, 1]
  have hm11 := heval ![-1, 1]
  have h1m1 := heval ![1, -1]
  have h21 := heval ![2, 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h10 hm10 h20
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h01 h0m1 h02
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h11 hm11
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1m1 h21
  norm_num at h10 hm10 h20 h01 h0m1 h02 h11 hm11 h1m1 h21
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  have hc3 : c 3 = 0 := by linarith
  have hc4 : c 4 = 0 := by linarith
  have hc5 : c 5 = 0 := by linarith
  have hc6 : c 6 = 0 := by linarith
  have hc7 : c 7 = 0 := by linarith
  have hc8 : c 8 = 0 := by linarith
  intro i
  fin_cases i <;> assumption

/-- The four observables of the first-order Fourier EDMD dictionary are linearly independent
over $\mathbb{R}$. -/
theorem linearIndependent_fourierBasis1 : LinearIndependent ℝ fourierBasis1 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have heval : ∀ x : Fin 2 → ℝ,
      c 0 * x 0 + c 1 * x 1 + c 2 * Real.sin (x 0) + c 3 * Real.cos (x 0) = 0 := by
    intro x
    have hx := congr_fun hc x
    simpa [Fin.sum_univ_four, fourierBasis1, smul_eq_mul, add_assoc] using hx
  have h00 := heval ![0, 0]
  have h01 := heval ![0, 1]
  have hpi0 := heval ![Real.pi, 0]
  have hhalf := heval ![Real.pi / 2, 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.sin_zero, Real.cos_zero, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two,
    Real.cos_pi_div_two, mul_zero, mul_one, add_zero, zero_add] at h00 h01 hpi0 hhalf
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hc3 : c 3 = 0 := h00
  have hc1 : c 1 = 0 := by linarith
  have hc0 : c 0 = 0 := by
    have : c 0 * Real.pi = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hpi
  have hc2 : c 2 = 0 := by
    rw [hc0, zero_mul, zero_add] at hhalf
    exact hhalf
  intro i
  fin_cases i <;> assumption

/-- The six observables of the second-order Fourier EDMD dictionary are linearly independent
over $\mathbb{R}$. -/
theorem linearIndependent_fourierBasis2 : LinearIndependent ℝ fourierBasis2 := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have heval : ∀ x : Fin 2 → ℝ,
      c 0 * x 0 + c 1 * x 1 + c 2 * Real.sin (x 0) + c 3 * Real.cos (x 0) +
        c 4 * Real.sin (2 * x 0) + c 5 * Real.cos (2 * x 0) = 0 := by
    intro x
    have hx := congr_fun hc x
    simpa [Fin.sum_univ_six, fourierBasis2, smul_eq_mul, add_assoc] using hx
  have h00 := heval ![0, 0]
  have h01 := heval ![0, 1]
  have h2pi := heval ![2 * Real.pi, 0]
  have hpi := heval ![Real.pi, 0]
  have hhalf := heval ![Real.pi / 2, 0]
  have hquarter := heval ![Real.pi / 4, 0]
  have h3quarter := heval ![3 * Real.pi / 4, 0]
  have hsin4 : Real.sin (2 * (Real.pi / 4)) = 1 := by
    have : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [this, Real.sin_pi_div_two]
  have hcos4 : Real.cos (2 * (Real.pi / 4)) = 0 := by
    have : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [this, Real.cos_pi_div_two]
  have hsin2pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have : 2 * (2 * Real.pi) = 4 * Real.pi := by ring
    rw [this]
    simpa using Real.sin_nat_mul_pi 4
  have hcos2pi : Real.cos (2 * (2 * Real.pi)) = 1 := by
    have : 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi := by push_cast; ring
    rw [this, Real.cos_nat_mul_pi]
    norm_num
  have hsin3q : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hcos3q : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsin6q : Real.sin (2 * (3 * Real.pi / 4)) = -1 := by
    have : 2 * (3 * Real.pi / 4) = Real.pi / 2 + Real.pi := by ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
  have hcos6q : Real.cos (2 * (3 * Real.pi / 4)) = 0 := by
    have : 2 * (3 * Real.pi / 4) = Real.pi / 2 + Real.pi := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.sin_zero, Real.cos_zero, Real.sin_two_pi, Real.cos_two_pi, hsin2pi, hcos2pi,
    mul_zero, mul_one, add_zero, zero_add] at h00 h01 h2pi
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.sin_pi, Real.cos_pi, Real.sin_two_pi, Real.cos_two_pi,
    Real.sin_pi_div_two, Real.cos_pi_div_two,
    mul_div_cancel₀ _ (two_ne_zero' ℝ), mul_zero, mul_one, add_zero] at hpi hhalf
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.sin_pi_div_four, Real.cos_pi_div_four, hsin4, hcos4, hsin3q, hcos3q, hsin6q, hcos6q,
    mul_zero, mul_one, add_zero] at hquarter h3quarter
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hc1 : c 1 = 0 := by linarith
  have hc0 : c 0 = 0 := by
    have : c 0 * (2 * Real.pi) = 0 := by linarith
    have h2pi_ne : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero hpi_ne
    exact (mul_eq_zero.mp this).resolve_right h2pi_ne
  rw [hc0, zero_mul, zero_add] at hpi hhalf hquarter h3quarter
  have hc3 : c 3 = 0 := by linarith
  have hc5 : c 5 = 0 := by linarith
  have hc2 : c 2 = 0 := by linarith
  have hc4 : c 4 = 0 := by
    rw [hc2, hc3, zero_mul, zero_add, zero_add] at hquarter
    exact hquarter
  intro i
  fin_cases i <;> assumption

end Papers.arxiv_2110_08442
