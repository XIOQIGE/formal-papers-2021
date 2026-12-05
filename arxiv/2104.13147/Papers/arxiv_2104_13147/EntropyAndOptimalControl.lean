module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Mohammadi, Mark W. Spong,
   "Quadratic Optimization-Based Nonlinear Control for Protein Conformation Prediction",
   arXiv:2104.13147 (v1), https://arxiv.org/abs/2104.13147. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13147.Defs
public import PaperLib.Optimization.Control.BoxQuadraticProgram
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Entropy-Loss Rate, Nonlinear Optimal Control HJB Analysis, and Complexity Bounds

This module formalizes the Clausius entropy-loss rate identities and box-constrained upper bounds,
the nonlinear quadratic optimal control functional and Hamilton–Jacobi–Bellman (HJB) completion
of squares, the asymptotic operation-count complexity bounds, and a concrete three-dimensional
multi-atom protein linkage verification under standard Lean axioms.

## Main declarations

* `clausiusEntropyDiff`, `clausiusEntropy`, `entropyRate`, `hasDerivAt_clausiusEntropy`,
  `entropyRate_eq_add`, `abs_entropyRate_le`, `abs_entropyRate_le_of_boxSet`,
  `abs_entropyRate_boxQPMinimizer_le`: Clausius entropy, chain-rule derivative, and box bounds.
* `shiftedKcmTorque`, `arkunRunningCost`, `arkunCostFunctional`, `hjbOptimalControlLiteral`,
  `hjbOptimalControlShifted`, `hjbResidual`, `hjb_completion_of_squares_eq_zero`,
  `arkunCostFunctional_eq_value_diff_add_sq`, `arkunCostFunctional_ge_of_hjb`,
  `hjb_shifted_completion_of_squares`, `hjb_literal_nonzero_drift_counterexample`: quadratic cost,
  HJB Bellman verification at KCM equilibria, shifted identity, and nonzero-drift counterexample.
* `IsBigOAtTop`, `isBigOAtTop_iff_isBigO`, `offDiagAtomPairs`, `card_offDiagAtomPairs`,
  `isBigOAtTop_intramolecular_forces`, `isBigOAtTop_direct_kinematics`,
  `isBigOAtTop_interior_point_boxQP`: asymptotic upper bounds and operation-count complexity.
* `intended_domain_protein_chain_nonvacuous`: concrete three-dimensional $N = 2$, $N_a = 3$
  protein chain verifying $\mathrm{SO}(3)$ rotations, non-colliding geometry, exact nonzero
  Coulombic and Lennard-Jones force gradients, unique box-QP synthesis, and entropy-rate bound.

## Source correspondence

* `section/Supp.tex` (Section A, lines 18–49, Eqs. `(s1)`–`(s3)`,
  `\label{eq:ineqS}`; Section B, lines 52–101, Eqs. `(s4)`–`(s6)`, `\label{eq:ArkunCost}`,
  `\label{eq:optimalCont}`, `\label{eq:HJE}`; Section E, lines 123–129) and
  `section/prot_ODSQP.tex` (line 6).

## Formalization notes

* In `section/Supp.tex` (Section B, lines 78–91,
  `\label{eq:optimalCont}`, `\label{eq:HJE}`), `(s6)` subtracts $\tilde{\mathbf{G}}(\mathbf{0})$
  from the drift while `(s5)` adds $+\tilde{\mathbf{G}}(\mathbf{0})$ without shifting `(s4)`. When
  $\tilde{\mathbf{G}}(\mathbf{0}) = \mathbf{0}$, `(s5)`–`(s6)` complete the square exactly
  (`hjb_completion_of_squares_eq_zero`, `arkunCostFunctional_eq_value_diff_add_sq`,
  `arkunCostFunctional_ge_of_hjb`). When $\tilde{\mathbf{G}}(\mathbf{0}) \neq \mathbf{0}$,
  `hjb_literal_nonzero_drift_counterexample` gives a smooth quadratic solution of `(s6)` on
  `Conformation 2` whose literal control `(s5)` has strictly larger cost `(s4)` on $[0, 1]$ than
  zero control; centering at $-\tilde{\mathbf{G}}(\mathbf{0})$ (`hjbOptimalControlShifted`)
  restores exactness (`hjb_shifted_completion_of_squares`).
-/

public section

namespace Papers.arxiv_2104_13147

open Filter Set Topology
open scoped Matrix

/-! ### Clausius conformational entropy and entropy-loss rate bounds -/

section EntropyRate
variable {N : ℕ} (J : Conformation N → Matrix (Fin (6 * N)) (Fin (2 * N)) ℝ)
  (F : Conformation N → GeneralizedForce N)

/-- Clausius conformational entropy difference $\kappa_0 (G(\boldsymbol{\theta}) -
G(\boldsymbol{\theta}_0))$. -/
def clausiusEntropyDiff (κ₀ : ℝ) (G : Conformation N → ℝ) (θ θ₀ : Conformation N) : ℝ :=
  κ₀ * (G θ - G θ₀)
/-- Unapplied definitional equality for `clausiusEntropyDiff`. -/
theorem clausiusEntropyDiff_def (κ₀ : ℝ) (G : Conformation N → ℝ) :
    clausiusEntropyDiff κ₀ G = fun θ θ₀ ↦ κ₀ * (G θ - G θ₀) := by rfl
/-- Pointwise evaluation of `clausiusEntropyDiff`. -/
@[simp, grind =] theorem clausiusEntropyDiff_apply (κ₀ : ℝ) (G : Conformation N → ℝ)
    (θ θ₀ : Conformation N) : clausiusEntropyDiff κ₀ G θ θ₀ = κ₀ * (G θ - G θ₀) := by rfl
/-- Clausius conformational entropy $S_0 + \kappa_0 G(\boldsymbol{\theta})$ relative to `S₀`. -/
def clausiusEntropy (S₀ κ₀ : ℝ) (G : Conformation N → ℝ) (θ : Conformation N) : ℝ := S₀ + κ₀ * G θ
/-- Unapplied definitional equality for `clausiusEntropy`. -/
theorem clausiusEntropy_def (S₀ κ₀ : ℝ) (G : Conformation N → ℝ) :
    clausiusEntropy S₀ κ₀ G = fun θ ↦ S₀ + κ₀ * G θ := by rfl
/-- Pointwise evaluation of `clausiusEntropy`. -/
@[simp, grind =] theorem clausiusEntropy_apply (S₀ κ₀ : ℝ) (G : Conformation N → ℝ)
    (θ : Conformation N) : clausiusEntropy S₀ κ₀ G θ = S₀ + κ₀ * G θ := by rfl
/-- Subtracting `clausiusEntropy` at two conformations recovers `clausiusEntropyDiff`. -/
theorem clausiusEntropy_sub_eq_clausiusEntropyDiff (S₀ κ₀ : ℝ) (G : Conformation N → ℝ)
    (θ θ₀ : Conformation N) :
    clausiusEntropy S₀ κ₀ G θ - clausiusEntropy S₀ κ₀ G θ₀ = clausiusEntropyDiff κ₀ G θ θ₀ := by
  simp only [clausiusEntropy_apply, clausiusEntropyDiff_apply]; ring
/-- Instantaneous entropy rate $\kappa_0 \langle \nabla G,
\mathcal{J}^\top(\boldsymbol{\theta})\mathcal{F}(\boldsymbol{\theta}) + \mathbf{u}_c \rangle$. -/
noncomputable def entropyRate (κ₀ : ℝ) (gradG θ uc : Conformation N) : ℝ :=
  κ₀ * inner ℝ gradG (kcmControlAffineRHS J F θ uc)
/-- Unapplied definitional equality for `entropyRate`. -/
theorem entropyRate_def (κ₀ : ℝ) (gradG : Conformation N) :
    entropyRate J F κ₀ gradG = fun θ uc ↦ κ₀ * inner ℝ gradG (kcmControlAffineRHS J F θ uc) := by
  rfl
/-- Pointwise evaluation of `entropyRate`. -/
@[simp, grind =] theorem entropyRate_apply (κ₀ : ℝ) (gradG θ uc : Conformation N) :
    entropyRate J F κ₀ gradG θ uc = κ₀ * inner ℝ gradG (kcmControlAffineRHS J F θ uc) := by rfl
/-- Chain-rule time derivative of `clausiusEntropy` along a control-affine KCM trajectory. -/
theorem hasDerivAt_clausiusEntropy (S₀ κ₀ : ℝ) (G : Conformation N → ℝ) (gradG : Conformation N)
    {θ uc : ℝ → Conformation N} {t : ℝ} (hG : HasGradientAt G gradG (θ t))
    (hθ : HasDerivAt θ (kcmControlAffineRHS J F (θ t) (uc t)) t) :
    HasDerivAt (fun s ↦ clausiusEntropy S₀ κ₀ G (θ s))
      (entropyRate J F κ₀ gradG (θ t) (uc t)) t := by
  have hcomp : HasDerivAt (fun s ↦ G (θ s))
      (inner ℝ gradG (kcmControlAffineRHS J F (θ t) (uc t))) t := by
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (hasGradientAt_iff_hasFDerivAt.mp hG).comp_hasDerivAt t hθ
  simpa [clausiusEntropy_apply, entropyRate_apply] using (hcomp.const_mul κ₀).const_add S₀
/-- Affine decomposition of `entropyRate` in the control input `uc`. -/
theorem entropyRate_eq_add (κ₀ : ℝ) (gradG θ uc : Conformation N) :
    entropyRate J F κ₀ gradG θ uc =
      κ₀ * inner ℝ gradG (kcmTorque J F θ) + κ₀ * inner ℝ gradG uc := by
  rw [entropyRate_apply, kcmControlAffineRHS_def, inner_add_right, mul_add]
/-- General Hölder and triangle-inequality upper bound on `|entropyRate|`. -/
theorem abs_entropyRate_le_abs_mul (κ₀ : ℝ) (gradG θ uc : Conformation N) :
    |entropyRate J F κ₀ gradG θ uc| ≤
      |κ₀| * l1Norm gradG * (maxNorm (kcmTorque J F θ) + maxNorm uc) := by
  rw [entropyRate_apply, abs_mul, kcmControlAffineRHS_def, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_inner_le_l1Norm_mul_maxNorm gradG _).trans
    (mul_le_mul_of_nonneg_left (maxNorm_add_le _ _) (l1Norm_nonneg gradG))) (abs_nonneg κ₀)
/-- Upper bound on `|entropyRate|` for nonnegative `κ₀`. -/
theorem abs_entropyRate_le {κ₀ : ℝ} (hκ : 0 ≤ κ₀) (gradG θ uc : Conformation N) :
    |entropyRate J F κ₀ gradG θ uc| ≤
      κ₀ * l1Norm gradG * (maxNorm (kcmTorque J F θ) + maxNorm uc) := by
  simpa [abs_of_nonneg hκ] using abs_entropyRate_le_abs_mul J F κ₀ gradG θ uc
/-- Upper bound on `|entropyRate|` for any control input in the symmetric box `[-c, c]`. -/
theorem abs_entropyRate_le_of_boxSet [NeZero N] {κ₀ : ℝ} (hκ : 0 ≤ κ₀) {c : Fin (2 * N) → ℝ}
    (gradG θ : Conformation N) {uc : Conformation N}
    (huc : uc ∈ {u : Conformation N | ∀ i, (-c) i ≤ u i ∧ u i ≤ c i}) :
    |entropyRate J F κ₀ gradG θ uc| ≤
      κ₀ * l1Norm gradG *
        (maxNorm (kcmTorque J F θ) + Finset.univ.sup' Finset.univ_nonempty c) := by
  have hmem : ∀ i, (-c) i ≤ uc i ∧ uc i ≤ c i := huc
  have hc0 : 0 ≤ c 0 := by have h := hmem 0; simp only [Pi.neg_apply] at h; linarith
  have hmax : maxNorm uc ≤ Finset.univ.sup' Finset.univ_nonempty c :=
    (maxNorm_le_iff (hc0.trans (Finset.le_sup' c (Finset.mem_univ 0)))).mpr fun i ↦
      (abs_le.mpr ⟨by simpa using (hmem i).1, (hmem i).2⟩).trans
        (Finset.le_sup' c (Finset.mem_univ i))
  exact (abs_entropyRate_le J F hκ gradG θ uc).trans
    (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hκ (l1Norm_nonneg gradG)))
/-- Entropy-rate bound specialized to `Optimization.boxQPMinimizer (-c) c Q g`. -/
theorem abs_entropyRate_boxQPMinimizer_le [NeZero N] {κ₀ : ℝ} (hκ : 0 ≤ κ₀)
    {c : Fin (2 * N) → ℝ} (hc : ∀ i, 0 ≤ c i) {Q : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ}
    (hQ : Q.PosDef) (gradG θ g : Conformation N) :
    |entropyRate J F κ₀ gradG θ (Optimization.boxQPMinimizer (-c) c Q g)| ≤
      κ₀ * l1Norm gradG *
        (maxNorm (kcmTorque J F θ) + Finset.univ.sup' Finset.univ_nonempty c) :=
  abs_entropyRate_le_of_boxSet J F hκ gradG θ
    (Optimization.boxQPMinimizer_mem_boxSet (fun i ↦ by simp; linarith [hc i]) hQ g)

end EntropyRate

/-! ### Nonlinear optimal control cost functional and Hamilton–Jacobi–Bellman analysis -/

section OptimalControlHJB
variable {N : ℕ} (J : Conformation N → Matrix (Fin (6 * N)) (Fin (2 * N)) ℝ)
  (F : Conformation N → GeneralizedForce N)

/-- Reference-shifted KCM joint torque `kcmTorque J F (θTilde + θRef)`. -/
noncomputable def shiftedKcmTorque (θRef θTilde : Conformation N) : Conformation N :=
  kcmTorque J F (θTilde + θRef)
/-- Unapplied definitional equality for `shiftedKcmTorque`. -/
theorem shiftedKcmTorque_def (θRef : Conformation N) :
    shiftedKcmTorque J F θRef = fun θTilde ↦ kcmTorque J F (θTilde + θRef) := by rfl
/-- Pointwise evaluation of `shiftedKcmTorque`. -/
@[simp, grind =] theorem shiftedKcmTorque_apply (θRef θTilde : Conformation N) :
    shiftedKcmTorque J F θRef θTilde = kcmTorque J F (θTilde + θRef) := by rfl
/-- At zero conformation error, `shiftedKcmTorque` evaluates `kcmTorque` at `θRef`. -/
theorem shiftedKcmTorque_zero (θRef : Conformation N) :
    shiftedKcmTorque J F θRef 0 = kcmTorque J F θRef := by simp [shiftedKcmTorque_apply]
/-- Quadratic running cost on dihedral-angle error `θTilde` and control input `uc`. -/
noncomputable def arkunRunningCost (Q P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (ρ : ℝ)
    (θTilde uc : Conformation N) : ℝ :=
  inner ℝ θTilde (Q.toEuclideanLin θTilde) + ρ * inner ℝ uc (P.toEuclideanLin uc)
/-- Unapplied definitional equality for `arkunRunningCost`. -/
theorem arkunRunningCost_def (Q P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (ρ : ℝ) :
    arkunRunningCost Q P ρ = fun θTilde uc ↦
      inner ℝ θTilde (Q.toEuclideanLin θTilde) + ρ * inner ℝ uc (P.toEuclideanLin uc) := by rfl
/-- Pointwise evaluation of `arkunRunningCost`. -/
@[simp, grind =] theorem arkunRunningCost_apply (Q P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
    (ρ : ℝ) (θTilde uc : Conformation N) : arkunRunningCost Q P ρ θTilde uc =
      inner ℝ θTilde (Q.toEuclideanLin θTilde) + ρ * inner ℝ uc (P.toEuclideanLin uc) := by rfl
/-- Finite-horizon nonlinear quadratic performance functional over $[0, T_f]$. -/
noncomputable def arkunCostFunctional (Q P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
    (ρ Tf : ℝ) (θRef : Conformation N) (θ uc : ℝ → Conformation N) : ℝ :=
  ∫ t in (0 : ℝ)..Tf, arkunRunningCost Q P ρ (θ t - θRef) (uc t)
/-- Unapplied definitional equality for `arkunCostFunctional`. -/
theorem arkunCostFunctional_def (Q P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
    (ρ Tf : ℝ) (θRef : Conformation N) : arkunCostFunctional Q P ρ Tf θRef =
      fun θ uc ↦ ∫ t in (0 : ℝ)..Tf, arkunRunningCost Q P ρ (θ t - θRef) (uc t) := by rfl
/-- Pointwise evaluation of `arkunCostFunctional`. -/
@[simp, grind =] theorem arkunCostFunctional_apply (Q P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
    (ρ Tf : ℝ) (θRef : Conformation N) (θ uc : ℝ → Conformation N) :
    arkunCostFunctional Q P ρ Tf θRef θ uc =
      ∫ t in (0 : ℝ)..Tf, arkunRunningCost Q P ρ (θ t - θRef) (uc t) := by rfl
/-- Literal HJB feedback control $-\frac{1}{2\rho}\mathbf{P}^{-1}\nabla V + \mathbf{G}_0$. -/
noncomputable def hjbOptimalControlLiteral (P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (ρ : ℝ)
    (gradV G0 : Conformation N) : Conformation N :=
  -(1 / (2 * ρ)) • (P⁻¹).toEuclideanLin gradV + G0
/-- Unapplied definitional equality for `hjbOptimalControlLiteral`. -/
theorem hjbOptimalControlLiteral_def (P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (ρ : ℝ) :
    hjbOptimalControlLiteral P ρ =
      fun gradV G0 ↦ -(1 / (2 * ρ)) • (P⁻¹).toEuclideanLin gradV + G0 := by rfl
/-- Pointwise evaluation of `hjbOptimalControlLiteral`. -/
@[simp, grind =] theorem hjbOptimalControlLiteral_apply
    (P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (ρ : ℝ) (gradV G0 : Conformation N) :
    hjbOptimalControlLiteral P ρ gradV G0 =
      -(1 / (2 * ρ)) • (P⁻¹).toEuclideanLin gradV + G0 := by rfl
/-- Drift-compensated HJB feedback control subtracting the reference drift `G0`. -/
noncomputable def hjbOptimalControlShifted (P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (ρ : ℝ)
    (gradV G0 : Conformation N) : Conformation N :=
  -(1 / (2 * ρ)) • (P⁻¹).toEuclideanLin gradV - G0
/-- Unapplied definitional equality for `hjbOptimalControlShifted`. -/
theorem hjbOptimalControlShifted_def (P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (ρ : ℝ) :
    hjbOptimalControlShifted P ρ =
      fun gradV G0 ↦ -(1 / (2 * ρ)) • (P⁻¹).toEuclideanLin gradV - G0 := by rfl
/-- Pointwise evaluation of `hjbOptimalControlShifted`. -/
@[simp, grind =] theorem hjbOptimalControlShifted_apply
    (P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (ρ : ℝ) (gradV G0 : Conformation N) :
    hjbOptimalControlShifted P ρ gradV G0 =
      -(1 / (2 * ρ)) • (P⁻¹).toEuclideanLin gradV - G0 := by rfl
/-- When `G0 = 0`, `hjbOptimalControlLiteral` and `hjbOptimalControlShifted` coincide. -/
theorem hjbOptimalControlLiteral_eq_shifted_of_eq_zero
    (P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (ρ : ℝ) (gradV : Conformation N)
    {G0 : Conformation N} (hG0 : G0 = 0) :
    hjbOptimalControlLiteral P ρ gradV G0 = hjbOptimalControlShifted P ρ gradV G0 := by simp [hG0]
/-- At a KCM equilibrium `kcmTorque J F θRef = 0`, the literal and shifted HJB controls agree. -/
theorem hjbOptimalControlLiteral_eq_shifted_of_equilibrium {θRef : Conformation N}
    (heq : kcmTorque J F θRef = 0) (P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (ρ : ℝ)
    (gradV : Conformation N) :
    hjbOptimalControlLiteral P ρ gradV (shiftedKcmTorque J F θRef 0) =
      hjbOptimalControlShifted P ρ gradV (shiftedKcmTorque J F θRef 0) := by simp [heq]
/-- Stationary Hamilton–Jacobi–Bellman residual relative to reference conformation `θRef`. -/
noncomputable def hjbResidual (θRef : Conformation N)
    (Q P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (ρ : ℝ) (θ gradV : Conformation N) : ℝ :=
  (1 / (4 * ρ)) * inner ℝ gradV ((P⁻¹).toEuclideanLin gradV) -
    inner ℝ (kcmTorque J F θ - shiftedKcmTorque J F θRef 0) gradV -
    inner ℝ (θ - θRef) (Q.toEuclideanLin (θ - θRef))
/-- Unapplied definitional equality for `hjbResidual`. -/
theorem hjbResidual_def (θRef : Conformation N) (Q P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
    (ρ : ℝ) : hjbResidual J F θRef Q P ρ = fun θ gradV ↦
      (1 / (4 * ρ)) * inner ℝ gradV ((P⁻¹).toEuclideanLin gradV) -
        inner ℝ (kcmTorque J F θ - shiftedKcmTorque J F θRef 0) gradV -
        inner ℝ (θ - θRef) (Q.toEuclideanLin (θ - θRef)) := by rfl
/-- Pointwise evaluation of `hjbResidual`. -/
@[simp, grind =] theorem hjbResidual_apply (θRef : Conformation N)
    (Q P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (ρ : ℝ) (θ gradV : Conformation N) :
    hjbResidual J F θRef Q P ρ θ gradV =
      (1 / (4 * ρ)) * inner ℝ gradV ((P⁻¹).toEuclideanLin gradV) -
        inner ℝ (kcmTorque J F θ - shiftedKcmTorque J F θRef 0) gradV -
        inner ℝ (θ - θRef) (Q.toEuclideanLin (θ - θRef)) := by rfl

private theorem continuous_toEuclideanLin (A : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) :
    Continuous fun x : Conformation N ↦ A.toEuclideanLin x :=
  (funext fun x ↦ (Matrix.toEuclideanCLM_apply A x).symm) ▸
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous
private theorem inner_toEuclideanLin_symm_of_posDef
    {P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} (hP : P.PosDef) (x y : Conformation N) :
    inner ℝ x (P.toEuclideanLin y) = inner ℝ (P.toEuclideanLin x) y := by
  have hsym : P.IsSymm := by simpa [Matrix.IsHermitian, Matrix.IsSymm] using hP.isHermitian
  have hadj : P.toEuclideanLin.adjoint = Pᵀ.toEuclideanLin := by
    simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint P).symm
  rw [← LinearMap.adjoint_inner_left, hadj, hsym.eq]

/-- Exact Bellman completion of squares for arbitrary reference drift `G0 =
shiftedKcmTorque J F θRef 0` when centering the control penalty at `uc + G0` with
`hjbOptimalControlShifted`. -/
theorem hjb_shifted_completion_of_squares (θRef : Conformation N)
    {Q P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hP : P.PosDef)
    {θ gradV : Conformation N} (hHJB : hjbResidual J F θRef Q P ρ θ gradV = 0)
    (uc : Conformation N) :
    let G0 := shiftedKcmTorque J F θRef 0
    inner ℝ gradV (kcmControlAffineRHS J F θ uc) + arkunRunningCost Q P ρ (θ - θRef) (uc + G0) =
      ρ * inner ℝ (uc - hjbOptimalControlShifted P ρ gradV G0)
        (P.toEuclideanLin (uc - hjbOptimalControlShifted P ρ gradV G0)) := by
  intro G0; set v := uc + G0; set w := -(1 / (2 * ρ)) • (P⁻¹).toEuclideanLin gradV
  have hdiff : uc - hjbOptimalControlShifted P ρ gradV G0 = v - w := by
    simp only [v, w, hjbOptimalControlShifted_apply]; abel
  have hPw : P.toEuclideanLin w = -(1 / (2 * ρ)) • gradV := by
    simp only [w, map_smul]; congr 1
    simpa only [Matrix.toEuclideanCLM_apply] using
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply (𝕜 := ℝ) hP.det_pos.ne' gradV
  have hsym_vw : inner ℝ w (P.toEuclideanLin v) = inner ℝ v (P.toEuclideanLin w) := by
    rw [inner_toEuclideanLin_symm_of_posDef hP w v, real_inner_comm]
  have hvPw : inner ℝ v (P.toEuclideanLin w) = -(1 / (2 * ρ)) * inner ℝ gradV v := by
    rw [hPw, inner_smul_right, real_inner_comm]
  have hwPw : inner ℝ w (P.toEuclideanLin w) =
      (1 / (4 * ρ ^ 2)) * inner ℝ gradV ((P⁻¹).toEuclideanLin gradV) := by
    rw [hPw]; simp only [w, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_comm ((P⁻¹).toEuclideanLin gradV) gradV]; ring
  have hsq : ρ * inner ℝ (v - w) (P.toEuclideanLin (v - w)) =
      ρ * inner ℝ v (P.toEuclideanLin v) + inner ℝ gradV v +
        (1 / (4 * ρ)) * inner ℝ gradV ((P⁻¹).toEuclideanLin gradV) := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym_vw, hvPw, hwPw]
    have hρ0 := hρ.ne'; field_simp [hρ0]; ring
  have hrhs_split : kcmControlAffineRHS J F θ uc = (kcmTorque J F θ - G0) + v := by
    rw [kcmControlAffineRHS_def]; simp only [v]; abel
  have hHJB' : (1 / (4 * ρ)) * inner ℝ gradV ((P⁻¹).toEuclideanLin gradV) =
      inner ℝ gradV (kcmTorque J F θ - G0) +
        inner ℝ (θ - θRef) (Q.toEuclideanLin (θ - θRef)) := by
    rw [hjbResidual_apply,
      real_inner_comm gradV (kcmTorque J F θ - shiftedKcmTorque J F θRef 0)] at hHJB
    linarith
  rw [hdiff, hsq, hrhs_split, inner_add_right, arkunRunningCost_apply, hHJB']; ring

/-- Pointwise HJB completion of squares when `shiftedKcmTorque J F θRef 0 = 0`. -/
theorem hjb_completion_of_squares_eq_zero {θRef : Conformation N}
    (hG0 : shiftedKcmTorque J F θRef 0 = 0)
    {Q P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hP : P.PosDef)
    {θ gradV : Conformation N} (hHJB : hjbResidual J F θRef Q P ρ θ gradV = 0)
    (uc : Conformation N) :
    inner ℝ gradV (kcmControlAffineRHS J F θ uc) + arkunRunningCost Q P ρ (θ - θRef) uc =
      ρ * inner ℝ (uc - hjbOptimalControlLiteral P ρ gradV 0)
        (P.toEuclideanLin (uc - hjbOptimalControlLiteral P ρ gradV 0)) := by
  have hk0 : kcmTorque J F θRef = 0 := by simpa using hG0
  have h := hjb_shifted_completion_of_squares J F θRef hρ hP hHJB uc; dsimp only at h
  rwa [shiftedKcmTorque_zero, hk0, add_zero,
    ← hjbOptimalControlLiteral_eq_shifted_of_eq_zero P ρ gradV rfl] at h

/-- Finite-horizon integral Bellman identity along a trajectory of the KCM control-affine ODE
when `shiftedKcmTorque J F θRef 0 = 0` and `V` satisfies the stationary HJB equation. -/
theorem arkunCostFunctional_eq_value_diff_add_sq {θRef : Conformation N}
    (hG0 : shiftedKcmTorque J F θRef 0 = 0) {Q P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ}
    {ρ Tf : ℝ} (hρ : 0 < ρ) (hTf : 0 ≤ Tf) (hP : P.PosDef)
    (V : Conformation N → ℝ) (gradV : Conformation N → Conformation N) {θ uc : ℝ → Conformation N}
    (hθ : ∀ t ∈ Icc 0 Tf, HasDerivAt θ (kcmControlAffineRHS J F (θ t) (uc t)) t)
    (hV : ∀ t ∈ Icc 0 Tf, HasGradientAt V (gradV (θ t - θRef)) (θ t - θRef))
    (hHJB : ∀ t ∈ Icc 0 Tf, hjbResidual J F θRef Q P ρ (θ t) (gradV (θ t - θRef)) = 0)
    (hcont_grad : ContinuousOn (fun t ↦ gradV (θ t - θRef)) (Icc 0 Tf))
    (hcont_torque : ContinuousOn (fun t ↦ kcmTorque J F (θ t)) (Icc 0 Tf))
    (hcont_uc : ContinuousOn uc (Icc 0 Tf)) :
    let uStar := fun t ↦ hjbOptimalControlLiteral P ρ (gradV (θ t - θRef)) 0
    arkunCostFunctional Q P ρ Tf θRef θ uc = V (θ 0 - θRef) - V (θ Tf - θRef) +
      ρ * ∫ t in (0 : ℝ)..Tf, inner ℝ (uc t - uStar t) (P.toEuclideanLin (uc t - uStar t)) := by
  intro uStar; have huIcc : uIcc 0 Tf = Icc 0 Tf := uIcc_of_le hTf
  have hcont_rhs : ContinuousOn (fun t ↦ kcmControlAffineRHS J F (θ t) (uc t)) (Icc 0 Tf) :=
    (funext fun _ ↦ kcmControlAffineRHS_def J F _ _) ▸ hcont_torque.add hcont_uc
  have hfun : uStar = fun t ↦ -(1 / (2 * ρ)) • (P⁻¹).toEuclideanLin (gradV (θ t - θRef)) := by
    ext t i; simp [uStar]
  have hdiff : ContinuousOn (fun t ↦ uc t - uStar t) (Icc 0 Tf) := hcont_uc.sub (hfun ▸
    ((continuous_toEuclideanLin P⁻¹).comp_continuousOn hcont_grad).const_smul (-(1 / (2 * ρ))))
  have hderiv_V : ∀ t ∈ uIcc 0 Tf, HasDerivAt (fun s ↦ V (θ s - θRef))
      (inner ℝ (gradV (θ t - θRef)) (kcmControlAffineRHS J F (θ t) (uc t))) t := by
    rw [huIcc]; intro t ht
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (hasGradientAt_iff_hasFDerivAt.mp (hV t ht)).comp_hasDerivAt t ((hθ t ht).sub_const θRef)
  have hint_dV : IntervalIntegrable
      (fun t ↦ inner ℝ (gradV (θ t - θRef)) (kcmControlAffineRHS J F (θ t) (uc t)))
      MeasureTheory.volume 0 Tf := (huIcc ▸ (hcont_grad.inner hcont_rhs)).intervalIntegrable
  have hcont_sq := hdiff.inner (𝕜 := ℝ) ((continuous_toEuclideanLin P).comp_continuousOn hdiff)
  have hint_sq : IntervalIntegrable
      (fun t ↦ inner ℝ (uc t - uStar t) (P.toEuclideanLin (uc t - uStar t)))
      MeasureTheory.volume 0 Tf := (huIcc ▸ hcont_sq).intervalIntegrable
  have hcongr : ∫ t in (0 : ℝ)..Tf, arkunRunningCost Q P ρ (θ t - θRef) (uc t) =
      ∫ t in (0 : ℝ)..Tf, (ρ * inner ℝ (uc t - uStar t) (P.toEuclideanLin (uc t - uStar t)) -
        inner ℝ (gradV (θ t - θRef)) (kcmControlAffineRHS J F (θ t) (uc t))) := by
    refine intervalIntegral.integral_congr ?_; rw [huIcc]; intro t ht
    have hcs := hjb_completion_of_squares_eq_zero J F hG0 hρ hP (hHJB t ht) (uc t)
    dsimp only [uStar]; linarith
  rw [arkunCostFunctional_apply, hcongr,
    intervalIntegral.integral_sub (hint_sq.const_mul ρ) hint_dV,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_V hint_dV]; ring

/-- Infinite-horizon optimality bound and exact attainment under the stationary HJB equation at
an uncontrolled KCM equilibrium `shiftedKcmTorque J F θRef 0 = 0`. -/
theorem arkunCostFunctional_ge_of_hjb {θRef : Conformation N}
    (hG0 : shiftedKcmTorque J F θRef 0 = 0)
    {Q P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} {ρ J_inf : ℝ} (hρ : 0 < ρ) (hP : P.PosDef)
    (V : Conformation N → ℝ) (gradV : Conformation N → Conformation N) {θ uc : ℝ → Conformation N}
    (hθ : ∀ t ∈ Ici (0 : ℝ), HasDerivAt θ (kcmControlAffineRHS J F (θ t) (uc t)) t)
    (hV : ∀ t ∈ Ici (0 : ℝ), HasGradientAt V (gradV (θ t - θRef)) (θ t - θRef))
    (hHJB : ∀ t ∈ Ici (0 : ℝ), hjbResidual J F θRef Q P ρ (θ t) (gradV (θ t - θRef)) = 0)
    (hcont_grad : ContinuousOn (fun t ↦ gradV (θ t - θRef)) (Ici 0))
    (hcont_torque : ContinuousOn (fun t ↦ kcmTorque J F (θ t)) (Ici 0))
    (hcont_uc : ContinuousOn uc (Ici 0))
    (hV_lim : Tendsto (fun Tf ↦ V (θ Tf - θRef)) atTop (𝓝 0))
    (hJ_lim : Tendsto (fun Tf ↦ arkunCostFunctional Q P ρ Tf θRef θ uc) atTop (𝓝 J_inf)) :
    let uStar := fun t ↦ hjbOptimalControlLiteral P ρ (gradV (θ t - θRef)) 0
    V (θ 0 - θRef) ≤ J_inf ∧ ((∀ t ≥ 0, uc t = uStar t) → J_inf = V (θ 0 - θRef)) := by
  intro uStar
  have hbellman : ∀ Tf : ℝ, 0 ≤ Tf → arkunCostFunctional Q P ρ Tf θRef θ uc =
      V (θ 0 - θRef) - V (θ Tf - θRef) +
        ρ * ∫ t in (0 : ℝ)..Tf, inner ℝ (uc t - uStar t) (P.toEuclideanLin (uc t - uStar t)) :=
    fun Tf hTf ↦ arkunCostFunctional_eq_value_diff_add_sq J F hG0 hρ hTf hP V gradV
      (fun t ht ↦ hθ t ht.1) (fun t ht ↦ hV t ht.1) (fun t ht ↦ hHJB t ht.1)
      (hcont_grad.mono Icc_subset_Ici_self) (hcont_torque.mono Icc_subset_Ici_self)
      (hcont_uc.mono Icc_subset_Ici_self)
  have hV_diff_lim : Tendsto (fun Tf ↦ V (θ 0 - θRef) - V (θ Tf - θRef)) atTop
      (𝓝 (V (θ 0 - θRef))) := by simpa using tendsto_const_nhds.sub hV_lim
  refine ⟨le_of_tendsto_of_tendsto hV_diff_lim hJ_lim ?_, fun hopt ↦
    tendsto_nhds_unique hJ_lim (hV_diff_lim.congr' ?_)⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with Tf hTf; rw [hbellman Tf hTf]
    have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..Tf,
        inner ℝ (uc t - uStar t) (P.toEuclideanLin (uc t - uStar t)) :=
      intervalIntegral.integral_nonneg hTf fun t _ ↦ by
        have hdot : inner ℝ (uc t - uStar t) (P.toEuclideanLin (uc t - uStar t)) =
            (uc t - uStar t).ofLp ⬝ᵥ (P *ᵥ (uc t - uStar t).ofLp) := by
          simp [PiLp.inner_apply, dotProduct, mul_comm, Matrix.mulVec_sub]
        rw [hdot]; simpa using hP.posSemidef.dotProduct_mulVec_nonneg (uc t - uStar t).ofLp
    linarith [mul_nonneg hρ.le hint_nonneg]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with Tf hTf; rw [hbellman Tf hTf]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (by
      rw [uIcc_of_le hTf]; intro t ht; simp [hopt t ht.1]),
      intervalIntegral.integral_zero, mul_zero, add_zero]

private theorem posDef_smul_one {n : ℕ} {α : ℝ} (hα : 0 < α) :
    (α • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨by ext i j; simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm], fun x hx ↦ ?_⟩
  obtain ⟨k, hxk⟩ : ∃ k, x k ≠ 0 := Function.ne_iff.mp hx
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hα (by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, conj_trivial]
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
      ⟨k, Finset.mem_univ k, mul_self_pos.mpr hxk⟩)

/-- Finite-horizon counterexample on `Conformation 2` with nonzero reference torque showing that
a twice continuously differentiable solution `V` of `hjbResidual = 0` paired with
`hjbOptimalControlLiteral` achieves strictly higher `arkunCostFunctional` on `[0, 1]` than the
zero control starting from the same initial conformation. -/
theorem hjb_literal_nonzero_drift_counterexample :
    let J : Conformation 2 → Matrix (Fin 12) (Fin 4) ℝ :=
      fun _ ↦ Matrix.of fun r c ↦ if r.val = c.val then 1 else 0
    let F : Conformation 2 → GeneralizedForce 2 :=
      fun _ ↦ WithLp.toLp 2 fun r ↦ if r = 0 then 1 else 0
    let Q : Matrix (Fin 4) (Fin 4) ℝ := 1; let P : Matrix (Fin 4) (Fin 4) ℝ := 1
    let ρ : ℝ := 1; let θRef : Conformation 2 := 0; let V : Conformation 2 → ℝ := fun x ↦ ‖x‖ ^ 2
    let gradV : Conformation 2 → Conformation 2 := fun x ↦ (2 : ℝ) • x
    let θStar : ℝ → Conformation 2 := fun t ↦ WithLp.toLp 2 ![2 * (1 - Real.exp (-t)), 0, 0, 0]
    let ucStar : ℝ → Conformation 2 :=
      fun t ↦ hjbOptimalControlLiteral P ρ (gradV (θStar t - θRef)) (shiftedKcmTorque J F θRef 0)
    let θZero : ℝ → Conformation 2 := fun t ↦ WithLp.toLp 2 ![t, 0, 0, 0]
    let ucZero : ℝ → Conformation 2 := fun _ ↦ 0
    Q.PosDef ∧ P.PosDef ∧ shiftedKcmTorque J F θRef 0 ≠ 0 ∧ ContDiff ℝ 2 V ∧
      (∀ x, HasGradientAt V (gradV x) x) ∧
      (∀ θ, hjbResidual J F θRef Q P ρ θ (gradV (θ - θRef)) = 0) ∧
      θStar 0 = 0 ∧ (∀ t, HasDerivAt θStar (kcmControlAffineRHS J F (θStar t) (ucStar t)) t) ∧
      θZero 0 = 0 ∧ (∀ t, HasDerivAt θZero (kcmControlAffineRHS J F (θZero t) (ucZero t)) t) ∧
      arkunCostFunctional Q P ρ 1 θRef θZero ucZero <
        arkunCostFunctional Q P ρ 1 θRef θStar ucStar := by
  intro J F Q P ρ θRef V gradV θStar ucStar θZero ucZero
  let e0 : Conformation 2 := WithLp.toLp 2 ![1, 0, 0, 0]
  have h1_pd : (1 : Matrix (Fin 4) (Fin 4) ℝ).PosDef :=
    one_smul ℝ (1 : Matrix (Fin 4) (Fin 4) ℝ) ▸ posDef_smul_one zero_lt_one
  have htau : ∀ θ : Conformation 2, kcmTorque J F θ = e0 := fun θ ↦ by
    rw [kcmTorque_def]; ext c; fin_cases c <;> simp [J, F, e0, Matrix.mulVec, dotProduct]
  have hG0_eq : shiftedKcmTorque J F θRef 0 = e0 := by rw [shiftedKcmTorque_zero, htau]
  have hG0_ne : shiftedKcmTorque J F θRef 0 ≠ 0 := fun h0 ↦ by
    rw [hG0_eq] at h0; have hc0 := congrArg (fun v : Conformation 2 ↦ v 0) h0; simp [e0] at hc0
  have hV_grad : ∀ x : Conformation 2, HasGradientAt V (gradV x) x := fun x ↦ by
    simpa [V, gradV] using TauCeti.hasGradientAt_norm_sq_sub (0 : Conformation 2) x
  have hHJB : ∀ θ : Conformation 2, hjbResidual J F θRef Q P ρ θ (gradV (θ - θRef)) = 0 := by
    intro θ; rw [hjbResidual_apply, hG0_eq, htau θ, sub_self, inner_zero_left]
    simp only [Q, P, ρ, θRef, gradV, sub_zero, inv_one, Matrix.toLpLin_one,
      LinearMap.id_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  have hθStar : ∀ t : ℝ, θStar t = (2 * (1 - Real.exp (-t))) • e0 := fun t ↦ by
    ext c; fin_cases c <;> simp [θStar, e0]
  have hθZero : ∀ t : ℝ, θZero t = t • e0 := fun t ↦ by ext c; fin_cases c <;> simp [θZero, e0]
  have hucStar_eq : ∀ t : ℝ, ucStar t = (2 * Real.exp (-t) - 1) • e0 := fun t ↦ by
    simp only [ucStar, hjbOptimalControlLiteral_apply, hG0_eq, P, ρ, θRef, gradV, sub_zero,
      inv_one, hθStar]; ext c; fin_cases c <;> simp [e0]; ring
  have hθStar_deriv : ∀ t : ℝ,
      HasDerivAt θStar (kcmControlAffineRHS J F (θStar t) (ucStar t)) t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hsc : HasDerivAt (fun s : ℝ ↦ 2 * (1 - Real.exp (-s))) (2 * Real.exp (-t)) t := by
      simpa [(by ring : 2 * - -Real.exp (-t) = 2 * Real.exp (-t))] using
        ((hasDerivAt_const t (1 : ℝ)).sub hexp).const_mul 2
    have hrhs : kcmControlAffineRHS J F (θStar t) (ucStar t) = (2 * Real.exp (-t)) • e0 := by
      rw [kcmControlAffineRHS_def, htau, hucStar_eq]; ext c; fin_cases c <;> simp [e0]
    rw [hrhs, funext hθStar]; exact hsc.smul_const e0
  have hθZero_deriv : ∀ t : ℝ,
      HasDerivAt θZero (kcmControlAffineRHS J F (θZero t) (ucZero t)) t := fun t ↦ by
    have hrhs : kcmControlAffineRHS J F (θZero t) (ucZero t) = (1 : ℝ) • e0 := by
      rw [kcmControlAffineRHS_def, htau]; simp [ucZero]
    rw [hrhs, funext hθZero]; exact (hasDerivAt_id t).smul_const e0
  have he0_norm : ‖e0‖ = 1 := by simp [e0, EuclideanSpace.norm_eq, Fin.sum_univ_four]
  have hcost_zero : arkunCostFunctional Q P ρ 1 θRef θZero ucZero = 1 / 3 := by
    rw [arkunCostFunctional_apply, (funext fun t ↦ by
      simp [arkunRunningCost_apply, Q, P, ρ, θRef, hθZero, ucZero, norm_smul, he0_norm] :
        (fun t : ℝ ↦ arkunRunningCost Q P ρ (θZero t - θRef) (ucZero t)) = fun t ↦ t ^ 2),
      integral_pow]; norm_num
  have hcost_star_ge : 1 / 2 ≤ arkunCostFunctional Q P ρ 1 θRef θStar ucStar := by
    rw [arkunCostFunctional_apply, (funext fun t ↦ by
      simp [arkunRunningCost_apply, Q, P, ρ, θRef, hθStar, hucStar_eq, norm_smul, he0_norm,
        mul_pow, sq_abs] : (fun t : ℝ ↦ arkunRunningCost Q P ρ (θStar t - θRef) (ucStar t)) =
        fun t ↦ (2 * (1 - Real.exp (-t))) ^ 2 + (2 * Real.exp (-t) - 1) ^ 2)]
    have hcont : Continuous fun t : ℝ ↦
        (2 * (1 - Real.exp (-t))) ^ 2 + (2 * Real.exp (-t) - 1) ^ 2 := by fun_prop
    have hle : (∫ _t in (0 : ℝ)..1, (1 / 2 : ℝ)) ≤
        ∫ t in (0 : ℝ)..1, ((2 * (1 - Real.exp (-t))) ^ 2 + (2 * Real.exp (-t) - 1) ^ 2) :=
      intervalIntegral.integral_mono_on (by norm_num) (continuous_const.intervalIntegrable 0 1)
        (hcont.intervalIntegrable 0 1) fun t _ ↦ by nlinarith [sq_nonneg (Real.exp (-t) - 3 / 4)]
    have hconst : (∫ _t in (0 : ℝ)..1, (1 / 2 : ℝ)) = 1 / 2 := by
      simp [intervalIntegral.integral_const]
    linarith
  exact ⟨h1_pd, h1_pd, hG0_ne, contDiff_norm_sq ℝ, hV_grad, hHJB, by rw [hθStar]; simp,
    hθStar_deriv, by rw [hθZero]; simp, hθZero_deriv, by linarith⟩

end OptimalControlHJB

/-! ### Big-O asymptotic notation and per-iteration algorithm complexity bounds -/

section Complexity

/-- Asymptotic upper-bound relation $f(x) = \mathcal{O}(g(x))$ as $x \to +\infty$. -/
def IsBigOAtTop (f g : ℝ → ℝ) : Prop := ∃ M > 0, ∃ x₀ : ℝ, ∀ x ≥ x₀, |f x| ≤ M * |g x|
/-- Definitional equality for `IsBigOAtTop`. -/
theorem isBigOAtTop_def (f g : ℝ → ℝ) :
    IsBigOAtTop f g = (∃ M > 0, ∃ x₀ : ℝ, ∀ x ≥ x₀, |f x| ≤ M * |g x|) := by rfl
/-- Logical equivalence unfolding `IsBigOAtTop`. -/
@[simp, grind =] theorem isBigOAtTop_iff {f g : ℝ → ℝ} :
    IsBigOAtTop f g ↔ ∃ M > 0, ∃ x₀ : ℝ, ∀ x ≥ x₀, |f x| ≤ M * |g x| := by rfl
/-- Equivalence between `IsBigOAtTop f g` and Mathlib's `Asymptotics.IsBigO Filter.atTop f g`. -/
theorem isBigOAtTop_iff_isBigO {f g : ℝ → ℝ} :
    IsBigOAtTop f g ↔ Asymptotics.IsBigO atTop f g := by
  simp only [isBigOAtTop_iff, Asymptotics.isBigO_iff', eventually_atTop, Real.norm_eq_abs]
/-- Finite set of ordered distinct atom index pairs $(i, j)$ with $i \ne j$ across $N_a$ atoms. -/
def offDiagAtomPairs (Na : ℕ) : Finset (Fin Na × Fin Na) :=
  Finset.univ.biUnion fun i : Fin Na ↦
    (Finset.univ.erase i).map ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
/-- Definitional expansion of `offDiagAtomPairs`. -/
theorem offDiagAtomPairs_def (Na : ℕ) :
    offDiagAtomPairs Na = Finset.univ.biUnion fun i : Fin Na ↦
      (Finset.univ.erase i).map ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by rfl
/-- The cardinality of `offDiagAtomPairs Na` equals $N_a (N_a - 1)$. -/
theorem card_offDiagAtomPairs (Na : ℕ) : (offDiagAtomPairs Na).card = Na * (Na - 1) := by
  rw [offDiagAtomPairs_def, Finset.card_biUnion]
  · simp [Finset.card_erase_of_mem]
  · intro i _ j _ hij; simp only [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂; rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp hp₂ with ⟨_, _, hpb⟩; exact hij (Prod.mk.inj hpb).1.symm
/-- Pairwise intramolecular force evaluation over $N_a (N_a - 1)$ ordered distinct atom pairs has
asymptotic complexity $\mathcal{O}(N_a^2)$. -/
theorem isBigOAtTop_intramolecular_forces {c_pair : ℝ} (hc : 0 < c_pair) :
    IsBigOAtTop (fun x ↦ c_pair * x * (x - 1)) (fun x ↦ x ^ 2) := by
  refine ⟨c_pair, hc, 1, fun x hx ↦ ?_⟩; dsimp only
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hc.le (by linarith)) (by linarith)),
    abs_of_nonneg (sq_nonneg x)]; nlinarith
/-- Forward serial-chain kinematics over $2N$ dihedral joints has complexity $\mathcal{O}(N)$. -/
theorem isBigOAtTop_direct_kinematics {c_kin : ℝ} (hc : 0 < c_kin) :
    IsBigOAtTop (fun x ↦ c_kin * (2 * x)) (fun x ↦ x) := by
  refine ⟨2 * c_kin, by positivity, 0, fun x _ ↦ ?_⟩; dsimp only
  rw [show c_kin * (2 * x) = (2 * c_kin) * x by ring, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * c_kin)]
/-- Interior-point solution of a $2N$-variable box-constrained convex quadratic program has
per-iteration complexity $\mathcal{O}(N^3)$. -/
theorem isBigOAtTop_interior_point_boxQP {c_qp : ℝ} (hc : 0 < c_qp) :
    IsBigOAtTop (fun x ↦ c_qp * (2 * x) ^ 3) (fun x ↦ x ^ 3) := by
  refine ⟨8 * c_qp, by positivity, 0, fun x _ ↦ ?_⟩; dsimp only
  rw [show c_qp * (2 * x) ^ 3 = (8 * c_qp) * x ^ 3 by ring, abs_mul,
    abs_of_pos (by positivity : 0 < 8 * c_qp)]

end Complexity

/-! ### Concrete non-degenerate three-dimensional multi-atom protein linkage witness -/

section ChainWitness

private noncomputable def witnessU0 : Fin (2 * 2) → Vec3 :=
  ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0],
    WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![1, 0, 0]]
private noncomputable def witnessB0 : Fin (2 * 2) → Vec3 :=
  ![WithLp.toLp 2 ![0, 0, 1], WithLp.toLp 2 ![3, 0, 0],
    WithLp.toLp 2 ![0, 4, 0], WithLp.toLp 2 ![0, 0, 1]]
private noncomputable def witnessRPos (θ : Conformation 2) : Fin (2 * 2 - 1) → Vec3 :=
  backboneAtomPos witnessU0 witnessB0 θ
private theorem norm_witnessU0 (j : Fin (2 * 2)) : ‖witnessU0 j‖ = 1 := by
  fin_cases j <;> simp [witnessU0, EuclideanSpace.norm_eq, Fin.sum_univ_three]
private theorem witnessRPos_zero_apply :
    witnessRPos 0 0 = WithLp.toLp 2 ![0, 0, 1] ∧ witnessRPos 0 1 = WithLp.toLp 2 ![3, 0, 1] ∧
      witnessRPos 0 2 = WithLp.toLp 2 ![3, 4, 1] := by
  have h0 : witnessRPos 0 0 = WithLp.toLp 2 ![0, 0, 1] := by
    ext k; simp [witnessRPos, backboneAtomPos_def, witnessB0]
  have h1 : witnessRPos 0 1 = WithLp.toLp 2 ![3, 0, 1] := by
    have hs := backboneAtomPos_succ witnessU0 witnessB0 0 0 (by omega)
    change witnessRPos 0 1 = witnessRPos 0 0 + bodyVec witnessU0 witnessB0 0 1 at hs
    rw [hs, h0, bodyVec_zero]; ext k; fin_cases k <;> simp [witnessB0]
  have h2 : witnessRPos 0 2 = WithLp.toLp 2 ![3, 4, 1] := by
    have hs := backboneAtomPos_succ witnessU0 witnessB0 0 1 (by omega)
    change witnessRPos 0 2 = witnessRPos 0 1 + bodyVec witnessU0 witnessB0 0 2 at hs
    rw [hs, h1, bodyVec_zero]; ext k; fin_cases k <;> simp [witnessB0]
  exact ⟨h0, h1, h2⟩
private theorem vec3_norm_sub_eq {a b : Vec3} {d : ℝ} (hd : 0 ≤ d)
    (hsum : ∑ k : Fin 3, ‖(a - b) k‖ ^ 2 = d ^ 2) : ‖a - b‖ = d := by
  rw [EuclideanSpace.norm_eq, hsum, Real.sqrt_sq hd]
private theorem interatomicDist_witnessRPos_zero :
    interatomicDist (witnessRPos 0) 0 1 = 3 ∧ interatomicDist (witnessRPos 0) 1 2 = 4 ∧
      interatomicDist (witnessRPos 0) 0 2 = 5 := by
  rcases witnessRPos_zero_apply with ⟨h0, h1, h2⟩; refine ⟨?_, ?_, ?_⟩
  · rw [interatomicDist_def, h0, h1]; exact vec3_norm_sub_eq (by norm_num)
      (by simp [Fin.sum_univ_three])
  · rw [interatomicDist_def, h1, h2]; exact vec3_norm_sub_eq (by norm_num)
      (by simp [Fin.sum_univ_three])
  · rw [interatomicDist_def, h0, h2]; exact vec3_norm_sub_eq (by norm_num)
      (by simp [Fin.sum_univ_three]; norm_num)

/-- Joint non-vacuity verification on an explicit three-dimensional $N = 2$ ($2N = 4$ dihedral
DOFs, $N_a = 3$ backbone atoms) kinematic protein chain at $\boldsymbol{\theta}_0 = \mathbf{0}$:
unit orthogonal axes generate $\mathrm{SO}(3)$ rotations, reference body vectors are nonzero and
non-collinear with pairwise positive interatomic distances, spatial Coulombic and Lennard-Jones
potentials admit exact nonzero force gradients, and the positive-definite box-constrained QP
synthesizes a unique admissible control satisfying the entropy-rate bound. -/
theorem intended_domain_protein_chain_nonvacuous :
    ∃ (u0 b0 : Fin (2 * 2) → Vec3) (wElec eps wVdw epsWell : Matrix (Fin 3) (Fin 3) ℝ)
      (q R : Fin 3 → ℝ) (J : Conformation 2 → Matrix (Fin (6 * 2)) (Fin (2 * 2)) ℝ)
      (F : Conformation 2 → GeneralizedForce 2),
      let rPos0 : Fin 3 → Vec3 := backboneAtomPos u0 b0 0
      let Q : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ := Real.sqrt 4 • 1
      let c : Fin (2 * 2) → ℝ := fun _ ↦ 1
      let g : Conformation 2 := Q.toEuclideanLin (kcmTorque J F 0 - kcmRefField J F 0)
      let uStar : Conformation 2 := Optimization.boxQPMinimizer (-c) c Q g
      (∀ j, ‖u0 j‖ = 1) ∧
      (inner ℝ (u0 0) (u0 1) = 0 ∧ inner ℝ (u0 1) (u0 2) = 0 ∧ inner ℝ (u0 2) (u0 3) = 0) ∧
      (∀ j, b0 j ≠ 0) ∧ (∀ α : ℝ, b0 1 ≠ α • b0 2) ∧
      (∀ θ j, cumulativeRotation u0 θ j ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ i j, i ≠ j → 0 < interatomicDist rPos0 i j) ∧
      (∀ i j, 0 < eps i j ∧ 0 < epsWell i j) ∧ (∀ i, 0 < R i) ∧ (q 0 < 0 ∧ 0 < q 1) ∧
      (∀ i, HasGradientAt
          (fun ri ↦ cartesianElectrostaticPotential wElec eps q (Function.update rPos0 i ri))
          (-electrostaticAtomForce wElec eps q rPos0 i) (rPos0 i) ∧
        HasGradientAt
          (fun ri ↦ cartesianVdwPotential wVdw epsWell R (Function.update rPos0 i ri))
          (-vdwAtomForce wVdw epsWell R rPos0 i) (rPos0 i)) ∧
      electrostaticAtomForce wElec eps q rPos0 0 ≠ 0 ∧
      vdwAtomForce wVdw epsWell R rPos0 0 ≠ 0 ∧ (∀ θ, (J θ)ᵀ * J θ = 1) ∧
      kcmTorque J F 0 ≠ 0 ∧ maxNorm (kcmRefField J F 0) = 1 ∧
      Q.PosDef ∧ (∃! u, Optimization.IsBoxQPMinimizer (-c) c Q g u) ∧
      uStar ∈ {u : Conformation 2 | ∀ i, (-c) i ≤ u i ∧ u i ≤ c i} ∧
      (∀ (κ₀ : ℝ), 0 ≤ κ₀ → ∀ gradG : Conformation 2,
        |entropyRate J F κ₀ gradG 0 uStar| ≤
          κ₀ * l1Norm gradG *
            (maxNorm (kcmTorque J F 0) + Finset.univ.sup' Finset.univ_nonempty c)) := by
  let wOne : Matrix (Fin 3) (Fin 3) ℝ := fun _ _ ↦ 1
  let q : Fin 3 → ℝ := ![-1, 1, 1]; let R : Fin 3 → ℝ := ![1, 1, 1]
  let J : Conformation 2 → Matrix (Fin (6 * 2)) (Fin (2 * 2)) ℝ := fun _ ↦ Matrix.of fun r c ↦
    if (c = 0 ∧ r = 1) ∨ (c = 1 ∧ r = 4) ∨ (c = 2 ∧ r = 7) ∨ (c = 3 ∧ r = 9) then 1 else 0
  let fTot : Conformation 2 → Fin 3 → Vec3 := fun θ i ↦
    electrostaticAtomForce wOne wOne q (witnessRPos θ) i +
      vdwAtomForce wOne wOne R (witnessRPos θ) i
  let F : Conformation 2 → GeneralizedForce 2 := fun θ ↦ WithLp.toLp 2 fun r ↦
    if h3 : r.val < 3 then fTot θ 0 ⟨r.val, h3⟩
    else if h6 : r.val < 6 then fTot θ 1 ⟨r.val - 3, by omega⟩
    else if h9 : r.val < 9 then fTot θ 2 ⟨r.val - 6, by omega⟩ else 0
  refine ⟨witnessU0, witnessB0, wOne, wOne, wOne, wOne, q, R, J, F, ?_⟩; dsimp only
  set rPos0 : Fin 3 → Vec3 := backboneAtomPos witnessU0 witnessB0 0
  set Q : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℝ := Real.sqrt 4 • 1
  set c : Fin (2 * 2) → ℝ := fun _ ↦ 1
  set g : Conformation 2 := Q.toEuclideanLin (kcmTorque J F 0 - kcmRefField J F 0)
  have hrPos0_eq : rPos0 = witnessRPos 0 := rfl
  rcases witnessRPos_zero_apply with ⟨hr0, hr1, hr2⟩
  rcases interatomicDist_witnessRPos_zero with ⟨hd01, hd12, hd02⟩
  have hu0_orth : inner ℝ (witnessU0 0) (witnessU0 1) = 0 ∧
      inner ℝ (witnessU0 1) (witnessU0 2) = 0 ∧ inner ℝ (witnessU0 2) (witnessU0 3) = 0 := by
    simp [witnessU0, PiLp.inner_apply, Fin.sum_univ_three]
  have hb0_ne : ∀ j : Fin (2 * 2), witnessB0 j ≠ 0 := fun j h0 ↦ by
    fin_cases j
    · have hk := congrArg (fun v : Vec3 ↦ v 2) h0; simp [witnessB0] at hk
    · have hk := congrArg (fun v : Vec3 ↦ v 0) h0; simp [witnessB0] at hk
    · have hk := congrArg (fun v : Vec3 ↦ v 1) h0; simp [witnessB0] at hk
    · have hk := congrArg (fun v : Vec3 ↦ v 2) h0; simp [witnessB0] at hk
  have hb0_noncol : ∀ α : ℝ, witnessB0 1 ≠ α • witnessB0 2 := fun α hα ↦ by
    have hk := congrArg (fun v : Vec3 ↦ v 0) hα; simp [witnessB0] at hk
  have hdist_pos : ∀ i j : Fin 3, i ≠ j → 0 < interatomicDist rPos0 i j := by
    rw [hrPos0_eq]; intro i j hij
    match i, j with
    | 0, 1 | 1, 2 | 0, 2 => linarith
    | 1, 0 | 2, 1 | 2, 0 => rw [interatomicDist_comm]; linarith
    | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
  have hcol : ∀ i j : Fin 3, j ≠ i → rPos0 i ≠ rPos0 j := fun i j hji heq ↦ by
    have hd := hdist_pos i j hji.symm
    rw [interatomicDist_def, heq, sub_self, norm_zero] at hd; exact lt_irrefl 0 hd
  have hwSymm : wOne.IsSymm := Matrix.IsSymm.ext fun _ _ ↦ rfl
  have herase0 : (Finset.univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have hsub1 : (WithLp.toLp 2 ![0, 0, 1] - WithLp.toLp 2 ![3, 0, 1] : Vec3) 1 = 0 := by simp
  have hsub2 : (WithLp.toLp 2 ![0, 0, 1] - WithLp.toLp 2 ![3, 4, 1] : Vec3) 1 = -4 := by simp
  have helec_pos : 0 < electrostaticAtomForce wOne wOne q rPos0 0 1 := by
    have hq0 : q 0 = -1 := rfl; have hq2 : q 2 = 1 := rfl
    rw [hrPos0_eq, electrostaticAtomForce_def, herase0,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hr0, hr1, hr2, hd01, hd02,
      hsub1, hsub2, mul_zero, zero_add, wOne, hq0, hq2]
    have hval : 2 * 1 / (4 * Real.pi * 1) * (-1 * 1 / (5 : ℝ) ^ 3) * -4 =
        2 / (125 * Real.pi) := by have := Real.pi_pos.ne'; field_simp; ring
    rw [hval]; have := Real.pi_pos; positivity
  have hvdw_pos : 0 < vdwAtomForce wOne wOne R rPos0 0 1 := by
    rw [hrPos0_eq, vdwAtomForce_def, herase0, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hr0, hr1, hr2, hd01, hd02,
      hsub1, hsub2, mul_zero, zero_add, wOne, R, Matrix.cons_val_zero, Matrix.cons_val_two,
      Matrix.cons_val_one]; norm_num
  have helec_ne : electrostaticAtomForce wOne wOne q rPos0 0 ≠ 0 :=
    fun h0 ↦ ne_of_gt helec_pos (by simpa using congrArg (fun v : Vec3 ↦ v 1) h0)
  have hvdw_ne : vdwAtomForce wOne wOne R rPos0 0 ≠ 0 :=
    fun h0 ↦ ne_of_gt hvdw_pos (by simpa using congrArg (fun v : Vec3 ↦ v 1) h0)
  have hJ_orth : ∀ θ : Conformation 2, (J θ)ᵀ * J θ = 1 := fun θ ↦ by
    ext a b
    simp only [Matrix.mul_apply, J, Matrix.of_apply, Matrix.one_apply]
    fin_cases a <;> fin_cases b <;> simp
  have htau0_pos : 0 < kcmTorque J F 0 0 := by
    rw [kcmTorque_def]
    have hJsum : ((J 0)ᵀ.toEuclideanLin (F 0)) 0 = F 0 1 := by
      simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, J]
    have hF01 : F 0 1 = fTot 0 0 1 := by simp [F]
    rw [hJsum, hF01]; simp only [fTot, PiLp.add_apply, ← hrPos0_eq]; linarith
  have htau_ne : kcmTorque J F 0 ≠ 0 :=
    fun h0 ↦ ne_of_gt htau0_pos (by simpa using congrArg (fun v : Conformation 2 ↦ v 0) h0)
  have hQ_pd : Q.PosDef := posDef_smul_one (by positivity)
  have hlu : ∀ i : Fin (2 * 2), (-c) i ≤ c i := fun _ ↦ by norm_num [c]
  have hc_nonneg : ∀ i : Fin (2 * 2), 0 ≤ c i := fun _ ↦ by norm_num [c]
  exact ⟨norm_witnessU0, hu0_orth, hb0_ne, hb0_noncol,
    cumulativeRotation_mem_specialOrthogonalGroup norm_witnessU0, hdist_pos,
    fun _ _ ↦ ⟨zero_lt_one, zero_lt_one⟩, fun i ↦ by fin_cases i <;> norm_num [R],
    ⟨by norm_num [q], by norm_num [q]⟩,
    fun i ↦ ⟨hasGradientAt_cartesianElectrostaticPotential hwSymm hwSymm q (hcol i),
      hasGradientAt_cartesianVdwPotential hwSymm hwSymm R (hcol i)⟩,
    helec_ne, hvdw_ne, hJ_orth, htau_ne, maxNorm_kcmRefField J F htau_ne, hQ_pd,
    Optimization.existsUnique_isBoxQPMinimizer hlu hQ_pd g,
    Optimization.boxQPMinimizer_mem_boxSet hlu hQ_pd g,
    fun _ hκ gradG ↦ abs_entropyRate_boxQPMinimizer_le J F hκ hc_nonneg hQ_pd gradG 0 g⟩

end ChainWitness

end Papers.arxiv_2104_13147
