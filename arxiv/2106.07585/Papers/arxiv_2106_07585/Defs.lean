module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmina Djordjevic, Sanja Konjik, Darko
   Mitrović, Andrej Novak, "Global Controllability for Quasilinear Non-negative Definite System
   of ODEs and SDEs", arXiv:2106.07585 (v1), https://arxiv.org/abs/2106.07585. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Quasilinear Deterministic and Stochastic Control Systems

This module formalizes the deterministic and stochastic quasilinear control problems, standing
hypotheses `(i)`, `(ii)`, `(iii)`, `(iii)'`, controllability Gramians, and Kalman rank condition
from Djordjevic, Konjik, Mitrović, and Novak, *Global Controllability for Quasilinear Non-negative
Definite System of ODEs and SDEs* (`arXiv:2106.07585v1`).

## Main declarations

* `IsDetOdeSolution`, `IsDetLinearOdeSolution`, `IsDetExactlyControllable`: deterministic
  quasilinear and frozen-linear ODE control systems and exact controllability.
* `DetConditionI`, `DetConditionII`, `detGramian`, `detGramianLiteral`, `detGramianTrue`,
  `DetConditionIIIPrime`, `DetConditionIIIPrimeLiteral`, `DetConditionIIIPrimeCorrected`:
  deterministic standing conditions and controllability Gramians.
* `weightGramian`, `porousGramian`, `perturbedPorousGramian`, `ConditionKalmanRank`: weighted
  linear Gramian, porous-medium Gramian, perturbed Gramian, and Kalman rank condition.
* `IsL2ContinuousProcess`, `IsL2SpaceTimeAdapted`, `IsL2SpaceTimeMatrixAdapted`,
  `IsStochSdeSolution`, `IsStochLinearSdeSolution`, `IsStochControllableInAverage`,
  `StochConditionI`, `StochConditionII`, `stochGramian`, `StochConditionIII`: stochastic
  averaged-control spaces, SDE solutions, and standing conditions.

## Source correspondence

* `JOTA-Rev-Arxiv.tex`:
  - System (5), spaces $L^2_{\mathbf P}(\Omega; C([0,T]))$ and
    $L^2_{\mathbf P}(\Omega; L^2([0,T]))$
  - Definition 2.1: `IsDetExactlyControllable`
  - Definition 2.2: `IsStochControllableInAverage`
  - Assumptions `(i)`, `(ii)`, `(iii)`, `(iii)'`, (7), (8)
  - Porous-medium system (9), (10), (11), (14)
  - Deterministic system (16)–(18) and linearized system (19)
  - Stochastic systems (31)–(32) and (33)–(34)
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped Matrix NNReal ENNReal

namespace Papers.arxiv_2106_07585

section Deterministic

/-- A `C^1 × C` solution `(y, u)` to the deterministic quasilinear control ODE
`y'(t) = -A(t, y(t)) y(t) + B(t, y(t)) u(t)` on `[0, T]`. -/
def IsDetOdeSolution (d n : ℕ) (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin d)) (u : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContinuousOn u (Set.Icc 0 T) ∧
    ContDiffOn ℝ 1 y (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt y
        (WithLp.toLp 2 (-(A t (y t)) *ᵥ (y t).ofLp + B t (y t) *ᵥ (u t).ofLp))
        (Set.Icc 0 T) t

/-- Definitional unfolding of `IsDetOdeSolution`. -/
theorem isDetOdeSolution_def (d n : ℕ) (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin d)) (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsDetOdeSolution d n T A B y u =
      (ContinuousOn u (Set.Icc 0 T) ∧
        ContDiffOn ℝ 1 y (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt y
            (WithLp.toLp 2 (-(A t (y t)) *ᵥ (y t).ofLp + B t (y t) *ᵥ (u t).ofLp))
            (Set.Icc 0 T) t) := by rfl

/-- Characterization of `IsDetOdeSolution`. -/
@[simp, grind =]
theorem isDetOdeSolution_iff (d n : ℕ) (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin d)) (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsDetOdeSolution d n T A B y u ↔
      ContinuousOn u (Set.Icc 0 T) ∧
        ContDiffOn ℝ 1 y (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt y
            (WithLp.toLp 2 (-(A t (y t)) *ᵥ (y t).ofLp + B t (y t) *ᵥ (u t).ofLp))
            (Set.Icc 0 T) t := by exact Iff.rfl

/-- A `C^1 × C` solution `(y, u)` to the frozen-coefficient linearized ODE
`y'(t) = -A(t, v(t)) y(t) + B(t, v(t)) u(t)` on `[0, T]` along a curve `v`. -/
def IsDetLinearOdeSolution (d n : ℕ) (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (v y : ℝ → EuclideanSpace ℝ (Fin d)) (u : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsDetOdeSolution d n T (fun t _ ↦ A t (v t)) (fun t _ ↦ B t (v t)) y u

/-- Definitional unfolding of `IsDetLinearOdeSolution`. -/
theorem isDetLinearOdeSolution_def (d n : ℕ) (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (v y : ℝ → EuclideanSpace ℝ (Fin d)) (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsDetLinearOdeSolution d n T A B v y u =
      IsDetOdeSolution d n T (fun t _ ↦ A t (v t)) (fun t _ ↦ B t (v t)) y u := by rfl

/-- Characterization of `IsDetLinearOdeSolution`. -/
@[simp, grind =]
theorem isDetLinearOdeSolution_iff (d n : ℕ) (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (v y : ℝ → EuclideanSpace ℝ (Fin d)) (u : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsDetLinearOdeSolution d n T A B v y u ↔
      IsDetOdeSolution d n T (fun t _ ↦ A t (v t)) (fun t _ ↦ B t (v t)) y u := by
  exact Iff.rfl

/-- Exact controllability: every pair of endpoint states `(y₀, yT)` is joined on `[0, T]` by
some `C^1 × C` solution `(y, u)` of the deterministic quasilinear ODE. -/
def IsDetExactlyControllable (d n : ℕ) (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ) : Prop :=
  ∀ y₀ yT : EuclideanSpace ℝ (Fin d),
    ∃ y u, IsDetOdeSolution d n T A B y u ∧ y 0 = y₀ ∧ y T = yT

/-- Definitional characterization of `IsDetExactlyControllable`. -/
@[simp, grind =]
theorem isDetExactlyControllable_iff (d n : ℕ) (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ) :
    IsDetExactlyControllable d n T A B ↔
      ∀ y₀ yT : EuclideanSpace ℝ (Fin d),
        ∃ y u, IsDetOdeSolution d n T A B y u ∧ y 0 = y₀ ∧ y T = yT := by exact Iff.rfl

/-- Deterministic Condition `(i)`: `A` is entrywise `C^∞`, symmetric, and positive semidefinite
everywhere. -/
def DetConditionI (d : ℕ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ A p.1 p.2 i j)) ∧
    (∀ t y, (A t y).IsSymm) ∧
    (∀ t y, (A t y).PosSemidef)

/-- Characterization of `DetConditionI`. -/
@[simp, grind =]
theorem detConditionI_iff (d : ℕ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    DetConditionI d A ↔
      (∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ A p.1 p.2 i j)) ∧
        (∀ t y, (A t y).IsSymm) ∧
        (∀ t y, (A t y).PosSemidef) := by exact Iff.rfl

/-- Deterministic Condition `(ii)`: `B` is entrywise `C^∞` and uniformly `L^∞`-bounded. -/
def DetConditionII (d n : ℕ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ) : Prop :=
  (∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ B p.1 p.2 i j)) ∧
    ∃ C : ℝ, ∀ t y i j, |B t y i j| ≤ C

/-- Characterization of `DetConditionII`. -/
@[simp, grind =]
theorem detConditionII_iff (d n : ℕ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ) :
    DetConditionII d n B ↔
      (∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ B p.1 p.2 i j)) ∧
        ∃ C : ℝ, ∀ t y i j, |B t y i j| ≤ C := by exact Iff.rfl

/-- Weighted Gramian `∫_0^T exp(φ(t) A) B B^T (exp(φ(t) A) B)^T dt` for a constant pair
`(A, B)` and scalar weight `φ`. -/
def weightGramian (d k : ℕ) (T : ℝ) (φ : ℝ → ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ∫ t in (0 : ℝ)..T,
      ((NormedSpace.exp (φ t • A) * B) * (NormedSpace.exp (φ t • A) * B)ᵀ) i j

/-- Definitional formula for `weightGramian`. -/
theorem weightGramian_def (d k : ℕ) (T : ℝ) (φ : ℝ → ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ) :
    weightGramian d k T φ A B =
      Matrix.of fun i j ↦
        ∫ t in (0 : ℝ)..T,
          ((NormedSpace.exp (φ t • A) * B) * (NormedSpace.exp (φ t • A) * B)ᵀ) i j := by rfl

/-- Entrywise evaluation of `weightGramian`. -/
@[simp, grind =]
theorem weightGramian_apply (d k : ℕ) (T : ℝ) (φ : ℝ → ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ) (i j : Fin d) :
    weightGramian d k T φ A B i j =
      ∫ t in (0 : ℝ)..T,
        ((NormedSpace.exp (φ t • A) * B) * (NormedSpace.exp (φ t • A) * B)ᵀ) i j := by rfl

/-- Integrand of the deterministic Gramian with inner integral `∫_0^t -A(s, v(s)) ds`. -/
def detGramianIntegrand (d n : ℕ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let E := NormedSpace.exp (Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..t, -(A s (v s) i j))
  (E * B t (v t)) * (E * B t (v t))ᵀ

/-- Entrywise evaluation of `detGramianIntegrand`. -/
@[simp, grind =]
theorem detGramianIntegrand_apply (d n : ℕ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (i j : Fin d) :
    detGramianIntegrand d n A B v t i j =
      let E := NormedSpace.exp (Matrix.of fun r c ↦ ∫ s in (0 : ℝ)..t, -(A s (v s) r c))
      ((E * B t (v t)) * (E * B t (v t))ᵀ) i j := by rfl

/-- Deterministic controllability Gramian `(iii)'` with inner integral `∫_0^t -A(s, v(s)) ds`. -/
def detGramian (d n : ℕ) (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..T, detGramianIntegrand d n A B v t i j

/-- Entrywise evaluation of `detGramian`. -/
@[simp, grind =]
theorem detGramian_apply (d n : ℕ) (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    detGramian d n T A B v i j =
      ∫ t in (0 : ℝ)..T, detGramianIntegrand d n A B v t i j := by rfl

/-- Integrand of the literal-text deterministic Gramian with `∫_0^t -A(t, v(t)) dt'`. -/
def detGramianLiteralIntegrand (d n : ℕ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let E := NormedSpace.exp ((-t) • A t (v t))
  (E * B t (v t)) * (E * B t (v t))ᵀ

/-- Entrywise evaluation of `detGramianLiteralIntegrand`. -/
@[simp, grind =]
theorem detGramianLiteralIntegrand_apply (d n : ℕ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (i j : Fin d) :
    detGramianLiteralIntegrand d n A B v t i j =
      let E := NormedSpace.exp ((-t) • A t (v t))
      ((E * B t (v t)) * (E * B t (v t))ᵀ) i j := by rfl

/-- Literal-text deterministic controllability Gramian using `(-t) • A(t, v(t))`. -/
def detGramianLiteral (d n : ℕ) (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..T, detGramianLiteralIntegrand d n A B v t i j

/-- Entrywise evaluation of `detGramianLiteral`. -/
@[simp, grind =]
theorem detGramianLiteral_apply (d n : ℕ) (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    detGramianLiteral d n T A B v i j =
      ∫ t in (0 : ℝ)..T, detGramianLiteralIntegrand d n A B v t i j := by rfl

/-- Sign-corrected linear Gramian integrand using `+∫_0^t A(s, v(s)) ds`. -/
def detGramianTrueIntegrand (d n : ℕ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let E := NormedSpace.exp (Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..t, A s (v s) i j)
  (E * B t (v t)) * (E * B t (v t))ᵀ

/-- Entrywise evaluation of `detGramianTrueIntegrand`. -/
@[simp, grind =]
theorem detGramianTrueIntegrand_apply (d n : ℕ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) (i j : Fin d) :
    detGramianTrueIntegrand d n A B v t i j =
      let E := NormedSpace.exp (Matrix.of fun r c ↦ ∫ s in (0 : ℝ)..t, A s (v s) r c)
      ((E * B t (v t)) * (E * B t (v t))ᵀ) i j := by rfl

/-- Sign-corrected deterministic linear Gramian `∫_0^T exp(∫_0^t A) B B^T exp(∫_0^t A)^T dt`. -/
def detGramianTrue (d n : ℕ) (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ t in (0 : ℝ)..T, detGramianTrueIntegrand d n A B v t i j

/-- Entrywise evaluation of `detGramianTrue`. -/
@[simp, grind =]
theorem detGramianTrue_apply (d n : ℕ) (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    detGramianTrue d n T A B v i j =
      ∫ t in (0 : ℝ)..T, detGramianTrueIntegrand d n A B v t i j := by rfl

/-- Deterministic Condition `(iii)'`: `detGramian` is invertible for every continuous curve `v`
on `[0, T]`. -/
def DetConditionIIIPrime (d n : ℕ) (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ) : Prop :=
  ∀ v : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn v (Set.Icc 0 T) →
    IsUnit (detGramian d n T A B v)

/-- Characterization of `DetConditionIIIPrime`. -/
@[simp, grind =]
theorem detConditionIIIPrime_iff (d n : ℕ) (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ) :
    DetConditionIIIPrime d n T A B ↔
      ∀ v : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn v (Set.Icc 0 T) →
        IsUnit (detGramian d n T A B v) := by exact Iff.rfl

/-- Literal-integrand deterministic Condition `(iii)'`. -/
def DetConditionIIIPrimeLiteral (d n : ℕ) (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ) : Prop :=
  ∀ v : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn v (Set.Icc 0 T) →
    IsUnit (detGramianLiteral d n T A B v)

/-- Characterization of `DetConditionIIIPrimeLiteral`. -/
@[simp, grind =]
theorem detConditionIIIPrimeLiteral_iff (d n : ℕ) (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ) :
    DetConditionIIIPrimeLiteral d n T A B ↔
      ∀ v : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn v (Set.Icc 0 T) →
        IsUnit (detGramianLiteral d n T A B v) := by exact Iff.rfl

/-- Sign-corrected deterministic linear Gramian invertibility condition. -/
def DetConditionIIIPrimeCorrected (d n : ℕ) (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ) : Prop :=
  ∀ v : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn v (Set.Icc 0 T) →
    IsUnit (detGramianTrue d n T A B v)

/-- Characterization of `DetConditionIIIPrimeCorrected`. -/
@[simp, grind =]
theorem detConditionIIIPrimeCorrected_iff (d n : ℕ) (T : ℝ)
    (A : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ) :
    DetConditionIIIPrimeCorrected d n T A B ↔
      ∀ v : ℝ → EuclideanSpace ℝ (Fin d), ContinuousOn v (Set.Icc 0 T) →
        IsUnit (detGramianTrue d n T A B v) := by exact Iff.rfl

/-- Porous-medium controllability Gramian for constant `(A, B)` and exponent `m`. -/
def porousGramian (d k : ℕ) (T m : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  detGramian d k T (fun _ y ↦ ‖y‖ ^ m • A) (fun _ _ ↦ B) v

/-- Definitional unfolding of `porousGramian`. -/
theorem porousGramian_def (d k : ℕ) (T m : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) :
    porousGramian d k T m A B v =
      detGramian d k T (fun _ y ↦ ‖y‖ ^ m • A) (fun _ _ ↦ B) v := by rfl

/-- Entrywise evaluation of `porousGramian`. -/
@[simp, grind =]
theorem porousGramian_apply (d k : ℕ) (T m : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    porousGramian d k T m A B v i j =
      detGramian d k T (fun _ y ↦ ‖y‖ ^ m • A) (fun _ _ ↦ B) v i j := by rfl

/-- Perturbed porous-medium Gramian `G_ε(0, T)` with perturbation parameter `ε > 0`. -/
def perturbedPorousGramian (d k : ℕ) (T m ε : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  weightGramian d k T (fun t ↦ -(∫ s in (0 : ℝ)..t, (‖v s‖ ^ m + ε))) A B

/-- Definitional unfolding of `perturbedPorousGramian`. -/
theorem perturbedPorousGramian_def (d k : ℕ) (T m ε : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) :
    perturbedPorousGramian d k T m ε A B v =
      weightGramian d k T (fun t ↦ -(∫ s in (0 : ℝ)..t, (‖v s‖ ^ m + ε))) A B := by rfl

/-- Entrywise evaluation of `perturbedPorousGramian`. -/
@[simp, grind =]
theorem perturbedPorousGramian_apply (d k : ℕ) (T m ε : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    perturbedPorousGramian d k T m ε A B v i j =
      weightGramian d k T (fun t ↦ -(∫ s in (0 : ℝ)..t, (‖v s‖ ^ m + ε))) A B i j := by rfl

/-- Kalman controllability rank condition: `rank [B | A B | … | A^(d-1) B] = d`. -/
def ConditionKalmanRank (d k : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ) : Prop :=
  Matrix.controllabilityRank A B = d

/-- Characterization of `ConditionKalmanRank`. -/
@[simp, grind =]
theorem conditionKalmanRank_iff (d k : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ) :
    ConditionKalmanRank d k A B ↔ Matrix.controllabilityRank A B = d := by exact Iff.rfl

end Deterministic

section Stochastic

/-- Process space `L^2(Ω; C([0, T]); H)`: everywhere continuous paths with `L^2(P)`-integrable
supremum norm on `[0, T]`. -/
def IsL2ContinuousProcess {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    (P : Measure Ω) (T : ℝ≥0) (y : ℝ≥0 → Ω → H) : Prop :=
  (∀ ω, Continuous (fun t ↦ y t ω)) ∧
    MemLp (fun ω ↦ sSup ((fun t ↦ ‖y t ω‖) '' Set.Icc (0 : ℝ≥0) T)) 2 P

/-- Characterization of `IsL2ContinuousProcess`. -/
@[simp, grind =]
theorem isL2ContinuousProcess_iff {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    (P : Measure Ω) (T : ℝ≥0) (y : ℝ≥0 → Ω → H) :
    IsL2ContinuousProcess P T y ↔
      (∀ ω, Continuous (fun t ↦ y t ω)) ∧
        MemLp (fun ω ↦ sSup ((fun t ↦ ‖y t ω‖) '' Set.Icc (0 : ℝ≥0) T)) 2 P := by exact Iff.rfl

/-- Space `L^2(Ω; L^2([0, T]); H)` of strongly predictable vector processes square-integrable
on `(timeMeasure T).prod P`. -/
def IsL2SpaceTimeAdapted {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (P : Measure Ω) (T : ℝ≥0)
    (z : ℝ≥0 → Ω → H) : Prop :=
  IsStronglyPredictable ℱ z ∧ MemLp (Function.uncurry z) 2 ((timeMeasure T).prod P)

/-- Characterization of `IsL2SpaceTimeAdapted`. -/
@[simp, grind =]
theorem isL2SpaceTimeAdapted_iff {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (P : Measure Ω) (T : ℝ≥0)
    (z : ℝ≥0 → Ω → H) :
    IsL2SpaceTimeAdapted ℱ P T z ↔
      IsStronglyPredictable ℱ z ∧
        MemLp (Function.uncurry z) 2 ((timeMeasure T).prod P) := by exact Iff.rfl

/-- Matrix-valued space `L^2(Ω; L^2([0, T]); R^{d × n})` defined entrywise without norm
choice ambiguity. -/
def IsL2SpaceTimeMatrixAdapted {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (P : Measure Ω) (T : ℝ≥0)
    (Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin n) ℝ) : Prop :=
  (∀ i j, IsStronglyPredictable ℱ (fun t ω ↦ Z t ω i j)) ∧
    ∀ i j, MemLp (Function.uncurry (fun t ω ↦ Z t ω i j)) 2 ((timeMeasure T).prod P)

/-- Characterization of `IsL2SpaceTimeMatrixAdapted`. -/
@[simp, grind =]
theorem isL2SpaceTimeMatrixAdapted_iff {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (P : Measure Ω) (T : ℝ≥0)
    (Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin n) ℝ) :
    IsL2SpaceTimeMatrixAdapted ℱ P T Z ↔
      (∀ i j, IsStronglyPredictable ℱ (fun t ω ↦ Z t ω i j)) ∧
        ∀ i j, MemLp (Function.uncurry (fun t ω ↦ Z t ω i j)) 2 ((timeMeasure T).prod P) := by
  exact Iff.rfl

/-- Adapted `L^2` Itô solution `(y, u, Z)` on `[0, T]` to the quasilinear control SDE
`dy = (-A(ω, t, y) y + B(ω, t, y) u) dt + Z dW` with initial datum `y(0) = y₀` a.s. -/
def IsStochSdeSolution {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {d n : ℕ}
    {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin n, IsFilteredPreBrownianReal ℱ (W k) P) (T : ℝ≥0)
    (A : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (y₀ : Ω → EuclideanSpace ℝ (Fin d))
    (y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin n) ℝ) : Prop :=
  IsL2ContinuousProcess P T y ∧
    StronglyAdapted ℱ y ∧
    IsL2SpaceTimeAdapted ℱ P T u ∧
    IsL2SpaceTimeMatrixAdapted ℱ P T Z ∧
    y 0 =ᵐ[P] y₀ ∧
    ∀ t ≤ T, ∀ i : Fin d,
      (fun ω ↦ (y t ω).ofLp i) =ᵐ[P] fun ω ↦
        (y₀ ω).ofLp i +
          (∫ s in Set.Ioc 0 t,
            (-(A ω (s : ℝ) (y s ω) *ᵥ (y s ω).ofLp) i +
              (B ω (s : ℝ) (y s ω) *ᵥ (u s ω).ofLp) i) ∂nnvolume) +
          ∑ k : Fin n, (hW k).itoIntegral (fun s ω ↦ if s ≤ T then Z s ω i k else 0) t ω

/-- Characterization of `IsStochSdeSolution`. -/
@[simp, grind =]
theorem isStochSdeSolution_iff {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {d n : ℕ}
    {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin n, IsFilteredPreBrownianReal ℱ (W k) P) (T : ℝ≥0)
    (A : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (y₀ : Ω → EuclideanSpace ℝ (Fin d))
    (y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin n) ℝ) :
    IsStochSdeSolution hW T A B y₀ y u Z ↔
      IsL2ContinuousProcess P T y ∧
        StronglyAdapted ℱ y ∧
        IsL2SpaceTimeAdapted ℱ P T u ∧
        IsL2SpaceTimeMatrixAdapted ℱ P T Z ∧
        y 0 =ᵐ[P] y₀ ∧
        ∀ t ≤ T, ∀ i : Fin d,
          (fun ω ↦ (y t ω).ofLp i) =ᵐ[P] fun ω ↦
            (y₀ ω).ofLp i +
              (∫ s in Set.Ioc 0 t,
                (-(A ω (s : ℝ) (y s ω) *ᵥ (y s ω).ofLp) i +
                  (B ω (s : ℝ) (y s ω) *ᵥ (u s ω).ofLp) i) ∂nnvolume) +
              ∑ k : Fin n,
                (hW k).itoIntegral (fun s ω ↦ if s ≤ T then Z s ω i k else 0) t ω := by
  exact Iff.rfl

/-- Frozen-coefficient linearized stochastic control SDE along a process `v`. -/
def IsStochLinearSdeSolution {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {d n : ℕ}
    {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin n, IsFilteredPreBrownianReal ℱ (W k) P) (T : ℝ≥0)
    (A : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (y₀ : Ω → EuclideanSpace ℝ (Fin d))
    (y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin n) ℝ) : Prop :=
  IsStochSdeSolution hW T (fun ω s _ ↦ A ω s (v s.toNNReal ω))
    (fun ω s _ ↦ B ω s (v s.toNNReal ω)) y₀ y u Z

/-- Characterization of `IsStochLinearSdeSolution`. -/
@[simp, grind =]
theorem isStochLinearSdeSolution_iff {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {d n : ℕ}
    {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin n, IsFilteredPreBrownianReal ℱ (W k) P) (T : ℝ≥0)
    (A : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (y₀ : Ω → EuclideanSpace ℝ (Fin d))
    (y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (u : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin n) ℝ) :
    IsStochLinearSdeSolution hW T A B v y₀ y u Z ↔
      IsStochSdeSolution hW T (fun ω s _ ↦ A ω s (v s.toNNReal ω))
        (fun ω s _ ↦ B ω s (v s.toNNReal ω)) y₀ y u Z := by exact Iff.rfl

/-- Averaged controllability: for every deterministic target `yT`, there exists an adapted `L^2`
triple `(y, u, Z)` solving the quasilinear SDE with `y(0) = y₀` a.s. and `E[y(T)] = yT`. -/
def IsStochControllableInAverage {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {d n : ℕ}
    {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin n, IsFilteredPreBrownianReal ℱ (W k) P) (T : ℝ≥0)
    (A : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (y₀ : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ yT : EuclideanSpace ℝ (Fin d),
    ∃ y u Z, IsStochSdeSolution hW T A B y₀ y u Z ∧ (∫ ω, y T ω ∂P) = yT

/-- Characterization of `IsStochControllableInAverage`. -/
@[simp, grind =]
theorem isStochControllableInAverage_iff {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {d n : ℕ}
    {W : Fin n → ℝ≥0 → Ω → ℝ}
    (hW : ∀ k : Fin n, IsFilteredPreBrownianReal ℱ (W k) P) (T : ℝ≥0)
    (A : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (y₀ : Ω → EuclideanSpace ℝ (Fin d)) :
    IsStochControllableInAverage hW T A B y₀ ↔
      ∀ yT : EuclideanSpace ℝ (Fin d),
        ∃ y u Z, IsStochSdeSolution hW T A B y₀ y u Z ∧ (∫ ω, y T ω ∂P) = yT := by exact Iff.rfl

/-- Stochastic Condition `(i)`: `A` is entrywise `C^∞` in `(t, y)` for each `ω`, symmetric,
positive semidefinite, and `ℱ t`-measurable for each `(t, y)`. -/
def StochConditionI {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (A : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ ω i j, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ A ω p.1 p.2 i j)) ∧
    (∀ ω t y, (A ω t y).IsSymm) ∧
    (∀ ω t y, (A ω t y).PosSemidef) ∧
    (∀ (t : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)),
      StronglyMeasurable[ℱ t] (fun ω ↦ A ω (t : ℝ) y))

/-- Characterization of `StochConditionI`. -/
@[simp, grind =]
theorem stochConditionI_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (A : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    StochConditionI ℱ A ↔
      (∀ ω i j, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ A ω p.1 p.2 i j)) ∧
        (∀ ω t y, (A ω t y).IsSymm) ∧
        (∀ ω t y, (A ω t y).PosSemidef) ∧
        (∀ (t : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)),
          StronglyMeasurable[ℱ t] (fun ω ↦ A ω (t : ℝ) y)) := by exact Iff.rfl

/-- Stochastic Condition `(ii)`: `B` is entrywise `C^∞` in `(t, y)`, uniformly `L^∞`-bounded
in `(ω, t, y)`, and `ℱ t`-measurable for each `(t, y)`. -/
def StochConditionII {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (B : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ) : Prop :=
  (∀ ω i j, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ B ω p.1 p.2 i j)) ∧
    (∃ C : ℝ, ∀ ω t y i j, |B ω t y i j| ≤ C) ∧
    (∀ (t : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)),
      StronglyMeasurable[ℱ t] (fun ω ↦ B ω (t : ℝ) y))

/-- Characterization of `StochConditionII`. -/
@[simp, grind =]
theorem stochConditionII_iff {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›)
    (B : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ) :
    StochConditionII ℱ B ↔
      (∀ ω i j, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ B ω p.1 p.2 i j)) ∧
        (∃ C : ℝ, ∀ ω t y i j, |B ω t y i j| ≤ C) ∧
        (∀ (t : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)),
          StronglyMeasurable[ℱ t] (fun ω ↦ B ω (t : ℝ) y)) := by exact Iff.rfl

/-- Samplewise integrand inside the stochastic Gramian evaluated at process `v`. -/
def stochGramianIntegrand {Ω : Type*} {d n : ℕ}
    (A : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  detGramianIntegrand d n (fun s y ↦ A ω s y) (fun s y ↦ B ω s y)
    (fun s ↦ v s.toNNReal ω) t

/-- Entrywise evaluation of `stochGramianIntegrand`. -/
@[simp, grind =]
theorem stochGramianIntegrand_apply {Ω : Type*} {d n : ℕ}
    (A : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (t : ℝ) (i j : Fin d) :
    stochGramianIntegrand A B v ω t i j =
      detGramianIntegrand d n (fun s y ↦ A ω s y) (fun s y ↦ B ω s y)
        (fun s ↦ v s.toNNReal ω) t i j := by rfl

/-- Stochastic controllability Gramian `G_c(0, T)` in Condition `(iii)`. -/
def stochGramian {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    (P : Measure Ω) (T : ℝ≥0)
    (A : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    ∫ ω, (∫ t in (0 : ℝ)..(T : ℝ), stochGramianIntegrand A B v ω t i j) ∂P

/-- Entrywise evaluation of `stochGramian`. -/
@[simp, grind =]
theorem stochGramian_apply {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    (P : Measure Ω) (T : ℝ≥0)
    (A : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ)
    (v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    stochGramian P T A B v i j =
      ∫ ω, (∫ t in (0 : ℝ)..(T : ℝ), stochGramianIntegrand A B v ω t i j) ∂P := by rfl

/-- Stochastic Condition `(iii)`: `stochGramian` is invertible for every `v ∈ L^2(Ω; C([0, T]))`.
-/
def StochConditionIII {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    (P : Measure Ω) (T : ℝ≥0)
    (A : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ) : Prop :=
  ∀ v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
    IsL2ContinuousProcess P T v → IsUnit (stochGramian P T A B v)

/-- Characterization of `StochConditionIII`. -/
@[simp, grind =]
theorem stochConditionIII_iff {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
    (P : Measure Ω) (T : ℝ≥0)
    (A : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (B : Ω → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin n) ℝ) :
    StochConditionIII P T A B ↔
      ∀ v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
        IsL2ContinuousProcess P T v → IsUnit (stochGramian P T A B v) := by exact Iff.rfl

end Stochastic

end Papers.arxiv_2106_07585
