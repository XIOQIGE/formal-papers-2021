module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruderman, "Convergent dynamics of
   optimal nonlinear damping control", arXiv:2106.00962 (v1), https://arxiv.org/abs/2106.00962.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Matrix.Basic

/-!
# Core Definitions for Convergent Dynamics of Optimal Nonlinear Damping (`arXiv:2106.00962v1`)

Thin definitions module introducing the core mathematical predicates, vector fields, Jacobians,
Lyapunov functions, and API lemmas for Michael Ruderman,
*"Convergent dynamics of optimal nonlinear damping control"* (`arXiv:2106.00962v1`), all scoped
inside `namespace Papers.arxiv_2106_00962`.

## Main declarations

* Section 2.1 (Equations (1)–(3), Definition 1, Remarks 1–2, Theorem 1):
  `IsNonautGlobalSolution`, `IsNonautForwardSolution`, `IsBoundedNonautGlobalSolution`,
  `IsGloballyAsymptoticallyStableNonautSolution`, `IsDemidovichLimitSolution`,
  `IsConvergentSystem`, `IsUniformlyConvergentSystem`,
  `IsGloballyExponentiallyStableNonautSolution`, `IsExponentiallyConvergentSystem`,
  `HasPairwiseExponentialContraction`, `demidovichMatrix`, `demidovichQuadraticForm`,
  `IsUniformlyNegDefDemidovich`.
* Section 2.2 (Equations (4)–(6), Remarks 3–4):
  `optimalNonlinearDampingAccel`, `optimalNonlinearDampingField`, `nonlinearDampingAttractorLocus`,
  `nonlinearDampingTerm`, `clampControl`, `saturatedNonlinearDampingField`.
* Section 3 (Equations (7)–(13), Remark 5):
  `trackingErrorPos`, `trackingErrorVel`, `trackingErrorState`, `regularizedDampingDenom`,
  `regularizedNonlinearDampingAccel`, `regularizedNonlinearDampingField`,
  `regularizedNonlinearDampingVecField`, `regularizedNonlinearDampingJacobian`,
  `regularizedDampingMatrixP`, `regularizedDampingDemidovichJ`, `regularizedDampingEnergy`,
  `regularizedDampingEnergyRate`.

## Source correspondence

* `Automatica2021_mr_v1.tex`, lines 134–438.

## Formalization notes

* `Real.sign` from `Mathlib.Basic.Real.Sign` is used directly for $\mathrm{sign}(\cdot)$.
* `IsNonautGlobalSolution` and `IsNonautForwardSolution` refine Mathlib's `IsIntegralCurve` and
  `IsIntegralCurveOn` (`Mathlib.Analysis.ODE.Basic`).
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2106_00962

/-! ### Section 2.1: Non-autonomous systems, Demidovich convergence, and Jacobian matrix -/

/-- A trajectory `x : ℝ → (Fin n → ℝ)` is a global solution on `(-∞, ∞)` of $\dot{x} = f(x, t)$
(Equation (1)) if `x` is a global integral curve of `fun t y ↦ f y t`. -/
def IsNonautGlobalSolution {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x : ℝ → (Fin n → ℝ)) : Prop :=
  IsIntegralCurve x (fun t y ↦ f y t)

/-- Definitional expansion of `IsNonautGlobalSolution`. -/
theorem IsNonautGlobalSolution_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x : ℝ → (Fin n → ℝ)) :
    IsNonautGlobalSolution f x = ∀ t : ℝ, HasDerivAt x (f (x t) t) t := rfl

/-- Characterization of `IsNonautGlobalSolution`. -/
@[simp, grind =]
theorem isNonautGlobalSolution_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {x : ℝ → (Fin n → ℝ)} :
    IsNonautGlobalSolution f x ↔ ∀ t : ℝ, HasDerivAt x (f (x t) t) t := Iff.rfl

/-- A trajectory `x : ℝ → (Fin n → ℝ)` is a forward solution on `[t₀, ∞)` of $\dot{x} = f(x, t)$
(Equation (1)) if `x` has time derivative `f (x t) t` at every `t ≥ t₀`. -/
def IsNonautForwardSolution {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (t₀ : ℝ) (x : ℝ → (Fin n → ℝ)) : Prop :=
  ∀ t ≥ t₀, HasDerivAt x (f (x t) t) t

/-- Definitional expansion of `IsNonautForwardSolution`. -/
theorem IsNonautForwardSolution_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (t₀ : ℝ) (x : ℝ → (Fin n → ℝ)) :
    IsNonautForwardSolution f t₀ x = ∀ t ≥ t₀, HasDerivAt x (f (x t) t) t := rfl

/-- Characterization of `IsNonautForwardSolution`. -/
@[simp, grind =]
theorem isNonautForwardSolution_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {t₀ : ℝ} {x : ℝ → (Fin n → ℝ)} :
    IsNonautForwardSolution f t₀ x ↔ ∀ t ≥ t₀, HasDerivAt x (f (x t) t) t := Iff.rfl

/-- A global trajectory `x_bar` is bounded on `(-∞, ∞)` (Definition 1 (i)). -/
def IsBoundedNonautGlobalSolution {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x_bar : ℝ → (Fin n → ℝ)) : Prop :=
  IsNonautGlobalSolution f x_bar ∧ ∃ M ≥ 0, ∀ t : ℝ, ‖x_bar t‖ ≤ M

/-- Definitional expansion of `IsBoundedNonautGlobalSolution`. -/
theorem IsBoundedNonautGlobalSolution_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x_bar : ℝ → (Fin n → ℝ)) :
    IsBoundedNonautGlobalSolution f x_bar =
      (IsNonautGlobalSolution f x_bar ∧ ∃ M ≥ 0, ∀ t : ℝ, ‖x_bar t‖ ≤ M) := rfl

/-- Characterization of `IsBoundedNonautGlobalSolution`. -/
@[simp, grind =]
theorem isBoundedNonautGlobalSolution_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {x_bar : ℝ → (Fin n → ℝ)} :
    IsBoundedNonautGlobalSolution f x_bar ↔
      IsNonautGlobalSolution f x_bar ∧ ∃ M ≥ 0, ∀ t : ℝ, ‖x_bar t‖ ≤ M := Iff.rfl

/-- Global asymptotic stability of a trajectory `x_bar` of $\dot{x} = f(x, t)$
(Definition 1 (ii)). -/
def IsGloballyAsymptoticallyStableNonautSolution {n : ℕ}
    (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x_bar : ℝ → (Fin n → ℝ)) : Prop :=
  (∀ ε > 0, ∃ δ > 0, ∀ (t₀ : ℝ) (x : ℝ → (Fin n → ℝ)),
    IsNonautForwardSolution f t₀ x → ‖x t₀ - x_bar t₀‖ < δ → ∀ t ≥ t₀, ‖x t - x_bar t‖ < ε) ∧
  (∀ (t₀ : ℝ) (x : ℝ → (Fin n → ℝ)),
    IsNonautForwardSolution f t₀ x → Tendsto (fun t ↦ x t - x_bar t) atTop (𝓝 0))

/-- Definitional expansion of `IsGloballyAsymptoticallyStableNonautSolution`. -/
theorem IsGloballyAsymptoticallyStableNonautSolution_def {n : ℕ}
    (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x_bar : ℝ → (Fin n → ℝ)) :
    IsGloballyAsymptoticallyStableNonautSolution f x_bar =
      ((∀ ε > 0, ∃ δ > 0, ∀ (t₀ : ℝ) (x : ℝ → (Fin n → ℝ)),
        IsNonautForwardSolution f t₀ x → ‖x t₀ - x_bar t₀‖ < δ →
          ∀ t ≥ t₀, ‖x t - x_bar t‖ < ε) ∧
      (∀ (t₀ : ℝ) (x : ℝ → (Fin n → ℝ)),
        IsNonautForwardSolution f t₀ x → Tendsto (fun t ↦ x t - x_bar t) atTop (𝓝 0))) := rfl

/-- Characterization of `IsGloballyAsymptoticallyStableNonautSolution`. -/
@[simp, grind =]
theorem isGloballyAsymptoticallyStableNonautSolution_iff {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {x_bar : ℝ → (Fin n → ℝ)} :
    IsGloballyAsymptoticallyStableNonautSolution f x_bar ↔
      (∀ ε > 0, ∃ δ > 0, ∀ (t₀ : ℝ) (x : ℝ → (Fin n → ℝ)),
        IsNonautForwardSolution f t₀ x → ‖x t₀ - x_bar t₀‖ < δ →
          ∀ t ≥ t₀, ‖x t - x_bar t‖ < ε) ∧
      (∀ (t₀ : ℝ) (x : ℝ → (Fin n → ℝ)),
        IsNonautForwardSolution f t₀ x → Tendsto (fun t ↦ x t - x_bar t) atTop (𝓝 0)) := Iff.rfl

/-- A Demidovich limit solution of $\dot{x} = f(x, t)$ (Definition 1):
a bounded global solution on `(-∞, ∞)` that is globally asymptotically stable. -/
def IsDemidovichLimitSolution {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x_bar : ℝ → (Fin n → ℝ)) : Prop :=
  IsBoundedNonautGlobalSolution f x_bar ∧ IsGloballyAsymptoticallyStableNonautSolution f x_bar

/-- Definitional expansion of `IsDemidovichLimitSolution`. -/
theorem IsDemidovichLimitSolution_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ))
    (x_bar : ℝ → (Fin n → ℝ)) :
    IsDemidovichLimitSolution f x_bar =
      (IsBoundedNonautGlobalSolution f x_bar ∧
        IsGloballyAsymptoticallyStableNonautSolution f x_bar) := rfl

/-- Characterization of `IsDemidovichLimitSolution`. -/
@[simp, grind =]
theorem isDemidovichLimitSolution_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)}
    {x_bar : ℝ → (Fin n → ℝ)} :
    IsDemidovichLimitSolution f x_bar ↔
      IsBoundedNonautGlobalSolution f x_bar ∧
        IsGloballyAsymptoticallyStableNonautSolution f x_bar := Iff.rfl

/-- Demidovich convergent system (Definition 1): existence of a bounded globally
asymptotically stable limit solution on `(-∞, ∞)`. -/
def IsConvergentSystem {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) : Prop :=
  ∃ x_bar : ℝ → (Fin n → ℝ), IsDemidovichLimitSolution f x_bar

/-- Definitional expansion of `IsConvergentSystem`. -/
theorem IsConvergentSystem_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) :
    IsConvergentSystem f = ∃ x_bar : ℝ → (Fin n → ℝ), IsDemidovichLimitSolution f x_bar := rfl

/-- Characterization of `IsConvergentSystem`. -/
@[simp, grind =]
theorem isConvergentSystem_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} :
    IsConvergentSystem f ↔ ∃ x_bar : ℝ → (Fin n → ℝ), IsDemidovichLimitSolution f x_bar := Iff.rfl

/-- Uniformly convergent system (Remark 1): existence of a Demidovich limit
solution that is the unique bounded global solution on `(-∞, ∞)`. -/
def IsUniformlyConvergentSystem {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) : Prop :=
  ∃ x_bar : ℝ → (Fin n → ℝ), IsDemidovichLimitSolution f x_bar ∧
    ∀ x_tilde : ℝ → (Fin n → ℝ), IsBoundedNonautGlobalSolution f x_tilde → x_tilde = x_bar

/-- Definitional expansion of `IsUniformlyConvergentSystem`. -/
theorem IsUniformlyConvergentSystem_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) :
    IsUniformlyConvergentSystem f =
      (∃ x_bar : ℝ → (Fin n → ℝ), IsDemidovichLimitSolution f x_bar ∧
        ∀ x_tilde : ℝ → (Fin n → ℝ), IsBoundedNonautGlobalSolution f x_tilde → x_tilde = x_bar) :=
  rfl

/-- Characterization of `IsUniformlyConvergentSystem`. -/
@[simp, grind =]
theorem isUniformlyConvergentSystem_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} :
    IsUniformlyConvergentSystem f ↔
      ∃ x_bar : ℝ → (Fin n → ℝ), IsDemidovichLimitSolution f x_bar ∧
        ∀ x_tilde : ℝ → (Fin n → ℝ), IsBoundedNonautGlobalSolution f x_tilde → x_tilde = x_bar :=
  Iff.rfl

/-- Global exponential stability of a global solution `x_bar` (Remark 2). -/
def IsGloballyExponentiallyStableNonautSolution {n : ℕ}
    (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x_bar : ℝ → (Fin n → ℝ)) : Prop :=
  IsNonautGlobalSolution f x_bar ∧
    ∃ α > 0, ∃ β > 0, ∀ (t₀ : ℝ) (x : ℝ → (Fin n → ℝ)),
      IsNonautForwardSolution f t₀ x →
        ∀ t ≥ t₀, ‖x t - x_bar t‖ ≤ α * Real.exp (-β * (t - t₀)) * ‖x t₀ - x_bar t₀‖

/-- Definitional expansion of `IsGloballyExponentiallyStableNonautSolution`. -/
theorem IsGloballyExponentiallyStableNonautSolution_def {n : ℕ}
    (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (x_bar : ℝ → (Fin n → ℝ)) :
    IsGloballyExponentiallyStableNonautSolution f x_bar =
      (IsNonautGlobalSolution f x_bar ∧
        ∃ α > 0, ∃ β > 0, ∀ (t₀ : ℝ) (x : ℝ → (Fin n → ℝ)),
          IsNonautForwardSolution f t₀ x →
            ∀ t ≥ t₀, ‖x t - x_bar t‖ ≤ α * Real.exp (-β * (t - t₀)) * ‖x t₀ - x_bar t₀‖) :=
  rfl

/-- Characterization of `IsGloballyExponentiallyStableNonautSolution`. -/
@[simp, grind =]
theorem isGloballyExponentiallyStableNonautSolution_iff {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {x_bar : ℝ → (Fin n → ℝ)} :
    IsGloballyExponentiallyStableNonautSolution f x_bar ↔
      IsNonautGlobalSolution f x_bar ∧
        ∃ α > 0, ∃ β > 0, ∀ (t₀ : ℝ) (x : ℝ → (Fin n → ℝ)),
          IsNonautForwardSolution f t₀ x →
            ∀ t ≥ t₀, ‖x t - x_bar t‖ ≤ α * Real.exp (-β * (t - t₀)) * ‖x t₀ - x_bar t₀‖ :=
  Iff.rfl

/-- Exponentially convergent system (Remark 2): uniformly convergent with a
globally exponentially stable Demidovich limit solution. -/
def IsExponentiallyConvergentSystem {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) : Prop :=
  IsUniformlyConvergentSystem f ∧
    ∃ x_bar : ℝ → (Fin n → ℝ),
      IsDemidovichLimitSolution f x_bar ∧ IsGloballyExponentiallyStableNonautSolution f x_bar

/-- Definitional expansion of `IsExponentiallyConvergentSystem`. -/
theorem IsExponentiallyConvergentSystem_def {n : ℕ} (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) :
    IsExponentiallyConvergentSystem f =
      (IsUniformlyConvergentSystem f ∧
        ∃ x_bar : ℝ → (Fin n → ℝ),
          IsDemidovichLimitSolution f x_bar ∧
            IsGloballyExponentiallyStableNonautSolution f x_bar) := rfl

/-- Characterization of `IsExponentiallyConvergentSystem`. -/
@[simp, grind =]
theorem isExponentiallyConvergentSystem_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} :
    IsExponentiallyConvergentSystem f ↔
      IsUniformlyConvergentSystem f ∧
        ∃ x_bar : ℝ → (Fin n → ℝ),
          IsDemidovichLimitSolution f x_bar ∧
            IsGloballyExponentiallyStableNonautSolution f x_bar := Iff.rfl

/-- Pairwise exponential contraction between all forward solutions of $\dot{x} = f(x, t)$
(Equation (3)). -/
def HasPairwiseExponentialContraction {n : ℕ}
    (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (α β : ℝ) : Prop :=
  0 < α ∧ 0 < β ∧
    ∀ (t₀ : ℝ) (x₁ x₂ : ℝ → (Fin n → ℝ)),
      IsNonautForwardSolution f t₀ x₁ → IsNonautForwardSolution f t₀ x₂ →
        ∀ t ≥ t₀, ‖x₁ t - x₂ t‖ ≤ α * Real.exp (-β * (t - t₀)) * ‖x₁ t₀ - x₂ t₀‖

/-- Definitional expansion of `HasPairwiseExponentialContraction`. -/
theorem HasPairwiseExponentialContraction_def {n : ℕ}
    (f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)) (α β : ℝ) :
    HasPairwiseExponentialContraction f α β =
      (0 < α ∧ 0 < β ∧
        ∀ (t₀ : ℝ) (x₁ x₂ : ℝ → (Fin n → ℝ)),
          IsNonautForwardSolution f t₀ x₁ → IsNonautForwardSolution f t₀ x₂ →
            ∀ t ≥ t₀, ‖x₁ t - x₂ t‖ ≤ α * Real.exp (-β * (t - t₀)) * ‖x₁ t₀ - x₂ t₀‖) := rfl

/-- Characterization of `HasPairwiseExponentialContraction`. -/
@[simp, grind =]
theorem hasPairwiseExponentialContraction_iff {n : ℕ}
    {f : (Fin n → ℝ) → ℝ → (Fin n → ℝ)} {α β : ℝ} :
    HasPairwiseExponentialContraction f α β ↔
      0 < α ∧ 0 < β ∧
        ∀ (t₀ : ℝ) (x₁ x₂ : ℝ → (Fin n → ℝ)),
          IsNonautForwardSolution f t₀ x₁ → IsNonautForwardSolution f t₀ x₂ →
            ∀ t ≥ t₀, ‖x₁ t - x₂ t‖ ≤ α * Real.exp (-β * (t - t₀)) * ‖x₁ t₀ - x₂ t₀‖ := Iff.rfl

/-- Demidovich's symmetrized Jacobian matrix $J(x, t) := \frac{1}{2}(P J_f + J_f^T P)$
(Equation (2)). -/
noncomputable def demidovichMatrix {n : ℕ} (P Jf : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (P * Jf + Jfᵀ * P)

/-- Definitional expansion of `demidovichMatrix`. -/
theorem demidovichMatrix_def {n : ℕ} (P Jf : Matrix (Fin n) (Fin n) ℝ) :
    demidovichMatrix P Jf = (1 / 2 : ℝ) • (P * Jf + Jfᵀ * P) := rfl

/-- Entrywise evaluation of `demidovichMatrix`. -/
@[simp, grind =]
theorem demidovichMatrix_apply {n : ℕ} (P Jf : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    demidovichMatrix P Jf i j = (1 / 2 : ℝ) * ((P * Jf) i j + (Jfᵀ * P) i j) := by
  rfl

/-- The quadratic Lyapunov form $v^T P v$ associated with `P : Matrix (Fin n) (Fin n) ℝ`. -/
def demidovichQuadraticForm {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  v ⬝ᵥ P *ᵥ v

/-- Definitional expansion of `demidovichQuadraticForm`. -/
theorem demidovichQuadraticForm_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    demidovichQuadraticForm P v = v ⬝ᵥ P *ᵥ v := rfl

/-- Pointwise evaluation of `demidovichQuadraticForm`. -/
@[simp, grind =]
theorem demidovichQuadraticForm_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    demidovichQuadraticForm P v = v ⬝ᵥ P *ᵥ v := rfl

/-- Uniform negative definiteness of Demidovich's matrix $J(x, t)$ in
$(x, t) \in \mathbb{R}^n \times \mathbb{R}$ (Theorem 1). -/
def IsUniformlyNegDefDemidovich {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (Jf : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ c > 0, ∀ (x : Fin n → ℝ) (t : ℝ) (v : Fin n → ℝ),
    v ⬝ᵥ demidovichMatrix P (Jf x t) *ᵥ v ≤ -c * ‖v‖ ^ 2

/-- Definitional expansion of `IsUniformlyNegDefDemidovich`. -/
theorem IsUniformlyNegDefDemidovich_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (Jf : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ) :
    IsUniformlyNegDefDemidovich P Jf =
      (∃ c > 0, ∀ (x : Fin n → ℝ) (t : ℝ) (v : Fin n → ℝ),
        v ⬝ᵥ demidovichMatrix P (Jf x t) *ᵥ v ≤ -c * ‖v‖ ^ 2) := rfl

/-- Characterization of `IsUniformlyNegDefDemidovich`. -/
@[simp, grind =]
theorem isUniformlyNegDefDemidovich_iff {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    {Jf : (Fin n → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ} :
    IsUniformlyNegDefDemidovich P Jf ↔
      ∃ c > 0, ∀ (x : Fin n → ℝ) (t : ℝ) (v : Fin n → ℝ),
        v ⬝ᵥ demidovichMatrix P (Jf x t) *ᵥ v ≤ -c * ‖v‖ ^ 2 := Iff.rfl

/-! ### Section 2.2: Unregularized optimal nonlinear damping control -/

/-- The unregularized optimal nonlinear damping acceleration
`-k * x₁ - x₂ ^ 2 * |x₁|⁻¹ * Real.sign x₂` (Equation (5)). -/
noncomputable def optimalNonlinearDampingAccel (k x₁ x₂ : ℝ) : ℝ :=
  -k * x₁ - x₂ ^ 2 * |x₁|⁻¹ * Real.sign x₂

/-- Definitional expansion of `optimalNonlinearDampingAccel`. -/
theorem optimalNonlinearDampingAccel_def (k x₁ x₂ : ℝ) :
    optimalNonlinearDampingAccel k x₁ x₂ = -k * x₁ - x₂ ^ 2 * |x₁|⁻¹ * Real.sign x₂ := rfl

/-- Evaluation of `optimalNonlinearDampingAccel`. -/
@[simp, grind =]
theorem optimalNonlinearDampingAccel_apply (k x₁ x₂ : ℝ) :
    optimalNonlinearDampingAccel k x₁ x₂ = -k * x₁ - x₂ ^ 2 * |x₁|⁻¹ * Real.sign x₂ := rfl

/-- The planar vector field `(x₂, -k * x₁ - x₂ ^ 2 * |x₁|⁻¹ * Real.sign x₂)`
(Equations (4)–(5)). -/
noncomputable def optimalNonlinearDampingField (k : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2, optimalNonlinearDampingAccel k x.1 x.2)

/-- Definitional expansion of `optimalNonlinearDampingField`. -/
theorem optimalNonlinearDampingField_def (k : ℝ) (x : ℝ × ℝ) :
    optimalNonlinearDampingField k x = (x.2, optimalNonlinearDampingAccel k x.1 x.2) := rfl

/-- First component of `optimalNonlinearDampingField`. -/
@[simp, grind =]
theorem optimalNonlinearDampingField_fst (k : ℝ) (x : ℝ × ℝ) :
    (optimalNonlinearDampingField k x).1 = x.2 := rfl

/-- Second component of `optimalNonlinearDampingField`. -/
@[simp, grind =]
theorem optimalNonlinearDampingField_snd (k : ℝ) (x : ℝ × ℝ) :
    (optimalNonlinearDampingField k x).2 = optimalNonlinearDampingAccel k x.1 x.2 := rfl

/-- The attractor and horizontal-tangent locus residual $x_2 + \sqrt{k}\, x_1$
(Equation (6)). -/
noncomputable def nonlinearDampingAttractorLocus (k x₁ x₂ : ℝ) : ℝ :=
  x₂ + Real.sqrt k * x₁

/-- Definitional expansion of `nonlinearDampingAttractorLocus`. -/
theorem nonlinearDampingAttractorLocus_def (k x₁ x₂ : ℝ) :
    nonlinearDampingAttractorLocus k x₁ x₂ = x₂ + Real.sqrt k * x₁ := rfl

/-- Evaluation of `nonlinearDampingAttractorLocus`. -/
@[simp, grind =]
theorem nonlinearDampingAttractorLocus_apply (k x₁ x₂ : ℝ) :
    nonlinearDampingAttractorLocus k x₁ x₂ = x₂ + Real.sqrt k * x₁ := rfl

/-- The gain-independent nonlinear damping term `-x₂ ^ 2 * |x₁|⁻¹ * Real.sign x₂`. -/
noncomputable def nonlinearDampingTerm (x₁ x₂ : ℝ) : ℝ :=
  -x₂ ^ 2 * |x₁|⁻¹ * Real.sign x₂

/-- Definitional expansion of `nonlinearDampingTerm`. -/
theorem nonlinearDampingTerm_def (x₁ x₂ : ℝ) :
    nonlinearDampingTerm x₁ x₂ = -x₂ ^ 2 * |x₁|⁻¹ * Real.sign x₂ := rfl

/-- Symmetric saturation clamping operator `max (-S) (min S u)` (Remark 4). -/
noncomputable def clampControl (S u : ℝ) : ℝ :=
  max (-S) (min S u)

/-- Definitional expansion of `clampControl`. -/
theorem clampControl_def (S u : ℝ) : clampControl S u = max (-S) (min S u) := rfl

/-- The saturated optimal nonlinear damping vector field (Remark 4). -/
noncomputable def saturatedNonlinearDampingField (k S : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.2, clampControl S (optimalNonlinearDampingAccel k x.1 x.2))

/-- Definitional expansion of `saturatedNonlinearDampingField`. -/
theorem saturatedNonlinearDampingField_def (k S : ℝ) (x : ℝ × ℝ) :
    saturatedNonlinearDampingField k S x =
      (x.2, clampControl S (optimalNonlinearDampingAccel k x.1 x.2)) := rfl

/-- First component of `saturatedNonlinearDampingField`. -/
@[simp, grind =]
theorem saturatedNonlinearDampingField_fst (k S : ℝ) (x : ℝ × ℝ) :
    (saturatedNonlinearDampingField k S x).1 = x.2 := rfl

/-- Second component of `saturatedNonlinearDampingField`. -/
@[simp, grind =]
theorem saturatedNonlinearDampingField_snd (k S : ℝ) (x : ℝ × ℝ) :
    (saturatedNonlinearDampingField k S x).2 =
      clampControl S (optimalNonlinearDampingAccel k x.1 x.2) := rfl

/-! ### Section 3: Regularized tracking error coordinates, Jacobian, and Lyapunov energy -/

/-- Position tracking error $e_1(t) = x_1(t) - r(t)$ (Section 3, line 326). -/
def trackingErrorPos (x₁ r : ℝ → ℝ) (t : ℝ) : ℝ := x₁ t - r t

/-- Definitional expansion of `trackingErrorPos`. -/
theorem trackingErrorPos_def (x₁ r : ℝ → ℝ) : trackingErrorPos x₁ r = fun t ↦ x₁ t - r t := rfl

/-- Pointwise evaluation of `trackingErrorPos`. -/
@[simp, grind =]
theorem trackingErrorPos_apply (x₁ r : ℝ → ℝ) (t : ℝ) : trackingErrorPos x₁ r t = x₁ t - r t := rfl

/-- Velocity tracking error $e_2(t) = x_2(t) - \dot{r}(t)$ (Section 3, line 327). -/
def trackingErrorVel (x₂ r_dot : ℝ → ℝ) (t : ℝ) : ℝ := x₂ t - r_dot t

/-- Definitional expansion of `trackingErrorVel`. -/
theorem trackingErrorVel_def (x₂ r_dot : ℝ → ℝ) :
    trackingErrorVel x₂ r_dot = fun t ↦ x₂ t - r_dot t := rfl

/-- Pointwise evaluation of `trackingErrorVel`. -/
@[simp, grind =]
theorem trackingErrorVel_apply (x₂ r_dot : ℝ → ℝ) (t : ℝ) :
    trackingErrorVel x₂ r_dot t = x₂ t - r_dot t := rfl

/-- Planar tracking error state $e(t) = (x_1(t) - r(t), x_2(t) - \dot{r}(t))$. -/
def trackingErrorState (x₁ x₂ r r_dot : ℝ → ℝ) (t : ℝ) : ℝ × ℝ :=
  (trackingErrorPos x₁ r t, trackingErrorVel x₂ r_dot t)

/-- Definitional expansion of `trackingErrorState`. -/
theorem trackingErrorState_def (x₁ x₂ r r_dot : ℝ → ℝ) (t : ℝ) :
    trackingErrorState x₁ x₂ r r_dot t =
      (trackingErrorPos x₁ r t, trackingErrorVel x₂ r_dot t) := rfl

/-- First component of `trackingErrorState`. -/
@[simp, grind =]
theorem trackingErrorState_fst (x₁ x₂ r r_dot : ℝ → ℝ) (t : ℝ) :
    (trackingErrorState x₁ x₂ r r_dot t).1 = x₁ t - r t := rfl

/-- Second component of `trackingErrorState`. -/
@[simp, grind =]
theorem trackingErrorState_snd (x₁ x₂ r r_dot : ℝ → ℝ) (t : ℝ) :
    (trackingErrorState x₁ x₂ r r_dot t).2 = x₂ t - r_dot t := rfl

/-- Regularized denominator $|e_1| + \mu$ in Equation (8). -/
def regularizedDampingDenom (μ e₁ : ℝ) : ℝ := |e₁| + μ

/-- Definitional expansion of `regularizedDampingDenom`. -/
theorem regularizedDampingDenom_def (μ e₁ : ℝ) : regularizedDampingDenom μ e₁ = |e₁| + μ := rfl

/-- Evaluation of `regularizedDampingDenom`. -/
@[simp, grind =]
theorem regularizedDampingDenom_apply (μ e₁ : ℝ) : regularizedDampingDenom μ e₁ = |e₁| + μ := rfl

/-- Regularized optimal nonlinear damping acceleration
`-k * e₁ - (|e₂| * e₂) / (|e₁| + μ)` (Equation (8)). -/
noncomputable def regularizedNonlinearDampingAccel (k μ e₁ e₂ : ℝ) : ℝ :=
  -k * e₁ - (|e₂| * e₂) / (|e₁| + μ)

/-- Definitional expansion of `regularizedNonlinearDampingAccel`. -/
theorem regularizedNonlinearDampingAccel_def (k μ e₁ e₂ : ℝ) :
    regularizedNonlinearDampingAccel k μ e₁ e₂ = -k * e₁ - (|e₂| * e₂) / (|e₁| + μ) := rfl

/-- Evaluation of `regularizedNonlinearDampingAccel`. -/
@[simp, grind =]
theorem regularizedNonlinearDampingAccel_apply (k μ e₁ e₂ : ℝ) :
    regularizedNonlinearDampingAccel k μ e₁ e₂ = -k * e₁ - (|e₂| * e₂) / (|e₁| + μ) := rfl

/-- Planar vector field of the regularized error system (Equations (7)–(8)). -/
noncomputable def regularizedNonlinearDampingField (k μ : ℝ) (e : ℝ × ℝ) : ℝ × ℝ :=
  (e.2, regularizedNonlinearDampingAccel k μ e.1 e.2)

/-- Definitional expansion of `regularizedNonlinearDampingField`. -/
theorem regularizedNonlinearDampingField_def (k μ : ℝ) (e : ℝ × ℝ) :
    regularizedNonlinearDampingField k μ e =
      (e.2, regularizedNonlinearDampingAccel k μ e.1 e.2) := rfl

/-- First component of `regularizedNonlinearDampingField`. -/
@[simp, grind =]
theorem regularizedNonlinearDampingField_fst (k μ : ℝ) (e : ℝ × ℝ) :
    (regularizedNonlinearDampingField k μ e).1 = e.2 := rfl

/-- Second component of `regularizedNonlinearDampingField`. -/
@[simp, grind =]
theorem regularizedNonlinearDampingField_snd (k μ : ℝ) (e : ℝ × ℝ) :
    (regularizedNonlinearDampingField k μ e).2 =
      regularizedNonlinearDampingAccel k μ e.1 e.2 := rfl

/-- Non-autonomous `Fin 2 → ℝ` representation of the regularized error system (7)–(8). -/
noncomputable def regularizedNonlinearDampingVecField (k μ : ℝ) (e : Fin 2 → ℝ) (_t : ℝ) :
    Fin 2 → ℝ :=
  ![e 1, regularizedNonlinearDampingAccel k μ (e 0) (e 1)]

/-- Definitional expansion of `regularizedNonlinearDampingVecField`. -/
theorem regularizedNonlinearDampingVecField_def (k μ : ℝ) (e : Fin 2 → ℝ) (t : ℝ) :
    regularizedNonlinearDampingVecField k μ e t =
      ![e 1, regularizedNonlinearDampingAccel k μ (e 0) (e 1)] := rfl

/-- First coordinate of `regularizedNonlinearDampingVecField`. -/
@[simp, grind =]
theorem regularizedNonlinearDampingVecField_apply_zero (k μ : ℝ) (e : Fin 2 → ℝ) (t : ℝ) :
    regularizedNonlinearDampingVecField k μ e t 0 = e 1 := rfl

/-- Second coordinate of `regularizedNonlinearDampingVecField`. -/
@[simp, grind =]
theorem regularizedNonlinearDampingVecField_apply_one (k μ : ℝ) (e : Fin 2 → ℝ) (t : ℝ) :
    regularizedNonlinearDampingVecField k μ e t 1 =
      regularizedNonlinearDampingAccel k μ (e 0) (e 1) := rfl

/-- The $2 \times 2$ spatial Jacobian matrix of the regularized error system (Equation (9)). -/
noncomputable def regularizedNonlinearDampingJacobian (k μ e₁ e₂ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, 1],
    ![-k + |e₂| * e₂ * Real.sign e₁ / (|e₁| + μ) ^ 2, -2 * |e₂| / (|e₁| + μ)]]

/-- Definitional expansion of `regularizedNonlinearDampingJacobian`. -/
theorem regularizedNonlinearDampingJacobian_def (k μ e₁ e₂ : ℝ) :
    regularizedNonlinearDampingJacobian k μ e₁ e₂ =
      ![![0, 1],
        ![-k + |e₂| * e₂ * Real.sign e₁ / (|e₁| + μ) ^ 2, -2 * |e₂| / (|e₁| + μ)]] := rfl

/-- Entry `(0, 0)` of `regularizedNonlinearDampingJacobian`. -/
@[simp, grind =]
theorem regularizedNonlinearDampingJacobian_zero_zero (k μ e₁ e₂ : ℝ) :
    regularizedNonlinearDampingJacobian k μ e₁ e₂ 0 0 = 0 := rfl

/-- Entry `(0, 1)` of `regularizedNonlinearDampingJacobian`. -/
@[simp, grind =]
theorem regularizedNonlinearDampingJacobian_zero_one (k μ e₁ e₂ : ℝ) :
    regularizedNonlinearDampingJacobian k μ e₁ e₂ 0 1 = 1 := rfl

/-- Entry `(1, 0)` of `regularizedNonlinearDampingJacobian`. -/
@[simp, grind =]
theorem regularizedNonlinearDampingJacobian_one_zero (k μ e₁ e₂ : ℝ) :
    regularizedNonlinearDampingJacobian k μ e₁ e₂ 1 0 =
      -k + |e₂| * e₂ * Real.sign e₁ / (|e₁| + μ) ^ 2 := rfl

/-- Entry `(1, 1)` of `regularizedNonlinearDampingJacobian`. -/
@[simp, grind =]
theorem regularizedNonlinearDampingJacobian_one_one (k μ e₁ e₂ : ℝ) :
    regularizedNonlinearDampingJacobian k μ e₁ e₂ 1 1 = -2 * |e₂| / (|e₁| + μ) := rfl

/-- The positive-definite diagonal matrix $P = \frac{1}{2}\mathrm{diag}(k, 1)$
(Equation (10)). -/
noncomputable def regularizedDampingMatrixP (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![(1 / 2 : ℝ) * k, 0], ![0, 1 / 2]]

/-- Definitional expansion of `regularizedDampingMatrixP`. -/
theorem regularizedDampingMatrixP_def (k : ℝ) :
    regularizedDampingMatrixP k = ![![(1 / 2 : ℝ) * k, 0], ![0, 1 / 2]] := rfl

/-- Entry `(0, 0)` of `regularizedDampingMatrixP`. -/
@[simp, grind =]
theorem regularizedDampingMatrixP_zero_zero (k : ℝ) :
    regularizedDampingMatrixP k 0 0 = (1 / 2 : ℝ) * k := rfl

/-- Entry `(0, 1)` of `regularizedDampingMatrixP`. -/
@[simp, grind =]
theorem regularizedDampingMatrixP_zero_one (k : ℝ) : regularizedDampingMatrixP k 0 1 = 0 := rfl

/-- Entry `(1, 0)` of `regularizedDampingMatrixP`. -/
@[simp, grind =]
theorem regularizedDampingMatrixP_one_zero (k : ℝ) : regularizedDampingMatrixP k 1 0 = 0 := rfl

/-- Entry `(1, 1)` of `regularizedDampingMatrixP`. -/
@[simp, grind =]
theorem regularizedDampingMatrixP_one_one (k : ℝ) : regularizedDampingMatrixP k 1 1 = 1 / 2 := rfl

/-- Demidovich's symmetrized Jacobian matrix $J(x, t)$ for Equations (9)–(10). -/
noncomputable def regularizedDampingDemidovichJ (k μ e₁ e₂ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  demidovichMatrix (regularizedDampingMatrixP k) (regularizedNonlinearDampingJacobian k μ e₁ e₂)

/-- Definitional expansion of `regularizedDampingDemidovichJ`. -/
theorem regularizedDampingDemidovichJ_def (k μ e₁ e₂ : ℝ) :
    regularizedDampingDemidovichJ k μ e₁ e₂ =
      demidovichMatrix (regularizedDampingMatrixP k)
        (regularizedNonlinearDampingJacobian k μ e₁ e₂) := rfl

/-- Quadratic Lyapunov energy $V(e) = \frac{1}{2} k e_1^2 + \frac{1}{2} e_2^2$
(Remark 5, Equation (12)). -/
noncomputable def regularizedDampingEnergy (k : ℝ) (e : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * k * e.1 ^ 2 + (1 / 2 : ℝ) * e.2 ^ 2

/-- Definitional expansion of `regularizedDampingEnergy`. -/
theorem regularizedDampingEnergy_def (k : ℝ) (e : ℝ × ℝ) :
    regularizedDampingEnergy k e = (1 / 2 : ℝ) * k * e.1 ^ 2 + (1 / 2 : ℝ) * e.2 ^ 2 := rfl

/-- Pointwise evaluation of `regularizedDampingEnergy`. -/
@[simp, grind =]
theorem regularizedDampingEnergy_apply (k : ℝ) (e : ℝ × ℝ) :
    regularizedDampingEnergy k e = (1 / 2 : ℝ) * k * e.1 ^ 2 + (1 / 2 : ℝ) * e.2 ^ 2 := rfl

/-- Lyapunov energy dissipation rate $\dot{V}(e) = -\frac{|e_2| e_2^2}{|e_1| + \mu}$
(Remark 5, Equation (13)). -/
noncomputable def regularizedDampingEnergyRate (μ e₁ e₂ : ℝ) : ℝ :=
  -(|e₂| * e₂ ^ 2) / (|e₁| + μ)

/-- Definitional expansion of `regularizedDampingEnergyRate`. -/
theorem regularizedDampingEnergyRate_def (μ e₁ e₂ : ℝ) :
    regularizedDampingEnergyRate μ e₁ e₂ = -(|e₂| * e₂ ^ 2) / (|e₁| + μ) := rfl

/-- Evaluation of `regularizedDampingEnergyRate`. -/
@[simp, grind =]
theorem regularizedDampingEnergyRate_apply (μ e₁ e₂ : ℝ) :
    regularizedDampingEnergyRate μ e₁ e₂ = -(|e₂| * e₂ ^ 2) / (|e₁| + μ) := rfl

end Papers.arxiv_2106_00962
