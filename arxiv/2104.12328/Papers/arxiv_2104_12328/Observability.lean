module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Iman Shames, "Nonuniform
   Observability for Moving Horizon Estimation and Stability with Respect to Additive
   Perturbation", arXiv:2104.12328, https://arxiv.org/abs/2104.12328, DOI:
   https://doi.org/10.1137/22m1475132. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2104_12328.ControlFlow

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Classical and Integral Nonlinear Observability (`arXiv:2104.12328`, Section 2)

Formalizes Section 2 of E. Flayac and I. Shames, *Non-uniform Observability for Moving Horizon
Estimation and stability with respect to additive perturbation* (`arXiv:2104.12328`,
`ex_article.tex`) on canonical Euclidean state, input, and output
spaces `EuclideanSpace ℝ (Fin n_x)`, `EuclideanSpace ℝ (Fin n_u)`, and
`EuclideanSpace ℝ (Fin n_y)`, building on `Papers.arxiv_2104_12328.ControlFlow`:

1. **Classical observability (`MHE.IsDistinguishableUsing`, `MHE.IsObservable`,
   `MHE.IsWeaklyObservable`, `MHE.IsLocallyWeaklyObservable`, `MHE.IsUniversalInput`,
   `MHE.IsUniformlyObservable`)**: distinguishability, observability, weak/local-weak hierarchies,
   and universal inputs.
2. **Cumulative output error (`MHE.cumOutputError`) and Proposition 2.7**:
   symmetry, nonnegativity, interval integrability, joint continuity via dominated convergence,
   forward/repaired equivalences for `prop_universal_input`, and compiling `C²` counterexample
   `MHE.prop_universal_input_counterexample` (Erratum 1).
3. **Persistence, regularly persistent inputs, and class-`ODE.IsClassK` minorants**:
   `MHE.IsPersistentInput`, `MHE.IsRegularlyPersistentInput`, compact-ball and radial-coercivity
   minorants (`MHE.exists_isClassK_le_on_closedBall`, `MHE.exists_isClassK_le_on_closedBall_pair`,
   `MHE.exists_isClassK_le_iff`), and compiling `C^∞` counterexample
   `MHE.kappa_cont_pos_def_counterexample` (Erratum 2).

## Main declarations

* `MHE.IsDistinguishableUsing`, `MHE.IsDistinguishable`, `MHE.IsIndistinguishable`,
  `MHE.IsObservableAt`, `MHE.IsObservable`, `MHE.isObservable_iff_forall_isObservableAt`,
  `MHE.IsWeaklyObservableAt`, `MHE.IsWeaklyObservable`, `MHE.IsLocallyWeaklyObservableAt`,
  `MHE.IsLocallyWeaklyObservable`, `MHE.IsLocallyWeaklyObservableAt.isWeaklyObservableAt`,
  `MHE.IsLocallyWeaklyObservable.isWeaklyObservable`, `MHE.IsUniversalInputOn`,
  `MHE.IsUniversalInput`, `MHE.IsUniformlyObservable`, `MHE.cumOutputError`,
  `MHE.cumOutputError_symm`, `MHE.cumOutputError_nonneg`, `MHE.continuous_cumOutputError`,
  `MHE.continuous_cumOutputError_right`, `MHE.IsUniversalInput.forall_exists_cumOutputError_pos`,
  `MHE.isUniversalInput_iff_exists_forall_cumOutputError_pos`,
  `MHE.forall_isDistinguishableUsing_iff_cumOutputError_pos`,
  `MHE.prop_universal_input_counterexample`, `MHE.IsPersistentInput`,
  `MHE.IsRegularlyPersistentInput`, `MHE.IsRegularlyPersistentInput.isPersistentInput`,
  `MHE.exists_isClassK_le_on_closedBall`, `MHE.exists_isClassK_le_on_closedBall_pair`,
  `MHE.exists_isClassK_le_iff`, `MHE.kappa_cont_pos_def_counterexample`.

## Source correspondence

- `ex_article.tex`, Section 2 (`\label{def:distinguishability}`,
  `\label{def:observability}`, `\label{def:weak_obs}`, `\label{def:local_weak_obs}`,
  `\label{def:universal_input}`, `\label{def:cum_error_obs}`, `\label{prop_universal_input}`,
  `\label{def:persistent_input}`, `\label{lem:kappa_cont_pos_def}`,
  `\label{def:regularly_persistent_input}`).

## Formalization notes

1. **Proposition 2.7 (`\label{prop_universal_input}`, line 186)**: pointwise positive cumulative
error does not
   imply existence of a uniform horizon `t ≥ 0` (`MHE.prop_universal_input_counterexample`; repaired
   in `MHE.isUniversalInput_iff_exists_forall_cumOutputError_pos` and
   `MHE.forall_isDistinguishableUsing_iff_cumOutputError_pos`).
2. **Lemma 2.10 (`\label{lem:kappa_cont_pos_def}`, line 216)**: a continuous positive-definite
function on
   `ℝⁿ` that decays as `‖ξ‖ → ∞` admits no global class-`ODE.IsClassK` radial lower bound
   (`MHE.kappa_cont_pos_def_counterexample`; repaired on compact balls in
   `MHE.exists_isClassK_le_on_closedBall` / `MHE.exists_isClassK_le_on_closedBall_pair` and globally
   in `MHE.exists_isClassK_le_iff`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2104_12328.MHE

/-! ## 1. Classical and Integral Nonlinear Observability -/

section ClassicalObservability

variable {n_x n_u n_y : ℕ}
  {f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
  {h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y)}
  {u : ℝ → EuclideanSpace ℝ (Fin n_u)} {U : Set (EuclideanSpace ℝ (Fin n_u))}

/-- A pair `(ξ₁, ξ₂)` is distinguishable using input trajectory `u` if their output trajectories
disagree at some `t ≥ 0`. -/
def IsDistinguishableUsing
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n_x)) : Prop :=
  ∃ t ≥ 0, h (controlFlow f u t 0 ξ₁, u t) ≠ h (controlFlow f u t 0 ξ₂, u t)

theorem isDistinguishableUsing_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n_x)) :
    IsDistinguishableUsing f h u ξ₁ ξ₂ =
      (∃ t ≥ 0, h (controlFlow f u t 0 ξ₁, u t) ≠ h (controlFlow f u t 0 ξ₂, u t)) := rfl

@[simp, grind =] theorem isDistinguishableUsing_iff {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n_x)} :
    IsDistinguishableUsing f h u ξ₁ ξ₂ ↔
      ∃ t ≥ 0, h (controlFlow f u t 0 ξ₁, u t) ≠ h (controlFlow f u t 0 ξ₂, u t) := Iff.rfl

/-- A pair `(ξ₁, ξ₂)` is distinguishable if some admissible piecewise-continuous input valued in
`U` distinguishes them. -/
def IsDistinguishable
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n_x)) : Prop :=
  ∃ u, IsPiecewiseContinuousInput u U ∧ IsDistinguishableUsing f h u ξ₁ ξ₂

theorem isDistinguishable_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n_x)) :
    IsDistinguishable f h U ξ₁ ξ₂ =
      (∃ u, IsPiecewiseContinuousInput u U ∧ IsDistinguishableUsing f h u ξ₁ ξ₂) := rfl

@[simp, grind =] theorem isDistinguishable_iff {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n_x)} :
    IsDistinguishable f h U ξ₁ ξ₂ ↔
      ∃ u, IsPiecewiseContinuousInput u U ∧ IsDistinguishableUsing f h u ξ₁ ξ₂ := Iff.rfl

/-- A pair `(ξ₁, ξ₂)` is indistinguishable if no admissible input trajectory distinguishes them. -/
def IsIndistinguishable
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n_x)) : Prop :=
  ¬ IsDistinguishable f h U ξ₁ ξ₂

theorem isIndistinguishable_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n_x)) :
    IsIndistinguishable f h U ξ₁ ξ₂ = ¬ IsDistinguishable f h U ξ₁ ξ₂ := rfl

@[simp, grind =] theorem isIndistinguishable_iff {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n_x)} :
    IsIndistinguishable f h U ξ₁ ξ₂ ↔ ¬ IsDistinguishable f h U ξ₁ ξ₂ := Iff.rfl

/-- Observability at `x₀`: every distinct state `ξ ≠ x₀` is distinguishable from `x₀`. -/
def IsObservableAt
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (x₀ : EuclideanSpace ℝ (Fin n_x)) : Prop :=
  ∀ ξ ≠ x₀, IsDistinguishable f h U ξ x₀

theorem isObservableAt_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    IsObservableAt f h U x₀ = (∀ ξ ≠ x₀, IsDistinguishable f h U ξ x₀) := rfl

@[simp, grind =] theorem isObservableAt_iff {x₀ : EuclideanSpace ℝ (Fin n_x)} :
    IsObservableAt f h U x₀ ↔ ∀ ξ ≠ x₀, IsDistinguishable f h U ξ x₀ := Iff.rfl

/-- Global observability: every distinct pair `(ξ₁, ξ₂)` with `ξ₁ ≠ ξ₂` is distinguishable. -/
def IsObservable
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) : Prop :=
  ∀ ξ₁ ξ₂, ξ₁ ≠ ξ₂ → IsDistinguishable f h U ξ₁ ξ₂

theorem isObservable_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) :
    IsObservable f h U = (∀ ξ₁ ξ₂, ξ₁ ≠ ξ₂ → IsDistinguishable f h U ξ₁ ξ₂) := rfl

@[simp, grind =] theorem isObservable_iff :
    IsObservable f h U ↔ ∀ ξ₁ ξ₂, ξ₁ ≠ ξ₂ → IsDistinguishable f h U ξ₁ ξ₂ := Iff.rfl

/-- Global observability is equivalent to observability at every state `x₀`. -/
theorem isObservable_iff_forall_isObservableAt :
    IsObservable f h U ↔ ∀ x₀, IsObservableAt f h U x₀ :=
  ⟨fun h x₀ ξ hne ↦ h ξ x₀ hne, fun h ξ₁ ξ₂ hne ↦ h ξ₂ ξ₁ hne⟩

/-- Weak observability at `x₀`: existence of a single input `u` and a neighborhood `V` of `x₀`
distinguishing `x₀` from every `ξ ∈ V \ {x₀}`. -/
def IsWeaklyObservableAt
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (x₀ : EuclideanSpace ℝ (Fin n_x)) : Prop :=
  ∃ u, IsPiecewiseContinuousInput u U ∧ ∃ V ∈ 𝓝 x₀, ∀ ξ ∈ V, ξ ≠ x₀ →
    ∃ t ≥ 0, h (controlFlow f u t 0 x₀, u t) ≠ h (controlFlow f u t 0 ξ, u t)

theorem isWeaklyObservableAt_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    IsWeaklyObservableAt f h U x₀ =
      (∃ u, IsPiecewiseContinuousInput u U ∧ ∃ V ∈ 𝓝 x₀, ∀ ξ ∈ V, ξ ≠ x₀ →
        ∃ t ≥ 0, h (controlFlow f u t 0 x₀, u t) ≠ h (controlFlow f u t 0 ξ, u t)) := rfl

@[simp, grind =] theorem isWeaklyObservableAt_iff {x₀ : EuclideanSpace ℝ (Fin n_x)} :
    IsWeaklyObservableAt f h U x₀ ↔
      ∃ u, IsPiecewiseContinuousInput u U ∧ ∃ V ∈ 𝓝 x₀, ∀ ξ ∈ V, ξ ≠ x₀ →
        ∃ t ≥ 0, h (controlFlow f u t 0 x₀, u t) ≠ h (controlFlow f u t 0 ξ, u t) := Iff.rfl

/-- System-wide weak observability across all states `x₀`. -/
def IsWeaklyObservable
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) : Prop :=
  ∀ x₀, IsWeaklyObservableAt f h U x₀

theorem isWeaklyObservable_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) :
    IsWeaklyObservable f h U = (∀ x₀, IsWeaklyObservableAt f h U x₀) := rfl

@[simp, grind =] theorem isWeaklyObservable_iff :
    IsWeaklyObservable f h U ↔ ∀ x₀, IsWeaklyObservableAt f h U x₀ := Iff.rfl

/-- Local weak observability at `x₀`: existence of an input `u` and neighborhood `V ∈ 𝓝 x₀` such
that within any smaller neighborhood `W ⊆ V` of `x₀`, every `ξ ∈ W \ {x₀}` is distinguished at a
time `t ≥ 0` with `φ_f(t; 0, ξ, u) ∈ W`. -/
def IsLocallyWeaklyObservableAt
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (x₀ : EuclideanSpace ℝ (Fin n_x)) : Prop :=
  ∃ u, IsPiecewiseContinuousInput u U ∧ ∃ V ∈ 𝓝 x₀, ∀ W ∈ 𝓝 x₀, W ⊆ V → ∀ ξ ∈ W, ξ ≠ x₀ →
    ∃ t ≥ 0, h (controlFlow f u t 0 x₀, u t) ≠ h (controlFlow f u t 0 ξ, u t) ∧
      controlFlow f u t 0 ξ ∈ W

theorem isLocallyWeaklyObservableAt_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) (x₀ : EuclideanSpace ℝ (Fin n_x)) :
    IsLocallyWeaklyObservableAt f h U x₀ =
      (∃ u, IsPiecewiseContinuousInput u U ∧ ∃ V ∈ 𝓝 x₀, ∀ W ∈ 𝓝 x₀, W ⊆ V → ∀ ξ ∈ W, ξ ≠ x₀ →
        ∃ t ≥ 0, h (controlFlow f u t 0 x₀, u t) ≠ h (controlFlow f u t 0 ξ, u t) ∧
          controlFlow f u t 0 ξ ∈ W) := rfl

@[simp, grind =] theorem isLocallyWeaklyObservableAt_iff {x₀ : EuclideanSpace ℝ (Fin n_x)} :
    IsLocallyWeaklyObservableAt f h U x₀ ↔
      ∃ u, IsPiecewiseContinuousInput u U ∧ ∃ V ∈ 𝓝 x₀, ∀ W ∈ 𝓝 x₀, W ⊆ V → ∀ ξ ∈ W, ξ ≠ x₀ →
        ∃ t ≥ 0, h (controlFlow f u t 0 x₀, u t) ≠ h (controlFlow f u t 0 ξ, u t) ∧
          controlFlow f u t 0 ξ ∈ W := Iff.rfl

/-- System-wide local weak observability across all states `x₀`. -/
def IsLocallyWeaklyObservable
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) : Prop :=
  ∀ x₀, IsLocallyWeaklyObservableAt f h U x₀

theorem isLocallyWeaklyObservable_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) :
    IsLocallyWeaklyObservable f h U = (∀ x₀, IsLocallyWeaklyObservableAt f h U x₀) := rfl

@[simp, grind =] theorem isLocallyWeaklyObservable_iff :
    IsLocallyWeaklyObservable f h U ↔ ∀ x₀, IsLocallyWeaklyObservableAt f h U x₀ := Iff.rfl

/-- Local weak observability at `x₀` implies weak observability at `x₀`. -/
theorem IsLocallyWeaklyObservableAt.isWeaklyObservableAt {x₀ : EuclideanSpace ℝ (Fin n_x)}
    (hloc : IsLocallyWeaklyObservableAt f h U x₀) : IsWeaklyObservableAt f h U x₀ := by
  obtain ⟨u, hu, V, hV, hW⟩ := hloc
  refine ⟨u, hu, V, hV, fun ξ hξ hne ↦ ?_⟩
  obtain ⟨t, ht, hneq, _⟩ := hW V hV Subset.rfl ξ hξ hne
  exact ⟨t, ht, hneq⟩

/-- System-wide local weak observability implies weak observability. -/
theorem IsLocallyWeaklyObservable.isWeaklyObservable (hloc : IsLocallyWeaklyObservable f h U) :
    IsWeaklyObservable f h U :=
  fun x₀ ↦ (hloc x₀).isWeaklyObservableAt

/-- Universal input trajectory on `[0, t]`: distinguishes every distinct pair `(ξ₁, ξ₂)` at some
instant `s ∈ [0, t]`. -/
def IsUniversalInputOn
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (t : ℝ) : Prop :=
  ∀ ξ₁ ξ₂, ξ₁ ≠ ξ₂ →
    ∃ s ∈ Icc 0 t, h (controlFlow f u s 0 ξ₁, u s) ≠ h (controlFlow f u s 0 ξ₂, u s)

theorem isUniversalInputOn_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (t : ℝ) :
    IsUniversalInputOn f h u t =
      (∀ ξ₁ ξ₂, ξ₁ ≠ ξ₂ →
        ∃ s ∈ Icc 0 t, h (controlFlow f u s 0 ξ₁, u s) ≠ h (controlFlow f u s 0 ξ₂, u s)) := rfl

@[simp, grind =] theorem isUniversalInputOn_iff {t : ℝ} :
    IsUniversalInputOn f h u t ↔
      ∀ ξ₁ ξ₂, ξ₁ ≠ ξ₂ →
        ∃ s ∈ Icc 0 t, h (controlFlow f u s 0 ξ₁, u s) ≠ h (controlFlow f u s 0 ξ₂, u s) := Iff.rfl

/-- Universal input trajectory: universal on `[0, t]` for some finite horizon `t ≥ 0`. -/
def IsUniversalInput
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) : Prop :=
  ∃ t ≥ 0, IsUniversalInputOn f h u t

theorem isUniversalInput_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) :
    IsUniversalInput f h u = (∃ t ≥ 0, IsUniversalInputOn f h u t) := rfl

@[simp, grind =] theorem isUniversalInput_iff :
    IsUniversalInput f h u ↔ ∃ t ≥ 0, IsUniversalInputOn f h u t := Iff.rfl

/-- Uniform observability: every admissible piecewise-continuous input valued in `U` is
universal. -/
def IsUniformlyObservable
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) : Prop :=
  ∀ u, IsPiecewiseContinuousInput u U → IsUniversalInput f h u

theorem isUniformlyObservable_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (U : Set (EuclideanSpace ℝ (Fin n_u))) :
    IsUniformlyObservable f h U = (∀ u, IsPiecewiseContinuousInput u U → IsUniversalInput f h u) :=
  rfl

@[simp, grind =] theorem isUniformlyObservable_iff :
    IsUniformlyObservable f h U ↔
      ∀ u, IsPiecewiseContinuousInput u U → IsUniversalInput f h u := Iff.rfl

/-- Cumulative output error `l(t₁, t₂, ξ₁, ξ₂, u)` integrating squared Euclidean output discrepancy
on `[t₁, t₂]` between trajectories initialized at `ξ₁` and `ξ₂` at time `t₁`. -/
noncomputable def cumOutputError
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (t₁ t₂ : ℝ)
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n_x)) : ℝ :=
  ∫ s in t₁..t₂,
    ‖h (controlFlow f u s t₁ ξ₁, u s) - h (controlFlow f u s t₁ ξ₂, u s)‖ ^ 2

theorem cumOutputError_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (t₁ t₂ : ℝ)
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n_x)) :
    cumOutputError f h u t₁ t₂ ξ₁ ξ₂ =
      ∫ s in t₁..t₂,
        ‖h (controlFlow f u s t₁ ξ₁, u s) - h (controlFlow f u s t₁ ξ₂, u s)‖ ^ 2 := rfl

@[simp, grind =] theorem cumOutputError_self
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) (t₁ t₂ : ℝ) (ξ : EuclideanSpace ℝ (Fin n_x)) :
    cumOutputError f h u t₁ t₂ ξ ξ = 0 := by
  simp [cumOutputError_def]

/-- Symmetry of `cumOutputError` in the state arguments `(ξ₁, ξ₂)`. -/
theorem cumOutputError_symm (t₁ t₂ : ℝ) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n_x)) :
    cumOutputError f h u t₁ t₂ ξ₁ ξ₂ = cumOutputError f h u t₁ t₂ ξ₂ ξ₁ := by
  simp_rw [cumOutputError_def, norm_sub_rev]

/-- Nonnegativity of `cumOutputError` whenever `t₁ ≤ t₂`. -/
theorem cumOutputError_nonneg {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n_x)) :
    0 ≤ cumOutputError f h u t₁ t₂ ξ₁ ξ₂ :=
  intervalIntegral.integral_nonneg ht₁₂ fun _ _ ↦ sq_nonneg _

/-- Interval integrability of the squared output-error integrand on `[t₁, t₂]` (`0 ≤ t₁ ≤ t₂`). -/
theorem intervalIntegrable_cumOutputError_integrand (hf : ContDiff ℝ 1 f) (hh : Continuous h)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n_x)) :
    IntervalIntegrable
      (fun s ↦ ‖h (controlFlow f u s t₁ ξ₁, u s) - h (controlFlow f u s t₁ ξ₂, u s)‖ ^ 2)
      volume t₁ t₂ := by
  have hγ₁ := (isControlSol_controlFlow hf hu hflow ht₁ ht₁₂ ξ₁).1
  have hγ₂ := (isControlSol_controlFlow hf hu hflow ht₁ ht₁₂ ξ₂).1
  exact hu.intervalIntegrable_comp ht₁ ht₁₂ (hγ₁.prodMk hγ₂)
    (ψ := fun p : (EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_x)) ×
        EuclideanSpace ℝ (Fin n_u) ↦ ‖h (p.1.1, p.2) - h (p.1.2, p.2)‖ ^ 2)
    (by fun_prop)

/-- Positivity of `cumOutputError` from a pointwise output separation at an admissible one-sided
continuity instant. -/
theorem cumOutputError_pos_of_ne_at (hf : ContDiff ℝ 1 f) (hh : Continuous h)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    {t₁ t₂ s : ℝ} (ht₁ : 0 ≤ t₁) (hs : s ∈ Icc t₁ t₂)
    {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n_x)}
    (hne : h (controlFlow f u s t₁ ξ₁, u s) ≠ h (controlFlow f u s t₁ ξ₂, u s))
    (hcont_u : (s < t₂ ∧ ContinuousWithinAt u (Ici s) s) ∨
      (t₁ < s ∧ ContinuousWithinAt u (Iic s) s)) :
    0 < cumOutputError f h u t₁ t₂ ξ₁ ξ₂ := by
  have ht₁₂ : t₁ ≤ t₂ := hs.1.trans hs.2
  rw [cumOutputError_def]
  have hγ₁ := (isControlSol_controlFlow hf hu hflow ht₁ ht₁₂ ξ₁).1
  have hγ₂ := (isControlSol_controlFlow hf hu hflow ht₁ ht₁₂ ξ₂).1
  have hφ_int : IntegrableOn
      (fun τ ↦ ‖h (controlFlow f u τ t₁ ξ₁, u τ) - h (controlFlow f u τ t₁ ξ₂, u τ)‖ ^ 2)
      (Icc t₁ t₂) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁₂).mp
      (hu.intervalIntegrable_comp ht₁ ht₁₂ (hγ₁.prodMk hγ₂)
        (ψ := fun p : (EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_x)) ×
            EuclideanSpace ℝ (Fin n_u) ↦ ‖h (p.1.1, p.2) - h (p.1.2, p.2)‖ ^ 2)
        (((hh.comp (continuous_fst.fst.prodMk continuous_snd)).sub
          (hh.comp (continuous_fst.snd.prodMk continuous_snd))).norm.pow 2))
  have hpos : 0 < ‖h (controlFlow f u s t₁ ξ₁, u s) - h (controlFlow f u s t₁ ξ₂, u s)‖ ^ 2 :=
    sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  refine intervalIntegral_pos_of_pos_oneSided hφ_int (fun _ _ ↦ sq_nonneg _) hs hpos ?_
  rcases hcont_u with ⟨hsb, hR⟩ | ⟨has, hL⟩
  · refine Or.inl ⟨hsb, ?_⟩
    have hsub : Icc t₁ t₂ ∈ 𝓝[Ici s] s :=
      mem_nhdsWithin.mpr ⟨Iio t₂, isOpen_Iio, hsb, fun τ hτ ↦ ⟨hs.1.trans hτ.2, hτ.1.le⟩⟩
    have h1 := hh.continuousAt.comp_continuousWithinAt
      (((hγ₁ s hs).mono_of_mem_nhdsWithin hsub).prodMk hR)
    have h2 := hh.continuousAt.comp_continuousWithinAt
      (((hγ₂ s hs).mono_of_mem_nhdsWithin hsub).prodMk hR)
    exact (h1.sub h2).norm.pow 2
  · refine Or.inr ⟨has, ?_⟩
    have hsub : Icc t₁ t₂ ∈ 𝓝[Iic s] s :=
      mem_nhdsWithin.mpr ⟨Ioi t₁, isOpen_Ioi, has, fun τ hτ ↦ ⟨hτ.1.le, hτ.2.trans hs.2⟩⟩
    have h1 := hh.continuousAt.comp_continuousWithinAt
      (((hγ₁ s hs).mono_of_mem_nhdsWithin hsub).prodMk hL)
    have h2 := hh.continuousAt.comp_continuousWithinAt
      (((hγ₂ s hs).mono_of_mem_nhdsWithin hsub).prodMk hL)
    exact (h1.sub h2).norm.pow 2

/-- Existence of a separating instant in `[t₁, t₂]` whenever `0 < cumOutputError f h u t₁ t₂ ξ₁ ξ₂`.
-/
theorem exists_ne_on_Icc_of_cumOutputError_pos {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂)
    {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n_x)} (hpos : 0 < cumOutputError f h u t₁ t₂ ξ₁ ξ₂) :
    ∃ s ∈ Icc t₁ t₂, h (controlFlow f u s t₁ ξ₁, u s) ≠ h (controlFlow f u s t₁ ξ₂, u s) := by
  by_contra hnot; push Not at hnot
  have hzero : cumOutputError f h u t₁ t₂ ξ₁ ξ₂ = 0 := by
    rw [cumOutputError_def]
    have hcongr : ∫ s in t₁..t₂,
        ‖h (controlFlow f u s t₁ ξ₁, u s) - h (controlFlow f u s t₁ ξ₂, u s)‖ ^ 2 =
        ∫ _ in t₁..t₂, (0 : ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht₁₂] at hs; simp [hnot s hs]
    rw [hcongr, intervalIntegral.integral_zero]
  linarith

/-- Joint continuity of `(ξ₁, ξ₂) ↦ cumOutputError f h u t₁ t₂ ξ₁ ξ₂` (`0 ≤ t₁ ≤ t₂`) via
dominated convergence on compact state-input tubes. -/
theorem continuous_cumOutputError (hf : ContDiff ℝ 1 f) (hh : Continuous h)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_x) ↦
      cumOutputError f h u t₁ t₂ p.1 p.2) := by
  simp_rw [cumOutputError_def]
  rw [continuous_iff_continuousAt]
  rintro ⟨ξ₁₀, ξ₂₀⟩
  let F : (EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_x)) → ℝ → ℝ :=
    fun p s ↦ ‖h (controlFlow f u s t₁ p.1, u s) - h (controlFlow f u s t₁ p.2, u s)‖ ^ 2
  obtain ⟨Ru, _, hRu⟩ := hu.bddAbove_norm_Icc ht₁ ht₁₂
  have hflow_cont := continuousOn_controlFlow hf hu hflow ht₁ ht₁₂
  obtain ⟨R₁, hR₁⟩ := (isCompact_Icc.prod (isCompact_closedBall ξ₁₀ 1)).exists_bound_of_continuousOn
    (hflow_cont.mono (prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨R₂, hR₂⟩ := (isCompact_Icc.prod (isCompact_closedBall ξ₂₀ 1)).exists_bound_of_continuousOn
    (hflow_cont.mono (prod_mono Subset.rfl (subset_univ _)))
  let Rx := max R₁ R₂
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n_x)) Rx ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin n_u)) Ru) :=
    (isCompact_closedBall 0 Rx).prod (isCompact_closedBall 0 Ru)
  obtain ⟨Mh, hMh⟩ := hK.exists_bound_of_continuousOn hh.continuousOn
  let B := (2 * max Mh 0) ^ 2
  refine intervalIntegral.continuousAt_of_dominated_interval
    (F := F) (bound := fun _ ↦ B) ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun p ↦ ?_
    have hm := (intervalIntegrable_cumOutputError_integrand hf hh hu hflow ht₁ ht₁₂ p.1 p.2).1
    rw [uIoc_of_le ht₁₂]
    exact hm.aestronglyMeasurable
  · have hnhds : ball ξ₁₀ 1 ×ˢ ball ξ₂₀ 1 ∈ 𝓝 (ξ₁₀, ξ₂₀) :=
      prod_mem_nhds (ball_mem_nhds _ one_pos) (ball_mem_nhds _ one_pos)
    filter_upwards [hnhds] with p hp
    refine Eventually.of_forall fun s hs ↦ ?_
    rw [uIoc_of_le ht₁₂] at hs
    have hs_cc : s ∈ Icc t₁ t₂ := Ioc_subset_Icc_self hs
    have hx₁ : controlFlow f u s t₁ p.1 ∈ closedBall 0 Rx := by
      rw [mem_closedBall_zero_iff]
      exact (hR₁ (s, p.1) ⟨hs_cc, ball_subset_closedBall hp.1⟩).trans (le_max_left _ _)
    have hx₂ : controlFlow f u s t₁ p.2 ∈ closedBall 0 Rx := by
      rw [mem_closedBall_zero_iff]
      exact (hR₂ (s, p.2) ⟨hs_cc, ball_subset_closedBall hp.2⟩).trans (le_max_right _ _)
    have hus : u s ∈ closedBall 0 Ru := by
      simpa only [mem_closedBall_zero_iff] using hRu s hs_cc
    have h1 : ‖h (controlFlow f u s t₁ p.1, u s)‖ ≤ max Mh 0 :=
      (hMh (controlFlow f u s t₁ p.1, u s) ⟨hx₁, hus⟩).trans (le_max_left Mh 0)
    have h2 : ‖h (controlFlow f u s t₁ p.2, u s)‖ ≤ max Mh 0 :=
      (hMh (controlFlow f u s t₁ p.2, u s) ⟨hx₂, hus⟩).trans (le_max_left Mh 0)
    have hdiff : ‖h (controlFlow f u s t₁ p.1, u s) - h (controlFlow f u s t₁ p.2, u s)‖ ≤
        2 * max Mh 0 := by
      have htri := norm_sub_le (h (controlFlow f u s t₁ p.1, u s))
        (h (controlFlow f u s t₁ p.2, u s))
      have hsum : ‖h (controlFlow f u s t₁ p.1, u s)‖ +
          ‖h (controlFlow f u s t₁ p.2, u s)‖ ≤ 2 * max Mh 0 := by
        rw [two_mul]; exact add_le_add h1 h2
      exact htri.trans hsum
    have hsq : ‖h (controlFlow f u s t₁ p.1, u s) - h (controlFlow f u s t₁ p.2, u s)‖ ^ 2 ≤ B :=
      pow_le_pow_left₀ (norm_nonneg _) hdiff 2
    have hnn : 0 ≤ F p s := sq_nonneg _
    simpa only [Real.norm_of_nonneg hnn] using hsq
  · refine Eventually.of_forall fun s _ ↦ Continuous.continuousAt ?_
    have hc₁ := continuous_controlFlow_xi hf hu hflow s t₁
    have hc_out : Continuous (fun q : EuclideanSpace ℝ (Fin n_x) ↦
        h (controlFlow f u s t₁ q, u s)) :=
      hh.comp (hc₁.prodMk continuous_const)
    exact ((hc_out.comp continuous_fst).sub (hc_out.comp continuous_snd)).norm.pow 2

/-- Continuity of `ξ₂ ↦ cumOutputError f h u t₁ t₂ ξ₁ ξ₂` for fixed `ξ₁`. -/
theorem continuous_cumOutputError_right (hf : ContDiff ℝ 1 f) (hh : Continuous h)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ξ₁ : EuclideanSpace ℝ (Fin n_x)) :
    Continuous (fun ξ₂ ↦ cumOutputError f h u t₁ t₂ ξ₁ ξ₂) :=
  Continuous.comp (f := fun ξ₂ ↦ (ξ₁, ξ₂))
    (g := fun p : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_x) ↦
      cumOutputError f h u t₁ t₂ p.1 p.2)
    (continuous_cumOutputError hf hh hu hflow ht₁ ht₁₂)
    (continuous_const.prodMk continuous_id)

/-! ### Proposition 2.7 and Quantifier-Swap Counterexample -/

/-- Forward integral characterization of universality: if `u` is universal, then for every
`ξ₁ ≠ ξ₂` there exists `t ≥ 0` with `0 < cumOutputError f h u 0 t ξ₁ ξ₂`. -/
theorem IsUniversalInput.forall_exists_cumOutputError_pos (hf : ContDiff ℝ 1 f) (hh : Continuous h)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (huniv : IsUniversalInput f h u) :
    ∀ ξ₁ ξ₂, ξ₁ ≠ ξ₂ → ∃ t ≥ 0, 0 < cumOutputError f h u 0 t ξ₁ ξ₂ := by
  obtain ⟨t, ht, huniv_t⟩ := huniv
  intro ξ₁ ξ₂ hne
  obtain ⟨s, hs, hneq⟩ := huniv_t ξ₁ ξ₂ hne
  refine ⟨t + 1, by linarith, cumOutputError_pos_of_ne_at hf hh hu hflow le_rfl
    ⟨hs.1, hs.2.trans (by linarith)⟩ hneq ?_⟩
  rcases hu.2.2 s hs.1 with hR | ⟨hs_pos, hL⟩
  · exact Or.inl ⟨by linarith [hs.2], hR⟩
  · exact Or.inr ⟨hs_pos, hL⟩

/-- Uniform-horizon integral characterization of universality: `u` is universal iff there exists a
single horizon `t ≥ 0` making `cumOutputError f h u 0 t ξ₁ ξ₂ > 0` for all `ξ₁ ≠ ξ₂`. -/
theorem isUniversalInput_iff_exists_forall_cumOutputError_pos (hf : ContDiff ℝ 1 f)
    (hh : Continuous h) (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u) :
    IsUniversalInput f h u ↔
      ∃ t ≥ 0, ∀ ξ₁ ξ₂, ξ₁ ≠ ξ₂ → 0 < cumOutputError f h u 0 t ξ₁ ξ₂ := by
  constructor
  · rintro ⟨t, ht, huniv_t⟩
    refine ⟨t + 1, by linarith, fun ξ₁ ξ₂ hne ↦ ?_⟩
    obtain ⟨s, hs, hneq⟩ := huniv_t ξ₁ ξ₂ hne
    refine cumOutputError_pos_of_ne_at hf hh hu hflow le_rfl ⟨hs.1, hs.2.trans (by linarith)⟩
      hneq ?_
    rcases hu.2.2 s hs.1 with hR | ⟨hs_pos, hL⟩
    · exact Or.inl ⟨by linarith [hs.2], hR⟩
    · exact Or.inr ⟨hs_pos, hL⟩
  · rintro ⟨t, ht, hpos⟩
    exact ⟨t, ht, fun ξ₁ ξ₂ hne ↦ exists_ne_on_Icc_of_cumOutputError_pos ht (hpos ξ₁ ξ₂ hne)⟩

/-- Pointwise integral characterization of distinguishability: every distinct pair is
distinguishable using `u` iff every distinct pair eventually achieves positive cumulative output
error. -/
theorem forall_isDistinguishableUsing_iff_cumOutputError_pos (hf : ContDiff ℝ 1 f)
    (hh : Continuous h) (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u) :
    (∀ ξ₁ ξ₂, ξ₁ ≠ ξ₂ → IsDistinguishableUsing f h u ξ₁ ξ₂) ↔
      ∀ ξ₁ ξ₂, ξ₁ ≠ ξ₂ → ∃ t ≥ 0, 0 < cumOutputError f h u 0 t ξ₁ ξ₂ := by
  constructor
  · intro hdist ξ₁ ξ₂ hne
    obtain ⟨s, hs, hneq⟩ := hdist ξ₁ ξ₂ hne
    refine ⟨s + 1, by linarith, cumOutputError_pos_of_ne_at hf hh hu hflow le_rfl
      ⟨hs, by linarith⟩ hneq ?_⟩
    rcases hu.2.2 s hs with hR | ⟨hs_pos, hL⟩
    · exact Or.inl ⟨by linarith, hR⟩
    · exact Or.inr ⟨hs_pos, hL⟩
  · intro hpos ξ₁ ξ₂ hne
    obtain ⟨t, ht, hgt⟩ := hpos ξ₁ ξ₂ hne
    obtain ⟨s, hs, hneq⟩ := exists_ne_on_Icc_of_cumOutputError_pos ht hgt
    exact ⟨s, hs.1, hneq⟩

private lemma contDiff_two_min_zero_cube : ContDiff ℝ 2 (fun r : ℝ ↦ (min r 0) ^ 3) := by
  let ψ : ℝ → ℝ := fun r ↦ (min r 0) ^ 3
  let ψ₁ : ℝ → ℝ := fun r ↦ 3 * (min r 0) ^ 2
  have hderiv_ψ : ∀ r : ℝ, HasDerivAt ψ (ψ₁ r) r := fun r ↦ by
    rcases lt_trichotomy r 0 with hlt | rfl | hgt
    · have heq : ψ =ᶠ[𝓝 r] fun x ↦ x ^ 3 := by
        filter_upwards [Iio_mem_nhds hlt] with x hx; simp [ψ, min_eq_left (le_of_lt hx)]
      simpa [ψ₁, min_eq_left hlt.le] using ((hasDerivAt_pow 3 r).congr_of_eventuallyEq heq)
    · have hL : HasDerivWithinAt ψ 0 (Iic 0) 0 := by
        have heq : EqOn ψ (fun x : ℝ ↦ x ^ 3) (Iic 0) := fun x hx ↦ by simp [ψ, min_eq_left hx]
        simpa using ((hasDerivAt_pow 3 (0 : ℝ)).hasDerivWithinAt.congr heq (by simp [ψ]))
      have hR : HasDerivWithinAt ψ 0 (Ici 0) 0 := by
        have heq : EqOn ψ 0 (Ici 0) := fun x (hx : 0 ≤ x) ↦ by simp [ψ, min_eq_right hx]
        exact (hasDerivWithinAt_const 0 (Ici 0) 0).congr heq (by simp [ψ])
      simpa [ψ₁, Iic_union_Ici] using hL.union hR
    · have heq : ψ =ᶠ[𝓝 r] 0 := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx; simp [ψ, min_eq_right (le_of_lt hx)]
      simpa [ψ₁, min_eq_right hgt.le] using (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq heq
  have hderiv_ψ₁ : ∀ r : ℝ, HasDerivAt ψ₁ (6 * min r 0) r := fun r ↦ by
    rcases lt_trichotomy r 0 with hlt | rfl | hgt
    · have heq : ψ₁ =ᶠ[𝓝 r] fun x ↦ 3 * x ^ 2 := by
        filter_upwards [Iio_mem_nhds hlt] with x hx; simp [ψ₁, min_eq_left (le_of_lt hx)]
      have hd := ((hasDerivAt_pow 2 r).const_mul 3).congr_of_eventuallyEq heq
      exact hd.congr_deriv (by simp [min_eq_left hlt.le]; ring)
    · have hL : HasDerivWithinAt ψ₁ 0 (Iic 0) 0 := by
        have heq : EqOn ψ₁ (fun x : ℝ ↦ 3 * x ^ 2) (Iic 0) := fun x hx ↦ by
          simp [ψ₁, min_eq_left hx]
        simpa using (((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).hasDerivWithinAt.congr heq
          (by simp [ψ₁]))
      have hR : HasDerivWithinAt ψ₁ 0 (Ici 0) 0 := by
        have heq : EqOn ψ₁ 0 (Ici 0) := fun x (hx : 0 ≤ x) ↦ by simp [ψ₁, min_eq_right hx]
        exact (hasDerivWithinAt_const 0 (Ici 0) 0).congr heq (by simp [ψ₁])
      simpa [Iic_union_Ici] using hL.union hR
    · have heq : ψ₁ =ᶠ[𝓝 r] 0 := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx; simp [ψ₁, min_eq_right (le_of_lt hx)]
      simpa [min_eq_right hgt.le] using (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq heq
  have hc₁ : ContDiff ℝ 1 ψ₁ := contDiff_one_iff_deriv.mpr
    ⟨fun r ↦ (hderiv_ψ₁ r).differentiableAt,
      by rw [show deriv ψ₁ = fun r ↦ 6 * min r 0 from funext fun r ↦ (hderiv_ψ₁ r).deriv]; fun_prop⟩
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun r ↦ (hderiv_ψ r).differentiableAt, by simp, ?_⟩
  rwa [show deriv ψ = ψ₁ from funext fun r ↦ (hderiv_ψ r).deriv]

/-- Counterexample showing pointwise positive cumulative error does not imply universality: on
`n_x = n_u = n_y = 1`, the `C²` system `f(x, u) = -e₀`, `h(x, u) = (min (x 0) 0)³ • e₀` with
`u = 0` has global flows and satisfies `∀ ξ₁ ≠ ξ₂, ∃ t ≥ 0, 0 < cumOutputError f h u 0 t ξ₁ ξ₂`,
yet `u` is not a universal input. -/
theorem prop_universal_input_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (u : ℝ → EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ 2 f ∧ ContDiff ℝ 2 h ∧ IsPiecewiseContinuousInput u univ ∧
      HasGlobalSystemFlow f univ ∧
      (∀ ξ₁ ξ₂, ξ₁ ≠ ξ₂ → ∃ t ≥ 0, 0 < cumOutputError f h u 0 t ξ₁ ξ₂) ∧
      ¬ IsUniversalInput f h u := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ ↦ -e₀
  let h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun p ↦ ((min (p.1 0) 0) ^ 3) • e₀
  let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hf : ContDiff ℝ 2 f := contDiff_const
  have hh : ContDiff ℝ 2 h := by
    have hcoord : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        p.1 0) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).contDiff (n := (2 : ℕ∞ω))).comp contDiff_fst
    exact (contDiff_two_min_zero_cube.comp hcoord).smul contDiff_const
  have hu : IsPiecewiseContinuousInput u univ := isPiecewiseContinuousInput_const (mem_univ _)
  have hsol : ∀ (v : ℝ → EuclideanSpace ℝ (Fin 1)) {s₁ s₂ : ℝ} (_ : s₁ ≤ s₂)
      (ξ : EuclideanSpace ℝ (Fin 1)),
      IsControlSol f v s₁ s₂ ξ (fun s ↦ ξ - (s - s₁) • e₀) := fun v s₁ s₂ _ ξ ↦ by
    refine ⟨(continuous_const.sub ((continuous_id.sub continuous_const).smul
      continuous_const)).continuousOn, fun s _ ↦ ?_⟩
    simp [f, sub_eq_add_neg]
  have hsys : HasGlobalSystemFlow f univ :=
    fun v _ s₁ s₂ _ hs₁₂ ξ ↦ ⟨fun s ↦ ξ - (s - s₁) • e₀, hsol v hs₁₂ ξ⟩
  have hflow_eq : ∀ {s : ℝ} (hs : 0 ≤ s) (ξ : EuclideanSpace ℝ (Fin 1)),
      controlFlow f u s 0 ξ = ξ - s • e₀ := fun {s} hs ξ ↦ by
    simpa [sub_zero] using controlFlow_eq_of_isControlSol (hf.of_le one_le_two) hu le_rfl
      (hsol u hs ξ) s ⟨hs, le_rfl⟩
  refine ⟨f, h, u, hf, hh, hu, hsys, ?_, ?_⟩
  · refine (forall_isDistinguishableUsing_iff_cumOutputError_pos (hf.of_le one_le_two)
      hh.continuous hu (hsys u hu)).mp fun ξ₁ ξ₂ hne ↦ ?_
    have hcoord_ne : ξ₁ 0 ≠ ξ₂ 0 := fun heq ↦ hne (by ext i; rw [Subsingleton.elim i 0]; exact heq)
    let t := max (max (ξ₁ 0) (ξ₂ 0)) 0 + 1
    have ht0 : 0 ≤ t := by positivity
    refine ⟨t, ht0, ?_⟩
    rw [hflow_eq ht0 ξ₁, hflow_eq ht0 ξ₂]
    intro heq
    have hval := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq
    simp only [h, e₀, PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply, ite_true, smul_eq_mul,
      mul_one] at hval
    have hlt₁ : ξ₁ 0 - t < 0 := by
      linarith [le_max_left (ξ₁ 0) (ξ₂ 0), le_max_left (max (ξ₁ 0) (ξ₂ 0)) 0]
    have hlt₂ : ξ₂ 0 - t < 0 := by
      linarith [le_max_right (ξ₁ 0) (ξ₂ 0), le_max_left (max (ξ₁ 0) (ξ₂ 0)) 0]
    rw [min_eq_left hlt₁.le, min_eq_left hlt₂.le] at hval
    exact hcoord_ne (by linarith [(Odd.strictMono_pow (by decide : Odd 3)).injective hval])
  · rintro ⟨t, ht, huniv⟩
    have hne : (t + 1) • e₀ ≠ (t + 2) • e₀ := fun heq ↦ by
      have := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) heq
      simp [e₀] at this
    obtain ⟨s, hs, hneq⟩ := huniv ((t + 1) • e₀) ((t + 2) • e₀) hne
    rw [hflow_eq hs.1 _, hflow_eq hs.1 _] at hneq
    apply hneq
    have hc₁ : 0 ≤ (((t + 1) • e₀ - s • e₀) : EuclideanSpace ℝ (Fin 1)) 0 := by
      simp [e₀]; linarith [hs.2]
    have hc₂ : 0 ≤ (((t + 2) • e₀ - s • e₀) : EuclideanSpace ℝ (Fin 1)) 0 := by
      simp [e₀]; linarith [hs.2]
    dsimp only [h]
    rw [min_eq_right hc₁, min_eq_right hc₂]

end ClassicalObservability

/-! ## 2. Persistent Inputs, Class-$\mathcal{K}$ Minorants, and Lemma 2.10 Counterexample -/

section PersistenceAndClassK

variable {n_x n_u n_y : ℕ}
  {f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x)}
  {h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y)}
  {u : ℝ → EuclideanSpace ℝ (Fin n_u)}

/-- Persistent input trajectory: existence of a horizon `T > 0` such that at every `t ≥ T`, some
time-dependent class-`ODE.IsClassK` function `κ_t` lower-bounds `cumOutputError` globally. -/
def IsPersistentInput
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) : Prop :=
  ∃ T > 0, ∀ t ≥ T, ∃ κ, ODE.IsClassK κ ∧
    ∀ ξ₁ ξ₂, κ ‖ξ₁ - ξ₂‖ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂

theorem isPersistentInput_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) :
    IsPersistentInput f h u =
      (∃ T > 0, ∀ t ≥ T, ∃ κ, ODE.IsClassK κ ∧
        ∀ ξ₁ ξ₂, κ ‖ξ₁ - ξ₂‖ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂) := rfl

@[simp, grind =] theorem isPersistentInput_iff :
    IsPersistentInput f h u ↔
      ∃ T > 0, ∀ t ≥ T, ∃ κ, ODE.IsClassK κ ∧
        ∀ ξ₁ ξ₂, κ ‖ξ₁ - ξ₂‖ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂ := Iff.rfl

/-- Regularly persistent input trajectory: existence of a horizon `T > 0` and a time-uniform
class-`ODE.IsClassK` function `κ` lower-bounding `cumOutputError` across all `t ≥ T`. -/
def IsRegularlyPersistentInput
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) : Prop :=
  ∃ T > 0, ∃ κ, ODE.IsClassK κ ∧ ∀ t ≥ T, ∀ ξ₁ ξ₂,
    κ ‖ξ₁ - ξ₂‖ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂

theorem isRegularlyPersistentInput_def
    (f : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_x))
    (h : EuclideanSpace ℝ (Fin n_x) × EuclideanSpace ℝ (Fin n_u) → EuclideanSpace ℝ (Fin n_y))
    (u : ℝ → EuclideanSpace ℝ (Fin n_u)) :
    IsRegularlyPersistentInput f h u =
      (∃ T > 0, ∃ κ, ODE.IsClassK κ ∧ ∀ t ≥ T, ∀ ξ₁ ξ₂,
        κ ‖ξ₁ - ξ₂‖ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂) := rfl

@[simp, grind =] theorem isRegularlyPersistentInput_iff :
    IsRegularlyPersistentInput f h u ↔
      ∃ T > 0, ∃ κ, ODE.IsClassK κ ∧ ∀ t ≥ T, ∀ ξ₁ ξ₂,
        κ ‖ξ₁ - ξ₂‖ ≤ cumOutputError f h u (t - T) t ξ₁ ξ₂ := Iff.rfl

/-- Every regularly persistent input trajectory is persistent. -/
theorem IsRegularlyPersistentInput.isPersistentInput
    (hreg : IsRegularlyPersistentInput f h u) : IsPersistentInput f h u := by
  obtain ⟨T, hT, κ, hκ, hbound⟩ := hreg
  exact ⟨T, hT, fun t ht ↦ ⟨κ, hκ, hbound t ht⟩⟩

/-- General class-`ODE.IsClassK` minorant lemma for nonnegative functions separated away from `0`
on `{x | r ≤ d x}`. -/
theorem exists_isClassK_minorant {α : Type*} {d G : α → ℝ}
    (hd_nonneg : ∀ x, 0 ≤ d x) (hG_zero : ∀ x, d x = 0 → 0 ≤ G x)
    (hsep : ∀ r > 0, ∃ δ > 0, ∀ x, r ≤ d x → δ ≤ G x) :
    ∃ κ, ODE.IsClassK κ ∧ ∀ x, κ (d x) ≤ G x := by
  classical
  choose δ hδ_pos hδ_le using fun k : ℕ ↦ hsep (1 / (k + 1 : ℝ)) (by positivity)
  let c : ℕ → ℝ := fun k ↦ min (δ k) 1 * (1 / 2 : ℝ) ^ (k + 1)
  let φ : ℕ → ℝ → ℝ := fun k r ↦
    max (r - 1 / (k + 1 : ℝ)) 0 / (1 + max (r - 1 / (k + 1 : ℝ)) 0)
  let g : ℕ → ℝ → ℝ := fun k r ↦ c k * φ k r
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) := by
    simpa only [pow_succ'] using summable_geometric_two.mul_left (1 / 2 : ℝ)
  have hgeom_tsum : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
    calc
      (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = ∑' k : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
        simp_rw [pow_succ']
      _ = (1 / 2 : ℝ) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
      _ = 1 := by rw [tsum_geometric_two]; norm_num
  have hφ_bounds : ∀ k r, 0 ≤ φ k r ∧ φ k r ≤ 1 := fun k r ↦ by
    have hu : 0 ≤ max (r - 1 / (k + 1 : ℝ)) 0 := le_max_right _ _
    exact ⟨div_nonneg hu (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hc_pos : ∀ k, 0 < c k := fun k ↦ mul_pos (lt_min (hδ_pos k) one_pos) (by positivity)
  have hg_norm : ∀ k r, ‖g k r‖ ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k r ↦ by
    have hnonneg : 0 ≤ g k r := mul_nonneg (hc_pos k).le (hφ_bounds k r).1
    rw [Real.norm_of_nonneg hnonneg]
    calc
      c k * φ k r ≤ c k * 1 := mul_le_mul_of_nonneg_left (hφ_bounds k r).2 (hc_pos k).le
      _ = min (δ k) 1 * (1 / 2 : ℝ) ^ (k + 1) := mul_one _
      _ ≤ 1 * (1 / 2 : ℝ) ^ (k + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = (1 / 2 : ℝ) ^ (k + 1) := one_mul _
  have hg_sum : ∀ r, Summable (fun k ↦ g k r) := fun r ↦
    Summable.of_norm_bounded hgeom (fun k ↦ hg_norm k r)
  let κ : ℝ → ℝ := fun r ↦ ∑' k, g k r
  have hκ_cont : Continuous κ := by
    refine continuous_tsum (fun k ↦ ?_) hgeom hg_norm
    have hm_cont : Continuous (fun r : ℝ ↦ max (r - 1 / (k + 1 : ℝ)) 0) :=
      (continuous_id.sub continuous_const).max continuous_const
    exact continuous_const.mul (hm_cont.div (continuous_const.add hm_cont) fun r ↦
      by linarith [le_max_right (r - 1 / (k + 1 : ℝ)) 0])
  have hκ_zero : κ 0 = 0 := by
    have hg0 : ∀ k : ℕ, g k 0 = 0 := fun k ↦ by
      have hm : max ((0 : ℝ) - 1 / (k + 1 : ℝ)) 0 = 0 :=
        max_eq_right (sub_nonpos.mpr (by positivity))
      dsimp only [g, φ]
      rw [hm, zero_div, mul_zero]
    simp [κ, hg0]
  have hφ_mono : ∀ k, Monotone (φ k) := fun k r₁ r₂ hr ↦ by
    have hu₁ : 0 ≤ max (r₁ - 1 / (k + 1 : ℝ)) 0 := le_max_right _ _
    have hu₂ : 0 ≤ max (r₂ - 1 / (k + 1 : ℝ)) 0 := le_max_right _ _
    have hle : max (r₁ - 1 / (k + 1 : ℝ)) 0 ≤ max (r₂ - 1 / (k + 1 : ℝ)) 0 :=
      max_le_max_right 0 (sub_le_sub_right hr _)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hκ_strict : StrictMonoOn κ (Ici 0) := fun r₁ hr₁ r₂ hr₂ hlt ↦ by
    have hr₂_pos : 0 < r₂ := lt_of_le_of_lt hr₁ hlt
    obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hr₂_pos
    have hu_lt : max (r₁ - 1 / (k₀ + 1 : ℝ)) 0 < max (r₂ - 1 / (k₀ + 1 : ℝ)) 0 := by
      have hpos₂ : 0 < r₂ - 1 / (k₀ + 1 : ℝ) := sub_pos.mpr hk₀
      rw [max_eq_left hpos₂.le]
      exact max_lt (sub_lt_sub_right hlt _) hpos₂
    have hgk₀ : g k₀ r₁ < g k₀ r₂ := by
      refine mul_lt_mul_of_pos_left ?_ (hc_pos k₀)
      have hu₁ : 0 ≤ max (r₁ - 1 / (k₀ + 1 : ℝ)) 0 := le_max_right _ _
      have hu₂ : 0 ≤ max (r₂ - 1 / (k₀ + 1 : ℝ)) 0 := le_max_right _ _
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hdiff_nonneg : ∀ k, 0 ≤ g k r₂ - g k r₁ := fun k ↦
      sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hφ_mono k hlt.le) (hc_pos k).le)
    have hpos_diff : 0 < ∑' k, (g k r₂ - g k r₁) :=
      (sub_pos.mpr hgk₀).trans_le (((hg_sum r₂).sub (hg_sum r₁)).le_tsum k₀ fun k _ ↦
        hdiff_nonneg k)
    rw [((hg_sum r₂).tsum_sub (hg_sum r₁))] at hpos_diff
    linarith
  refine ⟨κ, ⟨hκ_cont.continuousOn, hκ_zero, hκ_strict⟩, fun x ↦ ?_⟩
  rcases (hd_nonneg x).eq_or_lt with hd0 | hd_pos
  · rw [← hd0, hκ_zero]; exact hG_zero x hd0.symm
  · obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt hd_pos
    have hGx_nonneg : 0 ≤ G x := (hδ_pos k₁).le.trans (hδ_le k₁ x hk₁.le)
    have hterm_le : ∀ k : ℕ, g k (d x) ≤ G x * (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
      by_cases hk : 1 / (k + 1 : ℝ) ≤ d x
      · calc
          g k (d x) ≤ c k * 1 := mul_le_mul_of_nonneg_left (hφ_bounds k (d x)).2 (hc_pos k).le
          _ ≤ δ k * (1 / 2 : ℝ) ^ (k + 1) := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ ≤ G x * (1 / 2 : ℝ) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (hδ_le k x hk) (by positivity)
      · have hm : max (d x - 1 / (k + 1 : ℝ)) 0 = 0 :=
          max_eq_right (sub_nonpos.mpr (le_of_not_ge hk))
        have hg0 : g k (d x) = 0 := by dsimp only [g, φ]; rw [hm, zero_div, mul_zero]
        rw [hg0]
        exact mul_nonneg hGx_nonneg (by positivity)
    calc
      κ (d x) ≤ ∑' k : ℕ, G x * (1 / 2 : ℝ) ^ (k + 1) :=
        (hg_sum (d x)).tsum_le_tsum hterm_le (hgeom.mul_left (G x))
      _ = G x * ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) := tsum_mul_left
      _ = G x := by rw [hgeom_tsum, mul_one]

/-- Compact-ball class-`ODE.IsClassK` minorant: any continuous function `F` on `closedBall 0 R`
with `F 0 = 0` and `F ξ > 0` for `ξ ≠ 0` admits a class-`ODE.IsClassK` radial lower bound on
`closedBall 0 R`. -/
theorem exists_isClassK_le_on_closedBall {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {F : E → ℝ} {R : ℝ} (hF_cont : ContinuousOn F (closedBall 0 R)) (hF0 : F 0 = 0)
    (hF_pos : ∀ ξ ∈ closedBall 0 R, ξ ≠ 0 → 0 < F ξ) :
    ∃ κ, ODE.IsClassK κ ∧ ∀ ξ ∈ closedBall 0 R, κ ‖ξ‖ ≤ F ξ := by
  obtain ⟨κ, hκ, hle⟩ := exists_isClassK_minorant (α := closedBall (0 : E) R)
    (d := fun x ↦ ‖x.1‖) (G := fun x ↦ F x.1)
    (fun _ ↦ norm_nonneg _)
    (fun x hx ↦ by rw [norm_eq_zero.mp hx, hF0])
    (fun r hr ↦ by
      let S := closedBall (0 : E) R ∩ {ξ : E | r ≤ ‖ξ‖}
      by_cases hne : S.Nonempty
      · have hK : IsCompact S := (isCompact_closedBall 0 R).inter_right
          (isClosed_le continuous_const continuous_norm)
        obtain ⟨ξStar, hmem, hmin⟩ := hK.exists_isMinOn hne (hF_cont.mono inter_subset_left)
        have hnz : ξStar ≠ 0 := fun h0 ↦ by
          have : r ≤ 0 := by simpa [h0] using hmem.2
          linarith
        exact ⟨F ξStar, hF_pos ξStar hmem.1 hnz, fun x hx ↦ hmin ⟨x.2, hx⟩⟩
      · exact ⟨1, one_pos, fun x hx ↦ (hne ⟨x.1, x.2, hx⟩).elim⟩)
  exact ⟨κ, hκ, fun ξ hξ ↦ hle ⟨ξ, hξ⟩⟩

/-- Two-variable off-diagonal compact-ball class-`ODE.IsClassK` minorant: if `G` is continuous
on `closedBall c R ×ˢ closedBall c R`, vanishes on the diagonal, and is strictly positive off the
diagonal, then `G (ξ₁, ξ₂) ≥ κ ‖ξ₁ - ξ₂‖` on `closedBall c R` for some `ODE.IsClassK κ`. -/
theorem exists_isClassK_le_on_closedBall_pair {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {G : E × E → ℝ} {c : E} {R : ℝ}
    (hG_cont : ContinuousOn G (closedBall c R ×ˢ closedBall c R))
    (hG_diag : ∀ ξ ∈ closedBall c R, G (ξ, ξ) = 0)
    (hG_pos : ∀ ξ₁ ∈ closedBall c R, ∀ ξ₂ ∈ closedBall c R, ξ₁ ≠ ξ₂ → 0 < G (ξ₁, ξ₂)) :
    ∃ κ, ODE.IsClassK κ ∧
      ∀ ξ₁ ∈ closedBall c R, ∀ ξ₂ ∈ closedBall c R, κ ‖ξ₁ - ξ₂‖ ≤ G (ξ₁, ξ₂) := by
  let B := closedBall c R ×ˢ closedBall c R
  obtain ⟨κ, hκ, hle⟩ := exists_isClassK_minorant (α := B)
    (d := fun p ↦ ‖p.1.1 - p.1.2‖) (G := fun p ↦ G p.1)
    (fun _ ↦ norm_nonneg _)
    (fun p hp ↦ by
      have heq : p.1.1 = p.1.2 := sub_eq_zero.mp (norm_eq_zero.mp hp)
      have hp_eq : p.1 = (p.1.1, p.1.1) := Prod.ext rfl heq.symm
      rw [hp_eq, hG_diag p.1.1 p.2.1])
    (fun r hr ↦ by
      let S := B ∩ {p : E × E | r ≤ ‖p.1 - p.2‖}
      by_cases hne : S.Nonempty
      · have hK : IsCompact S :=
          ((isCompact_closedBall c R).prod (isCompact_closedBall c R)).inter_right
            (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)
        obtain ⟨pStar, hmem, hmin⟩ := hK.exists_isMinOn hne (hG_cont.mono inter_subset_left)
        have hnz : pStar.1 ≠ pStar.2 := fun heq ↦ by
          have : r ≤ 0 := by simpa [heq] using hmem.2
          linarith
        exact ⟨G pStar, hG_pos pStar.1 hmem.1.1 pStar.2 hmem.1.2 hnz, fun p hp ↦ hmin ⟨p.2, hp⟩⟩
      · exact ⟨1, one_pos, fun p hp ↦ (hne ⟨p.1, p.2, hp⟩).elim⟩)
  exact ⟨κ, hκ, fun ξ₁ hξ₁ ξ₂ hξ₂ ↦ hle ⟨(ξ₁, ξ₂), ⟨hξ₁, hξ₂⟩⟩⟩

/-- Global radial-coercivity characterization: a function `F` with `F 0 = 0` admits a global
class-`ODE.IsClassK` radial lower bound `κ ‖ξ‖ ≤ F ξ` iff `F` is bounded away from `0` outside
every ball around the origin. -/
theorem exists_isClassK_le_iff {E : Type*} [NormedAddCommGroup E] {F : E → ℝ} (hF0 : F 0 = 0) :
    (∃ κ, ODE.IsClassK κ ∧ ∀ ξ, κ ‖ξ‖ ≤ F ξ) ↔
      ∀ r > 0, ∃ δ > 0, ∀ ξ, r ≤ ‖ξ‖ → δ ≤ F ξ := by
  constructor
  · rintro ⟨κ, hκ, hle⟩ r hr
    exact ⟨κ r, hκ.pos hr, fun ξ hξ ↦ (hκ.monotoneOn hr.le (norm_nonneg _) hξ).trans (hle ξ)⟩
  · exact exists_isClassK_minorant (fun _ ↦ norm_nonneg _)
      (fun ξ h0 ↦ by rw [norm_eq_zero.mp h0, hF0])

/-- Counterexample showing positive definiteness without coercivity admits no global class-`K`
minorant: on `EuclideanSpace ℝ (Fin 1)`, `F ξ = ‖ξ‖² / (1 + ‖ξ‖⁴)` is smooth (`C^∞`), vanishes at
`0`, and is strictly positive away from `0`, yet admits no global class-`ODE.IsClassK` radial
lower bound. -/
theorem kappa_cont_pos_def_counterexample :
    ∃ F : EuclideanSpace ℝ (Fin 1) → ℝ,
      ContDiff ℝ ∞ F ∧ F 0 = 0 ∧ (∀ ξ ≠ 0, 0 < F ξ) ∧
      ¬ ∃ κ, ODE.IsClassK κ ∧ ∀ ξ, κ ‖ξ‖ ≤ F ξ := by
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ ↦ ‖ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 4)
  have hsq : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ ‖ξ‖ ^ 2) := contDiff_norm_sq ℝ
  have hF_smooth : ContDiff ℝ ∞ F := by
    have hdiv : ContDiff ℝ ∞
        (fun ξ : EuclideanSpace ℝ (Fin 1) ↦ ‖ξ‖ ^ 2 / (1 + (‖ξ‖ ^ 2) ^ 2)) :=
      hsq.div (contDiff_const.add (hsq.pow 2)) fun ξ ↦ by positivity
    have heq : F = fun ξ : EuclideanSpace ℝ (Fin 1) ↦ ‖ξ‖ ^ 2 / (1 + (‖ξ‖ ^ 2) ^ 2) :=
      funext fun ξ ↦ by dsimp only [F]; ring
    rwa [heq]
  refine ⟨F, hF_smooth, by simp [F], fun ξ hξ ↦ div_pos (sq_pos_of_pos (norm_pos_iff.mpr hξ))
    (by positivity), ?_⟩
  rintro ⟨κ, hκ, hle⟩
  have hκ1 : 0 < κ 1 := hκ.pos one_pos
  let R := max 2 (1 / κ 1 + 1)
  have hR_ge : 2 ≤ R := le_max_left _ _
  have hR_gt : 1 / κ 1 + 1 ≤ R := le_max_right _ _
  have hR_nonneg : 0 ≤ R := by linarith [hR_ge]
  let ξ : EuclideanSpace ℝ (Fin 1) := R • EuclideanSpace.single 0 1
  have hnorm : ‖ξ‖ = R := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg hR_nonneg]
  have hmono : κ 1 ≤ κ R := hκ.monotoneOn zero_le_one hR_nonneg (by linarith [hR_ge])
  have hbound : κ ‖ξ‖ ≤ F ξ := hle ξ
  dsimp only [F] at hbound
  rw [hnorm] at hbound
  have h1 : κ 1 ≤ R ^ 2 / (1 + R ^ 4) := hmono.trans hbound
  rw [le_div_iff₀ (by positivity)] at h1
  have hinv : 1 < κ 1 * R := by
    have := (div_lt_iff₀ hκ1).mp (by linarith [hR_gt] : 1 / κ 1 < R)
    linarith
  have hR2_pos : 0 < R ^ 2 := by positivity
  have h1_lt : 2 * R ^ 2 < κ 1 * R ^ 4 := by
    have hmul1 : 1 * R < (κ 1 * R) * R := mul_lt_mul_of_pos_right hinv (by linarith [hR_ge])
    have h2 : 2 < κ 1 * R ^ 2 := by
      have : R ≤ κ 1 * R ^ 2 := by nlinarith
      linarith [hR_ge, hmul1]
    calc
      2 * R ^ 2 < (κ 1 * R ^ 2) * R ^ 2 := mul_lt_mul_of_pos_right h2 hR2_pos
      _ = κ 1 * R ^ 4 := by ring
  have hle_lt : κ 1 * R ^ 4 < κ 1 * (1 + R ^ 4) := by nlinarith [hκ1]
  linarith [sq_nonneg R]

end PersistenceAndClassK

end Papers.arxiv_2104_12328.MHE
