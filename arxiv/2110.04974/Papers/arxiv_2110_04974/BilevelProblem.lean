/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Xuan Liu, Shangzhi Zeng, Jin
   Zhang, Yixuan Zhang, "Value-Function-based Sequential Minimization for Bi-level
   Optimization", arXiv:2110.04974 (v1), https://arxiv.org/abs/2110.04974. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04974.AuxFunctions
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Logic.Function.Iterate

/-!
# Bilevel Optimization Formulations, BVFSM Approximations, and Algorithms

This module formalizes the mathematical problem formulations, value-function single-level
reformulations, regularized BVFSM subproblems, and gradient-descent algorithms from Section 1 and
Sections 3.1–3.4 of Liu, Liu, Zeng, Zhang, and Zhang (`arXiv:2110.04974v1`):

1. **Optimistic BLO and BVFSM reformulation (Section 1 & Section 3.1)**:
   - Lower-level solution set `lowerSolSet` (Eq. `\eqref{eq:1}`), lower-level optimal value
     `lowerVal`, optimistic bilevel value function `optBilevelVal` (Eq. `\eqref{eq:minvarphi}`),
     and the exact value-function constraint reformulation `optBilevelVal_eq_iInf_le_lowerVal`
     (Eq. `\eqref{eq:f*}`).
   - Regularized lower-level value function `regLowerVal` (Eq. `\eqref{eq:fmu}`) and BVFSM
     single-level approximate objective `bvfsmApproxVal` (Eq. `\eqref{eq:phimu}`), together with
     their solution sets `regLowerSolSet` (Eq. `\eqref{eq:z*}`) and `bvfsmApproxSolSet`
     (Eq. `\eqref{eq:y*}`).
2. **Gradient-descent inner solvers and outer loop (Section 3.2, Algorithms 1 & 2)**:
   - Explicit Hilbert-space gradient descent operators `bvfsmInnerZ`, `bvfsmInnerY`, hypergradient
     approximation `bvfsmHypergradApprox` (Eq. `\eqref{eq:a_g_vphi}`), inner hypergradient
     calculation `bvfsmAlg2Gradient` (Algorithm 2), and projected outer sequential minimization loop
     `bvfsmAlg1OuterLoop` (Algorithm 1).
3. **Constrained BLO extension (Section 3.3)**:
   - Constrained lower-level feasible and optimal solution sets `constrLowerFeasSet`,
     `constrLowerSolSet`, `constrLowerVal`, `constrOptBilevelVal`
     (Eq. `\eqref{eq:constrain varphi}`), regularized barrier lower value `constrRegLowerVal`,
     and constrained BVFSM objective `constrBvfsmApproxVal`, together with zero-constraint
     specialization lemmas.
4. **Pessimistic BLO extension (Section 3.4)**:
   - Pessimistic bilevel value function `pessBilevelVal` (Eq. `\eqref{eq:PBO}`), pessimistic
     BVFSM approximation `pessBvfsmApproxVal`, and exact negation dualities reducing pessimistic
     objectives to optimistic objectives with `-F`.

## Main declarations

- `Papers.arxiv_2110_04974.lowerSolSet`, `Papers.arxiv_2110_04974.lowerVal`,
  `Papers.arxiv_2110_04974.optBilevelVal`,
  `Papers.arxiv_2110_04974.optBilevelVal_eq_iInf_le_lowerVal`,
  `Papers.arxiv_2110_04974.regLowerVal`, `Papers.arxiv_2110_04974.regLowerSolSet`,
  `Papers.arxiv_2110_04974.bvfsmApproxVal`, `Papers.arxiv_2110_04974.bvfsmApproxSolSet`.
- `Papers.arxiv_2110_04974.bvfsmInnerZ`, `Papers.arxiv_2110_04974.bvfsmInnerY`,
  `Papers.arxiv_2110_04974.bvfsmHypergradApprox`,
  `Papers.arxiv_2110_04974.bvfsmAlg2Gradient`,
  `Papers.arxiv_2110_04974.bvfsmAlg1InnerLoop`,
  `Papers.arxiv_2110_04974.bvfsmAlg1OuterLoop`.
- `Papers.arxiv_2110_04974.constrLowerFeasSet`,
  `Papers.arxiv_2110_04974.constrLowerSolSet`, `Papers.arxiv_2110_04974.constrLowerVal`,
  `Papers.arxiv_2110_04974.constrOptBilevelVal`,
  `Papers.arxiv_2110_04974.constrOptBilevelVal_eq_iInf`,
  `Papers.arxiv_2110_04974.constrRegLowerVal`,
  `Papers.arxiv_2110_04974.constrBvfsmApproxVal`.
- `Papers.arxiv_2110_04974.pessBilevelVal`,
  `Papers.arxiv_2110_04974.pessBvfsmApproxVal`,
  `Papers.arxiv_2110_04974.neg_pessBilevelVal`,
  `Papers.arxiv_2110_04974.neg_pessBvfsmApproxVal`.

## Source correspondence (`draft.tex`, `arXiv:2110.04974v1`)

- Section 1 & Section 3.1 (Eqs. `\eqref{eq:1}`, `\eqref{eq:OBO}`, `\eqref{eq:minvarphi}`,
  `\eqref{eq:f*}`, `\eqref{eq:fmu}`, `\eqref{eq:phimu}`): `lowerSolSet` through
  `bvfsmApproxVal`.
- Section 3.2 (Eqs. `\eqref{eq:z*}`, `\eqref{eq:y*}`, `\eqref{eq:a_g_vphi}`, Algorithms
  `\ref{alg:outer}` & `\ref{alg:ours}`): `regLowerSolSet` through `bvfsmAlg1OuterLoop`.
- Section 3.3 (Eq. `\eqref{eq:constrain varphi}`): `constrLowerFeasSet` through
  `constrBvfsmApproxVal_zero_zero`.
- Section 3.4 (Eq. `\eqref{eq:PBO}`): `pessBilevelVal` through `neg_pessBvfsmApproxVal`.

## Formalization Notes

None in this section.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2110_04974

section OptimisticBilevel

/-- Lower-level global solution set `S(x) = argmin_y f(x, y)` from Eq. `\eqref{eq:1}`. -/
def lowerSolSet {E Y : Type*} (f : E × Y → ℝ) (x : E) : Set Y :=
  {y : Y | ∀ z : Y, f (x, y) ≤ f (x, z)}

/-- Definitional unfolding of `lowerSolSet`. -/
theorem lowerSolSet_def {E Y : Type*} (f : E × Y → ℝ) (x : E) :
    lowerSolSet f x = {y : Y | ∀ z : Y, f (x, y) ≤ f (x, z)} := rfl

@[simp, grind =]
theorem mem_lowerSolSet_iff {E Y : Type*} {f : E × Y → ℝ} {x : E} {y : Y} :
    y ∈ lowerSolSet f x ↔ ∀ z : Y, f (x, y) ≤ f (x, z) := Iff.rfl

/-- Unconstrained lower-level optimal value function `f^*(x) = inf_y f(x, y)`. -/
def lowerVal {E Y : Type*} (f : E × Y → ℝ) (x : E) : EReal :=
  ⨅ y : Y, (f (x, y) : EReal)

/-- Definitional unfolding of `lowerVal`. -/
theorem lowerVal_def {E Y : Type*} (f : E × Y → ℝ) (x : E) :
    lowerVal f x = ⨅ y : Y, (f (x, y) : EReal) := rfl

/-- Characterization of `lowerSolSet` via the value-function inequality `f(x, y) ≤ f^*(x)`. -/
theorem mem_lowerSolSet_iff_le_lowerVal {E Y : Type*} {f : E × Y → ℝ} {x : E} {y : Y} :
    y ∈ lowerSolSet f x ↔ (f (x, y) : EReal) ≤ lowerVal f x := by
  simp only [mem_lowerSolSet_iff, lowerVal_def, le_iInf_iff, EReal.coe_le_coe_iff]

/-- Characterization of `lowerSolSet` via `f(x, y) = f^*(x)`. -/
theorem mem_lowerSolSet_iff_eq_lowerVal {E Y : Type*} {f : E × Y → ℝ} {x : E} {y : Y} :
    y ∈ lowerSolSet f x ↔ (f (x, y) : EReal) = lowerVal f x :=
  ⟨fun hy ↦ le_antisymm (mem_lowerSolSet_iff_le_lowerVal.1 hy) (iInf_le _ y),
    fun heq ↦ mem_lowerSolSet_iff_le_lowerVal.2 heq.le⟩

/-- Optimistic bilevel optimal value function `φ(x) = inf_{y ∈ S(x)} F(x, y)` from
Eqs. `\eqref{eq:OBO}` and `\eqref{eq:minvarphi}`. -/
def optBilevelVal {E Y : Type*} (F f : E × Y → ℝ) (x : E) : EReal :=
  ⨅ y ∈ lowerSolSet f x, (F (x, y) : EReal)

/-- Definitional unfolding of `optBilevelVal`. -/
theorem optBilevelVal_def {E Y : Type*} (F f : E × Y → ℝ) (x : E) :
    optBilevelVal F f x = ⨅ y ∈ lowerSolSet f x, (F (x, y) : EReal) := rfl

/-- Exact single-level value-function reformulation from Eq. `\eqref{eq:f*}`:
`φ(x) = inf { F(x, y) | f(x, y) ≤ f^*(x) }`. -/
theorem optBilevelVal_eq_iInf_le_lowerVal {E Y : Type*} (F f : E × Y → ℝ) (x : E) :
    optBilevelVal F f x =
      ⨅ (y : Y) (_ : (f (x, y) : EReal) ≤ lowerVal f x), (F (x, y) : EReal) := by
  rw [optBilevelVal_def]
  simp_rw [mem_lowerSolSet_iff_le_lowerVal]

/-- Regularized lower-level optimal value function
`f_μ^*(x) = inf_y (f(x, y) + (μ / 2) * ‖y‖ ^ 2)` from Eq. `\eqref{eq:fmu}`. -/
def regLowerVal {E Y : Type*} [SeminormedAddCommGroup Y]
    (f : E × Y → ℝ) (μ : ℝ) (x : E) : EReal :=
  ⨅ y : Y, ((f (x, y) + (μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `regLowerVal`. -/
theorem regLowerVal_def {E Y : Type*} [SeminormedAddCommGroup Y]
    (f : E × Y → ℝ) (μ : ℝ) (x : E) :
    regLowerVal f μ x = ⨅ y : Y, ((f (x, y) + (μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := rfl

/-- Regularization monotonicity `f^*(x) ≤ f_μ^*(x)` for `0 ≤ μ`. -/
theorem lowerVal_le_regLowerVal {E Y : Type*} [SeminormedAddCommGroup Y]
    (f : E × Y → ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (x : E) :
    lowerVal f x ≤ regLowerVal f μ x := by
  refine le_iInf fun y ↦ (iInf_le _ y).trans (EReal.coe_le_coe_iff.2 ?_)
  have hquad : 0 ≤ (μ / 2) * ‖y‖ ^ 2 := by positivity
  linarith

/-- Regularized lower-level solution set `z_μ^*(x)` from Eq. `\eqref{eq:z*}`. -/
def regLowerSolSet {E Y : Type*} [SeminormedAddCommGroup Y]
    (f : E × Y → ℝ) (μ : ℝ) (x : E) : Set Y :=
  {y : Y | ∀ z : Y, f (x, y) + (μ / 2) * ‖y‖ ^ 2 ≤ f (x, z) + (μ / 2) * ‖z‖ ^ 2}

/-- Definitional unfolding of `regLowerSolSet`. -/
theorem regLowerSolSet_def {E Y : Type*} [SeminormedAddCommGroup Y]
    (f : E × Y → ℝ) (μ : ℝ) (x : E) :
    regLowerSolSet f μ x =
      {y : Y | ∀ z : Y, f (x, y) + (μ / 2) * ‖y‖ ^ 2 ≤ f (x, z) + (μ / 2) * ‖z‖ ^ 2} := rfl

@[simp, grind =]
theorem mem_regLowerSolSet_iff {E Y : Type*} [SeminormedAddCommGroup Y]
    {f : E × Y → ℝ} {μ : ℝ} {x : E} {y : Y} :
    y ∈ regLowerSolSet f μ x ↔
      ∀ z : Y, f (x, y) + (μ / 2) * ‖y‖ ^ 2 ≤ f (x, z) + (μ / 2) * ‖z‖ ^ 2 := Iff.rfl

/-- Evaluation of `regLowerVal f μ x` at any `z ∈ regLowerSolSet f μ x`. -/
theorem regLowerVal_eq_of_mem_regLowerSolSet {E Y : Type*} [SeminormedAddCommGroup Y]
    {f : E × Y → ℝ} {μ : ℝ} {x : E} {z : Y} (hz : z ∈ regLowerSolSet f μ x) :
    regLowerVal f μ x = ((f (x, z) + (μ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) :=
  le_antisymm (iInf_le _ z) (le_iInf fun y ↦ EReal.coe_le_coe_iff.2 (hz y))

/-- BVFSM single-level regularized objective
`φ_{μ,θ,σ}(x) = inf_y (F(x, y) + P_σ(f(x, y) - f_μ^*(x)) + (θ / 2) * ‖y‖ ^ 2)`
from Eq. `\eqref{eq:phimu}`. -/
def bvfsmApproxVal {E Y : Type*} [SeminormedAddCommGroup Y]
    (F f : E × Y → ℝ) (P : ℝ → EReal) (θ μ : ℝ) (x : E) : EReal :=
  ⨅ y : Y, ((F (x, y) : EReal) +
    erealLift P ((f (x, y) : EReal) - regLowerVal f μ x) +
    (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal))

/-- Definitional unfolding of `bvfsmApproxVal`. -/
theorem bvfsmApproxVal_def {E Y : Type*} [SeminormedAddCommGroup Y]
    (F f : E × Y → ℝ) (P : ℝ → EReal) (θ μ : ℝ) (x : E) :
    bvfsmApproxVal F f P θ μ x = ⨅ y : Y, ((F (x, y) : EReal) +
      erealLift P ((f (x, y) : EReal) - regLowerVal f μ x) +
      (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) := rfl

/-- BVFSM regularized inner minimizer set `y_{μ,θ,σ}^*(x)` from Eq. `\eqref{eq:y*}`. -/
def bvfsmApproxSolSet {E Y : Type*} [SeminormedAddCommGroup Y]
    (F f : E × Y → ℝ) (P : ℝ → EReal) (θ μ : ℝ) (x : E) : Set Y :=
  {y : Y | ∀ z : Y,
    (F (x, y) : EReal) + erealLift P ((f (x, y) : EReal) - regLowerVal f μ x) +
      (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) ≤
    (F (x, z) : EReal) + erealLift P ((f (x, z) : EReal) - regLowerVal f μ x) +
      (((θ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)}

/-- Definitional unfolding of `bvfsmApproxSolSet`. -/
theorem bvfsmApproxSolSet_def {E Y : Type*} [SeminormedAddCommGroup Y]
    (F f : E × Y → ℝ) (P : ℝ → EReal) (θ μ : ℝ) (x : E) :
    bvfsmApproxSolSet F f P θ μ x = {y : Y | ∀ z : Y,
      (F (x, y) : EReal) + erealLift P ((f (x, y) : EReal) - regLowerVal f μ x) +
        (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) ≤
      (F (x, z) : EReal) + erealLift P ((f (x, z) : EReal) - regLowerVal f μ x) +
        (((θ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)} := rfl

@[simp, grind =]
theorem mem_bvfsmApproxSolSet_iff {E Y : Type*} [SeminormedAddCommGroup Y]
    {F f : E × Y → ℝ} {P : ℝ → EReal} {θ μ : ℝ} {x : E} {y : Y} :
    y ∈ bvfsmApproxSolSet F f P θ μ x ↔ ∀ z : Y,
      (F (x, y) : EReal) + erealLift P ((f (x, y) : EReal) - regLowerVal f μ x) +
        (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) ≤
      (F (x, z) : EReal) + erealLift P ((f (x, z) : EReal) - regLowerVal f μ x) +
        (((θ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := Iff.rfl

end OptimisticBilevel

section Algorithms

/-- One step of Hilbert-space gradient descent `y - s • ∇g(y)`. -/
def gradDescentStep {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (g : Y → ℝ) (s : ℝ) (y : Y) : Y :=
  y - s • gradient g y

/-- Definitional unfolding of `gradDescentStep`. -/
theorem gradDescentStep_def {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (g : Y → ℝ) (s : ℝ) (y : Y) :
    gradDescentStep g s y = y - s • gradient g y := rfl

/-- `T`-step Hilbert-space gradient descent `(gradDescentStep g s)^[T] y₀`. -/
def gradDescentIter {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (g : Y → ℝ) (s : ℝ) (T : ℕ) (y₀ : Y) : Y :=
  (gradDescentStep g s)^[T] y₀

/-- Definitional unfolding of `gradDescentIter`. -/
theorem gradDescentIter_def {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (g : Y → ℝ) (s : ℝ) (T : ℕ) (y₀ : Y) :
    gradDescentIter g s T y₀ = (gradDescentStep g s)^[T] y₀ := rfl

/-- Step 1 of Algorithm 2: `T_z`-step gradient descent on
`y ↦ f(x, y) + (μ / 2) * ‖y‖ ^ 2` to compute `z_{k,l}^{T_z}`. -/
def bvfsmInnerZ {E Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (f : E × Y → ℝ) (μ s_z : ℝ) (T_z : ℕ) (x : E) (z₀ : Y) : Y :=
  gradDescentIter (fun y ↦ f (x, y) + (μ / 2) * ‖y‖ ^ 2) s_z T_z z₀

/-- Definitional unfolding of `bvfsmInnerZ`. -/
theorem bvfsmInnerZ_def {E Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (f : E × Y → ℝ) (μ s_z : ℝ) (T_z : ℕ) (x : E) (z₀ : Y) :
    bvfsmInnerZ f μ s_z T_z x z₀ =
      gradDescentIter (fun y ↦ f (x, y) + (μ / 2) * ‖y‖ ^ 2) s_z T_z z₀ := rfl

/-- Step 2 of Algorithm 2: `T_y`-step gradient descent on
`y ↦ F(x, y) + (P(f(x, y) - f_z)).toReal + (θ / 2) * ‖y‖ ^ 2` to compute `y_{k,l}^{T_y}`. -/
def bvfsmInnerY {E Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (F f : E × Y → ℝ) (P : ℝ → EReal) (θ s_y : ℝ) (T_y : ℕ)
    (x : E) (f_z : ℝ) (y₀ : Y) : Y :=
  gradDescentIter
    (fun y ↦ F (x, y) + (P (f (x, y) - f_z)).toReal + (θ / 2) * ‖y‖ ^ 2) s_y T_y y₀

/-- Definitional unfolding of `bvfsmInnerY`. -/
theorem bvfsmInnerY_def {E Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (F f : E × Y → ℝ) (P : ℝ → EReal) (θ s_y : ℝ) (T_y : ℕ)
    (x : E) (f_z : ℝ) (y₀ : Y) :
    bvfsmInnerY F f P θ s_y T_y x f_z y₀ =
      gradDescentIter
        (fun y ↦ F (x, y) + (P (f (x, y) - f_z)).toReal + (θ / 2) * ‖y‖ ^ 2) s_y T_y y₀ := rfl

/-- Step 3 of Algorithm 2 (`\label{alg:ours}`, Eq. `\eqref{eq:a_g_vphi}`): hypergradient estimate
at `x` using approximate inner solutions `y` and `z` with `f_z = f(x, z) + (μ / 2) * ‖z‖ ^ 2`. -/
def bvfsmHypergradApprox {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F f : E × Y → ℝ) (P : ℝ → EReal) (x : E) (y z : Y) (f_z : ℝ) : E :=
  gradient (fun u ↦ F (u, y)) x +
    deriv (fun ω ↦ (P ω).toReal) (f (x, y) - f_z) •
      (gradient (fun u ↦ f (u, y)) x - gradient (fun u ↦ f (u, z)) x)

/-- Definitional unfolding of `bvfsmHypergradApprox`. -/
theorem bvfsmHypergradApprox_def {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F f : E × Y → ℝ) (P : ℝ → EReal) (x : E) (y z : Y) (f_z : ℝ) :
    bvfsmHypergradApprox F f P x y z f_z =
      gradient (fun u ↦ F (u, y)) x +
        deriv (fun ω ↦ (P ω).toReal) (f (x, y) - f_z) •
          (gradient (fun u ↦ f (u, y)) x - gradient (fun u ↦ f (u, z)) x) := rfl

/-- Complete Algorithm 2 hypergradient oracle for stage parameters `(μ, θ, P)`
and inner step sizes/counts `(s_z, T_z, s_y, T_y)`. -/
def bvfsmAlg2Gradient {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F f : E × Y → ℝ) (P : ℝ → EReal) (μ θ s_z s_y : ℝ) (T_z T_y : ℕ)
    (z₀ y₀ : Y) (x : E) : E :=
  let z := bvfsmInnerZ f μ s_z T_z x z₀
  let f_z := f (x, z) + (μ / 2) * ‖z‖ ^ 2
  let y := bvfsmInnerY F f P θ s_y T_y x f_z y₀
  bvfsmHypergradApprox F f P x y z f_z

/-- Definitional unfolding of `bvfsmAlg2Gradient`. -/
theorem bvfsmAlg2Gradient_def {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F f : E × Y → ℝ) (P : ℝ → EReal) (μ θ s_z s_y : ℝ) (T_z T_y : ℕ)
    (z₀ y₀ : Y) (x : E) :
    bvfsmAlg2Gradient F f P μ θ s_z s_y T_z T_y z₀ y₀ x =
      let z := bvfsmInnerZ f μ s_z T_z x z₀
      let f_z := f (x, z) + (μ / 2) * ‖z‖ ^ 2
      let y := bvfsmInnerY F f P θ s_y T_y x f_z y₀
      bvfsmHypergradApprox F f P x y z f_z := rfl

/-- Inner `L`-step projected gradient loop of Algorithm 1 for fixed outer
stage parameters. -/
def bvfsmAlg1InnerLoop {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F f : E × Y → ℝ) (projX : E → E) (P : ℝ → EReal)
    (μ θ α s_z s_y : ℝ) (L T_z T_y : ℕ) (z₀ y₀ : Y) (x₀ : E) : E :=
  (fun x ↦ projX (x - α • bvfsmAlg2Gradient F f P μ θ s_z s_y T_z T_y z₀ y₀ x))^[L] x₀

/-- Definitional unfolding of `bvfsmAlg1InnerLoop`. -/
theorem bvfsmAlg1InnerLoop_def {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F f : E × Y → ℝ) (projX : E → E) (P : ℝ → EReal)
    (μ θ α s_z s_y : ℝ) (L T_z T_y : ℕ) (z₀ y₀ : Y) (x₀ : E) :
    bvfsmAlg1InnerLoop F f projX P μ θ α s_z s_y L T_z T_y z₀ y₀ x₀ =
      (fun x ↦ projX (x - α • bvfsmAlg2Gradient F f P μ θ s_z s_y T_z T_y z₀ y₀ x))^[L] x₀ :=
  rfl

/-- Outer `K`-stage sequential minimization loop of Algorithm 1 along a
parameter schedule `k ↦ (μ k, θ k, P k)`. -/
def bvfsmAlg1OuterLoop {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F f : E × Y → ℝ) (projX : E → E) (P : ℕ → ℝ → EReal)
    (μ θ : ℕ → ℝ) (α s_z s_y : ℝ) (L T_z T_y : ℕ) (z₀ y₀ : Y) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 =>
    bvfsmAlg1InnerLoop F f projX (P k) (μ k) (θ k) α s_z s_y L T_z T_y z₀ y₀
      (bvfsmAlg1OuterLoop F f projX P μ θ α s_z s_y L T_z T_y z₀ y₀ x₀ k)

@[simp, grind =]
theorem bvfsmAlg1OuterLoop_zero {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F f : E × Y → ℝ) (projX : E → E) (P : ℕ → ℝ → EReal)
    (μ θ : ℕ → ℝ) (α s_z s_y : ℝ) (L T_z T_y : ℕ) (z₀ y₀ : Y) (x₀ : E) :
    bvfsmAlg1OuterLoop F f projX P μ θ α s_z s_y L T_z T_y z₀ y₀ x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem bvfsmAlg1OuterLoop_succ {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (F f : E × Y → ℝ) (projX : E → E) (P : ℕ → ℝ → EReal)
    (μ θ : ℕ → ℝ) (α s_z s_y : ℝ) (L T_z T_y : ℕ) (z₀ y₀ : Y) (x₀ : E) (k : ℕ) :
    bvfsmAlg1OuterLoop F f projX P μ θ α s_z s_y L T_z T_y z₀ y₀ x₀ (k + 1) =
      bvfsmAlg1InnerLoop F f projX (P k) (μ k) (θ k) α s_z s_y L T_z T_y z₀ y₀
        (bvfsmAlg1OuterLoop F f projX P μ θ α s_z s_y L T_z T_y z₀ y₀ x₀ k) := rfl

end Algorithms

section ConstrainedBilevel

/-- Constrained lower-level feasible set `{y | ∀ j', h j' (x, y) ≤ 0}` from Section 3.3. -/
def constrLowerFeasSet {E Y : Type*} {J' : ℕ} (h : Fin J' → E × Y → ℝ) (x : E) : Set Y :=
  {y : Y | ∀ j', h j' (x, y) ≤ 0}

/-- Definitional unfolding of `constrLowerFeasSet`. -/
theorem constrLowerFeasSet_def {E Y : Type*} {J' : ℕ} (h : Fin J' → E × Y → ℝ) (x : E) :
    constrLowerFeasSet h x = {y : Y | ∀ j', h j' (x, y) ≤ 0} := rfl

@[simp, grind =]
theorem mem_constrLowerFeasSet_iff {E Y : Type*} {J' : ℕ}
    {h : Fin J' → E × Y → ℝ} {x : E} {y : Y} :
    y ∈ constrLowerFeasSet h x ↔ ∀ j', h j' (x, y) ≤ 0 := Iff.rfl

/-- Constrained lower-level optimal solution set `S(x)` from Section 3.3. -/
def constrLowerSolSet {E Y : Type*} {J' : ℕ}
    (f : E × Y → ℝ) (h : Fin J' → E × Y → ℝ) (x : E) : Set Y :=
  {y ∈ constrLowerFeasSet h x | ∀ z ∈ constrLowerFeasSet h x, f (x, y) ≤ f (x, z)}

/-- Definitional unfolding of `constrLowerSolSet`. -/
theorem constrLowerSolSet_def {E Y : Type*} {J' : ℕ}
    (f : E × Y → ℝ) (h : Fin J' → E × Y → ℝ) (x : E) :
    constrLowerSolSet f h x =
      {y ∈ constrLowerFeasSet h x | ∀ z ∈ constrLowerFeasSet h x, f (x, y) ≤ f (x, z)} := rfl

@[simp, grind =]
theorem mem_constrLowerSolSet_iff {E Y : Type*} {J' : ℕ}
    {f : E × Y → ℝ} {h : Fin J' → E × Y → ℝ} {x : E} {y : Y} :
    y ∈ constrLowerSolSet f h x ↔
      (∀ j', h j' (x, y) ≤ 0) ∧ ∀ z : Y, (∀ j', h j' (x, z) ≤ 0) → f (x, y) ≤ f (x, z) :=
  Iff.rfl

/-- Constrained lower-level value function `f^*(x) = inf { f(x, y) | ∀ j', h_{j'}(x, y) ≤ 0 }`. -/
def constrLowerVal {E Y : Type*} {J' : ℕ}
    (f : E × Y → ℝ) (h : Fin J' → E × Y → ℝ) (x : E) : EReal :=
  ⨅ y ∈ constrLowerFeasSet h x, (f (x, y) : EReal)

/-- Definitional unfolding of `constrLowerVal`. -/
theorem constrLowerVal_def {E Y : Type*} {J' : ℕ}
    (f : E × Y → ℝ) (h : Fin J' → E × Y → ℝ) (x : E) :
    constrLowerVal f h x = ⨅ y ∈ constrLowerFeasSet h x, (f (x, y) : EReal) := rfl

/-- Characterization of `constrLowerSolSet` via `f(x, y) ≤ f^*(x)` and LL feasibility. -/
theorem mem_constrLowerSolSet_iff_le_constrLowerVal {E Y : Type*} {J' : ℕ}
    {f : E × Y → ℝ} {h : Fin J' → E × Y → ℝ} {x : E} {y : Y} :
    y ∈ constrLowerSolSet f h x ↔
      (f (x, y) : EReal) ≤ constrLowerVal f h x ∧ ∀ j', h j' (x, y) ≤ 0 := by
  simp only [mem_constrLowerSolSet_iff, constrLowerVal_def, mem_constrLowerFeasSet_iff,
    le_iInf_iff, EReal.coe_le_coe_iff]
  tauto

/-- Constrained optimistic bilevel optimal value function `φ(x)` from Section 3.3. -/
def constrOptBilevelVal {E Y : Type*} {J J' : ℕ}
    (F f : E × Y → ℝ) (H : Fin J → E × Y → ℝ) (h : Fin J' → E × Y → ℝ) (x : E) : EReal :=
  ⨅ (y : Y) (_ : (∀ j, H j (x, y) ≤ 0) ∧ y ∈ constrLowerSolSet f h x), (F (x, y) : EReal)

/-- Definitional unfolding of `constrOptBilevelVal`. -/
theorem constrOptBilevelVal_def {E Y : Type*} {J J' : ℕ}
    (F f : E × Y → ℝ) (H : Fin J → E × Y → ℝ) (h : Fin J' → E × Y → ℝ) (x : E) :
    constrOptBilevelVal F f H h x =
      ⨅ (y : Y) (_ : (∀ j, H j (x, y) ≤ 0) ∧ y ∈ constrLowerSolSet f h x),
        (F (x, y) : EReal) := rfl

/-- Exact single-level value-function reformulation from Eq. `\eqref{eq:constrain varphi}`:
`φ(x) = inf { F(x, y) | ∀ j, H_j(x, y) ≤ 0, f(x, y) ≤ f^*(x), ∀ j', h_{j'}(x, y) ≤ 0 }`. -/
theorem constrOptBilevelVal_eq_iInf {E Y : Type*} {J J' : ℕ}
    (F f : E × Y → ℝ) (H : Fin J → E × Y → ℝ) (h : Fin J' → E × Y → ℝ) (x : E) :
    constrOptBilevelVal F f H h x =
      ⨅ (y : Y) (_ : (∀ j, H j (x, y) ≤ 0) ∧ (f (x, y) : EReal) ≤ constrLowerVal f h x ∧
        ∀ j', h j' (x, y) ≤ 0), (F (x, y) : EReal) := by
  rw [constrOptBilevelVal_def]
  simp_rw [mem_constrLowerSolSet_iff_le_constrLowerVal]

/-- Constrained regularized barrier lower-level value function `f_{μ, σ_B}^*(x)` from
Section 3.3. -/
def constrRegLowerVal {E Y : Type*} [SeminormedAddCommGroup Y] {J' : ℕ}
    (f : E × Y → ℝ) (h : Fin J' → E × Y → ℝ) (P_B : ℝ → EReal) (μ : ℝ) (x : E) : EReal :=
  ⨅ y : Y, ((f (x, y) : EReal) + (∑ j' : Fin J', P_B (h j' (x, y))) +
    (((μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal))

/-- Definitional unfolding of `constrRegLowerVal`. -/
theorem constrRegLowerVal_def {E Y : Type*} [SeminormedAddCommGroup Y] {J' : ℕ}
    (f : E × Y → ℝ) (h : Fin J' → E × Y → ℝ) (P_B : ℝ → EReal) (μ : ℝ) (x : E) :
    constrRegLowerVal f h P_B μ x =
      ⨅ y : Y, ((f (x, y) : EReal) + (∑ j' : Fin J', P_B (h j' (x, y))) +
        (((μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) := rfl

/-- Regularized lower-level solution set `z_{μ, σ_B}^*(x)` for constrained BLO. -/
def constrRegLowerSolSet {E Y : Type*} [SeminormedAddCommGroup Y] {J' : ℕ}
    (f : E × Y → ℝ) (h : Fin J' → E × Y → ℝ) (P_B : ℝ → EReal) (μ : ℝ) (x : E) : Set Y :=
  {y : Y | ∀ z : Y,
    (f (x, y) : EReal) + (∑ j' : Fin J', P_B (h j' (x, y))) +
      (((μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) ≤
    (f (x, z) : EReal) + (∑ j' : Fin J', P_B (h j' (x, z))) +
      (((μ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)}

/-- Definitional unfolding of `constrRegLowerSolSet`. -/
theorem constrRegLowerSolSet_def {E Y : Type*} [SeminormedAddCommGroup Y] {J' : ℕ}
    (f : E × Y → ℝ) (h : Fin J' → E × Y → ℝ) (P_B : ℝ → EReal) (μ : ℝ) (x : E) :
    constrRegLowerSolSet f h P_B μ x = {y : Y | ∀ z : Y,
      (f (x, y) : EReal) + (∑ j' : Fin J', P_B (h j' (x, y))) +
        (((μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) ≤
      (f (x, z) : EReal) + (∑ j' : Fin J', P_B (h j' (x, z))) +
        (((μ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)} := rfl

@[simp, grind =]
theorem mem_constrRegLowerSolSet_iff {E Y : Type*} [SeminormedAddCommGroup Y] {J' : ℕ}
    {f : E × Y → ℝ} {h : Fin J' → E × Y → ℝ} {P_B : ℝ → EReal} {μ : ℝ} {x : E} {y : Y} :
    y ∈ constrRegLowerSolSet f h P_B μ x ↔ ∀ z : Y,
      (f (x, y) : EReal) + (∑ j' : Fin J', P_B (h j' (x, y))) +
        (((μ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) ≤
      (f (x, z) : EReal) + (∑ j' : Fin J', P_B (h j' (x, z))) +
        (((μ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := Iff.rfl

/-- Constrained BVFSM regularized single-level value function `φ_{μ,θ,σ}(x)` from Section 3.3. -/
def constrBvfsmApproxVal {E Y : Type*} [SeminormedAddCommGroup Y] {J J' : ℕ}
    (F f : E × Y → ℝ) (H : Fin J → E × Y → ℝ) (h : Fin J' → E × Y → ℝ)
    (P_B P_H P_h P_f : ℝ → EReal) (θ μ : ℝ) (x : E) : EReal :=
  ⨅ y : Y, ((F (x, y) : EReal) +
    (∑ j : Fin J, P_H (H j (x, y))) +
    (∑ j' : Fin J', P_h (h j' (x, y))) +
    erealLift P_f ((f (x, y) : EReal) - constrRegLowerVal f h P_B μ x) +
    (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal))

/-- Definitional unfolding of `constrBvfsmApproxVal`. -/
theorem constrBvfsmApproxVal_def {E Y : Type*} [SeminormedAddCommGroup Y] {J J' : ℕ}
    (F f : E × Y → ℝ) (H : Fin J → E × Y → ℝ) (h : Fin J' → E × Y → ℝ)
    (P_B P_H P_h P_f : ℝ → EReal) (θ μ : ℝ) (x : E) :
    constrBvfsmApproxVal F f H h P_B P_H P_h P_f θ μ x =
      ⨅ y : Y, ((F (x, y) : EReal) +
        (∑ j : Fin J, P_H (H j (x, y))) +
        (∑ j' : Fin J', P_h (h j' (x, y))) +
        erealLift P_f ((f (x, y) : EReal) - constrRegLowerVal f h P_B μ x) +
        (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) := rfl

/-- Constrained BVFSM regularized inner minimizer set `y_{μ,θ,σ}^*(x)` from Section 3.3. -/
def constrBvfsmApproxSolSet {E Y : Type*} [SeminormedAddCommGroup Y] {J J' : ℕ}
    (F f : E × Y → ℝ) (H : Fin J → E × Y → ℝ) (h : Fin J' → E × Y → ℝ)
    (P_B P_H P_h P_f : ℝ → EReal) (θ μ : ℝ) (x : E) : Set Y :=
  {y : Y | ∀ z : Y,
    (F (x, y) : EReal) + (∑ j : Fin J, P_H (H j (x, y))) +
      (∑ j' : Fin J', P_h (h j' (x, y))) +
      erealLift P_f ((f (x, y) : EReal) - constrRegLowerVal f h P_B μ x) +
      (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) ≤
    (F (x, z) : EReal) + (∑ j : Fin J, P_H (H j (x, z))) +
      (∑ j' : Fin J', P_h (h j' (x, z))) +
      erealLift P_f ((f (x, z) : EReal) - constrRegLowerVal f h P_B μ x) +
      (((θ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)}

/-- Definitional unfolding of `constrBvfsmApproxSolSet`. -/
theorem constrBvfsmApproxSolSet_def {E Y : Type*} [SeminormedAddCommGroup Y] {J J' : ℕ}
    (F f : E × Y → ℝ) (H : Fin J → E × Y → ℝ) (h : Fin J' → E × Y → ℝ)
    (P_B P_H P_h P_f : ℝ → EReal) (θ μ : ℝ) (x : E) :
    constrBvfsmApproxSolSet F f H h P_B P_H P_h P_f θ μ x = {y : Y | ∀ z : Y,
      (F (x, y) : EReal) + (∑ j : Fin J, P_H (H j (x, y))) +
        (∑ j' : Fin J', P_h (h j' (x, y))) +
        erealLift P_f ((f (x, y) : EReal) - constrRegLowerVal f h P_B μ x) +
        (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) ≤
      (F (x, z) : EReal) + (∑ j : Fin J, P_H (H j (x, z))) +
        (∑ j' : Fin J', P_h (h j' (x, z))) +
        erealLift P_f ((f (x, z) : EReal) - constrRegLowerVal f h P_B μ x) +
        (((θ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)} := rfl

@[simp, grind =]
theorem mem_constrBvfsmApproxSolSet_iff {E Y : Type*} [SeminormedAddCommGroup Y] {J J' : ℕ}
    {F f : E × Y → ℝ} {H : Fin J → E × Y → ℝ} {h : Fin J' → E × Y → ℝ}
    {P_B P_H P_h P_f : ℝ → EReal} {θ μ : ℝ} {x : E} {y : Y} :
    y ∈ constrBvfsmApproxSolSet F f H h P_B P_H P_h P_f θ μ x ↔ ∀ z : Y,
      (F (x, y) : EReal) + (∑ j : Fin J, P_H (H j (x, y))) +
        (∑ j' : Fin J', P_h (h j' (x, y))) +
        erealLift P_f ((f (x, y) : EReal) - constrRegLowerVal f h P_B μ x) +
        (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) ≤
      (F (x, z) : EReal) + (∑ j : Fin J, P_H (H j (x, z))) +
        (∑ j' : Fin J', P_h (h j' (x, z))) +
        erealLift P_f ((f (x, z) : EReal) - constrRegLowerVal f h P_B μ x) +
        (((θ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := Iff.rfl

/-- Zero-constraint specialization `constrLowerSolSet f h x = lowerSolSet f x` when `J' = 0`. -/
@[simp]
theorem constrLowerSolSet_zero {E Y : Type*}
    (f : E × Y → ℝ) (h : Fin 0 → E × Y → ℝ) (x : E) :
    constrLowerSolSet f h x = lowerSolSet f x := by
  ext y
  simp

/-- Zero-constraint specialization `constrOptBilevelVal F f H h x = optBilevelVal F f x`
when `J = 0` and `J' = 0`. -/
@[simp]
theorem constrOptBilevelVal_zero_zero {E Y : Type*}
    (F f : E × Y → ℝ) (H : Fin 0 → E × Y → ℝ) (h : Fin 0 → E × Y → ℝ) (x : E) :
    constrOptBilevelVal F f H h x = optBilevelVal F f x := by
  simp [constrOptBilevelVal_def, optBilevelVal_def]

/-- Zero-constraint specialization `constrRegLowerVal f h P_B μ x = regLowerVal f μ x`
when `J' = 0`. -/
@[simp]
theorem constrRegLowerVal_zero {E Y : Type*} [SeminormedAddCommGroup Y]
    (f : E × Y → ℝ) (h : Fin 0 → E × Y → ℝ) (P_B : ℝ → EReal) (μ : ℝ) (x : E) :
    constrRegLowerVal f h P_B μ x = regLowerVal f μ x := by
  simp only [constrRegLowerVal_def, regLowerVal_def, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, ← EReal.coe_add]

/-- Zero-constraint specialization `constrBvfsmApproxVal F f H h P_B P_H P_h P_f θ μ x =
bvfsmApproxVal F f P_f θ μ x` when `J = 0` and `J' = 0`. -/
@[simp]
theorem constrBvfsmApproxVal_zero_zero {E Y : Type*} [SeminormedAddCommGroup Y]
    (F f : E × Y → ℝ) (H : Fin 0 → E × Y → ℝ) (h : Fin 0 → E × Y → ℝ)
    (P_B P_H P_h P_f : ℝ → EReal) (θ μ : ℝ) (x : E) :
    constrBvfsmApproxVal F f H h P_B P_H P_h P_f θ μ x = bvfsmApproxVal F f P_f θ μ x := by
  simp [constrBvfsmApproxVal_def, bvfsmApproxVal_def]

end ConstrainedBilevel

section PessimisticBilevel

/-- Pessimistic bilevel optimal value function `φ^p(x) = sup_{y ∈ S(x)} F(x, y)` from
Eq. `\eqref{eq:PBO}`. -/
def pessBilevelVal {E Y : Type*} (F f : E × Y → ℝ) (x : E) : EReal :=
  ⨆ y ∈ lowerSolSet f x, (F (x, y) : EReal)

/-- Definitional unfolding of `pessBilevelVal`. -/
theorem pessBilevelVal_def {E Y : Type*} (F f : E × Y → ℝ) (x : E) :
    pessBilevelVal F f x = ⨆ y ∈ lowerSolSet f x, (F (x, y) : EReal) := rfl

/-- Pessimistic BVFSM regularized single-level value function
`φ^p_{μ,θ,σ}(x) = sup_y (F(x, y) - P_σ(f(x, y) - f_μ^*(x)) - (θ / 2) * ‖y‖ ^ 2)`
from Section 3.4. -/
def pessBvfsmApproxVal {E Y : Type*} [SeminormedAddCommGroup Y]
    (F f : E × Y → ℝ) (P : ℝ → EReal) (θ μ : ℝ) (x : E) : EReal :=
  ⨆ y : Y, ((F (x, y) : EReal) -
    erealLift P ((f (x, y) : EReal) - regLowerVal f μ x) -
    (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal))

/-- Definitional unfolding of `pessBvfsmApproxVal`. -/
theorem pessBvfsmApproxVal_def {E Y : Type*} [SeminormedAddCommGroup Y]
    (F f : E × Y → ℝ) (P : ℝ → EReal) (θ μ : ℝ) (x : E) :
    pessBvfsmApproxVal F f P θ μ x = ⨆ y : Y, ((F (x, y) : EReal) -
      erealLift P ((f (x, y) : EReal) - regLowerVal f μ x) -
      (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) := rfl

/-- Pessimistic BVFSM regularized inner maximizer set `argmax_y (...)` from Section 3.4. -/
def pessBvfsmApproxSolSet {E Y : Type*} [SeminormedAddCommGroup Y]
    (F f : E × Y → ℝ) (P : ℝ → EReal) (θ μ : ℝ) (x : E) : Set Y :=
  {y : Y | ∀ z : Y,
    (F (x, z) : EReal) - erealLift P ((f (x, z) : EReal) - regLowerVal f μ x) -
      (((θ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) ≤
    (F (x, y) : EReal) - erealLift P ((f (x, y) : EReal) - regLowerVal f μ x) -
      (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)}

/-- Definitional unfolding of `pessBvfsmApproxSolSet`. -/
theorem pessBvfsmApproxSolSet_def {E Y : Type*} [SeminormedAddCommGroup Y]
    (F f : E × Y → ℝ) (P : ℝ → EReal) (θ μ : ℝ) (x : E) :
    pessBvfsmApproxSolSet F f P θ μ x = {y : Y | ∀ z : Y,
      (F (x, z) : EReal) - erealLift P ((f (x, z) : EReal) - regLowerVal f μ x) -
        (((θ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) ≤
      (F (x, y) : EReal) - erealLift P ((f (x, y) : EReal) - regLowerVal f μ x) -
        (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal)} := rfl

@[simp, grind =]
theorem mem_pessBvfsmApproxSolSet_iff {E Y : Type*} [SeminormedAddCommGroup Y]
    {F f : E × Y → ℝ} {P : ℝ → EReal} {θ μ : ℝ} {x : E} {y : Y} :
    y ∈ pessBvfsmApproxSolSet F f P θ μ x ↔ ∀ z : Y,
      (F (x, z) : EReal) - erealLift P ((f (x, z) : EReal) - regLowerVal f μ x) -
        (((θ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) ≤
      (F (x, y) : EReal) - erealLift P ((f (x, y) : EReal) - regLowerVal f μ x) -
        (((θ / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := Iff.rfl

private lemma ereal_neg_coe_sub_sub_coe (a : ℝ) (p : EReal) (q : ℝ) :
    -((a : EReal) - p - (q : EReal)) = ((-a : ℝ) : EReal) + p + (q : EReal) := by
  induction p with
  | bot => simp [sub_eq_add_neg]
  | coe r =>
    rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add]
    congr 1
    ring
  | top => simp [sub_eq_add_neg]

/-- Exact negation duality between pessimistic and optimistic bilevel value functions:
`-φ^p(x) = inf_{y ∈ S(x)} (-F(x, y))`. -/
theorem neg_pessBilevelVal {E Y : Type*} (F f : E × Y → ℝ) (x : E) :
    -pessBilevelVal F f x = optBilevelVal (fun p ↦ -F p) f x := by
  rw [pessBilevelVal_def, optBilevelVal_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun y hy ↦ ?_
    rw [EReal.coe_neg]
    exact EReal.neg_le_neg_iff.2
      (le_iSup₂ (f := fun z (_ : z ∈ lowerSolSet f x) ↦ (F (x, z) : EReal)) y hy)
  · rw [← neg_neg (⨅ y ∈ lowerSolSet f x, ((-F (x, y) : ℝ) : EReal))]
    refine EReal.neg_le_neg_iff.2 (iSup₂_le fun y hy ↦ ?_)
    have hcoe : (F (x, y) : EReal) = -((-F (x, y) : ℝ) : EReal) := by simp
    rw [hcoe]
    exact EReal.neg_le_neg_iff.2
      (iInf₂_le (f := fun z (_ : z ∈ lowerSolSet f x) ↦ ((-F (x, z) : ℝ) : EReal)) y hy)

/-- Exact negation duality between pessimistic and optimistic BVFSM approximations:
`-φ^p_{μ,θ,σ}(x)` equals the optimistic BVFSM approximation with UL objective `-F`. -/
theorem neg_pessBvfsmApproxVal {E Y : Type*} [SeminormedAddCommGroup Y]
    (F f : E × Y → ℝ) (P : ℝ → EReal) (θ μ : ℝ) (x : E) :
    -pessBvfsmApproxVal F f P θ μ x = bvfsmApproxVal (fun p ↦ -F p) f P θ μ x := by
  rw [pessBvfsmApproxVal_def, bvfsmApproxVal_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun y ↦ ?_
    have hle := le_iSup (fun z : Y ↦ (F (x, z) : EReal) -
      erealLift P ((f (x, z) : EReal) - regLowerVal f μ x) -
      (((θ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) y
    have hneg := EReal.neg_le_neg_iff.2 hle
    rwa [ereal_neg_coe_sub_sub_coe] at hneg
  · rw [← neg_neg (⨅ y : Y, _)]
    refine EReal.neg_le_neg_iff.2 (iSup_le fun y ↦ ?_)
    have hle := iInf_le (fun z : Y ↦ ((-F (x, z) : ℝ) : EReal) +
      erealLift P ((f (x, z) : EReal) - regLowerVal f μ x) +
      (((θ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)) y
    have hneg := EReal.neg_le_neg_iff.2 hle
    have hid := ereal_neg_coe_sub_sub_coe (F (x, y))
      (erealLift P ((f (x, y) : EReal) - regLowerVal f μ x)) ((θ / 2) * ‖y‖ ^ 2)
    rwa [← hid, neg_neg] at hneg

end PessimisticBilevel

end Papers.arxiv_2110_04974
