/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamín A. Itzá-Ortiz, Raúl
   Villafuerte-Segura, Eduardo Alvarado-Santos, "Delay-dependent and delay-independent stability
   of Cournot duopoly model with tax evasion and time-delay", arXiv:2103.02719 (v1),
   https://arxiv.org/abs/2103.02719, DOI: https://doi.org/10.1016/j.cnsns.2020.105274. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DelayStability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import PaperLib.Analysis.ODE.QuarticRouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Cournot Duopoly Model with Tax Evasion, Time-Delay, and Linearization

This module formalizes Section 2 of Itzá-Ortiz, Villafuerte-Segura, and Alvarado-Santos
(`arXiv:2103.02719v1`), modeling a four-dimensional continuous-time Cournot duopoly with tax
evasion and entry time-delay $\tau \ge 0$:

1. **Duopoly specification and profit functions**: `Papers.«arxiv-2103.02719».Duopoly`,
   `Papers.«arxiv-2103.02719».Duopoly.profit₁`, `Papers.«arxiv-2103.02719».Duopoly.profit₂`, and
   their simplified algebraic forms matching the two-regime audit formula.
2. **Marginal profits, optimization, and delayed gradient dynamics**: exact partial derivatives via
   `HasDerivAt`, first-order optimality conditions at interior maximizers
   (`Papers.«arxiv-2103.02719».Duopoly.criticalPoint_of_isLocalMax` and non-vacuity witness
   `Papers.«arxiv-2103.02719».Duopoly.criticalPoint_of_isLocalMax_witness`), the delayed gradient
   vector field `Papers.«arxiv-2103.02719».Duopoly.delayRHS` /
   `Papers.«arxiv-2103.02719».Duopoly.delayField`, and equilibria
   `Papers.«arxiv-2103.02719».Duopoly.IsEquilibrium`.
3. **Fréchet linearization and characteristic quasi-polynomial**: explicit `4 × 4` linearization
   matrices `Papers.«arxiv-2103.02719».Duopoly.linMatA` and
   `Papers.«arxiv-2103.02719».Duopoly.linMatB`, continuous linear map wrapper
   `Papers.«arxiv-2103.02719».Duopoly.mulVecCLM`, Fréchet differentiability
   `Papers.«arxiv-2103.02719».Duopoly.hasFDerivAt_delayRHS`, and factorization of
   `ODE.delayCharQuasipoly` into
   $p_1(\lambda)p_2(\lambda) - e^{-\lambda\tau}(a\lambda-b)(c\lambda-d)$
   (`Papers.«arxiv-2103.02719».Duopoly.delayCharQuasipoly_duopoly_eq`).
4. **Assumption A specialization and equilibrium**: `Papers.«arxiv-2103.02719».Duopoly.assumptionA`,
   `Papers.«arxiv-2103.02719».Duopoly.assumptionAEq`, existence and uniqueness of the
   positive-output equilibrium (`Papers.«arxiv-2103.02719».Duopoly.isEquilibrium_assumptionAEq`,
   `Papers.«arxiv-2103.02719».Duopoly.eq_assumptionAEq_of_isEquilibrium`), and its Fréchet
   linearization.

## Main declarations

* `Papers.«arxiv-2103.02719».Duopoly`, `Papers.«arxiv-2103.02719».Duopoly.profit₁`,
  `Papers.«arxiv-2103.02719».Duopoly.profit₁_eq`, `Papers.«arxiv-2103.02719».Duopoly.profit₂`,
  `Papers.«arxiv-2103.02719».Duopoly.profit₂_eq`.
* `Papers.«arxiv-2103.02719».Duopoly.grad₁X`, `Papers.«arxiv-2103.02719».Duopoly.grad₁Z`,
  `Papers.«arxiv-2103.02719».Duopoly.grad₂X`, `Papers.«arxiv-2103.02719».Duopoly.grad₂Z`,
  `Papers.«arxiv-2103.02719».Duopoly.hasDerivAt_profit₁_x₁`,
  `Papers.«arxiv-2103.02719».Duopoly.hasDerivAt_profit₁_z₁`,
  `Papers.«arxiv-2103.02719».Duopoly.hasDerivAt_profit₂_x₂`,
  `Papers.«arxiv-2103.02719».Duopoly.hasDerivAt_profit₂_z₂`,
  `Papers.«arxiv-2103.02719».Duopoly.criticalPoint_of_isLocalMax`,
  `Papers.«arxiv-2103.02719».Duopoly.criticalPoint_of_isLocalMax_witness`.
* `Papers.«arxiv-2103.02719».Duopoly.delayRHS`, `Papers.«arxiv-2103.02719».Duopoly.delayField`,
  `Papers.«arxiv-2103.02719».Duopoly.IsEquilibrium`,
  `Papers.«arxiv-2103.02719».Duopoly.isEquilibrium_iff_grad_eq_zero`.
* `Papers.«arxiv-2103.02719».Duopoly.linMatA`, `Papers.«arxiv-2103.02719».Duopoly.linMatB`,
  `Papers.«arxiv-2103.02719».Duopoly.mulVecCLM`,
  `Papers.«arxiv-2103.02719».Duopoly.hasFDerivAt_delayRHS`,
  `Papers.«arxiv-2103.02719».Duopoly.delayCharQuasipoly_block_eq`,
  `Papers.«arxiv-2103.02719».Duopoly.delayCharQuasipoly_duopoly_eq`.
* `Papers.«arxiv-2103.02719».Duopoly.assumptionA`,
  `Papers.«arxiv-2103.02719».Duopoly.assumptionAEq`,
  `Papers.«arxiv-2103.02719».Duopoly.isEquilibrium_assumptionAEq`,
  `Papers.«arxiv-2103.02719».Duopoly.eq_assumptionAEq_of_isEquilibrium`,
  `Papers.«arxiv-2103.02719».Duopoly.hasFDerivAt_assumptionA`.

## Source correspondence

- Source file: `arXivCNSNS.tex`:
  - Eq. `\eqref{ProfitFuction}`, `\eqref{P1Retardo}`, `\eqref{P2Retardo}`:
    `Papers.«arxiv-2103.02719».Duopoly.profit₁`, `Papers.«arxiv-2103.02719».Duopoly.profit₁_eq`,
    `Papers.«arxiv-2103.02719».Duopoly.profit₂`, `Papers.«arxiv-2103.02719».Duopoly.profit₂_eq`.
  - Proposition `\ref{PuntosCriticos}`, eq. `\eqref{opti}`:
    `Papers.«arxiv-2103.02719».Duopoly.hasDerivAt_profit₁_x₁`,
    `Papers.«arxiv-2103.02719».Duopoly.hasDerivAt_profit₁_z₁`,
    `Papers.«arxiv-2103.02719».Duopoly.hasDerivAt_profit₂_x₂`,
    `Papers.«arxiv-2103.02719».Duopoly.hasDerivAt_profit₂_z₂`,
    `Papers.«arxiv-2103.02719».Duopoly.criticalPoint_of_isLocalMax`.
  - Eq. `\eqref{tau}`, `\eqref{tau_particular}`: `Papers.«arxiv-2103.02719».Duopoly.delayRHS`,
    `Papers.«arxiv-2103.02719».Duopoly.delayField`,
    `Papers.«arxiv-2103.02719».Duopoly.IsEquilibrium`.
  - Unlabelled linearization Proposition, eq. `\eqref{GralLineal_duopolio}`, `\eqref{quasi}`:
    `Papers.«arxiv-2103.02719».Duopoly.linMatA`, `Papers.«arxiv-2103.02719».Duopoly.linMatB`,
    `Papers.«arxiv-2103.02719».Duopoly.hasFDerivAt_delayRHS`,
    `Papers.«arxiv-2103.02719».Duopoly.delayCharQuasipoly_duopoly_eq`.
  - Assumption A and Proposition `\ref{PropEquilibrium}`, eq. `\eqref{equilibrium}`:
    `Papers.«arxiv-2103.02719».Duopoly.assumptionA`,
    `Papers.«arxiv-2103.02719».Duopoly.assumptionAEq`,
    `Papers.«arxiv-2103.02719».Duopoly.isEquilibrium_assumptionAEq`,
    `Papers.«arxiv-2103.02719».Duopoly.eq_assumptionAEq_of_isEquilibrium`.

## Formalization notes

In `arXivCNSNS.tex` (eq. (15), line 624, `arXiv:2103.02719v1`), the second component of the delayed
gradient system prints $p'(x_1 + x_2)$ inside $\partial P_2 / \partial x_2$ instead of
$p'(x_{1\tau} + x_2)$, whereas $P_2$ in eq. (14) (lines 613–614), the linearization matrix $B$ in
Section 2 (lines 404–406), and the numerical model in Section 4 (eq. (20), line 911) all use
$x_{1\tau} + x_2$; here `Papers.«arxiv-2103.02719».Duopoly.grad₂X` and
`Papers.«arxiv-2103.02719».Duopoly.delayRHS` use the exact derivative of `profit₂`. See
`Papers/arxiv-2103.02719/README.md` for full formalization notes.
-/

@[expose] public section

namespace Papers.arxiv_2103_02719

open Complex Matrix ODE

/-! ### 1. Duopoly Parameters and Profit Functions -/

/-- Specification of a four-dimensional Cournot duopoly with inverse demand `invDemand`,
tax-evasion penalty `penalty`, firm cost functions `cost₁`, `cost₂`, tax rate `taxRate`,
audit/detection probabilities `auditProb₁`, `auditProb₂`, and gradient adjustment speeds
`speed₁`, `speed₂`, `speed₃`, `speed₄`. -/
@[ext]
structure Duopoly where
  /-- Market inverse demand function $p(y)$. -/
  invDemand : ℝ → ℝ
  /-- Tax-evasion penalty function $F(u)$. -/
  penalty : ℝ → ℝ
  /-- Production cost function $C_1(x_1)$ of firm 1. -/
  cost₁ : ℝ → ℝ
  /-- Production cost function $C_2(x_2)$ of firm 2. -/
  cost₂ : ℝ → ℝ
  /-- Ad valorem tax rate $\sigma \in [0, 1)$. -/
  taxRate : ℝ
  /-- Audit and detection probability $q_1 \in (0, 1)$ of firm 1. -/
  auditProb₁ : ℝ
  /-- Audit and detection probability $q_2 \in (0, 1)$ of firm 2. -/
  auditProb₂ : ℝ
  /-- Output adjustment speed $k_1$ of firm 1. -/
  speed₁ : ℝ
  /-- Output adjustment speed $k_2$ of firm 2. -/
  speed₂ : ℝ
  /-- Declared-revenue adjustment speed $k_3$ of firm 1. -/
  speed₃ : ℝ
  /-- Declared-revenue adjustment speed $k_4$ of firm 2. -/
  speed₄ : ℝ

namespace Duopoly

section ProfitAndOpt

variable (D : Duopoly)

/-- Expected profit function $P_1(x_1, x_2, z_1)$ of firm 1 combining undetected and audited
payoffs. -/
def profit₁ (x₁ x₂ z₁ : ℝ) : ℝ :=
  (1 - D.auditProb₁) * (x₁ * D.invDemand (x₁ + x₂) - D.cost₁ x₁ - D.taxRate * z₁) +
    D.auditProb₁ * ((1 - D.taxRate) * x₁ * D.invDemand (x₁ + x₂) - D.cost₁ x₁ -
      D.penalty (x₁ * D.invDemand (x₁ + x₂) - z₁))

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».Duopoly.profit₁`. -/
lemma profit₁_def (x₁ x₂ z₁ : ℝ) :
    D.profit₁ x₁ x₂ z₁ =
      (1 - D.auditProb₁) * (x₁ * D.invDemand (x₁ + x₂) - D.cost₁ x₁ - D.taxRate * z₁) +
        D.auditProb₁ * ((1 - D.taxRate) * x₁ * D.invDemand (x₁ + x₂) - D.cost₁ x₁ -
          D.penalty (x₁ * D.invDemand (x₁ + x₂) - z₁)) := rfl

/-- Simplified algebraic form of firm 1's expected profit $P_1$. -/
@[simp, grind =]
theorem profit₁_eq (x₁ x₂ z₁ : ℝ) :
    D.profit₁ x₁ x₂ z₁ =
      (1 - D.auditProb₁ * D.taxRate) * x₁ * D.invDemand (x₁ + x₂) -
        D.auditProb₁ * D.penalty (x₁ * D.invDemand (x₁ + x₂) - z₁) -
        (1 - D.auditProb₁) * D.taxRate * z₁ - D.cost₁ x₁ := by
  rw [profit₁_def]; ring

/-- Expected profit function $P_2(x_{1\tau}, x_2, z_2)$ of the follower firm 2. -/
def profit₂ (x₁τ x₂ z₂ : ℝ) : ℝ :=
  (1 - D.auditProb₂) * (x₂ * D.invDemand (x₁τ + x₂) - D.cost₂ x₂ - D.taxRate * z₂) +
    D.auditProb₂ * ((1 - D.taxRate) * x₂ * D.invDemand (x₁τ + x₂) - D.cost₂ x₂ -
      D.penalty (x₂ * D.invDemand (x₁τ + x₂) - z₂))

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».Duopoly.profit₂`. -/
lemma profit₂_def (x₁τ x₂ z₂ : ℝ) :
    D.profit₂ x₁τ x₂ z₂ =
      (1 - D.auditProb₂) * (x₂ * D.invDemand (x₁τ + x₂) - D.cost₂ x₂ - D.taxRate * z₂) +
        D.auditProb₂ * ((1 - D.taxRate) * x₂ * D.invDemand (x₁τ + x₂) - D.cost₂ x₂ -
          D.penalty (x₂ * D.invDemand (x₁τ + x₂) - z₂)) := rfl

/-- Simplified algebraic form of firm 2's expected profit $P_2$. -/
@[simp, grind =]
theorem profit₂_eq (x₁τ x₂ z₂ : ℝ) :
    D.profit₂ x₁τ x₂ z₂ =
      (1 - D.auditProb₂ * D.taxRate) * x₂ * D.invDemand (x₁τ + x₂) -
        D.auditProb₂ * D.penalty (x₂ * D.invDemand (x₁τ + x₂) - z₂) -
        (1 - D.auditProb₂) * D.taxRate * z₂ - D.cost₂ x₂ := by
  rw [profit₂_def]; ring

/-- Marginal profit $\partial P_1 / \partial x_1$ of firm 1 with respect to its output $x_1$. -/
def grad₁X (p' F' c₁' : ℝ → ℝ) (x₁ x₂ z₁ : ℝ) : ℝ :=
  (1 - D.auditProb₁ * D.taxRate -
      D.auditProb₁ * F' (x₁ * D.invDemand (x₁ + x₂) - z₁)) *
    (D.invDemand (x₁ + x₂) + x₁ * p' (x₁ + x₂)) - c₁' x₁

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».Duopoly.grad₁X`. -/
lemma grad₁X_def (p' F' c₁' : ℝ → ℝ) (x₁ x₂ z₁ : ℝ) :
    D.grad₁X p' F' c₁' x₁ x₂ z₁ =
      (1 - D.auditProb₁ * D.taxRate -
          D.auditProb₁ * F' (x₁ * D.invDemand (x₁ + x₂) - z₁)) *
        (D.invDemand (x₁ + x₂) + x₁ * p' (x₁ + x₂)) - c₁' x₁ := rfl

/-- Marginal profit $\partial P_1 / \partial z_1$ of firm 1 with respect to declared revenue
$z_1$. -/
def grad₁Z (F' : ℝ → ℝ) (x₁ x₂ z₁ : ℝ) : ℝ :=
  -(1 - D.auditProb₁) * D.taxRate + D.auditProb₁ * F' (x₁ * D.invDemand (x₁ + x₂) - z₁)

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».Duopoly.grad₁Z`. -/
lemma grad₁Z_def (F' : ℝ → ℝ) (x₁ x₂ z₁ : ℝ) :
    D.grad₁Z F' x₁ x₂ z₁ =
      -(1 - D.auditProb₁) * D.taxRate + D.auditProb₁ * F' (x₁ * D.invDemand (x₁ + x₂) - z₁) := rfl

/-- Marginal profit $\partial P_2 / \partial x_2$ of firm 2 with respect to its output $x_2$. -/
def grad₂X (p' F' c₂' : ℝ → ℝ) (x₁τ x₂ z₂ : ℝ) : ℝ :=
  (1 - D.auditProb₂ * D.taxRate -
      D.auditProb₂ * F' (x₂ * D.invDemand (x₁τ + x₂) - z₂)) *
    (D.invDemand (x₁τ + x₂) + x₂ * p' (x₁τ + x₂)) - c₂' x₂

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».Duopoly.grad₂X`. -/
lemma grad₂X_def (p' F' c₂' : ℝ → ℝ) (x₁τ x₂ z₂ : ℝ) :
    D.grad₂X p' F' c₂' x₁τ x₂ z₂ =
      (1 - D.auditProb₂ * D.taxRate -
          D.auditProb₂ * F' (x₂ * D.invDemand (x₁τ + x₂) - z₂)) *
        (D.invDemand (x₁τ + x₂) + x₂ * p' (x₁τ + x₂)) - c₂' x₂ := rfl

/-- Marginal profit $\partial P_2 / \partial z_2$ of firm 2 with respect to declared revenue
$z_2$. -/
def grad₂Z (F' : ℝ → ℝ) (x₁τ x₂ z₂ : ℝ) : ℝ :=
  -(1 - D.auditProb₂) * D.taxRate + D.auditProb₂ * F' (x₂ * D.invDemand (x₁τ + x₂) - z₂)

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».Duopoly.grad₂Z`. -/
lemma grad₂Z_def (F' : ℝ → ℝ) (x₁τ x₂ z₂ : ℝ) :
    D.grad₂Z F' x₁τ x₂ z₂ =
      -(1 - D.auditProb₂) * D.taxRate + D.auditProb₂ * F' (x₂ * D.invDemand (x₁τ + x₂) - z₂) :=
  rfl

private lemma hasDerivAt_rev (p : ℝ → ℝ) {x a p' : ℝ}
    (hp : HasDerivAt p p' (x + a)) :
    HasDerivAt (fun t ↦ t * p (t + a)) (p (x + a) + x * p') x := by
  have hsum : HasDerivAt (fun t ↦ t + a) 1 x := (hasDerivAt_id x).add_const a
  have hcomp : HasDerivAt (fun t ↦ p (t + a)) p' x := by
    simpa only [Function.comp_def, mul_one] using hp.comp x hsum
  have hmul := (hasDerivAt_id x).fun_mul hcomp
  simpa only [id_eq, one_mul] using hmul

private lemma hasDerivAt_rev_right (p : ℝ → ℝ) {a x p' : ℝ}
    (hp : HasDerivAt p p' (a + x)) :
    HasDerivAt (fun t ↦ t * p (a + t)) (p (a + x) + x * p') x := by
  have hsum : HasDerivAt (fun t ↦ a + t) 1 x := by
    simpa only [zero_add, id_eq] using (hasDerivAt_const x a).fun_add (hasDerivAt_id x)
  have hcomp : HasDerivAt (fun t ↦ p (a + t)) p' x := by
    simpa only [Function.comp_def, mul_one] using hp.comp x hsum
  have hmul := (hasDerivAt_id x).fun_mul hcomp
  simpa only [id_eq, one_mul] using hmul

private lemma hasDerivAt_declared (F : ℝ → ℝ) (q σ R₀ F' z : ℝ)
    (hF : HasDerivAt F F' (R₀ - z)) :
    HasDerivAt (fun t : ℝ ↦ (1 - q * σ) * R₀ - q * F (R₀ - t) - (1 - q) * σ * t)
      (-(1 - q) * σ + q * F') z := by
  have harg : HasDerivAt (fun t : ℝ ↦ R₀ - t) (-1) z := by
    simpa only [zero_sub, id_eq] using (hasDerivAt_const z R₀).fun_sub (hasDerivAt_id z)
  have hF_comp : HasDerivAt (fun t : ℝ ↦ F (R₀ - t)) (F' * (-1)) z := by
    simpa only [Function.comp_def] using hF.comp z harg
  have hlin : HasDerivAt (fun t : ℝ ↦ (1 - q) * σ * t) ((1 - q) * σ) z := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul ((1 - q) * σ)
  have hfull := ((hasDerivAt_const z ((1 - q * σ) * R₀)).fun_sub
    (hF_comp.const_mul q)).fun_sub hlin
  convert hfull using 1
  ring

/-- Exact partial derivative of `D.profit₁` with respect to $x_1$. -/
theorem hasDerivAt_profit₁_x₁ {p' F' c₁' : ℝ → ℝ} {x₁ x₂ z₁ : ℝ}
    (hp : HasDerivAt D.invDemand (p' (x₁ + x₂)) (x₁ + x₂))
    (hF : HasDerivAt D.penalty (F' (x₁ * D.invDemand (x₁ + x₂) - z₁))
      (x₁ * D.invDemand (x₁ + x₂) - z₁))
    (hc : HasDerivAt D.cost₁ (c₁' x₁) x₁) :
    HasDerivAt (fun t ↦ D.profit₁ t x₂ z₁) (D.grad₁X p' F' c₁' x₁ x₂ z₁) x₁ := by
  have hrev := hasDerivAt_rev D.invDemand hp
  have hF_comp : HasDerivAt (fun t ↦ D.penalty (t * D.invDemand (t + x₂) - z₁))
      (F' (x₁ * D.invDemand (x₁ + x₂) - z₁) * (D.invDemand (x₁ + x₂) + x₁ * p' (x₁ + x₂))) x₁ :=
    hF.comp x₁ (hrev.sub_const z₁)
  have hterm1 : HasDerivAt (fun t ↦ (1 - D.auditProb₁ * D.taxRate) * t * D.invDemand (t + x₂))
      ((1 - D.auditProb₁ * D.taxRate) * (D.invDemand (x₁ + x₂) + x₁ * p' (x₁ + x₂))) x₁ := by
    simpa only [mul_assoc] using hrev.const_mul (1 - D.auditProb₁ * D.taxRate)
  have hfull := ((hterm1.sub (hF_comp.const_mul D.auditProb₁)).sub_const
    ((1 - D.auditProb₁) * D.taxRate * z₁)).sub hc
  have hfn : (fun t ↦ D.profit₁ t x₂ z₁) =
      fun t ↦ (1 - D.auditProb₁ * D.taxRate) * t * D.invDemand (t + x₂) -
        D.auditProb₁ * D.penalty (t * D.invDemand (t + x₂) - z₁) -
        (1 - D.auditProb₁) * D.taxRate * z₁ - D.cost₁ t := by
    ext t; simp only [profit₁_eq]
  rw [hfn]
  convert hfull using 1
  rw [grad₁X_def]; ring

/-- Exact partial derivative of `D.profit₁` with respect to declared revenue $z_1$. -/
theorem hasDerivAt_profit₁_z₁ {F' : ℝ → ℝ} {x₁ x₂ z₁ : ℝ}
    (hF : HasDerivAt D.penalty (F' (x₁ * D.invDemand (x₁ + x₂) - z₁))
      (x₁ * D.invDemand (x₁ + x₂) - z₁)) :
    HasDerivAt (fun t ↦ D.profit₁ x₁ x₂ t) (D.grad₁Z F' x₁ x₂ z₁) z₁ := by
  have hd := (hasDerivAt_declared D.penalty D.auditProb₁ D.taxRate
    (x₁ * D.invDemand (x₁ + x₂)) _ z₁ hF).sub_const (D.cost₁ x₁)
  have hfn : (fun t ↦ D.profit₁ x₁ x₂ t) =
      fun t ↦ (1 - D.auditProb₁ * D.taxRate) * (x₁ * D.invDemand (x₁ + x₂)) -
        D.auditProb₁ * D.penalty (x₁ * D.invDemand (x₁ + x₂) - t) -
        (1 - D.auditProb₁) * D.taxRate * t - D.cost₁ x₁ := by
    ext t; simp only [profit₁_eq, mul_assoc]
  rw [hfn]
  simpa only [grad₁Z_def, sub_zero] using hd

/-- Exact partial derivative of `D.profit₂` with respect to $x_2$. -/
theorem hasDerivAt_profit₂_x₂ {p' F' c₂' : ℝ → ℝ} {x₁τ x₂ z₂ : ℝ}
    (hp : HasDerivAt D.invDemand (p' (x₁τ + x₂)) (x₁τ + x₂))
    (hF : HasDerivAt D.penalty (F' (x₂ * D.invDemand (x₁τ + x₂) - z₂))
      (x₂ * D.invDemand (x₁τ + x₂) - z₂))
    (hc : HasDerivAt D.cost₂ (c₂' x₂) x₂) :
    HasDerivAt (fun t ↦ D.profit₂ x₁τ t z₂) (D.grad₂X p' F' c₂' x₁τ x₂ z₂) x₂ := by
  have hrev := hasDerivAt_rev_right D.invDemand hp
  have hF_comp : HasDerivAt (fun t ↦ D.penalty (t * D.invDemand (x₁τ + t) - z₂))
      (F' (x₂ * D.invDemand (x₁τ + x₂) - z₂) * (D.invDemand (x₁τ + x₂) + x₂ * p' (x₁τ + x₂))) x₂ :=
    hF.comp x₂ (hrev.sub_const z₂)
  have hterm1 : HasDerivAt (fun t ↦ (1 - D.auditProb₂ * D.taxRate) * t * D.invDemand (x₁τ + t))
      ((1 - D.auditProb₂ * D.taxRate) * (D.invDemand (x₁τ + x₂) + x₂ * p' (x₁τ + x₂))) x₂ := by
    simpa only [mul_assoc] using hrev.const_mul (1 - D.auditProb₂ * D.taxRate)
  have hfull := ((hterm1.sub (hF_comp.const_mul D.auditProb₂)).sub_const
    ((1 - D.auditProb₂) * D.taxRate * z₂)).sub hc
  have hfn : (fun t ↦ D.profit₂ x₁τ t z₂) =
      fun t ↦ (1 - D.auditProb₂ * D.taxRate) * t * D.invDemand (x₁τ + t) -
        D.auditProb₂ * D.penalty (t * D.invDemand (x₁τ + t) - z₂) -
        (1 - D.auditProb₂) * D.taxRate * z₂ - D.cost₂ t := by
    ext t; simp only [profit₂_eq]
  rw [hfn]
  convert hfull using 1
  rw [grad₂X_def]; ring

/-- Exact partial derivative of `D.profit₂` with respect to declared revenue $z_2$. -/
theorem hasDerivAt_profit₂_z₂ {F' : ℝ → ℝ} {x₁τ x₂ z₂ : ℝ}
    (hF : HasDerivAt D.penalty (F' (x₂ * D.invDemand (x₁τ + x₂) - z₂))
      (x₂ * D.invDemand (x₁τ + x₂) - z₂)) :
    HasDerivAt (fun t ↦ D.profit₂ x₁τ x₂ t) (D.grad₂Z F' x₁τ x₂ z₂) z₂ := by
  have hd := (hasDerivAt_declared D.penalty D.auditProb₂ D.taxRate
    (x₂ * D.invDemand (x₁τ + x₂)) _ z₂ hF).sub_const (D.cost₂ x₂)
  have hfn : (fun t ↦ D.profit₂ x₁τ x₂ t) =
      fun t ↦ (1 - D.auditProb₂ * D.taxRate) * (x₂ * D.invDemand (x₁τ + x₂)) -
        D.auditProb₂ * D.penalty (x₂ * D.invDemand (x₁τ + x₂) - t) -
        (1 - D.auditProb₂) * D.taxRate * t - D.cost₂ x₂ := by
    ext t; simp only [profit₂_eq, mul_assoc]
  rw [hfn]
  simpa only [grad₂Z_def, sub_zero] using hd

/-- First-order criticality conditions at an interior maximizer of the two Cournot profit
functions. -/
theorem criticalPoint_of_isLocalMax {p' F' c₁' c₂' : ℝ → ℝ} {x₁ x₂ z₁ z₂ : ℝ}
    (hp : HasDerivAt D.invDemand (p' (x₁ + x₂)) (x₁ + x₂))
    (hF₁ : HasDerivAt D.penalty (F' (x₁ * D.invDemand (x₁ + x₂) - z₁))
      (x₁ * D.invDemand (x₁ + x₂) - z₁))
    (hF₂ : HasDerivAt D.penalty (F' (x₂ * D.invDemand (x₁ + x₂) - z₂))
      (x₂ * D.invDemand (x₁ + x₂) - z₂))
    (hc₁ : HasDerivAt D.cost₁ (c₁' x₁) x₁) (hc₂ : HasDerivAt D.cost₂ (c₂' x₂) x₂)
    (hmax_x₁ : IsLocalMax (fun t ↦ D.profit₁ t x₂ z₁) x₁)
    (hmax_z₁ : IsLocalMax (fun t ↦ D.profit₁ x₁ x₂ t) z₁)
    (hmax_x₂ : IsLocalMax (fun t ↦ D.profit₂ x₁ t z₂) x₂)
    (hmax_z₂ : IsLocalMax (fun t ↦ D.profit₂ x₁ x₂ t) z₂) :
    D.grad₁X p' F' c₁' x₁ x₂ z₁ = 0 ∧ D.grad₁Z F' x₁ x₂ z₁ = 0 ∧
      D.grad₂X p' F' c₂' x₁ x₂ z₂ = 0 ∧ D.grad₂Z F' x₁ x₂ z₂ = 0 :=
  ⟨IsLocalMax.hasDerivAt_eq_zero hmax_x₁ (D.hasDerivAt_profit₁_x₁ hp hF₁ hc₁),
    IsLocalMax.hasDerivAt_eq_zero hmax_z₁ (D.hasDerivAt_profit₁_z₁ hF₁),
    IsLocalMax.hasDerivAt_eq_zero hmax_x₂ (D.hasDerivAt_profit₂_x₂ hp hF₂ hc₂),
    IsLocalMax.hasDerivAt_eq_zero hmax_z₂ (D.hasDerivAt_profit₂_z₂ hF₂)⟩

end ProfitAndOpt

/-! ### 2. Nonlinear Delayed Gradient Dynamics and Linearization -/

section Dynamics

/-- Continuous linear map `(Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)` induced by matrix-vector
multiplication `M *ᵥ ·`. -/
def mulVecCLM (M : Matrix (Fin 4) (Fin 4) ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) where
  toLinearMap := M.mulVecLin
  cont := by
    change Continuous fun v : Fin 4 → ℝ ↦ M *ᵥ v
    refine continuous_pi fun i ↦ ?_
    change Continuous fun v : Fin 4 → ℝ ↦ ∑ j : Fin 4, M i j * v j
    fun_prop

@[simp, grind =]
lemma mulVecCLM_apply (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) :
    mulVecCLM M v = M *ᵥ v := rfl

variable (D : Duopoly)

/-- Two-argument vector field $G(x, x_\tau)$ of the 4-dimensional delayed Cournot gradient system
acting on state $x = (x_1, x_2, z_1, z_2)$ and delayed state $x_\tau = (x_{1\tau}, \dots)$. -/
def delayRHS (p' F' c₁' c₂' : ℝ → ℝ) (x xτ : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => D.speed₁ * D.grad₁X p' F' c₁' (x 0) (x 1) (x 2)
  | 1 => D.speed₂ * D.grad₂X p' F' c₂' (xτ 0) (x 1) (x 3)
  | 2 => D.speed₃ * D.grad₁Z F' (x 0) (x 1) (x 2)
  | _ => D.speed₄ * D.grad₂Z F' (xτ 0) (x 1) (x 3)

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».Duopoly.delayRHS`. -/
lemma delayRHS_def (p' F' c₁' c₂' : ℝ → ℝ) (x xτ : Fin 4 → ℝ) :
    D.delayRHS p' F' c₁' c₂' x xτ = fun i ↦ match i with
      | 0 => D.speed₁ * D.grad₁X p' F' c₁' (x 0) (x 1) (x 2)
      | 1 => D.speed₂ * D.grad₂X p' F' c₂' (xτ 0) (x 1) (x 3)
      | 2 => D.speed₃ * D.grad₁Z F' (x 0) (x 1) (x 2)
      | _ => D.speed₄ * D.grad₂Z F' (xτ 0) (x 1) (x 3) := by
  ext i; fin_cases i <;> rfl

/-- Coordinate evaluations of `Papers.«arxiv-2103.02719».Duopoly.delayRHS`. -/
@[simp, grind =]
lemma delayRHS_zero (p' F' c₁' c₂' : ℝ → ℝ) (x xτ : Fin 4 → ℝ) :
    D.delayRHS p' F' c₁' c₂' x xτ 0 = D.speed₁ * D.grad₁X p' F' c₁' (x 0) (x 1) (x 2) := rfl

@[simp, grind =]
lemma delayRHS_one (p' F' c₁' c₂' : ℝ → ℝ) (x xτ : Fin 4 → ℝ) :
    D.delayRHS p' F' c₁' c₂' x xτ 1 = D.speed₂ * D.grad₂X p' F' c₂' (xτ 0) (x 1) (x 3) := rfl

@[simp, grind =]
lemma delayRHS_two (p' F' c₁' c₂' : ℝ → ℝ) (x xτ : Fin 4 → ℝ) :
    D.delayRHS p' F' c₁' c₂' x xτ 2 = D.speed₃ * D.grad₁Z F' (x 0) (x 1) (x 2) := rfl

@[simp, grind =]
lemma delayRHS_three (p' F' c₁' c₂' : ℝ → ℝ) (x xτ : Fin 4 → ℝ) :
    D.delayRHS p' F' c₁' c₂' x xτ 3 = D.speed₄ * D.grad₂Z F' (xτ 0) (x 1) (x 3) := rfl

/-- Retarded functional differential equation vector field
$\varphi \mapsto G(\varphi(0), \varphi(-\tau))$ of the Cournot duopoly model with delay $\tau$. -/
def delayField (p' F' c₁' c₂' : ℝ → ℝ) (τ : ℝ) (φ : ℝ → (Fin 4 → ℝ)) : Fin 4 → ℝ :=
  D.delayRHS p' F' c₁' c₂' (φ 0) (φ (-τ))

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».Duopoly.delayField`. -/
lemma delayField_def (p' F' c₁' c₂' : ℝ → ℝ) (τ : ℝ) (φ : ℝ → (Fin 4 → ℝ)) :
    D.delayField p' F' c₁' c₂' τ φ = D.delayRHS p' F' c₁' c₂' (φ 0) (φ (-τ)) := rfl

/-- Pointwise evaluation of `Papers.«arxiv-2103.02719».Duopoly.delayField`. -/
@[simp, grind =]
lemma delayField_apply (p' F' c₁' c₂' : ℝ → ℝ) (τ : ℝ) (φ : ℝ → (Fin 4 → ℝ)) (i : Fin 4) :
    D.delayField p' F' c₁' c₂' τ φ i = D.delayRHS p' F' c₁' c₂' (φ 0) (φ (-τ)) i := rfl

/-- An equilibrium point $x^* \in \mathbb{R}^4$ satisfies $G(x^*, x^*) = 0$. -/
def IsEquilibrium (p' F' c₁' c₂' : ℝ → ℝ) (x : Fin 4 → ℝ) : Prop :=
  D.delayRHS p' F' c₁' c₂' x x = 0

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».Duopoly.IsEquilibrium`. -/
lemma isEquilibrium_def (p' F' c₁' c₂' : ℝ → ℝ) (x : Fin 4 → ℝ) :
    D.IsEquilibrium p' F' c₁' c₂' x = (D.delayRHS p' F' c₁' c₂' x x = 0) := rfl

/-- Equational characterization of `Papers.«arxiv-2103.02719».Duopoly.IsEquilibrium`. -/
@[simp, grind =]
lemma isEquilibrium_iff (p' F' c₁' c₂' : ℝ → ℝ) (x : Fin 4 → ℝ) :
    D.IsEquilibrium p' F' c₁' c₂' x ↔ D.delayRHS p' F' c₁' c₂' x x = 0 := Iff.rfl

/-- Under nonzero adjustment speeds $k_1, k_2, k_3, k_4 \ne 0$, equilibrium of the delayed gradient
system coincides with the four first-order profit-maximization equations. -/
theorem isEquilibrium_iff_grad_eq_zero {p' F' c₁' c₂' : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hk₁ : D.speed₁ ≠ 0) (hk₂ : D.speed₂ ≠ 0) (hk₃ : D.speed₃ ≠ 0) (hk₄ : D.speed₄ ≠ 0) :
    D.IsEquilibrium p' F' c₁' c₂' x ↔
      D.grad₁X p' F' c₁' (x 0) (x 1) (x 2) = 0 ∧
      D.grad₂X p' F' c₂' (x 0) (x 1) (x 3) = 0 ∧
      D.grad₁Z F' (x 0) (x 1) (x 2) = 0 ∧
      D.grad₂Z F' (x 0) (x 1) (x 3) = 0 := by
  rw [isEquilibrium_iff, funext_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [delayRHS_zero, delayRHS_one, delayRHS_two, delayRHS_three, Pi.zero_apply,
      mul_eq_zero, hk₁, hk₂, hk₃, hk₄, false_or] at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i
    · change D.delayRHS p' F' c₁' c₂' x x 0 = 0
      simp only [delayRHS_zero, h0, mul_zero]
    · change D.delayRHS p' F' c₁' c₂' x x 1 = 0
      simp only [delayRHS_one, h1, mul_zero]
    · change D.delayRHS p' F' c₁' c₂' x x 2 = 0
      simp only [delayRHS_two, h2, mul_zero]
    · change D.delayRHS p' F' c₁' c₂' x x 3 = 0
      simp only [delayRHS_three, h3, mul_zero]

/-- Any equilibrium defines a constant global retarded solution of `D.delayField p' F' c₁' c₂' τ`
on all of $\mathbb{R}$. -/
theorem delayField_const_eq_zero_of_isEquilibrium {p' F' c₁' c₂' : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx : D.IsEquilibrium p' F' c₁' c₂' x) (τ : ℝ) :
    D.delayField p' F' c₁' c₂' τ (fun _ ↦ x) = 0 := hx

/-- Instantaneous $4 \times 4$ Jacobian matrix $A$ of the Cournot delayed gradient system at state
$x^*$ evaluated from first and second derivatives $p_0, p_1, p_2, F'_1, F''_1, F'_2, F''_2, c_1'',
c_2''$. -/
def linMatA (x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂'' : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let m₁ := 1 - D.auditProb₁ * D.taxRate - D.auditProb₁ * F₁'
  let m₂ := 1 - D.auditProb₂ * D.taxRate - D.auditProb₂ * F₂'
  let g₁ := p₀ + x₁ * p₁
  let g₂ := p₀ + x₂ * p₁
  let h₁₁ := -D.auditProb₁ * F₁'' * g₁ ^ 2 + m₁ * (2 * p₁ + x₁ * p₂) - c₁''
  let h₁₂ := -D.auditProb₁ * F₁'' * (x₁ * p₁) * g₁ + m₁ * (p₁ + x₁ * p₂)
  let h₁₃ := D.auditProb₁ * F₁'' * g₁
  let h₂₂ := -D.auditProb₂ * F₂'' * g₂ ^ 2 + m₂ * (2 * p₁ + x₂ * p₂) - c₂''
  let h₂₄ := D.auditProb₂ * F₂'' * g₂
  let h₃₂ := D.auditProb₁ * F₁'' * (x₁ * p₁)
  let h₃₃ := -D.auditProb₁ * F₁''
  let h₄₄ := -D.auditProb₂ * F₂''
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => D.speed₁ * h₁₁ | 0, 1 => D.speed₁ * h₁₂ | 0, 2 => D.speed₁ * h₁₃
    | 1, 1 => D.speed₂ * h₂₂ | 1, 3 => D.speed₂ * h₂₄
    | 2, 0 => D.speed₃ * h₁₃ | 2, 1 => D.speed₃ * h₃₂ | 2, 2 => D.speed₃ * h₃₃
    | 3, 1 => D.speed₄ * h₂₄ | 3, 3 => D.speed₄ * h₄₄
    | _, _ => 0

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».Duopoly.linMatA`. -/
lemma linMatA_def (x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂'' : ℝ) :
    D.linMatA x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂'' =
      let m₁ := 1 - D.auditProb₁ * D.taxRate - D.auditProb₁ * F₁'
      let m₂ := 1 - D.auditProb₂ * D.taxRate - D.auditProb₂ * F₂'
      let g₁ := p₀ + x₁ * p₁
      let g₂ := p₀ + x₂ * p₁
      let h₁₁ := -D.auditProb₁ * F₁'' * g₁ ^ 2 + m₁ * (2 * p₁ + x₁ * p₂) - c₁''
      let h₁₂ := -D.auditProb₁ * F₁'' * (x₁ * p₁) * g₁ + m₁ * (p₁ + x₁ * p₂)
      let h₁₃ := D.auditProb₁ * F₁'' * g₁
      let h₂₂ := -D.auditProb₂ * F₂'' * g₂ ^ 2 + m₂ * (2 * p₁ + x₂ * p₂) - c₂''
      let h₂₄ := D.auditProb₂ * F₂'' * g₂
      let h₃₂ := D.auditProb₁ * F₁'' * (x₁ * p₁)
      let h₃₃ := -D.auditProb₁ * F₁''
      let h₄₄ := -D.auditProb₂ * F₂''
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => D.speed₁ * h₁₁ | 0, 1 => D.speed₁ * h₁₂ | 0, 2 => D.speed₁ * h₁₃
        | 1, 1 => D.speed₂ * h₂₂ | 1, 3 => D.speed₂ * h₂₄
        | 2, 0 => D.speed₃ * h₁₃ | 2, 1 => D.speed₃ * h₃₂ | 2, 2 => D.speed₃ * h₃₃
        | 3, 1 => D.speed₄ * h₂₄ | 3, 3 => D.speed₄ * h₄₄
        | _, _ => 0 := rfl

/-- Delayed $4 \times 4$ Jacobian matrix $B$ of the Cournot delayed gradient system at state $x^*$.
-/
def linMatB (x₂ p₀ p₁ p₂ F₂' F₂'' : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let m₂ := 1 - D.auditProb₂ * D.taxRate - D.auditProb₂ * F₂'
  let g₂ := p₀ + x₂ * p₁
  let k₂₁ := -D.auditProb₂ * F₂'' * (x₂ * p₁) * g₂ + m₂ * (p₁ + x₂ * p₂)
  let k₄₁ := D.auditProb₂ * F₂'' * (x₂ * p₁)
  Matrix.of fun i j ↦ match i, j with
    | 1, 0 => D.speed₂ * k₂₁
    | 3, 0 => D.speed₄ * k₄₁
    | _, _ => 0

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».Duopoly.linMatB`. -/
lemma linMatB_def (x₂ p₀ p₁ p₂ F₂' F₂'' : ℝ) :
    D.linMatB x₂ p₀ p₁ p₂ F₂' F₂'' =
      let m₂ := 1 - D.auditProb₂ * D.taxRate - D.auditProb₂ * F₂'
      let g₂ := p₀ + x₂ * p₁
      let k₂₁ := -D.auditProb₂ * F₂'' * (x₂ * p₁) * g₂ + m₂ * (p₁ + x₂ * p₂)
      let k₄₁ := D.auditProb₂ * F₂'' * (x₂ * p₁)
      Matrix.of fun i j ↦ match i, j with
        | 1, 0 => D.speed₂ * k₂₁
        | 3, 0 => D.speed₄ * k₄₁
        | _, _ => 0 := rfl

private lemma hasFDerivAt_sum_first_two (x : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    HasFDerivAt (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ v.1 0 + v.1 1)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).comp
          (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))) x :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).comp
    (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))).hasFDerivAt.add
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).comp
    (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))).hasFDerivAt

private lemma hasFDerivAt_sum_delay_second (x : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    HasFDerivAt (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ v.2 0 + v.1 1)
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).comp
        (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))) +
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).comp
          (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)))) x :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).comp
    (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))).hasFDerivAt.add
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).comp
    (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))).hasFDerivAt

private lemma hasFDerivAt_proj_fst (i : Fin 4) (x : (Fin 4 → ℝ) × (Fin 4 → ℝ)) :
    HasFDerivAt (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ v.1 i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))) x :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))).hasFDerivAt

/-- **Fréchet linearization of the delayed Cournot gradient system**: at any point $x^* = (x_1, x_2,
z_1, z_2)$ where $p, p', F', c_1', c_2'$ are differentiable, the two-argument vector field
$(x, x_\tau) \mapsto G(x, x_\tau)$ has exact Fréchet derivative
$(\delta x, \delta x_\tau) \mapsto A\,\delta x + B\,\delta x_\tau$. -/
theorem hasFDerivAt_delayRHS {p' F' c₁' c₂' : ℝ → ℝ} {x : Fin 4 → ℝ}
    {p₂ F₁'' F₂'' c₁'' c₂'' : ℝ}
    (hp₀ : HasDerivAt D.invDemand (p' (x 0 + x 1)) (x 0 + x 1))
    (hp₁ : HasDerivAt p' p₂ (x 0 + x 1))
    (hF₁ : HasDerivAt F' F₁'' (x 0 * D.invDemand (x 0 + x 1) - x 2))
    (hF₂ : HasDerivAt F' F₂'' (x 1 * D.invDemand (x 0 + x 1) - x 3))
    (hc₁ : HasDerivAt c₁' c₁'' (x 0))
    (hc₂ : HasDerivAt c₂' c₂'' (x 1)) :
    HasFDerivAt (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ D.delayRHS p' F' c₁' c₂' v.1 v.2)
      ((mulVecCLM (D.linMatA (x 0) (x 1) (D.invDemand (x 0 + x 1)) (p' (x 0 + x 1)) p₂
          (F' (x 0 * D.invDemand (x 0 + x 1) - x 2)) F₁''
          (F' (x 1 * D.invDemand (x 0 + x 1) - x 3)) F₂'' c₁'' c₂'')).comp
          (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)) +
        (mulVecCLM (D.linMatB (x 1) (D.invDemand (x 0 + x 1)) (p' (x 0 + x 1)) p₂
          (F' (x 1 * D.invDemand (x 0 + x 1) - x 3)) F₂'')).comp
          (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))) (x, x) := by
  let y := x 0 + x 1
  let p₀ := D.invDemand y
  let p₁ := p' y
  let F₁' := F' (x 0 * p₀ - x 2)
  let F₂' := F' (x 1 * p₀ - x 3)
  let L := (mulVecCLM (D.linMatA (x 0) (x 1) p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂'')).comp
      (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)) +
    (mulVecCLM (D.linMatB (x 1) p₀ p₁ p₂ F₂' F₂'')).comp
      (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))
  have hx₀ := hasFDerivAt_proj_fst 0 (x, x)
  have hx₁ := hasFDerivAt_proj_fst 1 (x, x)
  have hz₁ := hasFDerivAt_proj_fst 2 (x, x)
  have hz₂ := hasFDerivAt_proj_fst 3 (x, x)
  have hy₁ : HasFDerivAt (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ v.1 0 + v.1 1) _ (x, x) :=
    hasFDerivAt_sum_first_two (x, x)
  have hy₂ : HasFDerivAt (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ v.2 0 + v.1 1) _ (x, x) :=
    hasFDerivAt_sum_delay_second (x, x)
  have hp_inst := hp₀.comp_hasFDerivAt (x, x) hy₁
  have hp'_inst := hp₁.comp_hasFDerivAt (x, x) hy₁
  have hp_del := hp₀.comp_hasFDerivAt (x, x) hy₂
  have hp'_del := hp₁.comp_hasFDerivAt (x, x) hy₂
  have hF₁_comp := hF₁.comp_hasFDerivAt (x, x) ((hx₀.mul hp_inst).sub hz₁)
  have hF₂_comp := hF₂.comp_hasFDerivAt (x, x) ((hx₁.mul hp_del).sub hz₂)
  have hc₁_comp := hc₁.comp_hasFDerivAt (x, x) hx₀
  have hc₂_comp := hc₂.comp_hasFDerivAt (x, x) hx₁
  have hm₁ := ((hasFDerivAt_const (1 - D.auditProb₁ * D.taxRate) (x, x)).sub
    (hF₁_comp.const_smul D.auditProb₁))
  have hm₂ := ((hasFDerivAt_const (1 - D.auditProb₂ * D.taxRate) (x, x)).sub
    (hF₂_comp.const_smul D.auditProb₂))
  have hcoord0 := ((hm₁.mul (hp_inst.add (hx₀.mul hp'_inst))).sub hc₁_comp).const_smul D.speed₁
  have hcoord1 := ((hm₂.mul (hp_del.add (hx₁.mul hp'_del))).sub hc₂_comp).const_smul D.speed₂
  have hcoord2 := ((hasFDerivAt_const (-(1 - D.auditProb₁) * D.taxRate) (x, x)).add
    (hF₁_comp.const_smul D.auditProb₁)).const_smul D.speed₃
  have hcoord3 := ((hasFDerivAt_const (-(1 - D.auditProb₂) * D.taxRate) (x, x)).add
    (hF₂_comp.const_smul D.auditProb₂)).const_smul D.speed₄
  have hL_eq : L = ContinuousLinearMap.pi
      fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).comp L := by
    apply ContinuousLinearMap.ext; intro dv; ext i; rfl
  change HasFDerivAt (fun v ↦ D.delayRHS p' F' c₁' c₂' v.1 v.2) L (x, x)
  rw [hL_eq, hasFDerivAt_pi]
  have hc0 : HasFDerivAt (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ D.delayRHS p' F' c₁' c₂' v.1 v.2 0)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).comp L) (x, x) := by
    convert hcoord0 using 1
    · ext v; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
        Function.comp_def, delayRHS_zero, grad₁X_def]
    · apply ContinuousLinearMap.ext; intro dv
      simp only [L, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', mulVecCLM_apply, ContinuousLinearMap.proj_apply,
        smul_apply, sub_apply, zero_apply, smul_eq_mul, Function.comp_def, Pi.add_apply,
        Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, linMatA_def, linMatB_def, y, p₀, p₁, F₁']
      simp_rw [Matrix.mulVec, dotProduct]
      simp only [Fin.sum_univ_four, Matrix.of_apply]
      ring
  have hc1 : HasFDerivAt (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ D.delayRHS p' F' c₁' c₂' v.1 v.2 1)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).comp L) (x, x) := by
    convert hcoord1 using 1
    · ext v; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
        Function.comp_def, delayRHS_one, grad₂X_def]
    · apply ContinuousLinearMap.ext; intro dv
      simp only [L, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', mulVecCLM_apply, ContinuousLinearMap.proj_apply,
        smul_apply, sub_apply, zero_apply, smul_eq_mul, Function.comp_def, Pi.add_apply,
        Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, linMatA_def, linMatB_def, y, p₀, p₁, F₂']
      simp_rw [Matrix.mulVec, dotProduct]
      simp only [Fin.sum_univ_four, Matrix.of_apply]
      ring
  have hc2 : HasFDerivAt (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ D.delayRHS p' F' c₁' c₂' v.1 v.2 2)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).comp L) (x, x) := by
    convert hcoord2 using 1
    · ext v; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
        Function.comp_def, delayRHS_two, grad₁Z_def]
    · apply ContinuousLinearMap.ext; intro dv
      simp only [L, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', mulVecCLM_apply, ContinuousLinearMap.proj_apply,
        smul_apply, sub_apply, zero_apply, smul_eq_mul, Function.comp_def, Pi.add_apply,
        linMatA_def, linMatB_def, y, p₀]
      simp_rw [Matrix.mulVec, dotProduct]
      simp only [Fin.sum_univ_four, Matrix.of_apply]
      ring
  have hc3 : HasFDerivAt (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ D.delayRHS p' F' c₁' c₂' v.1 v.2 3)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).comp L) (x, x) := by
    convert hcoord3 using 1
    · ext v; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
        Function.comp_def, delayRHS_three, grad₂Z_def]
    · apply ContinuousLinearMap.ext; intro dv
      simp only [L, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', mulVecCLM_apply, ContinuousLinearMap.proj_apply,
        smul_apply, sub_apply, zero_apply, smul_eq_mul, Function.comp_def, Pi.add_apply,
        linMatA_def, linMatB_def, y, p₀]
      simp_rw [Matrix.mulVec, dotProduct]
      simp only [Fin.sum_univ_four, Matrix.of_apply]
      ring
  intro i
  fin_cases i
  · exact hc0
  · exact hc1
  · exact hc2
  · exact hc3

/-- **Block-coupled `4 × 4` characteristic quasi-polynomial factorization**: for any `4 × 4`
matrices `A, B` having the sparsity structure of the delayed Cournot linearization,
`ODE.delayCharQuasipoly A B τ z = (z^2 - α₁*z + α₀)*(z^2 - β₁*z + β₀) - e^{-zτ}(a*z - b)*(c*z - d)`.
-/
theorem delayCharQuasipoly_block_eq {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA03 : A 0 3 = 0) (hA10 : A 1 0 = 0) (hA12 : A 1 2 = 0)
    (hA23 : A 2 3 = 0) (hA30 : A 3 0 = 0) (hA32 : A 3 2 = 0)
    (hB : ∀ i j : Fin 4, ¬ (i = 1 ∧ j = 0) → ¬ (i = 3 ∧ j = 0) → B i j = 0)
    (τ : ℝ) (z : ℂ) :
    let α₀ : ℝ := A 0 0 * A 2 2 - A 0 2 * A 2 0
    let α₁ : ℝ := A 0 0 + A 2 2
    let β₀ : ℝ := A 1 1 * A 3 3 - A 1 3 * A 3 1
    let β₁ : ℝ := A 1 1 + A 3 3
    let a : ℝ := A 0 1
    let b : ℝ := A 0 1 * A 2 2 - A 2 1 * A 0 2
    let c : ℝ := B 1 0
    let d : ℝ := B 1 0 * A 3 3 - B 3 0 * A 1 3
    delayCharQuasipoly A B τ z =
      (z ^ 2 - (α₁ : ℂ) * z + (α₀ : ℂ)) * (z ^ 2 - (β₁ : ℂ) * z + (β₀ : ℂ)) -
        Complex.exp (-z * (τ : ℂ)) * ((a : ℂ) * z - (b : ℂ)) * ((c : ℂ) * z - (d : ℂ)) := by
  have hB_eq : ∀ i j : Fin 4, (i, j) ≠ (1, 0) → (i, j) ≠ (3, 0) → B i j = 0 :=
    fun i j h1 h2 ↦ hB i j (fun ⟨hi, hj⟩ ↦ h1 (Prod.ext hi hj)) (fun ⟨hi, hj⟩ ↦ h2 (Prod.ext hi hj))
  rw [delayCharQuasipoly_def, Matrix.det_fin_four_quartic_routh_hurwitz]
  simp only [delayCharMatrix_def, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Complex.coe_algebraMap,
    hA03, hA10, hA12, hA23, hA30, hA32,
    hB_eq 0 0 (by decide) (by decide), hB_eq 0 1 (by decide) (by decide),
    hB_eq 0 2 (by decide) (by decide), hB_eq 0 3 (by decide) (by decide),
    hB_eq 1 1 (by decide) (by decide), hB_eq 1 2 (by decide) (by decide),
    hB_eq 1 3 (by decide) (by decide),
    hB_eq 2 0 (by decide) (by decide), hB_eq 2 1 (by decide) (by decide),
    hB_eq 2 2 (by decide) (by decide), hB_eq 2 3 (by decide) (by decide),
    hB_eq 3 1 (by decide) (by decide), hB_eq 3 2 (by decide) (by decide),
    hB_eq 3 3 (by decide) (by decide)]
  norm_num
  ring

/-- Characteristic quasi-polynomial of the Cournot linearization `(D.linMatA ..., D.linMatB ...)`
expressed via `α₀, α₁, β₀, β₁, a, b, c, d`. -/
theorem delayCharQuasipoly_duopoly_eq
    (x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂'' : ℝ) (τ : ℝ) (z : ℂ) :
    let A := D.linMatA x₁ x₂ p₀ p₁ p₂ F₁' F₁'' F₂' F₂'' c₁'' c₂''
    let B := D.linMatB x₂ p₀ p₁ p₂ F₂' F₂''
    let α₀ : ℝ := A 0 0 * A 2 2 - A 0 2 * A 2 0
    let α₁ : ℝ := A 0 0 + A 2 2
    let β₀ : ℝ := A 1 1 * A 3 3 - A 1 3 * A 3 1
    let β₁ : ℝ := A 1 1 + A 3 3
    let a : ℝ := A 0 1
    let b : ℝ := A 0 1 * A 2 2 - A 2 1 * A 0 2
    let c : ℝ := B 1 0
    let d : ℝ := B 1 0 * A 3 3 - B 3 0 * A 1 3
    delayCharQuasipoly A B τ z =
      (z ^ 2 - (α₁ : ℂ) * z + (α₀ : ℂ)) * (z ^ 2 - (β₁ : ℂ) * z + (β₀ : ℂ)) -
        Complex.exp (-z * (τ : ℂ)) * ((a : ℂ) * z - (b : ℂ)) * ((c : ℂ) * z - (d : ℂ)) := by
  refine delayCharQuasipoly_block_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ τ z <;>
    simp only [linMatA_def, linMatB_def, Matrix.of_apply]
  intro i j h1 h2
  fin_cases i <;> fin_cases j <;> simp_all

end Dynamics

/-! ### 3. Assumption A Specialization and Equilibrium -/

section AssumptionA

/-- Cournot duopoly under **Assumption A**: inverse demand $p(y) = 1/y$, quadratic penalty
$F(u) = \frac{1}{2} s \sigma u^2$, and linear costs $C_l(x_l) = c_l x_l$. -/
noncomputable def assumptionA (c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ) : Duopoly where
  invDemand := fun y ↦ y⁻¹
  penalty := fun u ↦ (1 / 2 : ℝ) * s * σ * u ^ 2
  cost₁ := fun x ↦ c₁ * x
  cost₂ := fun x ↦ c₂ * x
  taxRate := σ
  auditProb₁ := q₁
  auditProb₂ := q₂
  speed₁ := k₁
  speed₂ := k₂
  speed₃ := k₃
  speed₄ := k₄

@[simp, grind =]
lemma assumptionA_invDemand (c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄ y : ℝ) :
    (assumptionA c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄).invDemand y = y⁻¹ := rfl

@[simp, grind =]
lemma assumptionA_penalty (c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄ u : ℝ) :
    (assumptionA c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄).penalty u = (1 / 2 : ℝ) * s * σ * u ^ 2 :=
  rfl

@[simp, grind =]
lemma assumptionA_cost₁ (c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄ x : ℝ) :
    (assumptionA c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄).cost₁ x = c₁ * x := rfl

@[simp, grind =]
lemma assumptionA_cost₂ (c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄ x : ℝ) :
    (assumptionA c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄).cost₂ x = c₂ * x := rfl

@[simp, grind =]
lemma assumptionA_taxRate (c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ) :
    (assumptionA c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄).taxRate = σ := rfl

@[simp, grind =]
lemma assumptionA_auditProb₁ (c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ) :
    (assumptionA c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄).auditProb₁ = q₁ := rfl

@[simp, grind =]
lemma assumptionA_auditProb₂ (c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ) :
    (assumptionA c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄).auditProb₂ = q₂ := rfl

@[simp, grind =]
lemma assumptionA_speed₁ (c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ) :
    (assumptionA c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄).speed₁ = k₁ := rfl

@[simp, grind =]
lemma assumptionA_speed₂ (c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ) :
    (assumptionA c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄).speed₂ = k₂ := rfl

@[simp, grind =]
lemma assumptionA_speed₃ (c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ) :
    (assumptionA c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄).speed₃ = k₃ := rfl

@[simp, grind =]
lemma assumptionA_speed₄ (c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ) :
    (assumptionA c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄).speed₄ = k₄ := rfl

/-- Explicit equilibrium point $(x_1^*, x_2^*, z_1^*, z_2^*)$ under Assumption A. -/
noncomputable def assumptionAEq (c₁ c₂ s σ q₁ q₂ : ℝ) : Fin 4 → ℝ
  | 0 => (1 - σ) / (c₁ + c₂) ^ 2 * c₂
  | 1 => (1 - σ) / (c₁ + c₂) ^ 2 * c₁
  | 2 => c₂ / (c₁ + c₂) - (1 - q₁) / (s * q₁)
  | _ => c₁ / (c₁ + c₂) - (1 - q₂) / (s * q₂)

/-- Definitional unfolding of `Papers.«arxiv-2103.02719».Duopoly.assumptionAEq`. -/
lemma assumptionAEq_def (c₁ c₂ s σ q₁ q₂ : ℝ) :
    assumptionAEq c₁ c₂ s σ q₁ q₂ = fun i ↦ match i with
      | 0 => (1 - σ) / (c₁ + c₂) ^ 2 * c₂
      | 1 => (1 - σ) / (c₁ + c₂) ^ 2 * c₁
      | 2 => c₂ / (c₁ + c₂) - (1 - q₁) / (s * q₁)
      | _ => c₁ / (c₁ + c₂) - (1 - q₂) / (s * q₂) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =]
lemma assumptionAEq_zero (c₁ c₂ s σ q₁ q₂ : ℝ) :
    assumptionAEq c₁ c₂ s σ q₁ q₂ 0 = (1 - σ) / (c₁ + c₂) ^ 2 * c₂ := rfl

@[simp, grind =]
lemma assumptionAEq_one (c₁ c₂ s σ q₁ q₂ : ℝ) :
    assumptionAEq c₁ c₂ s σ q₁ q₂ 1 = (1 - σ) / (c₁ + c₂) ^ 2 * c₁ := rfl

@[simp, grind =]
lemma assumptionAEq_two (c₁ c₂ s σ q₁ q₂ : ℝ) :
    assumptionAEq c₁ c₂ s σ q₁ q₂ 2 = c₂ / (c₁ + c₂) - (1 - q₁) / (s * q₁) := rfl

@[simp, grind =]
lemma assumptionAEq_three (c₁ c₂ s σ q₁ q₂ : ℝ) :
    assumptionAEq c₁ c₂ s σ q₁ q₂ 3 = c₁ / (c₁ + c₂) - (1 - q₂) / (s * q₂) := rfl

/-- Total equilibrium output $x_1^* + x_2^* = (1 - \sigma)/(c_1 + c_2)$ under Assumption A. -/
lemma assumptionAEq_sum (c₁ c₂ s σ q₁ q₂ : ℝ) (hc : c₁ + c₂ ≠ 0) :
    assumptionAEq c₁ c₂ s σ q₁ q₂ 0 + assumptionAEq c₁ c₂ s σ q₁ q₂ 1 = (1 - σ) / (c₁ + c₂) := by
  simp only [assumptionAEq_zero, assumptionAEq_one]
  field_simp [hc]
  ring

/-- Under Assumption A ($c_1 + c_2 \ne 0$, $\sigma \ne 1$, $s \ne 0$, $q_1 \ne 0$, $q_2 \ne 0$),
`assumptionAEq c₁ c₂ s σ q₁ q₂` is an equilibrium point of the delayed Cournot gradient system. -/
theorem isEquilibrium_assumptionAEq {c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ}
    (hc : c₁ + c₂ ≠ 0) (hσ : 1 - σ ≠ 0) (hs : s ≠ 0) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    (assumptionA c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄).IsEquilibrium
      (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ s * σ * u) (fun _ ↦ c₁) (fun _ ↦ c₂)
      (assumptionAEq c₁ c₂ s σ q₁ q₂) := by
  rw [isEquilibrium_iff]
  ext i
  fin_cases i
  · change (assumptionA c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄).delayRHS
      (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ s * σ * u) (fun _ ↦ c₁) (fun _ ↦ c₂)
      (assumptionAEq c₁ c₂ s σ q₁ q₂) (assumptionAEq c₁ c₂ s σ q₁ q₂) 0 = 0
    simp only [delayRHS_zero, grad₁X_def, assumptionA_invDemand, assumptionA_taxRate,
      assumptionA_auditProb₁]
    rw [assumptionAEq_sum c₁ c₂ s σ q₁ q₂ hc]
    simp only [assumptionAEq_zero, assumptionAEq_two]
    field_simp [hc, hσ, hs, hq₁]; ring
  · change (assumptionA c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄).delayRHS
      (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ s * σ * u) (fun _ ↦ c₁) (fun _ ↦ c₂)
      (assumptionAEq c₁ c₂ s σ q₁ q₂) (assumptionAEq c₁ c₂ s σ q₁ q₂) 1 = 0
    simp only [delayRHS_one, grad₂X_def, assumptionA_invDemand, assumptionA_taxRate,
      assumptionA_auditProb₂]
    rw [assumptionAEq_sum c₁ c₂ s σ q₁ q₂ hc]
    simp only [assumptionAEq_one, assumptionAEq_three]
    field_simp [hc, hσ, hs, hq₂]; ring
  · change (assumptionA c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄).delayRHS
      (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ s * σ * u) (fun _ ↦ c₁) (fun _ ↦ c₂)
      (assumptionAEq c₁ c₂ s σ q₁ q₂) (assumptionAEq c₁ c₂ s σ q₁ q₂) 2 = 0
    simp only [delayRHS_two, grad₁Z_def, assumptionA_invDemand, assumptionA_taxRate,
      assumptionA_auditProb₁]
    rw [assumptionAEq_sum c₁ c₂ s σ q₁ q₂ hc]
    simp only [assumptionAEq_zero, assumptionAEq_two]
    field_simp [hc, hσ, hs, hq₁]; ring
  · change (assumptionA c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄).delayRHS
      (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ s * σ * u) (fun _ ↦ c₁) (fun _ ↦ c₂)
      (assumptionAEq c₁ c₂ s σ q₁ q₂) (assumptionAEq c₁ c₂ s σ q₁ q₂) 3 = 0
    simp only [delayRHS_three, grad₂Z_def, assumptionA_invDemand, assumptionA_taxRate,
      assumptionA_auditProb₂]
    rw [assumptionAEq_sum c₁ c₂ s σ q₁ q₂ hc]
    simp only [assumptionAEq_one, assumptionAEq_three]
    field_simp [hc, hσ, hs, hq₂]; ring

/-- Uniqueness of the Assumption A equilibrium in the region $x_1 + x_2 \ne 0$ when
$\sigma \in (0, 1)$, $s \ne 0$, $q_1, q_2 \ne 0$, $c_1 + c_2 \ne 0$, and
$k_1, k_2, k_3, k_4 \ne 0$. -/
theorem eq_assumptionAEq_of_isEquilibrium {c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ} {x : Fin 4 → ℝ}
    (hc : c₁ + c₂ ≠ 0) (hσ0 : σ ≠ 0) (hσ1 : 1 - σ ≠ 0)
    (hs : s ≠ 0) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) (hk₃ : k₃ ≠ 0) (hk₄ : k₄ ≠ 0)
    (hy : x 0 + x 1 ≠ 0)
    (heq : (assumptionA c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄).IsEquilibrium
      (fun y ↦ -(y ^ 2)⁻¹) (fun u ↦ s * σ * u) (fun _ ↦ c₁) (fun _ ↦ c₂) x) :
    x = assumptionAEq c₁ c₂ s σ q₁ q₂ := by
  have hgrads := (isEquilibrium_iff_grad_eq_zero _ hk₁ hk₂ hk₃ hk₄).mp heq
  obtain ⟨hg₁X, hg₂X, hg₁Z, hg₂Z⟩ := hgrads
  simp only [grad₁X_def, grad₂X_def, grad₁Z_def, grad₂Z_def,
    assumptionA_invDemand, assumptionA_taxRate,
    assumptionA_auditProb₁, assumptionA_auditProb₂] at hg₁X hg₂X hg₁Z hg₂Z
  have hF₁ : s * σ * (x 0 * (x 0 + x 1)⁻¹ - x 2) = (1 - q₁) * σ / q₁ := by
    have hmul : q₁ * (s * σ * (x 0 * (x 0 + x 1)⁻¹ - x 2)) = (1 - q₁) * σ := by linarith
    calc s * σ * (x 0 * (x 0 + x 1)⁻¹ - x 2)
        = q₁⁻¹ * (q₁ * (s * σ * (x 0 * (x 0 + x 1)⁻¹ - x 2))) := by field_simp [hq₁]
      _ = q₁⁻¹ * ((1 - q₁) * σ) := by rw [hmul]
      _ = (1 - q₁) * σ / q₁ := by ring
  have hF₂ : s * σ * (x 1 * (x 0 + x 1)⁻¹ - x 3) = (1 - q₂) * σ / q₂ := by
    have hmul : q₂ * (s * σ * (x 1 * (x 0 + x 1)⁻¹ - x 3)) = (1 - q₂) * σ := by linarith
    calc s * σ * (x 1 * (x 0 + x 1)⁻¹ - x 3)
        = q₂⁻¹ * (q₂ * (s * σ * (x 1 * (x 0 + x 1)⁻¹ - x 3))) := by field_simp [hq₂]
      _ = q₂⁻¹ * ((1 - q₂) * σ) := by rw [hmul]
      _ = (1 - q₂) * σ / q₂ := by ring
  have hm₁ : 1 - q₁ * σ - q₁ * (s * σ * (x 0 * (x 0 + x 1)⁻¹ - x 2)) = 1 - σ := by
    rw [hF₁]; field_simp [hq₁]; ring
  have hm₂ : 1 - q₂ * σ - q₂ * (s * σ * (x 1 * (x 0 + x 1)⁻¹ - x 3)) = 1 - σ := by
    rw [hF₂]; field_simp [hq₂]; ring
  rw [hm₁] at hg₁X
  rw [hm₂] at hg₂X
  have hx0_eq : x 0 = (x 0 + x 1) - c₁ / (1 - σ) * (x 0 + x 1) ^ 2 := by
    have hmul : (1 - σ) * ((x 0 + x 1)⁻¹ + x 0 * -((x 0 + x 1) ^ 2)⁻¹) = c₁ := by linarith
    have hmul2 : (1 - σ) * ((x 0 + x 1) - x 0) = c₁ * (x 0 + x 1) ^ 2 := by
      calc (1 - σ) * ((x 0 + x 1) - x 0)
          = (1 - σ) * ((x 0 + x 1)⁻¹ + x 0 * -((x 0 + x 1) ^ 2)⁻¹) * (x 0 + x 1) ^ 2 := by
            field_simp [hy]; ring
        _ = c₁ * (x 0 + x 1) ^ 2 := by rw [hmul]
    field_simp [hσ1]
    linarith
  have hx1_eq : x 1 = (x 0 + x 1) - c₂ / (1 - σ) * (x 0 + x 1) ^ 2 := by
    have hmul : (1 - σ) * ((x 0 + x 1)⁻¹ + x 1 * -((x 0 + x 1) ^ 2)⁻¹) = c₂ := by linarith
    have hmul2 : (1 - σ) * ((x 0 + x 1) - x 1) = c₂ * (x 0 + x 1) ^ 2 := by
      calc (1 - σ) * ((x 0 + x 1) - x 1)
          = (1 - σ) * ((x 0 + x 1)⁻¹ + x 1 * -((x 0 + x 1) ^ 2)⁻¹) * (x 0 + x 1) ^ 2 := by
            field_simp [hy]; ring
        _ = c₂ * (x 0 + x 1) ^ 2 := by rw [hmul]
    field_simp [hσ1]
    linarith
  have hysum : x 0 + x 1 = (1 - σ) / (c₁ + c₂) := by
    have hadd : x 0 + x 1 = 2 * (x 0 + x 1) - (c₁ / (1 - σ) + c₂ / (1 - σ)) * (x 0 + x 1) ^ 2 := by
      linarith [hx0_eq, hx1_eq]
    have hadd2 : (c₁ + c₂) / (1 - σ) * (x 0 + x 1) ^ 2 = x 0 + x 1 := by
      calc (c₁ + c₂) / (1 - σ) * (x 0 + x 1) ^ 2
          = (c₁ / (1 - σ) + c₂ / (1 - σ)) * (x 0 + x 1) ^ 2 := by ring
        _ = x 0 + x 1 := by linarith [hadd]
    have hadd3 : (c₁ + c₂) * (x 0 + x 1) ^ 2 = (1 - σ) * (x 0 + x 1) := by
      calc (c₁ + c₂) * (x 0 + x 1) ^ 2
          = (1 - σ) * ((c₁ + c₂) / (1 - σ) * (x 0 + x 1) ^ 2) := by field_simp [hσ1]
        _ = (1 - σ) * (x 0 + x 1) := by rw [hadd2]
    have hprod : (c₁ + c₂) * (x 0 + x 1) = 1 - σ := by
      apply (mul_left_inj' hy).mp
      linarith [hadd3]
    calc x 0 + x 1 = (c₁ + c₂)⁻¹ * ((c₁ + c₂) * (x 0 + x 1)) := by field_simp [hc]
      _ = (c₁ + c₂)⁻¹ * (1 - σ) := by rw [hprod]
      _ = (1 - σ) / (c₁ + c₂) := by ring
  have h0 : x 0 = (1 - σ) / (c₁ + c₂) ^ 2 * c₂ := by
    rw [hx0_eq, hysum]
    field_simp [hc, hσ1]
    ring
  have h1 : x 1 = (1 - σ) / (c₁ + c₂) ^ 2 * c₁ := by
    rw [hx1_eq, hysum]
    field_simp [hc, hσ1]
    ring
  have h2 : x 2 = c₂ / (c₁ + c₂) - (1 - q₁) / (s * q₁) := by
    rw [hysum, h0] at hF₁
    have hx2 : x 2 = ((1 - σ) / (c₁ + c₂) ^ 2 * c₂) * ((1 - σ) / (c₁ + c₂))⁻¹ -
        (1 - q₁) / (s * q₁) := by
      apply (mul_right_inj' (mul_ne_zero hs hσ0)).mp
      calc s * σ * x 2
          = s * σ * (((1 - σ) / (c₁ + c₂) ^ 2 * c₂) * ((1 - σ) / (c₁ + c₂))⁻¹) -
              (1 - q₁) * σ / q₁ := by linarith [hF₁]
        _ = s * σ * (((1 - σ) / (c₁ + c₂) ^ 2 * c₂) * ((1 - σ) / (c₁ + c₂))⁻¹ -
              (1 - q₁) / (s * q₁)) := by
            field_simp [hs, hq₁, hσ0]
    rw [hx2]
    field_simp [hc, hσ1, hs, hq₁]
  have h3 : x 3 = c₁ / (c₁ + c₂) - (1 - q₂) / (s * q₂) := by
    rw [hysum, h1] at hF₂
    have hx3 : x 3 = ((1 - σ) / (c₁ + c₂) ^ 2 * c₁) * ((1 - σ) / (c₁ + c₂))⁻¹ -
        (1 - q₂) / (s * q₂) := by
      apply (mul_right_inj' (mul_ne_zero hs hσ0)).mp
      calc s * σ * x 3
          = s * σ * (((1 - σ) / (c₁ + c₂) ^ 2 * c₁) * ((1 - σ) / (c₁ + c₂))⁻¹) -
              (1 - q₂) * σ / q₂ := by linarith [hF₂]
        _ = s * σ * (((1 - σ) / (c₁ + c₂) ^ 2 * c₁) * ((1 - σ) / (c₁ + c₂))⁻¹ -
              (1 - q₂) / (s * q₂)) := by
            field_simp [hs, hq₂, hσ0]
    rw [hx3]
    field_simp [hc, hσ1, hs, hq₂]
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Fréchet linearization of the Assumption A delayed Cournot gradient system at its equilibrium
`assumptionAEq c₁ c₂ s σ q₁ q₂`. -/
theorem hasFDerivAt_assumptionA {c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄ : ℝ}
    (hc : c₁ + c₂ ≠ 0) (hσ : 1 - σ ≠ 0) (hs : s ≠ 0) (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) :
    let D := assumptionA c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄
    let x := assumptionAEq c₁ c₂ s σ q₁ q₂
    let y := (1 - σ) / (c₁ + c₂)
    let p₀ := y⁻¹
    let p₁ := -(y ^ 2)⁻¹
    let p₂ := 2 / y ^ 3
    let F₁' := (1 - q₁) * σ / q₁
    let F₂' := (1 - q₂) * σ / q₂
    let F'' := s * σ
    HasFDerivAt (fun v : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦
        D.delayRHS (fun t ↦ -(t ^ 2)⁻¹) (fun u ↦ s * σ * u) (fun _ ↦ c₁) (fun _ ↦ c₂) v.1 v.2)
      ((mulVecCLM (D.linMatA (x 0) (x 1) p₀ p₁ p₂ F₁' F'' F₂' F'' 0 0)).comp
          (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)) +
        (mulVecCLM (D.linMatB (x 1) p₀ p₁ p₂ F₂' F'')).comp
          (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))) (x, x) := by
  dsimp only
  set x := assumptionAEq c₁ c₂ s σ q₁ q₂
  have hy_eq : x 0 + x 1 = (1 - σ) / (c₁ + c₂) := assumptionAEq_sum c₁ c₂ s σ q₁ q₂ hc
  have hy_ne : x 0 + x 1 ≠ 0 := by rw [hy_eq]; exact div_ne_zero hσ hc
  have hp₀ : HasDerivAt (assumptionA c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄).invDemand
      (-((x 0 + x 1) ^ 2)⁻¹) (x 0 + x 1) := by
    convert hasDerivAt_inv hy_ne using 1
    ext t
    exact assumptionA_invDemand c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄ t
  have hp₁ : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)⁻¹) (2 / (x 0 + x 1) ^ 3) (x 0 + x 1) := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * (x 0 + x 1)) (x 0 + x 1) := by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] using
        hasDerivAt_pow 2 (x 0 + x 1)
    have hinv : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹)
        (-(2 * (x 0 + x 1)) / ((x 0 + x 1) ^ 2) ^ 2) (x 0 + x 1) :=
      hsq.inv (pow_ne_zero 2 hy_ne)
    convert hinv.neg using 1
    field_simp [hy_ne]
  have hF₁ : HasDerivAt (fun u : ℝ ↦ s * σ * u) (s * σ)
      (x 0 * (x 0 + x 1)⁻¹ - x 2) := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id _).const_mul (s * σ)
  have hF₂ : HasDerivAt (fun u : ℝ ↦ s * σ * u) (s * σ)
      (x 1 * (x 0 + x 1)⁻¹ - x 3) := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id _).const_mul (s * σ)
  have hc₁ : HasDerivAt (fun _ : ℝ ↦ c₁) 0 (x 0) := hasDerivAt_const (x 0) c₁
  have hc₂ : HasDerivAt (fun _ : ℝ ↦ c₂) 0 (x 1) := hasDerivAt_const (x 1) c₂
  have hF₁_eq : s * σ * (x 0 * (x 0 + x 1)⁻¹ - x 2) = (1 - q₁) * σ / q₁ := by
    rw [hy_eq]
    simp only [x, assumptionAEq_zero, assumptionAEq_two]
    field_simp [hc, hσ, hs, hq₁]
    ring
  have hF₂_eq : s * σ * (x 1 * (x 0 + x 1)⁻¹ - x 3) = (1 - q₂) * σ / q₂ := by
    rw [hy_eq]
    simp only [x, assumptionAEq_one, assumptionAEq_three]
    field_simp [hc, hσ, hs, hq₂]
    ring
  have hd := (assumptionA c₁ c₂ s σ q₁ q₂ k₁ k₂ k₃ k₄).hasFDerivAt_delayRHS
    hp₀ hp₁ hF₁ hF₂ hc₁ hc₂
  simp only [assumptionA_invDemand] at hd
  rw [hF₁_eq, hF₂_eq, hy_eq] at hd
  exact hd

/-- Unconditional non-degenerate non-vacuity witness for `Duopoly.criticalPoint_of_isLocalMax`:
under Assumption A with `c₁ = c₂ = 1`, `s = 40`, `σ = 1 / 10`, `q₁ = q₂ = 1 / 2`, and
`k₁ = k₂ = k₃ = k₄ = 1`, all differentiability and local-maximality hypotheses hold at the
positive interior equilibrium `assumptionAEq 1 1 40 (1 / 10) (1 / 2) (1 / 2)`. -/
theorem criticalPoint_of_isLocalMax_witness :
    let D := assumptionA 1 1 40 (1 / 10) (1 / 2) (1 / 2) 1 1 1 1
    let x := assumptionAEq 1 1 40 (1 / 10) (1 / 2) (1 / 2)
    let p' : ℝ → ℝ := fun y ↦ -(y ^ 2)⁻¹
    let F' : ℝ → ℝ := fun u ↦ 40 * (1 / 10) * u
    let c₁' : ℝ → ℝ := fun _ ↦ 1
    let c₂' : ℝ → ℝ := fun _ ↦ 1
    (0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3) ∧
    HasDerivAt D.invDemand (p' (x 0 + x 1)) (x 0 + x 1) ∧
    HasDerivAt D.penalty (F' (x 0 * D.invDemand (x 0 + x 1) - x 2))
      (x 0 * D.invDemand (x 0 + x 1) - x 2) ∧
    HasDerivAt D.penalty (F' (x 1 * D.invDemand (x 0 + x 1) - x 3))
      (x 1 * D.invDemand (x 0 + x 1) - x 3) ∧
    HasDerivAt D.cost₁ (c₁' (x 0)) (x 0) ∧
    HasDerivAt D.cost₂ (c₂' (x 1)) (x 1) ∧
    IsLocalMax (fun t ↦ D.profit₁ t (x 1) (x 2)) (x 0) ∧
    IsLocalMax (fun t ↦ D.profit₁ (x 0) (x 1) t) (x 2) ∧
    IsLocalMax (fun t ↦ D.profit₂ (x 0) t (x 3)) (x 1) ∧
    IsLocalMax (fun t ↦ D.profit₂ (x 0) (x 1) t) (x 3) ∧
    (D.grad₁X p' F' c₁' (x 0) (x 1) (x 2) = 0 ∧
      D.grad₁Z F' (x 0) (x 1) (x 2) = 0 ∧
      D.grad₂X p' F' c₂' (x 0) (x 1) (x 3) = 0 ∧
      D.grad₂Z F' (x 0) (x 1) (x 3) = 0) := by
  dsimp only
  set D := assumptionA 1 1 40 (1 / 10) (1 / 2) (1 / 2) 1 1 1 1
  set x := assumptionAEq 1 1 40 (1 / 10) (1 / 2) (1 / 2)
  have hx0 : x 0 = 9 / 40 := by simp only [x, assumptionAEq_zero]; norm_num
  have hx1 : x 1 = 9 / 40 := by simp only [x, assumptionAEq_one]; norm_num
  have hx2 : x 2 = 19 / 40 := by simp only [x, assumptionAEq_two]; norm_num
  have hx3 : x 3 = 19 / 40 := by simp only [x, assumptionAEq_three]; norm_num
  have hpos : 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3 := by
    rw [hx0, hx1, hx2, hx3]; norm_num
  have hsum_ne : x 0 + x 1 ≠ 0 := by rw [hx0, hx1]; norm_num
  have hp : HasDerivAt D.invDemand (-((x 0 + x 1) ^ 2)⁻¹) (x 0 + x 1) :=
    hasDerivAt_inv hsum_ne
  have hF : ∀ u : ℝ, HasDerivAt D.penalty (40 * (1 / 10) * u) u := fun u ↦ by
    have hfn : D.penalty = fun y : ℝ ↦ (1 / 2 : ℝ) * 40 * (1 / 10) * y ^ 2 := by
      ext y; exact assumptionA_penalty 1 1 40 (1 / 10) (1 / 2) (1 / 2) 1 1 1 1 y
    rw [hfn]
    convert (hasDerivAt_pow 2 u).const_mul ((1 / 2 : ℝ) * 40 * (1 / 10)) using 1
    norm_num; ring
  have hF₁ := hF (x 0 * D.invDemand (x 0 + x 1) - x 2)
  have hF₂ := hF (x 1 * D.invDemand (x 0 + x 1) - x 3)
  have hc₁ : HasDerivAt D.cost₁ 1 (x 0) := by
    have hfn : D.cost₁ = fun y : ℝ ↦ (1 : ℝ) * y := by
      ext y; exact assumptionA_cost₁ 1 1 40 (1 / 10) (1 / 2) (1 / 2) 1 1 1 1 y
    rw [hfn]
    simpa only [id_eq, mul_one] using (hasDerivAt_id (x 0)).const_mul (1 : ℝ)
  have hc₂ : HasDerivAt D.cost₂ 1 (x 1) := by
    have hfn : D.cost₂ = fun y : ℝ ↦ (1 : ℝ) * y := by
      ext y; exact assumptionA_cost₂ 1 1 40 (1 / 10) (1 / 2) (1 / 2) 1 1 1 1 y
    rw [hfn]
    simpa only [id_eq, mul_one] using (hasDerivAt_id (x 1)).const_mul (1 : ℝ)
  have hmax_x₁ : IsLocalMax (fun t ↦ D.profit₁ t (x 1) (x 2)) (x 0) := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds hpos.1) fun t ht ↦ ?_
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have hden : 0 < t + x 1 := add_pos ht_pos hpos.2.1
    have hdiff : D.profit₁ t (x 1) (x 2) - D.profit₁ (x 0) (x 1) (x 2) =
        -((t - x 0) ^ 2 / (t + x 1)) -
          (t * (t + x 1)⁻¹ - x 0 * (x 0 + x 1)⁻¹) ^ 2 := by
      simp only [D, profit₁_eq, assumptionA_invDemand, assumptionA_penalty, assumptionA_cost₁,
        assumptionA_taxRate, assumptionA_auditProb₁, hx0, hx1, hx2]
      have htne : t + 9 / 40 ≠ 0 := by linarith
      field_simp [htne]
      ring
    have h1 : 0 ≤ (t - x 0) ^ 2 / (t + x 1) := div_nonneg (sq_nonneg _) hden.le
    have h2 : 0 ≤ (t * (t + x 1)⁻¹ - x 0 * (x 0 + x 1)⁻¹) ^ 2 := sq_nonneg _
    linarith
  have hmax_z₁ : IsLocalMax (fun t ↦ D.profit₁ (x 0) (x 1) t) (x 2) := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hdiff : D.profit₁ (x 0) (x 1) t - D.profit₁ (x 0) (x 1) (x 2) = -(t - x 2) ^ 2 := by
      simp only [D, profit₁_eq, assumptionA_invDemand, assumptionA_penalty, assumptionA_cost₁,
        assumptionA_taxRate, assumptionA_auditProb₁, hx0, hx1, hx2]
      ring
    linarith [sq_nonneg (t - x 2)]
  have hmax_x₂ : IsLocalMax (fun t ↦ D.profit₂ (x 0) t (x 3)) (x 1) := by
    refine Filter.eventually_of_mem (Ioi_mem_nhds hpos.2.1) fun t ht ↦ ?_
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have hden : 0 < x 0 + t := add_pos hpos.1 ht_pos
    have hdiff : D.profit₂ (x 0) t (x 3) - D.profit₂ (x 0) (x 1) (x 3) =
        -((t - x 1) ^ 2 / (x 0 + t)) -
          (t * (x 0 + t)⁻¹ - x 1 * (x 0 + x 1)⁻¹) ^ 2 := by
      simp only [D, profit₂_eq, assumptionA_invDemand, assumptionA_penalty, assumptionA_cost₂,
        assumptionA_taxRate, assumptionA_auditProb₂, hx0, hx1, hx3]
      have htne : 9 / 40 + t ≠ 0 := by linarith
      field_simp [htne]
      ring
    have h1 : 0 ≤ (t - x 1) ^ 2 / (x 0 + t) := div_nonneg (sq_nonneg _) hden.le
    have h2 : 0 ≤ (t * (x 0 + t)⁻¹ - x 1 * (x 0 + x 1)⁻¹) ^ 2 := sq_nonneg _
    linarith
  have hmax_z₂ : IsLocalMax (fun t ↦ D.profit₂ (x 0) (x 1) t) (x 3) := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hdiff : D.profit₂ (x 0) (x 1) t - D.profit₂ (x 0) (x 1) (x 3) = -(t - x 3) ^ 2 := by
      simp only [D, profit₂_eq, assumptionA_invDemand, assumptionA_penalty, assumptionA_cost₂,
        assumptionA_taxRate, assumptionA_auditProb₂, hx0, hx1, hx3]
      ring
    linarith [sq_nonneg (t - x 3)]
  exact ⟨hpos, hp, hF₁, hF₂, hc₁, hc₂, hmax_x₁, hmax_z₁, hmax_x₂, hmax_z₂,
    D.criticalPoint_of_isLocalMax hp hF₁ hF₂ hc₁ hc₂ hmax_x₁ hmax_z₁ hmax_x₂ hmax_z₂⟩

end AssumptionA

end Duopoly

end Papers.arxiv_2103_02719

end
