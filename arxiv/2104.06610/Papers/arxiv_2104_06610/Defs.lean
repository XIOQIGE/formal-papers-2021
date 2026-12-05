module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shuvojit Mondal, Xianbing Cao, Nandadulal
Bairagi, "Study of a Discretized Fractional-order eco-epidemiological model with prey infection",
Fractional Differential Calculus (2020), arXiv:2104.06610v1, https://arxiv.org/abs/2104.06610v1.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Discretized Fractional-Order Eco-Epidemiological System, Equilibria, and Jacobian

This module formalizes Sections 1 and 2.1 (up to the Jacobian linearization) of Mondal, Cao, and
Bairagi (`arXiv:2104.06610v1`):

1. **Parameters and biological state space**: positive eight-parameter biological tuples
   `Papers.arxiv_2104_06610.EcoEpidemiologicalParams`
   (`Papers.arxiv_2104_06610.EcoEpidemiologicalParams.IsPositive`), the closed nonnegative orthant
   `Papers.arxiv_2104_06610.ecoNonnegOrthant` ($\mathbb{R}^3_+$), and the open coexistence octant
   `Papers.arxiv_2104_06610.ecoPositiveOctant` ($\mathrm{int}(\mathbb{R}^3_+)$).
2. **Continuous integer-order and Caputo fractional-order predator-prey-parasite systems**:
   the Holling type II eco-epidemiological vector field `Papers.arxiv_2104_06610.ecoVectorField`
   together with classical ODE solutions `Papers.arxiv_2104_06610.IsIntegerOrderEcoSolution` and
   Caputo fractional solutions `Papers.arxiv_2104_06610.IsCaputoEcoSolution` built on
   `MeasureTheory.caputoDeriv`.
3. **Piecewise-constant Riemann–Liouville discretization**: the fractional step weight
   `Papers.arxiv_2104_06610.fractionalStepWeight` ($\frac{s^\alpha}{\alpha\Gamma(\alpha)}$), the
   local step trajectory `Papers.arxiv_2104_06610.ecoPiecewiseStepTrajectory` on $[ns, (n+1)s)$,
   exact evaluation via the Riemann–Liouville fractional integral
   `MeasureTheory.riemannLiouvilleIntegral`
   (`Papers.arxiv_2104_06610.ecoPiecewiseStepTrajectory_eq_add_riemannLiouvilleIntegral`),
   verification of the piecewise-constant Caputo differential equation
   (`Papers.arxiv_2104_06610.caputoDeriv_ecoPiecewiseStepTrajectory`), grid-limit passage
   $t \to (n+1)s$ to the discrete map `Papers.arxiv_2104_06610.ecoDiscreteMap`, and the forward
   Euler specialization at $\alpha = 1$ (`Papers.arxiv_2104_06610.ecoDiscreteMap_order_one`).
4. **Equilibrium points and exhaustive classification on $\mathbb{R}^3_+$**: the basic reproduction
   number $R_0$ and thresholds $\theta_1, d_1$, the four equilibria $E_0, E_1, E_2, E^*$, their
   biological feasibility characterizations, and the complete classification of all fixed points in
   $\mathbb{R}^3_+$ (`Papers.arxiv_2104_06610.mem_ecoNonnegOrthant_isFixedPt_iff`).
5. **Fréchet differentiability and Jacobian matrix**: the explicit $3 \times 3$ Jacobian matrix
   `Papers.arxiv_2104_06610.ecoJacobian` and proof that it represents the true Fréchet derivative of
   `Papers.arxiv_2104_06610.ecoDiscreteMap` whenever $a + Y \neq 0$
   (`Papers.arxiv_2104_06610.hasFDerivAt_ecoDiscreteMap`,
   `Papers.arxiv_2104_06610.fderiv_ecoDiscreteMap_eq`).

## Main declarations

- `Papers.arxiv_2104_06610.EcoEpidemiologicalParams`,
  `Papers.arxiv_2104_06610.EcoEpidemiologicalParams.IsPositive`,
  `Papers.arxiv_2104_06610.ecoNonnegOrthant`, `Papers.arxiv_2104_06610.ecoPositiveOctant`.
- `Papers.arxiv_2104_06610.ecoVectorField`, `Papers.arxiv_2104_06610.IsIntegerOrderEcoSolution`,
  `Papers.arxiv_2104_06610.IsCaputoEcoSolution`.
- `Papers.arxiv_2104_06610.fractionalStepWeight`,
  `Papers.arxiv_2104_06610.ecoPiecewiseStepTrajectory`,
  `Papers.arxiv_2104_06610.ecoPiecewiseStepTrajectory_eq_add_riemannLiouvilleIntegral`,
  `Papers.arxiv_2104_06610.caputoDeriv_ecoPiecewiseStepTrajectory`,
  `Papers.arxiv_2104_06610.ecoDiscreteMap`, `Papers.arxiv_2104_06610.ecoDiscreteMapPrintedEq3`,
  `Papers.arxiv_2104_06610.ecoDiscreteMap_order_one`.
- `Papers.arxiv_2104_06610.EcoEpidemiologicalParams.basicReproductionNumber`,
  `Papers.arxiv_2104_06610.EcoEpidemiologicalParams.thetaThreshold`,
  `Papers.arxiv_2104_06610.EcoEpidemiologicalParams.dThreshold`,
  `Papers.arxiv_2104_06610.EcoEpidemiologicalParams.trivialEquilibrium`,
  `Papers.arxiv_2104_06610.EcoEpidemiologicalParams.axialEquilibrium`,
  `Papers.arxiv_2104_06610.EcoEpidemiologicalParams.planarEquilibrium`,
  `Papers.arxiv_2104_06610.EcoEpidemiologicalParams.interiorEquilibrium`,
  `Papers.arxiv_2104_06610.mem_ecoNonnegOrthant_isFixedPt_iff`.
- `Papers.arxiv_2104_06610.ecoJacobian`, `Papers.arxiv_2104_06610.hasFDerivAt_ecoDiscreteMap`,
  `Papers.arxiv_2104_06610.fderiv_ecoDiscreteMap_eq`.

## Source correspondence

Corresponds to `Paper_5_Arxiv_21.tex` (`arXiv:2104.06610v1`):
- `\label{sec:1}`:
  - `\label{Eco-epidemiological integer order model}`: `Papers.arxiv_2104_06610.ecoVectorField`,
    `Papers.arxiv_2104_06610.IsIntegerOrderEcoSolution`.
  - `\label{Eco-epidemiological fractional order model}`:
    `Papers.arxiv_2104_06610.IsCaputoEcoSolution`.
- Section 2 (`Discretized fractional-order model and its analysis`):
  - Piecewise-constant Riemann–Liouville step derivation (lines 99–148):
    `Papers.arxiv_2104_06610.fractionalStepWeight`,
    `Papers.arxiv_2104_06610.ecoPiecewiseStepTrajectory`,
    `Papers.arxiv_2104_06610.ecoPiecewiseStepTrajectory_eq_add_riemannLiouvilleIntegral`,
    `Papers.arxiv_2104_06610.caputoDeriv_ecoPiecewiseStepTrajectory`,
    `Papers.arxiv_2104_06610.tendsto_ecoPiecewiseStepTrajectory_next_grid`.
  - `\label{Discrete model}`: `Papers.arxiv_2104_06610.ecoDiscreteMap`,
    `Papers.arxiv_2104_06610.ecoDiscreteMap_order_one`,
    `Papers.arxiv_2104_06610.ecoDiscreteMapPrintedEq3`.
- `\label{subsec:2.1}`:
  - `\label{Equilibrium relation}` and fixed-point classification (lines 157–161):
    `Papers.arxiv_2104_06610.EcoEpidemiologicalParams.trivialEquilibrium`,
    `Papers.arxiv_2104_06610.EcoEpidemiologicalParams.axialEquilibrium`,
    `Papers.arxiv_2104_06610.EcoEpidemiologicalParams.planarEquilibrium`,
    `Papers.arxiv_2104_06610.EcoEpidemiologicalParams.interiorEquilibrium`,
    `Papers.arxiv_2104_06610.planarEquilibrium_pos_iff`,
    `Papers.arxiv_2104_06610.interiorEquilibrium_mem_ecoPositiveOctant_iff`,
    `Papers.arxiv_2104_06610.mem_ecoNonnegOrthant_isFixedPt_iff`.
  - `\label{eq:myeqn}`: `Papers.arxiv_2104_06610.ecoJacobian`,
    `Papers.arxiv_2104_06610.hasFDerivAt_ecoDiscreteMap`,
    `Papers.arxiv_2104_06610.fderiv_ecoDiscreteMap_eq`.

## Formalization Notes

In Eq. (3) (`\label{Discrete model}`, line 150 of `Paper_5_Arxiv_21.tex`, `arXiv:2104.06610v1`),
passing $t \to (n+1)s$ from line 144 typesets the Holling type II denominator in the $Y_{n+1}$
update as $(a + X_n)$ rather than $(a + Y_n)$. All upstream derivations (lines 56, 92, 102, 108,
115–116, 125, 136–137, 144) and all downstream equilibrium and Jacobian formulas (lines 160,
175–177) use $(a + Y_n)$. `Papers.arxiv_2104_06610.ecoDiscreteMap` formalizes the consistent
$(a + Y_n)$ model, while `Papers.arxiv_2104_06610.ecoDiscreteMapPrintedEq3` records the literal
line-150 formula for the counterexample in `Papers/arxiv_2104_06610/Examples.lean` and
`README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Matrix

namespace Papers.arxiv_2104_06610

/-! ### 1. Biological parameters and nonnegative population orthants -/

/-- Biological rate parameters $(r, K, a, \lambda, m, \mu, \theta, d)$ of the three-species
eco-epidemiological predator-prey-parasite system with prey infection and Holling type II
predation. -/
@[ext]
structure EcoEpidemiologicalParams where
  /-- Intrinsic logistic growth rate $r$ of susceptible prey. -/
  r : ℝ
  /-- Environmental carrying capacity $K$ of prey. -/
  K : ℝ
  /-- Holling type II half-saturation constant $a$. -/
  a : ℝ
  /-- Mass-action force of infection $\lambda$. -/
  lam : ℝ
  /-- Maximum predator search/attack rate $m$ on infected prey. -/
  m : ℝ
  /-- Total (natural plus disease-induced) mortality rate $\mu$ of infected prey. -/
  mu : ℝ
  /-- Predator reproductive gain rate $\theta$ from consuming infected prey. -/
  theta : ℝ
  /-- Natural mortality rate $d$ of predator. -/
  d : ℝ

/-- Biological positivity predicate requiring all eight model parameters
$r, K, a, \lambda, m, \mu, \theta, d$ to be strictly positive. -/
def EcoEpidemiologicalParams.IsPositive (p : EcoEpidemiologicalParams) : Prop :=
  0 < p.r ∧ 0 < p.K ∧ 0 < p.a ∧ 0 < p.lam ∧ 0 < p.m ∧ 0 < p.mu ∧ 0 < p.theta ∧ 0 < p.d

/-- Definitional equality for `EcoEpidemiologicalParams.IsPositive`. -/
theorem EcoEpidemiologicalParams.isPositive_def (p : EcoEpidemiologicalParams) :
    p.IsPositive =
      (0 < p.r ∧ 0 < p.K ∧ 0 < p.a ∧ 0 < p.lam ∧ 0 < p.m ∧ 0 < p.mu ∧ 0 < p.theta ∧ 0 < p.d) := rfl

@[simp, grind =]
theorem EcoEpidemiologicalParams.isPositive_iff {p : EcoEpidemiologicalParams} :
    p.IsPositive ↔
      0 < p.r ∧ 0 < p.K ∧ 0 < p.a ∧ 0 < p.lam ∧ 0 < p.m ∧ 0 < p.mu ∧ 0 < p.theta ∧ 0 < p.d :=
  Iff.rfl

section PosExtractors

variable {p : EcoEpidemiologicalParams}

theorem EcoEpidemiologicalParams.IsPositive.r_pos (hp : p.IsPositive) : 0 < p.r := hp.1
theorem EcoEpidemiologicalParams.IsPositive.K_pos (hp : p.IsPositive) : 0 < p.K := hp.2.1
theorem EcoEpidemiologicalParams.IsPositive.a_pos (hp : p.IsPositive) : 0 < p.a := hp.2.2.1
theorem EcoEpidemiologicalParams.IsPositive.lam_pos (hp : p.IsPositive) : 0 < p.lam := hp.2.2.2.1
theorem EcoEpidemiologicalParams.IsPositive.m_pos (hp : p.IsPositive) : 0 < p.m := hp.2.2.2.2.1
theorem EcoEpidemiologicalParams.IsPositive.mu_pos (hp : p.IsPositive) : 0 < p.mu :=
  hp.2.2.2.2.2.1
theorem EcoEpidemiologicalParams.IsPositive.theta_pos (hp : p.IsPositive) : 0 < p.theta :=
  hp.2.2.2.2.2.2.1
theorem EcoEpidemiologicalParams.IsPositive.d_pos (hp : p.IsPositive) : 0 < p.d :=
  hp.2.2.2.2.2.2.2

end PosExtractors

/-- Closed nonnegative population orthant $\mathbb{R}^3_+ = \{u : \mathrm{Fin}\, 3 \to \mathbb{R}
\mid \forall i,\, 0 \le u_i\}$. -/
def ecoNonnegOrthant : Set (Fin 3 → ℝ) :=
  {u | ∀ i, 0 ≤ u i}

/-- Definitional equality for `Papers.arxiv_2104_06610.ecoNonnegOrthant`. -/
theorem ecoNonnegOrthant_def : ecoNonnegOrthant = {u : Fin 3 → ℝ | ∀ i, 0 ≤ u i} := rfl

@[simp, grind =]
theorem mem_ecoNonnegOrthant_iff {u : Fin 3 → ℝ} :
    u ∈ ecoNonnegOrthant ↔ ∀ i, 0 ≤ u i := Iff.rfl

/-- Strictly positive coexistence octant $\mathrm{int}(\mathbb{R}^3_+) =
\{u : \mathrm{Fin}\, 3 \to \mathbb{R} \mid \forall i,\, 0 < u_i\}$. -/
def ecoPositiveOctant : Set (Fin 3 → ℝ) :=
  {u | ∀ i, 0 < u i}

/-- Definitional equality for `Papers.arxiv_2104_06610.ecoPositiveOctant`. -/
theorem ecoPositiveOctant_def : ecoPositiveOctant = {u : Fin 3 → ℝ | ∀ i, 0 < u i} := rfl

@[simp, grind =]
theorem mem_ecoPositiveOctant_iff {u : Fin 3 → ℝ} :
    u ∈ ecoPositiveOctant ↔ ∀ i, 0 < u i := Iff.rfl

/-- Every state in `ecoPositiveOctant` belongs to `ecoNonnegOrthant`. -/
theorem ecoPositiveOctant_subset_ecoNonnegOrthant :
    ecoPositiveOctant ⊆ ecoNonnegOrthant :=
  fun _ hu i ↦ (hu i).le

/-- On `ecoNonnegOrthant`, the Holling type II denominator $a + Y$ is strictly positive whenever
$a > 0$. -/
theorem denom_pos_of_mem_ecoNonnegOrthant {p : EcoEpidemiologicalParams}
    (hp : p.IsPositive) {u : Fin 3 → ℝ} (hu : u ∈ ecoNonnegOrthant) :
    0 < p.a + u 1 :=
  add_pos_of_pos_of_nonneg hp.a_pos (hu 1)

/-! ### 2. Continuous integer-order and Caputo fractional-order PPP systems -/

/-- Three-dimensional predator-prey-parasite reaction vector field $(f_X, f_Y, f_Z)$ on
$\mathrm{Fin}\, 3 \to \mathbb{R}$ with susceptible prey $X = u_0$, infected prey $Y = u_1$, and
predator $Z = u_2$:
$$
\begin{aligned}
f_X(X, Y, Z) &= r X \left(1 - \frac{X + Y}{K}\right) - \lambda Y X, \\
f_Y(X, Y, Z) &= \lambda Y X - \frac{m Y Z}{a + Y} - \mu Y, \\
f_Z(X, Y, Z) &= \frac{\theta Y Z}{a + Y} - d Z.
\end{aligned}
$$ -/
noncomputable def ecoVectorField (p : EcoEpidemiologicalParams) (u : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => p.r * u 0 * (1 - (u 0 + u 1) / p.K) - p.lam * u 1 * u 0
  | 1 => p.lam * u 1 * u 0 - p.m * u 1 * u 2 / (p.a + u 1) - p.mu * u 1
  | 2 => p.theta * u 1 * u 2 / (p.a + u 1) - p.d * u 2

/-- Definitional formula for `Papers.arxiv_2104_06610.ecoVectorField`. -/
theorem ecoVectorField_def (p : EcoEpidemiologicalParams) (u : Fin 3 → ℝ) :
    ecoVectorField p u = fun
      | 0 => p.r * u 0 * (1 - (u 0 + u 1) / p.K) - p.lam * u 1 * u 0
      | 1 => p.lam * u 1 * u 0 - p.m * u 1 * u 2 / (p.a + u 1) - p.mu * u 1
      | 2 => p.theta * u 1 * u 2 / (p.a + u 1) - p.d * u 2 := rfl

@[simp, grind =]
theorem ecoVectorField_zero (p : EcoEpidemiologicalParams) (u : Fin 3 → ℝ) :
    ecoVectorField p u 0 = p.r * u 0 * (1 - (u 0 + u 1) / p.K) - p.lam * u 1 * u 0 := rfl

@[simp, grind =]
theorem ecoVectorField_one (p : EcoEpidemiologicalParams) (u : Fin 3 → ℝ) :
    ecoVectorField p u 1 =
      p.lam * u 1 * u 0 - p.m * u 1 * u 2 / (p.a + u 1) - p.mu * u 1 := rfl

@[simp, grind =]
theorem ecoVectorField_two (p : EcoEpidemiologicalParams) (u : Fin 3 → ℝ) :
    ecoVectorField p u 2 = p.theta * u 1 * u 2 / (p.a + u 1) - p.d * u 2 := rfl

/-- Solution predicate for the continuous-time integer-order predator-prey-parasite ODE system
$u'(t) = \mathrm{ecoVectorField}(p, u(t))$ on a time domain $I \subseteq \mathbb{R}$. -/
def IsIntegerOrderEcoSolution (p : EcoEpidemiologicalParams) (u : ℝ → Fin 3 → ℝ)
    (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt u (ecoVectorField p (u t)) t

/-- Definitional equality for `Papers.arxiv_2104_06610.IsIntegerOrderEcoSolution`. -/
theorem isIntegerOrderEcoSolution_def (p : EcoEpidemiologicalParams) (u : ℝ → Fin 3 → ℝ)
    (I : Set ℝ) :
    IsIntegerOrderEcoSolution p u I = ∀ t ∈ I, HasDerivAt u (ecoVectorField p (u t)) t := rfl

@[simp, grind =]
theorem isIntegerOrderEcoSolution_iff {p : EcoEpidemiologicalParams} {u : ℝ → Fin 3 → ℝ}
    {I : Set ℝ} :
    IsIntegerOrderEcoSolution p u I ↔ ∀ t ∈ I, HasDerivAt u (ecoVectorField p (u t)) t :=
  Iff.rfl

/-- Solution predicate for the continuous-time Caputo fractional-order predator-prey-parasite
system $({}^C_0 D_t^\alpha u)(t) = \mathrm{ecoVectorField}(p, u(t))$ on $I \subseteq \mathbb{R}$
with positive initial state $u(0) \in \mathrm{int}(\mathbb{R}^3_+)$. -/
def IsCaputoEcoSolution (p : EcoEpidemiologicalParams) (α : ℝ) (u : ℝ → Fin 3 → ℝ)
    (I : Set ℝ) : Prop :=
  u 0 ∈ ecoPositiveOctant ∧
    ∀ t ∈ I, MeasureTheory.caputoDeriv α 0 u t = ecoVectorField p (u t)

/-- Definitional equality for `Papers.arxiv_2104_06610.IsCaputoEcoSolution`. -/
theorem isCaputoEcoSolution_def (p : EcoEpidemiologicalParams) (α : ℝ) (u : ℝ → Fin 3 → ℝ)
    (I : Set ℝ) :
    IsCaputoEcoSolution p α u I =
      (u 0 ∈ ecoPositiveOctant ∧
        ∀ t ∈ I, MeasureTheory.caputoDeriv α 0 u t = ecoVectorField p (u t)) := rfl

@[simp, grind =]
theorem isCaputoEcoSolution_iff {p : EcoEpidemiologicalParams} {α : ℝ} {u : ℝ → Fin 3 → ℝ}
    {I : Set ℝ} :
    IsCaputoEcoSolution p α u I ↔
      u 0 ∈ ecoPositiveOctant ∧
        ∀ t ∈ I, MeasureTheory.caputoDeriv α 0 u t = ecoVectorField p (u t) := Iff.rfl

/-- Every zero of `ecoVectorField p` defines a stationary solution of the integer-order ODE
system on every subset $I \subseteq \mathbb{R}$. -/
theorem isIntegerOrderEcoSolution_const_of_eq_zero {p : EcoEpidemiologicalParams} {u₀ : Fin 3 → ℝ}
    (hu₀ : ecoVectorField p u₀ = 0) (I : Set ℝ) :
    IsIntegerOrderEcoSolution p (fun _ ↦ u₀) I := by
  intro t _
  rw [hu₀]
  exact hasDerivAt_const t u₀

/-- Every zero of `ecoVectorField p` in `ecoPositiveOctant` defines a stationary solution of the
Caputo fractional-order system on every subset $I \subseteq \mathbb{R}$. -/
theorem isCaputoEcoSolution_const_of_eq_zero {p : EcoEpidemiologicalParams} {α : ℝ}
    {u₀ : Fin 3 → ℝ} (hpos : u₀ ∈ ecoPositiveOctant) (hu₀ : ecoVectorField p u₀ = 0)
    (I : Set ℝ) :
    IsCaputoEcoSolution p α (fun _ ↦ u₀) I :=
  ⟨hpos, fun t _ ↦ by simp [hu₀]⟩

/-! ### 3. Piecewise-constant Riemann–Liouville discretization and discrete fractional map -/

/-- Fractional step weight $h(\alpha, s) = \frac{s^\alpha}{\alpha \Gamma(\alpha)}$. -/
noncomputable def fractionalStepWeight (α s : ℝ) : ℝ :=
  s ^ α / (α * Real.Gamma α)

/-- Definitional equality for `Papers.arxiv_2104_06610.fractionalStepWeight`. -/
theorem fractionalStepWeight_def (α s : ℝ) :
    fractionalStepWeight α s = s ^ α / (α * Real.Gamma α) := rfl

/-- For $\alpha > 0$ and $s > 0$, the fractional step weight $\frac{s^\alpha}{\alpha\Gamma(\alpha)}$
is strictly positive. -/
theorem fractionalStepWeight_pos {α s : ℝ} (hα : 0 < α) (hs : 0 < s) :
    0 < fractionalStepWeight α s :=
  div_pos (Real.rpow_pos_of_pos hs α) (mul_pos hα (Real.Gamma_pos_of_pos hα))

/-- For $\alpha > 0$ and $s = 0$, the fractional step weight vanishes. -/
theorem fractionalStepWeight_zero_right {α : ℝ} (hα : 0 < α) :
    fractionalStepWeight α 0 = 0 := by
  rw [fractionalStepWeight_def, Real.zero_rpow hα.ne', zero_div]

/-- At integer order $\alpha = 1$, `fractionalStepWeight 1 s = s`. -/
@[simp, grind =]
theorem fractionalStepWeight_one (s : ℝ) :
    fractionalStepWeight 1 s = s := by
  rw [fractionalStepWeight_def, Real.rpow_one, one_mul, Real.Gamma_one, div_one]

/-- Local step trajectory $U_{n+1}(t) = u_n + \frac{(t - ns)^\alpha}{\alpha\Gamma(\alpha)}
\mathrm{ecoVectorField}(p, u_n)$ of the piecewise-constant fractional system on $[ns, (n+1)s)$. -/
noncomputable def ecoPiecewiseStepTrajectory (p : EcoEpidemiologicalParams) (α s : ℝ) (n : ℕ)
    (un : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  un + fractionalStepWeight α (t - (n : ℝ) * s) • ecoVectorField p un

/-- Definitional equality for `Papers.arxiv_2104_06610.ecoPiecewiseStepTrajectory`. -/
theorem ecoPiecewiseStepTrajectory_def (p : EcoEpidemiologicalParams) (α s : ℝ) (n : ℕ)
    (un : Fin 3 → ℝ) (t : ℝ) :
    ecoPiecewiseStepTrajectory p α s n un t =
      un + fractionalStepWeight α (t - (n : ℝ) * s) • ecoVectorField p un := rfl

@[simp, grind =]
theorem ecoPiecewiseStepTrajectory_apply (p : EcoEpidemiologicalParams) (α s : ℝ) (n : ℕ)
    (un : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    ecoPiecewiseStepTrajectory p α s n un t i =
      un i + fractionalStepWeight α (t - (n : ℝ) * s) * ecoVectorField p un i := rfl

/-- **Riemann–Liouville integral derivation of the piecewise-constant fractional step**:
for $\alpha > 0$ and $t \ge ns$, the local step trajectory equals
$u_n + J_{ns}^\alpha(\mathrm{ecoVectorField}(p, u_n))(t)$, where $J_{ns}^\alpha$ is the left-sided
Riemann–Liouville fractional integral `MeasureTheory.riemannLiouvilleIntegral α (n * s)`. -/
theorem ecoPiecewiseStepTrajectory_eq_add_riemannLiouvilleIntegral (p : EcoEpidemiologicalParams)
    {α s : ℝ} (hα : 0 < α) (n : ℕ) (un : Fin 3 → ℝ) {t : ℝ} (ht : (n : ℝ) * s ≤ t) :
    ecoPiecewiseStepTrajectory p α s n un t =
      un + MeasureTheory.riemannLiouvilleIntegral α ((n : ℝ) * s)
        (fun _ ↦ ecoVectorField p un) t := by
  rw [ecoPiecewiseStepTrajectory_def,
    MeasureTheory.riemannLiouvilleIntegral_const hα ht (ecoVectorField p un),
    Real.Gamma_add_one hα.ne', fractionalStepWeight_def]

/-- **Verification of the piecewise-constant Caputo differential equation on $(ns, \infty)$**:
for $0 < \alpha < 1$ and $t > ns$, the local step trajectory satisfies
$({}^C_{ns} D_t^\alpha U_{n+1})(t) = \mathrm{ecoVectorField}(p, u_n)$. -/
theorem caputoDeriv_ecoPiecewiseStepTrajectory (p : EcoEpidemiologicalParams) {α s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) (un : Fin 3 → ℝ) {t : ℝ} (ht : (n : ℝ) * s < t) :
    MeasureTheory.caputoDeriv α ((n : ℝ) * s) (ecoPiecewiseStepTrajectory p α s n un) t =
      ecoVectorField p un := by
  set a : ℝ := (n : ℝ) * s
  set v : Fin 3 → ℝ := ecoVectorField p un
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hderiv : EqOn (deriv (ecoPiecewiseStepTrajectory p α s n un))
      (fun τ ↦ ((τ - a) ^ (α - 1) / Real.Gamma α) • v) (Ioo a t) := by
    intro τ hτ
    have hτa : 0 < τ - a := sub_pos.mpr hτ.1
    have hscalar : HasDerivAt (fun x : ℝ ↦ fractionalStepWeight α (x - a))
        ((τ - a) ^ (α - 1) / Real.Gamma α) τ := by
      have hrpow : HasDerivAt (fun x : ℝ ↦ (x - a) ^ α) (1 * α * (τ - a) ^ (α - 1)) τ :=
        ((hasDerivAt_id' τ).sub_const a).rpow_const (p := α) (Or.inl hτa.ne')
      refine (hrpow.div_const (α * Real.Gamma α)).congr_deriv ?_
      field_simp [hα0.ne', hG.ne']
    have hvec : HasDerivAt (ecoPiecewiseStepTrajectory p α s n un)
        (((τ - a) ^ (α - 1) / Real.Gamma α) • v) τ := by
      change HasDerivAt (fun x : ℝ ↦ un + fractionalStepWeight α (x - a) • v) _ τ
      exact ((hasDerivAt_const τ un).add (hscalar.smul_const v)).congr_deriv (zero_add _)
    exact hvec.deriv
  rw [MeasureTheory.caputoDeriv_def, MeasureTheory.riemannLiouvilleIntegral_congr hderiv,
    MeasureTheory.riemannLiouvilleIntegral_def]
  simp_rw [smul_smul]
  rw [integral_smul_const]
  have hint :
      (∫ τ in Ioo a t,
        (t - τ) ^ (1 - α - 1) / Real.Gamma (1 - α) * ((τ - a) ^ (α - 1) / Real.Gamma α)) =
        (Real.Gamma α)⁻¹ *
          MeasureTheory.riemannLiouvilleIntegral (1 - α) a (fun τ ↦ (τ - a) ^ (α - 1)) t := by
    rw [MeasureTheory.riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    rw [smul_eq_mul]
    ring
  rw [hint, MeasureTheory.riemannLiouvilleIntegral_sub_rpow (by linarith) (by linarith) ht,
    show α - 1 + 1 = α by ring, show 1 - α + (α - 1) + 1 = 1 by ring,
    show 1 - α + (α - 1) = 0 by ring, Real.Gamma_one, div_one, Real.rpow_zero, mul_one,
    inv_mul_cancel₀ hG.ne', one_smul]

/-- **Discretized fractional-order eco-epidemiological map** $F_{p,\alpha,s} : (\mathrm{Fin}\, 3
\to \mathbb{R}) \to (\mathrm{Fin}\, 3 \to \mathbb{R})$ obtained at $t \to (n+1)s$:
$$
\begin{aligned}
X_{n+1} &= X_n + \frac{s^\alpha}{\alpha\Gamma(\alpha)} X_n
  \left(r\left(1 - \frac{X_n + Y_n}{K}\right) - \lambda Y_n\right), \\
Y_{n+1} &= Y_n + \frac{s^\alpha}{\alpha\Gamma(\alpha)} Y_n \left(\lambda X_n
  - \frac{m Z_n}{a + Y_n} - \mu\right), \\
Z_{n+1} &= Z_n + \frac{s^\alpha}{\alpha\Gamma(\alpha)} Z_n \left(\frac{\theta Y_n}{a + Y_n}
  - d\right).
\end{aligned}
$$ -/
noncomputable def ecoDiscreteMap (p : EcoEpidemiologicalParams) (α s : ℝ)
    (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  u + fractionalStepWeight α s • ecoVectorField p u

/-- Definitional equality for `Papers.arxiv_2104_06610.ecoDiscreteMap`. -/
theorem ecoDiscreteMap_def (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) :
    ecoDiscreteMap p α s u = u + fractionalStepWeight α s • ecoVectorField p u := rfl

@[simp, grind =]
theorem ecoDiscreteMap_zero (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) :
    ecoDiscreteMap p α s u 0 =
      u 0 + fractionalStepWeight α s *
        (p.r * u 0 * (1 - (u 0 + u 1) / p.K) - p.lam * u 1 * u 0) := rfl

@[simp, grind =]
theorem ecoDiscreteMap_one (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) :
    ecoDiscreteMap p α s u 1 =
      u 1 + fractionalStepWeight α s *
        (p.lam * u 1 * u 0 - p.m * u 1 * u 2 / (p.a + u 1) - p.mu * u 1) := rfl

@[simp, grind =]
theorem ecoDiscreteMap_two (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) :
    ecoDiscreteMap p α s u 2 =
      u 2 + fractionalStepWeight α s * (p.theta * u 1 * u 2 / (p.a + u 1) - p.d * u 2) := rfl

/-- Evaluating `ecoPiecewiseStepTrajectory` at the next grid point $t = (n + 1)s$ yields
`ecoDiscreteMap p α s un`. -/
@[simp]
theorem ecoPiecewiseStepTrajectory_next_grid (p : EcoEpidemiologicalParams) (α s : ℝ) (n : ℕ)
    (un : Fin 3 → ℝ) :
    ecoPiecewiseStepTrajectory p α s n un (((n : ℝ) + 1) * s) = ecoDiscreteMap p α s un := by
  rw [ecoPiecewiseStepTrajectory_def, ecoDiscreteMap_def,
    show ((n : ℝ) + 1) * s - (n : ℝ) * s = s by ring]

/-- Passing $t \to (n + 1)s$ in `ecoPiecewiseStepTrajectory` recovers `ecoDiscreteMap p α s un` for
every $\alpha \in \mathbb{R}$ and $s > 0$. -/
theorem tendsto_ecoPiecewiseStepTrajectory_next_grid (p : EcoEpidemiologicalParams) (α : ℝ)
    {s : ℝ} (hs : 0 < s) (n : ℕ) (un : Fin 3 → ℝ) :
    Tendsto (ecoPiecewiseStepTrajectory p α s n un) (𝓝 (((n : ℝ) + 1) * s))
      (𝓝 (ecoDiscreteMap p α s un)) := by
  rw [← ecoPiecewiseStepTrajectory_next_grid p α s n un]
  have hsub : ContinuousAt (fun t : ℝ ↦ t - (n : ℝ) * s) (((n : ℝ) + 1) * s) :=
    continuousAt_id.sub continuousAt_const
  have hne : ((n : ℝ) + 1) * s - (n : ℝ) * s ≠ 0 := by
    rw [show ((n : ℝ) + 1) * s - (n : ℝ) * s = s by ring]
    exact hs.ne'
  have hrpow : ContinuousAt (fun t : ℝ ↦ (t - (n : ℝ) * s) ^ α) (((n : ℝ) + 1) * s) :=
    hsub.rpow continuousAt_const (Or.inl hne)
  have hw : ContinuousAt (fun t : ℝ ↦ fractionalStepWeight α (t - (n : ℝ) * s))
      (((n : ℝ) + 1) * s) := hrpow.div_const _
  exact (continuousAt_const.add (hw.smul continuousAt_const)).tendsto

/-- **Forward Euler specialization at $\alpha = 1$**: setting $\alpha = 1$ in `ecoDiscreteMap`
yields the standard forward Euler step $u + s \cdot \mathrm{ecoVectorField}(p, u)$. -/
theorem ecoDiscreteMap_order_one (p : EcoEpidemiologicalParams) (s : ℝ) (u : Fin 3 → ℝ) :
    ecoDiscreteMap p 1 s u = u + s • ecoVectorField p u := by
  rw [ecoDiscreteMap_def, fractionalStepWeight_one]

/-- Literal discretized update variant where the Holling type II denominator of the infected-prey
coordinate is written as $(a + X_n)$ instead of $(a + Y_n)$. -/
noncomputable def ecoDiscreteMapPrintedEq3 (p : EcoEpidemiologicalParams) (α s : ℝ)
    (u : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => u 0 + fractionalStepWeight α s *
      (p.r * u 0 * (1 - (u 0 + u 1) / p.K) - p.lam * u 1 * u 0)
  | 1 => u 1 + fractionalStepWeight α s *
      (p.lam * u 1 * u 0 - p.m * u 1 * u 2 / (p.a + u 0) - p.mu * u 1)
  | 2 => u 2 + fractionalStepWeight α s * (p.theta * u 1 * u 2 / (p.a + u 1) - p.d * u 2)

/-- Definitional formula for `Papers.arxiv_2104_06610.ecoDiscreteMapPrintedEq3`. -/
theorem ecoDiscreteMapPrintedEq3_def (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) :
    ecoDiscreteMapPrintedEq3 p α s u = fun
      | 0 => u 0 + fractionalStepWeight α s *
          (p.r * u 0 * (1 - (u 0 + u 1) / p.K) - p.lam * u 1 * u 0)
      | 1 => u 1 + fractionalStepWeight α s *
          (p.lam * u 1 * u 0 - p.m * u 1 * u 2 / (p.a + u 0) - p.mu * u 1)
      | 2 => u 2 + fractionalStepWeight α s *
          (p.theta * u 1 * u 2 / (p.a + u 1) - p.d * u 2) := rfl

@[simp, grind =]
theorem ecoDiscreteMapPrintedEq3_zero (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) :
    ecoDiscreteMapPrintedEq3 p α s u 0 =
      u 0 + fractionalStepWeight α s *
        (p.r * u 0 * (1 - (u 0 + u 1) / p.K) - p.lam * u 1 * u 0) := rfl

@[simp, grind =]
theorem ecoDiscreteMapPrintedEq3_one (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) :
    ecoDiscreteMapPrintedEq3 p α s u 1 =
      u 1 + fractionalStepWeight α s *
        (p.lam * u 1 * u 0 - p.m * u 1 * u 2 / (p.a + u 0) - p.mu * u 1) := rfl

@[simp, grind =]
theorem ecoDiscreteMapPrintedEq3_two (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) :
    ecoDiscreteMapPrintedEq3 p α s u 2 =
      u 2 + fractionalStepWeight α s * (p.theta * u 1 * u 2 / (p.a + u 1) - p.d * u 2) := rfl

/-! ### 4. Reproduction threshold, four equilibria, and classification on $\mathbb{R}^3_+$ -/

/-- Basic reproduction number $R_0 = \frac{\lambda K}{\mu}$ of the prey infection. -/
noncomputable def EcoEpidemiologicalParams.basicReproductionNumber
    (p : EcoEpidemiologicalParams) : ℝ :=
  p.lam * p.K / p.mu

/-- Definitional equality for `EcoEpidemiologicalParams.basicReproductionNumber`. -/
theorem EcoEpidemiologicalParams.basicReproductionNumber_def (p : EcoEpidemiologicalParams) :
    p.basicReproductionNumber = p.lam * p.K / p.mu := rfl

/-- Predator reproductive gain threshold
$\theta_1 = d + \frac{\lambda a d (r + \lambda K)}{r (\lambda K - \mu)}$ for existence of the
interior coexistence equilibrium $E^*$. -/
noncomputable def EcoEpidemiologicalParams.thetaThreshold (p : EcoEpidemiologicalParams) : ℝ :=
  p.d + p.lam * p.a * p.d * (p.r + p.lam * p.K) / (p.r * (p.lam * p.K - p.mu))

/-- Definitional equality for `EcoEpidemiologicalParams.thetaThreshold`. -/
theorem EcoEpidemiologicalParams.thetaThreshold_def (p : EcoEpidemiologicalParams) :
    p.thetaThreshold =
      p.d + p.lam * p.a * p.d * (p.r + p.lam * p.K) / (p.r * (p.lam * p.K - p.mu)) := rfl

/-- Predator mortality threshold
$d_1 = \frac{\theta r (\lambda K - \mu)}{a \lambda (\lambda K + r) + r (\lambda K - \mu)}$
governing transverse predator invasion at the planar equilibrium $E_2$. -/
noncomputable def EcoEpidemiologicalParams.dThreshold (p : EcoEpidemiologicalParams) : ℝ :=
  p.theta * p.r * (p.lam * p.K - p.mu) /
    (p.a * p.lam * (p.lam * p.K + p.r) + p.r * (p.lam * p.K - p.mu))

/-- Definitional equality for `EcoEpidemiologicalParams.dThreshold`. -/
theorem EcoEpidemiologicalParams.dThreshold_def (p : EcoEpidemiologicalParams) :
    p.dThreshold =
      p.theta * p.r * (p.lam * p.K - p.mu) /
        (p.a * p.lam * (p.lam * p.K + p.r) + p.r * (p.lam * p.K - p.mu)) := rfl

/-- Trivial extinction equilibrium $E_0 = (0, 0, 0)$. -/
def EcoEpidemiologicalParams.trivialEquilibrium (_p : EcoEpidemiologicalParams) : Fin 3 → ℝ :=
  0

/-- Definitional equality for `EcoEpidemiologicalParams.trivialEquilibrium`. -/
theorem EcoEpidemiologicalParams.trivialEquilibrium_def (p : EcoEpidemiologicalParams) :
    p.trivialEquilibrium = 0 := rfl

@[simp, grind =]
theorem EcoEpidemiologicalParams.trivialEquilibrium_apply (p : EcoEpidemiologicalParams)
    (i : Fin 3) :
    p.trivialEquilibrium i = 0 := rfl

/-- Axial disease- and predator-free equilibrium $E_1 = (K, 0, 0)$. -/
def EcoEpidemiologicalParams.axialEquilibrium (p : EcoEpidemiologicalParams) : Fin 3 → ℝ
  | 0 => p.K
  | 1 => 0
  | 2 => 0

/-- Definitional formula for `EcoEpidemiologicalParams.axialEquilibrium`. -/
theorem EcoEpidemiologicalParams.axialEquilibrium_def (p : EcoEpidemiologicalParams) :
    p.axialEquilibrium = fun | 0 => p.K | 1 => 0 | 2 => 0 := rfl

@[simp, grind =]
theorem EcoEpidemiologicalParams.axialEquilibrium_zero (p : EcoEpidemiologicalParams) :
    p.axialEquilibrium 0 = p.K := rfl

@[simp, grind =]
theorem EcoEpidemiologicalParams.axialEquilibrium_one (p : EcoEpidemiologicalParams) :
    p.axialEquilibrium 1 = 0 := rfl

@[simp, grind =]
theorem EcoEpidemiologicalParams.axialEquilibrium_two (p : EcoEpidemiologicalParams) :
    p.axialEquilibrium 2 = 0 := rfl

/-- Planar predator-free equilibrium $E_2 = (X_1, Y_1, 0)$ with $X_1 = \frac{\mu}{\lambda}$ and
$Y_1 = \frac{r(\lambda K - \mu)}{\lambda (r + \lambda K)}$. -/
noncomputable def EcoEpidemiologicalParams.planarEquilibrium
    (p : EcoEpidemiologicalParams) : Fin 3 → ℝ
  | 0 => p.mu / p.lam
  | 1 => p.r * (p.lam * p.K - p.mu) / (p.lam * (p.r + p.lam * p.K))
  | 2 => 0

/-- Definitional formula for `EcoEpidemiologicalParams.planarEquilibrium`. -/
theorem EcoEpidemiologicalParams.planarEquilibrium_def (p : EcoEpidemiologicalParams) :
    p.planarEquilibrium = fun
      | 0 => p.mu / p.lam
      | 1 => p.r * (p.lam * p.K - p.mu) / (p.lam * (p.r + p.lam * p.K))
      | 2 => 0 := rfl

@[simp, grind =]
theorem EcoEpidemiologicalParams.planarEquilibrium_zero (p : EcoEpidemiologicalParams) :
    p.planarEquilibrium 0 = p.mu / p.lam := rfl

@[simp, grind =]
theorem EcoEpidemiologicalParams.planarEquilibrium_one (p : EcoEpidemiologicalParams) :
    p.planarEquilibrium 1 = p.r * (p.lam * p.K - p.mu) / (p.lam * (p.r + p.lam * p.K)) := rfl

@[simp, grind =]
theorem EcoEpidemiologicalParams.planarEquilibrium_two (p : EcoEpidemiologicalParams) :
    p.planarEquilibrium 2 = 0 := rfl

/-- Interior coexistence equilibrium $E^* = (X^*, Y^*, Z^*)$ defined by
$Y^* = \frac{ad}{\theta - d}$, $X^* = K - \left(1 + \frac{\lambda K}{r}\right) Y^*$, and
$Z^* = \frac{(a + Y^*)(\lambda X^* - \mu)}{m}$. -/
noncomputable def EcoEpidemiologicalParams.interiorEquilibrium
    (p : EcoEpidemiologicalParams) : Fin 3 → ℝ :=
  let yStar := p.a * p.d / (p.theta - p.d)
  let xStar := p.K - (1 + p.lam * p.K / p.r) * yStar
  let zStar := (p.a + yStar) * (p.lam * xStar - p.mu) / p.m
  fun
    | 0 => xStar
    | 1 => yStar
    | 2 => zStar

/-- Definitional formula for `EcoEpidemiologicalParams.interiorEquilibrium`. -/
theorem EcoEpidemiologicalParams.interiorEquilibrium_def (p : EcoEpidemiologicalParams) :
    p.interiorEquilibrium =
      let yStar := p.a * p.d / (p.theta - p.d)
      let xStar := p.K - (1 + p.lam * p.K / p.r) * yStar
      let zStar := (p.a + yStar) * (p.lam * xStar - p.mu) / p.m
      fun | 0 => xStar | 1 => yStar | 2 => zStar := rfl

@[simp, grind =]
theorem EcoEpidemiologicalParams.interiorEquilibrium_one (p : EcoEpidemiologicalParams) :
    p.interiorEquilibrium 1 = p.a * p.d / (p.theta - p.d) := rfl

@[simp, grind =]
theorem EcoEpidemiologicalParams.interiorEquilibrium_zero (p : EcoEpidemiologicalParams) :
    p.interiorEquilibrium 0 =
      p.K - (1 + p.lam * p.K / p.r) * p.interiorEquilibrium 1 := rfl

@[simp, grind =]
theorem EcoEpidemiologicalParams.interiorEquilibrium_two (p : EcoEpidemiologicalParams) :
    p.interiorEquilibrium 2 =
      (p.a + p.interiorEquilibrium 1) * (p.lam * p.interiorEquilibrium 0 - p.mu) / p.m := rfl

section EquilibriaProperties

variable {p : EcoEpidemiologicalParams}

/-- For $\alpha > 0$ and $s > 0$, fixed points of `ecoDiscreteMap p α s` coincide with zeros of
`ecoVectorField p`. -/
theorem isFixedPt_ecoDiscreteMap_iff_vectorField_eq_zero {α s : ℝ} (hα : 0 < α) (hs : 0 < s)
    {u : Fin 3 → ℝ} :
    Function.IsFixedPt (ecoDiscreteMap p α s) u ↔ ecoVectorField p u = 0 := by
  have hw : fractionalStepWeight α s ≠ 0 := (fractionalStepWeight_pos hα hs).ne'
  rw [Function.IsFixedPt, ecoDiscreteMap_def, add_eq_left, smul_eq_zero, or_iff_right hw]

/-- `1 < p.basicReproductionNumber` holds iff `p.mu < p.lam * p.K` when `p.IsPositive`. -/
theorem one_lt_basicReproductionNumber_iff (hp : p.IsPositive) :
    1 < p.basicReproductionNumber ↔ p.mu < p.lam * p.K := by
  rw [EcoEpidemiologicalParams.basicReproductionNumber_def, one_lt_div hp.mu_pos]

/-- `p.basicReproductionNumber < 1` holds iff `p.lam * p.K < p.mu` when `p.IsPositive`. -/
theorem basicReproductionNumber_lt_one_iff (hp : p.IsPositive) :
    p.basicReproductionNumber < 1 ↔ p.lam * p.K < p.mu := by
  rw [EcoEpidemiologicalParams.basicReproductionNumber_def, div_lt_one hp.mu_pos]

/-- $E_0 = (0, 0, 0)$ always belongs to `ecoNonnegOrthant` and is a fixed point of
`ecoDiscreteMap`. -/
theorem trivialEquilibrium_mem_and_isFixedPt (α s : ℝ) :
    p.trivialEquilibrium ∈ ecoNonnegOrthant ∧
      Function.IsFixedPt (ecoDiscreteMap p α s) p.trivialEquilibrium := by
  refine ⟨fun _ ↦ le_rfl, ?_⟩
  ext i
  fin_cases i <;> simp

/-- For positive parameters, $E_1 = (K, 0, 0)$ belongs to `ecoNonnegOrthant` and is a fixed point
of `ecoDiscreteMap`. -/
theorem axialEquilibrium_mem_and_isFixedPt (hp : p.IsPositive) (α s : ℝ) :
    p.axialEquilibrium ∈ ecoNonnegOrthant ∧
      Function.IsFixedPt (ecoDiscreteMap p α s) p.axialEquilibrium := by
  have hK : p.K ≠ 0 := hp.K_pos.ne'
  refine ⟨fun i ↦ by fin_cases i <;> simp [hp.K_pos.le], ?_⟩
  ext i
  fin_cases i <;> simp [hK]

/-- Under `p.IsPositive`, $E_2$ has strictly positive susceptible and infected prey coordinates
($X_1 > 0, Y_1 > 0$) if and only if $R_0 > 1$. -/
theorem planarEquilibrium_pos_iff (hp : p.IsPositive) :
    (0 < p.planarEquilibrium 0 ∧ 0 < p.planarEquilibrium 1) ↔
      1 < p.basicReproductionNumber := by
  rw [one_lt_basicReproductionNumber_iff hp, EcoEpidemiologicalParams.planarEquilibrium_zero,
    EcoEpidemiologicalParams.planarEquilibrium_one]
  have hx : 0 < p.mu / p.lam := div_pos hp.mu_pos hp.lam_pos
  have hden : 0 < p.lam * (p.r + p.lam * p.K) :=
    mul_pos hp.lam_pos (add_pos hp.r_pos (mul_pos hp.lam_pos hp.K_pos))
  rw [and_iff_right hx, div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left hp.r_pos, sub_pos]

/-- Under `p.IsPositive`, $E_2$ is a fixed point of `ecoDiscreteMap p α s`. -/
theorem isFixedPt_planarEquilibrium (hp : p.IsPositive) (α s : ℝ) :
    Function.IsFixedPt (ecoDiscreteMap p α s) p.planarEquilibrium := by
  have hr : p.r ≠ 0 := hp.r_pos.ne'
  have hK : p.K ≠ 0 := hp.K_pos.ne'
  have hlam : p.lam ≠ 0 := hp.lam_pos.ne'
  have hrK : p.r + p.lam * p.K ≠ 0 := (add_pos hp.r_pos (mul_pos hp.lam_pos hp.K_pos)).ne'
  ext i
  fin_cases i
  · change ecoDiscreteMap p α s p.planarEquilibrium 0 = p.planarEquilibrium 0
    simp only [ecoDiscreteMap_zero, EcoEpidemiologicalParams.planarEquilibrium_zero,
      EcoEpidemiologicalParams.planarEquilibrium_one]
    field_simp [hr, hK, hlam, hrK]
    ring
  · change ecoDiscreteMap p α s p.planarEquilibrium 1 = p.planarEquilibrium 1
    simp only [ecoDiscreteMap_one, EcoEpidemiologicalParams.planarEquilibrium_zero,
      EcoEpidemiologicalParams.planarEquilibrium_one,
      EcoEpidemiologicalParams.planarEquilibrium_two, mul_zero, zero_div]
    field_simp [hlam]
    ring
  · simp

/-- When $R_0 > 1$, $\theta_1 > d$, so $\theta > \theta_1$ implies $\theta > d$ and
$a + Y^* = \frac{a \theta}{\theta - d} > 0$. -/
theorem d_lt_thetaThreshold_of_one_lt_R0 (hp : p.IsPositive)
    (hR0 : 1 < p.basicReproductionNumber) :
    p.d < p.thetaThreshold := by
  have hsub : 0 < p.lam * p.K - p.mu := sub_pos.mpr ((one_lt_basicReproductionNumber_iff hp).mp hR0)
  rw [EcoEpidemiologicalParams.thetaThreshold_def]
  have hfrac : 0 < p.lam * p.a * p.d * (p.r + p.lam * p.K) / (p.r * (p.lam * p.K - p.mu)) :=
    div_pos (mul_pos (mul_pos (mul_pos hp.lam_pos hp.a_pos) hp.d_pos)
      (add_pos hp.r_pos (mul_pos hp.lam_pos hp.K_pos))) (mul_pos hp.r_pos hsub)
  linarith

/-- Under `p.IsPositive`, `1 < p.basicReproductionNumber`, and `p.thetaThreshold < p.theta`, the
interior equilibrium $E^*$ lies in `ecoPositiveOctant` and is a fixed point of `ecoDiscreteMap`. -/
theorem interiorEquilibrium_mem_and_isFixedPt (hp : p.IsPositive)
    (hR0 : 1 < p.basicReproductionNumber) (htheta : p.thetaThreshold < p.theta) (α s : ℝ) :
    p.interiorEquilibrium ∈ ecoPositiveOctant ∧
      Function.IsFixedPt (ecoDiscreteMap p α s) p.interiorEquilibrium := by
  have hsub_mu : 0 < p.lam * p.K - p.mu :=
    sub_pos.mpr ((one_lt_basicReproductionNumber_iff hp).mp hR0)
  have hd_lt_th : p.d < p.theta := (d_lt_thetaThreshold_of_one_lt_R0 hp hR0).trans htheta
  have hth_sub : 0 < p.theta - p.d := sub_pos.mpr hd_lt_th
  have hy_pos : 0 < p.interiorEquilibrium 1 := by
    rw [EcoEpidemiologicalParams.interiorEquilibrium_one]
    exact div_pos (mul_pos hp.a_pos hp.d_pos) hth_sub
  have hay_pos : 0 < p.a + p.interiorEquilibrium 1 := add_pos hp.a_pos hy_pos
  have hlamx_sub : 0 < p.lam * p.interiorEquilibrium 0 - p.mu := by
    rw [EcoEpidemiologicalParams.thetaThreshold_def] at htheta
    have hlt_div :
        p.lam * p.a * p.d * (p.r + p.lam * p.K) / (p.r * (p.lam * p.K - p.mu)) <
          p.theta - p.d := by linarith
    have hprod_lt :
        p.lam * p.a * p.d * (p.r + p.lam * p.K) <
          (p.theta - p.d) * (p.r * (p.lam * p.K - p.mu)) :=
      (div_lt_iff₀ (mul_pos hp.r_pos hsub_mu)).mp hlt_div
    have hid :
        p.lam * p.interiorEquilibrium 0 - p.mu =
          ((p.theta - p.d) * (p.r * (p.lam * p.K - p.mu)) -
            p.lam * p.a * p.d * (p.r + p.lam * p.K)) / (p.r * (p.theta - p.d)) := by
      rw [EcoEpidemiologicalParams.interiorEquilibrium_zero,
        EcoEpidemiologicalParams.interiorEquilibrium_one]
      field_simp [hp.r_pos.ne', hth_sub.ne']
      ring
    rw [hid]
    exact div_pos (sub_pos.mpr hprod_lt) (mul_pos hp.r_pos hth_sub)
  have hx_pos : 0 < p.interiorEquilibrium 0 := by
    have hlamx : 0 < p.lam * p.interiorEquilibrium 0 := by linarith [hp.mu_pos]
    exact (mul_pos_iff_of_pos_left hp.lam_pos).mp hlamx
  have hz_pos : 0 < p.interiorEquilibrium 2 := by
    rw [EcoEpidemiologicalParams.interiorEquilibrium_two]
    exact div_pos (mul_pos hay_pos hlamx_sub) hp.m_pos
  refine ⟨fun i ↦ by fin_cases i; exacts [hx_pos, hy_pos, hz_pos], ?_⟩
  have hvec0 : ecoVectorField p p.interiorEquilibrium = 0 := by
    ext i
    fin_cases i
    · change ecoVectorField p p.interiorEquilibrium 0 = 0
      simp only [ecoVectorField_zero, EcoEpidemiologicalParams.interiorEquilibrium_zero]
      field_simp [hp.r_pos.ne', hp.K_pos.ne']
      ring
    · change ecoVectorField p p.interiorEquilibrium 1 = 0
      simp only [ecoVectorField_one, EcoEpidemiologicalParams.interiorEquilibrium_two]
      field_simp [hay_pos.ne', hp.m_pos.ne']
      ring
    · change ecoVectorField p p.interiorEquilibrium 2 = 0
      simp only [ecoVectorField_two, EcoEpidemiologicalParams.interiorEquilibrium_one]
      have hay_eq : p.a + p.a * p.d / (p.theta - p.d) = p.a * p.theta / (p.theta - p.d) := by
        field_simp [hth_sub.ne']; ring
      rw [hay_eq]
      field_simp [hth_sub.ne', hp.a_pos.ne', hp.theta_pos.ne']
      ring
  rw [Function.IsFixedPt, ecoDiscreteMap_def, hvec0, smul_zero, add_zero]

/-- **Necessary and sufficient feasibility of the interior equilibrium $E^*$**: for positive
parameters, $E^* \in \mathrm{int}(\mathbb{R}^3_+)$ if and only if $R_0 > 1$ and
$\theta > \theta_1$. -/
theorem interiorEquilibrium_mem_ecoPositiveOctant_iff (hp : p.IsPositive) :
    p.interiorEquilibrium ∈ ecoPositiveOctant ↔
      1 < p.basicReproductionNumber ∧ p.thetaThreshold < p.theta := by
  refine ⟨fun hpos ↦ ?_,
    fun ⟨hR0, htheta⟩ ↦ (interiorEquilibrium_mem_and_isFixedPt hp hR0 htheta 1 1).1⟩
  have hy := hpos 1
  have hz := hpos 2
  rw [EcoEpidemiologicalParams.interiorEquilibrium_one] at hy
  have hth_sub : 0 < p.theta - p.d := by
    by_contra hle
    push Not at hle
    have hnonpos : p.a * p.d / (p.theta - p.d) ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (mul_pos hp.a_pos hp.d_pos).le hle
    linarith
  have hay_pos : 0 < p.a + p.interiorEquilibrium 1 := add_pos hp.a_pos (hpos 1)
  rw [EcoEpidemiologicalParams.interiorEquilibrium_two] at hz
  have hprod_pos :
      0 < (p.a + p.interiorEquilibrium 1) * (p.lam * p.interiorEquilibrium 0 - p.mu) :=
    (div_pos_iff_of_pos_right hp.m_pos).mp hz
  have hlamx_sub : 0 < p.lam * p.interiorEquilibrium 0 - p.mu :=
    (mul_pos_iff_of_pos_left hay_pos).mp hprod_pos
  have hid :
      p.lam * p.interiorEquilibrium 0 - p.mu =
        ((p.theta - p.d) * (p.r * (p.lam * p.K - p.mu)) -
          p.lam * p.a * p.d * (p.r + p.lam * p.K)) / (p.r * (p.theta - p.d)) := by
    rw [EcoEpidemiologicalParams.interiorEquilibrium_zero,
      EcoEpidemiologicalParams.interiorEquilibrium_one]
    field_simp [hp.r_pos.ne', hth_sub.ne']
    ring
  rw [hid, div_pos_iff_of_pos_right (mul_pos hp.r_pos hth_sub), sub_pos] at hlamx_sub
  have hterm_pos : 0 < p.lam * p.a * p.d * (p.r + p.lam * p.K) :=
    mul_pos (mul_pos (mul_pos hp.lam_pos hp.a_pos) hp.d_pos)
      (add_pos hp.r_pos (mul_pos hp.lam_pos hp.K_pos))
  have hr_lKm_pos : 0 < p.r * (p.lam * p.K - p.mu) :=
    (mul_pos_iff_of_pos_left hth_sub).mp (hterm_pos.trans hlamx_sub)
  have hlKm_pos : 0 < p.lam * p.K - p.mu :=
    (mul_pos_iff_of_pos_left hp.r_pos).mp hr_lKm_pos
  have hR0 : 1 < p.basicReproductionNumber :=
    (one_lt_basicReproductionNumber_iff hp).mpr (sub_pos.mp hlKm_pos)
  have htheta : p.thetaThreshold < p.theta := by
    rw [EcoEpidemiologicalParams.thetaThreshold_def]
    have hdiv_lt :
        p.lam * p.a * p.d * (p.r + p.lam * p.K) / (p.r * (p.lam * p.K - p.mu)) <
          p.theta - p.d := (div_lt_iff₀ hr_lKm_pos).mpr hlamx_sub
    linarith
  exact ⟨hR0, htheta⟩

/-- **Exhaustive classification of nonnegative fixed points**: for positive parameters,
$\alpha > 0$, $s > 0$, and $u \in \mathbb{R}^3_+$, $u$ is a fixed point of `ecoDiscreteMap p α s`
if and only if $u$ satisfies one of the four biological equilibrium cases:
$u = E_0$, $u = E_1$, $(1 < R_0 \wedge u = E_2)$, or $(1 < R_0 \wedge \theta_1 < \theta \wedge
u = E^*)$. -/
theorem mem_ecoNonnegOrthant_isFixedPt_iff (hp : p.IsPositive) {α s : ℝ}
    (hα : 0 < α) (hs : 0 < s) {u : Fin 3 → ℝ} (hu : u ∈ ecoNonnegOrthant) :
    Function.IsFixedPt (ecoDiscreteMap p α s) u ↔
      u = p.trivialEquilibrium ∨
        u = p.axialEquilibrium ∨
        (1 < p.basicReproductionNumber ∧ u = p.planarEquilibrium) ∨
        (1 < p.basicReproductionNumber ∧ p.thetaThreshold < p.theta ∧
          u = p.interiorEquilibrium) := by
  refine ⟨fun hfix ↦ ?_, ?_⟩
  · have hvec := (isFixedPt_ecoDiscreteMap_iff_vectorField_eq_zero hα hs).mp hfix
    have hf0 : p.r * u 0 * (1 - (u 0 + u 1) / p.K) - p.lam * u 1 * u 0 = 0 :=
      congr_fun hvec 0
    have hf1 : p.lam * u 1 * u 0 - p.m * u 1 * u 2 / (p.a + u 1) - p.mu * u 1 = 0 :=
      congr_fun hvec 1
    have hf2 : p.theta * u 1 * u 2 / (p.a + u 1) - p.d * u 2 = 0 :=
      congr_fun hvec 2
    have hay : 0 < p.a + u 1 := denom_pos_of_mem_ecoNonnegOrthant hp hu
    rcases eq_or_lt_of_le (hu 0) with hx0 | hx_pos
    · have hy0 : u 1 = 0 := by
        by_contra hy_ne
        have hy_pos : 0 < u 1 := lt_of_le_of_ne (hu 1) (Ne.symm hy_ne)
        have hterm : 0 ≤ p.m * u 1 * u 2 / (p.a + u 1) :=
          div_nonneg (mul_nonneg (mul_nonneg hp.m_pos.le (hu 1)) (hu 2)) hay.le
        rw [← hx0, mul_zero, zero_sub] at hf1
        have hmu_pos : 0 < p.mu * u 1 := mul_pos hp.mu_pos hy_pos
        linarith
      have hz0 : u 2 = 0 := by
        rw [hy0, mul_zero, zero_mul, zero_div, zero_sub, neg_eq_zero, mul_eq_zero] at hf2
        exact hf2.resolve_left hp.d_pos.ne'
      left
      ext i; fin_cases i <;> simp [← hx0, hy0, hz0]
    · rcases eq_or_lt_of_le (hu 1) with hy0 | hy_pos
      · have hz0 : u 2 = 0 := by
          rw [← hy0, mul_zero, zero_mul, zero_div, zero_sub, neg_eq_zero, mul_eq_zero] at hf2
          exact hf2.resolve_left hp.d_pos.ne'
        rw [← hy0, add_zero, mul_zero, zero_mul, sub_zero] at hf0
        have h1 : 1 - u 0 / p.K = 0 := by
          have hmul : (p.r * u 0) * (1 - u 0 / p.K) = 0 := hf0
          exact (mul_eq_zero.mp hmul).resolve_left (mul_pos hp.r_pos hx_pos).ne'
        have hxK : u 0 = p.K := by
          have hdiv : u 0 / p.K = 1 := (sub_eq_zero.mp h1).symm
          exact (div_eq_one_iff_eq hp.K_pos.ne').mp hdiv
        right; left
        ext i; fin_cases i <;> simp [hxK, ← hy0, hz0]
      · rcases eq_or_lt_of_le (hu 2) with hz0 | hz_pos
        · rw [← hz0, mul_zero, zero_div, sub_zero] at hf1
          have hfac1 : u 1 * (p.lam * u 0 - p.mu) = 0 := by linear_combination hf1
          have hlamx : u 0 * p.lam = p.mu := by
            linarith [(mul_eq_zero.mp hfac1).resolve_left hy_pos.ne']
          have hx_eq : u 0 = p.mu / p.lam := eq_div_of_mul_eq hp.lam_pos.ne' hlamx
          have hfac0 : u 0 * (p.r * (1 - (u 0 + u 1) / p.K) - p.lam * u 1) = 0 := by
            linear_combination hf0
          have heq0 : p.r * (1 - (u 0 + u 1) / p.K) - p.lam * u 1 = 0 :=
            (mul_eq_zero.mp hfac0).resolve_left hx_pos.ne'
          have hrK_pos : 0 < p.r + p.lam * p.K :=
            add_pos hp.r_pos (mul_pos hp.lam_pos hp.K_pos)
          have hy_eq : u 1 = p.r * (p.lam * p.K - p.mu) / (p.lam * (p.r + p.lam * p.K)) := by
            rw [hx_eq] at heq0
            field_simp [hp.lam_pos.ne', hp.K_pos.ne'] at heq0
            apply eq_div_of_mul_eq (mul_pos hp.lam_pos hrK_pos).ne'
            linarith
          have hu_eq : u = p.planarEquilibrium := by
            ext i; fin_cases i <;> simp [hx_eq, hy_eq, ← hz0]
          have hp0 : 0 < p.planarEquilibrium 0 := hu_eq ▸ hx_pos
          have hp1 : 0 < p.planarEquilibrium 1 := hu_eq ▸ hy_pos
          have hR0 : 1 < p.basicReproductionNumber :=
            (planarEquilibrium_pos_iff hp).mp ⟨hp0, hp1⟩
          exact Or.inr (Or.inr (Or.inl ⟨hR0, hu_eq⟩))
        · have hfac2 : u 2 * (p.theta * u 1 / (p.a + u 1) - p.d) = 0 := by
            have hrewrite :
                p.theta * u 1 * u 2 / (p.a + u 1) - p.d * u 2 =
                  u 2 * (p.theta * u 1 / (p.a + u 1) - p.d) := by
              field_simp [hay.ne']
            rwa [hrewrite] at hf2
          have heq2 : p.theta * u 1 / (p.a + u 1) = p.d :=
            sub_eq_zero.mp ((mul_eq_zero.mp hfac2).resolve_left hz_pos.ne')
          have hlin2 : u 1 * (p.theta - p.d) = p.a * p.d := by
            have hm := (div_eq_iff hay.ne').mp heq2
            linarith
          have hth_ne : p.theta - p.d ≠ 0 := by
            intro h0
            rw [h0, mul_zero] at hlin2
            exact (mul_pos hp.a_pos hp.d_pos).ne' hlin2.symm
          have hy_eq : u 1 = p.a * p.d / (p.theta - p.d) :=
            eq_div_of_mul_eq hth_ne hlin2
          have hfac0 : u 0 * (p.r * (1 - (u 0 + u 1) / p.K) - p.lam * u 1) = 0 := by
            linear_combination hf0
          have heq0 : p.r * (1 - (u 0 + u 1) / p.K) - p.lam * u 1 = 0 :=
            (mul_eq_zero.mp hfac0).resolve_left hx_pos.ne'
          have hx_eq : u 0 = p.K - (1 + p.lam * p.K / p.r) * u 1 := by
            field_simp [hp.K_pos.ne', hp.r_pos.ne'] at heq0 ⊢
            linear_combination -heq0
          have hfac1 : u 1 * (p.lam * u 0 - p.m * u 2 / (p.a + u 1) - p.mu) = 0 := by
            have hrewrite :
                p.lam * u 1 * u 0 - p.m * u 1 * u 2 / (p.a + u 1) - p.mu * u 1 =
                  u 1 * (p.lam * u 0 - p.m * u 2 / (p.a + u 1) - p.mu) := by
              field_simp [hay.ne']
            rwa [hrewrite] at hf1
          have heq1 : p.lam * u 0 - p.m * u 2 / (p.a + u 1) - p.mu = 0 :=
            (mul_eq_zero.mp hfac1).resolve_left hy_pos.ne'
          have hz_eq : u 2 = (p.a + u 1) * (p.lam * u 0 - p.mu) / p.m := by
            apply eq_div_of_mul_eq hp.m_pos.ne'
            field_simp [hay.ne'] at heq1
            linarith
          have hu_eq : u = p.interiorEquilibrium := by
            ext i
            fin_cases i
            · simp [hx_eq, hy_eq]
            · simp [hy_eq]
            · simp [hz_eq, hx_eq, hy_eq]
          have hmem : p.interiorEquilibrium ∈ ecoPositiveOctant := by
            rw [← hu_eq]
            intro i; fin_cases i; exacts [hx_pos, hy_pos, hz_pos]
          obtain ⟨hR0, htheta⟩ := (interiorEquilibrium_mem_ecoPositiveOctant_iff hp).mp hmem
          exact Or.inr (Or.inr (Or.inr ⟨hR0, htheta, hu_eq⟩))
  · rintro (rfl | rfl | ⟨_, rfl⟩ | ⟨hR0, htheta, rfl⟩)
    · exact (trivialEquilibrium_mem_and_isFixedPt α s).2
    · exact (axialEquilibrium_mem_and_isFixedPt hp α s).2
    · exact isFixedPt_planarEquilibrium hp α s
    · exact (interiorEquilibrium_mem_and_isFixedPt hp hR0 htheta α s).2

end EquilibriaProperties

/-! ### 5. Explicit $3 \times 3$ Jacobian matrix and Fréchet differentiability -/

/-- Explicit $3 \times 3$ Jacobian matrix $J(X, Y, Z)$ of `ecoDiscreteMap p α s` at an arbitrary
state $u = (X, Y, Z) \in \mathrm{Fin}\, 3 \to \mathbb{R}$:
$$
J(X, Y, Z) = \begin{pmatrix}
a_{11} & a_{12} & 0 \\
a_{21} & a_{22} & a_{23} \\
0 & a_{32} & a_{33}
\end{pmatrix}.
$$ -/
noncomputable def ecoJacobian (p : EcoEpidemiologicalParams) (α s : ℝ)
    (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let h := fractionalStepWeight α s
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 + h * (p.r * (1 - (2 * u 0 + u 1) / p.K) - p.lam * u 1)
    | 0, 1 => -h * (u 0 * (p.lam + p.r / p.K))
    | 0, 2 => 0
    | 1, 0 => h * p.lam * u 1
    | 1, 1 => 1 + h * (p.lam * u 0 - p.m * u 2 / (p.a + u 1) - p.mu) +
        h * (p.m * u 1 * u 2 / (p.a + u 1) ^ 2)
    | 1, 2 => -h * (p.m * u 1 / (p.a + u 1))
    | 2, 0 => 0
    | 2, 1 => h * (p.a * p.theta * u 2 / (p.a + u 1) ^ 2)
    | 2, 2 => 1 + h * (p.theta * u 1 / (p.a + u 1) - p.d)

/-- Definitional equality for `Papers.arxiv_2104_06610.ecoJacobian`. -/
theorem ecoJacobian_def (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) :
    ecoJacobian p α s u =
      let h := fractionalStepWeight α s
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1 + h * (p.r * (1 - (2 * u 0 + u 1) / p.K) - p.lam * u 1)
        | 0, 1 => -h * (u 0 * (p.lam + p.r / p.K))
        | 0, 2 => 0
        | 1, 0 => h * p.lam * u 1
        | 1, 1 => 1 + h * (p.lam * u 0 - p.m * u 2 / (p.a + u 1) - p.mu) +
            h * (p.m * u 1 * u 2 / (p.a + u 1) ^ 2)
        | 1, 2 => -h * (p.m * u 1 / (p.a + u 1))
        | 2, 0 => 0
        | 2, 1 => h * (p.a * p.theta * u 2 / (p.a + u 1) ^ 2)
        | 2, 2 => 1 + h * (p.theta * u 1 / (p.a + u 1) - p.d) := rfl

@[simp, grind =]
theorem ecoJacobian_zero_zero (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) :
    ecoJacobian p α s u 0 0 =
      1 + fractionalStepWeight α s * (p.r * (1 - (2 * u 0 + u 1) / p.K) - p.lam * u 1) := rfl

@[simp, grind =]
theorem ecoJacobian_zero_one (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) :
    ecoJacobian p α s u 0 1 = -fractionalStepWeight α s * (u 0 * (p.lam + p.r / p.K)) := rfl

@[simp, grind =]
theorem ecoJacobian_zero_two (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) :
    ecoJacobian p α s u 0 2 = 0 := rfl

@[simp, grind =]
theorem ecoJacobian_one_zero (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) :
    ecoJacobian p α s u 1 0 = fractionalStepWeight α s * p.lam * u 1 := rfl

@[simp, grind =]
theorem ecoJacobian_one_one (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) :
    ecoJacobian p α s u 1 1 =
      1 + fractionalStepWeight α s * (p.lam * u 0 - p.m * u 2 / (p.a + u 1) - p.mu) +
        fractionalStepWeight α s * (p.m * u 1 * u 2 / (p.a + u 1) ^ 2) := rfl

@[simp, grind =]
theorem ecoJacobian_one_two (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) :
    ecoJacobian p α s u 1 2 = -fractionalStepWeight α s * (p.m * u 1 / (p.a + u 1)) := rfl

@[simp, grind =]
theorem ecoJacobian_two_zero (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) :
    ecoJacobian p α s u 2 0 = 0 := rfl

@[simp, grind =]
theorem ecoJacobian_two_one (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) :
    ecoJacobian p α s u 2 1 =
      fractionalStepWeight α s * (p.a * p.theta * u 2 / (p.a + u 1) ^ 2) := rfl

@[simp, grind =]
theorem ecoJacobian_two_two (p : EcoEpidemiologicalParams) (α s : ℝ) (u : Fin 3 → ℝ) :
    ecoJacobian p α s u 2 2 =
      1 + fractionalStepWeight α s * (p.theta * u 1 / (p.a + u 1) - p.d) := rfl

/-- **Fréchet differentiability of `ecoDiscreteMap`**: at every state $u \in \mathrm{Fin}\, 3 \to
\mathbb{R}$ with $a + u_1 \neq 0$, `ecoDiscreteMap p α s` has Fréchet derivative given by left
matrix multiplication by `ecoJacobian p α s u`. -/
theorem hasFDerivAt_ecoDiscreteMap (p : EcoEpidemiologicalParams) (α s : ℝ) {u : Fin 3 → ℝ}
    (hu : p.a + u 1 ≠ 0) :
    HasFDerivAt (ecoDiscreteMap p α s)
      (Matrix.mulVecLin (ecoJacobian p α s u)).toContinuousLinearMap u := by
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    (Matrix.mulVecLin (ecoJacobian p α s u)).toContinuousLinearMap
  have hpi : HasFDerivAt (fun x i ↦ ecoDiscreteMap p α s x i)
      (ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj i).comp L) u := by
    rw [hasFDerivAt_pi]
    intro i
    let π₀ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 3)
    let π₁ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (1 : Fin 3)
    let π₂ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (2 : Fin 3)
    have hd0 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 0) π₀ u := π₀.hasFDerivAt
    have hd1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 1) π₁ u := π₁.hasFDerivAt
    have hd2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ x 2) π₂ u := π₂.hasFDerivAt
    have hden : HasFDerivAt (fun x : Fin 3 → ℝ ↦ p.a + x 1) π₁ u := hd1.const_add p.a
    have hinv : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (p.a + x 1)⁻¹)
        (((ContinuousLinearMap.toSpanSingleton ℝ (-((p.a + u 1) ^ 2)⁻¹)).comp π₁)) u :=
      (hasFDerivAt_inv hu).comp u hden
    fin_cases i
    · change HasFDerivAt (fun x ↦ ecoDiscreteMap p α s x 0) ((ContinuousLinearMap.proj 0).comp L) u
      have hdiv : HasFDerivAt (fun x : Fin 3 → ℝ ↦ (x 0 + x 1) / p.K)
          (p.K⁻¹ • (π₀ + π₁)) u := by
        simpa only [div_eq_inv_mul, Pi.add_apply] using (hd0.add hd1).const_mul p.K⁻¹
      have hlin : HasFDerivAt (fun x : Fin 3 → ℝ ↦ 1 - (x 0 + x 1) / p.K)
          (-(p.K⁻¹ • (π₀ + π₁))) u := hdiv.const_sub 1
      have hrx : HasFDerivAt (fun x : Fin 3 → ℝ ↦ p.r * x 0) (p.r • π₀) u := hd0.const_mul p.r
      have hterm1 := hrx.mul hlin
      have hlamy : HasFDerivAt (fun x : Fin 3 → ℝ ↦ p.lam * x 1) (p.lam • π₁) u :=
        hd1.const_mul p.lam
      have hterm2 := hlamy.mul hd0
      have hcoord := hd0.add ((hterm1.sub hterm2).const_mul (fractionalStepWeight α s))
      refine hcoord.congr_fderiv ?_
      ext v
      simp only [L, add_apply, sub_apply, smul_apply, neg_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three, π₀, π₁,
        ecoJacobian_zero_zero, ecoJacobian_zero_one, ecoJacobian_zero_two, smul_eq_mul]
      ring
    · change HasFDerivAt (fun x ↦ ecoDiscreteMap p α s x 1) ((ContinuousLinearMap.proj 1).comp L) u
      have hlamy : HasFDerivAt (fun x : Fin 3 → ℝ ↦ p.lam * x 1) (p.lam • π₁) u :=
        hd1.const_mul p.lam
      have hterm1 := hlamy.mul hd0
      have hnum1 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ p.m * x 1 * x 2)
          ((p.m * u 1) • π₂ + u 2 • p.m • π₁) u := (hd1.const_mul p.m).mul hd2
      have hquot1 := (hnum1.mul hinv).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)
      have hterm3 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ p.mu * x 1) (p.mu • π₁) u :=
        hd1.const_mul p.mu
      have hcoord := hd1.add
        (((hterm1.sub hquot1).sub hterm3).const_mul (fractionalStepWeight α s))
      refine hcoord.congr_fderiv ?_
      ext v
      simp only [L, add_apply, sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.toSpanSingleton_apply,
        LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, π₀, π₁, π₂,
        ecoJacobian_one_zero, ecoJacobian_one_one, ecoJacobian_one_two, smul_eq_mul]
      field_simp [hu]
      ring
    · change HasFDerivAt (fun x ↦ ecoDiscreteMap p α s x 2) ((ContinuousLinearMap.proj 2).comp L) u
      have hnum2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ p.theta * x 1 * x 2)
          ((p.theta * u 1) • π₂ + u 2 • p.theta • π₁) u := (hd1.const_mul p.theta).mul hd2
      have hquot2 := (hnum2.mul hinv).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)
      have hterm2 : HasFDerivAt (fun x : Fin 3 → ℝ ↦ p.d * x 2) (p.d • π₂) u :=
        hd2.const_mul p.d
      have hcoord := hd2.add ((hquot2.sub hterm2).const_mul (fractionalStepWeight α s))
      refine hcoord.congr_fderiv ?_
      ext v
      simp only [L, add_apply, sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.toSpanSingleton_apply,
        LinearMap.coe_toContinuousLinearMap',
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, π₁, π₂,
        ecoJacobian_two_zero, ecoJacobian_two_one, ecoJacobian_two_two, smul_eq_mul]
      field_simp [hu]
      ring
  exact hpi.congr_fderiv (by ext v i; rfl)

/-- Explicit `fderiv` identity for `ecoDiscreteMap p α s` whenever $a + u_1 \neq 0$. -/
theorem fderiv_ecoDiscreteMap_eq (p : EcoEpidemiologicalParams) (α s : ℝ) {u : Fin 3 → ℝ}
    (hu : p.a + u 1 ≠ 0) :
    fderiv ℝ (ecoDiscreteMap p α s) u =
      (Matrix.mulVecLin (ecoJacobian p α s u)).toContinuousLinearMap :=
  (hasFDerivAt_ecoDiscreteMap p α s hu).fderiv

end Papers.arxiv_2104_06610

end
