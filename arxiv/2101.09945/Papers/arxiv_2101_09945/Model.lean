module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Tadano, Yoshihiko Susuki, Atsushi
   Ishigame, "Asymptotic Assessment of Distribution Voltage Profile Using a Nonlinear ODE
   Model", arXiv:2101.09945 (v1), https://arxiv.org/abs/2101.09945, DOI:
   https://doi.org/10.1587/nolta.13.149. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nonlinear ODE Model of a Distribution Feeder Voltage Profile

This module formalizes Section 2 of Haruki Tadano, Yoshihiko Susuki, and Atsushi Ishigame,
*Asymptotic Assessment of Distribution Voltage Profile Using a Nonlinear ODE Model*
(`arXiv:2101.09945v1`).

A single straight-line AC distribution feeder of length $L > 0$ starts at a substation transformer
at $x = 0$ and ends at a non-loaded terminal at $x = L$. At each spatial position $x \in [0, L]$,
the steady-state AC voltage phasor is $v(x) e^{\mathrm{i} \theta(x)}$, where $v(x) > 0$ is the
voltage amplitude in per-unit and $\theta(x)$ is the voltage phase in radians. Given spatial
conductance $g(x)$ and susceptance $b(x)$ per unit length with $g(x)^2 + b(x)^2 \neq 0$ together
with active and reactive power density functions $p(x)$ and $q(x)$, the coupled second-order
nonlinear ODE system for $(\theta, v)$ is reformulated via the ancillary functions
$s(x) := -v(x)^2 \theta'(x)$ and $w(x) := v'(x)$ as a four-dimensional first-order two-point
boundary-value (TPBV) problem on $[0, L]$ with boundary conditions $\theta(0) = 0$, $v(0) = 1$,
$s(L) = 0$, and $w(L) = 0$.

## Main declarations

- `Papers.arxiv_2101_09945.voltagePhasor`: the complex AC voltage phasor
  $v(x) \exp(\mathrm{i} \theta(x))$ along the distribution feeder.
- `Papers.arxiv_2101_09945.phaseSourceTerm`, `Papers.arxiv_2101_09945.voltageSourceTerm`:
  the admittance-weighted active/reactive power density source terms
  $(b(x)p(x) - g(x)q(x))/(g(x)^2 + b(x)^2)$ and $(g(x)p(x) + b(x)q(x))/(g(x)^2 + b(x)^2)$.
- `Papers.arxiv_2101_09945.constConductance`, `Papers.arxiv_2101_09945.constSusceptance`,
  `Papers.arxiv_2101_09945.scaledPower`: constant feeder conductance/susceptance profiles and
  $\varepsilon$-scaled power density profiles.
- `Papers.arxiv_2101_09945.ancillaryS`, `Papers.arxiv_2101_09945.ancillaryW`: the ancillary
  functions $s(x) := -v(x)^2 \theta'(x)$ and $w(x) := v'(x)$ on $[0, L]$.
- `Papers.arxiv_2101_09945.IsSecondOrderODESolution`: predicate for regular solutions
  $(\theta, v)$ of the coupled second-order nonlinear ODE system on $[0, L]$.
- `Papers.arxiv_2101_09945.IsNonlinearODESolution`: predicate for $C^1([0, L])$ solutions
  $(\theta, v, s, w)$ with $v > 0$ of the four-dimensional first-order nonlinear ODE system on
  $[0, L]$.
- `Papers.arxiv_2101_09945.HasTPBVBoundary`, `Papers.arxiv_2101_09945.IsNonlinearTPBVSolution`:
  the two-point boundary conditions $\theta(0) = 0$, $v(0) = 1$, $s(L) = 0$, $w(L) = 0$ and full
  nonlinear TPBV solution predicate.
- `Papers.arxiv_2101_09945.isSecondOrderODESolution_of_isNonlinearODESolution`,
  `Papers.arxiv_2101_09945.isNonlinearODESolution_of_isSecondOrderODESolution`: two-way
  equivalence between the first-order 4D system and the coupled second-order system on $[0, L]$.
- `Papers.arxiv_2101_09945.pos_of_continuousOn_of_ne_zero`,
  `Papers.arxiv_2101_09945.isNonlinearTPBVSolution_zero_power`: positivity persistence by the
  intermediate value theorem and unloaded flat baseline solution.

## Source correspondence

- `` (Section 2, line 189) $\leftrightarrow$ `voltagePhasor`, `norm_voltagePhasor`,
  `voltagePhasor_zero_of_boundary`
- `` $\leftrightarrow$ `IsSecondOrderODESolution`
- `` $\leftrightarrow$ `ancillaryS`, `ancillaryW`,
  `ancillaryS_eq_of_isNonlinearODESolution`, `ancillaryW_eq_of_isNonlinearODESolution`,
  `isSecondOrderODESolution_of_isNonlinearODESolution`,
  `isNonlinearODESolution_of_isSecondOrderODESolution`
- ``, ``, ``, ``,
  `` $\leftrightarrow$ `IsNonlinearODESolution`, `phaseSourceTerm`,
  `voltageSourceTerm`
- `` $\leftrightarrow$ `HasTPBVBoundary`, `IsNonlinearTPBVSolution`,
  `isNonlinearTPBVSolution_zero_power`
- ``, `` $\leftrightarrow$ `scaledPower`, `constConductance`,
  `constSusceptance`, `phaseSourceTerm_const_scaled`, `voltageSourceTerm_const_scaled`

## Formalization notes

None for Section 2. See `Papers/arxiv_2101_09945/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2101_09945

/-! ### Voltage Phasor Representation -/

/-- The complex AC voltage phasor $v(x) \exp(\mathrm{i} \theta(x))$ at spatial position $x$, where
$v(x)$ is the voltage amplitude and $\theta(x)$ is the voltage phase. -/
noncomputable def voltagePhasor (v θ : ℝ → ℝ) (x : ℝ) : ℂ :=
  (v x : ℂ) * Complex.exp (Complex.I * (θ x : ℂ))

theorem voltagePhasor_def (v θ : ℝ → ℝ) (x : ℝ) :
    voltagePhasor v θ x = (v x : ℂ) * Complex.exp (Complex.I * (θ x : ℂ)) := by
  rfl

@[simp, grind =]
theorem voltagePhasor_apply (v θ : ℝ → ℝ) (x : ℝ) :
    voltagePhasor v θ x = (v x : ℂ) * Complex.exp (Complex.I * (θ x : ℂ)) := by
  rfl

/-- The complex norm of the voltage phasor $v(x) \exp(\mathrm{i} \theta(x))$ equals $|v(x)|$. -/
theorem norm_voltagePhasor (v θ : ℝ → ℝ) (x : ℝ) :
    ‖voltagePhasor v θ x‖ = |v x| := by
  rw [voltagePhasor_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm (Complex.I : ℂ),
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- When the voltage amplitude $v(x)$ is nonnegative, the norm of the voltage phasor at $x$ is
$v(x)$. -/
theorem norm_voltagePhasor_of_nonneg {v θ : ℝ → ℝ} {x : ℝ} (hv : 0 ≤ v x) :
    ‖voltagePhasor v θ x‖ = v x := by
  rw [norm_voltagePhasor, abs_of_nonneg hv]

/-- At the substation boundary $x = 0$, the reference conditions $\theta(0) = 0$ and $v(0) = 1$
yield unit voltage phasor $v(0) \exp(\mathrm{i} \theta(0)) = 1$. -/
theorem voltagePhasor_zero_of_boundary {v θ : ℝ → ℝ} (hθ : θ 0 = 0) (hv : v 0 = 1) :
    voltagePhasor v θ 0 = 1 := by
  simp [hθ, hv]

/-! ### Admittance-Weighted Power Density Source Terms -/

/-- The admittance-weighted phase/ancillary-$s$ source term
$(b(x) p(x) - g(x) q(x)) / (g(x)^2 + b(x)^2)$ at position $x$, where $g$ and $b$ are the feeder
conductance and susceptance per unit length and $p$ and $q$ are the active and reactive power
densities. -/
noncomputable def phaseSourceTerm (g b p q : ℝ → ℝ) (x : ℝ) : ℝ :=
  (b x * p x - g x * q x) / (g x ^ 2 + b x ^ 2)

theorem phaseSourceTerm_def (g b p q : ℝ → ℝ) (x : ℝ) :
    phaseSourceTerm g b p q x = (b x * p x - g x * q x) / (g x ^ 2 + b x ^ 2) := by
  rfl

@[simp, grind =]
theorem phaseSourceTerm_apply (g b p q : ℝ → ℝ) (x : ℝ) :
    phaseSourceTerm g b p q x = (b x * p x - g x * q x) / (g x ^ 2 + b x ^ 2) := by
  rfl

/-- The admittance-weighted voltage-gradient source term
$(g(x) p(x) + b(x) q(x)) / (g(x)^2 + b(x)^2)$ at position $x$, where $g$ and $b$ are the feeder
conductance and susceptance per unit length and $p$ and $q$ are the active and reactive power
densities. -/
noncomputable def voltageSourceTerm (g b p q : ℝ → ℝ) (x : ℝ) : ℝ :=
  (g x * p x + b x * q x) / (g x ^ 2 + b x ^ 2)

theorem voltageSourceTerm_def (g b p q : ℝ → ℝ) (x : ℝ) :
    voltageSourceTerm g b p q x = (g x * p x + b x * q x) / (g x ^ 2 + b x ^ 2) := by
  rfl

@[simp, grind =]
theorem voltageSourceTerm_apply (g b p q : ℝ → ℝ) (x : ℝ) :
    voltageSourceTerm g b p q x = (g x * p x + b x * q x) / (g x ^ 2 + b x ^ 2) := by
  rfl

theorem phaseSourceTerm_zero_power (g b : ℝ → ℝ) (x : ℝ) :
    phaseSourceTerm g b 0 0 x = 0 := by
  simp

theorem voltageSourceTerm_zero_power (g b : ℝ → ℝ) (x : ℝ) :
    voltageSourceTerm g b 0 0 x = 0 := by
  simp

/-- Spatially constant conductance profile $g(x) = G$ along the distribution feeder. -/
def constConductance (G : ℝ) : ℝ → ℝ :=
  fun _ ↦ G

theorem constConductance_def (G : ℝ) :
    constConductance G = fun _ ↦ G := by
  rfl

@[simp, grind =]
theorem constConductance_apply (G x : ℝ) :
    constConductance G x = G := by
  rfl

/-- Spatially constant susceptance profile $b(x) = B$ along the distribution feeder. -/
def constSusceptance (B : ℝ) : ℝ → ℝ :=
  fun _ ↦ B

theorem constSusceptance_def (B : ℝ) :
    constSusceptance B = fun _ ↦ B := by
  rfl

@[simp, grind =]
theorem constSusceptance_apply (B x : ℝ) :
    constSusceptance B x = B := by
  rfl

/-- Power density profile $p(x) = \varepsilon \tilde{p}(x)$ scaled by the perturbation parameter
$\varepsilon$. -/
def scaledPower (ε : ℝ) (pTilde : ℝ → ℝ) : ℝ → ℝ :=
  fun x ↦ ε * pTilde x

theorem scaledPower_def (ε : ℝ) (pTilde : ℝ → ℝ) :
    scaledPower ε pTilde = fun x ↦ ε * pTilde x := by
  rfl

@[simp, grind =]
theorem scaledPower_apply (ε : ℝ) (pTilde : ℝ → ℝ) (x : ℝ) :
    scaledPower ε pTilde x = ε * pTilde x := by
  rfl

@[simp]
theorem scaledPower_zero (pTilde : ℝ → ℝ) :
    scaledPower 0 pTilde = 0 := by
  ext x
  simp

/-- Under spatially constant conductance $G$, constant susceptance $B$, and $\varepsilon$-scaled
power densities $p = \varepsilon \tilde{p}$ and $q = \varepsilon \tilde{q}$, the phase source term
factors linearly in $\varepsilon$. -/
theorem phaseSourceTerm_const_scaled (G B ε : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    phaseSourceTerm (constConductance G) (constSusceptance B)
      (scaledPower ε pTilde) (scaledPower ε qTilde) x =
      ε * ((B * pTilde x - G * qTilde x) / (G ^ 2 + B ^ 2)) := by
  simp only [phaseSourceTerm_apply, constConductance_apply, constSusceptance_apply,
    scaledPower_apply]
  ring

/-- Under spatially constant conductance $G$, constant susceptance $B$, and $\varepsilon$-scaled
power densities $p = \varepsilon \tilde{p}$ and $q = \varepsilon \tilde{q}$, the voltage source
term factors linearly in $\varepsilon$. -/
theorem voltageSourceTerm_const_scaled (G B ε : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    voltageSourceTerm (constConductance G) (constSusceptance B)
      (scaledPower ε pTilde) (scaledPower ε qTilde) x =
      ε * ((G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) := by
  simp only [voltageSourceTerm_apply, constConductance_apply, constSusceptance_apply,
    scaledPower_apply]
  ring

/-- For constant conductance $G$ and susceptance $B$ and power profiles $\tilde{p}, \tilde{q}$
continuous on $[0, L]$, the phase source term is continuous on $[0, L]$. -/
theorem continuousOn_phaseSourceTerm_const {L G B : ℝ} {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ContinuousOn
      (phaseSourceTerm (constConductance G) (constSusceptance B) pTilde qTilde)
      (Set.Icc 0 L) := by
  change ContinuousOn (fun x ↦ (B * pTilde x - G * qTilde x) / (G ^ 2 + B ^ 2)) (Set.Icc 0 L)
  exact ((continuousOn_const.mul hp).sub (continuousOn_const.mul hq)).div_const (G ^ 2 + B ^ 2)

/-- For constant conductance $G$ and susceptance $B$ and power profiles $\tilde{p}, \tilde{q}$
continuous on $[0, L]$, the voltage source term is continuous on $[0, L]$. -/
theorem continuousOn_voltageSourceTerm_const {L G B : ℝ} {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ContinuousOn
      (voltageSourceTerm (constConductance G) (constSusceptance B) pTilde qTilde)
      (Set.Icc 0 L) := by
  change ContinuousOn (fun x ↦ (G * pTilde x + B * qTilde x) / (G ^ 2 + B ^ 2)) (Set.Icc 0 L)
  exact ((continuousOn_const.mul hp).add (continuousOn_const.mul hq)).div_const (G ^ 2 + B ^ 2)

/-! ### Ancillary Functions -/

/-- The ancillary function $s(x) := -v(x)^2 \theta'(x)$ on the feeder interval $[0, L]$, where the
spatial derivative $\theta'(x)$ is taken within $[0, L]$. -/
noncomputable def ancillaryS (L : ℝ) (θ v : ℝ → ℝ) (x : ℝ) : ℝ :=
  - (v x) ^ 2 * derivWithin θ (Set.Icc 0 L) x

theorem ancillaryS_def (L : ℝ) (θ v : ℝ → ℝ) (x : ℝ) :
    ancillaryS L θ v x = - (v x) ^ 2 * derivWithin θ (Set.Icc 0 L) x := by
  rfl

@[simp, grind =]
theorem ancillaryS_apply (L : ℝ) (θ v : ℝ → ℝ) (x : ℝ) :
    ancillaryS L θ v x = - (v x) ^ 2 * derivWithin θ (Set.Icc 0 L) x := by
  rfl

/-- The ancillary voltage-gradient function $w(x) := v'(x)$ on the feeder interval $[0, L]$, where
the spatial derivative $v'(x)$ is taken within $[0, L]$. -/
noncomputable def ancillaryW (L : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  derivWithin v (Set.Icc 0 L) x

theorem ancillaryW_def (L : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    ancillaryW L v x = derivWithin v (Set.Icc 0 L) x := by
  rfl

@[simp, grind =]
theorem ancillaryW_apply (L : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    ancillaryW L v x = derivWithin v (Set.Icc 0 L) x := by
  rfl

/-! ### Second-Order Nonlinear ODE System -/

/-- Predicate stating that $(\theta, v)$ is a classical solution of the coupled second-order
nonlinear ODE system (`\eqref{eqn:ode_tv}`) on $[0, L]$: $\theta, v, v^2 \theta', v' \in
C^1([0, L])$, $g(x)^2 + b(x)^2 \neq 0$, $v(x) \neq 0$,
$-(v^2 \theta')'(x) = (b(x)p(x) - g(x)q(x))/(g(x)^2 + b(x)^2)$, and
$v''(x) = v(x) \theta'(x)^2 - (g(x)p(x) + b(x)q(x))/(v(x)(g(x)^2 + b(x)^2))$ for all
$x \in [0, L]$, with spatial derivatives taken within $[0, L]$. -/
def IsSecondOrderODESolution (L : ℝ) (g b p q θ v : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 θ (Set.Icc 0 L) ∧
  ContDiffOn ℝ 1 v (Set.Icc 0 L) ∧
  ContDiffOn ℝ 1 (fun y ↦ (v y) ^ 2 * derivWithin θ (Set.Icc 0 L) y) (Set.Icc 0 L) ∧
  ContDiffOn ℝ 1 (derivWithin v (Set.Icc 0 L)) (Set.Icc 0 L) ∧
  (∀ x ∈ Set.Icc 0 L, g x ^ 2 + b x ^ 2 ≠ 0) ∧
  (∀ x ∈ Set.Icc 0 L, v x ≠ 0) ∧
  (∀ x ∈ Set.Icc 0 L,
    - derivWithin (fun y ↦ (v y) ^ 2 * derivWithin θ (Set.Icc 0 L) y) (Set.Icc 0 L) x =
      (b x * p x - g x * q x) / (g x ^ 2 + b x ^ 2)) ∧
  (∀ x ∈ Set.Icc 0 L,
    derivWithin (derivWithin v (Set.Icc 0 L)) (Set.Icc 0 L) x =
      v x * (derivWithin θ (Set.Icc 0 L) x) ^ 2 -
        (g x * p x + b x * q x) / (v x * (g x ^ 2 + b x ^ 2)))

theorem isSecondOrderODESolution_def (L : ℝ) (g b p q θ v : ℝ → ℝ) :
    IsSecondOrderODESolution L g b p q θ v =
      (ContDiffOn ℝ 1 θ (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 v (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 (fun y ↦ (v y) ^ 2 * derivWithin θ (Set.Icc 0 L) y) (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 (derivWithin v (Set.Icc 0 L)) (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, g x ^ 2 + b x ^ 2 ≠ 0) ∧
      (∀ x ∈ Set.Icc 0 L, v x ≠ 0) ∧
      (∀ x ∈ Set.Icc 0 L,
        - derivWithin (fun y ↦ (v y) ^ 2 * derivWithin θ (Set.Icc 0 L) y) (Set.Icc 0 L) x =
          (b x * p x - g x * q x) / (g x ^ 2 + b x ^ 2)) ∧
      (∀ x ∈ Set.Icc 0 L,
        derivWithin (derivWithin v (Set.Icc 0 L)) (Set.Icc 0 L) x =
          v x * (derivWithin θ (Set.Icc 0 L) x) ^ 2 -
            (g x * p x + b x * q x) / (v x * (g x ^ 2 + b x ^ 2)))) := by
  rfl

@[simp, grind =]
theorem isSecondOrderODESolution_iff (L : ℝ) (g b p q θ v : ℝ → ℝ) :
    IsSecondOrderODESolution L g b p q θ v ↔
      ContDiffOn ℝ 1 θ (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 v (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 (fun y ↦ (v y) ^ 2 * derivWithin θ (Set.Icc 0 L) y) (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 (derivWithin v (Set.Icc 0 L)) (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, g x ^ 2 + b x ^ 2 ≠ 0) ∧
      (∀ x ∈ Set.Icc 0 L, v x ≠ 0) ∧
      (∀ x ∈ Set.Icc 0 L,
        - derivWithin (fun y ↦ (v y) ^ 2 * derivWithin θ (Set.Icc 0 L) y) (Set.Icc 0 L) x =
          (b x * p x - g x * q x) / (g x ^ 2 + b x ^ 2)) ∧
      (∀ x ∈ Set.Icc 0 L,
        derivWithin (derivWithin v (Set.Icc 0 L)) (Set.Icc 0 L) x =
          v x * (derivWithin θ (Set.Icc 0 L) x) ^ 2 -
            (g x * p x + b x * q x) / (v x * (g x ^ 2 + b x ^ 2))) := by
  rfl

/-! ### First-Order 4D Nonlinear ODE System and TPBV Problem -/

/-- Predicate stating that $(\theta, v, s, w)$ is a $C^1([0, L])$ solution with positive voltage
amplitude $v(x) > 0$ and nonvanishing admittance $g(x)^2 + b(x)^2 \neq 0$ of the four-dimensional
first-order nonlinear ODE system (`\eqref{eqn:ode}`) on $[0, L]$:
$\theta'(x) = -s(x)/v(x)^2$, $v'(x) = w(x)$,
$s'(x) = (b(x)p(x) - g(x)q(x))/(g(x)^2 + b(x)^2)$, and
$w'(x) = s(x)^2/v(x)^3 - (g(x)p(x) + b(x)q(x))/(v(x)(g(x)^2 + b(x)^2))$ for all $x \in [0, L]$. -/
def IsNonlinearODESolution (L : ℝ) (g b p q θ v s w : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 θ (Set.Icc 0 L) ∧
  ContDiffOn ℝ 1 v (Set.Icc 0 L) ∧
  ContDiffOn ℝ 1 s (Set.Icc 0 L) ∧
  ContDiffOn ℝ 1 w (Set.Icc 0 L) ∧
  (∀ x ∈ Set.Icc 0 L, g x ^ 2 + b x ^ 2 ≠ 0) ∧
  (∀ x ∈ Set.Icc 0 L, 0 < v x) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin θ (Set.Icc 0 L) x = - s x / (v x) ^ 2) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin v (Set.Icc 0 L) x = w x) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin s (Set.Icc 0 L) x =
    (b x * p x - g x * q x) / (g x ^ 2 + b x ^ 2)) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin w (Set.Icc 0 L) x =
    (s x) ^ 2 / (v x) ^ 3 - (g x * p x + b x * q x) / (v x * (g x ^ 2 + b x ^ 2)))

theorem isNonlinearODESolution_def (L : ℝ) (g b p q θ v s w : ℝ → ℝ) :
    IsNonlinearODESolution L g b p q θ v s w =
      (ContDiffOn ℝ 1 θ (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 v (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 s (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 w (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, g x ^ 2 + b x ^ 2 ≠ 0) ∧
      (∀ x ∈ Set.Icc 0 L, 0 < v x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin θ (Set.Icc 0 L) x = - s x / (v x) ^ 2) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin v (Set.Icc 0 L) x = w x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin s (Set.Icc 0 L) x =
        (b x * p x - g x * q x) / (g x ^ 2 + b x ^ 2)) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin w (Set.Icc 0 L) x =
        (s x) ^ 2 / (v x) ^ 3 - (g x * p x + b x * q x) / (v x * (g x ^ 2 + b x ^ 2)))) := by
  rfl

@[simp, grind =]
theorem isNonlinearODESolution_iff (L : ℝ) (g b p q θ v s w : ℝ → ℝ) :
    IsNonlinearODESolution L g b p q θ v s w ↔
      ContDiffOn ℝ 1 θ (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 v (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 s (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 w (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, g x ^ 2 + b x ^ 2 ≠ 0) ∧
      (∀ x ∈ Set.Icc 0 L, 0 < v x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin θ (Set.Icc 0 L) x = - s x / (v x) ^ 2) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin v (Set.Icc 0 L) x = w x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin s (Set.Icc 0 L) x =
        (b x * p x - g x * q x) / (g x ^ 2 + b x ^ 2)) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin w (Set.Icc 0 L) x =
        (s x) ^ 2 / (v x) ^ 3 - (g x * p x + b x * q x) / (v x * (g x ^ 2 + b x ^ 2))) := by
  rfl

/-- The two-point boundary conditions $\theta(0) = 0$, $v(0) = 1$, $s(L) = 0$, and $w(L) = 0$ for
a distribution feeder of length $L$ starting at a regulated substation ($x = 0$) and ending at a
non-loaded terminal ($x = L$). -/
def HasTPBVBoundary (L : ℝ) (θ v s w : ℝ → ℝ) : Prop :=
  θ 0 = 0 ∧ v 0 = 1 ∧ s L = 0 ∧ w L = 0

theorem hasTPBVBoundary_def (L : ℝ) (θ v s w : ℝ → ℝ) :
    HasTPBVBoundary L θ v s w = (θ 0 = 0 ∧ v 0 = 1 ∧ s L = 0 ∧ w L = 0) := by
  rfl

@[simp, grind =]
theorem hasTPBVBoundary_iff (L : ℝ) (θ v s w : ℝ → ℝ) :
    HasTPBVBoundary L θ v s w ↔ θ 0 = 0 ∧ v 0 = 1 ∧ s L = 0 ∧ w L = 0 := by
  rfl

/-- Predicate stating that $(\theta, v, s, w)$ solves the nonlinear two-point boundary-value (TPBV)
problem for the distribution feeder voltage profile on $[0, L]$, combining the four-dimensional
first-order ODE system `IsNonlinearODESolution` with the boundary conditions `HasTPBVBoundary`. -/
def IsNonlinearTPBVSolution (L : ℝ) (g b p q θ v s w : ℝ → ℝ) : Prop :=
  IsNonlinearODESolution L g b p q θ v s w ∧ HasTPBVBoundary L θ v s w

theorem isNonlinearTPBVSolution_def (L : ℝ) (g b p q θ v s w : ℝ → ℝ) :
    IsNonlinearTPBVSolution L g b p q θ v s w =
      (IsNonlinearODESolution L g b p q θ v s w ∧ HasTPBVBoundary L θ v s w) := by
  rfl

@[simp, grind =]
theorem isNonlinearTPBVSolution_iff (L : ℝ) (g b p q θ v s w : ℝ → ℝ) :
    IsNonlinearTPBVSolution L g b p q θ v s w ↔
      IsNonlinearODESolution L g b p q θ v s w ∧ HasTPBVBoundary L θ v s w := by
  rfl

/-! ### Equivalence and Structural Theorems -/

/-- Any solution $(\theta, v, s, w)$ of the first-order nonlinear ODE system satisfies the
ancillary relation $s(x) = -v(x)^2 \theta'(x)$ for every $x \in [0, L]$. -/
theorem ancillaryS_eq_of_isNonlinearODESolution {L : ℝ} {g b p q θ v s w : ℝ → ℝ}
    (h : IsNonlinearODESolution L g b p q θ v s w) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    ancillaryS L θ v x = s x := by
  rcases h with ⟨_, _, _, _, _, hv_pos, hdθ, _, _, _⟩
  have hv_ne : v x ≠ 0 := ne_of_gt (hv_pos x hx)
  rw [ancillaryS_apply, hdθ x hx]
  field_simp

/-- Any solution $(\theta, v, s, w)$ of the first-order nonlinear ODE system satisfies the
ancillary voltage-gradient relation $w(x) = v'(x)$ for every $x \in [0, L]$. -/
theorem ancillaryW_eq_of_isNonlinearODESolution {L : ℝ} {g b p q θ v s w : ℝ → ℝ}
    (h : IsNonlinearODESolution L g b p q θ v s w) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    ancillaryW L v x = w x := by
  rcases h with ⟨_, _, _, _, _, _, _, hdv, _, _⟩
  exact hdv x hx

/-- Every solution $(\theta, v, s, w)$ of the four-dimensional first-order nonlinear ODE system on
$[0, L]$ ($L > 0$) yields a solution $(\theta, v)$ of the coupled second-order nonlinear ODE
system on $[0, L]$. -/
theorem isSecondOrderODESolution_of_isNonlinearODESolution {L : ℝ} (hL : 0 < L)
    {g b p q θ v s w : ℝ → ℝ} (h : IsNonlinearODESolution L g b p q θ v s w) :
    IsSecondOrderODESolution L g b p q θ v := by
  rcases h with ⟨hθ_cd, hv_cd, hs_cd, hw_cd, hgb, hv_pos, hdθ, hdv, hds, hdw⟩
  have hU : UniqueDiffOn ℝ (Set.Icc 0 L) := uniqueDiffOn_Icc hL
  have hEqS : Set.EqOn (fun y ↦ (v y) ^ 2 * derivWithin θ (Set.Icc 0 L) y)
      (fun y ↦ - s y) (Set.Icc 0 L) := by
    intro y hy
    have hvy : v y ≠ 0 := ne_of_gt (hv_pos y hy)
    dsimp only
    rw [hdθ y hy]
    field_simp
  have hEqW : Set.EqOn (derivWithin v (Set.Icc 0 L)) w (Set.Icc 0 L) := fun y hy ↦ hdv y hy
  refine ⟨hθ_cd, hv_cd, hs_cd.neg.congr hEqS, hw_cd.congr hEqW, hgb,
    fun x hx ↦ ne_of_gt (hv_pos x hx), ?_, ?_⟩
  · intro x hx
    have hdiff_s : DifferentiableWithinAt ℝ s (Set.Icc 0 L) x :=
      (hs_cd.differentiableOn one_ne_zero) x hx
    have hderiv_neg :
        derivWithin (fun y ↦ - s y) (Set.Icc 0 L) x = - derivWithin s (Set.Icc 0 L) x :=
      (hdiff_s.hasDerivWithinAt.neg).derivWithin (hU x hx)
    rw [derivWithin_congr hEqS (hEqS hx), hderiv_neg, neg_neg, hds x hx]
  · intro x hx
    have hvx : v x ≠ 0 := ne_of_gt (hv_pos x hx)
    rw [derivWithin_congr hEqW (hEqW hx), hdw x hx, hdθ x hx]
    have hsq : v x * (- s x / v x ^ 2) ^ 2 = s x ^ 2 / v x ^ 3 := by
      field_simp
    rw [hsq]

/-- Conversely, every solution $(\theta, v)$ of the coupled second-order nonlinear ODE system
`\eqref{eqn:ode_tv}` on $[0, L]$ ($L > 0$) with $v > 0$ lifts via the ancillary functions
$s = -v^2 \theta'$ and $w = v'$ (`\eqref{eqn:ode_sw}`) to a solution $(\theta, v, s, w)$ of the
four-dimensional first-order nonlinear ODE system `\eqref{eqn:ode}`. -/
theorem isNonlinearODESolution_of_isSecondOrderODESolution {L : ℝ} (hL : 0 < L)
    {g b p q θ v : ℝ → ℝ} (h : IsSecondOrderODESolution L g b p q θ v)
    (hv_pos : ∀ x ∈ Set.Icc 0 L, 0 < v x) :
    IsNonlinearODESolution L g b p q θ v (ancillaryS L θ v) (ancillaryW L v) := by
  rcases h with ⟨hθ_cd, hv_cd, hs_cd, hw_cd, hgb, _, hds, hdw⟩
  have hU : UniqueDiffOn ℝ (Set.Icc 0 L) := uniqueDiffOn_Icc hL
  have hEqS : Set.EqOn (ancillaryS L θ v)
      (fun y ↦ - ((v y) ^ 2 * derivWithin θ (Set.Icc 0 L) y)) (Set.Icc 0 L) := by
    intro y _
    simp only [ancillaryS_apply]
    ring
  refine ⟨hθ_cd, hv_cd, hs_cd.neg.congr hEqS, hw_cd, hgb, hv_pos, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hvx : v x ≠ 0 := ne_of_gt (hv_pos x hx)
    rw [ancillaryS_apply]
    field_simp
  · intro x _
    rfl
  · intro x hx
    have hdiff : DifferentiableWithinAt ℝ
        (fun y ↦ (v y) ^ 2 * derivWithin θ (Set.Icc 0 L) y) (Set.Icc 0 L) x :=
      (hs_cd.differentiableOn one_ne_zero) x hx
    have hderiv_neg :
        derivWithin (fun y ↦ - ((v y) ^ 2 * derivWithin θ (Set.Icc 0 L) y)) (Set.Icc 0 L) x =
          - derivWithin (fun y ↦ (v y) ^ 2 * derivWithin θ (Set.Icc 0 L) y) (Set.Icc 0 L) x :=
      (hdiff.hasDerivWithinAt.neg).derivWithin (hU x hx)
    rw [derivWithin_congr hEqS (hEqS hx), hderiv_neg, hds x hx]
  · intro x hx
    have hvx : v x ≠ 0 := ne_of_gt (hv_pos x hx)
    change derivWithin (derivWithin v (Set.Icc 0 L)) (Set.Icc 0 L) x = _
    rw [hdw x hx, ancillaryS_apply]
    have hsq : (- (v x) ^ 2 * derivWithin θ (Set.Icc 0 L) x) ^ 2 / (v x) ^ 3 =
        v x * (derivWithin θ (Set.Icc 0 L) x) ^ 2 := by
      field_simp
    rw [hsq]

/-- By the intermediate value theorem, any continuous voltage amplitude profile $v$ on $[0, L]$
with substation boundary value $v(0) = 1$ and $v(x) \neq 0$ for all $x \in [0, L]$ is strictly
positive on $[0, L]$. -/
theorem pos_of_continuousOn_of_ne_zero {L : ℝ} {v : ℝ → ℝ}
    (hv_cont : ContinuousOn v (Set.Icc 0 L)) (hv0 : v 0 = 1)
    (hv_ne : ∀ x ∈ Set.Icc 0 L, v x ≠ 0) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    0 < v x := by
  by_contra hnot
  push Not at hnot
  have hlt : v x < 0 := lt_of_le_of_ne hnot (hv_ne x hx)
  have hsub : Set.Icc 0 x ⊆ Set.Icc 0 L := Set.Icc_subset_Icc_right hx.2
  have hv_cont' : ContinuousOn v (Set.Icc 0 x) := hv_cont.mono hsub
  have h0_mem : (0 : ℝ) ∈ Set.Icc (v x) (v 0) := ⟨le_of_lt hlt, by linarith⟩
  have hmem : (0 : ℝ) ∈ v '' Set.Icc 0 x :=
    intermediate_value_Icc' hx.1 hv_cont' h0_mem
  rcases hmem with ⟨y, hy, hvy⟩
  exact hv_ne y (hsub hy) hvy

/-- In the unloaded case $p = 0$ and $q = 0$, the flat voltage profile
$(\theta, v, s, w) = (0, 1, 0, 0)$ is a $C^1([0, L])$ solution of the nonlinear two-point
boundary-value problem on $[0, L]$ ($L > 0$) whenever $g(x)^2 + b(x)^2 \neq 0$ on $[0, L]$. -/
theorem isNonlinearTPBVSolution_zero_power {L : ℝ} (hL : 0 < L) {g b : ℝ → ℝ}
    (hgb : ∀ x ∈ Set.Icc 0 L, g x ^ 2 + b x ^ 2 ≠ 0) :
    IsNonlinearTPBVSolution L g b 0 0 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) := by
  have hU : UniqueDiffOn ℝ (Set.Icc 0 L) := uniqueDiffOn_Icc hL
  refine ⟨⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
    hgb, fun _ _ ↦ zero_lt_one, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, rfl⟩
  · intro x hx
    rw [(hasDerivWithinAt_const x (Set.Icc 0 L) (0 : ℝ)).derivWithin (hU x hx)]
    ring
  · intro x hx
    exact (hasDerivWithinAt_const x (Set.Icc 0 L) (1 : ℝ)).derivWithin (hU x hx)
  · intro x hx
    rw [(hasDerivWithinAt_const x (Set.Icc 0 L) (0 : ℝ)).derivWithin (hU x hx)]
    simp
  · intro x hx
    rw [(hasDerivWithinAt_const x (Set.Icc 0 L) (0 : ℝ)).derivWithin (hU x hx)]
    simp

end Papers.arxiv_2101_09945
