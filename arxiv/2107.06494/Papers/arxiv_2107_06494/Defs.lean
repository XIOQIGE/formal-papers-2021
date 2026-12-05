module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Haritha, K. V. S. Shiv Chaitanya,
   "Random Matrices and Quantum Hamilton-Jacobi Method", arXiv:2107.06494 (v1),
   https://arxiv.org/abs/2107.06494, DOI: https://doi.org/10.1140/epjs/s11734-021-00363-y.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.FokkerPlanckPotential
public import PaperLib.Probability.RandomMatrixUniversality.GueEigenvalueDensity
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Core Definitions: Random Matrices and Quantum Hamilton–Jacobi Method

Core differential, algebraic, action, and eigenvalue-density definitions (under standard Lean
axioms) formalizing the operators and expressions from *Random Matrices and Quantum
Hamilton-Jacobi Method* (`arXiv:2107.06494v1`).

## Main declarations

* 1D stationary and time-dependent QHJ / Schrödinger operators and Cole–Hopf transformations:
  `schrodingerOp`, `coleHopfWave`, `qhjRiccatiOp`, `timeDepSchrodingerResidual`,
  `timeDepColeHopfWave`, `timeDepQhjResidual`.
* Supersymmetric quantum mechanics operators and partner potentials: `susyLowering`,
  `susyRaising`, `susyPartnerPlus`, `susyPartnerMinus`.
* Multivariate Fokker–Planck operators (real and complex) and Dyson log-gas potentials:
  `paperFokkerPlanckOp`, `coordPartialC`, `paperFokkerPlanckOpC`, `schrodingerPotentialFromDrift`,
  `dysonLogGasPotential`, `literalPaperTrH`.
* Complex Burgers residuals, pole ansatz, and QHJ polynomial ODE operators:
  `stationaryBurgersResidual`, `literalBurgersResidual`, `timeDepBurgersResidual`,
  `burgersPoleAnsatz`, `qhjPolyOdeOp`, `literalQhjPolyOdeOp`.
* Quantum action and GUE Vandermonde joint eigenvalue densities, together with the bridge to
  `ProbabilityTheory.gueUnscaledOrderedDensity`: `dysonLogGasAction`,
  `literalTheorem8ActionSymm`, `gueVandermondeDensity`, `literalOpiProduct`,
  `gueVandermondeDensity_eq_gueUnscaledOrderedDensity`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2107.06494v1`):
* `\label{sc}`, `\label{aci}`:
  1D stationary and time-dependent Schrödinger, Cole–Hopf, and QHJ definitions.
* `\label{eq:A}`, `\label{gh}`: SUSY operators and partner potentials.
* `\label{hamp}`, `\label{por}`: random-matrix trace potential and Fokker–Planck
  operators.
* `\label{dif11}`, `\label{ufo1}`: complex Burgers equation, pole ansatz, and
  polynomial QHJ ODE.
* `\label{ac1}`, `\label{opi}`: Dyson log-gas action and GUE joint density.

## Formalization Notes

None in the definitions themselves; the `literal*` definitions (`literalPaperTrH`,
`literalBurgersResidual`, `literalQhjPolyOdeOp`, `literalTheorem8ActionSymm`,
`literalOpiProduct`) faithfully record literal source expressions alongside corrected variants for
downstream comparison.
-/

public section

namespace Papers.arxiv_2107_06494

/-! ### 1. 1D Stationary and Time-Dependent QHJ / Schrödinger -/

section QuantumHamiltonJacobi

/-- One-dimensional stationary Schrödinger differential operator
$-\frac{\hbar^2}{2m} \psi''(x) + V(x)\psi(x) - E\psi(x)$. -/
noncomputable def schrodingerOp (m hbar : ℂ) (V : ℝ → ℂ) (E : ℂ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -(hbar ^ 2 / (2 * m)) * deriv (deriv ψ) x + V x * ψ x - E * ψ x

/-- Function-level definitional equation for `schrodingerOp`. -/
theorem schrodingerOp_def (m hbar : ℂ) (V : ℝ → ℂ) (E : ℂ) (ψ : ℝ → ℂ) :
    schrodingerOp m hbar V E ψ =
      fun x ↦ -(hbar ^ 2 / (2 * m)) * deriv (deriv ψ) x + V x * ψ x - E * ψ x := by rfl

/-- Pointwise evaluation of `schrodingerOp`. -/
@[simp, grind =] theorem schrodingerOp_apply (m hbar : ℂ) (V : ℝ → ℂ) (E : ℂ)
    (ψ : ℝ → ℂ) (x : ℝ) :
    schrodingerOp m hbar V E ψ x =
      -(hbar ^ 2 / (2 * m)) * deriv (deriv ψ) x + V x * ψ x - E * ψ x := by rfl

/-- Complex Cole–Hopf wave function $\psi(x) = \exp(i S(x) / \hbar)$. -/
noncomputable def coleHopfWave (hbar : ℂ) (S : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * S x / hbar)

/-- Function-level definitional equation for `coleHopfWave`. -/
theorem coleHopfWave_def (hbar : ℂ) (S : ℝ → ℂ) :
    coleHopfWave hbar S = fun x ↦ Complex.exp (Complex.I * S x / hbar) := by rfl

/-- Pointwise evaluation of `coleHopfWave`. -/
@[simp, grind =] theorem coleHopfWave_apply (hbar : ℂ) (S : ℝ → ℂ) (x : ℝ) :
    coleHopfWave hbar S x = Complex.exp (Complex.I * S x / hbar) := by rfl

/-- Quantum Hamilton–Jacobi Riccati operator $p(x)^2 - i \hbar p'(x) - 2m(E - V(x))$. -/
noncomputable def qhjRiccatiOp (m hbar : ℂ) (V : ℝ → ℂ) (E : ℂ) (p : ℝ → ℂ) (x : ℝ) : ℂ :=
  p x ^ 2 - Complex.I * hbar * deriv p x - 2 * m * (E - V x)

/-- Function-level definitional equation for `qhjRiccatiOp`. -/
theorem qhjRiccatiOp_def (m hbar : ℂ) (V : ℝ → ℂ) (E : ℂ) (p : ℝ → ℂ) :
    qhjRiccatiOp m hbar V E p =
      fun x ↦ p x ^ 2 - Complex.I * hbar * deriv p x - 2 * m * (E - V x) := by rfl

/-- Pointwise evaluation of `qhjRiccatiOp`. -/
@[simp, grind =] theorem qhjRiccatiOp_apply (m hbar : ℂ) (V : ℝ → ℂ) (E : ℂ)
    (p : ℝ → ℂ) (x : ℝ) :
    qhjRiccatiOp m hbar V E p x =
      p x ^ 2 - Complex.I * hbar * deriv p x - 2 * m * (E - V x) := by rfl

/-- Residual of the time-dependent Schrödinger equation
$i\hbar\,\partial_t \psi(x, t) - \bigl(-\frac{\hbar^2}{2m}\partial_x^2 \psi(x, t) +
V(x, t)\psi(x, t)\bigr)$. -/
noncomputable def timeDepSchrodingerResidual (m hbar : ℂ) (V : ℝ → ℝ → ℂ)
    (ψ : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  Complex.I * hbar * deriv (fun τ ↦ ψ x τ) t -
    (-(hbar ^ 2 / (2 * m)) * deriv (deriv (fun y ↦ ψ y t)) x + V x t * ψ x t)

/-- Function-level definitional equation for `timeDepSchrodingerResidual`. -/
theorem timeDepSchrodingerResidual_def (m hbar : ℂ) (V : ℝ → ℝ → ℂ) (ψ : ℝ → ℝ → ℂ) :
    timeDepSchrodingerResidual m hbar V ψ = fun x t ↦
      Complex.I * hbar * deriv (fun τ ↦ ψ x τ) t -
        (-(hbar ^ 2 / (2 * m)) * deriv (deriv (fun y ↦ ψ y t)) x + V x t * ψ x t) := by rfl

/-- Pointwise evaluation of `timeDepSchrodingerResidual`. -/
@[simp, grind =] theorem timeDepSchrodingerResidual_apply (m hbar : ℂ) (V : ℝ → ℝ → ℂ)
    (ψ : ℝ → ℝ → ℂ) (x t : ℝ) :
    timeDepSchrodingerResidual m hbar V ψ x t =
      Complex.I * hbar * deriv (fun τ ↦ ψ x τ) t -
        (-(hbar ^ 2 / (2 * m)) * deriv (deriv (fun y ↦ ψ y t)) x + V x t * ψ x t) := by rfl

/-- Time-dependent Cole–Hopf wave function $\psi(x, t) = \exp(i S(x, t) / \hbar)$. -/
noncomputable def timeDepColeHopfWave (hbar : ℂ) (S : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * S x t / hbar)

/-- Function-level definitional equation for `timeDepColeHopfWave`. -/
theorem timeDepColeHopfWave_def (hbar : ℂ) (S : ℝ → ℝ → ℂ) :
    timeDepColeHopfWave hbar S = fun x t ↦ Complex.exp (Complex.I * S x t / hbar) := by rfl

/-- Pointwise evaluation of `timeDepColeHopfWave`. -/
@[simp, grind =] theorem timeDepColeHopfWave_apply (hbar : ℂ) (S : ℝ → ℝ → ℂ) (x t : ℝ) :
    timeDepColeHopfWave hbar S x t = Complex.exp (Complex.I * S x t / hbar) := by rfl

/-- Residual of the time-dependent quantum Hamilton–Jacobi equation
$\frac{\hbar}{i}\partial_x^2 S(x, t) + (\partial_x S(x, t))^2 -
2m(-\partial_t S(x, t) - V(x, t))$. -/
noncomputable def timeDepQhjResidual (m hbar : ℂ) (V : ℝ → ℝ → ℂ)
    (S : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  (hbar / Complex.I) * deriv (deriv (fun y ↦ S y t)) x +
    (deriv (fun y ↦ S y t) x) ^ 2 - 2 * m * (-deriv (fun τ ↦ S x τ) t - V x t)

/-- Function-level definitional equation for `timeDepQhjResidual`. -/
theorem timeDepQhjResidual_def (m hbar : ℂ) (V : ℝ → ℝ → ℂ) (S : ℝ → ℝ → ℂ) :
    timeDepQhjResidual m hbar V S = fun x t ↦
      (hbar / Complex.I) * deriv (deriv (fun y ↦ S y t)) x +
        (deriv (fun y ↦ S y t) x) ^ 2 - 2 * m * (-deriv (fun τ ↦ S x τ) t - V x t) := by rfl

/-- Pointwise evaluation of `timeDepQhjResidual`. -/
@[simp, grind =] theorem timeDepQhjResidual_apply (m hbar : ℂ) (V : ℝ → ℝ → ℂ)
    (S : ℝ → ℝ → ℂ) (x t : ℝ) :
    timeDepQhjResidual m hbar V S x t =
      (hbar / Complex.I) * deriv (deriv (fun y ↦ S y t)) x +
        (deriv (fun y ↦ S y t) x) ^ 2 - 2 * m * (-deriv (fun τ ↦ S x τ) t - V x t) := by rfl

end QuantumHamiltonJacobi

/-! ### 2. SUSY Operators and Partner Potentials -/

section Supersymmetry

/-- Supersymmetric lowering operator $\hat{A}\psi(x) = \psi'(x) + W(x)\psi(x)$. -/
noncomputable def susyLowering (W ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  deriv ψ x + W x * ψ x

/-- Function-level definitional equation for `susyLowering`. -/
theorem susyLowering_def (W ψ : ℝ → ℂ) :
    susyLowering W ψ = fun x ↦ deriv ψ x + W x * ψ x := by rfl

/-- Pointwise evaluation of `susyLowering`. -/
@[simp, grind =] theorem susyLowering_apply (W ψ : ℝ → ℂ) (x : ℝ) :
    susyLowering W ψ x = deriv ψ x + W x * ψ x := by rfl

/-- Supersymmetric raising operator $\hat{A}^\dagger\psi(x) = -\psi'(x) + W(x)\psi(x)$. -/
noncomputable def susyRaising (W ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -deriv ψ x + W x * ψ x

/-- Function-level definitional equation for `susyRaising`. -/
theorem susyRaising_def (W ψ : ℝ → ℂ) :
    susyRaising W ψ = fun x ↦ -deriv ψ x + W x * ψ x := by rfl

/-- Pointwise evaluation of `susyRaising`. -/
@[simp, grind =] theorem susyRaising_apply (W ψ : ℝ → ℂ) (x : ℝ) :
    susyRaising W ψ x = -deriv ψ x + W x * ψ x := by rfl

/-- Supersymmetric partner potential $V^+(x) = W(x)^2 - W'(x) + E$. -/
noncomputable def susyPartnerPlus (W : ℝ → ℂ) (E : ℂ) (x : ℝ) : ℂ :=
  W x ^ 2 - deriv W x + E

/-- Function-level definitional equation for `susyPartnerPlus`. -/
theorem susyPartnerPlus_def (W : ℝ → ℂ) (E : ℂ) :
    susyPartnerPlus W E = fun x ↦ W x ^ 2 - deriv W x + E := by rfl

/-- Pointwise evaluation of `susyPartnerPlus`. -/
@[simp, grind =] theorem susyPartnerPlus_apply (W : ℝ → ℂ) (E : ℂ) (x : ℝ) :
    susyPartnerPlus W E x = W x ^ 2 - deriv W x + E := by rfl

/-- Supersymmetric partner potential $V^-(x) = W(x)^2 + W'(x) + E$. -/
noncomputable def susyPartnerMinus (W : ℝ → ℂ) (E : ℂ) (x : ℝ) : ℂ :=
  W x ^ 2 + deriv W x + E

/-- Function-level definitional equation for `susyPartnerMinus`. -/
theorem susyPartnerMinus_def (W : ℝ → ℂ) (E : ℂ) :
    susyPartnerMinus W E = fun x ↦ W x ^ 2 + deriv W x + E := by rfl

/-- Pointwise evaluation of `susyPartnerMinus`. -/
@[simp, grind =] theorem susyPartnerMinus_apply (W : ℝ → ℂ) (E : ℂ) (x : ℝ) :
    susyPartnerMinus W E x = W x ^ 2 + deriv W x + E := by rfl

end Supersymmetry

/-! ### 3. Fokker–Planck Operator and Dyson Log-Gas -/

section FokkerPlanckAndLogGas

/-- Multivariate Fokker–Planck operator
$\sum_{j=1}^N \bigl(\frac{1}{\beta}\partial_j^2 P(x) + \partial_j(b_j P)(x)\bigr)$
on `Fin N → ℝ`. -/
noncomputable def paperFokkerPlanckOp {N : ℕ} (β : ℝ) (b : (Fin N → ℝ) → Fin N → ℝ)
    (P : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N,
    ((1 / β) * ProbabilityTheory.coordPartial j (ProbabilityTheory.coordPartial j P) x +
      ProbabilityTheory.coordPartial j (fun y ↦ b y j * P y) x)

/-- Function-level definitional equation for `paperFokkerPlanckOp`. -/
theorem paperFokkerPlanckOp_def {N : ℕ} (β : ℝ) (b : (Fin N → ℝ) → Fin N → ℝ)
    (P : (Fin N → ℝ) → ℝ) :
    paperFokkerPlanckOp β b P = fun x ↦ ∑ j : Fin N,
      ((1 / β) * ProbabilityTheory.coordPartial j (ProbabilityTheory.coordPartial j P) x +
        ProbabilityTheory.coordPartial j (fun y ↦ b y j * P y) x) := by rfl

/-- Pointwise evaluation of `paperFokkerPlanckOp`. -/
@[simp, grind =] theorem paperFokkerPlanckOp_apply {N : ℕ} (β : ℝ)
    (b : (Fin N → ℝ) → Fin N → ℝ) (P : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    paperFokkerPlanckOp β b P x = ∑ j : Fin N,
      ((1 / β) * ProbabilityTheory.coordPartial j (ProbabilityTheory.coordPartial j P) x +
        ProbabilityTheory.coordPartial j (fun y ↦ b y j * P y) x) := by rfl

/-- Coordinate partial derivative $\partial_j F(x)$ of a complex-valued function
$F : (\mathrm{Fin}\,N \to \mathbb{R}) \to \mathbb{C}$. -/
noncomputable def coordPartialC {N : ℕ} (j : Fin N) (F : (Fin N → ℝ) → ℂ)
    (x : Fin N → ℝ) : ℂ :=
  deriv (fun t : ℝ ↦ F (Function.update x j t)) (x j)

/-- Function-level definitional equation for `coordPartialC`. -/
theorem coordPartialC_def {N : ℕ} (j : Fin N) (F : (Fin N → ℝ) → ℂ) :
    coordPartialC j F = fun x ↦ deriv (fun t : ℝ ↦ F (Function.update x j t)) (x j) := by rfl

/-- Pointwise evaluation of `coordPartialC`. -/
@[simp, grind =] theorem coordPartialC_apply {N : ℕ} (j : Fin N) (F : (Fin N → ℝ) → ℂ)
    (x : Fin N → ℝ) :
    coordPartialC j F x = deriv (fun t : ℝ ↦ F (Function.update x j t)) (x j) := by rfl

/-- Complex-valued multivariate Fokker–Planck operator
$\sum_{j=1}^N \bigl(\frac{1}{\beta}\partial_j^2 P(x) + \partial_j(b_j P)(x)\bigr)$
on `Fin N → ℝ`. -/
noncomputable def paperFokkerPlanckOpC {N : ℕ} (β : ℂ) (b : (Fin N → ℝ) → Fin N → ℂ)
    (P : (Fin N → ℝ) → ℂ) (x : Fin N → ℝ) : ℂ :=
  ∑ j : Fin N, ((1 / β) * coordPartialC j (coordPartialC j P) x +
    coordPartialC j (fun y ↦ b y j * P y) x)

/-- Function-level definitional equation for `paperFokkerPlanckOpC`. -/
theorem paperFokkerPlanckOpC_def {N : ℕ} (β : ℂ) (b : (Fin N → ℝ) → Fin N → ℂ)
    (P : (Fin N → ℝ) → ℂ) :
    paperFokkerPlanckOpC β b P = fun x ↦ ∑ j : Fin N,
      ((1 / β) * coordPartialC j (coordPartialC j P) x +
        coordPartialC j (fun y ↦ b y j * P y) x) := by rfl

/-- Pointwise evaluation of `paperFokkerPlanckOpC`. -/
@[simp, grind =] theorem paperFokkerPlanckOpC_apply {N : ℕ} (β : ℂ)
    (b : (Fin N → ℝ) → Fin N → ℂ) (P : (Fin N → ℝ) → ℂ) (x : Fin N → ℝ) :
    paperFokkerPlanckOpC β b P x = ∑ j : Fin N,
      ((1 / β) * coordPartialC j (coordPartialC j P) x +
        coordPartialC j (fun y ↦ b y j * P y) x) := by rfl

/-- Induced Schrödinger potential $\sum_j \bigl(\frac{1}{2}\partial_j^2 H(x) -
\frac{\beta}{4}(\partial_j H(x))^2\bigr)$ arising from conjugating the Fokker–Planck operator
by $\exp(-\frac{\beta}{2} H)$. -/
noncomputable def schrodingerPotentialFromDrift {N : ℕ} (β : ℝ) (H : (Fin N → ℝ) → ℝ)
    (x : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N,
    ((1 / 2 : ℝ) * ProbabilityTheory.coordPartial j (ProbabilityTheory.coordPartial j H) x -
      (β / 4) * (ProbabilityTheory.coordPartial j H x) ^ 2)

/-- Function-level definitional equation for `schrodingerPotentialFromDrift`. -/
theorem schrodingerPotentialFromDrift_def {N : ℕ} (β : ℝ) (H : (Fin N → ℝ) → ℝ) :
    schrodingerPotentialFromDrift β H = fun x ↦ ∑ j : Fin N,
      ((1 / 2 : ℝ) * ProbabilityTheory.coordPartial j (ProbabilityTheory.coordPartial j H) x -
        (β / 4) * (ProbabilityTheory.coordPartial j H x) ^ 2) := by rfl

/-- Pointwise evaluation of `schrodingerPotentialFromDrift`. -/
@[simp, grind =] theorem schrodingerPotentialFromDrift_apply {N : ℕ} (β : ℝ)
    (H : (Fin N → ℝ) → ℝ) (x : Fin N → ℝ) :
    schrodingerPotentialFromDrift β H x = ∑ j : Fin N,
      ((1 / 2 : ℝ) * ProbabilityTheory.coordPartial j (ProbabilityTheory.coordPartial j H) x -
        (β / 4) * (ProbabilityTheory.coordPartial j H x) ^ 2) := by rfl

/-- Dyson log-gas potential energy
$\sum_{i=1}^N V(x_i) - \sum_{i < j} \ln |x_i - x_j|$. -/
noncomputable def dysonLogGasPotential {N : ℕ} (V : ℝ → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, V (x i) -
    ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), Real.log |x p.1 - x p.2|

/-- Function-level definitional equation for `dysonLogGasPotential`. -/
theorem dysonLogGasPotential_def {N : ℕ} (V : ℝ → ℝ) :
    dysonLogGasPotential V = fun x ↦ ∑ i : Fin N, V (x i) -
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        Real.log |x p.1 - x p.2| := by rfl

/-- Pointwise evaluation of `dysonLogGasPotential`. -/
@[simp, grind =] theorem dysonLogGasPotential_apply {N : ℕ} (V : ℝ → ℝ) (x : Fin N → ℝ) :
    dysonLogGasPotential V x = ∑ i : Fin N, V (x i) -
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        Real.log |x p.1 - x p.2| := by rfl

/-- Literal trace-Hamiltonian expression
$-\sum_{i=1}^N V(x_i) - \beta \sum_{i < j} \ln |x_i - x_j|$. -/
noncomputable def literalPaperTrH {N : ℕ} (β : ℝ) (V : ℝ → ℝ) (x : Fin N → ℝ) : ℝ :=
  -(∑ i : Fin N, V (x i)) -
    β * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
      Real.log |x p.1 - x p.2|

/-- Function-level definitional equation for `literalPaperTrH`. -/
theorem literalPaperTrH_def {N : ℕ} (β : ℝ) (V : ℝ → ℝ) :
    literalPaperTrH β V = fun x ↦ -(∑ i : Fin N, V (x i)) -
      β * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        Real.log |x p.1 - x p.2| := by rfl

/-- Pointwise evaluation of `literalPaperTrH`. -/
@[simp, grind =] theorem literalPaperTrH_apply {N : ℕ} (β : ℝ) (V : ℝ → ℝ)
    (x : Fin N → ℝ) :
    literalPaperTrH β V x = -(∑ i : Fin N, V (x i)) -
      β * ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        Real.log |x p.1 - x p.2| := by rfl

end FokkerPlanckAndLogGas

/-! ### 4. Complex Burgers and QHJ Polynomial ODE -/

section BurgersAndPolynomialOde

/-- Stationary complex Burgers residual obtained by differentiating the QHJ Riccati equation:
$-i\hbar p''(x) + 2p(x)p'(x) + 2m V'(x)$. -/
noncomputable def stationaryBurgersResidual (m hbar : ℂ) (V : ℝ → ℂ) (p : ℝ → ℂ)
    (x : ℝ) : ℂ :=
  -Complex.I * hbar * deriv (deriv p) x + 2 * p x * deriv p x + 2 * m * deriv V x

/-- Function-level definitional equation for `stationaryBurgersResidual`. -/
theorem stationaryBurgersResidual_def (m hbar : ℂ) (V : ℝ → ℂ) (p : ℝ → ℂ) :
    stationaryBurgersResidual m hbar V p = fun x ↦
      -Complex.I * hbar * deriv (deriv p) x + 2 * p x * deriv p x + 2 * m * deriv V x := by rfl

/-- Pointwise evaluation of `stationaryBurgersResidual`. -/
@[simp, grind =] theorem stationaryBurgersResidual_apply (m hbar : ℂ) (V : ℝ → ℂ)
    (p : ℝ → ℂ) (x : ℝ) :
    stationaryBurgersResidual m hbar V p x =
      -Complex.I * hbar * deriv (deriv p) x + 2 * p x * deriv p x + 2 * m * deriv V x := by rfl

/-- Literal stationary Burgers residual $-i\hbar p''(x) - 2p(x)p'(x) + V'(x)$. -/
noncomputable def literalBurgersResidual (hbar : ℂ) (V : ℝ → ℂ) (p : ℝ → ℂ) (x : ℝ) : ℂ :=
  -Complex.I * hbar * deriv (deriv p) x - 2 * p x * deriv p x + deriv V x

/-- Function-level definitional equation for `literalBurgersResidual`. -/
theorem literalBurgersResidual_def (hbar : ℂ) (V : ℝ → ℂ) (p : ℝ → ℂ) :
    literalBurgersResidual hbar V p = fun x ↦
      -Complex.I * hbar * deriv (deriv p) x - 2 * p x * deriv p x + deriv V x := by rfl

/-- Pointwise evaluation of `literalBurgersResidual`. -/
@[simp, grind =] theorem literalBurgersResidual_apply (hbar : ℂ) (V : ℝ → ℂ)
    (p : ℝ → ℂ) (x : ℝ) :
    literalBurgersResidual hbar V p x =
      -Complex.I * hbar * deriv (deriv p) x - 2 * p x * deriv p x + deriv V x := by rfl

/-- Time-dependent complex Burgers residual
$\partial_t p(z, t) + 2 p(z, t)\,\partial_z p(z, t) - i\hbar\,\partial_z^2 p(z, t)$. -/
noncomputable def timeDepBurgersResidual (hbar : ℂ) (p : ℂ → ℝ → ℂ) (z : ℂ) (t : ℝ) : ℂ :=
  deriv (fun τ ↦ p z τ) t + 2 * p z t * deriv (fun w ↦ p w t) z -
    Complex.I * hbar * deriv (deriv (fun w ↦ p w t)) z

/-- Function-level definitional equation for `timeDepBurgersResidual`. -/
theorem timeDepBurgersResidual_def (hbar : ℂ) (p : ℂ → ℝ → ℂ) :
    timeDepBurgersResidual hbar p = fun z t ↦
      deriv (fun τ ↦ p z τ) t + 2 * p z t * deriv (fun w ↦ p w t) z -
        Complex.I * hbar * deriv (deriv (fun w ↦ p w t)) z := by rfl

/-- Pointwise evaluation of `timeDepBurgersResidual`. -/
@[simp, grind =] theorem timeDepBurgersResidual_apply (hbar : ℂ) (p : ℂ → ℝ → ℂ)
    (z : ℂ) (t : ℝ) :
    timeDepBurgersResidual hbar p z t =
      deriv (fun τ ↦ p z τ) t + 2 * p z t * deriv (fun w ↦ p w t) z -
        Complex.I * hbar * deriv (deriv (fun w ↦ p w t)) z := by rfl

/-- Moving-pole meromorphic ansatz $p(z, t) = \sum_{k=1}^n \frac{-i\hbar}{z - x_k(t)}$
for the complex Burgers equation. -/
noncomputable def burgersPoleAnsatz {n : ℕ} (hbar : ℂ) (poles : Fin n → ℝ → ℂ)
    (z : ℂ) (t : ℝ) : ℂ :=
  ∑ k : Fin n, (-Complex.I * hbar) / (z - poles k t)

/-- Function-level definitional equation for `burgersPoleAnsatz`. -/
theorem burgersPoleAnsatz_def {n : ℕ} (hbar : ℂ) (poles : Fin n → ℝ → ℂ) :
    burgersPoleAnsatz hbar poles =
      fun z t ↦ ∑ k : Fin n, (-Complex.I * hbar) / (z - poles k t) := by rfl

/-- Pointwise evaluation of `burgersPoleAnsatz`. -/
@[simp, grind =] theorem burgersPoleAnsatz_apply {n : ℕ} (hbar : ℂ)
    (poles : Fin n → ℝ → ℂ) (z : ℂ) (t : ℝ) :
    burgersPoleAnsatz hbar poles z t =
      ∑ k : Fin n, (-Complex.I * hbar) / (z - poles k t) := by rfl

/-- QHJ polynomial differential operator
$-f''(x) - 2i Q(x) f'(x) + (Q(x)^2 - i Q'(x) - E + V(x)) f(x)$ arising from
$p(x) = -i f'(x)/f(x) + Q(x)$ in the Riccati equation with $\hbar = 1, 2m = 1$. -/
noncomputable def qhjPolyOdeOp (Q V : ℝ → ℂ) (E : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -deriv (deriv f) x - 2 * Complex.I * Q x * deriv f x +
    (Q x ^ 2 - Complex.I * deriv Q x - E + V x) * f x

/-- Function-level definitional equation for `qhjPolyOdeOp`. -/
theorem qhjPolyOdeOp_def (Q V : ℝ → ℂ) (E : ℂ) (f : ℝ → ℂ) :
    qhjPolyOdeOp Q V E f = fun x ↦ -deriv (deriv f) x - 2 * Complex.I * Q x * deriv f x +
      (Q x ^ 2 - Complex.I * deriv Q x - E + V x) * f x := by rfl

/-- Pointwise evaluation of `qhjPolyOdeOp`. -/
@[simp, grind =] theorem qhjPolyOdeOp_apply (Q V : ℝ → ℂ) (E : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    qhjPolyOdeOp Q V E f x = -deriv (deriv f) x - 2 * Complex.I * Q x * deriv f x +
      (Q x ^ 2 - Complex.I * deriv Q x - E + V x) * f x := by rfl

/-- Literal QHJ polynomial differential operator
$-f''(x) + 2i Q(x) f'(x) + (Q(x)^2 - i Q'(x) - E + V(x)) f(x)$. -/
noncomputable def literalQhjPolyOdeOp (Q V : ℝ → ℂ) (E : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  -deriv (deriv f) x + 2 * Complex.I * Q x * deriv f x +
    (Q x ^ 2 - Complex.I * deriv Q x - E + V x) * f x

/-- Function-level definitional equation for `literalQhjPolyOdeOp`. -/
theorem literalQhjPolyOdeOp_def (Q V : ℝ → ℂ) (E : ℂ) (f : ℝ → ℂ) :
    literalQhjPolyOdeOp Q V E f = fun x ↦
      -deriv (deriv f) x + 2 * Complex.I * Q x * deriv f x +
        (Q x ^ 2 - Complex.I * deriv Q x - E + V x) * f x := by rfl

/-- Pointwise evaluation of `literalQhjPolyOdeOp`. -/
@[simp, grind =] theorem literalQhjPolyOdeOp_apply (Q V : ℝ → ℂ) (E : ℂ) (f : ℝ → ℂ)
    (x : ℝ) :
    literalQhjPolyOdeOp Q V E f x = -deriv (deriv f) x + 2 * Complex.I * Q x * deriv f x +
      (Q x ^ 2 - Complex.I * deriv Q x - E + V x) * f x := by rfl

end BurgersAndPolynomialOde

/-! ### 5. Action and GUE Joint Eigenvalue Density -/

section ActionAndGueDensity

/-- Complex Dyson log-gas quantum action
$S(x) = -i \sum_{p_1 < p_2} \ln |x_{p_1} - x_{p_2}| + i \sum_{j=1}^n U(x_j)$. -/
noncomputable def dysonLogGasAction {n : ℕ} (U : ℝ → ℝ) (x : Fin n → ℝ) : ℂ :=
  -Complex.I *
    (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      Real.log |x p.1 - x p.2|) +
    Complex.I * ∑ j : Fin n, U (x j)

/-- Function-level definitional equation for `dysonLogGasAction`. -/
theorem dysonLogGasAction_def {n : ℕ} (U : ℝ → ℝ) :
    dysonLogGasAction (n := n) U = fun x ↦ -Complex.I *
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        Real.log |x p.1 - x p.2|) +
      Complex.I * ∑ j : Fin n, U (x j) := by rfl

/-- Pointwise evaluation of `dysonLogGasAction`. -/
@[simp, grind =] theorem dysonLogGasAction_apply {n : ℕ} (U : ℝ → ℝ) (x : Fin n → ℝ) :
    dysonLogGasAction U x = -Complex.I *
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        Real.log |x p.1 - x p.2|) +
      Complex.I * ∑ j : Fin n, U (x j) := by rfl

/-- Literal symmetric double-sum action expression
$i \sum_{i} \sum_{j \ne i} \ln |x_i - x_j| + i \sum_j U(x_j)$. -/
noncomputable def literalTheorem8ActionSymm {n : ℕ} (U : ℝ → ℝ) (x : Fin n → ℝ) : ℂ :=
  Complex.I * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Real.log |x i - x j|) +
    Complex.I * ∑ j : Fin n, U (x j)

/-- Function-level definitional equation for `literalTheorem8ActionSymm`. -/
theorem literalTheorem8ActionSymm_def {n : ℕ} (U : ℝ → ℝ) :
    literalTheorem8ActionSymm (n := n) U = fun x ↦
      Complex.I * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Real.log |x i - x j|) +
        Complex.I * ∑ j : Fin n, U (x j) := by rfl

/-- Pointwise evaluation of `literalTheorem8ActionSymm`. -/
@[simp, grind =] theorem literalTheorem8ActionSymm_apply {n : ℕ} (U : ℝ → ℝ)
    (x : Fin n → ℝ) :
    literalTheorem8ActionSymm U x =
      Complex.I * (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Real.log |x i - x j|) +
        Complex.I * ∑ j : Fin n, U (x j) := by rfl

/-- GUE Vandermonde joint eigenvalue density
$c \bigl(\prod_{i=1}^N e^{-x_i^2}\bigr) \prod_{i < j} |x_i - x_j|^2$. -/
noncomputable def gueVandermondeDensity {N : ℕ} (c : ℝ) (x : Fin N → ℝ) : ℝ :=
  c * (∏ i : Fin N, Real.exp (-(x i ^ 2))) *
    (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2), |x p.1 - x p.2| ^ 2)

/-- Function-level definitional equation for `gueVandermondeDensity`. -/
theorem gueVandermondeDensity_def {N : ℕ} (c : ℝ) :
    gueVandermondeDensity (N := N) c = fun x ↦
      c * (∏ i : Fin N, Real.exp (-(x i ^ 2))) *
        (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
          |x p.1 - x p.2| ^ 2) := by rfl

/-- Pointwise evaluation of `gueVandermondeDensity`. -/
@[simp, grind =] theorem gueVandermondeDensity_apply {N : ℕ} (c : ℝ) (x : Fin N → ℝ) :
    gueVandermondeDensity c x = c * (∏ i : Fin N, Real.exp (-(x i ^ 2))) *
      (∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
        |x p.1 - x p.2| ^ 2) := by rfl

/-- Literal product density expression
$c e^{-X_0^2} \prod_{i=0}^n \prod_{j \ge i} |X_i - X_j|^2$. -/
noncomputable def literalOpiProduct (n : ℕ) (c : ℝ) (X : Fin (n + 1) → ℝ) : ℝ :=
  c * Real.exp (-(X 0 ^ 2)) * ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ici i, |X i - X j| ^ 2

/-- Function-level definitional equation for `literalOpiProduct`. -/
theorem literalOpiProduct_def (n : ℕ) (c : ℝ) :
    literalOpiProduct n c = fun X ↦
      c * Real.exp (-(X 0 ^ 2)) *
        ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ici i, |X i - X j| ^ 2 := by rfl

/-- Pointwise evaluation of `literalOpiProduct`. -/
@[simp, grind =] theorem literalOpiProduct_apply (n : ℕ) (c : ℝ) (X : Fin (n + 1) → ℝ) :
    literalOpiProduct n c X = c * Real.exp (-(X 0 ^ 2)) *
      ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ici i, |X i - X j| ^ 2 := by rfl

/-! ### Bridge to `ProbabilityTheory.gueUnscaledOrderedDensity` -/

private lemma card_filter_lt_fin (N : ℕ) :
    (Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2)).card = N.choose 2 := by
  let s : Finset (Fin N × Fin N) := Finset.univ.filter (fun p ↦ p.1 < p.2)
  let t : Finset (Fin N × Fin N) := Finset.univ.filter (fun p ↦ p.2 < p.1)
  have hdisj : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro p hps hpt
    simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and] at hps hpt
    exact lt_asymm hps hpt
  have hunion : s ∪ t = (Finset.univ : Finset (Fin N)).offDiag := by
    ext p
    simp only [s, t, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag]
    exact ne_iff_lt_or_gt.symm
  have hswap : t.card = s.card := by
    refine Finset.card_bij (fun p _ ↦ p.swap) ?_ ?_ ?_
    · intro p hp
      simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p _ q _ hpq
      exact Prod.swap_injective hpq
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
  have h2 : 2 * s.card = N * (N - 1) := by
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, hswap] at hcard
    have hmul : N * N - N = N * (N - 1) := by
      cases N with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  rw [Nat.choose_two_right, ← h2, Nat.mul_div_cancel_left _ zero_lt_two]

/-- Bridge linking `gueVandermondeDensity` to `ProbabilityTheory.gueUnscaledOrderedDensity`
under the Hermite rescaling $\lambda_i = \sqrt{2}\, x_i$. -/
theorem gueVandermondeDensity_eq_gueUnscaledOrderedDensity {N : ℕ} (c : ℝ)
    (x : Fin N → ℝ) :
    gueVandermondeDensity c x =
      c * (ProbabilityTheory.gueUnscaledNormConst N * (2 : ℝ) ^ (N.choose 2))⁻¹ *
        ProbabilityTheory.gueUnscaledOrderedDensity N (fun i ↦ Real.sqrt 2 * x i) := by
  have hgue : ProbabilityTheory.gueUnscaledOrderedDensity N (fun i ↦ Real.sqrt 2 * x i) =
      ProbabilityTheory.gueUnscaledNormConst N * (2 : ℝ) ^ (N.choose 2) *
        ((∏ i : Fin N, Real.exp (-(x i ^ 2))) *
          ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
            |x p.1 - x p.2| ^ 2) := by
    rw [ProbabilityTheory.gueUnscaledOrderedDensity_eq_prod_lt,
      ← ProbabilityTheory.gueUnscaledNormConst_def N]
    have hexp : Real.exp (-(∑ i : Fin N, (Real.sqrt 2 * x i) ^ 2) / 2) =
        ∏ i : Fin N, Real.exp (-(x i ^ 2)) := by
      rw [← Real.exp_sum]
      congr 1
      have hterm : ∑ i : Fin N, (Real.sqrt 2 * x i) ^ 2 = 2 * ∑ i : Fin N, x i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [hterm, Finset.sum_neg_distrib]
      ring
    have hvdm :
        ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
            (Real.sqrt 2 * x p.1 - Real.sqrt 2 * x p.2) ^ 2 =
          (2 : ℝ) ^ (N.choose 2) *
            ∏ p ∈ Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 < p.2),
              |x p.1 - x p.2| ^ 2 := by
      have hfac : ∀ p : Fin N × Fin N,
          (Real.sqrt 2 * x p.1 - Real.sqrt 2 * x p.2) ^ 2 = 2 * |x p.1 - x p.2| ^ 2 := by
        intro p
        rw [← mul_sub, mul_pow, Real.sq_sqrt (by positivity), sq_abs]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, card_filter_lt_fin]
    rw [hexp, hvdm]
    ring
  have hnorm_ne : ProbabilityTheory.gueUnscaledNormConst N ≠ 0 :=
    (ProbabilityTheory.gueUnscaledNormConst_pos N).ne'
  have hpow_ne : (2 : ℝ) ^ (N.choose 2) ≠ 0 := by positivity
  rw [gueVandermondeDensity_apply, hgue]
  field_simp

/-- Exact equality between the Hermite-rescaled `ProbabilityTheory.gueUnscaledOrderedDensity`
and `gueVandermondeDensity` at the canonical normalization constant. -/
theorem gueUnscaledOrderedDensity_sqrt_two_mul_eq_gueVandermondeDensity (N : ℕ)
    (x : Fin N → ℝ) :
    ProbabilityTheory.gueUnscaledOrderedDensity N (fun i ↦ Real.sqrt 2 * x i) =
      gueVandermondeDensity
        (ProbabilityTheory.gueUnscaledNormConst N * (2 : ℝ) ^ (N.choose 2)) x := by
  rw [gueVandermondeDensity_eq_gueUnscaledOrderedDensity]
  have hnorm_ne : ProbabilityTheory.gueUnscaledNormConst N ≠ 0 :=
    (ProbabilityTheory.gueUnscaledNormConst_pos N).ne'
  have hpow_ne : (2 : ℝ) ^ (N.choose 2) ≠ 0 := by positivity
  field_simp

end ActionAndGueDensity

end Papers.arxiv_2107_06494
