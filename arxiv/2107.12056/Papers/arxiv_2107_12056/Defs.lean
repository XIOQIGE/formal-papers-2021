module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Guo, Mahir Hadžić, Juhi Jang, Matthew
   Schrecker, "Gravitational Collapse for Polytropic Gaseous Stars: Self-Similar Solutions",
   arXiv:2107.12056v1, https://arxiv.org/abs/2107.12056v1, DOI:
   https://doi.org/10.1007/s00205-022-01827-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Self-Similar Euler-Poisson System, Explicit Solutions, and Sonic Pairs

This module defines the fundamental self-similar Euler-Poisson system for polytropic gaseous stars
with adiabatic index $\gamma \in (1, 4/3)$, establishes the explicit Friedman and far-field
solutions together with their sonic points, and proves the structural bijection between sonic
parameters $y_* \in [y_f(\gamma), y_F(\gamma)]$ and sonic relative velocities
$\omega_0 \in [(4 - 3\gamma)/3, 2 - \gamma]$.

## Main declarations

- `epG`, `epH`, `selfSimilarVelocity`,
  `epRhoClearedRHS`, `epOmegaClearedRHS`, `epRhoRHS`,
  `epOmegaRHS`: core self-similar Euler-Poisson quantities.
- `IsSonicPoint`, `IsSubsonicOn`, `IsSupersonicOn`,
  `IsClearedEulerPoissonSolOn`, `IsEulerPoissonSolOn`,
  `IsYahilSol`: sonic regime and solution predicates.
- `friedmanRho`, `friedmanOmega`, `friedmanSonicPoint`,
  `farFieldKappa`, `farFieldRho`, `farFieldOmega`,
  `farFieldSonicPoint`: explicit Friedman and far-field solutions, sonic points,
  and strict ordering `0 < farFieldSonicPoint γ < friedmanSonicPoint γ`.
- `sonicDensityOfOmega`, `sonicDensityFromG`,
  `sonicDensityMinOmega`, `sonicPointSqOfOmega`,
  `sonicPointOfOmega`: the sonic level-set curve $f_1(\omega)$ solving
  $h(f_1(\omega), \omega) = 0$ and the induced sonic point $y_*(\omega)$.
- `sonicDensityOfOmega_strictConvexOn`,
  `sonicPointOfOmega_strictAntiOn`, `sonicPointOrderIso`,
  `sonicOmega0`, `sonicRho0`, `existsUnique_sonicPair`,
  `sonicOmega0_strictAntiOn`, `sonicOmega0_continuousOn`:
  strict convexity and monotonicity of $f_1$, strict anti-monotonicity and continuity of
  $y_*(\omega)$ and its inverse $\omega_0(y_*)$, and unique sonic pairs
  $(\rho_0(y_*), \omega_0(y_*))$ parameterized by $y_* \in [y_f(\gamma), y_F(\gamma)]$.

## Source correspondence

Corresponds to `arXiv:2107.12056v1`:
- Section 1 (Definition 1.2, Theorem 1.3): system quantities, solution
  predicates, explicit Friedman/far-field solutions, and sonic point bounds.
- Section 2.1 (Lemma 2.1, Lemma 2.2):
  `sonicDensityOfOmega`, `sonicDensityFromG`, `sonicDensityMinOmega`, `sonicPointSqOfOmega`,
  `sonicPointOfOmega`, `sonicPointOrderIso`, `sonicOmega0`, `sonicRho0`, and
  existence/uniqueness of sonic pairs.
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology

namespace Papers.arxiv_2107_12056

/-! ### 1. Fundamental System Quantities and Solution Predicates -/

section SystemQuantities

/-- Sonic denominator $G(y, \rho, \omega) = \gamma \rho^{\gamma - 1} - y^2 \omega^2$ of the
self-similar Euler-Poisson system. -/
def epG (γ y ρ ω : ℝ) : ℝ := γ * ρ ^ (γ - 1) - y ^ 2 * ω ^ 2

theorem epG_def (γ y ρ ω : ℝ) : epG γ y ρ ω = γ * ρ ^ (γ - 1) - y ^ 2 * ω ^ 2 := rfl

/-- Auxiliary nonlinear coupling function
$h(\rho, \omega) = 2\omega^2 + (\gamma - 1)\omega + (\gamma - 1)(2 - \gamma) -
\frac{4\pi}{4 - 3\gamma} \rho \omega$. -/
def epH (γ ρ ω : ℝ) : ℝ :=
  2 * ω ^ 2 + (γ - 1) * ω + (γ - 1) * (2 - γ) - 4 * π / (4 - 3 * γ) * ρ * ω

theorem epH_def (γ ρ ω : ℝ) :
    epH γ ρ ω = 2 * ω ^ 2 + (γ - 1) * ω + (γ - 1) * (2 - γ) - 4 * π / (4 - 3 * γ) * ρ * ω :=
  rfl

/-- Self-similar radial velocity $u(y) = y (\omega - (2 - \gamma))$. -/
def selfSimilarVelocity (γ y ω : ℝ) : ℝ := y * (ω - (2 - γ))

theorem selfSimilarVelocity_def (γ y ω : ℝ) :
    selfSimilarVelocity γ y ω = y * (ω - (2 - γ)) := rfl

@[simp, grind =]
theorem epG_zero_y (γ ρ ω : ℝ) : epG γ 0 ρ ω = γ * ρ ^ (γ - 1) := by
  simp [epG_def]

@[simp, grind =]
theorem epH_zero_omega (γ ρ : ℝ) : epH γ ρ 0 = (γ - 1) * (2 - γ) := by
  simp [epH_def]

@[simp, grind =]
theorem selfSimilarVelocity_zero (γ ω : ℝ) : selfSimilarVelocity γ 0 ω = 0 := by
  simp [selfSimilarVelocity_def]

@[simp, grind =]
theorem selfSimilarVelocity_farField (γ y : ℝ) : selfSimilarVelocity γ y (2 - γ) = 0 := by
  simp [selfSimilarVelocity_def]

/-- Cleared-denominator right-hand side for $G \rho'$: $y \rho h(\rho, \omega)$. -/
def epRhoClearedRHS (γ y ρ ω : ℝ) : ℝ := y * ρ * epH γ ρ ω

theorem epRhoClearedRHS_def (γ y ρ ω : ℝ) :
    epRhoClearedRHS γ y ρ ω = y * ρ * epH γ ρ ω := rfl

/-- Cleared-denominator right-hand side for $y G \omega'$:
$(4 - 3\gamma - 3\omega) G(y, \rho, \omega) - y^2 \omega h(\rho, \omega)$. -/
def epOmegaClearedRHS (γ y ρ ω : ℝ) : ℝ :=
  (4 - 3 * γ - 3 * ω) * epG γ y ρ ω - y ^ 2 * ω * epH γ ρ ω

theorem epOmegaClearedRHS_def (γ y ρ ω : ℝ) :
    epOmegaClearedRHS γ y ρ ω =
      (4 - 3 * γ - 3 * ω) * epG γ y ρ ω - y ^ 2 * ω * epH γ ρ ω := rfl

/-- Quotient right-hand side for $\rho'$ away from sonic points:
$\frac{y \rho h(\rho, \omega)}{G(y, \rho, \omega)}$. -/
def epRhoRHS (γ y ρ ω : ℝ) : ℝ := y * ρ * epH γ ρ ω / epG γ y ρ ω

theorem epRhoRHS_def (γ y ρ ω : ℝ) :
    epRhoRHS γ y ρ ω = y * ρ * epH γ ρ ω / epG γ y ρ ω := rfl

/-- Quotient right-hand side for $\omega'$ away from sonic points and the origin:
$\frac{4 - 3\gamma - 3\omega}{y} - \frac{y \omega h(\rho, \omega)}{G(y, \rho, \omega)}$. -/
def epOmegaRHS (γ y ρ ω : ℝ) : ℝ :=
  (4 - 3 * γ - 3 * ω) / y - y * ω * epH γ ρ ω / epG γ y ρ ω

theorem epOmegaRHS_def (γ y ρ ω : ℝ) :
    epOmegaRHS γ y ρ ω = (4 - 3 * γ - 3 * ω) / y - y * ω * epH γ ρ ω / epG γ y ρ ω := rfl

@[simp, grind =]
theorem epRhoClearedRHS_zero_y (γ ρ ω : ℝ) : epRhoClearedRHS γ 0 ρ ω = 0 := by
  simp [epRhoClearedRHS_def]

@[simp, grind =]
theorem epRhoRHS_zero_y (γ ρ ω : ℝ) : epRhoRHS γ 0 ρ ω = 0 := by
  simp [epRhoRHS_def]

/-- Algebraic identity relating the cleared-denominator right-hand side to the quotient form. -/
theorem epRhoClearedRHS_eq_epG_mul_epRhoRHS {γ y ρ ω : ℝ} (hG : epG γ y ρ ω ≠ 0) :
    epRhoClearedRHS γ y ρ ω = epG γ y ρ ω * epRhoRHS γ y ρ ω := by
  rw [epRhoClearedRHS_def, epRhoRHS_def, mul_div_cancel₀ _ hG]

/-- Algebraic identity relating the cleared-denominator $\omega$-RHS to the quotient form. -/
theorem epOmegaClearedRHS_eq_mul_epOmegaRHS {γ y ρ ω : ℝ} (hy : y ≠ 0) (hG : epG γ y ρ ω ≠ 0) :
    epOmegaClearedRHS γ y ρ ω = y * epG γ y ρ ω * epOmegaRHS γ y ρ ω := by
  rw [epOmegaClearedRHS_def, epOmegaRHS_def]
  field_simp [hy, hG]

/-- A point $y$ is a sonic point of $(\rho, \omega)$ if $G(y, \rho(y), \omega(y)) = 0$. -/
def IsSonicPoint (γ y : ℝ) (ρ ω : ℝ → ℝ) : Prop :=
  epG γ y (ρ y) (ω y) = 0

@[simp, grind =]
theorem isSonicPoint_iff {γ y : ℝ} {ρ ω : ℝ → ℝ} :
    IsSonicPoint γ y ρ ω ↔ epG γ y (ρ y) (ω y) = 0 := Iff.rfl

/-- A flow $(\rho, \omega)$ is strictly subsonic on $S$ if $G(y, \rho(y), \omega(y)) > 0$ for all
$y \in S$. -/
def IsSubsonicOn (γ : ℝ) (S : Set ℝ) (ρ ω : ℝ → ℝ) : Prop :=
  ∀ y ∈ S, 0 < epG γ y (ρ y) (ω y)

@[simp, grind =]
theorem isSubsonicOn_iff {γ : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ} :
    IsSubsonicOn γ S ρ ω ↔ ∀ y ∈ S, 0 < epG γ y (ρ y) (ω y) := Iff.rfl

/-- A flow $(\rho, \omega)$ is strictly supersonic on $S$ if $G(y, \rho(y), \omega(y)) < 0$ for
all $y \in S$. -/
def IsSupersonicOn (γ : ℝ) (S : Set ℝ) (ρ ω : ℝ → ℝ) : Prop :=
  ∀ y ∈ S, epG γ y (ρ y) (ω y) < 0

@[simp, grind =]
theorem isSupersonicOn_iff {γ : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ} :
    IsSupersonicOn γ S ρ ω ↔ ∀ y ∈ S, epG γ y (ρ y) (ω y) < 0 := Iff.rfl

/-- Predicate for a $C^1$ solution of the cleared-denominator self-similar Euler-Poisson system on
$S \subseteq \mathbb{R}$ (valid across sonic points and $y = 0$). -/
def IsClearedEulerPoissonSolOn (γ : ℝ) (S : Set ℝ) (ρ ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 ρ S ∧ ContDiffOn ℝ 1 ω S ∧
    ∀ y ∈ S, 0 < ρ y ∧ ∃ dρ dω : ℝ,
      HasDerivWithinAt ρ dρ S y ∧ HasDerivWithinAt ω dω S y ∧
      epG γ y (ρ y) (ω y) * dρ = epRhoClearedRHS γ y (ρ y) (ω y) ∧
      y * epG γ y (ρ y) (ω y) * dω = epOmegaClearedRHS γ y (ρ y) (ω y)

theorem isClearedEulerPoissonSolOn_def {γ : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ} :
    IsClearedEulerPoissonSolOn γ S ρ ω ↔
      ContDiffOn ℝ 1 ρ S ∧ ContDiffOn ℝ 1 ω S ∧
        ∀ y ∈ S, 0 < ρ y ∧ ∃ dρ dω : ℝ,
          HasDerivWithinAt ρ dρ S y ∧ HasDerivWithinAt ω dω S y ∧
          epG γ y (ρ y) (ω y) * dρ = epRhoClearedRHS γ y (ρ y) (ω y) ∧
          y * epG γ y (ρ y) (ω y) * dω = epOmegaClearedRHS γ y (ρ y) (ω y) := Iff.rfl

/-- Predicate for a $C^1$ solution of the non-sonic self-similar Euler-Poisson ODE system on
$S \subseteq (0, \infty)$. -/
def IsEulerPoissonSolOn (γ : ℝ) (S : Set ℝ) (ρ ω : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 ρ S ∧ ContDiffOn ℝ 1 ω S ∧
    ∀ y ∈ S, y ≠ 0 ∧ 0 < ρ y ∧ epG γ y (ρ y) (ω y) ≠ 0 ∧
      HasDerivWithinAt ρ (epRhoRHS γ y (ρ y) (ω y)) S y ∧
      HasDerivWithinAt ω (epOmegaRHS γ y (ρ y) (ω y)) S y

theorem isEulerPoissonSolOn_def {γ : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ} :
    IsEulerPoissonSolOn γ S ρ ω ↔
      ContDiffOn ℝ 1 ρ S ∧ ContDiffOn ℝ 1 ω S ∧
        ∀ y ∈ S, y ≠ 0 ∧ 0 < ρ y ∧ epG γ y (ρ y) (ω y) ≠ 0 ∧
          HasDerivWithinAt ρ (epRhoRHS γ y (ρ y) (ω y)) S y ∧
          HasDerivWithinAt ω (epOmegaRHS γ y (ρ y) (ω y)) S y := Iff.rfl

/-- Any non-sonic solution of the Euler-Poisson ODE system satisfies the cleared-denominator
system on $S$. -/
theorem IsEulerPoissonSolOn.to_cleared {γ : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (h : IsEulerPoissonSolOn γ S ρ ω) : IsClearedEulerPoissonSolOn γ S ρ ω := by
  rcases h with ⟨hCρ, hCω, hpt⟩
  refine ⟨hCρ, hCω, fun y hy ↦ ?_⟩
  rcases hpt y hy with ⟨hy0, hρpos, hG0, hdρ, hdω⟩
  refine ⟨hρpos, epRhoRHS γ y (ρ y) (ω y), epOmegaRHS γ y (ρ y) (ω y), hdρ, hdω, ?_, ?_⟩
  · exact (epRhoClearedRHS_eq_epG_mul_epRhoRHS hG0).symm
  · exact (epOmegaClearedRHS_eq_mul_epOmegaRHS hy0 hG0).symm

/-- Conversely, a cleared-denominator solution on $S$ that avoids $y = 0$ and sonic points solves
the quotient Euler-Poisson ODE system. -/
theorem IsClearedEulerPoissonSolOn.to_nonSonic {γ : ℝ} {S : Set ℝ} {ρ ω : ℝ → ℝ}
    (h : IsClearedEulerPoissonSolOn γ S ρ ω)
    (hy0 : ∀ y ∈ S, y ≠ 0) (hG0 : ∀ y ∈ S, epG γ y (ρ y) (ω y) ≠ 0) :
    IsEulerPoissonSolOn γ S ρ ω := by
  rcases h with ⟨hCρ, hCω, hpt⟩
  refine ⟨hCρ, hCω, fun y hy ↦ ?_⟩
  rcases hpt y hy with ⟨hρpos, dρ, dω, hdρ, hdω, hEq1, hEq2⟩
  have hy' := hy0 y hy
  have hG' := hG0 y hy
  have hdρEq : dρ = epRhoRHS γ y (ρ y) (ω y) := by
    rw [epRhoRHS_def, ← epRhoClearedRHS_def, ← hEq1, mul_div_cancel_left₀ _ hG']
  have hdωEq : dω = epOmegaRHS γ y (ρ y) (ω y) := by
    have hmul : y * epG γ y (ρ y) (ω y) ≠ 0 := mul_ne_zero hy' hG'
    calc
      dω = y * epG γ y (ρ y) (ω y) * dω / (y * epG γ y (ρ y) (ω y)) :=
        (mul_div_cancel_left₀ _ hmul).symm
      _ = epOmegaClearedRHS γ y (ρ y) (ω y) / (y * epG γ y (ρ y) (ω y)) := by rw [hEq2]
      _ = epOmegaRHS γ y (ρ y) (ω y) := by
        rw [epOmegaClearedRHS_eq_mul_epOmegaRHS hy' hG', mul_div_cancel_left₀ _ hmul]
  exact ⟨hy', hρpos, hG', hdρEq ▸ hdρ, hdωEq ▸ hdω⟩

/-- Restriction of `IsClearedEulerPoissonSolOn` to a subset $T \subseteq S$. -/
theorem IsClearedEulerPoissonSolOn.mono {γ : ℝ} {S T : Set ℝ} {ρ ω : ℝ → ℝ}
    (h : IsClearedEulerPoissonSolOn γ S ρ ω) (hTS : T ⊆ S) :
    IsClearedEulerPoissonSolOn γ T ρ ω := by
  rcases h with ⟨hCρ, hCω, hpt⟩
  refine ⟨hCρ.mono hTS, hCω.mono hTS, fun y hy ↦ ?_⟩
  rcases hpt y (hTS hy) with ⟨hρ, dρ, dω, hdρ, hdω, h1, h2⟩
  exact ⟨hρ, dρ, dω, hdρ.mono hTS, hdω.mono hTS, h1, h2⟩

/-- Predicate for a Yahil-type solution on a subset $I \subseteq [0, \infty)$:
$(\rho, \omega)$ is $C^1$ on $I$, solves the self-similar Euler-Poisson system in the cleared
sense on $I$, has a unique sonic point $y_* \in I$ with $0 < y_*$, satisfies $\rho(y) > 0$ on
$I$, and has strictly negative self-similar velocity $u(y) < 0$ on $I \setminus \{0\}$. -/
def IsYahilSol (γ : ℝ) (I : Set ℝ) (ρ ω : ℝ → ℝ) : Prop :=
  IsClearedEulerPoissonSolOn γ I ρ ω ∧
    (∃! y_star, y_star ∈ I ∧ 0 < y_star ∧ IsSonicPoint γ y_star ρ ω) ∧
    (∀ y ∈ I, 0 < ρ y) ∧
    (∀ y ∈ I, y ≠ 0 → selfSimilarVelocity γ y (ω y) < 0)

theorem isYahilSol_def {γ : ℝ} {I : Set ℝ} {ρ ω : ℝ → ℝ} :
    IsYahilSol γ I ρ ω ↔
      IsClearedEulerPoissonSolOn γ I ρ ω ∧
        (∃! y_star, y_star ∈ I ∧ 0 < y_star ∧ IsSonicPoint γ y_star ρ ω) ∧
        (∀ y ∈ I, 0 < ρ y) ∧
        (∀ y ∈ I, y ≠ 0 → selfSimilarVelocity γ y (ω y) < 0) := Iff.rfl

end SystemQuantities

/-! ### 2. Explicit Friedman and Far-Field Solutions -/

section ExplicitSolutions

/-- Constant density of the Friedman homogeneous collapse solution: $\rho_F = \frac{1}{6\pi}$. -/
def friedmanRho : ℝ := 1 / (6 * π)

theorem friedmanRho_def : friedmanRho = 1 / (6 * π) := rfl

/-- Constant relative velocity of the Friedman solution: $\omega_F = \frac{4 - 3\gamma}{3}$. -/
def friedmanOmega (γ : ℝ) : ℝ := (4 - 3 * γ) / 3

theorem friedmanOmega_def (γ : ℝ) : friedmanOmega γ = (4 - 3 * γ) / 3 := rfl

/-- Sonic point of the Friedman solution:
$y_F(\gamma) = \frac{3}{4 - 3\gamma} \sqrt{\gamma (6\pi)^{1 - \gamma}}$. -/
def friedmanSonicPoint (γ : ℝ) : ℝ :=
  3 / (4 - 3 * γ) * Real.sqrt (γ / (6 * π) ^ (γ - 1))

theorem friedmanSonicPoint_def (γ : ℝ) :
    friedmanSonicPoint γ = 3 / (4 - 3 * γ) * Real.sqrt (γ / (6 * π) ^ (γ - 1)) := rfl

/-- Prefactor
$k(\gamma) = \left(\frac{\gamma (4 - 3\gamma)}{2\pi (2 - \gamma)^2}\right)^{1 / (2 - \gamma)}$
of the explicit far-field density solution. -/
def farFieldKappa (γ : ℝ) : ℝ :=
  (γ * (4 - 3 * γ) / (2 * π * (2 - γ) ^ 2)) ^ (1 / (2 - γ))

theorem farFieldKappa_def (γ : ℝ) :
    farFieldKappa γ = (γ * (4 - 3 * γ) / (2 * π * (2 - γ) ^ 2)) ^ (1 / (2 - γ)) := rfl

/-- Density profile of the explicit far-field solution:
$\rho_f(y) = k(\gamma) y^{-2 / (2 - \gamma)}$. -/
def farFieldRho (γ y : ℝ) : ℝ := farFieldKappa γ * y ^ (-2 / (2 - γ))

theorem farFieldRho_def (γ y : ℝ) :
    farFieldRho γ y = farFieldKappa γ * y ^ (-2 / (2 - γ)) := rfl

/-- Relative velocity of the explicit far-field solution: $\omega_f = 2 - \gamma$. -/
def farFieldOmega (γ : ℝ) : ℝ := 2 - γ

theorem farFieldOmega_def (γ : ℝ) : farFieldOmega γ = 2 - γ := rfl

/-- Sonic point of the far-field solution:
$y_f(\gamma) = \frac{\sqrt{\gamma}}{2 - \gamma}
\left(\frac{4 - 3\gamma}{2\pi}\right)^{(\gamma - 1)/2}$. -/
def farFieldSonicPoint (γ : ℝ) : ℝ :=
  Real.sqrt γ / (2 - γ) * ((4 - 3 * γ) / (2 * π)) ^ ((γ - 1) / 2)

theorem farFieldSonicPoint_def (γ : ℝ) :
    farFieldSonicPoint γ =
      Real.sqrt γ / (2 - γ) * ((4 - 3 * γ) / (2 * π)) ^ ((γ - 1) / 2) := rfl

theorem friedmanRho_pos : 0 < friedmanRho := by
  rw [friedmanRho_def]
  exact div_pos one_pos (mul_pos (by norm_num) Real.pi_pos)

theorem friedmanOmega_pos {γ : ℝ} (hγ : γ < 4 / 3) : 0 < friedmanOmega γ := by
  rw [friedmanOmega_def]
  linarith

theorem friedmanOmega_lt_farFieldOmega (γ : ℝ) :
    friedmanOmega γ < farFieldOmega γ := by
  rw [friedmanOmega_def, farFieldOmega_def]
  linarith

theorem farFieldOmega_pos {γ : ℝ} (hγ : γ < 2) : 0 < farFieldOmega γ := by
  rw [farFieldOmega_def]
  exact sub_pos.mpr hγ

theorem farFieldKappa_pos {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    0 < farFieldKappa γ := by
  rw [farFieldKappa_def]
  have hnum : 0 < γ * (4 - 3 * γ) := mul_pos (by linarith) (by linarith)
  have h2g : 0 < 2 - γ := by linarith
  have hden : 0 < 2 * π * (2 - γ) ^ 2 := by positivity
  exact Real.rpow_pos_of_pos (div_pos hnum hden) _

theorem farFieldRho_pos {γ y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hy : 0 < y) :
    0 < farFieldRho γ y := by
  rw [farFieldRho_def]
  exact mul_pos (farFieldKappa_pos hγ1 hγ2) (Real.rpow_pos_of_pos hy _)

theorem friedmanSonicPoint_pos {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    0 < friedmanSonicPoint γ := by
  rw [friedmanSonicPoint_def]
  have h1 : 0 < 3 / (4 - 3 * γ) := div_pos (by norm_num) (by linarith)
  have h2 : 0 < γ / (6 * π) ^ (γ - 1) :=
    div_pos (by linarith) (Real.rpow_pos_of_pos (by positivity) _)
  exact mul_pos h1 (Real.sqrt_pos.mpr h2)

theorem farFieldSonicPoint_pos {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    0 < farFieldSonicPoint γ := by
  rw [farFieldSonicPoint_def]
  have h1 : 0 < Real.sqrt γ / (2 - γ) := div_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith)
  have h2 : 0 < ((4 - 3 * γ) / (2 * π)) ^ ((γ - 1) / 2) :=
    Real.rpow_pos_of_pos (div_pos (by linarith) (by positivity)) _
  exact mul_pos h1 h2

/-- $h(\rho_F, \omega_F) = 0$ for all $\gamma \ne 4 / 3$. -/
@[simp, grind =]
theorem epH_friedman {γ : ℝ} (hγ : γ ≠ 4 / 3) :
    epH γ friedmanRho (friedmanOmega γ) = 0 := by
  rw [epH_def, friedmanRho_def, friedmanOmega_def]
  have h43 : 4 - 3 * γ ≠ 0 := by intro h; apply hγ; linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hcancel : 4 * π / (4 - 3 * γ) * (1 / (6 * π)) * ((4 - 3 * γ) / 3) = 2 / 9 := by
    field_simp [h43, hpi]
    ring
  rw [hcancel]
  ring

/-- The Friedman solution satisfies the cleared-denominator self-similar Euler-Poisson system on
all of $\mathbb{R}$. -/
theorem isClearedEulerPoissonSolOn_friedman {γ : ℝ} (hγ : γ ≠ 4 / 3) :
    IsClearedEulerPoissonSolOn γ Set.univ (fun _ ↦ friedmanRho) (fun _ ↦ friedmanOmega γ) := by
  refine ⟨contDiffOn_const (𝕜 := ℝ), contDiffOn_const (𝕜 := ℝ), fun y _ ↦ ?_⟩
  refine ⟨friedmanRho_pos, 0, 0, hasDerivWithinAt_const y Set.univ friedmanRho,
    hasDerivWithinAt_const y Set.univ (friedmanOmega γ), ?_, ?_⟩
  · rw [mul_zero, epRhoClearedRHS_def, epH_friedman hγ, mul_zero]
  · rw [mul_zero, epOmegaClearedRHS_def, epH_friedman hγ, mul_zero, sub_zero,
      friedmanOmega_def]
    ring

/-- The Friedman sonic point $y_F(\gamma)$ is indeed a sonic point of $(\rho_F, \omega_F)$. -/
theorem isSonicPoint_friedman {γ : ℝ} (hγ1 : 0 < γ) (hγ2 : γ < 4 / 3) :
    IsSonicPoint γ (friedmanSonicPoint γ) (fun _ ↦ friedmanRho) (fun _ ↦ friedmanOmega γ) := by
  rw [isSonicPoint_iff, epG_def, friedmanSonicPoint_def, friedmanRho_def, friedmanOmega_def]
  have h43 : 4 - 3 * γ ≠ 0 := by linarith
  have h6pi : 0 < 6 * π := by positivity
  have hsqrt : (Real.sqrt (γ / (6 * π) ^ (γ - 1))) ^ 2 = γ / (6 * π) ^ (γ - 1) :=
    Real.sq_sqrt (div_nonneg hγ1.le (Real.rpow_nonneg h6pi.le _))
  have hrpow : (1 / (6 * π)) ^ (γ - 1) = ((6 * π) ^ (γ - 1))⁻¹ := by
    rw [one_div, Real.inv_rpow h6pi.le]
  rw [mul_pow, hsqrt, hrpow]
  have hpowne : (6 * π) ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos h6pi _).ne'
  rw [sub_eq_zero]
  field_simp [h43, hpowne]
  have h1 : (4 - 3 * γ) / (4 - 3 * γ) = 1 := div_self h43
  ring_nf
  calc
    (1 : ℝ) = (4 - 3 * γ) / (4 - 3 * γ) := h1.symm
    _ = -(γ * (4 - γ * 3)⁻¹ * 3) + (4 - γ * 3)⁻¹ * 4 := by ring

/-- The far-field density at its sonic point equals $(4 - 3\gamma) / (2\pi)$. -/
theorem farFieldRho_at_sonic {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    farFieldRho γ (farFieldSonicPoint γ) = (4 - 3 * γ) / (2 * π) := by
  have h2g : 0 < 2 - γ := by linarith
  have h43 : 0 < 4 - 3 * γ := by linarith
  have hγpos : 0 < γ := by linarith
  have h2pi : 0 < 2 * π := by positivity
  have hA : 0 < γ * (4 - 3 * γ) / (2 * π * (2 - γ) ^ 2) := by positivity
  have hB : 0 < (4 - 3 * γ) / (2 * π) := div_pos h43 h2pi
  have hyf : 0 < farFieldSonicPoint γ := farFieldSonicPoint_pos hγ1 hγ2
  have hsq : farFieldSonicPoint γ ^ 2 =
      γ / (2 - γ) ^ 2 * ((4 - 3 * γ) / (2 * π)) ^ (γ - 1) := by
    rw [farFieldSonicPoint_def, mul_pow, div_pow, Real.sq_sqrt hγpos.le,
      ← Real.rpow_natCast (((4 - 3 * γ) / (2 * π)) ^ ((γ - 1) / 2)) 2,
      ← Real.rpow_mul hB.le]
    ring_nf
  rw [farFieldRho_def, farFieldKappa_def]
  have hy_pow : farFieldSonicPoint γ ^ (-2 / (2 - γ)) =
      (farFieldSonicPoint γ ^ 2) ^ (-1 / (2 - γ)) := by
    rw [← Real.rpow_natCast (farFieldSonicPoint γ) 2, ← Real.rpow_mul hyf.le]
    ring_nf
  rw [hy_pow, hsq, Real.mul_rpow (div_nonneg hγpos.le (sq_nonneg _)) (Real.rpow_nonneg hB.le _)]
  have hinv : (γ / (2 - γ) ^ 2) ^ (-1 / (2 - γ)) = ((2 - γ) ^ 2 / γ) ^ (1 / (2 - γ)) := by
    rw [show (-1 / (2 - γ)) = -(1 / (2 - γ)) by ring, Real.rpow_neg (by positivity),
      ← Real.inv_rpow (by positivity), inv_div]
  rw [hinv, ← Real.rpow_mul hB.le, ← mul_assoc, ← Real.mul_rpow hA.le (by positivity)]
  have hprod : γ * (4 - 3 * γ) / (2 * π * (2 - γ) ^ 2) * ((2 - γ) ^ 2 / γ) =
      (4 - 3 * γ) / (2 * π) := by
    field_simp [hγpos.ne', h2g.ne']
  rw [hprod, ← Real.rpow_add hB]
  have hexp : 1 / (2 - γ) + (γ - 1) * (-1 / (2 - γ)) = 1 := by
    field_simp [h2g.ne']
    ring
  rw [hexp, Real.rpow_one]

/-- The far-field density satisfies $h(\rho_f(y_f), \omega_f) = 0$ at $y_f(\gamma)$. -/
theorem epH_farField_at_sonic {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    epH γ (farFieldRho γ (farFieldSonicPoint γ)) (farFieldOmega γ) = 0 := by
  have h43 : 0 < 4 - 3 * γ := by linarith
  rw [farFieldRho_at_sonic hγ1 hγ2, epH_def, farFieldOmega_def]
  have hcancel : 4 * π / (4 - 3 * γ) * ((4 - 3 * γ) / (2 * π)) * (2 - γ) = 2 * (2 - γ) := by
    field_simp [h43.ne', Real.pi_ne_zero]
    ring
  rw [hcancel]
  ring

/-- The far-field sonic point $y_f(\gamma)$ is indeed a sonic point of $(\rho_f, \omega_f)$. -/
theorem isSonicPoint_farField {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    IsSonicPoint γ (farFieldSonicPoint γ) (farFieldRho γ) (fun _ ↦ farFieldOmega γ) := by
  have h2g : 0 < 2 - γ := by linarith
  have h43 : 0 < 4 - 3 * γ := by linarith
  have hγpos : 0 < γ := by linarith
  have h2pi : 0 < 2 * π := by positivity
  have hB : 0 < (4 - 3 * γ) / (2 * π) := div_pos h43 h2pi
  have hsq : farFieldSonicPoint γ ^ 2 =
      γ / (2 - γ) ^ 2 * ((4 - 3 * γ) / (2 * π)) ^ (γ - 1) := by
    rw [farFieldSonicPoint_def, mul_pow, div_pow, Real.sq_sqrt hγpos.le,
      ← Real.rpow_natCast (((4 - 3 * γ) / (2 * π)) ^ ((γ - 1) / 2)) 2,
      ← Real.rpow_mul hB.le]
    ring_nf
  rw [isSonicPoint_iff, epG_def, farFieldRho_at_sonic hγ1 hγ2, farFieldOmega_def, hsq]
  field_simp [h2g.ne']
  ring

/-- Exact proportionality between $G$ and $h$ along the explicit far-field solution on
$(0, \infty)$: $-\frac{2}{2 - \gamma} G(y, \rho_f(y), \omega_f) = y^2 h(\rho_f(y), \omega_f)$. -/
theorem farField_G_mul_neg_two_div {γ y : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hy : 0 < y) :
    (-2 / (2 - γ)) * epG γ y (farFieldRho γ y) (farFieldOmega γ) =
      y ^ 2 * epH γ (farFieldRho γ y) (farFieldOmega γ) := by
  have h2g : 0 < 2 - γ := by linarith
  have h43 : 0 < 4 - 3 * γ := by linarith
  have hγpos : 0 < γ := by linarith
  have hA : 0 < γ * (4 - 3 * γ) / (2 * π * (2 - γ) ^ 2) := by positivity
  have hkpos : 0 < farFieldKappa γ := farFieldKappa_pos hγ1 hγ2
  have hkpow : farFieldKappa γ ^ (2 - γ) = γ * (4 - 3 * γ) / (2 * π * (2 - γ) ^ 2) := by
    rw [farFieldKappa_def, ← Real.rpow_mul hA.le, one_div_mul_cancel h2g.ne', Real.rpow_one]
  have hcoef : -2 / (2 - γ) * (γ * farFieldKappa γ ^ (γ - 1)) =
      -(4 * π / (4 - 3 * γ) * farFieldKappa γ * (2 - γ)) := by
    have hk_split : farFieldKappa γ ^ (γ - 1) = farFieldKappa γ / farFieldKappa γ ^ (2 - γ) := by
      have hexp : γ - 1 = 1 - (2 - γ) := by ring
      rw [hexp, Real.rpow_sub hkpos, Real.rpow_one]
    rw [hk_split, hkpow]
    field_simp [h2g.ne', h43.ne', hγpos.ne', Real.pi_ne_zero]
    ring
  have hy_pow : y ^ (-2 / (2 - γ) * (γ - 1)) = y ^ 2 * y ^ (-2 / (2 - γ)) := by
    rw [← Real.rpow_natCast y 2, ← Real.rpow_add hy]
    congr 1
    field_simp [h2g.ne']
    ring
  have hρpow : farFieldRho γ y ^ (γ - 1) =
      farFieldKappa γ ^ (γ - 1) * (y ^ 2 * y ^ (-2 / (2 - γ))) := by
    rw [farFieldRho_def, Real.mul_rpow hkpos.le (Real.rpow_nonneg hy.le _),
      ← Real.rpow_mul hy.le, hy_pow]
  have hh : epH γ (farFieldRho γ y) (farFieldOmega γ) =
      2 * (2 - γ) - 4 * π / (4 - 3 * γ) * farFieldKappa γ * y ^ (-2 / (2 - γ)) * (2 - γ) := by
    rw [epH_def, farFieldOmega_def, farFieldRho_def]
    ring
  rw [hh, epG_def, farFieldOmega_def, hρpow]
  calc
    -2 / (2 - γ) * (γ * (farFieldKappa γ ^ (γ - 1) * (y ^ 2 * y ^ (-2 / (2 - γ)))) -
        y ^ 2 * (2 - γ) ^ 2)
      = (-2 / (2 - γ) * (γ * farFieldKappa γ ^ (γ - 1))) * (y ^ 2 * y ^ (-2 / (2 - γ))) +
          2 * (2 - γ) * y ^ 2 := by
        field_simp [h2g.ne']
        ring
    _ = -(4 * π / (4 - 3 * γ) * farFieldKappa γ * (2 - γ)) * (y ^ 2 * y ^ (-2 / (2 - γ))) +
          2 * (2 - γ) * y ^ 2 := by rw [hcoef]
    _ = y ^ 2 * (2 * (2 - γ) -
          4 * π / (4 - 3 * γ) * farFieldKappa γ * y ^ (-2 / (2 - γ)) * (2 - γ)) := by ring

/-- The far-field solution satisfies the cleared-denominator self-similar Euler-Poisson system
on $(0, \infty)$. -/
theorem isClearedEulerPoissonSolOn_farField {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    IsClearedEulerPoissonSolOn γ (Set.Ioi 0) (farFieldRho γ) (fun _ ↦ farFieldOmega γ) := by
  have h2g : 0 < 2 - γ := by linarith
  have hCρ : ContDiffOn ℝ 1 (farFieldRho γ) (Set.Ioi 0) := by
    intro y hy
    have hyne : y ≠ 0 := ne_of_gt hy
    have hpow : ContDiffWithinAt ℝ 1 (fun x : ℝ ↦ x ^ (-2 / (2 - γ))) (Set.Ioi 0) y :=
      (Real.contDiffAt_rpow_const_of_ne hyne).contDiffWithinAt
    exact contDiffWithinAt_const.mul hpow
  refine ⟨hCρ, contDiffOn_const (𝕜 := ℝ), fun y hy ↦ ?_⟩
  have hy_pos : 0 < y := hy
  have hy_ne : y ≠ 0 := hy_pos.ne'
  have hd_pow : HasDerivAt (fun x : ℝ ↦ x ^ (-2 / (2 - γ)))
      ((-2 / (2 - γ)) * y ^ (-2 / (2 - γ) - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy_ne)
  have hd_ρ : HasDerivWithinAt (farFieldRho γ)
      ((-2 / (2 - γ)) * farFieldRho γ y / y) (Set.Ioi 0) y := by
    refine ((hd_pow.const_mul (farFieldKappa γ)).hasDerivWithinAt).congr_deriv ?_
    rw [farFieldRho_def, Real.rpow_sub_one hy_ne]
    ring
  refine ⟨farFieldRho_pos hγ1 hγ2 hy_pos, (-2 / (2 - γ)) * farFieldRho γ y / y, 0,
    hd_ρ, hasDerivWithinAt_const y (Set.Ioi 0) (farFieldOmega γ), ?_, ?_⟩
  · have hG := farField_G_mul_neg_two_div hγ1 hγ2 hy_pos
    rw [epRhoClearedRHS_def]
    calc
      epG γ y (farFieldRho γ y) (farFieldOmega γ) * ((-2 / (2 - γ)) * farFieldRho γ y / y)
        = ((-2 / (2 - γ)) * epG γ y (farFieldRho γ y) (farFieldOmega γ)) *
            farFieldRho γ y / y := by ring
      _ = y ^ 2 * epH γ (farFieldRho γ y) (farFieldOmega γ) * farFieldRho γ y / y := by rw [hG]
      _ = y * farFieldRho γ y * epH γ (farFieldRho γ y) (farFieldOmega γ) := by
        field_simp [hy_ne]
  · have hG := farField_G_mul_neg_two_div hγ1 hγ2 hy_pos
    rw [mul_zero, epOmegaClearedRHS_def]
    dsimp only
    calc
      0 = (4 - 3 * γ - 3 * farFieldOmega γ) * epG γ y (farFieldRho γ y) (farFieldOmega γ) -
            farFieldOmega γ * ((-2 / (2 - γ)) * epG γ y (farFieldRho γ y) (farFieldOmega γ)) := by
        rw [farFieldOmega_def]
        field_simp [h2g.ne']
        ring
      _ = (4 - 3 * γ - 3 * farFieldOmega γ) * epG γ y (farFieldRho γ y) (farFieldOmega γ) -
            y ^ 2 * farFieldOmega γ * epH γ (farFieldRho γ y) (farFieldOmega γ) := by
        rw [hG]
        ring

/-- Strict ordering of the explicit sonic points: $0 < y_f(\gamma) < y_F(\gamma)$ for all
$\gamma \in (1, 4/3)$. -/
theorem farFieldSonicPoint_lt_friedmanSonicPoint {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    farFieldSonicPoint γ < friedmanSonicPoint γ := by
  have hyf_pos : 0 < farFieldSonicPoint γ := farFieldSonicPoint_pos hγ1 hγ2
  have hyF_pos : 0 < friedmanSonicPoint γ := friedmanSonicPoint_pos hγ1 hγ2
  suffices hsq : farFieldSonicPoint γ ^ 2 < friedmanSonicPoint γ ^ 2 by
    nlinarith [sq_nonneg (friedmanSonicPoint γ - farFieldSonicPoint γ)]
  have hγpos : 0 < γ := by linarith
  have h2g : 0 < 2 - γ := by linarith
  have h43 : 0 < 4 - 3 * γ := by linarith
  have h2pi : 0 < 2 * π := by positivity
  have h6pi : 0 < 6 * π := by positivity
  have hyf_sq : farFieldSonicPoint γ ^ 2 =
      γ / (2 - γ) ^ 2 * ((4 - 3 * γ) / (2 * π)) ^ (γ - 1) := by
    rw [farFieldSonicPoint_def, mul_pow, div_pow, Real.sq_sqrt hγpos.le,
      ← Real.rpow_natCast (((4 - 3 * γ) / (2 * π)) ^ ((γ - 1) / 2)) 2,
      ← Real.rpow_mul (div_nonneg h43.le h2pi.le)]
    ring_nf
  have hyF_sq : friedmanSonicPoint γ ^ 2 =
      9 * γ / (4 - 3 * γ) ^ 2 / (6 * π) ^ (γ - 1) := by
    rw [friedmanSonicPoint_def, mul_pow, div_pow,
      Real.sq_sqrt (div_nonneg hγpos.le (Real.rpow_nonneg h6pi.le _))]
    ring
  rw [hyf_sq, hyF_sq]
  have hpow_comb : ((4 - 3 * γ) / (2 * π)) ^ (γ - 1) * (6 * π) ^ (γ - 1) =
      (3 * (4 - 3 * γ)) ^ (γ - 1) := by
    rw [← Real.mul_rpow (div_nonneg h43.le h2pi.le) h6pi.le]
    congr 1
    field_simp [Real.pi_ne_zero]
    ring
  have hpow_lt : (3 * (4 - 3 * γ)) ^ (γ - 1) < 3 := by
    have hbase : 3 * (4 - 3 * γ) < 3 := by linarith
    have h1 : (3 * (4 - 3 * γ)) ^ (γ - 1) < (3 : ℝ) ^ (γ - 1) :=
      Real.rpow_lt_rpow (by positivity) hbase (by linarith)
    have h2 : (3 : ℝ) ^ (γ - 1) < (3 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    linarith [Real.rpow_one (3 : ℝ)]
  have hden_pos : 0 < (6 * π) ^ (γ - 1) := Real.rpow_pos_of_pos h6pi _
  have hlt2 : γ / (2 - γ) ^ 2 * 3 < 9 * γ / (4 - 3 * γ) ^ 2 := by
    rw [show γ / (2 - γ) ^ 2 * 3 = 3 * γ / (2 - γ) ^ 2 by ring,
      div_lt_div_iff₀ (sq_pos_of_pos h2g) (sq_pos_of_pos h43)]
    have hsq1 : (4 - 3 * γ) ^ 2 < 1 := by nlinarith
    have hsq2 : 4 / 9 < (2 - γ) ^ 2 := by nlinarith
    nlinarith
  have hmain : γ / (2 - γ) ^ 2 * ((4 - 3 * γ) / (2 * π)) ^ (γ - 1) * (6 * π) ^ (γ - 1) <
      9 * γ / (4 - 3 * γ) ^ 2 := by
    rw [mul_assoc, hpow_comb]
    exact (mul_lt_mul_of_pos_left hpow_lt (div_pos hγpos (sq_pos_of_pos h2g))).trans hlt2
  exact (lt_div_iff₀ hden_pos).mpr hmain

end ExplicitSolutions

/-! ### 3. Sonic Level-Set Curve $f_1(\omega)$ and Unique Sonic Pairs $(\rho_0, \omega_0)$ -/

section SonicLevelSet

/-- Sonic level-set density $f_1(\omega) = \frac{4 - 3\gamma}{4\pi\omega}
\bigl(2\omega^2 + (\gamma - 1)\omega + (\gamma - 1)(2 - \gamma)\bigr)$ solving
$h(f_1(\omega), \omega) = 0$. -/
def sonicDensityOfOmega (γ ω : ℝ) : ℝ :=
  (4 - 3 * γ) / (4 * π * ω) * (2 * ω ^ 2 + (γ - 1) * ω + (γ - 1) * (2 - γ))

theorem sonicDensityOfOmega_def (γ ω : ℝ) :
    sonicDensityOfOmega γ ω =
      (4 - 3 * γ) / (4 * π * ω) * (2 * ω ^ 2 + (γ - 1) * ω + (γ - 1) * (2 - γ)) := rfl

/-- Sonic density curve from $G(y_*, \rho_0, \omega_0) = 0$:
$f_2(\omega; y_*) = \left(\frac{y_*^2 \omega^2}{\gamma}\right)^{1 / (\gamma - 1)}$. -/
def sonicDensityFromG (γ y_star ω : ℝ) : ℝ :=
  (y_star ^ 2 * ω ^ 2 / γ) ^ (1 / (γ - 1))

theorem sonicDensityFromG_def (γ y_star ω : ℝ) :
    sonicDensityFromG γ y_star ω = (y_star ^ 2 * ω ^ 2 / γ) ^ (1 / (γ - 1)) := rfl

/-- Minimum point $\omega_*(\gamma) = \sqrt{\frac{(\gamma - 1)(2 - \gamma)}{2}}$ of $f_1$. -/
def sonicDensityMinOmega (γ : ℝ) : ℝ := Real.sqrt ((γ - 1) * (2 - γ) / 2)

theorem sonicDensityMinOmega_def (γ : ℝ) :
    sonicDensityMinOmega γ = Real.sqrt ((γ - 1) * (2 - γ) / 2) := rfl

/-- Squared sonic point $y_*(\omega)^2 = \gamma f_1(\omega)^{\gamma - 1} / \omega^2$ expressed
as a function of $\omega$. -/
def sonicPointSqOfOmega (γ ω : ℝ) : ℝ :=
  γ * sonicDensityOfOmega γ ω ^ (γ - 1) / ω ^ 2

theorem sonicPointSqOfOmega_def (γ ω : ℝ) :
    sonicPointSqOfOmega γ ω = γ * sonicDensityOfOmega γ ω ^ (γ - 1) / ω ^ 2 := rfl

/-- Sonic point $y_*(\omega) = \sqrt{\gamma f_1(\omega)^{\gamma - 1} / \omega^2}$ as a
function of $\omega \in [(4 - 3\gamma)/3, 2 - \gamma]$. -/
def sonicPointOfOmega (γ ω : ℝ) : ℝ :=
  Real.sqrt (sonicPointSqOfOmega γ ω)

theorem sonicPointOfOmega_def (γ ω : ℝ) :
    sonicPointOfOmega γ ω = Real.sqrt (sonicPointSqOfOmega γ ω) := rfl

/-- Equivalence $h(\rho, \omega) = 0 \iff \rho = f_1(\omega)$ for $\omega \neq 0$ and
$\gamma \neq 4/3$. -/
theorem epH_eq_zero_iff_eq_sonicDensityOfOmega {γ ρ ω : ℝ}
    (hγ : γ ≠ 4 / 3) (hω : ω ≠ 0) :
    epH γ ρ ω = 0 ↔ ρ = sonicDensityOfOmega γ ω := by
  have h43 : 4 - 3 * γ ≠ 0 := by intro h; apply hγ; linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [epH_def, sonicDensityOfOmega_def]
  constructor
  · intro h
    have h' : 4 * π / (4 - 3 * γ) * ρ * ω =
        2 * ω ^ 2 + (γ - 1) * ω + (γ - 1) * (2 - γ) := by linarith
    calc
      ρ = (4 * π / (4 - 3 * γ) * ρ * ω) * ((4 - 3 * γ) / (4 * π * ω)) := by
        field_simp [h43, hpi, hω]
      _ = (4 - 3 * γ) / (4 * π * ω) * (2 * ω ^ 2 + (γ - 1) * ω + (γ - 1) * (2 - γ)) := by
        rw [h']; ring
  · intro h
    rw [h]
    have hcancel : 4 * π / (4 - 3 * γ) *
        ((4 - 3 * γ) / (4 * π * ω) * (2 * ω ^ 2 + (γ - 1) * ω + (γ - 1) * (2 - γ))) * ω =
        2 * ω ^ 2 + (γ - 1) * ω + (γ - 1) * (2 - γ) := by
      field_simp [h43, hpi, hω]
    rw [hcancel, sub_self]

/-- Equivalence $G(y_*, \rho, \omega) = 0 \iff \rho = f_2(\omega; y_*)$ for $\rho \ge 0$,
$\gamma > 1$. -/
theorem epG_eq_zero_iff_eq_sonicDensityFromG {γ y_star ρ ω : ℝ}
    (hγ : 1 < γ) (hρ : 0 ≤ ρ) :
    epG γ y_star ρ ω = 0 ↔ ρ = sonicDensityFromG γ y_star ω := by
  have hγ1 : 0 < γ - 1 := by linarith
  have hγpos : 0 < γ := by linarith
  rw [epG_def, sonicDensityFromG_def, sub_eq_zero]
  have hnonneg : 0 ≤ y_star ^ 2 * ω ^ 2 / γ :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hγpos.le
  constructor
  · intro h
    have hpow : ρ ^ (γ - 1) = y_star ^ 2 * ω ^ 2 / γ := by
      rw [eq_div_iff hγpos.ne', mul_comm, h]
    calc
      ρ = (ρ ^ (γ - 1)) ^ (1 / (γ - 1)) := by
        rw [← Real.rpow_mul hρ, mul_one_div_cancel hγ1.ne', Real.rpow_one]
      _ = (y_star ^ 2 * ω ^ 2 / γ) ^ (1 / (γ - 1)) := by rw [hpow]
  · intro h
    rw [h, ← Real.rpow_mul hnonneg, one_div_mul_cancel hγ1.ne', Real.rpow_one]
    field_simp [hγpos.ne']

@[simp, grind =]
theorem sonicDensityOfOmega_friedman {γ : ℝ} (hγ : γ ≠ 4 / 3) :
    sonicDensityOfOmega γ (friedmanOmega γ) = friedmanRho := by
  symm
  rw [← epH_eq_zero_iff_eq_sonicDensityOfOmega hγ]
  · exact epH_friedman hγ
  · rw [friedmanOmega_def]
    intro h
    apply hγ
    linarith

@[simp, grind =]
theorem sonicDensityOfOmega_farField {γ : ℝ} (hγ : γ ≠ 2) :
    sonicDensityOfOmega γ (farFieldOmega γ) = (4 - 3 * γ) / (2 * π) := by
  have h2g : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  rw [sonicDensityOfOmega_def, farFieldOmega_def]
  have hnum : 2 * (2 - γ) ^ 2 + (γ - 1) * (2 - γ) + (γ - 1) * (2 - γ) = 2 * (2 - γ) := by ring
  rw [hnum]
  field_simp [h2g, Real.pi_ne_zero]
  ring

theorem sonicDensityOfOmega_pos {γ ω : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω : 0 < ω) :
    0 < sonicDensityOfOmega γ ω := by
  rw [sonicDensityOfOmega_def]
  have h1 : 0 < (4 - 3 * γ) / (4 * π * ω) := div_pos (by linarith) (by positivity)
  have h2 : 0 < 2 * ω ^ 2 + (γ - 1) * ω + (γ - 1) * (2 - γ) := by
    have ha : 0 < 2 * ω ^ 2 := by positivity
    have hb : 0 < (γ - 1) * ω := mul_pos (by linarith) hω
    have hc : 0 < (γ - 1) * (2 - γ) := mul_pos (by linarith) (by linarith)
    linarith
  exact mul_pos h1 h2

theorem sonicDensityOfOmega_ge_lower {γ ω : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω : 0 < ω) :
    (4 - 3 * γ) * (γ - 1) / (4 * π) ≤ sonicDensityOfOmega γ ω := by
  rw [sonicDensityOfOmega_def]
  have h43 : 0 < 4 - 3 * γ := by linarith
  have hγm1 : 0 < γ - 1 := by linarith
  have h2g : 0 < 2 - γ := by linarith
  have hq : 0 < (γ - 1) * (2 - γ) / ω := div_pos (mul_pos hγm1 h2g) hω
  have heq : (4 - 3 * γ) / (4 * π * ω) * (2 * ω ^ 2 + (γ - 1) * ω + (γ - 1) * (2 - γ)) =
      (4 - 3 * γ) / (4 * π) * (2 * ω + (γ - 1) + (γ - 1) * (2 - γ) / ω) := by
    field_simp [hω.ne', Real.pi_ne_zero]
  rw [heq]
  have hpre : 0 ≤ (4 - 3 * γ) / (4 * π) := div_nonneg h43.le (by positivity)
  have hle : γ - 1 ≤ 2 * ω + (γ - 1) + (γ - 1) * (2 - γ) / ω := by linarith
  calc
    (4 - 3 * γ) * (γ - 1) / (4 * π) = (4 - 3 * γ) / (4 * π) * (γ - 1) := by ring
    _ ≤ (4 - 3 * γ) / (4 * π) * (2 * ω + (γ - 1) + (γ - 1) * (2 - γ) / ω) :=
      mul_le_mul_of_nonneg_left hle hpre

theorem sonicDensityMinOmega_pos {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2) :
    0 < sonicDensityMinOmega γ := by
  rw [sonicDensityMinOmega_def]
  exact Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) (by linarith)) (by norm_num))

theorem sonicDensityMinOmega_lt_farFieldOmega {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    sonicDensityMinOmega γ < farFieldOmega γ := by
  rw [sonicDensityMinOmega_def, farFieldOmega_def]
  refine (Real.sqrt_lt' (by linarith)).mpr ?_
  nlinarith

/-- Comparison between the minimum point $\omega_*(\gamma)$ of $f_1$ and $\omega_F(\gamma)$
across the critical index $\gamma = 10/9$. -/
theorem sonicDensityMinOmega_compare_ten_ninths {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    (γ < 10 / 9 → sonicDensityMinOmega γ < friedmanOmega γ) ∧
    (γ = 10 / 9 → sonicDensityMinOmega γ = friedmanOmega γ) ∧
    (10 / 9 < γ → friedmanOmega γ < sonicDensityMinOmega γ) := by
  have hF : 0 < friedmanOmega γ := friedmanOmega_pos hγ2
  have h53 : 0 < 5 - 3 * γ := by linarith
  have hdiff : (γ - 1) * (2 - γ) / 2 - friedmanOmega γ ^ 2 =
      (5 - 3 * γ) * (9 * γ - 10) / 18 := by
    rw [friedmanOmega_def]
    ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [sonicDensityMinOmega_def, Real.sqrt_lt' hF]
    have hlt : (γ - 1) * (2 - γ) / 2 - friedmanOmega γ ^ 2 < 0 := by
      rw [hdiff]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h53 (by linarith)) (by norm_num)
    linarith
  · rw [sonicDensityMinOmega_def, friedmanOmega_def, h]
    have heq : (10 / 9 - 1 : ℝ) * (2 - 10 / 9) / 2 = (2 / 9 : ℝ) ^ 2 := by norm_num
    rw [heq, Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [sonicDensityMinOmega_def]
    refine Real.lt_sqrt_of_sq_lt ?_
    have hgt : 0 < (γ - 1) * (2 - γ) / 2 - friedmanOmega γ ^ 2 := by
      rw [hdiff]
      exact div_pos (mul_pos h53 (by linarith)) (by norm_num)
    linarith

/-- Explicit first derivative of $f_1(\omega)$ for $\omega \neq 0$:
$f_1'(\omega) = \frac{4 - 3\gamma}{4\pi\omega^2}
\bigl(2\omega^2 - (\gamma - 1)(2 - \gamma)\bigr)$. -/
theorem hasDerivAt_sonicDensityOfOmega {γ ω : ℝ} (hω : ω ≠ 0) :
    HasDerivAt (sonicDensityOfOmega γ)
      ((4 - 3 * γ) / (4 * π * ω ^ 2) * (2 * ω ^ 2 - (γ - 1) * (2 - γ))) ω := by
  have heq : (fun x ↦ sonicDensityOfOmega γ x) =ᶠ[𝓝 ω]
      (fun x ↦ (4 - 3 * γ) / (4 * π) *
        (2 * x + (γ - 1) + (γ - 1) * (2 - γ) * x⁻¹)) := by
    filter_upwards [eventually_ne_nhds hω] with x hx
    rw [sonicDensityOfOmega_def]
    field_simp [hx, Real.pi_ne_zero]
  have hd_lin : HasDerivAt (fun x : ℝ ↦ 2 * x + (γ - 1)) 2 ω := by
    simpa using ((hasDerivAt_id ω).const_mul 2).add_const (γ - 1)
  have hd_inv : HasDerivAt (fun x : ℝ ↦ (γ - 1) * (2 - γ) * x⁻¹)
      ((γ - 1) * (2 - γ) * (-(ω ^ 2)⁻¹)) ω :=
    (hasDerivAt_inv hω).const_mul ((γ - 1) * (2 - γ))
  have hd := (hd_lin.add hd_inv).const_mul ((4 - 3 * γ) / (4 * π))
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp [hω, Real.pi_ne_zero]
  ring

/-- Explicit second derivative of $f_1(\omega)$ for $\omega \neq 0$:
$f_1''(\omega) = \frac{(4 - 3\gamma)(\gamma - 1)(2 - \gamma)}{2\pi \omega^3}$. -/
theorem hasDerivAt_sonicDensityOfOmega_deriv {γ ω : ℝ} (hω : ω ≠ 0) :
    HasDerivAt (fun x ↦ (4 - 3 * γ) / (4 * π * x ^ 2) * (2 * x ^ 2 - (γ - 1) * (2 - γ)))
      ((4 - 3 * γ) * (γ - 1) * (2 - γ) / (2 * π * ω ^ 3)) ω := by
  have heq : (fun x : ℝ ↦ (4 - 3 * γ) / (4 * π * x ^ 2) * (2 * x ^ 2 - (γ - 1) * (2 - γ))) =ᶠ[𝓝 ω]
      (fun x : ℝ ↦
        (4 - 3 * γ) / (2 * π) - (4 - 3 * γ) * (γ - 1) * (2 - γ) / (4 * π) * (x ^ 2)⁻¹) := by
    filter_upwards [eventually_ne_nhds hω] with x hx
    field_simp [hx, Real.pi_ne_zero]
    ring
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ω) ω := by
    have hmul := (hasDerivAt_id ω).mul (hasDerivAt_id ω)
    refine (hmul.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun x ↦ sq x
    · change 1 * ω + ω * 1 = 2 * ω; ring
  have hinv : HasDerivAt (fun x : ℝ ↦ (x ^ 2)⁻¹) (-(2 * ω) / (ω ^ 2) ^ 2) ω :=
    hsq.inv (pow_ne_zero 2 hω)
  have hd := (hasDerivAt_const ω ((4 - 3 * γ) / (2 * π))).sub
    (hinv.const_mul ((4 - 3 * γ) * (γ - 1) * (2 - γ) / (4 * π)))
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp [hω, Real.pi_ne_zero]
  ring

/-- `sonicDensityOfOmega γ` is continuous on $(0, \infty)$. -/
theorem sonicDensityOfOmega_continuousOn (γ : ℝ) :
    ContinuousOn (sonicDensityOfOmega γ) (Set.Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_sonicDensityOfOmega hx.ne').continuousAt.continuousWithinAt

/-- `sonicDensityOfOmega γ` is strictly convex on $(0, \infty)$ for $\gamma \in (1, 4/3)$. -/
theorem sonicDensityOfOmega_strictConvexOn {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    StrictConvexOn ℝ (Set.Ioi 0) (sonicDensityOfOmega γ) := by
  refine strictConvexOn_of_deriv2_pos (convex_Ioi 0) (sonicDensityOfOmega_continuousOn γ) ?_
  intro ω hω
  rw [interior_Ioi] at hω
  have hωpos : 0 < ω := hω
  have hωne : ω ≠ 0 := hωpos.ne'
  have hd1 : deriv (sonicDensityOfOmega γ) =ᶠ[𝓝 ω]
      (fun x ↦ (4 - 3 * γ) / (4 * π * x ^ 2) * (2 * x ^ 2 - (γ - 1) * (2 - γ))) := by
    filter_upwards [eventually_ne_nhds hωne] with x hx
    exact (hasDerivAt_sonicDensityOfOmega hx).deriv
  have hd2 : HasDerivAt (deriv (sonicDensityOfOmega γ))
      ((4 - 3 * γ) * (γ - 1) * (2 - γ) / (2 * π * ω ^ 3)) ω :=
    (hasDerivAt_sonicDensityOfOmega_deriv hωne).congr_of_eventuallyEq hd1
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hd2.deriv]
  have hnum : 0 < (4 - 3 * γ) * (γ - 1) * (2 - γ) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hden : 0 < 2 * π * ω ^ 3 := mul_pos (mul_pos two_pos Real.pi_pos) (pow_pos hωpos 3)
  exact div_pos hnum hden

/-- Sign and monotonicity properties of $f_1'(\omega)$ on $[\omega_F, \omega_f]$. -/
theorem sonicDensityOfOmega_deriv_signs {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    HasDerivAt (sonicDensityOfOmega γ) 0 (sonicDensityMinOmega γ) ∧
    (γ ≤ 10 / 9 → ∀ ω ∈ Set.Icc (friedmanOmega γ) (farFieldOmega γ),
      0 ≤ deriv (sonicDensityOfOmega γ) ω ∧
      ((γ < 10 / 9 ∨ friedmanOmega γ < ω) → 0 < deriv (sonicDensityOfOmega γ) ω)) ∧
    (10 / 9 < γ →
      (∀ ω ∈ Set.Ico (friedmanOmega γ) (sonicDensityMinOmega γ),
        deriv (sonicDensityOfOmega γ) ω < 0) ∧
      (∀ ω ∈ Set.Ioc (sonicDensityMinOmega γ) (farFieldOmega γ),
        0 < deriv (sonicDensityOfOmega γ) ω)) := by
  have hωstar : sonicDensityMinOmega γ ≠ 0 := (sonicDensityMinOmega_pos hγ1 (by linarith)).ne'
  have hmin_sq : sonicDensityMinOmega γ ^ 2 = (γ - 1) * (2 - γ) / 2 := by
    rw [sonicDensityMinOmega_def, Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) (by linarith))
      (by norm_num))]
  have hd_min : HasDerivAt (sonicDensityOfOmega γ) 0 (sonicDensityMinOmega γ) := by
    convert hasDerivAt_sonicDensityOfOmega (γ := γ) hωstar using 1
    rw [hmin_sq]
    ring
  have hcmp := sonicDensityMinOmega_compare_ten_ninths hγ1 hγ2
  have hformula : ∀ ω : ℝ, 0 < ω →
      deriv (sonicDensityOfOmega γ) ω =
        (4 - 3 * γ) / (4 * π * ω ^ 2) * (2 * ω ^ 2 - (γ - 1) * (2 - γ)) := fun ω hω ↦
    (hasDerivAt_sonicDensityOfOmega hω.ne').deriv
  refine ⟨hd_min, fun hle ω hω ↦ ?_, fun hgt ↦ ⟨fun ω hω ↦ ?_, fun ω hω ↦ ?_⟩⟩
  · have hωpos : 0 < ω := lt_of_lt_of_le (friedmanOmega_pos hγ2) hω.1
    rw [hformula ω hωpos]
    have hpre : 0 < (4 - 3 * γ) / (4 * π * ω ^ 2) := div_pos (by linarith) (by positivity)
    have hge_star : sonicDensityMinOmega γ ≤ ω := by
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact (hcmp.2.1 rfl).symm ▸ hω.1
      · exact (hcmp.1 hlt).le.trans hω.1
    have hsq_ge : (γ - 1) * (2 - γ) / 2 ≤ ω ^ 2 := by
      rw [← hmin_sq]
      exact sq_le_sq' (by linarith [sonicDensityMinOmega_pos hγ1 (by linarith)]) hge_star
    refine ⟨mul_nonneg hpre.le (by linarith), fun hstrict ↦ mul_pos hpre ?_⟩
    have hgt_star : sonicDensityMinOmega γ < ω := by
      rcases hstrict with hlt | hlt
      · exact lt_of_lt_of_le (hcmp.1 hlt) hω.1
      · rcases eq_or_lt_of_le hle with rfl | hltγ
        · exact (hcmp.2.1 rfl).symm ▸ hlt
        · exact (hcmp.1 hltγ).trans hlt
    have hsq_gt : (γ - 1) * (2 - γ) / 2 < ω ^ 2 := by
      rw [← hmin_sq]
      nlinarith [sonicDensityMinOmega_pos hγ1 (by linarith)]
    linarith
  · have hωpos : 0 < ω := lt_of_lt_of_le (friedmanOmega_pos hγ2) hω.1
    rw [hformula ω hωpos]
    have hpre : 0 < (4 - 3 * γ) / (4 * π * ω ^ 2) := div_pos (by linarith) (by positivity)
    have hsq_lt : ω ^ 2 < (γ - 1) * (2 - γ) / 2 := by
      rw [← hmin_sq]
      nlinarith [hω.2]
    exact mul_neg_of_pos_of_neg hpre (by linarith)
  · have hωpos : 0 < ω := lt_trans (sonicDensityMinOmega_pos hγ1 (by linarith)) hω.1
    rw [hformula ω hωpos]
    have hpre : 0 < (4 - 3 * γ) / (4 * π * ω ^ 2) := div_pos (by linarith) (by positivity)
    have hsq_gt : (γ - 1) * (2 - γ) / 2 < ω ^ 2 := by
      rw [← hmin_sq]
      nlinarith [sonicDensityMinOmega_pos hγ1 (by linarith), hω.1]
    exact mul_pos hpre (by linarith)

/-- Exact derivative of $y_*(\omega)^2 = \gamma f_1(\omega)^{\gamma - 1} / \omega^2$ on
$(0, \infty)$:
$\frac{d}{d\omega}\bigl(y_*(\omega)^2\bigr) =
-\gamma \frac{f_1(\omega)^{\gamma - 2}}{\omega^3} \frac{4 - 3\gamma}{4\pi\omega}
\bigl(2(3 - \gamma)\omega^2 + 2(\gamma - 1)\omega + (\gamma - 1)(\gamma + 1)(2 - \gamma)\bigr)$. -/
theorem hasDerivAt_sonicPointSqOfOmega {γ ω : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω : 0 < ω) :
    HasDerivAt (sonicPointSqOfOmega γ)
      (-(γ * sonicDensityOfOmega γ ω ^ (γ - 2) / ω ^ 3 * ((4 - 3 * γ) / (4 * π * ω) *
        (2 * (3 - γ) * ω ^ 2 + 2 * (γ - 1) * ω + (γ - 1) * (γ + 1) * (2 - γ))))) ω := by
  have hf1_pos : 0 < sonicDensityOfOmega γ ω := sonicDensityOfOmega_pos hγ1 hγ2 hω
  have hf1_ne : sonicDensityOfOmega γ ω ≠ 0 := hf1_pos.ne'
  have hω_ne : ω ≠ 0 := hω.ne'
  have hd_f1 := hasDerivAt_sonicDensityOfOmega (γ := γ) hω_ne
  have hd_pow : HasDerivAt (fun x ↦ sonicDensityOfOmega γ x ^ (γ - 1))
      ((γ - 1) * sonicDensityOfOmega γ ω ^ (γ - 2) *
        ((4 - 3 * γ) / (4 * π * ω ^ 2) * (2 * ω ^ 2 - (γ - 1) * (2 - γ)))) ω := by
    have hcomp := (Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl hf1_ne)).comp ω hd_f1
    refine hcomp.congr_deriv ?_
    ring_nf
  have hd_num : HasDerivAt (fun x ↦ γ * sonicDensityOfOmega γ x ^ (γ - 1))
      (γ * ((γ - 1) * sonicDensityOfOmega γ ω ^ (γ - 2) *
        ((4 - 3 * γ) / (4 * π * ω ^ 2) * (2 * ω ^ 2 - (γ - 1) * (2 - γ))))) ω :=
    hd_pow.const_mul γ
  have hd_den : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ω) ω := by
    have hmul := (hasDerivAt_id ω).mul (hasDerivAt_id ω)
    refine (hmul.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun x ↦ sq x
    · change 1 * ω + ω * 1 = 2 * ω; ring
  have hd_quot : HasDerivAt (sonicPointSqOfOmega γ) _ ω :=
    hd_num.div hd_den (pow_ne_zero 2 hω_ne)
  refine hd_quot.congr_deriv ?_
  have hf1_split : sonicDensityOfOmega γ ω ^ (γ - 1) =
      sonicDensityOfOmega γ ω ^ (γ - 2) * sonicDensityOfOmega γ ω := by
    have hexp : γ - 1 = (γ - 2) + 1 := by ring
    rw [hexp, Real.rpow_add_one hf1_ne]
  rw [hf1_split, sonicDensityOfOmega_def]
  field_simp [hω_ne, Real.pi_ne_zero]
  ring

theorem sonicPointSqOfOmega_pos {γ ω : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω : 0 < ω) :
    0 < sonicPointSqOfOmega γ ω := by
  rw [sonicPointSqOfOmega_def]
  exact div_pos
    (mul_pos (by linarith) (Real.rpow_pos_of_pos (sonicDensityOfOmega_pos hγ1 hγ2 hω) _))
    (sq_pos_of_pos hω)

theorem sonicPointSqOfOmega_continuousOn {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ContinuousOn (sonicPointSqOfOmega γ) (Set.Ioi 0) :=
  fun _ hω ↦ (hasDerivAt_sonicPointSqOfOmega hγ1 hγ2 hω).continuousAt.continuousWithinAt

theorem sonicPointSqOfOmega_strictAntiOn {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    StrictAntiOn (sonicPointSqOfOmega γ) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (sonicPointSqOfOmega_continuousOn hγ1 hγ2) ?_
  intro ω hω
  rw [interior_Ioi] at hω
  have hωpos : 0 < ω := hω
  rw [(hasDerivAt_sonicPointSqOfOmega hγ1 hγ2 hωpos).deriv]
  have hγpos : 0 < γ := by linarith
  have h3g : 0 < 3 - γ := by linarith
  have hγm1 : 0 < γ - 1 := by linarith
  have hγp1 : 0 < γ + 1 := by linarith
  have h2g : 0 < 2 - γ := by linarith
  have hf1_pow_pos : 0 < sonicDensityOfOmega γ ω ^ (γ - 2) :=
    Real.rpow_pos_of_pos (sonicDensityOfOmega_pos hγ1 hγ2 hωpos) _
  have h1 : 0 < γ * sonicDensityOfOmega γ ω ^ (γ - 2) / ω ^ 3 :=
    div_pos (mul_pos hγpos hf1_pow_pos) (pow_pos hωpos 3)
  have h2 : 0 < (4 - 3 * γ) / (4 * π * ω) := div_pos (by linarith) (by positivity)
  have h3 : 0 < 2 * (3 - γ) * ω ^ 2 + 2 * (γ - 1) * ω + (γ - 1) * (γ + 1) * (2 - γ) := by
    have ha : 0 < 2 * (3 - γ) * ω ^ 2 := mul_pos (by linarith) (sq_pos_of_pos hωpos)
    have hb : 0 < 2 * (γ - 1) * ω := mul_pos (by linarith) hωpos
    have hc : 0 < (γ - 1) * (γ + 1) * (2 - γ) := mul_pos (mul_pos hγm1 hγp1) h2g
    linarith
  exact neg_neg_of_pos (mul_pos h1 (mul_pos h2 h3))

theorem sonicPointOfOmega_pos {γ ω : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω : 0 < ω) :
    0 < sonicPointOfOmega γ ω := by
  rw [sonicPointOfOmega_def]
  exact Real.sqrt_pos.mpr (sonicPointSqOfOmega_pos hγ1 hγ2 hω)

theorem sonicPointOfOmega_sq {γ ω : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hω : 0 < ω) :
    sonicPointOfOmega γ ω ^ 2 = sonicPointSqOfOmega γ ω :=
  Real.sq_sqrt (sonicPointSqOfOmega_pos hγ1 hγ2 hω).le

theorem sonicPointOfOmega_continuousOn {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ContinuousOn (sonicPointOfOmega γ) (Set.Ioi 0) :=
  (sonicPointSqOfOmega_continuousOn hγ1 hγ2).sqrt

theorem sonicPointOfOmega_strictAntiOn {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    StrictAntiOn (sonicPointOfOmega γ) (Set.Ioi 0) := by
  intro ω₁ hω₁ ω₂ hω₂ hlt
  have hsq : sonicPointSqOfOmega γ ω₂ < sonicPointSqOfOmega γ ω₁ :=
    sonicPointSqOfOmega_strictAntiOn hγ1 hγ2 hω₁ hω₂ hlt
  rw [sonicPointOfOmega_def, sonicPointOfOmega_def]
  exact Real.sqrt_lt_sqrt (sonicPointSqOfOmega_pos hγ1 hγ2 hω₂).le hsq

@[simp, grind =]
theorem sonicPointOfOmega_friedman {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    sonicPointOfOmega γ (friedmanOmega γ) = friedmanSonicPoint γ := by
  have hF_pos : 0 < friedmanSonicPoint γ := friedmanSonicPoint_pos hγ1 hγ2
  have hs_pos : 0 < sonicPointOfOmega γ (friedmanOmega γ) :=
    sonicPointOfOmega_pos hγ1 hγ2 (friedmanOmega_pos hγ2)
  have hsq : sonicPointOfOmega γ (friedmanOmega γ) ^ 2 = friedmanSonicPoint γ ^ 2 := by
    rw [sonicPointOfOmega_sq hγ1 hγ2 (friedmanOmega_pos hγ2), sonicPointSqOfOmega_def,
      sonicDensityOfOmega_friedman (by linarith), friedmanRho_def, friedmanOmega_def,
      friedmanSonicPoint_def]
    have h6pi : 0 < 6 * π := by positivity
    have h43 : 4 - 3 * γ ≠ 0 := by linarith
    have hsqrt : (Real.sqrt (γ / (6 * π) ^ (γ - 1))) ^ 2 = γ / (6 * π) ^ (γ - 1) :=
      Real.sq_sqrt (div_nonneg (by linarith) (Real.rpow_nonneg h6pi.le _))
    have hrpow : (1 / (6 * π)) ^ (γ - 1) = ((6 * π) ^ (γ - 1))⁻¹ := by
      rw [one_div, Real.inv_rpow h6pi.le]
    rw [mul_pow, hsqrt, hrpow]
    field_simp [h43, (Real.rpow_pos_of_pos h6pi _).ne']
  nlinarith [sq_nonneg (sonicPointOfOmega γ (friedmanOmega γ) - friedmanSonicPoint γ)]

@[simp, grind =]
theorem sonicPointOfOmega_farField {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    sonicPointOfOmega γ (farFieldOmega γ) = farFieldSonicPoint γ := by
  have hyf_pos : 0 < farFieldSonicPoint γ := farFieldSonicPoint_pos hγ1 hγ2
  have hs_pos : 0 < sonicPointOfOmega γ (farFieldOmega γ) :=
    sonicPointOfOmega_pos hγ1 hγ2 (farFieldOmega_pos (by linarith))
  have hsq : sonicPointOfOmega γ (farFieldOmega γ) ^ 2 = farFieldSonicPoint γ ^ 2 := by
    rw [sonicPointOfOmega_sq hγ1 hγ2 (farFieldOmega_pos (by linarith)), sonicPointSqOfOmega_def,
      sonicDensityOfOmega_farField (by linarith), farFieldOmega_def, farFieldSonicPoint_def]
    have hB : 0 < (4 - 3 * γ) / (2 * π) := div_pos (by linarith) (by positivity)
    rw [mul_pow, div_pow, Real.sq_sqrt (by linarith),
      ← Real.rpow_natCast (((4 - 3 * γ) / (2 * π)) ^ ((γ - 1) / 2)) 2,
      ← Real.rpow_mul hB.le]
    ring_nf
  nlinarith [sq_nonneg (sonicPointOfOmega γ (farFieldOmega γ) - farFieldSonicPoint γ)]

/-- Exact characterization: for $y_* > 0$ and $\omega > 0$ with $\gamma \in (1, 4/3)$,
$(\rho, \omega)$ solves $G(y_*, \rho, \omega) = 0$ and $h(\rho, \omega) = 0$ if and only if
$\rho = f_1(\omega)$ and $y_* = y_*(\omega)$. -/
theorem epG_eq_zero_and_epH_eq_zero_iff {γ y_star ρ ω : ℝ}
    (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) (hy : 0 < y_star) (hω : 0 < ω) :
    (epG γ y_star ρ ω = 0 ∧ epH γ ρ ω = 0) ↔
      ρ = sonicDensityOfOmega γ ω ∧ y_star = sonicPointOfOmega γ ω := by
  have hγ43 : γ ≠ 4 / 3 := by linarith
  rw [epH_eq_zero_iff_eq_sonicDensityOfOmega hγ43 hω.ne']
  constructor
  · rintro ⟨hG, rfl⟩
    refine ⟨rfl, ?_⟩
    rw [epG_def, sub_eq_zero] at hG
    have hsq : y_star ^ 2 = sonicPointSqOfOmega γ ω := by
      rw [sonicPointSqOfOmega_def, eq_div_iff (sq_pos_of_pos hω).ne', hG]
    have hys := sonicPointOfOmega_pos hγ1 hγ2 hω
    have hsq2 : y_star ^ 2 = sonicPointOfOmega γ ω ^ 2 := by
      rw [hsq, sonicPointOfOmega_sq hγ1 hγ2 hω]
    nlinarith [sq_nonneg (y_star - sonicPointOfOmega γ ω)]
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, rfl⟩
    rw [epG_def, sonicPointOfOmega_sq hγ1 hγ2 hω, sonicPointSqOfOmega_def,
      div_mul_cancel₀ _ (sq_pos_of_pos hω).ne', sub_self]

/-- Existence and uniqueness of the sonic relative velocity $\omega_0 \in [\omega_F, \omega_f]$
for each $y_* \in [y_f, y_F]$. -/
theorem existsUnique_sonicOmega0 {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    ∃! ω₀ ∈ Set.Icc (friedmanOmega γ) (farFieldOmega γ), sonicPointOfOmega γ ω₀ = y_star := by
  have hω_le : friedmanOmega γ ≤ farFieldOmega γ := (friedmanOmega_lt_farFieldOmega γ).le
  have hsub : Set.Icc (friedmanOmega γ) (farFieldOmega γ) ⊆ Set.Ioi 0 := fun ω hω ↦
    lt_of_lt_of_le (friedmanOmega_pos hγ2) hω.1
  have hcont : ContinuousOn (sonicPointOfOmega γ) (Set.Icc (friedmanOmega γ) (farFieldOmega γ)) :=
    (sonicPointOfOmega_continuousOn hγ1 hγ2).mono hsub
  have hanti : StrictAntiOn (sonicPointOfOmega γ) (Set.Icc (friedmanOmega γ) (farFieldOmega γ)) :=
    (sonicPointOfOmega_strictAntiOn hγ1 hγ2).mono hsub
  have hy_mem : y_star ∈ Set.Icc (sonicPointOfOmega γ (farFieldOmega γ))
      (sonicPointOfOmega γ (friedmanOmega γ)) := by
    rw [sonicPointOfOmega_farField hγ1 hγ2, sonicPointOfOmega_friedman hγ1 hγ2]
    exact hy
  obtain ⟨ω₀, hω₀mem, hω₀eq⟩ := intermediate_value_Icc' hω_le hcont hy_mem
  refine ⟨ω₀, ⟨hω₀mem, hω₀eq⟩, fun ω hω ↦ ?_⟩
  rcases hω with ⟨hωmem, hωeq⟩
  rcases lt_trichotomy ω ω₀ with hlt | rfl | hgt
  · exact absurd (hanti hωmem hω₀mem hlt) (by rw [hωeq, hω₀eq]; exact lt_irrefl _)
  · rfl
  · exact absurd (hanti hω₀mem hωmem hgt) (by rw [hωeq, hω₀eq]; exact lt_irrefl _)

/-- Unique sonic relative velocity $\omega_0(\gamma, y_*)$ solving $y_*(\omega_0) = y_*$ on
$[y_f(\gamma), y_F(\gamma)]$. -/
def sonicOmega0 (γ y_star : ℝ) : ℝ :=
  if h : 1 < γ ∧ γ < 4 / 3 ∧ y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) then
    Classical.choose (existsUnique_sonicOmega0 h.1 h.2.1 h.2.2)
  else
    friedmanOmega γ

/-- Unique sonic density $\rho_0(\gamma, y_*) = f_1(\omega_0(\gamma, y_*))$. -/
def sonicRho0 (γ y_star : ℝ) : ℝ := sonicDensityOfOmega γ (sonicOmega0 γ y_star)

theorem sonicRho0_def (γ y_star : ℝ) :
    sonicRho0 γ y_star = sonicDensityOfOmega γ (sonicOmega0 γ y_star) := rfl

theorem sonicOmega0_mem_Icc {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    sonicOmega0 γ y_star ∈ Set.Icc (friedmanOmega γ) (farFieldOmega γ) := by
  have hcond : 1 < γ ∧ γ < 4 / 3 ∧
      y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) := ⟨hγ1, hγ2, hy⟩
  simp only [sonicOmega0, hcond]
  exact (Classical.choose_spec (existsUnique_sonicOmega0 hγ1 hγ2 hy)).1.1

theorem sonicPointOfOmega_sonicOmega0 {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    sonicPointOfOmega γ (sonicOmega0 γ y_star) = y_star := by
  have hcond : 1 < γ ∧ γ < 4 / 3 ∧
      y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) := ⟨hγ1, hγ2, hy⟩
  simp only [sonicOmega0, hcond]
  exact (Classical.choose_spec (existsUnique_sonicOmega0 hγ1 hγ2 hy)).1.2

theorem sonicOmega0_eq_iff {γ y_star ω : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))
    (hω : ω ∈ Set.Icc (friedmanOmega γ) (farFieldOmega γ)) :
    sonicOmega0 γ y_star = ω ↔ sonicPointOfOmega γ ω = y_star := by
  constructor
  · rintro rfl
    exact sonicPointOfOmega_sonicOmega0 hγ1 hγ2 hy
  · intro heq
    have hcond : 1 < γ ∧ γ < 4 / 3 ∧
        y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) := ⟨hγ1, hγ2, hy⟩
    simp only [sonicOmega0, hcond]
    symm
    exact (Classical.choose_spec (existsUnique_sonicOmega0 hγ1 hγ2 hy)).2 ω ⟨hω, heq⟩

@[simp, grind =]
theorem sonicOmega0_sonicPointOfOmega {γ ω : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hω : ω ∈ Set.Icc (friedmanOmega γ) (farFieldOmega γ)) :
    sonicOmega0 γ (sonicPointOfOmega γ ω) = ω := by
  have hsub : Set.Icc (friedmanOmega γ) (farFieldOmega γ) ⊆ Set.Ioi 0 := fun x hx ↦
    lt_of_lt_of_le (friedmanOmega_pos hγ2) hx.1
  have hanti : AntitoneOn (sonicPointOfOmega γ) (Set.Icc (friedmanOmega γ) (farFieldOmega γ)) :=
    ((sonicPointOfOmega_strictAntiOn hγ1 hγ2).mono hsub).antitoneOn
  have hy : sonicPointOfOmega γ ω ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ) := by
    rw [← sonicPointOfOmega_farField hγ1 hγ2, ← sonicPointOfOmega_friedman hγ1 hγ2]
    exact ⟨hanti hω ⟨(friedmanOmega_lt_farFieldOmega γ).le, le_rfl⟩ hω.2,
      hanti ⟨le_rfl, (friedmanOmega_lt_farFieldOmega γ).le⟩ hω hω.1⟩
  exact (sonicOmega0_eq_iff hγ1 hγ2 hy hω).mpr rfl

@[simp, grind =]
theorem sonicOmega0_farField {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    sonicOmega0 γ (farFieldSonicPoint γ) = farFieldOmega γ := by
  rw [← sonicPointOfOmega_farField hγ1 hγ2]
  exact sonicOmega0_sonicPointOfOmega hγ1 hγ2 ⟨(friedmanOmega_lt_farFieldOmega γ).le, le_rfl⟩

@[simp, grind =]
theorem sonicOmega0_friedman {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    sonicOmega0 γ (friedmanSonicPoint γ) = friedmanOmega γ := by
  rw [← sonicPointOfOmega_friedman hγ1 hγ2]
  exact sonicOmega0_sonicPointOfOmega hγ1 hγ2 ⟨le_rfl, (friedmanOmega_lt_farFieldOmega γ).le⟩

theorem sonicOmega0_pos {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    0 < sonicOmega0 γ y_star :=
  lt_of_lt_of_le (friedmanOmega_pos hγ2) (sonicOmega0_mem_Icc hγ1 hγ2 hy).1

theorem sonicRho0_pos {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    0 < sonicRho0 γ y_star :=
  sonicDensityOfOmega_pos hγ1 hγ2 (sonicOmega0_pos hγ1 hγ2 hy)

theorem sonicRho0_ge_lower {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    (4 - 3 * γ) * (γ - 1) / (4 * π) ≤ sonicRho0 γ y_star :=
  sonicDensityOfOmega_ge_lower hγ1 hγ2 (sonicOmega0_pos hγ1 hγ2 hy)

theorem epG_sonicPair {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    epG γ y_star (sonicRho0 γ y_star) (sonicOmega0 γ y_star) = 0 := by
  have hy_pos : 0 < y_star := lt_of_lt_of_le (farFieldSonicPoint_pos hγ1 hγ2) hy.1
  have hω_pos : 0 < sonicOmega0 γ y_star := sonicOmega0_pos hγ1 hγ2 hy
  exact ((epG_eq_zero_and_epH_eq_zero_iff (ρ := sonicRho0 γ y_star)
    hγ1 hγ2 hy_pos hω_pos).mpr
    ⟨sonicRho0_def γ y_star, (sonicPointOfOmega_sonicOmega0 hγ1 hγ2 hy).symm⟩).1

theorem epH_sonicPair {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    epH γ (sonicRho0 γ y_star) (sonicOmega0 γ y_star) = 0 := by
  have hy_pos : 0 < y_star := lt_of_lt_of_le (farFieldSonicPoint_pos hγ1 hγ2) hy.1
  have hω_pos : 0 < sonicOmega0 γ y_star := sonicOmega0_pos hγ1 hγ2 hy
  exact ((epG_eq_zero_and_epH_eq_zero_iff (ρ := sonicRho0 γ y_star)
    hγ1 hγ2 hy_pos hω_pos).mpr
    ⟨sonicRho0_def γ y_star, (sonicPointOfOmega_sonicOmega0 hγ1 hγ2 hy).symm⟩).2

/-- Existence and uniqueness of the positive sonic pair $(\rho_0, \omega_0)$. -/
theorem existsUnique_sonicPair {γ y_star : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3)
    (hy : y_star ∈ Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧
      epG γ y_star p.1 p.2 = 0 ∧ epH γ p.1 p.2 = 0 := by
  refine ⟨(sonicRho0 γ y_star, sonicOmega0 γ y_star),
    ⟨sonicRho0_pos hγ1 hγ2 hy, sonicOmega0_pos hγ1 hγ2 hy,
      epG_sonicPair hγ1 hγ2 hy, epH_sonicPair hγ1 hγ2 hy⟩, ?_⟩
  rintro ⟨ρ, ω⟩ ⟨_, hω, hG, hH⟩
  dsimp only at hω hG hH
  have hy_pos : 0 < y_star := lt_of_lt_of_le (farFieldSonicPoint_pos hγ1 hγ2) hy.1
  obtain ⟨hρ_eq, hy_eq⟩ := (epG_eq_zero_and_epH_eq_zero_iff hγ1 hγ2 hy_pos hω).mp ⟨hG, hH⟩
  have hanti := sonicPointOfOmega_strictAntiOn hγ1 hγ2
  have hω₀_pos := sonicOmega0_pos hγ1 hγ2 hy
  have hy_eq₀ := sonicPointOfOmega_sonicOmega0 hγ1 hγ2 hy
  have hω_eq : ω = sonicOmega0 γ y_star := by
    rcases lt_trichotomy ω (sonicOmega0 γ y_star) with hlt | heq | hgt
    · have hlt_y := hanti hω hω₀_pos hlt
      rw [hy_eq₀, ← hy_eq] at hlt_y
      exact absurd hlt_y (lt_irrefl _)
    · exact heq
    · have hgt_y := hanti hω₀_pos hω hgt
      rw [hy_eq₀, ← hy_eq] at hgt_y
      exact absurd hgt_y (lt_irrefl _)
  exact Prod.ext (by rw [hρ_eq, hω_eq, sonicRho0_def]) hω_eq

/-- `sonicOmega0 γ` is strictly decreasing on $[y_f(\gamma), y_F(\gamma)]$. -/
theorem sonicOmega0_strictAntiOn {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    StrictAntiOn (sonicOmega0 γ) (Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hnot
  have hle : sonicOmega0 γ y₁ ≤ sonicOmega0 γ y₂ := le_of_not_gt hnot
  have hsub : Set.Icc (friedmanOmega γ) (farFieldOmega γ) ⊆ Set.Ioi 0 := fun x hx ↦
    lt_of_lt_of_le (friedmanOmega_pos hγ2) hx.1
  have hanti : AntitoneOn (sonicPointOfOmega γ) (Set.Icc (friedmanOmega γ) (farFieldOmega γ)) :=
    ((sonicPointOfOmega_strictAntiOn hγ1 hγ2).mono hsub).antitoneOn
  have h1 := sonicOmega0_mem_Icc hγ1 hγ2 hy₁
  have h2 := sonicOmega0_mem_Icc hγ1 hγ2 hy₂
  have hle_y := hanti h1 h2 hle
  rw [sonicPointOfOmega_sonicOmega0 hγ1 hγ2 hy₁,
    sonicPointOfOmega_sonicOmega0 hγ1 hγ2 hy₂] at hle_y
  linarith

/-- Order isomorphism (reversing order) between $[\omega_F, \omega_f]$ and $[y_f, y_F]ᵒᵈ$
induced by $\omega \mapsto y_*(\omega)$ and $y_* \mapsto \omega_0(y_*)$. -/
def sonicPointOrderIso {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    Set.Icc (friedmanOmega γ) (farFieldOmega γ) ≃o
      (Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ))ᵒᵈ where
  toFun ω := OrderDual.toDual ⟨sonicPointOfOmega γ ω.1, by
    have hsub : Set.Icc (friedmanOmega γ) (farFieldOmega γ) ⊆ Set.Ioi 0 := fun x hx ↦
      lt_of_lt_of_le (friedmanOmega_pos hγ2) hx.1
    have hanti := ((sonicPointOfOmega_strictAntiOn hγ1 hγ2).mono hsub).antitoneOn
    rw [← sonicPointOfOmega_farField hγ1 hγ2, ← sonicPointOfOmega_friedman hγ1 hγ2]
    exact ⟨hanti ω.2 ⟨(friedmanOmega_lt_farFieldOmega γ).le, le_rfl⟩ ω.2.2,
      hanti ⟨le_rfl, (friedmanOmega_lt_farFieldOmega γ).le⟩ ω.2 ω.2.1⟩⟩
  invFun y := ⟨sonicOmega0 γ (OrderDual.ofDual y).1,
    sonicOmega0_mem_Icc hγ1 hγ2 (OrderDual.ofDual y).2⟩
  left_inv ω := Subtype.ext (sonicOmega0_sonicPointOfOmega hγ1 hγ2 ω.2)
  right_inv y := by
    apply OrderDual.ofDual.injective
    exact Subtype.ext (sonicPointOfOmega_sonicOmega0 hγ1 hγ2 (OrderDual.ofDual y).2)
  map_rel_iff' {ω₁ ω₂} := by
    have hsub : Set.Icc (friedmanOmega γ) (farFieldOmega γ) ⊆ Set.Ioi 0 := fun x hx ↦
      lt_of_lt_of_le (friedmanOmega_pos hγ2) hx.1
    have hanti := (sonicPointOfOmega_strictAntiOn hγ1 hγ2).mono hsub
    change sonicPointOfOmega γ ω₂.1 ≤ sonicPointOfOmega γ ω₁.1 ↔ ω₁.1 ≤ ω₂.1
    exact hanti.le_iff_ge ω₂.2 ω₁.2

/-- `sonicOmega0 γ` is continuous on $[y_f(\gamma), y_F(\gamma)]$. -/
theorem sonicOmega0_continuousOn {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ContinuousOn (sonicOmega0 γ) (Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) := by
  let e : (Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) ≃o
      (Set.Icc (friedmanOmega γ) (farFieldOmega γ))ᵒᵈ :=
    (sonicPointOrderIso hγ1 hγ2).symm.dual
  have he_cont : Continuous e := e.continuous
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp (continuous_ofDual.comp he_cont)

/-- `sonicRho0 γ` is continuous on $[y_f(\gamma), y_F(\gamma)]$. -/
theorem sonicRho0_continuousOn {γ : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 4 / 3) :
    ContinuousOn (sonicRho0 γ) (Set.Icc (farFieldSonicPoint γ) (friedmanSonicPoint γ)) := by
  refine (sonicDensityOfOmega_continuousOn γ).comp (sonicOmega0_continuousOn hγ1 hγ2) ?_
  intro y hy
  exact sonicOmega0_pos hγ1 hγ2 hy

end SonicLevelSet

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness for `IsClearedEulerPoissonSolOn` and `IsSonicPoint`: the explicit Friedman
solution on $\mathbb{R}$ at $\gamma = 7/6$ has a sonic point at $y_F(7/6)$. -/
theorem witness_friedman_clearedSol_and_sonic :
    IsClearedEulerPoissonSolOn (7 / 6) Set.univ (fun _ ↦ friedmanRho)
      (fun _ ↦ friedmanOmega (7 / 6)) ∧
    IsSonicPoint (7 / 6) (friedmanSonicPoint (7 / 6)) (fun _ ↦ friedmanRho)
      (fun _ ↦ friedmanOmega (7 / 6)) :=
  ⟨isClearedEulerPoissonSolOn_friedman (by norm_num),
    isSonicPoint_friedman (by norm_num) (by norm_num)⟩

/-- Negative witness for `IsSonicPoint` and positive witness for `IsSubsonicOn` /
`IsEulerPoissonSolOn`: at $y \in (0, y_F(7/6))$, the Friedman solution is strictly subsonic
and solves the non-sonic Euler-Poisson ODE system; hence it is not sonic at $y = y_F(7/6) / 2$. -/
theorem witness_friedman_subsonic_not_sonic :
    IsSubsonicOn (7 / 6) (Set.Ioo 0 (friedmanSonicPoint (7 / 6)))
      (fun _ ↦ friedmanRho) (fun _ ↦ friedmanOmega (7 / 6)) ∧
    IsEulerPoissonSolOn (7 / 6) (Set.Ioo 0 (friedmanSonicPoint (7 / 6)))
      (fun _ ↦ friedmanRho) (fun _ ↦ friedmanOmega (7 / 6)) ∧
    ¬ IsSonicPoint (7 / 6) (friedmanSonicPoint (7 / 6) / 2)
      (fun _ ↦ friedmanRho) (fun _ ↦ friedmanOmega (7 / 6)) := by
  have hyF : 0 < friedmanSonicPoint (7 / 6) := friedmanSonicPoint_pos (by norm_num) (by norm_num)
  have hωpos : 0 < friedmanOmega (7 / 6) := friedmanOmega_pos (by norm_num)
  have hsonic := isSonicPoint_friedman (γ := 7 / 6) (by norm_num) (by norm_num)
  rw [isSonicPoint_iff, epG_def, sub_eq_zero] at hsonic
  have hsub : IsSubsonicOn (7 / 6) (Set.Ioo 0 (friedmanSonicPoint (7 / 6)))
      (fun _ ↦ friedmanRho) (fun _ ↦ friedmanOmega (7 / 6)) := by
    intro y hy
    rw [epG_def, hsonic]
    have hy1 : 0 < y := hy.1
    have hy2 : y < friedmanSonicPoint (7 / 6) := hy.2
    have hsq : y ^ 2 < friedmanSonicPoint (7 / 6) ^ 2 := by nlinarith
    have hmul : y ^ 2 * friedmanOmega (7 / 6) ^ 2 <
        friedmanSonicPoint (7 / 6) ^ 2 * friedmanOmega (7 / 6) ^ 2 :=
      mul_lt_mul_of_pos_right hsq (sq_pos_of_pos hωpos)
    linarith
  have hsol : IsEulerPoissonSolOn (7 / 6) (Set.Ioo 0 (friedmanSonicPoint (7 / 6)))
      (fun _ ↦ friedmanRho) (fun _ ↦ friedmanOmega (7 / 6)) :=
    ((isClearedEulerPoissonSolOn_friedman (γ := 7 / 6) (by norm_num)).mono
      (Set.subset_univ _)).to_nonSonic
      (fun _ hy ↦ hy.1.ne') (fun y hy ↦ (hsub y hy).ne')
  have hnot_sonic : ¬ IsSonicPoint (7 / 6) (friedmanSonicPoint (7 / 6) / 2)
      (fun _ ↦ friedmanRho) (fun _ ↦ friedmanOmega (7 / 6)) := by
    have hpos := hsub (friedmanSonicPoint (7 / 6) / 2) ⟨by linarith, by linarith⟩
    rw [isSonicPoint_iff]
    exact hpos.ne'
  exact ⟨hsub, hsol, hnot_sonic⟩

/-- Positive witness for `IsSupersonicOn` and negative witness for `IsSubsonicOn`: for
$y > y_F(7/6)$, the Friedman solution is strictly supersonic (hence not subsonic). -/
theorem witness_friedman_supersonic_not_subsonic :
    IsSupersonicOn (7 / 6) (Set.Ioi (friedmanSonicPoint (7 / 6)))
      (fun _ ↦ friedmanRho) (fun _ ↦ friedmanOmega (7 / 6)) ∧
    ¬ IsSubsonicOn (7 / 6) (Set.Ioi (friedmanSonicPoint (7 / 6)))
      (fun _ ↦ friedmanRho) (fun _ ↦ friedmanOmega (7 / 6)) := by
  have hyF : 0 < friedmanSonicPoint (7 / 6) := friedmanSonicPoint_pos (by norm_num) (by norm_num)
  have hωpos : 0 < friedmanOmega (7 / 6) := friedmanOmega_pos (by norm_num)
  have hsonic := isSonicPoint_friedman (γ := 7 / 6) (by norm_num) (by norm_num)
  rw [isSonicPoint_iff, epG_def, sub_eq_zero] at hsonic
  have hsup : IsSupersonicOn (7 / 6) (Set.Ioi (friedmanSonicPoint (7 / 6)))
      (fun _ ↦ friedmanRho) (fun _ ↦ friedmanOmega (7 / 6)) := by
    intro y hy
    rw [epG_def, hsonic]
    have hygt : friedmanSonicPoint (7 / 6) < y := hy
    have hsq : friedmanSonicPoint (7 / 6) ^ 2 < y ^ 2 := by nlinarith
    have hmul : friedmanSonicPoint (7 / 6) ^ 2 * friedmanOmega (7 / 6) ^ 2 <
        y ^ 2 * friedmanOmega (7 / 6) ^ 2 :=
      mul_lt_mul_of_pos_right hsq (sq_pos_of_pos hωpos)
    linarith
  have hnotsub : ¬ IsSubsonicOn (7 / 6) (Set.Ioi (friedmanSonicPoint (7 / 6)))
      (fun _ ↦ friedmanRho) (fun _ ↦ friedmanOmega (7 / 6)) := by
    intro hsub
    have hmem : friedmanSonicPoint (7 / 6) + 1 ∈ Set.Ioi (friedmanSonicPoint (7 / 6)) := by
      change friedmanSonicPoint (7 / 6) < friedmanSonicPoint (7 / 6) + 1
      linarith
    have h1 := hsup (friedmanSonicPoint (7 / 6) + 1) hmem
    have h2 := hsub (friedmanSonicPoint (7 / 6) + 1) hmem
    linarith
  exact ⟨hsup, hnotsub⟩

/-- Positive witness for `IsYahilSol` (the explicit Friedman solution on $[0, \infty)$) and
negative witnesses for `IsYahilSol` and `IsClearedEulerPoissonSolOn`. -/
theorem witness_yahil_pos_and_neg :
    IsYahilSol (7 / 6) (Set.Ici 0) (fun _ ↦ friedmanRho) (fun _ ↦ friedmanOmega (7 / 6)) ∧
    ¬ IsYahilSol (7 / 6) (Set.Ioi 0) (farFieldRho (7 / 6)) (fun _ ↦ farFieldOmega (7 / 6)) ∧
    ¬ IsClearedEulerPoissonSolOn (7 / 6) (Set.Ioi 0) (fun _ ↦ 1) (fun _ ↦ 2 - 7 / 6) := by
  have hyF : 0 < friedmanSonicPoint (7 / 6) := friedmanSonicPoint_pos (by norm_num) (by norm_num)
  have hωpos : 0 < friedmanOmega (7 / 6) := friedmanOmega_pos (by norm_num)
  have hsonic := isSonicPoint_friedman (γ := 7 / 6) (by norm_num) (by norm_num)
  have hF_yahil :
      IsYahilSol (7 / 6) (Set.Ici 0) (fun _ ↦ friedmanRho) (fun _ ↦ friedmanOmega (7 / 6)) := by
    refine ⟨(isClearedEulerPoissonSolOn_friedman (γ := 7 / 6) (by norm_num)).mono
      (Set.subset_univ _),
      ⟨friedmanSonicPoint (7 / 6), ⟨hyF.le, hyF, hsonic⟩, ?_⟩,
      fun _ _ ↦ friedmanRho_pos, fun y hy hyne ↦ ?_⟩
    · rintro y ⟨_, hypos, hGy⟩
      rw [isSonicPoint_iff, epG_def, sub_eq_zero] at hGy
      rw [isSonicPoint_iff, epG_def, sub_eq_zero] at hsonic
      have hsq : y ^ 2 = friedmanSonicPoint (7 / 6) ^ 2 := by
        have hmul : y ^ 2 * friedmanOmega (7 / 6) ^ 2 =
            friedmanSonicPoint (7 / 6) ^ 2 * friedmanOmega (7 / 6) ^ 2 := by
          linarith
        exact mul_right_cancel₀ (sq_pos_of_pos hωpos).ne' hmul
      nlinarith [sq_nonneg (y - friedmanSonicPoint (7 / 6))]
    · rw [selfSimilarVelocity_def, friedmanOmega_def]
      have hy_pos : 0 < y := lt_of_le_of_ne hy hyne.symm
      nlinarith
  have hf_not_yahil :
      ¬ IsYahilSol (7 / 6) (Set.Ioi 0) (farFieldRho (7 / 6)) (fun _ ↦ farFieldOmega (7 / 6)) := by
    intro h
    have hvel := h.2.2.2 1 (show (0 : ℝ) < 1 by norm_num) one_ne_zero
    rw [selfSimilarVelocity_def, farFieldOmega_def, sub_self, mul_zero] at hvel
    exact lt_irrefl 0 hvel
  have hconst_not_sol :
      ¬ IsClearedEulerPoissonSolOn (7 / 6) (Set.Ioi 0) (fun _ ↦ 1) (fun _ ↦ 2 - 7 / 6) := by
    intro h
    rcases h.2.2 1 (show (0 : ℝ) < 1 by norm_num) with ⟨_, dρ, _, hdρ, _, hEq, _⟩
    have hd0 : dρ = 0 := by
      have hd_at : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) dρ 1 :=
        hdρ.hasDerivAt (Ioi_mem_nhds (by norm_num))
      exact hd_at.unique (hasDerivAt_const 1 1)
    rw [hd0, mul_zero, epRhoClearedRHS_def] at hEq
    dsimp only at hEq
    rw [one_mul, one_mul, epH_def] at hEq
    have hnum : (4 : ℝ) - 3 * (7 / 6) = 1 / 2 := by norm_num
    rw [hnum] at hEq
    have hpi_lt : π < 1 := by linarith
    linarith [Real.pi_gt_three]
  exact ⟨hF_yahil, hf_not_yahil, hconst_not_sol⟩

end Witnesses

end Papers.arxiv_2107_12056

