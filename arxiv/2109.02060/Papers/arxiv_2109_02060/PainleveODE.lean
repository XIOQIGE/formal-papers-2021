module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andronikos Paliathanasis, "Periodic solutions from Lie symmetries for the generalized Chen-Lee-Liu
equation", arXiv:2109.02060 (v1), https://arxiv.org/abs/2109.02060. Original paper copyright (c)
2021 Andronikos Paliathanasis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Singularity Analysis (ARS Algorithm) for the Reduced Chen-Lee-Liu ODE

Formalizes the complete Ablowitz-Ramani-Segur (ARS) singularity analysis of the autonomous
reduced ODE arising from the static ($X_1$) and traveling-wave ($X_1 + \alpha X_2$) Lie-symmetry
reductions of the generalized Chen-Lee-Liu (gCLL) equation:
$$\varrho''(x) + \frac{3}{4} \delta^2 \varrho(x)^5 - 2 A \varrho(x)^3
  + C \varrho(x) - \frac{c_1^2}{\varrho(x)^3} = 0,$$
where $A = 1$ for the static reduction and $A = 1 + \alpha \delta$ for the traveling-wave
reduction.

Substituting the Puiseux ansatz $\varrho(x) = x^{-1/2} f(x)$ with $f \in \mathbb{C}\llbracket x
\rrbracket$ (`PowerSeries ℂ`) and clearing the denominator $x^{-5/2} f(x)^{-3}$ yields the exact
polynomial differential operator `reducedODEOp` on `PowerSeries ℂ`. We prove all three
steps of the ARS algorithm, including all-orders existence and uniqueness of the formal Painlevé
series for arbitrary leading branch $\varrho_0$ (with $\delta^2 \varrho_0^4 = -1$) and arbitrary
resonance constant $\varrho_3$.

## Main declarations

- `eulerHalfDeriv`, `reducedODEOp`: shifted Euler operator and polynomial differential operator on
  `PowerSeries ℂ` for the reduced autonomous gCLL ODE.
- `ars_leading_order_iff`, `leading_sq_iff`, `coeff_zero_reducedODEOp_eq_zero_iff`: Step 1
  leading-order balance ($p = -1/2$, $\delta^2 \varrho_0^4 = -1$, equivalently
  $\varrho_0^2 = \pm i / \delta$).
- `resonancePoly`, `resonancePoly_factor`, `resonancePoly_eq_zero_iff`: Step 2 resonance
  polynomial $(S + 1)(S - 3)$ and resonances $S = -1, 3$.
- `coeff_one_eq_of_reducedODEOp`, `coeff_two_eq_of_reducedODEOp`, `paper_rho2_coeff_discrepancy`:
  exact first and second Laurent/Puiseux coefficients and explicit refutation of the source
  numerator `9 A² - 8 C δ` (missing a factor of `δ`).
- `coeff_three_reducedODEOp_eq_zero`: Step 3 exact resonance compatibility identity at $S = 3$ for
  every free integration constant $\varrho_3 \in \mathbb{C}$.
- `painleveSeries`, `reducedODEOp_painleveSeries`, `eq_painleveSeries_of_reducedODEOp`,
  `existsUnique_painleveSeries`: all-orders formal Painlevé series existence and uniqueness in
  `PowerSeries ℂ`, together with static ($A = 1$) and traveling-wave ($A = 1 + \alpha \delta$)
  specializations.

## Source correspondence

Corresponds to `draftCCL.tex` (arXiv:2109.02060v1):
- Static reduced ODE (`\label{gc.09}`, lines 306–308) and its ARS analysis (`\label{gc.11}`,
  lines 335–364).
- Traveling-wave reduced ODE (`\label{gc.14}`, lines 389–392) and its ARS analysis
  (lines 415–429).
- Appendix C: Singularity analysis (`\label{ap3}`, lines 675–691).

## Formalization Notes

In `draftCCL.tex` (arXiv:2109.02060v1), the displayed formulas for
$\varrho_2$ in the static case (lines 358–360) and the traveling-wave case (lines 425–427) have
numerator $9 A^2 - 8 C \delta$ in place of $9 A^2 - 8 C \delta^2$ (missing one power of $\delta$
in the $C$ term). This discrepancy is verified in `paper_rho2_coeff_discrepancy` and repaired in
`coeff_two_eq_of_reducedODEOp` and `painleveSeries`.
-/

namespace Papers.arxiv_2109_02060

noncomputable section

open PowerSeries

section OperatorDefs
public section

/-- The shifted Euler differential operator acting on `f ∈ PowerSeries ℂ` by multiplying the
`n`-th coefficient by `(n - 1/2)(n - 3/2)`. Under the Puiseux substitution
`ϱ(x) = x^(-1/2) * f(x)`, `x^(5/2) * ϱ''(x)` equals `eulerHalfDeriv f`. -/
def eulerHalfDeriv (f : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ (((n : ℂ) - 1 / 2) * ((n : ℂ) - 3 / 2)) * PowerSeries.coeff n f

/-- Evaluation of the `n`-th coefficient of `eulerHalfDeriv f`. -/
@[simp] theorem coeff_eulerHalfDeriv (n : ℕ) (f : PowerSeries ℂ) :
    PowerSeries.coeff n (eulerHalfDeriv f) =
      (((n : ℂ) - 1 / 2) * ((n : ℂ) - 3 / 2)) * PowerSeries.coeff n f := by
  simp [eulerHalfDeriv]

/-- Polynomial differential operator on `PowerSeries ℂ` obtained by substituting
`ϱ(x) = x^(-1/2) * f(x)` into the reduced autonomous generalized Chen-Lee-Liu ODE
`ϱ'' + (3/4) δ² ϱ⁵ - 2 A ϱ³ + C ϱ - c₁² ϱ⁻³ = 0` and multiplying by `x^(5/2) * f(x)^3`.
Here `A = 1` gives the static reduction and `A = 1 + α * δ` gives the traveling-wave reduction. -/
def reducedODEOp (δ A C c₁ : ℂ) (f : PowerSeries ℂ) : PowerSeries ℂ :=
  f ^ 3 * eulerHalfDeriv f + ((3 / 4 : ℂ) * δ ^ 2) • f ^ 8
    - (2 * A) • (PowerSeries.X * f ^ 6)
    + C • (PowerSeries.X ^ 2 * f ^ 4) - (c₁ ^ 2) • PowerSeries.X ^ 4

/-- Unfolding identity for `reducedODEOp`. -/
theorem reducedODEOp_def (δ A C c₁ : ℂ) (f : PowerSeries ℂ) :
    reducedODEOp δ A C c₁ f =
      f ^ 3 * eulerHalfDeriv f + ((3 / 4 : ℂ) * δ ^ 2) • f ^ 8
        - (2 * A) • (PowerSeries.X * f ^ 6)
        + C • (PowerSeries.X ^ 2 * f ^ 4) - (c₁ ^ 2) • PowerSeries.X ^ 4 := by rfl

/-- Step 2 resonance polynomial obtained by linearizing the leading-order balance
`ϱ'' + (3/4) δ² ϱ⁵ = 0` around `r₀ x^(-1/2) + m x^(-1/2 + S)` with `δ² r₀⁴ = -1`. -/
def resonancePoly (S : ℂ) : ℂ :=
  (S - 1 / 2) * (S - 3 / 2) - 15 / 4

/-- Unfolding identity for `resonancePoly`. -/
theorem resonancePoly_def (S : ℂ) :
    resonancePoly S = (S - 1 / 2) * (S - 3 / 2) - 15 / 4 := by rfl

end
end OperatorDefs

section Step1And2
public section

/-- **ARS Step 1 (leading-order balance)**: balancing the dominant terms `ϱ''` and `(3/4) δ² ϱ⁵`
for a leading monomial `r₀ x^p` (`r₀ ≠ 0`) forces `p = -1/2` and `δ² r₀⁴ = -1`. -/
theorem ars_leading_order_iff {δ r₀ : ℂ} {p : ℝ} (hr₀ : r₀ ≠ 0) :
    (p - 2 = 5 * p ∧ ((p : ℂ) * ((p : ℂ) - 1) * r₀ + (3 / 4 : ℂ) * δ ^ 2 * r₀ ^ 5 = 0)) ↔
      p = -1 / 2 ∧ δ ^ 2 * r₀ ^ 4 = -1 := by
  constructor
  · rintro ⟨hp, hbal⟩
    have hp' : p = -1 / 2 := by linarith
    refine ⟨hp', ?_⟩; subst hp'
    have hmul : r₀ * (3 / 4 * (δ ^ 2 * r₀ ^ 4 + 1)) = 0 := by
      push_cast at hbal; linear_combination hbal
    have hzero := (mul_eq_zero.mp hmul).resolve_left hr₀
    have hsum := (mul_eq_zero.mp hzero).resolve_left (by norm_num : (3 / 4 : ℂ) ≠ 0)
    linear_combination hsum
  · rintro ⟨rfl, hrel⟩
    refine ⟨by norm_num, ?_⟩; push_cast
    linear_combination (3 / 4 : ℂ) * r₀ * hrel

/-- Equivalent characterization of the leading-order algebraic relation `δ² r₀⁴ = -1` as
`r₀² = ± i / δ` when `δ ≠ 0`. -/
theorem leading_sq_iff {δ r₀ : ℂ} (hδ : δ ≠ 0) :
    δ ^ 2 * r₀ ^ 4 = -1 ↔ r₀ ^ 2 = Complex.I / δ ∨ r₀ ^ 2 = -(Complex.I / δ) := by
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  constructor
  · intro h
    have hfac : (δ * r₀ ^ 2 - Complex.I) * (δ * r₀ ^ 2 + Complex.I) = 0 := by
      linear_combination h - hi
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; field_simp [hδ]; linear_combination h1
    · right; field_simp [hδ]; linear_combination h2
  · rintro (h | h)
    · have h1 : δ * r₀ ^ 2 = Complex.I := by rw [h]; field_simp [hδ]
      linear_combination (δ * r₀ ^ 2 + Complex.I) * h1 + hi
    · have h2 : δ * r₀ ^ 2 = -Complex.I := by rw [h]; field_simp [hδ]
      linear_combination (δ * r₀ ^ 2 - Complex.I) * h2 + hi

/-- Constant-term formula for `reducedODEOp δ A C c₁ f`. -/
theorem coeff_zero_reducedODEOp (δ A C c₁ : ℂ) (f : PowerSeries ℂ) :
    PowerSeries.coeff 0 (reducedODEOp δ A C c₁ f) =
      (3 / 4 : ℂ) * (PowerSeries.coeff 0 f) ^ 4 * (1 + δ ^ 2 * (PowerSeries.coeff 0 f) ^ 4) := by
  simp only [reducedODEOp, map_sub, map_add, coeff_smul, smul_eq_mul, coeff_zero_eq_constantCoeff,
    map_mul, map_pow, constantCoeff_X, zero_mul, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 4 ≠ 0), mul_zero, sub_zero, add_zero]
  rw [← coeff_zero_eq_constantCoeff_apply (eulerHalfDeriv f), coeff_eulerHalfDeriv,
    coeff_zero_eq_constantCoeff_apply]
  simp only [Nat.cast_zero]
  ring

/-- **ARS Step 1 (operator zeroth-order balance)**: for `f` with nonzero leading coefficient
`f₀ = coeff 0 f ≠ 0`, the constant term of `reducedODEOp δ A C c₁ f` vanishes if and only if
`δ² f₀⁴ = -1`. -/
theorem coeff_zero_reducedODEOp_eq_zero_iff (δ A C c₁ : ℂ) (f : PowerSeries ℂ)
    (hf₀ : PowerSeries.coeff 0 f ≠ 0) :
    PowerSeries.coeff 0 (reducedODEOp δ A C c₁ f) = 0 ↔
      δ ^ 2 * (PowerSeries.coeff 0 f) ^ 4 = -1 := by
  rw [coeff_zero_reducedODEOp]
  have hpre : (3 / 4 : ℂ) * (PowerSeries.coeff 0 f) ^ 4 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 4 hf₀)
  constructor
  · intro h
    linear_combination (mul_eq_zero.mp h).resolve_left hpre
  · intro h
    rw [show 1 + δ ^ 2 * (PowerSeries.coeff 0 f) ^ 4 = 0 by linear_combination h, mul_zero]

/-- **ARS Step 2 (factorization of the resonance polynomial)**:
`(S - 1/2)(S - 3/2) - 15/4 = (S + 1)(S - 3)`. -/
theorem resonancePoly_factor (S : ℂ) :
    resonancePoly S = (S + 1) * (S - 3) := by
  rw [resonancePoly]
  ring

/-- **ARS Step 2 (resonances)**: the resonances of the reduced gCLL ODE are precisely
`S = -1` (corresponding to the movable singularity position `x₀`) and `S = 3` (corresponding
to the free integration constant `ϱ₃`). -/
theorem resonancePoly_eq_zero_iff (S : ℂ) :
    resonancePoly S = 0 ↔ S = -1 ∨ S = 3 := by
  rw [resonancePoly_factor, mul_eq_zero]
  constructor
  · rintro (h | h)
    · left; linear_combination h
    · right; linear_combination h
  · rintro (rfl | rfl)
    · left; ring
    · right; ring

/-- For every natural number `n ≥ 4`, the resonance polynomial `resonancePoly n` is nonzero. -/
theorem resonancePoly_natCast_ne_zero {n : ℕ} (hn : 4 ≤ n) :
    resonancePoly (n : ℂ) ≠ 0 := by
  rw [ne_eq, resonancePoly_eq_zero_iff]
  rintro (h | h)
  · have h1 : ((n + 1 : ℕ) : ℂ) = 0 := by push_cast; linear_combination h
    exact Nat.succ_ne_zero n (Nat.cast_eq_zero.mp h1)
  · have : n = 3 := Nat.cast_injective (by simpa using h : (n : ℂ) = ((3 : ℕ) : ℂ))
    omega

end

end Step1And2

section LowOrderCoefficients

private lemma coeff_mul_one (f g : PowerSeries ℂ) :
    coeff 1 (f * g) = coeff 0 f * coeff 1 g + coeff 1 f * coeff 0 g := by
  rw [coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide]; simp

private lemma coeff_mul_two (f g : PowerSeries ℂ) :
    coeff 2 (f * g) =
      coeff 0 f * coeff 2 g + coeff 1 f * coeff 1 g + coeff 2 f * coeff 0 g := by
  rw [coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]
  simp [add_assoc]

private lemma coeff_mul_three (f g : PowerSeries ℂ) :
    coeff 3 (f * g) =
      coeff 0 f * coeff 3 g + coeff 1 f * coeff 2 g
        + coeff 2 f * coeff 1 g + coeff 3 f * coeff 0 g := by
  rw [coeff_mul, show Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} by decide]
  simp [add_assoc]

private lemma coeff_zero_pow (f : PowerSeries ℂ) (k : ℕ) :
    coeff 0 (f ^ k) = (coeff 0 f) ^ k := by
  simp only [coeff_zero_eq_constantCoeff, map_pow]

private lemma coeff_one_pow (f : PowerSeries ℂ) (k : ℕ) :
    coeff 1 (f ^ k) = (k : ℂ) * (coeff 0 f) ^ (k - 1) * coeff 1 f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, coeff_mul_one, coeff_zero_pow, ih]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ (coeff 0 f) m]; ring

private lemma coeff_two_pow (f : PowerSeries ℂ) (k : ℕ) :
    coeff 2 (f ^ k) =
      (k : ℂ) * (coeff 0 f) ^ (k - 1) * coeff 2 f
        + ((k : ℂ) * ((k : ℂ) - 1) / 2) * (coeff 0 f) ^ (k - 2) * (coeff 1 f) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, coeff_mul_two, coeff_zero_pow, coeff_one_pow, ih]
    rcases k with _ | _ | m
    · simp
    · simp; ring
    · rw [show m + 1 + 1 - 1 = m + 1 by omega, show m + 1 + 1 - 2 = m by omega,
        show m + 1 + 1 + 1 - 1 = m + 2 by omega, show m + 1 + 1 + 1 - 2 = m + 1 by omega,
        pow_succ (coeff 0 f) m, pow_succ (coeff 0 f) (m + 1)]
      push_cast; ring

private lemma coeff_three_pow (f : PowerSeries ℂ) (k : ℕ) :
    coeff 3 (f ^ k) =
      (k : ℂ) * (coeff 0 f) ^ (k - 1) * coeff 3 f
        + ((k : ℂ) * ((k : ℂ) - 1)) * (coeff 0 f) ^ (k - 2) * coeff 1 f * coeff 2 f
        + ((k : ℂ) * ((k : ℂ) - 1) * ((k : ℂ) - 2) / 6) * (coeff 0 f) ^ (k - 3)
            * (coeff 1 f) ^ 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, coeff_mul_three, coeff_zero_pow, coeff_one_pow, coeff_two_pow, ih]
    rcases k with _ | _ | _ | m
    · simp
    · simp; ring
    · simp; ring
    · rw [show m + 1 + 1 + 1 - 1 = m + 2 by omega, show m + 1 + 1 + 1 - 2 = m + 1 by omega,
        show m + 1 + 1 + 1 - 3 = m by omega, show m + 1 + 1 + 1 + 1 - 1 = m + 3 by omega,
        show m + 1 + 1 + 1 + 1 - 2 = m + 2 by omega, show m + 1 + 1 + 1 + 1 - 3 = m + 1 by omega,
        pow_succ (coeff 0 f) m, pow_succ (coeff 0 f) (m + 1), pow_succ (coeff 0 f) (m + 2)]
      push_cast; ring

private lemma coeff_one_reducedODEOp (δ A C c₁ : ℂ) (f : PowerSeries ℂ) :
    coeff 1 (reducedODEOp δ A C c₁ f) =
      (coeff 0 f) ^ 3 * (2 + 6 * (δ ^ 2 * (coeff 0 f) ^ 4)) * coeff 1 f
        - 2 * A * (coeff 0 f) ^ 6 := by
  simp only [reducedODEOp, map_sub, map_add, coeff_smul, smul_eq_mul, coeff_X_pow]
  have hX1 : coeff 1 (X * f ^ 6) = coeff 0 (f ^ 6) := coeff_succ_X_mul 0 (f ^ 6)
  have hX2 : coeff 1 (X ^ 2 * f ^ 4) = 0 := by rw [coeff_X_pow_mul']; norm_num
  rw [hX1, hX2, coeff_mul_one, coeff_eulerHalfDeriv, coeff_eulerHalfDeriv,
    coeff_zero_pow, coeff_zero_pow, coeff_one_pow, coeff_one_pow]
  norm_num; ring

private lemma coeff_two_reducedODEOp (δ A C c₁ : ℂ) (f : PowerSeries ℂ) :
    coeff 2 (reducedODEOp δ A C c₁ f) =
      (coeff 0 f) ^ 3 * (3 + 6 * (δ ^ 2 * (coeff 0 f) ^ 4)) * coeff 2 f
        + (coeff 0 f) ^ 2 * (3 / 2 + 21 * (δ ^ 2 * (coeff 0 f) ^ 4)) * (coeff 1 f) ^ 2
        - 12 * A * (coeff 0 f) ^ 5 * coeff 1 f
        + C * (coeff 0 f) ^ 4 := by
  simp only [reducedODEOp, map_sub, map_add, coeff_smul, smul_eq_mul, coeff_X_pow]
  have hX1 : coeff 2 (X * f ^ 6) = coeff 1 (f ^ 6) := coeff_succ_X_mul 1 (f ^ 6)
  have hX2 : coeff 2 (X ^ 2 * f ^ 4) = coeff 0 (f ^ 4) := coeff_X_pow_mul (f ^ 4) 2 0
  rw [hX1, hX2, coeff_mul_two, coeff_eulerHalfDeriv, coeff_eulerHalfDeriv, coeff_eulerHalfDeriv,
    coeff_zero_pow, coeff_zero_pow, coeff_one_pow, coeff_one_pow, coeff_two_pow, coeff_two_pow]
  norm_num; ring

private lemma coeff_three_reducedODEOp (δ A C c₁ : ℂ) (f : PowerSeries ℂ) :
    coeff 3 (reducedODEOp δ A C c₁ f) =
      (coeff 0 f) ^ 3 * (6 + 6 * (δ ^ 2 * (coeff 0 f) ^ 4)) * coeff 3 f
        + (coeff 0 f) ^ 2 * (6 + 42 * (δ ^ 2 * (coeff 0 f) ^ 4)) * coeff 1 f * coeff 2 f
        + coeff 0 f * (42 * (δ ^ 2 * (coeff 0 f) ^ 4)) * (coeff 1 f) ^ 3
        - 12 * A * (coeff 0 f) ^ 5 * coeff 2 f
        - 30 * A * (coeff 0 f) ^ 4 * (coeff 1 f) ^ 2
        + 4 * C * (coeff 0 f) ^ 3 * coeff 1 f := by
  simp only [reducedODEOp, map_sub, map_add, coeff_smul, smul_eq_mul, coeff_X_pow]
  have hX1 : coeff 3 (X * f ^ 6) = coeff 2 (f ^ 6) := coeff_succ_X_mul 2 (f ^ 6)
  have hX2 : coeff 3 (X ^ 2 * f ^ 4) = coeff 1 (f ^ 4) := coeff_X_pow_mul (f ^ 4) 2 1
  rw [hX1, hX2, coeff_mul_three, coeff_eulerHalfDeriv, coeff_eulerHalfDeriv, coeff_eulerHalfDeriv,
    coeff_eulerHalfDeriv, coeff_zero_pow, coeff_one_pow, coeff_one_pow, coeff_two_pow,
    coeff_two_pow, coeff_three_pow, coeff_three_pow]
  norm_num; ring

public section

/-- Exact first-order Laurent/Puiseux coefficient `ϱ₁ = -(1/2) A r₀³` forced by vanishing of the
`n = 1` coefficient of `reducedODEOp δ A C c₁ f` when `δ² r₀⁴ = -1`. -/
theorem coeff_one_eq_of_reducedODEOp {δ A C c₁ : ℂ} {f : PowerSeries ℂ}
    (hbal : δ ^ 2 * (PowerSeries.coeff 0 f) ^ 4 = -1)
    (h1 : PowerSeries.coeff 1 (reducedODEOp δ A C c₁ f) = 0) :
    PowerSeries.coeff 1 f = -(1 / 2 : ℂ) * A * (PowerSeries.coeff 0 f) ^ 3 := by
  have hr₀ : coeff 0 f ≠ 0 := by intro h0; rw [h0] at hbal; norm_num at hbal
  rw [coeff_one_reducedODEOp, hbal] at h1
  have hfac : (coeff 0 f) ^ 3 * (-4 * (coeff 1 f + (1 / 2 : ℂ) * A * (coeff 0 f) ^ 3)) = 0 := by
    linear_combination h1
  have hlin := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 3 hr₀)
  have hsum := (mul_eq_zero.mp hlin).resolve_left (by norm_num : (-4 : ℂ) ≠ 0)
  linear_combination hsum

/-- Exact second-order Laurent/Puiseux coefficient `ϱ₂ = -((9 A² - 8 C δ²) / (24 δ²)) r₀`
forced by vanishing of the `n = 1, 2` coefficients of `reducedODEOp δ A C c₁ f` when `δ ≠ 0`
and `δ² r₀⁴ = -1`. -/
theorem coeff_two_eq_of_reducedODEOp {δ A C c₁ : ℂ} {f : PowerSeries ℂ}
    (hδ : δ ≠ 0) (hbal : δ ^ 2 * (PowerSeries.coeff 0 f) ^ 4 = -1)
    (h1 : PowerSeries.coeff 1 (reducedODEOp δ A C c₁ f) = 0)
    (h2 : PowerSeries.coeff 2 (reducedODEOp δ A C c₁ f) = 0) :
    PowerSeries.coeff 2 f =
      -((9 * A ^ 2 - 8 * C * δ ^ 2) / (24 * δ ^ 2)) * PowerSeries.coeff 0 f := by
  have hr₀ : coeff 0 f ≠ 0 := by intro h0; rw [h0] at hbal; norm_num at hbal
  have hf1 := coeff_one_eq_of_reducedODEOp hbal h1
  rw [coeff_two_reducedODEOp, hbal, hf1] at h2
  have hmul : (coeff 0 f) ^ 3 * (-3 * coeff 2 f + (9 / 8 : ℂ) * A ^ 2 * (coeff 0 f) ^ 5
      + C * coeff 0 f) = 0 := by linear_combination h2
  have hlin := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hr₀)
  have hr₀5 : δ ^ 2 * (coeff 0 f) ^ 5 = -(coeff 0 f) := by
    calc δ ^ 2 * (coeff 0 f) ^ 5 = (δ ^ 2 * (coeff 0 f) ^ 4) * coeff 0 f := by ring
      _ = -(coeff 0 f) := by rw [hbal]; ring
  have h24 : 24 * δ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hδ)
  have hmain : 24 * δ ^ 2 * coeff 2 f = -((9 * A ^ 2 - 8 * C * δ ^ 2) * coeff 0 f) := by
    linear_combination -(8 : ℂ) * δ ^ 2 * hlin + (9 : ℂ) * A ^ 2 * hr₀5
  field_simp [h24]
  linear_combination hmain

/-- Non-vacuous leading branch witness for `δ = 2`: `r₀ = (1 + i) / 2` satisfies `2² r₀⁴ = -1`. -/
theorem leading_branch_two_witness : (2 : ℂ) ^ 2 * (((1 + Complex.I) / 2) ^ 4) = -1 := by
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  have h2 : ((1 + Complex.I) / 2) ^ 2 = Complex.I / 2 := by linear_combination (1 / 4 : ℂ) * hi
  calc (2 : ℂ) ^ 2 * (((1 + Complex.I) / 2) ^ 4)
      = (2 : ℂ) ^ 2 * ((Complex.I / 2) ^ 2) := by rw [show ((1 + Complex.I) / 2) ^ 4 =
          (((1 + Complex.I) / 2) ^ 2) ^ 2 by ring, h2]
    _ = -1 := by linear_combination hi

/-- Non-vanishing order-`2` residual when `ϱ₂` uses numerator `9 A² - 8 C δ` in place of
`9 A² - 8 C δ²`: for `δ = 2, A = 1, C = 1` and any leading branch `r₀` with `2² r₀⁴ = -1`
(e.g. `r₀ = (1 + i) / 2`), the `n = 2` coefficient of `reducedODEOp 2 1 1 c₁ f` is nonzero. -/
theorem paper_rho2_coeff_discrepancy {c₁ r₀ : ℂ} {f : PowerSeries ℂ}
    (hbal : (2 : ℂ) ^ 2 * r₀ ^ 4 = -1)
    (hf0 : PowerSeries.coeff 0 f = r₀)
    (hf1 : PowerSeries.coeff 1 f = -(1 / 2 : ℂ) * 1 * r₀ ^ 3)
    (hf2 : PowerSeries.coeff 2 f =
      -((9 * (1 : ℂ) ^ 2 - 8 * 1 * 2) / (24 * (2 : ℂ) ^ 2)) * r₀) :
    PowerSeries.coeff 2 (reducedODEOp 2 1 1 c₁ f) ≠ 0 := by
  rw [coeff_two_reducedODEOp, hf0, hf1, hf2, hbal]
  have h4 : r₀ ^ 4 = -1 / 4 := by linear_combination (1 / 4 : ℂ) * hbal
  have hsplit :
      r₀ ^ 3 * (3 + 6 * -1) * (-((9 * 1 ^ 2 - 8 * 1 * 2) / (24 * 2 ^ 2)) * r₀)
        + r₀ ^ 2 * (3 / 2 + 21 * -1) * (-(1 / 2 : ℂ) * 1 * r₀ ^ 3) ^ 2
        - 12 * 1 * r₀ ^ 5 * (-(1 / 2 : ℂ) * 1 * r₀ ^ 3)
        + 1 * r₀ ^ 4
      = ((25 / 32 : ℂ) + (9 / 8 : ℂ) * r₀ ^ 4) * r₀ ^ 4 := by ring
  rw [hsplit, h4]; norm_num

/-- **ARS Step 3 (exact resonance compatibility at `S = 3`)**: for every `δ ≠ 0`, `A, C, c₁, r₀,
r₃ ∈ ℂ` with `δ² r₀⁴ = -1`, if `f` has the exact coefficients `r₀`, `-(1/2) A r₀³`,
`-((9 A² - 8 C δ²) / (24 δ²)) r₀`, and arbitrary `r₃` at orders `0, 1, 2, 3`, then the `n = 3`
coefficient of `reducedODEOp δ A C c₁ f` vanishes identically without any constraint on `r₃`. -/
theorem coeff_three_reducedODEOp_eq_zero {δ A C c₁ r₀ r₃ : ℂ} {f : PowerSeries ℂ}
    (hδ : δ ≠ 0) (hbal : δ ^ 2 * r₀ ^ 4 = -1)
    (hf0 : PowerSeries.coeff 0 f = r₀)
    (hf1 : PowerSeries.coeff 1 f = -(1 / 2 : ℂ) * A * r₀ ^ 3)
    (hf2 : PowerSeries.coeff 2 f = -((9 * A ^ 2 - 8 * C * δ ^ 2) / (24 * δ ^ 2)) * r₀)
    (hf3 : PowerSeries.coeff 3 f = r₃) :
    PowerSeries.coeff 3 (reducedODEOp δ A C c₁ f) = 0 := by
  rw [coeff_three_reducedODEOp, hf0, hf1, hf2, hf3, hbal]
  have hr₀4 : r₀ ^ 4 = -(1 / δ ^ 2) := by field_simp [hδ]; linear_combination hbal
  have hpow6 : r₀ ^ 6 = -(1 / δ ^ 2) * r₀ ^ 2 := by
    rw [show r₀ ^ 6 = r₀ ^ 4 * r₀ ^ 2 by ring, hr₀4]
  have hpow10 : r₀ ^ 10 = (1 / δ ^ 4) * r₀ ^ 2 := by
    rw [show r₀ ^ 10 = (r₀ ^ 4) ^ 2 * r₀ ^ 2 by ring, hr₀4]; ring
  have hpow :
      r₀ ^ 3 * (6 + 6 * -1) * r₃
        + r₀ ^ 2 * (6 + 42 * -1) * (-(1 / 2 : ℂ) * A * r₀ ^ 3)
            * (-((9 * A ^ 2 - 8 * C * δ ^ 2) / (24 * δ ^ 2)) * r₀)
        + r₀ * (42 * -1) * (-(1 / 2 : ℂ) * A * r₀ ^ 3) ^ 3
        - 12 * A * r₀ ^ 5 * (-((9 * A ^ 2 - 8 * C * δ ^ 2) / (24 * δ ^ 2)) * r₀)
        - 30 * A * r₀ ^ 4 * (-(1 / 2 : ℂ) * A * r₀ ^ 3) ^ 2
        + 4 * C * r₀ ^ 3 * (-(1 / 2 : ℂ) * A * r₀ ^ 3)
      = -(1 / 4 : ℂ) * A * ((9 * A ^ 2 - 8 * C * δ ^ 2) / δ ^ 2) * r₀ ^ 6
          - (9 / 4 : ℂ) * A ^ 3 * r₀ ^ 10 - 2 * C * A * r₀ ^ 6 := by ring
  rw [hpow, hpow6, hpow10]
  field_simp [hδ]; ring

end

end LowOrderCoefficients

section AllOrdersRecursion

private def truncSeries (a : ℕ → ℂ) (n : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ if k < n then a k else 0

private lemma coeff_truncSeries (a : ℕ → ℂ) (n k : ℕ) :
    coeff k (truncSeries a n) = if k < n then a k else 0 := by simp [truncSeries]

private lemma coeff_pow_congr_lt {f g : PowerSeries ℂ} {n : ℕ}
    (hfg : ∀ j < n, coeff j f = coeff j g) (m : ℕ) :
    ∀ j < n, coeff j (f ^ m) = coeff j (g ^ m) := by
  induction m with
  | zero => intro j _; simp
  | succ m ih =>
    intro j hj
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' : p.1 + p.2 = j := Finset.mem_antidiagonal.mp hp
    rw [ih p.1 (by omega), hfg p.2 (by omega)]

private lemma coeff_mul_split {f g : PowerSeries ℂ} {n : ℕ} (hn : 1 ≤ n) :
    coeff n (f * g) =
      coeff 0 f * coeff n g + coeff n f * coeff 0 g
        + coeff n (truncSeries (fun k ↦ coeff k f) n * truncSeries (fun k ↦ coeff k g) n) := by
  rw [coeff_mul, coeff_mul]
  have hmem0 : (0, n) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (zero_add n)
  have hmemn : (n, 0) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (add_zero n)
  have hne : (n, 0) ≠ (0, n) := fun h ↦ by have := congr_arg Prod.fst h; omega
  have hsplit : ∀ F : ℕ × ℕ → ℂ,
      ∑ p ∈ Finset.antidiagonal n, F p =
        F (0, n) + F (n, 0) +
          ∑ p ∈ ((Finset.antidiagonal n).erase (0, n)).erase (n, 0), F p := by
    intro F
    rw [← Finset.add_sum_erase _ F hmem0,
      ← Finset.add_sum_erase _ F (Finset.mem_erase.mpr ⟨hne, hmemn⟩)]
    ring
  rw [hsplit (fun p ↦ coeff p.1 f * coeff p.2 g),
    hsplit (fun p ↦ coeff p.1 (truncSeries (fun k ↦ coeff k f) n)
      * coeff p.2 (truncSeries (fun k ↦ coeff k g) n))]
  simp only [coeff_truncSeries, lt_self_iff_false, ↓reduceIte, mul_zero, zero_mul, zero_add]
  congr 1; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp1 : p ≠ (n, 0) := (Finset.mem_erase.mp hp).1
  have hp2 : p ≠ (0, n) := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
  have hadd : p.1 + p.2 = n :=
    Finset.mem_antidiagonal.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
  have hlt1 : p.1 < n := by by_contra h; exact hp1 (Prod.ext (by omega) (by omega))
  have hlt2 : p.2 < n := by by_contra h; exact hp2 (Prod.ext (by omega) (by omega))
  simp [hlt1, hlt2]

private lemma coeff_pow_split (f : PowerSeries ℂ) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    coeff n (f ^ m) =
      (m : ℂ) * (coeff 0 f) ^ (m - 1) * coeff n f
        + coeff n ((truncSeries (fun k ↦ coeff k f) n) ^ m) := by
  set t := truncSeries (fun k ↦ coeff k f) n
  have hft : ∀ j < n, coeff j f = coeff j t := fun j hj ↦ by simp [t, coeff_truncSeries, hj]
  induction m with
  | zero => simp [show n ≠ 0 by omega]
  | succ m ih =>
    cases m with
    | zero => simp [t, coeff_truncSeries]
    | succ k =>
      have h0t : coeff 0 t = coeff 0 f := (hft 0 (by omega)).symm
      have hnt : coeff n t = 0 := by simp [t, coeff_truncSeries]
      have htrunc_eq :
          truncSeries (fun j ↦ coeff j (f ^ (k + 1))) n =
            truncSeries (fun j ↦ coeff j (t ^ (k + 1))) n := by
        ext j; simp only [coeff_truncSeries]
        split_ifs with hj
        · exact coeff_pow_congr_lt hft (k + 1) j hj
        · rfl
      have htrunc_f : truncSeries (fun j ↦ coeff j t) n = t := by
        ext j; simp only [t, coeff_truncSeries]; split_ifs <;> rfl
      calc coeff n (f ^ (k + 1 + 1))
          = coeff n (f ^ (k + 1) * f) := by rw [pow_succ]
        _ = coeff 0 (f ^ (k + 1)) * coeff n f + coeff n (f ^ (k + 1)) * coeff 0 f
              + coeff n (truncSeries (fun j ↦ coeff j (f ^ (k + 1))) n
                  * truncSeries (fun j ↦ coeff j f) n) := coeff_mul_split hn
        _ = (coeff 0 f) ^ (k + 1) * coeff n f
              + (((k + 1 : ℕ) : ℂ) * (coeff 0 f) ^ k * coeff n f
                  + coeff n (t ^ (k + 1))) * coeff 0 f
              + coeff n (truncSeries (fun j ↦ coeff j (t ^ (k + 1))) n * t) := by
            rw [coeff_zero_pow, ih, htrunc_eq]; rfl
        _ = ((k + 1 + 1 : ℕ) : ℂ) * (coeff 0 f) ^ (k + 1) * coeff n f
              + (coeff 0 (t ^ (k + 1)) * coeff n t + coeff n (t ^ (k + 1)) * coeff 0 t
                  + coeff n (truncSeries (fun j ↦ coeff j (t ^ (k + 1))) n
                      * truncSeries (fun j ↦ coeff j t) n)) := by
            rw [coeff_zero_pow, h0t, hnt, htrunc_f]
            simp only [Nat.cast_add, Nat.cast_one]
            rw [pow_succ (coeff 0 f) k]; ring
        _ = ((k + 1 + 1 : ℕ) : ℂ) * (coeff 0 f) ^ (k + 1) * coeff n f
              + coeff n (t ^ (k + 1 + 1)) := by rw [← coeff_mul_split hn, ← pow_succ]

private lemma coeff_leading_term_split (f : PowerSeries ℂ) {n : ℕ} (hn : 1 ≤ n) :
    coeff n (f ^ 3 * eulerHalfDeriv f) =
      (coeff 0 f) ^ 3 * (((n : ℂ) - 1 / 2) * ((n : ℂ) - 3 / 2) + 9 / 4) * coeff n f
        + coeff n ((truncSeries (fun k ↦ coeff k f) n) ^ 3
            * eulerHalfDeriv (truncSeries (fun k ↦ coeff k f) n)) := by
  set t := truncSeries (fun k ↦ coeff k f) n
  have hft : ∀ j < n, coeff j f = coeff j t := fun j hj ↦ by simp [t, coeff_truncSeries, hj]
  conv_lhs => rw [coeff_mul_split hn]
  conv_rhs => rw [coeff_mul_split hn]
  have h0t : coeff 0 t = coeff 0 f := (hft 0 (by omega)).symm
  have hnt : coeff n t = 0 := by simp [t, coeff_truncSeries]
  have htrunc_f3 :
      truncSeries (fun k ↦ coeff k (f ^ 3)) n = truncSeries (fun k ↦ coeff k (t ^ 3)) n := by
    ext k; simp only [coeff_truncSeries]
    split_ifs with hk
    · exact coeff_pow_congr_lt hft 3 k hk
    · rfl
  have htrunc_ed :
      truncSeries (fun k ↦ coeff k (eulerHalfDeriv f)) n =
        truncSeries (fun k ↦ coeff k (eulerHalfDeriv t)) n := by
    ext k; simp only [coeff_truncSeries, coeff_eulerHalfDeriv]
    split_ifs with hk
    · rw [hft k hk]
    · rfl
  rw [htrunc_f3, htrunc_ed, coeff_zero_pow, coeff_zero_pow, coeff_eulerHalfDeriv,
    coeff_eulerHalfDeriv, coeff_eulerHalfDeriv, coeff_eulerHalfDeriv, h0t, hnt,
    coeff_pow_split f hn 3]
  simp only [Nat.cast_zero, Nat.cast_ofNat]; ring

private lemma coeff_reducedODEOp_split (δ A C c₁ : ℂ) (f : PowerSeries ℂ) {n : ℕ} (hn : 1 ≤ n) :
    coeff n (reducedODEOp δ A C c₁ f) =
      (coeff 0 f) ^ 3 *
          ((((n : ℂ) - 1 / 2) * ((n : ℂ) - 3 / 2) + 9 / 4)
            + 6 * (δ ^ 2 * (coeff 0 f) ^ 4)) * coeff n f
        + coeff n (reducedODEOp δ A C c₁ (truncSeries (fun k ↦ coeff k f) n)) := by
  set t := truncSeries (fun k ↦ coeff k f) n
  have hft : ∀ j < n, coeff j f = coeff j t := fun j hj ↦ by simp [t, coeff_truncSeries, hj]
  simp only [reducedODEOp, map_sub, map_add, coeff_smul, smul_eq_mul]
  have hX1 : coeff n (X * f ^ 6) = coeff n (X * t ^ 6) := by
    cases n with
    | zero => omega
    | succ m => simp only [coeff_succ_X_mul]; exact coeff_pow_congr_lt hft 6 m (by omega)
  have hX2 : coeff n (X ^ 2 * f ^ 4) = coeff n (X ^ 2 * t ^ 4) := by
    rw [coeff_X_pow_mul', coeff_X_pow_mul']
    split_ifs with h
    · exact coeff_pow_congr_lt hft 4 (n - 2) (by omega)
    · rfl
  rw [coeff_leading_term_split f hn, coeff_pow_split f hn 8, hX1, hX2]
  simp only [Nat.cast_ofNat]; ring

private lemma coeff_reducedODEOp_eq_resonance_add_trunc (δ A C c₁ : ℂ) (f : PowerSeries ℂ)
    {n : ℕ} (hn : 1 ≤ n) (hbal : δ ^ 2 * (coeff 0 f) ^ 4 = -1) :
    coeff n (reducedODEOp δ A C c₁ f) =
      (coeff 0 f) ^ 3 * resonancePoly (n : ℂ) * coeff n f
        + coeff n (reducedODEOp δ A C c₁ (truncSeries (fun k ↦ coeff k f) n)) := by
  rw [coeff_reducedODEOp_split δ A C c₁ f hn, hbal, resonancePoly]; ring

private def painleveCoeff (δ A C c₁ r₀ r₃ : ℂ) : ℕ → ℂ
  | 0 => r₀
  | 1 => -(1 / 2 : ℂ) * A * r₀ ^ 3
  | 2 => -((9 * A ^ 2 - 8 * C * δ ^ 2) / (24 * δ ^ 2)) * r₀
  | 3 => r₃
  | n + 4 =>
    let prev : PowerSeries ℂ := PowerSeries.mk fun k ↦
      if _ : k < n + 4 then painleveCoeff δ A C c₁ r₀ r₃ k else 0
    (-(PowerSeries.coeff (n + 4) (reducedODEOp δ A C c₁ prev))) /
      (r₀ ^ 3 * resonancePoly ((n + 4 : ℕ) : ℂ))

private lemma painleveCoeff_add_four (δ A C c₁ r₀ r₃ : ℂ) (n : ℕ) :
    painleveCoeff δ A C c₁ r₀ r₃ (n + 4) =
      (-(PowerSeries.coeff (n + 4)
          (reducedODEOp δ A C c₁ (truncSeries (painleveCoeff δ A C c₁ r₀ r₃) (n + 4))))) /
        (r₀ ^ 3 * resonancePoly ((n + 4 : ℕ) : ℂ)) := by rw [painleveCoeff]; rfl

public section

/-- The all-orders formal Painlevé power series `f ∈ PowerSeries ℂ` corresponding to the Puiseux
expansion `ϱ(x) = x^(-1/2) * f(x)` of the reduced generalized Chen-Lee-Liu ODE, parameterized by
the leading branch `r₀` (satisfying `δ² r₀⁴ = -1`) and the free resonance constant `r₃`. -/
def painleveSeries (δ A C c₁ r₀ r₃ : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (painleveCoeff δ A C c₁ r₀ r₃)

/-- Order-`0` coefficient of `painleveSeries`: equals the leading constant `r₀`. -/
@[simp] theorem coeff_zero_painleveSeries (δ A C c₁ r₀ r₃ : ℂ) :
    PowerSeries.coeff 0 (painleveSeries δ A C c₁ r₀ r₃) = r₀ := by
  rw [painleveSeries, coeff_mk, painleveCoeff]

/-- Order-`1` coefficient of `painleveSeries`: equals `-(1/2) A r₀³`. -/
@[simp] theorem coeff_one_painleveSeries (δ A C c₁ r₀ r₃ : ℂ) :
    PowerSeries.coeff 1 (painleveSeries δ A C c₁ r₀ r₃) = -(1 / 2 : ℂ) * A * r₀ ^ 3 := by
  rw [painleveSeries, coeff_mk, painleveCoeff]

/-- Order-`2` coefficient of `painleveSeries`: equals `-((9 A² - 8 C δ²) / (24 δ²)) r₀`. -/
@[simp] theorem coeff_two_painleveSeries (δ A C c₁ r₀ r₃ : ℂ) :
    PowerSeries.coeff 2 (painleveSeries δ A C c₁ r₀ r₃) =
      -((9 * A ^ 2 - 8 * C * δ ^ 2) / (24 * δ ^ 2)) * r₀ := by
  rw [painleveSeries, coeff_mk, painleveCoeff]

/-- Order-`3` coefficient of `painleveSeries`: equals the free resonance constant `r₃`. -/
@[simp] theorem coeff_three_painleveSeries (δ A C c₁ r₀ r₃ : ℂ) :
    PowerSeries.coeff 3 (painleveSeries δ A C c₁ r₀ r₃) = r₃ := by
  rw [painleveSeries, coeff_mk, painleveCoeff]

/-- **ARS Step 3 (all-orders formal solution)**: for every `δ ≠ 0`, `A, C, c₁, r₀, r₃ ∈ ℂ`
with `δ² r₀⁴ = -1`, `painleveSeries δ A C c₁ r₀ r₃` satisfies
`reducedODEOp δ A C c₁ (painleveSeries δ A C c₁ r₀ r₃) = 0` to all orders in `PowerSeries ℂ`. -/
theorem reducedODEOp_painleveSeries {δ A C c₁ r₀ r₃ : ℂ}
    (hδ : δ ≠ 0) (hbal : δ ^ 2 * r₀ ^ 4 = -1) :
    reducedODEOp δ A C c₁ (painleveSeries δ A C c₁ r₀ r₃) = 0 := by
  have hr₀ : r₀ ≠ 0 := by intro h0; rw [h0] at hbal; norm_num at hbal
  ext n; rw [map_zero]
  match n with
  | 0 =>
    rw [coeff_zero_reducedODEOp_eq_zero_iff δ A C c₁ _ (by simpa using hr₀)]
    simpa using hbal
  | 1 =>
    rw [coeff_one_reducedODEOp, coeff_zero_painleveSeries, coeff_one_painleveSeries, hbal]; ring
  | 2 =>
    rw [coeff_two_reducedODEOp, coeff_zero_painleveSeries, coeff_one_painleveSeries,
      coeff_two_painleveSeries, hbal]
    have hr₀4 : r₀ ^ 4 = -(1 / δ ^ 2) := by field_simp [hδ]; linear_combination hbal
    have hpow :
        r₀ ^ 3 * (3 + 6 * -1) * (-((9 * A ^ 2 - 8 * C * δ ^ 2) / (24 * δ ^ 2)) * r₀)
          + r₀ ^ 2 * (3 / 2 + 21 * -1) * (-(1 / 2 : ℂ) * A * r₀ ^ 3) ^ 2
          - 12 * A * r₀ ^ 5 * (-(1 / 2 : ℂ) * A * r₀ ^ 3) + C * r₀ ^ 4
        = (9 / 8 : ℂ) * A ^ 2 * r₀ ^ 4 * (1 / δ ^ 2 + r₀ ^ 4) := by field_simp [hδ]; ring
    rw [hpow, hr₀4]; ring
  | 3 =>
    exact coeff_three_reducedODEOp_eq_zero hδ hbal (coeff_zero_painleveSeries δ A C c₁ r₀ r₃)
      (coeff_one_painleveSeries δ A C c₁ r₀ r₃) (coeff_two_painleveSeries δ A C c₁ r₀ r₃)
      (coeff_three_painleveSeries δ A C c₁ r₀ r₃)
  | n + 4 =>
    have hbal' : δ ^ 2 * (coeff 0 (painleveSeries δ A C c₁ r₀ r₃)) ^ 4 = -1 := by simpa using hbal
    rw [coeff_reducedODEOp_eq_resonance_add_trunc δ A C c₁ _ (by omega) hbal',
      coeff_zero_painleveSeries]
    have htrunc :
        truncSeries (fun k ↦ coeff k (painleveSeries δ A C c₁ r₀ r₃)) (n + 4) =
          truncSeries (painleveCoeff δ A C c₁ r₀ r₃) (n + 4) := by
      ext k; simp [painleveSeries, coeff_truncSeries]
    have hcoeff : coeff (n + 4) (painleveSeries δ A C c₁ r₀ r₃) =
        painleveCoeff δ A C c₁ r₀ r₃ (n + 4) := by rw [painleveSeries, coeff_mk]
    have hden : r₀ ^ 3 * resonancePoly ((n + 4 : ℕ) : ℂ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 hr₀) (resonancePoly_natCast_ne_zero (by omega))
    rw [htrunc, hcoeff, painleveCoeff_add_four, mul_div_cancel₀ _ hden, neg_add_cancel]

/-- **ARS Step 3 (all-orders uniqueness)**: any formal power series `f ∈ PowerSeries ℂ` solving
`reducedODEOp δ A C c₁ f = 0` with leading term `coeff 0 f = r₀` (where `δ² r₀⁴ = -1`) and
resonance constant `coeff 3 f = r₃` equals `painleveSeries δ A C c₁ r₀ r₃`. -/
theorem eq_painleveSeries_of_reducedODEOp {δ A C c₁ r₀ r₃ : ℂ} {f : PowerSeries ℂ}
    (hδ : δ ≠ 0) (hbal : δ ^ 2 * r₀ ^ 4 = -1)
    (hode : reducedODEOp δ A C c₁ f = 0)
    (hf0 : PowerSeries.coeff 0 f = r₀) (hf3 : PowerSeries.coeff 3 f = r₃) :
    f = painleveSeries δ A C c₁ r₀ r₃ := by
  have hr₀ : r₀ ≠ 0 := by intro h0; rw [h0] at hbal; norm_num at hbal
  have hbal_f : δ ^ 2 * (coeff 0 f) ^ 4 = -1 := by simpa [hf0] using hbal
  have h1 : coeff 1 (reducedODEOp δ A C c₁ f) = 0 := by simp [hode]
  have h2 : coeff 2 (reducedODEOp δ A C c₁ f) = 0 := by simp [hode]
  have hf1 : coeff 1 f = -(1 / 2 : ℂ) * A * r₀ ^ 3 := by
    simpa [hf0] using coeff_one_eq_of_reducedODEOp hbal_f h1
  have hf2 : coeff 2 f = -((9 * A ^ 2 - 8 * C * δ ^ 2) / (24 * δ ^ 2)) * r₀ := by
    simpa [hf0] using coeff_two_eq_of_reducedODEOp hδ hbal_f h1 h2
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rw [hf0, coeff_zero_painleveSeries]
    | 1 => rw [hf1, coeff_one_painleveSeries]
    | 2 => rw [hf2, coeff_two_painleveSeries]
    | 3 => rw [hf3, coeff_three_painleveSeries]
    | m + 4 =>
      have hode_m : coeff (m + 4) (reducedODEOp δ A C c₁ f) = 0 := by simp [hode]
      have hp_m : coeff (m + 4) (reducedODEOp δ A C c₁ (painleveSeries δ A C c₁ r₀ r₃)) = 0 := by
        simp [reducedODEOp_painleveSeries hδ hbal]
      have hbal_p : δ ^ 2 * (coeff 0 (painleveSeries δ A C c₁ r₀ r₃)) ^ 4 = -1 := by
        simpa using hbal
      rw [coeff_reducedODEOp_eq_resonance_add_trunc δ A C c₁ f (by omega) hbal_f, hf0] at hode_m
      rw [coeff_reducedODEOp_eq_resonance_add_trunc δ A C c₁ _ (by omega) hbal_p,
        coeff_zero_painleveSeries] at hp_m
      have htrunc :
          truncSeries (fun k ↦ coeff k f) (m + 4) =
            truncSeries (fun k ↦ coeff k (painleveSeries δ A C c₁ r₀ r₃)) (m + 4) := by
        ext k; simp only [coeff_truncSeries]; split_ifs with hk
        · exact ih k hk
        · rfl
      rw [htrunc] at hode_m
      have hdiff :
          r₀ ^ 3 * resonancePoly ((m + 4 : ℕ) : ℂ)
            * (coeff (m + 4) f - coeff (m + 4) (painleveSeries δ A C c₁ r₀ r₃)) = 0 := by
        linear_combination hode_m - hp_m
      have hden : r₀ ^ 3 * resonancePoly ((m + 4 : ℕ) : ℂ) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 3 hr₀) (resonancePoly_natCast_ne_zero (by omega))
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hden)

/-- **ARS Step 3 (all-orders existence and uniqueness)**: for every `δ ≠ 0`, `A, C, c₁, r₀,
r₃ ∈ ℂ` with `δ² r₀⁴ = -1`, there exists a unique formal power series `f ∈ PowerSeries ℂ`
solving `reducedODEOp δ A C c₁ f = 0` with leading term `coeff 0 f = r₀` and free resonance
constant `coeff 3 f = r₃`. -/
theorem existsUnique_painleveSeries {δ A C c₁ r₀ r₃ : ℂ}
    (hδ : δ ≠ 0) (hbal : δ ^ 2 * r₀ ^ 4 = -1) :
    ∃! f : PowerSeries ℂ,
      reducedODEOp δ A C c₁ f = 0 ∧
        PowerSeries.coeff 0 f = r₀ ∧ PowerSeries.coeff 3 f = r₃ :=
  ⟨painleveSeries δ A C c₁ r₀ r₃,
    ⟨reducedODEOp_painleveSeries hδ hbal, coeff_zero_painleveSeries δ A C c₁ r₀ r₃,
      coeff_three_painleveSeries δ A C c₁ r₀ r₃⟩,
    fun _ ⟨hode, hf0, hf3⟩ ↦ eq_painleveSeries_of_reducedODEOp hδ hbal hode hf0 hf3⟩

end

end AllOrdersRecursion

section Specializations

public section

/-- Specialization of all-orders Painlevé series existence and uniqueness to the static
`X₁`-reduction (`A = 1`, `C = C₂`). -/
theorem existsUnique_painleveSeries_static {δ C₂ c₁ r₀ r₃ : ℂ}
    (hδ : δ ≠ 0) (hbal : δ ^ 2 * r₀ ^ 4 = -1) :
    ∃! f : PowerSeries ℂ,
      reducedODEOp δ 1 C₂ c₁ f = 0 ∧
        PowerSeries.coeff 0 f = r₀ ∧ PowerSeries.coeff 3 f = r₃ :=
  existsUnique_painleveSeries hδ hbal

/-- Order-`1` and order-`2` coefficients of the static (`A = 1`) Painlevé series. -/
theorem coeff_one_two_painleveSeries_static (δ C₂ c₁ r₀ r₃ : ℂ) :
    PowerSeries.coeff 1 (painleveSeries δ 1 C₂ c₁ r₀ r₃) = -(1 / 2 : ℂ) * r₀ ^ 3 ∧
      PowerSeries.coeff 2 (painleveSeries δ 1 C₂ c₁ r₀ r₃) =
        -((9 - 8 * C₂ * δ ^ 2) / (24 * δ ^ 2)) * r₀ := by
  simp only [coeff_one_painleveSeries, coeff_two_painleveSeries]; constructor <;> ring

/-- Specialization of all-orders Painlevé series existence and uniqueness to the traveling-wave
`(X₁ + α X₂)`-reduction (`A = 1 + α δ`, `C = Cbar₂`). -/
theorem existsUnique_painleveSeries_travelingWave {δ α Cbar₂ c₁ r₀ r₃ : ℂ}
    (hδ : δ ≠ 0) (hbal : δ ^ 2 * r₀ ^ 4 = -1) :
    ∃! f : PowerSeries ℂ,
      reducedODEOp δ (1 + α * δ) Cbar₂ c₁ f = 0 ∧
        PowerSeries.coeff 0 f = r₀ ∧ PowerSeries.coeff 3 f = r₃ :=
  existsUnique_painleveSeries hδ hbal

/-- Order-`1` and order-`2` coefficients of the traveling-wave (`A = 1 + α δ`) Painlevé series. -/
theorem coeff_one_two_painleveSeries_travelingWave (δ α Cbar₂ c₁ r₀ r₃ : ℂ) :
    PowerSeries.coeff 1 (painleveSeries δ (1 + α * δ) Cbar₂ c₁ r₀ r₃) =
        -(1 / 2 : ℂ) * (1 + α * δ) * r₀ ^ 3 ∧
      PowerSeries.coeff 2 (painleveSeries δ (1 + α * δ) Cbar₂ c₁ r₀ r₃) =
        -((9 * (1 + α * δ) ^ 2 - 8 * Cbar₂ * δ ^ 2) / (24 * δ ^ 2)) * r₀ :=
  ⟨coeff_one_painleveSeries δ (1 + α * δ) Cbar₂ c₁ r₀ r₃,
    coeff_two_painleveSeries δ (1 + α * δ) Cbar₂ c₁ r₀ r₃⟩

end

end Specializations

end

end Papers.arxiv_2109_02060
