module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Kn\"odel walks in a
   B\"ohm-Hornik environment", arXiv:2111.02181, https://arxiv.org/abs/2111.02181. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2111_02181.Model
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Knödel Walks in a Böhm–Hornik Environment: Brute-Force Kernel Analysis

This module formalizes the brute-force bivariate generating-function and kernel-method analysis of
Knödel walks in a two-periodic Böhm–Hornik environment under standard Lean axioms.

Grouping the upper-layer and lower-layer state generating functions by state-index parity yields
four bivariate generating functions `F_e`, `F_o`, `G_e`, and `G_o`. Summing the single-step
recursions produces a `4 × 4` linear system sharing a biquadratic kernel polynomial `D(u)` whose
four roots `s₁, s₂, s₃, s₄` satisfy `|s₁| = |s₂| < 1 < |s₃| = |s₄|` for `0 < α < 1` and
`0 < |z| < 1`. Evaluating the implicit kernel equations at the small root `u = s₁` determines
explicit algebraic closed forms for `f₀(z)`, `g₀(z)`, and all four bivariate generating functions.

## Main declarations

* `upperEvenBivarGF`, `upperOddBivarGF`, `lowerEvenBivarGF`, `lowerOddBivarGF`: formal bivariate
  power series in `(R⟦X⟧)⟦X⟧` (outer variable `u`, inner variable `z`), parity coefficient laws,
  low-degree `[u^k]` extractions, and `u`-cleared formal functional equations.
* `upperEvenAnalytic`, `upperOddAnalytic`, `lowerEvenAnalytic`, `lowerOddAnalytic`: real analytic
  bivariate generating functions on `|z| < 1`, `|u| ≤ 1`, evaluations at `u = 0`, summability,
  and all eight intermediate and collected functional equations.
* `bruteDenomD`: common biquadratic denominator `D(α, z, u)` and the four implicit kernel
  identities for `D * F_e`, `D * F_o`, `D * G_e`, and `D * G_o`.
* `bruteRadW`, `bruteRootS1`, `bruteRootS2`, `bruteRootS3`, `bruteRootS4`: auxiliary radical `W`,
  the four biquadratic roots of `D`, unit-disk separation `|s₁|, |s₂| < 1 < |s₃|, |s₄|`, root
  vanishing, and the full biquadratic factorization of `D`.
* `bruteXi1`, `bruteXi2`, `bruteDenomM`, `bruteUpperEvenRat`, `bruteUpperEvenRad`,
  `upperEval_zero_closed_form`, `lowerEval_zero_closed_form`,
  `bruteDenomM_mul_upperEvenAnalytic`, `bruteDenomM_mul_upperOddAnalytic`,
  `bruteDenomM_mul_lowerEvenAnalytic`, `bruteDenomM_mul_lowerOddAnalytic`: explicit algebraic
  closed forms via kernel cancellation and an asymmetric intended-domain non-vacuity check.

## Source correspondence

* Formal and analytic bivariate generating functions `F_e, F_o, G_e, G_o` and `[u^k]` coefficient
  identities: Section 2, `main.tex`, lines 319–325, 364, 518–544.
* Intermediate and collected bivariate functional equations: Section 2,
  `main.tex`, lines 326–363.
* Common biquadratic denominator `D` and implicit solutions: Section 2,
  `main.tex`, lines 366–392.
* Radical `W`, biquadratic roots `s_1..s_4`, and kernel cancellation for `f_0, g_0` and
  `F_e, F_o, G_e, G_o`: Section 2, `main.tex`, lines 394–515.

## Formalization Notes

In `main.tex` (v1), computer-algebra export printed `aW z^2` for
`\alpha W z^2` on lines 417, 425, 445, 458, 459, 462, 473, 478, 482, and 493 (compare `\alpha W z^2`
on line 511), and `G_0` for `G_o` on line 505; the formalized statements use `α` and
`lowerOddAnalytic`.
-/

public section

open scoped PowerSeries

namespace Papers.arxiv_2111_02181

/-! ### 1. Formal bivariate generating functions `F_e, F_o, G_e, G_o` in `(R⟦X⟧)⟦X⟧` -/

section FormalBivarGF
open PowerSeries
variable {R : Type*} [CommRing R]

/-- Formal bivariate GF `F_e(u) = ∑_{i ≥ 0} u^{2i} f_{2i}(z)` in `(R⟦X⟧)⟦X⟧`. -/
def upperEvenBivarGF (α : R) : (R⟦X⟧)⟦X⟧ := mk fun k ↦ if k % 2 = 0 then upperGF α k else 0
/-- Formal bivariate GF `F_o(u) = ∑_{i ≥ 0} u^{2i+1} f_{2i+1}(z)` in `(R⟦X⟧)⟦X⟧`. -/
def upperOddBivarGF (α : R) : (R⟦X⟧)⟦X⟧ := mk fun k ↦ if k % 2 = 1 then upperGF α k else 0
/-- Formal bivariate GF `G_e(u) = ∑_{i ≥ 0} u^{2i} g_{2i}(z)` in `(R⟦X⟧)⟦X⟧`. -/
def lowerEvenBivarGF (α : R) : (R⟦X⟧)⟦X⟧ := mk fun k ↦ if k % 2 = 0 then lowerGF α k else 0
/-- Formal bivariate GF `G_o(u) = ∑_{i ≥ 0} u^{2i+1} g_{2i+1}(z)` in `(R⟦X⟧)⟦X⟧`. -/
def lowerOddBivarGF (α : R) : (R⟦X⟧)⟦X⟧ := mk fun k ↦ if k % 2 = 1 then lowerGF α k else 0
/-- Explicit definition of `upperEvenBivarGF`. -/
theorem upperEvenBivarGF_def (α : R) :
    upperEvenBivarGF α = mk fun k ↦ if k % 2 = 0 then upperGF α k else 0 := by rfl
/-- Explicit definition of `upperOddBivarGF`. -/
theorem upperOddBivarGF_def (α : R) :
    upperOddBivarGF α = mk fun k ↦ if k % 2 = 1 then upperGF α k else 0 := by rfl
/-- Explicit definition of `lowerEvenBivarGF`. -/
theorem lowerEvenBivarGF_def (α : R) :
    lowerEvenBivarGF α = mk fun k ↦ if k % 2 = 0 then lowerGF α k else 0 := by rfl
/-- Explicit definition of `lowerOddBivarGF`. -/
theorem lowerOddBivarGF_def (α : R) :
    lowerOddBivarGF α = mk fun k ↦ if k % 2 = 1 then lowerGF α k else 0 := by rfl

/-- Even-index coefficient `[u^{2i}] F_e = f_{2i}`. -/
@[simp, grind =] theorem coeff_even_upperEvenBivarGF (α : R) (i : ℕ) :
    coeff (2 * i) (upperEvenBivarGF α) = upperGF α (2 * i) := by simp [upperEvenBivarGF_def]
/-- Odd-index coefficient `[u^{2i+1}] F_e = 0`. -/
@[simp, grind =] theorem coeff_odd_upperEvenBivarGF (α : R) (i : ℕ) :
    coeff (2 * i + 1) (upperEvenBivarGF α) = 0 := by simp [upperEvenBivarGF_def, Nat.add_mod]
/-- Odd-index coefficient `[u^{2i+1}] F_o = f_{2i+1}`. -/
@[simp, grind =] theorem coeff_odd_upperOddBivarGF (α : R) (i : ℕ) :
    coeff (2 * i + 1) (upperOddBivarGF α) = upperGF α (2 * i + 1) := by
  simp [upperOddBivarGF_def, Nat.add_mod]
/-- Even-index coefficient `[u^{2i}] F_o = 0`. -/
@[simp, grind =] theorem coeff_even_upperOddBivarGF (α : R) (i : ℕ) :
    coeff (2 * i) (upperOddBivarGF α) = 0 := by simp [upperOddBivarGF_def]
/-- Even-index coefficient `[u^{2i}] G_e = g_{2i}`. -/
@[simp, grind =] theorem coeff_even_lowerEvenBivarGF (α : R) (i : ℕ) :
    coeff (2 * i) (lowerEvenBivarGF α) = lowerGF α (2 * i) := by simp [lowerEvenBivarGF_def]
/-- Odd-index coefficient `[u^{2i+1}] G_e = 0`. -/
@[simp, grind =] theorem coeff_odd_lowerEvenBivarGF (α : R) (i : ℕ) :
    coeff (2 * i + 1) (lowerEvenBivarGF α) = 0 := by simp [lowerEvenBivarGF_def, Nat.add_mod]
/-- Odd-index coefficient `[u^{2i+1}] G_o = g_{2i+1}`. -/
@[simp, grind =] theorem coeff_odd_lowerOddBivarGF (α : R) (i : ℕ) :
    coeff (2 * i + 1) (lowerOddBivarGF α) = lowerGF α (2 * i + 1) := by
  simp [lowerOddBivarGF_def, Nat.add_mod]
/-- Even-index coefficient `[u^{2i}] G_o = 0`. -/
@[simp, grind =] theorem coeff_even_lowerOddBivarGF (α : R) (i : ℕ) :
    coeff (2 * i) (lowerOddBivarGF α) = 0 := by simp [lowerOddBivarGF_def]
/-- Constant coefficient of `upperEvenBivarGF` in `u` equals `upperGF α 0`. -/
@[simp, grind =] theorem constantCoeff_upperEvenBivarGF (α : R) :
    constantCoeff (upperEvenBivarGF α) = upperGF α 0 := by simp [upperEvenBivarGF_def]
/-- Constant coefficient of `upperOddBivarGF` in `u` vanishes. -/
@[simp, grind =] theorem constantCoeff_upperOddBivarGF (α : R) :
    constantCoeff (upperOddBivarGF α) = 0 := by simp [upperOddBivarGF_def]
/-- Constant coefficient of `lowerEvenBivarGF` in `u` equals `lowerGF α 0`. -/
@[simp, grind =] theorem constantCoeff_lowerEvenBivarGF (α : R) :
    constantCoeff (lowerEvenBivarGF α) = lowerGF α 0 := by simp [lowerEvenBivarGF_def]
/-- Constant coefficient of `lowerOddBivarGF` in `u` vanishes. -/
@[simp, grind =] theorem constantCoeff_lowerOddBivarGF (α : R) :
    constantCoeff (lowerOddBivarGF α) = 0 := by simp [lowerOddBivarGF_def]
/-- Low-degree `[u^k]` extractions `[u^0] F_e = f_0`, `[u^1] F_o = f_1`, `[u^2] F_e = f_2`,
`[u^3] F_o = f_3` for the upper-layer bivariate generating functions. -/
theorem coeff_low_upperBivarGF (α : R) :
    coeff 0 (upperEvenBivarGF α) = upperGF α 0 ∧ coeff 1 (upperOddBivarGF α) = upperGF α 1 ∧
      coeff 2 (upperEvenBivarGF α) = upperGF α 2 ∧ coeff 3 (upperOddBivarGF α) = upperGF α 3 :=
  ⟨by simp, by simpa using coeff_odd_upperOddBivarGF α 0,
    by simpa using coeff_even_upperEvenBivarGF α 1, by simpa using coeff_odd_upperOddBivarGF α 1⟩
/-- Low-degree `[u^k]` extractions `[u^0] G_e = g_0`, `[u^1] G_o = g_1`, `[u^2] G_e = g_2`,
`[u^3] G_o = g_3` for the lower-layer bivariate generating functions. -/
theorem coeff_low_lowerBivarGF (α : R) :
    coeff 0 (lowerEvenBivarGF α) = lowerGF α 0 ∧ coeff 1 (lowerOddBivarGF α) = lowerGF α 1 ∧
      coeff 2 (lowerEvenBivarGF α) = lowerGF α 2 ∧ coeff 3 (lowerOddBivarGF α) = lowerGF α 3 :=
  ⟨by simp, by simpa using coeff_odd_lowerOddBivarGF α 0,
    by simpa using coeff_even_lowerEvenBivarGF α 1, by simpa using coeff_odd_lowerOddBivarGF α 1⟩

private theorem coeff_X_sq_mul_add_two {S : Type*} [Semiring S] (φ : S⟦X⟧) (n : ℕ) :
    coeff (n + 2) (X ^ 2 * φ) = coeff n φ := by
  rw [sq, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul]
private theorem X_mul_even_mk_eq (f : ℕ → R⟦X⟧) (c₁ c₂ r₀ : R⟦X⟧) (h0 : f 0 = r₀ + c₂ * f 1)
    (hrec : ∀ m : ℕ, f (2 * m + 2) = c₁ * f (2 * m + 1) + c₂ * f (2 * m + 3)) :
    X * (mk fun k ↦ if k % 2 = 0 then f k else 0) =
      C c₁ * X ^ 2 * (mk fun k ↦ if k % 2 = 1 then f k else 0) +
        C c₂ * (mk fun k ↦ if k % 2 = 1 then f k else 0) + X * C r₀ := by
  refine PowerSeries.ext fun k ↦ ?_
  rcases k with _ | _ | k
  · simp [sq]
  · rw [coeff_succ_X_mul, map_add, map_add, mul_assoc, coeff_C_mul, show (1 : ℕ) = 0 + 1 from rfl,
      sq, mul_assoc, coeff_succ_X_mul, coeff_zero_X_mul, mul_zero, zero_add, coeff_C_mul,
      coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_C]; simp [h0, add_comm]
  · rw [coeff_succ_X_mul, map_add, map_add, mul_assoc, coeff_C_mul, coeff_X_sq_mul_add_two,
      coeff_C_mul, coeff_succ_X_mul, coeff_C, ite_eq_right (by omega), add_zero, coeff_mk,
      coeff_mk, coeff_mk]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · simp [hk, show (k + 1) % 2 = 1 by omega, show (k + 2) % 2 = 0 by omega]
    · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
      simp [show (2 * m + 1 + 1) % 2 = 0 by omega, show (2 * m + 1 + 2) % 2 = 1 by omega,
        Nat.add_mod, show 2 * m + 1 + 1 = 2 * m + 2 by ring,
        show 2 * m + 1 + 2 = 2 * m + 3 by ring, hrec m]
private theorem X_mul_odd_mk_eq (f : ℕ → R⟦X⟧) (c₁ c₂ r₁ : R⟦X⟧)
    (h1 : f 1 = c₁ * f 0 + c₂ * f 2 + r₁)
    (hrec : ∀ m : ℕ, f (2 * m + 3) = c₁ * f (2 * m + 2) + c₂ * f (2 * m + 4)) :
    X * (mk fun k ↦ if k % 2 = 1 then f k else 0) =
      C c₁ * X ^ 2 * (mk fun k ↦ if k % 2 = 0 then f k else 0) +
        C c₂ * ((mk fun k ↦ if k % 2 = 0 then f k else 0) - C (f 0)) + X ^ 2 * C r₁ := by
  refine PowerSeries.ext fun k ↦ ?_
  rcases k with _ | _ | _ | k
  · simp [sq]
  · rw [coeff_succ_X_mul, map_add, map_add, mul_assoc, coeff_C_mul, show (1 : ℕ) = 0 + 1 from rfl,
      sq, mul_assoc, coeff_succ_X_mul, coeff_zero_X_mul, coeff_C_mul, map_sub, mul_assoc,
      coeff_succ_X_mul, coeff_zero_X_mul, coeff_mk, coeff_mk, coeff_C]; simp
  · rw [coeff_succ_X_mul, map_add, map_add, mul_assoc, coeff_C_mul, coeff_X_sq_mul_add_two,
      coeff_C_mul, map_sub, coeff_X_sq_mul_add_two, coeff_mk, coeff_mk, coeff_mk, coeff_C,
      coeff_C]; simp [h1]
  · rw [coeff_succ_X_mul, map_add, map_add, mul_assoc, coeff_C_mul, coeff_X_sq_mul_add_two,
      coeff_C_mul, map_sub, coeff_X_sq_mul_add_two, coeff_C, ite_eq_right (by omega), sub_zero,
      coeff_C, ite_eq_right (by omega), add_zero, coeff_mk, coeff_mk, coeff_mk]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · simp [show (k + 1) % 2 = 1 by omega, show (k + 2) % 2 = 0 by omega,
        show (k + 3) % 2 = 1 by omega]
    · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
      simp [show (2 * m + 1 + 1) % 2 = 0 by omega, show (2 * m + 1 + 2) % 2 = 1 by omega,
        show (2 * m + 1 + 3) % 2 = 0 by omega, show 2 * m + 1 + 1 = 2 * m + 2 by ring,
        show 2 * m + 1 + 2 = 2 * m + 3 by ring, show 2 * m + 1 + 3 = 2 * m + 4 by ring, hrec m]

/-- Formal `u`-cleared bivariate functional equation for `upperEvenBivarGF`. -/
theorem X_mul_upperEvenBivarGF (α : R) :
    X * upperEvenBivarGF α =
      C (C (1 - α) * X) * X ^ 2 * upperOddBivarGF α + C (C α * X) * upperOddBivarGF α +
        X * (1 + C (C (1 - α) ^ 2 * X ^ 2 * upperGF α 0)) := by
  simpa [upperEvenBivarGF_def, upperOddBivarGF_def] using X_mul_even_mk_eq (upperGF α)
    (C (1 - α) * X) (C α * X) (1 + C (1 - α) ^ 2 * X ^ 2 * upperGF α 0)
    (upperGF_zero α) (upperGF_even_succ α)
/-- Formal `u`-cleared bivariate functional equation for `upperOddBivarGF`. -/
theorem X_mul_upperOddBivarGF (α : R) :
    X * upperOddBivarGF α =
      C (C α * X) * X ^ 2 * upperEvenBivarGF α +
        C (C (1 - α) * X) * (upperEvenBivarGF α - C (upperGF α 0)) +
        X ^ 2 * C (C (1 - α) * C α * X ^ 2 * lowerGF α 0) :=
  X_mul_odd_mk_eq (upperGF α) (C α * X) (C (1 - α) * X)
    (C (1 - α) * C α * X ^ 2 * lowerGF α 0) (upperGF_one α) (upperGF_odd_succ α)
/-- Formal `u`-cleared bivariate functional equation for `lowerEvenBivarGF`. -/
theorem X_mul_lowerEvenBivarGF (α : R) :
    X * lowerEvenBivarGF α =
      C (C α * X) * X ^ 2 * lowerOddBivarGF α + C (C (1 - α) * X) * lowerOddBivarGF α +
        X * C (C α ^ 2 * X ^ 2 * lowerGF α 0) :=
  X_mul_even_mk_eq (lowerGF α) (C α * X) (C (1 - α) * X)
    (C α ^ 2 * X ^ 2 * lowerGF α 0) (lowerGF_zero α) (lowerGF_even_succ α)
/-- Formal `u`-cleared bivariate functional equation for `lowerOddBivarGF`. -/
theorem X_mul_lowerOddBivarGF (α : R) :
    X * lowerOddBivarGF α =
      C (C (1 - α) * X) * X ^ 2 * lowerEvenBivarGF α +
        C (C α * X) * (lowerEvenBivarGF α - C (lowerGF α 0)) +
        X ^ 2 * C (C α * C (1 - α) * X ^ 2 * upperGF α 0) :=
  X_mul_odd_mk_eq (lowerGF α) (C (1 - α) * X) (C α * X)
    (C α * C (1 - α) * X ^ 2 * upperGF α 0) (lowerGF_one α) (lowerGF_odd_succ α)
end FormalBivarGF

/-! ### 2. Analytic bivariate generating functions and functional equations -/

/-- Real analytic bivariate GF `F_e(z, u) = ∑_{i ≥ 0} u^{2i} f_{2i}(z)`. -/
noncomputable def upperEvenAnalytic (α z u : ℝ) : ℝ := ∑' i : ℕ, u ^ (2 * i) * upperEval α z (2 * i)
/-- Real analytic bivariate GF `F_o(z, u) = ∑_{i ≥ 0} u^{2i+1} f_{2i+1}(z)`. -/
noncomputable def upperOddAnalytic (α z u : ℝ) : ℝ :=
  ∑' i : ℕ, u ^ (2 * i + 1) * upperEval α z (2 * i + 1)
/-- Real analytic bivariate GF `G_e(z, u) = ∑_{i ≥ 0} u^{2i} g_{2i}(z)`. -/
noncomputable def lowerEvenAnalytic (α z u : ℝ) : ℝ := ∑' i : ℕ, u ^ (2 * i) * lowerEval α z (2 * i)
/-- Real analytic bivariate GF `G_o(z, u) = ∑_{i ≥ 0} u^{2i+1} g_{2i+1}(z)`. -/
noncomputable def lowerOddAnalytic (α z u : ℝ) : ℝ :=
  ∑' i : ℕ, u ^ (2 * i + 1) * lowerEval α z (2 * i + 1)
/-- Explicit definition of `upperEvenAnalytic`. -/
theorem upperEvenAnalytic_def (α z u : ℝ) :
    upperEvenAnalytic α z u = ∑' i : ℕ, u ^ (2 * i) * upperEval α z (2 * i) := by rfl
/-- Explicit definition of `upperOddAnalytic`. -/
theorem upperOddAnalytic_def (α z u : ℝ) :
    upperOddAnalytic α z u = ∑' i : ℕ, u ^ (2 * i + 1) * upperEval α z (2 * i + 1) := by rfl
/-- Explicit definition of `lowerEvenAnalytic`. -/
theorem lowerEvenAnalytic_def (α z u : ℝ) :
    lowerEvenAnalytic α z u = ∑' i : ℕ, u ^ (2 * i) * lowerEval α z (2 * i) := by rfl
/-- Explicit definition of `lowerOddAnalytic`. -/
theorem lowerOddAnalytic_def (α z u : ℝ) :
    lowerOddAnalytic α z u = ∑' i : ℕ, u ^ (2 * i + 1) * lowerEval α z (2 * i + 1) := by rfl
/-- At `u = 0`, `upperEvenAnalytic α z 0 = upperEval α z 0`. -/
@[simp, grind =] theorem upperEvenAnalytic_zero (α z : ℝ) :
    upperEvenAnalytic α z 0 = upperEval α z 0 := by
  rw [upperEvenAnalytic_def, tsum_eq_single 0]; · simp
  intro i hi; simp [zero_pow (by omega : 2 * i ≠ 0)]
/-- At `u = 0`, `upperOddAnalytic α z 0 = 0`. -/
@[simp, grind =] theorem upperOddAnalytic_zero (α z : ℝ) : upperOddAnalytic α z 0 = 0 := by
  rw [upperOddAnalytic_def, ← tsum_zero]
  exact tsum_congr fun i ↦ by simp [zero_pow (by omega : 2 * i + 1 ≠ 0)]
/-- At `u = 0`, `lowerEvenAnalytic α z 0 = lowerEval α z 0`. -/
@[simp, grind =] theorem lowerEvenAnalytic_zero (α z : ℝ) :
    lowerEvenAnalytic α z 0 = lowerEval α z 0 := by
  rw [lowerEvenAnalytic_def, tsum_eq_single 0]; · simp
  intro i hi; simp [zero_pow (by omega : 2 * i ≠ 0)]
/-- At `u = 0`, `lowerOddAnalytic α z 0 = 0`. -/
@[simp, grind =] theorem lowerOddAnalytic_zero (α z : ℝ) : lowerOddAnalytic α z 0 = 0 := by
  rw [lowerOddAnalytic_def, ← tsum_zero]
  exact tsum_congr fun i ↦ by simp [zero_pow (by omega : 2 * i + 1 ≠ 0)]

private theorem summable_pow_mul_of_abs_summable {u : ℝ} (hu : |u| ≤ 1) {f : ℕ → ℝ}
    (hf : Summable fun k ↦ |f k|) {idx : ℕ → ℕ} (hidx : Function.Injective idx) :
    Summable fun i : ℕ ↦ u ^ idx i * f (idx i) := by
  have hle : ∀ i : ℕ, |u ^ idx i * f (idx i)| ≤ |f (idx i)| := fun i ↦ by
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg u) hu)
  exact (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hle (hf.comp_injective hidx)).of_norm

/-- Summability of `upperEvenAnalytic α z u` for `α ∈ [0, 1]`, `|z| < 1`, and `|u| ≤ 1`. -/
theorem summable_upperEvenAnalytic {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) : Summable fun i : ℕ ↦ u ^ (2 * i) * upperEval α z (2 * i) :=
  summable_pow_mul_of_abs_summable hu (summable_abs_upperEval hα0 hα1 hz) (fun _ _ h ↦ by omega)
/-- Summability of `upperOddAnalytic α z u` for `α ∈ [0, 1]`, `|z| < 1`, and `|u| ≤ 1`. -/
theorem summable_upperOddAnalytic {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) : Summable fun i : ℕ ↦ u ^ (2 * i + 1) * upperEval α z (2 * i + 1) :=
  summable_pow_mul_of_abs_summable hu (summable_abs_upperEval hα0 hα1 hz) (fun _ _ h ↦ by omega)
/-- Summability of `lowerEvenAnalytic α z u` for `α ∈ [0, 1]`, `|z| < 1`, and `|u| ≤ 1`. -/
theorem summable_lowerEvenAnalytic {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) : Summable fun i : ℕ ↦ u ^ (2 * i) * lowerEval α z (2 * i) :=
  summable_pow_mul_of_abs_summable hu (summable_abs_lowerEval hα0 hα1 hz) (fun _ _ h ↦ by omega)
/-- Summability of `lowerOddAnalytic α z u` for `α ∈ [0, 1]`, `|z| < 1`, and `|u| ≤ 1`. -/
theorem summable_lowerOddAnalytic {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) : Summable fun i : ℕ ↦ u ^ (2 * i + 1) * lowerEval α z (2 * i + 1) :=
  summable_pow_mul_of_abs_summable hu (summable_abs_lowerEval hα0 hα1 hz) (fun _ _ h ↦ by omega)

private theorem tsum_sub_first {a : ℕ → ℝ} (ha : Summable a) :
    (∑' i : ℕ, a i) - a 0 = ∑' k : ℕ, a (k + 1) := by linarith [ha.tsum_eq_zero_add]
private theorem tsum_sub_first_two {a : ℕ → ℝ} (ha : Summable a) :
    (∑' i : ℕ, a i) - a 0 - a 1 = ∑' k : ℕ, a (k + 2) := by
  have h2 := (ha.comp_injective Nat.succ_injective).tsum_eq_zero_add
  dsimp only [Function.comp_def] at h2; linarith [ha.tsum_eq_zero_add]

private theorem bivar_even_sub_aux {fe fo : ℕ → ℝ} {u c₁ c₂ : ℝ} (hu0 : u ≠ 0)
    (hse : Summable fun i : ℕ ↦ u ^ (2 * i) * fe i)
    (hso : Summable fun i : ℕ ↦ u ^ (2 * i + 1) * fo i)
    (hrec : ∀ k : ℕ, fe (k + 1) = c₁ * fo k + c₂ * fo (k + 1)) :
    (∑' i : ℕ, u ^ (2 * i) * fe i) - fe 0 =
      c₁ * u * (∑' i : ℕ, u ^ (2 * i + 1) * fo i) +
        c₂ / u * ((∑' i : ℕ, u ^ (2 * i + 1) * fo i) - u * fo 0) := by
  have hL : (∑' i : ℕ, u ^ (2 * i) * fe i) - fe 0 = ∑' k : ℕ, u ^ (2 * (k + 1)) * fe (k + 1) := by
    simpa using tsum_sub_first hse
  have hR : (∑' i : ℕ, u ^ (2 * i + 1) * fo i) - u * fo 0 =
      ∑' k : ℕ, u ^ (2 * (k + 1) + 1) * fo (k + 1) := by simpa using tsum_sub_first hso
  rw [hL, hR]
  have hterm : ∀ k : ℕ, u ^ (2 * (k + 1)) * fe (k + 1) =
      c₁ * u * (u ^ (2 * k + 1) * fo k) + (c₂ / u) * (u ^ (2 * (k + 1) + 1) * fo (k + 1)) := by
    intro k; apply mul_right_cancel₀ hu0
    rw [hrec k, add_mul, show (c₂ / u) * (u ^ (2 * (k + 1) + 1) * fo (k + 1)) * u =
      (c₂ / u * u) * (u ^ (2 * (k + 1) + 1) * fo (k + 1)) by ring, div_mul_cancel₀ c₂ hu0]; ring
  simp_rw [hterm]
  have hs1 : Summable fun k : ℕ ↦ c₁ * u * (u ^ (2 * k + 1) * fo k) := hso.mul_left (c₁ * u)
  have hs2 : Summable fun k : ℕ ↦ (c₂ / u) * (u ^ (2 * (k + 1) + 1) * fo (k + 1)) :=
    (hso.comp_injective Nat.succ_injective).mul_left (c₂ / u)
  rw [Summable.tsum_add hs1 hs2, tsum_mul_left, tsum_mul_left]

private theorem bivar_odd_sub_aux {fe fo : ℕ → ℝ} {u c₁ c₂ : ℝ} (hu0 : u ≠ 0)
    (hse : Summable fun i : ℕ ↦ u ^ (2 * i) * fe i)
    (hso : Summable fun i : ℕ ↦ u ^ (2 * i + 1) * fo i)
    (hrec : ∀ k : ℕ, fo (k + 1) = c₁ * fe (k + 1) + c₂ * fe (k + 2)) :
    (∑' i : ℕ, u ^ (2 * i + 1) * fo i) - u * fo 0 =
      c₁ * u * ((∑' i : ℕ, u ^ (2 * i) * fe i) - fe 0) +
        c₂ / u * ((∑' i : ℕ, u ^ (2 * i) * fe i) - fe 0 - u ^ 2 * fe 1) := by
  have hL : (∑' i : ℕ, u ^ (2 * i + 1) * fo i) - u * fo 0 =
      ∑' k : ℕ, u ^ (2 * (k + 1) + 1) * fo (k + 1) := by simpa using tsum_sub_first hso
  have hR2 : (∑' i : ℕ, u ^ (2 * i) * fe i) - fe 0 - u ^ 2 * fe 1 =
      ∑' k : ℕ, u ^ (2 * (k + 2)) * fe (k + 2) := by simpa using tsum_sub_first_two hse
  have hR1 : (∑' i : ℕ, u ^ (2 * i) * fe i) - fe 0 = ∑' k : ℕ, u ^ (2 * (k + 1)) * fe (k + 1) := by
    simpa using tsum_sub_first hse
  rw [hL, hR2, hR1]
  have hterm : ∀ k : ℕ, u ^ (2 * (k + 1) + 1) * fo (k + 1) =
      c₁ * u * (u ^ (2 * (k + 1)) * fe (k + 1)) + (c₂ / u) * (u ^ (2 * (k + 2)) * fe (k + 2)) := by
    intro k; apply mul_right_cancel₀ hu0
    rw [hrec k, add_mul, show (c₂ / u) * (u ^ (2 * (k + 2)) * fe (k + 2)) * u =
      (c₂ / u * u) * (u ^ (2 * (k + 2)) * fe (k + 2)) by ring, div_mul_cancel₀ c₂ hu0]; ring
  simp_rw [hterm]
  have hinj2 : Function.Injective fun k : ℕ ↦ k + 2 := fun a b (h : a + 2 = b + 2) ↦ by omega
  have hs1 : Summable fun k : ℕ ↦ c₁ * u * (u ^ (2 * (k + 1)) * fe (k + 1)) :=
    (hse.comp_injective Nat.succ_injective).mul_left (c₁ * u)
  have hs2 : Summable fun k : ℕ ↦ (c₂ / u) * (u ^ (2 * (k + 2)) * fe (k + 2)) :=
    (hse.comp_injective hinj2).mul_left (c₂ / u)
  rw [Summable.tsum_add hs1 hs2, tsum_mul_left, tsum_mul_left]

/-- Intermediate bivariate equation `F_e - f_0 = (1 - α) z u F_o + (α z / u) (F_o - u f_1)`. -/
theorem upperEvenAnalytic_sub_eq {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) (hu0 : u ≠ 0) :
    upperEvenAnalytic α z u - upperEval α z 0 =
      (1 - α) * z * u * upperOddAnalytic α z u +
        α * z / u * (upperOddAnalytic α z u - u * upperEval α z 1) :=
  bivar_even_sub_aux hu0 (summable_upperEvenAnalytic hα0 hα1 hz hu)
    (summable_upperOddAnalytic hα0 hα1 hz hu) (fun k ↦ by
      simpa [Nat.mul_add] using upperEval_even_succ hα0 hα1 hz k)
/-- Collected bivariate equation `F_e = (1 - α) z u F_o + (α z / u) F_o + 1 + (1 - α)^2 z^2 f_0`. -/
theorem upperEvenAnalytic_eq {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) (hu0 : u ≠ 0) :
    upperEvenAnalytic α z u =
      (1 - α) * z * u * upperOddAnalytic α z u + α * z / u * upperOddAnalytic α z u + 1 +
        (1 - α) ^ 2 * z ^ 2 * upperEval α z 0 := by
  have hsub := upperEvenAnalytic_sub_eq hα0 hα1 hz hu hu0
  have hcancel : α * z / u * (upperOddAnalytic α z u - u * upperEval α z 1) =
      α * z / u * upperOddAnalytic α z u - α * z * upperEval α z 1 := by field_simp
  linarith [upperEval_zero hα0 hα1 hz]
/-- Intermediate bivariate equation
`F_o - u f_1 = α z u (F_e - f_0) + ((1 - α) z / u) (F_e - f_0 - u^2 f_2)`. -/
theorem upperOddAnalytic_sub_eq {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) (hu0 : u ≠ 0) :
    upperOddAnalytic α z u - u * upperEval α z 1 =
      α * z * u * (upperEvenAnalytic α z u - upperEval α z 0) +
        (1 - α) * z / u * (upperEvenAnalytic α z u - upperEval α z 0 - u ^ 2 * upperEval α z 2) :=
  bivar_odd_sub_aux hu0 (summable_upperEvenAnalytic hα0 hα1 hz hu)
    (summable_upperOddAnalytic hα0 hα1 hz hu) (fun k ↦ by
      simpa [Nat.mul_add] using upperEval_odd_succ hα0 hα1 hz k)
/-- Collected equation `F_o = α z u F_e + ((1 - α) z / u) (F_e - f_0) + u (1 - α) α z^2 g_0`. -/
theorem upperOddAnalytic_eq {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) (hu0 : u ≠ 0) :
    upperOddAnalytic α z u =
      α * z * u * upperEvenAnalytic α z u +
        (1 - α) * z / u * (upperEvenAnalytic α z u - upperEval α z 0) +
        u * (1 - α) * α * z ^ 2 * lowerEval α z 0 := by
  have hsub := upperOddAnalytic_sub_eq hα0 hα1 hz hu hu0
  have hcancel : (1 - α) * z / u *
        (upperEvenAnalytic α z u - upperEval α z 0 - u ^ 2 * upperEval α z 2) =
      (1 - α) * z / u * (upperEvenAnalytic α z u - upperEval α z 0) -
        u * ((1 - α) * z * upperEval α z 2) := by field_simp
  linarith [congrArg (u * ·) (upperEval_one hα0 hα1 hz)]
/-- Intermediate bivariate equation `G_e - g_0 = α z u G_o + ((1 - α) z / u) (G_o - u g_1)`. -/
theorem lowerEvenAnalytic_sub_eq {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) (hu0 : u ≠ 0) :
    lowerEvenAnalytic α z u - lowerEval α z 0 =
      α * z * u * lowerOddAnalytic α z u +
        (1 - α) * z / u * (lowerOddAnalytic α z u - u * lowerEval α z 1) :=
  bivar_even_sub_aux hu0 (summable_lowerEvenAnalytic hα0 hα1 hz hu)
    (summable_lowerOddAnalytic hα0 hα1 hz hu) (fun k ↦ by
      simpa [Nat.mul_add] using lowerEval_even_succ hα0 hα1 hz k)
/-- Collected equation `G_e = α z u G_o + ((1 - α) z / u) G_o + α^2 z^2 g_0`. -/
theorem lowerEvenAnalytic_eq {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) (hu0 : u ≠ 0) :
    lowerEvenAnalytic α z u =
      α * z * u * lowerOddAnalytic α z u + (1 - α) * z / u * lowerOddAnalytic α z u +
        α ^ 2 * z ^ 2 * lowerEval α z 0 := by
  have hsub := lowerEvenAnalytic_sub_eq hα0 hα1 hz hu hu0
  have hcancel : (1 - α) * z / u * (lowerOddAnalytic α z u - u * lowerEval α z 1) =
      (1 - α) * z / u * lowerOddAnalytic α z u - (1 - α) * z * lowerEval α z 1 := by field_simp
  linarith [lowerEval_zero_eq hα0 hα1 hz]
/-- Intermediate bivariate equation
`G_o - u g_1 = (1 - α) z u (G_e - g_0) + (α z / u) (G_e - g_0 - u^2 g_2)`. -/
theorem lowerOddAnalytic_sub_eq {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) (hu0 : u ≠ 0) :
    lowerOddAnalytic α z u - u * lowerEval α z 1 =
      (1 - α) * z * u * (lowerEvenAnalytic α z u - lowerEval α z 0) +
        α * z / u * (lowerEvenAnalytic α z u - lowerEval α z 0 - u ^ 2 * lowerEval α z 2) :=
  bivar_odd_sub_aux hu0 (summable_lowerEvenAnalytic hα0 hα1 hz hu)
    (summable_lowerOddAnalytic hα0 hα1 hz hu) (fun k ↦ by
      simpa [Nat.mul_add] using lowerEval_odd_succ hα0 hα1 hz k)
/-- Collected bivariate functional equation
`G_o = (1 - α) z u G_e + (α z / u) (G_e - g_0) + u α (1 - α) z^2 f_0`. -/
theorem lowerOddAnalytic_eq {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) (hu0 : u ≠ 0) :
    lowerOddAnalytic α z u =
      (1 - α) * z * u * lowerEvenAnalytic α z u +
        α * z / u * (lowerEvenAnalytic α z u - lowerEval α z 0) +
        u * α * (1 - α) * z ^ 2 * upperEval α z 0 := by
  have hsub := lowerOddAnalytic_sub_eq hα0 hα1 hz hu hu0
  have h1 := congrArg (u * ·) (lowerEval_one hα0 hα1 hz)
  have hcancel : α * z / u *
        (lowerEvenAnalytic α z u - lowerEval α z 0 - u ^ 2 * lowerEval α z 2) =
      α * z / u * (lowerEvenAnalytic α z u - lowerEval α z 0) -
        u * (α * z * lowerEval α z 2) := by field_simp
  linarith

/-! ### 3. Common biquadratic denominator `D` and implicit solutions -/

/-- Common biquadratic kernel denominator `D(α, z, u)` of the four-variable bivariate system. -/
def bruteDenomD (α z u : ℝ) : ℝ :=
  u ^ 2 - z ^ 2 * u ^ 4 * α - z ^ 2 * u ^ 2 + 2 * u ^ 2 * α * z ^ 2 + α ^ 2 * z ^ 2 * u ^ 4 -
    2 * u ^ 2 * α ^ 2 * z ^ 2 - z ^ 2 * α + z ^ 2 * α ^ 2
/-- Explicit definition of `bruteDenomD`. -/
theorem bruteDenomD_def (α z u : ℝ) :
    bruteDenomD α z u =
      u ^ 2 - z ^ 2 * u ^ 4 * α - z ^ 2 * u ^ 2 + 2 * u ^ 2 * α * z ^ 2 +
        α ^ 2 * z ^ 2 * u ^ 4 - 2 * u ^ 2 * α ^ 2 * z ^ 2 - z ^ 2 * α + z ^ 2 * α ^ 2 := by rfl

private theorem mul_u_upperEvenAnalytic {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) :
    u * upperEvenAnalytic α z u =
      ((1 - α) * z * u ^ 2 + α * z) * upperOddAnalytic α z u +
        u * (1 + (1 - α) ^ 2 * z ^ 2 * upperEval α z 0) := by
  rcases eq_or_ne u 0 with rfl | hu0; · simp
  have h := upperEvenAnalytic_eq hα0 hα1 hz hu hu0; field_simp at h; linarith
private theorem mul_u_upperOddAnalytic {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) :
    u * upperOddAnalytic α z u =
      (α * z * u ^ 2 + (1 - α) * z) * upperEvenAnalytic α z u -
        (1 - α) * z * upperEval α z 0 + u ^ 2 * (1 - α) * α * z ^ 2 * lowerEval α z 0 := by
  rcases eq_or_ne u 0 with rfl | hu0; · simp
  have h := upperOddAnalytic_eq hα0 hα1 hz hu hu0; field_simp at h; linarith
private theorem mul_u_lowerEvenAnalytic {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) :
    u * lowerEvenAnalytic α z u =
      (α * z * u ^ 2 + (1 - α) * z) * lowerOddAnalytic α z u +
        u * α ^ 2 * z ^ 2 * lowerEval α z 0 := by
  rcases eq_or_ne u 0 with rfl | hu0; · simp
  have h := lowerEvenAnalytic_eq hα0 hα1 hz hu hu0; field_simp at h; linarith
private theorem mul_u_lowerOddAnalytic {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) :
    u * lowerOddAnalytic α z u =
      ((1 - α) * z * u ^ 2 + α * z) * lowerEvenAnalytic α z u -
        α * z * lowerEval α z 0 + u ^ 2 * α * (1 - α) * z ^ 2 * upperEval α z 0 := by
  rcases eq_or_ne u 0 with rfl | hu0; · simp
  have h := lowerOddAnalytic_eq hα0 hα1 hz hu hu0; field_simp at h; linarith

/-- Implicit kernel equation for `D * F_e` in terms of `f_0` and `g_0`. -/
theorem bruteDenomD_mul_upperEvenAnalytic {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) :
    bruteDenomD α z u * upperEvenAnalytic α z u =
      u ^ 2 - α * upperEval α z 0 * z ^ 2 + α ^ 2 * upperEval α z 0 * z ^ 2 -
        2 * z ^ 3 * u ^ 4 * α ^ 2 * lowerEval α z 0 + z ^ 3 * u ^ 4 * α * lowerEval α z 0 +
        z ^ 3 * u ^ 2 * α ^ 2 * lowerEval α z 0 + z ^ 3 * α ^ 3 * u ^ 4 * lowerEval α z 0 -
        z ^ 3 * u ^ 2 * α ^ 3 * lowerEval α z 0 := by
  rw [bruteDenomD_def]
  linear_combination u * mul_u_upperEvenAnalytic hα0 hα1 hz hu +
    ((1 - α) * z * u ^ 2 + α * z) * mul_u_upperOddAnalytic hα0 hα1 hz hu
/-- Implicit kernel equation for `D * F_o` in terms of `f_0` and `g_0`. -/
theorem bruteDenomD_mul_upperOddAnalytic {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) :
    bruteDenomD α z u * upperOddAnalytic α z u =
      u * z * (-u ^ 2 * α ^ 2 * z * lowerEval α z 0 - upperEval α z 0 + α * upperEval α z 0 +
        u ^ 2 * α * z * lowerEval α z 0 - z ^ 2 * α ^ 3 * upperEval α z 0 + α * u ^ 2 - α +
        α ^ 3 * z ^ 2 * u ^ 2 * upperEval α z 0 + 1 + u ^ 2 * α * z ^ 2 * upperEval α z 0 -
        2 * u ^ 2 * α ^ 2 * z ^ 2 * upperEval α z 0 + upperEval α z 0 * z ^ 2 -
        3 * α * upperEval α z 0 * z ^ 2 + 3 * α ^ 2 * upperEval α z 0 * z ^ 2) := by
  rw [bruteDenomD_def]
  linear_combination (α * z * u ^ 2 + (1 - α) * z) * mul_u_upperEvenAnalytic hα0 hα1 hz hu +
    u * mul_u_upperOddAnalytic hα0 hα1 hz hu
/-- Implicit kernel equation for `D * G_e` in terms of `f_0` and `g_0`. -/
theorem bruteDenomD_mul_lowerEvenAnalytic {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) :
    bruteDenomD α z u * lowerEvenAnalytic α z u =
      -α * z ^ 2 * (-α * u ^ 4 * z * upperEval α z 0 + α ^ 2 * u ^ 4 * z * upperEval α z 0 +
        lowerEval α z 0 - u ^ 2 * z * upperEval α z 0 + 2 * u ^ 2 * α * z * upperEval α z 0 -
        α * lowerEval α z 0 - u ^ 2 * α ^ 2 * z * upperEval α z 0) := by
  rw [bruteDenomD_def]
  linear_combination u * mul_u_lowerEvenAnalytic hα0 hα1 hz hu +
    (α * z * u ^ 2 + (1 - α) * z) * mul_u_lowerOddAnalytic hα0 hα1 hz hu
/-- Implicit kernel equation for `D * G_o` in terms of `f_0` and `g_0`. -/
theorem bruteDenomD_mul_lowerOddAnalytic {α z u : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1)
    (hu : |u| ≤ 1) :
    bruteDenomD α z u * lowerOddAnalytic α z u =
      -u * z * α * (-u ^ 2 * α * z ^ 2 * lowerEval α z 0 + lowerEval α z 0 -
        u ^ 2 * z * upperEval α z 0 + u ^ 2 * α * z * upperEval α z 0 +
        u ^ 2 * α ^ 2 * z ^ 2 * lowerEval α z 0 - α ^ 2 * z ^ 2 * lowerEval α z 0) := by
  rw [bruteDenomD_def]
  linear_combination ((1 - α) * z * u ^ 2 + α * z) * mul_u_lowerEvenAnalytic hα0 hα1 hz hu +
    u * mul_u_lowerOddAnalytic hα0 hα1 hz hu

/-! ### 4. Auxiliary radical `W`, biquadratic roots `s₁..s₄`, bounds, and factorization -/

/-- Auxiliary square-root radical `W(α, z) = √((1 - z)(z + 1)(1 - z + 2zα)(1 + z - 2zα))`. -/
noncomputable def bruteRadW (α z : ℝ) : ℝ :=
  Real.sqrt ((1 - z) * (z + 1) * (1 - z + 2 * z * α) * (1 + z - 2 * z * α))
/-- Explicit definition of `bruteRadW`. -/
theorem bruteRadW_def (α z : ℝ) : bruteRadW α z =
    Real.sqrt ((1 - z) * (z + 1) * (1 - z + 2 * z * α) * (1 + z - 2 * z * α)) := by rfl

/-- Primary small root `s₁(α, z)` of the biquadratic denominator `D(α, z, u)`. -/
noncomputable def bruteRootS1 (α z : ℝ) : ℝ :=
  Real.sqrt (α * (1 - α) * (1 - 2 * z ^ 2 * α ^ 2 + 2 * z ^ 2 * α - z ^ 2 - bruteRadW α z)) /
    (Real.sqrt 2 * z * α * (1 - α))
/-- Explicit definition of `bruteRootS1`. -/
theorem bruteRootS1_def (α z : ℝ) : bruteRootS1 α z =
    Real.sqrt (α * (1 - α) * (1 - 2 * z ^ 2 * α ^ 2 + 2 * z ^ 2 * α - z ^ 2 - bruteRadW α z)) /
      (Real.sqrt 2 * z * α * (1 - α)) := by rfl
/-- Expanded nested-radical expression for `bruteRootS1`. -/
theorem bruteRootS1_eq_nested_sqrt (α z : ℝ) : bruteRootS1 α z =
    Real.sqrt (α * (1 - α) * (1 - 2 * z ^ 2 * α ^ 2 + 2 * z ^ 2 * α - z ^ 2 -
      Real.sqrt ((1 - z) * (1 + z) * (1 - z + 2 * z * α) * (1 + z - 2 * z * α)))) /
      (Real.sqrt 2 * z * α * (1 - α)) := by rw [bruteRootS1_def, bruteRadW_def, add_comm z 1]
/-- Second small root `s₂ = -s₁` of `D(α, z, u)`. -/
noncomputable def bruteRootS2 (α z : ℝ) : ℝ := -bruteRootS1 α z
/-- Explicit definition of `bruteRootS2`. -/
theorem bruteRootS2_def (α z : ℝ) : bruteRootS2 α z = -bruteRootS1 α z := by rfl
/-- First large root `s₃ = 1 / s₁` of `D(α, z, u)`. -/
noncomputable def bruteRootS3 (α z : ℝ) : ℝ := 1 / bruteRootS1 α z
/-- Explicit definition of `bruteRootS3`. -/
theorem bruteRootS3_def (α z : ℝ) : bruteRootS3 α z = 1 / bruteRootS1 α z := by rfl
/-- Second large root `s₄ = 1 / s₂` of `D(α, z, u)`. -/
noncomputable def bruteRootS4 (α z : ℝ) : ℝ := 1 / bruteRootS2 α z
/-- Explicit definition of `bruteRootS4`. -/
theorem bruteRootS4_def (α z : ℝ) : bruteRootS4 α z = 1 / bruteRootS2 α z := by rfl

private theorem sq_lt_one_iff_abs {x : ℝ} : x ^ 2 < 1 ↔ |x| < 1 := by
  rw [← sq_abs]; exact ⟨fun h ↦ by nlinarith [abs_nonneg x], fun h ↦ by nlinarith [abs_nonneg x]⟩

/-- Strict positivity of the quartic radicand under `bruteRadW` for `α ∈ [0, 1]` and `|z| < 1`. -/
theorem bruteRadW_radicand_pos {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    0 < (1 - z) * (z + 1) * (1 - z + 2 * z * α) * (1 + z - 2 * z * α) := by
  obtain ⟨hz_gt, hz_lt⟩ := abs_lt.mp hz
  have h1 : 0 < 1 - z := by linarith
  have h2 : 0 < z + 1 := by linarith
  have h1a : 0 ≤ 1 - α := by linarith
  have h3 : 0 < 1 - z + 2 * z * α := by
    rcases le_or_gt 0 z with hz0 | hz0
    · nlinarith [mul_nonneg hz0 hα0]
    · nlinarith [mul_nonneg (neg_nonneg.mpr hz0.le) h1a]
  have h4 : 0 < 1 + z - 2 * z * α := by
    rcases le_or_gt 0 z with hz0 | hz0
    · nlinarith [mul_nonneg hz0 h1a]
    · nlinarith [mul_nonneg (neg_nonneg.mpr hz0.le) hα0]
  positivity
/-- Strict positivity of `bruteRadW α z` for `α ∈ [0, 1]` and `|z| < 1`. -/
theorem bruteRadW_pos {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    0 < bruteRadW α z := Real.sqrt_pos.mpr (bruteRadW_radicand_pos hα0 hα1 hz)
/-- Exact square of `bruteRadW α z` for `α ∈ [0, 1]` and `|z| < 1`. -/
theorem sq_bruteRadW {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    bruteRadW α z ^ 2 = (1 - z) * (z + 1) * (1 - z + 2 * z * α) * (1 + z - 2 * z * α) :=
  Real.sq_sqrt (bruteRadW_radicand_pos hα0 hα1 hz).le
/-- Positivity of `B = 1 - 2 z^2 α^2 + 2 z^2 α - z^2` for `α ∈ [0, 1]` and `|z| < 1`. -/
theorem bruteQuadB_pos {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    0 < 1 - 2 * z ^ 2 * α ^ 2 + 2 * z ^ 2 * α - z ^ 2 := by
  have hz2 : z ^ 2 < 1 := sq_lt_one_iff_abs.mpr hz
  have h1a : 0 ≤ 1 - α := by linarith
  have hnonneg : 0 ≤ 2 * z ^ 2 * α * (1 - α) := by positivity
  linarith [show 1 - 2 * z ^ 2 * α ^ 2 + 2 * z ^ 2 * α - z ^ 2 =
    (1 - z ^ 2) + 2 * z ^ 2 * α * (1 - α) by ring]
/-- Algebraic norm identity `B^2 - W^2 = 4 α^2 (1 - α)^2 z^4` for `α ∈ [0, 1]` and `|z| < 1`. -/
theorem bruteQuadB_sq_sub_sq_bruteRadW {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    (1 - 2 * z ^ 2 * α ^ 2 + 2 * z ^ 2 * α - z ^ 2) ^ 2 - bruteRadW α z ^ 2 =
      4 * α ^ 2 * (1 - α) ^ 2 * z ^ 4 := by rw [sq_bruteRadW hα0 hα1 hz]; ring
/-- Strict positivity of `B - W` for `0 < α < 1` and `0 < |z| < 1`. -/
theorem bruteQuadB_sub_bruteRadW_pos {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) : 0 < 1 - 2 * z ^ 2 * α ^ 2 + 2 * z ^ 2 * α - z ^ 2 - bruteRadW α z := by
  have hB := bruteQuadB_pos hα0.le hα1.le hz
  have hW := bruteRadW_pos hα0.le hα1.le hz
  have h1a : 0 < 1 - α := by linarith
  have hrhs : 0 < 4 * α ^ 2 * (1 - α) ^ 2 * z ^ 4 := by positivity
  nlinarith [bruteQuadB_sq_sub_sq_bruteRadW hα0.le hα1.le hz]

/-- Nonvanishing of `bruteRootS1 α z` for `0 < α < 1` and `0 < |z| < 1`. -/
theorem bruteRootS1_ne_zero {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) : bruteRootS1 α z ≠ 0 := by
  rw [bruteRootS1_def]
  have h1 : 0 < 1 - α := by linarith
  have hBW := bruteQuadB_sub_bruteRadW_pos hα0 hα1 hz hz0
  exact div_ne_zero ((Real.sqrt_pos.mpr (by positivity)).ne')
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) hz0) hα0.ne') h1.ne')
/-- Exact formula `s₁^2 = (B - W) / (2 z^2 α (1 - α))` for `0 < α < 1` and `0 < |z| < 1`. -/
theorem sq_bruteRootS1 {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1) (hz0 : z ≠ 0) :
    bruteRootS1 α z ^ 2 = (1 - 2 * z ^ 2 * α ^ 2 + 2 * z ^ 2 * α - z ^ 2 - bruteRadW α z) /
      (2 * z ^ 2 * α * (1 - α)) := by
  rw [bruteRootS1_def, div_pow]
  have h1 : 0 < 1 - α := by linarith
  have hBW := bruteQuadB_sub_bruteRadW_pos hα0 hα1 hz hz0
  rw [Real.sq_sqrt (by positivity), show (Real.sqrt 2 * z * α * (1 - α)) ^ 2 =
      Real.sqrt 2 ^ 2 * (z ^ 2 * α ^ 2 * (1 - α) ^ 2) by ring, Real.sq_sqrt (by norm_num)]
  have ha_ne : α ≠ 0 := hα0.ne'
  have h1_ne : 1 - α ≠ 0 := h1.ne'
  field_simp
/-- Rationalized formula `s₁^2 = 2 z^2 α (1 - α) / (B + W)` for `0 < α < 1` and `0 < |z| < 1`. -/
theorem sq_bruteRootS1_eq_div_add {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) : bruteRootS1 α z ^ 2 = 2 * z ^ 2 * α * (1 - α) /
      (1 - 2 * z ^ 2 * α ^ 2 + 2 * z ^ 2 * α - z ^ 2 + bruteRadW α z) := by
  rw [sq_bruteRootS1 hα0 hα1 hz hz0]
  have h1 : 0 < 1 - α := by linarith
  have hB := bruteQuadB_pos hα0.le hα1.le hz
  have hW := bruteRadW_pos hα0.le hα1.le hz
  rw [div_eq_div_iff (by positivity) (by linarith)]
  linear_combination bruteQuadB_sq_sub_sq_bruteRadW hα0.le hα1.le hz
/-- Strict bounds `0 < s₁^2 < 1` on the square of `bruteRootS1` for `0 < α < 1` and
`0 < |z| < 1`. -/
theorem sq_bruteRootS1_bounds {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) : 0 < bruteRootS1 α z ^ 2 ∧ bruteRootS1 α z ^ 2 < 1 := by
  refine ⟨sq_pos_of_ne_zero (bruteRootS1_ne_zero hα0 hα1 hz hz0), ?_⟩
  rw [sq_bruteRootS1_eq_div_add hα0 hα1 hz hz0]
  have hz2 : z ^ 2 < 1 := sq_lt_one_iff_abs.mpr hz
  have hW := bruteRadW_pos hα0.le hα1.le hz
  have hB := bruteQuadB_pos hα0.le hα1.le hz
  rw [div_lt_one (by linarith)]; linarith

/-- The small root `s₁` lies strictly inside the open unit disk (`|s₁| < 1`). -/
theorem abs_bruteRootS1_lt_one {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) : |bruteRootS1 α z| < 1 :=
  sq_lt_one_iff_abs.mp (sq_bruteRootS1_bounds hα0 hα1 hz hz0).2
/-- The small root `s₂ = -s₁` lies strictly inside the open unit disk (`|s₂| < 1`). -/
theorem abs_bruteRootS2_lt_one {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) : |bruteRootS2 α z| < 1 := by
  rw [bruteRootS2_def, abs_neg]; exact abs_bruteRootS1_lt_one hα0 hα1 hz hz0
/-- The large root `s₃ = 1 / s₁` lies strictly outside the closed unit disk (`1 < |s₃|`). -/
theorem one_lt_abs_bruteRootS3 {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) : 1 < |bruteRootS3 α z| := by
  rw [bruteRootS3_def, one_div, abs_inv]
  exact (one_lt_inv₀ (abs_pos.mpr (bruteRootS1_ne_zero hα0 hα1 hz hz0))).mpr
    (abs_bruteRootS1_lt_one hα0 hα1 hz hz0)
/-- The large root `s₄ = 1 / s₂` lies strictly outside the closed unit disk (`1 < |s₄|`). -/
theorem one_lt_abs_bruteRootS4 {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) : 1 < |bruteRootS4 α z| := by
  rw [bruteRootS4_def, bruteRootS2_def, one_div, inv_neg, abs_neg, ← one_div, ← bruteRootS3_def]
  exact one_lt_abs_bruteRootS3 hα0 hα1 hz hz0

/-- Full biquadratic factorization of `bruteDenomD α z u` into its four roots `s₁, s₂, s₃, s₄`. -/
theorem bruteDenomD_eq_prod_roots {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) (u : ℝ) :
    bruteDenomD α z u = z ^ 2 * α * (α - 1) * (u - bruteRootS1 α z) * (u - bruteRootS2 α z) *
      (u - bruteRootS3 α z) * (u - bruteRootS4 α z) := by
  have hs1_ne := bruteRootS1_ne_zero hα0 hα1 hz hz0
  have ha_ne : α ≠ 0 := hα0.ne'
  have h1_ne : 1 - α ≠ 0 := by linarith
  have hinv_sq : 1 / bruteRootS1 α z ^ 2 =
      (1 - 2 * z ^ 2 * α ^ 2 + 2 * z ^ 2 * α - z ^ 2 + bruteRadW α z) /
        (2 * z ^ 2 * α * (1 - α)) := by rw [sq_bruteRootS1_eq_div_add hα0 hα1 hz hz0, one_div_div]
  have hvieta : bruteRootS1 α z ^ 2 + 1 / bruteRootS1 α z ^ 2 =
      (1 - 2 * z ^ 2 * α ^ 2 + 2 * z ^ 2 * α - z ^ 2) / (z ^ 2 * α * (1 - α)) := by
    rw [hinv_sq, sq_bruteRootS1 hα0 hα1 hz hz0, ← add_div]; field_simp; ring
  have hprod : (u - bruteRootS1 α z) * (u - bruteRootS2 α z) *
        (u - bruteRootS3 α z) * (u - bruteRootS4 α z) =
      u ^ 4 - (bruteRootS1 α z ^ 2 + 1 / bruteRootS1 α z ^ 2) * u ^ 2 + 1 := by
    rw [bruteRootS2_def, bruteRootS3_def, bruteRootS4_def, bruteRootS2_def]; field_simp; ring
  calc bruteDenomD α z u = z ^ 2 * α * (α - 1) *
        (u ^ 4 - (1 - 2 * z ^ 2 * α ^ 2 + 2 * z ^ 2 * α - z ^ 2) /
          (z ^ 2 * α * (1 - α)) * u ^ 2 + 1) := by rw [bruteDenomD_def]; field_simp; ring
    _ = z ^ 2 * α * (α - 1) * ((u - bruteRootS1 α z) * (u - bruteRootS2 α z) *
          (u - bruteRootS3 α z) * (u - bruteRootS4 α z)) := by rw [← hvieta, ← hprod]
    _ = _ := by ring
/-- `bruteRootS1 α z` is a root of `bruteDenomD α z`. -/
theorem bruteDenomD_bruteRootS1 {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) : bruteDenomD α z (bruteRootS1 α z) = 0 := by
  rw [bruteDenomD_eq_prod_roots hα0 hα1 hz hz0]; simp
/-- `bruteRootS2 α z` is a root of `bruteDenomD α z`. -/
theorem bruteDenomD_bruteRootS2 {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) : bruteDenomD α z (bruteRootS2 α z) = 0 := by
  rw [bruteDenomD_eq_prod_roots hα0 hα1 hz hz0]; simp
/-- `bruteRootS3 α z` is a root of `bruteDenomD α z`. -/
theorem bruteDenomD_bruteRootS3 {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) : bruteDenomD α z (bruteRootS3 α z) = 0 := by
  rw [bruteDenomD_eq_prod_roots hα0 hα1 hz hz0]; simp
/-- `bruteRootS4 α z` is a root of `bruteDenomD α z`. -/
theorem bruteDenomD_bruteRootS4 {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) : bruteDenomD α z (bruteRootS4 α z) = 0 := by
  rw [bruteDenomD_eq_prod_roots hα0 hα1 hz hz0]; simp

/-! ### 5. Kernel cancellation and explicit closed forms for `f₀, g₀, F_e, F_o, G_e, G_o` -/

/-- Numerator factor `Ξ₁(α, z)` for the closed-form generating function `f₀(z)`. -/
noncomputable def bruteXi1 (α z : ℝ) : ℝ :=
  (-3 * z ^ 4 * α ^ 2 + α ^ 2 * bruteRadW α z * z ^ 2 + 3 * z ^ 2 * α ^ 2 + 3 * z ^ 4 * α -
      α * bruteRadW α z * z ^ 2 - 3 * z ^ 2 * α - z ^ 4 + bruteRadW α z * z ^ 2 + 2 * z ^ 2 - 1 -
      bruteRadW α z) * (2 * z ^ 2 * α ^ 2 - 2 * z ^ 2 * α + z ^ 2 - 1 + bruteRadW α z)
/-- Explicit definition of `bruteXi1`. -/
theorem bruteXi1_def (α z : ℝ) : bruteXi1 α z =
    (-3 * z ^ 4 * α ^ 2 + α ^ 2 * bruteRadW α z * z ^ 2 + 3 * z ^ 2 * α ^ 2 + 3 * z ^ 4 * α -
        α * bruteRadW α z * z ^ 2 - 3 * z ^ 2 * α - z ^ 4 + bruteRadW α z * z ^ 2 + 2 * z ^ 2 - 1 -
        bruteRadW α z) * (2 * z ^ 2 * α ^ 2 - 2 * z ^ 2 * α + z ^ 2 - 1 + bruteRadW α z) := by rfl
/-- Numerator factor `Ξ₂(α, z)` for the closed-form generating function `g₀(z)`. -/
noncomputable def bruteXi2 (α z : ℝ) : ℝ :=
  (-3 * z ^ 4 * α ^ 2 + α ^ 2 * bruteRadW α z * z ^ 2 + 3 * z ^ 2 * α ^ 2 + 3 * z ^ 4 * α -
      α * bruteRadW α z * z ^ 2 - 3 * z ^ 2 * α - z ^ 4 + bruteRadW α z * z ^ 2 + 2 * z ^ 2 - 1 -
      bruteRadW α z) *
    (-z ^ 4 * α ^ 2 + 2 * z ^ 4 * α ^ 3 + 1 - 3 * z ^ 2 * α ^ 2 - bruteRadW α z +
      α ^ 2 * bruteRadW α z * z ^ 2 - z ^ 2 + 2 * z ^ 2 * α) *
    (2 * z ^ 2 * α ^ 2 - 2 * z ^ 2 * α + z ^ 2 - 1 + bruteRadW α z)
/-- Explicit definition of `bruteXi2`. -/
theorem bruteXi2_def (α z : ℝ) : bruteXi2 α z =
    (-3 * z ^ 4 * α ^ 2 + α ^ 2 * bruteRadW α z * z ^ 2 + 3 * z ^ 2 * α ^ 2 + 3 * z ^ 4 * α -
        α * bruteRadW α z * z ^ 2 - 3 * z ^ 2 * α - z ^ 4 + bruteRadW α z * z ^ 2 + 2 * z ^ 2 - 1 -
        bruteRadW α z) *
      (-z ^ 4 * α ^ 2 + 2 * z ^ 4 * α ^ 3 + 1 - 3 * z ^ 2 * α ^ 2 - bruteRadW α z +
        α ^ 2 * bruteRadW α z * z ^ 2 - z ^ 2 + 2 * z ^ 2 * α) *
      (2 * z ^ 2 * α ^ 2 - 2 * z ^ 2 * α + z ^ 2 - 1 + bruteRadW α z) := by rfl
/-- Common denominator polynomial `M(α, z, u)` of the solved bivariate generating functions. -/
def bruteDenomM (α z u : ℝ) : ℝ :=
  (-1 + z) * (z + 1) * (-1 + α) ^ 3 * (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2) *
    (u ^ 2 - z ^ 2 * u ^ 4 * α - z ^ 2 * u ^ 2 + 2 * u ^ 2 * α * z ^ 2 + α ^ 2 * z ^ 2 * u ^ 4 -
      2 * u ^ 2 * α ^ 2 * z ^ 2 - z ^ 2 * α + z ^ 2 * α ^ 2)
/-- Explicit definition of `bruteDenomM`. -/
theorem bruteDenomM_def (α z u : ℝ) : bruteDenomM α z u =
    (-1 + z) * (z + 1) * (-1 + α) ^ 3 * (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2) *
      (u ^ 2 - z ^ 2 * u ^ 4 * α - z ^ 2 * u ^ 2 + 2 * u ^ 2 * α * z ^ 2 + α ^ 2 * z ^ 2 * u ^ 4 -
        2 * u ^ 2 * α ^ 2 * z ^ 2 - z ^ 2 * α + z ^ 2 * α ^ 2) := by rfl
/-- Factorization of `bruteDenomM` through `bruteDenomD`. -/
theorem bruteDenomM_eq_mul_bruteDenomD (α z u : ℝ) : bruteDenomM α z u =
    (-1 + z) * (z + 1) * (-1 + α) ^ 3 * (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2) *
      bruteDenomD α z u := by rfl

/-- Strict negativity `-1 + z^2 - 3 z^2 α + 3 z^2 α^2 < 0` for `α ∈ [0, 1]` and `|z| < 1`. -/
theorem bruteQuarticFactor_neg {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    -1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2 < 0 := by
  have hz2 : z ^ 2 < 1 := sq_lt_one_iff_abs.mpr hz
  have h1a : 0 ≤ 1 - α := by linarith
  have hnonneg : 0 ≤ 3 * z ^ 2 * α * (1 - α) := by positivity
  linarith [show -1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2 =
    -(1 - z ^ 2) - 3 * z ^ 2 * α * (1 - α) by ring]
/-- Nonvanishing of the denominator of `f₀(z)` for `0 < α < 1` and `0 < |z| < 1`. -/
theorem bruteUpperZeroDenom_ne_zero {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) :
    4 * α ^ 2 * z ^ 4 * (-1 + z) * (z + 1) * (-1 + α) ^ 2 *
        (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2) ≠ 0 := by
  obtain ⟨hz_gt, hz_lt⟩ := abs_lt.mp hz
  have h4az : 4 * α ^ 2 * z ^ 4 ≠ 0 := by positivity
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h4az (by linarith)) (by linarith))
    (pow_ne_zero 2 (by linarith))) (bruteQuarticFactor_neg hα0.le hα1.le hz).ne
/-- Nonvanishing of the denominator of `g₀(z)` for `0 < α < 1` and `0 < |z| < 1`. -/
theorem bruteLowerZeroDenom_ne_zero {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) :
    8 * z ^ 7 * (-1 + z) * (z + 1) * (-1 + α) ^ 4 *
        (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2) * α ^ 3 ≠ 0 := by
  obtain ⟨hz_gt, hz_lt⟩ := abs_lt.mp hz
  have h8z : 8 * z ^ 7 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 7 hz0)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h8z (by linarith))
    (by linarith)) (pow_ne_zero 4 (by linarith))) (bruteQuarticFactor_neg hα0.le hα1.le hz).ne)
    (pow_ne_zero 3 hα0.ne')

private theorem norm_common_factor {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz : |z| < 1) :
    8 * z ^ 7 * (-1 + z) * (z + 1) * (-1 + α) ^ 4 *
        (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2) * α ^ 3 =
      (-3 * z ^ 4 * α ^ 2 + α ^ 2 * bruteRadW α z * z ^ 2 + 3 * z ^ 2 * α ^ 2 + 3 * z ^ 4 * α -
          α * bruteRadW α z * z ^ 2 - 3 * z ^ 2 * α - z ^ 4 + bruteRadW α z * z ^ 2 + 2 * z ^ 2 -
          1 - bruteRadW α z) *
        (-2 * z * (α - 1) * (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2) *
          (-3 * z ^ 4 * α ^ 2 + 3 * z ^ 2 * α ^ 2 + 3 * z ^ 4 * α - 3 * z ^ 2 * α - z ^ 4 +
            2 * z ^ 2 - 1 - (α ^ 2 * z ^ 2 - α * z ^ 2 + z ^ 2 - 1) * bruteRadW α z)) := by
  linear_combination -2 * z * (α - 1) * (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2) *
    (α ^ 2 * z ^ 2 - α * z ^ 2 + z ^ 2 - 1) ^ 2 * sq_bruteRadW hα0 hα1 hz

private theorem closed_forms_satisfy_kernel {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) :
    let s₁ := bruteRootS1 α z
    let f₀_cand := bruteXi1 α z / (4 * α ^ 2 * z ^ 4 * (-1 + z) * (z + 1) * (-1 + α) ^ 2 *
      (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2))
    let g₀_cand := bruteXi2 α z / (8 * z ^ 7 * (-1 + z) * (z + 1) * (-1 + α) ^ 4 *
      (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2) * α ^ 3)
    s₁ ^ 2 - α * f₀_cand * z ^ 2 + α ^ 2 * f₀_cand * z ^ 2 -
        2 * z ^ 3 * s₁ ^ 4 * α ^ 2 * g₀_cand + z ^ 3 * s₁ ^ 4 * α * g₀_cand +
        z ^ 3 * s₁ ^ 2 * α ^ 2 * g₀_cand + z ^ 3 * α ^ 3 * s₁ ^ 4 * g₀_cand -
        z ^ 3 * s₁ ^ 2 * α ^ 3 * g₀_cand = 0 ∧
      -α * z ^ 2 * (-α * s₁ ^ 4 * z * f₀_cand + α ^ 2 * s₁ ^ 4 * z * f₀_cand + g₀_cand -
        s₁ ^ 2 * z * f₀_cand + 2 * s₁ ^ 2 * α * z * f₀_cand - α * g₀_cand -
        s₁ ^ 2 * α ^ 2 * z * f₀_cand) = 0 := by
  intro s₁ f₀_cand g₀_cand
  have hden_f := bruteUpperZeroDenom_ne_zero hα0 hα1 hz hz0
  have hden_g := bruteLowerZeroDenom_ne_zero hα0 hα1 hz hz0
  have h1 : 0 < 1 - α := by linarith
  set K := 2 * z ^ 2 * α * (1 - α)
  set B := 1 - 2 * z ^ 2 * α ^ 2 + 2 * z ^ 2 * α - z ^ 2
  set W := bruteRadW α z
  set dg := 8 * z ^ 7 * (-1 + z) * (z + 1) * (-1 + α) ^ 4 *
    (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2) * α ^ 3
  have hK_ne : K ≠ 0 := by dsimp only [K]; positivity
  have hKdg_ne : K ^ 2 * dg ≠ 0 := mul_ne_zero (pow_ne_zero 2 hK_ne) hden_g
  have hKs1 : K * s₁ ^ 2 = B - W := by
    change K * bruteRootS1 α z ^ 2 = B - W
    rw [sq_bruteRootS1 hα0 hα1 hz hz0]; exact mul_div_cancel₀ (B - W) hK_ne
  have hdf : dg * f₀_cand = 2 * z ^ 3 * (-1 + α) ^ 2 * α * bruteXi1 α z := by
    have hf0 := mul_div_cancel₀ (bruteXi1 α z) hden_f
    change dg * (bruteXi1 α z / _) = _; dsimp only [dg]
    linear_combination 2 * z ^ 3 * (-1 + α) ^ 2 * α * hf0
  have hdg : dg * g₀_cand = bruteXi2 α z := mul_div_cancel₀ (bruteXi2 α z) hden_g
  have hW2 := sq_bruteRadW hα0.le hα1.le hz
  have hnorm := norm_common_factor hα0.le hα1.le hz
  set P₁ := -3 * z ^ 4 * α ^ 2 + α ^ 2 * W * z ^ 2 + 3 * z ^ 2 * α ^ 2 + 3 * z ^ 4 * α -
    α * W * z ^ 2 - 3 * z ^ 2 * α - z ^ 4 + W * z ^ 2 + 2 * z ^ 2 - 1 - W
  set P₂ := 2 * z ^ 2 * α ^ 2 - 2 * z ^ 2 * α + z ^ 2 - 1 + W
  set P₃ := -z ^ 4 * α ^ 2 + 2 * z ^ 4 * α ^ 3 + 1 - 3 * z ^ 2 * α ^ 2 - W +
    α ^ 2 * W * z ^ 2 - z ^ 2 + 2 * z ^ 2 * α
  constructor
  · apply mul_left_cancel₀ hKdg_ne; rw [mul_zero]
    have hinner : K * (B - W) * dg +
        (-α * z ^ 2 + α ^ 2 * z ^ 2) * K ^ 2 * (2 * z ^ 3 * (-1 + α) ^ 2 * α * bruteXi1 α z) +
        (-2 * z ^ 3 * α ^ 2 + z ^ 3 * α + z ^ 3 * α ^ 3) * (B - W) ^ 2 * bruteXi2 α z +
        (z ^ 3 * α ^ 2 - z ^ 3 * α ^ 3) * K * (B - W) * bruteXi2 α z = 0 := by
      have hcore : K * (-1) * (-2 * z * (α - 1) * (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2) *
            (-3 * z ^ 4 * α ^ 2 + 3 * z ^ 2 * α ^ 2 + 3 * z ^ 4 * α - 3 * z ^ 2 * α - z ^ 4 +
              2 * z ^ 2 - 1 - (α ^ 2 * z ^ 2 - α * z ^ 2 + z ^ 2 - 1) * W)) +
          (-α * z ^ 2 + α ^ 2 * z ^ 2) * K ^ 2 * (2 * z ^ 3 * (-1 + α) ^ 2 * α) +
          (-2 * z ^ 3 * α ^ 2 + z ^ 3 * α + z ^ 3 * α ^ 3) * (-P₂) ^ 2 * P₃ +
          (z ^ 3 * α ^ 2 - z ^ 3 * α ^ 3) * K * (-P₂) * P₃ = 0 := by
        dsimp only [K, P₂, P₃, W]
        linear_combination (3 * α * z ^ 3 - α * z ^ 3 * bruteRadW α z - 3 * α * z ^ 5 -
          6 * α ^ 2 * z ^ 3 + 2 * α ^ 2 * z ^ 3 * bruteRadW α z + 12 * α ^ 2 * z ^ 5 +
          3 * α ^ 3 * z ^ 3 - α ^ 3 * z ^ 3 * bruteRadW α z - 22 * α ^ 3 * z ^ 5 +
          α ^ 3 * z ^ 5 * bruteRadW α z + α ^ 3 * z ^ 7 + 20 * α ^ 4 * z ^ 5 -
          2 * α ^ 4 * z ^ 5 * bruteRadW α z - 4 * α ^ 4 * z ^ 7 - 7 * α ^ 5 * z ^ 5 +
          α ^ 5 * z ^ 5 * bruteRadW α z + 7 * α ^ 5 * z ^ 7 - 6 * α ^ 6 * z ^ 7 +
          2 * α ^ 7 * z ^ 7) * hW2
      rw [show dg = _ from hnorm, bruteXi1_def, bruteXi2_def]; dsimp only [B, P₁, P₂, P₃, W] at *
      linear_combination (-3 * z ^ 4 * α ^ 2 + α ^ 2 * bruteRadW α z * z ^ 2 + 3 * z ^ 2 * α ^ 2 +
        3 * z ^ 4 * α - α * bruteRadW α z * z ^ 2 - 3 * z ^ 2 * α - z ^ 4 + bruteRadW α z * z ^ 2 +
        2 * z ^ 2 - 1 - bruteRadW α z) *
        (2 * z ^ 2 * α ^ 2 - 2 * z ^ 2 * α + z ^ 2 - 1 + bruteRadW α z) * hcore
    linear_combination K ^ 2 * (-α * z ^ 2 + α ^ 2 * z ^ 2) * hdf +
      K ^ 2 * (-2 * z ^ 3 * s₁ ^ 4 * α ^ 2 + z ^ 3 * s₁ ^ 4 * α + z ^ 3 * s₁ ^ 2 * α ^ 2 +
        z ^ 3 * α ^ 3 * s₁ ^ 4 - z ^ 3 * s₁ ^ 2 * α ^ 3) * hdg +
      ((K * s₁ ^ 2 + (B - W)) * ((-2 * z ^ 3 * α ^ 2 + z ^ 3 * α + z ^ 3 * α ^ 3) *
        bruteXi2 α z) + K * dg + K * (z ^ 3 * α ^ 2 - z ^ 3 * α ^ 3) * bruteXi2 α z) * hKs1 + hinner
  · apply mul_left_cancel₀ hKdg_ne; rw [mul_zero]
    have hinner : (-α * z + α ^ 2 * z) * (B - W) ^ 2 *
          (2 * z ^ 3 * (-1 + α) ^ 2 * α * bruteXi1 α z) + (1 - α) * K ^ 2 * bruteXi2 α z +
        (-z + 2 * α * z - α ^ 2 * z) * K * (B - W) *
          (2 * z ^ 3 * (-1 + α) ^ 2 * α * bruteXi1 α z) = 0 := by
      have hcore : (-α * z + α ^ 2 * z) * (-P₂) ^ 2 * (2 * z ^ 3 * (-1 + α) ^ 2 * α) +
          (1 - α) * K ^ 2 * P₃ +
          (-z + 2 * α * z - α ^ 2 * z) * K * (-P₂) * (2 * z ^ 3 * (-1 + α) ^ 2 * α) = 0 := by
        dsimp only [K, P₂, P₃, W]; linear_combination 2 * α ^ 2 * (α - 1) ^ 3 * z ^ 4 * hW2
      rw [bruteXi1_def, bruteXi2_def]; dsimp only [B, P₁, P₂, P₃, W] at hcore ⊢
      linear_combination (-3 * z ^ 4 * α ^ 2 + α ^ 2 * bruteRadW α z * z ^ 2 + 3 * z ^ 2 * α ^ 2 +
        3 * z ^ 4 * α - α * bruteRadW α z * z ^ 2 - 3 * z ^ 2 * α - z ^ 4 + bruteRadW α z * z ^ 2 +
        2 * z ^ 2 - 1 - bruteRadW α z) *
        (2 * z ^ 2 * α ^ 2 - 2 * z ^ 2 * α + z ^ 2 - 1 + bruteRadW α z) * hcore
    linear_combination -α * z ^ 2 * K ^ 2 * (-α * s₁ ^ 4 * z + α ^ 2 * s₁ ^ 4 * z - s₁ ^ 2 * z +
        2 * s₁ ^ 2 * α * z - s₁ ^ 2 * α ^ 2 * z) * hdf - α * z ^ 2 * K ^ 2 * (1 - α) * hdg +
      ((K * s₁ ^ 2 + (B - W)) * (-α * z ^ 2 * (-α * z + α ^ 2 * z) *
        (2 * z ^ 3 * (-1 + α) ^ 2 * α * bruteXi1 α z)) -
        α * z ^ 2 * (-z + 2 * α * z - α ^ 2 * z) * K *
          (2 * z ^ 3 * (-1 + α) ^ 2 * α * bruteXi1 α z)) * hKs1 - α * z ^ 2 * hinner

/-- Explicit algebraic closed form for `f₀(z) = upperEval α z 0` via kernel cancellation at `s₁`. -/
theorem upperEval_zero_closed_form {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) :
    upperEval α z 0 = bruteXi1 α z / (4 * α ^ 2 * z ^ 4 * (-1 + z) * (z + 1) * (-1 + α) ^ 2 *
      (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2)) := by
  have hs1_lt : |bruteRootS1 α z| ≤ 1 := (abs_bruteRootS1_lt_one hα0 hα1 hz hz0).le
  have hFe := bruteDenomD_mul_upperEvenAnalytic hα0.le hα1.le hz hs1_lt
  have hGe := bruteDenomD_mul_lowerEvenAnalytic hα0.le hα1.le hz hs1_lt
  rw [bruteDenomD_bruteRootS1 hα0 hα1 hz hz0, zero_mul] at hFe hGe
  obtain ⟨hFe_cand, hGe_cand⟩ := closed_forms_satisfy_kernel hα0 hα1 hz hz0
  set s₁ := bruteRootS1 α z
  set f₀_cand := bruteXi1 α z / (4 * α ^ 2 * z ^ 4 * (-1 + z) * (z + 1) * (-1 + α) ^ 2 *
    (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2))
  set g₀_cand := bruteXi2 α z / (8 * z ^ 7 * (-1 + z) * (z + 1) * (-1 + α) ^ 4 *
    (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2) * α ^ 3)
  have hfac_Ge : ∀ f g : ℝ, -α * z ^ 2 * (-α * s₁ ^ 4 * z * f + α ^ 2 * s₁ ^ 4 * z * f + g -
      s₁ ^ 2 * z * f + 2 * s₁ ^ 2 * α * z * f - α * g - s₁ ^ 2 * α ^ 2 * z * f) =
      -α * z ^ 2 * (1 - α) * (g - z * s₁ ^ 2 * (α * s₁ ^ 2 + 1 - α) * f) := fun _ _ ↦ by ring
  have hnz_Ge : -α * z ^ 2 * (1 - α) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hα0.ne') (pow_ne_zero 2 hz0)) (by linarith)
  have hg_act : lowerEval α z 0 = z * s₁ ^ 2 * (α * s₁ ^ 2 + 1 - α) * upperEval α z 0 := by
    rw [hfac_Ge] at hGe; exact sub_eq_zero.mp ((mul_eq_zero.mp hGe.symm).resolve_left hnz_Ge)
  have hg_cand : g₀_cand = z * s₁ ^ 2 * (α * s₁ ^ 2 + 1 - α) * f₀_cand := by
    rw [hfac_Ge] at hGe_cand; exact sub_eq_zero.mp ((mul_eq_zero.mp hGe_cand).resolve_left hnz_Ge)
  set C := z ^ 2 * α * (1 - α) *
    (1 - z ^ 2 * s₁ ^ 4 * ((1 - α) * s₁ ^ 2 + α) * (α * s₁ ^ 2 + 1 - α))
  have hfac_Fe : ∀ f : ℝ, s₁ ^ 2 - α * f * z ^ 2 + α ^ 2 * f * z ^ 2 -
      2 * z ^ 3 * s₁ ^ 4 * α ^ 2 * (z * s₁ ^ 2 * (α * s₁ ^ 2 + 1 - α) * f) +
      z ^ 3 * s₁ ^ 4 * α * (z * s₁ ^ 2 * (α * s₁ ^ 2 + 1 - α) * f) +
      z ^ 3 * s₁ ^ 2 * α ^ 2 * (z * s₁ ^ 2 * (α * s₁ ^ 2 + 1 - α) * f) +
      z ^ 3 * α ^ 3 * s₁ ^ 4 * (z * s₁ ^ 2 * (α * s₁ ^ 2 + 1 - α) * f) -
      z ^ 3 * s₁ ^ 2 * α ^ 3 * (z * s₁ ^ 2 * (α * s₁ ^ 2 + 1 - α) * f) = s₁ ^ 2 - C * f :=
    fun _ ↦ by dsimp only [C]; ring
  have hCf_act : C * upperEval α z 0 = s₁ ^ 2 := by rw [hg_act, hfac_Fe] at hFe; linarith
  have hCf_cand : C * f₀_cand = s₁ ^ 2 := by rw [hg_cand, hfac_Fe] at hFe_cand; linarith
  have hs1_sq_ne : s₁ ^ 2 ≠ 0 := pow_ne_zero 2 (bruteRootS1_ne_zero hα0 hα1 hz hz0)
  have hC_ne : C ≠ 0 := fun hC ↦ hs1_sq_ne (by rw [hC, zero_mul] at hCf_act; exact hCf_act.symm)
  exact mul_left_cancel₀ hC_ne (hCf_act.trans hCf_cand.symm)
/-- Explicit algebraic closed form for `g₀(z) = lowerEval α z 0` via kernel cancellation at `s₁`. -/
theorem lowerEval_zero_closed_form {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) :
    lowerEval α z 0 = bruteXi2 α z / (8 * z ^ 7 * (-1 + z) * (z + 1) * (-1 + α) ^ 4 *
      (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2) * α ^ 3) := by
  have hGe := bruteDenomD_mul_lowerEvenAnalytic hα0.le hα1.le hz
    (abs_bruteRootS1_lt_one hα0 hα1 hz hz0).le
  rw [bruteDenomD_bruteRootS1 hα0 hα1 hz hz0, zero_mul] at hGe
  obtain ⟨_, hGe_cand⟩ := closed_forms_satisfy_kernel hα0 hα1 hz hz0
  rw [← upperEval_zero_closed_form hα0 hα1 hz hz0] at hGe_cand
  have hnz : -α * z ^ 2 * (1 - α) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hα0.ne') (pow_ne_zero 2 hz0)) (by linarith)
  have hdiff : -α * z ^ 2 * (1 - α) * (lowerEval α z 0 - bruteXi2 α z /
      (8 * z ^ 7 * (-1 + z) * (z + 1) * (-1 + α) ^ 4 *
        (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2) * α ^ 3)) = 0 := by
    linear_combination -hGe - hGe_cand
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hnz)

private theorem dg_mul_upperEval_zero {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) :
    8 * z ^ 7 * (-1 + z) * (z + 1) * (-1 + α) ^ 4 *
        (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2) * α ^ 3 * upperEval α z 0 =
      2 * z ^ 3 * (-1 + α) ^ 2 * α * bruteXi1 α z := by
  rw [upperEval_zero_closed_form hα0 hα1 hz hz0]
  linear_combination 2 * z ^ 3 * (-1 + α) ^ 2 * α *
    mul_div_cancel₀ (bruteXi1 α z) (bruteUpperZeroDenom_ne_zero hα0 hα1 hz hz0)
private theorem dg_mul_lowerEval_zero {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) :
    8 * z ^ 7 * (-1 + z) * (z + 1) * (-1 + α) ^ 4 *
        (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2) * α ^ 3 * lowerEval α z 0 =
      bruteXi2 α z := by
  rw [lowerEval_zero_closed_form hα0 hα1 hz hz0]
  exact mul_div_cancel₀ (bruteXi2 α z) (bruteLowerZeroDenom_ne_zero hα0 hα1 hz hz0)

/-- Rational polynomial part (in `α`, `z`, `u`) of the second numerator factor for `F_e`. -/
def bruteUpperEvenRat (α z u : ℝ) : ℝ :=
  -z ^ 4 * α ^ 4 - z ^ 4 * α ^ 2 + 2 * z ^ 4 * α ^ 3 - 23 * z ^ 4 * u ^ 2 * α ^ 2 +
    12 * z ^ 4 * u ^ 2 * α + 22 * z ^ 4 * u ^ 2 * α ^ 3 - 14 * α ^ 4 * z ^ 4 * u ^ 2 -
    9 * z ^ 4 * u ^ 4 * α ^ 3 - 2 * z ^ 4 * u ^ 4 * α + 6 * z ^ 4 * u ^ 4 * α ^ 2 +
    5 * z ^ 4 * u ^ 4 * α ^ 4 - 3 * z ^ 4 * u ^ 2 - 6 * z ^ 6 * α ^ 5 - 4 * z ^ 6 * α ^ 3 +
    7 * z ^ 6 * α ^ 4 + 2 * α ^ 6 * z ^ 6 + z ^ 6 * α ^ 2 - 6 * u ^ 2 * z ^ 6 * α ^ 5 -
    22 * u ^ 2 * z ^ 6 * α ^ 3 + 16 * u ^ 2 * z ^ 6 * α ^ 4 + 5 * u ^ 2 * α ^ 6 * z ^ 6 +
    16 * u ^ 2 * z ^ 6 * α ^ 2 - 6 * u ^ 2 * z ^ 6 * α - 5 * α ^ 6 * z ^ 6 * u ^ 4 -
    13 * α ^ 4 * z ^ 6 * u ^ 4 + 11 * α ^ 5 * z ^ 6 * u ^ 4 + 11 * α ^ 3 * z ^ 6 * u ^ 4 -
    5 * α ^ 2 * z ^ 6 * u ^ 4 + 2 * α ^ 7 * z ^ 8 * u ^ 4 + α ^ 5 * z ^ 8 * u ^ 4 -
    3 * α ^ 6 * z ^ 8 * u ^ 4 + z ^ 6 * u ^ 4 * α + u ^ 2 * z ^ 6 - 2 * u ^ 2 * α ^ 7 * z ^ 8 +
    u ^ 2 * α ^ 6 * z ^ 8 + z ^ 2 * u ^ 4 * α + 3 * z ^ 2 * u ^ 2 - α ^ 2 * z ^ 2 * u ^ 4 -
    6 * u ^ 2 * α * z ^ 2 + 7 * u ^ 2 * α ^ 2 * z ^ 2 - u ^ 2
/-- Explicit definition of `bruteUpperEvenRat`. -/
theorem bruteUpperEvenRat_def (α z u : ℝ) : bruteUpperEvenRat α z u =
    -z ^ 4 * α ^ 4 - z ^ 4 * α ^ 2 + 2 * z ^ 4 * α ^ 3 - 23 * z ^ 4 * u ^ 2 * α ^ 2 +
    12 * z ^ 4 * u ^ 2 * α + 22 * z ^ 4 * u ^ 2 * α ^ 3 - 14 * α ^ 4 * z ^ 4 * u ^ 2 -
    9 * z ^ 4 * u ^ 4 * α ^ 3 - 2 * z ^ 4 * u ^ 4 * α + 6 * z ^ 4 * u ^ 4 * α ^ 2 +
    5 * z ^ 4 * u ^ 4 * α ^ 4 - 3 * z ^ 4 * u ^ 2 - 6 * z ^ 6 * α ^ 5 - 4 * z ^ 6 * α ^ 3 +
    7 * z ^ 6 * α ^ 4 + 2 * α ^ 6 * z ^ 6 + z ^ 6 * α ^ 2 - 6 * u ^ 2 * z ^ 6 * α ^ 5 -
    22 * u ^ 2 * z ^ 6 * α ^ 3 + 16 * u ^ 2 * z ^ 6 * α ^ 4 + 5 * u ^ 2 * α ^ 6 * z ^ 6 +
    16 * u ^ 2 * z ^ 6 * α ^ 2 - 6 * u ^ 2 * z ^ 6 * α - 5 * α ^ 6 * z ^ 6 * u ^ 4 -
    13 * α ^ 4 * z ^ 6 * u ^ 4 + 11 * α ^ 5 * z ^ 6 * u ^ 4 + 11 * α ^ 3 * z ^ 6 * u ^ 4 -
    5 * α ^ 2 * z ^ 6 * u ^ 4 + 2 * α ^ 7 * z ^ 8 * u ^ 4 + α ^ 5 * z ^ 8 * u ^ 4 -
    3 * α ^ 6 * z ^ 8 * u ^ 4 + z ^ 6 * u ^ 4 * α + u ^ 2 * z ^ 6 - 2 * u ^ 2 * α ^ 7 * z ^ 8 +
    u ^ 2 * α ^ 6 * z ^ 8 + z ^ 2 * u ^ 4 * α + 3 * z ^ 2 * u ^ 2 - α ^ 2 * z ^ 2 * u ^ 4 -
    6 * u ^ 2 * α * z ^ 2 + 7 * u ^ 2 * α ^ 2 * z ^ 2 - u ^ 2 := by rfl
/-- Radical `W`-linear part of the second numerator factor for `F_e`. -/
noncomputable def bruteUpperEvenRad (α z u : ℝ) : ℝ :=
  4 * z ^ 2 * u ^ 2 * α * bruteRadW α z - z ^ 2 * u ^ 4 * α * bruteRadW α z +
    z ^ 2 * u ^ 4 * α ^ 2 * bruteRadW α z - 5 * u ^ 2 * α ^ 2 * z ^ 2 * bruteRadW α z -
    8 * u ^ 2 * α ^ 3 * bruteRadW α z * z ^ 4 + 6 * u ^ 2 * α ^ 4 * bruteRadW α z * z ^ 4 +
    8 * u ^ 2 * α ^ 2 * bruteRadW α z * z ^ 4 - 4 * u ^ 2 * bruteRadW α z * z ^ 4 * α -
    3 * α ^ 2 * z ^ 4 * u ^ 4 * bruteRadW α z + 5 * α ^ 3 * z ^ 4 * u ^ 4 * bruteRadW α z -
    3 * α ^ 4 * z ^ 4 * u ^ 4 * bruteRadW α z + α ^ 6 * z ^ 6 * u ^ 4 * bruteRadW α z +
    z ^ 4 * u ^ 4 * α * bruteRadW α z - z ^ 6 * u ^ 4 * α ^ 5 * bruteRadW α z -
    u ^ 2 * α ^ 6 * z ^ 6 * bruteRadW α z + u ^ 2 * z ^ 4 * bruteRadW α z +
    α ^ 2 * bruteRadW α z * z ^ 4 - 2 * α ^ 3 * bruteRadW α z * z ^ 4 -
    2 * z ^ 2 * u ^ 2 * bruteRadW α z + α ^ 4 * bruteRadW α z * z ^ 4 + u ^ 2 * bruteRadW α z
/-- Explicit definition of `bruteUpperEvenRad`. -/
theorem bruteUpperEvenRad_def (α z u : ℝ) : bruteUpperEvenRad α z u =
    4 * z ^ 2 * u ^ 2 * α * bruteRadW α z - z ^ 2 * u ^ 4 * α * bruteRadW α z +
    z ^ 2 * u ^ 4 * α ^ 2 * bruteRadW α z - 5 * u ^ 2 * α ^ 2 * z ^ 2 * bruteRadW α z -
    8 * u ^ 2 * α ^ 3 * bruteRadW α z * z ^ 4 + 6 * u ^ 2 * α ^ 4 * bruteRadW α z * z ^ 4 +
    8 * u ^ 2 * α ^ 2 * bruteRadW α z * z ^ 4 - 4 * u ^ 2 * bruteRadW α z * z ^ 4 * α -
    3 * α ^ 2 * z ^ 4 * u ^ 4 * bruteRadW α z + 5 * α ^ 3 * z ^ 4 * u ^ 4 * bruteRadW α z -
    3 * α ^ 4 * z ^ 4 * u ^ 4 * bruteRadW α z + α ^ 6 * z ^ 6 * u ^ 4 * bruteRadW α z +
    z ^ 4 * u ^ 4 * α * bruteRadW α z - z ^ 6 * u ^ 4 * α ^ 5 * bruteRadW α z -
    u ^ 2 * α ^ 6 * z ^ 6 * bruteRadW α z + u ^ 2 * z ^ 4 * bruteRadW α z +
    α ^ 2 * bruteRadW α z * z ^ 4 - 2 * α ^ 3 * bruteRadW α z * z ^ 4 -
    2 * z ^ 2 * u ^ 2 * bruteRadW α z + α ^ 4 * bruteRadW α z * z ^ 4 +
    u ^ 2 * bruteRadW α z := by rfl

/-- Explicit solved equation for `4 z^6 α^3 M F_e` in terms of `α`, `z`, `u`, and `W`. -/
theorem bruteDenomM_mul_upperEvenAnalytic {α z u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) (hu : |u| ≤ 1) :
    4 * z ^ 6 * α ^ 3 * bruteDenomM α z u * upperEvenAnalytic α z u =
      -(3 * z ^ 4 * α ^ 2 - α ^ 2 * bruteRadW α z * z ^ 2 - 3 * z ^ 2 * α ^ 2 - 3 * z ^ 4 * α +
          α * bruteRadW α z * z ^ 2 + 3 * z ^ 2 * α + z ^ 4 - bruteRadW α z * z ^ 2 - 2 * z ^ 2 +
          bruteRadW α z + 1) * (bruteUpperEvenRat α z u + bruteUpperEvenRad α z u) := by
  have hFe := bruteDenomD_mul_upperEvenAnalytic hα0.le hα1.le hz hu
  have hW0 : bruteRadW α z ^ 2 -
      (1 - z) * (z + 1) * (1 - z + 2 * z * α) * (1 + z - 2 * z * α) = 0 :=
    sub_eq_zero.mpr (sq_bruteRadW hα0.le hα1.le hz)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hz0)
    (by linarith : -1 + α ≠ 0))
  set dg := 8 * z ^ 7 * (-1 + z) * (z + 1) * (-1 + α) ^ 4 *
    (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2) * α ^ 3
  have hLHS : 2 * z * (-1 + α) * (4 * z ^ 6 * α ^ 3 * bruteDenomM α z u * upperEvenAnalytic α z u) =
      u ^ 2 * dg + (-α * z ^ 2 + α ^ 2 * z ^ 2) * (dg * upperEval α z 0) +
        (-2 * z ^ 3 * u ^ 4 * α ^ 2 + z ^ 3 * u ^ 4 * α + z ^ 3 * u ^ 2 * α ^ 2 +
          z ^ 3 * α ^ 3 * u ^ 4 - z ^ 3 * u ^ 2 * α ^ 3) * (dg * lowerEval α z 0) := by
    calc 2 * z * (-1 + α) * (4 * z ^ 6 * α ^ 3 * bruteDenomM α z u * upperEvenAnalytic α z u)
        = dg * (bruteDenomD α z u * upperEvenAnalytic α z u) := by
          rw [bruteDenomM_eq_mul_bruteDenomD]; dsimp only [dg]; ring
      _ = _ := by rw [hFe]; ring
  rw [hLHS, dg_mul_upperEval_zero hα0 hα1 hz hz0, dg_mul_lowerEval_zero hα0 hα1 hz hz0,
    show dg = _ from norm_common_factor hα0.le hα1.le hz, bruteXi1_def, bruteXi2_def,
    bruteUpperEvenRat_def, bruteUpperEvenRad_def]
  generalize bruteRadW α z = W at hW0 ⊢
  set P₁ := -3 * z ^ 4 * α ^ 2 + α ^ 2 * W * z ^ 2 + 3 * z ^ 2 * α ^ 2 + 3 * z ^ 4 * α -
    α * W * z ^ 2 - 3 * z ^ 2 * α - z ^ 4 + W * z ^ 2 + 2 * z ^ 2 - 1 - W
  rw [show -(3 * z ^ 4 * α ^ 2 - α ^ 2 * W * z ^ 2 - 3 * z ^ 2 * α ^ 2 - 3 * z ^ 4 * α +
      α * W * z ^ 2 + 3 * z ^ 2 * α + z ^ 4 - W * z ^ 2 - 2 * z ^ 2 + W + 1) = P₁
    by dsimp only [P₁]; ring]
  generalize P₁ = p₁
  have hfactor : ∀ a₁ a₂ a₃ b : ℝ, u ^ 2 * (p₁ * a₁) + (-α * z ^ 2 + α ^ 2 * z ^ 2) *
      (2 * z ^ 3 * (-1 + α) ^ 2 * α * (p₁ * a₂)) + b * (p₁ * a₃ * a₂) =
      p₁ * (u ^ 2 * a₁ + (-α * z ^ 2 + α ^ 2 * z ^ 2) * (2 * z ^ 3 * (-1 + α) ^ 2 * α * a₂) +
        b * (a₃ * a₂)) := fun _ _ _ _ ↦ by ring
  rw [hfactor, show ∀ Q : ℝ, 2 * z * (-1 + α) * (p₁ * Q) = p₁ * (2 * z * (-1 + α) * Q)
    from fun _ ↦ by ring]
  congr 1; apply sub_eq_zero.mp
  calc _ = (-z ^ 3 * u ^ 2 * α * (1 - α) * (1 - α ^ 2 * z ^ 2) * ((1 - α) * u ^ 2 + α)) *
        (W ^ 2 - (1 - z) * (z + 1) * (1 - z + 2 * z * α) * (1 + z - 2 * z * α)) := by ring
    _ = 0 := by rw [hW0, mul_zero]
/-- Explicit `u`-cleared solved equation for `(4 z^5 α^3 / (α - 1)) M F_o` valid for all
`|u| ≤ 1`. -/
theorem bruteDenomM_mul_upperOddAnalytic_mul_u {α z u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : |z| < 1) (hz0 : z ≠ 0) (hu : |u| ≤ 1) :
    4 * z ^ 5 * α ^ 3 / (α - 1) * bruteDenomM α z u * upperOddAnalytic α z u =
      u * (-3 * z ^ 4 * α ^ 2 + α ^ 2 * bruteRadW α z * z ^ 2 + 3 * z ^ 2 * α ^ 2 + 3 * z ^ 4 * α -
          α * bruteRadW α z * z ^ 2 - 3 * z ^ 2 * α - z ^ 4 + bruteRadW α z * z ^ 2 + 2 * z ^ 2 -
          1 - bruteRadW α z) *
        (1 + 12 * z ^ 4 * α ^ 4 + 27 * z ^ 4 * α ^ 2 - 25 * z ^ 4 * α ^ 3 - 14 * z ^ 4 * α - z ^ 6 -
          7 * z ^ 4 * u ^ 2 * α ^ 2 + 2 * z ^ 4 * u ^ 2 * α + 10 * z ^ 4 * u ^ 2 * α ^ 3 -
          5 * α ^ 4 * z ^ 4 * u ^ 2 + 3 * z ^ 4 + 8 * z ^ 6 * α ^ 5 + 29 * z ^ 6 * α ^ 3 -
          22 * z ^ 6 * α ^ 4 - 2 * α ^ 6 * z ^ 6 - 20 * z ^ 6 * α ^ 2 + 7 * z ^ 6 * α +
          5 * bruteRadW α z * z ^ 4 * α - z ^ 4 * bruteRadW α z - 5 * α * bruteRadW α z * z ^ 2 +
          5 * α ^ 2 * bruteRadW α z * z ^ 2 + 2 * bruteRadW α z * z ^ 2 - bruteRadW α z -
          8 * u ^ 2 * z ^ 6 * α ^ 5 - 14 * u ^ 2 * z ^ 6 * α ^ 3 + 15 * u ^ 2 * z ^ 6 * α ^ 4 +
          2 * u ^ 2 * α ^ 6 * z ^ 6 + 6 * u ^ 2 * z ^ 6 * α ^ 2 - u ^ 2 * z ^ 6 * α +
          7 * z ^ 2 * α - 7 * z ^ 2 * α ^ 2 - u ^ 2 * α * z ^ 2 + u ^ 2 * α ^ 2 * z ^ 2 +
          z ^ 2 * u ^ 2 * α * bruteRadW α z - u ^ 2 * α ^ 2 * z ^ 2 * bruteRadW α z -
          6 * u ^ 2 * α ^ 3 * bruteRadW α z * z ^ 4 + 3 * u ^ 2 * α ^ 4 * bruteRadW α z * z ^ 4 +
          4 * u ^ 2 * α ^ 2 * bruteRadW α z * z ^ 4 - u ^ 2 * bruteRadW α z * z ^ 4 * α -
          10 * α ^ 2 * bruteRadW α z * z ^ 4 + 9 * α ^ 3 * bruteRadW α z * z ^ 4 -
          4 * α ^ 4 * bruteRadW α z * z ^ 4 - 3 * z ^ 2) := by
  have hFo := bruteDenomD_mul_upperOddAnalytic hα0.le hα1.le hz hu
  have hW0 : bruteRadW α z ^ 2 -
      (1 - z) * (z + 1) * (1 - z + 2 * z * α) * (1 + z - 2 * z * α) = 0 :=
    sub_eq_zero.mpr (sq_bruteRadW hα0.le hα1.le hz)
  have ha_m1 : α - 1 ≠ 0 := by linarith
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero 2 hz0))
    (pow_ne_zero 2 ha_m1))
  set dg := 8 * z ^ 7 * (-1 + z) * (z + 1) * (-1 + α) ^ 4 *
    (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2) * α ^ 3
  have hLHS : 2 * z ^ 2 * (α - 1) ^ 2 *
        (4 * z ^ 5 * α ^ 3 / (α - 1) * bruteDenomM α z u * upperOddAnalytic α z u) =
      u * z * ((-u ^ 2 * α ^ 2 * z + u ^ 2 * α * z) * (dg * lowerEval α z 0) +
        (-1 + α - z ^ 2 * α ^ 3 + α ^ 3 * z ^ 2 * u ^ 2 + u ^ 2 * α * z ^ 2 -
          2 * u ^ 2 * α ^ 2 * z ^ 2 + z ^ 2 - 3 * α * z ^ 2 + 3 * α ^ 2 * z ^ 2) *
          (dg * upperEval α z 0) + (α * u ^ 2 - α + 1) * dg) := by
    calc 2 * z ^ 2 * (α - 1) ^ 2 *
            (4 * z ^ 5 * α ^ 3 / (α - 1) * bruteDenomM α z u * upperOddAnalytic α z u)
        = 2 * z ^ 2 * (α - 1) * ((α - 1) * (4 * z ^ 5 * α ^ 3 / (α - 1))) *
            bruteDenomM α z u * upperOddAnalytic α z u := by ring
      _ = dg * (bruteDenomD α z u * upperOddAnalytic α z u) := by
          rw [mul_div_cancel₀ _ ha_m1, bruteDenomM_eq_mul_bruteDenomD]; dsimp only [dg]; ring
      _ = _ := by rw [hFo]; ring
  rw [hLHS, dg_mul_upperEval_zero hα0 hα1 hz hz0, dg_mul_lowerEval_zero hα0 hα1 hz hz0,
    show dg = _ from norm_common_factor hα0.le hα1.le hz, bruteXi1_def, bruteXi2_def]
  generalize bruteRadW α z = W at hW0 ⊢
  generalize -3 * z ^ 4 * α ^ 2 + α ^ 2 * W * z ^ 2 + 3 * z ^ 2 * α ^ 2 + 3 * z ^ 4 * α -
    α * W * z ^ 2 - 3 * z ^ 2 * α - z ^ 4 + W * z ^ 2 + 2 * z ^ 2 - 1 - W = p₁
  have hfactor : ∀ b₁ b₂ b₃ a₁ a₂ a₃ : ℝ,
      u * z * (b₁ * (p₁ * a₁ * a₂) + b₂ * (2 * z ^ 3 * (-1 + α) ^ 2 * α * (p₁ * a₂)) +
        b₃ * (p₁ * a₃)) =
      u * p₁ * (z * (b₁ * (a₁ * a₂) + b₂ * (2 * z ^ 3 * (-1 + α) ^ 2 * α * a₂) + b₃ * a₃)) :=
    fun _ _ _ _ _ _ ↦ by ring
  rw [hfactor, show ∀ Q : ℝ, 2 * z ^ 2 * (α - 1) ^ 2 * (u * p₁ * Q) =
    u * p₁ * (2 * z ^ 2 * (α - 1) ^ 2 * Q) from fun _ ↦ by ring]
  congr 1; apply sub_eq_zero.mp
  calc _ = z * (-z * u ^ 2 * α * (1 - α) * (1 - α ^ 2 * z ^ 2)) *
        (W ^ 2 - (1 - z) * (z + 1) * (1 - z + 2 * z * α) * (1 + z - 2 * z * α)) := by ring
    _ = 0 := by rw [hW0, mul_zero]
/-- Explicit solved equation for `(4 z^5 α^3 / (α - 1) / u) M F_o` when `u ≠ 0`. -/
theorem bruteDenomM_mul_upperOddAnalytic {α z u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) (hu : |u| ≤ 1) (hu0 : u ≠ 0) :
    4 * z ^ 5 * α ^ 3 / (α - 1) / u * bruteDenomM α z u * upperOddAnalytic α z u =
      (-3 * z ^ 4 * α ^ 2 + α ^ 2 * bruteRadW α z * z ^ 2 + 3 * z ^ 2 * α ^ 2 + 3 * z ^ 4 * α -
          α * bruteRadW α z * z ^ 2 - 3 * z ^ 2 * α - z ^ 4 + bruteRadW α z * z ^ 2 + 2 * z ^ 2 -
          1 - bruteRadW α z) *
        (1 + 12 * z ^ 4 * α ^ 4 + 27 * z ^ 4 * α ^ 2 - 25 * z ^ 4 * α ^ 3 - 14 * z ^ 4 * α - z ^ 6 -
          7 * z ^ 4 * u ^ 2 * α ^ 2 + 2 * z ^ 4 * u ^ 2 * α + 10 * z ^ 4 * u ^ 2 * α ^ 3 -
          5 * α ^ 4 * z ^ 4 * u ^ 2 + 3 * z ^ 4 + 8 * z ^ 6 * α ^ 5 + 29 * z ^ 6 * α ^ 3 -
          22 * z ^ 6 * α ^ 4 - 2 * α ^ 6 * z ^ 6 - 20 * z ^ 6 * α ^ 2 + 7 * z ^ 6 * α +
          5 * bruteRadW α z * z ^ 4 * α - z ^ 4 * bruteRadW α z - 5 * α * bruteRadW α z * z ^ 2 +
          5 * α ^ 2 * bruteRadW α z * z ^ 2 + 2 * bruteRadW α z * z ^ 2 - bruteRadW α z -
          8 * u ^ 2 * z ^ 6 * α ^ 5 - 14 * u ^ 2 * z ^ 6 * α ^ 3 + 15 * u ^ 2 * z ^ 6 * α ^ 4 +
          2 * u ^ 2 * α ^ 6 * z ^ 6 + 6 * u ^ 2 * z ^ 6 * α ^ 2 - u ^ 2 * z ^ 6 * α +
          7 * z ^ 2 * α - 7 * z ^ 2 * α ^ 2 - u ^ 2 * α * z ^ 2 + u ^ 2 * α ^ 2 * z ^ 2 +
          z ^ 2 * u ^ 2 * α * bruteRadW α z - u ^ 2 * α ^ 2 * z ^ 2 * bruteRadW α z -
          6 * u ^ 2 * α ^ 3 * bruteRadW α z * z ^ 4 + 3 * u ^ 2 * α ^ 4 * bruteRadW α z * z ^ 4 +
          4 * u ^ 2 * α ^ 2 * bruteRadW α z * z ^ 4 - u ^ 2 * bruteRadW α z * z ^ 4 * α -
          10 * α ^ 2 * bruteRadW α z * z ^ 4 + 9 * α ^ 3 * bruteRadW α z * z ^ 4 -
          4 * α ^ 4 * bruteRadW α z * z ^ 4 - 3 * z ^ 2) := by
  have h := bruteDenomM_mul_upperOddAnalytic_mul_u hα0 hα1 hz hz0 hu
  apply mul_left_cancel₀ hu0
  have hL : u * (4 * z ^ 5 * α ^ 3 / (α - 1) / u * bruteDenomM α z u * upperOddAnalytic α z u) =
      4 * z ^ 5 * α ^ 3 / (α - 1) * bruteDenomM α z u * upperOddAnalytic α z u := by
    calc u * (4 * z ^ 5 * α ^ 3 / (α - 1) / u * bruteDenomM α z u * upperOddAnalytic α z u)
        = u * (4 * z ^ 5 * α ^ 3 / (α - 1) / u) * bruteDenomM α z u * upperOddAnalytic α z u := by
          ring
      _ = _ := by rw [mul_div_cancel₀ _ hu0]
  rw [hL, h, mul_assoc]
/-- Explicit solved equation for `8 z^5 α^2 M G_e` in terms of `α`, `z`, `u`, and `W`. -/
theorem bruteDenomM_mul_lowerEvenAnalytic {α z u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) (hu : |u| ≤ 1) :
    8 * z ^ 5 * α ^ 2 * bruteDenomM α z u * lowerEvenAnalytic α z u =
      (-3 * z ^ 4 * α ^ 2 + α ^ 2 * bruteRadW α z * z ^ 2 + 3 * z ^ 2 * α ^ 2 + 3 * z ^ 4 * α -
          α * bruteRadW α z * z ^ 2 - 3 * z ^ 2 * α - z ^ 4 + bruteRadW α z * z ^ 2 + 2 * z ^ 2 -
          1 - bruteRadW α z) *
        (2 * α ^ 4 * z ^ 4 * u ^ 2 - 2 * α ^ 4 * u ^ 4 * z ^ 4 - 6 * z ^ 4 * u ^ 2 * α ^ 3 +
          2 * z ^ 4 * α ^ 3 + 4 * α ^ 3 * u ^ 4 * z ^ 4 - z ^ 4 * α ^ 2 -
          2 * α ^ 2 * u ^ 4 * z ^ 4 + α ^ 2 * bruteRadW α z * z ^ 2 + 6 * z ^ 4 * u ^ 2 * α ^ 2 -
          3 * z ^ 2 * α ^ 2 - 2 * z ^ 4 * u ^ 2 * α + 2 * z ^ 2 * α + 1 - bruteRadW α z - z ^ 2) *
        (2 * z ^ 2 * α ^ 2 - 2 * z ^ 2 * α + z ^ 2 - 1 + bruteRadW α z) := by
  have hGe := bruteDenomD_mul_lowerEvenAnalytic hα0.le hα1.le hz hu
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hz0) (by linarith : -1 + α ≠ 0))
    hα0.ne')
  set dg := 8 * z ^ 7 * (-1 + z) * (z + 1) * (-1 + α) ^ 4 *
    (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2) * α ^ 3
  have hLHS : z ^ 2 * (-1 + α) * α *
        (8 * z ^ 5 * α ^ 2 * bruteDenomM α z u * lowerEvenAnalytic α z u) =
      -α * z ^ 2 * ((-α * u ^ 4 * z + α ^ 2 * u ^ 4 * z - u ^ 2 * z + 2 * u ^ 2 * α * z -
        u ^ 2 * α ^ 2 * z) * (dg * upperEval α z 0) + (1 - α) * (dg * lowerEval α z 0)) := by
    calc z ^ 2 * (-1 + α) * α * (8 * z ^ 5 * α ^ 2 * bruteDenomM α z u * lowerEvenAnalytic α z u)
        = dg * (bruteDenomD α z u * lowerEvenAnalytic α z u) := by
          rw [bruteDenomM_eq_mul_bruteDenomD]; dsimp only [dg]; ring
      _ = _ := by rw [hGe]; ring
  rw [hLHS, dg_mul_upperEval_zero hα0 hα1 hz hz0, dg_mul_lowerEval_zero hα0 hα1 hz hz0,
    bruteXi1_def, bruteXi2_def]
  generalize bruteRadW α z = W
  generalize -3 * z ^ 4 * α ^ 2 + α ^ 2 * W * z ^ 2 + 3 * z ^ 2 * α ^ 2 + 3 * z ^ 4 * α -
    α * W * z ^ 2 - 3 * z ^ 2 * α - z ^ 4 + W * z ^ 2 + 2 * z ^ 2 - 1 - W = p₁
  generalize 2 * z ^ 2 * α ^ 2 - 2 * z ^ 2 * α + z ^ 2 - 1 + W = p₂; ring
/-- Explicit `u`-cleared solved equation for `8 z^6 (1 - α) α^2 M G_o` valid for all `|u| ≤ 1`. -/
theorem bruteDenomM_mul_lowerOddAnalytic_mul_u {α z u : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : |z| < 1) (hz0 : z ≠ 0) (hu : |u| ≤ 1) :
    8 * z ^ 6 * (1 - α) * α ^ 2 * bruteDenomM α z u * lowerOddAnalytic α z u =
      u * (2 * z ^ 2 * α ^ 2 - 2 * z ^ 2 * α + z ^ 2 - 1 + bruteRadW α z) *
        (2 * z ^ 4 * u ^ 2 * α ^ 3 - 2 * z ^ 4 * α ^ 3 - 3 * z ^ 4 * u ^ 2 * α ^ 2 + z ^ 4 * α ^ 2 -
          α ^ 2 * bruteRadW α z * z ^ 2 + 3 * z ^ 2 * α ^ 2 - u ^ 2 * α ^ 2 * z ^ 2 +
          u ^ 2 * α ^ 2 * z ^ 2 * bruteRadW α z + z ^ 4 * u ^ 2 * α + u ^ 2 * α * z ^ 2 -
          z ^ 2 * u ^ 2 * α * bruteRadW α z - 2 * z ^ 2 * α + z ^ 2 + bruteRadW α z - 1) *
        (z * α + 1) * (-1 + z * α) *
        (-3 * z ^ 4 * α ^ 2 + α ^ 2 * bruteRadW α z * z ^ 2 + 3 * z ^ 2 * α ^ 2 + 3 * z ^ 4 * α -
          α * bruteRadW α z * z ^ 2 - 3 * z ^ 2 * α - z ^ 4 + bruteRadW α z * z ^ 2 + 2 * z ^ 2 -
          1 - bruteRadW α z) := by
  have hGo := bruteDenomD_mul_lowerOddAnalytic hα0.le hα1.le hz hu
  apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr hz0) hα0.ne')
  set dg := 8 * z ^ 7 * (-1 + z) * (z + 1) * (-1 + α) ^ 4 *
    (-1 + z ^ 2 - 3 * z ^ 2 * α + 3 * z ^ 2 * α ^ 2) * α ^ 3
  have hLHS : -z * α * (8 * z ^ 6 * (1 - α) * α ^ 2 * bruteDenomM α z u * lowerOddAnalytic α z u) =
      -u * z * α * ((-u ^ 2 * z + u ^ 2 * α * z) * (dg * upperEval α z 0) +
        (-u ^ 2 * α * z ^ 2 + 1 + u ^ 2 * α ^ 2 * z ^ 2 - α ^ 2 * z ^ 2) *
          (dg * lowerEval α z 0)) := by
    calc -z * α * (8 * z ^ 6 * (1 - α) * α ^ 2 * bruteDenomM α z u * lowerOddAnalytic α z u)
        = dg * (bruteDenomD α z u * lowerOddAnalytic α z u) := by
          rw [bruteDenomM_eq_mul_bruteDenomD]; dsimp only [dg]; ring
      _ = _ := by rw [hGo]; ring
  rw [hLHS, dg_mul_upperEval_zero hα0 hα1 hz hz0, dg_mul_lowerEval_zero hα0 hα1 hz hz0,
    bruteXi1_def, bruteXi2_def]
  generalize bruteRadW α z = W
  generalize -3 * z ^ 4 * α ^ 2 + α ^ 2 * W * z ^ 2 + 3 * z ^ 2 * α ^ 2 + 3 * z ^ 4 * α -
    α * W * z ^ 2 - 3 * z ^ 2 * α - z ^ 4 + W * z ^ 2 + 2 * z ^ 2 - 1 - W = p₁
  generalize 2 * z ^ 2 * α ^ 2 - 2 * z ^ 2 * α + z ^ 2 - 1 + W = p₂; ring
/-- Explicit solved equation for `(8 z^6 (1 - α) α^2 / u) M G_o` when `u ≠ 0`. -/
theorem bruteDenomM_mul_lowerOddAnalytic {α z u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : |z| < 1)
    (hz0 : z ≠ 0) (hu : |u| ≤ 1) (hu0 : u ≠ 0) :
    8 * z ^ 6 * (1 - α) * α ^ 2 / u * bruteDenomM α z u * lowerOddAnalytic α z u =
      (2 * z ^ 2 * α ^ 2 - 2 * z ^ 2 * α + z ^ 2 - 1 + bruteRadW α z) *
        (2 * z ^ 4 * u ^ 2 * α ^ 3 - 2 * z ^ 4 * α ^ 3 - 3 * z ^ 4 * u ^ 2 * α ^ 2 + z ^ 4 * α ^ 2 -
          α ^ 2 * bruteRadW α z * z ^ 2 + 3 * z ^ 2 * α ^ 2 - u ^ 2 * α ^ 2 * z ^ 2 +
          u ^ 2 * α ^ 2 * z ^ 2 * bruteRadW α z + z ^ 4 * u ^ 2 * α + u ^ 2 * α * z ^ 2 -
          z ^ 2 * u ^ 2 * α * bruteRadW α z - 2 * z ^ 2 * α + z ^ 2 + bruteRadW α z - 1) *
        (z * α + 1) * (-1 + z * α) *
        (-3 * z ^ 4 * α ^ 2 + α ^ 2 * bruteRadW α z * z ^ 2 + 3 * z ^ 2 * α ^ 2 + 3 * z ^ 4 * α -
          α * bruteRadW α z * z ^ 2 - 3 * z ^ 2 * α - z ^ 4 + bruteRadW α z * z ^ 2 + 2 * z ^ 2 -
          1 - bruteRadW α z) := by
  have h := bruteDenomM_mul_lowerOddAnalytic_mul_u hα0 hα1 hz hz0 hu
  apply mul_left_cancel₀ hu0
  have hL : u * (8 * z ^ 6 * (1 - α) * α ^ 2 / u * bruteDenomM α z u * lowerOddAnalytic α z u) =
      8 * z ^ 6 * (1 - α) * α ^ 2 * bruteDenomM α z u * lowerOddAnalytic α z u := by
    calc _ = u * (8 * z ^ 6 * (1 - α) * α ^ 2 / u) * bruteDenomM α z u * lowerOddAnalytic α z u :=
          by ring
      _ = _ := by rw [mul_div_cancel₀ _ hu0]
  rw [hL, h]; simp only [mul_assoc]
/-- Asymmetric intended-domain non-vacuity check at `(α, z, u) = (1 / 3, 1 / 5, 2 / 7)` confirming
that all standing hypotheses hold simultaneously and `bruteDenomM (1 / 3) (1 / 5) (2 / 7) ≠ 0`. -/
theorem bruteForce_nonvacuity_benchmark :
    (0 : ℝ) < 1 / 3 ∧ (1 / 3 : ℝ) < 1 ∧ |(1 / 5 : ℝ)| < 1 ∧ (1 / 5 : ℝ) ≠ 0 ∧
      |(2 / 7 : ℝ)| ≤ 1 ∧ (2 / 7 : ℝ) ≠ 0 ∧ |bruteRootS1 (1 / 3) (1 / 5)| < 1 ∧
      1 < |bruteRootS3 (1 / 3) (1 / 5)| ∧ bruteDenomM (1 / 3) (1 / 5) (2 / 7) ≠ 0 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    abs_bruteRootS1_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    one_lt_abs_bruteRootS3 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    by norm_num [bruteDenomM]⟩

end Papers.arxiv_2111_02181
