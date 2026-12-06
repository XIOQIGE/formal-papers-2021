module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Kronenburg, "Some Weighted
   Generalized Fibonacci Number Summation Identities, Part 2", arXiv:2106.11838,
   https://arxiv.org/abs/2106.11838. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11838.Identities
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quadratic Weighted Generalized Fibonacci Summation Identities

Formalizes under standard Lean axioms Sections 1, 2, and 5 of M. J. Kronenburg's *Some Weighted
Generalized Fibonacci Number Summation Identities, Part 2* (`arXiv:2106.11838`, compiled
`main.tex`).

## Main declarations & Source correspondence
* Sec. 1 (`delta1`, `delta2`, `pres`, `qres`, `res1`–`res6`, `d=0`/`b=0`): `quadDelta1`,
  `quadDelta2`, `quadP2`, `quadP2Minus`, `quadP2Plus`, `quadQ2`, `quadQ2_zero`, `quadQ2_succ_sub`,
  `sum_pow_mul_genFib_mul_genFib`–`sum_pow_mul_nat_pow_five_mul_genFib_mul_genFib`.
* Sec. 2 & 11 (`quadspec1`, `quadspec2`, `taylor`, `reslist1`, `resultconv1`): `quadDelta1_self`–
  `quadQ2_neg_right`, `taylor_limit_formula`, `tendsto_neg_one_pow_mul_pow_sub_div`,
  `tendsto_pow_sub_one_div`, `sum_pow_mul_genFib_add_one`,
  `rat_one_sub_three_mul_add_sq_ne_zero`, `rat_one_add_three_mul_add_sq_ne_zero`,
  `sum_neg_one_pow_genFib_add_one`–`sum_genFib_add_sub_one`,
  `tendsto_sum_pow_mul_genFib_add_one_eq_reslist1`,
  `tendsto_sum_pow_mul_genFib_add_sub_one_eq_resultconv1`.
* Sec. 5 (`r1`, `r2`, `quadexpr`, `sumres`, `firstsum`): `quadR1`, `quadR2`, `quadS1`, `quadS2`,
  `quadExpr_eq_mul_quadQ2`, `quadZ1`, `quadZ2`, `quadZ1Star`, `quadZ2Star`,
  `sum_pow_mul_fib_mul_fib`–`genFib_mul_genFib_eq_fifth`.

## Formalization Notes (`arXiv:2106.11838`)
1. Sec. 5 (l. 323, 334): `Z₁, Z₂` omit `x` on constant Lucas terms
   (`quadZ1_printed_add_quadZ2_printed_counterexample`).
2. Sec. 5 (l. 364): `F_m L_n = F_{m-1} F_n + F_{m+1} F_n` swaps indices
   (`fib_mul_lucas_printed_counterexample`).
3. Sec. 5 (l. 393): `β L_n + α F_n = (G_{-1} G_1 - G_0^2) G_n` adds spurious determinant
   (`beta_lucas_add_alpha_fib_printed_counterexample`).
4. Sec. 5 (l. 473): binomial upper limit `n` instead of `v`
   (`sum_choose_printed_upper_limit_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2106_11838
open scoped BigOperators

private theorem neg_one_zpow_eq_of_even_sub {K : Type*} [Field K] {a b : ℤ} (h : Even (a - b)) :
    (-1 : K) ^ a = (-1 : K) ^ b := by
  simp only [← Int.cast_negOnePow K, (Int.negOnePow_eq_iff a b).mpr h]
private theorem neg_one_zpow_sq {K : Type*} [Field K] (a : ℤ) :
    (-1 : K) ^ a * (-1 : K) ^ a = 1 := by
  rw [← zpow_add₀ (by simp), ← two_mul]
  exact (neg_one_zpow_eq_of_even_sub (b := 0) ⟨a, by ring⟩).trans (zpow_zero _)

/-! ### Section 1: Core Polynomials and Section 5 Linear-Operator Bridge -/

/-- First denominator polynomial `Δ₁(b, d, x) = 1 - L_{b+d} x + (-1)^{b+d} x²`. -/
def quadDelta1 {K : Type*} [Field K] (b d : ℤ) (x : K) : K :=
  1 - (Int.lucas (b + d) : K) * x + (-1 : K) ^ (b + d) * x ^ 2
/-- Definitional unfolding of `quadDelta1`. -/
theorem quadDelta1_def {K : Type*} [Field K] (b d : ℤ) (x : K) :
    quadDelta1 b d x = 1 - (Int.lucas (b + d) : K) * x + (-1 : K) ^ (b + d) * x ^ 2 := rfl

/-- Second denominator polynomial `Δ₂(b, d, x) = 1 - (-1)^d L_{b-d} x + (-1)^{b-d} x²`. -/
def quadDelta2 {K : Type*} [Field K] (b d : ℤ) (x : K) : K :=
  1 - (-1 : K) ^ d * (Int.lucas (b - d) : K) * x + (-1 : K) ^ (b - d) * x ^ 2
/-- Definitional unfolding of `quadDelta2`. -/
theorem quadDelta2_def {K : Type*} [Field K] (b d : ℤ) (x : K) : quadDelta2 b d x =
    1 - (-1 : K) ^ d * (Int.lucas (b - d) : K) * x + (-1 : K) ^ (b - d) * x ^ 2 := rfl

/-- Binomial numerator polynomial `P₂(v, w)` for quadratic generalized Fibonacci sums. -/
def quadP2 {K : Type*} [Field K] (G H : ℤ → K) (a b c d : ℤ) (x : K) (v : ℕ) (w : ℤ) : K :=
  ∑ k ∈ Finset.range (v + 1), (Nat.choose v k : K) * (-1 : K) ^ ((b + d + 1) * (k : ℤ)) *
    x ^ k * G (a + b * w - b * (k : ℤ)) * H (c + d * w - d * (k : ℤ))
/-- Definitional unfolding of `quadP2`. -/
theorem quadP2_def {K : Type*} [Field K] (G H : ℤ → K) (a b c d : ℤ) (x : K) (v : ℕ) (w : ℤ) :
    quadP2 G H a b c d x v w = ∑ k ∈ Finset.range (v + 1), (Nat.choose v k : K) *
      (-1 : K) ^ ((b + d + 1) * (k : ℤ)) * x ^ k *
      G (a + b * w - b * (k : ℤ)) * H (c + d * w - d * (k : ℤ)) := rfl

/-- Evaluation of `quadP2` at order `v = 0`. -/
@[simp] theorem quadP2_zero {K : Type*} [Field K] (G H : ℤ → K) (a b c d : ℤ) (x : K) (w : ℤ) :
    quadP2 G H a b c d x 0 w = G (a + b * w) * H (c + d * w) := by simp [quadP2_def]

/-- Downward-shifted numerator polynomial `P₂⁻(v, w)` with `a` and `c` shifted by `-1`. -/
def quadP2Minus {K : Type*} [Field K] (G H : ℤ → K) (a b c d : ℤ) (x : K) (v : ℕ) (w : ℤ) : K :=
  quadP2 G H (a - 1) b (c - 1) d x v w
/-- Definitional unfolding of `quadP2Minus`. -/
@[simp] theorem quadP2Minus_def {K : Type*} [Field K] (G H : ℤ → K) (a b c d : ℤ) (x : K) (v : ℕ)
    (w : ℤ) : quadP2Minus G H a b c d x v w = quadP2 G H (a - 1) b (c - 1) d x v w := rfl

/-- Upward-shifted numerator polynomial `P₂⁺(v, w)` with `a` and `c` shifted by `+1`. -/
def quadP2Plus {K : Type*} [Field K] (G H : ℤ → K) (a b c d : ℤ) (x : K) (v : ℕ) (w : ℤ) : K :=
  quadP2 G H (a + 1) b (c + 1) d x v w
/-- Definitional unfolding of `quadP2Plus`. -/
@[simp] theorem quadP2Plus_def {K : Type*} [Field K] (G H : ℤ → K) (a b c d : ℤ) (x : K) (v : ℕ)
    (w : ℤ) : quadP2Plus G H a b c d x v w = quadP2 G H (a + 1) b (c + 1) d x v w := rfl

/-- Telescoping rational term `Q₂(v, w)` for quadratic generalized Fibonacci sums. -/
def quadQ2 {K : Type*} [Field K] (G H : ℤ → K) (a b c d : ℤ) (x : K) (v : ℕ) (w : ℤ) : K :=
  1 / 5 * ((2 / quadDelta1 b d x ^ v + 3 / quadDelta2 b d x ^ v) * quadP2 G H a b c d x v w +
    (1 / quadDelta1 b d x ^ v - 1 / quadDelta2 b d x ^ v) *
      (quadP2 G H (a - 1) b (c - 1) d x v w + quadP2 G H (a + 1) b (c + 1) d x v w))
/-- Definitional unfolding of `quadQ2`. -/
theorem quadQ2_def {K : Type*} [Field K] (G H : ℤ → K) (a b c d : ℤ) (x : K) (v : ℕ) (w : ℤ) :
    quadQ2 G H a b c d x v w = 1 / 5 * ((2 / quadDelta1 b d x ^ v + 3 / quadDelta2 b d x ^ v) *
      quadP2 G H a b c d x v w + (1 / quadDelta1 b d x ^ v - 1 / quadDelta2 b d x ^ v) *
        (quadP2 G H (a - 1) b (c - 1) d x v w + quadP2 G H (a + 1) b (c + 1) d x v w)) := rfl

/-- Equivalent expression of `quadQ2` in terms of `quadP2Minus` and `quadP2Plus`. -/
theorem quadQ2_eq_add_minus_plus {K : Type*} [Field K] (G H : ℤ → K) (a b c d : ℤ) (x : K)
    (v : ℕ) (w : ℤ) : quadQ2 G H a b c d x v w =
      1 / 5 * ((2 / quadDelta1 b d x ^ v + 3 / quadDelta2 b d x ^ v) * quadP2 G H a b c d x v w +
        (1 / quadDelta1 b d x ^ v - 1 / quadDelta2 b d x ^ v) *
          (quadP2Minus G H a b c d x v w + quadP2Plus G H a b c d x v w)) := rfl

/-- At `v = 0`, `quadQ2` collapses to `G (a + b * w) * H (c + d * w)`. -/
@[simp] theorem quadQ2_zero {K : Type*} [Field K] [CharZero K] (G H : ℤ → K) (a b c d : ℤ)
    (x : K) (w : ℤ) : quadQ2 G H a b c d x 0 w = G (a + b * w) * H (c + d * w) := by
  rw [quadQ2_def, pow_zero, pow_zero, div_one, div_one, sub_self, zero_mul, add_zero, quadP2_zero]
  field_simp; ring

/-- First linear auxiliary polynomial `R₁(v, w)`. -/
def quadR1 {K : Type*} [Field K] (G : ℤ → K) (a b c d : ℤ) (x : K) (v : ℕ) (w : ℤ) : K :=
  ∑ k ∈ Finset.range (v + 1), (Nat.choose v k : K) * (-1 : K) ^ ((b + d + 1) * (k : ℤ)) *
    x ^ k * G (a + c + (b + d) * (w - (k : ℤ)))
/-- Definitional unfolding of `quadR1`. -/
theorem quadR1_def {K : Type*} [Field K] (G : ℤ → K) (a b c d : ℤ) (x : K) (v : ℕ) (w : ℤ) :
    quadR1 G a b c d x v w = ∑ k ∈ Finset.range (v + 1), (Nat.choose v k : K) *
      (-1 : K) ^ ((b + d + 1) * (k : ℤ)) * x ^ k * G (a + c + (b + d) * (w - (k : ℤ))) := rfl

/-- Second linear auxiliary polynomial `R₂(v, w)`. -/
def quadR2 {K : Type*} [Field K] (G : ℤ → K) (a b c d : ℤ) (x : K) (v : ℕ) (w : ℤ) : K :=
  ∑ k ∈ Finset.range (v + 1), (Nat.choose v k : K) * (-1 : K) ^ ((b + 1) * (k : ℤ)) *
    x ^ k * G (a - c + (b - d) * (w - (k : ℤ)))
/-- Definitional unfolding of `quadR2`. -/
theorem quadR2_def {K : Type*} [Field K] (G : ℤ → K) (a b c d : ℤ) (x : K) (v : ℕ) (w : ℤ) :
    quadR2 G a b c d x v w = ∑ k ∈ Finset.range (v + 1), (Nat.choose v k : K) *
      (-1 : K) ^ ((b + 1) * (k : ℤ)) * x ^ k * G (a - c + (b - d) * (w - (k : ℤ))) := rfl

/-- First linear combination polynomial `S₁(v, w)`. -/
def quadS1 {K : Type*} [Field K] (G H : ℤ → K) (a b c d : ℤ) (x : K) (v : ℕ) (w : ℤ) : K :=
  (3 * H 0 - H 1) * quadR1 G a b c d x v w + (2 * H 1 - H 0) * quadR1 G (a + 1) b c d x v w
/-- Definitional unfolding of `quadS1`. -/
theorem quadS1_def {K : Type*} [Field K] (G H : ℤ → K) (a b c d : ℤ) (x : K) (v : ℕ) (w : ℤ) :
    quadS1 G H a b c d x v w = (3 * H 0 - H 1) * quadR1 G a b c d x v w +
      (2 * H 1 - H 0) * quadR1 G (a + 1) b c d x v w := rfl

/-- Second linear combination polynomial `S₂(v, w)`. -/
def quadS2 {K : Type*} [Field K] (G H : ℤ → K) (a b c d : ℤ) (x : K) (v : ℕ) (w : ℤ) : K :=
  (2 * H 0 + H 1) * quadR2 G a b c d x v w - (2 * H 1 - H 0) * quadR2 G (a + 1) b c d x v w
/-- Definitional unfolding of `quadS2`. -/
theorem quadS2_def {K : Type*} [Field K] (G H : ℤ → K) (a b c d : ℤ) (x : K) (v : ℕ) (w : ℤ) :
    quadS2 G H a b c d x v w = (2 * H 0 + H 1) * quadR2 G a b c d x v w -
      (2 * H 1 - H 0) * quadR2 G (a + 1) b c d x v w := rfl

/-- Evaluation of `quadS1` in terms of `quadP2`, `quadP2Minus`, and `quadP2Plus`. -/
theorem quadS1_eq {K : Type*} [Field K] {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H)
    (a b c d : ℤ) (x : K) (v : ℕ) (w : ℤ) :
    quadS1 G H a b c d x v w = 2 * quadP2 G H a b c d x v w +
      quadP2 G H (a - 1) b (c - 1) d x v w + quadP2 G H (a + 1) b (c + 1) d x v w := by
  rw [quadS1_def, quadR1_def, quadR1_def, quadP2_def, quadP2_def, quadP2_def]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hp := hG.prodsec1 hH (a + b * w - b * (k : ℤ)) (c + d * w - d * (k : ℤ))
  rw [show a + b * w - b * (k : ℤ) + (c + d * w - d * (k : ℤ)) =
      a + c + (b + d) * (w - (k : ℤ)) by ring,
    show a + c + (b + d) * (w - (k : ℤ)) + 1 = a + 1 + c + (b + d) * (w - (k : ℤ)) by ring] at hp
  simp only [show a - 1 + b * w - b * (k : ℤ) = a + b * w - b * (k : ℤ) - 1 by omega,
    show c - 1 + d * w - d * (k : ℤ) = c + d * w - d * (k : ℤ) - 1 by omega,
    show a + 1 + b * w - b * (k : ℤ) = a + b * w - b * (k : ℤ) + 1 by omega,
    show c + 1 + d * w - d * (k : ℤ) = c + d * w - d * (k : ℤ) + 1 by omega]
  linear_combination (Nat.choose v k : K) * (-1 : K) ^ ((b + d + 1) * (k : ℤ)) * x ^ k * hp

/-- Sign-weighted evaluation of `quadS2` in terms of `quadP2`, `quadP2Minus`, and `quadP2Plus`. -/
theorem neg_one_pow_mul_quadS2_eq {K : Type*} [Field K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (a b c d : ℤ) (x : K) (v : ℕ) (w : ℤ) :
    (-1 : K) ^ (c + d * w) * quadS2 G H a b c d x v w = 3 * quadP2 G H a b c d x v w -
      quadP2 G H (a - 1) b (c - 1) d x v w - quadP2 G H (a + 1) b (c + 1) d x v w := by
  rw [quadS2_def, quadR2_def, quadR2_def, quadP2_def, quadP2_def, quadP2_def]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hp := hG.prodsec2 hH (a + b * w - b * (k : ℤ)) (c + d * w - d * (k : ℤ))
  rw [show a + b * w - b * (k : ℤ) - (c + d * w - d * (k : ℤ)) =
      a - c + (b - d) * (w - (k : ℤ)) by ring,
    show a - c + (b - d) * (w - (k : ℤ)) + 1 = a + 1 - c + (b - d) * (w - (k : ℤ)) by ring] at hp
  simp only [show a - 1 + b * w - b * (k : ℤ) = a + b * w - b * (k : ℤ) - 1 by omega,
    show c - 1 + d * w - d * (k : ℤ) = c + d * w - d * (k : ℤ) - 1 by omega,
    show a + 1 + b * w - b * (k : ℤ) = a + b * w - b * (k : ℤ) + 1 by omega,
    show c + 1 + d * w - d * (k : ℤ) = c + d * w - d * (k : ℤ) + 1 by omega]
  have hsign : (-1 : K) ^ (c + d * w) * (-1 : K) ^ ((b + 1) * (k : ℤ)) =
      (-1 : K) ^ ((b + d + 1) * (k : ℤ)) * (-1 : K) ^ (c + d * w - d * (k : ℤ)) := by
    rw [← zpow_add₀ (by simp), ← zpow_add₀ (by simp)]; congr 1; ring
  calc _ = (Nat.choose v k : K) * x ^ k *
        ((-1 : K) ^ (c + d * w) * (-1 : K) ^ ((b + 1) * (k : ℤ))) *
        ((2 * H 0 + H 1) * G (a - c + (b - d) * (w - (k : ℤ))) -
          (2 * H 1 - H 0) * G (a + 1 - c + (b - d) * (w - (k : ℤ)))) := by ring
    _ = (Nat.choose v k : K) * (-1 : K) ^ ((b + d + 1) * (k : ℤ)) * x ^ k *
        ((-1 : K) ^ (c + d * w - d * (k : ℤ)) *
          ((2 * H 0 + H 1) * G (a - c + (b - d) * (w - (k : ℤ))) -
            (2 * H 1 - H 0) * G (a + 1 - c + (b - d) * (w - (k : ℤ))))) := by
        rw [hsign]; ring
    _ = _ := by rw [hp]; ring

/-- Bridge identity connecting `quadS1`, `quadS2`, and `quadQ2`. -/
theorem quadExpr_eq_mul_quadQ2 {K : Type*} [Field K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (a b c d : ℤ) (x : K) (v : ℕ) (w : ℤ) :
    1 / 5 * (quadDelta1 b d x ^ (-(v : ℤ)) * x ^ w * quadS1 G H a b c d x v w +
        quadDelta2 b d x ^ (-(v : ℤ)) * (-1 : K) ^ (c + d * w) * x ^ w *
          quadS2 G H a b c d x v w) = x ^ w * quadQ2 G H a b c d x v w := by
  rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, quadQ2_def]
  linear_combination
    (1 / 5 : K) * x ^ w * (quadDelta1 b d x ^ v)⁻¹ * quadS1_eq hG hH a b c d x v w +
    (1 / 5 : K) * x ^ w * (quadDelta2 b d x ^ v)⁻¹ * neg_one_pow_mul_quadS2_eq hG hH a b c d x v w

private theorem quadQ2_eq_fifth_S1_add_S2 {K : Type*} [Field K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (a b c d : ℤ) (x : K) (v : ℕ) (w : ℤ) :
    quadQ2 G H a b c d x v w = 1 / 5 * (quadS1 G H a b c d x v w / quadDelta1 b d x ^ v +
      (-1 : K) ^ (c + d * w) * quadS2 G H a b c d x v w / quadDelta2 b d x ^ v) := by
  rw [quadQ2_def, quadS1_eq hG hH, neg_one_pow_mul_quadS2_eq hG hH]; ring
private theorem fib_step_mul_two (s m : ℤ) :
    Int.fib (m + 2 * s) + (-1 : ℤ) ^ s.natAbs * Int.fib m = Int.lucas s * Int.fib (m + s) := by
  have h1 := Int.two_mul_fib_add (m + s) s; have h2 := Int.two_mul_fib_sub (m + s) s
  rw [show m + s + s = m + 2 * s by omega] at h1
  rw [show m + s - s = m by omega] at h2; linarith
private theorem isGenFib_step_mul_two {R : Type*} [CommRing R] {u : ℤ → R}
    (hu : IsGenFib u) (s m : ℤ) :
    u (m + 2 * s) + ((s.negOnePow : ℤ) : R) * u m = (Int.lucas s : R) * u (m + s) := by
  have hf := congrArg (Int.cast (R := R)) (fib_step_mul_two s m)
  have hf1 := congrArg (Int.cast (R := R)) (fib_step_mul_two s (m + 1))
  rw [← Int.coe_negOnePow ℤ s] at hf hf1; push_cast at hf hf1
  rw [show m + 1 + 2 * s = m + 2 * s + 1 by omega, show m + 1 + s = m + s + 1 by omega] at hf1
  rw [hu.eq_fib_linear (m + 2 * s), hu.eq_fib_linear m, hu.eq_fib_linear (m + s)]
  linear_combination (u 1 - u 0) * hf + u 0 * hf1
private def linDelta {K : Type*} [Field K] (s : ℤ) (y : K) : K :=
  1 - (Int.lucas s : K) * y + (-1 : K) ^ s * y ^ 2
private def linR {K : Type*} [Field K] (u : ℤ → K) (a s : ℤ) (y : K) (v : ℕ) (w : ℤ) : K :=
  ∑ k ∈ Finset.range (v + 1), (Nat.choose v k : K) * (-1 : K) ^ ((s + 1) * (k : ℤ)) *
    y ^ k * u (a + s * w - s * (k : ℤ))
private theorem linR_zero {K : Type*} [Field K] (u : ℤ → K) (a s : ℤ) (y : K) (w : ℤ) :
    linR u a s y 0 w = u (a + s * w) := by simp [linR]
private theorem linR_succ_v {K : Type*} [Field K] (u : ℤ → K) (a s : ℤ) (y : K) (v : ℕ)
    (w : ℤ) : linR u a s y (v + 1) w =
      linR u a s y v w + (-1 : K) ^ (s + 1) * y * linR u a s y v (w - 1) := by
  let f : ℕ → K := fun k ↦ (-1 : K) ^ ((s + 1) * (k : ℤ)) * y ^ k * u (a + s * w - s * (k : ℤ))
  have hsucc : ∀ k : ℕ, f (k + 1) = (-1 : K) ^ (s + 1) * y *
      ((-1 : K) ^ ((s + 1) * (k : ℤ)) * y ^ k * u (a + s * (w - 1) - s * (k : ℤ))) := fun k ↦ by
    have hpow : (-1 : K) ^ ((s + 1) * ((k : ℤ) + 1)) =
        (-1 : K) ^ (s + 1) * (-1 : K) ^ ((s + 1) * (k : ℤ)) := by
      rw [mul_add, mul_one, zpow_add₀ (by simp), mul_comm]
    simp only [f, Nat.cast_add, Nat.cast_one, hpow, pow_succ,
      show a + s * w - s * ((k : ℤ) + 1) = a + s * (w - 1) - s * (k : ℤ) by ring]; ring
  have hR2 : (-1 : K) ^ (s + 1) * y * linR u a s y v (w - 1) =
      ∑ k ∈ Finset.range (v + 1), (Nat.choose v k : K) * f (k + 1) := by
    rw [linR, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hsucc k]; ring
  rw [show linR u a s y (v + 1) w = ∑ k ∈ Finset.range (v + 2), (Nat.choose (v + 1) k : K) * f k
      from Finset.sum_congr rfl fun k _ ↦ by simp only [f]; ring,
    show linR u a s y v w = ∑ k ∈ Finset.range (v + 1), (Nat.choose v k : K) * f k
      from Finset.sum_congr rfl fun k _ ↦ by simp only [f]; ring, hR2, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_succ_succ, Nat.cast_add,
    add_mul, Finset.sum_add_distrib]
  have ha := Finset.sum_range_succ (fun k ↦ (Nat.choose v k : K) * f k) (v + 1)
  have hb := Finset.sum_range_succ' (fun k ↦ (Nat.choose v k : K) * f k) (v + 1)
  rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self v), Nat.cast_zero, zero_mul, add_zero] at ha
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul] at hb; rw [ha] at hb
  linear_combination hb.symm
private theorem linR_one_sub_mul_succ {K : Type*} [Field K] {u : ℤ → K} (hu : IsGenFib u)
    (a s : ℤ) (y : K) (w : ℤ) :
    linR u a s y 1 w - y * linR u a s y 1 (w + 1) = linDelta s y * linR u a s y 0 w := by
  have hs := isGenFib_step_mul_two hu s (a + s * (w - 1))
  rw [Int.cast_negOnePow K, show a + s * (w - 1) + 2 * s = a + s * (w + 1) by ring,
    show a + s * (w - 1) + s = a + s * w by ring] at hs
  rw [linR_succ_v, linR_succ_v, linR_zero, linR_zero, linR_zero, linR_zero, add_sub_cancel_right]
  rw [show (-1 : K) ^ (s + 1) = -(-1 : K) ^ s by rw [zpow_add₀ (by simp), zpow_one]; ring,
    linDelta]; linear_combination -y * hs
private theorem linR_succ_sub {K : Type*} [Field K] {u : ℤ → K} (hu : IsGenFib u)
    (a s : ℤ) (y : K) (v : ℕ) (w : ℤ) : linR u a s y (v + 1) w - y * linR u a s y (v + 1) (w + 1) =
      linDelta s y * linR u a s y v w := by
  induction v generalizing w with
  | zero => exact linR_one_sub_mul_succ hu a s y w
  | succ v ih =>
    have h1 := ih w; have h2 := ih (w - 1); rw [sub_add_cancel] at h2
    calc _ = (linR u a s y (v + 1) w - y * linR u a s y (v + 1) (w + 1)) + (-1 : K) ^ (s + 1) * y *
          (linR u a s y (v + 1) (w - 1) - y * linR u a s y (v + 1) w) := by
          rw [linR_succ_v u a s y (v + 1) w, linR_succ_v u a s y (v + 1) (w + 1),
            show w + 1 - 1 = w by ring]; ring
      _ = linDelta s y * (linR u a s y v w + (-1 : K) ^ (s + 1) * y * linR u a s y v (w - 1)) := by
          rw [h1, h2]; ring
      _ = _ := by rw [linR_succ_v]
private theorem quadR1_eq_linR {K : Type*} [Field K] (G : ℤ → K) (a b c d : ℤ) (x : K) (v : ℕ)
    (w : ℤ) : quadR1 G a b c d x v w = linR G (a + c) (b + d) x v w := by
  rw [quadR1_def, linR]; exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_sub, add_sub_assoc]
private theorem quadR2_eq_linR {K : Type*} [Field K] (G : ℤ → K) (a b c d : ℤ) (x : K) (v : ℕ)
    (w : ℤ) : quadR2 G a b c d x v w = linR G (a - c) (b - d) ((-1 : K) ^ d * x) v w := by
  rw [quadR2_def, linR]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_pow, ← zpow_natCast ((-1 : K) ^ d), ← zpow_mul]
  have hpow : (-1 : K) ^ ((b - d + 1) * (k : ℤ)) * (-1 : K) ^ (d * (k : ℤ)) =
      (-1 : K) ^ ((b + 1) * (k : ℤ)) := by rw [← zpow_add₀ (by simp)]; congr 1; ring
  calc _ = (Nat.choose v k : K) * ((-1 : K) ^ ((b - d + 1) * (k : ℤ)) * (-1 : K) ^ (d * (k : ℤ))) *
        x ^ k * G (a - c + (b - d) * w - (b - d) * (k : ℤ)) := by rw [hpow, mul_sub, add_sub_assoc]
    _ = _ := by ring
private theorem linDelta_add {K : Type*} [Field K] (b d : ℤ) (x : K) :
    linDelta (b + d) x = quadDelta1 b d x := rfl
private theorem linDelta_sub {K : Type*} [Field K] (b d : ℤ) (x : K) :
    linDelta (b - d) ((-1 : K) ^ d * x) = quadDelta2 b d x := by
  rw [linDelta, quadDelta2_def]
  have hsq : (-1 : K) ^ (b - d) * ((-1 : K) ^ d) ^ 2 = (-1 : K) ^ (b - d) := by
    rw [sq, neg_one_zpow_sq, mul_one]
  linear_combination x ^ 2 * hsq

/-- Fundamental telescoping step recurrence satisfied by `quadQ2` for every order `v : ℕ` and
integer shift `w : ℤ`. -/
theorem quadQ2_succ_sub {K : Type*} [Field K] {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H)
    (a b c d : ℤ) {x : K} (hd1 : quadDelta1 b d x ≠ 0) (hd2 : quadDelta2 b d x ≠ 0)
    (v : ℕ) (w : ℤ) :
    quadQ2 G H a b c d x (v + 1) w - x * quadQ2 G H a b c d x (v + 1) (w + 1) =
      quadQ2 G H a b c d x v w := by
  rw [quadQ2_eq_fifth_S1_add_S2 hG hH, quadQ2_eq_fifth_S1_add_S2 hG hH,
    quadQ2_eq_fifth_S1_add_S2 hG hH]
  have hr1a := linR_succ_sub hG (a + c) (b + d) x v w
  have hr1b := linR_succ_sub hG (a + 1 + c) (b + d) x v w
  have hr2a := linR_succ_sub hG (a - c) (b - d) ((-1 : K) ^ d * x) v w
  have hr2b := linR_succ_sub hG (a + 1 - c) (b - d) ((-1 : K) ^ d * x) v w
  simp_rw [← quadR1_eq_linR, linDelta_add] at hr1a hr1b
  simp_rw [← quadR2_eq_linR, linDelta_sub] at hr2a hr2b
  have hs1 : quadS1 G H a b c d x (v + 1) w - x * quadS1 G H a b c d x (v + 1) (w + 1) =
      quadDelta1 b d x * quadS1 G H a b c d x v w := by
    simp only [quadS1_def]; linear_combination (3 * H 0 - H 1) * hr1a + (2 * H 1 - H 0) * hr1b
  have hs2 : quadS2 G H a b c d x (v + 1) w -
      (-1 : K) ^ d * x * quadS2 G H a b c d x (v + 1) (w + 1) =
      quadDelta2 b d x * quadS2 G H a b c d x v w := by
    simp only [quadS2_def]; linear_combination (2 * H 0 + H 1) * hr2a - (2 * H 1 - H 0) * hr2b
  have h1 : quadS1 G H a b c d x (v + 1) w / quadDelta1 b d x ^ (v + 1) -
      x * quadS1 G H a b c d x (v + 1) (w + 1) / quadDelta1 b d x ^ (v + 1) =
      quadS1 G H a b c d x v w / quadDelta1 b d x ^ v := by
    rw [← sub_div, hs1, pow_succ, mul_comm (quadDelta1 b d x ^ v), mul_div_mul_left _ _ hd1]
  have h2 : (-1 : K) ^ (c + d * w) * quadS2 G H a b c d x (v + 1) w / quadDelta2 b d x ^ (v + 1) -
      x * ((-1 : K) ^ (c + d * (w + 1)) * quadS2 G H a b c d x (v + 1) (w + 1) /
        quadDelta2 b d x ^ (v + 1)) =
      (-1 : K) ^ (c + d * w) * quadS2 G H a b c d x v w / quadDelta2 b d x ^ v := by
    rw [show (-1 : K) ^ (c + d * (w + 1)) = (-1 : K) ^ (c + d * w) * (-1 : K) ^ d by
        rw [← zpow_add₀ (by simp)]; congr 1; ring, pow_succ (quadDelta2 b d x) v]
    calc _ = (-1 : K) ^ (c + d * w) * (quadS2 G H a b c d x (v + 1) w -
          (-1 : K) ^ d * x * quadS2 G H a b c d x (v + 1) (w + 1)) /
          (quadDelta2 b d x ^ v * quadDelta2 b d x) := by ring
      _ = _ := by rw [hs2, mul_left_comm, mul_comm (quadDelta2 b d x ^ v), mul_div_mul_left _ _ hd2]
  linear_combination (1 / 5 : K) * (h1 + h2)

private def quadTerm {K : Type*} [Field K] (G H : ℤ → K) (a b c d : ℤ) (x : K) (v w : ℕ) : K :=
  x ^ w * quadQ2 G H a b c d x v (w : ℤ)
private theorem quadTerm_zero {K : Type*} [Field K] [CharZero K] (G H : ℤ → K) (a b c d : ℤ)
    (x : K) (w : ℕ) :
    quadTerm G H a b c d x 0 w = x ^ w * G (a + b * (w : ℤ)) * H (c + d * (w : ℤ)) := by
  simp [quadTerm, mul_assoc]
private theorem quadTerm_step {K : Type*} [Field K] {G H : ℤ → K} (hG : IsGenFib G)
    (hH : IsGenFib H) (a b c d : ℤ) {x : K} (hd1 : quadDelta1 b d x ≠ 0)
    (hd2 : quadDelta2 b d x ≠ 0) (v w : ℕ) : quadTerm G H a b c d x v w =
      quadTerm G H a b c d x (v + 1) w - quadTerm G H a b c d x (v + 1) (w + 1) := by
  have h := quadQ2_succ_sub hG hH a b c d hd1 hd2 v (w : ℤ)
  simp only [quadTerm, Nat.cast_add, Nat.cast_one, pow_succ]; linear_combination -x ^ w * h
private theorem quadTerm_pow_sum_eq {K : Type*} [Field K] [CharZero K] (G H : ℤ → K)
    (a b c d : ℤ) (x : K) (p n : ℕ) : ∑ k ∈ Finset.range (n + 1),
      x ^ k * (k : K) ^ p * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ)) =
      ∑ k ∈ Finset.range (n + 1), (k : K) ^ p * quadTerm G H a b c d x 0 k :=
  Finset.sum_congr rfl fun k _ ↦ by simp [quadTerm_zero]; ring

/-- Weighted quadratic generalized Fibonacci summation identity of polynomial degree `0`. -/
theorem sum_pow_mul_genFib_mul_genFib {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (a b c d : ℤ) {x : K}
    (hd1 : quadDelta1 b d x ≠ 0) (hd2 : quadDelta2 b d x ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ)) =
      -x ^ (n + 1) * quadQ2 G H a b c d x 1 ((n : ℤ) + 1) + quadQ2 G H a b c d x 1 0 := by
  let T := quadTerm G H a b c d x; have hstep := quadTerm_step hG hH a b c d hd1 hd2
  have hres : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), T 0 k = -T 1 (m + 1) + T 1 0 := by
    intro m; induction m with
    | zero => simp; linear_combination hstep 0 0
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]; linear_combination hstep 0 (m + 1)
  rw [show ∑ k ∈ Finset.range (n + 1), x ^ k * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ)) =
      ∑ k ∈ Finset.range (n + 1), T 0 k by
    simpa only [pow_zero, mul_one, one_mul] using quadTerm_pow_sum_eq G H a b c d x 0 n, hres n]
  simp [T, quadTerm]

/-- Weighted quadratic generalized Fibonacci summation identity of polynomial degree `1`. -/
theorem sum_pow_mul_nat_mul_genFib_mul_genFib {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (a b c d : ℤ) {x : K}
    (hd1 : quadDelta1 b d x ≠ 0) (hd2 : quadDelta2 b d x ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * (k : K) * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ)) =
      -((n : K) + 1) * x ^ (n + 1) * quadQ2 G H a b c d x 1 ((n : ℤ) + 1) -
        (x ^ (n + 2) * quadQ2 G H a b c d x 2 ((n : ℤ) + 2) - x * quadQ2 G H a b c d x 2 1) := by
  let T := quadTerm G H a b c d x; have hstep := quadTerm_step hG hH a b c d hd1 hd2
  have hres : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (k : K) * T 0 k =
      -((m : K) + 1) * T 1 (m + 1) - (T 2 (m + 2) - T 2 1) := by
    intro m; induction m with
    | zero => simp; linear_combination hstep 1 1
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]; push_cast
      linear_combination ((m : K) + 1) * hstep 0 (m + 1) + hstep 1 (m + 2)
  rw [show ∑ k ∈ Finset.range (n + 1), x ^ k * (k : K) * G (a + b * (k : ℤ)) *
      H (c + d * (k : ℤ)) = ∑ k ∈ Finset.range (n + 1), (k : K) * T 0 k by
    simpa only [pow_one] using quadTerm_pow_sum_eq G H a b c d x 1 n, hres n]
  simp [T, quadTerm]; ring

/-- Weighted quadratic generalized Fibonacci summation identity of polynomial degree `2`. -/
theorem sum_pow_mul_nat_sq_mul_genFib_mul_genFib {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (a b c d : ℤ) {x : K}
    (hd1 : quadDelta1 b d x ≠ 0) (hd2 : quadDelta2 b d x ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * (k : K) ^ 2 * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ)) =
      -((n : K) + 1) ^ 2 * x ^ (n + 1) * quadQ2 G H a b c d x 1 ((n : ℤ) + 1) -
        ((2 * (n : K) + 3) * x ^ (n + 2) * quadQ2 G H a b c d x 2 ((n : ℤ) + 2) -
          x * quadQ2 G H a b c d x 2 1) -
        2 * (x ^ (n + 3) * quadQ2 G H a b c d x 3 ((n : ℤ) + 3) -
          x ^ 2 * quadQ2 G H a b c d x 3 2) := by
  let T := quadTerm G H a b c d x; have hstep := quadTerm_step hG hH a b c d hd1 hd2
  have hres : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (k : K) ^ 2 * T 0 k =
      -((m : K) + 1) ^ 2 * T 1 (m + 1) - ((2 * (m : K) + 3) * T 2 (m + 2) - T 2 1) -
        2 * (T 3 (m + 3) - T 3 2) := by
    intro m; induction m with
    | zero => simp; linear_combination hstep 1 1 + 2 * hstep 2 2
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]; push_cast; linear_combination
        ((m : K) + 1) ^ 2 * hstep 0 (m + 1) + (2 * (m : K) + 3) * hstep 1 (m + 2) +
          2 * hstep 2 (m + 3)
  rw [quadTerm_pow_sum_eq G H a b c d x 2 n, hres n]; simp [T, quadTerm]; ring

/-- Weighted quadratic generalized Fibonacci summation identity of polynomial degree `3`. -/
theorem sum_pow_mul_nat_cube_mul_genFib_mul_genFib {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (a b c d : ℤ) {x : K}
    (hd1 : quadDelta1 b d x ≠ 0) (hd2 : quadDelta2 b d x ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * (k : K) ^ 3 * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ)) =
      -((n : K) + 1) ^ 3 * x ^ (n + 1) * quadQ2 G H a b c d x 1 ((n : ℤ) + 1) -
        ((3 * (n : K) ^ 2 + 9 * (n : K) + 7) * x ^ (n + 2) *
          quadQ2 G H a b c d x 2 ((n : ℤ) + 2) - x * quadQ2 G H a b c d x 2 1) -
        6 * (((n : K) + 2) * x ^ (n + 3) * quadQ2 G H a b c d x 3 ((n : ℤ) + 3) -
          x ^ 2 * quadQ2 G H a b c d x 3 2) -
        6 * (x ^ (n + 4) * quadQ2 G H a b c d x 4 ((n : ℤ) + 4) -
          x ^ 3 * quadQ2 G H a b c d x 4 3) := by
  let T := quadTerm G H a b c d x; have hstep := quadTerm_step hG hH a b c d hd1 hd2
  have hres : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (k : K) ^ 3 * T 0 k =
      -((m : K) + 1) ^ 3 * T 1 (m + 1) -
        ((3 * (m : K) ^ 2 + 9 * (m : K) + 7) * T 2 (m + 2) - T 2 1) -
        6 * (((m : K) + 2) * T 3 (m + 3) - T 3 2) - 6 * (T 4 (m + 4) - T 4 3) := by
    intro m; induction m with
    | zero => simp; linear_combination hstep 1 1 + 6 * hstep 2 2 + 6 * hstep 3 3
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]; push_cast; linear_combination
        ((m : K) + 1) ^ 3 * hstep 0 (m + 1) + (3 * (m : K) ^ 2 + 9 * (m : K) + 7) *
          hstep 1 (m + 2) + 6 * ((m : K) + 2) * hstep 2 (m + 3) + 6 * hstep 3 (m + 4)
  rw [quadTerm_pow_sum_eq G H a b c d x 3 n, hres n]; simp [T, quadTerm]; ring

/-- Weighted quadratic generalized Fibonacci summation identity of polynomial degree `4`. -/
theorem sum_pow_mul_nat_pow_four_mul_genFib_mul_genFib {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (a b c d : ℤ) {x : K}
    (hd1 : quadDelta1 b d x ≠ 0) (hd2 : quadDelta2 b d x ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * (k : K) ^ 4 * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ)) =
      -((n : K) + 1) ^ 4 * x ^ (n + 1) * quadQ2 G H a b c d x 1 ((n : ℤ) + 1) -
        ((4 * (n : K) ^ 3 + 18 * (n : K) ^ 2 + 28 * (n : K) + 15) * x ^ (n + 2) *
          quadQ2 G H a b c d x 2 ((n : ℤ) + 2) - x * quadQ2 G H a b c d x 2 1) -
        2 * ((6 * (n : K) ^ 2 + 24 * (n : K) + 25) * x ^ (n + 3) *
          quadQ2 G H a b c d x 3 ((n : ℤ) + 3) - 7 * x ^ 2 * quadQ2 G H a b c d x 3 2) -
        12 * ((2 * (n : K) + 5) * x ^ (n + 4) * quadQ2 G H a b c d x 4 ((n : ℤ) + 4) -
          3 * x ^ 3 * quadQ2 G H a b c d x 4 3) -
        24 * (x ^ (n + 5) * quadQ2 G H a b c d x 5 ((n : ℤ) + 5) -
          x ^ 4 * quadQ2 G H a b c d x 5 4) := by
  let T := quadTerm G H a b c d x; have hstep := quadTerm_step hG hH a b c d hd1 hd2
  have hres : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (k : K) ^ 4 * T 0 k =
      -((m : K) + 1) ^ 4 * T 1 (m + 1) -
        ((4 * (m : K) ^ 3 + 18 * (m : K) ^ 2 + 28 * (m : K) + 15) * T 2 (m + 2) - T 2 1) -
        2 * ((6 * (m : K) ^ 2 + 24 * (m : K) + 25) * T 3 (m + 3) - 7 * T 3 2) -
        12 * ((2 * (m : K) + 5) * T 4 (m + 4) - 3 * T 4 3) - 24 * (T 5 (m + 5) - T 5 4) := by
    intro m; induction m with
    | zero => simp; linear_combination hstep 1 1 + 14 * hstep 2 2 + 36 * hstep 3 3 + 24 * hstep 4 4
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]; push_cast; linear_combination
        ((m : K) + 1) ^ 4 * hstep 0 (m + 1) + (4 * (m : K) ^ 3 + 18 * (m : K) ^ 2 +
          28 * (m : K) + 15) * hstep 1 (m + 2) + 2 * (6 * (m : K) ^ 2 + 24 * (m : K) + 25) *
          hstep 2 (m + 3) + 12 * (2 * (m : K) + 5) * hstep 3 (m + 4) + 24 * hstep 4 (m + 5)
  rw [quadTerm_pow_sum_eq G H a b c d x 4 n, hres n]; simp [T, quadTerm]; ring

/-- Weighted quadratic generalized Fibonacci summation identity of polynomial degree `5`. -/
theorem sum_pow_mul_nat_pow_five_mul_genFib_mul_genFib {K : Type*} [Field K] [CharZero K]
    {G H : ℤ → K} (hG : IsGenFib G) (hH : IsGenFib H) (a b c d : ℤ) {x : K}
    (hd1 : quadDelta1 b d x ≠ 0) (hd2 : quadDelta2 b d x ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * (k : K) ^ 5 * G (a + b * (k : ℤ)) * H (c + d * (k : ℤ)) =
      -((n : K) + 1) ^ 5 * x ^ (n + 1) * quadQ2 G H a b c d x 1 ((n : ℤ) + 1) -
        ((5 * (n : K) ^ 4 + 30 * (n : K) ^ 3 + 70 * (n : K) ^ 2 + 75 * (n : K) + 31) *
          x ^ (n + 2) * quadQ2 G H a b c d x 2 ((n : ℤ) + 2) - x * quadQ2 G H a b c d x 2 1) -
        10 * ((2 * (n : K) ^ 3 + 12 * (n : K) ^ 2 + 25 * (n : K) + 18) * x ^ (n + 3) *
          quadQ2 G H a b c d x 3 ((n : ℤ) + 3) - 3 * x ^ 2 * quadQ2 G H a b c d x 3 2) -
        30 * ((2 * (n : K) ^ 2 + 10 * (n : K) + 13) * x ^ (n + 4) *
          quadQ2 G H a b c d x 4 ((n : ℤ) + 4) - 5 * x ^ 3 * quadQ2 G H a b c d x 4 3) -
        120 * (((n : K) + 3) * x ^ (n + 5) * quadQ2 G H a b c d x 5 ((n : ℤ) + 5) -
          2 * x ^ 4 * quadQ2 G H a b c d x 5 4) -
        120 * (x ^ (n + 6) * quadQ2 G H a b c d x 6 ((n : ℤ) + 6) -
          x ^ 5 * quadQ2 G H a b c d x 6 5) := by
  let T := quadTerm G H a b c d x; have hstep := quadTerm_step hG hH a b c d hd1 hd2
  have hres : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), (k : K) ^ 5 * T 0 k =
      -((m : K) + 1) ^ 5 * T 1 (m + 1) - ((5 * (m : K) ^ 4 + 30 * (m : K) ^ 3 +
          70 * (m : K) ^ 2 + 75 * (m : K) + 31) * T 2 (m + 2) - T 2 1) -
        10 * ((2 * (m : K) ^ 3 + 12 * (m : K) ^ 2 + 25 * (m : K) + 18) * T 3 (m + 3) -
          3 * T 3 2) - 30 * ((2 * (m : K) ^ 2 + 10 * (m : K) + 13) * T 4 (m + 4) - 5 * T 4 3) -
        120 * (((m : K) + 3) * T 5 (m + 5) - 2 * T 5 4) - 120 * (T 6 (m + 6) - T 6 5) := by
    intro m; induction m with
    | zero => simp; linear_combination hstep 1 1 + 30 * hstep 2 2 + 150 * hstep 3 3 +
        240 * hstep 4 4 + 120 * hstep 5 5
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]; push_cast; linear_combination
        ((m : K) + 1) ^ 5 * hstep 0 (m + 1) + (5 * (m : K) ^ 4 + 30 * (m : K) ^ 3 +
          70 * (m : K) ^ 2 + 75 * (m : K) + 31) * hstep 1 (m + 2) +
        10 * (2 * (m : K) ^ 3 + 12 * (m : K) ^ 2 + 25 * (m : K) + 18) * hstep 2 (m + 3) +
        30 * (2 * (m : K) ^ 2 + 10 * (m : K) + 13) * hstep 3 (m + 4) +
        120 * ((m : K) + 3) * hstep 4 (m + 5) + 120 * hstep 5 (m + 6)
  rw [quadTerm_pow_sum_eq G H a b c d x 5 n, hres n]; simp [T, quadTerm]; ring

/-! #### Degenerate `d = 0` and `b = 0` Reductions -/

/-- When `d = 0`, `quadDelta1 b 0 x` equals `quadDelta2 b 0 x`. -/
theorem quadDelta1_eq_quadDelta2_zero_right {K : Type*} [Field K] (b : ℤ) (x : K) :
    quadDelta1 b 0 x = quadDelta2 b 0 x := by simp [quadDelta1_def, quadDelta2_def]

/-- When `d = 0`, `quadP2` factors `H c` out of the single-sequence binomial polynomial. -/
theorem quadP2_zero_right {K : Type*} [Field K] (G H : ℤ → K) (a b c : ℤ) (x : K) (v : ℕ)
    (w : ℤ) : quadP2 G H a b c 0 x v w = H c * ∑ k ∈ Finset.range (v + 1),
      (Nat.choose v k : K) * (-1 : K) ^ ((b + 1) * (k : ℤ)) * x ^ k *
        G (a + b * w - b * (k : ℤ)) := by
  rw [quadP2_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [add_zero, zero_mul, sub_zero]; ring

/-- When `d = 0`, `quadQ2` reduces to `H c * quadDelta1 b 0 x ^ (-(v : ℤ))` times the
single-sequence binomial polynomial. -/
theorem quadQ2_zero_right {K : Type*} [Field K] [CharZero K] (G H : ℤ → K) (a b c : ℤ) (x : K)
    (v : ℕ) (w : ℤ) : quadQ2 G H a b c 0 x v w =
      H c * quadDelta1 b 0 x ^ (-(v : ℤ)) * ∑ k ∈ Finset.range (v + 1),
        (Nat.choose v k : K) * (-1 : K) ^ ((b + 1) * (k : ℤ)) * x ^ k *
          G (a + b * w - b * (k : ℤ)) := by
  rw [quadQ2_def, ← quadDelta1_eq_quadDelta2_zero_right, sub_self, zero_mul, add_zero,
    quadP2_zero_right, zpow_neg, zpow_natCast]; field_simp; ring

/-- When `b = 0`, `quadDelta1 0 d x` equals `quadDelta2 0 d x` via `(-1)^d * L_{-d} = L_d`. -/
theorem quadDelta1_eq_quadDelta2_zero_left {K : Type*} [Field K] (d : ℤ) (x : K) :
    quadDelta1 0 d x = quadDelta2 0 d x := by
  rw [quadDelta1_def, quadDelta2_def, zero_add, zero_sub]
  have hL : (-1 : K) ^ d * (Int.lucas (-d) : K) = (Int.lucas d : K) := by
    have h1 := congrArg (Int.cast (R := K)) (Int.lucas_neg d)
    rcases Int.even_or_odd d with hd | hd
    · simp only [hd, ↓reduceIte] at h1
      rw [← Int.cast_negOnePow K, Int.negOnePow_even _ hd, Units.val_one, Int.cast_one, one_mul, h1]
    · simp only [Int.not_even_iff_odd.mpr hd, ↓reduceIte, Int.cast_neg] at h1
      rw [← Int.cast_negOnePow K, Int.negOnePow_odd _ hd, Units.val_neg, Units.val_one,
        Int.cast_neg, Int.cast_one, h1]; ring
  rw [hL, show (-1 : K) ^ (-d) = (-1 : K) ^ d by simp [← Int.cast_negOnePow K]]

/-- When `b = 0`, `quadP2` factors `G a` out of the single-sequence binomial polynomial. -/
theorem quadP2_zero_left {K : Type*} [Field K] (G H : ℤ → K) (a c d : ℤ) (x : K) (v : ℕ)
    (w : ℤ) : quadP2 G H a 0 c d x v w = G a * ∑ k ∈ Finset.range (v + 1),
      (Nat.choose v k : K) * (-1 : K) ^ ((d + 1) * (k : ℤ)) * x ^ k *
        H (c + d * w - d * (k : ℤ)) := by
  rw [quadP2_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [zero_add, zero_mul, add_zero, sub_zero]; ring

/-- When `b = 0`, `quadQ2` reduces to `G a * quadDelta1 0 d x ^ (-(v : ℤ))` times the
single-sequence binomial polynomial. -/
theorem quadQ2_zero_left {K : Type*} [Field K] [CharZero K] (G H : ℤ → K) (a c d : ℤ) (x : K)
    (v : ℕ) (w : ℤ) : quadQ2 G H a 0 c d x v w =
      G a * quadDelta1 0 d x ^ (-(v : ℤ)) * ∑ k ∈ Finset.range (v + 1),
        (Nat.choose v k : K) * (-1 : K) ^ ((d + 1) * (k : ℤ)) * x ^ k *
          H (c + d * w - d * (k : ℤ)) := by
  rw [quadQ2_def, ← quadDelta1_eq_quadDelta2_zero_left, sub_self, zero_mul, add_zero,
    quadP2_zero_left, zpow_neg, zpow_natCast]; field_simp; ring

/-! ### Section 2: Special Cases `d = b` and `d = -b`, Taylor Formula, and `b = 1` Sums -/

/-- When `d = b`, `quadDelta1 b b x = 1 - L_{2b} x + x²`. -/
theorem quadDelta1_self {K : Type*} [Field K] (b : ℤ) (x : K) :
    quadDelta1 b b x = 1 - (Int.lucas (2 * b) : K) * x + x ^ 2 := by
  rw [quadDelta1_def, ← two_mul,
    (neg_one_zpow_eq_of_even_sub (b := 0) ⟨b, by ring⟩).trans (zpow_zero _), one_mul]

/-- When `d = b`, `quadDelta2 b b x = (1 - (-1)^b x)²`. -/
theorem quadDelta2_self {K : Type*} [Field K] (b : ℤ) (x : K) :
    quadDelta2 b b x = (1 - (-1 : K) ^ b * x) ^ 2 := by
  rw [quadDelta2_def, sub_self, Int.lucas_zero, Int.cast_ofNat, zpow_zero, one_mul]
  linear_combination -x ^ 2 * neg_one_zpow_sq (K := K) b

/-- When `d = b`, `quadP2` simplifies its sign exponent to `(-1)^k`. -/
theorem quadP2_self {K : Type*} [Field K] (G H : ℤ → K) (a b c : ℤ) (x : K) (v : ℕ) (w : ℤ) :
    quadP2 G H a b c b x v w = ∑ k ∈ Finset.range (v + 1), (Nat.choose v k : K) * (-1 : K) ^ k *
      x ^ k * G (a + b * w - b * (k : ℤ)) * H (c + b * w - b * (k : ℤ)) := by
  rw [quadP2_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← zpow_natCast (-1 : K) k, neg_one_zpow_eq_of_even_sub (a := (b + b + 1) * (k : ℤ))
    (b := (k : ℤ)) ⟨b * (k : ℤ), by ring⟩]

/-- Repaired binomial identity used in the `d = b` derivation: the upper summation limit is `v`,
giving `∑ k ∈ range (v + 1), binom(v, k) (-1)^{(b+1)k} x^k = (1 - (-1)^b x)^v`. -/
theorem sum_choose_neg_one_pow_mul_pow {K : Type*} [Field K] (b : ℤ) (x : K) (v : ℕ) :
    ∑ k ∈ Finset.range (v + 1),
        (Nat.choose v k : K) * (-1 : K) ^ ((b + 1) * (k : ℤ)) * x ^ k =
      (1 - (-1 : K) ^ b * x) ^ v := by
  have hbin := add_pow (-((-1 : K) ^ b * x)) 1 v
  simp only [one_pow, mul_one, ← sub_eq_neg_add] at hbin
  rw [hbin]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← show (-1 : K) ^ ((b + 1) * (k : ℤ)) * x ^ k = (-((-1 : K) ^ b * x)) ^ k by
    rw [show (b + 1) * (k : ℤ) = (k : ℤ) + b * (k : ℤ) by ring, zpow_add₀ (by simp), zpow_natCast,
      zpow_mul, zpow_natCast, neg_pow ((-1 : K) ^ b * x) k, mul_pow]; ring]; ring

/-- Counterexample over `ℚ` showing that the printed binomial sum with upper limit `n` instead of
`v` fails when `n = 0`, `v = 1`, `b = 1`, and `x = 2`. -/
theorem sum_choose_printed_upper_limit_counterexample :
    ∑ k ∈ Finset.range (0 + 1),
        (Nat.choose 1 k : ℚ) * (-1 : ℚ) ^ (((1 : ℤ) + 1) * (k : ℤ)) * (2 : ℚ) ^ k ≠
      (1 - (-1 : ℚ) ^ (1 : ℤ) * 2) ^ 1 := by norm_num

/-- Alternating four-product identity specialized along `d = b` with `m = a + b(w - k)` and
`n = c + b(w - k)`. -/
theorem three_mul_sub_pred_sub_succ_self {K : Type*} [Field K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (a b c w k : ℤ) :
    3 * G (a + b * w - b * k) * H (c + b * w - b * k) -
        G (a + b * w - b * k - 1) * H (c + b * w - b * k - 1) -
        G (a + b * w - b * k + 1) * H (c + b * w - b * k + 1) =
      (-1 : K) ^ (c + b * w + b * k) *
        ((2 * H 0 + H 1) * G (a - c) - (2 * H 1 - H 0) * G (a - c + 1)) ∧
      (-1 : K) ^ (c + b * w + b * k) *
          ((2 * H 0 + H 1) * G (a - c) - (2 * H 1 - H 0) * G (a - c + 1)) =
        (-1 : K) ^ (b * w + b * k) *
          (3 * G a * H c - G (a - 1) * H (c - 1) - G (a + 1) * H (c + 1)) := by
  have hp1 := hG.prodsec2 hH (a + b * w - b * k) (c + b * w - b * k)
  rw [show a + b * w - b * k - (c + b * w - b * k) = a - c by ring,
    neg_one_zpow_eq_of_even_sub (b := c + b * w + b * k) ⟨-(b * k), by ring⟩] at hp1
  refine ⟨hp1.symm, ?_⟩
  rw [show (-1 : K) ^ (c + b * w + b * k) = (-1 : K) ^ (b * w + b * k) * (-1 : K) ^ c by
    rw [← zpow_add₀ (by simp)]; congr 1; ring, mul_assoc, hG.prodsec2 hH a c]

/-- Symmetric four-product identity specialized along `d = b` with `m = a + b(w - k)` and
`n = c + b(w - k)`. -/
theorem two_mul_add_pred_add_succ_self {K : Type*} [Field K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (a b c w k : ℤ) :
    2 * G (a + b * w - b * k) * H (c + b * w - b * k) +
        G (a + b * w - b * k - 1) * H (c + b * w - b * k - 1) +
        G (a + b * w - b * k + 1) * H (c + b * w - b * k + 1) =
      5 * G (a + b * w - b * k) * H (c + b * w - b * k) -
        (-1 : K) ^ (b * w + b * k) *
          (3 * G a * H c - G (a - 1) * H (c - 1) - G (a + 1) * H (c + 1)) := by
  have h := three_mul_sub_pred_sub_succ_self hG hH a b c w k; linear_combination -(h.1.trans h.2)

/-- Special form of `quadQ2` when `d = b`. -/
theorem quadQ2_self {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (a b c : ℤ) (x : K) (v : ℕ) (w : ℤ) :
    quadQ2 G H a b c b x v w = 1 / quadDelta1 b b x ^ v * quadP2 G H a b c b x v w +
      1 / 5 * (1 / quadDelta2 b b x ^ v - 1 / quadDelta1 b b x ^ v) * (-1 : K) ^ (b * w) *
        (1 - (-1 : K) ^ b * x) ^ v *
        (3 * G a * H c - G (a - 1) * H (c - 1) - G (a + 1) * H (c + 1)) := by
  have hcomb : 3 * quadP2 G H a b c b x v w - quadP2 G H (a - 1) b (c - 1) b x v w -
        quadP2 G H (a + 1) b (c + 1) b x v w = (-1 : K) ^ (b * w) * (1 - (-1 : K) ^ b * x) ^ v *
          (3 * G a * H c - G (a - 1) * H (c - 1) - G (a + 1) * H (c + 1)) := by
    rw [quadP2_def, quadP2_def, quadP2_def, ← sum_choose_neg_one_pow_mul_pow b x v]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h3 := (three_mul_sub_pred_sub_succ_self hG hH a b c w (k : ℤ)).1.trans
      (three_mul_sub_pred_sub_succ_self hG hH a b c w (k : ℤ)).2
    have hsign : (-1 : K) ^ ((b + b + 1) * (k : ℤ)) * (-1 : K) ^ (b * w + b * (k : ℤ)) =
        (-1 : K) ^ (b * w) * (-1 : K) ^ ((b + 1) * (k : ℤ)) := by
      rw [← zpow_add₀ (by simp), ← zpow_add₀ (by simp)]
      exact neg_one_zpow_eq_of_even_sub ⟨b * (k : ℤ), by ring⟩
    simp only [show a - 1 + b * w - b * (k : ℤ) = a + b * w - b * (k : ℤ) - 1 by omega,
      show c - 1 + b * w - b * (k : ℤ) = c + b * w - b * (k : ℤ) - 1 by omega,
      show a + 1 + b * w - b * (k : ℤ) = a + b * w - b * (k : ℤ) + 1 by omega,
      show c + 1 + b * w - b * (k : ℤ) = c + b * w - b * (k : ℤ) + 1 by omega]
    calc _ = (Nat.choose v k : K) * (-1 : K) ^ ((b + b + 1) * (k : ℤ)) * x ^ k *
          (3 * G (a + b * w - b * (k : ℤ)) * H (c + b * w - b * (k : ℤ)) -
            G (a + b * w - b * (k : ℤ) - 1) * H (c + b * w - b * (k : ℤ) - 1) -
            G (a + b * w - b * (k : ℤ) + 1) * H (c + b * w - b * (k : ℤ) + 1)) := by ring
      _ = (Nat.choose v k : K) * x ^ k * ((-1 : K) ^ ((b + b + 1) * (k : ℤ)) *
          (-1 : K) ^ (b * w + b * (k : ℤ))) *
          (3 * G a * H c - G (a - 1) * H (c - 1) - G (a + 1) * H (c + 1)) := by rw [h3]; ring
      _ = _ := by rw [hsign]; ring
  rw [quadQ2_def]; linear_combination
    (1 / 5 : K) * (1 / quadDelta2 b b x ^ v - 1 / quadDelta1 b b x ^ v) * hcomb

/-- When `d = -b`, `quadDelta1 b (-b) x = (1 - x)²`. -/
theorem quadDelta1_neg_right {K : Type*} [Field K] (b : ℤ) (x : K) :
    quadDelta1 b (-b) x = (1 - x) ^ 2 := by
  rw [quadDelta1_def, add_neg_cancel, Int.lucas_zero, Int.cast_ofNat, zpow_zero, one_mul]; ring

/-- When `d = -b`, `quadDelta2 b (-b) x = 1 - (-1)^b L_{2b} x + x²`. -/
theorem quadDelta2_neg_right {K : Type*} [Field K] (b : ℤ) (x : K) :
    quadDelta2 b (-b) x = 1 - (-1 : K) ^ b * (Int.lucas (2 * b) : K) * x + x ^ 2 := by
  rw [quadDelta2_def, sub_neg_eq_add, ← two_mul,
    neg_one_zpow_eq_of_even_sub (a := -b) (b := b) ⟨-b, by ring⟩,
    (neg_one_zpow_eq_of_even_sub (a := 2 * b) (b := 0) ⟨b, by ring⟩).trans (zpow_zero _), one_mul]

/-- When `d = -b`, `quadP2` simplifies its sign exponent to `(-1)^k`. -/
theorem quadP2_neg_right {K : Type*} [Field K] (G H : ℤ → K) (a b c : ℤ) (x : K) (v : ℕ)
    (w : ℤ) : quadP2 G H a b c (-b) x v w = ∑ k ∈ Finset.range (v + 1),
      (Nat.choose v k : K) * (-1 : K) ^ k * x ^ k *
        G (a + b * w - b * (k : ℤ)) * H (c - b * w + b * (k : ℤ)) := by
  rw [quadP2_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (b + -b + 1) * (k : ℤ) = (k : ℤ) by ring, zpow_natCast,
    show c + -b * w - -b * (k : ℤ) = c - b * w + b * (k : ℤ) by ring]

/-- Special form of `quadQ2` when `d = -b`. -/
theorem quadQ2_neg_right {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (a b c : ℤ) (x : K) (v : ℕ) (w : ℤ) :
    quadQ2 G H a b c (-b) x v w = 1 / quadDelta2 b (-b) x ^ v * quadP2 G H a b c (-b) x v w +
      1 / 5 * (1 / quadDelta1 b (-b) x ^ v - 1 / quadDelta2 b (-b) x ^ v) *
        (1 - x) ^ v * (2 * G a * H c + G (a - 1) * H (c - 1) + G (a + 1) * H (c + 1)) := by
  have hcomb : 2 * quadP2 G H a b c (-b) x v w + quadP2 G H (a - 1) b (c - 1) (-b) x v w +
        quadP2 G H (a + 1) b (c + 1) (-b) x v w =
      (1 - x) ^ v * (2 * G a * H c + G (a - 1) * H (c - 1) + G (a + 1) * H (c + 1)) := by
    rw [quadP2_neg_right, quadP2_neg_right, quadP2_neg_right, ← show
      ∑ k ∈ Finset.range (v + 1), (Nat.choose v k : K) * (-1 : K) ^ k * x ^ k = (1 - x) ^ v by
      simpa only [zero_add, one_mul, zpow_natCast, zpow_zero] using
        sum_choose_neg_one_pow_mul_pow (K := K) 0 x v, Finset.sum_mul]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hp1 := hG.prodsec1 hH (a + b * w - b * (k : ℤ)) (c - b * w + b * (k : ℤ))
    rw [show a + b * w - b * (k : ℤ) + (c - b * w + b * (k : ℤ)) = a + c by ring] at hp1
    simp only [show a - 1 + b * w - b * (k : ℤ) = a + b * w - b * (k : ℤ) - 1 by omega,
      show c - 1 - b * w + b * (k : ℤ) = c - b * w + b * (k : ℤ) - 1 by omega,
      show a + 1 + b * w - b * (k : ℤ) = a + b * w - b * (k : ℤ) + 1 by omega,
      show c + 1 - b * w + b * (k : ℤ) = c - b * w + b * (k : ℤ) + 1 by omega]
    linear_combination (Nat.choose v k : K) * (-1 : K) ^ k * x ^ k *
      (hp1.symm.trans (hG.prodsec1 hH a c))
  rw [quadQ2_def]; linear_combination
    (1 / 5 : K) * (1 / quadDelta1 b (-b) x ^ v - 1 / quadDelta2 b (-b) x ^ v) * hcomb

/-! #### Taylor Limit Formula and Explicit `b = 1, d = ±1` Evaluations -/

/-- Taylor limit formula expressing `(n!)⁻¹ * iteratedDeriv n f x₀` as the limit of the
normalized remainder quotient as `x → x₀` within `{x₀}ᶜ`. -/
theorem taylor_limit_formula {f : ℝ → ℝ} {x₀ : ℝ} {n : ℕ} (hf : ContDiff ℝ n f) :
    Filter.Tendsto (fun x ↦ 1 / (x - x₀) ^ n * (f x - ∑ k ∈ Finset.range n,
        1 / (Nat.factorial k : ℝ) * (x - x₀) ^ k * iteratedDeriv k f x₀))
      (nhdsWithin x₀ {x₀}ᶜ) (nhds (1 / (Nat.factorial n : ℝ) * iteratedDeriv n f x₀)) := by
  have ht := ((Real.taylor_tendsto convex_univ (Set.mem_univ x₀) hf.contDiffOn).mono_left
    (nhdsWithin_mono x₀ (Set.subset_univ {x₀}ᶜ))).add_const
    (1 / (Nat.factorial n : ℝ) * iteratedDeriv n f x₀)
  rw [zero_add] at ht; refine ht.congr' ?_; filter_upwards [self_mem_nhdsWithin] with x hx
  have hne : (x - x₀) ^ n ≠ 0 := pow_ne_zero n (sub_ne_zero.mpr hx)
  rw [taylor_within_apply, Finset.sum_range_succ]
  simp only [smul_eq_mul, iteratedDerivWithin_univ, one_div]; field_simp; ring

/-- First-order Taylor limit evaluation for `f(x) = (-1)^(n+1) * x^(n+1)` at `x₀ = -1`. -/
theorem tendsto_neg_one_pow_mul_pow_sub_div (n : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ ((-1 : ℝ) ^ (n + 1) * x ^ (n + 1) - 1) / (x + 1))
      (nhdsWithin (-1) {-1}ᶜ) (nhds (-((n : ℝ) + 1))) := by
  let f : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ (n + 1) * x ^ (n + 1)
  have hd : HasDerivAt f ((-1 : ℝ) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * (-1 : ℝ) ^ n)) (-1) :=
    (hasDerivAt_pow (n + 1) (-1 : ℝ)).const_mul _
  have hdval : iteratedDeriv 1 f (-1) = -((n : ℝ) + 1) := by
    rw [iteratedDeriv_one, hd.deriv, mul_left_comm, show (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n = -1 by
      rw [← pow_add, show n + 1 + n = 2 * n + 1 by omega, pow_add, pow_mul]; norm_num]
    push_cast; ring
  have ht := taylor_limit_formula (f := f) (x₀ := -1) (n := 1)
    (contDiff_const.mul (contDiff_id.pow (n + 1)))
  simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_zero, one_mul, iteratedDeriv_zero, show f (-1) = 1 by simp [f, ← mul_pow], sub_neg_eq_add,
    pow_one, Nat.factorial_one, hdval] at ht
  exact ht.congr (fun x ↦ by simp only [f]; ring)

/-- First-order Taylor limit evaluation for `f(x) = x^(n+1)` at `x₀ = 1`. -/
theorem tendsto_pow_sub_one_div (n : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ (x ^ (n + 1) - 1) / (x - 1))
      (nhdsWithin 1 {1}ᶜ) (nhds ((n : ℝ) + 1)) := by
  let f : ℝ → ℝ := fun x ↦ x ^ (n + 1)
  have hdval : iteratedDeriv 1 f 1 = (n : ℝ) + 1 := by
    rw [iteratedDeriv_one, (hasDerivAt_pow (n + 1) (1 : ℝ)).deriv]; simp
  have ht := taylor_limit_formula (f := f) (x₀ := 1) (n := 1) (contDiff_id.pow (n + 1))
  simp only [Finset.range_one, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_zero, one_mul, iteratedDeriv_zero, f, pow_one, Nat.factorial_one, hdval] at ht
  exact ht.congr (fun x ↦ by ring)

private theorem prodsec2_shift {K : Type*} [Field K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    (-1 : K) ^ (n + 1) * (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) =
      3 * G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1) -
        G (p + (n : ℤ)) * H (q + (n : ℤ)) - G (p + (n : ℤ) + 2) * H (q + (n : ℤ) + 2) := by
  have hp := hG.prodsec2 hH (p + ((n : ℤ) + 1)) (q + ((n : ℤ) + 1))
  rw [show p + ((n : ℤ) + 1) - (q + ((n : ℤ) + 1)) = p - q by ring,
    show (-1 : K) ^ (q + ((n : ℤ) + 1)) = (-1 : K) ^ (n + 1) * (-1 : K) ^ q by
      rw [← zpow_natCast (-1 : K) (n + 1), ← zpow_add₀ (by simp)]; congr 1; push_cast; ring,
    mul_assoc, hG.prodsec2 hH p q, show p + ((n : ℤ) + 1) - 1 = p + (n : ℤ) by ring,
    show q + ((n : ℤ) + 1) - 1 = q + (n : ℤ) by ring,
    show p + ((n : ℤ) + 1) + 1 = p + (n : ℤ) + 2 by ring,
    show q + ((n : ℤ) + 1) + 1 = q + (n : ℤ) + 2 by ring,
    show p + ((n : ℤ) + 1) = p + (n : ℤ) + 1 by ring,
    show q + ((n : ℤ) + 1) = q + (n : ℤ) + 1 by ring] at hp; exact hp
private theorem prodsec1_shift {K : Type*} [Field K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    3 * G (p + (n : ℤ) + 1) * H (q - (n : ℤ) - 1) + G (p + (n : ℤ)) * H (q - (n : ℤ)) +
        G (p + (n : ℤ) + 2) * H (q - (n : ℤ) - 2) =
      2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1) := by
  have hp1 := hG.prodsec1 hH (p + (n : ℤ) + 1) (q - (n : ℤ) - 1)
  have hswap := hG.prod3_left hH (p + (n : ℤ) + 1) (q - (n : ℤ) - 1)
  rw [show p + (n : ℤ) + 1 + (q - (n : ℤ) - 1) = p + q by ring] at hp1
  rw [show p + (n : ℤ) + 1 - 1 = p + (n : ℤ) by ring, show q - (n : ℤ) - 1 - 1 = q - (n : ℤ) - 2
    by ring, show p + (n : ℤ) + 1 + 1 = p + (n : ℤ) + 2 by ring,
    show q - (n : ℤ) - 1 + 1 = q - (n : ℤ) by ring] at hp1 hswap
  exact hswap.symm.trans (hp1.symm.trans (hG.prodsec1 hH p q))

/-- Explicit weighted sum for `b = 1, d = 1` over any field with `x ≠ -1` and
`1 - 3 * x + x^2 ≠ 0`. -/
theorem sum_pow_mul_genFib_add_one {K : Type*} [Field K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) {x : K}
    (hx : x ≠ -1) (hΔ : 1 - 3 * x + x ^ 2 ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / (1 - 3 * x + x ^ 2) *
          (x ^ (n + 1) * (x * G (p + (n : ℤ)) * H (q + (n : ℤ)) -
            G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) +
          G p * H q - x * G (p - 1) * H (q - 1)) +
        x * ((-1 : K) ^ (n + 1) * x ^ (n + 1) - 1) / ((1 + x) * (1 - 3 * x + x ^ 2)) *
          (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) := by
  have hx1 : 1 + x ≠ 0 := fun h ↦ hx (by linear_combination h)
  induction n with
  | zero =>
    rw [zero_add, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.cast_zero, pow_zero, one_mul, add_zero, pow_one]; field_simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]; have hp := prodsec2_shift hG hH p q n; push_cast
    rw [pow_succ (-1 : K) (n + 1), ← add_assoc p (n : ℤ) 1, ← add_assoc q (n : ℤ) 1,
      show p + (n : ℤ) + 1 + 1 = p + (n : ℤ) + 2 by ring,
      show q + (n : ℤ) + 1 + 1 = q + (n : ℤ) + 2 by ring]
    field_simp; linear_combination x ^ (n + 2) * (1 + x) * hp

/-- Over `ℚ`, `1 - 3 * x + x ^ 2` never vanishes. -/
theorem rat_one_sub_three_mul_add_sq_ne_zero (x : ℚ) : 1 - 3 * x + x ^ 2 ≠ 0 := by
  intro h; have hsq : (2 * x - 3) ^ 2 = (5 : ℚ) := by linear_combination 4 * h
  set r := 2 * x - 3
  have hr : (r.num : ℚ) ^ 2 = 5 * (r.den : ℚ) ^ 2 := by
    have hrd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    rw [← Rat.num_div_den r] at hsq; field_simp at hsq; linarith
  have hna : r.num.natAbs ^ 2 = 5 * r.den ^ 2 := by
    zify; simpa [sq_abs] using (by exact_mod_cast hr : r.num ^ 2 = 5 * (r.den : ℤ) ^ 2)
  obtain ⟨k, hk⟩ := Nat.Prime.dvd_of_dvd_pow (by decide) ⟨r.den ^ 2, hna⟩
  have hna2 : r.den ^ 2 = 5 * k ^ 2 := by rw [hk] at hna; nlinarith
  have h5 : 5 ∣ 1 := r.reduced ▸ Nat.dvd_gcd ⟨k, hk⟩
    (Nat.Prime.dvd_of_dvd_pow (by decide) ⟨k ^ 2, hna2⟩); omega

/-- Over `ℚ`, the explicit `b = 1, d = 1` identity holds under the sole hypothesis `x ≠ -1`. -/
theorem sum_pow_mul_genFib_add_one_rat {G H : ℤ → ℚ} (hG : IsGenFib G) (hH : IsGenFib H)
    (p q : ℤ) {x : ℚ} (hx : x ≠ -1) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / (1 - 3 * x + x ^ 2) *
          (x ^ (n + 1) * (x * G (p + (n : ℤ)) * H (q + (n : ℤ)) -
            G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) +
          G p * H q - x * G (p - 1) * H (q - 1)) +
        x * ((-1 : ℚ) ^ (n + 1) * x ^ (n + 1) - 1) / ((1 + x) * (1 - 3 * x + x ^ 2)) *
          (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) :=
  sum_pow_mul_genFib_add_one hG hH p q hx (rat_one_sub_three_mul_add_sq_ne_zero x) n

/-- Alternating `b = 1, d = 1` quadratic generalized Fibonacci summation identity at `x = -1`. -/
theorem sum_neg_one_pow_genFib_add_one {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
      1 / 5 * ((-1 : K) ^ n * (G (p + (n : ℤ)) * H (q + (n : ℤ)) +
          G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) +
        (n : K) * (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) +
        4 * G p * H q - G (p + 1) * H (q + 1)) := by
  induction n with
  | zero =>
    rw [zero_add, Finset.range_one, Finset.sum_singleton]
    simp only [Nat.cast_zero, pow_zero, one_mul, add_zero, zero_mul]; field_simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]; have hp := prodsec2_shift hG hH p q n; push_cast
    rw [pow_succ (-1 : K) n] at hp ⊢
    rw [← add_assoc p (n : ℤ) 1, ← add_assoc q (n : ℤ) 1,
      show p + (n : ℤ) + 1 + 1 = p + (n : ℤ) + 2 by ring,
      show q + (n : ℤ) + 1 + 1 = q + (n : ℤ) + 2 by ring]
    have hsq : (-1 : K) ^ (n * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
    field_simp; linear_combination (-1 : K) ^ n * hp +
      (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) * hsq

private theorem tendsto_b1_comb {f rhs P D g : ℝ → ℝ} {x₀ P₀ c L : ℝ}
    (hP : ContinuousAt P x₀) (hD : ContinuousAt D x₀) (hP₀ : P x₀ = P₀) (hD₀ : D x₀ = 5)
    (hg : Filter.Tendsto g (nhdsWithin x₀ {x₀}ᶜ) (nhds c))
    (hrhs : ∀ x, rhs x = P x / D x + x / D x * g x) (hL : P₀ / 5 + x₀ / 5 * c = L)
    (hf : ContinuousAt f x₀) (hev : ∀ x, x ≠ x₀ → D x ≠ 0 → f x = rhs x) :
    Filter.Tendsto rhs (nhdsWithin x₀ {x₀}ᶜ) (nhds L) ∧ f x₀ = L := by
  have h1 : Filter.Tendsto (fun x ↦ P x / D x) (nhdsWithin x₀ {x₀}ᶜ) (nhds (P₀ / 5)) :=
    (hP₀ ▸ hP.continuousWithinAt.tendsto).div (hD₀ ▸ hD.continuousWithinAt.tendsto) (by norm_num)
  have h2 : Filter.Tendsto (fun x ↦ x / D x * g x) (nhdsWithin x₀ {x₀}ᶜ) (nhds (x₀ / 5 * c)) :=
    (((by fun_prop : ContinuousAt (fun x : ℝ ↦ x) x₀).continuousWithinAt.tendsto.div
      (hD₀ ▸ hD.continuousWithinAt.tendsto) (by norm_num))).mul hg
  have ht : Filter.Tendsto rhs (nhdsWithin x₀ {x₀}ᶜ) (nhds L) :=
    (hL ▸ h1.add h2).congr (fun x ↦ (hrhs x).symm)
  refine ⟨ht, tendsto_nhds_unique hf.continuousWithinAt.tendsto (ht.congr' ?_)⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (hD.eventually_ne (hD₀ ▸ (by norm_num : (5 : ℝ) ≠ 0)))] with x hx hd; exact (hev x hx hd).symm

/-- Limiting derivation of the `x = -1, b = d = 1` identity from the `x ≠ -1` formula over `ℝ` via
`tendsto_neg_one_pow_mul_pow_sub_div`. -/
theorem tendsto_sum_pow_mul_genFib_add_one_eq_reslist1 {G H : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    Filter.Tendsto
        (fun x : ℝ ↦
          1 / (1 - 3 * x + x ^ 2) *
              (x ^ (n + 1) * (x * G (p + (n : ℤ)) * H (q + (n : ℤ)) -
                G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) +
              G p * H q - x * G (p - 1) * H (q - 1)) +
            x * ((-1 : ℝ) ^ (n + 1) * x ^ (n + 1) - 1) / ((1 + x) * (1 - 3 * x + x ^ 2)) *
              (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)))
        (nhdsWithin (-1) {-1}ᶜ)
        (nhds (1 / 5 * ((-1 : ℝ) ^ n * (G (p + (n : ℤ)) * H (q + (n : ℤ)) +
            G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) +
          (n : ℝ) * (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) +
          4 * G p * H q - G (p + 1) * H (q + 1)))) ∧
      ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * G (p + (k : ℤ)) * H (q + (k : ℤ)) =
        1 / 5 * ((-1 : ℝ) ^ n * (G (p + (n : ℤ)) * H (q + (n : ℤ)) +
            G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) +
          (n : ℝ) * (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)) +
          4 * G p * H q - G (p + 1) * H (q + 1)) :=
  tendsto_b1_comb (P := fun x : ℝ ↦ x ^ (n + 1) * (x * G (p + (n : ℤ)) * H (q + (n : ℤ)) -
      G (p + (n : ℤ) + 1) * H (q + (n : ℤ) + 1)) + G p * H q - x * G (p - 1) * H (q - 1))
    (D := fun x : ℝ ↦ 1 - 3 * x + x ^ 2)
    (g := fun x : ℝ ↦ ((-1 : ℝ) ^ (n + 1) * x ^ (n + 1) - 1) / (x + 1) *
      (3 * G p * H q - G (p - 1) * H (q - 1) - G (p + 1) * H (q + 1)))
    (by fun_prop) (by fun_prop) rfl (by norm_num)
    ((tendsto_neg_one_pow_mul_pow_sub_div n).mul tendsto_const_nhds)
    (fun x ↦ by rw [add_comm 1 x]; simp only [div_eq_mul_inv, mul_inv]; ring)
    (by rw [pow_succ (-1 : ℝ) n]; ring) (by fun_prop)
    (fun x hx hΔ ↦ sum_pow_mul_genFib_add_one hG hH p q hx hΔ n)

/-- Explicit weighted sum for `b = 1, d = -1` over any field with `x ≠ 1` and
`1 + 3 * x + x^2 ≠ 0`. -/
theorem sum_pow_mul_genFib_add_sub_one {K : Type*} [Field K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) {x : K}
    (hx : x ≠ 1) (hΔ : 1 + 3 * x + x ^ 2 ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * G (p + (k : ℤ)) * H (q - (k : ℤ)) =
      1 / (1 + 3 * x + x ^ 2) *
          (x ^ (n + 1) * (x * G (p + (n : ℤ)) * H (q - (n : ℤ)) -
            G (p + (n : ℤ) + 1) * H (q - (n : ℤ) - 1)) +
          G p * H q - x * G (p - 1) * H (q + 1)) -
        x * (x ^ (n + 1) - 1) / ((1 - x) * (1 + 3 * x + x ^ 2)) *
          (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) := by
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  induction n with
  | zero =>
    rw [zero_add, Finset.range_one, Finset.sum_singleton]; simp only [Nat.cast_zero, pow_zero,
      one_mul, add_zero, sub_zero, pow_one]; field_simp
    linear_combination -x * (1 - x) * hG.prod3_left hH p q
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]; have hp := prodsec1_shift hG hH p q n; push_cast
    rw [← add_assoc p (n : ℤ) 1, ← sub_sub q (n : ℤ) 1,
      show p + (n : ℤ) + 1 + 1 = p + (n : ℤ) + 2 by ring,
      show q - (n : ℤ) - 1 - 1 = q - (n : ℤ) - 2 by ring]
    field_simp; linear_combination x ^ (n + 2) * (1 - x) * hp

/-- Over `ℚ`, `1 + 3 * x + x ^ 2` never vanishes. -/
theorem rat_one_add_three_mul_add_sq_ne_zero (x : ℚ) : 1 + 3 * x + x ^ 2 ≠ 0 := by
  simpa [mul_neg, neg_sq] using rat_one_sub_three_mul_add_sq_ne_zero (-x)

/-- Over `ℚ`, the explicit `b = 1, d = -1` identity holds under the sole hypothesis `x ≠ 1`. -/
theorem sum_pow_mul_genFib_add_sub_one_rat {G H : ℤ → ℚ} (hG : IsGenFib G) (hH : IsGenFib H)
    (p q : ℤ) {x : ℚ} (hx : x ≠ 1) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * G (p + (k : ℤ)) * H (q - (k : ℤ)) =
      1 / (1 + 3 * x + x ^ 2) *
          (x ^ (n + 1) * (x * G (p + (n : ℤ)) * H (q - (n : ℤ)) -
            G (p + (n : ℤ) + 1) * H (q - (n : ℤ) - 1)) +
          G p * H q - x * G (p - 1) * H (q + 1)) -
        x * (x ^ (n + 1) - 1) / ((1 - x) * (1 + 3 * x + x ^ 2)) *
          (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) :=
  sum_pow_mul_genFib_add_sub_one hG hH p q hx (rat_one_add_three_mul_add_sq_ne_zero x) n

/-- Unweighted `b = 1, d = -1` quadratic generalized Fibonacci summation identity at `x = 1`. -/
theorem sum_genFib_add_sub_one {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), G (p + (k : ℤ)) * H (q - (k : ℤ)) =
      1 / 5 * (G (p + (n : ℤ)) * H (q - (n : ℤ)) -
          G (p + (n : ℤ) + 1) * H (q - (n : ℤ) - 1) +
        (n : K) * (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) +
        4 * G p * H q + G (p + 1) * H (q - 1)) := by
  induction n with
  | zero =>
    rw [zero_add, Finset.range_one, Finset.sum_singleton]; simp only [Nat.cast_zero, add_zero,
      sub_zero, zero_mul]; rw [show G (p + 1) = G p + G (p - 1) by
      simpa [show p - 1 + 2 = p + 1 by omega, show p - 1 + 1 = p by omega] using hG (p - 1)]
    field_simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]; have hp := prodsec1_shift hG hH p q n; push_cast
    rw [← add_assoc p (n : ℤ) 1, ← sub_sub q (n : ℤ) 1,
      show p + (n : ℤ) + 1 + 1 = p + (n : ℤ) + 2 by ring,
      show q - (n : ℤ) - 1 - 1 = q - (n : ℤ) - 2 by ring]
    field_simp; linear_combination hp

/-- Limiting derivation of the `x = 1, b = 1, d = -1` identity from the `x ≠ 1` formula over `ℝ`
via `tendsto_pow_sub_one_div`. -/
theorem tendsto_sum_pow_mul_genFib_add_sub_one_eq_resultconv1 {G H : ℤ → ℝ}
    (hG : IsGenFib G) (hH : IsGenFib H) (p q : ℤ) (n : ℕ) :
    Filter.Tendsto
        (fun x : ℝ ↦
          1 / (1 + 3 * x + x ^ 2) *
              (x ^ (n + 1) * (x * G (p + (n : ℤ)) * H (q - (n : ℤ)) -
                G (p + (n : ℤ) + 1) * H (q - (n : ℤ) - 1)) +
              G p * H q - x * G (p - 1) * H (q + 1)) -
            x * (x ^ (n + 1) - 1) / ((1 - x) * (1 + 3 * x + x ^ 2)) *
              (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)))
        (nhdsWithin 1 {1}ᶜ)
        (nhds (1 / 5 * (G (p + (n : ℤ)) * H (q - (n : ℤ)) -
            G (p + (n : ℤ) + 1) * H (q - (n : ℤ) - 1) +
          (n : ℝ) * (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) +
          4 * G p * H q + G (p + 1) * H (q - 1)))) ∧
      ∑ k ∈ Finset.range (n + 1), G (p + (k : ℤ)) * H (q - (k : ℤ)) =
        1 / 5 * (G (p + (n : ℤ)) * H (q - (n : ℤ)) -
            G (p + (n : ℤ) + 1) * H (q - (n : ℤ) - 1) +
          (n : ℝ) * (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)) +
          4 * G p * H q + G (p + 1) * H (q - 1)) := by
  have hg : G (p + 1) = G p + G (p - 1) := by
    simpa [show p - 1 + 2 = p + 1 by omega, show p - 1 + 1 = p by omega] using hG (p - 1)
  have hh : H (q + 1) = H q + H (q - 1) := by
    simpa [show q - 1 + 2 = q + 1 by omega, show q - 1 + 1 = q by omega] using hH (q - 1)
  simpa only [one_pow, one_mul] using tendsto_b1_comb (x₀ := 1)
    (P := fun x : ℝ ↦ x ^ (n + 1) * (x * G (p + (n : ℤ)) * H (q - (n : ℤ)) -
      G (p + (n : ℤ) + 1) * H (q - (n : ℤ) - 1)) + G p * H q - x * G (p - 1) * H (q + 1))
    (D := fun x : ℝ ↦ 1 + 3 * x + x ^ 2) (g := fun x : ℝ ↦ (x ^ (n + 1) - 1) / (x - 1) *
      (2 * G p * H q + G (p - 1) * H (q - 1) + G (p + 1) * H (q + 1)))
    (by fun_prop) (by fun_prop) rfl (by norm_num)
    ((tendsto_pow_sub_one_div n).mul tendsto_const_nhds) (fun x ↦ by
      rw [show 1 - x = -(x - 1) by ring, neg_mul]; simp only [div_eq_mul_inv, mul_inv, inv_neg]
      ring) (by rw [hg, hh]; ring) (by fun_prop)
    (fun x hx hΔ ↦ sum_pow_mul_genFib_add_sub_one hG hH p q hx hΔ n)

/-! ### Section 5: Derivation Identities, `Z₁`/`Z₂`, `firstsum`, and Errata Counterexamples -/

/-- Repaired first residue sum term `Z₁` for weighted quadratic Fibonacci sums (including the
factor `x` on the constant-term Lucas evaluation). -/
def quadZ1 {K : Type*} [Field K] (b d a c : ℤ) (x : K) (n : ℕ) : K :=
  1 / (5 * quadDelta1 b d x) *
    (x ^ (n + 1) * ((-1 : K) ^ (b + d) * (Int.lucas (a + c + (b + d) * (n : ℤ)) : K) * x -
      (Int.lucas (a + c + (b + d) * ((n : ℤ) + 1)) : K)) -
    ((-1 : K) ^ (b + d) * (Int.lucas (a + c - (b + d)) : K) * x - (Int.lucas (a + c) : K)))
/-- Definitional unfolding of `quadZ1`. -/
theorem quadZ1_def {K : Type*} [Field K] (b d a c : ℤ) (x : K) (n : ℕ) : quadZ1 b d a c x n =
    1 / (5 * quadDelta1 b d x) *
      (x ^ (n + 1) * ((-1 : K) ^ (b + d) * (Int.lucas (a + c + (b + d) * (n : ℤ)) : K) * x -
        (Int.lucas (a + c + (b + d) * ((n : ℤ) + 1)) : K)) - ((-1 : K) ^ (b + d) *
        (Int.lucas (a + c - (b + d)) : K) * x - (Int.lucas (a + c) : K))) := rfl

/-- Repaired second residue sum term `Z₂` for weighted quadratic Fibonacci sums (including the
factor `x` on the constant-term Lucas evaluation). -/
def quadZ2 {K : Type*} [Field K] (b d a c : ℤ) (x : K) (n : ℕ) : K :=
  -(1 / (5 * quadDelta2 b d x)) * (-1 : K) ^ c *
    (x ^ (n + 1) * (-1 : K) ^ (d * ((n : ℤ) + 1)) *
      ((-1 : K) ^ b * (Int.lucas (a - c + (b - d) * (n : ℤ)) : K) * x -
        (Int.lucas (a - c + (b - d) * ((n : ℤ) + 1)) : K)) -
    ((-1 : K) ^ b * (Int.lucas (a - c - (b - d)) : K) * x - (Int.lucas (a - c) : K)))
/-- Definitional unfolding of `quadZ2`. -/
theorem quadZ2_def {K : Type*} [Field K] (b d a c : ℤ) (x : K) (n : ℕ) : quadZ2 b d a c x n =
    -(1 / (5 * quadDelta2 b d x)) * (-1 : K) ^ c * (x ^ (n + 1) *
      (-1 : K) ^ (d * ((n : ℤ) + 1)) * ((-1 : K) ^ b *
        (Int.lucas (a - c + (b - d) * (n : ℤ)) : K) * x - (Int.lucas (a - c + (b - d) *
        ((n : ℤ) + 1)) : K)) - ((-1 : K) ^ b * (Int.lucas (a - c - (b - d)) : K) * x -
      (Int.lucas (a - c) : K))) := rfl

/-- Fibonacci-valued counterpart `Z₁*` obtained from `quadZ1` by replacing `Int.lucas` with
`Int.fib`. -/
def quadZ1Star {K : Type*} [Field K] (b d a c : ℤ) (x : K) (n : ℕ) : K :=
  1 / (5 * quadDelta1 b d x) *
    (x ^ (n + 1) * ((-1 : K) ^ (b + d) * (Int.fib (a + c + (b + d) * (n : ℤ)) : K) * x -
      (Int.fib (a + c + (b + d) * ((n : ℤ) + 1)) : K)) -
    ((-1 : K) ^ (b + d) * (Int.fib (a + c - (b + d)) : K) * x - (Int.fib (a + c) : K)))
/-- Definitional unfolding of `quadZ1Star`. -/
theorem quadZ1Star_def {K : Type*} [Field K] (b d a c : ℤ) (x : K) (n : ℕ) :
    quadZ1Star b d a c x n = 1 / (5 * quadDelta1 b d x) *
      (x ^ (n + 1) * ((-1 : K) ^ (b + d) * (Int.fib (a + c + (b + d) * (n : ℤ)) : K) * x -
        (Int.fib (a + c + (b + d) * ((n : ℤ) + 1)) : K)) - ((-1 : K) ^ (b + d) *
        (Int.fib (a + c - (b + d)) : K) * x - (Int.fib (a + c) : K))) := rfl

/-- Fibonacci-valued counterpart `Z₂*` obtained from `quadZ2` by replacing `Int.lucas` with
`Int.fib`. -/
def quadZ2Star {K : Type*} [Field K] (b d a c : ℤ) (x : K) (n : ℕ) : K :=
  -(1 / (5 * quadDelta2 b d x)) * (-1 : K) ^ c *
    (x ^ (n + 1) * (-1 : K) ^ (d * ((n : ℤ) + 1)) *
      ((-1 : K) ^ b * (Int.fib (a - c + (b - d) * (n : ℤ)) : K) * x -
        (Int.fib (a - c + (b - d) * ((n : ℤ) + 1)) : K)) -
    ((-1 : K) ^ b * (Int.fib (a - c - (b - d)) : K) * x - (Int.fib (a - c) : K)))
/-- Definitional unfolding of `quadZ2Star`. -/
theorem quadZ2Star_def {K : Type*} [Field K] (b d a c : ℤ) (x : K) (n : ℕ) :
    quadZ2Star b d a c x n = -(1 / (5 * quadDelta2 b d x)) * (-1 : K) ^ c * (x ^ (n + 1) *
      (-1 : K) ^ (d * ((n : ℤ) + 1)) * ((-1 : K) ^ b *
        (Int.fib (a - c + (b - d) * (n : ℤ)) : K) * x - (Int.fib (a - c + (b - d) *
        ((n : ℤ) + 1)) : K)) - ((-1 : K) ^ b * (Int.fib (a - c - (b - d)) : K) * x -
      (Int.fib (a - c) : K))) := rfl

private theorem sum_linR1_eq_Z1 {K : Type*} [Field K] {u : ℤ → K} (hu : IsGenFib u)
    (a s : ℤ) {y : K} (hΔ : linDelta s y ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), y ^ k * u (a + s * (k : ℤ)) = 1 / linDelta s y *
      (y ^ (n + 1) * ((-1 : K) ^ s * u (a + s * (n : ℤ)) * y - u (a + s * ((n : ℤ) + 1))) -
        ((-1 : K) ^ s * u (a - s) * y - u a)) := by
  have h1 : ∀ m : ℤ, linR u a s y 1 m = u (a + s * m) - (-1 : K) ^ s * u (a + s * (m - 1)) * y :=
    fun m ↦ by rw [linR_succ_v, linR_zero, linR_zero, show (-1 : K) ^ (s + 1) = -(-1 : K) ^ s by
      rw [zpow_add₀ (by simp), zpow_one]; ring]; ring
  have hstep : ∀ w : ℕ,
      y ^ w * linR u a s y 1 (w : ℤ) - y ^ (w + 1) * linR u a s y 1 ((w : ℤ) + 1) =
        linDelta s y * (y ^ w * u (a + s * (w : ℤ))) := fun w ↦ by
    have hl := linR_one_sub_mul_succ hu a s y (w : ℤ)
    rw [linR_zero] at hl; rw [pow_succ]; linear_combination y ^ w * hl
  have htel : ∀ m : ℕ, linDelta s y * ∑ k ∈ Finset.range (m + 1), y ^ k * u (a + s * (k : ℤ)) =
      linR u a s y 1 0 - y ^ (m + 1) * linR u a s y 1 ((m : ℤ) + 1) := fun m ↦ by
    induction m with
    | zero => simpa using (hstep 0).symm
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hs := hstep (m + 1); push_cast at hs ⊢; linear_combination -hs
  have h0 := htel n
  rw [h1 0, h1 ((n : ℤ) + 1), mul_zero, add_zero, zero_sub, mul_neg, add_sub_cancel_right,
    show a + -(s * 1) = a - s by ring] at h0
  refine mul_left_cancel₀ hΔ ?_; rw [← mul_assoc, mul_one_div_cancel hΔ, one_mul, h0]; ring
private theorem quadZ1_gen_eq {K : Type*} [Field K] [CharZero K] {u : ℤ → K} (hu : IsGenFib u)
    (b d a c : ℤ) {x : K} (hd1 : quadDelta1 b d x ≠ 0) (n : ℕ) :
    1 / (5 * quadDelta1 b d x) *
        (x ^ (n + 1) * ((-1 : K) ^ (b + d) * u (a + c + (b + d) * (n : ℤ)) * x -
          u (a + c + (b + d) * ((n : ℤ) + 1))) -
        ((-1 : K) ^ (b + d) * u (a + c - (b + d)) * x - u (a + c))) =
      1 / 5 * ∑ k ∈ Finset.range (n + 1), x ^ k * u (a + c + (b + d) * (k : ℤ)) := by
  have hs := sum_linR1_eq_Z1 hu (a + c) (b + d) (by rwa [linDelta_add]) n
  rw [linDelta_add] at hs; rw [hs]; field_simp
private theorem quadZ2_gen_eq {K : Type*} [Field K] [CharZero K] {u : ℤ → K} (hu : IsGenFib u)
    (b d a c : ℤ) {x : K} (hd2 : quadDelta2 b d x ≠ 0) (n : ℕ) :
    -(1 / (5 * quadDelta2 b d x)) * (-1 : K) ^ c *
        (x ^ (n + 1) * (-1 : K) ^ (d * ((n : ℤ) + 1)) *
          ((-1 : K) ^ b * u (a - c + (b - d) * (n : ℤ)) * x -
            u (a - c + (b - d) * ((n : ℤ) + 1))) -
        ((-1 : K) ^ b * u (a - c - (b - d)) * x - u (a - c))) =
      -(1 / 5) * ∑ k ∈ Finset.range (n + 1),
        x ^ k * (-1 : K) ^ (c + d * (k : ℤ)) * u (a - c + (b - d) * (k : ℤ)) := by
  have hs := sum_linR1_eq_Z1 hu (a - c) (b - d) (by rwa [linDelta_sub]) n; rw [linDelta_sub] at hs
  have hsum : ∑ k ∈ Finset.range (n + 1),
        x ^ k * (-1 : K) ^ (c + d * (k : ℤ)) * u (a - c + (b - d) * (k : ℤ)) =
      (-1 : K) ^ c * ∑ k ∈ Finset.range (n + 1),
        ((-1 : K) ^ d * x) ^ k * u (a - c + (b - d) * (k : ℤ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← zpow_natCast ((-1 : K) ^ d) k, ← zpow_mul, zpow_add₀ (by simp)]; ring
  have hp1 : ((-1 : K) ^ d * x) ^ (n + 1) = x ^ (n + 1) * (-1 : K) ^ (d * ((n : ℤ) + 1)) := by
    rw [mul_pow, ← zpow_natCast ((-1 : K) ^ d), ← zpow_mul]; push_cast; ring
  have hp2 : ∀ w : ℤ, (-1 : K) ^ (b - d) * u w * ((-1 : K) ^ d * x) = (-1 : K) ^ b * u w * x :=
    fun w ↦ by rw [← mul_assoc, mul_right_comm _ (u w), show (-1 : K) ^ (b - d) * (-1 : K) ^ d =
      (-1 : K) ^ b by rw [← zpow_add₀ (by simp)]; congr 1; ring]
  rw [hsum, hs, hp1, hp2, hp2]; field_simp

private theorem sum_pow_mul_Z_comb {K : Type*} [Field K] (a b c d : ℤ) (x : K) (n : ℕ)
    (u : ℤ → K) (f1 f2 : ℕ → K) (c₁ s : K)
    (hf : ∀ k : ℕ, f1 k * f2 k = c₁ * (u (a + c + (b + d) * (k : ℤ)) +
      s * ((-1 : K) ^ (c + d * (k : ℤ)) * u (a - c + (b - d) * (k : ℤ))))) :
    ∑ k ∈ Finset.range (n + 1), x ^ k * f1 k * f2 k =
      c₁ * ∑ k ∈ Finset.range (n + 1), x ^ k * u (a + c + (b + d) * (k : ℤ)) +
        c₁ * s * ∑ k ∈ Finset.range (n + 1),
          x ^ k * (-1 : K) ^ (c + d * (k : ℤ)) * u (a - c + (b - d) * (k : ℤ)) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc, hf k]; ring

/-- Repaired formula expressing `∑ x^k F_{a+bk} F_{c+dk}` as `quadZ1 + quadZ2`. -/
theorem sum_pow_mul_fib_mul_fib {K : Type*} [Field K] [CharZero K] (a b c d : ℤ) {x : K}
    (hd1 : quadDelta1 b d x ≠ 0) (hd2 : quadDelta2 b d x ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        x ^ k * (Int.fib (a + b * (k : ℤ)) : K) * (Int.fib (c + d * (k : ℤ)) : K) =
      quadZ1 b d a c x n + quadZ2 b d a c x n := by
  rw [quadZ1_def, quadZ2_def, quadZ1_gen_eq isGenFib_int_lucas b d a c hd1 n,
    quadZ2_gen_eq isGenFib_int_lucas b d a c hd2 n,
    sum_pow_mul_Z_comb a b c d x n (fun m ↦ (Int.lucas m : K))
      (fun k ↦ (Int.fib (a + b * (k : ℤ)) : K)) (fun k ↦ (Int.fib (c + d * (k : ℤ)) : K))
      (1 / 5) (-1) fun k ↦ by
        have hf := fib_add_mul_fib_add (K := K) (a + b * (k : ℤ)) (c + d * (k : ℤ)) 0
        simp only [mul_zero, add_zero] at hf; rw [show a + b * (k : ℤ) + (c + d * (k : ℤ)) =
          a + c + (b + d) * (k : ℤ) by ring, show a + b * (k : ℤ) - (c + d * (k : ℤ)) =
          a - c + (b - d) * (k : ℤ) by ring] at hf; linear_combination hf]; ring

/-- Counterexample over `ℚ` at `a = 1, b = 1, c = 1, d = 1, x = 2, n = 0` (where
`quadDelta1 1 1 2 = -1 ≠ 0` and `quadDelta2 1 1 2 = 9 ≠ 0`) showing that the printed formulas for
`Z₁` and `Z₂` without the factor `x` on `L_{a+c-(b+d)}` and `L_{a-c-(b-d)}` fail to equal
`∑_{k=0}^0 2^k F_{1+k} F_{1+k} = 1`. -/
theorem quadZ1_printed_add_quadZ2_printed_counterexample :
    quadDelta1 1 1 (2 : ℚ) ≠ 0 ∧ quadDelta2 1 1 (2 : ℚ) ≠ 0 ∧
      (1 / (5 * quadDelta1 1 1 (2 : ℚ)) * ((2 : ℚ) ^ (0 + 1) * ((-1 : ℚ) ^ ((1 : ℤ) + 1) *
          (Int.lucas (1 + 1 + (1 + 1) * (0 : ℤ)) : ℚ) * 2 -
          (Int.lucas (1 + 1 + (1 + 1) * ((0 : ℤ) + 1)) : ℚ)) - ((-1 : ℚ) ^ ((1 : ℤ) + 1) *
          (Int.lucas (1 + 1 - (1 + 1)) : ℚ) - (Int.lucas (1 + 1) : ℚ))) +
        -(1 / (5 * quadDelta2 1 1 (2 : ℚ))) * (-1 : ℚ) ^ (1 : ℤ) *
          ((2 : ℚ) ^ (0 + 1) * (-1 : ℚ) ^ ((1 : ℤ) * ((0 : ℤ) + 1)) * ((-1 : ℚ) ^ (1 : ℤ) *
            (Int.lucas (1 - 1 + (1 - 1) * (0 : ℤ)) : ℚ) * 2 -
            (Int.lucas (1 - 1 + (1 - 1) * ((0 : ℤ) + 1)) : ℚ)) - ((-1 : ℚ) ^ (1 : ℤ) *
            (Int.lucas (1 - 1 - (1 - 1)) : ℚ) - (Int.lucas (1 - 1) : ℚ)))) ≠
        ∑ k ∈ Finset.range (0 + 1),
          (2 : ℚ) ^ k * (Int.fib (1 + 1 * (k : ℤ)) : ℚ) * (Int.fib (1 + 1 * (k : ℤ)) : ℚ) := by
  have h1 : quadDelta1 1 1 (2 : ℚ) = -1 := by
    rw [quadDelta1_def, show (1 : ℤ) + 1 = 2 by rfl, Int.lucas_two]; norm_num
  have h2 : quadDelta2 1 1 (2 : ℚ) = 9 := by
    rw [quadDelta2_def, show (1 : ℤ) - 1 = 0 by rfl, Int.lucas_zero]; norm_num
  have hl4 : Int.lucas 4 = 7 := by
    have h3 : Int.lucas 3 = 4 := by simpa using Int.lucas_add_two 1
    simpa [h3] using Int.lucas_add_two 2
  refine ⟨by rw [h1]; norm_num, by rw [h2]; norm_num, ?_⟩
  rw [h1, h2, zero_add, Finset.range_one, Finset.sum_singleton]; simp only [Nat.cast_zero, mul_zero,
    add_zero, sub_self, zero_add, mul_one, pow_one, zpow_one, pow_zero, Int.lucas_zero, Int.fib_one,
    Int.cast_ofNat, Int.cast_one]
  rw [show (1 : ℤ) + 1 = 2 by rfl, show (2 : ℤ) + 2 = 4 by rfl, Int.lucas_two, hl4]; norm_num

/-- Coordinate representation `G n = α * F_n + β * L_n` with `α = (G (-1) + G 1) / 2` and
`β = G 0 / 2`. -/
theorem IsGenFib.eq_fib_lucas_coords {K : Type*} [Field K] [CharZero K] {G : ℤ → K}
    (hG : IsGenFib G) (n : ℤ) :
    G n = (1 / 2 * (G (-1) + G 1)) * (Int.fib n : K) + (1 / 2 * G 0) * (Int.lucas n : K) := by
  have hm1 : G (-1) = G 1 - G 0 := by simpa using hG.apply_sub_one 0
  rw [hG.eq_half_fib_lucas n, hm1]; ring

/-- Product expansion `G m * G n` in Fibonacci–Lucas coordinates. -/
theorem IsGenFib.mul_eq_fib_lucas_coords {K : Type*} [Field K] [CharZero K] {G : ℤ → K}
    (hG : IsGenFib G) (m n : ℤ) :
    let α := 1 / 2 * (G (-1) + G 1)
    let β := 1 / 2 * G 0
    G m * G n = α ^ 2 * ((Int.fib m : K) * (Int.fib n : K)) +
      β ^ 2 * ((Int.lucas m : K) * (Int.lucas n : K)) +
      α * β * ((Int.fib m : K) * (Int.lucas n : K) + (Int.lucas m : K) * (Int.fib n : K)) := by
  dsimp only; rw [hG.eq_fib_lucas_coords m, hG.eq_fib_lucas_coords n]; ring

/-- Expansion of `L_m * L_n` via `L_k = F_{k-1} + F_{k+1}` over any ring. -/
theorem lucas_mul_lucas_eq_fib_sum {R : Type*} [Ring R] (m n : ℤ) :
    (Int.lucas m : R) * (Int.lucas n : R) = (Int.fib (m - 1) : R) * (Int.fib (n - 1) : R) +
      (Int.fib (m + 1) : R) * (Int.fib (n + 1) : R) +
      (Int.fib (m - 1) : R) * (Int.fib (n + 1) : R) +
      (Int.fib (m + 1) : R) * (Int.fib (n - 1) : R) := by
  have hm := congrArg (Int.cast (R := R)) (Int.lucas_eq_fib_sub_one_add_fib_add_one m)
  have hn := congrArg (Int.cast (R := R)) (Int.lucas_eq_fib_sub_one_add_fib_add_one n)
  push_cast at hm hn; rw [hm, hn]; noncomm_ring

/-- Five-term centered Lucas identity `L_{m+n-2} + L_{m+n+2} + 2 * L_{m+n} = 5 * L_{m+n}` over
any ring. -/
theorem lucas_add_sub_two_add_add_two {R : Type*} [Ring R] (m n : ℤ) :
    (Int.lucas (m + n - 2) : R) + (Int.lucas (m + n + 2) : R) + 2 * (Int.lucas (m + n) : R) =
      5 * (Int.lucas (m + n) : R) := by
  have h := (isGenFib_int_lucas (R := R)).sub_two_add_two_mul_add_add_two (m + n)
  rw [← h]; noncomm_ring

/-- Weighted quadratic Lucas summation identity `∑ x^k L_{a+bk} L_{c+dk} = 5 * (Z₁ - Z₂)`. -/
theorem sum_pow_mul_lucas_mul_lucas {K : Type*} [Field K] [CharZero K] (a b c d : ℤ) {x : K}
    (hd1 : quadDelta1 b d x ≠ 0) (hd2 : quadDelta2 b d x ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        x ^ k * (Int.lucas (a + b * (k : ℤ)) : K) * (Int.lucas (c + d * (k : ℤ)) : K) =
      5 * (quadZ1 b d a c x n - quadZ2 b d a c x n) := by
  rw [quadZ1_def, quadZ2_def, quadZ1_gen_eq isGenFib_int_lucas b d a c hd1 n,
    quadZ2_gen_eq isGenFib_int_lucas b d a c hd2 n,
    sum_pow_mul_Z_comb a b c d x n (fun m ↦ (Int.lucas m : K))
      (fun k ↦ (Int.lucas (a + b * (k : ℤ)) : K)) (fun k ↦ (Int.lucas (c + d * (k : ℤ)) : K)) 1 1
      fun k ↦ by
        have hl := lucas_add_mul_lucas_add (K := K) (a + b * (k : ℤ)) (c + d * (k : ℤ)) 0
        simp only [mul_zero, add_zero] at hl; rw [show a + b * (k : ℤ) + (c + d * (k : ℤ)) =
          a + c + (b + d) * (k : ℤ) by ring, show a + b * (k : ℤ) - (c + d * (k : ℤ)) =
          a - c + (b - d) * (k : ℤ) by ring] at hl; linear_combination hl]
  ring

/-- Expansion of `F_m * L_n` as `F_m * F_{n-1} + F_m * F_{n+1}` over any ring. -/
theorem fib_mul_lucas_eq_fib_add {R : Type*} [Ring R] (m n : ℤ) :
    (Int.fib m : R) * (Int.lucas n : R) =
      (Int.fib m : R) * (Int.fib (n - 1) : R) + (Int.fib m : R) * (Int.fib (n + 1) : R) := by
  have hn := congrArg (Int.cast (R := R)) (Int.lucas_eq_fib_sub_one_add_fib_add_one n)
  push_cast at hn; rw [hn, mul_add]

/-- Expansion of `L_m * F_n` as `F_{m-1} * F_n + F_{m+1} * F_n` over any ring. -/
theorem lucas_mul_fib_eq_fib_add {R : Type*} [Ring R] (m n : ℤ) :
    (Int.lucas m : R) * (Int.fib n : R) =
      (Int.fib (m - 1) : R) * (Int.fib n : R) + (Int.fib (m + 1) : R) * (Int.fib n : R) := by
  have hm := congrArg (Int.cast (R := R)) (Int.lucas_eq_fib_sub_one_add_fib_add_one m)
  push_cast at hm; rw [hm, add_mul]

/-- Counterexample showing that the printed formula `F_m * L_n = F_{m-1} * F_n + F_{m+1} * F_n`
fails at `m = 1, n = 0` (`2 ≠ 0`). -/
theorem fib_mul_lucas_printed_counterexample :
    (Int.fib 1 : ℚ) * (Int.lucas 0 : ℚ) ≠
      (Int.fib (1 - 1) : ℚ) * (Int.fib 0 : ℚ) + (Int.fib (1 + 1) : ℚ) * (Int.fib 0 : ℚ) := by
  norm_num

/-- Identity `L_{m+n-1} + L_{m+n+1} = 5 * F_{m+n}` over any ring. -/
theorem lucas_sub_one_add_add_one_eq_five_mul_fib {R : Type*} [Ring R] (m n : ℤ) :
    (Int.lucas (m + n - 1) : R) + (Int.lucas (m + n + 1) : R) = 5 * (Int.fib (m + n) : R) := by
  have h3 := (isGenFib_int_lucas (R := R)) (m + n - 1)
  rw [show m + n - 1 + 2 = m + n + 1 by omega, show m + n - 1 + 1 = m + n by omega] at h3
  have hl := congrArg (Int.cast (R := R)) (Int.lucas_eq_two_mul_fib_add_one_sub_fib (m + n))
  have hl1 := congrArg (Int.cast (R := R)) (Int.lucas_eq_two_mul_fib_add_one_sub_fib (m + n + 1))
  have hF1 := congrArg (Int.cast (R := R)) (Int.fib_add_two (m + n))
  push_cast at hl hl1 hF1; rw [show m + n + 1 + 1 = m + n + 2 by omega] at hl1
  have hlm1 : (Int.lucas (m + n - 1) : R) = (Int.lucas (m + n + 1) : R) - (Int.lucas (m + n) : R) :=
    eq_sub_of_add_eq (by rw [add_comm]; exact h3.symm)
  rw [hlm1, hl1, hl, hF1]; noncomm_ring

private theorem fib_mul_lucas_eq_sum {K : Type*} [Field K] [CharZero K] (m n : ℤ) :
    (Int.fib m : K) * (Int.lucas n : K) =
      (Int.fib (m + n) : K) + (-1 : K) ^ n * (Int.fib (m - n) : K) := by
  have h1 := congrArg (Int.cast (R := K)) (Int.two_mul_fib_add m n)
  have h2 := congrArg (Int.cast (R := K)) (Int.two_mul_fib_sub m n)
  rw [← Int.coe_negOnePow ℤ n] at h2; push_cast at h1 h2; rw [← Int.cast_negOnePow K]
  exact mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) (by linear_combination -h1 - h2)
private theorem lucas_mul_fib_eq_sum {K : Type*} [Field K] [CharZero K] (m n : ℤ) :
    (Int.lucas m : K) * (Int.fib n : K) =
      (Int.fib (m + n) : K) - (-1 : K) ^ n * (Int.fib (m - n) : K) := by
  have h1 := congrArg (Int.cast (R := K)) (Int.two_mul_fib_add m n)
  have h2 := congrArg (Int.cast (R := K)) (Int.two_mul_fib_sub m n)
  rw [← Int.coe_negOnePow ℤ n] at h2; push_cast at h1 h2; rw [← Int.cast_negOnePow K]
  exact mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) (by linear_combination -h1 + h2)

/-- Weighted quadratic mixed sum `∑ x^k F_{a+bk} L_{c+dk} = 5 * (Z₁* - Z₂*)`. -/
theorem sum_pow_mul_fib_mul_lucas {K : Type*} [Field K] [CharZero K] (a b c d : ℤ) {x : K}
    (hd1 : quadDelta1 b d x ≠ 0) (hd2 : quadDelta2 b d x ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        x ^ k * (Int.fib (a + b * (k : ℤ)) : K) * (Int.lucas (c + d * (k : ℤ)) : K) =
      5 * (quadZ1Star b d a c x n - quadZ2Star b d a c x n) := by
  rw [quadZ1Star_def, quadZ2Star_def, quadZ1_gen_eq isGenFib_int_fib b d a c hd1 n,
    quadZ2_gen_eq isGenFib_int_fib b d a c hd2 n,
    sum_pow_mul_Z_comb a b c d x n (fun m ↦ (Int.fib m : K))
      (fun k ↦ (Int.fib (a + b * (k : ℤ)) : K)) (fun k ↦ (Int.lucas (c + d * (k : ℤ)) : K)) 1 1
      fun k ↦ by
        have hfl := fib_mul_lucas_eq_sum (K := K) (a + b * (k : ℤ)) (c + d * (k : ℤ))
        rw [show a + b * (k : ℤ) + (c + d * (k : ℤ)) = a + c + (b + d) * (k : ℤ) by ring,
          show a + b * (k : ℤ) - (c + d * (k : ℤ)) = a - c + (b - d) * (k : ℤ) by ring] at hfl
        rw [hfl]; ring]; ring

/-- Weighted quadratic mixed sum `∑ x^k L_{a+bk} F_{c+dk} = 5 * (Z₁* + Z₂*)`. -/
theorem sum_pow_mul_lucas_mul_fib {K : Type*} [Field K] [CharZero K] (a b c d : ℤ) {x : K}
    (hd1 : quadDelta1 b d x ≠ 0) (hd2 : quadDelta2 b d x ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        x ^ k * (Int.lucas (a + b * (k : ℤ)) : K) * (Int.fib (c + d * (k : ℤ)) : K) =
      5 * (quadZ1Star b d a c x n + quadZ2Star b d a c x n) := by
  rw [quadZ1Star_def, quadZ2Star_def, quadZ1_gen_eq isGenFib_int_fib b d a c hd1 n,
    quadZ2_gen_eq isGenFib_int_fib b d a c hd2 n,
    sum_pow_mul_Z_comb a b c d x n (fun m ↦ (Int.fib m : K))
      (fun k ↦ (Int.lucas (a + b * (k : ℤ)) : K)) (fun k ↦ (Int.fib (c + d * (k : ℤ)) : K)) 1
      (-1) fun k ↦ by
        have hlf := lucas_mul_fib_eq_sum (K := K) (a + b * (k : ℤ)) (c + d * (k : ℤ))
        rw [show a + b * (k : ℤ) + (c + d * (k : ℤ)) = a + c + (b + d) * (k : ℤ) by ring,
          show a + b * (k : ℤ) - (c + d * (k : ℤ)) = a - c + (b - d) * (k : ℤ) by ring] at hlf
        rw [hlf]; ring]; ring

/-- Expansion of `∑ x^k G_{a+bk} G_{c+dk}` in terms of `Z₁, Z₂, Z₁*`. -/
theorem sum_pow_mul_genFib_mul_genFib_via_Z {K : Type*} [Field K] [CharZero K] {G : ℤ → K}
    (hG : IsGenFib G) (a b c d : ℤ) {x : K}
    (hd1 : quadDelta1 b d x ≠ 0) (hd2 : quadDelta2 b d x ≠ 0) (n : ℕ) :
    let α := 1 / 2 * (G (-1) + G 1)
    let β := 1 / 2 * G 0
    ∑ k ∈ Finset.range (n + 1), x ^ k * G (a + b * (k : ℤ)) * G (c + d * (k : ℤ)) =
      α ^ 2 * (quadZ1 b d a c x n + quadZ2 b d a c x n) +
        5 * β ^ 2 * (quadZ1 b d a c x n - quadZ2 b d a c x n) +
        10 * α * β * quadZ1Star b d a c x n := by
  intro α β
  have hexp : ∑ k ∈ Finset.range (n + 1), x ^ k * G (a + b * (k : ℤ)) * G (c + d * (k : ℤ)) =
      α ^ 2 * (∑ k ∈ Finset.range (n + 1), x ^ k * (Int.fib (a + b * (k : ℤ)) : K) *
        (Int.fib (c + d * (k : ℤ)) : K)) + β ^ 2 * (∑ k ∈ Finset.range (n + 1),
        x ^ k * (Int.lucas (a + b * (k : ℤ)) : K) * (Int.lucas (c + d * (k : ℤ)) : K)) +
        α * β * (∑ k ∈ Finset.range (n + 1), x ^ k * (Int.fib (a + b * (k : ℤ)) : K) *
          (Int.lucas (c + d * (k : ℤ)) : K) + ∑ k ∈ Finset.range (n + 1),
          x ^ k * (Int.lucas (a + b * (k : ℤ)) : K) * (Int.fib (c + d * (k : ℤ)) : K)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hm := hG.mul_eq_fib_lucas_coords (a + b * (k : ℤ)) (c + d * (k : ℤ))
    dsimp only at hm; rw [mul_assoc, hm]; ring
  rw [hexp, sum_pow_mul_fib_mul_fib a b c d hd1 hd2 n, sum_pow_mul_lucas_mul_lucas a b c d
    hd1 hd2 n, sum_pow_mul_fib_mul_lucas a b c d hd1 hd2 n,
    sum_pow_mul_lucas_mul_fib a b c d hd1 hd2 n]; ring

/-- Determinant identity `(α² - 5 β²) = G (-1) * G 1 - G 0 ^ 2 = G 1 ^ 2 - G 0 * G 2` and
`(α² - 5 β²) * L_n = -(2 G 0 + G 1) * G_n + (2 G 1 - G 0) * G_{n+1}`. -/
theorem IsGenFib.coords_det_mul_lucas {K : Type*} [Field K] [CharZero K] {G : ℤ → K}
    (hG : IsGenFib G) (n : ℤ) :
    let α := 1 / 2 * (G (-1) + G 1)
    let β := 1 / 2 * G 0
    (α ^ 2 - 5 * β ^ 2 = G (-1) * G 1 - G 0 ^ 2 ∧
      G (-1) * G 1 - G 0 ^ 2 = G 1 ^ 2 - G 0 * G 2) ∧
      (α ^ 2 - 5 * β ^ 2) * (Int.lucas n : K) =
        -(2 * G 0 + G 1) * G n + (2 * G 1 - G 0) * G (n + 1) := by
  dsimp only; have hm1 : G (-1) = G 1 - G 0 := by simpa using hG.apply_sub_one 0
  have hsq : (1 / 2 * (G (-1) + G 1)) ^ 2 - 5 * (1 / 2 * G 0) ^ 2 = G (-1) * G 1 - G 0 ^ 2 := by
    rw [hm1]; ring
  have hdet : G (-1) * G 1 - G 0 ^ 2 = G 1 ^ 2 - G 0 * G 2 := by
    rw [hm1, show G 2 = G 1 + G 0 by simpa using hG 0]; ring
  refine ⟨⟨hsq, hdet⟩, ?_⟩; rw [hsq, hdet]; linear_combination -(hG.det_mul_lucas n)

/-- Algebraic splitting
`(α² + 5 β²) * L_n + 10 α β F_n = 10 β (β L_n + α F_n) + (α² - 5 β²) L_n`. -/
theorem IsGenFib.coords_add_eq_comb {K : Type*} [Field K] {G : ℤ → K} (n : ℤ) :
    let α := 1 / 2 * (G (-1) + G 1)
    let β := 1 / 2 * G 0
    (α ^ 2 + 5 * β ^ 2) * (Int.lucas n : K) + 10 * α * β * (Int.fib n : K) =
      10 * β * (β * (Int.lucas n : K) + α * (Int.fib n : K)) +
        (α ^ 2 - 5 * β ^ 2) * (Int.lucas n : K) := by dsimp only; ring

/-- Coordinate identity `β * L_n + α * F_n = G_n` with `α = (G (-1) + G 1) / 2`, `β = G 0 / 2`. -/
theorem IsGenFib.beta_lucas_add_alpha_fib {K : Type*} [Field K] [CharZero K] {G : ℤ → K}
    (hG : IsGenFib G) (n : ℤ) :
    (1 / 2 * G 0) * (Int.lucas n : K) + (1 / 2 * (G (-1) + G 1)) * (Int.fib n : K) = G n := by
  have h := hG.eq_fib_lucas_coords n; linear_combination -h

/-- Counterexample over `ℚ` on `G = genFib 3 (-5)` at `n = 0` showing that the printed
expression `(G (-1) * G 1 - G 0 ^ 2) * G 0` fails to equal `β * L_0 + α * F_0`. -/
theorem beta_lucas_add_alpha_fib_printed_counterexample :
    let G : ℤ → ℚ := genFib 3 (-5)
    IsGenFib G ∧ G (-1) * G 1 - G 0 ^ 2 ≠ 0 ∧ G (-1) * G 1 - G 0 ^ 2 ≠ 1 ∧
      (1 / 2 * G 0) * (Int.lucas 0 : ℚ) + (1 / 2 * (G (-1) + G 1)) * (Int.fib 0 : ℚ) ≠
        (G (-1) * G 1 - G 0 ^ 2) * G 0 := by
  dsimp only; have hG : IsGenFib (genFib (3 : ℚ) (-5)) := isGenFib_genFib 3 (-5)
  have hm1 : genFib (3 : ℚ) (-5) (-1) = -8 := by
    have h := hG.apply_sub_one 0
    simp only [zero_sub, zero_add, genFib_one, genFib_zero] at h; rw [h]; norm_num
  simp only [genFib_zero, genFib_one, hm1, Int.lucas_zero, Int.fib_zero, Int.cast_ofNat,
    Int.cast_zero]; exact ⟨hG, by norm_num, by norm_num, by norm_num⟩

/-- Linear combination identity
`(α² + 5 β²) * L_n + 10 α β F_n = (3 G 0 - G 1) G_n + (2 G 1 - G 0) G_{n+1}`. -/
theorem IsGenFib.coords_lucas_add_ten_fib {K : Type*} [Field K] [CharZero K] {G : ℤ → K}
    (hG : IsGenFib G) (n : ℤ) :
    let α := 1 / 2 * (G (-1) + G 1)
    let β := 1 / 2 * G 0
    (α ^ 2 + 5 * β ^ 2) * (Int.lucas n : K) + 10 * α * β * (Int.fib n : K) =
      (3 * G 0 - G 1) * G n + (2 * G 1 - G 0) * G (n + 1) := by
  dsimp only; rw [IsGenFib.coords_add_eq_comb (G := G) n, hG.beta_lucas_add_alpha_fib n,
    (hG.coords_det_mul_lucas n).2]; ring

private theorem genFib_succ_sub_pred {K : Type*} [Field K] {G : ℤ → K} (hG : IsGenFib G)
    (k : ℤ) : G (k + 1) - G (k - 1) = G k := by
  have h := hG (k - 1)
  rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at h; linear_combination h
private theorem genFib_add_two_sub {K : Type*} [Field K] {G : ℤ → K} (hG : IsGenFib G)
    (k : ℤ) : G (k + 2) - G k = G (k + 1) := by have h := hG k; linear_combination h

/-- Unweighted quadratic self-product sum `∑_{k=0}^n G_{p+k} G_{q+k}` in terms of `G_0, G_1`. -/
theorem sum_genFib_add_mul_genFib_add {K : Type*} [Field K] [CharZero K] {G : ℤ → K}
    (hG : IsGenFib G) (p q : ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), G (p + (k : ℤ)) * G (q + (k : ℤ)) =
      1 / 5 * ((G (p + q + 2 * (n : ℤ) + 1) - G (p + q - 1)) * (3 * G 0 - G 1) +
          (G (p + q + 2 * (n : ℤ) + 2) - G (p + q)) * (2 * G 1 - G 0)) +
        1 / 10 * (-1 : K) ^ q * ((-1 : K) ^ (n : ℤ) + 1) *
          (G (p - q) * (2 * G 0 + G 1) - G (p - q + 1) * (2 * G 1 - G 0)) := by
  induction n with
  | zero =>
    rw [zero_add, Finset.range_one, Finset.sum_singleton]; simp only [Nat.cast_zero, add_zero,
      mul_zero, zpow_zero]; rw [genFib_succ_sub_pred hG, genFib_add_two_sub hG,
      mul_comm (G p) (G q), hG.mul_eq_fifth hG q p]; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hmul := hG.mul_eq_fifth hG (q + ((n : ℤ) + 1)) (p + ((n : ℤ) + 1))
    rw [show p + ((n : ℤ) + 1) + (q + ((n : ℤ) + 1)) = p + q + 2 * (n : ℤ) + 2 by ring,
      show p + ((n : ℤ) + 1) - (q + ((n : ℤ) + 1)) = p - q by ring,
      show (-1 : K) ^ (q + ((n : ℤ) + 1)) = (-1 : K) ^ q * (-(-1 : K) ^ (n : ℤ)) by
        rw [zpow_add₀ (by simp), zpow_add₀ (by simp), zpow_one]; ring] at hmul
    have h1 := genFib_succ_sub_pred hG (p + q + 2 * (n : ℤ) + 2)
    have h2 := genFib_add_two_sub hG (p + q + 2 * (n : ℤ) + 2)
    rw [show p + q + 2 * (n : ℤ) + 2 + 1 = p + q + 2 * (n : ℤ) + 3 by omega,
      show p + q + 2 * (n : ℤ) + 2 - 1 = p + q + 2 * (n : ℤ) + 1 by omega] at h1
    rw [show p + q + 2 * (n : ℤ) + 2 + 2 = p + q + 2 * (n : ℤ) + 4 by omega,
      show p + q + 2 * (n : ℤ) + 2 + 1 = p + q + 2 * (n : ℤ) + 3 by omega] at h2
    push_cast; rw [show p + q + 2 * ((n : ℤ) + 1) + 1 = p + q + 2 * (n : ℤ) + 3 by ring,
      show p + q + 2 * ((n : ℤ) + 1) + 2 = p + q + 2 * (n : ℤ) + 4 by ring,
      show (-1 : K) ^ ((n : ℤ) + 1) = -(-1 : K) ^ (n : ℤ) by
        rw [zpow_add₀ (by simp), zpow_one]; ring,
      mul_comm (G (p + ((n : ℤ) + 1))) (G (q + ((n : ℤ) + 1))), hmul,
      show p + q + 2 * (n : ℤ) + 2 + 1 = p + q + 2 * (n : ℤ) + 3 by ring]
    linear_combination -(1 / 5 : K) * ((3 * G 0 - G 1) * h1 + (2 * G 1 - G 0) * h2)

/-- The `n = 0` specialization of `sum_genFib_add_mul_genFib_add`: product formula for
`G_n * G_m`. -/
theorem genFib_mul_genFib_eq_fifth {K : Type*} [Field K] [CharZero K] {G : ℤ → K}
    (hG : IsGenFib G) (n m : ℤ) :
    G n * G m = 1 / 5 * ((3 * G 0 - G 1) * G (m + n) + (2 * G 1 - G 0) * G (m + n + 1) +
      (-1 : K) ^ n * ((2 * G 0 + G 1) * G (m - n) - (2 * G 1 - G 0) * G (m - n + 1))) := by
  have h := sum_genFib_add_mul_genFib_add hG m n 0; rw [zero_add, Finset.range_one,
    Finset.sum_singleton] at h; simp only [Nat.cast_zero, add_zero, mul_zero, zpow_zero] at h
  rw [genFib_succ_sub_pred hG, genFib_add_two_sub hG] at h; rw [mul_comm (G n) (G m), h]; ring

end Papers.arxiv_2106_11838
