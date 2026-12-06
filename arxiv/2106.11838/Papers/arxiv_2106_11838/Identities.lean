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

public import PaperLib.Data.Int.Lucas
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.NegOnePow
public import Mathlib.Data.Nat.Digits.Defs

import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Generalized Fibonacci Identities, Product-to-Sum Reductions, and Fast Binary Evaluation

This module formalizes under standard Lean axioms the generalized Fibonacci framework,
all generalized Fibonacci algebraic identities, the Fibonacci/Lucas product-to-sum summand
expansions, the basis-invariance theorem behind automated identity simplification, and the fast
logarithmic binary Fibonacci–Lucas algorithm from M. J. Kronenburg's paper *Some Weighted
Generalized Fibonacci Number Summation Identities, Part 2* (`arXiv:2106.11838`).

## Main declarations

* `Papers.arxiv_2106_11838.IsGenFib`, `Papers.arxiv_2106_11838.genFib`: predicate for
  two-sided sequences `G : ℤ → R` satisfying `G (n + 2) = G (n + 1) + G n`, closure under
  linear operations, shifts, and alternating reflections, canonical embeddings of `Int.fib` and
  `Int.lucas`, two-sided uniqueness `IsGenFib.eq_of_eq_zero_one`, and Honsberger addition
  `IsGenFib.apply_add`.
* Section 4 generalized Fibonacci identities (division-free ring forms and field forms):
  `IsGenFib.eq_half_fib_lucas`, `IsGenFib.neg_eq_half_fib_lucas`, `IsGenFib.eq_fib_linear`,
  `IsGenFib.eq_fifth_lucas_linear`, `IsGenFib.fib_eq_from_genFib`,
  `IsGenFib.lucas_eq_from_genFib`, `IsGenFib.neg_eq_from_genFib`,
  `IsGenFib.genFib_eq_from_genFib`, `IsGenFib.mul_eq_fifth`, `IsGenFib.mul_eq_fifth_swap`,
  `IsGenFib.sq_eq_fifth`, `IsGenFib.mul_sub_mul_comm`, `IsGenFib.general_mul_sub`,
  `IsGenFib.mul_add_succ_mul_succ`, `IsGenFib.cassini_gen`, `IsGenFib.cassini`,
  `IsGenFib.mul_add_succ_eq_fifth`, `IsGenFib.mul_sub_pred_succ_eq_fifth`, `IsGenFib.prod3_left`,
  `IsGenFib.prod3_right`, `IsGenFib.prod4_left`, `IsGenFib.prod4_right`, `IsGenFib.prodsec1`,
  `IsGenFib.prodsec2`, and `IsGenFib.sub_two_add_two_mul_add_add_two`.
* Section 7 product-to-sum summand formulas and power reductions: `fib_add_mul_fib_add`,
  `fib_add_mul_fib_add_mul_fib_add`, `fib_add_mul_fib_add_mul_fib_add_mul_fib_add`,
  `lucas_add_mul_lucas_add`, `lucas_add_mul_lucas_add_mul_lucas_add`,
  `lucas_add_mul_lucas_add_mul_lucas_add_mul_lucas_add`, `fib_pow_three`,
  `fib_two_mul_pow_three`, `fib_pow_four`, `lucas_cassini`, `lucas_pow_three`, `lucas_pow_four`.
* Section 10 simplification basis-invariance and fast binary computation:
  `sum_prod_eq_of_fib_zero_one`, `sum_prod_eq_of_fib_neg_two_le`, `sum_prod_eq_of_fib_forall`,
  the four step identities, `fastFibLucasPair`, `fastFibLucasPair_eq`, `fastFib`, `fastFib_eq`,
  `fastGenFib`, and `IsGenFib.fastGenFib_eq`.

## Source correspondence

From `main.tex`:
* Section 1 (lines 46–49): `IsGenFib`, `genFib`, `isGenFib_int_fib`, `isGenFib_int_lucas`.
* Section 4 (lines 222–303) & Section 5 (lines 418, 449, 452):
  ``, ``, ``, ``, ``,
  ``, ``, ``, ``, ``,
  square identity (line 252), ``, ``, ``,
  ``, ``, ``, ``, ``,
  ``, ``, and `H_{n-2} + 2 H_n + H_{n+2} = 5 H_n` (line 303).
* Section 7 (lines 532–635): ``–``, ``,
  `F_{2k}^3` (line 586), `F_k^4` (line 594), Cassini for `G_n` (line 606) and `L_n` (line 610),
  `L_k^3` (line 618), `L_k^4` (line 635).
* Section 10 (lines 795–829): `sum_prod_eq_of_fib_zero_one` and corollaries, four step equations
  (lines 809–820), and `fastFibLucasPair`, `fastFib`, `fastGenFib`.

## Formalization Notes

None for the identities formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2106_11838

/-! ### Core predicate, closure properties, and canonical realizations -/

/-- A two-sided sequence `G : ℤ → R` is generalized Fibonacci if `G (n + 2) = G (n + 1) + G n`
for all `n : ℤ`. -/
def IsGenFib {R : Type*} [AddCommMonoid R] (G : ℤ → R) : Prop :=
  ∀ n : ℤ, G (n + 2) = G (n + 1) + G n

/-- Definitional unfolding of `IsGenFib`. -/
theorem isGenFib_def {R : Type*} [AddCommMonoid R] (G : ℤ → R) :
    IsGenFib G = ∀ n : ℤ, G (n + 2) = G (n + 1) + G n := rfl

/-- Characterization of `IsGenFib` as the two-step recurrence over `ℤ`. -/
@[simp, grind =]
theorem isGenFib_iff {R : Type*} [AddCommMonoid R] (G : ℤ → R) :
    IsGenFib G ↔ ∀ n : ℤ, G (n + 2) = G (n + 1) + G n := Iff.rfl

namespace IsGenFib

/-- The defining recurrence step `G (n + 2) = G (n + 1) + G n`. -/
theorem apply_add_two {R : Type*} [AddCommMonoid R] {G : ℤ → R}
    (hG : IsGenFib G) (n : ℤ) : G (n + 2) = G (n + 1) + G n := hG n

/-- Middle-term expression `G (n + 1) = G (n + 2) - G n`. -/
theorem apply_add_one {R : Type*} [AddCommGroup R] {G : ℤ → R}
    (hG : IsGenFib G) (n : ℤ) : G (n + 1) = G (n + 2) - G n := eq_sub_of_add_eq (hG n).symm

/-- Backward recurrence expression `G n = G (n + 2) - G (n + 1)`. -/
theorem apply_eq_sub {R : Type*} [AddCommGroup R] {G : ℤ → R}
    (hG : IsGenFib G) (n : ℤ) : G n = G (n + 2) - G (n + 1) := eq_sub_of_add_eq' (hG n).symm

/-- Predecessor expression `G (n - 1) = G (n + 1) - G n`. -/
theorem apply_sub_one {R : Type*} [AddCommGroup R] {G : ℤ → R}
    (hG : IsGenFib G) (n : ℤ) : G (n - 1) = G (n + 1) - G n := by
  have h := hG (n - 1)
  rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at h
  exact eq_sub_of_add_eq' h.symm

/-- The zero sequence satisfies `IsGenFib`. -/
theorem zero {R : Type*} [AddCommMonoid R] : IsGenFib (0 : ℤ → R) := fun n ↦ by simp

/-- Pointwise sum of two generalized Fibonacci sequences satisfies `IsGenFib`. -/
theorem add {R : Type*} [AddCommMonoid R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) : IsGenFib (G + H) := fun n ↦ by
  simp only [Pi.add_apply, hG n, hH n]; abel

/-- Pointwise difference of two generalized Fibonacci sequences satisfies `IsGenFib`. -/
theorem sub {R : Type*} [AddCommGroup R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) : IsGenFib (G - H) := fun n ↦ by
  simp only [Pi.sub_apply, hG n, hH n]; abel

/-- Pointwise negation of a generalized Fibonacci sequence satisfies `IsGenFib`. -/
theorem neg {R : Type*} [AddCommGroup R] {G : ℤ → R}
    (hG : IsGenFib G) : IsGenFib (-G) := fun n ↦ by
  simp only [Pi.neg_apply, hG n]; abel

/-- Left scalar multiplication by a constant preserves `IsGenFib`. -/
theorem const_mul {R : Type*} [Semiring R] {G : ℤ → R}
    (hG : IsGenFib G) (c : R) : IsGenFib (fun n ↦ c * G n) := fun n ↦ by
  dsimp only; rw [hG n, mul_add]

/-- Right scalar multiplication by a constant preserves `IsGenFib`. -/
theorem mul_const {R : Type*} [Semiring R] {G : ℤ → R}
    (hG : IsGenFib G) (c : R) : IsGenFib (fun n ↦ G n * c) := fun n ↦ by
  dsimp only; rw [hG n, add_mul]

/-- Module scalar multiplication preserves `IsGenFib`. -/
theorem smul {M R : Type*} [AddCommMonoid R] [DistribSMul M R] {G : ℤ → R}
    (hG : IsGenFib G) (c : M) : IsGenFib (fun n ↦ c • G n) := fun n ↦ by
  dsimp only; rw [hG n, smul_add]

/-- Arbitrary integer index shifting preserves `IsGenFib`. -/
theorem shift {R : Type*} [AddCommMonoid R] {G : ℤ → R}
    (hG : IsGenFib G) (a : ℤ) : IsGenFib (fun n ↦ G (a + n)) := fun n ↦ by
  dsimp only; have h := hG (a + n)
  rwa [show a + (n + 2) = a + n + 2 by omega, show a + (n + 1) = a + n + 1 by omega]

/-- Unit forward shift `n ↦ G (n + 1)` preserves `IsGenFib`. -/
theorem add_one {R : Type*} [AddCommMonoid R] {G : ℤ → R}
    (hG : IsGenFib G) : IsGenFib (fun n ↦ G (n + 1)) := fun n ↦ by
  dsimp only; have h := hG (n + 1)
  rwa [show n + 2 + 1 = n + 1 + 2 by omega, show n + 1 + 1 = n + 1 + 1 by omega]

/-- Unit backward shift `n ↦ G (n - 1)` preserves `IsGenFib`. -/
theorem sub_one {R : Type*} [AddCommMonoid R] {G : ℤ → R}
    (hG : IsGenFib G) : IsGenFib (fun n ↦ G (n - 1)) := fun n ↦ by
  dsimp only; have h := hG (n - 1)
  rwa [show n + 2 - 1 = n - 1 + 2 by omega, show n + 1 - 1 = n - 1 + 1 by omega]

/-- Alternating reflection `n ↦ (-1)^n * G (-n)` over any ring satisfies `IsGenFib`. -/
theorem reflect {R : Type*} [Ring R] {G : ℤ → R}
    (hG : IsGenFib G) : IsGenFib (fun n ↦ ((n.negOnePow : ℤ) : R) * G (-n)) := by
  intro n; dsimp only
  have h2 : (n + 2).negOnePow = n.negOnePow := by
    rw [Int.negOnePow_add, Int.negOnePow_even 2 (by decide), mul_one]
  have h1 : (n + 1).negOnePow = -n.negOnePow := Int.negOnePow_succ n
  have hg := hG (-n - 2)
  rw [show -n - 2 + 2 = -n by omega, show -n - 2 + 1 = -(n + 1) by omega] at hg
  rw [show -(n + 2) = -n - 2 by omega, h2, h1, Units.val_neg, Int.cast_neg, neg_mul,
    ← sub_eq_neg_add, ← mul_sub]
  exact congrArg _ (eq_sub_of_add_eq' hg.symm)

/-- Alternating reflection `n ↦ (-1 : K) ^ n * G (-n)` over a division ring satisfies
`IsGenFib`. -/
theorem reflect_zpow {K : Type*} [DivisionRing K] {G : ℤ → K}
    (hG : IsGenFib G) : IsGenFib (fun n ↦ (-1 : K) ^ n * G (-n)) := by
  simpa only [Int.cast_negOnePow K] using hG.reflect

end IsGenFib

/-- The bilateral integer Fibonacci sequence cast into any ring satisfies `IsGenFib`. -/
theorem isGenFib_int_fib {R : Type*} [Ring R] : IsGenFib (fun n ↦ (Int.fib n : R)) := by
  intro n; dsimp only
  have h : Int.fib (n + 2) = Int.fib (n + 1) + Int.fib n := by rw [Int.fib_add_two, add_comm]
  have hr := congrArg (Int.cast (R := R)) h
  push_cast at hr; exact hr

/-- The bilateral integer Lucas sequence cast into any ring satisfies `IsGenFib`. -/
theorem isGenFib_int_lucas {R : Type*} [Ring R] : IsGenFib (fun n ↦ (Int.lucas n : R)) := by
  intro n; dsimp only
  have h : Int.lucas (n + 2) = Int.lucas (n + 1) + Int.lucas n := by
    rw [Int.lucas_add_two, add_comm]
  have hr := congrArg (Int.cast (R := R)) h
  push_cast at hr; exact hr

/-- The unique generalized Fibonacci sequence with initial seeds `g₀` at index `0` and `g₁` at
index `1`, given explicitly by `(g₁ - g₀) * F_n + g₀ * F_{n+1}`. -/
def genFib {R : Type*} [Ring R] (g₀ g₁ : R) (n : ℤ) : R :=
  (g₁ - g₀) * (Int.fib n : R) + g₀ * (Int.fib (n + 1) : R)

/-- Definitional unfolding of `genFib`. -/
theorem genFib_def {R : Type*} [Ring R] (g₀ g₁ : R) (n : ℤ) :
    genFib g₀ g₁ n = (g₁ - g₀) * (Int.fib n : R) + g₀ * (Int.fib (n + 1) : R) := rfl

/-- Base value `genFib g₀ g₁ 0 = g₀`. -/
@[simp, grind =]
theorem genFib_zero {R : Type*} [Ring R] (g₀ g₁ : R) : genFib g₀ g₁ 0 = g₀ := by simp [genFib]

/-- Base value `genFib g₀ g₁ 1 = g₁`. -/
@[simp, grind =]
theorem genFib_one {R : Type*} [Ring R] (g₀ g₁ : R) : genFib g₀ g₁ 1 = g₁ := by simp [genFib]

/-- The sequence `genFib g₀ g₁` satisfies the Fibonacci recurrence everywhere on `ℤ`. -/
@[simp, grind =]
theorem genFib_add_two {R : Type*} [Ring R] (g₀ g₁ : R) (n : ℤ) :
    genFib g₀ g₁ (n + 2) = genFib g₀ g₁ (n + 1) + genFib g₀ g₁ n :=
  (((isGenFib_int_fib (R := R)).const_mul (g₁ - g₀)).add
    ((isGenFib_int_fib (R := R)).add_one.const_mul g₀)) n

/-- `genFib g₀ g₁` satisfies `IsGenFib`. -/
theorem isGenFib_genFib {R : Type*} [Ring R] (g₀ g₁ : R) : IsGenFib (genFib g₀ g₁) :=
  genFib_add_two g₀ g₁

/-- `genFib 0 1` coincides with the cast Fibonacci sequence `(Int.fib · : R)`. -/
theorem genFib_zero_one {R : Type*} [Ring R] (n : ℤ) :
    genFib (0 : R) 1 n = (Int.fib n : R) := by simp [genFib]

/-- `genFib 2 1` coincides with the cast Lucas sequence `(Int.lucas · : R)`. -/
theorem genFib_two_one {R : Type*} [Ring R] (n : ℤ) :
    genFib (2 : R) 1 n = (Int.lucas n : R) := by
  have hr := congrArg (Int.cast (R := R)) (Int.lucas_eq_two_mul_fib_add_one_sub_fib n)
  push_cast at hr; rw [genFib_def, hr]; noncomm_ring

/-! ### Two-sided uniqueness, Honsberger addition, and linear bases -/

namespace IsGenFib

private theorem eq_of_eq_zero_one_nat {R : Type*} [AddCommGroup R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (h0 : G 0 = H 0) (h1 : G 1 = H 1) :
    ∀ k : ℕ, G k = H k := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simpa using h0
  | one => simpa using h1
  | more k ih0 ih1 =>
    have h1' : G ((k : ℤ) + 1) = H ((k : ℤ) + 1) := by simpa using ih1
    rw [show ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 by push_cast; rfl, hG _, hH _, h1', ih0]

private theorem eq_of_eq_zero_one_neg_nat {R : Type*} [AddCommGroup R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (h0 : G 0 = H 0) (h1 : G 1 = H 1) :
    ∀ k : ℕ, G (-(k : ℤ)) = H (-(k : ℤ)) := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simpa using h0
  | one =>
    have hGm1 := hG.apply_sub_one 0; have hHm1 := hH.apply_sub_one 0
    simp only [Nat.cast_one, show -(1 : ℤ) = 0 - 1 by rfl, hGm1, hHm1, zero_add, h0, h1]
  | more k ih0 ih1 =>
    have hG' := hG.apply_eq_sub (-((k + 2 : ℕ) : ℤ))
    have hH' := hH.apply_eq_sub (-((k + 2 : ℕ) : ℤ))
    have hk2 : -((k + 2 : ℕ) : ℤ) + 2 = -(k : ℤ) := by push_cast; omega
    have hk1 : -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [hk2, hk1] at hG' hH'; rw [hG', hH', ih0, ih1]

/-- Two-sided uniqueness: two generalized Fibonacci sequences agreeing at `0` and `1` are equal
everywhere on `ℤ`. -/
theorem eq_of_eq_zero_one {R : Type*} [AddCommGroup R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (h0 : G 0 = H 0) (h1 : G 1 = H 1) : G = H := by
  funext n; obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact eq_of_eq_zero_one_nat hG hH h0 h1 k
  · exact eq_of_eq_zero_one_neg_nat hG hH h0 h1 k

/-- Shifted two-sided uniqueness: two generalized Fibonacci sequences agreeing at `a` and `a + 1`
are equal everywhere on `ℤ`. -/
theorem eq_of_eq_at {R : Type*} [AddCommGroup R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (a : ℤ)
    (h0 : G a = H a) (h1 : G (a + 1) = H (a + 1)) : G = H := by
  have heq := eq_of_eq_zero_one (hG.shift a) (hH.shift a) (by simpa using h0) h1
  funext n; simpa [add_sub_cancel] using congrFun heq (n - a)

/-- Every generalized Fibonacci sequence over a ring equals `genFib (G 0) (G 1)`. -/
theorem eq_genFib {R : Type*} [Ring R] {G : ℤ → R}
    (hG : IsGenFib G) (n : ℤ) : G n = genFib (G 0) (G 1) n :=
  congrFun (eq_of_eq_zero_one hG (isGenFib_genFib (G 0) (G 1))
    (genFib_zero _ _).symm (genFib_one _ _).symm) n

/-- Honsberger addition law for generalized Fibonacci sequences over any ring:
`G (m + n) = G m * F_{n - 1} + G (m + 1) * F_n`. -/
theorem apply_add {R : Type*} [Ring R] {G : ℤ → R}
    (hG : IsGenFib G) (m n : ℤ) :
    G (m + n) = G m * (Int.fib (n - 1) : R) + G (m + 1) * (Int.fib n : R) := by
  have h2 := ((isGenFib_int_fib.sub_one).const_mul (G m)).add
    (isGenFib_int_fib.const_mul (G (m + 1)))
  exact congrFun (eq_of_eq_zero_one (hG.shift m) h2 (by simp) (by simp)) n

/-- Two-element Fibonacci shift expansion `G (q + x)` in terms of `F (0 + x)` and `F (1 + x)`. -/
theorem apply_add_zero_one {R : Type*} [Ring R] {G : ℤ → R}
    (hG : IsGenFib G) (q x : ℤ) :
    G (q + x) =
      (G (q + 1) - G q) * (Int.fib (0 + x) : R) + G q * (Int.fib (1 + x) : R) := by
  simpa [genFib_def, zero_add, add_comm 1 x] using (hG.shift q).eq_genFib x

/-- Linear independence of `n ↦ F_n` and `n ↦ F_{n + 1}` over any ring. -/
theorem eq_of_fib_linear_eq_zero {R : Type*} [Ring R] {c₁ c₂ : R}
    (h : ∀ n : ℤ, c₁ * (Int.fib n : R) + c₂ * (Int.fib (n + 1) : R) = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have h0 := h 0; have h1 := h 1
  simp only [Int.fib_zero, Int.cast_zero, mul_zero, zero_add, Int.fib_one, Int.cast_one,
    mul_one, Int.reduceAdd, Int.fib_two] at h0 h1
  rw [h0, add_zero] at h1; exact ⟨h1, h0⟩

/-- Linear independence of `Int.fib` and `Int.lucas` over a characteristic-zero field. -/
theorem eq_of_fib_lucas_eq_zero {K : Type*} [Field K] [CharZero K] {c₁ c₂ : K}
    (h : ∀ n : ℤ, c₁ * (Int.fib n : K) + c₂ * (Int.lucas n : K) = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have h0 := h 0; have h1 := h 1
  simp only [Int.fib_zero, Int.cast_zero, mul_zero, zero_add, Int.lucas_zero, Int.cast_ofNat,
    Int.fib_one, Int.cast_one, mul_one, Int.lucas_one] at h0 h1
  have hc2 : c₂ = 0 := mul_eq_zero.mp h0 |>.resolve_right (by norm_num)
  exact ⟨by linear_combination h1 - hc2, hc2⟩

/-! ### Section 4: Generalized Fibonacci Identities -/

private theorem negOnePow_cast_succ {R : Type*} [Ring R] (a : ℤ) :
    (((a + 1).negOnePow : ℤ) : R) = -((a.negOnePow : ℤ) : R) := by
  rw [Int.negOnePow_succ, Units.val_neg, Int.cast_neg]

private theorem negOnePow_cast_sub_one {R : Type*} [Ring R] (a : ℤ) :
    (((a - 1).negOnePow : ℤ) : R) = -((a.negOnePow : ℤ) : R) := by
  have h := negOnePow_cast_succ (R := R) (a - 1)
  rw [sub_add_cancel] at h
  have h' := congrArg Neg.neg h
  simpa only [neg_neg] using h'.symm

private theorem negOnePow_cast_sq {R : Type*} [Ring R] (a : ℤ) :
    ((a.negOnePow : ℤ) : R) * ((a.negOnePow : ℤ) : R) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

/-- Division-free Fibonacci–Lucas expansion `2 * G n = (2 * G 1 - G 0) * F_n + G 0 * L_n`. -/
theorem two_mul_eq_fib_lucas {R : Type*} [Ring R] {G : ℤ → R}
    (hG : IsGenFib G) (n : ℤ) :
    2 * G n = (2 * G 1 - G 0) * (Int.fib n : R) + G 0 * (Int.lucas n : R) := by
  have hL := congrArg (Int.cast (R := R)) (Int.lucas_eq_two_mul_fib_add_one_sub_fib n)
  push_cast at hL; rw [hG.eq_genFib n, genFib_def, hL]; noncomm_ring

/-- Fibonacci–Lucas representation over a characteristic-zero field:
`G n = 1 / 2 * ((2 * G 1 - G 0) * F_n + G 0 * L_n)`. -/
theorem eq_half_fib_lucas {K : Type*} [Field K] [CharZero K] {G : ℤ → K}
    (hG : IsGenFib G) (n : ℤ) :
    G n = 1 / 2 * ((2 * G 1 - G 0) * (Int.fib n : K) + G 0 * (Int.lucas n : K)) := by
  have h := hG.two_mul_eq_fib_lucas n; field_simp; linear_combination h

/-- Existence of a Fibonacci–Lucas linear combination representing `G`. -/
theorem linear_combination_fib_lucas {K : Type*} [Field K] [CharZero K] {G : ℤ → K}
    (hG : IsGenFib G) :
    ∃ a b : K, ∀ n : ℤ, G n = a * (Int.fib n : K) + b * (Int.lucas n : K) :=
  ⟨1 / 2 * (2 * G 1 - G 0), 1 / 2 * G 0, fun n ↦ by rw [hG.eq_half_fib_lucas n]; ring⟩

/-- Uniqueness of the Fibonacci–Lucas coordinates representing a generalized Fibonacci sequence. -/
theorem eq_of_fib_lucas {K : Type*} [Field K] [CharZero K] {G : ℤ → K}
    (hG : IsGenFib G) {a b : K}
    (h : ∀ n : ℤ, G n = a * (Int.fib n : K) + b * (Int.lucas n : K)) :
    a = 1 / 2 * (2 * G 1 - G 0) ∧ b = 1 / 2 * G 0 := by
  have hdiff : ∀ n : ℤ,
      (a - 1 / 2 * (2 * G 1 - G 0)) * (Int.fib n : K) +
        (b - 1 / 2 * G 0) * (Int.lucas n : K) = 0 := by
    intro n; have hn1 := h n; have hn2 := hG.eq_half_fib_lucas n; linear_combination hn2 - hn1
  obtain ⟨ha, hb⟩ := eq_of_fib_lucas_eq_zero hdiff
  exact ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩

private theorem int_fib_neg_eq (n : ℤ) :
    Int.fib (-n) = ((n + 1).negOnePow : ℤ) * Int.fib n := by
  rcases Int.even_or_odd n with hn | hn
  · rw [Int.fib_neg, ite_eq_left hn, Int.negOnePow_odd _ hn.add_one]; norm_num
  · rw [Int.fib_neg, ite_eq_right (Int.not_even_iff_odd.mpr hn), Int.negOnePow_even _ hn.add_one]
    norm_num

private theorem int_lucas_neg_eq (n : ℤ) :
    Int.lucas (-n) = (n.negOnePow : ℤ) * Int.lucas n := by
  rcases Int.even_or_odd n with hn | hn
  · rw [Int.lucas_neg_of_even hn, Int.negOnePow_even _ hn]; norm_num
  · rw [Int.lucas_neg_of_odd hn, Int.negOnePow_odd _ hn]; norm_num

/-- Division-free negative-index Fibonacci–Lucas identity:
`2 * G (-n) = (-1)^(n+1) * ((2 * G 1 - G 0) * F_n - G 0 * L_n)`. -/
theorem two_mul_neg_eq_fib_lucas {R : Type*} [CommRing R] {G : ℤ → R}
    (hG : IsGenFib G) (n : ℤ) :
    2 * G (-n) = (((n + 1).negOnePow : ℤ) : R) *
      ((2 * G 1 - G 0) * (Int.fib n : R) - G 0 * (Int.lucas n : R)) := by
  have h := hG.two_mul_eq_fib_lucas (-n)
  have hF := congrArg (Int.cast (R := R)) (int_fib_neg_eq n)
  have hL := congrArg (Int.cast (R := R)) (int_lucas_neg_eq n)
  push_cast at hF hL; rw [h, hF, hL, negOnePow_cast_succ]; ring

/-- Negative-index Fibonacci–Lucas formula over a characteristic-zero field:
`G (-n) = (-1)^(n+1) * (1 / 2) * ((2 * G 1 - G 0) * F_n - G 0 * L_n)`. -/
theorem neg_eq_half_fib_lucas {K : Type*} [Field K] [CharZero K] {G : ℤ → K}
    (hG : IsGenFib G) (n : ℤ) :
    G (-n) = (-1 : K) ^ (n + 1) * (1 / 2) *
      ((2 * G 1 - G 0) * (Int.fib n : K) - G 0 * (Int.lucas n : K)) := by
  have h := hG.two_mul_neg_eq_fib_lucas n
  rw [Int.cast_negOnePow K] at h; field_simp; linear_combination h

/-- Representation in terms of consecutive Fibonacci numbers:
`G n = (G 1 - G 0) * F_n + G 0 * F_{n + 1}`. -/
theorem eq_fib_linear {R : Type*} [Ring R] {G : ℤ → R}
    (hG : IsGenFib G) (n : ℤ) :
    G n = (G 1 - G 0) * (Int.fib n : R) + G 0 * (Int.fib (n + 1) : R) := hG.eq_genFib n

/-- Division-free representation in terms of consecutive Lucas numbers:
`5 * G n = (3 * G 0 - G 1) * L_n + (2 * G 1 - G 0) * L_{n + 1}`. -/
theorem five_mul_eq_lucas_linear {R : Type*} [Ring R] {G : ℤ → R}
    (hG : IsGenFib G) (n : ℤ) :
    5 * G n = (3 * G 0 - G 1) * (Int.lucas n : R) + (2 * G 1 - G 0) * (Int.lucas (n + 1) : R) := by
  have h2 := (isGenFib_int_lucas.const_mul (3 * G 0 - G 1)).add
    (isGenFib_int_lucas.add_one.const_mul (2 * G 1 - G 0))
  refine congrFun (eq_of_eq_zero_one (hG.const_mul 5) h2 ?_ ?_) n
  · rw [Pi.add_apply, Int.lucas_zero, zero_add, Int.lucas_one]; push_cast; noncomm_ring
  · rw [Pi.add_apply, Int.lucas_one, show (1 : ℤ) + 1 = 2 by rfl, Int.lucas_two]
    push_cast; noncomm_ring

/-- Representation in terms of consecutive Lucas numbers over a characteristic-zero field:
`G n = 1 / 5 * ((3 * G 0 - G 1) * L_n + (2 * G 1 - G 0) * L_{n + 1})`. -/
theorem eq_fifth_lucas_linear {K : Type*} [Field K] [CharZero K] {G : ℤ → K}
    (hG : IsGenFib G) (n : ℤ) :
    G n = 1 / 5 *
      ((3 * G 0 - G 1) * (Int.lucas n : K) + (2 * G 1 - G 0) * (Int.lucas (n + 1) : K)) := by
  have h := hG.five_mul_eq_lucas_linear n; field_simp; linear_combination h

/-- Division-free inversion expressing `F_n` in terms of `G n` and `G (n + 1)`. -/
theorem det_mul_fib {R : Type*} [CommRing R] {G : ℤ → R}
    (hG : IsGenFib G) (n : ℤ) :
    (G 0 * G 2 - G 1 ^ 2) * (Int.fib n : R) = -G 1 * G n + G 0 * G (n + 1) := by
  have h2 := (hG.const_mul (-G 1)).add (hG.add_one.const_mul (G 0))
  refine congrFun (eq_of_eq_zero_one (isGenFib_int_fib.const_mul _) h2 ?_ ?_) n <;>
    · simp; ring

/-- Inversion expressing `F_n` in terms of `G n` and `G (n + 1)` when `G 0 * G 2 - G 1 ^ 2 ≠ 0`. -/
theorem fib_eq_from_genFib {K : Type*} [Field K] {G : ℤ → K}
    (hG : IsGenFib G) (hdet : G 0 * G 2 - G 1 ^ 2 ≠ 0) (n : ℤ) :
    (Int.fib n : K) = (-G 1 * G n + G 0 * G (n + 1)) / (G 0 * G 2 - G 1 ^ 2) := by
  rw [eq_div_iff hdet, mul_comm]; exact hG.det_mul_fib n

/-- Division-free inversion expressing `L_n` in terms of `G n` and `G (n + 1)`. -/
theorem det_mul_lucas {R : Type*} [CommRing R] {G : ℤ → R}
    (hG : IsGenFib G) (n : ℤ) :
    (G 0 * G 2 - G 1 ^ 2) * (Int.lucas n : R) =
      (2 * G 0 + G 1) * G n + (G 0 - 2 * G 1) * G (n + 1) := by
  have h2 := (hG.const_mul (2 * G 0 + G 1)).add (hG.add_one.const_mul (G 0 - 2 * G 1))
  have hg2 : G 2 = G 1 + G 0 := by simpa using hG 0
  refine congrFun (eq_of_eq_zero_one (isGenFib_int_lucas.const_mul _) h2 ?_ ?_) n <;>
    · simp [hg2]; ring

/-- Inversion expressing `L_n` in terms of `G n` and `G (n + 1)` when `G 0 * G 2 - G 1 ^ 2 ≠ 0`. -/
theorem lucas_eq_from_genFib {K : Type*} [Field K] {G : ℤ → K}
    (hG : IsGenFib G) (hdet : G 0 * G 2 - G 1 ^ 2 ≠ 0) (n : ℤ) :
    (Int.lucas n : K) =
      ((2 * G 0 + G 1) * G n + (G 0 - 2 * G 1) * G (n + 1)) / (G 0 * G 2 - G 1 ^ 2) := by
  rw [eq_div_iff hdet, mul_comm]; exact hG.det_mul_lucas n

/-- Division-free reflection identity expressing `G (-n)` in terms of `G n` and `G (n + 1)`. -/
theorem det_mul_neg {R : Type*} [CommRing R] {G : ℤ → R}
    (hG : IsGenFib G) (n : ℤ) :
    (G 0 * G 2 - G 1 ^ 2) * G (-n) = ((n.negOnePow : ℤ) : R) *
      ((G 0 ^ 2 + G 1 ^ 2) * G n + (G (-1) ^ 2 - G 1 ^ 2) * G (n + 1)) := by
  have hg2 : G 2 = G 1 + G 0 := by simpa using hG 0
  have hgm1 : G (-1) = G 1 - G 0 := hG.apply_sub_one 0
  have h2 := (hG.const_mul (G 0 ^ 2 + G 1 ^ 2)).add (hG.add_one.const_mul (G (-1) ^ 2 - G 1 ^ 2))
  have heq := congrFun (eq_of_eq_zero_one (hG.reflect.const_mul (G 0 * G 2 - G 1 ^ 2)) h2
    (by simp [hg2, hgm1]; ring) (by simp [hg2, hgm1]; ring)) n
  have heq' := congrArg (fun x ↦ ((n.negOnePow : ℤ) : R) * x) heq
  simp only [Pi.add_apply] at heq'
  calc
    (G 0 * G 2 - G 1 ^ 2) * G (-n)
        = (((n.negOnePow : ℤ) : R) * ((n.negOnePow : ℤ) : R)) *
            ((G 0 * G 2 - G 1 ^ 2) * G (-n)) := by rw [negOnePow_cast_sq, one_mul]
    _ = ((n.negOnePow : ℤ) : R) *
          ((G 0 * G 2 - G 1 ^ 2) * (((n.negOnePow : ℤ) : R) * G (-n))) := by ring
    _ = _ := heq'

/-- Reflection identity expressing `G (-n)` in terms of `G n` and `G (n + 1)` when
`G 0 * G 2 - G 1 ^ 2 ≠ 0`. -/
theorem neg_eq_from_genFib {K : Type*} [Field K] {G : ℤ → K}
    (hG : IsGenFib G) (hdet : G 0 * G 2 - G 1 ^ 2 ≠ 0) (n : ℤ) :
    G (-n) = (-1 : K) ^ n *
      ((G 0 ^ 2 + G 1 ^ 2) * G n + (G (-1) ^ 2 - G 1 ^ 2) * G (n + 1)) /
        (G 0 * G 2 - G 1 ^ 2) := by
  rw [eq_div_iff hdet, mul_comm]; simpa only [Int.cast_negOnePow K] using hG.det_mul_neg n

/-- Division-free representation of one generalized Fibonacci sequence `H` in terms of `G`. -/
theorem det_mul_genFib {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (n : ℤ) :
    (G 0 * G 2 - G 1 ^ 2) * H n =
      (H 0 * G 2 - H 1 * G 1) * G n + (G 0 * H 1 - G 1 * H 0) * G (n + 1) := by
  have h2 := (hG.const_mul (H 0 * G 2 - H 1 * G 1)).add
    (hG.add_one.const_mul (G 0 * H 1 - G 1 * H 0))
  have hg2 : G 2 = G 1 + G 0 := by simpa using hG 0
  refine congrFun (eq_of_eq_zero_one (hH.const_mul _) h2 ?_ ?_) n <;>
    · simp [hg2]; ring

/-- Representation of one generalized Fibonacci sequence `H` in terms of `G` when
`G 0 * G 2 - G 1 ^ 2 ≠ 0`. -/
theorem genFib_eq_from_genFib {K : Type*} [Field K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (hdet : G 0 * G 2 - G 1 ^ 2 ≠ 0) (n : ℤ) :
    H n = ((H 0 * G 2 - H 1 * G 1) * G n + (G 0 * H 1 - G 1 * H 0) * G (n + 1)) /
      (G 0 * G 2 - G 1 ^ 2) := by
  rw [eq_div_iff hdet, mul_comm]; exact hG.det_mul_genFib hH n

/-- Division-free product formula `5 * (G n * H m)` in terms of shifted values of `H`. -/
theorem five_mul_mul {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (n m : ℤ) :
    5 * (G n * H m) =
      (3 * G 0 - G 1) * H (m + n) + (2 * G 1 - G 0) * H (m + n + 1) +
        ((n.negOnePow : ℤ) : R) *
          ((2 * G 0 + G 1) * H (m - n) - (2 * G 1 - G 0) * H (m - n + 1)) := by
  have h1 : IsGenFib (fun k ↦ 5 * (G k * H m)) := by
    simpa only [mul_assoc] using (hG.mul_const (H m)).const_mul 5
  have h2 : IsGenFib (fun k ↦
      (3 * G 0 - G 1) * H (m + k) + (2 * G 1 - G 0) * H (m + k + 1) +
        ((k.negOnePow : ℤ) : R) *
          ((2 * G 0 + G 1) * H (m - k) - (2 * G 1 - G 0) * H (m - k + 1))) := by
    intro k; dsimp only
    have ha := hH (m + k); have hb := hH (m + k + 1)
    have hc := hH (m - k - 2); have hd := hH (m - k - 1)
    rw [show m + (k + 2) = m + k + 2 by omega, show m + (k + 1) = m + k + 1 by omega,
      show m + k + 2 + 1 = m + k + 3 by omega, show m + k + 1 + 1 = m + k + 2 by omega,
      show m - (k + 2) = m - k - 2 by omega, show m - (k + 1) = m - k - 1 by omega,
      show m - k - 2 + 1 = m - k - 1 by omega, show m - k - 1 + 1 = m - k by omega]
    rw [show m + k + 1 + 2 = m + k + 3 by omega, show m + k + 1 + 1 = m + k + 2 by omega] at hb
    rw [show m - k - 2 + 2 = m - k by omega, show m - k - 2 + 1 = m - k - 1 by omega] at hc
    rw [show m - k - 1 + 2 = m - k + 1 by omega, show m - k - 1 + 1 = m - k by omega] at hd
    rw [show (k + 2).negOnePow = k.negOnePow by
        rw [Int.negOnePow_add, Int.negOnePow_even 2 (by decide), mul_one],
      negOnePow_cast_succ]
    linear_combination (3 * G 0 - G 1) * ha + (2 * G 1 - G 0) * hb -
      ((k.negOnePow : ℤ) : R) * ((2 * G 0 + G 1) * hc - (2 * G 1 - G 0) * hd)
  refine congrFun (eq_of_eq_zero_one h1 h2 (by simp; ring) ?_) n
  have hm2 : H (m + 1) = H m + H (m - 1) := by
    simpa [show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega] using hH (m - 1)
  have hm1 := hH m
  simp only [Int.negOnePow_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    neg_mul, one_mul, sub_add_cancel]
  rw [show m + 1 + 1 = m + 2 by omega]
  linear_combination -(2 * G 1 - G 0) * hm1 - (2 * G 0 + G 1) * hm2

/-- Product formula for `G n * H m` over a characteristic-zero field. -/
theorem mul_eq_fifth {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (n m : ℤ) :
    G n * H m = 1 / 5 * ((3 * G 0 - G 1) * H (m + n) + (2 * G 1 - G 0) * H (m + n + 1) +
      (-1 : K) ^ n * ((2 * G 0 + G 1) * H (m - n) - (2 * G 1 - G 0) * H (m - n + 1))) := by
  have h := hG.five_mul_mul hH n m
  rw [Int.cast_negOnePow K] at h; field_simp; linear_combination h

/-- Swapped division-free product formula `5 * (G m * H n)` in terms of shifted values of `G`. -/
theorem five_mul_mul_swap {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (m n : ℤ) :
    5 * (G m * H n) =
      (3 * H 0 - H 1) * G (m + n) + (2 * H 1 - H 0) * G (m + n + 1) +
        ((n.negOnePow : ℤ) : R) *
          ((2 * H 0 + H 1) * G (m - n) - (2 * H 1 - H 0) * G (m - n + 1)) := by
  rw [mul_comm (G m) (H n)]; exact hH.five_mul_mul hG n m

/-- Swapped product formula for `G m * H n` over a characteristic-zero field. -/
theorem mul_eq_fifth_swap {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (m n : ℤ) :
    G m * H n = 1 / 5 * ((3 * H 0 - H 1) * G (m + n) + (2 * H 1 - H 0) * G (m + n + 1) +
      (-1 : K) ^ n * ((2 * H 0 + H 1) * G (m - n) - (2 * H 1 - H 0) * G (m - n + 1))) := by
  rw [mul_comm (G m) (H n)]; exact hH.mul_eq_fifth hG n m

/-- Division-free square identity for `5 * G n ^ 2`. -/
theorem five_mul_sq {R : Type*} [CommRing R] {G : ℤ → R}
    (hG : IsGenFib G) (n : ℤ) :
    5 * G n ^ 2 = (3 * G 0 - G 1) * G (2 * n) + (2 * G 1 - G 0) * G (2 * n + 1) +
      2 * ((n.negOnePow : ℤ) : R) * (G 0 * G 2 - G 1 ^ 2) := by
  have h := hG.five_mul_mul hG n n
  have hg2 : G 2 = G 1 + G 0 := by simpa using hG 0
  simp only [← sq, ← two_mul n, sub_self, zero_add] at h; rw [h, hg2]; ring

/-- Square identity for `G n ^ 2` over a characteristic-zero field. -/
theorem sq_eq_fifth {K : Type*} [Field K] [CharZero K] {G : ℤ → K}
    (hG : IsGenFib G) (n : ℤ) :
    G n ^ 2 = 1 / 5 * ((3 * G 0 - G 1) * G (2 * n) + (2 * G 1 - G 0) * G (2 * n + 1) +
      2 * (-1 : K) ^ n * (G 0 * G 2 - G 1 ^ 2)) := by
  have h := hG.five_mul_sq n
  rw [Int.cast_negOnePow K] at h; field_simp; linear_combination h

private theorem const_of_add_one_eq {R : Type*} {f : ℤ → R}
    (h : ∀ k : ℤ, f (k + 1) = f k) (a b : ℤ) : f a = f b := by
  have h0 : ∀ t : ℤ, f t = f 0 := by
    intro t; obtain ⟨k, rfl | rfl⟩ := t.eq_nat_or_neg
    · induction k with
      | zero => rfl
      | succ k ih => rw [Nat.cast_add, Nat.cast_one, h, ih]
    · induction k with
      | zero => rfl
      | succ k ih =>
        have hk : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; omega
        rw [← h (-((k + 1 : ℕ) : ℤ)), hk, ih]
  exact (h0 a).trans (h0 b).symm

private theorem wronskian_shift {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (a k : ℤ) :
    ((k.negOnePow : ℤ) : R) * (G (k + 1) * H (k + a) - G k * H (k + a + 1)) =
      G 1 * H a - G 0 * H (a + 1) := by
  let f : ℤ → R := fun t ↦
    ((t.negOnePow : ℤ) : R) * (G (t + 1) * H (t + a) - G t * H (t + a + 1))
  have hstep : ∀ t : ℤ, f (t + 1) = f t := by
    intro t; dsimp only [f]
    have hg := hG t; have hh := hH (t + a)
    rw [show t + 1 + 1 = t + 2 by omega, show t + 1 + a = t + a + 1 by omega,
      show t + a + 1 + 1 = t + a + 2 by omega, negOnePow_cast_succ, hg, hh]
    ring
  simpa only [f, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_mul, zero_add] using
    const_of_add_one_eq hstep k 0

/-- Commutator identity over any commutative ring:
`G n * H m - G m * H n = (-1)^n * (G 0 * H 1 - G 1 * H 0) * F_{m - n}`. -/
theorem mul_sub_mul_comm_ring {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (n m : ℤ) :
    G n * H m - G m * H n =
      ((n.negOnePow : ℤ) : R) * (G 0 * H 1 - G 1 * H 0) * (Int.fib (m - n) : R) := by
  have h1 := ((hH.shift n).const_mul (G n)).sub ((hG.shift n).mul_const (H n))
  have h2 := isGenFib_int_fib.const_mul (((n.negOnePow : ℤ) : R) * (G 0 * H 1 - G 1 * H 0))
  have hw := wronskian_shift hG hH 0 n; simp only [add_zero, zero_add] at hw
  have hw' := congrArg (fun x ↦ ((n.negOnePow : ℤ) : R) * x) hw
  rw [← mul_assoc, negOnePow_cast_sq, one_mul] at hw'
  have heq := congrFun (eq_of_eq_zero_one h1 h2 (by simp) (by
    simp only [Pi.sub_apply, Int.fib_one, Int.cast_one, mul_one]; linear_combination -hw')) (m - n)
  simpa [add_sub_cancel] using heq

/-- Commutator identity over a field:
`G n * H m - G m * H n = (-1)^n * (G 0 * H 1 - G 1 * H 0) * F_{m - n}`. -/
theorem mul_sub_mul_comm {K : Type*} [Field K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (n m : ℤ) :
    G n * H m - G m * H n =
      (-1 : K) ^ n * (G 0 * H 1 - G 1 * H 0) * (Int.fib (m - n) : K) := by
  simpa only [Int.cast_negOnePow K] using hG.mul_sub_mul_comm_ring hH n m

/-- Four-parameter generalized d'Ocagne-type identity over any commutative ring. -/
theorem general_mul_sub_ring {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (n m r p q : ℤ) :
    G (n + r + p) * H (m + r + q) - G (n + r) * H (m + r + p + q) =
      (((n + r).negOnePow : ℤ) : R) * (G p * H (m - n + q) - G 0 * H (m - n + p + q)) := by
  have h1 : IsGenFib (fun k ↦ G (n + r + k) * H (m + r + q) - G (n + r) * H (m + r + k + q)) := by
    have hb : IsGenFib (fun k ↦ G (n + r) * H (m + r + k + q)) := by
      simpa only [add_right_comm] using (hH.shift (m + r + q)).const_mul (G (n + r))
    exact ((hG.shift (n + r)).mul_const (H (m + r + q))).sub hb
  have h2 : IsGenFib (fun k ↦
      (((n + r).negOnePow : ℤ) : R) * (G k * H (m - n + q) - G 0 * H (m - n + k + q))) := by
    have hb : IsGenFib (fun k ↦ G 0 * H (m - n + k + q)) := by
      simpa only [add_right_comm] using (hH.shift (m - n + q)).const_mul (G 0)
    exact ((hG.mul_const (H (m - n + q))).sub hb).const_mul _
  refine congrFun (eq_of_eq_zero_one h1 h2 (by simp) ?_) p
  have hw := wronskian_shift hG hH (m - n + q) (n + r)
  rw [show n + r + (m - n + q) = m + r + q by omega,
    show m + r + q + 1 = m + r + 1 + q by omega,
    show m - n + q + 1 = m - n + 1 + q by omega] at hw
  have hw' := congrArg (fun x ↦ (((n + r).negOnePow : ℤ) : R) * x) hw
  rwa [← mul_assoc, negOnePow_cast_sq, one_mul] at hw'

/-- Four-parameter generalized d'Ocagne-type identity over a field. -/
theorem general_mul_sub {K : Type*} [Field K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (n m r p q : ℤ) :
    G (n + r + p) * H (m + r + q) - G (n + r) * H (m + r + p + q) =
      (-1 : K) ^ (n + r) * (G p * H (m - n + q) - G 0 * H (m - n + p + q)) := by
  simpa only [Int.cast_negOnePow K] using hG.general_mul_sub_ring hH n m r p q

/-- Shift-invariant sum of products identity over any ring:
`G (n - p) * H (m + p) + G (n - p + 1) * H (m + p + 1) = G 0 * H (m + n) + G 1 * H (m + n + 1)`. -/
theorem mul_add_succ_mul_succ {R : Type*} [Ring R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (n m p : ℤ) :
    G (n - p) * H (m + p) + G (n - p + 1) * H (m + p + 1) =
      G 0 * H (m + n) + G 1 * H (m + n + 1) := by
  let f : ℤ → R := fun k ↦ G (m + n - k) * H k + G (m + n - k + 1) * H (k + 1)
  have hconst : ∀ k : ℤ, f (k + 1) = f k := by
    intro k; dsimp only [f]
    have hg := hG.apply_sub_one (m + n - k); have hh := hH k
    rw [show m + n - (k + 1) = m + n - k - 1 by omega,
      show m + n - k - 1 + 1 = m + n - k by omega,
      show k + 1 + 1 = k + 2 by omega, hg, hh]
    noncomm_ring
  simpa only [f, zero_add, show m + n - (m + p) = n - p by omega,
    show m + n - (m + n) = 0 by omega] using const_of_add_one_eq hconst (m + p) (m + n)

/-- Generalized Cassini-type cross-product identity over any commutative ring. -/
theorem cassini_gen_ring {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (n m p : ℤ) :
    G (n + p) * H (m + p) - G (n + p - 1) * H (m + p + 1) =
      (((n + p).negOnePow : ℤ) : R) * (G 0 * H (m - n) - G (-1) * H (m - n + 1)) := by
  have hw := wronskian_shift hG hH (m - n + 1) (n + p - 1)
  rw [show n + p - 1 + 1 = n + p by omega, show n + p - 1 + (m - n + 1) = m + p by omega,
    show m - n + 1 + 1 = m - n + 2 by omega, negOnePow_cast_sub_one] at hw
  have hg : G 1 = G 0 + G (-1) := by
    simpa [show (-1 : ℤ) + 2 = 1 by rfl, show (-1 : ℤ) + 1 = 0 by rfl] using hG (-1)
  have hh := hH (m - n)
  have hneg : (((n + p).negOnePow : ℤ) : R) *
      (G (n + p) * H (m + p) - G (n + p - 1) * H (m + p + 1)) =
      G 0 * H (m - n) - G (-1) * H (m - n + 1) := by
    rw [hg, hh] at hw; linear_combination -hw
  have heq := congrArg (fun x ↦ (((n + p).negOnePow : ℤ) : R) * x) hneg
  rwa [← mul_assoc, negOnePow_cast_sq, one_mul] at heq

/-- Generalized Cassini-type cross-product identity over a field. -/
theorem cassini_gen {K : Type*} [Field K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (n m p : ℤ) :
    G (n + p) * H (m + p) - G (n + p - 1) * H (m + p + 1) =
      (-1 : K) ^ (n + p) * (G 0 * H (m - n) - G (-1) * H (m - n + 1)) := by
  simpa only [Int.cast_negOnePow K] using hG.cassini_gen_ring hH n m p

/-- Generalized Cassini identity over any commutative ring:
`G (n + 1) * G (n - 1) - G n ^ 2 = (-1)^n * (G 1 ^ 2 - G 0 * G 2)`. -/
theorem cassini_ring {R : Type*} [CommRing R] {G : ℤ → R}
    (hG : IsGenFib G) (n : ℤ) :
    G (n + 1) * G (n - 1) - G n ^ 2 = ((n.negOnePow : ℤ) : R) * (G 1 ^ 2 - G 0 * G 2) := by
  have hc := hG.cassini_gen_ring hG n n 0
  simp only [add_zero, sub_self, zero_add] at hc
  have hgm1 : G (-1) = G 1 - G 0 := hG.apply_sub_one 0
  have hg2 : G 2 = G 1 + G 0 := by simpa using hG 0
  rw [hgm1] at hc; rw [hg2]; linear_combination -hc

/-- Generalized Cassini identity over a field:
`G (n + 1) * G (n - 1) - G n ^ 2 = (-1)^n * (G 1 ^ 2 - G 0 * G 2)`. -/
theorem cassini {K : Type*} [Field K] {G : ℤ → K}
    (hG : IsGenFib G) (n : ℤ) :
    G (n + 1) * G (n - 1) - G n ^ 2 = (-1 : K) ^ n * (G 1 ^ 2 - G 0 * G 2) := by
  simpa only [Int.cast_negOnePow K] using hG.cassini_ring n

/-- Division-free adjacent-pair product sum identity over any ring. -/
theorem five_mul_add_succ {R : Type*} [Ring R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (n m : ℤ) :
    5 * (G n * H m + G (n + 1) * H (m + 1)) =
      (3 * G 0 - G 1) * (H (m + n) + H (m + n + 2)) +
        (2 * G 1 - G 0) * (H (m + n + 1) + H (m + n + 3)) := by
  have hpp := hG.mul_add_succ_mul_succ hH n m 0
  simp only [sub_zero, add_zero] at hpp
  have hk0 := hH (m + n); have hk1 := hH (m + n + 1)
  rw [show m + n + 1 + 2 = m + n + 3 by omega,
    show m + n + 1 + 1 = m + n + 2 by omega] at hk1
  rw [hpp, hk1, hk0]; noncomm_ring

/-- Adjacent-pair product sum identity over a characteristic-zero field. -/
theorem mul_add_succ_eq_fifth {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (n m : ℤ) :
    G n * H m + G (n + 1) * H (m + 1) =
      1 / 5 * ((3 * G 0 - G 1) * (H (m + n) + H (m + n + 2)) +
        (2 * G 1 - G 0) * (H (m + n + 1) + H (m + n + 3))) := by
  have h := hG.five_mul_add_succ hH n m; field_simp; linear_combination h

/-- Division-free shifted difference-of-products identity over any commutative ring. -/
theorem five_mul_sub_pred_succ {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (n m : ℤ) :
    5 * (G n * H m - G (n - 1) * H (m + 1)) =
      ((n.negOnePow : ℤ) : R) *
        ((2 * G 0 + G 1) * (H (m - n) + H (m - n + 2)) -
          (2 * G 1 - G 0) * (H (m - n + 1) + H (m - n + 3))) := by
  have hc := hG.cassini_gen_ring hH n m 0
  simp only [add_zero] at hc
  have hgm1 : G (-1) = G 1 - G 0 := hG.apply_sub_one 0
  have hk0 := hH (m - n); have hk1 := hH (m - n + 1)
  rw [show m - n + 1 + 2 = m - n + 3 by omega,
    show m - n + 1 + 1 = m - n + 2 by omega] at hk1
  rw [hc, hgm1, hk1, hk0]; ring

/-- Shifted difference-of-products identity over a characteristic-zero field. -/
theorem mul_sub_pred_succ_eq_fifth {K : Type*} [Field K] [CharZero K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (n m : ℤ) :
    G n * H m - G (n - 1) * H (m + 1) = (-1 : K) ^ n * (1 / 5) *
      ((2 * G 0 + G 1) * (H (m - n) + H (m - n + 2)) -
        (2 * G 1 - G 0) * (H (m - n + 1) + H (m - n + 3))) := by
  have h := hG.five_mul_sub_pred_succ hH n m
  rw [Int.cast_negOnePow K] at h; field_simp; linear_combination h

/-- Five-term centered linear relation `H (n - 2) + 2 * H n + H (n + 2) = 5 * H n`. -/
theorem sub_two_add_two_mul_add_add_two {R : Type*} [Ring R] {H : ℤ → R}
    (hH : IsGenFib H) (n : ℤ) :
    H (n - 2) + 2 * H n + H (n + 2) = 5 * H n := by
  have h0 := hH (n - 2); have h1 := hH (n - 1); have h2 := hH n
  rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at h0
  rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at h1
  have h0' : H (n - 2) = H n - H (n - 1) := eq_sub_of_add_eq' h0.symm
  rw [h2, h0', h1]; noncomm_ring

/-- First equality of the symmetric four-product sum identity over any ring. -/
theorem prod3_left {R : Type*} [Ring R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (n m : ℤ) :
    2 * G n * H m + G (n - 1) * H (m - 1) + G (n + 1) * H (m + 1) =
      3 * G n * H m + G (n - 1) * H (m + 1) + G (n + 1) * H (m - 1) := by
  rw [hG.apply_sub_one n, hH.apply_sub_one m]; noncomm_ring

/-- Main equality of the symmetric four-product sum identity over any ring. -/
theorem prod3_right {R : Type*} [Ring R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (n m : ℤ) :
    2 * G n * H m + G (n - 1) * H (m - 1) + G (n + 1) * H (m + 1) =
      (3 * G 0 - G 1) * H (m + n) + (2 * G 1 - G 0) * H (m + n + 1) := by
  have hA := hG.mul_add_succ_mul_succ hH n m 0
  have hB := hG.mul_add_succ_mul_succ hH (n - 1) (m - 1) 0
  simp only [sub_zero, add_zero] at hA hB
  rw [show n - 1 + 1 = n by omega, show m - 1 + 1 = m by omega,
    show m - 1 + (n - 1) = m + n - 2 by omega,
    show m + n - 2 + 1 = m + n - 1 by omega] at hB
  have h2 := hH (m + n - 2); have h1 := hH (m + n - 1)
  rw [show m + n - 2 + 2 = m + n by omega, show m + n - 2 + 1 = m + n - 1 by omega] at h2
  rw [show m + n - 1 + 2 = m + n + 1 by omega, show m + n - 1 + 1 = m + n by omega] at h1
  have hm1 : H (m + n - 1) = H (m + n + 1) - H (m + n) := eq_sub_of_add_eq' h1.symm
  have hm2 : H (m + n - 2) = 2 * H (m + n) - H (m + n + 1) := by
    rw [eq_sub_of_add_eq' h2.symm, hm1]; noncomm_ring
  calc
    2 * G n * H m + G (n - 1) * H (m - 1) + G (n + 1) * H (m + 1)
        = (G (n - 1) * H (m - 1) + G n * H m) + (G n * H m + G (n + 1) * H (m + 1)) := by
          noncomm_ring
    _ = G 0 * H (m + n - 2) + G 1 * H (m + n - 1) + (G 0 * H (m + n) + G 1 * H (m + n + 1)) := by
          rw [hA, hB]
    _ = (3 * G 0 - G 1) * H (m + n) + (2 * G 1 - G 0) * H (m + n + 1) := by
          rw [hm2, hm1]; noncomm_ring

/-- Alternate middle equality of the symmetric four-product sum identity over any ring. -/
theorem prod3_mid {R : Type*} [Ring R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (n m : ℤ) :
    3 * G n * H m + G (n - 1) * H (m + 1) + G (n + 1) * H (m - 1) =
      (3 * G 0 - G 1) * H (m + n) + (2 * G 1 - G 0) * H (m + n + 1) :=
  (hG.prod3_left hH n m).symm.trans (hG.prod3_right hH n m)

/-- Swapped form of the symmetric four-product sum identity over any commutative ring. -/
theorem prodsec1 {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (m n : ℤ) :
    (3 * H 0 - H 1) * G (m + n) + (2 * H 1 - H 0) * G (m + n + 1) =
      2 * G m * H n + G (m - 1) * H (n - 1) + G (m + 1) * H (n + 1) := by
  have h := (hH.prod3_right hG n m).symm; linear_combination h

/-- First equality of the alternating four-product identity over any ring. -/
theorem prod4_left {R : Type*} [Ring R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (n m : ℤ) :
    3 * G n * H m - G (n - 1) * H (m - 1) - G (n + 1) * H (m + 1) =
      2 * G n * H m - G (n - 1) * H (m + 1) - G (n + 1) * H (m - 1) := by
  have hp := congrArg (fun x ↦ 5 * G n * H m - x) (hG.prod3_left hH n m)
  have hL : 5 * G n * H m - (2 * G n * H m + G (n - 1) * H (m - 1) + G (n + 1) * H (m + 1)) =
      3 * G n * H m - G (n - 1) * H (m - 1) - G (n + 1) * H (m + 1) := by noncomm_ring
  have hR : 5 * G n * H m - (3 * G n * H m + G (n - 1) * H (m + 1) + G (n + 1) * H (m - 1)) =
      2 * G n * H m - G (n - 1) * H (m + 1) - G (n + 1) * H (m - 1) := by noncomm_ring
  rwa [hL, hR] at hp

/-- Main equality of the alternating four-product identity over any commutative ring. -/
theorem prod4_right_ring {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (n m : ℤ) :
    3 * G n * H m - G (n - 1) * H (m - 1) - G (n + 1) * H (m + 1) =
      ((n.negOnePow : ℤ) : R) *
        ((2 * G 0 + G 1) * H (m - n) - (2 * G 1 - G 0) * H (m - n + 1)) := by
  have hprod := hG.five_mul_mul hH n m
  have h3 := hG.prod3_right hH n m
  linear_combination hprod - h3

/-- Main equality of the alternating four-product identity over a field. -/
theorem prod4_right {K : Type*} [Field K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (n m : ℤ) :
    3 * G n * H m - G (n - 1) * H (m - 1) - G (n + 1) * H (m + 1) =
      (-1 : K) ^ n * ((2 * G 0 + G 1) * H (m - n) - (2 * G 1 - G 0) * H (m - n + 1)) := by
  simpa only [Int.cast_negOnePow K] using hG.prod4_right_ring hH n m

/-- Alternate middle equality of the alternating four-product identity over a commutative ring. -/
theorem prod4_mid_ring {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (n m : ℤ) :
    2 * G n * H m - G (n - 1) * H (m + 1) - G (n + 1) * H (m - 1) =
      ((n.negOnePow : ℤ) : R) * ((2 * G 0 + G 1) * H (m - n) - (2 * G 1 - G 0) * H (m - n + 1)) :=
  (hG.prod4_left hH n m).symm.trans (hG.prod4_right_ring hH n m)

/-- Alternate middle equality of the alternating four-product identity over a field. -/
theorem prod4_mid {K : Type*} [Field K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (n m : ℤ) :
    2 * G n * H m - G (n - 1) * H (m + 1) - G (n + 1) * H (m - 1) =
      (-1 : K) ^ n * ((2 * G 0 + G 1) * H (m - n) - (2 * G 1 - G 0) * H (m - n + 1)) := by
  simpa only [Int.cast_negOnePow K] using hG.prod4_mid_ring hH n m

/-- Swapped form of the alternating four-product identity over any commutative ring. -/
theorem prodsec2_ring {R : Type*} [CommRing R] {G H : ℤ → R}
    (hG : IsGenFib G) (hH : IsGenFib H) (m n : ℤ) :
    ((n.negOnePow : ℤ) : R) * ((2 * H 0 + H 1) * G (m - n) - (2 * H 1 - H 0) * G (m - n + 1)) =
      3 * G m * H n - G (m - 1) * H (n - 1) - G (m + 1) * H (n + 1) := by
  have h := (hH.prod4_right_ring hG n m).symm; linear_combination h

/-- Swapped form of the alternating four-product identity over a field. -/
theorem prodsec2 {K : Type*} [Field K] {G H : ℤ → K}
    (hG : IsGenFib G) (hH : IsGenFib H) (m n : ℤ) :
    (-1 : K) ^ n * ((2 * H 0 + H 1) * G (m - n) - (2 * H 1 - H 0) * G (m - n + 1)) =
      3 * G m * H n - G (m - 1) * H (n - 1) - G (m + 1) * H (n + 1) := by
  simpa only [Int.cast_negOnePow K] using hG.prodsec2_ring hH m n

end IsGenFib

/-! ### Section 7: Product-to-Sum Fibonacci and Lucas Summand Identities -/

private theorem int_lucas_mul_fib (a b : ℤ) :
    Int.lucas a * Int.fib b = Int.fib (a + b) - (b.negOnePow : ℤ) * Int.fib (a - b) := by
  have h1 := Int.two_mul_fib_add a b; have h2 := Int.two_mul_fib_sub a b
  rw [← Int.coe_negOnePow ℤ b] at h2; simp only [Int.cast_id] at h2
  have hdiff : 2 * (Int.lucas a * Int.fib b) =
      2 * (Int.fib (a + b) - (b.negOnePow : ℤ) * Int.fib (a - b)) := by linear_combination h2 - h1
  linarith

private theorem int_five_mul_fib_mul_fib (a b : ℤ) :
    5 * (Int.fib a * Int.fib b) = Int.lucas (a + b) - (b.negOnePow : ℤ) * Int.lucas (a - b) := by
  have h1 := Int.two_mul_lucas_add a b; have h2 := Int.two_mul_lucas_sub a b
  rw [← Int.coe_negOnePow ℤ b] at h2; simp only [Int.cast_id] at h2
  have hdiff : 2 * (5 * (Int.fib a * Int.fib b)) =
      2 * (Int.lucas (a + b) - (b.negOnePow : ℤ) * Int.lucas (a - b)) := by
    linear_combination h2 - h1
  linarith

private theorem int_lucas_mul_lucas (a b : ℤ) :
    Int.lucas a * Int.lucas b = Int.lucas (a + b) + (b.negOnePow : ℤ) * Int.lucas (a - b) := by
  have h1 := Int.two_mul_lucas_add a b; have h2 := Int.two_mul_lucas_sub a b
  rw [← Int.coe_negOnePow ℤ b] at h2; simp only [Int.cast_id] at h2
  have hsum : 2 * (Int.lucas a * Int.lucas b) =
      2 * (Int.lucas (a + b) + (b.negOnePow : ℤ) * Int.lucas (a - b)) := by
    linear_combination -(h1 + h2)
  linarith

private theorem negOnePow_cast_eq_of_even_sub {R : Type*} [Ring R] {a b : ℤ}
    (h : Even (a - b)) : ((a.negOnePow : ℤ) : R) = ((b.negOnePow : ℤ) : R) := by
  rw [(Int.negOnePow_eq_iff a b).mpr h]

/-- Cassini's identity for the bilateral integer Lucas sequence over `ℤ`:
`Int.lucas (n + 1) * Int.lucas (n - 1) - Int.lucas n ^ 2 = 5 * (-1 : ℤ) ^ (n + 1).natAbs`. -/
theorem lucas_succ_mul_lucas_pred_sub_lucas_sq (n : ℤ) :
    Int.lucas (n + 1) * Int.lucas (n - 1) - Int.lucas n ^ 2 = 5 * (-1 : ℤ) ^ (n + 1).natAbs := by
  have h := (isGenFib_int_lucas (R := ℤ)).cassini_ring n
  simp only [Int.cast_id, Int.lucas_zero, Int.lucas_one, Int.lucas_two,
    Int.coe_negOnePow ℤ n] at h
  have hneg : (-1 : ℤ) ^ (n + 1).natAbs = -((-1 : ℤ) ^ n.natAbs) := by
    rw [← Int.coe_negOnePow ℤ (n + 1), ← Int.coe_negOnePow ℤ n, Int.negOnePow_succ]; simp
  rw [hneg]; linarith

/-- Cassini's identity for the bilateral Lucas sequence over any field:
`L_{n + 1} * L_{n - 1} - L_n ^ 2 = 5 * (-1) ^ (n + 1)`. -/
theorem lucas_cassini {K : Type*} [Field K] (n : ℤ) :
    (Int.lucas (n + 1) : K) * (Int.lucas (n - 1) : K) - (Int.lucas n : K) ^ 2 =
      5 * (-1 : K) ^ (n + 1) := by
  have h := isGenFib_int_lucas.cassini (K := K) n
  simp only [Int.lucas_zero, Int.cast_ofNat, Int.lucas_one, Int.cast_one, Int.lucas_two] at h
  rw [zpow_add_one₀ (by norm_num)]; linear_combination h

/-- Division-free quadratic Fibonacci product-to-sum identity over commutative rings. -/
theorem five_mul_fib_add_mul_fib_add {R : Type*} [CommRing R] (p q k : ℤ) :
    5 * ((Int.fib (p + k) : R) * (Int.fib (q + k) : R)) =
      (Int.lucas (p + q + 2 * k) : R) -
        (Int.lucas (p - q) : R) * (((q + k).negOnePow : ℤ) : R) := by
  have h := congrArg (Int.cast (R := R)) (int_five_mul_fib_mul_fib (p + k) (q + k))
  push_cast at h
  rw [show p + k + (q + k) = p + q + 2 * k by omega, show p + k - (q + k) = p - q by omega] at h
  rw [h, mul_comm (((q + k).negOnePow : ℤ) : R)]

/-- Quadratic Fibonacci product-to-sum identity over a characteristic-zero field. -/
theorem fib_add_mul_fib_add {K : Type*} [Field K] [CharZero K] (p q k : ℤ) :
    (Int.fib (p + k) : K) * (Int.fib (q + k) : K) =
      1 / 5 * ((Int.lucas (p + q + 2 * k) : K) -
        (Int.lucas (p - q) : K) * (-1 : K) ^ (q + k)) := by
  have h := five_mul_fib_add_mul_fib_add (R := K) p q k
  rw [Int.cast_negOnePow K] at h; field_simp; linear_combination h

/-- Division-free cubic Fibonacci product-to-sum identity over any commutative ring. -/
theorem five_mul_fib_add_mul_fib_add_mul_fib_add {R : Type*} [CommRing R] (p q r k : ℤ) :
    5 * ((Int.fib (p + k) : R) * (Int.fib (q + k) : R) * (Int.fib (r + k) : R)) =
      (Int.fib (p + q + r + 3 * k) : R) -
        (((r + k).negOnePow : ℤ) : R) * (Int.fib (p + q - r + k) : R) -
        (Int.lucas (p - q) : R) * (((q + k).negOnePow : ℤ) : R) * (Int.fib (r + k) : R) := by
  have h2 := five_mul_fib_add_mul_fib_add (R := R) p q k
  have hLF := congrArg (Int.cast (R := R)) (int_lucas_mul_fib (p + q + 2 * k) (r + k))
  push_cast at hLF
  rw [show p + q + 2 * k + (r + k) = p + q + r + 3 * k by omega,
    show p + q + 2 * k - (r + k) = p + q - r + k by omega] at hLF
  linear_combination (Int.fib (r + k) : R) * h2 + hLF

/-- Cubic Fibonacci product-to-sum identity over a characteristic-zero field. -/
theorem fib_add_mul_fib_add_mul_fib_add {K : Type*} [Field K] [CharZero K] (p q r k : ℤ) :
    (Int.fib (p + k) : K) * (Int.fib (q + k) : K) * (Int.fib (r + k) : K) =
      1 / 5 * ((Int.fib (p + q + r + 3 * k) : K) -
        (-1 : K) ^ (r + k) * (Int.fib (p + q - r + k) : K) -
        (Int.lucas (p - q) : K) * (-1 : K) ^ (q + k) * (Int.fib (r + k) : K)) := by
  have h := five_mul_fib_add_mul_fib_add_mul_fib_add (R := K) p q r k
  simp only [Int.cast_negOnePow K] at h; field_simp; linear_combination h

/-- Division-free quartic Fibonacci product-to-sum identity over any commutative ring. -/
theorem twentyfive_mul_fib_add_four_prod {R : Type*} [CommRing R] (p q r s k : ℤ) :
    25 * ((Int.fib (p + k) : R) * (Int.fib (q + k) : R) *
        (Int.fib (r + k) : R) * (Int.fib (s + k) : R)) =
      (Int.lucas (p + q + r + s + 4 * k) : R) -
        (((s + k).negOnePow : ℤ) : R) * (Int.lucas (p + q + r - s + 2 * k) : R) -
        (((r + k).negOnePow : ℤ) : R) * (Int.lucas (p + q - r + s + 2 * k) : R) -
        (Int.lucas (p - q) : R) * (((q + k).negOnePow : ℤ) : R) * (Int.lucas (r + s + 2 * k) : R) +
        (((r + s).negOnePow : ℤ) : R) * (Int.lucas (p + q - r - s) : R) +
        (((q + s).negOnePow : ℤ) : R) * (Int.lucas (p - q) : R) * (Int.lucas (r - s) : R) := by
  have hpq := five_mul_fib_add_mul_fib_add (R := R) p q k
  have hrs := five_mul_fib_add_mul_fib_add (R := R) r s k
  have hL1 := congrArg (Int.cast (R := R)) (int_lucas_mul_lucas (p + q + 2 * k) (r + s + 2 * k))
  have hL2 := congrArg (Int.cast (R := R)) (int_lucas_mul_lucas (p + q + 2 * k) (r - s))
  push_cast at hL1 hL2
  rw [show p + q + 2 * k + (r + s + 2 * k) = p + q + r + s + 4 * k by omega,
    show p + q + 2 * k - (r + s + 2 * k) = p + q - r - s by omega] at hL1
  rw [show p + q + 2 * k + (r - s) = p + q + r - s + 2 * k by omega,
    show p + q + 2 * k - (r - s) = p + q - r + s + 2 * k by omega] at hL2
  have hs1 : (((r + s + 2 * k).negOnePow : ℤ) : R) = (((r + s).negOnePow : ℤ) : R) :=
    negOnePow_cast_eq_of_even_sub ⟨k, by omega⟩
  have hs2 : (((s + k).negOnePow : ℤ) : R) * (((r - s).negOnePow : ℤ) : R) =
      (((r + k).negOnePow : ℤ) : R) := by
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
    exact negOnePow_cast_eq_of_even_sub ⟨0, by omega⟩
  have hs3 : (((q + k).negOnePow : ℤ) : R) * (((s + k).negOnePow : ℤ) : R) =
      (((q + s).negOnePow : ℤ) : R) := by
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
    exact negOnePow_cast_eq_of_even_sub ⟨k, by omega⟩
  have hmul := congrArg₂ (· * ·) hpq hrs
  rw [← hs1, ← hs2, ← hs3]
  linear_combination hmul + hL1 - (((s + k).negOnePow : ℤ) : R) * hL2

/-- Quartic Fibonacci product-to-sum identity over a characteristic-zero field. -/
theorem fib_add_mul_fib_add_mul_fib_add_mul_fib_add {K : Type*} [Field K] [CharZero K]
    (p q r s k : ℤ) :
    (Int.fib (p + k) : K) * (Int.fib (q + k) : K) *
        (Int.fib (r + k) : K) * (Int.fib (s + k) : K) =
      1 / 25 * ((Int.lucas (p + q + r + s + 4 * k) : K) -
        (-1 : K) ^ (s + k) * (Int.lucas (p + q + r - s + 2 * k) : K) -
        (-1 : K) ^ (r + k) * (Int.lucas (p + q - r + s + 2 * k) : K) -
        (Int.lucas (p - q) : K) * (-1 : K) ^ (q + k) * (Int.lucas (r + s + 2 * k) : K) +
        (-1 : K) ^ (r + s) * (Int.lucas (p + q - r - s) : K) +
        (-1 : K) ^ (q + s) * (Int.lucas (p - q) : K) * (Int.lucas (r - s) : K)) := by
  have h := twentyfive_mul_fib_add_four_prod (R := K) p q r s k
  simp only [Int.cast_negOnePow K] at h; field_simp; linear_combination h

/-- Quadratic Lucas product-to-sum identity over any commutative ring. -/
theorem lucas_add_mul_lucas_add_ring {R : Type*} [CommRing R] (p q k : ℤ) :
    (Int.lucas (p + k) : R) * (Int.lucas (q + k) : R) =
      (Int.lucas (p + q + 2 * k) : R) +
        (Int.lucas (p - q) : R) * (((q + k).negOnePow : ℤ) : R) := by
  have h := congrArg (Int.cast (R := R)) (int_lucas_mul_lucas (p + k) (q + k))
  push_cast at h
  rw [show p + k + (q + k) = p + q + 2 * k by omega, show p + k - (q + k) = p - q by omega] at h
  rw [h, mul_comm (((q + k).negOnePow : ℤ) : R)]

/-- Quadratic Lucas product-to-sum identity over a field. -/
theorem lucas_add_mul_lucas_add {K : Type*} [Field K] (p q k : ℤ) :
    (Int.lucas (p + k) : K) * (Int.lucas (q + k) : K) =
      (Int.lucas (p + q + 2 * k) : K) + (Int.lucas (p - q) : K) * (-1 : K) ^ (q + k) := by
  simpa only [Int.cast_negOnePow K] using lucas_add_mul_lucas_add_ring (R := K) p q k

/-- Cubic Lucas product-to-sum identity over any commutative ring. -/
theorem lucas_add_mul_lucas_add_mul_lucas_add_ring {R : Type*} [CommRing R] (p q r k : ℤ) :
    (Int.lucas (p + k) : R) * (Int.lucas (q + k) : R) * (Int.lucas (r + k) : R) =
      (Int.lucas (p + q + r + 3 * k) : R) +
        (((r + k).negOnePow : ℤ) : R) * (Int.lucas (p + q - r + k) : R) +
        (Int.lucas (p - q) : R) * (((q + k).negOnePow : ℤ) : R) * (Int.lucas (r + k) : R) := by
  have h2 := lucas_add_mul_lucas_add_ring (R := R) p q k
  have hLL := congrArg (Int.cast (R := R)) (int_lucas_mul_lucas (p + q + 2 * k) (r + k))
  push_cast at hLL
  rw [show p + q + 2 * k + (r + k) = p + q + r + 3 * k by omega,
    show p + q + 2 * k - (r + k) = p + q - r + k by omega] at hLL
  linear_combination (Int.lucas (r + k) : R) * h2 + hLL

/-- Cubic Lucas product-to-sum identity over a field. -/
theorem lucas_add_mul_lucas_add_mul_lucas_add {K : Type*} [Field K] (p q r k : ℤ) :
    (Int.lucas (p + k) : K) * (Int.lucas (q + k) : K) * (Int.lucas (r + k) : K) =
      (Int.lucas (p + q + r + 3 * k) : K) +
        (-1 : K) ^ (r + k) * (Int.lucas (p + q - r + k) : K) +
        (Int.lucas (p - q) : K) * (-1 : K) ^ (q + k) * (Int.lucas (r + k) : K) := by
  simpa only [Int.cast_negOnePow K] using
    lucas_add_mul_lucas_add_mul_lucas_add_ring (R := K) p q r k

/-- Quartic Lucas product-to-sum identity over any commutative ring. -/
theorem lucas_add_four_prod_ring {R : Type*} [CommRing R] (p q r s k : ℤ) :
    (Int.lucas (p + k) : R) * (Int.lucas (q + k) : R) *
        (Int.lucas (r + k) : R) * (Int.lucas (s + k) : R) =
      (Int.lucas (p + q + r + s + 4 * k) : R) +
        (((s + k).negOnePow : ℤ) : R) * (Int.lucas (p + q + r - s + 2 * k) : R) +
        (((r + k).negOnePow : ℤ) : R) * (Int.lucas (p + q - r + s + 2 * k) : R) +
        (Int.lucas (p - q) : R) * (((q + k).negOnePow : ℤ) : R) * (Int.lucas (r + s + 2 * k) : R) +
        (((r + s).negOnePow : ℤ) : R) * (Int.lucas (p + q - r - s) : R) +
        (((q + s).negOnePow : ℤ) : R) * (Int.lucas (p - q) : R) * (Int.lucas (r - s) : R) := by
  have hpq := lucas_add_mul_lucas_add_ring (R := R) p q k
  have hrs := lucas_add_mul_lucas_add_ring (R := R) r s k
  have hL1 := congrArg (Int.cast (R := R)) (int_lucas_mul_lucas (p + q + 2 * k) (r + s + 2 * k))
  have hL2 := congrArg (Int.cast (R := R)) (int_lucas_mul_lucas (p + q + 2 * k) (r - s))
  push_cast at hL1 hL2
  rw [show p + q + 2 * k + (r + s + 2 * k) = p + q + r + s + 4 * k by omega,
    show p + q + 2 * k - (r + s + 2 * k) = p + q - r - s by omega] at hL1
  rw [show p + q + 2 * k + (r - s) = p + q + r - s + 2 * k by omega,
    show p + q + 2 * k - (r - s) = p + q - r + s + 2 * k by omega] at hL2
  have hs1 : (((r + s + 2 * k).negOnePow : ℤ) : R) = (((r + s).negOnePow : ℤ) : R) :=
    negOnePow_cast_eq_of_even_sub ⟨k, by omega⟩
  have hs2 : (((s + k).negOnePow : ℤ) : R) * (((r - s).negOnePow : ℤ) : R) =
      (((r + k).negOnePow : ℤ) : R) := by
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
    exact negOnePow_cast_eq_of_even_sub ⟨0, by omega⟩
  have hs3 : (((q + k).negOnePow : ℤ) : R) * (((s + k).negOnePow : ℤ) : R) =
      (((q + s).negOnePow : ℤ) : R) := by
    rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
    exact negOnePow_cast_eq_of_even_sub ⟨k, by omega⟩
  have hmul := congrArg₂ (· * ·) hpq hrs
  rw [← hs1, ← hs2, ← hs3]
  linear_combination hmul + hL1 + (((s + k).negOnePow : ℤ) : R) * hL2

/-- Quartic Lucas product-to-sum identity over a field. -/
theorem lucas_add_mul_lucas_add_mul_lucas_add_mul_lucas_add {K : Type*} [Field K]
    (p q r s k : ℤ) :
    (Int.lucas (p + k) : K) * (Int.lucas (q + k) : K) *
        (Int.lucas (r + k) : K) * (Int.lucas (s + k) : K) =
      (Int.lucas (p + q + r + s + 4 * k) : K) +
        (-1 : K) ^ (s + k) * (Int.lucas (p + q + r - s + 2 * k) : K) +
        (-1 : K) ^ (r + k) * (Int.lucas (p + q - r + s + 2 * k) : K) +
        (Int.lucas (p - q) : K) * (-1 : K) ^ (q + k) * (Int.lucas (r + s + 2 * k) : K) +
        (-1 : K) ^ (r + s) * (Int.lucas (p + q - r - s) : K) +
        (-1 : K) ^ (q + s) * (Int.lucas (p - q) : K) * (Int.lucas (r - s) : K) := by
  simpa only [Int.cast_negOnePow K] using lucas_add_four_prod_ring (R := K) p q r s k

/-- Division-free Fibonacci cube reduction `5 * F_k^3 = F_{3k} - 3 * (-1)^k * F_k`. -/
theorem five_mul_fib_pow_three {R : Type*} [CommRing R] (k : ℤ) :
    5 * (Int.fib k : R) ^ 3 =
      (Int.fib (3 * k) : R) - 3 * ((k.negOnePow : ℤ) : R) * (Int.fib k : R) := by
  have h := five_mul_fib_add_mul_fib_add_mul_fib_add (R := R) 0 0 0 k
  simp only [zero_add, sub_zero, Int.lucas_zero, Int.cast_ofNat] at h; linear_combination h

/-- Fibonacci cube reduction `F_k^3 = 1 / 5 * (F_{3k} - 3 * (-1)^k * F_k)`. -/
theorem fib_pow_three {K : Type*} [Field K] [CharZero K] (k : ℤ) :
    (Int.fib k : K) ^ 3 = 1 / 5 * ((Int.fib (3 * k) : K) - 3 * (-1 : K) ^ k * (Int.fib k : K)) := by
  have h := five_mul_fib_pow_three (R := K) k
  rw [Int.cast_negOnePow K] at h; field_simp; linear_combination h

/-- Division-free even-index Fibonacci cube reduction `5 * F_{2k}^3 = F_{6k} - 3 * F_{2k}`. -/
theorem five_mul_fib_two_mul_pow_three {R : Type*} [CommRing R] (k : ℤ) :
    5 * (Int.fib (2 * k) : R) ^ 3 = (Int.fib (6 * k) : R) - 3 * (Int.fib (2 * k) : R) := by
  have h := five_mul_fib_pow_three (R := R) (2 * k)
  rw [Int.negOnePow_two_mul, Units.val_one, Int.cast_one, mul_one,
    show 3 * (2 * k) = 6 * k by omega] at h
  exact h

/-- Even-index Fibonacci cube reduction `F_{2k}^3 = 1 / 5 * (F_{6k} - 3 * F_{2k})`. -/
theorem fib_two_mul_pow_three {K : Type*} [Field K] [CharZero K] (k : ℤ) :
    (Int.fib (2 * k) : K) ^ 3 = 1 / 5 * ((Int.fib (6 * k) : K) - 3 * (Int.fib (2 * k) : K)) := by
  have h := five_mul_fib_two_mul_pow_three (R := K) k; field_simp; linear_combination h

/-- Division-free Fibonacci fourth-power reduction
`25 * F_k^4 = L_{4k} - 4 * (-1)^k * L_{2k} + 6`. -/
theorem twentyfive_mul_fib_pow_four {R : Type*} [CommRing R] (k : ℤ) :
    25 * (Int.fib k : R) ^ 4 =
      (Int.lucas (4 * k) : R) - 4 * ((k.negOnePow : ℤ) : R) * (Int.lucas (2 * k) : R) + 6 := by
  have h := twentyfive_mul_fib_add_four_prod (R := R) 0 0 0 0 k
  simp only [zero_add, add_zero, sub_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one,
    one_mul, Int.lucas_zero, Int.cast_ofNat] at h
  linear_combination h

/-- Fibonacci fourth-power reduction `F_k^4 = 1 / 25 * (L_{4k} - 4 * (-1)^k * L_{2k} + 6)`. -/
theorem fib_pow_four {K : Type*} [Field K] [CharZero K] (k : ℤ) :
    (Int.fib k : K) ^ 4 =
      1 / 25 * ((Int.lucas (4 * k) : K) - 4 * (-1 : K) ^ k * (Int.lucas (2 * k) : K) + 6) := by
  have h := twentyfive_mul_fib_pow_four (R := K) k
  rw [Int.cast_negOnePow K] at h; field_simp; linear_combination h

/-- Lucas cube reduction over any commutative ring: `L_k^3 = L_{3k} + 3 * (-1)^k * L_k`. -/
theorem lucas_pow_three_ring {R : Type*} [CommRing R] (k : ℤ) :
    (Int.lucas k : R) ^ 3 =
      (Int.lucas (3 * k) : R) + 3 * ((k.negOnePow : ℤ) : R) * (Int.lucas k : R) := by
  have h := lucas_add_mul_lucas_add_mul_lucas_add_ring (R := R) 0 0 0 k
  simp only [zero_add, sub_zero, Int.lucas_zero, Int.cast_ofNat] at h; linear_combination h

/-- Lucas cube reduction over a field: `L_k^3 = L_{3k} + 3 * (-1)^k * L_k`. -/
theorem lucas_pow_three {K : Type*} [Field K] (k : ℤ) :
    (Int.lucas k : K) ^ 3 = (Int.lucas (3 * k) : K) + 3 * (-1 : K) ^ k * (Int.lucas k : K) := by
  simpa only [Int.cast_negOnePow K] using lucas_pow_three_ring (R := K) k

/-- Lucas fourth-power reduction over any commutative ring:
`L_k^4 = L_{4k} + 4 * (-1)^k * L_{2k} + 6`. -/
theorem lucas_pow_four_ring {R : Type*} [CommRing R] (k : ℤ) :
    (Int.lucas k : R) ^ 4 =
      (Int.lucas (4 * k) : R) + 4 * ((k.negOnePow : ℤ) : R) * (Int.lucas (2 * k) : R) + 6 := by
  have h := lucas_add_four_prod_ring (R := R) 0 0 0 0 k
  simp only [zero_add, add_zero, sub_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one,
    one_mul, Int.lucas_zero, Int.cast_ofNat] at h
  linear_combination h

/-- Lucas fourth-power reduction over a field:
`L_k^4 = L_{4k} + 4 * (-1)^k * L_{2k} + 6`. -/
theorem lucas_pow_four {K : Type*} [Field K] (k : ℤ) :
    (Int.lucas k : K) ^ 4 =
      (Int.lucas (4 * k) : K) + 4 * (-1 : K) ^ k * (Int.lucas (2 * k) : K) + 6 := by
  simpa only [Int.cast_negOnePow K] using lucas_pow_four_ring (R := K) k

/-! ### Section 9: Simplification Basis-Invariance and Fast Binary Algorithm -/

/-- Basis-invariance theorem for multilinear generalized Fibonacci identities: checking `Int.fib` on
binary tuples `r ∈ {0, 1}^p` implies the identity for all generalized Fibonacci sequences `G_j`
and all integer shifts `q_j`. -/
theorem sum_prod_eq_of_fib_zero_one {R ι κ : Type*} [CommRing R] :
    ∀ {p : ℕ} (s : Finset ι) (t : Finset κ)
      (a : ι → R) (b : κ → R) (c : ι → Fin p → ℤ) (d : κ → Fin p → ℤ),
      (∀ r : Fin p → ℤ, (∀ j, r j = 0 ∨ r j = 1) →
        ∑ k ∈ s, a k * ∏ j : Fin p, (Int.fib (r j + c k j) : R) =
          ∑ k ∈ t, b k * ∏ j : Fin p, (Int.fib (r j + d k j) : R)) →
      ∀ (G : Fin p → ℤ → R), (∀ j, IsGenFib (G j)) → ∀ q : Fin p → ℤ,
        ∑ k ∈ s, a k * ∏ j : Fin p, G j (q j + c k j) =
          ∑ k ∈ t, b k * ∏ j : Fin p, G j (q j + d k j)
  | 0, s, t, a, b, c, d, hfib, _, _, _ => by
    simpa only [Fin.prod_univ_zero, mul_one] using hfib Fin.elim0 (fun j ↦ Fin.elim0 j)
  | p + 1, s, t, a, b, c, d, hfib, G, hG, q => by
    let α : R := G 0 (q 0 + 1) - G 0 (q 0)
    let β : R := G 0 (q 0)
    have hsplit_lhs :
        ∑ k ∈ s, a k * ∏ j : Fin (p + 1), G j (q j + c k j) =
          α * (∑ k ∈ s, (a k * (Int.fib (0 + c k 0) : R)) *
            ∏ j : Fin p, G j.succ (q j.succ + c k j.succ)) +
          β * (∑ k ∈ s, (a k * (Int.fib (1 + c k 0) : R)) *
            ∏ j : Fin p, G j.succ (q j.succ + c k j.succ)) := by
      simp only [Fin.prod_univ_succ, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(hG 0).apply_add_zero_one (q 0) (c k 0)]; ring
    have hsplit_rhs :
        ∑ k ∈ t, b k * ∏ j : Fin (p + 1), G j (q j + d k j) =
          α * (∑ k ∈ t, (b k * (Int.fib (0 + d k 0) : R)) *
            ∏ j : Fin p, G j.succ (q j.succ + d k j.succ)) +
          β * (∑ k ∈ t, (b k * (Int.fib (1 + d k 0) : R)) *
            ∏ j : Fin p, G j.succ (q j.succ + d k j.succ)) := by
      simp only [Fin.prod_univ_succ, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [(hG 0).apply_add_zero_one (q 0) (d k 0)]; ring
    have ih : ∀ r₀ : ℤ, r₀ = 0 ∨ r₀ = 1 →
        ∑ k ∈ s, (a k * (Int.fib (r₀ + c k 0) : R)) *
          ∏ j : Fin p, G j.succ (q j.succ + c k j.succ) =
        ∑ k ∈ t, (b k * (Int.fib (r₀ + d k 0) : R)) *
          ∏ j : Fin p, G j.succ (q j.succ + d k j.succ) := by
      intro r₀ hr₀
      refine sum_prod_eq_of_fib_zero_one s t
        (fun k ↦ a k * (Int.fib (r₀ + c k 0) : R)) (fun k ↦ b k * (Int.fib (r₀ + d k 0) : R))
        (fun k j ↦ c k j.succ) (fun k j ↦ d k j.succ) ?_
        (fun j ↦ G j.succ) (fun j ↦ hG j.succ) (fun j ↦ q j.succ)
      intro r hr
      have hc := hfib (Fin.cons r₀ r) (Fin.cases hr₀ hr)
      simpa only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc] using hc
    rw [hsplit_lhs, hsplit_rhs, ih 0 (Or.inl rfl), ih 1 (Or.inr rfl)]

/-- Finite-window basis-invariance corollary on the box `-2 ≤ r_j ≤ 2`. -/
theorem sum_prod_eq_of_fib_neg_two_le {R ι κ : Type*} [CommRing R] {p : ℕ}
    (s : Finset ι) (t : Finset κ)
    (a : ι → R) (b : κ → R) (c : ι → Fin p → ℤ) (d : κ → Fin p → ℤ)
    (hfib : ∀ r : Fin p → ℤ, (∀ j, -2 ≤ r j ∧ r j ≤ 2) →
      ∑ k ∈ s, a k * ∏ j : Fin p, (Int.fib (r j + c k j) : R) =
        ∑ k ∈ t, b k * ∏ j : Fin p, (Int.fib (r j + d k j) : R))
    (G : Fin p → ℤ → R) (hG : ∀ j, IsGenFib (G j)) (q : Fin p → ℤ) :
    ∑ k ∈ s, a k * ∏ j : Fin p, G j (q j + c k j) =
      ∑ k ∈ t, b k * ∏ j : Fin p, G j (q j + d k j) :=
  sum_prod_eq_of_fib_zero_one s t a b c d
    (fun r hr ↦ hfib r fun j ↦ by rcases hr j with h0 | h1 <;> omega) G hG q

/-- Universal Fibonacci-to-generalized-Fibonacci transfer for multilinear product identities. -/
theorem sum_prod_eq_of_fib_forall {R ι κ : Type*} [CommRing R] {p : ℕ}
    (s : Finset ι) (t : Finset κ)
    (a : ι → R) (b : κ → R) (c : ι → Fin p → ℤ) (d : κ → Fin p → ℤ)
    (hfib : ∀ q : Fin p → ℤ,
      ∑ k ∈ s, a k * ∏ j : Fin p, (Int.fib (q j + c k j) : R) =
        ∑ k ∈ t, b k * ∏ j : Fin p, (Int.fib (q j + d k j) : R))
    (G : Fin p → ℤ → R) (hG : ∀ j, IsGenFib (G j)) (q : Fin p → ℤ) :
    ∑ k ∈ s, a k * ∏ j : Fin p, G j (q j + c k j) =
      ∑ k ∈ t, b k * ∏ j : Fin p, G j (q j + d k j) :=
  sum_prod_eq_of_fib_zero_one s t a b c d (fun r _ ↦ hfib r) G hG q

/-- Division-free Fibonacci unit-step identity: `2 * F_{n + 1} = F_n + L_n`. -/
theorem two_mul_fib_add_one {R : Type*} [Ring R] (n : ℤ) :
    2 * (Int.fib (n + 1) : R) = (Int.fib n : R) + (Int.lucas n : R) := by
  have h := congrArg (Int.cast (R := R)) (Int.two_mul_fib_add_one n)
  push_cast at h; exact h

/-- Fibonacci unit-step identity over a characteristic-zero field:
`F_{n + 1} = 1 / 2 * (F_n + L_n)`. -/
theorem fib_add_one_eq_half {K : Type*} [Field K] [CharZero K] (n : ℤ) :
    (Int.fib (n + 1) : K) = 1 / 2 * ((Int.fib n : K) + (Int.lucas n : K)) := by
  have h := two_mul_fib_add_one (R := K) n; field_simp; linear_combination h

/-- Division-free Lucas unit-step identity: `2 * L_{n + 1} = 5 * F_n + L_n`. -/
theorem two_mul_lucas_add_one {R : Type*} [Ring R] (n : ℤ) :
    2 * (Int.lucas (n + 1) : R) = 5 * (Int.fib n : R) + (Int.lucas n : R) := by
  have h0 := Int.two_mul_fib_add_one n
  have hL := Int.lucas_eq_two_mul_fib_add_one_sub_fib (n + 1)
  rw [show n + 1 + 1 = n + 2 by omega] at hL
  have hF := Int.fib_add_two n
  have hz : 2 * Int.lucas (n + 1) = 5 * Int.fib n + Int.lucas n := by omega
  have hr := congrArg (Int.cast (R := R)) hz
  push_cast at hr; exact hr

/-- Lucas unit-step identity over a characteristic-zero field:
`L_{n + 1} = 1 / 2 * (5 * F_n + L_n)`. -/
theorem lucas_add_one_eq_half {K : Type*} [Field K] [CharZero K] (n : ℤ) :
    (Int.lucas (n + 1) : K) = 1 / 2 * (5 * (Int.fib n : K) + (Int.lucas n : K)) := by
  have h := two_mul_lucas_add_one (R := K) n; field_simp; linear_combination h

/-- Fibonacci index-doubling identity in any ring: `F_{2n} = F_n * L_n`. -/
theorem fib_two_mul_ring {R : Type*} [Ring R] (n : ℤ) :
    (Int.fib (2 * n) : R) = (Int.fib n : R) * (Int.lucas n : R) := by
  have h := congrArg (Int.cast (R := R)) (Int.fib_two_mul_eq_fib_mul_lucas n)
  push_cast at h; exact h

/-- Lucas index-doubling identity in any ring: `L_{2n} = L_n^2 - 2 * (-1)^n`. -/
theorem lucas_two_mul_ring {R : Type*} [Ring R] (n : ℤ) :
    (Int.lucas (2 * n) : R) = (Int.lucas n : R) ^ 2 - 2 * ((n.negOnePow : ℤ) : R) := by
  have h := Int.lucas_two_mul n
  rw [← Int.coe_negOnePow ℤ n] at h
  have hr := congrArg (Int.cast (R := R)) h
  push_cast at hr; exact hr

/-- Lucas index-doubling identity in any division ring: `L_{2n} = L_n^2 - 2 * (-1)^n`. -/
theorem lucas_two_mul {K : Type*} [DivisionRing K] (n : ℤ) :
    (Int.lucas (2 * n) : K) = (Int.lucas n : K) ^ 2 - 2 * (-1 : K) ^ n := by
  simpa only [Int.cast_negOnePow K] using lucas_two_mul_ring (R := K) n

/-- Odd-bit increment step `(f, l) ↦ ((f + l) / 2, (5 * f + l) / 2)` for the fast binary
Fibonacci–Lucas algorithm. -/
def fastFibLucasOddStep (p : ℤ × ℤ) : ℤ × ℤ :=
  ((p.1 + p.2) / 2, (5 * p.1 + p.2) / 2)

/-- Definitional unfolding of `fastFibLucasOddStep`. -/
theorem fastFibLucasOddStep_def (p : ℤ × ℤ) :
    fastFibLucasOddStep p = ((p.1 + p.2) / 2, (5 * p.1 + p.2) / 2) := rfl

/-- Index-doubling step `(f, l) ↦ (f * l, l^2 - 2 * s)` parameterized by parity sign `s ∈ {±1}`. -/
def fastFibLucasDoubleStep (s : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * p.2, p.2 ^ 2 - 2 * s)

/-- Definitional unfolding of `fastFibLucasDoubleStep`. -/
theorem fastFibLucasDoubleStep_def (s : ℤ) (p : ℤ × ℤ) :
    fastFibLucasDoubleStep s p = (p.1 * p.2, p.2 ^ 2 - 2 * s) := rfl

/-- Top-down binary loop over the bits of `n` in decreasing order. -/
def fastFibLucasLoop : List ℕ → ℤ × ℤ → ℤ × ℤ
  | [], p => p
  | [b], p => if b = 1 then fastFibLucasOddStep p else p
  | b :: c :: bs, p =>
    let q := if b = 1 then fastFibLucasOddStep p else p
    let s : ℤ := if b = 1 then -1 else 1
    fastFibLucasLoop (c :: bs) (fastFibLucasDoubleStep s q)

/-- Fast binary Fibonacci–Lucas algorithm starting from `(F_0, L_0) = (0, 2)` and processing the
binary digits of `n` from most significant to least significant. -/
def fastFibLucasPair (n : ℕ) : ℤ × ℤ :=
  fastFibLucasLoop (Nat.digits 2 n).reverse (0, 2)

/-- Definitional unfolding of `fastFibLucasPair`. -/
theorem fastFibLucasPair_def (n : ℕ) :
    fastFibLucasPair n = fastFibLucasLoop (Nat.digits 2 n).reverse (0, 2) := rfl

private theorem fastFibLucasOddStep_fib_lucas (m : ℤ) :
    fastFibLucasOddStep (Int.fib m, Int.lucas m) = (Int.fib (m + 1), Int.lucas (m + 1)) := by
  have hf : Int.fib m + Int.lucas m = Int.fib (m + 1) * 2 := by
    rw [mul_comm]; exact (Int.two_mul_fib_add_one m).symm
  have hz : 5 * Int.fib m + Int.lucas m = Int.lucas (m + 1) * 2 := by
    have hl := two_mul_lucas_add_one (R := ℤ) m; dsimp only [Int.cast_id] at hl; linarith
  simp only [fastFibLucasOddStep_def, hf, hz]
  rw [Int.mul_ediv_cancel _ (by decide), Int.mul_ediv_cancel _ (by decide)]

private theorem fastFibLucasLoop_correct :
    ∀ (L : List ℕ), L ≠ [] → (∀ d ∈ L, d = 0 ∨ d = 1) → ∀ k : ℕ,
      fastFibLucasLoop L (Int.fib ((2 * k : ℕ) : ℤ), Int.lucas ((2 * k : ℕ) : ℤ)) =
        (Int.fib ((L.foldl (fun acc d ↦ 2 * acc + d) k : ℕ) : ℤ),
          Int.lucas ((L.foldl (fun acc d ↦ 2 * acc + d) k : ℕ) : ℤ))
  | [], hne, _, _ => (hne rfl).elim
  | [b], _, hb, k => by
    rcases hb b List.mem_cons_self with rfl | rfl
    · simp [fastFibLucasLoop]
    · simp only [fastFibLucasLoop, ↓reduceIte, List.foldl_cons, List.foldl_nil]
      rw [fastFibLucasOddStep_fib_lucas]; push_cast; rfl
  | b :: c :: bs, _, hb, k => by
    have hb01 := hb b List.mem_cons_self
    have htail : ∀ d ∈ c :: bs, d = 0 ∨ d = 1 := fun d hd ↦ hb d (List.mem_cons_of_mem b hd)
    have hstep :
        (if b = 1 then fastFibLucasOddStep (Int.fib ((2 * k : ℕ) : ℤ), Int.lucas ((2 * k : ℕ) : ℤ))
          else (Int.fib ((2 * k : ℕ) : ℤ), Int.lucas ((2 * k : ℕ) : ℤ))) =
          (Int.fib ((2 * k + b : ℕ) : ℤ), Int.lucas ((2 * k + b : ℕ) : ℤ)) := by
      rcases hb01 with rfl | rfl
      · simp
      · simp only [↓reduceIte]; rw [fastFibLucasOddStep_fib_lucas]; push_cast; rfl
    have hs : ((2 * k + b : ℤ).negOnePow : ℤ) = if b = 1 then -1 else 1 := by
      rcases hb01 with rfl | rfl
      · simp [Int.negOnePow_two_mul]
      · simp [Int.negOnePow_two_mul_add_one]
    have hdbl :
        fastFibLucasDoubleStep (if b = 1 then -1 else 1)
            (Int.fib ((2 * k + b : ℕ) : ℤ), Int.lucas ((2 * k + b : ℕ) : ℤ)) =
          (Int.fib ((2 * (2 * k + b) : ℕ) : ℤ), Int.lucas ((2 * (2 * k + b) : ℕ) : ℤ)) := by
      simp only [fastFibLucasDoubleStep_def, ← hs]
      have hf2 := Int.fib_two_mul_eq_fib_mul_lucas ((2 * k + b : ℕ) : ℤ)
      have hl2 := lucas_two_mul_ring (R := ℤ) ((2 * k + b : ℕ) : ℤ)
      push_cast at hf2 hl2 ⊢; exact Prod.ext hf2.symm hl2.symm
    have ih := fastFibLucasLoop_correct (c :: bs) (List.cons_ne_nil c bs) htail (2 * k + b)
    simpa only [fastFibLucasLoop, hstep, hdbl, List.foldl_cons] using ih

/-- Correctness of the fast binary Fibonacci–Lucas algorithm: for all `n : ℕ`,
`fastFibLucasPair n = (Int.fib n, Int.lucas n)`. -/
theorem fastFibLucasPair_eq (n : ℕ) :
    fastFibLucasPair n = (Int.fib n, Int.lucas n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [fastFibLucasPair, fastFibLucasLoop]
  · have hdig_ne : (Nat.digits 2 n).reverse ≠ [] := by
      intro h; have h0 : Nat.digits 2 n = [] := List.reverse_eq_nil_iff.mp h
      exact hn (by simpa [h0] using (Nat.ofDigits_digits 2 n).symm)
    have hdig01 : ∀ d ∈ (Nat.digits 2 n).reverse, d = 0 ∨ d = 1 := fun d hd ↦
      by have := Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd); omega
    have hfold : (Nat.digits 2 n).reverse.foldl (fun acc d ↦ 2 * acc + d) 0 = n := by
      have hfun : (fun acc d ↦ 2 * acc + d) = flip (fun d acc ↦ d + 2 * acc) := by
        funext acc d; simp [flip]; omega
      rw [hfun, ← List.foldr_reverse, List.reverse_reverse]
      have hof : ∀ L : List ℕ, L.foldr (fun y x ↦ flip (fun d acc ↦ d + 2 * acc) x y) 0 =
          Nat.ofDigits 2 L := by
        intro L; induction L with
        | nil => rfl
        | cons d L ih =>
          rw [List.foldr_cons]
          dsimp only [flip] at ih ⊢
          rw [ih, Nat.ofDigits_cons]
      rw [hof, Nat.ofDigits_digits]
    have hcor := fastFibLucasLoop_correct (Nat.digits 2 n).reverse hdig_ne hdig01 0
    rw [fastFibLucasPair_def]
    simpa only [mul_zero, Nat.cast_zero, Int.fib_zero, Int.lucas_zero, hfold] using hcor

/-- Bilateral fast Fibonacci evaluation over `ℤ`, extending `fastFibLucasPair` to negative
indices via `F_{-n} = (-1)^(n + 1) * F_n`. -/
def fastFib (n : ℤ) : ℤ :=
  if 0 ≤ n then (fastFibLucasPair n.toNat).1
  else (-1 : ℤ) ^ (n.natAbs + 1) * (fastFibLucasPair n.natAbs).1

/-- Definitional unfolding of `fastFib`. -/
theorem fastFib_def (n : ℤ) : fastFib n = if 0 ≤ n then (fastFibLucasPair n.toNat).1
    else (-1 : ℤ) ^ (n.natAbs + 1) * (fastFibLucasPair n.natAbs).1 := rfl

/-- Correctness of `fastFib` on all integers: `fastFib n = Int.fib n`. -/
theorem fastFib_eq (n : ℤ) : fastFib n = Int.fib n := by
  rw [fastFib_def]
  split_ifs with hn
  · rw [fastFibLucasPair_eq]; exact (Int.fib_of_nonneg hn).symm
  · rw [fastFibLucasPair_eq]
    have hneg : n = -(n.natAbs : ℤ) := by omega
    conv_rhs => rw [hneg, Int.fib_neg_natCast]
    rfl

/-- Fast binary computation of any generalized Fibonacci sequence `genFib g₀ g₁ n` over a
field via `(F_{|n|}, L_{|n|})`. -/
def fastGenFib {K : Type*} [Field K] (g₀ g₁ : K) (n : ℤ) : K :=
  let p := fastFibLucasPair n.natAbs
  if 0 ≤ n then 1 / 2 * ((2 * g₁ - g₀) * (p.1 : K) + g₀ * (p.2 : K))
  else (-1 : K) ^ (n.natAbs + 1) * (1 / 2) * ((2 * g₁ - g₀) * (p.1 : K) - g₀ * (p.2 : K))

/-- Definitional unfolding of `fastGenFib`. -/
theorem fastGenFib_def {K : Type*} [Field K] (g₀ g₁ : K) (n : ℤ) :
    fastGenFib g₀ g₁ n = let p := fastFibLucasPair n.natAbs
      if 0 ≤ n then 1 / 2 * ((2 * g₁ - g₀) * (p.1 : K) + g₀ * (p.2 : K))
      else (-1 : K) ^ (n.natAbs + 1) * (1 / 2) * ((2 * g₁ - g₀) * (p.1 : K) - g₀ * (p.2 : K)) := rfl

/-- Correctness of `fastGenFib` for every generalized Fibonacci sequence `G` over a
characteristic-zero field. -/
theorem IsGenFib.fastGenFib_eq {K : Type*} [Field K] [CharZero K] {G : ℤ → K}
    (hG : IsGenFib G) (n : ℤ) : fastGenFib (G 0) (G 1) n = G n := by
  rw [fastGenFib_def, fastFibLucasPair_eq]; dsimp only
  split_ifs with hn
  · have hcast : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn
    rw [hcast, ← hG.eq_half_fib_lucas n]
  · have hcast : -((n.natAbs : ℤ)) = n := by omega
    have hmin := hG.neg_eq_half_fib_lucas (n.natAbs : ℤ)
    rw [hcast] at hmin
    rw [hmin, ← zpow_natCast (-1 : K) (n.natAbs + 1)]; push_cast; rfl

/-- Benchmark confirming `fastFibLucasPair 10 = (55, 123)`. -/
theorem fastFibLucasPair_ten : fastFibLucasPair 10 = (55, 123) := by decide

/-- Benchmark confirming `fastFib (-7) = 13`. -/
theorem fastFib_neg_seven : fastFib (-7) = 13 := by decide

end Papers.arxiv_2106_11838
