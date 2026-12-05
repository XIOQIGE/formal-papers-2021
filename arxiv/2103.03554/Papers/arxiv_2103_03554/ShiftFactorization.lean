module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirali Kadyrov, Nurdaulet Shynarbek,
   Alibek Orynbassar, "On the solutions of second order difference equations with variable
   coefficients", arXiv:2103.03554v2, https://arxiv.org/abs/2103.03554. Original paper
   copyright (c) 2021-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Shift Operator Factorization and Closed-Form Solutions for Second-Order Difference Equations

Formalization of Sections 1, 2, and 3 of S. Kadyrov, N. Shynarbek, and A. Orynbassar, *On the
solutions of second order difference equations with variable coefficients*
(`arXiv:2103.03554v2`, 2024-02-01), establishing existence and uniqueness of solutions to
second-order linear difference equations as well as their shift operator factorization and
closed-form solutions over arbitrary commutative rings and fields (specializing directly to `ℂ`).

## Main declarations

* `Papers.«arxiv-2103.03554».ofNatSeq`, `Papers.«arxiv-2103.03554».shiftOp`,
  `Papers.«arxiv-2103.03554».firstOrderOp`, `Papers.«arxiv-2103.03554».secondOrderOp`:
  forward shift operator $T$ on two-sided sequences $\mathbb{Z} \to R$ and variable-coefficient
  linear difference operators $(T - \alpha)$ and $(T^2 - b T - a)$.
* `Papers.«arxiv-2103.03554».isSecondOrderSol_iff_firstOrderOp_comp`,
  `Papers.«arxiv-2103.03554».isHomogSecondOrderSol_iff_firstOrderOp_comp`:
  shift-operator factorization equivalence (Section 3, Lemma `\label{lem:split}`,
  $(T - c_n)(T - d_n) y_{n-2} = f_n$ and its homogeneous specialization).
* `Papers.«arxiv-2103.03554».exists_firstOrderOp_comp_ne_comm`: concrete non-commutativity
  witness showing $(T - c)(T - d) \ne (T - d)(T - c)$ on $\mathbb{Z} \to \mathbb{C}$.
* `Papers.«arxiv-2103.03554».eq_of_eq_init`, `Papers.«arxiv-2103.03554».secondOrderSol`,
  `Papers.«arxiv-2103.03554».exists_secondOrderSol`,
  `Papers.«arxiv-2103.03554».existsUnique_secondOrderSol`,
  `Papers.«arxiv-2103.03554».existsUnique_secondOrderSol_on`,
  `Papers.«arxiv-2103.03554».existsUnique_secondOrderSol_complex`,
  `Papers.«arxiv-2103.03554».existsUnique_homogSecondOrderSol`:
  existence and uniqueness of solutions to the nonhomogeneous and homogeneous second-order
  difference equations from initial values $y_{-1}$ and $y_0$ (Section 2, Theorem 2.1).
* `Papers.«arxiv-2103.03554».firstOrder_closedForm`,
  `Papers.«arxiv-2103.03554».secondOrder_closedForm`,
  `Papers.«arxiv-2103.03554».secondOrder_closedForm_complex`: closed-form solution for the
  nonhomogeneous equation (Section 1, Theorem 1.1 `\label{thm:main}`).
* `Papers.«arxiv-2103.03554».homog_secondOrder_closedForm`,
  `Papers.«arxiv-2103.03554».homog_secondOrder_closedForm_complex`: repaired closed-form
  solution for the homogeneous equation (Section 1, Theorem 1.2 `\label{thm:mainh}`, correcting
  `∏ j, c i` to `∏ j, c j`).
* `Papers.«arxiv-2103.03554».homog_secondOrder_prod_of_init_ne_zero`,
  `Papers.«arxiv-2103.03554».homog_secondOrder_prod_satisfies`: repaired product-form
  solution for the homogeneous equation when $y_{-1} \ne 0$ and $d_1 = y_0 / y_{-1}$ (Section 1,
  Corollary 1.3 `\label{cor:main}`, restricting to the homogeneous equation).

## Source correspondence

From `interacttfssample.tex` (`arXiv:2103.03554v2`, 2024-02-01):

* Eq. `\eqref{eq:main}` (lines 59–61) & uniqueness remark (line 64):
  `eq_of_eq_init`.
* Theorem 1.1 `\label{thm:main}` (lines 68–78):
  `secondOrder_closedForm`, `secondOrder_closedForm_complex`.
* Theorem 1.2 `\label{thm:mainh}` (lines 91–100):
  `homog_secondOrder_closedForm`, `homog_secondOrder_closedForm_complex`.
* Corollary 1.3 `\label{cor:main}` (lines 106–112):
  `homog_secondOrder_prod_of_init_ne_zero`, `homog_secondOrder_prod_satisfies`.
* Section 2 existence and uniqueness theorem (Theorem 2.1, lines 148–161; proof lines 155–159;
  homogeneous specialization line 161):
  `secondOrderSol`, `exists_secondOrderSol`, `existsUnique_secondOrderSol`,
  `existsUnique_secondOrderSol_on`, `existsUnique_secondOrderSol_complex`,
  `existsUnique_homogSecondOrderSol`.
* Section 3 shift operator, Lemma 3.1 `\label{lem:split}` (lines 222–227), non-commutativity
  remark (line 238), Eq. `\eqref{eqn:w}`, and proof of Theorem 1.1 `\label{thm:main}`
  (lines 213–253):
  `shiftOp`, `firstOrderOp`, `secondOrderOp`, `isSecondOrderSol_iff_firstOrderOp_comp`,
  `isHomogSecondOrderSol_iff_firstOrderOp_comp`, `exists_firstOrderOp_comp_ne_comm`,
  `firstOrder_closedForm`.

## Source notes

See `Papers/arxiv-2103.03554/README.md` (`#formalization-notes`) and
`Papers/arxiv-2103.03554/Errata.lean` for compiling counterexamples to the literal source
statements of Theorem 1.2 `\label{thm:mainh}` and Corollary 1.3 `\label{cor:main}`. Note also the
prose typo at line 238 of `interacttfssample.tex` writing `=` instead of `≠` in the
non-commutativity remark.
-/

public section

namespace Papers.arxiv_2103_03554

open Finset

section CommRing

variable {R : Type*} [CommRing R]

/-! ### Shift and variable-coefficient difference operators -/

/-- Embeds a sequence `ℕ → R` into `ℤ → R` by extending with `0` on negative integers. -/
def ofNatSeq (α : ℕ → R) : ℤ → R
  | Int.ofNat m => α m
  | Int.negSucc _ => 0

/-- Defining formula for `Papers.«arxiv-2103.03554».ofNatSeq`. -/
theorem ofNatSeq_def (α : ℕ → R) (k : ℤ) :
    ofNatSeq α k = match k with
      | Int.ofNat m => α m
      | Int.negSucc _ => 0 := by
  unfold ofNatSeq
  rfl

/-- Evaluation of `ofNatSeq` on a nonnegative integer cast `(n : ℤ)`. -/
@[simp, grind =]
theorem ofNatSeq_natCast (α : ℕ → R) (n : ℕ) : ofNatSeq α (n : ℤ) = α n := by
  rw [ofNatSeq_def]

/-- Evaluation of `ofNatSeq` at `(n : ℤ) + 1`. -/
@[simp, grind =]
theorem ofNatSeq_natCast_add_one (α : ℕ → R) (n : ℕ) :
    ofNatSeq α ((n : ℤ) + 1) = α (n + 1) := by
  rw [ofNatSeq_def, show (n : ℤ) + 1 = Int.ofNat (n + 1) from rfl]

/-- Evaluation of `ofNatSeq` on negative integers `Int.negSucc k`. -/
@[simp, grind =]
theorem ofNatSeq_negSucc (α : ℕ → R) (k : ℕ) : ofNatSeq α (Int.negSucc k) = 0 := by
  rw [ofNatSeq_def]

/-- Forward shift operator `T` acting on `ℤ → R` by `(shiftOp y) k = y (k + 1)`. -/
def shiftOp : (ℤ → R) →ₗ[R] (ℤ → R) where
  toFun y k := y (k + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Defining formula for `Papers.«arxiv-2103.03554».shiftOp`. -/
theorem shiftOp_def (y : ℤ → R) (k : ℤ) : shiftOp y k = y (k + 1) := by
  unfold shiftOp
  rfl

/-- Pointwise evaluation of `shiftOp`. -/
@[simp, grind =]
theorem shiftOp_apply (y : ℤ → R) (k : ℤ) : shiftOp y k = y (k + 1) :=
  shiftOp_def y k

/-- Pointwise evaluation of `shiftOp ∘ₗ shiftOp`. -/
theorem shiftOp_comp_apply (y : ℤ → R) (k : ℤ) :
    (shiftOp ∘ₗ shiftOp) y k = y (k + 2) := by
  simp [add_assoc]

/-- First-order difference factor `(T - α)` sending `y` to `k ↦ y (k + 1) - α (k + 2) * y k`,
so at `k = (n : ℤ) - 2` (`n ≥ 1`) it equals `y (n - 1) - α n * y (n - 2)`. -/
def firstOrderOp (α : ℕ → R) : (ℤ → R) →ₗ[R] (ℤ → R) where
  toFun y k := shiftOp y k - ofNatSeq α (k + 2) * y k
  map_add' u v := by
    ext k
    simp only [map_add, Pi.add_apply, mul_add]
    ring
  map_smul' r u := by
    ext k
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Defining formula for `Papers.«arxiv-2103.03554».firstOrderOp`. -/
theorem firstOrderOp_def (α : ℕ → R) (y : ℤ → R) (k : ℤ) :
    firstOrderOp α y k = y (k + 1) - ofNatSeq α (k + 2) * y k := by
  unfold firstOrderOp
  simp [shiftOp_apply]

/-- Pointwise evaluation of `firstOrderOp α y` at `(n : ℤ) - 2`. -/
@[simp, grind =]
theorem firstOrderOp_apply_sub_two (α : ℕ → R) (y : ℤ → R) (n : ℕ) :
    firstOrderOp α y ((n : ℤ) - 2) = y ((n : ℤ) - 1) - α n * y ((n : ℤ) - 2) := by
  rw [firstOrderOp_def, show (n : ℤ) - 2 + 1 = (n : ℤ) - 1 by ring,
    show (n : ℤ) - 2 + 2 = (n : ℤ) by ring, ofNatSeq_natCast]

/-- Pointwise evaluation of `firstOrderOp α y` at `(n : ℤ) - 1`. -/
@[simp, grind =]
theorem firstOrderOp_apply_sub_one (α : ℕ → R) (y : ℤ → R) (n : ℕ) :
    firstOrderOp α y ((n : ℤ) - 1) = y (n : ℤ) - α (n + 1) * y ((n : ℤ) - 1) := by
  rw [firstOrderOp_def, show (n : ℤ) - 1 + 1 = (n : ℤ) by ring,
    show (n : ℤ) - 1 + 2 = (n : ℤ) + 1 by ring, ofNatSeq_natCast_add_one]

/-- Second-order difference operator `(T^2 - b T - a)` sending `y` to
`k ↦ y (k + 2) - b (k + 2) * y (k + 1) - a (k + 2) * y k`. -/
def secondOrderOp (a b : ℕ → R) : (ℤ → R) →ₗ[R] (ℤ → R) where
  toFun y k :=
    (shiftOp ∘ₗ shiftOp) y k - ofNatSeq b (k + 2) * shiftOp y k - ofNatSeq a (k + 2) * y k
  map_add' u v := by
    ext k
    simp only [map_add, Pi.add_apply, mul_add]
    ring
  map_smul' r u := by
    ext k
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Defining formula for `Papers.«arxiv-2103.03554».secondOrderOp`. -/
theorem secondOrderOp_def (a b : ℕ → R) (y : ℤ → R) (k : ℤ) :
    secondOrderOp a b y k =
      y (k + 2) - ofNatSeq b (k + 2) * y (k + 1) - ofNatSeq a (k + 2) * y k := by
  unfold secondOrderOp
  simp [shiftOp_comp_apply, shiftOp_apply]

/-- Pointwise evaluation of `secondOrderOp a b y` at `(n : ℤ) - 2`. -/
@[simp, grind =]
theorem secondOrderOp_apply_sub_two (a b : ℕ → R) (y : ℤ → R) (n : ℕ) :
    secondOrderOp a b y ((n : ℤ) - 2) =
      y (n : ℤ) - b n * y ((n : ℤ) - 1) - a n * y ((n : ℤ) - 2) := by
  rw [secondOrderOp_def, show (n : ℤ) - 2 + 2 = (n : ℤ) by ring,
    show (n : ℤ) - 2 + 1 = (n : ℤ) - 1 by ring, ofNatSeq_natCast, ofNatSeq_natCast]

/-- Expansion of the composite operator `(firstOrderOp c) ∘ₗ (firstOrderOp d)` at `(n : ℤ) - 2`:
`(T - c_n)(T - d_n) y_{n-2} = y_n - (d_{n+1} + c_n) y_{n-1} + c_n d_n y_{n-2}`. -/
theorem firstOrderOp_comp_apply_sub_two (c d : ℕ → R) (y : ℤ → R) (n : ℕ) :
    (firstOrderOp c ∘ₗ firstOrderOp d) y ((n : ℤ) - 2) =
      y (n : ℤ) - (d (n + 1) + c n) * y ((n : ℤ) - 1) + c n * d n * y ((n : ℤ) - 2) := by
  simp only [LinearMap.comp_apply, firstOrderOp_apply_sub_two, firstOrderOp_apply_sub_one]
  ring

/-- Operator factorization identity at `(n : ℤ) - 2` when `c n + d (n + 1) = b n` and
`c n * d n = -a n`. -/
theorem firstOrderOp_comp_eq_secondOrderOp_at {a b c d : ℕ → R}
    (hcd_add : ∀ n : ℕ, 1 ≤ n → c n + d (n + 1) = b n)
    (hcd_mul : ∀ n : ℕ, 1 ≤ n → c n * d n = -a n)
    (y : ℤ → R) {n : ℕ} (hn : 1 ≤ n) :
    (firstOrderOp c ∘ₗ firstOrderOp d) y ((n : ℤ) - 2) = secondOrderOp a b y ((n : ℤ) - 2) := by
  rw [firstOrderOp_comp_apply_sub_two, secondOrderOp_apply_sub_two,
    add_comm (d (n + 1)) (c n), hcd_add n hn, hcd_mul n hn]
  ring

/-- **Lemma 3.1 (`\label{lem:split}`)** (Section 3, lines 222–227): under
`c_n + d_{n+1} = b_n` and `c_n d_n = -a_n` for `n ≥ 1`, the nonhomogeneous difference equation
`y_n - b_n y_{n-1} - a_n y_{n-2} = f_n` is equivalent to `(T - c_n)(T - d_n) y_{n-2} = f_n` for
all `n ≥ 1`. -/
theorem isSecondOrderSol_iff_firstOrderOp_comp {a b f c d : ℕ → R}
    (hcd_add : ∀ n : ℕ, 1 ≤ n → c n + d (n + 1) = b n)
    (hcd_mul : ∀ n : ℕ, 1 ≤ n → c n * d n = -a n)
    (y : ℤ → R) :
    (∀ n : ℕ, 1 ≤ n → y (n : ℤ) - b n * y ((n : ℤ) - 1) - a n * y ((n : ℤ) - 2) = f n) ↔
      (∀ n : ℕ, 1 ≤ n → (firstOrderOp c ∘ₗ firstOrderOp d) y ((n : ℤ) - 2) = f n) := by
  constructor <;> intro h n hn
  · rw [firstOrderOp_comp_eq_secondOrderOp_at hcd_add hcd_mul y hn, secondOrderOp_apply_sub_two]
    exact h n hn
  · rw [← secondOrderOp_apply_sub_two, ← firstOrderOp_comp_eq_secondOrderOp_at hcd_add hcd_mul y hn]
    exact h n hn

/-- Homogeneous specialization of Lemma 3.1 (`\label{lem:split}`):
`y_n - b_n y_{n-1} - a_n y_{n-2} = 0` is equivalent to `(T - c_n)(T - d_n) y_{n-2} = 0` for all
`n ≥ 1`. -/
theorem isHomogSecondOrderSol_iff_firstOrderOp_comp {a b c d : ℕ → R}
    (hcd_add : ∀ n : ℕ, 1 ≤ n → c n + d (n + 1) = b n)
    (hcd_mul : ∀ n : ℕ, 1 ≤ n → c n * d n = -a n)
    (y : ℤ → R) :
    (∀ n : ℕ, 1 ≤ n → y (n : ℤ) - b n * y ((n : ℤ) - 1) - a n * y ((n : ℤ) - 2) = 0) ↔
      (∀ n : ℕ, 1 ≤ n → (firstOrderOp c ∘ₗ firstOrderOp d) y ((n : ℤ) - 2) = 0) :=
  isSecondOrderSol_iff_firstOrderOp_comp (f := 0) hcd_add hcd_mul y

/-! ### Uniqueness and closed-form solutions -/

/-- Two solutions of the same second-order linear difference equation
`y_n - b_n y_{n-1} - a_n y_{n-2} = f_n` with identical initial values `y_{-1}` and `y_0` coincide
for all `n ≥ 0` (and hence for all `n ≥ -1`). -/
theorem eq_of_eq_init {a b f : ℕ → R} {y₁ y₂ : ℤ → R}
    (hy₁ : ∀ n : ℕ, 1 ≤ n → y₁ (n : ℤ) - b n * y₁ ((n : ℤ) - 1) - a n * y₁ ((n : ℤ) - 2) = f n)
    (hy₂ : ∀ n : ℕ, 1 ≤ n → y₂ (n : ℤ) - b n * y₂ ((n : ℤ) - 1) - a n * y₂ ((n : ℤ) - 2) = f n)
    (hneg1 : y₁ (-1) = y₂ (-1)) (h0 : y₁ 0 = y₂ 0) :
    ∀ n : ℕ, y₁ (n : ℤ) = y₂ (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · exact h0
    · have h1 := hy₁ 1 le_rfl
      have h2 := hy₂ 1 le_rfl
      simp only [Nat.cast_one, sub_self] at h1 h2
      have hsub1 : (1 : ℤ) - 2 = -1 := by norm_num
      rw [hsub1] at h1 h2
      linear_combination h1 - h2 + b 1 * h0 + a 1 * hneg1
    · have h1 := hy₁ (k + 2) (by omega)
      have h2 := hy₂ (k + 2) (by omega)
      have hsub1 : ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      have hsub2 : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by push_cast; ring
      rw [hsub1, hsub2] at h1 h2
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      linear_combination h1 - h2 + b (k + 2) * ih1 + a (k + 2) * ih0

private def secondOrderSolNat (a b f : ℕ → R) (yNeg1 y0 : R) : ℕ → R
  | 0 => y0
  | 1 => f 1 + b 1 * y0 + a 1 * yNeg1
  | k + 2 =>
    f (k + 2) + b (k + 2) * secondOrderSolNat a b f yNeg1 y0 (k + 1) +
      a (k + 2) * secondOrderSolNat a b f yNeg1 y0 k

/-- Explicit recursive solution `y : ℤ → R` to `y_n - b_n y_{n-1} - a_n y_{n-2} = f_n` (`n ≥ 1`)
with initial values `y_{-1} = yNeg1`, `y_0 = y0`, extended by `0` for `k < -1`. -/
def secondOrderSol (a b f : ℕ → R) (yNeg1 y0 : R) : ℤ → R
  | Int.ofNat n => secondOrderSolNat a b f yNeg1 y0 n
  | Int.negSucc 0 => yNeg1
  | Int.negSucc (_ + 1) => 0

/-- Initial value at `-1` of `Papers.«arxiv-2103.03554».secondOrderSol`. -/
@[simp, grind =]
theorem secondOrderSol_neg_one (a b f : ℕ → R) (yNeg1 y0 : R) :
    secondOrderSol a b f yNeg1 y0 (-1) = yNeg1 := by
  rw [show (-1 : ℤ) = Int.negSucc 0 from rfl]
  rfl

/-- Initial value at `0` of `Papers.«arxiv-2103.03554».secondOrderSol`. -/
@[simp, grind =]
theorem secondOrderSol_zero (a b f : ℕ → R) (yNeg1 y0 : R) :
    secondOrderSol a b f yNeg1 y0 0 = y0 := by
  unfold secondOrderSol secondOrderSolNat
  rfl

/-- Value at `1` of `Papers.«arxiv-2103.03554».secondOrderSol`. -/
@[simp, grind =]
theorem secondOrderSol_one (a b f : ℕ → R) (yNeg1 y0 : R) :
    secondOrderSol a b f yNeg1 y0 1 = f 1 + b 1 * y0 + a 1 * yNeg1 := by
  unfold secondOrderSol secondOrderSolNat
  rfl

/-- Recursive step at `(k : ℤ) + 2` of `Papers.«arxiv-2103.03554».secondOrderSol`. -/
@[simp, grind =]
theorem secondOrderSol_natCast_add_two (a b f : ℕ → R) (yNeg1 y0 : R) (k : ℕ) :
    secondOrderSol a b f yNeg1 y0 ((k : ℤ) + 2) =
      f (k + 2) + b (k + 2) * secondOrderSol a b f yNeg1 y0 ((k : ℤ) + 1) +
        a (k + 2) * secondOrderSol a b f yNeg1 y0 (k : ℤ) := by
  have h2 : (k : ℤ) + 2 = Int.ofNat (k + 2) := by
    rw [Int.ofNat_eq_natCast]
    push_cast
    ring
  have h1 : (k : ℤ) + 1 = Int.ofNat (k + 1) := by
    rw [Int.ofNat_eq_natCast]
    push_cast
    ring
  have h0 : (k : ℤ) = Int.ofNat k := rfl
  rw [h2, h1, h0]
  change secondOrderSolNat a b f yNeg1 y0 (k + 2) =
    f (k + 2) + b (k + 2) * secondOrderSolNat a b f yNeg1 y0 (k + 1) +
      a (k + 2) * secondOrderSolNat a b f yNeg1 y0 k
  rw [secondOrderSolNat]

/-- Values at `Int.negSucc (k + 1)` of `Papers.«arxiv-2103.03554».secondOrderSol`. -/
@[simp, grind =]
theorem secondOrderSol_negSucc_succ (a b f : ℕ → R) (yNeg1 y0 : R) (k : ℕ) :
    secondOrderSol a b f yNeg1 y0 (Int.negSucc (k + 1)) = 0 := by
  unfold secondOrderSol
  rfl

/-- `secondOrderSol` vanishes for all integers `k < -1`. -/
theorem secondOrderSol_eq_zero_of_lt (a b f : ℕ → R) (yNeg1 y0 : R) {k : ℤ} (hk : k < -1) :
    secondOrderSol a b f yNeg1 y0 k = 0 := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast] at hk
    omega
  | negSucc m =>
    cases m with
    | zero =>
      rw [Int.negSucc_eq] at hk
      omega
    | succ j => exact secondOrderSol_negSucc_succ a b f yNeg1 y0 j

/-- `secondOrderSol` satisfies the second-order difference equation
`y_n - b_n y_{n-1} - a_n y_{n-2} = f_n` for every `n ≥ 1`. -/
theorem secondOrderSol_recurrence (a b f : ℕ → R) (yNeg1 y0 : R) {n : ℕ} (hn : 1 ≤ n) :
    secondOrderSol a b f yNeg1 y0 (n : ℤ) -
        b n * secondOrderSol a b f yNeg1 y0 ((n : ℤ) - 1) -
        a n * secondOrderSol a b f yNeg1 y0 ((n : ℤ) - 2) = f n := by
  rcases n with _ | _ | k
  · omega
  · have h1 : ((1 : ℕ) : ℤ) - 1 = 0 := by norm_num
    have h2 : ((1 : ℕ) : ℤ) - 2 = -1 := by norm_num
    rw [h1, h2, Nat.cast_one, secondOrderSol_one, secondOrderSol_zero, secondOrderSol_neg_one]
    ring
  · have h1 : ((k + 2 : ℕ) : ℤ) - 1 = (k : ℤ) + 1 := by push_cast; ring
    have h2 : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by push_cast; ring
    have h0 : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
    rw [h1, h2, h0, secondOrderSol_natCast_add_two]
    ring

/-- Existence part of **Theorem 2.1** (Section 2, lines 148–159): for any sequences
`a, b, f : ℕ → R` and initial values `yNeg1, y0`, there exists a sequence `y : ℤ → R` satisfying
`y (-1) = yNeg1`, `y 0 = y0`, the difference equation for all `n ≥ 1`, and `y k = 0` for
`k < -1`. -/
theorem exists_secondOrderSol (a b f : ℕ → R) (yNeg1 y0 : R) :
    ∃ y : ℤ → R,
      y (-1) = yNeg1 ∧
      y 0 = y0 ∧
      (∀ n : ℕ, 1 ≤ n → y (n : ℤ) - b n * y ((n : ℤ) - 1) - a n * y ((n : ℤ) - 2) = f n) ∧
      (∀ k : ℤ, k < -1 → y k = 0) :=
  ⟨secondOrderSol a b f yNeg1 y0,
    secondOrderSol_neg_one a b f yNeg1 y0,
    secondOrderSol_zero a b f yNeg1 y0,
    fun _ hn ↦ secondOrderSol_recurrence a b f yNeg1 y0 hn,
    fun _ hk ↦ secondOrderSol_eq_zero_of_lt a b f yNeg1 y0 hk⟩

/-- **Theorem 2.1** (Section 2, lines 148–159): existence and uniqueness of a solution `y : ℤ → R`
(normalized by `y k = 0` for `k < -1`) to `y_n - b_n y_{n-1} - a_n y_{n-2} = f_n` (`n ≥ 1`)
with prescribed initial values `y_{-1} = yNeg1` and `y_0 = y0`. -/
theorem existsUnique_secondOrderSol (a b f : ℕ → R) (yNeg1 y0 : R) :
    ∃! y : ℤ → R,
      y (-1) = yNeg1 ∧
      y 0 = y0 ∧
      (∀ n : ℕ, 1 ≤ n → y (n : ℤ) - b n * y ((n : ℤ) - 1) - a n * y ((n : ℤ) - 2) = f n) ∧
      (∀ k : ℤ, k < -1 → y k = 0) := by
  refine ⟨secondOrderSol a b f yNeg1 y0,
    ⟨secondOrderSol_neg_one a b f yNeg1 y0,
      secondOrderSol_zero a b f yNeg1 y0,
      fun _ hn ↦ secondOrderSol_recurrence a b f yNeg1 y0 hn,
      fun _ hk ↦ secondOrderSol_eq_zero_of_lt a b f yNeg1 y0 hk⟩,
    ?_⟩
  intro y ⟨hy_neg1, hy_0, hy_rec, hy_lt⟩
  funext k
  cases k with
  | ofNat n =>
    change y (n : ℤ) = secondOrderSol a b f yNeg1 y0 (n : ℤ)
    exact eq_of_eq_init hy_rec (fun _ hm ↦ secondOrderSol_recurrence a b f yNeg1 y0 hm)
      (hy_neg1.trans (secondOrderSol_neg_one a b f yNeg1 y0).symm)
      (hy_0.trans (secondOrderSol_zero a b f yNeg1 y0).symm) n
  | negSucc m =>
    cases m with
    | zero =>
      change y (-1) = secondOrderSol a b f yNeg1 y0 (-1)
      rw [hy_neg1, secondOrderSol_neg_one]
    | succ j =>
      have hlt : Int.negSucc (j + 1) < -1 := by
        rw [Int.negSucc_eq]
        omega
      rw [hy_lt _ hlt, secondOrderSol_eq_zero_of_lt a b f yNeg1 y0 hlt]

/-- **Theorem 2.1** (Section 2, lines 148–159), restricted to `k ≥ -1`: there exists a solution
`y : ℤ → R` satisfying the initial values and difference equation, and any other solution `y'` with
the same initial values agrees with `y` for all `k ≥ -1`. -/
theorem existsUnique_secondOrderSol_on (a b f : ℕ → R) (yNeg1 y0 : R) :
    ∃ y : ℤ → R,
      (y (-1) = yNeg1 ∧ y 0 = y0 ∧
        ∀ n : ℕ, 1 ≤ n → y (n : ℤ) - b n * y ((n : ℤ) - 1) - a n * y ((n : ℤ) - 2) = f n) ∧
      ∀ y' : ℤ → R,
        (y' (-1) = yNeg1 ∧ y' 0 = y0 ∧
          ∀ n : ℕ, 1 ≤ n → y' (n : ℤ) - b n * y' ((n : ℤ) - 1) - a n * y' ((n : ℤ) - 2) = f n) →
        ∀ k : ℤ, -1 ≤ k → y' k = y k := by
  refine ⟨secondOrderSol a b f yNeg1 y0,
    ⟨secondOrderSol_neg_one a b f yNeg1 y0,
      secondOrderSol_zero a b f yNeg1 y0,
      fun _ hn ↦ secondOrderSol_recurrence a b f yNeg1 y0 hn⟩,
    ?_⟩
  intro y' ⟨hy'_neg1, hy'_0, hy'_rec⟩ k hk
  cases k with
  | ofNat n =>
    change y' (n : ℤ) = secondOrderSol a b f yNeg1 y0 (n : ℤ)
    exact eq_of_eq_init hy'_rec (fun _ hm ↦ secondOrderSol_recurrence a b f yNeg1 y0 hm)
      (hy'_neg1.trans (secondOrderSol_neg_one a b f yNeg1 y0).symm)
      (hy'_0.trans (secondOrderSol_zero a b f yNeg1 y0).symm) n
  | negSucc m =>
    rw [Int.negSucc_eq] at hk
    have hm : m = 0 := by omega
    subst hm
    change y' (-1) = secondOrderSol a b f yNeg1 y0 (-1)
    rw [hy'_neg1, secondOrderSol_neg_one]

/-- Complex specialization of Theorem 2.1 (Section 2, lines 148–159). -/
theorem existsUnique_secondOrderSol_complex (a b f : ℕ → ℂ) (yNeg1 y0 : ℂ) :
    ∃! y : ℤ → ℂ,
      y (-1) = yNeg1 ∧
      y 0 = y0 ∧
      (∀ n : ℕ, 1 ≤ n → y (n : ℤ) - b n * y ((n : ℤ) - 1) - a n * y ((n : ℤ) - 2) = f n) ∧
      (∀ k : ℤ, k < -1 → y k = 0) :=
  existsUnique_secondOrderSol a b f yNeg1 y0

/-- Homogeneous specialization of Theorem 2.1 (Section 2, line 161): existence and uniqueness for
`y_n - b_n y_{n-1} - a_n y_{n-2} = 0` (`n ≥ 1`) with initial values `y_{-1}` and `y_0`. -/
theorem existsUnique_homogSecondOrderSol (a b : ℕ → R) (yNeg1 y0 : R) :
    ∃! y : ℤ → R,
      y (-1) = yNeg1 ∧
      y 0 = y0 ∧
      (∀ n : ℕ, 1 ≤ n → y (n : ℤ) - b n * y ((n : ℤ) - 1) - a n * y ((n : ℤ) - 2) = 0) ∧
      (∀ k : ℤ, k < -1 → y k = 0) :=
  existsUnique_secondOrderSol a b 0 yNeg1 y0

/-- Closed-form iteration of a first-order variable-coefficient difference equation
`u_{n-1} = g_n + α_n u_{n-2}` (`n ≥ 1`):
`u_{m-1} = ∑ i ∈ Icc 1 m, g_i ∏ j ∈ Icc (i+1) m, α_j + u_{-1} ∏ j ∈ Icc 1 m, α_j`. -/
theorem firstOrder_closedForm {g α : ℕ → R} {u : ℤ → R}
    (hu : ∀ n : ℕ, 1 ≤ n → u ((n : ℤ) - 1) = g n + α n * u ((n : ℤ) - 2))
    (m : ℕ) :
    u ((m : ℤ) - 1) =
      ∑ i ∈ Finset.Icc 1 m, g i * (∏ j ∈ Finset.Icc (i + 1) m, α j) +
        u (-1) * (∏ j ∈ Finset.Icc 1 m, α j) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hstep := hu (m + 1) (Nat.succ_pos m)
    have hcast2 : ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 := by push_cast; ring
    rw [hcast2] at hstep
    rw [hstep, ih]
    have hsum :
        ∑ i ∈ Finset.Icc 1 (m + 1), g i * (∏ j ∈ Finset.Icc (i + 1) (m + 1), α j) =
          g (m + 1) +
            ∑ i ∈ Finset.Icc 1 m, α (m + 1) * (g i * (∏ j ∈ Finset.Icc (i + 1) m, α j)) := by
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.Icc_eq_empty (by omega), Finset.prod_empty,
        mul_one]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hIcc2 : Finset.Icc (i + 1) (m + 1) = insert (m + 1) (Finset.Icc (i + 1) m) := by
        ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc2, Finset.prod_insert (by simp)]
      ring
    have hprod : ∏ j ∈ Finset.Icc 1 (m + 1), α j = α (m + 1) * ∏ j ∈ Finset.Icc 1 m, α j := by
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
    rw [hsum, hprod, ← Finset.mul_sum]
    ring

/-- **Theorem 1.1 (`\label{thm:main}`)** over any commutative ring `R` (for all `n : ℕ`,
generalizing `n ≥ 1`): if `(c_n)` and `(d_n)` satisfy `c_n + d_{n+1} = b_n` and `c_n d_n = -a_n`
for all `n ≥ 1`, then any solution `y` to `y_n - b_n y_{n-1} - a_n y_{n-2} = f_n` (`n ≥ 1`)
satisfies
`y_n = ∑_{i=1}^{n+1} (∑_{j=1}^{i-1} f_j ∏_{k=j+1}^{i-1} c_k +`
`(y_0 - d_1 y_{-1}) ∏_{k=1}^{i-1} c_k) ∏_{j=i+1}^{n+1} d_j + y_{-1} ∏_{j=1}^{n+1} d_j`. -/
theorem secondOrder_closedForm {a b f c d : ℕ → R} {y : ℤ → R}
    (hcd_add : ∀ n : ℕ, 1 ≤ n → c n + d (n + 1) = b n)
    (hcd_mul : ∀ n : ℕ, 1 ≤ n → c n * d n = -a n)
    (hy : ∀ n : ℕ, 1 ≤ n → y (n : ℤ) - b n * y ((n : ℤ) - 1) - a n * y ((n : ℤ) - 2) = f n)
    (n : ℕ) :
    y (n : ℤ) =
      ∑ i ∈ Finset.Icc 1 (n + 1),
        (∑ j ∈ Finset.Icc 1 (i - 1), f j * (∏ k ∈ Finset.Icc (j + 1) (i - 1), c k) +
          (y 0 - d 1 * y (-1)) * (∏ k ∈ Finset.Icc 1 (i - 1), c k)) *
          (∏ j ∈ Finset.Icc (i + 1) (n + 1), d j) +
        y (-1) * (∏ j ∈ Finset.Icc 1 (n + 1), d j) := by
  let w : ℤ → R := firstOrderOp d y
  have hw_neg1 : w (-1) = y 0 - d 1 * y (-1) := by
    have h := firstOrderOp_apply_sub_two d y 1
    simpa [w] using h
  have hw_rec : ∀ m : ℕ, 1 ≤ m → w ((m : ℤ) - 1) = f m + c m * w ((m : ℤ) - 2) := by
    intro m hm
    have hsplit := (isSecondOrderSol_iff_firstOrderOp_comp hcd_add hcd_mul y).mp hy m hm
    have hcomp : (firstOrderOp c ∘ₗ firstOrderOp d) y ((m : ℤ) - 2) =
        w ((m : ℤ) - 1) - c m * w ((m : ℤ) - 2) := by
      simp [w, LinearMap.comp_apply]
    rw [hcomp] at hsplit
    linear_combination hsplit
  have hw_closed : ∀ m : ℕ,
      w ((m : ℤ) - 1) =
        ∑ j ∈ Finset.Icc 1 m, f j * (∏ k ∈ Finset.Icc (j + 1) m, c k) +
          (y 0 - d 1 * y (-1)) * (∏ k ∈ Finset.Icc 1 m, c k) := by
    intro m
    rw [← hw_neg1]
    exact firstOrder_closedForm hw_rec m
  have hy_rec :
      ∀ m : ℕ, 1 ≤ m → y ((m : ℤ) - 1) = w ((m : ℤ) - 2) + d m * y ((m : ℤ) - 2) := by
    intro m _
    have hw := firstOrderOp_apply_sub_two d y m
    change w ((m : ℤ) - 2) = y ((m : ℤ) - 1) - d m * y ((m : ℤ) - 2) at hw
    linear_combination -hw
  have hy_closed := firstOrder_closedForm hy_rec (n + 1)
  have hcast : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
  rw [hcast] at hy_closed
  rw [hy_closed]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hi_eq : (i : ℤ) - 2 = (((i - 1 : ℕ) : ℤ) - 1) := by
    have : 1 ≤ i := hi.1
    omega
  rw [hi_eq, hw_closed (i - 1)]

/-- Complex specialization of Theorem 1.1 (`\label{thm:main}`). -/
theorem secondOrder_closedForm_complex {a b f c d : ℕ → ℂ} {y : ℤ → ℂ}
    (hcd_add : ∀ n : ℕ, 1 ≤ n → c n + d (n + 1) = b n)
    (hcd_mul : ∀ n : ℕ, 1 ≤ n → c n * d n = -a n)
    (hy : ∀ n : ℕ, 1 ≤ n → y (n : ℤ) - b n * y ((n : ℤ) - 1) - a n * y ((n : ℤ) - 2) = f n)
    (n : ℕ) :
    y (n : ℤ) =
      ∑ i ∈ Finset.Icc 1 (n + 1),
        (∑ j ∈ Finset.Icc 1 (i - 1), f j * (∏ k ∈ Finset.Icc (j + 1) (i - 1), c k) +
          (y 0 - d 1 * y (-1)) * (∏ k ∈ Finset.Icc 1 (i - 1), c k)) *
          (∏ j ∈ Finset.Icc (i + 1) (n + 1), d j) +
        y (-1) * (∏ j ∈ Finset.Icc 1 (n + 1), d j) :=
  secondOrder_closedForm hcd_add hcd_mul hy n

/-- **Theorem 1.2 (`\label{thm:mainh}`, repaired product index `c j`)** over a commutative ring
`R` (for all `n : ℕ`, generalizing `n ≥ 1`): for `f = 0`, any solution `y` to
`y_n - b_n y_{n-1} - a_n y_{n-2} = 0` (`n ≥ 1`) satisfies
`y_n = (y_0 - d_1 y_{-1}) ∑_i (∏_{j=1}^{i-1} c_j)(∏_{j=i+1}^{n+1} d_j) + y_{-1} ∏ d_j`. -/
theorem homog_secondOrder_closedForm {a b c d : ℕ → R} {y : ℤ → R}
    (hcd_add : ∀ n : ℕ, 1 ≤ n → c n + d (n + 1) = b n)
    (hcd_mul : ∀ n : ℕ, 1 ≤ n → c n * d n = -a n)
    (hy : ∀ n : ℕ, 1 ≤ n → y (n : ℤ) - b n * y ((n : ℤ) - 1) - a n * y ((n : ℤ) - 2) = 0)
    (n : ℕ) :
    y (n : ℤ) =
      (y 0 - d 1 * y (-1)) *
        ∑ i ∈ Finset.Icc 1 (n + 1),
          (∏ j ∈ Finset.Icc 1 (i - 1), c j) * (∏ j ∈ Finset.Icc (i + 1) (n + 1), d j) +
        y (-1) * (∏ j ∈ Finset.Icc 1 (n + 1), d j) := by
  have h := secondOrder_closedForm (f := 0) hcd_add hcd_mul hy n
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at h
  rw [h, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Complex specialization of repaired Theorem 1.2 (`\label{thm:mainh}`). -/
theorem homog_secondOrder_closedForm_complex {a b c d : ℕ → ℂ} {y : ℤ → ℂ}
    (hcd_add : ∀ n : ℕ, 1 ≤ n → c n + d (n + 1) = b n)
    (hcd_mul : ∀ n : ℕ, 1 ≤ n → c n * d n = -a n)
    (hy : ∀ n : ℕ, 1 ≤ n → y (n : ℤ) - b n * y ((n : ℤ) - 1) - a n * y ((n : ℤ) - 2) = 0)
    (n : ℕ) :
    y (n : ℤ) =
      (y 0 - d 1 * y (-1)) *
        ∑ i ∈ Finset.Icc 1 (n + 1),
          (∏ j ∈ Finset.Icc 1 (i - 1), c j) * (∏ j ∈ Finset.Icc (i + 1) (n + 1), d j) +
        y (-1) * (∏ j ∈ Finset.Icc 1 (n + 1), d j) :=
  homog_secondOrder_closedForm hcd_add hcd_mul hy n

end CommRing

section Field

variable {K : Type*} [Field K]

/-- **Corollary 1.3 (`\label{cor:main}`, repaired to homogeneous equation `\eqref{eq:mainh}`)** over
any field `K` (for all `n : ℕ`, generalizing `n ≥ 1`): if `y_{-1} ≠ 0` and `(c_n), (d_n)` satisfy
`c_n + d_{n+1} = b_n`, `c_n d_n = -a_n` with `d_1 = y_0 / y_{-1}`, then the solution `y` to
`y_n - b_n y_{n-1} - a_n y_{n-2} = 0` (`n ≥ 1`) is `y_n = y_{-1} ∏_{j=1}^{n+1} d_j`. -/
theorem homog_secondOrder_prod_of_init_ne_zero {a b c d : ℕ → K} {y : ℤ → K}
    (hcd_add : ∀ n : ℕ, 1 ≤ n → c n + d (n + 1) = b n)
    (hcd_mul : ∀ n : ℕ, 1 ≤ n → c n * d n = -a n)
    (hy_neg1 : y (-1) ≠ 0)
    (hd1 : d 1 = y 0 / y (-1))
    (hy : ∀ n : ℕ, 1 ≤ n → y (n : ℤ) - b n * y ((n : ℤ) - 1) - a n * y ((n : ℤ) - 2) = 0)
    (n : ℕ) :
    y (n : ℤ) = y (-1) * ∏ j ∈ Finset.Icc 1 (n + 1), d j := by
  have h := homog_secondOrder_closedForm hcd_add hcd_mul hy n
  have hzero : y 0 - d 1 * y (-1) = 0 := by
    rw [hd1, div_mul_cancel₀ _ hy_neg1, sub_self]
  rw [h, hzero, zero_mul, zero_add]

/-- Existence/verification companion to Corollary 1.3 (`\label{cor:main}`): given `y_{-1} ≠ 0` and
`(c_n), (d_n)` with `d_1 = y_0 / y_{-1}`, the sequence `y_n = y_{-1} ∏_{j=1}^{n+1} d_j` (`n ≥ 0`,
extended by `y_{-1}` at `-1`) solves the homogeneous equation `\eqref{eq:mainh}` with the given
initial values. -/
theorem homog_secondOrder_prod_satisfies {a b c d : ℕ → K} {yNeg1 y0 : K}
    (hcd_add : ∀ n : ℕ, 1 ≤ n → c n + d (n + 1) = b n)
    (hcd_mul : ∀ n : ℕ, 1 ≤ n → c n * d n = -a n)
    (hy_neg1 : yNeg1 ≠ 0)
    (hd1 : d 1 = y0 / yNeg1) :
    let y : ℤ → K := fun k ↦ match k with
      | Int.ofNat n => yNeg1 * ∏ j ∈ Finset.Icc 1 (n + 1), d j
      | Int.negSucc 0 => yNeg1
      | Int.negSucc (_ + 1) => 0
    y (-1) = yNeg1 ∧ y 0 = y0 ∧
      ∀ n : ℕ, 1 ≤ n → y (n : ℤ) - b n * y ((n : ℤ) - 1) - a n * y ((n : ℤ) - 2) = 0 := by
  intro y
  have hy0 : y 0 = y0 := by
    change yNeg1 * ∏ j ∈ Finset.Icc 1 (0 + 1), d j = y0
    simp [hd1, mul_div_cancel₀ _ hy_neg1]
  refine ⟨rfl, hy0, fun n hn ↦ ?_⟩
  have hprod : ∀ m : ℕ, y (m : ℤ) = yNeg1 * ∏ j ∈ Finset.Icc 1 (m + 1), d j := fun _ ↦ rfl
  have hstep : ∀ m : ℕ, y (m : ℤ) = d (m + 1) * y ((m : ℤ) - 1) := by
    intro m
    rcases m with _ | m
    · change y 0 = d 1 * yNeg1
      rw [hy0, hd1, div_mul_cancel₀ _ hy_neg1]
    · have hcast : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
      rw [hcast, hprod (m + 1), hprod m]
      have hIcc : Finset.Icc 1 (m + 1 + 1) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
      ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hk1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by push_cast; ring
  have hk2 : ((k + 1 : ℕ) : ℤ) - 2 = (k : ℤ) - 1 := by push_cast; ring
  rw [hk1, hk2]
  have h1 := hstep (k + 1)
  rw [hk1] at h1
  have h0 := hstep k
  rw [h1, h0, ← hcd_add (k + 1) (by omega)]
  have hmul := hcd_mul (k + 1) (by omega)
  linear_combination -(y ((k : ℤ) - 1)) * hmul

end Field

/-! ### Non-commutativity witness -/

/-- Non-commutativity witness for Section 3 (`interacttfssample.tex:238`, noting the prose typo
writing `=` instead of `≠`): `(T - c)(T - d) ≠ (T - d)(T - c)` on `ℤ → ℂ` for variable sequences
`c` and `d`. -/
theorem exists_firstOrderOp_comp_ne_comm :
    ∃ (c d : ℕ → ℂ) (y : ℤ → ℂ),
      (firstOrderOp c ∘ₗ firstOrderOp d) y (-1) ≠
        (firstOrderOp d ∘ₗ firstOrderOp c) y (-1) := by
  refine ⟨fun n ↦ (n : ℂ), fun _ ↦ 0, fun _ ↦ 1, ?_⟩
  have h1 := firstOrderOp_comp_apply_sub_two (fun n : ℕ ↦ (n : ℂ)) (fun _ ↦ (0 : ℂ))
    (fun _ ↦ (1 : ℂ)) 1
  have h2 := firstOrderOp_comp_apply_sub_two (fun _ ↦ (0 : ℂ)) (fun n : ℕ ↦ (n : ℂ))
    (fun _ ↦ (1 : ℂ)) 1
  norm_num at h1 h2
  simp only [LinearMap.comp_apply]
  rw [h1, h2]
  norm_num

end Papers.arxiv_2103_03554
