module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Casel, Markus L. Schmid,
   "Fine-Grained Complexity of Regular Path Queries", arXiv:2101.01945,
   https://arxiv.org/abs/2101.01945, DOI: https://doi.org/10.46298/lmcs-19(4:15)2023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logarithmic Word-Size Random Access Machine and Asymptotic Helpers

This module establishes the computational model used throughout the formalization of Casel and
Schmid, *"Fine-Grained Complexity of Regular Path Queries"* (`arXiv:2101.01945`): a deterministic
uniform logarithmic word-size RAM (`WordRAM`) with multi-bank read-only input (`RAMInput`),
multi-bank read-write workspace memory (`RAMState`), structured imperative programs (`RAMProg`),
exact step counting and word-size tracking (`RAMProg.exec`), input-read tracking
(`RAMProg.reads`) yielding the pigeonhole indistinguishability principle, register-shifting and
Cantor-paired memory-slicing combinators for black-box reductions and interleaved coroutines,
static/dynamic enumeration interfaces (`RAMEnumerator`, `RAMDynamicEnumerator`), and the clamped
positive binary logarithm `posLog2`.

## Main definitions

- `posLog2`: clamped base-2 logarithm `max 1 (Real.logb 2 x)`.
- `RAMInput`, `RAMBinOp`, `RAMExpr`, `RAMState`, `RAMProg`: concrete operational Word-RAM syntax
  and state.
- `RAMProg.exec`, `RAMProg.reads`: exact deterministic big-step operational semantics tracking
  step count, maximum word value, and read input cells.
- `RAMProg.shiftRegs`, `RAMProg.sliceMem`, `RAMProg.redirectIn`: register/bank isolation and
  black-box input redirection combinators.
- `WordRAM`, `RAMEnumerator`, `RAMDynamicEnumerator`: uniform decision/function, static
  enumeration, and dynamic enumeration machine interfaces.

## Main results

- `posLog2_mono`, `posLog2_mul_le`, `posLog2_rpow_le_rpow`, `geom_sum_le_pow_of_two_le`.
- `RAMProg.card_reads_le_steps`, `RAMProg.exec_eq_of_agree_on_reads`: exact input-read bound and
  pigeonhole indistinguishability.
- `RAMProg.exec_shiftRegs`, `RAMProg.exec_sliceMem`, `RAMProg.exec_redirectIn`: simulation and
  frame preservation for black-box composition and coroutine slicing.
- `WordRAM.not_decides_of_time_le`: sublinear Word-RAM pigeonhole lower bound.
- `RAMEnumerator.toNonemptyDecider`, `RAMEnumerator.toFullEval`: black-box extraction of
  nonemptiness deciders and full evaluators from delay-bounded enumerators.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2101_01945

/-! ### Clamped Positive Binary Logarithm and Geometric Sums -/

/-- Clamped positive base-2 logarithm `max 1 (Real.logb 2 x)`, bounded below by `1`. -/
@[expose] noncomputable def posLog2 (x : ℝ) : ℝ :=
  max 1 (Real.logb 2 x)

@[simp]
theorem one_le_posLog2 (x : ℝ) : 1 ≤ posLog2 x :=
  le_max_left 1 _

@[simp]
theorem posLog2_pos (x : ℝ) : 0 < posLog2 x :=
  zero_lt_one.trans_le (one_le_posLog2 x)

@[simp]
theorem posLog2_nonneg (x : ℝ) : 0 ≤ posLog2 x :=
  (posLog2_pos x).le

theorem logb_two_le_posLog2 (x : ℝ) : Real.logb 2 x ≤ posLog2 x :=
  le_max_right 1 _

theorem posLog2_eq_one_of_le_two {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ 2) : posLog2 x = 1 := by
  rw [posLog2, max_eq_left_iff]
  rcases hx₀.eq_or_lt with rfl | hpos
  · simp
  · rw [Real.logb_le_iff_le_rpow one_lt_two hpos, Real.rpow_one]
    exact hx

theorem posLog2_eq_logb_of_two_le {x : ℝ} (hx : 2 ≤ x) : posLog2 x = Real.logb 2 x := by
  rw [posLog2, max_eq_right_iff]
  rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]
  exact hx

theorem posLog2_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : posLog2 x ≤ posLog2 y := by
  rcases le_or_gt x 2 with hx2 | hx2
  · rw [posLog2_eq_one_of_le_two hx hx2]
    exact one_le_posLog2 y
  · rw [posLog2_eq_logb_of_two_le hx2.le, posLog2_eq_logb_of_two_le (hx2.le.trans hxy)]
    exact Real.logb_le_logb_of_le one_lt_two (by linarith) hxy

theorem posLog2_mul_le (x y : ℝ) : posLog2 (x * y) ≤ posLog2 x + posLog2 y := by
  by_cases hx : x = 0
  · subst hx
    rw [zero_mul, posLog2_eq_one_of_le_two le_rfl zero_le_two]
    linarith [one_le_posLog2 (0 : ℝ), one_le_posLog2 y]
  by_cases hy : y = 0
  · subst hy
    rw [mul_zero, posLog2_eq_one_of_le_two le_rfl zero_le_two]
    linarith [one_le_posLog2 x, one_le_posLog2 (0 : ℝ)]
  rw [posLog2, max_le_iff]
  refine ⟨by linarith [one_le_posLog2 x, one_le_posLog2 y], ?_⟩
  rw [Real.logb_mul hx hy]
  exact add_le_add (logb_two_le_posLog2 x) (logb_two_le_posLog2 y)

/-- Geometric series bound: for `r ≥ 2`, `∑ s < K, r ^ s ≤ r ^ K`. -/
theorem geom_sum_le_pow_of_two_le {r : ℝ} (hr : 2 ≤ r) (K : ℕ) :
    ∑ s ∈ Finset.range K, r ^ s ≤ r ^ K := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hpow : 0 ≤ r ^ k := pow_nonneg (by linarith) k
    nlinarith

/-- Specialization of `geom_sum_le_pow_of_two_le` to `r = 2 ^ (ω - 1)` for `ω ≥ 2`. -/
theorem sum_two_rpow_sub_one_le {ω : ℝ} (hω : 2 ≤ ω) (K : ℕ) :
    ∑ s ∈ Finset.range K, ((2 : ℝ) ^ (ω - 1)) ^ s ≤ ((2 : ℝ) ^ K) ^ (ω - 1) := by
  have hr : (2 : ℝ) ≤ (2 : ℝ) ^ (ω - 1) := by
    have h1 : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (ω - 1) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    simpa using h1
  calc ∑ s ∈ Finset.range K, ((2 : ℝ) ^ (ω - 1)) ^ s
      ≤ ((2 : ℝ) ^ (ω - 1)) ^ K := geom_sum_le_pow_of_two_le hr K
    _ = ((2 : ℝ) ^ (ω - 1)) ^ (K : ℝ) := (Real.rpow_natCast _ K).symm
    _ = (2 : ℝ) ^ ((ω - 1) * (K : ℝ)) := by rw [← Real.rpow_mul zero_le_two]
    _ = (2 : ℝ) ^ ((K : ℝ) * (ω - 1)) := by ring_nf
    _ = ((2 : ℝ) ^ (K : ℝ)) ^ (ω - 1) := Real.rpow_mul zero_le_two _ _
    _ = ((2 : ℝ) ^ K) ^ (ω - 1) := by rw [Real.rpow_natCast]

/-! ### Multi-Bank Read-Only Input -/

/-- Multi-bank read-only input tape for a `WordRAM`. -/
@[ext]
structure RAMInput where
  /-- Number of active input banks `0, ..., numBanks - 1`. -/
  numBanks : ℕ
  /-- Declared length of each input bank `b`. -/
  len : ℕ → ℕ
  /-- Word value stored at bank `b`, index `i`. -/
  data : ℕ → ℕ → ℕ

namespace RAMInput

/-- Length of bank `b` (`0` if `b ≥ numBanks`). -/
@[expose] def bankLen (inp : RAMInput) (b : ℕ) : ℕ :=
  if b < inp.numBanks then inp.len b else 0

theorem bankLen_eq (inp : RAMInput) (b : ℕ) :
    inp.bankLen b = if b < inp.numBanks then inp.len b else 0 := rfl

/-- Safe word read from bank `b` at index `i`, returning `0` out of bounds. -/
@[expose] def read (inp : RAMInput) (b i : ℕ) : ℕ :=
  if b < inp.numBanks ∧ i < inp.len b then inp.data b i else 0

theorem read_eq (inp : RAMInput) (b i : ℕ) :
    inp.read b i = if b < inp.numBanks ∧ i < inp.len b then inp.data b i else 0 := rfl

@[simp]
theorem read_of_lt (inp : RAMInput) {b i : ℕ} (hb : b < inp.numBanks) (hi : i < inp.len b) :
    inp.read b i = inp.data b i := by
  simp [read, hb, hi]

@[simp]
theorem read_of_ge_len (inp : RAMInput) {b i : ℕ} (hi : inp.len b ≤ i) :
    inp.read b i = 0 := by
  have : ¬ i < inp.len b := not_lt.mpr hi
  simp [read, this]

@[simp]
theorem bankLen_of_lt (inp : RAMInput) {b : ℕ} (hb : b < inp.numBanks) :
    inp.bankLen b = inp.len b := by
  simp [bankLen, hb]

/-- Total number of words across all active input banks. -/
@[expose] def totalWords (inp : RAMInput) : ℕ :=
  ∑ b ∈ Finset.range inp.numBanks, inp.len b

theorem totalWords_eq (inp : RAMInput) :
    inp.totalWords = ∑ b ∈ Finset.range inp.numBanks, inp.len b := rfl

/-- Maximum word value appearing within declared bounds across all active banks. -/
@[expose] def maxWord (inp : RAMInput) : ℕ :=
  (Finset.range inp.numBanks).sup fun b ↦ (Finset.range (inp.len b)).sup (inp.data b)

theorem maxWord_eq (inp : RAMInput) :
    inp.maxWord = (Finset.range inp.numBanks).sup fun b ↦
      (Finset.range (inp.len b)).sup (inp.data b) := rfl

/-- Base word-size parameter `max 2 (inp.totalWords + inp.maxWord)`. -/
@[expose] def baseBound (inp : RAMInput) : ℕ :=
  max 2 (inp.totalWords + inp.maxWord)

theorem baseBound_eq (inp : RAMInput) :
    inp.baseBound = max 2 (inp.totalWords + inp.maxWord) := rfl

@[simp]
theorem two_le_baseBound (inp : RAMInput) : 2 ≤ inp.baseBound :=
  le_max_left 2 _

theorem bankLen_le_totalWords (inp : RAMInput) (b : ℕ) : inp.bankLen b ≤ inp.totalWords := by
  unfold bankLen totalWords
  split_ifs with hb
  · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hb)
  · exact Nat.zero_le _

theorem bankLen_le_baseBound (inp : RAMInput) (b : ℕ) : inp.bankLen b ≤ inp.baseBound :=
  (inp.bankLen_le_totalWords b).trans ((Nat.le_add_right _ _).trans (le_max_right 2 _))

theorem read_le_maxWord (inp : RAMInput) (b i : ℕ) : inp.read b i ≤ inp.maxWord := by
  unfold read maxWord
  split_ifs with h
  · exact (Finset.le_sup (f := inp.data b) (Finset.mem_range.mpr h.2)).trans
      (Finset.le_sup (f := fun b' ↦ (Finset.range (inp.len b')).sup (inp.data b'))
        (Finset.mem_range.mpr h.1))
  · exact Nat.zero_le _

theorem read_le_baseBound (inp : RAMInput) (b i : ℕ) : inp.read b i ≤ inp.baseBound :=
  (inp.read_le_maxWord b i).trans ((Nat.le_add_left _ _).trans (le_max_right 2 _))

/-- Empty input with `0` banks. -/
@[expose] def empty : RAMInput :=
  ⟨0, fun _ ↦ 0, fun _ _ ↦ 0⟩

/-- Single-bank input constructed from a list of words. -/
@[expose] def ofList (xs : List ℕ) : RAMInput :=
  ⟨1, fun _ ↦ xs.length, fun _ i ↦ xs.getD i 0⟩

end RAMInput

/-! ### Binary Operations, Expressions, States, and Structured Programs -/

/-- Elementary word-level binary operations available in `RAMExpr`. -/
inductive RAMBinOp
  | add | sub | mul | div | mod | eq | lt | le | and | or | max | min
  | pair | unpairL | unpairR
  deriving DecidableEq, Repr

/-- Semantics of a binary operation on natural numbers. -/
@[expose] def RAMBinOp.eval (op : RAMBinOp) (a b : ℕ) : ℕ :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .div => a / b
  | .mod => a % b
  | .eq => if a = b then 1 else 0
  | .lt => if a < b then 1 else 0
  | .le => if a ≤ b then 1 else 0
  | .and => if a ≠ 0 ∧ b ≠ 0 then 1 else 0
  | .or => if a ≠ 0 ∨ b ≠ 0 then 1 else 0
  | .max => Max.max a b
  | .min => Min.min a b
  | .pair => Nat.pair a b
  | .unpairL => (Nat.unpair a).1
  | .unpairR => (Nat.unpair a).2

theorem RAMBinOp.eval_def (op : RAMBinOp) (a b : ℕ) :
    op.eval a b = match op with
      | .add => a + b | .sub => a - b | .mul => a * b | .div => a / b | .mod => a % b
      | .eq => if a = b then 1 else 0 | .lt => if a < b then 1 else 0
      | .le => if a ≤ b then 1 else 0 | .and => if a ≠ 0 ∧ b ≠ 0 then 1 else 0
      | .or => if a ≠ 0 ∨ b ≠ 0 then 1 else 0 | .max => Max.max a b | .min => Min.min a b
      | .pair => Nat.pair a b | .unpairL => (Nat.unpair a).1 | .unpairR => (Nat.unpair a).2 := rfl

@[simp] theorem RAMBinOp.eval_add (a b : ℕ) : RAMBinOp.add.eval a b = a + b := rfl
@[simp] theorem RAMBinOp.eval_sub (a b : ℕ) : RAMBinOp.sub.eval a b = a - b := rfl
@[simp] theorem RAMBinOp.eval_mul (a b : ℕ) : RAMBinOp.mul.eval a b = a * b := rfl
@[simp] theorem RAMBinOp.eval_div (a b : ℕ) : RAMBinOp.div.eval a b = a / b := rfl
@[simp] theorem RAMBinOp.eval_mod (a b : ℕ) : RAMBinOp.eval .mod a b = a % b := rfl
@[simp] theorem RAMBinOp.eval_eq (a b : ℕ) :
    RAMBinOp.eq.eval a b = if a = b then 1 else 0 := rfl
@[simp] theorem RAMBinOp.eval_lt (a b : ℕ) :
    RAMBinOp.lt.eval a b = if a < b then 1 else 0 := rfl
@[simp] theorem RAMBinOp.eval_le (a b : ℕ) :
    RAMBinOp.le.eval a b = if a ≤ b then 1 else 0 := rfl
@[simp] theorem RAMBinOp.eval_and (a b : ℕ) :
    RAMBinOp.and.eval a b = if a ≠ 0 ∧ b ≠ 0 then 1 else 0 := rfl
@[simp] theorem RAMBinOp.eval_or (a b : ℕ) :
    RAMBinOp.or.eval a b = if a ≠ 0 ∨ b ≠ 0 then 1 else 0 := rfl
@[simp] theorem RAMBinOp.eval_max (a b : ℕ) : RAMBinOp.max.eval a b = Max.max a b := rfl
@[simp] theorem RAMBinOp.eval_min (a b : ℕ) : RAMBinOp.min.eval a b = Min.min a b := rfl
@[simp] theorem RAMBinOp.eval_pair (a b : ℕ) : RAMBinOp.pair.eval a b = Nat.pair a b := rfl
@[simp] theorem RAMBinOp.eval_unpairL (a b : ℕ) :
    RAMBinOp.unpairL.eval a b = (Nat.unpair a).1 := rfl
@[simp] theorem RAMBinOp.eval_unpairR (a b : ℕ) :
    RAMBinOp.unpairR.eval a b = (Nat.unpair a).2 := rfl

/-- Syntactic word-level expression AST over constants, registers, and input bank lengths. -/
inductive RAMExpr
  | lit (c : ℕ)
  | reg (r : ℕ)
  | inLen (b : ℕ)
  | binOp (op : RAMBinOp) (e₁ e₂ : RAMExpr)
  deriving DecidableEq, Repr

namespace RAMExpr

/-- Number of binary operations in `e`. -/
@[expose] def ops : RAMExpr → ℕ
  | .lit _ | .reg _ | .inLen _ => 0
  | .binOp _ e₁ e₂ => 1 + e₁.ops + e₂.ops

@[simp] theorem ops_lit (c : ℕ) : (RAMExpr.lit c).ops = 0 := rfl
@[simp] theorem ops_reg (r : ℕ) : (RAMExpr.reg r).ops = 0 := rfl
@[simp] theorem ops_inLen (b : ℕ) : (RAMExpr.inLen b).ops = 0 := rfl
@[simp] theorem ops_binOp (op : RAMBinOp) (e₁ e₂ : RAMExpr) :
    (RAMExpr.binOp op e₁ e₂).ops = 1 + e₁.ops + e₂.ops := rfl

/-- Evaluate `e` against read-only input `inp` and register file `regs`. -/
@[expose] def eval (e : RAMExpr) (inp : RAMInput) (regs : ℕ → ℕ) : ℕ :=
  match e with
  | .lit c => c
  | .reg r => regs r
  | .inLen b => inp.bankLen b
  | .binOp op e₁ e₂ => op.eval (e₁.eval inp regs) (e₂.eval inp regs)

@[simp] theorem eval_lit (c : ℕ) (inp : RAMInput) (regs : ℕ → ℕ) :
    (RAMExpr.lit c).eval inp regs = c := rfl
@[simp] theorem eval_reg (r : ℕ) (inp : RAMInput) (regs : ℕ → ℕ) :
    (RAMExpr.reg r).eval inp regs = regs r := rfl
@[simp] theorem eval_inLen (b : ℕ) (inp : RAMInput) (regs : ℕ → ℕ) :
    (RAMExpr.inLen b).eval inp regs = inp.bankLen b := rfl
@[simp] theorem eval_binOp (op : RAMBinOp) (e₁ e₂ : RAMExpr) (inp : RAMInput) (regs : ℕ → ℕ) :
    (RAMExpr.binOp op e₁ e₂).eval inp regs = op.eval (e₁.eval inp regs) (e₂.eval inp regs) := rfl

/-- Maximum word value produced at any subexpression of `e`. -/
@[expose] def maxVal (e : RAMExpr) (inp : RAMInput) (regs : ℕ → ℕ) : ℕ :=
  match e with
  | .lit c => c
  | .reg r => regs r
  | .inLen b => inp.bankLen b
  | .binOp op e₁ e₂ =>
    max (op.eval (e₁.eval inp regs) (e₂.eval inp regs))
      (max (e₁.maxVal inp regs) (e₂.maxVal inp regs))

@[simp] theorem maxVal_lit (c : ℕ) (inp : RAMInput) (regs : ℕ → ℕ) :
    (RAMExpr.lit c).maxVal inp regs = c := rfl
@[simp] theorem maxVal_reg (r : ℕ) (inp : RAMInput) (regs : ℕ → ℕ) :
    (RAMExpr.reg r).maxVal inp regs = regs r := rfl
@[simp] theorem maxVal_inLen (b : ℕ) (inp : RAMInput) (regs : ℕ → ℕ) :
    (RAMExpr.inLen b).maxVal inp regs = inp.bankLen b := rfl
@[simp] theorem maxVal_binOp (op : RAMBinOp) (e₁ e₂ : RAMExpr) (inp : RAMInput) (regs : ℕ → ℕ) :
    (RAMExpr.binOp op e₁ e₂).maxVal inp regs =
      max (op.eval (e₁.eval inp regs) (e₂.eval inp regs))
        (max (e₁.maxVal inp regs) (e₂.maxVal inp regs)) := rfl

theorem eval_le_maxVal (e : RAMExpr) (inp : RAMInput) (regs : ℕ → ℕ) :
    e.eval inp regs ≤ e.maxVal inp regs := by
  cases e <;> simp

/-- Strict upper bound on all register indices referenced by `e`. -/
@[expose] def regBound : RAMExpr → ℕ
  | .lit _ | .inLen _ => 0
  | .reg r => r + 1
  | .binOp _ e₁ e₂ => max e₁.regBound e₂.regBound

@[simp] theorem regBound_lit (c : ℕ) : (RAMExpr.lit c).regBound = 0 := rfl
@[simp] theorem regBound_inLen (b : ℕ) : (RAMExpr.inLen b).regBound = 0 := rfl
@[simp] theorem regBound_reg (r : ℕ) : (RAMExpr.reg r).regBound = r + 1 := rfl
@[simp] theorem regBound_binOp (op : RAMBinOp) (e₁ e₂ : RAMExpr) :
    (RAMExpr.binOp op e₁ e₂).regBound = max e₁.regBound e₂.regBound := rfl

/-- Shift every register reference in `e` upward by `off`. -/
@[expose] def shiftRegs (off : ℕ) : RAMExpr → RAMExpr
  | .lit c => .lit c
  | .reg r => .reg (off + r)
  | .inLen b => .inLen b
  | .binOp op e₁ e₂ => .binOp op (e₁.shiftRegs off) (e₂.shiftRegs off)

@[simp] theorem shiftRegs_lit (off c : ℕ) : (RAMExpr.lit c).shiftRegs off = .lit c := rfl
@[simp] theorem shiftRegs_reg (off r : ℕ) : (RAMExpr.reg r).shiftRegs off = .reg (off + r) := rfl
@[simp] theorem shiftRegs_inLen (off b : ℕ) : (RAMExpr.inLen b).shiftRegs off = .inLen b := rfl
@[simp] theorem shiftRegs_binOp (off : ℕ) (op : RAMBinOp) (e₁ e₂ : RAMExpr) :
    (RAMExpr.binOp op e₁ e₂).shiftRegs off = .binOp op (e₁.shiftRegs off) (e₂.shiftRegs off) := rfl

@[simp]
theorem ops_shiftRegs (off : ℕ) (e : RAMExpr) : (e.shiftRegs off).ops = e.ops := by
  induction e with
  | lit _ | reg _ | inLen _ => rfl
  | binOp _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

theorem eval_shiftRegs (off : ℕ) (e : RAMExpr) (inp : RAMInput) (regs : ℕ → ℕ) :
    (e.shiftRegs off).eval inp regs = e.eval inp (fun r ↦ regs (off + r)) := by
  induction e with
  | lit _ | reg _ | inLen _ => rfl
  | binOp _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

theorem maxVal_shiftRegs (off : ℕ) (e : RAMExpr) (inp : RAMInput) (regs : ℕ → ℕ) :
    (e.shiftRegs off).maxVal inp regs = e.maxVal inp (fun r ↦ regs (off + r)) := by
  induction e with
  | lit _ | reg _ | inLen _ => rfl
  | binOp _ _ _ ih₁ ih₂ => simp [eval_shiftRegs, ih₁, ih₂]

/-- Replace every `inLen b` leaf by register `lenReg b`. -/
@[expose] def redirectIn (lenReg : ℕ → ℕ) : RAMExpr → RAMExpr
  | .lit c => .lit c
  | .reg r => .reg r
  | .inLen b => .reg (lenReg b)
  | .binOp op e₁ e₂ => .binOp op (e₁.redirectIn lenReg) (e₂.redirectIn lenReg)

@[simp] theorem redirectIn_lit (lenReg : ℕ → ℕ) (c : ℕ) :
    (RAMExpr.lit c).redirectIn lenReg = .lit c := rfl
@[simp] theorem redirectIn_reg (lenReg : ℕ → ℕ) (r : ℕ) :
    (RAMExpr.reg r).redirectIn lenReg = .reg r := rfl
@[simp] theorem redirectIn_inLen (lenReg : ℕ → ℕ) (b : ℕ) :
    (RAMExpr.inLen b).redirectIn lenReg = .reg (lenReg b) := rfl
@[simp] theorem redirectIn_binOp (lenReg : ℕ → ℕ) (op : RAMBinOp) (e₁ e₂ : RAMExpr) :
    (RAMExpr.binOp op e₁ e₂).redirectIn lenReg =
      .binOp op (e₁.redirectIn lenReg) (e₂.redirectIn lenReg) := rfl

@[simp]
theorem ops_redirectIn (lenReg : ℕ → ℕ) (e : RAMExpr) : (e.redirectIn lenReg).ops = e.ops := by
  induction e with
  | lit _ | reg _ | inLen _ => rfl
  | binOp _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

theorem eval_redirectIn (lenReg : ℕ → ℕ) (e : RAMExpr) (inp₁ inp₂ : RAMInput) (regs : ℕ → ℕ)
    (hlen : ∀ b, regs (lenReg b) = inp₁.bankLen b) :
    (e.redirectIn lenReg).eval inp₂ regs = e.eval inp₁ regs := by
  induction e with
  | lit _ | reg _ => rfl
  | inLen b => simpa using hlen b
  | binOp _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

theorem maxVal_redirectIn (lenReg : ℕ → ℕ) (e : RAMExpr) (inp₁ inp₂ : RAMInput) (regs : ℕ → ℕ)
    (hlen : ∀ b, regs (lenReg b) = inp₁.bankLen b) :
    (e.redirectIn lenReg).maxVal inp₂ regs = e.maxVal inp₁ regs := by
  induction e with
  | lit _ | reg _ => rfl
  | inLen b => simpa using hlen b
  | binOp _ _ _ ih₁ ih₂ => simp [eval_redirectIn lenReg _ _ _ _ hlen, ih₁, ih₂]

theorem eval_congr_inp (e : RAMExpr) {inp₁ inp₂ : RAMInput}
    (hlen : ∀ b, inp₁.bankLen b = inp₂.bankLen b) (regs : ℕ → ℕ) :
    e.eval inp₁ regs = e.eval inp₂ regs := by
  induction e with
  | lit _ | reg _ => rfl
  | inLen b => exact hlen b
  | binOp _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

theorem maxVal_congr_inp (e : RAMExpr) {inp₁ inp₂ : RAMInput}
    (hlen : ∀ b, inp₁.bankLen b = inp₂.bankLen b) (regs : ℕ → ℕ) :
    e.maxVal inp₁ regs = e.maxVal inp₂ regs := by
  induction e with
  | lit _ | reg _ => rfl
  | inLen b => exact hlen b
  | binOp _ _ _ ih₁ ih₂ => simp [eval_congr_inp _ hlen, ih₁, ih₂]

theorem eval_congr_regs (e : RAMExpr) (inp : RAMInput) {regs₁ regs₂ : ℕ → ℕ}
    (h : ∀ r < e.regBound, regs₁ r = regs₂ r) :
    e.eval inp regs₁ = e.eval inp regs₂ := by
  induction e with
  | lit _ | inLen _ => rfl
  | reg r => exact h r (Nat.lt_succ_self r)
  | binOp _ e₁ e₂ ih₁ ih₂ =>
    simp only [eval_binOp]
    rw [ih₁ (fun r hr ↦ h r (lt_of_lt_of_le hr (le_max_left _ _))),
      ih₂ (fun r hr ↦ h r (lt_of_lt_of_le hr (le_max_right _ _)))]

theorem maxVal_congr_regs (e : RAMExpr) (inp : RAMInput) {regs₁ regs₂ : ℕ → ℕ}
    (h : ∀ r < e.regBound, regs₁ r = regs₂ r) :
    e.maxVal inp regs₁ = e.maxVal inp regs₂ := by
  induction e with
  | lit _ | inLen _ => rfl
  | reg r => exact h r (Nat.lt_succ_self r)
  | binOp _ e₁ e₂ ih₁ ih₂ =>
    simp only [maxVal]
    have h₁ : ∀ r < e₁.regBound, regs₁ r = regs₂ r :=
      fun r hr ↦ h r (lt_of_lt_of_le hr (le_max_left _ _))
    have h₂ : ∀ r < e₂.regBound, regs₁ r = regs₂ r :=
      fun r hr ↦ h r (lt_of_lt_of_le hr (le_max_right _ _))
    rw [eval_congr_regs e₁ inp h₁, eval_congr_regs e₂ inp h₂, ih₁ h₁, ih₂ h₂]

end RAMExpr

/-- Machine configuration: register file and bank-indexed read-write memory. -/
@[ext]
structure RAMState where
  /-- General-purpose register file. -/
  regs : ℕ → ℕ
  /-- Bank-indexed read-write memory `mem bank addr`. -/
  mem : ℕ → ℕ → ℕ

namespace RAMState

/-- Initial zeroed machine state. -/
@[expose] def init : RAMState :=
  ⟨fun _ ↦ 0, fun _ _ ↦ 0⟩

/-- Update register `r` to value `v`. -/
@[expose] def setReg (st : RAMState) (r v : ℕ) : RAMState :=
  ⟨Function.update st.regs r v, st.mem⟩

/-- Update memory cell `(b, a)` to value `v`. -/
@[expose] def setMem (st : RAMState) (b a v : ℕ) : RAMState :=
  ⟨st.regs, fun b' a' ↦ if b' = b ∧ a' = a then v else st.mem b' a'⟩

theorem init_eq : init = ⟨fun _ ↦ 0, fun _ _ ↦ 0⟩ := rfl
theorem setReg_eq (st : RAMState) (r v : ℕ) :
    st.setReg r v = ⟨Function.update st.regs r v, st.mem⟩ := rfl
theorem setMem_eq (st : RAMState) (b a v : ℕ) :
    st.setMem b a v = ⟨st.regs, fun b' a' ↦ if b' = b ∧ a' = a then v else st.mem b' a'⟩ := rfl

@[simp] theorem init_regs (r : ℕ) : init.regs r = 0 := rfl
@[simp] theorem init_mem (b a : ℕ) : init.mem b a = 0 := rfl
@[simp] theorem setReg_regs_self (st : RAMState) (r v : ℕ) : (st.setReg r v).regs r = v := by
  simp [setReg]
@[simp] theorem setReg_regs_ne (st : RAMState) {r r' : ℕ} (h : r' ≠ r) (v : ℕ) :
    (st.setReg r v).regs r' = st.regs r' := by
  simp [setReg, h]
@[simp] theorem setReg_mem (st : RAMState) (r v : ℕ) : (st.setReg r v).mem = st.mem := rfl
@[simp] theorem setMem_regs (st : RAMState) (b a v : ℕ) : (st.setMem b a v).regs = st.regs := rfl
@[simp] theorem setMem_mem_self (st : RAMState) (b a v : ℕ) :
    (st.setMem b a v).mem b a = v := by
  simp [setMem]
theorem setMem_mem_of_ne_bank (st : RAMState) {b b' : ℕ} (h : b' ≠ b) (a a' v : ℕ) :
    (st.setMem b a v).mem b' a' = st.mem b' a' := by
  simp [setMem, h]
theorem setMem_mem_of_ne_addr (st : RAMState) (b : ℕ) {a a' : ℕ} (h : a' ≠ a) (v : ℕ) :
    (st.setMem b a v).mem b a' = st.mem b a' := by
  simp [setMem, h]

end RAMState

/-- Structured deterministic Word-RAM programs. -/
inductive RAMProg
  | skip
  | assign (r : ℕ) (e : RAMExpr)
  | readIn (r : ℕ) (b : ℕ) (idx : RAMExpr)
  | load (r : ℕ) (bank addr : RAMExpr)
  | store (bank addr val : RAMExpr)
  | seq (p₁ p₂ : RAMProg)
  | ite (cond : RAMExpr) (p₁ p₂ : RAMProg)
  | forRange (rIdx : ℕ) (bound : RAMExpr) (body : RAMProg)
  | whileFuel (fuel cond : RAMExpr) (body : RAMProg)
  deriving DecidableEq, Repr

namespace RAMProg

/-- Execute a `forRange` loop body for `rem` remaining iterations starting at index `i`. -/
@[expose] def execFor (rIdx : ℕ) (runBody : RAMState → RAMState × ℕ × ℕ) :
    ℕ → ℕ → RAMState → RAMState × ℕ × ℕ
  | 0, _, st => (st, 0, 0)
  | rem + 1, i, st =>
    let st0 := st.setReg rIdx i
    let (st1, s1, m1) := runBody st0
    let (st2, s2, m2) := execFor rIdx runBody rem (i + 1) st1
    (st2, 1 + s1 + s2, max i (max m1 m2))

/-- Execute a `whileFuel` loop with fuel budget `f`. -/
@[expose] def execWhile (cond : RAMExpr) (inp : RAMInput)
    (runBody : RAMState → RAMState × ℕ × ℕ) :
    ℕ → RAMState → RAMState × ℕ × ℕ
  | 0, st => (st, 0, 0)
  | f + 1, st =>
    let cv := cond.eval inp st.regs
    let cm := cond.maxVal inp st.regs
    if cv = 0 then
      (st, 1 + cond.ops, cm)
    else
      let (st1, s1, m1) := runBody st
      let (st2, s2, m2) := execWhile cond inp runBody f st1
      (st2, 1 + cond.ops + s1 + s2, max cm (max m1 m2))

/-- Big-step operational semantics returning `(finalState, steps, maxWordSeen)`. -/
@[expose] def exec : RAMProg → RAMInput → RAMState → RAMState × ℕ × ℕ
  | .skip, _, st => (st, 0, 0)
  | .assign r e, inp, st =>
    let v := e.eval inp st.regs
    (st.setReg r v, 1 + e.ops, e.maxVal inp st.regs)
  | .readIn r b idx, inp, st =>
    let i := idx.eval inp st.regs
    let v := inp.read b i
    (st.setReg r v, 1 + idx.ops, max (idx.maxVal inp st.regs) v)
  | .load r bank addr, inp, st =>
    let bv := bank.eval inp st.regs
    let av := addr.eval inp st.regs
    let v := st.mem bv av
    (st.setReg r v, 1 + bank.ops + addr.ops,
      max (max (bank.maxVal inp st.regs) (addr.maxVal inp st.regs)) v)
  | .store bank addr val, inp, st =>
    let bv := bank.eval inp st.regs
    let av := addr.eval inp st.regs
    let v := val.eval inp st.regs
    (st.setMem bv av v, 1 + bank.ops + addr.ops + val.ops,
      max (bank.maxVal inp st.regs) (max (addr.maxVal inp st.regs) (val.maxVal inp st.regs)))
  | .seq p₁ p₂, inp, st =>
    let (st1, s1, m1) := p₁.exec inp st
    let (st2, s2, m2) := p₂.exec inp st1
    (st2, s1 + s2, max m1 m2)
  | .ite cond p₁ p₂, inp, st =>
    let cv := cond.eval inp st.regs
    let cm := cond.maxVal inp st.regs
    let (st1, s1, m1) := if cv ≠ 0 then p₁.exec inp st else p₂.exec inp st
    (st1, 1 + cond.ops + s1, max cm m1)
  | .forRange rIdx bound body, inp, st =>
    let n := bound.eval inp st.regs
    let bm := bound.maxVal inp st.regs
    let (st1, s1, m1) := execFor rIdx (body.exec inp) n 0 st
    (st1, 1 + bound.ops + s1, max bm m1)
  | .whileFuel fuel cond body, inp, st =>
    let f := fuel.eval inp st.regs
    let fm := fuel.maxVal inp st.regs
    let (st1, s1, m1) := execWhile cond inp (body.exec inp) f st
    (st1, 1 + fuel.ops + s1, max fm m1)

/-- Final state of executing `p` on `(inp, st)`. -/
@[expose] def runState (p : RAMProg) (inp : RAMInput) (st : RAMState) : RAMState :=
  (p.exec inp st).1

/-- Step count of executing `p` on `(inp, st)`. -/
@[expose] def runSteps (p : RAMProg) (inp : RAMInput) (st : RAMState) : ℕ :=
  (p.exec inp st).2.1

/-- Maximum word value produced while executing `p` on `(inp, st)`. -/
@[expose] def runMax (p : RAMProg) (inp : RAMInput) (st : RAMState) : ℕ :=
  (p.exec inp st).2.2

theorem execFor_zero (rIdx : ℕ) (runBody : RAMState → RAMState × ℕ × ℕ) (i : ℕ) (st : RAMState) :
    execFor rIdx runBody 0 i st = (st, 0, 0) := rfl

theorem execFor_succ (rIdx : ℕ) (runBody : RAMState → RAMState × ℕ × ℕ)
    (rem i : ℕ) (st : RAMState) :
    execFor rIdx runBody (rem + 1) i st =
      let st0 := st.setReg rIdx i
      let (st1, s1, m1) := runBody st0
      let (st2, s2, m2) := execFor rIdx runBody rem (i + 1) st1
      (st2, 1 + s1 + s2, max i (max m1 m2)) := rfl

theorem execWhile_zero (cond : RAMExpr) (inp : RAMInput)
    (runBody : RAMState → RAMState × ℕ × ℕ) (st : RAMState) :
    execWhile cond inp runBody 0 st = (st, 0, 0) := rfl

theorem execWhile_succ (cond : RAMExpr) (inp : RAMInput)
    (runBody : RAMState → RAMState × ℕ × ℕ) (f : ℕ) (st : RAMState) :
    execWhile cond inp runBody (f + 1) st =
      let cv := cond.eval inp st.regs
      let cm := cond.maxVal inp st.regs
      if cv = 0 then (st, 1 + cond.ops, cm)
      else
        let (st1, s1, m1) := runBody st
        let (st2, s2, m2) := execWhile cond inp runBody f st1
        (st2, 1 + cond.ops + s1 + s2, max cm (max m1 m2)) := rfl

@[simp] theorem exec_skip (inp : RAMInput) (st : RAMState) :
    RAMProg.skip.exec inp st = (st, 0, 0) := rfl

@[simp] theorem exec_assign (r : ℕ) (e : RAMExpr) (inp : RAMInput) (st : RAMState) :
    (RAMProg.assign r e).exec inp st =
      (st.setReg r (e.eval inp st.regs), 1 + e.ops, e.maxVal inp st.regs) := rfl

@[simp] theorem exec_readIn (r b : ℕ) (idx : RAMExpr) (inp : RAMInput) (st : RAMState) :
    (RAMProg.readIn r b idx).exec inp st =
      let i := idx.eval inp st.regs
      let v := inp.read b i
      (st.setReg r v, 1 + idx.ops, max (idx.maxVal inp st.regs) v) := rfl

@[simp] theorem exec_load (r : ℕ) (bank addr : RAMExpr) (inp : RAMInput) (st : RAMState) :
    (RAMProg.load r bank addr).exec inp st =
      let bv := bank.eval inp st.regs
      let av := addr.eval inp st.regs
      let v := st.mem bv av
      (st.setReg r v, 1 + bank.ops + addr.ops,
        max (max (bank.maxVal inp st.regs) (addr.maxVal inp st.regs)) v) := rfl

@[simp] theorem exec_store (bank addr val : RAMExpr) (inp : RAMInput) (st : RAMState) :
    (RAMProg.store bank addr val).exec inp st =
      (st.setMem (bank.eval inp st.regs) (addr.eval inp st.regs) (val.eval inp st.regs),
        1 + bank.ops + addr.ops + val.ops,
        max (bank.maxVal inp st.regs)
          (max (addr.maxVal inp st.regs) (val.maxVal inp st.regs))) := rfl

@[simp] theorem exec_seq (p₁ p₂ : RAMProg) (inp : RAMInput) (st : RAMState) :
    (RAMProg.seq p₁ p₂).exec inp st =
      let (st1, s1, m1) := p₁.exec inp st
      let (st2, s2, m2) := p₂.exec inp st1
      (st2, s1 + s2, max m1 m2) := rfl

theorem exec_ite (cond : RAMExpr) (p₁ p₂ : RAMProg) (inp : RAMInput) (st : RAMState) :
    (RAMProg.ite cond p₁ p₂).exec inp st =
      let cv := cond.eval inp st.regs
      let cm := cond.maxVal inp st.regs
      let (st1, s1, m1) := if cv ≠ 0 then p₁.exec inp st else p₂.exec inp st
      (st1, 1 + cond.ops + s1, max cm m1) := rfl

theorem exec_forRange (rIdx : ℕ) (bound : RAMExpr) (body : RAMProg)
    (inp : RAMInput) (st : RAMState) :
    (RAMProg.forRange rIdx bound body).exec inp st =
      let n := bound.eval inp st.regs
      let bm := bound.maxVal inp st.regs
      let (st1, s1, m1) := execFor rIdx (body.exec inp) n 0 st
      (st1, 1 + bound.ops + s1, max bm m1) := rfl

theorem exec_whileFuel (fuel cond : RAMExpr) (body : RAMProg)
    (inp : RAMInput) (st : RAMState) :
    (RAMProg.whileFuel fuel cond body).exec inp st =
      let f := fuel.eval inp st.regs
      let fm := fuel.maxVal inp st.regs
      let (st1, s1, m1) := execWhile cond inp (body.exec inp) f st
      (st1, 1 + fuel.ops + s1, max fm m1) := rfl

/-- Helper sequencing combinator over a list of programs. -/
@[expose] def seqList : List RAMProg → RAMProg
  | [] => .skip
  | [p] => p
  | p :: ps => .seq p (seqList ps)

@[simp] theorem seqList_nil : seqList [] = .skip := rfl
@[simp] theorem seqList_singleton (p : RAMProg) : seqList [p] = p := rfl
@[simp] theorem seqList_cons_cons (p₁ p₂ : RAMProg) (ps : List RAMProg) :
    seqList (p₁ :: p₂ :: ps) = .seq p₁ (seqList (p₂ :: ps)) := rfl

/-! ### Input-Read Tracking and Pigeonhole Indistinguishability -/

/-- Input cells `(b, i)` read during `execFor`. -/
@[expose] def readsFor (rIdx : ℕ) (runBody : RAMState → RAMState × ℕ × ℕ)
    (readsBody : RAMState → Finset (ℕ × ℕ)) : ℕ → ℕ → RAMState → Finset (ℕ × ℕ)
  | 0, _, _ => ∅
  | rem + 1, i, st =>
    let st0 := st.setReg rIdx i
    let st1 := (runBody st0).1
    readsBody st0 ∪ readsFor rIdx runBody readsBody rem (i + 1) st1

/-- Input cells `(b, i)` read during `execWhile`. -/
@[expose] def readsWhile (cond : RAMExpr) (inp : RAMInput)
    (runBody : RAMState → RAMState × ℕ × ℕ)
    (readsBody : RAMState → Finset (ℕ × ℕ)) : ℕ → RAMState → Finset (ℕ × ℕ)
  | 0, _ => ∅
  | f + 1, st =>
    if cond.eval inp st.regs = 0 then ∅
    else
      let st1 := (runBody st).1
      readsBody st ∪ readsWhile cond inp runBody readsBody f st1

/-- Finite set of all read-only input coordinates `(b, i)` queried during `p.exec inp st`. -/
@[expose] def reads : RAMProg → RAMInput → RAMState → Finset (ℕ × ℕ)
  | .skip, _, _ => ∅
  | .assign _ _, _, _ => ∅
  | .readIn _ b idx, inp, st => {(b, idx.eval inp st.regs)}
  | .load _ _ _, _, _ => ∅
  | .store _ _ _, _, _ => ∅
  | .seq p₁ p₂, inp, st => p₁.reads inp st ∪ p₂.reads inp (p₁.exec inp st).1
  | .ite cond p₁ p₂, inp, st =>
    if cond.eval inp st.regs ≠ 0 then p₁.reads inp st else p₂.reads inp st
  | .forRange rIdx bound body, inp, st =>
    readsFor rIdx (body.exec inp) (body.reads inp) (bound.eval inp st.regs) 0 st
  | .whileFuel fuel cond body, inp, st =>
    readsWhile cond inp (body.exec inp) (body.reads inp) (fuel.eval inp st.regs) st

private theorem card_readsFor_le (rIdx : ℕ) (runBody : RAMState → RAMState × ℕ × ℕ)
    (readsBody : RAMState → Finset (ℕ × ℕ))
    (hbody : ∀ st, (readsBody st).card ≤ (runBody st).2.1) :
    ∀ rem i st, (readsFor rIdx runBody readsBody rem i st).card ≤
      (execFor rIdx runBody rem i st).2.1
  | 0, _, _ => by simp [readsFor, execFor]
  | rem + 1, i, st => by
    dsimp only [readsFor, execFor]
    have h1 := Finset.card_union_le (readsBody (st.setReg rIdx i))
      (readsFor rIdx runBody readsBody rem (i + 1) (runBody (st.setReg rIdx i)).1)
    have h2 := hbody (st.setReg rIdx i)
    have h3 := card_readsFor_le rIdx runBody readsBody hbody rem (i + 1)
      (runBody (st.setReg rIdx i)).1
    exact h1.trans ((Nat.add_le_add h2 h3).trans (by
      change (runBody (st.setReg rIdx i)).2.1 +
        (execFor rIdx runBody rem (i + 1) (runBody (st.setReg rIdx i)).1).2.1 ≤
        1 + (runBody (st.setReg rIdx i)).2.1 +
        (execFor rIdx runBody rem (i + 1) (runBody (st.setReg rIdx i)).1).2.1
      omega))

private theorem card_readsWhile_le (cond : RAMExpr) (inp : RAMInput)
    (runBody : RAMState → RAMState × ℕ × ℕ)
    (readsBody : RAMState → Finset (ℕ × ℕ))
    (hbody : ∀ st, (readsBody st).card ≤ (runBody st).2.1) :
    ∀ f st, (readsWhile cond inp runBody readsBody f st).card ≤
      (execWhile cond inp runBody f st).2.1
  | 0, _ => by simp [readsWhile, execWhile]
  | f + 1, st => by
    dsimp only [readsWhile, execWhile]
    split_ifs with hc
    · simp
    · dsimp only
      have h1 := Finset.card_union_le (readsBody st)
        (readsWhile cond inp runBody readsBody f (runBody st).1)
      have h2 := hbody st
      have h3 := card_readsWhile_le cond inp runBody readsBody hbody f (runBody st).1
      exact h1.trans ((Nat.add_le_add h2 h3).trans (by
        change (runBody st).2.1 + (execWhile cond inp runBody f (runBody st).1).2.1 ≤
          1 + cond.ops + (runBody st).2.1 + (execWhile cond inp runBody f (runBody st).1).2.1
        omega))

/-- A program reading `inp` queries at most as many distinct input cells as steps it executes. -/
theorem card_reads_le_steps (p : RAMProg) (inp : RAMInput) (st : RAMState) :
    (p.reads inp st).card ≤ (p.exec inp st).2.1 := by
  induction p generalizing st with
  | skip => simp [reads, exec]
  | assign _ _ => simp [reads, exec]
  | readIn _ _ _ => simp [reads, exec]
  | load _ _ _ => simp [reads, exec]
  | store _ _ _ => simp [reads, exec]
  | seq p₁ p₂ ih₁ ih₂ =>
    dsimp only [reads, exec]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (ih₁ st) (ih₂ (p₁.exec inp st).1))
  | ite cond p₁ p₂ ih₁ ih₂ =>
    dsimp only [reads, exec]
    split_ifs with hc
    · exact (ih₁ st).trans (Nat.le_add_left _ _)
    · exact (ih₂ st).trans (Nat.le_add_left _ _)
  | forRange rIdx bound body ih =>
    dsimp only [reads, exec]
    exact (card_readsFor_le rIdx (body.exec inp) (body.reads inp) ih
      (bound.eval inp st.regs) 0 st).trans (Nat.le_add_left _ _)
  | whileFuel fuel cond body ih =>
    dsimp only [reads, exec]
    exact (card_readsWhile_le cond inp (body.exec inp) (body.reads inp) ih
      (fuel.eval inp st.regs) st).trans (Nat.le_add_left _ _)

private theorem execFor_eq_of_agree {rIdx : ℕ}
    {run₁ run₂ : RAMState → RAMState × ℕ × ℕ}
    {reads₁ : RAMState → Finset (ℕ × ℕ)}
    {inp₁ inp₂ : RAMInput}
    (hbody : ∀ st, (∀ q ∈ reads₁ st, inp₁.read q.1 q.2 = inp₂.read q.1 q.2) →
      run₁ st = run₂ st) :
    ∀ rem i st,
      (∀ q ∈ readsFor rIdx run₁ reads₁ rem i st, inp₁.read q.1 q.2 = inp₂.read q.1 q.2) →
      execFor rIdx run₁ rem i st = execFor rIdx run₂ rem i st
  | 0, _, _, _ => rfl
  | rem + 1, i, st, hagree => by
    simp only [readsFor, Finset.mem_union] at hagree
    have hb : run₁ (st.setReg rIdx i) = run₂ (st.setReg rIdx i) :=
      hbody _ (fun q hq ↦ hagree q (Or.inl hq))
    have hr := execFor_eq_of_agree hbody rem (i + 1) (run₁ (st.setReg rIdx i)).1
      (fun q hq ↦ hagree q (Or.inr hq))
    simp only [execFor, hb] at hr ⊢
    rw [hr]

private theorem execWhile_eq_of_agree {cond : RAMExpr} {inp₁ inp₂ : RAMInput}
    (hlen : ∀ b, inp₁.bankLen b = inp₂.bankLen b)
    {run₁ run₂ : RAMState → RAMState × ℕ × ℕ}
    {reads₁ : RAMState → Finset (ℕ × ℕ)}
    (hbody : ∀ st, (∀ q ∈ reads₁ st, inp₁.read q.1 q.2 = inp₂.read q.1 q.2) →
      run₁ st = run₂ st) :
    ∀ f st,
      (∀ q ∈ readsWhile cond inp₁ run₁ reads₁ f st, inp₁.read q.1 q.2 = inp₂.read q.1 q.2) →
      execWhile cond inp₁ run₁ f st = execWhile cond inp₂ run₂ f st
  | 0, _, _ => rfl
  | f + 1, st, hagree => by
    have hce : cond.eval inp₁ st.regs = cond.eval inp₂ st.regs :=
      cond.eval_congr_inp hlen st.regs
    have hcm : cond.maxVal inp₁ st.regs = cond.maxVal inp₂ st.regs :=
      cond.maxVal_congr_inp hlen st.regs
    simp only [readsWhile] at hagree
    simp only [execWhile, ← hce, ← hcm]
    split_ifs with hc
    · rfl
    · simp only [hc, ↓reduceIte, Finset.mem_union] at hagree
      have hb : run₁ st = run₂ st := hbody st (fun q hq ↦ hagree q (Or.inl hq))
      have hr := execWhile_eq_of_agree hlen hbody f (run₁ st).1
        (fun q hq ↦ hagree q (Or.inr hq))
      rw [hb] at hr ⊢
      rw [hr]

/-- Pigeonhole indistinguishability: if two inputs have identical bank lengths and agree on every
cell queried during `p.exec inp₁ st`, then `p` produces identical execution traces on both. -/
theorem exec_eq_of_agree_on_reads (p : RAMProg) (inp₁ inp₂ : RAMInput)
    (hlen : ∀ b, inp₁.bankLen b = inp₂.bankLen b) (st : RAMState)
    (hagree : ∀ q ∈ p.reads inp₁ st, inp₁.read q.1 q.2 = inp₂.read q.1 q.2) :
    p.exec inp₁ st = p.exec inp₂ st := by
  induction p generalizing st with
  | skip => rfl
  | assign r e =>
    simp only [exec, e.eval_congr_inp hlen, e.maxVal_congr_inp hlen]
  | readIn r b idx =>
    simp only [reads, Finset.mem_singleton] at hagree
    have hcell := hagree (b, idx.eval inp₁ st.regs) rfl
    simp only [exec, idx.eval_congr_inp hlen, idx.maxVal_congr_inp hlen]
    rw [← idx.eval_congr_inp hlen, hcell, idx.eval_congr_inp hlen]
  | load r bank addr =>
    simp only [exec, bank.eval_congr_inp hlen, bank.maxVal_congr_inp hlen,
      addr.eval_congr_inp hlen, addr.maxVal_congr_inp hlen]
  | store bank addr val =>
    simp only [exec, bank.eval_congr_inp hlen, bank.maxVal_congr_inp hlen,
      addr.eval_congr_inp hlen, addr.maxVal_congr_inp hlen,
      val.eval_congr_inp hlen, val.maxVal_congr_inp hlen]
  | seq p₁ p₂ ih₁ ih₂ =>
    simp only [reads, Finset.mem_union] at hagree
    have h1 := ih₁ st (fun q hq ↦ hagree q (Or.inl hq))
    have h2 := ih₂ (p₁.exec inp₁ st).1 (fun q hq ↦ hagree q (Or.inr hq))
    simp only [exec, h1] at h2 ⊢
    rw [h2]
  | ite cond p₁ p₂ ih₁ ih₂ =>
    simp only [reads] at hagree
    simp only [exec, cond.eval_congr_inp hlen, cond.maxVal_congr_inp hlen]
    split_ifs with hc
    · rw [← cond.eval_congr_inp hlen] at hc
      have hagree' : ∀ q ∈ p₁.reads inp₁ st, inp₁.read q.1 q.2 = inp₂.read q.1 q.2 := by
        intro q hq; exact hagree q (by simpa [hc] using hq)
      rw [ih₁ st hagree']
    · rw [← cond.eval_congr_inp hlen] at hc
      have hagree' : ∀ q ∈ p₂.reads inp₁ st, inp₁.read q.1 q.2 = inp₂.read q.1 q.2 := by
        intro q hq; exact hagree q (by simpa [hc] using hq)
      rw [ih₂ st hagree']
  | forRange rIdx bound body ih =>
    simp only [reads] at hagree
    simp only [exec, bound.eval_congr_inp hlen, bound.maxVal_congr_inp hlen]
    rw [← bound.eval_congr_inp hlen]
    rw [execFor_eq_of_agree ih (bound.eval inp₁ st.regs) 0 st hagree]
  | whileFuel fuel cond body ih =>
    simp only [reads] at hagree
    simp only [exec, fuel.eval_congr_inp hlen, fuel.maxVal_congr_inp hlen]
    rw [← fuel.eval_congr_inp hlen]
    rw [execWhile_eq_of_agree hlen ih (fuel.eval inp₁ st.regs) st hagree]

/-! ### Register Shifting, Memory Slicing, and Input Redirection Combinators -/

/-- Strict upper bound on all register indices read or written by `p`. -/
@[expose] def regBound : RAMProg → ℕ
  | .skip => 0
  | .assign r e => max (r + 1) e.regBound
  | .readIn r _ idx => max (r + 1) idx.regBound
  | .load r bank addr => max (r + 1) (max bank.regBound addr.regBound)
  | .store bank addr val => max bank.regBound (max addr.regBound val.regBound)
  | .seq p₁ p₂ => max p₁.regBound p₂.regBound
  | .ite cond p₁ p₂ => max cond.regBound (max p₁.regBound p₂.regBound)
  | .forRange rIdx bound body => max (rIdx + 1) (max bound.regBound body.regBound)
  | .whileFuel fuel cond body => max fuel.regBound (max cond.regBound body.regBound)

@[simp] theorem regBound_skip : RAMProg.skip.regBound = 0 := rfl
@[simp] theorem regBound_assign (r : ℕ) (e : RAMExpr) :
    (RAMProg.assign r e).regBound = max (r + 1) e.regBound := rfl
@[simp] theorem regBound_readIn (r b : ℕ) (idx : RAMExpr) :
    (RAMProg.readIn r b idx).regBound = max (r + 1) idx.regBound := rfl
@[simp] theorem regBound_load (r : ℕ) (bank addr : RAMExpr) :
    (RAMProg.load r bank addr).regBound = max (r + 1) (max bank.regBound addr.regBound) := rfl
@[simp] theorem regBound_store (bank addr val : RAMExpr) :
    (RAMProg.store bank addr val).regBound =
      max bank.regBound (max addr.regBound val.regBound) := rfl
@[simp] theorem regBound_seq (p₁ p₂ : RAMProg) :
    (RAMProg.seq p₁ p₂).regBound = max p₁.regBound p₂.regBound := rfl
@[simp] theorem regBound_ite (c : RAMExpr) (p₁ p₂ : RAMProg) :
    (RAMProg.ite c p₁ p₂).regBound = max c.regBound (max p₁.regBound p₂.regBound) := rfl
@[simp] theorem regBound_forRange (rIdx : ℕ) (b : RAMExpr) (body : RAMProg) :
    (RAMProg.forRange rIdx b body).regBound = max (rIdx + 1) (max b.regBound body.regBound) := rfl
@[simp] theorem regBound_whileFuel (f c : RAMExpr) (body : RAMProg) :
    (RAMProg.whileFuel f c body).regBound = max f.regBound (max c.regBound body.regBound) := rfl

/-- Shift all register indices in `p` upward by `off`, leaving memory untouched. -/
@[expose] def shiftRegs (off : ℕ) : RAMProg → RAMProg
  | .skip => .skip
  | .assign r e => .assign (off + r) (e.shiftRegs off)
  | .readIn r b idx => .readIn (off + r) b (idx.shiftRegs off)
  | .load r bank addr => .load (off + r) (bank.shiftRegs off) (addr.shiftRegs off)
  | .store bank addr val => .store (bank.shiftRegs off) (addr.shiftRegs off) (val.shiftRegs off)
  | .seq p₁ p₂ => .seq (p₁.shiftRegs off) (p₂.shiftRegs off)
  | .ite cond p₁ p₂ => .ite (cond.shiftRegs off) (p₁.shiftRegs off) (p₂.shiftRegs off)
  | .forRange rIdx bound body =>
    .forRange (off + rIdx) (bound.shiftRegs off) (body.shiftRegs off)
  | .whileFuel fuel cond body =>
    .whileFuel (fuel.shiftRegs off) (cond.shiftRegs off) (body.shiftRegs off)

@[simp] theorem shiftRegs_skip (off : ℕ) : RAMProg.skip.shiftRegs off = .skip := rfl
@[simp] theorem shiftRegs_assign (off r : ℕ) (e : RAMExpr) :
    (RAMProg.assign r e).shiftRegs off = .assign (off + r) (e.shiftRegs off) := rfl
@[simp] theorem shiftRegs_readIn (off r b : ℕ) (idx : RAMExpr) :
    (RAMProg.readIn r b idx).shiftRegs off = .readIn (off + r) b (idx.shiftRegs off) := rfl
@[simp] theorem shiftRegs_load (off r : ℕ) (bk a : RAMExpr) :
    (RAMProg.load r bk a).shiftRegs off =
      .load (off + r) (bk.shiftRegs off) (a.shiftRegs off) := rfl
@[simp] theorem shiftRegs_store (off : ℕ) (bk a v : RAMExpr) :
    (RAMProg.store bk a v).shiftRegs off =
      .store (bk.shiftRegs off) (a.shiftRegs off) (v.shiftRegs off) := rfl
@[simp] theorem shiftRegs_seq (off : ℕ) (p₁ p₂ : RAMProg) :
    (RAMProg.seq p₁ p₂).shiftRegs off = .seq (p₁.shiftRegs off) (p₂.shiftRegs off) := rfl
@[simp] theorem shiftRegs_ite (off : ℕ) (c : RAMExpr) (p₁ p₂ : RAMProg) :
    (RAMProg.ite c p₁ p₂).shiftRegs off =
      .ite (c.shiftRegs off) (p₁.shiftRegs off) (p₂.shiftRegs off) := rfl
@[simp] theorem shiftRegs_forRange (off rIdx : ℕ) (b : RAMExpr) (body : RAMProg) :
    (RAMProg.forRange rIdx b body).shiftRegs off =
      .forRange (off + rIdx) (b.shiftRegs off) (body.shiftRegs off) := rfl
@[simp] theorem shiftRegs_whileFuel (off : ℕ) (f c : RAMExpr) (body : RAMProg) :
    (RAMProg.whileFuel f c body).shiftRegs off =
      .whileFuel (f.shiftRegs off) (c.shiftRegs off) (body.shiftRegs off) := rfl

/-- Relocate every workspace memory bank `b` in `p` to `Nat.pair sliceExpr b`. -/
@[expose] def sliceMem (sliceExpr : RAMExpr) : RAMProg → RAMProg
  | .skip => .skip
  | .assign r e => .assign r e
  | .readIn r b idx => .readIn r b idx
  | .load r bank addr => .load r (.binOp .pair sliceExpr bank) addr
  | .store bank addr val => .store (.binOp .pair sliceExpr bank) addr val
  | .seq p₁ p₂ => .seq (p₁.sliceMem sliceExpr) (p₂.sliceMem sliceExpr)
  | .ite cond p₁ p₂ => .ite cond (p₁.sliceMem sliceExpr) (p₂.sliceMem sliceExpr)
  | .forRange rIdx bound body => .forRange rIdx bound (body.sliceMem sliceExpr)
  | .whileFuel fuel cond body => .whileFuel fuel cond (body.sliceMem sliceExpr)

@[simp] theorem sliceMem_skip (s : RAMExpr) : RAMProg.skip.sliceMem s = .skip := rfl
@[simp] theorem sliceMem_assign (s : RAMExpr) (r : ℕ) (e : RAMExpr) :
    (RAMProg.assign r e).sliceMem s = .assign r e := rfl
@[simp] theorem sliceMem_readIn (s : RAMExpr) (r b : ℕ) (idx : RAMExpr) :
    (RAMProg.readIn r b idx).sliceMem s = .readIn r b idx := rfl
@[simp] theorem sliceMem_load (s : RAMExpr) (r : ℕ) (bk a : RAMExpr) :
    (RAMProg.load r bk a).sliceMem s = .load r (.binOp .pair s bk) a := rfl
@[simp] theorem sliceMem_store (s bk a v : RAMExpr) :
    (RAMProg.store bk a v).sliceMem s = .store (.binOp .pair s bk) a v := rfl
@[simp] theorem sliceMem_seq (s : RAMExpr) (p₁ p₂ : RAMProg) :
    (RAMProg.seq p₁ p₂).sliceMem s = .seq (p₁.sliceMem s) (p₂.sliceMem s) := rfl
@[simp] theorem sliceMem_ite (s c : RAMExpr) (p₁ p₂ : RAMProg) :
    (RAMProg.ite c p₁ p₂).sliceMem s = .ite c (p₁.sliceMem s) (p₂.sliceMem s) := rfl
@[simp] theorem sliceMem_forRange (s : RAMExpr) (rIdx : ℕ) (b : RAMExpr) (body : RAMProg) :
    (RAMProg.forRange rIdx b body).sliceMem s = .forRange rIdx b (body.sliceMem s) := rfl
@[simp] theorem sliceMem_whileFuel (s f c : RAMExpr) (body : RAMProg) :
    (RAMProg.whileFuel f c body).sliceMem s = .whileFuel f c (body.sliceMem s) := rfl

/-- Redirect read-only input queries in `p` to registers `lenReg b` and memory banks `inBank b`. -/
@[expose] def redirectIn (lenReg : ℕ → ℕ) (inBank : ℕ → RAMExpr) : RAMProg → RAMProg
  | .skip => .skip
  | .assign r e => .assign r (e.redirectIn lenReg)
  | .readIn r b idx => .load r (inBank b) (idx.redirectIn lenReg)
  | .load r bank addr => .load r (bank.redirectIn lenReg) (addr.redirectIn lenReg)
  | .store bank addr val =>
    .store (bank.redirectIn lenReg) (addr.redirectIn lenReg) (val.redirectIn lenReg)
  | .seq p₁ p₂ => .seq (p₁.redirectIn lenReg inBank) (p₂.redirectIn lenReg inBank)
  | .ite cond p₁ p₂ =>
    .ite (cond.redirectIn lenReg) (p₁.redirectIn lenReg inBank) (p₂.redirectIn lenReg inBank)
  | .forRange rIdx bound body =>
    .forRange rIdx (bound.redirectIn lenReg) (body.redirectIn lenReg inBank)
  | .whileFuel fuel cond body =>
    .whileFuel (fuel.redirectIn lenReg) (cond.redirectIn lenReg) (body.redirectIn lenReg inBank)

@[simp] theorem redirectIn_skip (lr : ℕ → ℕ) (ib : ℕ → RAMExpr) :
    RAMProg.skip.redirectIn lr ib = .skip := rfl
@[simp] theorem redirectIn_assign (lr : ℕ → ℕ) (ib : ℕ → RAMExpr) (r : ℕ) (e : RAMExpr) :
    (RAMProg.assign r e).redirectIn lr ib = .assign r (e.redirectIn lr) := rfl
@[simp] theorem redirectIn_readIn (lr : ℕ → ℕ) (ib : ℕ → RAMExpr) (r b : ℕ) (idx : RAMExpr) :
    (RAMProg.readIn r b idx).redirectIn lr ib = .load r (ib b) (idx.redirectIn lr) := rfl
@[simp] theorem redirectIn_load (lr : ℕ → ℕ) (ib : ℕ → RAMExpr) (r : ℕ) (bk a : RAMExpr) :
    (RAMProg.load r bk a).redirectIn lr ib = .load r (bk.redirectIn lr) (a.redirectIn lr) := rfl
@[simp] theorem redirectIn_store (lr : ℕ → ℕ) (ib : ℕ → RAMExpr) (bk a v : RAMExpr) :
    (RAMProg.store bk a v).redirectIn lr ib =
      .store (bk.redirectIn lr) (a.redirectIn lr) (v.redirectIn lr) := rfl
@[simp] theorem redirectIn_seq (lr : ℕ → ℕ) (ib : ℕ → RAMExpr) (p₁ p₂ : RAMProg) :
    (RAMProg.seq p₁ p₂).redirectIn lr ib =
      .seq (p₁.redirectIn lr ib) (p₂.redirectIn lr ib) := rfl
@[simp] theorem redirectIn_ite (lr : ℕ → ℕ) (ib : ℕ → RAMExpr) (c : RAMExpr) (p₁ p₂ : RAMProg) :
    (RAMProg.ite c p₁ p₂).redirectIn lr ib =
      .ite (c.redirectIn lr) (p₁.redirectIn lr ib) (p₂.redirectIn lr ib) := rfl
@[simp] theorem redirectIn_forRange (lr : ℕ → ℕ) (ib : ℕ → RAMExpr) (rIdx : ℕ)
    (b : RAMExpr) (body : RAMProg) :
    (RAMProg.forRange rIdx b body).redirectIn lr ib =
      .forRange rIdx (b.redirectIn lr) (body.redirectIn lr ib) := rfl
@[simp] theorem redirectIn_whileFuel (lr : ℕ → ℕ) (ib : ℕ → RAMExpr) (f c : RAMExpr)
    (body : RAMProg) :
    (RAMProg.whileFuel f c body).redirectIn lr ib =
      .whileFuel (f.redirectIn lr) (c.redirectIn lr) (body.redirectIn lr ib) := rfl

/-- Combined black-box embedding: shift `p`'s registers above `rOff`, redirect its input banks to
registers `lenReg` and banks `inBank`, and isolate its own workspace memory inside slice
`sliceExpr`. -/
@[expose] def embedSub (rOff : ℕ) (sliceExpr : RAMExpr) (lenReg : ℕ → ℕ)
    (inBank : ℕ → RAMExpr) (p : RAMProg) : RAMProg :=
  ((p.shiftRegs rOff).sliceMem sliceExpr).redirectIn lenReg inBank

theorem embedSub_eq (rOff : ℕ) (sliceExpr : RAMExpr) (lenReg : ℕ → ℕ)
    (inBank : ℕ → RAMExpr) (p : RAMProg) :
    p.embedSub rOff sliceExpr lenReg inBank =
      ((p.shiftRegs rOff).sliceMem sliceExpr).redirectIn lenReg inBank := rfl

private theorem le_sq_add_two {a M : ℕ} (h : a ≤ M + 2) : a ≤ (M + 2) ^ 2 := by
  nlinarith

private theorem le_sq_add_two_of_two_mul {a M : ℕ} (h : a ≤ 2 * M) : a ≤ (M + 2) ^ 2 := by
  nlinarith

private theorem execFor_embedSub_aux {rOff : ℕ} {sliceVal : ℕ}
    {inp₁ : RAMInput} {rIdx : ℕ}
    {run₁ run₂ : RAMState → RAMState × ℕ × ℕ}
    (inv : RAMState → RAMState → Prop)
    (hstep : ∀ i st₁ st₂, inv st₁ st₂ →
      let st₁' := st₁.setReg rIdx i
      let st₂' := st₂.setReg (rOff + rIdx) i
      let (t₁, s₁, m₁) := run₁ st₁'
      let (t₂, s₂, m₂) := run₂ st₂'
      inv t₁ t₂ ∧ s₂ ≤ 3 * s₁ ∧ m₂ ≤ (max (max sliceVal m₁) (inp₁.baseBound + 1) + 2) ^ 2) :
    ∀ rem i st₁ st₂, inv st₁ st₂ →
      let (t₁, s₁, m₁) := execFor rIdx run₁ rem i st₁
      let (t₂, s₂, m₂) := execFor (rOff + rIdx) run₂ rem i st₂
      inv t₁ t₂ ∧ s₂ ≤ 3 * s₁ ∧
        m₂ ≤ (max (max sliceVal m₁) (inp₁.baseBound + 1) + 2) ^ 2
  | 0, _, st₁, st₂, hinv => ⟨hinv, le_rfl, Nat.zero_le _⟩
  | rem + 1, i, st₁, st₂, hinv => by
    dsimp only [execFor]
    have hs := hstep i st₁ st₂ hinv
    rcases hs with ⟨hinv1, hs1, hm1⟩
    have hr := execFor_embedSub_aux inv hstep rem (i + 1)
      (run₁ (st₁.setReg rIdx i)).1 (run₂ (st₂.setReg (rOff + rIdx) i)).1 hinv1
    rcases hr with ⟨hinv2, hs2, hm2⟩
    refine ⟨hinv2, by omega, ?_⟩
    refine max_le (le_sq_add_two (by omega)) (max_le ?_ ?_)
    · exact hm1.trans (Nat.pow_le_pow_left (by omega) 2)
    · exact hm2.trans (Nat.pow_le_pow_left (by omega) 2)

private theorem execWhile_embedSub_aux {sliceVal : ℕ}
    {cond₁ cond₂ : RAMExpr} {inp₁ inp₂ : RAMInput}
    {run₁ run₂ : RAMState → RAMState × ℕ × ℕ}
    (inv : RAMState → RAMState → Prop)
    (hcond : ∀ st₁ st₂, inv st₁ st₂ →
      cond₂.eval inp₂ st₂.regs = cond₁.eval inp₁ st₁.regs ∧
      cond₂.maxVal inp₂ st₂.regs = cond₁.maxVal inp₁ st₁.regs ∧
      cond₂.ops = cond₁.ops)
    (hstep : ∀ st₁ st₂, inv st₁ st₂ →
      let (t₁, s₁, m₁) := run₁ st₁
      let (t₂, s₂, m₂) := run₂ st₂
      inv t₁ t₂ ∧ s₂ ≤ 3 * s₁ ∧ m₂ ≤ (max (max sliceVal m₁) (inp₁.baseBound + 1) + 2) ^ 2) :
    ∀ f st₁ st₂, inv st₁ st₂ →
      let (t₁, s₁, m₁) := execWhile cond₁ inp₁ run₁ f st₁
      let (t₂, s₂, m₂) := execWhile cond₂ inp₂ run₂ f st₂
      inv t₁ t₂ ∧ s₂ ≤ 3 * s₁ ∧
        m₂ ≤ (max (max sliceVal m₁) (inp₁.baseBound + 1) + 2) ^ 2
  | 0, st₁, st₂, hinv => ⟨hinv, le_rfl, Nat.zero_le _⟩
  | f + 1, st₁, st₂, hinv => by
    obtain ⟨hce, hcm, hco⟩ := hcond st₁ st₂ hinv
    dsimp only [execWhile]
    rw [hce, hcm, hco]
    split_ifs with hc
    · exact ⟨hinv, by omega, le_sq_add_two (by omega)⟩
    · have hs := hstep st₁ st₂ hinv
      rcases hs with ⟨hinv1, hs1, hm1⟩
      have hr := execWhile_embedSub_aux inv hcond hstep f (run₁ st₁).1 (run₂ st₂).1 hinv1
      rcases hr with ⟨hinv2, hs2, hm2⟩
      refine ⟨hinv2, by omega, max_le (le_sq_add_two (by omega)) (max_le ?_ ?_)⟩
      · exact hm1.trans (Nat.pow_le_pow_left (by omega) 2)
      · exact hm2.trans (Nat.pow_le_pow_left (by omega) 2)

/-- Frame-preserving simulation theorem for `embedSub`: embedding any program `p` above register
offset `rOff` inside memory slice `sliceVal` (held in register `rSlice < rOff`) with redirected
input lengths in `lenReg b < rOff` and input data in banks `inBank b` (whose bank numbers differ
from `Nat.pair sliceVal _`) simulates `p.exec inp₁ st₁` faithfully in at most `3 * steps` steps,
leaving all caller registers `< rOff` and all memory outside slice `sliceVal` completely intact. -/
theorem exec_embedSub (p : RAMProg) (rOff rSlice : ℕ) (hrSlice : rSlice < rOff)
    (lenReg : ℕ → ℕ) (hlenReg : ∀ b, lenReg b < rOff)
    (inBankReg : ℕ → ℕ) (hinBankReg : ∀ b, inBankReg b < rOff)
    (inp₁ inp₂ : RAMInput) (st₁ st₂ : RAMState)
    (hregs : ∀ r, st₂.regs (rOff + r) = st₁.regs r)
    (hmem : ∀ b a, st₂.mem (Nat.pair (st₂.regs rSlice) b) a = st₁.mem b a)
    (hlen : ∀ b, st₂.regs (lenReg b) = inp₁.bankLen b)
    (hinData : ∀ b a, st₂.mem (st₂.regs (inBankReg b)) a = inp₁.read b a)
    (hdisj : ∀ b b', st₂.regs (inBankReg b) ≠ Nat.pair (st₂.regs rSlice) b')
    (hinBankBound : ∀ b, st₂.regs (inBankReg b) ≤ st₂.regs rSlice + inp₁.baseBound) :
    let sliceVal := st₂.regs rSlice
    let emb := p.embedSub rOff (.reg rSlice) lenReg (fun b ↦ .reg (inBankReg b))
    let (t₁, s₁, m₁) := p.exec inp₁ st₁
    let (t₂, s₂, m₂) := emb.exec inp₂ st₂
    (∀ r, t₂.regs (rOff + r) = t₁.regs r) ∧
    (∀ r < rOff, t₂.regs r = st₂.regs r) ∧
    (∀ b a, t₂.mem (Nat.pair sliceVal b) a = t₁.mem b a) ∧
    (∀ b a, (∀ b', b ≠ Nat.pair sliceVal b') → t₂.mem b a = st₂.mem b a) ∧
    s₂ ≤ 3 * s₁ ∧
    m₂ ≤ (max (max sliceVal m₁) (inp₁.baseBound + 1) + 2) ^ 2 := by
  set sliceVal := st₂.regs rSlice
  let Inv : RAMState → RAMState → Prop := fun a₁ a₂ ↦
    (∀ r, a₂.regs (rOff + r) = a₁.regs r) ∧
    (∀ r < rOff, a₂.regs r = st₂.regs r) ∧
    (∀ b a, a₂.mem (Nat.pair sliceVal b) a = a₁.mem b a) ∧
    (∀ b a, (∀ b', b ≠ Nat.pair sliceVal b') → a₂.mem b a = st₂.mem b a)
  have hev : ∀ (e : RAMExpr) (a₁ a₂ : RAMState), Inv a₁ a₂ →
      ((e.shiftRegs rOff).redirectIn lenReg).eval inp₂ a₂.regs = e.eval inp₁ a₁.regs := by
    intro e a₁ a₂ ⟨hr, hfr, _, _⟩
    rw [RAMExpr.eval_redirectIn _ _ inp₁ inp₂ _ (fun b ↦ (hfr _ (hlenReg b)).trans (hlen b)),
      RAMExpr.eval_shiftRegs]
    congr 1; funext x; exact hr x
  have hmv : ∀ (e : RAMExpr) (a₁ a₂ : RAMState), Inv a₁ a₂ →
      ((e.shiftRegs rOff).redirectIn lenReg).maxVal inp₂ a₂.regs = e.maxVal inp₁ a₁.regs := by
    intro e a₁ a₂ ⟨hr, hfr, _, _⟩
    rw [RAMExpr.maxVal_redirectIn _ _ inp₁ inp₂ _ (fun b ↦ (hfr _ (hlenReg b)).trans (hlen b)),
      RAMExpr.maxVal_shiftRegs]
    congr 1; funext x; exact hr x
  suffices h : ∀ (q : RAMProg) (a₁ a₂ : RAMState), Inv a₁ a₂ →
      let emb := q.embedSub rOff (.reg rSlice) lenReg (fun b ↦ .reg (inBankReg b))
      let (t₁, s₁, m₁) := q.exec inp₁ a₁
      let (t₂, s₂, m₂) := emb.exec inp₂ a₂
      Inv t₁ t₂ ∧ s₂ ≤ 3 * s₁ ∧
        m₂ ≤ (max (max sliceVal m₁) (inp₁.baseBound + 1) + 2) ^ 2 by
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ :=
      h p st₁ st₂ ⟨hregs, fun _ _ ↦ rfl, hmem, fun _ _ _ ↦ rfl⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  intro q
  induction q with
  | skip => intro a₁ a₂ hinv; exact ⟨hinv, le_rfl, Nat.zero_le _⟩
  | assign r e =>
    intro a₁ a₂ hinv; have ⟨hr, hfr, hm, hfm⟩ := hinv
    dsimp only [embedSub, shiftRegs, sliceMem, redirectIn, exec]
    rw [hev e a₁ a₂ hinv, hmv e a₁ a₂ hinv, RAMExpr.ops_redirectIn, RAMExpr.ops_shiftRegs]
    refine ⟨⟨?_, ?_, hm, hfm⟩, by omega, le_sq_add_two (by omega)⟩
    · intro x; by_cases hx : x = r
      · subst hx; simp
      · simp [hx, hr x]
    · intro x hx; have hne : x ≠ rOff + r := by omega
      simp [hne, hfr x hx]
  | readIn r b idx =>
    intro a₁ a₂ hinv; have ⟨hr, hfr, hm, hfm⟩ := hinv
    have hbank_reg : a₂.regs (inBankReg b) = st₂.regs (inBankReg b) :=
      hfr (inBankReg b) (hinBankReg b)
    have hmem_read : a₂.mem (a₂.regs (inBankReg b)) (idx.eval inp₁ a₁.regs) =
        inp₁.read b (idx.eval inp₁ a₁.regs) := by
      rw [hbank_reg, hfm _ _ (fun b' ↦ hdisj b b'), hinData]
    dsimp only [embedSub, shiftRegs, sliceMem, redirectIn, exec]
    rw [RAMExpr.eval_reg, hev idx a₁ a₂ hinv, hmem_read, RAMExpr.ops_reg, RAMExpr.ops_redirectIn,
      RAMExpr.ops_shiftRegs, RAMExpr.maxVal, hmv idx a₁ a₂ hinv, hbank_reg]
    refine ⟨⟨?_, ?_, hm, hfm⟩, by omega, ?_⟩
    · intro x; by_cases hx : x = r
      · subst hx; simp
      · simp [hx, hr x]
    · intro x hx; have hne : x ≠ rOff + r := by omega
      simp [hne, hfr x hx]
    · have hb_le := hinBankBound b
      refine max_le (max_le (le_sq_add_two_of_two_mul (by omega)) (le_sq_add_two (by omega)))
        (le_sq_add_two (by omega))
  | load r bank addr =>
    intro a₁ a₂ hinv; have ⟨hr, hfr, hm, hfm⟩ := hinv
    have hsl : a₂.regs rSlice = sliceVal := hfr rSlice hrSlice
    dsimp only [embedSub, shiftRegs, sliceMem, redirectIn, RAMExpr.redirectIn, exec]
    rw [RAMExpr.eval_binOp, RAMExpr.eval_reg, hsl, hev bank a₁ a₂ hinv, hev addr a₁ a₂ hinv,
      RAMBinOp.eval_pair, hm, RAMExpr.ops_binOp, RAMExpr.ops_reg, RAMExpr.ops_redirectIn,
      RAMExpr.ops_shiftRegs, RAMExpr.ops_redirectIn, RAMExpr.ops_shiftRegs]
    refine ⟨⟨?_, ?_, hm, hfm⟩, by omega, ?_⟩
    · intro x; by_cases hx : x = r
      · subst hx; simp
      · simp [hx, hr x]
    · intro x hx; have hne : x ≠ rOff + r := by omega
      simp [hne, hfr x hx]
    · simp only [RAMExpr.maxVal, RAMExpr.eval_reg, hsl, hev bank a₁ a₂ hinv, hmv bank a₁ a₂ hinv,
        hmv addr a₁ a₂ hinv, RAMBinOp.eval_pair]
      set M := max (max sliceVal (max (max (bank.maxVal inp₁ a₁.regs) (addr.maxVal inp₁ a₁.regs))
        (a₁.mem (bank.eval inp₁ a₁.regs) (addr.eval inp₁ a₁.regs)))) (inp₁.baseBound + 1)
      have hbm : bank.eval inp₁ a₁.regs ≤ bank.maxVal inp₁ a₁.regs := bank.eval_le_maxVal _ _
      have hpair : Nat.pair sliceVal (bank.eval inp₁ a₁.regs) ≤ (M + 2) ^ 2 :=
        (Nat.le_of_lt (Nat.pair_lt_max_add_one_sq _ _)).trans (Nat.pow_le_pow_left (by omega) 2)
      exact max_le (max_le (max_le hpair (max_le (le_sq_add_two (by omega))
        (le_sq_add_two (by omega)))) (le_sq_add_two (by omega))) (le_sq_add_two (by omega))
  | store bank addr val =>
    intro a₁ a₂ hinv; have ⟨hr, hfr, hm, hfm⟩ := hinv
    have hsl : a₂.regs rSlice = sliceVal := hfr rSlice hrSlice
    dsimp only [embedSub, shiftRegs, sliceMem, redirectIn, RAMExpr.redirectIn, exec]
    rw [RAMExpr.eval_binOp, RAMExpr.eval_reg, hsl, hev bank a₁ a₂ hinv, hev addr a₁ a₂ hinv,
      hev val a₁ a₂ hinv, RAMBinOp.eval_pair, RAMExpr.ops_binOp, RAMExpr.ops_reg,
      RAMExpr.ops_redirectIn, RAMExpr.ops_shiftRegs, RAMExpr.ops_redirectIn, RAMExpr.ops_shiftRegs,
      RAMExpr.ops_redirectIn, RAMExpr.ops_shiftRegs]
    refine ⟨⟨hr, hfr, ?_, ?_⟩, by omega, ?_⟩
    · intro b a; simp only [RAMState.setMem, Nat.pair_eq_pair, true_and]
      split_ifs
      · rfl
      · exact hm b a
    · intro b a hne; simp only [RAMState.setMem]
      have hnb : b ≠ Nat.pair sliceVal (bank.eval inp₁ a₁.regs) := hne _
      simp [hnb, hfm b a hne]
    · simp only [RAMExpr.maxVal, RAMExpr.eval_reg, hsl, hev bank a₁ a₂ hinv, hmv bank a₁ a₂ hinv,
        hmv addr a₁ a₂ hinv, hmv val a₁ a₂ hinv, RAMBinOp.eval_pair]
      set M := max (max sliceVal (max (bank.maxVal inp₁ a₁.regs)
        (max (addr.maxVal inp₁ a₁.regs) (val.maxVal inp₁ a₁.regs)))) (inp₁.baseBound + 1)
      have hbm : bank.eval inp₁ a₁.regs ≤ bank.maxVal inp₁ a₁.regs := bank.eval_le_maxVal _ _
      have hpair : Nat.pair sliceVal (bank.eval inp₁ a₁.regs) ≤ (M + 2) ^ 2 :=
        (Nat.le_of_lt (Nat.pair_lt_max_add_one_sq _ _)).trans (Nat.pow_le_pow_left (by omega) 2)
      exact max_le (max_le hpair (max_le (le_sq_add_two (by omega))
        (le_sq_add_two (by omega)))) (max_le (le_sq_add_two (by omega)) (le_sq_add_two (by omega)))
  | seq p₁ p₂ ih₁ ih₂ =>
    intro a₁ a₂ hinv
    dsimp only [embedSub, shiftRegs, sliceMem, redirectIn, exec] at ih₁ ih₂ ⊢
    obtain ⟨hinv1, hs1, hm1⟩ := ih₁ a₁ a₂ hinv
    obtain ⟨hinv2, hs2, hm2⟩ := ih₂ (p₁.exec inp₁ a₁).1
      ((((p₁.shiftRegs rOff).sliceMem (.reg rSlice)).redirectIn lenReg
        (fun b ↦ .reg (inBankReg b))).exec inp₂ a₂).1 hinv1
    refine ⟨hinv2, by omega, max_le ?_ ?_⟩
    · exact hm1.trans (Nat.pow_le_pow_left (by omega) 2)
    · exact hm2.trans (Nat.pow_le_pow_left (by omega) 2)
  | ite cond p₁ p₂ ih₁ ih₂ =>
    intro a₁ a₂ hinv
    dsimp only [embedSub, shiftRegs, sliceMem, redirectIn, exec] at ih₁ ih₂ ⊢
    rw [hev cond a₁ a₂ hinv, hmv cond a₁ a₂ hinv, RAMExpr.ops_redirectIn, RAMExpr.ops_shiftRegs]
    split_ifs with hc
    · obtain ⟨hinv1, hs1, hm1⟩ := ih₁ a₁ a₂ hinv
      exact ⟨hinv1, by omega, max_le (le_sq_add_two (by omega))
        (hm1.trans (Nat.pow_le_pow_left (by omega) 2))⟩
    · obtain ⟨hinv2, hs2, hm2⟩ := ih₂ a₁ a₂ hinv
      exact ⟨hinv2, by omega, max_le (le_sq_add_two (by omega))
        (hm2.trans (Nat.pow_le_pow_left (by omega) 2))⟩
  | forRange rIdx bound body ih =>
    intro a₁ a₂ hinv
    dsimp only [embedSub, shiftRegs, sliceMem, redirectIn, exec] at ih ⊢
    rw [hev bound a₁ a₂ hinv, hmv bound a₁ a₂ hinv, RAMExpr.ops_redirectIn, RAMExpr.ops_shiftRegs]
    have hstep : ∀ i b₁ b₂, Inv b₁ b₂ →
        let b₁' := b₁.setReg rIdx i
        let b₂' := b₂.setReg (rOff + rIdx) i
        let (t₁, s₁, m₁) := body.exec inp₁ b₁'
        let (t₂, s₂, m₂) :=
          (((body.shiftRegs rOff).sliceMem (.reg rSlice)).redirectIn lenReg
            (fun b ↦ .reg (inBankReg b))).exec inp₂ b₂'
        Inv t₁ t₂ ∧ s₂ ≤ 3 * s₁ ∧
          m₂ ≤ (max (max sliceVal m₁) (inp₁.baseBound + 1) + 2) ^ 2 := by
      intro i b₁ b₂ ⟨hbr, hbfr, hbm, hbfm⟩
      apply ih (b₁.setReg rIdx i) (b₂.setReg (rOff + rIdx) i)
      refine ⟨?_, ?_, hbm, hbfm⟩
      · intro x; by_cases hx : x = rIdx
        · subst hx; simp
        · simp [hx, hbr x]
      · intro x hx; have hne : x ≠ rOff + rIdx := by omega
        simp [hne, hbfr x hx]
    obtain ⟨hinv1, hs1, hm1⟩ :=
      execFor_embedSub_aux Inv hstep (bound.eval inp₁ a₁.regs) 0 a₁ a₂ hinv
    exact ⟨hinv1, by omega, max_le (le_sq_add_two (by omega))
      (hm1.trans (Nat.pow_le_pow_left (by omega) 2))⟩
  | whileFuel fuel cond body ih =>
    intro a₁ a₂ hinv
    dsimp only [embedSub, shiftRegs, sliceMem, redirectIn, exec] at ih ⊢
    rw [hev fuel a₁ a₂ hinv, hmv fuel a₁ a₂ hinv, RAMExpr.ops_redirectIn, RAMExpr.ops_shiftRegs]
    have hcond : ∀ b₁ b₂, Inv b₁ b₂ →
        ((cond.shiftRegs rOff).redirectIn lenReg).eval inp₂ b₂.regs = cond.eval inp₁ b₁.regs ∧
        ((cond.shiftRegs rOff).redirectIn lenReg).maxVal inp₂ b₂.regs = cond.maxVal inp₁ b₁.regs ∧
        ((cond.shiftRegs rOff).redirectIn lenReg).ops = cond.ops :=
      fun b₁ b₂ hb ↦ ⟨hev cond b₁ b₂ hb, hmv cond b₁ b₂ hb, by
        rw [RAMExpr.ops_redirectIn, RAMExpr.ops_shiftRegs]⟩
    obtain ⟨hinv1, hs1, hm1⟩ := execWhile_embedSub_aux Inv hcond ih
      (fuel.eval inp₁ a₁.regs) a₁ a₂ hinv
    exact ⟨hinv1, by omega, max_le (le_sq_add_two (by omega))
      (hm1.trans (Nat.pow_le_pow_left (by omega) 2))⟩

end RAMProg

/-! ### Uniform Logarithmic Word-Size RAM Machines -/

/-- A uniform Logarithmic Word-Size Random Access Machine. -/
structure WordRAM where
  /-- Logarithmic word-size exponent (`maxWord ≤ (baseBound + time + 2) ^ wExp`). -/
  wExp : ℕ
  /-- Word exponent is at least `1`. -/
  hwExp : 1 ≤ wExp
  /-- Number of output banks produced by the machine. -/
  outBanks : ℕ
  /-- Register holding the output length of bank `b`. -/
  outLenReg : ℕ → ℕ
  /-- Memory bank holding the output words of bank `b`. -/
  outBank : ℕ → ℕ
  /-- Structured RAM program executed from `RAMState.init`. -/
  prog : RAMProg

namespace WordRAM

/-- Final configuration, step count, and max word value from `RAMState.init`. -/
@[expose] def runInit (M : WordRAM) (inp : RAMInput) : RAMState × ℕ × ℕ :=
  M.prog.exec inp .init

/-- Output `RAMInput` extracted from `M`'s designated output banks. -/
@[expose] def evalRaw (M : WordRAM) (inp : RAMInput) : RAMInput :=
  let st := (M.runInit inp).1
  ⟨M.outBanks, fun b ↦ st.regs (M.outLenReg b), fun b a ↦ st.mem (M.outBank b) a⟩

/-- Running time `1 + steps`, always at least `1`. -/
@[expose] def time (M : WordRAM) (inp : RAMInput) : ℕ :=
  1 + (M.runInit inp).2.1

/-- Maximum word value encountered during execution on `inp`. -/
@[expose] def maxWord (M : WordRAM) (inp : RAMInput) : ℕ :=
  (M.runInit inp).2.2

/-- Logarithmic word-size admissibility on input `inp`. -/
@[expose] def WordBounded (M : WordRAM) (inp : RAMInput) : Prop :=
  M.maxWord inp ≤ (inp.baseBound + M.time inp + 2) ^ M.wExp

theorem runInit_eq (M : WordRAM) (inp : RAMInput) :
    M.runInit inp = M.prog.exec inp .init := rfl
theorem evalRaw_eq (M : WordRAM) (inp : RAMInput) :
    M.evalRaw inp =
      ⟨M.outBanks, fun b ↦ (M.runInit inp).1.regs (M.outLenReg b),
        fun b a ↦ (M.runInit inp).1.mem (M.outBank b) a⟩ := rfl
theorem time_eq (M : WordRAM) (inp : RAMInput) : M.time inp = 1 + (M.runInit inp).2.1 := rfl
theorem maxWord_eq (M : WordRAM) (inp : RAMInput) : M.maxWord inp = (M.runInit inp).2.2 := rfl
theorem wordBounded_iff (M : WordRAM) (inp : RAMInput) :
    M.WordBounded inp ↔ M.maxWord inp ≤ (inp.baseBound + M.time inp + 2) ^ M.wExp := Iff.rfl

@[simp]
theorem one_le_time (M : WordRAM) (inp : RAMInput) : 1 ≤ M.time inp :=
  Nat.le_add_right 1 _

/-- `M` computes relational specification `spec` under encoding `enc` with logarithmic words. -/
@[expose] def Computes {I : Type*} (M : WordRAM) (enc : I → RAMInput)
    (spec : I → RAMInput → Prop) : Prop :=
  ∀ x : I, M.WordBounded (enc x) ∧ spec x (M.evalRaw (enc x))

/-- `M` computes `spec` on `{x | dom x}`. -/
@[expose] def ComputesOn {I : Type*} (M : WordRAM) (dom : I → Prop)
    (enc : I → RAMInput) (spec : I → RAMInput → Prop) : Prop :=
  ∀ x : I, dom x → M.WordBounded (enc x) ∧ spec x (M.evalRaw (enc x))

/-- `M` decides predicate `P` under encoding `enc` (returning `1` in bank `0`, cell `0` iff
`P x`). -/
@[expose] def Decides {I : Type*} (M : WordRAM) (enc : I → RAMInput) (P : I → Prop) : Prop :=
  ∀ x : I, M.WordBounded (enc x) ∧
    (M.evalRaw (enc x)).bankLen 0 = 1 ∧
    ((M.evalRaw (enc x)).read 0 0 = 1 ↔ P x)

/-- `M` decides predicate `P` on `{x | dom x}`. -/
@[expose] def DecidesOn {I : Type*} (M : WordRAM) (dom : I → Prop)
    (enc : I → RAMInput) (P : I → Prop) : Prop :=
  ∀ x : I, dom x → M.WordBounded (enc x) ∧
    (M.evalRaw (enc x)).bankLen 0 = 1 ∧
    ((M.evalRaw (enc x)).read 0 0 = 1 ↔ P x)

/-- `M` runs in time `O(max 1 (bound x))` on all instances `x : I`. -/
@[expose] def RunsInTime {I : Type*} (M : WordRAM) (enc : I → RAMInput) (bound : I → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : I, (M.time (enc x) : ℝ) ≤ C * max 1 (bound x)

/-- `M` runs in time `O(max 1 (bound x))` on `{x | dom x}`. -/
@[expose] def RunsInTimeOn {I : Type*} (M : WordRAM) (dom : I → Prop)
    (enc : I → RAMInput) (bound : I → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : I, dom x → (M.time (enc x) : ℝ) ≤ C * max 1 (bound x)

theorem RunsInTime.mono {I : Type*} {M : WordRAM} {enc : I → RAMInput} {f g : I → ℝ}
    (hM : M.RunsInTime enc f) (hfg : ∀ x : I, f x ≤ g x) : M.RunsInTime enc g := by
  obtain ⟨C, hC, hb⟩ := hM
  exact ⟨C, hC, fun x ↦
    (hb x).trans (mul_le_mul_of_nonneg_left (max_le_max_left 1 (hfg x)) hC.le)⟩

theorem RunsInTime.trans_bound {I : Type*} {M : WordRAM} {enc : I → RAMInput} {f g : I → ℝ}
    (hM : M.RunsInTime enc f)
    (hfg : ∃ C' : ℝ, 0 < C' ∧ ∀ x : I, max 1 (f x) ≤ C' * max 1 (g x)) :
    M.RunsInTime enc g := by
  obtain ⟨C₁, hC₁, hb₁⟩ := hM
  obtain ⟨C₂, hC₂, hb₂⟩ := hfg
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun x ↦ ?_⟩
  calc (M.time (enc x) : ℝ) ≤ C₁ * max 1 (f x) := hb₁ x
    _ ≤ C₁ * (C₂ * max 1 (g x)) := mul_le_mul_of_nonneg_left (hb₂ x) hC₁.le
    _ = (C₁ * C₂) * max 1 (g x) := (mul_assoc _ _ _).symm

/-- Sublinear pigeonhole lower bound for `WordRAM` deciders. -/
theorem not_decides_of_time_le {I : Type*} (M : WordRAM) (enc : I → RAMInput) (P : I → Prop)
    (x : I) (S : Finset (ℕ × ℕ))
    (hflip : ∀ q ∈ S, ∃ y : I,
      (∀ b, (enc y).bankLen b = (enc x).bankLen b) ∧
      (∀ q' ≠ q, (enc x).read q'.1 q'.2 = (enc y).read q'.1 q'.2) ∧
      (P x ↔ ¬ P y))
    (hle : M.time (enc x) ≤ S.card) : ¬ M.Decides enc P := by
  intro hdec
  have hcard : (M.prog.reads (enc x) .init).card < S.card := by
    have h1 := M.prog.card_reads_le_steps (enc x) .init
    change (M.prog.reads (enc x) .init).card ≤ (M.runInit (enc x)).2.1 at h1
    simp only [time] at hle
    omega
  obtain ⟨q, hqS, hq_not_read⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨y, hlen, hagree, hflipP⟩ := hflip q hqS
  have hrun := M.prog.exec_eq_of_agree_on_reads (enc x) (enc y) (fun b ↦ (hlen b).symm) .init
    (fun q' hq' ↦ hagree q' (fun h ↦ hq_not_read (h ▸ hq')))
  have heval : M.evalRaw (enc y) = M.evalRaw (enc x) := by
    simp only [evalRaw, runInit, hrun]
  have hdx := (hdec x).2.2
  have hdy := (hdec y).2.2
  rw [heval] at hdy
  exact (hflipP.mp (hdx.mp (hdy.mpr (by tauto)))) (by tauto)

end WordRAM

end Papers.arxiv_2101_01945
