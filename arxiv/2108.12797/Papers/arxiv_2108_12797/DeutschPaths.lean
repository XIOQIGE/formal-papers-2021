module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Lattice paths with
   infinitely many down steps -- the negative boundary model", arXiv:2108.12797 (v1),
   https://arxiv.org/abs/2108.12797. Original paper copyright (c) 2021 Helmut Prodinger, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval

/-!
# Deutsch Lattice Paths, Vertical Shifts, Reversal, and Strip Enumeration

Combinatorial model of **Deutsch paths** (`DeutschPath t n`) of length `n` starting at height
`t : ℤ` with steps `(1, s_i)` satisfying `s_i ≤ 1` and `s_i ≠ 0`, together with vertical shifts,
right-to-left path reversal (`RevDeutschPath` and `DeutschPath.reverseEquiv`), and finite-set
enumeration in the nonnegative half-plane (`deutschNonnegFinset`, `deutschNonnegCount`), the
shifted strip `[0, m - 1]` (`deutschStripFinset`, `deutschStripCount`), and the negative-boundary
strip `[-t, h]` (`deutschNegStripFinset`, `deutschNegStripCount`).

## Main declarations

- `Papers.arxiv_2108_12797.DeutschPath`, `Papers.arxiv_2108_12797.DeutschPath.height`,
  `Papers.arxiv_2108_12797.DeutschPath.final`, `Papers.arxiv_2108_12797.DeutschPath.StaysAbove`,
  `Papers.arxiv_2108_12797.DeutschPath.InStrip`: Deutsch path carrier, prefix height, endpoint
  height, and boundary containment predicates.
- `Papers.arxiv_2108_12797.DeutschPath.nil`, `Papers.arxiv_2108_12797.DeutschPath.snoc`,
  `Papers.arxiv_2108_12797.DeutschPath.init`, `Papers.arxiv_2108_12797.DeutschPath.lastStep`,
  `Papers.arxiv_2108_12797.DeutschPath.snoc_init_lastStep`: empty path, right-extension, and step
  decomposition.
- `Papers.arxiv_2108_12797.DeutschPath.shift`: vertical translation equivalence
  `DeutschPath t n ≃ DeutschPath (t + δ) n`.
- `Papers.arxiv_2108_12797.RevDeutschPath`, `Papers.arxiv_2108_12797.DeutschPath.reverseEquiv`:
  reversed Deutsch paths with steps `s_i ≥ -1` (`s_i ≠ 0`) and height-preserving reversal
  bijection.
- `Papers.arxiv_2108_12797.deutschNonnegFinset`, `Papers.arxiv_2108_12797.deutschNonnegCount`,
  `Papers.arxiv_2108_12797.deutschNonnegCount_zero`,
  `Papers.arxiv_2108_12797.deutschNonnegCount_succ`: finite set and step-by-step recurrence for
  Deutsch paths in `[0, ∞)`.
- `Papers.arxiv_2108_12797.deutschStripFinset`, `Papers.arxiv_2108_12797.deutschStripCount`,
  `Papers.arxiv_2108_12797.deutschStripCount_zero`,
  `Papers.arxiv_2108_12797.deutschStripCount_succ`,
  `Papers.arxiv_2108_12797.deutschStripCount_eq_deutschNonnegCount_of_lt`: finite set and
  recurrence for Deutsch paths in the strip `[0, m - 1]`.
- `Papers.arxiv_2108_12797.deutschNegStripFinset`, `Papers.arxiv_2108_12797.deutschNegStripCount`,
  `Papers.arxiv_2108_12797.deutschNegStripCount_eq_deutschStripCount`: negative-boundary strip
  `[-t, h]` and its shift correspondence with `deutschStripCount`.

## Source correspondence

Source file: `main.tex` (`arXiv:2108.12797v1`):
- Section 1 (Introduction): `DeutschPath`, `DeutschPath.shift`, `RevDeutschPath`,
  `DeutschPath.reverseEquiv`.
- Section 2 (Generating functions and the kernel method): `deutschNonnegFinset`,
  `deutschNonnegCount`, `deutschNonnegCount_zero`, `deutschNonnegCount_succ_zero`,
  `deutschNonnegCount_succ_succ`, `deutschNonnegCount_succ`.
- Section 3 (Refined analysis: lower and upper boundary): `deutschStripFinset`,
  `deutschStripCount`, `deutschStripCount_zero`, `deutschStripCount_succ`,
  `deutschStripCount_eq_deutschNonnegCount_of_lt`, `deutschNegStripFinset`, `deutschNegStripCount`,
  `deutschNegStripCount_eq_deutschStripCount`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2108_12797

@[expose] public section

open Finset

/-! ### Prefix-sum helpers for `Fin n → ℤ` -/

private theorem sum_prefix_eq_total {n k : ℕ} (f : Fin n → ℤ) (hk : n ≤ k) :
    (∑ i : Fin n, if (i : ℕ) < k then f i else 0) = ∑ i : Fin n, f i :=
  Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le i.isLt hk) h

private theorem sum_ite_lt_succ {n k : ℕ} (hk : k < n) (f : Fin n → ℤ) :
    (∑ i : Fin n, if (i : ℕ) < k + 1 then f i else 0) =
      (∑ i : Fin n, if (i : ℕ) < k then f i else 0) + f ⟨k, hk⟩ := by
  rw [show (∑ i : Fin n, if (i : ℕ) < k + 1 then f i else 0) =
      (∑ i : Fin n, if (i : ℕ) < k then f i else 0) +
        ∑ i : Fin n, if i = ⟨k, hk⟩ then f i else 0 from by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (i : ℕ) k with h1 | h2 | h3
    · simp [h1, Nat.lt_succ_of_lt h1, Fin.ext_iff, Nat.ne_of_lt h1]
    · simp [h2, Fin.ext_iff]
    · simp [show ¬(i : ℕ) < k by omega, show ¬(i : ℕ) < k + 1 by omega, Fin.ext_iff,
        Nat.ne_of_gt h3], Finset.sum_ite_eq']
  simp

private theorem sum_ite_lt_snoc_of_le {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℤ) (s : ℤ) :
    (∑ i : Fin (n + 1), if (i : ℕ) < k then Fin.snoc f s i else 0) =
      ∑ i : Fin n, if (i : ℕ) < k then f i else 0 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : ¬((Fin.last n : Fin (n + 1)) : ℕ) < k := by simp; omega
  simp only [Fin.val_castSucc, Fin.snoc_castSucc, hlast, ↓reduceIte, add_zero]

private theorem sum_ite_lt_rev {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℤ) :
    (∑ i : Fin n, if (i : ℕ) < k then f i.rev else 0) =
      (∑ i : Fin n, f i) - ∑ i : Fin n, if (i : ℕ) < n - k then f i else 0 := by
  have h1 : (∑ i : Fin n, if (i : ℕ) < k then f i.rev else 0) =
      ∑ j : Fin n, if n - k ≤ (j : ℕ) then f j else 0 := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
    have hlt := j.isLt
    simp only [show (n - ((j : ℕ) + 1) < k) ↔ (n - k ≤ (j : ℕ)) by omega]
  have h2 : (∑ j : Fin n, if n - k ≤ (j : ℕ) then f j else 0) +
      (∑ j : Fin n, if (j : ℕ) < n - k then f j else 0) = ∑ j : Fin n, f j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : n - k ≤ (j : ℕ)
    · simp [h, show ¬(j : ℕ) < n - k by omega]
    · simp [h, show (j : ℕ) < n - k by omega]
  omega

/-! ### Deutsch paths, heights, boundaries, and right extension -/

/-- A **Deutsch path** of length `n` starting at integer height `t` is a sequence of `n` steps
`(1, s_i)` with `s_i ≤ 1` and `s_i ≠ 0`. -/
@[ext]
structure DeutschPath (t : ℤ) (n : ℕ) where
  /-- The step sequence `(s_0, ..., s_{n-1}) : Fin n → ℤ`. -/
  steps : Fin n → ℤ
  /-- Every step increases height by at most `1`. -/
  step_le_one : ∀ i : Fin n, steps i ≤ 1
  /-- Horizontal steps of size `0` are forbidden. -/
  step_ne_zero : ∀ i : Fin n, steps i ≠ 0

namespace DeutschPath

variable {t : ℤ} {n : ℕ}

/-- Decidable equality on `DeutschPath t n`, derived from extensionality of `steps`. -/
instance instDecidableEq (t : ℤ) (n : ℕ) : DecidableEq (DeutschPath t n) := fun p q ↦
  decidable_of_iff (p.steps = q.steps) DeutschPath.ext_iff.symm

/-- The height of a Deutsch path `p` after `k` steps (`p.height k = p.final` for `k ≥ n`). -/
def height (p : DeutschPath t n) (k : ℕ) : ℤ :=
  t + ∑ i : Fin n, if (i : ℕ) < k then p.steps i else 0

/-- Unfolding formula for `DeutschPath.height`. -/
theorem height_def (p : DeutschPath t n) (k : ℕ) :
    p.height k = t + ∑ i : Fin n, if (i : ℕ) < k then p.steps i else 0 := rfl

@[simp] theorem height_zero (p : DeutschPath t n) : p.height 0 = t := by simp [height_def]

/-- One-step height recurrence for `DeutschPath.height` at any index `k < n`. -/
theorem height_succ (p : DeutschPath t n) {k : ℕ} (hk : k < n) :
    p.height (k + 1) = p.height k + p.steps ⟨k, hk⟩ := by
  rw [height_def, height_def, sum_ite_lt_succ hk, add_assoc]

/-- The final height of a Deutsch path `p` at step `n`. -/
def final (p : DeutschPath t n) : ℤ := t + ∑ i : Fin n, p.steps i

/-- Unfolding formula for `DeutschPath.final`. -/
theorem final_def (p : DeutschPath t n) : p.final = t + ∑ i : Fin n, p.steps i := rfl

/-- For `k ≥ n`, the prefix height `p.height k` equals the final height `p.final`. -/
theorem height_of_le (p : DeutschPath t n) {k : ℕ} (hk : n ≤ k) : p.height k = p.final := by
  rw [height_def, sum_prefix_eq_total p.steps hk, final_def]

@[simp] theorem height_self (p : DeutschPath t n) : p.height n = p.final := p.height_of_le le_rfl

/-- Every prefix height of a Deutsch path starting at `t` of length `n` is at most `t + n`. -/
theorem height_le_add (p : DeutschPath t n) (k : ℕ) : p.height k ≤ t + (n : ℤ) := by
  rw [height_def]
  have hsum : (∑ i : Fin n, if (i : ℕ) < k then p.steps i else 0) ≤ ∑ _ : Fin n, (1 : ℤ) :=
    Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact p.step_le_one i; exact zero_le_one]
  have hle := add_le_add_left hsum t
  simpa using hle

/-- A lower bound `lo ≤ p.height (i + 1)` yields a uniform lower bound on step `i`. -/
theorem step_ge_of_height_ge (p : DeutschPath t n) {lo : ℤ} {i : Fin n}
    (h : lo ≤ p.height (i.1 + 1)) : lo - (t + (n : ℤ)) ≤ p.steps i := by
  have h1 := p.height_succ i.isLt
  have h2 := p.height_le_add i.1
  change p.height (i.1 + 1) = p.height i.1 + p.steps i at h1
  omega

/-- Predicate that every vertex of `p` stays at or above the lower boundary `lo`. -/
def StaysAbove (p : DeutschPath t n) (lo : ℤ) : Prop := ∀ k ≤ n, lo ≤ p.height k

/-- Unfolding characterization of `DeutschPath.StaysAbove`. -/
theorem staysAbove_def (p : DeutschPath t n) (lo : ℤ) :
    p.StaysAbove lo ↔ ∀ k ≤ n, lo ≤ p.height k := Iff.rfl

/-- Predicate that every vertex of `p` lies in the closed strip `[lo, hi]`. -/
def InStrip (p : DeutschPath t n) (lo hi : ℤ) : Prop :=
  ∀ k ≤ n, lo ≤ p.height k ∧ p.height k ≤ hi

/-- Unfolding characterization of `DeutschPath.InStrip`. -/
theorem inStrip_def (p : DeutschPath t n) (lo hi : ℤ) :
    p.InStrip lo hi ↔ ∀ k ≤ n, lo ≤ p.height k ∧ p.height k ≤ hi := Iff.rfl

/-- Decidability of `DeutschPath.StaysAbove`. -/
instance instDecidableStaysAbove (p : DeutschPath t n) (lo : ℤ) : Decidable (p.StaysAbove lo) :=
  Nat.decidableBallLE n fun k _ ↦ lo ≤ p.height k

/-- Decidability of `DeutschPath.InStrip`. -/
instance instDecidableInStrip (p : DeutschPath t n) (lo hi : ℤ) : Decidable (p.InStrip lo hi) :=
  Nat.decidableBallLE n fun k _ ↦ lo ≤ p.height k ∧ p.height k ≤ hi

/-- If `p.InStrip lo hi`, then `p.StaysAbove lo`. -/
theorem staysAbove_of_inStrip {p : DeutschPath t n} {lo hi : ℤ} (h : p.InStrip lo hi) :
    p.StaysAbove lo := fun k hk ↦ (h k hk).1

/-- The empty Deutsch path of length `0` starting at height `t`. -/
def nil (t : ℤ) : DeutschPath t 0 where
  steps := Fin.elim0
  step_le_one i := Fin.elim0 i
  step_ne_zero i := Fin.elim0 i

/-- Uniqueness of the empty Deutsch path starting at `t`. -/
instance instUniqueZero (t : ℤ) : Unique (DeutschPath t 0) :=
  ⟨⟨nil t⟩, fun p ↦ by ext i; exact Fin.elim0 i⟩

@[simp] theorem height_nil (t : ℤ) (k : ℕ) : (nil t).height k = t := by simp [height_def]
@[simp] theorem final_nil (t : ℤ) : (nil t).final = t := by simp [final_def]

/-- Append a valid step `s` (`s ≤ 1`, `s ≠ 0`) to the right end of `p`. -/
def snoc (p : DeutschPath t n) (s : ℤ) (hs1 : s ≤ 1) (hs0 : s ≠ 0) : DeutschPath t (n + 1) where
  steps := Fin.snoc p.steps s
  step_le_one i := Fin.lastCases (by simpa using hs1) (fun j ↦ by simpa using p.step_le_one j) i
  step_ne_zero i :=
    Fin.lastCases (by simpa using hs0) (fun j ↦ by simpa using p.step_ne_zero j) i

/-- Drop the last step of a nonempty Deutsch path. -/
def init (p : DeutschPath t (n + 1)) : DeutschPath t n where
  steps := Fin.init p.steps
  step_le_one i := p.step_le_one i.castSucc
  step_ne_zero i := p.step_ne_zero i.castSucc

/-- The last step of a nonempty Deutsch path. -/
def lastStep (p : DeutschPath t (n + 1)) : ℤ := p.steps (Fin.last n)

/-- Every `lastStep` is at most `1`. -/
theorem lastStep_le_one (p : DeutschPath t (n + 1)) : p.lastStep ≤ 1 :=
  p.step_le_one (Fin.last n)

/-- Every `lastStep` is nonzero. -/
theorem lastStep_ne_zero (p : DeutschPath t (n + 1)) : p.lastStep ≠ 0 :=
  p.step_ne_zero (Fin.last n)

@[simp] theorem steps_snoc_castSucc (p : DeutschPath t n) (s : ℤ) (hs1 : s ≤ 1) (hs0 : s ≠ 0)
    (i : Fin n) : (p.snoc s hs1 hs0).steps i.castSucc = p.steps i := by simp [snoc]

@[simp] theorem steps_snoc_last (p : DeutschPath t n) (s : ℤ) (hs1 : s ≤ 1) (hs0 : s ≠ 0) :
    (p.snoc s hs1 hs0).steps (Fin.last n) = s := by simp [snoc]

@[simp] theorem steps_init (p : DeutschPath t (n + 1)) (i : Fin n) :
    p.init.steps i = p.steps i.castSucc := rfl

@[simp] theorem init_snoc (p : DeutschPath t n) (s : ℤ) (hs1 : s ≤ 1) (hs0 : s ≠ 0) :
    (p.snoc s hs1 hs0).init = p := by ext i; simp

@[simp] theorem lastStep_snoc (p : DeutschPath t n) (s : ℤ) (hs1 : s ≤ 1) (hs0 : s ≠ 0) :
    (p.snoc s hs1 hs0).lastStep = s := by simp [lastStep]

@[simp] theorem snoc_init_lastStep (p : DeutschPath t (n + 1)) :
    p.init.snoc p.lastStep p.lastStep_le_one p.lastStep_ne_zero = p := by
  ext i; refine Fin.lastCases ?_ ?_ i <;> simp [lastStep]

/-- Extending `p` on the right preserves prefix heights at all indices `k ≤ n`. -/
theorem height_snoc_of_le (p : DeutschPath t n) (s : ℤ) (hs1 : s ≤ 1) (hs0 : s ≠ 0)
    {k : ℕ} (hk : k ≤ n) : (p.snoc s hs1 hs0).height k = p.height k := by
  rw [height_def, height_def]; exact congrArg (t + ·) (sum_ite_lt_snoc_of_le hk p.steps s)

theorem height_snoc_succ (p : DeutschPath t n) (s : ℤ) (hs1 : s ≤ 1) (hs0 : s ≠ 0) :
    (p.snoc s hs1 hs0).height (n + 1) = p.final + s := by
  rw [height_succ _ (Nat.lt_succ_self n), height_snoc_of_le p s hs1 hs0 le_rfl, height_self,
    show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, steps_snoc_last]

@[simp] theorem final_snoc (p : DeutschPath t n) (s : ℤ) (hs1 : s ≤ 1) (hs0 : s ≠ 0) :
    (p.snoc s hs1 hs0).final = p.final + s := by rw [← height_self, height_snoc_succ]

@[simp] theorem staysAbove_snoc_iff (p : DeutschPath t n) (s : ℤ) (hs1 : s ≤ 1) (hs0 : s ≠ 0)
    (lo : ℤ) : (p.snoc s hs1 hs0).StaysAbove lo ↔ p.StaysAbove lo ∧ lo ≤ p.final + s := by
  constructor
  · intro h
    refine ⟨fun k hk ↦ ?_, by simpa using h (n + 1) le_rfl⟩
    rw [← height_snoc_of_le p s hs1 hs0 hk]; exact h k (Nat.le_succ_of_le hk)
  · rintro ⟨hp, hlast⟩ k hk
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hle : k ≤ n := Nat.lt_succ_iff.mp hlt
      rw [height_snoc_of_le p s hs1 hs0 hle]; exact hp k hle
    · simpa using hlast

@[simp] theorem inStrip_snoc_iff (p : DeutschPath t n) (s : ℤ) (hs1 : s ≤ 1) (hs0 : s ≠ 0)
    (lo hi : ℤ) :
    (p.snoc s hs1 hs0).InStrip lo hi ↔
      p.InStrip lo hi ∧ lo ≤ p.final + s ∧ p.final + s ≤ hi := by
  constructor
  · intro h
    refine ⟨fun k hk ↦ ?_, by simpa using h (n + 1) le_rfl⟩
    rw [← height_snoc_of_le p s hs1 hs0 hk]; exact h k (Nat.le_succ_of_le hk)
  · rintro ⟨hp, hlo, hhi⟩ k hk
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hle : k ≤ n := Nat.lt_succ_iff.mp hlt
      rw [height_snoc_of_le p s hs1 hs0 hle]; exact hp k hle
    · simpa using ⟨hlo, hhi⟩

/-! ### Vertical shifts -/

/-- Vertical translation equivalence shifting the starting height of a Deutsch path by `δ`. -/
def shift (δ : ℤ) : DeutschPath t n ≃ DeutschPath (t + δ) n where
  toFun p := ⟨p.steps, p.step_le_one, p.step_ne_zero⟩
  invFun q := ⟨q.steps, q.step_le_one, q.step_ne_zero⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem shift_steps (δ : ℤ) (p : DeutschPath t n) (i : Fin n) :
    (shift δ p).steps i = p.steps i := rfl

@[simp] theorem height_shift (δ : ℤ) (p : DeutschPath t n) (k : ℕ) :
    (shift δ p).height k = p.height k + δ := by
  simp only [height_def, shift_steps, add_right_comm]

@[simp] theorem final_shift (δ : ℤ) (p : DeutschPath t n) :
    (shift δ p).final = p.final + δ := by rw [← height_self, height_shift, height_self]

@[simp] theorem staysAbove_shift_iff (δ : ℤ) (p : DeutschPath t n) (lo : ℤ) :
    (shift δ p).StaysAbove lo ↔ p.StaysAbove (lo - δ) := by
  simp only [staysAbove_def, height_shift]; exact forall₂_congr fun k _ ↦ by omega

@[simp] theorem inStrip_shift_iff (δ : ℤ) (p : DeutschPath t n) (lo hi : ℤ) :
    (shift δ p).InStrip lo hi ↔ p.InStrip (lo - δ) (hi - δ) := by
  simp only [inStrip_def, height_shift]; exact forall₂_congr fun k _ ↦ by omega

end DeutschPath

/-! ### Reversed Deutsch paths and right-to-left bijection -/

/-- A **reversed Deutsch path** of length `n` starting at integer height `t` has steps
`(1, s_i)` with `s_i ≥ -1` and `s_i ≠ 0`, obtained by reading a Deutsch path from right to left. -/
@[ext]
structure RevDeutschPath (t : ℤ) (n : ℕ) where
  /-- The step sequence `(s_0, ..., s_{n-1}) : Fin n → ℤ`. -/
  steps : Fin n → ℤ
  /-- Every step decreases height by at most `1`. -/
  step_ge_neg_one : ∀ i : Fin n, -1 ≤ steps i
  /-- Horizontal steps of size `0` are forbidden. -/
  step_ne_zero : ∀ i : Fin n, steps i ≠ 0

namespace RevDeutschPath

variable {t : ℤ} {n : ℕ}

/-- Decidable equality on `RevDeutschPath t n`, derived from extensionality of `steps`. -/
instance instDecidableEq (t : ℤ) (n : ℕ) : DecidableEq (RevDeutschPath t n) := fun p q ↦
  decidable_of_iff (p.steps = q.steps) RevDeutschPath.ext_iff.symm

/-- The height of a reversed Deutsch path `q` after `k` steps. -/
def height (q : RevDeutschPath t n) (k : ℕ) : ℤ :=
  t + ∑ i : Fin n, if (i : ℕ) < k then q.steps i else 0

/-- Unfolding formula for `RevDeutschPath.height`. -/
theorem height_def (q : RevDeutschPath t n) (k : ℕ) :
    q.height k = t + ∑ i : Fin n, if (i : ℕ) < k then q.steps i else 0 := rfl

@[simp] theorem height_zero (q : RevDeutschPath t n) : q.height 0 = t := by simp [height_def]

/-- One-step height recurrence for `RevDeutschPath.height` at any index `k < n`. -/
theorem height_succ (q : RevDeutschPath t n) {k : ℕ} (hk : k < n) :
    q.height (k + 1) = q.height k + q.steps ⟨k, hk⟩ := by
  rw [height_def, height_def, sum_ite_lt_succ hk, add_assoc]

/-- The final height of a reversed Deutsch path `q` at step `n`. -/
def final (q : RevDeutschPath t n) : ℤ := t + ∑ i : Fin n, q.steps i

/-- Unfolding formula for `RevDeutschPath.final`. -/
theorem final_def (q : RevDeutschPath t n) : q.final = t + ∑ i : Fin n, q.steps i := rfl

/-- For `k ≥ n`, the prefix height `q.height k` equals the final height `q.final`. -/
theorem height_of_le (q : RevDeutschPath t n) {k : ℕ} (hk : n ≤ k) : q.height k = q.final := by
  rw [height_def, sum_prefix_eq_total q.steps hk, final_def]

@[simp] theorem height_self (q : RevDeutschPath t n) : q.height n = q.final := q.height_of_le le_rfl

/-- Predicate that every vertex of `q` stays at or above the lower boundary `lo`. -/
def StaysAbove (q : RevDeutschPath t n) (lo : ℤ) : Prop := ∀ k ≤ n, lo ≤ q.height k

/-- Unfolding characterization of `RevDeutschPath.StaysAbove`. -/
theorem staysAbove_def (q : RevDeutschPath t n) (lo : ℤ) :
    q.StaysAbove lo ↔ ∀ k ≤ n, lo ≤ q.height k := Iff.rfl

/-- Predicate that every vertex of `q` lies in the closed strip `[lo, hi]`. -/
def InStrip (q : RevDeutschPath t n) (lo hi : ℤ) : Prop :=
  ∀ k ≤ n, lo ≤ q.height k ∧ q.height k ≤ hi

/-- Unfolding characterization of `RevDeutschPath.InStrip`. -/
theorem inStrip_def (q : RevDeutschPath t n) (lo hi : ℤ) :
    q.InStrip lo hi ↔ ∀ k ≤ n, lo ≤ q.height k ∧ q.height k ≤ hi := Iff.rfl

end RevDeutschPath

namespace DeutschPath

/-- Right-to-left reading bijection between Deutsch paths from `(0, t)` to `(n, j)` and reversed
Deutsch paths from `(0, j)` to `(n, t)`. -/
def reverseEquiv {t j : ℤ} {n : ℕ} :
    { p : DeutschPath t n // p.final = j } ≃ { q : RevDeutschPath j n // q.final = t } where
  toFun p :=
    ⟨{ steps i := -p.1.steps i.rev
       step_ge_neg_one i := by have := p.1.step_le_one i.rev; omega
       step_ne_zero i := neg_ne_zero.mpr (p.1.step_ne_zero i.rev) },
     by
      rw [RevDeutschPath.final_def, Finset.sum_neg_distrib,
        Fintype.sum_equiv Fin.revPerm (fun i ↦ p.1.steps i.rev) p.1.steps fun _ ↦ rfl]
      have hp := p.2; rw [final_def] at hp; omega⟩
  invFun q :=
    ⟨{ steps i := -q.1.steps i.rev
       step_le_one i := by have := q.1.step_ge_neg_one i.rev; omega
       step_ne_zero i := neg_ne_zero.mpr (q.1.step_ne_zero i.rev) },
     by
      rw [final_def, Finset.sum_neg_distrib,
        Fintype.sum_equiv Fin.revPerm (fun i ↦ q.1.steps i.rev) q.1.steps fun _ ↦ rfl]
      have hq := q.2; rw [RevDeutschPath.final_def] at hq; omega⟩
  left_inv p := Subtype.ext (by ext i; simp)
  right_inv q := Subtype.ext (by ext i; simp)

/-- Reversing a path maps its height at step `k ≤ n` to the original height at step `n - k`. -/
theorem height_reverseEquiv {t j : ℤ} {n : ℕ}
    (p : { p : DeutschPath t n // p.final = j }) {k : ℕ} (hk : k ≤ n) :
    (reverseEquiv p).1.height k = p.1.height (n - k) := by
  rw [RevDeutschPath.height_def, height_def]
  change j + ∑ i : Fin n, (if (i : ℕ) < k then -p.1.steps i.rev else 0) =
    t + ∑ i : Fin n, if (i : ℕ) < n - k then p.1.steps i else 0
  have hneg : (∑ i : Fin n, if (i : ℕ) < k then -p.1.steps i.rev else 0) =
      -(∑ i : Fin n, if (i : ℕ) < k then p.1.steps i.rev else 0) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [hneg, sum_ite_lt_rev hk p.1.steps]
  have hp := p.2; rw [final_def] at hp; omega

@[simp] theorem staysAbove_reverseEquiv_iff {t j : ℤ} {n : ℕ}
    (p : { p : DeutschPath t n // p.final = j }) (lo : ℤ) :
    (reverseEquiv p).1.StaysAbove lo ↔ p.1.StaysAbove lo := by
  rw [RevDeutschPath.staysAbove_def, staysAbove_def]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have hrev := h (n - k) (Nat.sub_le n k)
    rwa [height_reverseEquiv p (Nat.sub_le n k), Nat.sub_sub_self hk] at hrev
  · rw [height_reverseEquiv p hk]; exact h (n - k) (Nat.sub_le n k)

@[simp] theorem inStrip_reverseEquiv_iff {t j : ℤ} {n : ℕ}
    (p : { p : DeutschPath t n // p.final = j }) (lo hi : ℤ) :
    (reverseEquiv p).1.InStrip lo hi ↔ p.1.InStrip lo hi := by
  rw [RevDeutschPath.inStrip_def, inStrip_def]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have hrev := h (n - k) (Nat.sub_le n k)
    rwa [height_reverseEquiv p (Nat.sub_le n k), Nat.sub_sub_self hk] at hrev
  · rw [height_reverseEquiv p hk]; exact h (n - k) (Nat.sub_le n k)

end DeutschPath

end

/-! ### Finite path sets and recursive counts -/

public section

open Finset

private def pathBox (t₀ lo : ℤ) (n : ℕ) : Finset (DeutschPath t₀ n) :=
  (Fintype.piFinset fun _ : Fin n ↦ (Finset.Icc (lo - (t₀ + (n : ℤ))) 1).erase 0).attach.image
    fun ⟨f, hf⟩ ↦
      { steps := f
        step_le_one i := (Finset.mem_Icc.mp (Finset.mem_erase.mp
          (Fintype.mem_piFinset.mp hf i)).2).2
        step_ne_zero i := (Finset.mem_erase.mp (Fintype.mem_piFinset.mp hf i)).1 }

private theorem mem_pathBox_of_staysAbove {t₀ lo : ℤ} {n : ℕ} {p : DeutschPath t₀ n}
    (hp : p.StaysAbove lo) : p ∈ pathBox t₀ lo n := by
  have hmem : p.steps ∈ Fintype.piFinset fun _ : Fin n ↦
      (Finset.Icc (lo - (t₀ + (n : ℤ))) 1).erase 0 := by
    rw [Fintype.mem_piFinset]
    intro i
    refine Finset.mem_erase.mpr ⟨p.step_ne_zero i, Finset.mem_Icc.mpr ⟨?_, p.step_le_one i⟩⟩
    exact p.step_ge_of_height_ge (hp (i.1 + 1) i.isLt)
  exact Finset.mem_image.mpr ⟨⟨p.steps, hmem⟩, Finset.mem_attach _ _, DeutschPath.ext rfl⟩

private theorem eq_of_init_eq_of_final_eq {t : ℤ} {n : ℕ} {p₁ p₂ : DeutschPath t (n + 1)}
    (hi : p₁.init = p₂.init) (hf : p₁.final = p₂.final) : p₁ = p₂ := by
  have h1 := congrArg DeutschPath.final p₁.snoc_init_lastStep
  have h2 := congrArg DeutschPath.final p₂.snoc_init_lastStep
  rw [DeutschPath.final_snoc, hi, hf] at h1
  rw [DeutschPath.final_snoc] at h2
  have hlast : p₁.lastStep = p₂.lastStep := by omega
  calc p₁ = p₁.init.snoc p₁.lastStep p₁.lastStep_le_one p₁.lastStep_ne_zero :=
        p₁.snoc_init_lastStep.symm
    _ = p₂.init.snoc p₂.lastStep p₂.lastStep_le_one p₂.lastStep_ne_zero := by
        ext i; simp [hi, hlast]
    _ = p₂ := p₂.snoc_init_lastStep

private theorem card_upStep_eq {t : ℤ} {n : ℕ} (j : ℕ)
    (S : Finset (DeutschPath t (n + 1))) (T : Finset (DeutschPath t n))
    (hS : ∀ p ∈ S, p.final = (j + 1 : ℤ) ∧ (p.lastStep = 1 → p.init ∈ T))
    (hT : ∀ q ∈ T, q.snoc 1 le_rfl one_ne_zero ∈ S) :
    (S.filter fun p ↦ p.lastStep = 1).card = T.card :=
  Finset.card_bij (fun p _ ↦ p.init)
    (fun p hp ↦ (hS p (Finset.mem_filter.mp hp).1).2 (Finset.mem_filter.mp hp).2)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ eq_of_init_eq_of_final_eq heq
      ((hS p₁ (Finset.mem_filter.mp hp₁).1).1.trans
        (hS p₂ (Finset.mem_filter.mp hp₂).1).1.symm))
    (fun q hq ↦ ⟨q.snoc 1 le_rfl one_ne_zero,
      Finset.mem_filter.mpr ⟨hT q hq, DeutschPath.lastStep_snoc _ _ _ _⟩,
      DeutschPath.init_snoc _ _ _ _⟩)

private theorem card_downStep_eq_sum {t : ℤ} {n : ℕ} (j : ℕ)
    (S : Finset (DeutschPath t (n + 1))) (K : Finset ℕ) (F : ℕ → Finset (DeutschPath t n))
    (hS : ∀ p ∈ S, p.final = (j : ℤ) ∧
      p.init.final.toNat ∈ K ∧ (0 : ℤ) ≤ p.init.final ∧ p.init ∈ F p.init.final.toNat)
    (hF : ∀ k ∈ K, j + 1 ≤ k ∧ ∀ q ∈ F k, q.final = (k : ℤ) ∧
      ∀ (hs1 : (j : ℤ) - k ≤ 1) (hs0 : (j : ℤ) - k ≠ 0),
        q.snoc ((j : ℤ) - k) hs1 hs0 ∈ S) :
    S.card = ∑ k ∈ K, (F k).card := by
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ ⟨p.init.final.toNat, p.init⟩)
    (fun p hp ↦ Finset.mem_sigma.mpr ⟨(hS p hp).2.1, (hS p hp).2.2.2⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦
      eq_of_init_eq_of_final_eq (congrArg Sigma.snd heq) ((hS p₁ hp₁).1.trans (hS p₂ hp₂).1.symm))
    (fun ⟨k, q⟩ hmem ↦ by
      rw [Finset.mem_sigma] at hmem
      have hkk := hF k hmem.1
      have hq := hkk.2 q hmem.2
      refine ⟨q.snoc ((j : ℤ) - k) (by omega) (by omega), hq.2 _ _, ?_⟩
      ext <;> simp [hq.1])

private theorem card_zero_len_eq {t₀ : ℤ} (S : Finset (DeutschPath t₀ 0)) (P : Prop)
    [Decidable P] (h : ∀ p : DeutschPath t₀ 0, p ∈ S ↔ P) : S.card = if P then 1 else 0 := by
  by_cases hP : P
  · have hS : S = {DeutschPath.nil t₀} := by
      ext p; rw [h p, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim p _, fun _ ↦ hP⟩
    simp [hS, hP]
  · have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ hP ((h p).mp hp)
    simp [hS, hP]

private theorem staysAbove_init {t : ℤ} {n : ℕ} {p : DeutschPath t (n + 1)} {lo : ℤ}
    (h : p.StaysAbove lo) : p.init.StaysAbove lo :=
  ((DeutschPath.staysAbove_snoc_iff _ _ _ _ lo).mp (p.snoc_init_lastStep.symm ▸ h)).1

private theorem inStrip_init {t : ℤ} {n : ℕ} {p : DeutschPath t (n + 1)} {lo hi : ℤ}
    (h : p.InStrip lo hi) : p.init.InStrip lo hi :=
  ((DeutschPath.inStrip_snoc_iff _ _ _ _ lo hi).mp (p.snoc_init_lastStep.symm ▸ h)).1

private theorem final_init_add_lastStep {t : ℤ} {n : ℕ} (p : DeutschPath t (n + 1)) :
    p.init.final + p.lastStep = p.final := by
  have h := congrArg DeutschPath.final p.snoc_init_lastStep
  rwa [DeutschPath.final_snoc] at h

/-- Finite set of Deutsch paths of length `n` starting at `t`, ending at `j`, and staying
nonnegative. -/
def deutschNonnegFinset (t j n : ℕ) : Finset (DeutschPath (t : ℤ) n) :=
  (pathBox (t : ℤ) 0 n).filter fun p ↦ p.StaysAbove 0 ∧ p.final = (j : ℤ)

/-- Membership characterization for `deutschNonnegFinset`. -/
theorem mem_deutschNonnegFinset {t j n : ℕ} (p : DeutschPath (t : ℤ) n) :
    p ∈ deutschNonnegFinset t j n ↔ p.StaysAbove 0 ∧ p.final = (j : ℤ) := by
  rw [deutschNonnegFinset, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_pathBox_of_staysAbove h.1, h⟩⟩

/-- Number of nonnegative Deutsch paths of length `n` from `(0, t)` to `(n, j)`. -/
@[expose] def deutschNonnegCount (t j n : ℕ) : ℕ := (deutschNonnegFinset t j n).card

/-- `deutschNonnegCount` agrees with the `Set.ncard` of the full set of nonnegative paths. -/
theorem deutschNonnegCount_eq_ncard (t j n : ℕ) :
    deutschNonnegCount t j n =
      Set.ncard { p : DeutschPath (t : ℤ) n | p.StaysAbove 0 ∧ p.final = (j : ℤ) } := by
  rw [deutschNonnegCount, ← Set.ncard_coe_finset]
  congr 1; ext p; exact mem_deutschNonnegFinset p

/-- Base case (`n = 0`) for `deutschNonnegCount`. -/
theorem deutschNonnegCount_zero (t j : ℕ) :
    deutschNonnegCount t j 0 = if t = j then 1 else 0 := by
  rw [deutschNonnegCount]
  refine card_zero_len_eq _ (t = j) fun p ↦ ?_
  rw [mem_deutschNonnegFinset, Subsingleton.elim p (DeutschPath.nil (t : ℤ)), DeutschPath.final_nil]
  refine ⟨fun h ↦ by omega, fun h ↦ ⟨fun k hk ↦ ?_, by omega⟩⟩
  obtain rfl : k = 0 := Nat.le_zero.mp hk; simp

/-- No nonnegative Deutsch path of length `n` starting at `t` can end at `j > t + n`. -/
theorem deutschNonnegCount_eq_zero_of_lt {t j n : ℕ} (h : t + n < j) :
    deutschNonnegCount t j n = 0 := by
  rw [deutschNonnegCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_deutschNonnegFinset] at hp
  have hle := p.height_le_add n
  rw [p.height_self, hp.2] at hle; omega

/-- Recurrence at `j = 0` for `deutschNonnegCount` at length `n + 1`. -/
theorem deutschNonnegCount_succ_zero (t n : ℕ) :
    deutschNonnegCount t 0 (n + 1) =
      ∑ k ∈ Finset.Icc 1 (t + n), deutschNonnegCount t k n := by
  rw [deutschNonnegCount]
  refine card_downStep_eq_sum 0 (deutschNonnegFinset t 0 (n + 1)) (Finset.Icc 1 (t + n))
    (fun k ↦ deutschNonnegFinset t k n) (fun p hp ↦ ?_) (fun k hk ↦ ?_)
  · rw [mem_deutschNonnegFinset] at hp
    have hst := staysAbove_init hp.1
    have hfin := final_init_add_lastStep p
    have h0 := hst n le_rfl; rw [p.init.height_self] at h0
    have hstep : p.lastStep ≤ -1 := by
      have h1 := p.lastStep_le_one; have hz := p.lastStep_ne_zero; omega
    have hle : p.init.final ≤ (t : ℤ) + (n : ℤ) := by simpa using p.init.height_le_add n
    exact ⟨hp.2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h0,
      (mem_deutschNonnegFinset _).mpr ⟨hst, by omega⟩⟩
  · rw [Finset.mem_Icc] at hk
    refine ⟨hk.1, fun q hq ↦ ⟨((mem_deutschNonnegFinset _).mp hq).2, fun hs1 hs0 ↦ ?_⟩⟩
    rw [mem_deutschNonnegFinset] at hq ⊢
    rw [DeutschPath.staysAbove_snoc_iff, DeutschPath.final_snoc, hq.2]
    exact ⟨⟨hq.1, by omega⟩, by omega⟩

/-- Recurrence at `j + 1` for `deutschNonnegCount` at length `n + 1`. -/
theorem deutschNonnegCount_succ_succ (t j n : ℕ) :
    deutschNonnegCount t (j + 1) (n + 1) =
      deutschNonnegCount t j n +
        ∑ k ∈ Finset.Icc (j + 2) (t + n), deutschNonnegCount t k n := by
  rw [deutschNonnegCount]
  let S := deutschNonnegFinset t (j + 1) (n + 1)
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun p ↦ p.lastStep = 1)]
  congr 1
  · refine card_upStep_eq j S (deutschNonnegFinset t j n) (fun p hp ↦ ?_) (fun q hq ↦ ?_)
    · rw [mem_deutschNonnegFinset] at hp
      refine ⟨by simpa using hp.2, fun hlast ↦ ?_⟩
      have hfin := final_init_add_lastStep p
      exact (mem_deutschNonnegFinset _).mpr ⟨staysAbove_init hp.1, by omega⟩
    · rw [mem_deutschNonnegFinset] at hq ⊢
      rw [DeutschPath.staysAbove_snoc_iff, DeutschPath.final_snoc, hq.2]
      exact ⟨⟨hq.1, by omega⟩, by omega⟩
  · refine card_downStep_eq_sum (j + 1) _ (Finset.Icc (j + 2) (t + n))
      (fun k ↦ deutschNonnegFinset t k n) (fun p hp ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_filter, mem_deutschNonnegFinset] at hp
      have hstep : p.lastStep ≤ -1 := by
        have h1 := p.lastStep_le_one; have hz := p.lastStep_ne_zero; have hne1 := hp.2; omega
      have hst := staysAbove_init hp.1.1
      have hfin := final_init_add_lastStep p
      have hle : p.init.final ≤ (t : ℤ) + (n : ℤ) := by simpa using p.init.height_le_add n
      have h0 := hst n le_rfl; rw [p.init.height_self] at h0
      exact ⟨hp.1.2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h0,
        (mem_deutschNonnegFinset _).mpr ⟨hst, by omega⟩⟩
    · rw [Finset.mem_Icc] at hk
      refine ⟨hk.1, fun q hq ↦ ⟨((mem_deutschNonnegFinset _).mp hq).2, fun hs1 hs0 ↦ ?_⟩⟩
      rw [mem_deutschNonnegFinset] at hq
      rw [Finset.mem_filter, mem_deutschNonnegFinset, DeutschPath.staysAbove_snoc_iff,
        DeutschPath.final_snoc, DeutschPath.lastStep_snoc, hq.2]
      exact ⟨⟨⟨hq.1, by omega⟩, by omega⟩, by omega⟩

/-- Unified one-step recurrence for `deutschNonnegCount`. -/
theorem deutschNonnegCount_succ (t j n : ℕ) :
    deutschNonnegCount t j (n + 1) =
      (if 0 < j then deutschNonnegCount t (j - 1) n else 0) +
        ∑ k ∈ Finset.Icc (j + 1) (t + n), deutschNonnegCount t k n := by
  cases j with
  | zero => simp [deutschNonnegCount_succ_zero]
  | succ j' => simp [deutschNonnegCount_succ_succ]

/-- Finite set of Deutsch paths of length `n` starting at `t`, ending at `j`, and staying inside
the closed strip `[0, m - 1]`. -/
def deutschStripFinset (m t j n : ℕ) : Finset (DeutschPath (t : ℤ) n) :=
  (pathBox (t : ℤ) 0 n).filter fun p ↦ p.InStrip 0 ((m : ℤ) - 1) ∧ p.final = (j : ℤ)

/-- Membership characterization for `deutschStripFinset`. -/
theorem mem_deutschStripFinset {m t j n : ℕ} (p : DeutschPath (t : ℤ) n) :
    p ∈ deutschStripFinset m t j n ↔ p.InStrip 0 ((m : ℤ) - 1) ∧ p.final = (j : ℤ) := by
  rw [deutschStripFinset, Finset.mem_filter]
  exact ⟨fun h ↦ h.2,
    fun h ↦ ⟨mem_pathBox_of_staysAbove (DeutschPath.staysAbove_of_inStrip h.1), h⟩⟩

/-- Number of Deutsch paths of length `n` from `(0, t)` to `(n, j)` staying in `[0, m - 1]`. -/
@[expose] def deutschStripCount (m t j n : ℕ) : ℕ := (deutschStripFinset m t j n).card

/-- `deutschStripCount` agrees with the `Set.ncard` of the full strip-constrained path set. -/
theorem deutschStripCount_eq_ncard (m t j n : ℕ) :
    deutschStripCount m t j n =
      Set.ncard { p : DeutschPath (t : ℤ) n | p.InStrip 0 ((m : ℤ) - 1) ∧ p.final = (j : ℤ) } := by
  rw [deutschStripCount, ← Set.ncard_coe_finset]
  congr 1; ext p; exact mem_deutschStripFinset p

/-- If the starting height `t` is at least `m`, no path stays in `[0, m - 1]`. -/
theorem deutschStripCount_eq_zero_of_le_left {m t j n : ℕ} (h : m ≤ t) :
    deutschStripCount m t j n = 0 := by
  rw [deutschStripCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_deutschStripFinset] at hp
  have h0 := (hp.1 0 (Nat.zero_le n)).2
  rw [p.height_zero] at h0; omega

/-- If the target height `j` is at least `m`, no path ends inside `[0, m - 1]`. -/
theorem deutschStripCount_eq_zero_of_le_right {m t j n : ℕ} (h : m ≤ j) :
    deutschStripCount m t j n = 0 := by
  rw [deutschStripCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_deutschStripFinset] at hp
  have hn := (hp.1 n le_rfl).2
  rw [p.height_self, hp.2] at hn; omega

/-- Base case (`n = 0`) for `deutschStripCount`. -/
theorem deutschStripCount_zero (m t j : ℕ) :
    deutschStripCount m t j 0 = if t = j ∧ t < m then 1 else 0 := by
  rw [deutschStripCount]
  refine card_zero_len_eq _ (t = j ∧ t < m) fun p ↦ ?_
  rw [mem_deutschStripFinset, Subsingleton.elim p (DeutschPath.nil (t : ℤ)), DeutschPath.final_nil]
  refine ⟨fun ⟨hs, hf⟩ ↦ ⟨by omega, by have := (hs 0 le_rfl).2; simp at this; omega⟩, ?_⟩
  rintro ⟨rfl, htm⟩
  refine ⟨fun k hk ↦ ?_, rfl⟩
  obtain rfl : k = 0 := Nat.le_zero.mp hk; simp; omega

/-- One-step recurrence for `deutschStripCount` when `j < m`. -/
theorem deutschStripCount_succ (m t j n : ℕ) (hj : j < m) :
    deutschStripCount m t j (n + 1) =
      (if 0 < j then deutschStripCount m t (j - 1) n else 0) +
        ∑ k ∈ Finset.Ico (j + 1) m, deutschStripCount m t k n := by
  rw [deutschStripCount]
  let S := deutschStripFinset m t j (n + 1)
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun p ↦ p.lastStep = 1)]
  congr 1
  · by_cases hj0 : 0 < j
    · simp only [hj0, ↓reduceIte]
      refine card_upStep_eq (j - 1) S (deutschStripFinset m t (j - 1) n) (fun p hp ↦ ?_)
        (fun q hq ↦ ?_)
      · rw [mem_deutschStripFinset] at hp
        refine ⟨by rw [hp.2]; omega, fun hlast ↦ ?_⟩
        have hfin := final_init_add_lastStep p
        exact (mem_deutschStripFinset _).mpr ⟨inStrip_init hp.1, by omega⟩
      · rw [mem_deutschStripFinset] at hq ⊢
        rw [DeutschPath.inStrip_snoc_iff, DeutschPath.final_snoc, hq.2]
        exact ⟨⟨hq.1, by omega, by omega⟩, by omega⟩
    · simp only [hj0, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [Finset.mem_filter, mem_deutschStripFinset] at hp
      have hst := inStrip_init hp.1.1
      have hfin := final_init_add_lastStep p
      have h0 := (hst n le_rfl).1; rw [p.init.height_self] at h0; omega
  · refine card_downStep_eq_sum j _ (Finset.Ico (j + 1) m)
      (fun k ↦ deutschStripFinset m t k n) (fun p hp ↦ ?_) (fun k hk ↦ ?_)
    · rw [Finset.mem_filter, mem_deutschStripFinset] at hp
      have hstep : p.lastStep ≤ -1 := by
        have h1 := p.lastStep_le_one; have hz := p.lastStep_ne_zero; have hne1 := hp.2; omega
      have hst := inStrip_init hp.1.1
      have hfin := final_init_add_lastStep p
      have hbound := hst n le_rfl; rw [p.init.height_self] at hbound
      exact ⟨hp.1.2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hbound.1,
        (mem_deutschStripFinset _).mpr ⟨hst, by omega⟩⟩
    · rw [Finset.mem_Ico] at hk
      refine ⟨hk.1, fun q hq ↦ ⟨((mem_deutschStripFinset _).mp hq).2, fun hs1 hs0 ↦ ?_⟩⟩
      rw [mem_deutschStripFinset] at hq
      rw [Finset.mem_filter, mem_deutschStripFinset, DeutschPath.inStrip_snoc_iff,
        DeutschPath.final_snoc, DeutschPath.lastStep_snoc, hq.2]
      exact ⟨⟨⟨hq.1, by omega, by omega⟩, by omega⟩, by omega⟩

/-- When `t + n < m`, the upper strip boundary `m - 1` is never reached, so `deutschStripCount`
agrees with `deutschNonnegCount`. -/
theorem deutschStripCount_eq_deutschNonnegCount_of_lt {m t j n : ℕ} (h : t + n < m) :
    deutschStripCount m t j n = deutschNonnegCount t j n := by
  rw [deutschStripCount, deutschNonnegCount]
  congr 1; ext p
  rw [mem_deutschStripFinset, mem_deutschNonnegFinset, DeutschPath.inStrip_def,
    DeutschPath.staysAbove_def]
  refine ⟨fun ⟨hp, hf⟩ ↦ ⟨fun k hk ↦ (hp k hk).1, hf⟩, fun ⟨hp, hf⟩ ↦ ⟨fun k hk ↦ ?_, hf⟩⟩
  exact ⟨hp k hk, by have := p.height_le_add k; omega⟩

/-- Finite set of Deutsch paths of length `n` starting at `0`, ending at `i`, and staying in
the negative-boundary strip `[-t, h]`. -/
def deutschNegStripFinset (t h : ℕ) (i : ℤ) (n : ℕ) : Finset (DeutschPath 0 n) :=
  (pathBox 0 (-(t : ℤ)) n).filter fun p ↦ p.InStrip (-(t : ℤ)) (h : ℤ) ∧ p.final = i

/-- Membership characterization for `deutschNegStripFinset`. -/
theorem mem_deutschNegStripFinset {t h : ℕ} {i : ℤ} {n : ℕ} (p : DeutschPath 0 n) :
    p ∈ deutschNegStripFinset t h i n ↔ p.InStrip (-(t : ℤ)) (h : ℤ) ∧ p.final = i := by
  rw [deutschNegStripFinset, Finset.mem_filter]
  exact ⟨fun hmem ↦ hmem.2,
    fun hmem ↦ ⟨mem_pathBox_of_staysAbove (DeutschPath.staysAbove_of_inStrip hmem.1), hmem⟩⟩

/-- Number of Deutsch paths of length `n` from `(0, 0)` to `(n, i)` in the strip `[-t, h]`. -/
@[expose] def deutschNegStripCount (t h : ℕ) (i : ℤ) (n : ℕ) : ℕ :=
  (deutschNegStripFinset t h i n).card

/-- `deutschNegStripCount` agrees with the `Set.ncard` of the full negative-boundary path set. -/
theorem deutschNegStripCount_eq_ncard (t h : ℕ) (i : ℤ) (n : ℕ) :
    deutschNegStripCount t h i n =
      Set.ncard { p : DeutschPath 0 n | p.InStrip (-(t : ℤ)) (h : ℤ) ∧ p.final = i } := by
  rw [deutschNegStripCount, ← Set.ncard_coe_finset]
  congr 1; ext p; exact mem_deutschNegStripFinset p

/-- Vertical shift correspondence identifying paths from `(0, 0)` to `(n, i)` in `[-t, h]` with
paths from `(0, t)` to `(n, i + t)` in `[0, h + t]`. -/
theorem deutschNegStripCount_eq_deutschStripCount {t h : ℕ} {i : ℤ} (n : ℕ)
    (hi1 : -(t : ℤ) ≤ i) (hi2 : i ≤ (h : ℤ)) :
    deutschNegStripCount t h i n = deutschStripCount (h + t + 1) t (i + t).toNat n := by
  rw [deutschNegStripCount, deutschStripCount]
  refine Finset.card_bij
    (fun p _ ↦ ⟨p.steps, p.step_le_one, p.step_ne_zero⟩)
    (fun p hp ↦ ?_)
    (fun p₁ _ p₂ _ heq ↦ by ext j; exact congrArg (fun q : DeutschPath (t : ℤ) n ↦ q.steps j) heq)
    (fun q hq ↦ ?_)
  · rw [mem_deutschNegStripFinset] at hp
    rw [mem_deutschStripFinset]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le hk with hkn | hlt
      · have heq : (⟨p.steps, p.step_le_one, p.step_ne_zero⟩ : DeutschPath (t : ℤ) n).height k =
            p.final + (t : ℤ) := by
          rw [hkn]; simp [DeutschPath.final_def, add_comm]
        rw [heq, hp.2]; omega
      · have hhk := hp.1 k (le_of_lt hlt)
        have heq : (⟨p.steps, p.step_le_one, p.step_ne_zero⟩ : DeutschPath (t : ℤ) n).height k =
            p.height k + (t : ℤ) := by simp [DeutschPath.height_def, add_comm]
        omega
    · have heq : (⟨p.steps, p.step_le_one, p.step_ne_zero⟩ : DeutschPath (t : ℤ) n).final =
          p.final + (t : ℤ) := by simp [DeutschPath.final_def, add_comm]
      rw [heq, hp.2]; omega
  · rw [mem_deutschStripFinset] at hq
    refine ⟨⟨q.steps, q.step_le_one, q.step_ne_zero⟩, ?_, rfl⟩
    rw [mem_deutschNegStripFinset]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · have hhk := hq.1 k hk
      have heq : (⟨q.steps, q.step_le_one, q.step_ne_zero⟩ : DeutschPath 0 n).height k + (t : ℤ) =
          q.height k := by simp [DeutschPath.height_def, add_comm]
      omega
    · have heq : (⟨q.steps, q.step_le_one, q.step_ne_zero⟩ : DeutschPath 0 n).final + (t : ℤ) =
          q.final := by simp [DeutschPath.final_def, add_comm]
      rw [hq.2] at heq; omega

/-! ### Concrete path-count witnesses -/

/-- Concrete path count: there is a unique nonnegative Deutsch path of length `2` from `(0, 0)`
to `(2, 0)` (namely `(+1, -1)`). -/
theorem deutschNonnegCount_zero_zero_two : deutschNonnegCount 0 0 2 = 1 := by
  rw [deutschNonnegCount_succ_zero, show Finset.Icc 1 (0 + 1) = {1} from rfl, Finset.sum_singleton,
    deutschNonnegCount_succ_succ, show Finset.Icc (0 + 2) (0 + 0) = ∅ from by simp,
    Finset.sum_empty, add_zero, deutschNonnegCount_zero]
  simp

/-- Concrete path count: there are exactly `3` nonnegative Deutsch paths of length `3` from
`(0, 1)` to `(3, 0)` (steps `(-1, +1, -1)`, `(+1, -1, -1)`, and `(+1, +1, -3)`). -/
theorem deutschNonnegCount_one_zero_three : deutschNonnegCount 1 0 3 = 3 := by
  have h10 : deutschNonnegCount 1 0 1 = 1 := by
    rw [deutschNonnegCount_succ_zero, show Finset.Icc 1 (1 + 0) = {1} from rfl]
    simp [deutschNonnegCount_zero]
  have h11 : deutschNonnegCount 1 1 1 = 0 := by
    rw [deutschNonnegCount_succ_succ, show Finset.Icc (0 + 2) (1 + 0) = ∅ from by simp]
    simp [deutschNonnegCount_zero]
  have h12 : deutschNonnegCount 1 2 1 = 1 := by
    rw [deutschNonnegCount_succ_succ, show Finset.Icc (1 + 2) (1 + 0) = ∅ from by simp]
    simp [deutschNonnegCount_zero]
  have h21 : deutschNonnegCount 1 1 2 = 2 := by
    rw [deutschNonnegCount_succ_succ, show Finset.Icc (0 + 2) (1 + 1) = {2} from rfl,
      Finset.sum_singleton, h10, h12]
  have h22 : deutschNonnegCount 1 2 2 = 0 := by
    rw [deutschNonnegCount_succ_succ, show Finset.Icc (1 + 2) (1 + 1) = ∅ from by simp]; simp [h11]
  have h23 : deutschNonnegCount 1 3 2 = 1 := by
    rw [deutschNonnegCount_succ_succ, show Finset.Icc (2 + 2) (1 + 1) = ∅ from by simp]; simp [h12]
  rw [deutschNonnegCount_succ_zero, show Finset.Icc 1 (1 + 2) = {1, 2, 3} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h21, h22, h23]
  rfl

/-- Concrete strip count: there is `1` Deutsch path of length `1` from `(0, 0)` to `(1, 1)` in
the strip `[0, 1]`. -/
theorem deutschStripCount_two_zero_one_one : deutschStripCount 2 0 1 1 = 1 := by
  rw [deutschStripCount_succ 2 0 1 0 (by omega), show Finset.Ico (1 + 1) 2 = ∅ from by simp]
  simp [deutschStripCount_zero]

/-- Concrete negative-boundary count: no Deutsch path of length `2` from `(0, 0)` to `(2, -1)`
stays inside `[-1, 0]`. -/
theorem deutschNegStripCount_one_zero_neg_one_two : deutschNegStripCount 1 0 (-1) 2 = 0 := by
  rw [deutschNegStripCount_eq_deutschStripCount 2 (by omega) (by omega),
    show (0 + 1 + 1 : ℕ) = 2 from rfl, show ((-1 : ℤ) + (1 : ℕ)).toNat = 0 from rfl,
    deutschStripCount_succ 2 1 0 1 (by omega), show Finset.Ico (0 + 1) 2 = {1} from rfl]
  simp only [Finset.sum_singleton, Nat.lt_irrefl, ↓reduceIte, zero_add]
  rw [deutschStripCount_succ 2 1 1 0 (by omega), show Finset.Ico (1 + 1) 2 = ∅ from by simp]
  simp [deutschStripCount_zero]

/-- Concrete negative-boundary count: there is `1` Deutsch path of length `3` from `(0, 0)` to
`(3, -1)` in `[-1, 0]` (namely `(-1, +1, -1)`). -/
theorem deutschNegStripCount_one_zero_neg_one_three : deutschNegStripCount 1 0 (-1) 3 = 1 := by
  rw [deutschNegStripCount_eq_deutschStripCount 3 (by omega) (by omega)]
  have hs10 : deutschStripCount 2 1 0 1 = 1 := by
    rw [deutschStripCount_succ 2 1 0 0 (by omega), show Finset.Ico (0 + 1) 2 = {1} from rfl]
    simp [deutschStripCount_zero]
  have hs12 : deutschStripCount 2 1 1 2 = 1 := by
    rw [deutschStripCount_succ 2 1 1 1 (by omega), show Finset.Ico (1 + 1) 2 = ∅ from by simp]
    simp [hs10]
  rw [show (0 + 1 + 1 : ℕ) = 2 from rfl, show ((-1 : ℤ) + (1 : ℕ)).toNat = 0 from rfl,
    deutschStripCount_succ 2 1 0 2 (by omega), show Finset.Ico (0 + 1) 2 = {1} from rfl]
  simp [hs12]

end

end Papers.arxiv_2108_12797
