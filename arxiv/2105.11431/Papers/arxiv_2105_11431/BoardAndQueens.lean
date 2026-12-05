module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zur Luria, Michael Simkin, "A lower bound
   for the $n$-queens problem", arXiv:2105.11431 (v2), https://arxiv.org/abs/2105.11431.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11431.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Abel

/-!
# Combinatorial Properties of the Chessboard, Lines, Far Diagonals, and Safe Absorbers

Combinatorial lemmas for the $n$-queens construction of Luria and Simkin
(`arXiv:2105.11431v2`, Sections 1–4):

- **Board and line cardinalities**: `card_board`, `card_line_univ`, `card_linesOfSquare`,
  `card_lineSquares`, `disjoint_lineSquares_of_kind_eq`, `card_inter_lineSquares_le_one`,
  `card_inter_lineSquares_le`, and line-sharing characterizations.
- **Diagonal intersections and far-diagonal counts**: `shareDiag_toroidal_of_shareDiag`,
  `shareDiag_swap_iff`, `shareLine_of_shareNonToroidalLine`, `card_torDiag1`, `card_torDiag2`,
  `card_farDiag1`, and `card_farDiag2`.
- **Configuration bounds**: `IsPartialNQueens.inj_fst`, `IsPartialNQueens.inj_snd`,
  `IsPartialNQueens.card_le`, `IsPartialToroidalNQueens.card_le`,
  `IsPartialToroidalNQueens.card_inter_lineSquares_le_one`, and `queenCount_le_factorial`.
- **Availability and safe absorbers**: `sum_availableCountOnLine_eq`,
  `safeAbsorbers_mono_of_toroidal` (Observation `obs:safe absorbers survive`),
  `safeAbsorbers_subset_absorbers_of_toroidal`, and `fig_safe_absorber_example`
  (``).

## Source correspondence

* `torus.tex`:
  - Section 1 (`torus.tex:154`) and Subsection `Notation and terminology`
    (`torus.tex:167-176`): line sizes and $\mathcal{Q}(n) \le n!$.
  - Section `` (`torus.tex:243, 299`): $|\mathcal{L}| = 4n$, line intersections,
    and $\sum S_\ell = 4|\mathcal{A}|$.
  - Section ``: Observation ``
    (`torus.tex:412-420`, `safeAbsorbers_mono_of_toroidal`), safe-absorber soundness
    (`torus.tex:390-396, 412-420`, `safeAbsorbers_subset_absorbers_of_toroidal`), far-diagonal
    counts (`torus.tex:388, 484`, `card_farDiag1`, `card_farDiag2`), and the $8 \times 8$
    witness `` (`torus.tex:398-408`, `fig_safe_absorber_example`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_11431

open scoped Nat

/-! ### Board and Line Cardinalities -/

/-- The $n \times n$ board has $n^2$ squares. -/
theorem card_board (n : ℕ) : Fintype.card (Board n) = n ^ 2 := by
  simp [sq]

/-- There are $4n$ toroidal lines on the $n \times n$ board. -/
theorem card_line_univ (n : ℕ) : Fintype.card (Line n) = 4 * n := by
  simp

/-- A square lies on a line iff the line is one of its four incident lines. -/
theorem shareLine_iff_exists_line {n : ℕ} (p q : Board n) :
    ShareLine p q ↔ ∃ ℓ : Line n, p ∈ lineSquares n ℓ ∧ q ∈ lineSquares n ℓ := by
  rw [shareLine_iff]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨(.row, p.1), by simp, by simp [h]⟩
    · exact ⟨(.col, p.2), by simp, by simp [h]⟩
    · exact ⟨(.torAdd, p.1 + p.2), by simp, by simp [h]⟩
    · exact ⟨(.torSub, p.1 - p.2), by simp, by simp [h]⟩
  · rintro ⟨⟨k, i⟩, hp, hq⟩
    cases k <;> simp at hp hq
    · exact Or.inl (hp.trans hq.symm)
    · exact Or.inr (Or.inl (hp.trans hq.symm))
    · exact Or.inr (Or.inr (Or.inl (hp.trans hq.symm)))
    · exact Or.inr (Or.inr (Or.inr (hp.trans hq.symm)))

/-- Two squares share a toroidal line iff their sets of incident lines overlap. -/
theorem shareLine_iff_not_disjoint_linesOfSquare {n : ℕ} (p q : Board n) :
    ShareLine p q ↔ ¬Disjoint (linesOfSquare p) (linesOfSquare q) := by
  rw [shareLine_iff_exists_line, Finset.not_disjoint_iff]
  simp only [mem_lineSquares_iff_mem_linesOfSquare]

/-- Every square lies on exactly 4 distinct toroidal lines. -/
@[simp]
theorem card_linesOfSquare {n : ℕ} (p : Board n) : (linesOfSquare p).card = 4 := by
  rw [linesOfSquare_def, Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp)]
  simp

/-- Every toroidal line contains exactly $n$ squares. -/
@[simp]
theorem card_lineSquares (n : ℕ) (ℓ : Line n) : (lineSquares n ℓ).card = n := by
  rcases ℓ with ⟨k, i⟩
  have : NeZero n := ⟨Nat.ne_of_gt i.pos⟩
  cases k
  · refine (Finset.card_bij (s := (Finset.univ : Finset (Fin n)))
      (t := lineSquares n (.row, i)) (fun j _ => (i, j)) (fun j _ => by simp)
      (fun _ _ _ _ h => (Prod.ext_iff.mp h).2) ?_).symm.trans (by simp)
    intro p hp; rw [mem_lineSquares_row] at hp
    exact ⟨p.2, Finset.mem_univ _, Prod.ext hp.symm rfl⟩
  · refine (Finset.card_bij (s := (Finset.univ : Finset (Fin n)))
      (t := lineSquares n (.col, i)) (fun j _ => (j, i)) (fun j _ => by simp)
      (fun _ _ _ _ h => (Prod.ext_iff.mp h).1) ?_).symm.trans (by simp)
    intro p hp; rw [mem_lineSquares_col] at hp
    exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp.symm⟩
  · refine (Finset.card_bij (s := (Finset.univ : Finset (Fin n)))
      (t := lineSquares n (.torAdd, i)) (fun j _ => (j, i - j))
      (fun j _ => by simp [add_sub_cancel])
      (fun _ _ _ _ h => (Prod.ext_iff.mp h).1) ?_).symm.trans (by simp)
    intro p hp; rw [mem_lineSquares_torAdd] at hp
    exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl (by rw [← hp, add_sub_cancel_left])⟩
  · refine (Finset.card_bij (s := (Finset.univ : Finset (Fin n)))
      (t := lineSquares n (.torSub, i)) (fun j _ => (i + j, j))
      (fun j _ => by simp [add_sub_cancel_right])
      (fun _ _ _ _ h => (Prod.ext_iff.mp h).2) ?_).symm.trans (by simp)
    intro p hp; rw [mem_lineSquares_torSub] at hp
    exact ⟨p.2, Finset.mem_univ _, Prod.ext (by rw [← hp, sub_add_cancel]) rfl⟩

/-- Distinct parallel lines of the same kind are disjoint. -/
theorem disjoint_lineSquares_of_kind_eq {n : ℕ} {k : LineKind} {i j : Fin n} (hij : i ≠ j) :
    Disjoint (lineSquares n (k, i)) (lineSquares n (k, j)) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  cases k <;> simp_all

/-- Any two distinct lines, at least one of which is a row or column (or both of the same kind),
intersect in at most one square. -/
theorem card_inter_lineSquares_le_one {n : ℕ} {ℓ₁ ℓ₂ : Line n} (hne : ℓ₁ ≠ ℓ₂)
    (hk : ℓ₁.1 = .row ∨ ℓ₁.1 = .col ∨ ℓ₂.1 = .row ∨ ℓ₂.1 = .col ∨ ℓ₁.1 = ℓ₂.1) :
    (lineSquares n ℓ₁ ∩ lineSquares n ℓ₂).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  rw [Finset.mem_inter] at hp hq
  rcases ℓ₁ with ⟨k₁, i₁⟩; rcases ℓ₂ with ⟨k₂, i₂⟩
  have : NeZero n := ⟨Nat.ne_of_gt i₁.pos⟩
  rcases p with ⟨px, py⟩; rcases q with ⟨qx, qy⟩
  have hneq : k₁ = k₂ → i₁ ≠ i₂ := by rintro rfl hi; exact hne (Prod.ext rfl hi)
  cases k₁ <;> cases k₂
  · simp only [mem_lineSquares_row] at hp; exact absurd (hp.1.symm.trans hp.2) (hneq rfl)
  · simp only [mem_lineSquares_row, mem_lineSquares_col] at hp hq
    exact Prod.ext (hp.1.trans hq.1.symm) (hp.2.trans hq.2.symm)
  · simp only [mem_lineSquares_row, mem_lineSquares_torAdd] at hp hq
    have hx : px = qx := hp.1.trans hq.1.symm
    have hs : px + py = qx + qy := hp.2.trans hq.2.symm
    rw [hx] at hs; exact Prod.ext hx (add_left_cancel hs)
  · simp only [mem_lineSquares_row, mem_lineSquares_torSub] at hp hq
    have hx : px = qx := hp.1.trans hq.1.symm
    have hd : px - py = qx - qy := hp.2.trans hq.2.symm
    rw [hx] at hd; exact Prod.ext hx (sub_right_inj.mp hd)
  · simp only [mem_lineSquares_col, mem_lineSquares_row] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) (hp.1.trans hq.1.symm)
  · simp only [mem_lineSquares_col] at hp; exact absurd (hp.1.symm.trans hp.2) (hneq rfl)
  · simp only [mem_lineSquares_col, mem_lineSquares_torAdd] at hp hq
    have hy : py = qy := hp.1.trans hq.1.symm
    have hs : px + py = qx + qy := hp.2.trans hq.2.symm
    rw [hy] at hs; exact Prod.ext (add_right_cancel hs) hy
  · simp only [mem_lineSquares_col, mem_lineSquares_torSub] at hp hq
    have hy : py = qy := hp.1.trans hq.1.symm
    have hd : px - py = qx - qy := hp.2.trans hq.2.symm
    rw [hy] at hd; exact Prod.ext (sub_left_inj.mp hd) hy
  · simp only [mem_lineSquares_torAdd, mem_lineSquares_row] at hp hq
    have hx : px = qx := hp.2.trans hq.2.symm
    have hs : px + py = qx + qy := hp.1.trans hq.1.symm
    rw [hx] at hs; exact Prod.ext hx (add_left_cancel hs)
  · simp only [mem_lineSquares_torAdd, mem_lineSquares_col] at hp hq
    have hy : py = qy := hp.2.trans hq.2.symm
    have hs : px + py = qx + qy := hp.1.trans hq.1.symm
    rw [hy] at hs; exact Prod.ext (add_right_cancel hs) hy
  · simp only [mem_lineSquares_torAdd] at hp; exact absurd (hp.1.symm.trans hp.2) (hneq rfl)
  · simp at hk
  · simp only [mem_lineSquares_torSub, mem_lineSquares_row] at hp hq
    have hx : px = qx := hp.2.trans hq.2.symm
    have hd : px - py = qx - qy := hp.1.trans hq.1.symm
    rw [hx] at hd; exact Prod.ext hx (sub_right_inj.mp hd)
  · simp only [mem_lineSquares_torSub, mem_lineSquares_col] at hp hq
    have hy : py = qy := hp.2.trans hq.2.symm
    have hd : px - py = qx - qy := hp.1.trans hq.1.symm
    rw [hy] at hd; exact Prod.ext (sub_left_inj.mp hd) hy
  · simp at hk
  · simp only [mem_lineSquares_torSub] at hp; exact absurd (hp.1.symm.trans hp.2) (hneq rfl)

private theorem card_inter_torAdd_torSub_le_two {n : ℕ} (s d : Fin n) :
    (lineSquares n (.torAdd, s) ∩ lineSquares n (.torSub, d)).card ≤ 2 := by
  have : NeZero n := ⟨Nat.ne_of_gt s.pos⟩
  have hcard :
      (lineSquares n (.torAdd, s) ∩ lineSquares n (.torSub, d)).card ≤
        (Finset.univ : Finset Bool).card := by
    refine Finset.card_le_card_of_injOn (fun p => decide (2 * p.1.val < n))
      (fun _ _ => Finset.mem_univ _) ?_
    intro p hp q hq heq
    rw [Finset.mem_coe, Finset.mem_inter, mem_lineSquares_torAdd, mem_lineSquares_torSub] at hp hq
    have hp2 : p.1 + p.1 = s + d := by
      calc p.1 + p.1 = (p.1 + p.2) + (p.1 - p.2) := by abel
        _ = s + d := by rw [hp.1, hp.2]
    have hq2 : q.1 + q.1 = s + d := by
      calc q.1 + q.1 = (q.1 + q.2) + (q.1 - q.2) := by abel
        _ = s + d := by rw [hq.1, hq.2]
    have hpval : (2 * p.1.val) % n = (s.val + d.val) % n := by
      simpa [Fin.val_add, two_mul] using congrArg Fin.val hp2
    have hqval : (2 * q.1.val) % n = (s.val + d.val) % n := by
      simpa [Fin.val_add, two_mul] using congrArg Fin.val hq2
    have hp_lt := p.1.isLt; have hq_lt := q.1.isLt
    have hfst : p.1 = q.1 := by
      apply Fin.ext
      by_cases hplt : 2 * p.1.val < n
      · have hqlt : 2 * q.1.val < n := by simpa [hplt] using heq.symm
        rw [Nat.mod_eq_of_lt hplt] at hpval; rw [Nat.mod_eq_of_lt hqlt] at hqval; omega
      · have hqge : ¬ 2 * q.1.val < n := by simpa [hplt] using heq.symm
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hpval
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hqval
        omega
    have hsum : p.1 + p.2 = q.1 + q.2 := hp.1.trans hq.1.symm
    rw [hfst] at hsum
    exact Prod.ext hfst (add_left_cancel hsum)
  simpa using hcard

/-- Any two distinct toroidal lines intersect in at most two squares (in fact at most one unless
they are toroidal diagonals of opposite kinds on an even board). -/
theorem card_inter_lineSquares_le {n : ℕ} {ℓ₁ ℓ₂ : Line n} (hne : ℓ₁ ≠ ℓ₂) :
    (lineSquares n ℓ₁ ∩ lineSquares n ℓ₂).card ≤ 2 := by
  by_cases hk : ℓ₁.1 = .row ∨ ℓ₁.1 = .col ∨ ℓ₂.1 = .row ∨ ℓ₂.1 = .col ∨ ℓ₁.1 = ℓ₂.1
  · exact (card_inter_lineSquares_le_one hne hk).trans (by decide)
  · rcases ℓ₁ with ⟨k₁, i₁⟩; rcases ℓ₂ with ⟨k₂, i₂⟩
    cases k₁ <;> cases k₂ <;> simp at hk
    · exact card_inter_torAdd_torSub_le_two i₁ i₂
    · rw [Finset.inter_comm]; exact card_inter_torAdd_torSub_le_two i₂ i₁

/-! ### Diagonal Bridges and Far-Diagonal Cardinalities -/

/-- Sharing a non-toroidal diagonal implies sharing a toroidal diagonal. -/
theorem shareDiag_toroidal_of_shareDiag {n : ℕ} {p q : Board n} (h : ShareDiag p q) :
    p.1 + p.2 = q.1 + q.2 ∨ p.1 - p.2 = q.1 - q.2 := by
  have : NeZero n := ⟨Nat.ne_of_gt p.1.pos⟩
  rw [shareDiag_iff] at h
  rcases h with h | h
  · left; exact Fin.ext (by have hnat : p.1.val + p.2.val = q.1.val + q.2.val := by omega
                            simp [Fin.val_add, hnat])
  · right
    have hnat : p.1.val + q.2.val = q.1.val + p.2.val := by omega
    exact sub_eq_sub_iff_add_eq_add.mpr (Fin.ext (by simp [Fin.val_add, hnat]))

/-- Diagonal-sharing symmetry under swapping columns: `(r, y)` and `(x, c)` share a diagonal
iff `(r, c)` and `(x, y)` share a diagonal. -/
theorem shareDiag_swap_iff {n : ℕ} (r c x y : Fin n) :
    ShareDiag (r, y) (x, c) ↔ ShareDiag (r, c) (x, y) := by
  simp only [shareDiag_iff]
  constructor <;> rintro (h | h)
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

/-- Sharing a classical queen line implies sharing a toroidal queen line. -/
theorem shareLine_of_shareNonToroidalLine {n : ℕ} {p q : Board n}
    (h : ShareNonToroidalLine p q) : ShareLine p q := by
  rw [shareNonToroidalLine_iff] at h
  rw [shareLine_iff]
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (shareDiag_toroidal_of_shareDiag h))

/-- Every toroidal sum diagonal has cardinality $n$. -/
@[simp]
theorem card_torDiag1 {n : ℕ} (p : Board n) : (torDiag1 p).card = n := by
  rw [torDiag1_def, card_lineSquares]

/-- Every toroidal difference diagonal has cardinality $n$. -/
@[simp]
theorem card_torDiag2 {n : ℕ} (p : Board n) : (torDiag2 p).card = n := by
  rw [torDiag2_def, card_lineSquares]

private theorem mod_eq_and_ne_iff {n a b : ℕ} (ha : a < 2 * n) (hb : b < 2 * n) :
    (a % n = b % n ∧ a ≠ b) ↔ (a = b + n ∨ b = a + n) := by
  rcases lt_or_ge a n with ha' | ha' <;> rcases lt_or_ge b n with hb' | hb'
  · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb']; omega
  · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_sub_mod hb', Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_sub_mod ha', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb']; omega
  · rw [Nat.mod_eq_sub_mod ha', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod hb', Nat.mod_eq_of_lt (by omega)]; omega

/-- Exact cardinality of the far sum diagonal: `(farDiag1 p).card = |p.1 + p.2 - (n - 1)|`
(which equals `|(x + y) - (n + 1)|` in 1-indexed coordinates). -/
theorem card_farDiag1 {n : ℕ} (p : Board n) :
    ((farDiag1 p).card : ℤ) = |(p.1 : ℤ) + p.2 - (n - 1 : ℤ)| := by
  have hn : 0 < n := p.1.pos; have hp1 := p.1.isLt; have hp2 := p.2.isLt
  let s : ℕ := p.1.val + p.2.val
  have hmem : ∀ q : Board n, q ∈ farDiag1 p ↔
      q.1.val + q.2.val = s + n ∨ s = q.1.val + q.2.val + n := by
    intro q; rw [mem_farDiag1_iff]
    have hq1 := q.1.isLt; have hq2 := q.2.isLt
    have h1 : (q.1 + q.2 = p.1 + p.2) ↔ (q.1.val + q.2.val) % n = s % n := by
      simp [Fin.ext_iff, Fin.val_add, s]
    have h2 : ((q.1 : ℤ) + q.2 ≠ (p.1 : ℤ) + p.2) ↔ q.1.val + q.2.val ≠ s := by simp [s]; omega
    rw [h1, h2]; exact mod_eq_and_ne_iff (by omega) (by omega)
  rcases lt_trichotomy s (n - 1) with hlt | heq | hgt
  · have hcard : (farDiag1 p).card = n - 1 - s := by
      refine (Finset.card_bij (s := (Finset.univ : Finset (Fin (n - 1 - s))))
        (t := farDiag1 p)
        (fun k _ => (⟨s + 1 + k.val, by omega⟩, ⟨n - 1 - k.val, by omega⟩))
        (fun k _ => by rw [hmem]; left; dsimp; omega)
        (fun _ _ _ _ hk => Fin.ext (by have := congrArg (fun z : Board n => z.1.val) hk
                                       dsimp at this; omega))
        ?_).symm.trans (by simp)
      intro q hq; rw [hmem] at hq
      have hq1 := q.1.isLt; have hq2 := q.2.isLt
      have hsum : q.1.val + q.2.val = s + n := hq.resolve_right (by omega)
      refine ⟨⟨q.1.val - (s + 1), by omega⟩, Finset.mem_univ _, ?_⟩
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    rw [hcard]; have hs : (s : ℤ) = (p.1 : ℤ) + p.2 := by simp [s]
    rw [← hs, abs_of_neg (by omega)]; omega
  · have hbot : farDiag1 p = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq; rw [hmem] at hq; have hq1 := q.1.isLt; have hq2 := q.2.isLt; omega
    rw [hbot, Finset.card_empty]
    have hs : (s : ℤ) = (p.1 : ℤ) + p.2 := by simp [s]
    have hzero : (p.1 : ℤ) + p.2 - (n - 1 : ℤ) = 0 := by omega
    rw [hzero, abs_zero]; rfl
  · have hcard : (farDiag1 p).card = s - (n - 1) := by
      refine (Finset.card_bij (s := (Finset.univ : Finset (Fin (s - (n - 1)))))
        (t := farDiag1 p)
        (fun k _ => (⟨k.val, by omega⟩, ⟨s - n - k.val, by omega⟩))
        (fun k _ => by rw [hmem]; right; dsimp; omega)
        (fun _ _ _ _ hk => Fin.ext (by have := congrArg (fun z : Board n => z.1.val) hk
                                       dsimp at this; omega))
        ?_).symm.trans (by simp)
      intro q hq; rw [hmem] at hq
      have hq1 := q.1.isLt; have hq2 := q.2.isLt
      have hsum : s = q.1.val + q.2.val + n := hq.resolve_left (by omega)
      refine ⟨⟨q.1.val, by omega⟩, Finset.mem_univ _, ?_⟩
      exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))
    rw [hcard]; have hs : (s : ℤ) = (p.1 : ℤ) + p.2 := by simp [s]
    rw [← hs, abs_of_pos (by omega)]; omega

/-- Exact cardinality of the far difference diagonal: `(farDiag2 p).card = |p.1 - p.2|`. -/
theorem card_farDiag2 {n : ℕ} (p : Board n) :
    ((farDiag2 p).card : ℤ) = |(p.1 : ℤ) - p.2| := by
  have : NeZero n := ⟨Nat.ne_of_gt p.1.pos⟩
  have hn : 0 < n := p.1.pos; have hp1 := p.1.isLt; have hp2 := p.2.isLt
  have hmem : ∀ q : Board n, q ∈ farDiag2 p ↔
      q.1.val + p.2.val = p.1.val + q.2.val + n ∨
        p.1.val + q.2.val = q.1.val + p.2.val + n := by
    intro q; rw [mem_farDiag2_iff]
    have hq1 := q.1.isLt; have hq2 := q.2.isLt
    have h1 : (q.1 - q.2 = p.1 - p.2) ↔ (q.1.val + p.2.val) % n = (p.1.val + q.2.val) % n := by
      rw [sub_eq_sub_iff_add_eq_add, Fin.ext_iff, Fin.val_add, Fin.val_add]
    have h2 : ((q.1 : ℤ) - q.2 ≠ (p.1 : ℤ) - p.2) ↔ q.1.val + p.2.val ≠ p.1.val + q.2.val := by
      omega
    rw [h1, h2]; exact mod_eq_and_ne_iff (by omega) (by omega)
  rcases lt_trichotomy p.1.val p.2.val with hlt | heq | hgt
  · let d : ℕ := p.2.val - p.1.val
    have hcard : (farDiag2 p).card = d := by
      refine (Finset.card_bij (s := (Finset.univ : Finset (Fin d)))
        (t := farDiag2 p)
        (fun k _ => (⟨k.val + n - d, by omega⟩, ⟨k.val, by omega⟩))
        (fun k _ => by rw [hmem]; left; dsimp; omega)
        (fun _ _ _ _ hk => Fin.ext (congrArg (fun z : Board n => z.2.val) hk))
        ?_).symm.trans (by simp)
      intro q hq; rw [hmem] at hq
      have hq1 := q.1.isLt; have hq2 := q.2.isLt
      have hsum : q.1.val + p.2.val = p.1.val + q.2.val + n := hq.resolve_right (by omega)
      refine ⟨⟨q.2.val, by omega⟩, Finset.mem_univ _, ?_⟩
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl)
    rw [hcard, abs_of_neg (by omega)]; dsimp [d]; omega
  · have hbot : farDiag2 p = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq; rw [hmem] at hq; have hq1 := q.1.isLt; have hq2 := q.2.isLt; omega
    rw [hbot, Finset.card_empty]
    have hzero : (p.1 : ℤ) - p.2 = 0 := by omega
    rw [hzero, abs_zero]; rfl
  · let d : ℕ := p.1.val - p.2.val
    have hcard : (farDiag2 p).card = d := by
      refine (Finset.card_bij (s := (Finset.univ : Finset (Fin d)))
        (t := farDiag2 p)
        (fun k _ => (⟨k.val, by omega⟩, ⟨k.val + n - d, by omega⟩))
        (fun k _ => by rw [hmem]; right; dsimp; omega)
        (fun _ _ _ _ hk => Fin.ext (congrArg (fun z : Board n => z.1.val) hk))
        ?_).symm.trans (by simp)
      intro q hq; rw [hmem] at hq
      have hq1 := q.1.isLt; have hq2 := q.2.isLt
      have hsum : p.1.val + q.2.val = q.1.val + p.2.val + n := hq.resolve_left (by omega)
      refine ⟨⟨q.1.val, by omega⟩, Finset.mem_univ _, ?_⟩
      exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))
    rw [hcard, abs_of_pos (by omega)]; dsimp [d]; omega

/-! ### Configuration Injectivity and Counting -/

/-- Queens in a partial $n$-queens configuration occupy distinct rows. -/
theorem IsPartialNQueens.inj_fst {n : ℕ} {Q : Finset (Board n)}
    (h : IsPartialNQueens n Q) {p q : Board n} (hp : p ∈ Q) (hq : q ∈ Q)
    (hfst : p.1 = q.1) : p = q := by
  by_contra hne
  exact (isPartialNQueens_iff.mp h) p hp q hq hne
    ((shareNonToroidalLine_iff p q).mpr (Or.inl hfst))

/-- Queens in a partial $n$-queens configuration occupy distinct columns. -/
theorem IsPartialNQueens.inj_snd {n : ℕ} {Q : Finset (Board n)}
    (h : IsPartialNQueens n Q) {p q : Board n} (hp : p ∈ Q) (hq : q ∈ Q)
    (hsnd : p.2 = q.2) : p = q := by
  by_contra hne
  exact (isPartialNQueens_iff.mp h) p hp q hq hne
    ((shareNonToroidalLine_iff p q).mpr (Or.inr (Or.inl hsnd)))

/-- Every partial $n$-queens configuration has at most $n$ queens. -/
theorem IsPartialNQueens.card_le {n : ℕ} {Q : Finset (Board n)}
    (h : IsPartialNQueens n Q) : Q.card ≤ n := by
  have hcard : Q.card ≤ (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _)
      (fun _ hp _ hq hfst => h.inj_fst hp hq hfst)
  simpa using hcard

/-- Every partial toroidal $n$-queens configuration is a partial $n$-queens configuration. -/
theorem IsPartialToroidalNQueens.isPartialNQueens {n : ℕ} {Q : Finset (Board n)}
    (h : IsPartialToroidalNQueens n Q) : IsPartialNQueens n Q :=
  isPartialNQueens_iff.mpr fun p hp q hq hne hnon =>
    (isPartialToroidalNQueens_iff.mp h) p hp q hq hne (shareLine_of_shareNonToroidalLine hnon)

/-- Every partial toroidal $n$-queens configuration has at most $n$ queens. -/
theorem IsPartialToroidalNQueens.card_le {n : ℕ} {Q : Finset (Board n)}
    (h : IsPartialToroidalNQueens n Q) : Q.card ≤ n :=
  h.isPartialNQueens.card_le

/-- A partial toroidal $n$-queens configuration places at most one queen on each line. -/
theorem IsPartialToroidalNQueens.card_inter_lineSquares_le_one {n : ℕ} {Q : Finset (Board n)}
    (h : IsPartialToroidalNQueens n Q) (ℓ : Line n) :
    (lineSquares n ℓ ∩ Q).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p hp q hq
  rw [Finset.mem_inter] at hp hq
  by_contra hne
  exact (isPartialToroidalNQueens_iff.mp h) p hp.2 q hq.2 hne
    ((shareLine_iff_exists_line p q).mpr ⟨ℓ, hp.1, hq.1⟩)

/-- Characterization of partial toroidal $n$-queens configurations by line counts. -/
theorem isPartialToroidalNQueens_iff_card_inter_lineSquares_le_one {n : ℕ}
    (Q : Finset (Board n)) :
    IsPartialToroidalNQueens n Q ↔ ∀ ℓ : Line n, (lineSquares n ℓ ∩ Q).card ≤ 1 := by
  constructor
  · exact fun h ℓ => h.card_inter_lineSquares_le_one ℓ
  · intro h
    rw [isPartialToroidalNQueens_iff]
    intro p hp q hq hne hshare
    obtain ⟨ℓ, hpℓ, hqℓ⟩ := (shareLine_iff_exists_line p q).mp hshare
    exact hne (Finset.card_le_one.mp (h ℓ) p (Finset.mem_inter.mpr ⟨hpℓ, hp⟩)
      q (Finset.mem_inter.mpr ⟨hqℓ, hq⟩))

/-- The trivial factorial upper bound $\mathcal{Q}(n) \le n!$. -/
theorem queenCount_le_factorial (n : ℕ) : queenCount n ≤ n ! := by
  rw [queenCount_def]
  have hperm : ∀ Q : {Q : Finset (Board n) // IsNQueensConfig n Q},
      ∃ σ : Equiv.Perm (Fin n), ∀ r : Fin n, (r, σ r) ∈ Q.1 := by
    rintro ⟨Q, hQ⟩
    have himg : Q.image Prod.fst = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn
          (fun _ hp _ hq hfst => hQ.isPartialNQueens.inj_fst hp hq hfst),
        hQ.card_eq, Fintype.card_fin]
    have hex : ∀ r : Fin n, ∃ c : Fin n, (r, c) ∈ Q := by
      intro r
      have hr : r ∈ Q.image Prod.fst := himg ▸ Finset.mem_univ r
      obtain ⟨p, hp, hpfst⟩ := Finset.mem_image.mp hr
      exact ⟨p.2, hpfst ▸ hp⟩
    choose f hf using hex
    have hinj : Function.Injective f := by
      intro r₁ r₂ heq
      have h1 := hf r₁; have h2 := hf r₂; rw [heq] at h1
      exact congrArg Prod.fst (hQ.isPartialNQueens.inj_snd h1 h2 rfl)
    refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, rfl⟩), fun r => hf r⟩
  choose toPerm htoPerm using hperm
  have hinj : Function.Injective toPerm := by
    intro Q₁ Q₂ hσ
    apply Subtype.ext; ext ⟨r, c⟩
    constructor <;> intro hmem
    · have hc : c = toPerm Q₁ r :=
        congrArg Prod.snd (Q₁.2.isPartialNQueens.inj_fst hmem (htoPerm Q₁ r) rfl)
      rw [hc, hσ]; exact htoPerm Q₂ r
    · have hc : c = toPerm Q₂ r :=
        congrArg Prod.snd (Q₂.2.isPartialNQueens.inj_fst hmem (htoPerm Q₂ r) rfl)
      rw [hc, ← hσ]; exact htoPerm Q₁ r
  calc
    Fintype.card {Q : Finset (Board n) // IsNQueensConfig n Q}
        ≤ Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_le_of_injective toPerm hinj
    _ = n ! := by rw [Fintype.card_perm, Fintype.card_fin]

/-! ### Availability and Safe-Absorber Properties -/

/-- A square is available iff none of its four incident lines intersects `Q`. -/
theorem mem_availablePositions_iff_disjoint_lines {n : ℕ} {Q : Finset (Board n)}
    {p : Board n} :
    p ∈ availablePositions Q ↔ ∀ ℓ ∈ linesOfSquare p, Disjoint (lineSquares n ℓ) Q := by
  rw [mem_availablePositions_iff]
  constructor
  · intro hp ℓ hℓ
    rw [Finset.disjoint_left]
    intro q hqℓ hqQ
    exact hp q hqQ ((shareLine_iff_exists_line p q).mpr
      ⟨ℓ, mem_lineSquares_iff_mem_linesOfSquare.mpr hℓ, hqℓ⟩)
  · intro h q hq hshare
    obtain ⟨ℓ, hpℓ, hqℓ⟩ := (shareLine_iff_exists_line p q).mp hshare
    exact Finset.disjoint_left.mp
      (h ℓ (mem_lineSquares_iff_mem_linesOfSquare.mp hpℓ)) hqℓ hq

/-- Adding queens can only shrink the set of available positions. -/
theorem availablePositions_antitone {n : ℕ} {Q₁ Q₂ : Finset (Board n)} (hsub : Q₁ ⊆ Q₂) :
    availablePositions Q₂ ⊆ availablePositions Q₁ := by
  intro p hp; rw [mem_availablePositions_iff] at hp ⊢
  exact fun q hq => hp q (hsub hq)

/-- Available squares are disjoint from `Q`. -/
theorem disjoint_availablePositions {n : ℕ} (Q : Finset (Board n)) :
    Disjoint (availablePositions Q) Q := by
  rw [Finset.disjoint_left]
  intro p hp hpQ; rw [mem_availablePositions_iff] at hp
  exact hp p hpQ (shareLine_refl p)

/-- Inserting an available square into a partial toroidal configuration preserves validity. -/
theorem isPartialToroidalNQueens_insert_of_mem_availablePositions {n : ℕ}
    {Q : Finset (Board n)} (hQ : IsPartialToroidalNQueens n Q) {p : Board n}
    (hp : p ∈ availablePositions Q) :
    IsPartialToroidalNQueens n (insert p Q) :=
  hQ.insert (fun q hq _ => (mem_availablePositions_iff.mp hp) q hq)

/-- Every line has at most $n$ available squares. -/
theorem availableCountOnLine_le {n : ℕ} (Q : Finset (Board n)) (ℓ : Line n) :
    availableCountOnLine Q ℓ ≤ n := by
  rw [availableCountOnLine_def]
  exact (Finset.card_le_card Finset.inter_subset_left).trans (card_lineSquares n ℓ).le

/-- An occupied line has zero available squares. -/
theorem availableCountOnLine_eq_zero_of_occupied {n : ℕ} {Q : Finset (Board n)}
    {ℓ : Line n} (hocc : ¬Disjoint (lineSquares n ℓ) Q) :
    availableCountOnLine Q ℓ = 0 := by
  obtain ⟨q, hqℓ, hqQ⟩ := Finset.not_disjoint_iff.mp hocc
  rw [availableCountOnLine_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp; rw [Finset.mem_inter, mem_availablePositions_iff] at hp
  exact hp.2 q hqQ ((shareLine_iff_exists_line p q).mpr ⟨ℓ, hp.1, hqℓ⟩)

@[simp]
theorem availableCountOnLine_empty (n : ℕ) (ℓ : Line n) :
    availableCountOnLine (∅ : Finset (Board n)) ℓ = n := by
  simp [availableCountOnLine_def]

/-- Line availability counts are antitone in the queen configuration. -/
theorem availableCountOnLine_antitone {n : ℕ} {Q₁ Q₂ : Finset (Board n)}
    (hsub : Q₁ ⊆ Q₂) (ℓ : Line n) :
    availableCountOnLine Q₂ ℓ ≤ availableCountOnLine Q₁ ℓ := by
  simp only [availableCountOnLine_def]
  exact Finset.card_le_card (Finset.inter_subset_inter_left (availablePositions_antitone hsub))

/-- Double-counting available squares across all $4n$ lines gives $\sum_{\ell} S_\ell(Q) =
4|\mathcal{A}(Q)|$. -/
theorem sum_availableCountOnLine_eq {n : ℕ} (Q : Finset (Board n)) :
    ∑ ℓ : Line n, availableCountOnLine Q ℓ = 4 * (availablePositions Q).card := by
  have h1 : ∀ ℓ : Line n,
      availableCountOnLine Q ℓ =
        ∑ p ∈ availablePositions Q, if ℓ ∈ linesOfSquare p then (1 : ℕ) else 0 := by
    intro ℓ
    rw [availableCountOnLine_def, Finset.inter_comm, ← Finset.sum_filter, Finset.card_eq_sum_ones]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_inter, Finset.mem_filter, mem_lineSquares_iff_mem_linesOfSquare]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ p ∈ availablePositions Q,
      (∑ ℓ : Line n, if ℓ ∈ linesOfSquare p then (1 : ℕ) else 0) = 4 := by
    intro p _
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hfilt : Finset.univ.filter (fun ℓ : Line n => ℓ ∈ linesOfSquare p) = linesOfSquare p := by
      ext ℓ; simp
    rw [hfilt, card_linesOfSquare]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Observation `obs:safe absorbers survive`: if `Q₁ ⊆ Q₂` and `Q₂` is a partial toroidal
$n$-queens configuration, then every safe absorber in `Q₁` remains a safe absorber in `Q₂`. -/
theorem safeAbsorbers_mono_of_toroidal {n : ℕ} {Q₁ Q₂ : Finset (Board n)}
    (hQ₂ : IsPartialToroidalNQueens n Q₂) (hsub : Q₁ ⊆ Q₂) (rc : Board n) :
    safeAbsorbers Q₁ rc ⊆ safeAbsorbers Q₂ rc := by
  intro xy hxy
  rw [mem_safeAbsorbers_iff] at hxy ⊢
  rcases hxy with ⟨hxyQ₁, hdiag, a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂,
    ha₁Q₁, ha₂Q₁, hb₁Q₁, hb₂Q₁, _⟩
  refine ⟨hsub hxyQ₁, hdiag, a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂,
    hsub ha₁Q₁, hsub ha₂Q₁, hsub hb₁Q₁, hsub hb₂Q₁, ?_⟩
  intro z hzQ₂ hznot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hznot
  have hQ₂' := isPartialToroidalNQueens_iff.mp hQ₂
  exact ⟨hQ₂' z hzQ₂ xy (hsub hxyQ₁) hznot.1,
    hQ₂' z hzQ₂ a₁ (hsub ha₁Q₁) hznot.2.1,
    hQ₂' z hzQ₂ a₂ (hsub ha₂Q₁) hznot.2.2.1,
    hQ₂' z hzQ₂ b₁ (hsub hb₁Q₁) hznot.2.2.2.1,
    hQ₂' z hzQ₂ b₂ (hsub hb₂Q₁) hznot.2.2.2.2⟩

/-- In any partial toroidal $n$-queens configuration, every safe absorber is an absorber. -/
theorem safeAbsorbers_subset_absorbers_of_toroidal {n : ℕ} {Q : Finset (Board n)}
    (hQ : IsPartialToroidalNQueens n Q) (rc : Board n) :
    safeAbsorbers Q rc ⊆ absorbers Q rc := by
  intro xy hxy
  rw [mem_safeAbsorbers_iff] at hxy
  rcases hxy with ⟨hxyQ, hdiag, a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂,
    ha₁Q, ha₂Q, hb₁Q, hb₂Q, _⟩
  rw [mem_absorbers_iff]
  have hQ' := isPartialToroidalNQueens_iff.mp hQ
  refine ⟨hxyQ, hdiag, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro q hq1 hqQ
    rw [mem_diag1_iff] at hq1; rw [mem_farDiag1_iff] at ha₁
    have hne : q ≠ a₁ := fun h => ha₁.2 (h ▸ hq1)
    have hqt : q ∈ torDiag1 (rc.1, xy.2) := diag1_subset_torDiag1 _ (mem_diag1_iff.mpr hq1)
    rw [mem_torDiag1_iff] at hqt
    exact hQ' q hqQ a₁ ha₁Q hne
      ((shareLine_iff q a₁).mpr (Or.inr (Or.inr (Or.inl (hqt.trans ha₁.1.symm)))))
  · rw [Finset.disjoint_left]; intro q hq2 hqQ
    rw [mem_diag2_iff] at hq2; rw [mem_farDiag2_iff] at ha₂
    have hne : q ≠ a₂ := fun h => ha₂.2 (h ▸ hq2)
    have hqt : q ∈ torDiag2 (rc.1, xy.2) := diag2_subset_torDiag2 _ (mem_diag2_iff.mpr hq2)
    rw [mem_torDiag2_iff] at hqt
    exact hQ' q hqQ a₂ ha₂Q hne
      ((shareLine_iff q a₂).mpr (Or.inr (Or.inr (Or.inr (hqt.trans ha₂.1.symm)))))
  · rw [Finset.disjoint_left]; intro q hq1 hqQ
    rw [mem_diag1_iff] at hq1; rw [mem_farDiag1_iff] at hb₁
    have hne : q ≠ b₁ := fun h => hb₁.2 (h ▸ hq1)
    have hqt : q ∈ torDiag1 (xy.1, rc.2) := diag1_subset_torDiag1 _ (mem_diag1_iff.mpr hq1)
    rw [mem_torDiag1_iff] at hqt
    exact hQ' q hqQ b₁ hb₁Q hne
      ((shareLine_iff q b₁).mpr (Or.inr (Or.inr (Or.inl (hqt.trans hb₁.1.symm)))))
  · rw [Finset.disjoint_left]; intro q hq2 hqQ
    rw [mem_diag2_iff] at hq2; rw [mem_farDiag2_iff] at hb₂
    have hne : q ≠ b₂ := fun h => hb₂.2 (h ▸ hq2)
    have hqt : q ∈ torDiag2 (xy.1, rc.2) := diag2_subset_torDiag2 _ (mem_diag2_iff.mpr hq2)
    rw [mem_torDiag2_iff] at hqt
    exact hQ' q hqQ b₂ hb₂Q hne
      ((shareLine_iff q b₂).mpr (Or.inr (Or.inr (Or.inr (hqt.trans hb₂.1.symm)))))

/-- Safe-absorber witness on the $8 \times 8$ board (``,
`torus.tex:398-408`): in the partial toroidal $8$-queens configuration
`{(3, 0), (6, 1), (0, 2), (2, 6), (7, 7)}`, the queen `(7, 7)` (1-indexed `(8, 8)`) is a
safe absorber (and hence an absorber) for `(4, 3)` (1-indexed `(5, 4)`), with the remaining
four queens occupying the four far diagonals incident to `(4, 7)` and `(7, 3)`. -/
theorem fig_safe_absorber_example :
    let Q : Finset (Board 8) := {(3, 0), (6, 1), (0, 2), (2, 6), (7, 7)}
    IsPartialToroidalNQueens 8 Q ∧
      IsPartialNQueens 8 Q ∧
      (7, 7) ∈ safeAbsorbers Q (4, 3) ∧
      (7, 7) ∈ absorbers Q (4, 3) ∧
      (3, 0) ∈ farDiag1 ((4 : Fin 8), (7 : Fin 8)) ∧
      (6, 1) ∈ farDiag2 ((4 : Fin 8), (7 : Fin 8)) ∧
      (0, 2) ∈ farDiag1 ((7 : Fin 8), (3 : Fin 8)) ∧
      (2, 6) ∈ farDiag2 ((7 : Fin 8), (3 : Fin 8)) := by
  intro Q
  have htor : IsPartialToroidalNQueens 8 Q := by
    rw [isPartialToroidalNQueens_iff]
    intro p hp q hq hne
    rw [shareLine_iff]
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide
  have hpart : IsPartialNQueens 8 Q := htor.isPartialNQueens
  have ha₁ : ((3 : Fin 8), (0 : Fin 8)) ∈ farDiag1 ((4 : Fin 8), (7 : Fin 8)) := by
    rw [mem_farDiag1_iff]; decide
  have ha₂ : ((6 : Fin 8), (1 : Fin 8)) ∈ farDiag2 ((4 : Fin 8), (7 : Fin 8)) := by
    rw [mem_farDiag2_iff]; decide
  have hb₁ : ((0 : Fin 8), (2 : Fin 8)) ∈ farDiag1 ((7 : Fin 8), (3 : Fin 8)) := by
    rw [mem_farDiag1_iff]; decide
  have hb₂ : ((2 : Fin 8), (6 : Fin 8)) ∈ farDiag2 ((7 : Fin 8), (3 : Fin 8)) := by
    rw [mem_farDiag2_iff]; decide
  have hsafe : ((7 : Fin 8), (7 : Fin 8)) ∈ safeAbsorbers Q ((4 : Fin 8), (3 : Fin 8)) := by
    rw [mem_safeAbsorbers_iff]
    refine ⟨by simp [Q], by rw [shareDiag_iff]; decide,
      (3, 0), ha₁, (6, 1), ha₂, (0, 2), hb₁, (2, 6), hb₂,
      by simp [Q], by simp [Q], by simp [Q], by simp [Q], ?_⟩
    intro z hzQ hznot
    exfalso
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hzQ hznot
    tauto
  have habs : ((7 : Fin 8), (7 : Fin 8)) ∈ absorbers Q ((4 : Fin 8), (3 : Fin 8)) :=
    safeAbsorbers_subset_absorbers_of_toroidal htor (4, 3) hsafe
  exact ⟨htor, hpart, hsafe, habs, ha₁, ha₂, hb₁, hb₂⟩

end Papers.arxiv_2105_11431
