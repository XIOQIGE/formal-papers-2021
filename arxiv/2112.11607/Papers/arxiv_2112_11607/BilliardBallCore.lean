module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Order.Group.Unbundled.Abs

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Section 5.1 (Core): Margolus Billiard-Ball Model (BBM) Physics & Micro-Gadgets

This module formalizes the exact two-dimensional Margolus-neighborhood billiard-ball model (BBM)
cellular automaton of Margolus (1984), used in Section 5.1 (`thm:bbm-hardness`) and Section 5.3
(`thm:1d-rca-completeness`) of David Eppstein, *The Complexity of Iterated Reversible Computation*
(`arXiv:2112.11607`).

We define:
- The exact `2 × 2` Margolus BBM block rule (`bbmBlock`) on both infinite grids (`ℤ × ℤ → Bool`)
  and finite periodic grids (`2W × 2H`), together with strict-confinement equivalence between
  infinite and periodic evolutions (`bbmGridRun_eq_infinite_of_confined`).
- Core algebraic symmetries: involution of single-phase steps, even translation invariance,
  `180°` time-reversal symmetry (`bbmRun_even_rot180`), and disjoint-support superposition
  (`bbmRun_union_of_sep`).
- `D2` diagonal signals (`SE`, `NE`, `SW`, `NW`) with exact linear free flight at every step,
  stationary rectangular mirrors (`(x + y) % 2 = 1`), and all 12 atomic micro-gadgets (8 mirror
  reflections, 3 close splitter passes, and the `90°` `SE + NE` collision).
- A verified 1-ball trace checker (`checkTrace1`) and concurrent 2-ball separation checker
  (`checkTwoTracesSep`) enabling fast, kernel-verified proofs of composite BBM tiles.
-/

public section

namespace Papers.arxiv_2112_11607

/-! ### Exact Margolus BBM Block Rule -/

/-- Exact `2 × 2` Margolus BBM block update on `(tl, tr, bl, br) = ((0,0), (1,0), (0,1), (1,1))`:
- Single live cell moves to the diagonally opposite corner.
- Two diagonally opposite live cells swap diagonals (all 4 cells flip).
- All other blocks (`0`, `2` adjacent, `3`, or `4` live cells) are unchanged. -/
@[expose] def bbmBlock (a b c d : Bool) : Bool × Bool × Bool × Bool :=
  match a, b, c, d with
  | true,  false, false, false => (false, false, false, true)
  | false, true,  false, false => (false, false, true,  false)
  | false, false, true,  false => (false, true,  false, false)
  | false, false, false, true  => (true,  false, false, false)
  | true,  false, false, true  => (false, true,  true,  false)
  | false, true,  true,  false => (true,  false, false, true)
  | a,     b,     c,     d     => (a,     b,     c,     d)

/-- `bbmBlock` is an involution on `Bool × Bool × Bool × Bool`. -/
theorem bbmBlock_involutive (a b c d : Bool) :
    let q := bbmBlock a b c d
    bbmBlock q.1 q.2.1 q.2.2.1 q.2.2.2 = (a, b, c, d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- `bbmBlock` is invariant under `180°` rotation `(a, b, c, d) ↦ (d, c, b, a)`. -/
theorem bbmBlock_rot180 (a b c d : Bool) :
    let q := bbmBlock a b c d
    bbmBlock d c b a = (q.2.2.2, q.2.2.1, q.2.1, q.1) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- `bbmBlock` maps the all-false block to itself. -/
@[simp] theorem bbmBlock_empty :
    bbmBlock false false false false = (false, false, false, false) := rfl

/-! ### Infinite-Grid BBM Configuration and Dynamics -/

/-- A configuration of the 2D BBM cellular automaton on `ℤ × ℤ`. -/
abbrev BBMConfig := ℤ × ℤ → Bool

/-- Pointwise union (logical OR) of two BBM configurations. -/
@[expose] def bbmUnion (c₁ c₂ : BBMConfig) : BBMConfig :=
  fun p => c₁ p || c₂ p

/-- Phase offset (`0` for even phase `false`, `1` for odd phase `true`). -/
@[expose] def phaseOff : Bool → ℤ
  | false => 0
  | true => 1

/-- Origin (top-left corner `(bx, by)`) of the Margolus `2 × 2` block containing `p` at phase
`ph`. Uses Lean's Euclidean integer division `Int.ediv`. -/
@[expose] def blkOrigin (ph : Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  let d := phaseOff ph
  (2 * ((p.1 - d) / 2) + d, 2 * ((p.2 - d) / 2) + d)

/-- Local offset `(dx, dy) ∈ {0, 1}²` of `p` inside its Margolus block at phase `ph`. -/
@[expose] def blkLocal (ph : Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  let o := blkOrigin ph p
  (p.1 - o.1, p.2 - o.2)

/-- Select one of the four corners of a `2 × 2` block output by local offset `(dx, dy)`. -/
@[expose] def pickCorner (q : Bool × Bool × Bool × Bool) (dx dy : ℤ) : Bool :=
  if dx == 0 then
    if dy == 0 then q.1 else q.2.2.1
  else
    if dy == 0 then q.2.1 else q.2.2.2

/-- Single Margolus BBM step at phase `ph` (`false` = even blocks, `true` = odd blocks). -/
@[expose] def bbmStep (ph : Bool) (c : BBMConfig) : BBMConfig :=
  fun p =>
    let o := blkOrigin ph p
    let q := bbmBlock (c (o.1, o.2)) (c (o.1 + 1, o.2))
      (c (o.1, o.2 + 1)) (c (o.1 + 1, o.2 + 1))
    pickCorner q (p.1 - o.1) (p.2 - o.2)

/-- Multi-step BBM evolution starting from phase `ph` and alternating phases each step. -/
@[expose] def bbmRunFrom : ℕ → Bool → BBMConfig → BBMConfig
  | 0, _, c => c
  | n + 1, ph, c => bbmRunFrom n (!ph) (bbmStep ph c)

/-- Standard `t`-step BBM evolution starting from even phase (`false`). -/
@[expose] def bbmRun (t : ℕ) (c : BBMConfig) : BBMConfig :=
  bbmRunFrom t false c

theorem bbmRunFrom_add (m n : ℕ) (ph : Bool) (c : BBMConfig) :
    bbmRunFrom (m + n) ph c = bbmRunFrom n (if m % 2 = 0 then ph else !ph) (bbmRunFrom m ph c) := by
  induction m generalizing ph c with
  | zero => simp [bbmRunFrom]
  | succ m ih =>
    rw [Nat.succ_add, bbmRunFrom, ih]
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 ≠ 0 := by omega
      simp [hm, hm1, bbmRunFrom]
    · have hm1 : (m + 1) % 2 = 0 := by omega
      simp [hm, hm1, bbmRunFrom]

/-- Composing `bbmRun` when the first duration is even. -/
theorem bbmRun_add_even (m n : ℕ) (hm : m % 2 = 0) (c : BBMConfig) :
    bbmRun (m + n) c = bbmRun n (bbmRun m c) := by
  unfold bbmRun
  rw [bbmRunFrom_add]
  simp only [hm, ↓reduceIte]

/-- Two-step BBM macro-step (even phase followed by odd phase). -/
@[expose] def bbmTwoStep (c : BBMConfig) : BBMConfig :=
  bbmStep true (bbmStep false c)

theorem bbmRun_two (c : BBMConfig) : bbmRun 2 c = bbmTwoStep c := rfl

theorem bbmRun_mul_two (k : ℕ) (c : BBMConfig) :
    bbmRun (2 * k) c = bbmTwoStep^[k] c := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 + 2 * k := by omega
    rw [h1, bbmRun_add_even 2 (2 * k) (by omega), bbmRun_two, ih, Function.iterate_succ_apply]

/-! ### Basic Block-Origin Lemmas -/

private theorem blkOrigin_spec (ph : Bool) (p : ℤ × ℤ) :
    let o := blkOrigin ph p
    (p.1 - o.1 = 0 ∨ p.1 - o.1 = 1) ∧ (p.2 - o.2 = 0 ∨ p.2 - o.2 = 1) := by
  cases ph <;> dsimp only [blkOrigin, phaseOff] <;> omega

private theorem blkOrigin_corner (ph : Bool) (p : ℤ × ℤ) (dx dy : ℤ)
    (hdx : dx = 0 ∨ dx = 1) (hdy : dy = 0 ∨ dy = 1) :
    let o := blkOrigin ph p
    blkOrigin ph (o.1 + dx, o.2 + dy) = o := by
  rcases hdx with rfl | rfl <;> rcases hdy with rfl | rfl <;> cases ph <;>
    (dsimp only [blkOrigin, phaseOff]; ext <;> dsimp only <;> omega)

/-- `bbmStep ph` is an involution for each fixed phase `ph`. -/
theorem bbmStep_involutive (ph : Bool) (c : BBMConfig) :
    bbmStep ph (bbmStep ph c) = c := by
  funext p
  unfold bbmStep
  dsimp only
  set o := blkOrigin ph p
  have ho00 : blkOrigin ph (o.1, o.2) = o := by
    simpa using blkOrigin_corner ph p 0 0 (Or.inl rfl) (Or.inl rfl)
  have ho10 : blkOrigin ph (o.1 + 1, o.2) = o := by
    simpa using blkOrigin_corner ph p 1 0 (Or.inr rfl) (Or.inl rfl)
  have ho01 : blkOrigin ph (o.1, o.2 + 1) = o := by
    simpa using blkOrigin_corner ph p 0 1 (Or.inl rfl) (Or.inr rfl)
  have ho11 : blkOrigin ph (o.1 + 1, o.2 + 1) = o := by
    simpa using blkOrigin_corner ph p 1 1 (Or.inr rfl) (Or.inr rfl)
  simp only [ho00, ho10, ho01, ho11, sub_self, add_sub_cancel_left, pickCorner, beq_self_eq_true,
    ↓reduceIte, show ((1 : ℤ) == 0) = false from rfl, Bool.false_eq_true]
  have hinv := bbmBlock_involutive (c (o.1, o.2)) (c (o.1 + 1, o.2))
    (c (o.1, o.2 + 1)) (c (o.1 + 1, o.2 + 1))
  dsimp only at hinv
  rw [hinv]
  have hspec : (p.1 - o.1 = 0 ∨ p.1 - o.1 = 1) ∧ (p.2 - o.2 = 0 ∨ p.2 - o.2 = 1) :=
    blkOrigin_spec ph p
  rcases hspec with ⟨hx | hx, hy | hy⟩
  · have hp : p = (o.1, o.2) := Prod.ext (by omega) (by omega)
    simp [hp]
  · have hp : p = (o.1, o.2 + 1) := Prod.ext (by omega) (by omega)
    simp [hp]
  · have hp : p = (o.1 + 1, o.2) := Prod.ext (by omega) (by omega)
    simp [hp]
  · have hp : p = (o.1 + 1, o.2 + 1) := Prod.ext (by omega) (by omega)
    simp [hp]

/-- Even-coordinate translation of a BBM configuration: shifts live cells by `(dx, dy)`. -/
@[expose] def bbmShift (dx dy : ℤ) (c : BBMConfig) : BBMConfig :=
  fun p => c (p.1 - dx, p.2 - dy)

theorem blkOrigin_shift_even (a b : ℤ) (ph : Bool) (p : ℤ × ℤ) :
    blkOrigin ph (p.1 - 2 * a, p.2 - 2 * b) =
      ((blkOrigin ph p).1 - 2 * a, (blkOrigin ph p).2 - 2 * b) := by
  cases ph <;> (dsimp only [blkOrigin, phaseOff]; ext <;> dsimp only <;> omega)

/-- `bbmStep` commutes with even translations `(2a, 2b)`. -/
theorem bbmStep_shift_even (a b : ℤ) (ph : Bool) (c : BBMConfig) :
    bbmStep ph (bbmShift (2 * a) (2 * b) c) = bbmShift (2 * a) (2 * b) (bbmStep ph c) := by
  funext p
  unfold bbmStep bbmShift
  dsimp only
  rw [blkOrigin_shift_even]
  have h1 : (blkOrigin ph p).1 + 1 - 2 * a = (blkOrigin ph p).1 - 2 * a + 1 := by omega
  have h2 : (blkOrigin ph p).2 + 1 - 2 * b = (blkOrigin ph p).2 - 2 * b + 1 := by omega
  have h3 : p.1 - 2 * a - ((blkOrigin ph p).1 - 2 * a) = p.1 - (blkOrigin ph p).1 := by omega
  have h4 : p.2 - 2 * b - ((blkOrigin ph p).2 - 2 * b) = p.2 - (blkOrigin ph p).2 := by omega
  rw [h1, h2, h3, h4]

/-- `bbmRunFrom` commutes with even translations `(2a, 2b)`. -/
theorem bbmRunFrom_shift_even (a b : ℤ) (t : ℕ) (ph : Bool) (c : BBMConfig) :
    bbmRunFrom t ph (bbmShift (2 * a) (2 * b) c) =
      bbmShift (2 * a) (2 * b) (bbmRunFrom t ph c) := by
  induction t generalizing ph c with
  | zero => rfl
  | succ t ih => simp only [bbmRunFrom, bbmStep_shift_even, ih]

/-- `bbmRun` commutes with even translations `(2a, 2b)`. -/
theorem bbmRun_shift_even (a b : ℤ) (t : ℕ) (c : BBMConfig) :
    bbmRun t (bbmShift (2 * a) (2 * b) c) = bbmShift (2 * a) (2 * b) (bbmRun t c) :=
  bbmRunFrom_shift_even a b t false c

/-! ### `180°` Rotation Time-Reversal Symmetry -/

/-- `180°` point reflection about `(A, B)`: maps `(x, y) ↦ (2A - x, 2B - y)`. -/
@[expose] def bbmRot180 (A B : ℤ) (c : BBMConfig) : BBMConfig :=
  fun p => c (2 * A - p.1, 2 * B - p.2)

theorem bbmRot180_involutive (A B : ℤ) (c : BBMConfig) :
    bbmRot180 A B (bbmRot180 A B c) = c := by
  funext ⟨x, y⟩
  simp [bbmRot180]

private theorem blkOrigin_rot180 (A B : ℤ) (ph : Bool) (p : ℤ × ℤ) :
    blkOrigin (!ph) (2 * A - p.1, 2 * B - p.2) =
      (2 * A - (blkOrigin ph p).1 - 1, 2 * B - (blkOrigin ph p).2 - 1) := by
  cases ph <;>
    (simp only [blkOrigin, Bool.not_false, Bool.not_true, phaseOff]; ext <;> dsimp only <;> omega)

/-- `bbmRot180 A B` conjugates `bbmStep ph` to `bbmStep (!ph)`. -/
theorem bbmStep_rot180 (A B : ℤ) (ph : Bool) (c : BBMConfig) :
    bbmStep ph (bbmRot180 A B c) = bbmRot180 A B (bbmStep (!ph) c) := by
  funext p
  unfold bbmStep bbmRot180
  dsimp only
  rw [blkOrigin_rot180]
  set o := blkOrigin ph p
  have hc1 : 2 * A - o.1 - 1 + 1 = 2 * A - o.1 := by omega
  have hc2 : 2 * B - o.2 - 1 + 1 = 2 * B - o.2 := by omega
  have ha1 : 2 * A - (o.1 + 1) = 2 * A - o.1 - 1 := by omega
  have ha2 : 2 * B - (o.2 + 1) = 2 * B - o.2 - 1 := by omega
  simp only [hc1, hc2, ha1, ha2]
  have hrot := bbmBlock_rot180 (c (2 * A - o.1, 2 * B - o.2))
    (c (2 * A - o.1 - 1, 2 * B - o.2))
    (c (2 * A - o.1, 2 * B - o.2 - 1))
    (c (2 * A - o.1 - 1, 2 * B - o.2 - 1))
  dsimp only at hrot
  rw [hrot]
  have hspec : (p.1 - o.1 = 0 ∨ p.1 - o.1 = 1) ∧ (p.2 - o.2 = 0 ∨ p.2 - o.2 = 1) :=
    blkOrigin_spec ph p
  rcases hspec with ⟨hx | hx, hy | hy⟩
  · have hdx : 2 * A - p.1 - (2 * A - o.1 - 1) = 1 := by omega
    have hdy : 2 * B - p.2 - (2 * B - o.2 - 1) = 1 := by omega
    simp [hx, hy, hdx, hdy, pickCorner]
  · have hdx : 2 * A - p.1 - (2 * A - o.1 - 1) = 1 := by omega
    have hdy : 2 * B - p.2 - (2 * B - o.2 - 1) = 0 := by omega
    simp [hx, hy, hdx, hdy, pickCorner]
  · have hdx : 2 * A - p.1 - (2 * A - o.1 - 1) = 0 := by omega
    have hdy : 2 * B - p.2 - (2 * B - o.2 - 1) = 1 := by omega
    simp [hx, hy, hdx, hdy, pickCorner]
  · have hdx : 2 * A - p.1 - (2 * A - o.1 - 1) = 0 := by omega
    have hdy : 2 * B - p.2 - (2 * B - o.2 - 1) = 0 := by omega
    simp [hx, hy, hdx, hdy, pickCorner]

/-- **Time-reversal symmetry**: for any even step count `2k`, if `bbmRun (2*k) c = c'`, then
`bbmRun (2*k) (bbmRot180 A B c') = bbmRot180 A B c`. -/
theorem bbmRun_even_rot180 (A B : ℤ) (k : ℕ) (c c' : BBMConfig)
    (h : bbmRun (2 * k) c = c') :
    bbmRun (2 * k) (bbmRot180 A B c') = bbmRot180 A B c := by
  subst h
  rw [bbmRun_mul_two, bbmRun_mul_two]
  have htwo : ∀ d, bbmTwoStep (bbmRot180 A B (bbmTwoStep d)) = bbmRot180 A B d := by
    intro d
    unfold bbmTwoStep
    rw [bbmStep_rot180, bbmStep_rot180]
    simp only [Bool.not_false, Bool.not_true, bbmStep_involutive]
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', htwo, ih]

/-! ### Disjoint-Support Superposition -/

/-- Two configurations are `L∞`-separated by at least `2`, guaranteeing they occupy completely
disjoint `2 × 2` Margolus blocks at BOTH phases `false` and `true`. -/
@[expose] def BlockSep (c₁ c₂ : BBMConfig) : Prop :=
  ∀ p q, c₁ p = true → c₂ q = true → 2 ≤ max |p.1 - q.1| |p.2 - q.2|

theorem BlockSep.symm {c₁ c₂ : BBMConfig} (h : BlockSep c₁ c₂) : BlockSep c₂ c₁ := by
  intro p q hp hq
  have h1 := h q p hq hp
  rw [abs_sub_comm, abs_sub_comm q.2 p.2] at h1
  exact h1

/-- Single-step superposition: if `c₁` and `c₂` are `BlockSep`, they evolve completely
independently under `bbmStep ph`. -/
theorem bbmStep_union_of_sep (ph : Bool) {c₁ c₂ : BBMConfig} (hsep : BlockSep c₁ c₂) :
    bbmStep ph (bbmUnion c₁ c₂) = bbmUnion (bbmStep ph c₁) (bbmStep ph c₂) := by
  funext p
  unfold bbmStep bbmUnion
  dsimp only
  set o := blkOrigin ph p
  have hdisj :
      (c₁ (o.1, o.2) = false ∧ c₁ (o.1 + 1, o.2) = false ∧
       c₁ (o.1, o.2 + 1) = false ∧ c₁ (o.1 + 1, o.2 + 1) = false) ∨
      (c₂ (o.1, o.2) = false ∧ c₂ (o.1 + 1, o.2) = false ∧
       c₂ (o.1, o.2 + 1) = false ∧ c₂ (o.1 + 1, o.2 + 1) = false) := by
    by_contra hnot
    push Not at hnot
    have h1 : ∃ dx dy : ℤ, (dx = 0 ∨ dx = 1) ∧ (dy = 0 ∨ dy = 1) ∧
        c₁ (o.1 + dx, o.2 + dy) = true := by
      rcases hnot.1 with hnot1
      cases h00 : c₁ (o.1, o.2)
      · cases h10 : c₁ (o.1 + 1, o.2)
        · cases h01 : c₁ (o.1, o.2 + 1)
          · cases h11 : c₁ (o.1 + 1, o.2 + 1)
            · exact False.elim (hnot1 h00 h10 h01 h11)
            · exact ⟨1, 1, Or.inr rfl, Or.inr rfl, h11⟩
          · exact ⟨0, 1, Or.inl rfl, Or.inr rfl, by simpa using h01⟩
        · exact ⟨1, 0, Or.inr rfl, Or.inl rfl, by simpa using h10⟩
      · exact ⟨0, 0, Or.inl rfl, Or.inl rfl, by simpa using h00⟩
    have h2 : ∃ dx dy : ℤ, (dx = 0 ∨ dx = 1) ∧ (dy = 0 ∨ dy = 1) ∧
        c₂ (o.1 + dx, o.2 + dy) = true := by
      rcases hnot.2 with hnot2
      cases h00 : c₂ (o.1, o.2)
      · cases h10 : c₂ (o.1 + 1, o.2)
        · cases h01 : c₂ (o.1, o.2 + 1)
          · cases h11 : c₂ (o.1 + 1, o.2 + 1)
            · exact False.elim (hnot2 h00 h10 h01 h11)
            · exact ⟨1, 1, Or.inr rfl, Or.inr rfl, h11⟩
          · exact ⟨0, 1, Or.inl rfl, Or.inr rfl, by simpa using h01⟩
        · exact ⟨1, 0, Or.inr rfl, Or.inl rfl, by simpa using h10⟩
      · exact ⟨0, 0, Or.inl rfl, Or.inl rfl, by simpa using h00⟩
    rcases h1 with ⟨dx1, dy1, hdx1, hdy1, hc1⟩
    rcases h2 with ⟨dx2, dy2, hdx2, hdy2, hc2⟩
    have hfar := hsep _ _ hc1 hc2
    rcases hdx1 with rfl | rfl <;> rcases hdy1 with rfl | rfl <;>
      rcases hdx2 with rfl | rfl <;> rcases hdy2 with rfl | rfl <;>
      (simp only [abs_eq_max_neg] at hfar; omega)
  rcases hdisj with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · simp [h1, h2, h3, h4, pickCorner]
  · simp [h1, h2, h3, h4, pickCorner]

/-- Multi-step superposition: if the individual evolutions of `c₁` and `c₂` remain `BlockSep`
for every step `0 ≤ j < t`, then their union evolves as the union of their evolutions. -/
theorem bbmRunFrom_union_of_sep (t : ℕ) (ph : Bool) (c₁ c₂ : BBMConfig)
    (hsep : ∀ j < t, BlockSep (bbmRunFrom j ph c₁) (bbmRunFrom j ph c₂)) :
    bbmRunFrom t ph (bbmUnion c₁ c₂) =
      bbmUnion (bbmRunFrom t ph c₁) (bbmRunFrom t ph c₂) := by
  induction t generalizing ph c₁ c₂ with
  | zero => rfl
  | succ t ih =>
    simp only [bbmRunFrom]
    have h0 : BlockSep c₁ c₂ := hsep 0 (Nat.zero_lt_succ t)
    rw [bbmStep_union_of_sep ph h0]
    exact ih (!ph) (bbmStep ph c₁) (bbmStep ph c₂) (fun j hj => hsep (j + 1) (Nat.succ_lt_succ hj))

theorem bbmRun_union_of_sep (t : ℕ) (c₁ c₂ : BBMConfig)
    (hsep : ∀ j < t, BlockSep (bbmRun j c₁) (bbmRun j c₂)) :
    bbmRun t (bbmUnion c₁ c₂) = bbmUnion (bbmRun t c₁) (bbmRun t c₂) :=
  bbmRunFrom_union_of_sep t false c₁ c₂ hsep

/-! ### Finite Periodic `2W × 2H` BBM Grid & Confinement Equivalence -/

/-- Finite periodic BBM grid of even width `2 * W` and even height `2 * H`. -/
structure BBMGrid (W H : ℕ) where
  /-- Cell state at `(x, y) ∈ Fin (2 * W) × Fin (2 * H)`. -/
  cell : Fin (2 * W) → Fin (2 * H) → Bool

/-- Periodic coordinate wrap modulo `2 * N`. -/
@[expose] def wrapMod (N : ℕ) (hN : 0 < N) (z : ℤ) : Fin (2 * N) :=
  ⟨(z % (2 * N : ℤ)).toNat, by
    have h2 : (0 : ℤ) < 2 * N := by omega
    have hmod := Int.emod_lt_of_pos z h2
    have hnn := Int.emod_nonneg z (ne_of_gt h2)
    omega⟩

/-- Single Margolus BBM step on a finite periodic `2W × 2H` grid at phase `ph`. -/
@[expose] def bbmGridStep {W H : ℕ} (hW : 0 < W) (hH : 0 < H)
    (ph : Bool) (g : BBMGrid W H) : BBMGrid W H :=
  ⟨fun x y =>
    let o := blkOrigin ph (x.val, y.val)
    let get (a b : ℤ) : Bool := g.cell (wrapMod W hW a) (wrapMod H hH b)
    let q := bbmBlock (get o.1 o.2) (get (o.1 + 1) o.2)
      (get o.1 (o.2 + 1)) (get (o.1 + 1) (o.2 + 1))
    pickCorner q ((x.val : ℤ) - o.1) ((y.val : ℤ) - o.2)⟩

/-- Multi-step periodic BBM evolution starting from phase `ph`. -/
@[expose] def bbmGridRunFrom {W H : ℕ} (hW : 0 < W) (hH : 0 < H) :
    ℕ → Bool → BBMGrid W H → BBMGrid W H
  | 0, _, g => g
  | n + 1, ph, g => bbmGridRunFrom hW hH n (!ph) (bbmGridStep hW hH ph g)

/-- Standard `t`-step periodic BBM evolution starting from even phase `false`. -/
@[expose] def bbmGridRun {W H : ℕ} (hW : 0 < W) (hH : 0 < H) (t : ℕ) (g : BBMGrid W H) :
    BBMGrid W H :=
  bbmGridRunFrom hW hH t false g

/-- Restrict an infinite BBM configuration to a finite `2W × 2H` grid. -/
@[expose] def restrictGrid (W H : ℕ) (c : BBMConfig) : BBMGrid W H :=
  ⟨fun x y => c (x.val, y.val)⟩

/-- Strict interior confinement of `c` inside `[2, 2W - 2) × [2, 2H - 2)` (margin `≥ 2`). -/
@[expose] def ConfinedIn (W H : ℕ) (c : BBMConfig) : Prop :=
  ∀ x y : ℤ, c (x, y) = true → 2 ≤ x ∧ x < 2 * W - 2 ∧ 2 ≤ y ∧ y < 2 * H - 2

private theorem wrapMod_of_in (N : ℕ) (hN : 0 < N) (z : ℤ)
    (hz0 : 0 ≤ z) (hz1 : z < 2 * N) :
    ((wrapMod N hN z).val : ℤ) = z := by
  unfold wrapMod
  dsimp only
  rw [Int.emod_eq_of_lt hz0 hz1]
  omega

/-- Single-step equivalence between periodic and infinite BBM under strict interior confinement. -/
theorem bbmGridStep_restrict_of_confined {W H : ℕ} (hW : 0 < W) (hH : 0 < H)
    (ph : Bool) (c : BBMConfig) (hconf : ConfinedIn W H c) :
    bbmGridStep hW hH ph (restrictGrid W H c) = restrictGrid W H (bbmStep ph c) := by
  cases W with
  | zero => omega
  | succ W' =>
    cases H with
    | zero => omega
    | succ H' =>
      set W := W' + 1
      set H := H' + 1
      have hcell : ∀ (x : Fin (2 * W)) (y : Fin (2 * H)),
          (bbmGridStep hW hH ph (restrictGrid W H c)).cell x y =
          (restrictGrid W H (bbmStep ph c)).cell x y := by
        intro x y
        unfold bbmGridStep restrictGrid bbmStep
        dsimp only
        set o := blkOrigin ph (x.val, y.val)
        have hget : ∀ a b : ℤ,
            (a = o.1 ∨ a = o.1 + 1) → (b = o.2 ∨ b = o.2 + 1) →
            c ((wrapMod W hW a).val, (wrapMod H hH b).val) = c (a, b) := by
          intro a b ha hb
          by_cases hin : 0 ≤ a ∧ a < 2 * W ∧ 0 ≤ b ∧ b < 2 * H
          · rw [wrapMod_of_in W hW a hin.1 hin.2.1, wrapMod_of_in H hH b hin.2.2.1 hin.2.2.2]
          · have ho : o.1 ≤ (x.val : ℤ) ∧ (x.val : ℤ) ≤ o.1 + 1 ∧
                o.2 ≤ (y.val : ℤ) ∧ (y.val : ℤ) ≤ o.2 + 1 := by
              have hspec : ((x.val : ℤ) - o.1 = 0 ∨ (x.val : ℤ) - o.1 = 1) ∧
                  ((y.val : ℤ) - o.2 = 0 ∨ (y.val : ℤ) - o.2 = 1) :=
                blkOrigin_spec ph (x.val, y.val)
              omega
            have hcf1 : c (a, b) = false := by
              cases hca : c (a, b) with
              | false => rfl
              | true =>
                have hc := hconf a b hca
                omega
            have hcf2 : c ((wrapMod W hW a).val, (wrapMod H hH b).val) = false := by
              cases hcb : c ((wrapMod W hW a).val, (wrapMod H hH b).val) with
              | false => rfl
              | true =>
                have hc := hconf _ _ hcb
                have hwrap_edge : ∀ (N : ℕ) (hN : 0 < N) (z : ℤ),
                    (z = -1 ∨ z = 2 * N) →
                    ¬(2 ≤ ((wrapMod N hN z).val : ℤ) ∧
                      ((wrapMod N hN z).val : ℤ) < 2 * N - 2) := by
                  intro N hN z hz
                  unfold wrapMod; dsimp only
                  rcases hz with rfl | rfl
                  · have hmod : (-1 : ℤ) % (2 * N : ℤ) = (2 * N - 1 : ℤ) := by
                      rw [show (-1 : ℤ) = (2 * N - 1) + (2 * N : ℤ) * (-1) by ring,
                        Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
                    rw [hmod]; omega
                  · rw [Int.emod_self]; omega
                have hcases : (a = -1 ∨ a = 2 * W) ∨ (b = -1 ∨ b = 2 * H) := by
                  have hxlt : (x.val : ℤ) < 2 * W := by omega
                  have hylt : (y.val : ℤ) < 2 * H := by omega
                  omega
                rcases hcases with hae | hbe
                · exact False.elim (hwrap_edge W hW a hae ⟨hc.1, hc.2.1⟩)
                · exact False.elim (hwrap_edge H hH b hbe ⟨hc.2.2.1, hc.2.2.2⟩)
            rw [hcf1, hcf2]
        rw [hget o.1 o.2 (Or.inl rfl) (Or.inl rfl),
            hget (o.1 + 1) o.2 (Or.inr rfl) (Or.inl rfl),
            hget o.1 (o.2 + 1) (Or.inl rfl) (Or.inr rfl),
            hget (o.1 + 1) (o.2 + 1) (Or.inr rfl) (Or.inr rfl)]
      cases h1 : bbmGridStep hW hH ph (restrictGrid W H c)
      cases h2 : restrictGrid W H (bbmStep ph c)
      congr 1
      funext x y
      have := hcell x y
      rw [h1, h2] at this
      exact this

/-- Multi-step equivalence between periodic `2W × 2H` BBM and infinite BBM when every
intermediate step `0 ≤ j < t` stays strictly inside `[2, 2W - 2) × [2, 2H - 2)`. -/
theorem bbmGridRunFrom_eq_infinite_of_confined {W H : ℕ} (hW : 0 < W) (hH : 0 < H)
    (t : ℕ) (ph : Bool) (c : BBMConfig)
    (hconf : ∀ j < t, ConfinedIn W H (bbmRunFrom j ph c)) :
    bbmGridRunFrom hW hH t ph (restrictGrid W H c) = restrictGrid W H (bbmRunFrom t ph c) := by
  induction t generalizing ph c with
  | zero => rfl
  | succ t ih =>
    simp only [bbmGridRunFrom, bbmRunFrom]
    rw [bbmGridStep_restrict_of_confined hW hH ph c (hconf 0 (Nat.zero_lt_succ t))]
    exact ih (!ph) (bbmStep ph c) (fun j hj => hconf (j + 1) (Nat.succ_lt_succ hj))

theorem bbmGridRun_eq_infinite_of_confined {W H : ℕ} (hW : 0 < W) (hH : 0 < H)
    (t : ℕ) (c : BBMConfig)
    (hconf : ∀ j < t, ConfinedIn W H (bbmRun j c)) :
    bbmGridRun hW hH t (restrictGrid W H c) = restrictGrid W H (bbmRun t c) :=
  bbmGridRunFrom_eq_infinite_of_confined hW hH t false c hconf

/-- Single-step periodic BBM is an involution at each fixed phase `ph`. -/
theorem bbmGridStep_involutive {W H : ℕ} (hW : 0 < W) (hH : 0 < H)
    (ph : Bool) (g : BBMGrid W H) :
    bbmGridStep hW hH ph (bbmGridStep hW hH ph g) = g := by
  let lift (h : BBMGrid W H) : BBMConfig := fun p =>
    h.cell (wrapMod W hW p.1) (wrapMod H hH p.2)
  have hlift_step : ∀ h : BBMGrid W H,
      lift (bbmGridStep hW hH ph h) = bbmStep ph (lift h) := by
    intro h
    funext ⟨x, y⟩
    dsimp only [lift, bbmGridStep, bbmStep]
    set wx := wrapMod W hW x
    set wy := wrapMod H hH y
    have hwrap_blk : ∀ (N : ℕ) (hN : 0 < N) (z : ℤ),
        let wz := (wrapMod N hN z).val
        let d := phaseOff ph
        (wz : ℤ) - (2 * (((wz : ℤ) - d) / 2) + d) = z - (2 * ((z - d) / 2) + d) ∧
        ∀ k : ℤ, wrapMod N hN (2 * (((wz : ℤ) - d) / 2) + d + k) =
          wrapMod N hN (2 * ((z - d) / 2) + d + k) := by
      intro N hN z
      dsimp only
      set d := phaseOff ph
      set r := z % (2 * N : ℤ)
      have h2N : (0 : ℤ) < 2 * N := by omega
      have hr0 : 0 ≤ r := Int.emod_nonneg z (ne_of_gt h2N)
      have hr1 : r < 2 * N := Int.emod_lt_of_pos z h2N
      have hwz : ((wrapMod N hN z).val : ℤ) = r := by
        unfold wrapMod; dsimp only; omega
      rw [hwz]
      have hq : ∃ q : ℤ, z = 2 * N * q + r := ⟨z / (2 * N : ℤ), by
        have := Int.emod_add_mul_ediv z (2 * N : ℤ); linarith⟩
      rcases hq with ⟨q, hzq⟩
      have hdiv : (2 * N * q + r - d) / 2 = N * q + (r - d) / 2 := by
        rw [show 2 * (N : ℤ) * q + r - d = (r - d) + 2 * ((N : ℤ) * q) by ring,
          Int.add_mul_ediv_left _ _ (by decide : (2 : ℤ) ≠ 0)]
        ring
      constructor
      · rw [hzq, hdiv]; ring
      · intro k
        have hdiff : (2 * ((r - d) / 2) + d + k) % (2 * N : ℤ) =
            (2 * ((z - d) / 2) + d + k) % (2 * N : ℤ) := by
          rw [hzq, hdiv]
          have hrew : 2 * (N * q + (r - d) / 2) + d + k =
              (2 * ((r - d) / 2) + d + k) + (2 * N : ℤ) * q := by ring
          rw [hrew, Int.add_mul_emod_self_left]
        unfold wrapMod; exact Fin.ext (by simp [hdiff])
    have hx := hwrap_blk W hW x
    have hy := hwrap_blk H hH y
    dsimp only [blkOrigin]
    have hx0 := hx.2 0; have hx1 := hx.2 1
    have hy0 := hy.2 0; have hy1 := hy.2 1
    simp only [add_zero] at hx0 hy0
    rw [hx.1, hy.1, hx0, hx1, hy0, hy1]
  have hinv := bbmStep_involutive ph (lift g)
  rw [← hlift_step g, ← hlift_step (bbmGridStep hW hH ph g)] at hinv
  cases h1 : bbmGridStep hW hH ph (bbmGridStep hW hH ph g)
  cases g with
  | mk cell =>
    congr 1
    funext x y
    have hpt := congrFun hinv (x.val, y.val)
    dsimp only [lift] at hpt
    rw [h1] at hpt
    have hwx : wrapMod W hW x.val = x := Fin.ext (by
      have := wrapMod_of_in W hW x.val (by omega) (by omega); omega)
    have hwy : wrapMod H hH y.val = y := Fin.ext (by
      have := wrapMod_of_in H hH y.val (by omega) (by omega); omega)
    simpa [hwx, hwy] using hpt

/-! ### Diagonal `D2` Signals and Free Flight -/

/-- Four diagonal signal propagation directions in Margolus BBM. -/
inductive Dir where
  | SE | NE | SW | NW
  deriving DecidableEq, Repr

/-- Direction velocity `(dx, dy)` per single BBM step. -/
@[expose] def Dir.vel : Dir → ℤ × ℤ
  | .SE => (1, 1)
  | .NE => (1, -1)
  | .SW => (-1, 1)
  | .NW => (-1, -1)

/-- A `D2` diagonal signal specified by direction and anchor cell `(x, y)`. -/
structure Sig where
  /-- Propagation direction of the diagonal signal. -/
  dir : Dir
  /-- Horizontal anchor coordinate of the signal. -/
  x : ℤ
  /-- Vertical anchor coordinate of the signal. -/
  y : ℤ
  deriving DecidableEq, Repr

/-- Advance signal `s` by `t` steps in free flight. -/
@[expose] def Sig.fly (s : Sig) (t : ℕ) : Sig :=
  let v := s.dir.vel
  ⟨s.dir, s.x + v.1 * t, s.y + v.2 * t⟩

/-- The two live cells of signal `s`. -/
@[expose] def Sig.cells (s : Sig) : List (ℤ × ℤ) :=
  let v := s.dir.vel
  [(s.x, s.y), (s.x + 2 * v.1, s.y + 2 * v.2)]

/-- BBM configuration containing only signal `s`. -/
@[expose] def Sig.toConfig (s : Sig) : BBMConfig :=
  let v := s.dir.vel
  fun p => (p == (s.x, s.y)) || (p == (s.x + 2 * v.1, s.y + 2 * v.2))

/-- Parity validity of signal `s` at phase `ph`. -/
@[expose] def Sig.validAt (ph : Bool) (s : Sig) : Bool :=
  let d := phaseOff ph
  match s.dir with
  | .SE => ((s.x - d) % 2 == 0) && ((s.y - d) % 2 == 0)
  | .NE => ((s.x - d) % 2 == 0) && ((s.y - d) % 2 == 1)
  | .SW => ((s.x - d) % 2 == 1) && ((s.y - d) % 2 == 0)
  | .NW => ((s.x - d) % 2 == 1) && ((s.y - d) % 2 == 1)

/-- Parity validity at even phase `false`. -/
@[expose] def Sig.valid (s : Sig) : Bool := s.validAt false

/-- Construct a `SE` signal at diagonal coordinates `(u, v) = (x + y, y - x)`. -/
@[expose] def sigSE_uv (u v : ℤ) : Sig :=
  ⟨.SE, (u - v) / 2, (u + v) / 2⟩

theorem Sig.fly_zero (s : Sig) : s.fly 0 = s := by
  cases s; simp [Sig.fly]

theorem Sig.fly_add (s : Sig) (t₁ t₂ : ℕ) : (s.fly t₁).fly t₂ = s.fly (t₁ + t₂) := by
  cases s with
  | mk d x y =>
    cases d <;> simp [Sig.fly, Dir.vel] <;> omega

theorem Sig.validAt_step (ph : Bool) (s : Sig) (hv : s.validAt ph = true) :
    (s.fly 1).validAt (!ph) = true := by
  cases s with
  | mk d x y =>
    cases d <;> cases ph <;>
      simp [Sig.validAt, Sig.fly, Dir.vel, phaseOff] at hv ⊢ <;> omega

/-! ### Stationary Rectangular Mirrors -/

/-- A rectangular stationary mirror `[x, x + w) × [y, y + h)`. -/
structure Mirror where
  /-- Left x-coordinate of the rectangular mirror. -/
  x : ℤ
  /-- Top y-coordinate of the rectangular mirror. -/
  y : ℤ
  /-- Horizontal width of the mirror in grid cells. -/
  w : ℕ
  /-- Vertical height of the mirror in grid cells. -/
  h : ℕ
  deriving DecidableEq, Repr

/-- Validity of a stationary mirror: `(x + y) % 2 = 1`, `w` and `h` positive and even. -/
@[expose] def Mirror.valid (m : Mirror) : Bool :=
  ((m.x + m.y) % 2 == 1) && (m.w % 2 == 0) && (m.h % 2 == 0) && (0 < m.w) && (0 < m.h)

/-- BBM configuration containing only mirror `m`. -/
@[expose] def Mirror.toConfig (m : Mirror) : BBMConfig :=
  fun p => decide (m.x ≤ p.1 ∧ p.1 < m.x + m.w ∧ m.y ≤ p.2 ∧ p.2 < m.y + m.h)

/-- Bounding box `(xmin, xmax, ymin, ymax)` of a mirror. -/
@[expose] def Mirror.bbox (m : Mirror) : ℤ × ℤ × ℤ × ℤ :=
  (m.x, m.x + m.w - 1, m.y, m.y + m.h - 1)

/-- `bbmStep ph` fixes every valid stationary mirror at BOTH phases `false` and `true`! -/
theorem bbmStep_mirror_fixed (ph : Bool) (m : Mirror) (hv : m.valid = true) :
    bbmStep ph m.toConfig = m.toConfig := by
  simp only [Mirror.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨hpar, hw⟩, hh⟩, hw0⟩, hh0⟩
  funext ⟨px, py⟩
  unfold bbmStep Mirror.toConfig
  dsimp only
  set o := blkOrigin ph (px, py)
  have hpx : px = o.1 ∨ px = o.1 + 1 := by
    have := (blkOrigin_spec ph (px, py)).1; dsimp only [o] at *; omega
  have hpy : py = o.2 ∨ py = o.2 + 1 := by
    have := (blkOrigin_spec ph (px, py)).2; dsimp only [o] at *; omega
  have ho_par : (o.1 + o.2) % 2 = 0 := by
    dsimp only [o, blkOrigin, phaseOff]; cases ph <;> omega
  let fx (z : ℤ) : Bool := decide (m.x ≤ z ∧ z < m.x + m.w)
  let fy (z : ℤ) : Bool := decide (m.y ≤ z ∧ z < m.y + m.h)
  have hprod : ∀ a b : ℤ,
      decide (m.x ≤ a ∧ a < m.x + m.w ∧ m.y ≤ b ∧ b < m.y + m.h) = (fx a && fy b) := by
    intro a b; simp [fx, fy, Bool.and_assoc]
  simp only [hprod]
  have hno_corner : ¬(fx o.1 ≠ fx (o.1 + 1) ∧ fy o.2 ≠ fy (o.2 + 1)) := by
    rintro ⟨hfx, hfy⟩
    have hx_edge : o.1 + 1 = m.x ∨ o.1 + 1 = m.x + m.w := by
      dsimp only [fx] at hfx
      by_cases h1 : m.x ≤ o.1 ∧ o.1 < m.x + m.w <;>
        by_cases h2 : m.x ≤ o.1 + 1 ∧ o.1 + 1 < m.x + m.w <;>
        simp [h1, h2] at hfx <;> omega
    have hy_edge : o.2 + 1 = m.y ∨ o.2 + 1 = m.y + m.h := by
      dsimp only [fy] at hfy
      by_cases h1 : m.y ≤ o.2 ∧ o.2 < m.y + m.h <;>
        by_cases h2 : m.y ≤ o.2 + 1 ∧ o.2 + 1 < m.y + m.h <;>
        simp [h1, h2] at hfy <;> omega
    omega
  rcases hpx with hpx | hpx <;> rcases hpy with hpy | hpy <;>
    (rw [hpx, hpy];
     cases hx0 : fx o.1 <;> cases hx1 : fx (o.1 + 1) <;>
     cases hy0 : fy o.2 <;> cases hy1 : fy (o.2 + 1) <;>
     simp [hx0, hx1, hy0, hy1, bbmBlock, pickCorner] at hno_corner ⊢)

/-- Multi-step evolution fixes every valid stationary mirror. -/
theorem bbmRunFrom_mirror_fixed (t : ℕ) (ph : Bool) (m : Mirror) (hv : m.valid = true) :
    bbmRunFrom t ph m.toConfig = m.toConfig := by
  induction t generalizing ph with
  | zero => rfl
  | succ t ih => rw [bbmRunFrom, bbmStep_mirror_fixed ph m hv, ih (!ph)]

/-- Union configuration of a list of mirrors. -/
@[expose] def mirrorsConfig : List Mirror → BBMConfig
  | [] => fun _ => false
  | m :: ms => bbmUnion m.toConfig (mirrorsConfig ms)

/-- Axis-aligned box `L∞`-separation by at least `2`. -/
@[expose] def boxSep (b₁ b₂ : ℤ × ℤ × ℤ × ℤ) : Bool :=
  (b₁.2.1 + 2 ≤ b₂.1) || (b₂.2.1 + 2 ≤ b₁.1) ||
  (b₁.2.2.2 + 2 ≤ b₂.2.2.1) || (b₂.2.2.2 + 2 ≤ b₁.2.2.1)

/-- Point containment inside an axis-aligned box `(xmin, xmax, ymin, ymax)`. -/
@[expose] def inBox (b : ℤ × ℤ × ℤ × ℤ) (p : ℤ × ℤ) : Prop :=
  b.1 ≤ p.1 ∧ p.1 ≤ b.2.1 ∧ b.2.2.1 ≤ p.2 ∧ p.2 ≤ b.2.2.2

theorem boxSep_sound {b₁ b₂ : ℤ × ℤ × ℤ × ℤ} (h : boxSep b₁ b₂ = true)
    {p q : ℤ × ℤ} (hp : inBox b₁ p) (hq : inBox b₂ q) :
    2 ≤ max |p.1 - q.1| |p.2 - q.2| := by
  simp only [boxSep, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases hp with ⟨hp1, hp2, hp3, hp4⟩
  rcases hq with ⟨hq1, hq2, hq3, hq4⟩
  simp only [abs_eq_max_neg]
  rcases h with ((h | h) | h) | h <;> omega

theorem Mirror.mem_bbox (m : Mirror) (p : ℤ × ℤ) (hp : m.toConfig p = true) :
    inBox m.bbox p := by
  simp only [Mirror.toConfig, decide_eq_true_eq] at hp
  unfold Mirror.bbox inBox; dsimp only
  exact ⟨hp.1, by omega, hp.2.2.1, by omega⟩

/-- Check all mirrors in `ms` are valid and pairwise `boxSep`. -/
@[expose] def checkMirrors : List Mirror → Bool
  | [] => true
  | m :: ms => m.valid && ms.all (fun m' => boxSep m.bbox m'.bbox) && checkMirrors ms

theorem mirrorsConfig_mem_exists (ms : List Mirror) (p : ℤ × ℤ)
    (hp : mirrorsConfig ms p = true) :
    ∃ m ∈ ms, m.toConfig p = true := by
  induction ms with
  | nil => simp [mirrorsConfig] at hp
  | cons m ms ih =>
    simp only [mirrorsConfig, bbmUnion, Bool.or_eq_true] at hp
    rcases hp with hm | hms
    · exact ⟨m, List.mem_cons_self .., hm⟩
    · rcases ih hms with ⟨m', hm', hp'⟩
      exact ⟨m', List.mem_cons_of_mem _ hm', hp'⟩

/-- Every valid pairwise-separated list of mirrors is fixed by `bbmStep ph` at BOTH phases. -/
theorem bbmStep_mirrors_fixed (ph : Bool) (ms : List Mirror) (hv : checkMirrors ms = true) :
    bbmStep ph (mirrorsConfig ms) = mirrorsConfig ms := by
  induction ms with
  | nil =>
    funext p; unfold bbmStep mirrorsConfig; dsimp only; simp [bbmBlock, pickCorner]
  | cons m ms ih =>
    simp only [checkMirrors, Bool.and_eq_true, List.all_eq_true] at hv
    rcases hv with ⟨⟨hmv, hall⟩, hrest⟩
    have hsep : BlockSep m.toConfig (mirrorsConfig ms) := by
      intro p q hp hq
      rcases mirrorsConfig_mem_exists ms q hq with ⟨m', hm', hqm'⟩
      exact boxSep_sound (hall m' hm') (m.mem_bbox p hp) (m'.mem_bbox q hqm')
    rw [mirrorsConfig, bbmStep_union_of_sep ph hsep, bbmStep_mirror_fixed ph m hmv, ih hrest]

theorem bbmRunFrom_mirrors_fixed (t : ℕ) (ph : Bool) (ms : List Mirror)
    (hv : checkMirrors ms = true) :
    bbmRunFrom t ph (mirrorsConfig ms) = mirrorsConfig ms := by
  induction t generalizing ph with
  | zero => rfl
  | succ t ih => rw [bbmRunFrom, bbmStep_mirrors_fixed ph ms hv, ih (!ph)]

/-! ### Sparse Local List Simulator (for Instant Micro-Gadget Verification) -/

/-- Convert a finite list of live cell coordinates to a `BBMConfig`. -/
@[expose] def ofList (pts : List (ℤ × ℤ)) : BBMConfig :=
  fun p => pts.contains p

/-- Compute the exact next list of live cells under `bbmStep ph` on a sparse finite point list. -/
@[expose] def stepPts (ph : Bool) (pts : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  let blks := (pts.map (blkOrigin ph)).eraseDups
  blks.flatMap fun o =>
    let q := bbmBlock (pts.contains (o.1, o.2)) (pts.contains (o.1 + 1, o.2))
      (pts.contains (o.1, o.2 + 1)) (pts.contains (o.1 + 1, o.2 + 1))
    (if q.1 then [(o.1, o.2)] else []) ++
    (if q.2.1 then [(o.1 + 1, o.2)] else []) ++
    (if q.2.2.1 then [(o.1, o.2 + 1)] else []) ++
    (if q.2.2.2 then [(o.1 + 1, o.2 + 1)] else [])

/-- Multi-step sparse point-list evolution. -/
@[expose] def runPts : ℕ → Bool → List (ℤ × ℤ) → List (ℤ × ℤ)
  | 0, _, pts => pts
  | n + 1, ph, pts => runPts n (!ph) (stepPts ph pts)

/-- Soundness of `stepPts` with respect to `bbmStep` on `ℤ × ℤ`. -/
theorem ofList_stepPts (ph : Bool) (pts : List (ℤ × ℤ)) :
    ofList (stepPts ph pts) = bbmStep ph (ofList pts) := by
  funext p
  simp only [ofList, stepPts, bbmStep, List.contains_eq_mem]
  set o := blkOrigin ph p
  have hp_spec : (p.1 - o.1 = 0 ∨ p.1 - o.1 = 1) ∧ (p.2 - o.2 = 0 ∨ p.2 - o.2 = 1) :=
    blkOrigin_spec ph p
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · intro hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨o', ho'_in, hp_in⟩
    have ho'_mem_map : o' ∈ pts.map (blkOrigin ph) := List.mem_eraseDups.mp ho'_in
    rcases List.mem_map.mp ho'_mem_map with ⟨r, _, rfl⟩
    have ho_eq : o = blkOrigin ph r := by
      simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hp_in
      rcases hp_in with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩)
      · simpa [o] using blkOrigin_corner ph r 0 0 (Or.inl rfl) (Or.inl rfl)
      · simpa [o] using blkOrigin_corner ph r 1 0 (Or.inr rfl) (Or.inl rfl)
      · simpa [o] using blkOrigin_corner ph r 0 1 (Or.inl rfl) (Or.inr rfl)
      · simpa [o] using blkOrigin_corner ph r 1 1 (Or.inr rfl) (Or.inr rfl)
    rw [← ho_eq] at hp_in
    simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton] at hp_in
    rcases hp_in with (((⟨hq, hp0⟩ | ⟨hq, hp0⟩) | ⟨hq, hp0⟩) | ⟨hq, hp0⟩) <;>
      (rw [hp0]; simp [pickCorner, hq])
  · intro htrue
    rw [List.mem_flatMap]
    have hex : ∃ r ∈ pts, blkOrigin ph r = o := by
      by_cases h00 : pts.contains (o.1, o.2) = true
      · exact ⟨(o.1, o.2), List.contains_iff_mem.mp h00,
          by simpa [o] using blkOrigin_corner ph p 0 0 (Or.inl rfl) (Or.inl rfl)⟩
      · by_cases h10 : pts.contains (o.1 + 1, o.2) = true
        · exact ⟨(o.1 + 1, o.2), List.contains_iff_mem.mp h10,
            by simpa [o] using blkOrigin_corner ph p 1 0 (Or.inr rfl) (Or.inl rfl)⟩
        · by_cases h01 : pts.contains (o.1, o.2 + 1) = true
          · exact ⟨(o.1, o.2 + 1), List.contains_iff_mem.mp h01,
              by simpa [o] using blkOrigin_corner ph p 0 1 (Or.inl rfl) (Or.inr rfl)⟩
          · by_cases h11 : pts.contains (o.1 + 1, o.2 + 1) = true
            · exact ⟨(o.1 + 1, o.2 + 1), List.contains_iff_mem.mp h11,
                by simpa [o] using blkOrigin_corner ph p 1 1 (Or.inr rfl) (Or.inr rfl)⟩
            · simp at h00 h10 h01 h11
              simp [h00, h10, h01, h11, bbmBlock, pickCorner] at htrue
    rcases hex with ⟨r, hr, hro⟩
    refine ⟨o, ?_, ?_⟩
    · exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨r, hr, hro⟩)
    · simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton]
      rcases hp_spec with ⟨hx | hx, hy | hy⟩
      · have hp0 : p = (o.1, o.2) := Prod.ext (by omega) (by omega)
        have hq : (bbmBlock (decide ((o.1, o.2) ∈ pts)) (decide ((o.1 + 1, o.2) ∈ pts))
            (decide ((o.1, o.2 + 1) ∈ pts)) (decide ((o.1 + 1, o.2 + 1) ∈ pts))).1 = true := by
          simpa [hx, hy, pickCorner] using htrue
        exact Or.inl (Or.inl (Or.inl ⟨hq, hp0⟩))
      · have hp0 : p = (o.1, o.2 + 1) := Prod.ext (by omega) (by omega)
        have hq : (bbmBlock (decide ((o.1, o.2) ∈ pts)) (decide ((o.1 + 1, o.2) ∈ pts))
            (decide ((o.1, o.2 + 1) ∈ pts)) (decide ((o.1 + 1, o.2 + 1) ∈ pts))).2.2.1 = true := by
          simpa [hx, hy, pickCorner] using htrue
        exact Or.inl (Or.inr ⟨hq, hp0⟩)
      · have hp0 : p = (o.1 + 1, o.2) := Prod.ext (by omega) (by omega)
        have hq : (bbmBlock (decide ((o.1, o.2) ∈ pts)) (decide ((o.1 + 1, o.2) ∈ pts))
            (decide ((o.1, o.2 + 1) ∈ pts)) (decide ((o.1 + 1, o.2 + 1) ∈ pts))).2.1 = true := by
          simpa [hx, hy, pickCorner] using htrue
        exact Or.inl (Or.inl (Or.inr ⟨hq, hp0⟩))
      · have hp0 : p = (o.1 + 1, o.2 + 1) := Prod.ext (by omega) (by omega)
        have hq : (bbmBlock (decide ((o.1, o.2) ∈ pts)) (decide ((o.1 + 1, o.2) ∈ pts))
            (decide ((o.1, o.2 + 1) ∈ pts)) (decide ((o.1 + 1, o.2 + 1) ∈ pts))).2.2.2 = true := by
          simpa [hx, hy, pickCorner] using htrue
        exact Or.inr ⟨hq, hp0⟩

theorem ofList_runPts (t : ℕ) (ph : Bool) (pts : List (ℤ × ℤ)) :
    ofList (runPts t ph pts) = bbmRunFrom t ph (ofList pts) := by
  induction t generalizing ph pts with
  | zero => rfl
  | succ t ih => simp only [runPts, bbmRunFrom, ih, ofList_stepPts]

/-- Check that two finite point lists represent the same set of cells. -/
@[expose] def listSetEq (a b : List (ℤ × ℤ)) : Bool :=
  a.all (fun p => b.contains p) && b.all (fun p => a.contains p)

theorem ofList_eq_of_listSetEq {a b : List (ℤ × ℤ)} (h : listSetEq a b = true) :
    ofList a = ofList b := by
  simp only [listSetEq, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  funext p
  simp only [ofList, List.contains_eq_mem, decide_eq_decide]
  exact ⟨h.1 p, h.2 p⟩

/-- Check that all points in `runPts j false pts` for `0 ≤ j < t` lie in box `bb`. -/
@[expose] def checkPtsInBox : ℕ → Bool → List (ℤ × ℤ) → (ℤ × ℤ × ℤ × ℤ) → Bool
  | 0, _, _, _ => true
  | n + 1, ph, pts, bb =>
    pts.all (fun p => decide (bb.1 ≤ p.1 ∧ p.1 ≤ bb.2.1 ∧ bb.2.2.1 ≤ p.2 ∧ p.2 ≤ bb.2.2.2)) &&
    checkPtsInBox n (!ph) (stepPts ph pts) bb

theorem checkPtsInBox_sound (t : ℕ) (ph : Bool) (pts : List (ℤ × ℤ)) (bb : ℤ × ℤ × ℤ × ℤ)
    (h : checkPtsInBox t ph pts bb = true) :
    ∀ j < t, ∀ p, bbmRunFrom j ph (ofList pts) p = true → inBox bb p := by
  induction t generalizing ph pts with
  | zero => intro j hj; omega
  | succ t ih =>
    simp only [checkPtsInBox, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    intro j hj p hp
    cases j with
    | zero =>
      simp only [bbmRunFrom, ofList, List.contains_iff_mem] at hp
      exact h.1 p hp
    | succ j =>
      simp only [bbmRunFrom] at hp
      rw [← ofList_stepPts] at hp
      exact ih (!ph) (stepPts ph pts) h.2 j (Nat.lt_of_succ_lt_succ hj) p hp

/-! ### All 12 Atomic Micro-Gadgets (6-step Reflections, 6-step Passes, 8-step Collision) -/

/-- Points of a rectangular mirror `[x, x + w) × [y, y + h)` as a list. -/
@[expose] def mirrorPts (m : Mirror) : List (ℤ × ℤ) :=
  (List.range m.w).flatMap fun (i : ℕ) =>
    (List.range m.h).map fun (j : ℕ) => (m.x + (i : ℤ), m.y + (j : ℤ))

theorem ofList_mirrorPts (m : Mirror) : ofList (mirrorPts m) = m.toConfig := by
  funext ⟨px, py⟩
  simp only [ofList, mirrorPts, Mirror.toConfig, List.contains_eq_mem, decide_eq_decide,
    List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, j, hj, rfl, rfl⟩; omega
  · rintro ⟨hx1, hx2, hy1, hy2⟩
    exact ⟨(px - m.x).toNat, by omega, (py - m.y).toNat, by omega, by omega, by omega⟩

theorem ofList_sigCells (s : Sig) : ofList s.cells = s.toConfig := by
  funext ⟨px, py⟩
  apply Bool.eq_iff_iff.mpr
  simp [ofList, Sig.cells, Sig.toConfig]

theorem ofList_append (a b : List (ℤ × ℤ)) :
    ofList (a ++ b) = bbmUnion (ofList a) (ofList b) := by
  funext p; simp [ofList, bbmUnion]

/-- Specification of all 8 mirror reflections (`SE→NE`, `SE→SW`, `NE→SE`, `NE→NW`, `SW→NW`,
`SW→SE`, `NW→SW`, `NW→NE`): returns `(mirror, outputSig, activeBox)`. -/
@[expose] def reflSpec (s : Sig) (toDir : Dir) : Option (Mirror × Sig × (ℤ × ℤ × ℤ × ℤ)) :=
  match s.dir, toDir with
  | .SE, .NE =>
      some (⟨s.x, s.y + 3, 4, 2⟩, ⟨.NE, s.x + 4, s.y - 1⟩, (s.x, s.x + 5, s.y - 2, s.y + 4))
  | .SE, .SW =>
      some (⟨s.x + 3, s.y, 2, 4⟩, ⟨.SW, s.x - 1, s.y + 4⟩, (s.x - 2, s.x + 4, s.y, s.y + 5))
  | .NE, .SE =>
      some (⟨s.x, s.y - 4, 4, 2⟩, ⟨.SE, s.x + 4, s.y + 1⟩, (s.x, s.x + 5, s.y - 4, s.y + 2))
  | .NE, .NW =>
      some (⟨s.x + 3, s.y - 3, 2, 4⟩, ⟨.NW, s.x - 1, s.y - 4⟩, (s.x - 2, s.x + 4, s.y - 5, s.y))
  | .SW, .NW =>
      some (⟨s.x - 4, s.y + 4, 4, 2⟩, ⟨.NW, s.x - 4, s.y + 1⟩, (s.x - 5, s.x, s.y, s.y + 5))
  | .SW, .SE =>
      some (⟨s.x - 5, s.y + 1, 2, 4⟩, ⟨.SE, s.x - 1, s.y + 4⟩, (s.x - 5, s.x, s.y, s.y + 5))
  | .NW, .SW =>
      some (⟨s.x - 4, s.y - 5, 4, 2⟩, ⟨.SW, s.x - 4, s.y - 1⟩, (s.x - 5, s.x, s.y - 5, s.y))
  | .NW, .NE =>
      some (⟨s.x - 5, s.y - 4, 2, 4⟩, ⟨.NE, s.x - 1, s.y - 4⟩, (s.x - 5, s.x, s.y - 5, s.y))
  | _, _ => none

/-- Base verification of a single micro-gadget at origin via `decide`, then lifted by `bbmShift`. -/
private theorem micro_gadget_shift (a b : ℤ) (t : ℕ) (pts0 pts1 : List (ℤ × ℤ))
    (bb : ℤ × ℤ × ℤ × ℤ)
    (heq : listSetEq (runPts t false pts0) pts1 = true)
    (hbox : checkPtsInBox t false pts0 bb = true) :
    bbmRun t (bbmShift (2 * a) (2 * b) (ofList pts0)) =
      bbmShift (2 * a) (2 * b) (ofList pts1) ∧
    ∀ j < t, ∀ p, bbmRun j (bbmShift (2 * a) (2 * b) (ofList pts0)) p = true →
      inBox (bb.1 + 2 * a, bb.2.1 + 2 * a, bb.2.2.1 + 2 * b, bb.2.2.2 + 2 * b) p := by
  have h0 : bbmRun t (ofList pts0) = ofList pts1 := by
    rw [bbmRun, ← ofList_runPts, ofList_eq_of_listSetEq heq]
  constructor
  · rw [bbmRun_shift_even, h0]
  · intro j hj p hp
    rw [bbmRun_shift_even] at hp
    have hq := checkPtsInBox_sound t false pts0 bb hbox j hj (p.1 - 2 * a, p.2 - 2 * b) hp
    rcases hq with ⟨h1, h2, h3, h4⟩
    exact ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩

private theorem bbmShift_union (dx dy : ℤ) (c₁ c₂ : BBMConfig) :
    bbmShift dx dy (bbmUnion c₁ c₂) = bbmUnion (bbmShift dx dy c₁) (bbmShift dx dy c₂) := rfl

private theorem bbmShift_sig (dx dy : ℤ) (s : Sig) :
    bbmShift dx dy s.toConfig = (Sig.mk s.dir (s.x + dx) (s.y + dy)).toConfig := by
  funext ⟨px, py⟩
  apply Bool.eq_iff_iff.mpr
  cases s with
  | mk d x y =>
    cases d <;> simp [bbmShift, Sig.toConfig, Dir.vel] <;> omega

private theorem bbmShift_mirror (dx dy : ℤ) (m : Mirror) :
    bbmShift dx dy m.toConfig = (Mirror.mk (m.x + dx) (m.y + dy) m.w m.h).toConfig := by
  funext ⟨px, py⟩
  simp only [bbmShift, Mirror.toConfig, decide_eq_decide]
  omega

/-- Helper: single-step free flight lifted from a base signal by an even shift `(2a, 2b)`. -/
private theorem bbmStep_sig_free_aux (ph : Bool) (d : Dir) (x₀ y₀ x y : ℤ)
    (hx : (x - x₀) % 2 = 0) (hy : (y - y₀) % 2 = 0)
    (hbase : listSetEq (stepPts ph (Sig.mk d x₀ y₀).cells) ((Sig.mk d x₀ y₀).fly 1).cells = true) :
    bbmStep ph (Sig.mk d x y).toConfig = ((Sig.mk d x y).fly 1).toConfig := by
  let a := (x - x₀) / 2
  let b := (y - y₀) / 2
  have h0 : bbmStep ph (Sig.mk d x₀ y₀).toConfig = ((Sig.mk d x₀ y₀).fly 1).toConfig := by
    rw [← ofList_sigCells, ← ofList_sigCells, ← ofList_stepPts]
    exact ofList_eq_of_listSetEq hbase
  have h1 := congrArg (bbmShift (2 * a) (2 * b)) h0
  rw [← bbmStep_shift_even a b ph, bbmShift_sig, bbmShift_sig] at h1
  have hxa : x₀ + 2 * a = x := by omega
  have hyb : y₀ + 2 * b = y := by omega
  have hs0 : Sig.mk d (x₀ + 2 * a) (y₀ + 2 * b) = Sig.mk d x y := by rw [hxa, hyb]
  have hsf : Sig.mk d (((Sig.mk d x₀ y₀).fly 1).x + 2 * a) (((Sig.mk d x₀ y₀).fly 1).y + 2 * b) =
      (Sig.mk d x y).fly 1 := by
    cases d <;> simp only [Sig.fly, Dir.vel] <;> congr 1 <;> omega
  dsimp only [Sig.fly] at h1 hsf
  rw [hs0, hsf] at h1
  exact h1

/-- Exact single-step free flight of any valid `D2` signal at phase `ph`. -/
theorem bbmStep_sig_free (ph : Bool) (s : Sig) (hv : s.validAt ph = true) :
    bbmStep ph s.toConfig = (s.fly 1).toConfig := by
  cases s with
  | mk d x y =>
    cases d <;> cases ph <;>
      simp only [Sig.validAt, phaseOff, Bool.and_eq_true, beq_iff_eq] at hv
    · exact bbmStep_sig_free_aux false .SE 0 0 x y (by omega) (by omega) (by decide)
    · exact bbmStep_sig_free_aux true .SE 1 1 x y (by omega) (by omega) (by decide)
    · exact bbmStep_sig_free_aux false .NE 0 1 x y (by omega) (by omega) (by decide)
    · exact bbmStep_sig_free_aux true .NE 1 0 x y (by omega) (by omega) (by decide)
    · exact bbmStep_sig_free_aux false .SW 1 0 x y (by omega) (by omega) (by decide)
    · exact bbmStep_sig_free_aux true .SW 0 1 x y (by omega) (by omega) (by decide)
    · exact bbmStep_sig_free_aux false .NW 1 1 x y (by omega) (by omega) (by decide)
    · exact bbmStep_sig_free_aux true .NW 0 0 x y (by omega) (by omega) (by decide)

/-- Exact multi-step free flight of any valid `D2` signal for arbitrary `t : ℕ`. -/
theorem bbmRunFrom_sig_free (t : ℕ) (ph : Bool) (s : Sig) (hv : s.validAt ph = true) :
    bbmRunFrom t ph s.toConfig = (s.fly t).toConfig := by
  induction t generalizing ph s with
  | zero => simp [bbmRunFrom, Sig.fly_zero]
  | succ t ih =>
    rw [bbmRunFrom, bbmStep_sig_free ph s hv, ih (!ph) (s.fly 1) (Sig.validAt_step ph s hv),
      Sig.fly_add, Nat.add_comm 1 t]

theorem bbmRun_sig_free (t : ℕ) (s : Sig) (hv : s.valid = true) :
    bbmRun t s.toConfig = (s.fly t).toConfig :=
  bbmRunFrom_sig_free t false s hv

private theorem refl_base_SENE :
    listSetEq (runPts 6 false ((Sig.mk .SE 0 0).cells ++ mirrorPts ⟨0, 3, 4, 2⟩))
      ((Sig.mk .NE 4 (-1)).cells ++ mirrorPts ⟨0, 3, 4, 2⟩) = true ∧
    checkPtsInBox 6 false ((Sig.mk .SE 0 0).cells ++ mirrorPts ⟨0, 3, 4, 2⟩) (0, 5, -2, 4) = true :=
  by decide

private theorem refl_base_SESW :
    listSetEq (runPts 6 false ((Sig.mk .SE 0 0).cells ++ mirrorPts ⟨3, 0, 2, 4⟩))
      ((Sig.mk .SW (-1) 4).cells ++ mirrorPts ⟨3, 0, 2, 4⟩) = true ∧
    checkPtsInBox 6 false ((Sig.mk .SE 0 0).cells ++ mirrorPts ⟨3, 0, 2, 4⟩)
      (-2, 4, 0, 5) = true := by decide

private theorem refl_base_NESE :
    listSetEq (runPts 6 false ((Sig.mk .NE 0 1).cells ++ mirrorPts ⟨0, -3, 4, 2⟩))
      ((Sig.mk .SE 4 2).cells ++ mirrorPts ⟨0, -3, 4, 2⟩) = true ∧
    checkPtsInBox 6 false ((Sig.mk .NE 0 1).cells ++ mirrorPts ⟨0, -3, 4, 2⟩)
      (0, 5, -3, 3) = true := by decide

private theorem refl_base_NENW :
    listSetEq (runPts 6 false ((Sig.mk .NE 0 1).cells ++ mirrorPts ⟨3, -2, 2, 4⟩))
      ((Sig.mk .NW (-1) (-3)).cells ++ mirrorPts ⟨3, -2, 2, 4⟩) = true ∧
    checkPtsInBox 6 false ((Sig.mk .NE 0 1).cells ++ mirrorPts ⟨3, -2, 2, 4⟩)
      (-2, 4, -4, 1) = true := by decide

private theorem refl_base_SWNW :
    listSetEq (runPts 6 false ((Sig.mk .SW 1 0).cells ++ mirrorPts ⟨-3, 4, 4, 2⟩))
      ((Sig.mk .NW (-3) 1).cells ++ mirrorPts ⟨-3, 4, 4, 2⟩) = true ∧
    checkPtsInBox 6 false ((Sig.mk .SW 1 0).cells ++ mirrorPts ⟨-3, 4, 4, 2⟩)
      (-4, 1, 0, 5) = true := by decide

private theorem refl_base_SWSE :
    listSetEq (runPts 6 false ((Sig.mk .SW 1 0).cells ++ mirrorPts ⟨-4, 1, 2, 4⟩))
      ((Sig.mk .SE 0 4).cells ++ mirrorPts ⟨-4, 1, 2, 4⟩) = true ∧
    checkPtsInBox 6 false ((Sig.mk .SW 1 0).cells ++ mirrorPts ⟨-4, 1, 2, 4⟩)
      (-4, 1, 0, 5) = true := by decide

private theorem refl_base_NWSW :
    listSetEq (runPts 6 false ((Sig.mk .NW 1 1).cells ++ mirrorPts ⟨-3, -4, 4, 2⟩))
      ((Sig.mk .SW (-3) 0).cells ++ mirrorPts ⟨-3, -4, 4, 2⟩) = true ∧
    checkPtsInBox 6 false ((Sig.mk .NW 1 1).cells ++ mirrorPts ⟨-3, -4, 4, 2⟩)
      (-4, 1, -4, 1) = true := by decide

private theorem refl_base_NWNE :
    listSetEq (runPts 6 false ((Sig.mk .NW 1 1).cells ++ mirrorPts ⟨-4, -3, 2, 4⟩))
      ((Sig.mk .NE 0 (-3)).cells ++ mirrorPts ⟨-4, -3, 2, 4⟩) = true ∧
    checkPtsInBox 6 false ((Sig.mk .NW 1 1).cells ++ mirrorPts ⟨-4, -3, 2, 4⟩)
      (-4, 1, -4, 1) = true := by decide

/-- Soundness of all 8 mirror reflection micro-gadgets at ANY valid parity-aligned position. -/
theorem reflSpec_sound (s : Sig) (toDir : Dir) (m : Mirror) (s' : Sig) (bb : ℤ × ℤ × ℤ × ℤ)
    (hv : s.valid = true) (hspec : reflSpec s toDir = some (m, s', bb)) :
    bbmRun 6 (bbmUnion s.toConfig m.toConfig) = bbmUnion s'.toConfig m.toConfig ∧
    s'.valid = true ∧
    ∀ j < 6, ∀ p, bbmRun j (bbmUnion s.toConfig m.toConfig) p = true → inBox bb p := by
  cases s with
  | mk d x y =>
    cases d <;> cases toDir <;>
      simp only [reflSpec, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hspec
    · rcases hspec with ⟨rfl, rfl, rfl⟩
      simp only [Sig.valid, Sig.validAt, phaseOff, sub_zero, Bool.and_eq_true, beq_iff_eq] at hv
      rcases hv with ⟨hx, hy⟩
      let a := x / 2; let b := y / 2
      have hmg := micro_gadget_shift a b 6 _ _ _ refl_base_SENE.1 refl_base_SENE.2
      simp only [ofList_append, ofList_sigCells, ofList_mirrorPts, bbmShift_union,
        bbmShift_sig, bbmShift_mirror] at hmg
      have h1 : (0 : ℤ) + 2 * a = x := by omega
      have h2 : (0 : ℤ) + 2 * b = y := by omega
      have h3 : (3 : ℤ) + 2 * b = y + 3 := by omega
      have h4 : (4 : ℤ) + 2 * a = x + 4 := by omega
      have h5 : (-1 : ℤ) + 2 * b = y - 1 := by omega
      have h6 : (5 : ℤ) + 2 * a = x + 5 := by omega
      have h7 : (-2 : ℤ) + 2 * b = y - 2 := by omega
      have h8 : (4 : ℤ) + 2 * b = y + 4 := by omega
      rw [h1, h2, h3, h4, h5, h6, h7, h8] at hmg
      exact ⟨hmg.1, by simp [Sig.valid, Sig.validAt, phaseOff]; omega, hmg.2⟩
    · rcases hspec with ⟨rfl, rfl, rfl⟩
      simp only [Sig.valid, Sig.validAt, phaseOff, sub_zero, Bool.and_eq_true, beq_iff_eq] at hv
      rcases hv with ⟨hx, hy⟩
      let a := x / 2; let b := y / 2
      have hmg := micro_gadget_shift a b 6 _ _ _ refl_base_SESW.1 refl_base_SESW.2
      simp only [ofList_append, ofList_sigCells, ofList_mirrorPts, bbmShift_union,
        bbmShift_sig, bbmShift_mirror] at hmg
      have h1 : (0 : ℤ) + 2 * a = x := by omega
      have h2 : (0 : ℤ) + 2 * b = y := by omega
      have h3 : (3 : ℤ) + 2 * a = x + 3 := by omega
      have h4 : (-1 : ℤ) + 2 * a = x - 1 := by omega
      have h5 : (4 : ℤ) + 2 * b = y + 4 := by omega
      have h6 : (-2 : ℤ) + 2 * a = x - 2 := by omega
      have h7 : (4 : ℤ) + 2 * a = x + 4 := by omega
      have h8 : (5 : ℤ) + 2 * b = y + 5 := by omega
      rw [h1, h2, h3, h4, h5, h6, h7, h8] at hmg
      exact ⟨hmg.1, by simp [Sig.valid, Sig.validAt, phaseOff]; omega, hmg.2⟩
    · rcases hspec with ⟨rfl, rfl, rfl⟩
      simp only [Sig.valid, Sig.validAt, phaseOff, sub_zero, Bool.and_eq_true, beq_iff_eq] at hv
      rcases hv with ⟨hx, hy⟩
      let a := x / 2; let b := (y - 1) / 2
      have hmg := micro_gadget_shift a b 6 _ _ _ refl_base_NESE.1 refl_base_NESE.2
      simp only [ofList_append, ofList_sigCells, ofList_mirrorPts, bbmShift_union,
        bbmShift_sig, bbmShift_mirror] at hmg
      have h1 : (0 : ℤ) + 2 * a = x := by omega
      have h2 : (1 : ℤ) + 2 * b = y := by omega
      have h3 : (-3 : ℤ) + 2 * b = y - 4 := by omega
      have h4 : (4 : ℤ) + 2 * a = x + 4 := by omega
      have h5 : (2 : ℤ) + 2 * b = y + 1 := by omega
      have h6 : (5 : ℤ) + 2 * a = x + 5 := by omega
      have h7 : (3 : ℤ) + 2 * b = y + 2 := by omega
      rw [h1, h2, h3, h4, h5, h6, h7] at hmg
      exact ⟨hmg.1, by simp [Sig.valid, Sig.validAt, phaseOff]; omega, hmg.2⟩
    · rcases hspec with ⟨rfl, rfl, rfl⟩
      simp only [Sig.valid, Sig.validAt, phaseOff, sub_zero, Bool.and_eq_true, beq_iff_eq] at hv
      rcases hv with ⟨hx, hy⟩
      let a := x / 2; let b := (y - 1) / 2
      have hmg := micro_gadget_shift a b 6 _ _ _ refl_base_NENW.1 refl_base_NENW.2
      simp only [ofList_append, ofList_sigCells, ofList_mirrorPts, bbmShift_union,
        bbmShift_sig, bbmShift_mirror] at hmg
      have h1 : (0 : ℤ) + 2 * a = x := by omega
      have h2 : (1 : ℤ) + 2 * b = y := by omega
      have h3 : (3 : ℤ) + 2 * a = x + 3 := by omega
      have h4 : (-2 : ℤ) + 2 * b = y - 3 := by omega
      have h5 : (-1 : ℤ) + 2 * a = x - 1 := by omega
      have h6 : (-3 : ℤ) + 2 * b = y - 4 := by omega
      have h7 : (-2 : ℤ) + 2 * a = x - 2 := by omega
      have h8 : (4 : ℤ) + 2 * a = x + 4 := by omega
      have h9 : (-4 : ℤ) + 2 * b = y - 5 := by omega
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9] at hmg
      exact ⟨hmg.1, by simp [Sig.valid, Sig.validAt, phaseOff]; omega, hmg.2⟩
    · rcases hspec with ⟨rfl, rfl, rfl⟩
      simp only [Sig.valid, Sig.validAt, phaseOff, sub_zero, Bool.and_eq_true, beq_iff_eq] at hv
      rcases hv with ⟨hx, hy⟩
      let a := (x - 1) / 2; let b := y / 2
      have hmg := micro_gadget_shift a b 6 _ _ _ refl_base_SWSE.1 refl_base_SWSE.2
      simp only [ofList_append, ofList_sigCells, ofList_mirrorPts, bbmShift_union,
        bbmShift_sig, bbmShift_mirror] at hmg
      have h1 : (1 : ℤ) + 2 * a = x := by omega
      have h2 : (0 : ℤ) + 2 * b = y := by omega
      have h3 : (-4 : ℤ) + 2 * a = x - 5 := by omega
      have h4 : (1 : ℤ) + 2 * b = y + 1 := by omega
      have h5 : (0 : ℤ) + 2 * a = x - 1 := by omega
      have h6 : (4 : ℤ) + 2 * b = y + 4 := by omega
      have h7 : (5 : ℤ) + 2 * b = y + 5 := by omega
      rw [h1, h2, h3, h4, h5, h6, h7] at hmg
      exact ⟨hmg.1, by simp [Sig.valid, Sig.validAt, phaseOff]; omega, hmg.2⟩
    · rcases hspec with ⟨rfl, rfl, rfl⟩
      simp only [Sig.valid, Sig.validAt, phaseOff, sub_zero, Bool.and_eq_true, beq_iff_eq] at hv
      rcases hv with ⟨hx, hy⟩
      let a := (x - 1) / 2; let b := y / 2
      have hmg := micro_gadget_shift a b 6 _ _ _ refl_base_SWNW.1 refl_base_SWNW.2
      simp only [ofList_append, ofList_sigCells, ofList_mirrorPts, bbmShift_union,
        bbmShift_sig, bbmShift_mirror] at hmg
      have h1 : (1 : ℤ) + 2 * a = x := by omega
      have h2 : (0 : ℤ) + 2 * b = y := by omega
      have h3 : (-3 : ℤ) + 2 * a = x - 4 := by omega
      have h4 : (4 : ℤ) + 2 * b = y + 4 := by omega
      have h5 : (1 : ℤ) + 2 * b = y + 1 := by omega
      have h6 : (-4 : ℤ) + 2 * a = x - 5 := by omega
      have h7 : (5 : ℤ) + 2 * b = y + 5 := by omega
      rw [h1, h2, h3, h4, h5, h6, h7] at hmg
      exact ⟨hmg.1, by simp [Sig.valid, Sig.validAt, phaseOff]; omega, hmg.2⟩
    · rcases hspec with ⟨rfl, rfl, rfl⟩
      simp only [Sig.valid, Sig.validAt, phaseOff, sub_zero, Bool.and_eq_true, beq_iff_eq] at hv
      rcases hv with ⟨hx, hy⟩
      let a := (x - 1) / 2; let b := (y - 1) / 2
      have hmg := micro_gadget_shift a b 6 _ _ _ refl_base_NWNE.1 refl_base_NWNE.2
      simp only [ofList_append, ofList_sigCells, ofList_mirrorPts, bbmShift_union,
        bbmShift_sig, bbmShift_mirror] at hmg
      have h1 : (1 : ℤ) + 2 * a = x := by omega
      have h2 : (1 : ℤ) + 2 * b = y := by omega
      have h3 : (-4 : ℤ) + 2 * a = x - 5 := by omega
      have h4 : (-3 : ℤ) + 2 * b = y - 4 := by omega
      have h5 : (0 : ℤ) + 2 * a = x - 1 := by omega
      have h6 : (-4 : ℤ) + 2 * b = y - 5 := by omega
      rw [h1, h2, h3, h4, h5, h6] at hmg
      exact ⟨hmg.1, by simp [Sig.valid, Sig.validAt, phaseOff]; omega, hmg.2⟩
    · rcases hspec with ⟨rfl, rfl, rfl⟩
      simp only [Sig.valid, Sig.validAt, phaseOff, sub_zero, Bool.and_eq_true, beq_iff_eq] at hv
      rcases hv with ⟨hx, hy⟩
      let a := (x - 1) / 2; let b := (y - 1) / 2
      have hmg := micro_gadget_shift a b 6 _ _ _ refl_base_NWSW.1 refl_base_NWSW.2
      simp only [ofList_append, ofList_sigCells, ofList_mirrorPts, bbmShift_union,
        bbmShift_sig, bbmShift_mirror] at hmg
      have h1 : (1 : ℤ) + 2 * a = x := by omega
      have h2 : (1 : ℤ) + 2 * b = y := by omega
      have h3 : (-3 : ℤ) + 2 * a = x - 4 := by omega
      have h4 : (-4 : ℤ) + 2 * b = y - 5 := by omega
      have h5 : (0 : ℤ) + 2 * b = y - 1 := by omega
      have h6 : (-4 : ℤ) + 2 * a = x - 5 := by omega
      rw [h1, h2, h3, h4, h5, h6] at hmg
      exact ⟨hmg.1, by simp [Sig.valid, Sig.validAt, phaseOff]; omega, hmg.2⟩

/-- Four close-pass micro-gadgets (signal passes untouched past an adjacent mirror in 6 steps). -/
inductive PassKind where
  | hSE | hNE | vSE | hNE2
  deriving DecidableEq, Repr

/-- Specification of a 6-step mirror-bypass interaction returning `(mirror, nextSig, bbox)`. -/
@[expose] def passSpec (k : PassKind) (s : Sig) : Option (Mirror × Sig × (ℤ × ℤ × ℤ × ℤ)) :=
  match k, s.dir with
  | .hSE, .SE => some (⟨s.x - 2, s.y + 3, 4, 2⟩, s.fly 6, (s.x - 2, s.x + 7, s.y, s.y + 7))
  | .hNE, .NE => some (⟨s.x - 2, s.y - 4, 4, 2⟩, s.fly 6, (s.x - 2, s.x + 7, s.y - 7, s.y))
  | .vSE, .SE => some (⟨s.x, s.y + 3, 2, 4⟩,     s.fly 6, (s.x, s.x + 7, s.y, s.y + 7))
  | .hNE2, .NE => some (⟨s.x + 4, s.y - 2, 4, 2⟩, s.fly 6, (s.x, s.x + 7, s.y - 7, s.y))
  | _, _ => none

private theorem pass_base_hSE :
    listSetEq (runPts 6 false ((Sig.mk .SE 2 0).cells ++ mirrorPts ⟨0, 3, 4, 2⟩))
      ((Sig.mk .SE 8 6).cells ++ mirrorPts ⟨0, 3, 4, 2⟩) = true ∧
    checkPtsInBox 6 false ((Sig.mk .SE 2 0).cells ++ mirrorPts ⟨0, 3, 4, 2⟩) (0, 9, 0, 7) = true :=
  by decide

private theorem pass_base_hNE :
    listSetEq (runPts 6 false ((Sig.mk .NE 2 1).cells ++ mirrorPts ⟨0, -3, 4, 2⟩))
      ((Sig.mk .NE 8 (-5)).cells ++ mirrorPts ⟨0, -3, 4, 2⟩) = true ∧
    checkPtsInBox 6 false ((Sig.mk .NE 2 1).cells ++ mirrorPts ⟨0, -3, 4, 2⟩)
      (0, 9, -6, 1) = true := by decide

private theorem pass_base_vSE :
    listSetEq (runPts 6 false ((Sig.mk .SE 0 0).cells ++ mirrorPts ⟨0, 3, 2, 4⟩))
      ((Sig.mk .SE 6 6).cells ++ mirrorPts ⟨0, 3, 2, 4⟩) = true ∧
    checkPtsInBox 6 false ((Sig.mk .SE 0 0).cells ++ mirrorPts ⟨0, 3, 2, 4⟩) (0, 7, 0, 7) = true :=
  by decide

private theorem pass_base_hNE2 :
    listSetEq (runPts 6 false ((Sig.mk .NE 0 1).cells ++ mirrorPts ⟨4, -1, 4, 2⟩))
      ((Sig.mk .NE 6 (-5)).cells ++ mirrorPts ⟨4, -1, 4, 2⟩) = true ∧
    checkPtsInBox 6 false ((Sig.mk .NE 0 1).cells ++ mirrorPts ⟨4, -1, 4, 2⟩)
      (0, 7, -6, 1) = true := by decide

/-- Soundness of the 4 close-pass micro-gadgets. -/
theorem passSpec_sound (k : PassKind) (s : Sig) (m : Mirror) (s' : Sig) (bb : ℤ × ℤ × ℤ × ℤ)
    (hv : s.valid = true) (hspec : passSpec k s = some (m, s', bb)) :
    bbmRun 6 (bbmUnion s.toConfig m.toConfig) = bbmUnion s'.toConfig m.toConfig ∧
    s'.valid = true ∧
    ∀ j < 6, ∀ p, bbmRun j (bbmUnion s.toConfig m.toConfig) p = true → inBox bb p := by
  cases s with
  | mk d x y =>
    cases k <;> cases d <;>
      simp only [passSpec, Sig.fly, Dir.vel, Option.some.injEq, Prod.mk.injEq,
        reduceCtorEq] at hspec
    · rcases hspec with ⟨rfl, rfl, rfl⟩
      simp only [Sig.valid, Sig.validAt, phaseOff, sub_zero, Bool.and_eq_true, beq_iff_eq] at hv
      rcases hv with ⟨hx, hy⟩
      let a := (x - 2) / 2; let b := y / 2
      have hmg := micro_gadget_shift a b 6 _ _ _ pass_base_hSE.1 pass_base_hSE.2
      simp only [ofList_append, ofList_sigCells, ofList_mirrorPts, bbmShift_union,
        bbmShift_sig, bbmShift_mirror] at hmg
      have h1 : (2 : ℤ) + 2 * a = x := by omega
      have h2 : (0 : ℤ) + 2 * b = y := by omega
      have h3 : (0 : ℤ) + 2 * a = x - 2 := by omega
      have h4 : (3 : ℤ) + 2 * b = y + 3 := by omega
      have h5 : (8 : ℤ) + 2 * a = x + 1 * (6 : ℕ) := by omega
      have h6 : (6 : ℤ) + 2 * b = y + 1 * (6 : ℕ) := by omega
      have h7 : (9 : ℤ) + 2 * a = x + 7 := by omega
      have h8 : (7 : ℤ) + 2 * b = y + 7 := by omega
      rw [h1, h2, h3, h4, h5, h6, h7, h8] at hmg
      exact ⟨hmg.1, by simp [Sig.valid, Sig.validAt, phaseOff]; omega, hmg.2⟩
    · rcases hspec with ⟨rfl, rfl, rfl⟩
      simp only [Sig.valid, Sig.validAt, phaseOff, sub_zero, Bool.and_eq_true, beq_iff_eq] at hv
      rcases hv with ⟨hx, hy⟩
      let a := (x - 2) / 2; let b := (y - 1) / 2
      have hmg := micro_gadget_shift a b 6 _ _ _ pass_base_hNE.1 pass_base_hNE.2
      simp only [ofList_append, ofList_sigCells, ofList_mirrorPts, bbmShift_union,
        bbmShift_sig, bbmShift_mirror] at hmg
      have h1 : (2 : ℤ) + 2 * a = x := by omega
      have h2 : (1 : ℤ) + 2 * b = y := by omega
      have h3 : (0 : ℤ) + 2 * a = x - 2 := by omega
      have h4 : (-3 : ℤ) + 2 * b = y - 4 := by omega
      have h5 : (8 : ℤ) + 2 * a = x + 1 * (6 : ℕ) := by omega
      have h6 : (-5 : ℤ) + 2 * b = y + -1 * (6 : ℕ) := by omega
      have h7 : (9 : ℤ) + 2 * a = x + 7 := by omega
      have h8 : (-6 : ℤ) + 2 * b = y - 7 := by omega
      rw [h1, h2, h3, h4, h5, h6, h7, h8] at hmg
      exact ⟨hmg.1, by simp [Sig.valid, Sig.validAt, phaseOff]; omega, hmg.2⟩
    · rcases hspec with ⟨rfl, rfl, rfl⟩
      simp only [Sig.valid, Sig.validAt, phaseOff, sub_zero, Bool.and_eq_true, beq_iff_eq] at hv
      rcases hv with ⟨hx, hy⟩
      let a := x / 2; let b := y / 2
      have hmg := micro_gadget_shift a b 6 _ _ _ pass_base_vSE.1 pass_base_vSE.2
      simp only [ofList_append, ofList_sigCells, ofList_mirrorPts, bbmShift_union,
        bbmShift_sig, bbmShift_mirror] at hmg
      have h1 : (0 : ℤ) + 2 * a = x := by omega
      have h2 : (0 : ℤ) + 2 * b = y := by omega
      have h3 : (3 : ℤ) + 2 * b = y + 3 := by omega
      have h4 : (6 : ℤ) + 2 * a = x + 1 * (6 : ℕ) := by omega
      have h5 : (6 : ℤ) + 2 * b = y + 1 * (6 : ℕ) := by omega
      have h6 : (7 : ℤ) + 2 * a = x + 7 := by omega
      have h7 : (7 : ℤ) + 2 * b = y + 7 := by omega
      rw [h1, h2, h3, h4, h5, h6, h7] at hmg
      exact ⟨hmg.1, by simp [Sig.valid, Sig.validAt, phaseOff]; omega, hmg.2⟩
    · rcases hspec with ⟨rfl, rfl, rfl⟩
      simp only [Sig.valid, Sig.validAt, phaseOff, sub_zero, Bool.and_eq_true, beq_iff_eq] at hv
      rcases hv with ⟨hx, hy⟩
      let a := x / 2; let b := (y - 1) / 2
      have hmg := micro_gadget_shift a b 6 _ _ _ pass_base_hNE2.1 pass_base_hNE2.2
      simp only [ofList_append, ofList_sigCells, ofList_mirrorPts, bbmShift_union,
        bbmShift_sig, bbmShift_mirror] at hmg
      have h1 : (0 : ℤ) + 2 * a = x := by omega
      have h2 : (1 : ℤ) + 2 * b = y := by omega
      have h3 : (4 : ℤ) + 2 * a = x + 4 := by omega
      have h4 : (-1 : ℤ) + 2 * b = y - 2 := by omega
      have h5 : (6 : ℤ) + 2 * a = x + 1 * (6 : ℕ) := by omega
      have h6 : (-5 : ℤ) + 2 * b = y + -1 * (6 : ℕ) := by omega
      have h7 : (7 : ℤ) + 2 * a = x + 7 := by omega
      have h8 : (-6 : ℤ) + 2 * b = y - 7 := by omega
      rw [h1, h2, h3, h4, h5, h6, h7, h8] at hmg
      exact ⟨hmg.1, by simp [Sig.valid, Sig.validAt, phaseOff]; omega, hmg.2⟩

/-- Soundness of the `90°` `SE + NE` collision micro-gadget (8 steps, both shifted `(-2, 0)`). -/
theorem collSENE_sound (x y : ℤ) (hx : x % 2 = 0) (hy : y % 2 = 0) :
    bbmRun 8 (bbmUnion (Sig.mk .SE x y).toConfig (Sig.mk .NE x (y + 9)).toConfig) =
      bbmUnion (Sig.mk .SE (x + 6) (y + 8)).toConfig (Sig.mk .NE (x + 6) (y + 1)).toConfig ∧
    ∀ j < 8, ∀ p,
      bbmRun j (bbmUnion (Sig.mk .SE x y).toConfig (Sig.mk .NE x (y + 9)).toConfig) p = true →
      inBox (x, x + 8, y - 1, y + 10) p := by
  let a := x / 2; let b := y / 2
  have hmg := micro_gadget_shift a b 8
    ((Sig.mk .SE 0 0).cells ++ (Sig.mk .NE 0 9).cells)
    ((Sig.mk .SE 6 8).cells ++ (Sig.mk .NE 6 1).cells)
    (0, 8, -1, 10) (by decide) (by decide)
  simp only [ofList_append, ofList_sigCells, bbmShift_union, bbmShift_sig] at hmg
  rw [show (0 : ℤ) + 2 * a = x by omega, show (0 : ℤ) + 2 * b = y by omega,
    show (9 : ℤ) + 2 * b = y + 9 by omega, show (6 : ℤ) + 2 * a = x + 6 by omega,
    show (8 : ℤ) + 2 * b = y + 8 by omega, show (1 : ℤ) + 2 * b = y + 1 by omega,
    show (8 : ℤ) + 2 * a = x + 8 by omega, show (-1 : ℤ) + 2 * b = y - 1 by omega,
    show (10 : ℤ) + 2 * b = y + 10 by omega] at hmg
  exact hmg

theorem bbmBlock_ffff : bbmBlock false false false false = (false, false, false, false) := rfl
theorem bbmUnion_def (c₁ c₂ : BBMConfig) (p : ℤ × ℤ) : bbmUnion c₁ c₂ p = (c₁ p || c₂ p) := rfl
theorem phaseOff_false : phaseOff false = 0 := rfl
theorem phaseOff_true : phaseOff true = 1 := rfl
theorem blkOrigin_def (ph : Bool) (p : ℤ × ℤ) :
    blkOrigin ph p = (2 * ((p.1 - phaseOff ph) / 2) + phaseOff ph,
      2 * ((p.2 - phaseOff ph) / 2) + phaseOff ph) := rfl
theorem pickCorner_def (q : Bool × Bool × Bool × Bool) (dx dy : ℤ) :
    pickCorner q dx dy =
      if dx == 0 then if dy == 0 then q.1 else q.2.2.1
      else if dy == 0 then q.2.1 else q.2.2.2 := rfl
theorem bbmStep_def (ph : Bool) (c : BBMConfig) (p : ℤ × ℤ) :
    bbmStep ph c p =
      let o := blkOrigin ph p
      let q := bbmBlock (c (o.1, o.2)) (c (o.1 + 1, o.2))
        (c (o.1, o.2 + 1)) (c (o.1 + 1, o.2 + 1))
      pickCorner q (p.1 - o.1) (p.2 - o.2) := rfl
theorem bbmRunFrom_zero (ph : Bool) (c : BBMConfig) : bbmRunFrom 0 ph c = c := rfl
theorem bbmRunFrom_succ (n : ℕ) (ph : Bool) (c : BBMConfig) :
    bbmRunFrom (n + 1) ph c = bbmRunFrom n (!ph) (bbmStep ph c) := rfl
theorem bbmRun_def (t : ℕ) (c : BBMConfig) : bbmRun t c = bbmRunFrom t false c := rfl
theorem bbmShift_def (dx dy : ℤ) (c : BBMConfig) (p : ℤ × ℤ) :
    bbmShift dx dy c p = c (p.1 - dx, p.2 - dy) := rfl
theorem wrapMod_val (N : ℕ) (hN : 0 < N) (z : ℤ) :
    (wrapMod N hN z).val = (z % (2 * N : ℤ)).toNat := rfl
theorem bbmGridStep_cell {W H : ℕ} (hW : 0 < W) (hH : 0 < H) (ph : Bool) (g : BBMGrid W H)
    (x : Fin (2 * W)) (y : Fin (2 * H)) :
    (bbmGridStep hW hH ph g).cell x y =
      let o := blkOrigin ph (x.val, y.val)
      let get (a b : ℤ) : Bool := g.cell (wrapMod W hW a) (wrapMod H hH b)
      let q := bbmBlock (get o.1 o.2) (get (o.1 + 1) o.2)
        (get o.1 (o.2 + 1)) (get (o.1 + 1) (o.2 + 1))
      pickCorner q ((x.val : ℤ) - o.1) ((y.val : ℤ) - o.2) := rfl
theorem bbmGridRunFrom_zero {W H : ℕ} (hW : 0 < W) (hH : 0 < H) (ph : Bool) (g : BBMGrid W H) :
    bbmGridRunFrom hW hH 0 ph g = g := rfl
theorem bbmGridRunFrom_succ {W H : ℕ} (hW : 0 < W) (hH : 0 < H) (n : ℕ) (ph : Bool)
    (g : BBMGrid W H) :
    bbmGridRunFrom hW hH (n + 1) ph g =
      bbmGridRunFrom hW hH n (!ph) (bbmGridStep hW hH ph g) := rfl
theorem restrictGrid_cell (W H : ℕ) (c : BBMConfig) (x : Fin (2 * W)) (y : Fin (2 * H)) :
    (restrictGrid W H c).cell x y = c (x.val, y.val) := rfl
theorem Dir.vel_def (d : Dir) :
    d.vel = match d with | .SE => (1, 1) | .NE => (1, -1) | .SW => (-1, 1) | .NW => (-1, -1) := by
  cases d <;> rfl
theorem Sig.fly_def (s : Sig) (t : ℕ) :
    s.fly t = ⟨s.dir, s.x + s.dir.vel.1 * t, s.y + s.dir.vel.2 * t⟩ := rfl
theorem Sig.toConfig_def (s : Sig) (p : ℤ × ℤ) :
    s.toConfig p = ((p == (s.x, s.y)) || (p == (s.x + 2 * s.dir.vel.1, s.y + 2 * s.dir.vel.2))) :=
  rfl
theorem Sig.validAt_def (ph : Bool) (s : Sig) :
    s.validAt ph =
      let d := phaseOff ph
      match s.dir with
      | .SE => ((s.x - d) % 2 == 0) && ((s.y - d) % 2 == 0)
      | .NE => ((s.x - d) % 2 == 0) && ((s.y - d) % 2 == 1)
      | .SW => ((s.x - d) % 2 == 1) && ((s.y - d) % 2 == 0)
      | .NW => ((s.x - d) % 2 == 1) && ((s.y - d) % 2 == 1) := rfl
theorem Sig.valid_def (s : Sig) : s.valid = s.validAt false := rfl
theorem sigSE_uv_def (u v : ℤ) : sigSE_uv u v = ⟨.SE, (u - v) / 2, (u + v) / 2⟩ := rfl
theorem Mirror.valid_def (m : Mirror) :
    m.valid = (((m.x + m.y) % 2 == 1) && (m.w % 2 == 0) && (m.h % 2 == 0) &&
      (0 < m.w) && (0 < m.h)) := rfl
theorem Mirror.toConfig_def (m : Mirror) (p : ℤ × ℤ) :
    m.toConfig p = decide (m.x ≤ p.1 ∧ p.1 < m.x + m.w ∧ m.y ≤ p.2 ∧ p.2 < m.y + m.h) := rfl
theorem Mirror.bbox_def (m : Mirror) : m.bbox = (m.x, m.x + m.w - 1, m.y, m.y + m.h - 1) := rfl
theorem mirrorsConfig_nil (p : ℤ × ℤ) : mirrorsConfig [] p = false := rfl
theorem mirrorsConfig_cons (m : Mirror) (ms : List Mirror) :
    mirrorsConfig (m :: ms) = bbmUnion m.toConfig (mirrorsConfig ms) := rfl
theorem boxSep_def (b₁ b₂ : ℤ × ℤ × ℤ × ℤ) :
    boxSep b₁ b₂ = ((b₁.2.1 + 2 ≤ b₂.1) || (b₂.2.1 + 2 ≤ b₁.1) ||
      (b₁.2.2.2 + 2 ≤ b₂.2.2.1) || (b₂.2.2.2 + 2 ≤ b₁.2.2.1)) := rfl
theorem checkMirrors_nil : checkMirrors [] = true := rfl
theorem checkMirrors_cons (m : Mirror) (ms : List Mirror) :
    checkMirrors (m :: ms) = (m.valid && ms.all (fun m' => boxSep m.bbox m'.bbox) &&
      checkMirrors ms) := rfl
theorem reflSpec_SE_SW (x y : ℤ) : reflSpec ⟨.SE, x, y⟩ .SW =
    some (⟨x + 3, y, 2, 4⟩, ⟨.SW, x - 1, y + 4⟩, (x - 2, x + 4, y, y + 5)) := rfl
theorem reflSpec_SW_NW (x y : ℤ) : reflSpec ⟨.SW, x, y⟩ .NW =
    some (⟨x - 4, y + 4, 4, 2⟩, ⟨.NW, x - 4, y + 1⟩, (x - 5, x, y, y + 5)) := rfl
theorem reflSpec_NW_NE (x y : ℤ) : reflSpec ⟨.NW, x, y⟩ .NE =
    some (⟨x - 5, y - 4, 2, 4⟩, ⟨.NE, x - 1, y - 4⟩, (x - 5, x, y - 5, y)) := rfl
theorem reflSpec_NE_SE (x y : ℤ) : reflSpec ⟨.NE, x, y⟩ .SE =
    some (⟨x, y - 4, 4, 2⟩, ⟨.SE, x + 4, y + 1⟩, (x, x + 5, y - 4, y + 2)) := rfl

end Papers.arxiv_2112_11607
