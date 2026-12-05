module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriele Fici and Jeffrey Shallit,
"Properties of a Class of Toeplitz Words", arXiv:2112.12125 (v1),
https://arxiv.org/abs/2112.12125.
Original paper copyright (c) 2021 Gabriele Fici and Jeffrey Shallit, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Computability.AutomaticSequence.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Data.Nat.Digits.Defs
public import Papers.arxiv_2112_12125.FactorPersistence

import Mathlib.Order.Interval.Finset.Nat

/-!
# Mod-3 Synchronization and Orders of Squares in Stewart Words (Section 9)

This module formalizes the fundamental modulo-$3$ synchronization primitives, hole-projection
lemmas, and Section 9 (Orders of squares, Figure 4 `squareorder.pdf`) of Gabriele Fici and
Jeffrey Shallit, *Properties of a Class of Toeplitz Words* (`arXiv:2112.12125v1`,
`fici-arxiv.tex`, lines 577–617):

1. **Mod-$3$ synchronization and hole-projection primitives**:
   distinct non-hole residues modulo $3$ carry distinct boolean symbols in `stewartGet (g :: t)`;
   no length-$3$ monochromatic run occurs in `stewartGet (g :: t)`; matching length-$3$ slices or
   matching order-$1$ squares synchronize modulo $3$; hole-projection helpers `holeOffset` and
   `holeStart` pull back synchronized patterns to `stewartGet t`; and every triple of Stewart
   patterns yields an explicit boolean square of order $1$ inside `[1, 24]`.
2. **Orders of squares (Section 9, Figure 4 `squareorder.pdf`)**:
   the $3$-state DFA `squareOrderDFA` recognizing least-significant-digit-first base-$3$
   expansions of `IsStewartSquareOrder` ($\{3^i \mid i \ge 0\} \cup \{2 \cdot 3^i \mid i \ge 0\}$,
   both on arbitrary `List (Fin 3)` words and on canonical `TauCeti.paddedDigitsWord 3 e n`),
   the `Walnut` `squareorder` theorem `isStewartSquareOrder_of_square_stewartGet`, the `Walnut`
   `all_squares_exist` theorem `exists_boolean_square_stewartGet_of_isStewartSquareOrder`, and
   the full infinite-word classification
   `exists_square_factor_infiniteStewartWord_iff_isStewartSquareOrder`.
-/

@[expose] public section

namespace Papers.arxiv_2112_12125

private theorem nat_lt_three_pow (n : ℕ) : n < 3 ^ (n + 1) := by
  induction n with | zero => decide | succ _ ih => rw [pow_succ']; omega

/-! ### 1. Fundamental Mod-3 Synchronization and Hole-Projection Primitives -/

/-- Extending a finite pattern sequence `t₁` by `t₂` preserves every boolean entry of
`stewartGet t₁` at indices `m < 3 ^ t₁.length`. -/
theorem stewartGet_append_eq_of_isBoolean {t₁ : List StewartPattern}
    (t₂ : List StewartPattern) {m : ℕ} (hm : m < 3 ^ t₁.length)
    (hbool : (stewartGet t₁ m).isBoolean = true) :
    stewartGet (t₁ ++ t₂) m = stewartGet t₁ m := by
  have hne : m ≠ holeIndex t₁ := (isBoolean_stewartGet_iff hm).mp hbool
  rw [stewartGet_append, Nat.mod_eq_of_lt hm]
  simp only [hne, ↓reduceIte]

/-- Any two positions `a` and `b` lying in distinct non-hole residue classes modulo `3` for `g`
carry distinct symbols in `stewartGet (g :: t)`. -/
theorem stewartGet_cons_ne_of_mod_three_ne {g : StewartPattern} (t : List StewartPattern)
    {a b : ℕ} (hab : a % 3 ≠ b % 3) (ha : a % 3 ≠ (g.holePos : ℕ))
    (hb : b % 3 ≠ (g.holePos : ℕ)) :
    stewartGet (g :: t) a ≠ stewartGet (g :: t) b := by
  rw [stewartGet_cons, stewartGet_cons]
  simp only [ha, hb, ↓reduceIte]
  have hfin : ∀ (x y : Fin 3), x ≠ y → x ≠ g.holePos → y ≠ g.holePos →
      g.patternGet x ≠ g.patternGet y := by
    cases g <;> decide
  exact hfin (Fin.ofNat 3 a) (Fin.ofNat 3 b)
    (fun h ↦ hab (congrArg Fin.val h))
    (fun h ↦ ha (congrArg Fin.val h))
    (fun h ↦ hb (congrArg Fin.val h))

/-- No three consecutive positions in `stewartGet (g :: t)` can carry the same symbol. -/
theorem not_stewartGet_cons_eq_three_adj {g : StewartPattern} {t : List StewartPattern} {i : ℕ}
    (h01 : stewartGet (g :: t) i = stewartGet (g :: t) (i + 1))
    (h12 : stewartGet (g :: t) (i + 1) = stewartGet (g :: t) (i + 2)) :
    False := by
  have hg : (g.holePos : ℕ) < 3 := g.holePos.isLt
  have hcases : (i % 3 ≠ (g.holePos : ℕ) ∧ (i + 1) % 3 ≠ (g.holePos : ℕ)) ∨
      ((i + 1) % 3 ≠ (g.holePos : ℕ) ∧ (i + 2) % 3 ≠ (g.holePos : ℕ)) ∨
      (i % 3 ≠ (g.holePos : ℕ) ∧ (i + 2) % 3 ≠ (g.holePos : ℕ)) := by omega
  rcases hcases with ⟨h0, h1⟩ | ⟨h1, h2⟩ | ⟨h0, h2⟩
  · exact stewartGet_cons_ne_of_mod_three_ne t (by omega) h0 h1 h01
  · exact stewartGet_cons_ne_of_mod_three_ne t (by omega) h1 h2 h12
  · exact stewartGet_cons_ne_of_mod_three_ne t (by omega) h0 h2 (h01.trans h12)

/-- **Mod-$3$ synchronization of length-$3$ factors**: if two length-$3$ slices starting at `i` and
`j` in `stewartGet (g :: t)` agree pointwise, then `i % 3 = j % 3`. -/
theorem mod_three_eq_of_stewartGet_cons_eq_three {g : StewartPattern} {t : List StewartPattern}
    {i j : ℕ} (h : ∀ k < 3, stewartGet (g :: t) (i + k) = stewartGet (g :: t) (j + k)) :
    i % 3 = j % 3 := by
  by_contra hne
  have hg : (g.holePos : ℕ) < 3 := g.holePos.isLt
  have hcases : (i % 3 ≠ (g.holePos : ℕ) ∧ j % 3 ≠ (g.holePos : ℕ)) ∨
      ((i + 1) % 3 ≠ (g.holePos : ℕ) ∧ (j + 1) % 3 ≠ (g.holePos : ℕ)) ∨
      ((i + 2) % 3 ≠ (g.holePos : ℕ) ∧ (j + 2) % 3 ≠ (g.holePos : ℕ)) := by omega
  rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact stewartGet_cons_ne_of_mod_three_ne t hne hi hj (by simpa using h 0 (by decide))
  · exact stewartGet_cons_ne_of_mod_three_ne t (by omega) hi hj (h 1 (by decide))
  · exact stewartGet_cons_ne_of_mod_three_ne t (by omega) hi hj (h 2 (by decide))

/-- **Mod-$3$ synchronization of equal order-$1$ squares**: if `stewartGet (g :: t)` has equal
order-$1$ squares at `i` and `j`, then `i % 3 = j % 3`. -/
theorem mod_three_eq_of_stewartGet_cons_adj_eq {g : StewartPattern} {t : List StewartPattern}
    {i j : ℕ} (hi : stewartGet (g :: t) i = stewartGet (g :: t) (i + 1))
    (hj : stewartGet (g :: t) j = stewartGet (g :: t) (j + 1))
    (hij : stewartGet (g :: t) i = stewartGet (g :: t) j) :
    i % 3 = j % 3 := by
  by_contra hne
  have hg : (g.holePos : ℕ) < 3 := g.holePos.isLt
  have hcases :
      (i % 3 ≠ (g.holePos : ℕ) ∧ (i + 1) % 3 ≠ (g.holePos : ℕ)) ∨
      (j % 3 ≠ (g.holePos : ℕ) ∧ (j + 1) % 3 ≠ (g.holePos : ℕ)) ∨
      (i % 3 ≠ (g.holePos : ℕ) ∧ j % 3 ≠ (g.holePos : ℕ)) ∨
      (i % 3 ≠ (g.holePos : ℕ) ∧ (j + 1) % 3 ≠ (g.holePos : ℕ) ∧ i % 3 ≠ (j + 1) % 3) ∨
      ((i + 1) % 3 ≠ (g.holePos : ℕ) ∧ j % 3 ≠ (g.holePos : ℕ) ∧ (i + 1) % 3 ≠ j % 3) ∨
      ((i + 1) % 3 ≠ (g.holePos : ℕ) ∧ (j + 1) % 3 ≠ (g.holePos : ℕ)) := by omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact stewartGet_cons_ne_of_mod_three_ne t (by omega) h1 h2 hi
  · exact stewartGet_cons_ne_of_mod_three_ne t (by omega) h1 h2 hj
  · exact stewartGet_cons_ne_of_mod_three_ne t hne h1 h2 hij
  · exact stewartGet_cons_ne_of_mod_three_ne t h3 h1 h2 (hij.trans hj)
  · exact stewartGet_cons_ne_of_mod_three_ne t h3 h1 h2 (hi.symm.trans hij)
  · exact stewartGet_cons_ne_of_mod_three_ne t (by omega) h1 h2
      (hi.symm.trans (hij.trans hj))

/-- The minimal offset `r ∈ {0, 1, 2}` such that `(i + r) % 3 = (g.holePos : ℕ)`. -/
def holeOffset (g : StewartPattern) (i : ℕ) : ℕ :=
  (3 + (g.holePos : ℕ) - i % 3) % 3

/-- Definitional unfolding of `holeOffset`. -/
theorem holeOffset_def (g : StewartPattern) (i : ℕ) :
    holeOffset g i = (3 + (g.holePos : ℕ) - i % 3) % 3 := rfl

/-- The quotient index `(i + holeOffset g i) / 3` projecting the first hole position at or after
`i` in `stewartGet (g :: t)` back to `stewartGet t`. -/
def holeStart (g : StewartPattern) (i : ℕ) : ℕ :=
  (i + holeOffset g i) / 3

/-- Definitional unfolding of `holeStart`. -/
theorem holeStart_def (g : StewartPattern) (i : ℕ) :
    holeStart g i = (i + holeOffset g i) / 3 := rfl

/-- Adding `holeOffset g i` to `3 * k'` stays strictly below `3 * M` whenever `k' < M`. -/
theorem holeOffset_add_three_mul_lt {g : StewartPattern} {i k' M : ℕ} (hk' : k' < M) :
    holeOffset g i + 3 * k' < 3 * M := by
  dsimp [holeOffset]; omega

/-- Bounds propagation from `stewartGet (g :: t)` to `stewartGet t` under `holeStart`. -/
theorem holeStart_add_le {g : StewartPattern} {t : List StewartPattern} {i L : ℕ}
    (h : i + 3 * L ≤ 3 ^ (g :: t).length) :
    holeStart g i + L ≤ 3 ^ t.length := by
  simp only [List.length_cons, pow_succ'] at h
  have hg : (g.holePos : ℕ) < 3 := g.holePos.isLt
  dsimp [holeStart, holeOffset]; omega

/-- Hole-projection identity pulling back `stewartGet (g :: t)` along `holeOffset` and
`holeStart` to `stewartGet t`. -/
theorem stewartGet_cons_add_holeOffset (g : StewartPattern) (t : List StewartPattern)
    (i k' : ℕ) :
    stewartGet (g :: t) (i + (holeOffset g i + 3 * k')) =
      stewartGet t (holeStart g i + k') := by
  rw [stewartGet_cons]
  have hg : (g.holePos : ℕ) < 3 := g.holePos.isLt
  have hmod : (i + (holeOffset g i + 3 * k')) % 3 = (g.holePos : ℕ) := by
    dsimp [holeOffset]; omega
  have hdiv : (i + (holeOffset g i + 3 * k')) / 3 = holeStart g i + k' := by
    dsimp [holeStart, holeOffset]; omega
  simp only [hmod, ↓reduceIte, hdiv]

/-- For every pair of Stewart patterns `g₁, g₂` and every `b : Bool`, there exists an index
`q' ∈ [1, 3]` such that `stewartGet [g₁, g₂] q' = StewartSymbol.ofBool b`. -/
theorem exists_mem_Icc_one_three_stewartGet_pair_eq_ofBool
    (g₁ g₂ : StewartPattern) (b : Bool) :
    ∃ q' ∈ Finset.Icc (1 : ℕ) 3, stewartGet [g₁, g₂] q' = StewartSymbol.ofBool b := by
  cases b with
  | false =>
    refine ⟨if (g₁.zeroPos : ℕ) = 0 then 3 else (g₁.zeroPos : ℕ), ?_⟩
    simp only [stewartGet_cons, stewartGet_nil]; cases g₁ <;> cases g₂ <;> decide
  | true =>
    refine ⟨if (g₁.onePos : ℕ) = 0 then 3 else (g₁.onePos : ℕ), ?_⟩
    simp only [stewartGet_cons, stewartGet_nil]; cases g₁ <;> cases g₂ <;> decide

private theorem stewartGet_triple_holePos_add (g₁ g₂ g₃ : StewartPattern) (m : ℕ) :
    stewartGet [g₁, g₂, g₃] (3 * m + (g₁.holePos : ℕ)) = stewartGet [g₂, g₃] m ∧
    stewartGet [g₁, g₂, g₃] (3 * m + (g₁.holePos : ℕ) + 1) =
      StewartSymbol.ofBool g₁.cyclicSign ∧
    stewartGet [g₁, g₂, g₃] (3 * m + (g₁.holePos : ℕ) + 2) =
      StewartSymbol.ofBool (!g₁.cyclicSign) := by
  have hg : (g₁.holePos : ℕ) < 3 := g₁.holePos.isLt
  refine ⟨?_, ?_, ?_⟩
  · rw [stewartGet_cons]
    have hmod : (3 * m + (g₁.holePos : ℕ)) % 3 = (g₁.holePos : ℕ) := by omega
    have hdiv : (3 * m + (g₁.holePos : ℕ)) / 3 = m := by omega
    simp only [hmod, ↓reduceIte, hdiv]
  · rw [stewartGet_cons]
    have hmod : (3 * m + (g₁.holePos : ℕ) + 1) % 3 ≠ (g₁.holePos : ℕ) := by omega
    have hfin : Fin.ofNat 3 (3 * m + (g₁.holePos : ℕ) + 1) = g₁.holePos + 1 :=
      Fin.ext (by change (3 * m + (g₁.holePos : ℕ) + 1) % 3 = ((g₁.holePos : ℕ) + 1) % 3; omega)
    simp only [hmod, ↓reduceIte, hfin, g₁.patternGet_holePos_add_one]
  · rw [stewartGet_cons]
    have hmod : (3 * m + (g₁.holePos : ℕ) + 2) % 3 ≠ (g₁.holePos : ℕ) := by omega
    have hfin : Fin.ofNat 3 (3 * m + (g₁.holePos : ℕ) + 2) = g₁.holePos + 2 :=
      Fin.ext (by change (3 * m + (g₁.holePos : ℕ) + 2) % 3 = ((g₁.holePos : ℕ) + 2) % 3; omega)
    simp only [hmod, ↓reduceIte, hfin, g₁.patternGet_holePos_add_two]

/-- For every triple of Stewart patterns `g₁, g₂, g₃`, `stewartGet [g₁, g₂, g₃]` contains a
boolean square of order `1` starting at some index `q ∈ [1, 24]`. -/
theorem exists_mem_Icc_one_twentyfour_boolean_square_order_one
    (g₁ g₂ g₃ : StewartPattern) :
    ∃ q ∈ Finset.Icc (1 : ℕ) 24,
      (stewartGet [g₁, g₂, g₃] q).isBoolean = true ∧
        stewartGet [g₁, g₂, g₃] q = stewartGet [g₁, g₂, g₃] (q + 1) := by
  rcases exists_mem_Icc_one_three_stewartGet_pair_eq_ofBool g₂ g₃ g₁.cyclicSign with
    ⟨m, hm_mem, hm_eq⟩
  rw [Finset.mem_Icc] at hm_mem
  have hg : (g₁.holePos : ℕ) < 3 := g₁.holePos.isLt
  rcases stewartGet_triple_holePos_add g₁ g₂ g₃ m with ⟨h0, h1, _⟩
  refine ⟨3 * m + (g₁.holePos : ℕ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
  · rw [h0, hm_eq]; exact StewartSymbol.isBoolean_ofBool g₁.cyclicSign
  · rw [h0, hm_eq, h1]

/-! ### 2. Section 9 — Orders of Squares (`squareOrderDFA`, `IsStewartSquareOrder`) -/

/-- The $3$-state deterministic finite automaton (`squareorder.pdf`) over `Fin 3` accepting
least-significant-digit-first base-$3$ representations of `{3 ^ i | i ≥ 0} ∪ {2 * 3 ^ i | i ≥ 0}`
(regular expression `0*{1, 2}0*`, with state `2` serving as the dead sink state for missing
transitions from state `1` on `{1, 2}`). -/
def squareOrderDFA : DFA (Fin 3) (Fin 3) where
  step q a :=
    match q, a with
    | ⟨0, _⟩, ⟨0, _⟩ => 0
    | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩ => 1
    | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ => 2
    | ⟨2, _⟩, _ => 2
  start := 0
  accept := {1}

/-- Definitional unfolding of `squareOrderDFA`. -/
theorem squareOrderDFA_def :
    squareOrderDFA =
      { step := fun q a ↦
          match q, a with
          | ⟨0, _⟩, ⟨0, _⟩ => 0
          | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ => 1
          | ⟨1, _⟩, ⟨0, _⟩ => 1
          | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ => 2
          | ⟨2, _⟩, _ => 2
        start := 0
        accept := {1} } := rfl

@[simp, grind =] theorem squareOrderDFA_start : squareOrderDFA.start = 0 := rfl
@[simp, grind =] theorem squareOrderDFA_accept : squareOrderDFA.accept = {1} := rfl
@[simp, grind =] theorem squareOrderDFA_step_zero_zero : squareOrderDFA.step 0 0 = 0 := rfl
@[simp, grind =] theorem squareOrderDFA_step_zero_one : squareOrderDFA.step 0 1 = 1 := rfl
@[simp, grind =] theorem squareOrderDFA_step_zero_two : squareOrderDFA.step 0 2 = 1 := rfl
@[simp, grind =] theorem squareOrderDFA_step_one_zero : squareOrderDFA.step 1 0 = 1 := rfl
@[simp, grind =] theorem squareOrderDFA_step_one_one : squareOrderDFA.step 1 1 = 2 := rfl
@[simp, grind =] theorem squareOrderDFA_step_one_two : squareOrderDFA.step 1 2 = 2 := rfl
@[simp, grind =] theorem squareOrderDFA_step_two (a : Fin 3) : squareOrderDFA.step 2 a = 2 := rfl

@[simp, grind =] theorem squareOrderDFA_evalFrom_two (w : List (Fin 3)) :
    squareOrderDFA.evalFrom 2 w = 2 := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simpa using ih

private theorem squareOrderDFA_evalFrom_one_eq_one_iff (w : List (Fin 3)) :
    squareOrderDFA.evalFrom 1 w = 1 ↔ Nat.ofDigits 3 (w.map Fin.val) = 0 := by
  induction w with
  | nil => simp
  | cons d w ih =>
    simp only [DFA.evalFrom_cons, List.map_cons, Nat.ofDigits_cons]
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by revert d; decide) with rfl | rfl | rfl
    · simpa using ih
    · simp
    · simp

/-- Predicate characterizing the orders $n = |x|$ of squares $xx$ occurring in Stewart words:
$n \in \{3^i : i \ge 0\} \cup \{2 \cdot 3^i : i \ge 0\}$. -/
def IsStewartSquareOrder (n : ℕ) : Prop :=
  ∃ i : ℕ, n = 3 ^ i ∨ n = 2 * 3 ^ i

/-- Definitional unfolding of `IsStewartSquareOrder`. -/
theorem isStewartSquareOrder_def (n : ℕ) :
    IsStewartSquareOrder n = ∃ i : ℕ, n = 3 ^ i ∨ n = 2 * 3 ^ i := rfl

@[simp, grind =] theorem isStewartSquareOrder_iff {n : ℕ} :
    IsStewartSquareOrder n ↔ ∃ i : ℕ, n = 3 ^ i ∨ n = 2 * 3 ^ i := Iff.rfl

/-- Zero is not a Stewart square order. -/
theorem not_isStewartSquareOrder_zero : ¬ IsStewartSquareOrder 0 := by
  rintro ⟨i, h | h⟩
  · exact Nat.ne_of_gt (Nat.pow_pos (by decide)) h.symm
  · have : 0 < 2 * 3 ^ i := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    exact Nat.ne_of_gt this h.symm

/-- Every Stewart square order is strictly positive. -/
theorem IsStewartSquareOrder.pos {n : ℕ} (h : IsStewartSquareOrder n) : 0 < n := by
  rcases h with ⟨i, rfl | rfl⟩
  · exact Nat.pow_pos (by decide)
  · exact Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

/-- `1 = 3 ^ 0` is a Stewart square order. -/
theorem isStewartSquareOrder_one : IsStewartSquareOrder 1 := ⟨0, Or.inl rfl⟩

/-- `2 = 2 * 3 ^ 0` is a Stewart square order. -/
theorem isStewartSquareOrder_two : IsStewartSquareOrder 2 := ⟨0, Or.inr rfl⟩

/-- Multiplying a Stewart square order by `3` yields a Stewart square order. -/
theorem IsStewartSquareOrder.three_mul {n : ℕ} (h : IsStewartSquareOrder n) :
    IsStewartSquareOrder (3 * n) := by
  rcases h with ⟨i, rfl | rfl⟩
  · exact ⟨i + 1, Or.inl (by rw [pow_succ'])⟩
  · exact ⟨i + 1, Or.inr (by rw [pow_succ']; omega)⟩

/-- `3 * n` is a Stewart square order if and only if `n` is a Stewart square order. -/
@[grind =] theorem isStewartSquareOrder_three_mul_iff {n : ℕ} :
    IsStewartSquareOrder (3 * n) ↔ IsStewartSquareOrder n := by
  refine ⟨?_, IsStewartSquareOrder.three_mul⟩
  rintro ⟨i, h | h⟩
  · cases i with
    | zero => omega
    | succ i => rw [pow_succ'] at h; exact ⟨i, Or.inl (by omega)⟩
  · cases i with
    | zero => omega
    | succ i => rw [pow_succ'] at h; exact ⟨i, Or.inr (by omega)⟩

private theorem isStewartSquareOrder_one_add_three_mul_iff (m : ℕ) :
    IsStewartSquareOrder (1 + 3 * m) ↔ m = 0 := by
  refine ⟨?_, fun h ↦ by subst h; exact isStewartSquareOrder_one⟩
  rintro ⟨i, h | h⟩
  · cases i with
    | zero => omega
    | succ i => rw [pow_succ'] at h; omega
  · cases i with
    | zero => omega
    | succ i => rw [pow_succ'] at h; omega

private theorem isStewartSquareOrder_two_add_three_mul_iff (m : ℕ) :
    IsStewartSquareOrder (2 + 3 * m) ↔ m = 0 := by
  refine ⟨?_, fun h ↦ by subst h; exact isStewartSquareOrder_two⟩
  rintro ⟨i, h | h⟩
  · cases i with
    | zero => omega
    | succ i => rw [pow_succ'] at h; omega
  · cases i with
    | zero => omega
    | succ i => rw [pow_succ'] at h; omega

/-- A base-$3$ digit word `w : List (Fin 3)` (least significant digit first) is accepted by
`squareOrderDFA` if and only if its base-$3$ value `Nat.ofDigits 3 (w.map Fin.val)` satisfies
`IsStewartSquareOrder`. -/
theorem mem_accepts_squareOrderDFA_iff (w : List (Fin 3)) :
    w ∈ squareOrderDFA.accepts ↔ IsStewartSquareOrder (Nat.ofDigits 3 (w.map Fin.val)) := by
  simp only [DFA.mem_accepts, DFA.eval, squareOrderDFA_start, squareOrderDFA_accept,
    Set.mem_singleton_iff]
  induction w with
  | nil =>
    simp only [DFA.evalFrom_nil, List.map_nil, Nat.ofDigits_nil]
    exact ⟨fun h ↦ False.elim ((by decide : (0 : Fin 3) ≠ 1) h),
      fun h ↦ False.elim (not_isStewartSquareOrder_zero h)⟩
  | cons d w ih =>
    simp only [DFA.evalFrom_cons, List.map_cons, Nat.ofDigits_cons]
    rcases (show d = 0 ∨ d = 1 ∨ d = 2 by revert d; decide) with rfl | rfl | rfl
    · rw [Fin.val_zero, Nat.zero_add, squareOrderDFA_step_zero_zero,
        isStewartSquareOrder_three_mul_iff]
      exact ih
    · rw [Fin.val_one, squareOrderDFA_step_zero_one, squareOrderDFA_evalFrom_one_eq_one_iff,
        isStewartSquareOrder_one_add_three_mul_iff]
    · have hval2 : ((2 : Fin 3) : ℕ) = 2 := rfl
      rw [hval2, squareOrderDFA_step_zero_two, squareOrderDFA_evalFrom_one_eq_one_iff,
        isStewartSquareOrder_two_add_three_mul_iff]

/-- The zero-padded base-$3$ digit word `TauCeti.paddedDigitsWord 3 e n` is accepted by
`squareOrderDFA` if and only if `IsStewartSquareOrder n`. -/
theorem mem_accepts_squareOrderDFA_paddedDigitsWord (e n : ℕ) :
    TauCeti.paddedDigitsWord 3 e n ∈ squareOrderDFA.accepts ↔ IsStewartSquareOrder n := by
  rw [mem_accepts_squareOrderDFA_iff, TauCeti.ofDigits_map_val_paddedDigitsWord (by decide)]

/-- **Walnut `squareorder` theorem**: every square of order `n ≥ 1` occurring in any finite
Toeplitz word `stewartGet t` has order `n ∈ {3 ^ i | i ≥ 0} ∪ {2 * 3 ^ i | i ≥ 0}`
(`IsStewartSquareOrder n`). -/
theorem isStewartSquareOrder_of_square_stewartGet {t : List StewartPattern} {i n : ℕ}
    (hn : 1 ≤ n) (hi : i + 2 * n ≤ 3 ^ t.length)
    (hsq : ∀ k < n, stewartGet t (i + k) = stewartGet t (i + n + k)) :
    IsStewartSquareOrder n := by
  induction n using Nat.strongRecOn generalizing t i with
  | ind n ih =>
    rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | hn3
    · exact isStewartSquareOrder_one
    · exact isStewartSquareOrder_two
    · cases t with
      | nil => simp at hi; omega
      | cons g t' =>
        have hmod3 : i % 3 = (i + n) % 3 :=
          mod_three_eq_of_stewartGet_cons_eq_three fun k hk ↦ by
            simpa only [Nat.add_assoc] using hsq k (by omega)
        have hdvd : n % 3 = 0 := by omega
        let n' := n / 3
        have hn_eq : n = 3 * n' := by omega
        have hn'1 : 1 ≤ n' := by omega
        have hn'_lt : n' < n := by omega
        have hi' : holeStart g i + 2 * n' ≤ 3 ^ t'.length :=
          holeStart_add_le (by omega)
        have hsq' : ∀ k' < n',
            stewartGet t' (holeStart g i + k') =
              stewartGet t' (holeStart g i + n' + k') := by
          intro k' hk'
          have hk : holeOffset g i + 3 * k' < n := by
            rw [hn_eq]; exact holeOffset_add_three_mul_lt hk'
          have hstep := hsq (holeOffset g i + 3 * k') hk
          have hidx : i + n + (holeOffset g i + 3 * k') =
              i + (holeOffset g i + 3 * (n' + k')) := by omega
          rw [stewartGet_cons_add_holeOffset, hidx, stewartGet_cons_add_holeOffset,
            ← Nat.add_assoc] at hstep
          exact hstep
        rw [hn_eq]
        exact (ih n' hn'_lt hn'1 hi' hsq').three_mul

private theorem exists_lt_twentysix_stewartGet_triple_adj_ofBool
    (g₁ g₂ g₃ : StewartPattern) (b : Bool) :
    ∃ q ∈ Finset.range 26,
      stewartGet [g₁, g₂, g₃] q = StewartSymbol.ofBool (!b) ∧
        stewartGet [g₁, g₂, g₃] (q + 1) = StewartSymbol.ofBool b := by
  rcases exists_mem_Icc_one_three_stewartGet_pair_eq_ofBool g₂ g₃ (!g₁.cyclicSign) with
    ⟨m, hm_mem, hm_eq⟩
  rw [Finset.mem_Icc] at hm_mem
  have hg : (g₁.holePos : ℕ) < 3 := g₁.holePos.isLt
  rcases stewartGet_triple_holePos_add g₁ g₂ g₃ m with ⟨h0, h1, h2⟩
  by_cases hb : b = g₁.cyclicSign
  · subst hb
    refine ⟨3 * m + (g₁.holePos : ℕ), Finset.mem_range.mpr (by omega), ?_, h1⟩
    rw [h0, hm_eq]
  · have hb_not : b = !g₁.cyclicSign := by
      cases b <;> cases hcs : g₁.cyclicSign <;> simp_all
    subst hb_not
    refine ⟨3 * m + (g₁.holePos : ℕ) + 1, Finset.mem_range.mpr (by omega), ?_, ?_⟩
    · simpa using h1
    · simpa [Nat.add_assoc] using h2

private theorem exists_boolean_square_order_one_stewartGet (t : List StewartPattern)
    (ht : 3 ≤ t.length) :
    ∃ i : ℕ, i + 2 ≤ 3 ^ t.length ∧
      (∀ k < 2, (stewartGet t (i + k)).isBoolean = true) ∧
      ∀ k < 1, stewartGet t (i + k) = stewartGet t (i + 1 + k) := by
  rcases t with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, t'⟩⟩⟩
  · simp at ht
  · simp at ht
  · simp at ht
  · rcases exists_mem_Icc_one_twentyfour_boolean_square_order_one g₁ g₂ g₃ with
      ⟨q, hqmem, hqbool, hqeq⟩
    rw [Finset.mem_Icc] at hqmem
    have hpow : 27 ≤ 3 ^ ([g₁, g₂, g₃] ++ t').length := by
      have : 3 ≤ ([g₁, g₂, g₃] ++ t').length := by simp
      exact le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_right (by decide) this)
    have hq_lt0 : q < 3 ^ [g₁, g₂, g₃].length := by simp; omega
    have hq_lt1 : q + 1 < 3 ^ [g₁, g₂, g₃].length := by simp; omega
    have hqbool1 : (stewartGet [g₁, g₂, g₃] (q + 1)).isBoolean = true := hqeq ▸ hqbool
    have heq0 : stewartGet (g₁ :: g₂ :: g₃ :: t') q = stewartGet [g₁, g₂, g₃] q :=
      stewartGet_append_eq_of_isBoolean t' hq_lt0 hqbool
    have heq1 : stewartGet (g₁ :: g₂ :: g₃ :: t') (q + 1) = stewartGet [g₁, g₂, g₃] (q + 1) :=
      stewartGet_append_eq_of_isBoolean t' hq_lt1 hqbool1
    refine ⟨q, by simpa using le_trans (by omega : q + 2 ≤ 27) hpow, ?_, ?_⟩
    · intro k hk
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · simpa only [Nat.add_zero, heq0] using hqbool
      · simpa only [heq1] using hqbool1
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simpa only [Nat.add_zero] using heq0.trans (hqeq.trans heq1.symm)

private theorem stewartGet_quad_holePos_add (g₀ g₁ g₂ g₃ : StewartPattern) (q : ℕ) :
    stewartGet [g₀, g₁, g₂, g₃] (3 * q + (g₀.holePos : ℕ)) =
      stewartGet [g₁, g₂, g₃] q ∧
    stewartGet [g₀, g₁, g₂, g₃] (3 * q + (g₀.holePos : ℕ) + 1) =
      StewartSymbol.ofBool g₀.cyclicSign ∧
    stewartGet [g₀, g₁, g₂, g₃] (3 * q + (g₀.holePos : ℕ) + 2) =
      StewartSymbol.ofBool (!g₀.cyclicSign) ∧
    stewartGet [g₀, g₁, g₂, g₃] (3 * q + (g₀.holePos : ℕ) + 3) =
      stewartGet [g₁, g₂, g₃] (q + 1) := by
  have hg : (g₀.holePos : ℕ) < 3 := g₀.holePos.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [stewartGet_cons]
    have hmod : (3 * q + (g₀.holePos : ℕ)) % 3 = (g₀.holePos : ℕ) := by omega
    have hdiv : (3 * q + (g₀.holePos : ℕ)) / 3 = q := by omega
    simp only [hmod, ↓reduceIte, hdiv]
  · rw [stewartGet_cons]
    have hmod : (3 * q + (g₀.holePos : ℕ) + 1) % 3 ≠ (g₀.holePos : ℕ) := by omega
    have hfin : Fin.ofNat 3 (3 * q + (g₀.holePos : ℕ) + 1) = g₀.holePos + 1 :=
      Fin.ext (by change (3 * q + (g₀.holePos : ℕ) + 1) % 3 = ((g₀.holePos : ℕ) + 1) % 3; omega)
    simp only [hmod, ↓reduceIte, hfin, g₀.patternGet_holePos_add_one]
  · rw [stewartGet_cons]
    have hmod : (3 * q + (g₀.holePos : ℕ) + 2) % 3 ≠ (g₀.holePos : ℕ) := by omega
    have hfin : Fin.ofNat 3 (3 * q + (g₀.holePos : ℕ) + 2) = g₀.holePos + 2 :=
      Fin.ext (by change (3 * q + (g₀.holePos : ℕ) + 2) % 3 = ((g₀.holePos : ℕ) + 2) % 3; omega)
    simp only [hmod, ↓reduceIte, hfin, g₀.patternGet_holePos_add_two]
  · rw [stewartGet_cons]
    have hmod : (3 * q + (g₀.holePos : ℕ) + 3) % 3 = (g₀.holePos : ℕ) := by omega
    have hdiv : (3 * q + (g₀.holePos : ℕ) + 3) / 3 = q + 1 := by omega
    simp only [hmod, ↓reduceIte, hdiv]

private theorem exists_boolean_square_order_two_stewartGet (t : List StewartPattern)
    (ht : 4 ≤ t.length) :
    ∃ i : ℕ, i + 4 ≤ 3 ^ t.length ∧
      (∀ k < 4, (stewartGet t (i + k)).isBoolean = true) ∧
      ∀ k < 2, stewartGet t (i + k) = stewartGet t (i + 2 + k) := by
  rcases t with _ | ⟨g₀, _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, t'⟩⟩⟩⟩
  · simp at ht
  · simp at ht
  · simp at ht
  · simp at ht
  · rcases exists_lt_twentysix_stewartGet_triple_adj_ofBool g₁ g₂ g₃ g₀.cyclicSign with
      ⟨q, hqmem, hq0, hq1⟩
    rw [Finset.mem_range] at hqmem
    let i := 3 * q + (g₀.holePos : ℕ)
    have hg : (g₀.holePos : ℕ) < 3 := g₀.holePos.isLt
    have hi_le : i + 4 ≤ 81 := by dsimp [i]; omega
    have hpow : 81 ≤ 3 ^ ([g₀, g₁, g₂, g₃] ++ t').length := by
      have : 4 ≤ ([g₀, g₁, g₂, g₃] ++ t').length := by simp
      exact le_trans (by decide : 81 ≤ 3 ^ 4) (Nat.pow_le_pow_right (by decide) this)
    rcases stewartGet_quad_holePos_add g₀ g₁ g₂ g₃ q with ⟨hs0, hs1, hs2, hs3⟩
    rw [hq0] at hs0; rw [hq1] at hs3
    have hbool4 : ∀ k < 4, (stewartGet [g₀, g₁, g₂, g₃] (i + k)).isBoolean = true := by
      intro k hk
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
      · simp [i, hs0]
      · simp [i, hs1]
      · simp [i, hs2]
      · simp [i, hs3]
    have hget : ∀ k < 4,
        stewartGet (g₀ :: g₁ :: g₂ :: g₃ :: t') (i + k) =
          stewartGet [g₀, g₁, g₂, g₃] (i + k) := by
      intro k hk
      exact stewartGet_append_eq_of_isBoolean t' (by simp; omega) (hbool4 k hk)
    refine ⟨i, by simpa using le_trans hi_le hpow, ?_, ?_⟩
    · intro k hk
      rw [hget k hk]
      exact hbool4 k hk
    · intro k hk
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · rw [hget 0 (by decide), show i + 2 + 0 = i + 2 by omega, hget 2 (by decide)]
        simpa only [i, Nat.add_zero] using hs0.trans hs2.symm
      · rw [hget 1 (by decide), show i + 2 + 1 = i + 3 by omega, hget 3 (by decide)]
        simpa only [i] using hs1.trans hs3.symm

private theorem exists_boolean_square_three_mul_stewartGet_cons
    (g : StewartPattern) (t : List StewartPattern) {n i : ℕ}
    (hi : i + 2 * n ≤ 3 ^ t.length)
    (hbool : ∀ k < 2 * n, (stewartGet t (i + k)).isBoolean = true)
    (hsq : ∀ k < n, stewartGet t (i + k) = stewartGet t (i + n + k)) :
    (3 * i) + 2 * (3 * n) ≤ 3 ^ (g :: t).length ∧
      (∀ k < 2 * (3 * n), (stewartGet (g :: t) (3 * i + k)).isBoolean = true) ∧
      ∀ k < 3 * n, stewartGet (g :: t) (3 * i + k) = stewartGet (g :: t) (3 * i + 3 * n + k) := by
  refine ⟨by simp only [List.length_cons, pow_succ']; omega, ?_, ?_⟩
  · intro k hk
    rw [stewartGet_cons]
    split_ifs with hmod
    · have hdiv : (3 * i + k) / 3 = i + k / 3 := by omega
      rw [hdiv]; exact hbool (k / 3) (by omega)
    · rw [g.isBoolean_patternGet_iff]
      intro hEq; exact hmod (congrArg Fin.val hEq)
  · intro k hk
    rw [stewartGet_cons, stewartGet_cons]
    have hmod : (3 * i + 3 * n + k) % 3 = (3 * i + k) % 3 := by omega
    have hfin : Fin.ofNat 3 (3 * i + 3 * n + k) = Fin.ofNat 3 (3 * i + k) := Fin.ext hmod
    rw [hmod, hfin]
    split_ifs with h
    · have hdiv1 : (3 * i + k) / 3 = i + k / 3 := by omega
      have hdiv2 : (3 * i + 3 * n + k) / 3 = i + n + k / 3 := by omega
      rw [hdiv1, hdiv2]
      exact hsq (k / 3) (by omega)
    · rfl

/-- **Walnut `all_squares_exist` theorem**: for every `t : List StewartPattern` and `n : ℕ`
satisfying `IsStewartSquareOrder n` and `36 * n ≤ 3 ^ t.length`, `stewartGet t` contains a boolean
square of order `n`. -/
theorem exists_boolean_square_stewartGet_of_isStewartSquareOrder
    (t : List StewartPattern) {n : ℕ} (hn : IsStewartSquareOrder n)
    (hlen : 36 * n ≤ 3 ^ t.length) :
    ∃ i : ℕ, i + 2 * n ≤ 3 ^ t.length ∧
      (∀ k < 2 * n, (stewartGet t (i + k)).isBoolean = true) ∧
      ∀ k < n, stewartGet t (i + k) = stewartGet t (i + n + k) := by
  rcases hn with ⟨m, hm⟩
  induction m generalizing t n with
  | zero =>
    rcases hm with rfl | rfl
    · have ht3 : 3 ≤ t.length := by
        by_contra hlt
        have : 3 ^ t.length ≤ 3 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact exists_boolean_square_order_one_stewartGet t ht3
    · have ht4 : 4 ≤ t.length := by
        by_contra hlt
        have : 3 ^ t.length ≤ 3 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact exists_boolean_square_order_two_stewartGet t ht4
  | succ m ih =>
    cases t with
    | nil =>
      have : 1 ≤ n := by
        rcases hm with rfl | rfl
        · exact Nat.one_le_pow _ 3 (by decide)
        · have := Nat.one_le_pow (m + 1) 3 (by decide); omega
      simp at hlen; omega
    | cons g t' =>
      let n' := n / 3
      have hn_eq : n = 3 * n' ∧ (n' = 3 ^ m ∨ n' = 2 * 3 ^ m) := by
        rcases hm with rfl | rfl
        · rw [pow_succ']; exact ⟨by omega, Or.inl (by omega)⟩
        · rw [pow_succ']; exact ⟨by omega, Or.inr (by omega)⟩
      have hlen' : 36 * n' ≤ 3 ^ t'.length := by
        simp only [List.length_cons, pow_succ'] at hlen; omega
      rcases ih t' hlen' hn_eq.2 with ⟨i', hi', hbool', hsq'⟩
      rw [hn_eq.1]
      exact ⟨3 * i',
        exists_boolean_square_three_mul_stewartGet_cons g t' hi' hbool' hsq'⟩

/-- **Classification of square factors of infinite Stewart words**: for every `fill : Bool`,
`t : ℕ → StewartPattern`, and `n ≥ 1`, `infiniteStewartWord fill t` contains a square factor
`x ++ x` of order `x.length = n` if and only if `IsStewartSquareOrder n`
($n \in \{3^i : i \ge 0\} \cup \{2 \cdot 3^i : i \ge 0\}$). -/
theorem exists_square_factor_infiniteStewartWord_iff_isStewartSquareOrder
    (fill : Bool) (t : ℕ → StewartPattern) {n : ℕ} (hn : 1 ≤ n) :
    (∃ x : List Bool, x.length = n ∧
      x ++ x ∈ InfiniteWord.oneSidedWordFactors (infiniteStewartWord fill t)) ↔
      IsStewartSquareOrder n := by
  constructor
  · rintro ⟨x, hxlen, hmem⟩
    let ℓ := 2 * n + 3
    have hℓ2 : 2 ≤ ℓ := by omega
    have hwlen : (x ++ x).length = 2 * n := by simp [hxlen]; omega
    have hw_bound : (x ++ x).length ≤ 3 ^ (ℓ - 2) := by
      rw [hwlen]
      exact le_of_lt (nat_lt_three_pow (2 * n))
    have hinfix :=
      (mem_oneSidedWordFactors_infiniteStewartWord_iff fill t hℓ2 (x ++ x) hw_bound).mp hmem
    rw [infix_stewartWord_iff] at hinfix
    rcases hinfix with ⟨i, hi, hget⟩
    simp only [List.length_map, hwlen] at hi hget
    refine isStewartSquareOrder_of_square_stewartGet hn hi fun k hk ↦ ?_
    have hk1 : k < 2 * n := by omega
    have hk2 : n + k < 2 * n := by omega
    rw [hget k hk1, Nat.add_assoc, hget (n + k) hk2, List.getElem_map, List.getElem_map,
      List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
    simp [hxlen]
  · intro hsq_ord
    let ℓ := 36 * n + 3
    have hℓ2 : 2 ≤ ℓ := by omega
    have h36_lt : 36 * n < 3 ^ (36 * n + 1) := nat_lt_three_pow (36 * n)
    have hpow_le : 3 ^ (36 * n + 1) ≤ 3 ^ ℓ :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have h36 : 36 * n ≤ 3 ^ (prefixPatterns t ℓ).length := by
      rw [length_prefixPatterns]; omega
    rcases exists_boolean_square_stewartGet_of_isStewartSquareOrder
        (prefixPatterns t ℓ) hsq_ord h36 with ⟨i, hi, hbool, hsq⟩
    let x : List Bool :=
      (List.range n).map (fun k ↦ (stewartGet (prefixPatterns t ℓ) (i + k)).toBool false)
    have hxlen : x.length = n := by simp [x]
    have hwlen : (x ++ x).length = 2 * n := by simp [hxlen]; omega
    refine ⟨x, hxlen, ?_⟩
    rw [mem_oneSidedWordFactors_infiniteStewartWord_iff fill t hℓ2 (x ++ x)
      (by rw [hwlen, show ℓ - 2 = 36 * n + 1 by omega]; omega)]
    rw [infix_stewartWord_iff]
    refine ⟨i, by rw [List.length_map, hwlen]; exact hi, fun k hk ↦ ?_⟩
    simp only [List.length_map, hwlen] at hk
    rw [List.getElem_map]
    by_cases hkn : k < n
    · rw [List.getElem_append_left (by simpa [hxlen] using hkn)]
      simp only [x, List.getElem_map, List.getElem_range]
      exact (StewartSymbol.ofBool_toBool_of_isBoolean (hbool k hk) false).symm
    · rw [List.getElem_append_right (by simpa [hxlen] using Nat.le_of_not_lt hkn)]
      simp only [hxlen, x, List.getElem_map, List.getElem_range]
      have hk_sub : k - n < n := by omega
      have hEq : stewartGet (prefixPatterns t ℓ) (i + k) =
          stewartGet (prefixPatterns t ℓ) (i + (k - n)) := by
        rw [show i + k = i + n + (k - n) by omega]
        exact (hsq (k - n) hk_sub).symm
      rw [hEq]
      exact (StewartSymbol.ofBool_toBool_of_isBoolean
        (hbool (k - n) (by omega)) false).symm

end Papers.arxiv_2112_12125
