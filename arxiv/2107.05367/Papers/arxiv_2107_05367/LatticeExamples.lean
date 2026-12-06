module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "Conditions
   forcing the existence of relative complements in lattices and posets", arXiv:2107.05367 (v1),
   https://arxiv.org/abs/2107.05367. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05367.Lattices

/-!
# Lattice Examples and Counterexamples for Relative Complements

This module formalizes the concrete lattice constructions and examples from Sections 1 and 2 of
Ivan Chajda and Helmut Länger, *"Conditions forcing the existence of relative complements in
lattices and posets"* (`arXiv:2107.05367v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), together with a repaired $9$-element non-modular relatively
complemented lattice and a non-vacuity witness on `ModularM (Fin 3)`.

## Main declarations

- `Papers.arxiv_2107_05367.Fig1Lattice`: $8$-element non-modular complemented lattice from
  Section 1 (Fig. 1), with `fig1_not_isModularLattice`, `fig1_complementedLattice`,
  `fig1_relComplSet_d_empty`, `fig1_relComplSet_a_empty`, and `fig1_not_relativelyComplemented`.
- `Papers.arxiv_2107_05367.NonModularRelComplLattice`: $9$-element non-modular, complemented,
  and relatively complemented lattice repairing the Section 1 illustration, with
  `repaired_not_isModularLattice`, `repaired_complementedLattice`, and
  `repaired_relativelyComplemented`.
- `Papers.arxiv_2107_05367.Fig2Lattice`: $11$-element non-modular, non-complemented lattice from
  Section 2 (Fig. 2), with `fig2_not_isModularLattice`, `fig2_not_complementedLattice`,
  `fig2_x_mem_Icc`, `fig2_candidates_eq`, `fig2_relCompl_hyp`, `fig2_e_f_mem_relComplSet`, and
  `fig2_y_not_mem_and_not_compl`.
- `Papers.arxiv_2107_05367.Fig3Lattice`: $10$-element non-modular lattice from Section 2
  (Fig. 3), with `fig3_not_isModularLattice`, `fig3_x_mem_Icc`, `fig3_isCompl_x_y`,
  `fig3_modular_triples`, `fig3_f_lt_e`, and `fig3_e_f_mem_relComplSet`.
- `Papers.arxiv_2107_05367.th3_modularM_fin_three_witness`: non-vacuity witness instantiating
  `th3_relCompl_iff_of_modular_triple` on `ModularM (Fin 3)`.

## Source correspondence (`main.tex`, `arXiv:2107.05367v1`)

- Section 1 (Fig. 1): `Fig1Lattice`, `fig1_not_isModularLattice`, `fig1_complementedLattice`,
  `fig1_relComplSet_d_empty`, `fig1_relComplSet_a_empty`, `fig1_not_relativelyComplemented`,
  and the repaired lattice `NonModularRelComplLattice` (`repaired_not_isModularLattice`,
  `repaired_complementedLattice`, `repaired_relativelyComplemented`).
- Section 2 (First Example, Fig. 2): `Fig2Lattice`, `fig2_not_isModularLattice`,
  `fig2_not_complementedLattice`, `fig2_x_mem_Icc`, `fig2_candidates_eq`, `fig2_relCompl_hyp`,
  `fig2_e_f_mem_relComplSet`, `fig2_y_not_mem_and_not_compl`.
- Section 2 (Second Example, Fig. 3): `Fig3Lattice`, `fig3_not_isModularLattice`,
  `fig3_x_mem_Icc`, `fig3_isCompl_x_y`, `fig3_modular_triples`, `fig3_f_lt_e`,
  `fig3_e_f_mem_relComplSet`.
- Section 2 (``): `th3_modularM_fin_three_witness`.

## Formalization notes

- **Section 1, Fig. 1 (`main.tex:80–115`, `arXiv:2107.05367v1`)**:
  Section 1 states that there exist non-modular complemented lattices that are relatively
  complemented and illustrates this with the $8$-element lattice depicted in Fig. 1
  (`Fig1Lattice`). While `Fig1Lattice` is indeed non-modular (`fig1_not_isModularLattice`) and
  complemented (`fig1_complementedLattice`), it is not relatively complemented
  (`fig1_not_relativelyComplemented`): the intervals `[0, f] = {0, d, f}` and
  `[0, e] = {0, a, e}` are $3$-element chains, so `R(0, f, d) = ∅` (`fig1_relComplSet_d_empty`)
  and `R(0, e, a) = ∅` (`fig1_relComplSet_a_empty`). The general existence statement in Section 1
  remains true and is witnessed by the $9$-element lattice `NonModularRelComplLattice`.
-/

@[expose] public section

namespace Papers.arxiv_2107_05367

open PaperLib
open PaperLib.Order

/-! ### 1. The Eight-Element Lattice `Fig1Lattice` -/

/-- Eight-element non-modular complemented lattice with bottom `zero`, atoms `d`, `a`, `b`,
intermediate elements `f`, `c`, `e`, and top `one`. -/
inductive Fig1Lattice : Type
  /-- Least element `0`. -/
  | zero
  /-- Atom `d` covered by `f` and `c`. -/
  | d
  /-- Atom `a` covered by `c` and `e`. -/
  | a
  /-- Atom `b` covered by `1`. -/
  | b
  /-- Element `f` covering `d` and covered by `1`. -/
  | f
  /-- Element `c = d ⊔ a` covering `d` and `a` and covered by `1`. -/
  | c
  /-- Element `e` covering `a` and covered by `1`. -/
  | e
  /-- Greatest element `1`. -/
  | one

namespace Fig1Lattice

/-- Kernel-reducible decidable equality on `Fig1Lattice`. -/
instance instDecidableEq : DecidableEq Fig1Lattice :=
  let toNat : Fig1Lattice → Nat
    | .zero => 0 | .d => 1 | .a => 2 | .b => 3
    | .f => 4 | .c => 5 | .e => 6 | .one => 7
  fun x y ↦
    match decEq (toNat x) (toNat y) with
    | isTrue h => isTrue (by cases x <;> cases y <;> first | rfl | nomatch h)
    | isFalse h => isFalse (fun heq ↦ h (congrArg toNat heq))

/-- Explicit eight-element `Fintype` instance on `Fig1Lattice`. -/
instance instFintype : Fintype Fig1Lattice where
  elems := {.zero, .d, .a, .b, .f, .c, .e, .one}
  complete x := by cases x <;> decide

/-- Boolean-valued partial order relation on `Fig1Lattice`. -/
def le : Fig1Lattice → Fig1Lattice → Bool
  | .zero, _ => true
  | _, .one => true
  | .d, .d => true
  | .d, .f => true
  | .d, .c => true
  | .a, .a => true
  | .a, .c => true
  | .a, .e => true
  | .b, .b => true
  | .f, .f => true
  | .c, .c => true
  | .e, .e => true
  | _, _ => false

/-- Partial order structure on `Fig1Lattice`. -/
instance instPartialOrder : PartialOrder Fig1Lattice where
  le x y := le x y = true
  le_refl x := by cases x <;> rfl
  le_trans := by decide
  le_antisymm := by decide

/-- Computable decidability of `≤` on `Fig1Lattice`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig1Lattice → Fig1Lattice → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (le x y = true))

/-- Binary join operation on `Fig1Lattice`. -/
def sup : Fig1Lattice → Fig1Lattice → Fig1Lattice
  | .zero, y => y
  | x, .zero => x
  | .one, _ => .one
  | _, .one => .one
  | .d, .d => .d
  | .d, .f | .f, .d => .f
  | .d, .c | .c, .d => .c
  | .d, .a | .a, .d => .c
  | .a, .a => .a
  | .a, .c | .c, .a => .c
  | .a, .e | .e, .a => .e
  | .b, .b => .b
  | .f, .f => .f
  | .c, .c => .c
  | .e, .e => .e
  | _, _ => .one

/-- Binary meet operation on `Fig1Lattice`. -/
def inf : Fig1Lattice → Fig1Lattice → Fig1Lattice
  | .one, y => y
  | x, .one => x
  | .zero, _ => .zero
  | _, .zero => .zero
  | .d, .d => .d
  | .d, .f | .f, .d => .d
  | .d, .c | .c, .d => .d
  | .f, .c | .c, .f => .d
  | .a, .a => .a
  | .a, .c | .c, .a => .a
  | .a, .e | .e, .a => .a
  | .c, .e | .e, .c => .a
  | .b, .b => .b
  | .f, .f => .f
  | .c, .c => .c
  | .e, .e => .e
  | _, _ => .zero

/-- Lattice structure on `Fig1Lattice`. -/
instance instLattice : Lattice Fig1Lattice where
  sup := sup
  inf := inf
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

/-- Bounded order structure on `Fig1Lattice` with `⊥ = .zero` and `⊤ = .one`. -/
instance instBoundedOrder : BoundedOrder Fig1Lattice where
  bot := .zero
  bot_le x := by cases x <;> rfl
  top := .one
  le_top x := by cases x <;> rfl

end Fig1Lattice

/-- The eight-element lattice `Fig1Lattice` is not modular because `d < f` while
`(d ⊔ b) ⊓ f = f ≠ d = d ⊔ (b ⊓ f)`. -/
theorem fig1_not_isModularLattice : ¬ IsModularLattice Fig1Lattice := by
  intro hmod
  exact absurd (hmod.sup_inf_le_assoc_of_le Fig1Lattice.b (by decide : Fig1Lattice.d ≤ .f))
    (by decide)

/-- Every element of `Fig1Lattice` has a complement. -/
theorem fig1_complementedLattice : ComplementedLattice Fig1Lattice := by
  refine ⟨fun x ↦ ?_⟩
  rw [← exists_congr fun y ↦ mem_relComplSet_bot_top_iff_isCompl]
  simp only [mem_relComplSet_iff_sup_inf]
  revert x
  decide

/-- In `Fig1Lattice`, the interval `[0, f]` is the three-element chain `{0, d, f}`, so
`relComplSet ⊥ .f .d = ∅`. -/
theorem fig1_relComplSet_d_empty : relComplSet (⊥ : Fig1Lattice) .f .d = ∅ := by
  ext y
  simp only [mem_relComplSet_iff_sup_inf, Set.mem_empty_iff_false, iff_false]
  revert y
  decide

/-- In `Fig1Lattice`, the interval `[0, e]` is the three-element chain `{0, a, e}`, so
`relComplSet ⊥ .e .a = ∅`. -/
theorem fig1_relComplSet_a_empty : relComplSet (⊥ : Fig1Lattice) .e .a = ∅ := by
  ext y
  simp only [mem_relComplSet_iff_sup_inf, Set.mem_empty_iff_false, iff_false]
  revert y
  decide

/-- `Fig1Lattice` is not relatively complemented since `d ∈ [⊥, f]` has no relative
complement in `[⊥, f]`. -/
theorem fig1_not_relativelyComplemented : ¬ Order.IsRelativelyComplemented Fig1Lattice := by
  intro h
  obtain ⟨y, hy⟩ :=
    h.exists_mem_relComplSet (bot_le : (⊥ : Fig1Lattice) ≤ .f) .d ⟨bot_le, by decide⟩
  rw [fig1_relComplSet_d_empty] at hy
  exact hy

/-! ### 2. The Nine-Element Repaired Lattice `NonModularRelComplLattice` -/

/-- Nine-element non-modular, complemented, and relatively complemented lattice formed from the
eight-element Boolean cube `{zero, a, b, c, ab, ac, bc, one}` by adjoining an element `g` with
`zero < g < one` incomparable to all six proper nontrivial Boolean elements. -/
inductive NonModularRelComplLattice : Type
  /-- Least element `0`. -/
  | zero
  /-- First Boolean atom `a`. -/
  | a
  /-- Second Boolean atom `b`. -/
  | b
  /-- Third Boolean atom `c`. -/
  | c
  /-- Coatom `a ⊔ b`. -/
  | ab
  /-- Coatom `a ⊔ c`. -/
  | ac
  /-- Coatom `b ⊔ c`. -/
  | bc
  /-- Isolated atom-coatom `g` incomparable to `{a, b, c, ab, ac, bc}`. -/
  | g
  /-- Greatest element `1`. -/
  | one

namespace NonModularRelComplLattice

/-- Kernel-reducible decidable equality on `NonModularRelComplLattice`. -/
instance instDecidableEq : DecidableEq NonModularRelComplLattice :=
  let toNat : NonModularRelComplLattice → Nat
    | .zero => 0 | .a => 1 | .b => 2 | .c => 3
    | .ab => 4 | .ac => 5 | .bc => 6 | .g => 7 | .one => 8
  fun x y ↦
    match decEq (toNat x) (toNat y) with
    | isTrue h => isTrue (by cases x <;> cases y <;> first | rfl | nomatch h)
    | isFalse h => isFalse (fun heq ↦ h (congrArg toNat heq))

/-- Explicit nine-element `Fintype` instance on `NonModularRelComplLattice`. -/
instance instFintype : Fintype NonModularRelComplLattice where
  elems := {.zero, .a, .b, .c, .ab, .ac, .bc, .g, .one}
  complete x := by cases x <;> decide

/-- Boolean-valued partial order relation on `NonModularRelComplLattice`. -/
def le : NonModularRelComplLattice → NonModularRelComplLattice → Bool
  | .zero, _ => true
  | _, .one => true
  | .a, .a | .a, .ab | .a, .ac => true
  | .b, .b | .b, .ab | .b, .bc => true
  | .c, .c | .c, .ac | .c, .bc => true
  | .ab, .ab => true
  | .ac, .ac => true
  | .bc, .bc => true
  | .g, .g => true
  | _, _ => false

/-- Partial order structure on `NonModularRelComplLattice`. -/
instance instPartialOrder : PartialOrder NonModularRelComplLattice where
  le x y := le x y = true
  le_refl x := by cases x <;> rfl
  le_trans := by decide
  le_antisymm := by decide

/-- Computable decidability of `≤` on `NonModularRelComplLattice`. -/
instance instDecidableLE :
    DecidableRel (· ≤ · : NonModularRelComplLattice → NonModularRelComplLattice → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (le x y = true))

/-- Binary join operation on `NonModularRelComplLattice`. -/
def sup : NonModularRelComplLattice → NonModularRelComplLattice → NonModularRelComplLattice
  | .zero, y => y
  | x, .zero => x
  | .one, _ => .one
  | _, .one => .one
  | .g, .g => .g
  | .g, _ => .one
  | _, .g => .one
  | .a, .a => .a
  | .b, .b => .b
  | .c, .c => .c
  | .a, .b | .b, .a | .a, .ab | .ab, .a | .b, .ab | .ab, .b | .ab, .ab => .ab
  | .a, .c | .c, .a | .a, .ac | .ac, .a | .c, .ac | .ac, .c | .ac, .ac => .ac
  | .b, .c | .c, .b | .b, .bc | .bc, .b | .c, .bc | .bc, .c | .bc, .bc => .bc
  | _, _ => .one

/-- Binary meet operation on `NonModularRelComplLattice`. -/
def inf : NonModularRelComplLattice → NonModularRelComplLattice → NonModularRelComplLattice
  | .one, y => y
  | x, .one => x
  | .zero, _ => .zero
  | _, .zero => .zero
  | .g, .g => .g
  | .g, _ => .zero
  | _, .g => .zero
  | .ab, .ab => .ab
  | .ac, .ac => .ac
  | .bc, .bc => .bc
  | .a, .a | .a, .ab | .ab, .a | .a, .ac | .ac, .a | .ab, .ac | .ac, .ab => .a
  | .b, .b | .b, .ab | .ab, .b | .b, .bc | .bc, .b | .ab, .bc | .bc, .ab => .b
  | .c, .c | .c, .ac | .ac, .c | .c, .bc | .bc, .c | .ac, .bc | .bc, .ac => .c
  | _, _ => .zero

/-- Lattice structure on `NonModularRelComplLattice`. -/
instance instLattice : Lattice NonModularRelComplLattice where
  sup := sup
  inf := inf
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

/-- Bounded order structure on `NonModularRelComplLattice` with `⊥ = .zero` and `⊤ = .one`. -/
instance instBoundedOrder : BoundedOrder NonModularRelComplLattice where
  bot := .zero
  bot_le x := by cases x <;> rfl
  top := .one
  le_top x := by cases x <;> rfl

end NonModularRelComplLattice

/-- `NonModularRelComplLattice` is not modular since `a < ab` while
`(a ⊔ g) ⊓ ab = ab ≠ a = a ⊔ (g ⊓ ab)`. -/
theorem repaired_not_isModularLattice : ¬ IsModularLattice NonModularRelComplLattice := by
  intro hmod
  exact absurd
    (hmod.sup_inf_le_assoc_of_le NonModularRelComplLattice.g
      (by decide : NonModularRelComplLattice.a ≤ .ab))
    (by decide)

/-- Every element of `NonModularRelComplLattice` has a complement. -/
theorem repaired_complementedLattice : ComplementedLattice NonModularRelComplLattice := by
  refine ⟨fun x ↦ ?_⟩
  rw [← exists_congr fun y ↦ mem_relComplSet_bot_top_iff_isCompl]
  simp only [mem_relComplSet_iff_sup_inf]
  revert x
  decide

/-- Every element of every interval `[a, b]` in `NonModularRelComplLattice` has a relative
complement in `[a, b]`. -/
theorem repaired_relativelyComplemented :
    Order.IsRelativelyComplemented NonModularRelComplLattice := by
  rw [isRelativelyComplemented_iff_sup_inf]
  decide

/-! ### 3. The Eleven-Element Lattice `Fig2Lattice` -/

/-- Eleven-element non-modular, non-complemented lattice illustrating that `(a ⊔ y) ⊓ b` and
`a ⊔ (y ⊓ b)` can be relative complements of `x ∈ [a, b]` even when `y ∉ [a, b]` and `y` is not
a complement of `x`. -/
inductive Fig2Lattice : Type
  /-- Least element `0`. -/
  | zero
  /-- Lower endpoint `a` of the interval `[a, b]`. -/
  | a
  /-- Element `c = y ⊓ b`. -/
  | c
  /-- Relative complement `f = a ⊔ (y ⊓ b)` of `x` in `[a, b]`. -/
  | f
  /-- Interior element `x ∈ [a, b]`. -/
  | x
  /-- Auxiliary element `y` outside `[a, b]` not complementing `x`. -/
  | y
  /-- Relative complement `e = (a ⊔ y) ⊓ b` of `x` in `[a, b]`. -/
  | e
  /-- Upper endpoint `b` of the interval `[a, b]`. -/
  | b
  /-- Element `d = a ⊔ y`. -/
  | d
  /-- Coatom `g = x ⊔ y` covering `b` and `d`. -/
  | g
  /-- Greatest element `1`. -/
  | one

namespace Fig2Lattice

/-- Kernel-reducible decidable equality on `Fig2Lattice`. -/
instance instDecidableEq : DecidableEq Fig2Lattice :=
  let toNat : Fig2Lattice → Nat
    | .zero => 0 | .a => 1 | .c => 2 | .f => 3 | .x => 4 | .y => 5
    | .e => 6 | .b => 7 | .d => 8 | .g => 9 | .one => 10
  fun u v ↦
    match decEq (toNat u) (toNat v) with
    | isTrue h => isTrue (by cases u <;> cases v <;> first | rfl | nomatch h)
    | isFalse h => isFalse (fun heq ↦ h (congrArg toNat heq))

/-- Explicit eleven-element `Fintype` instance on `Fig2Lattice`. -/
instance instFintype : Fintype Fig2Lattice where
  elems := {.zero, .a, .c, .f, .x, .y, .e, .b, .d, .g, .one}
  complete u := by cases u <;> decide

/-- Boolean-valued partial order relation on `Fig2Lattice`. -/
def le : Fig2Lattice → Fig2Lattice → Bool
  | .zero, _ => true
  | _, .one => true
  | .one, _ => false
  | _, .g => true
  | .a, .a | .a, .f | .a, .x | .a, .e | .a, .b | .a, .d => true
  | .c, .c | .c, .f | .c, .y | .c, .e | .c, .b | .c, .d => true
  | .f, .f | .f, .e | .f, .b | .f, .d => true
  | .x, .x | .x, .b => true
  | .y, .y | .y, .d => true
  | .e, .e | .e, .b | .e, .d => true
  | .b, .b => true
  | .d, .d => true
  | _, _ => false

/-- Partial order structure on `Fig2Lattice`. -/
instance instPartialOrder : PartialOrder Fig2Lattice where
  le u v := le u v = true
  le_refl u := by cases u <;> rfl
  le_trans := by decide
  le_antisymm := by decide

/-- Computable decidability of `≤` on `Fig2Lattice`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig2Lattice → Fig2Lattice → Prop) :=
  fun u v ↦ inferInstanceAs (Decidable (le u v = true))

/-- Binary join operation on `Fig2Lattice`. -/
def sup (u v : Fig2Lattice) : Fig2Lattice :=
  if le u v then v else if le v u then u else
  match u, v with
  | .a, .c | .c, .a => .f
  | .a, .y | .y, .a => .d
  | .c, .x | .x, .c => .b
  | .f, .x | .x, .f => .b
  | .f, .y | .y, .f => .d
  | .x, .e | .e, .x => .b
  | .y, .e | .e, .y => .d
  | _, _ => .g

/-- Binary meet operation on `Fig2Lattice`. -/
def inf (u v : Fig2Lattice) : Fig2Lattice :=
  if le u v then u else if le v u then v else
  match u, v with
  | .b, .d | .d, .b => .e
  | .f, .x | .x, .f => .a
  | .x, .e | .e, .x => .a
  | .x, .d | .d, .x => .a
  | .f, .y | .y, .f => .c
  | .y, .e | .e, .y => .c
  | .y, .b | .b, .y => .c
  | _, _ => .zero

/-- Lattice structure on `Fig2Lattice`. -/
instance instLattice : Lattice Fig2Lattice where
  sup := sup
  inf := inf
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

/-- Bounded order structure on `Fig2Lattice` with `⊥ = .zero` and `⊤ = .one`. -/
instance instBoundedOrder : BoundedOrder Fig2Lattice where
  bot := .zero
  bot_le u := by cases u <;> rfl
  top := .one
  le_top u := by cases u <;> rfl

end Fig2Lattice

/-- `Fig2Lattice` is not modular since `a < b` while `(a ⊔ y) ⊓ b = e ≠ f = a ⊔ (y ⊓ b)`. -/
theorem fig2_not_isModularLattice : ¬ IsModularLattice Fig2Lattice := by
  intro hmod
  exact absurd (hmod.sup_inf_le_assoc_of_le Fig2Lattice.y (by decide : Fig2Lattice.a ≤ .b))
    (by decide)

/-- `Fig2Lattice` is not complemented (for instance, `g` has no complement). -/
theorem fig2_not_complementedLattice : ¬ ComplementedLattice Fig2Lattice := by
  intro h
  obtain ⟨z, hz⟩ := h.exists_isCompl Fig2Lattice.g
  rw [← mem_relComplSet_bot_top_iff_isCompl, mem_relComplSet_iff_sup_inf] at hz
  revert z hz
  decide

/-- In `Fig2Lattice`, `x ∈ [a, b]`. -/
theorem fig2_x_mem_Icc : Fig2Lattice.x ∈ Set.Icc .a .b := by
  decide

/-- In `Fig2Lattice`, `(a ⊔ y) ⊓ b = e` and `a ⊔ (y ⊓ b) = f`. -/
theorem fig2_candidates_eq :
    (Fig2Lattice.a ⊔ .y) ⊓ .b = .e ∧ Fig2Lattice.a ⊔ (.y ⊓ .b) = .f := by
  decide

/-- In `Fig2Lattice`, `(a ⊔ y) ⊓ x = a` and `x ⊔ (y ⊓ b) = b`. -/
theorem fig2_relCompl_hyp :
    (Fig2Lattice.a ⊔ .y) ⊓ .x = .a ∧ Fig2Lattice.x ⊔ (.y ⊓ .b) = .b := by
  decide

/-- In `Fig2Lattice`, both `e = (a ⊔ y) ⊓ b` and `f = a ⊔ (y ⊓ b)` are relative complements of
`x` in `[a, b]`. -/
theorem fig2_e_f_mem_relComplSet :
    Fig2Lattice.e ∈ relComplSet .a .b .x ∧ Fig2Lattice.f ∈ relComplSet .a .b .x := by
  have hmem :=
    (th1_relCompl_iff (by decide : Fig2Lattice.a ≤ .b) fig2_x_mem_Icc (y := .y)).2.mpr
      fig2_relCompl_hyp
  rwa [fig2_candidates_eq.1, fig2_candidates_eq.2] at hmem

/-- In `Fig2Lattice`, `y` neither lies in `[a, b]` nor complements `x`. -/
theorem fig2_y_not_mem_and_not_compl :
    Fig2Lattice.y ∉ Set.Icc .a .b ∧ ¬ IsCompl Fig2Lattice.x .y := by
  refine ⟨by decide, fun h ↦ ?_⟩
  rw [← mem_relComplSet_bot_top_iff_isCompl, mem_relComplSet_iff_sup_inf] at h
  revert h
  decide

/-! ### 4. The Ten-Element Lattice `Fig3Lattice` -/

/-- Ten-element non-modular bounded lattice obtained by omitting the coatom `g` from `Fig2Lattice`,
so that `y` is a complement of `x ∈ [a, b]`, `(a, y, x)` and `(x, y, b)` are modular triples, and
`f = a ⊔ (y ⊓ b) < (a ⊔ y) ⊓ b = e` are distinct relative complements of `x` in `[a, b]`. -/
inductive Fig3Lattice : Type
  /-- Least element `0`. -/
  | zero
  /-- Lower endpoint `a` of the interval `[a, b]`. -/
  | a
  /-- Element `c = y ⊓ b`. -/
  | c
  /-- Relative complement `f = a ⊔ (y ⊓ b)` of `x` in `[a, b]`. -/
  | f
  /-- Interior element `x ∈ [a, b]`. -/
  | x
  /-- Complement `y` of `x`. -/
  | y
  /-- Relative complement `e = (a ⊔ y) ⊓ b` of `x` in `[a, b]`. -/
  | e
  /-- Upper endpoint `b` of the interval `[a, b]`. -/
  | b
  /-- Element `d = a ⊔ y`. -/
  | d
  /-- Greatest element `1`. -/
  | one

namespace Fig3Lattice

/-- Kernel-reducible decidable equality on `Fig3Lattice`. -/
instance instDecidableEq : DecidableEq Fig3Lattice :=
  let toNat : Fig3Lattice → Nat
    | .zero => 0 | .a => 1 | .c => 2 | .f => 3 | .x => 4
    | .y => 5 | .e => 6 | .b => 7 | .d => 8 | .one => 9
  fun u v ↦
    match decEq (toNat u) (toNat v) with
    | isTrue h => isTrue (by cases u <;> cases v <;> first | rfl | nomatch h)
    | isFalse h => isFalse (fun heq ↦ h (congrArg toNat heq))

/-- Explicit ten-element `Fintype` instance on `Fig3Lattice`. -/
instance instFintype : Fintype Fig3Lattice where
  elems := {.zero, .a, .c, .f, .x, .y, .e, .b, .d, .one}
  complete u := by cases u <;> decide

/-- Boolean-valued partial order relation on `Fig3Lattice`. -/
def le : Fig3Lattice → Fig3Lattice → Bool
  | .zero, _ => true
  | _, .one => true
  | .a, .a | .a, .f | .a, .x | .a, .e | .a, .b | .a, .d => true
  | .c, .c | .c, .f | .c, .y | .c, .e | .c, .b | .c, .d => true
  | .f, .f | .f, .e | .f, .b | .f, .d => true
  | .x, .x | .x, .b => true
  | .y, .y | .y, .d => true
  | .e, .e | .e, .b | .e, .d => true
  | .b, .b => true
  | .d, .d => true
  | _, _ => false

/-- Partial order structure on `Fig3Lattice`. -/
instance instPartialOrder : PartialOrder Fig3Lattice where
  le u v := le u v = true
  le_refl u := by cases u <;> rfl
  le_trans := by decide
  le_antisymm := by decide

/-- Computable decidability of `≤` on `Fig3Lattice`. -/
instance instDecidableLE : DecidableRel (· ≤ · : Fig3Lattice → Fig3Lattice → Prop) :=
  fun u v ↦ inferInstanceAs (Decidable (le u v = true))

/-- Binary join operation on `Fig3Lattice`. -/
def sup (u v : Fig3Lattice) : Fig3Lattice :=
  if le u v then v else if le v u then u else
  match u, v with
  | .a, .c | .c, .a => .f
  | .a, .y | .y, .a => .d
  | .c, .x | .x, .c => .b
  | .f, .x | .x, .f => .b
  | .f, .y | .y, .f => .d
  | .x, .e | .e, .x => .b
  | .y, .e | .e, .y => .d
  | _, _ => .one

/-- Binary meet operation on `Fig3Lattice`. -/
def inf (u v : Fig3Lattice) : Fig3Lattice :=
  if le u v then u else if le v u then v else
  match u, v with
  | .b, .d | .d, .b => .e
  | .f, .x | .x, .f => .a
  | .x, .e | .e, .x => .a
  | .x, .d | .d, .x => .a
  | .f, .y | .y, .f => .c
  | .y, .e | .e, .y => .c
  | .y, .b | .b, .y => .c
  | _, _ => .zero

/-- Lattice structure on `Fig3Lattice`. -/
instance instLattice : Lattice Fig3Lattice where
  sup := sup
  inf := inf
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

/-- Bounded order structure on `Fig3Lattice` with `⊥ = .zero` and `⊤ = .one`. -/
instance instBoundedOrder : BoundedOrder Fig3Lattice where
  bot := .zero
  bot_le u := by cases u <;> rfl
  top := .one
  le_top u := by cases u <;> rfl

end Fig3Lattice

/-- `Fig3Lattice` is not modular since `a < b` while `(a ⊔ y) ⊓ b = e ≠ f = a ⊔ (y ⊓ b)`. -/
theorem fig3_not_isModularLattice : ¬ IsModularLattice Fig3Lattice := by
  intro hmod
  exact absurd (hmod.sup_inf_le_assoc_of_le Fig3Lattice.y (by decide : Fig3Lattice.a ≤ .b))
    (by decide)

/-- In `Fig3Lattice`, `x ∈ [a, b]`. -/
theorem fig3_x_mem_Icc : Fig3Lattice.x ∈ Set.Icc .a .b := by
  decide

/-- In `Fig3Lattice`, `y` is a complement of `x`. -/
theorem fig3_isCompl_x_y : IsCompl Fig3Lattice.x .y := by
  rw [← mem_relComplSet_bot_top_iff_isCompl, mem_relComplSet_iff_sup_inf]
  decide

/-- In `Fig3Lattice`, `(a, y, x)` and `(x, y, b)` are lattice modular triples. -/
theorem fig3_modular_triples :
    IsLatticeModularTriple Fig3Lattice.a .y .x ∧ IsLatticeModularTriple Fig3Lattice.x .y .b := by
  rw [isLatticeModularTriple_iff, isLatticeModularTriple_iff]
  decide

/-- In `Fig3Lattice`, the two relative complements satisfy `f < e`. -/
theorem fig3_f_lt_e : Fig3Lattice.f < Fig3Lattice.e := by
  rw [lt_iff_le_not_ge]
  decide

/-- In `Fig3Lattice`, both `e = (a ⊔ y) ⊓ b` and `f = a ⊔ (y ⊓ b)` are relative complements of
`x` in `[a, b]`. -/
theorem fig3_e_f_mem_relComplSet :
    Fig3Lattice.e ∈ relComplSet .a .b .x ∧ Fig3Lattice.f ∈ relComplSet .a .b .x := by
  have hcand : (Fig3Lattice.a ⊔ .y) ⊓ .b = .e ∧ Fig3Lattice.a ⊔ (.y ⊓ .b) = .f := by decide
  have hmem :=
    (th4_relCompl_iff_modular_triples (by decide : Fig3Lattice.a ≤ .b) fig3_x_mem_Icc
      fig3_isCompl_x_y).2.mpr fig3_modular_triples
  rwa [hcand.1, hcand.2] at hmem

/-! ### 5. Non-Vacuity Witness on `ModularM (Fin 3)` -/

/-- Non-vacuity witness on the five-element modular diamond `ModularM (Fin 3)`: for the interval
`[⊥, ⊤]`, interior atom `x = .atom 0`, and complementary atom `y = .atom 1`, the triple
`(⊥, y, ⊤)` is modular, `(⊥ ⊔ y) ⊓ ⊤ = ⊥ ⊔ (y ⊓ ⊤) = y`, the truncated triples
`(⊥, y ⊓ ⊤, x)` and `(x, ⊥ ⊔ y, ⊤)` are modular, and `y ∈ relComplSet ⊥ ⊤ x`. -/
theorem th3_modularM_fin_three_witness :
    ((⊥ : ModularM (Fin 3)) ⊔ .atom 1) ⊓ ⊤ = ⊥ ⊔ (.atom 1 ⊓ ⊤) ∧
      ModularM.atom (1 : Fin 3) ∈ relComplSet ⊥ ⊤ (.atom 0) ∧
      IsLatticeModularTriple (⊥ : ModularM (Fin 3)) (.atom 1 ⊓ ⊤) (.atom 0) ∧
      IsLatticeModularTriple (ModularM.atom (0 : Fin 3)) (⊥ ⊔ .atom 1) ⊤ := by
  have hxy : IsCompl (ModularM.atom (0 : Fin 3)) (.atom 1) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    exact ⟨ModularM.atom_inf_atom_of_ne (by decide), ModularM.atom_sup_atom_of_ne (by decide)⟩
  have hmod : IsLatticeModularTriple (⊥ : ModularM (Fin 3)) (.atom 1) ⊤ :=
    ⟨bot_le, by simp⟩
  have hth3 := th3_relCompl_iff_of_modular_triple (bot_le : (⊥ : ModularM (Fin 3)) ≤ ⊤)
    ⟨bot_le, le_top⟩ hxy hmod
  have hmt :
      IsLatticeModularTriple (⊥ : ModularM (Fin 3)) (.atom 1 ⊓ ⊤) (.atom 0) ∧
        IsLatticeModularTriple (ModularM.atom (0 : Fin 3)) (⊥ ⊔ .atom 1) ⊤ :=
    ⟨⟨bot_le, by simp⟩, ⟨le_top, by simp⟩⟩
  have hmem := hth3.2.mpr hmt
  simp only [ModularM.bot_eq, ModularM.bot_sup] at hmem
  exact ⟨hth3.1, hmem, hmt.1, hmt.2⟩

end Papers.arxiv_2107_05367
