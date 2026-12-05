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

public import Mathlib.Data.Fintype.Basic
public import TauCeti.Computability.DFAO

import Mathlib.Data.Fintype.Card

/-!
# Stewart Alphabet, Patterns, Finite Toeplitz Words, and the Stewart DFAO

This module formalizes the core finite definitions and Section 3 results of Gabriele Fici and
Jeffrey Shallit, *Properties of a Class of Toeplitz Words* (`arXiv:2112.12125v1`):

1. **The ternary Toeplitz alphabet `B = {0, 1, ?}` (`StewartSymbol`)** and the boolean-word
   predicate `IsBooleanWord`.
2. **The six Stewart patterns `A = {a, b, c, d, e, f}` (`StewartPattern`)**, pattern indexing
   `StewartPattern.patternGet`, symbol positions (`holePos`, `zeroPos`, `onePos`), cyclic parity
   `StewartPattern.cyclicSign`, and Walnut base-`7` coding `StewartPattern.toWalnutCode`.
3. **The `3`-state Stewart DFAO `M` (`stewartDFAO`, Figure 1 `toepaut.pdf`) and finite Toeplitz
   words `T(t)` (`stewartGet`, `stewartWord`)**, including base-`3` expansions `base3Word`, the
   unique hole index `holeIndex`, block substitution (`stewartGet_append`, `stewartGet_concat`,
   `stewartWord_concat_eq_replaceHoles`), and explicit evaluations of `T(af)` and `T(afe)`.

## Source correspondence

Corresponds to `fici-arxiv.tex`, Section 1 (`B`, `A`, Stewart
patterns) and Section 3 (Finite Toeplitz words and the Stewart automaton, Theorem 1, Figure 1
`toepaut.pdf`).
-/

@[expose] public section

namespace Papers.arxiv_2112_12125

/-! ### 1. The Ternary Alphabet `B = {0, 1, ?}` (`StewartSymbol`) -/

/-- The ternary Toeplitz symbol alphabet $B = \{\texttt{0}, \texttt{1}, \texttt{?}\}$, consisting of
the two boolean symbols `zero` and `one` together with the hole symbol `hole` (`?`). -/
inductive StewartSymbol : Type
  | zero : StewartSymbol
  | one : StewartSymbol
  | hole : StewartSymbol
  deriving DecidableEq, Repr, Inhabited

namespace StewartSymbol

/-- Equivalence between `StewartSymbol` and `Fin 3` (`zero ↦ 0`, `one ↦ 1`, `hole ↦ 2`). -/
def equivFin3 : StewartSymbol ≃ Fin 3 where
  toFun | .zero => 0 | .one => 1 | .hole => 2
  invFun | ⟨0, _⟩ => .zero | ⟨1, _⟩ => .one | ⟨2, _⟩ => .hole
  left_inv s := by cases s <;> rfl
  right_inv := by decide

/-- Definitional unfolding of `StewartSymbol.equivFin3`. -/
theorem equivFin3_def (s : StewartSymbol) :
    equivFin3 s = match s with | .zero => 0 | .one => 1 | .hole => 2 := rfl

@[simp, grind =] theorem equivFin3_zero : equivFin3 .zero = 0 := rfl
@[simp, grind =] theorem equivFin3_one : equivFin3 .one = 1 := rfl
@[simp, grind =] theorem equivFin3_hole : equivFin3 .hole = 2 := rfl
@[simp, grind =] theorem equivFin3_symm_zero : equivFin3.symm 0 = .zero := rfl
@[simp, grind =] theorem equivFin3_symm_one : equivFin3.symm 1 = .one := rfl
@[simp, grind =] theorem equivFin3_symm_two : equivFin3.symm 2 = .hole := rfl

/-- Explicit finite enumeration of `StewartSymbol`. -/
instance instFintype : Fintype StewartSymbol where
  elems := ⟨([StewartSymbol.zero, .one, .hole] : List StewartSymbol), by decide⟩
  complete s := by cases s <;> decide

@[simp, grind =] theorem card_stewartSymbol : Fintype.card StewartSymbol = 3 := rfl

/-- Embedding of `Bool` into `StewartSymbol` sending `false ↦ .zero` and `true ↦ .one`. -/
def ofBool (b : Bool) : StewartSymbol := if b then .one else .zero

/-- Definitional unfolding of `StewartSymbol.ofBool`. -/
theorem ofBool_def (b : Bool) : ofBool b = if b then .one else .zero := rfl

@[simp, grind =] theorem ofBool_false : ofBool false = .zero := rfl
@[simp, grind =] theorem ofBool_true : ofBool true = .one := rfl
@[simp] theorem ofBool_ne_hole (b : Bool) : ofBool b ≠ .hole := by cases b <;> decide
@[simp] theorem hole_ne_ofBool (b : Bool) : .hole ≠ ofBool b := by cases b <;> decide
@[simp, grind =] theorem ofBool_inj {b₁ b₂ : Bool} : ofBool b₁ = ofBool b₂ ↔ b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> decide

/-- `StewartSymbol.ofBool` is injective. -/
theorem ofBool_injective : Function.Injective ofBool := fun _ _ h ↦ ofBool_inj.mp h

/-- Boolean test identifying whether a `StewartSymbol` is `.zero` or `.one` (not `.hole`). -/
def isBoolean (s : StewartSymbol) : Bool :=
  match s with | .zero => true | .one => true | .hole => false

/-- Definitional unfolding of `StewartSymbol.isBoolean`. -/
theorem isBoolean_def (s : StewartSymbol) :
    s.isBoolean = match s with | .zero => true | .one => true | .hole => false := rfl

@[simp, grind =] theorem isBoolean_zero : StewartSymbol.zero.isBoolean = true := rfl
@[simp, grind =] theorem isBoolean_one : StewartSymbol.one.isBoolean = true := rfl
@[simp, grind =] theorem isBoolean_hole : StewartSymbol.hole.isBoolean = false := rfl
@[simp, grind =] theorem isBoolean_ofBool (b : Bool) :
    (ofBool b).isBoolean = true := by cases b <;> rfl
@[simp, grind =] theorem isBoolean_eq_true_iff (s : StewartSymbol) :
    s.isBoolean = true ↔ s ≠ .hole := by cases s <;> decide
@[simp, grind =] theorem isBoolean_eq_false_iff (s : StewartSymbol) :
    s.isBoolean = false ↔ s = .hole := by cases s <;> decide

/-- A `StewartSymbol` is boolean iff it lies in the range of `StewartSymbol.ofBool`. -/
theorem isBoolean_eq_true_iff_exists_ofBool (s : StewartSymbol) :
    s.isBoolean = true ↔ ∃ b : Bool, s = ofBool b := by cases s <;> decide

/-- Projection of `StewartSymbol` to `Bool` (`.zero ↦ false`, `.one ↦ true`, `.hole ↦ fill`). -/
def toBool (fill : Bool) (s : StewartSymbol) : Bool :=
  match s with | .zero => false | .one => true | .hole => fill

/-- Definitional unfolding of `StewartSymbol.toBool`. -/
theorem toBool_def (fill : Bool) (s : StewartSymbol) :
    s.toBool fill = match s with | .zero => false | .one => true | .hole => fill := rfl

@[simp, grind =] theorem toBool_zero (fill : Bool) : StewartSymbol.zero.toBool fill = false := rfl
@[simp, grind =] theorem toBool_one (fill : Bool) : StewartSymbol.one.toBool fill = true := rfl
@[simp, grind =] theorem toBool_hole (fill : Bool) : StewartSymbol.hole.toBool fill = fill := rfl
@[simp, grind =] theorem toBool_ofBool (fill b : Bool) :
    (ofBool b).toBool fill = b := by cases b <;> rfl

/-- Re-embedding `s.toBool fill` via `StewartSymbol.ofBool` recovers `s` whenever `s` is boolean. -/
theorem ofBool_toBool_of_isBoolean {s : StewartSymbol} (hs : s.isBoolean = true) (fill : Bool) :
    ofBool (s.toBool fill) = s := by cases s <;> simp at hs ⊢

/-- For a boolean `StewartSymbol`, `s.toBool fill` is independent of `fill`. -/
theorem toBool_eq_of_isBoolean {s : StewartSymbol} (hs : s.isBoolean = true) (fill₁ fill₂ : Bool) :
    s.toBool fill₁ = s.toBool fill₂ := by cases s <;> simp at hs ⊢

/-- Partial projection of `StewartSymbol` to `Option Bool` (`.hole ↦ none`). -/
def toBool? (s : StewartSymbol) : Option Bool :=
  match s with | .zero => some false | .one => some true | .hole => none

/-- Definitional unfolding of `StewartSymbol.toBool?`. -/
theorem toBool?_def (s : StewartSymbol) :
    s.toBool? = match s with | .zero => some false | .one => some true | .hole => none := rfl

@[simp, grind =] theorem toBool?_zero : StewartSymbol.zero.toBool? = some false := rfl
@[simp, grind =] theorem toBool?_one : StewartSymbol.one.toBool? = some true := rfl
@[simp, grind =] theorem toBool?_hole : StewartSymbol.hole.toBool? = none := rfl
@[simp, grind =] theorem toBool?_ofBool (b : Bool) :
    (ofBool b).toBool? = some b := by cases b <;> rfl
@[simp, grind =] theorem toBool?_isSome (s : StewartSymbol) :
    s.toBool?.isSome = s.isBoolean := by cases s <;> rfl
@[simp, grind =] theorem toBool?_eq_none_iff (s : StewartSymbol) :
    s.toBool? = none ↔ s = .hole := by cases s <;> decide

end StewartSymbol

/-- A word over `StewartSymbol` is **boolean** iff it contains no `.hole`. -/
def IsBooleanWord (w : List StewartSymbol) : Prop := ∀ s ∈ w, s.isBoolean = true

/-- Definitional unfolding of `IsBooleanWord`. -/
theorem isBooleanWord_def (w : List StewartSymbol) :
    IsBooleanWord w ↔ ∀ s ∈ w, s.isBoolean = true := Iff.rfl

/-- Decidability of `IsBooleanWord`. -/
instance instDecidableIsBooleanWord (w : List StewartSymbol) : Decidable (IsBooleanWord w) :=
  inferInstanceAs (Decidable (∀ s ∈ w, s.isBoolean = true))

@[simp] theorem isBooleanWord_nil : IsBooleanWord ([] : List StewartSymbol) := fun _ h ↦ nomatch h
@[simp, grind =] theorem isBooleanWord_cons {s : StewartSymbol} {w : List StewartSymbol} :
    IsBooleanWord (s :: w) ↔ s.isBoolean = true ∧ IsBooleanWord w := by simp [IsBooleanWord]
@[simp, grind =] theorem isBooleanWord_append {w₁ w₂ : List StewartSymbol} :
    IsBooleanWord (w₁ ++ w₂) ↔ IsBooleanWord w₁ ∧ IsBooleanWord w₂ := by
  simp only [IsBooleanWord, List.mem_append, or_imp, forall_and]
@[simp] theorem isBooleanWord_map_ofBool (v : List Bool) :
    IsBooleanWord (v.map StewartSymbol.ofBool) := fun _ hs ↦ by
  rcases List.mem_map.mp hs with ⟨b, _, rfl⟩; exact StewartSymbol.isBoolean_ofBool b

/-- A word over `StewartSymbol` is boolean if and only if `.hole` does not belong to it. -/
theorem isBooleanWord_iff_hole_notMem (w : List StewartSymbol) :
    IsBooleanWord w ↔ StewartSymbol.hole ∉ w := by
  simp only [IsBooleanWord, StewartSymbol.isBoolean_eq_true_iff]
  exact ⟨fun h hmem ↦ h .hole hmem rfl, fun h s hs hEq ↦ h (hEq ▸ hs)⟩

/-- A word over `StewartSymbol` is boolean if and only if it is the image of a `List Bool` under
`StewartSymbol.ofBool`. -/
theorem isBooleanWord_iff_exists_map_ofBool (w : List StewartSymbol) :
    IsBooleanWord w ↔ ∃ v : List Bool, w = v.map StewartSymbol.ofBool := by
  constructor
  · intro hw
    refine ⟨w.map (StewartSymbol.toBool false), ?_⟩
    rw [List.map_map]; conv_lhs => rw [← List.map_id w]
    exact List.map_congr_left fun s hs ↦
      (StewartSymbol.ofBool_toBool_of_isBoolean (hw s hs) false).symm
  · rintro ⟨v, rfl⟩; exact isBooleanWord_map_ofBool v

/-- Any factor (`List.IsInfix`) of a boolean word is boolean. -/
theorem IsBooleanWord.of_infix {w₁ w₂ : List StewartSymbol} (h : w₁ <:+: w₂)
    (hw₂ : IsBooleanWord w₂) : IsBooleanWord w₁ :=
  fun s hs ↦ hw₂ s (h.subset hs)

/-! ### 2. The Pattern Alphabet `A = {a, b, c, d, e, f}` (`StewartPattern`) -/

/-- The six **Stewart patterns** $A = \{\texttt{a}, \texttt{b}, \texttt{c}, \texttt{d}, \texttt{e},
\texttt{f}\}$ (`a = 01?`, `b = 10?`, `c = 0?1`, `d = 1?0`, `e = ?01`, `f = ?10`). -/
inductive StewartPattern : Type
  | a : StewartPattern
  | b : StewartPattern
  | c : StewartPattern
  | d : StewartPattern
  | e : StewartPattern
  | f : StewartPattern
  deriving DecidableEq, Repr, Inhabited

namespace StewartPattern

/-- Equivalence between `StewartPattern` and `Fin 6` mapping `a..f` to `0..5`. -/
def equivFin6 : StewartPattern ≃ Fin 6 where
  toFun | .a => 0 | .b => 1 | .c => 2 | .d => 3 | .e => 4 | .f => 5
  invFun | ⟨0, _⟩ => .a | ⟨1, _⟩ => .b | ⟨2, _⟩ => .c | ⟨3, _⟩ => .d | ⟨4, _⟩ => .e | ⟨5, _⟩ => .f
  left_inv g := by cases g <;> rfl
  right_inv := by decide

/-- Definitional unfolding of `StewartPattern.equivFin6`. -/
theorem equivFin6_def (g : StewartPattern) :
    equivFin6 g =
      match g with | .a => 0 | .b => 1 | .c => 2 | .d => 3 | .e => 4 | .f => 5 := rfl

/-- Explicit finite enumeration of `StewartPattern`. -/
instance instFintype : Fintype StewartPattern where
  elems := ⟨([StewartPattern.a, .b, .c, .d, .e, .f] : List StewartPattern), by decide⟩
  complete g := by cases g <;> decide

@[simp, grind =] theorem card_stewartPattern : Fintype.card StewartPattern = 6 := rfl

/-- The base-$7$ integer coding of Stewart patterns used in `Walnut` (`TP.txt`), mapping
`a ↦ 1`, `b ↦ 2`, `c ↦ 3`, `d ↦ 4`, `e ↦ 5`, `f ↦ 6` and reserving `0` for trailing padding. -/
def toWalnutCode (g : StewartPattern) : Fin 7 :=
  match g with | .a => 1 | .b => 2 | .c => 3 | .d => 4 | .e => 5 | .f => 6

/-- Definitional unfolding of `StewartPattern.toWalnutCode`. -/
theorem toWalnutCode_def (g : StewartPattern) :
    g.toWalnutCode =
      match g with | .a => 1 | .b => 2 | .c => 3 | .d => 4 | .e => 5 | .f => 6 := rfl

@[simp, grind =] theorem toWalnutCode_a : StewartPattern.a.toWalnutCode = 1 := rfl
@[simp, grind =] theorem toWalnutCode_b : StewartPattern.b.toWalnutCode = 2 := rfl
@[simp, grind =] theorem toWalnutCode_c : StewartPattern.c.toWalnutCode = 3 := rfl
@[simp, grind =] theorem toWalnutCode_d : StewartPattern.d.toWalnutCode = 4 := rfl
@[simp, grind =] theorem toWalnutCode_e : StewartPattern.e.toWalnutCode = 5 := rfl
@[simp, grind =] theorem toWalnutCode_f : StewartPattern.f.toWalnutCode = 6 := rfl
@[simp] theorem toWalnutCode_ne_zero (g : StewartPattern) : g.toWalnutCode ≠ 0 := by
  cases g <;> decide

/-- `StewartPattern.toWalnutCode` is injective. -/
theorem toWalnutCode_injective : Function.Injective toWalnutCode := by
  intro g h; cases g <;> cases h <;> decide

/-- The `i`-th symbol (`i : Fin 3`) of a Stewart pattern `g`:
`a = 01?`, `b = 10?`, `c = 0?1`, `d = 1?0`, `e = ?01`, `f = ?10`. -/
def patternGet (g : StewartPattern) (i : Fin 3) : StewartSymbol :=
  match g, i with
  | .a, ⟨0, _⟩ => .zero | .a, ⟨1, _⟩ => .one | .a, ⟨2, _⟩ => .hole
  | .b, ⟨0, _⟩ => .one | .b, ⟨1, _⟩ => .zero | .b, ⟨2, _⟩ => .hole
  | .c, ⟨0, _⟩ => .zero | .c, ⟨1, _⟩ => .hole | .c, ⟨2, _⟩ => .one
  | .d, ⟨0, _⟩ => .one | .d, ⟨1, _⟩ => .hole | .d, ⟨2, _⟩ => .zero
  | .e, ⟨0, _⟩ => .hole | .e, ⟨1, _⟩ => .zero | .e, ⟨2, _⟩ => .one
  | .f, ⟨0, _⟩ => .hole | .f, ⟨1, _⟩ => .one | .f, ⟨2, _⟩ => .zero

/-- Definitional unfolding of `StewartPattern.patternGet`. -/
theorem patternGet_def (g : StewartPattern) (i : Fin 3) :
    g.patternGet i =
      match g, i with
      | .a, ⟨0, _⟩ => .zero | .a, ⟨1, _⟩ => .one | .a, ⟨2, _⟩ => .hole
      | .b, ⟨0, _⟩ => .one | .b, ⟨1, _⟩ => .zero | .b, ⟨2, _⟩ => .hole
      | .c, ⟨0, _⟩ => .zero | .c, ⟨1, _⟩ => .hole | .c, ⟨2, _⟩ => .one
      | .d, ⟨0, _⟩ => .one | .d, ⟨1, _⟩ => .hole | .d, ⟨2, _⟩ => .zero
      | .e, ⟨0, _⟩ => .hole | .e, ⟨1, _⟩ => .zero | .e, ⟨2, _⟩ => .one
      | .f, ⟨0, _⟩ => .hole | .f, ⟨1, _⟩ => .one | .f, ⟨2, _⟩ => .zero := rfl

/-- For every Stewart pattern `g`, `g.patternGet : Fin 3 → StewartSymbol` is injective. -/
theorem patternGet_injective (g : StewartPattern) : Function.Injective g.patternGet := by
  intro r₁ r₂; cases g <;> revert r₁ r₂ <;> decide

/-- The length-`3` word over `StewartSymbol` represented by a Stewart pattern `g`. -/
def patternWord (g : StewartPattern) : List StewartSymbol :=
  [g.patternGet 0, g.patternGet 1, g.patternGet 2]

/-- Definitional unfolding of `StewartPattern.patternWord`. -/
theorem patternWord_def (g : StewartPattern) :
    g.patternWord = [g.patternGet 0, g.patternGet 1, g.patternGet 2] := rfl

@[simp, grind =] theorem patternWord_a : StewartPattern.a.patternWord = [.zero, .one, .hole] := rfl
@[simp, grind =] theorem patternWord_b : StewartPattern.b.patternWord = [.one, .zero, .hole] := rfl
@[simp, grind =] theorem patternWord_c : StewartPattern.c.patternWord = [.zero, .hole, .one] := rfl
@[simp, grind =] theorem patternWord_d : StewartPattern.d.patternWord = [.one, .hole, .zero] := rfl
@[simp, grind =] theorem patternWord_e : StewartPattern.e.patternWord = [.hole, .zero, .one] := rfl
@[simp, grind =] theorem patternWord_f : StewartPattern.f.patternWord = [.hole, .one, .zero] := rfl
@[simp, grind =] theorem length_patternWord (g : StewartPattern) : g.patternWord.length = 3 := rfl

/-- The position (`Fin 3`) of `.hole` (`?`) in `g` (`2` for `a, b`; `1` for `c, d`; `0` for
`e, f`). -/
def holePos (g : StewartPattern) : Fin 3 :=
  match g with | .a | .b => 2 | .c | .d => 1 | .e | .f => 0

/-- Definitional unfolding of `StewartPattern.holePos`. -/
theorem holePos_def (g : StewartPattern) :
    g.holePos = match g with | .a | .b => 2 | .c | .d => 1 | .e | .f => 0 := rfl

@[simp, grind =] theorem holePos_a : StewartPattern.a.holePos = 2 := rfl
@[simp, grind =] theorem holePos_b : StewartPattern.b.holePos = 2 := rfl
@[simp, grind =] theorem holePos_c : StewartPattern.c.holePos = 1 := rfl
@[simp, grind =] theorem holePos_d : StewartPattern.d.holePos = 1 := rfl
@[simp, grind =] theorem holePos_e : StewartPattern.e.holePos = 0 := rfl
@[simp, grind =] theorem holePos_f : StewartPattern.f.holePos = 0 := rfl

/-- The position (`Fin 3`) of `.zero` (`0`) in a Stewart pattern `g`. -/
def zeroPos (g : StewartPattern) : Fin 3 :=
  match g with | .a | .c => 0 | .b | .e => 1 | .d | .f => 2

/-- Definitional unfolding of `StewartPattern.zeroPos`. -/
theorem zeroPos_def (g : StewartPattern) :
    g.zeroPos = match g with | .a | .c => 0 | .b | .e => 1 | .d | .f => 2 := rfl

/-- The position (`Fin 3`) of `.one` (`1`) in a Stewart pattern `g`. -/
def onePos (g : StewartPattern) : Fin 3 :=
  match g with | .b | .d => 0 | .a | .f => 1 | .c | .e => 2

/-- Definitional unfolding of `StewartPattern.onePos`. -/
theorem onePos_def (g : StewartPattern) :
    g.onePos = match g with | .b | .d => 0 | .a | .f => 1 | .c | .e => 2 := rfl

@[simp, grind =] theorem patternGet_eq_hole_iff (g : StewartPattern) (i : Fin 3) :
    g.patternGet i = .hole ↔ i = g.holePos := by cases g <;> revert i <;> decide
@[simp, grind =] theorem patternGet_eq_zero_iff (g : StewartPattern) (i : Fin 3) :
    g.patternGet i = .zero ↔ i = g.zeroPos := by cases g <;> revert i <;> decide
@[simp, grind =] theorem patternGet_eq_one_iff (g : StewartPattern) (i : Fin 3) :
    g.patternGet i = .one ↔ i = g.onePos := by cases g <;> revert i <;> decide

/-- The symbol at `g.holePos` in `g` is `.hole`. -/
theorem patternGet_holePos (g : StewartPattern) : g.patternGet g.holePos = .hole := by simp
/-- The symbol at `g.zeroPos` in `g` is `.zero`. -/
theorem patternGet_zeroPos (g : StewartPattern) : g.patternGet g.zeroPos = .zero := by simp
/-- The symbol at `g.onePos` in `g` is `.one`. -/
theorem patternGet_onePos (g : StewartPattern) : g.patternGet g.onePos = .one := by simp

/-- The symbol of `g` at index `i` is boolean if and only if `i ≠ g.holePos`. -/
@[grind =] theorem isBoolean_patternGet_iff (g : StewartPattern) (i : Fin 3) :
    (g.patternGet i).isBoolean = true ↔ i ≠ g.holePos := by
  rw [StewartSymbol.isBoolean_eq_true_iff, ne_eq, patternGet_eq_hole_iff]

/-- A Stewart pattern `g` has its hole at index `0` if and only if `g = .e ∨ g = .f`. -/
theorem holePos_eq_zero_iff (g : StewartPattern) : g.holePos = 0 ↔ g = .e ∨ g = .f := by
  cases g <;> decide

/-- A Stewart pattern `g` has `(g.holePos : ℕ) = 0` if and only if `g = .e ∨ g = .f`. -/
theorem val_holePos_eq_zero_iff (g : StewartPattern) : (g.holePos : ℕ) = 0 ↔ g = .e ∨ g = .f := by
  cases g <;> decide

/-- The cyclic parity sign of `g`: `false` on `{a, d, e}` and `true` on `{b, c, f}`. -/
def cyclicSign (g : StewartPattern) : Bool :=
  match g with | .a | .d | .e => false | .b | .c | .f => true

/-- Definitional unfolding of `StewartPattern.cyclicSign`. -/
theorem cyclicSign_def (g : StewartPattern) :
    g.cyclicSign = match g with | .a | .d | .e => false | .b | .c | .f => true := rfl

@[simp, grind =] theorem cyclicSign_a : StewartPattern.a.cyclicSign = false := rfl
@[simp, grind =] theorem cyclicSign_b : StewartPattern.b.cyclicSign = true := rfl
@[simp, grind =] theorem cyclicSign_c : StewartPattern.c.cyclicSign = true := rfl
@[simp, grind =] theorem cyclicSign_d : StewartPattern.d.cyclicSign = false := rfl
@[simp, grind =] theorem cyclicSign_e : StewartPattern.e.cyclicSign = false := rfl
@[simp, grind =] theorem cyclicSign_f : StewartPattern.f.cyclicSign = true := rfl
@[simp, grind =] theorem patternGet_holePos_add_one (g : StewartPattern) :
    g.patternGet (g.holePos + 1) = StewartSymbol.ofBool g.cyclicSign := by cases g <;> rfl
@[simp, grind =] theorem patternGet_holePos_add_two (g : StewartPattern) :
    g.patternGet (g.holePos + 2) = StewartSymbol.ofBool (!g.cyclicSign) := by cases g <;> rfl

/-- Bitwise complement of a Stewart pattern swapping `a ↔ b`, `c ↔ d`, and `e ↔ f`. -/
def compl (g : StewartPattern) : StewartPattern :=
  match g with | .a => .b | .b => .a | .c => .d | .d => .c | .e => .f | .f => .e

/-- Definitional unfolding of `StewartPattern.compl`. -/
theorem compl_def (g : StewartPattern) :
    g.compl = match g with | .a => .b | .b => .a | .c => .d | .d => .c | .e => .f | .f => .e := rfl

@[simp, grind =] theorem holePos_compl (g : StewartPattern) : g.compl.holePos = g.holePos := by
  cases g <;> rfl

@[simp, grind =] theorem patternGet_compl (g : StewartPattern) (i : Fin 3) :
    g.compl.patternGet i =
      match g.patternGet i with | .zero => .one | .one => .zero | .hole => .hole := by
  cases g <;> revert i <;> decide

end StewartPattern

/-! ### 3. The Stewart Automaton `M` and Finite Toeplitz Words `T(t)` -/

/-- The $3$-state **Stewart DFAO** $M$ over $A \times \Sigma_3$ with state and output carrier
`StewartSymbol`, initial state `.hole`, and identity output map. -/
def stewartDFAO : TauCeti.DFAO (StewartPattern × Fin 3) StewartSymbol StewartSymbol where
  step q p := match q with | .hole => p.1.patternGet p.2 | .zero => .zero | .one => .one
  start := .hole
  output := id

/-- Definitional unfolding of `stewartDFAO`. -/
theorem stewartDFAO_def :
    stewartDFAO =
      { step := fun q p ↦
          match q with | .hole => p.1.patternGet p.2 | .zero => .zero | .one => .one
        start := .hole, output := id } := rfl

@[simp, grind =] theorem stewartDFAO_start : stewartDFAO.start = .hole := rfl
@[simp, grind =] theorem stewartDFAO_output (q : StewartSymbol) : stewartDFAO.output q = q := rfl
@[simp, grind =] theorem stewartDFAO_step_hole (p : StewartPattern × Fin 3) :
    stewartDFAO.step .hole p = p.1.patternGet p.2 := rfl
@[simp, grind =] theorem stewartDFAO_step_zero (p : StewartPattern × Fin 3) :
    stewartDFAO.step .zero p = .zero := rfl
@[simp, grind =] theorem stewartDFAO_step_one (p : StewartPattern × Fin 3) :
    stewartDFAO.step .one p = .one := rfl

@[simp, grind =] theorem stewartDFAO_evalFrom_zero (w : List (StewartPattern × Fin 3)) :
    stewartDFAO.evalFrom .zero w = .zero := by
  induction w with | nil => simp | cons _ _ ih => simpa using ih

@[simp, grind =] theorem stewartDFAO_evalFrom_one (w : List (StewartPattern × Fin 3)) :
    stewartDFAO.evalFrom .one w = .one := by
  induction w with | nil => simp | cons _ _ ih => simpa using ih

/-- Any boolean state `.zero` or `.one` is absorbing under `stewartDFAO.evalFrom`. -/
theorem stewartDFAO_evalFrom_of_isBoolean {q : StewartSymbol} (hq : q.isBoolean = true)
    (w : List (StewartPattern × Fin 3)) : stewartDFAO.evalFrom q w = q := by
  cases q <;> simp at hq ⊢

/-- The fixed-length base-$3$ digit word of length `r` for `n : ℕ` (LSB first). -/
def base3Word : ℕ → ℕ → List (Fin 3)
  | 0, _ => []
  | r + 1, n => Fin.ofNat 3 n :: base3Word r (n / 3)

@[simp, grind =] theorem base3Word_zero (n : ℕ) : base3Word 0 n = [] := rfl
@[simp, grind =] theorem base3Word_succ (r n : ℕ) :
    base3Word (r + 1) n = Fin.ofNat 3 n :: base3Word r (n / 3) := rfl
@[simp, grind =] theorem length_base3Word (r n : ℕ) : (base3Word r n).length = r := by
  induction r generalizing n with | zero => rfl | succ _ ih => simp [ih]

/-- Splitting a base-$3$ digit word of length `r₁ + r₂` into its low `r₁` and high `r₂` digits. -/
theorem base3Word_add (r₁ r₂ n : ℕ) :
    base3Word (r₁ + r₂) n = base3Word r₁ n ++ base3Word r₂ (n / 3 ^ r₁) := by
  induction r₁ generalizing n with
  | zero => simp
  | succ _ ih =>
    rw [Nat.succ_add, base3Word_succ, base3Word_succ, List.cons_append, ih (n / 3),
      Nat.div_div_eq_div_mul, ← pow_succ']

/-- The low `r` base-$3$ digits of `n % 3 ^ r` agree with those of `n`. -/
@[simp, grind =] theorem base3Word_mod (r n : ℕ) : base3Word r (n % 3 ^ r) = base3Word r n := by
  induction r generalizing n with
  | zero => rfl
  | succ r ih =>
    simp only [base3Word_succ, pow_succ']
    have hmod : (n % (3 * 3 ^ r)) % 3 = n % 3 := Nat.mod_mul_right_mod n 3 (3 ^ r)
    have hdiv : (n % (3 * 3 ^ r)) / 3 = (n / 3) % 3 ^ r := Nat.mod_mul_right_div_self n 3 (3 ^ r)
    have hfin : Fin.ofNat 3 (n % (3 * 3 ^ r)) = Fin.ofNat 3 n := Fin.ext hmod
    rw [hfin, hdiv, ih (n / 3)]

/-- The `n`-th symbol $T(t)[n]$ of the finite Toeplitz word specified by `t : List StewartPattern`,
computed by running `stewartDFAO` on `List.zip t (base3Word t.length n)`. -/
def stewartGet (t : List StewartPattern) (n : ℕ) : StewartSymbol :=
  stewartDFAO.output (stewartDFAO.eval (List.zip t (base3Word t.length n)))

/-- Definitional unfolding of `stewartGet`. -/
theorem stewartGet_def (t : List StewartPattern) (n : ℕ) :
    stewartGet t n =
      stewartDFAO.output (stewartDFAO.eval (List.zip t (base3Word t.length n))) := rfl

/-- The finite Toeplitz word $T(t)$ of length $3^{|t|}$ specified by `t : List StewartPattern`. -/
def stewartWord (t : List StewartPattern) : List StewartSymbol :=
  (List.range (3 ^ t.length)).map (stewartGet t)

/-- Definitional unfolding of `stewartWord`. -/
theorem stewartWord_def (t : List StewartPattern) :
    stewartWord t = (List.range (3 ^ t.length)).map (stewartGet t) := rfl

@[simp, grind =] theorem length_stewartWord (t : List StewartPattern) :
    (stewartWord t).length = 3 ^ t.length := by simp [stewartWord]
@[simp, grind =] theorem getElem_stewartWord (t : List StewartPattern) (n : ℕ)
    (hn : n < (stewartWord t).length) : (stewartWord t)[n] = stewartGet t n := by simp [stewartWord]

/-- The $3$-state Stewart DFAO `stewartDFAO` computes the `n`-th symbol `(stewartWord t)[n]` of the
finite Toeplitz word $T(t)$ on the paired input `List.zip t (base3Word t.length n)`. -/
theorem stewartDFAO_eval_eq_stewartWord_getElem (t : List StewartPattern) (n : ℕ)
    (hn : n < (stewartWord t).length) :
    stewartDFAO.output (stewartDFAO.eval (List.zip t (base3Word t.length n))) =
      (stewartWord t)[n] := by rw [getElem_stewartWord t n hn, stewartGet_def]

@[simp, grind =] theorem stewartGet_nil (n : ℕ) : stewartGet [] n = .hole := by simp [stewartGet]
@[simp, grind =] theorem stewartWord_nil : stewartWord [] = [.hole] := by simp [stewartWord]
@[simp, grind =] theorem stewartGet_singleton (g : StewartPattern) (n : ℕ) :
    stewartGet [g] n = g.patternGet (Fin.ofNat 3 n) := by simp [stewartGet]
@[simp, grind =] theorem stewartWord_singleton (g : StewartPattern) :
    stewartWord [g] = g.patternWord := by
  simp only [stewartWord, List.length_singleton, pow_one, show List.range 3 = [0, 1, 2] from rfl,
    List.map_cons, List.map_nil, stewartGet_singleton]; rfl

/-- `stewartGet t` is periodic with period $3^{|t|}$. -/
@[simp, grind =] theorem stewartGet_mod (t : List StewartPattern) (n : ℕ) :
    stewartGet t (n % 3 ^ t.length) = stewartGet t n := by simp [stewartGet, base3Word_mod]

/-- First-letter recursive formula for `stewartGet (g :: t) n`: if `n % 3 = g.holePos`, the hole is
substituted by `stewartGet t (n / 3)`; otherwise it resolves to `g.patternGet (Fin.ofNat 3 n)`. -/
theorem stewartGet_cons (g : StewartPattern) (t : List StewartPattern) (n : ℕ) :
    stewartGet (g :: t) n =
      if n % 3 = (g.holePos : ℕ) then stewartGet t (n / 3)
      else g.patternGet (Fin.ofNat 3 n) := by
  simp only [stewartGet, List.length_cons, base3Word_succ, List.zip_cons_cons,
    TauCeti.DFAO.eval_cons, stewartDFAO_start, stewartDFAO_step_hole, stewartDFAO_output]
  have hiff : n % 3 = (g.holePos : ℕ) ↔ Fin.ofNat 3 n = g.holePos := by rw [Fin.ext_iff]; rfl
  split_ifs with h
  · rw [hiff.mp h, g.patternGet_holePos, TauCeti.DFAO.eval_eq_evalFrom, stewartDFAO_start]
  · exact stewartDFAO_evalFrom_of_isBoolean ((g.isBoolean_patternGet_iff _).mpr (mt hiff.mpr h)) _

/-- The unique index in $\{0, \dots, 3^{|t|} - 1\}$ at which $T(t)$ contains `.hole` (`?`), given
by $\sum_{0 \le i < |t|} \mathrm{holePos}(t_i) \cdot 3^i$. -/
def holeIndex : List StewartPattern → ℕ
  | [] => 0 | g :: t => (g.holePos : ℕ) + 3 * holeIndex t

@[simp, grind =] theorem holeIndex_nil : holeIndex [] = 0 := rfl
@[simp, grind =] theorem holeIndex_cons (g : StewartPattern) (t : List StewartPattern) :
    holeIndex (g :: t) = (g.holePos : ℕ) + 3 * holeIndex t := rfl
/-- The hole index of a single Stewart pattern `[g]` is `(g.holePos : ℕ)`. -/
@[grind =] theorem holeIndex_singleton (g : StewartPattern) :
    holeIndex [g] = (g.holePos : ℕ) := by simp [holeIndex]

/-- The hole index of `t` satisfies `holeIndex t < 3 ^ t.length`. -/
theorem holeIndex_lt (t : List StewartPattern) : holeIndex t < 3 ^ t.length := by
  induction t with
  | nil => simp
  | cons g t ih =>
    have hg : (g.holePos : ℕ) < 3 := g.holePos.isLt
    simp only [holeIndex_cons, List.length_cons, pow_succ]; omega

/-- Hole index of a concatenated pattern sequence `t₁ ++ t₂`. -/
theorem holeIndex_append (t₁ t₂ : List StewartPattern) :
    holeIndex (t₁ ++ t₂) = holeIndex t₁ + 3 ^ t₁.length * holeIndex t₂ := by
  induction t₁ with
  | nil => simp
  | cons g t₁ ih =>
    simp only [List.cons_append, holeIndex_cons, ih, List.length_cons, pow_succ',
      Nat.mul_add, Nat.mul_assoc]; omega

/-- The symbol of $T(t)$ at `holeIndex t` is `.hole`. -/
@[simp, grind =] theorem stewartGet_holeIndex (t : List StewartPattern) :
    stewartGet t (holeIndex t) = .hole := by
  induction t with
  | nil => simp
  | cons g t ih =>
    rw [stewartGet_cons, holeIndex_cons]
    have hg : (g.holePos : ℕ) < 3 := g.holePos.isLt
    have hmod : ((g.holePos : ℕ) + 3 * holeIndex t) % 3 = (g.holePos : ℕ) := by omega
    have hdiv : ((g.holePos : ℕ) + 3 * holeIndex t) / 3 = holeIndex t := by omega
    simp [hmod, hdiv, ih]

/-- For any `n : ℕ`, `stewartGet t n = .hole` if and only if `n % 3 ^ t.length = holeIndex t`. -/
theorem stewartGet_eq_hole_iff_mod (t : List StewartPattern) (n : ℕ) :
    stewartGet t n = .hole ↔ n % 3 ^ t.length = holeIndex t := by
  induction t generalizing n with
  | nil => simp [Nat.mod_one n]
  | cons g t ih =>
    rw [stewartGet_cons, List.length_cons, pow_succ', holeIndex_cons]
    have hg : (g.holePos : ℕ) < 3 := g.holePos.isLt
    have hlt : holeIndex t < 3 ^ t.length := holeIndex_lt t
    have hmod3 : (n % (3 * 3 ^ t.length)) % 3 = n % 3 := Nat.mod_mul_right_mod n 3 (3 ^ t.length)
    have hdiv3 : (n % (3 * 3 ^ t.length)) / 3 = (n / 3) % 3 ^ t.length :=
      Nat.mod_mul_right_div_self n 3 (3 ^ t.length)
    split_ifs with h
    · rw [ih (n / 3)]; have := Nat.div_add_mod (n % (3 * 3 ^ t.length)) 3; omega
    · have hne : g.patternGet (Fin.ofNat 3 n) ≠ .hole := by
        rw [ne_eq, g.patternGet_eq_hole_iff, Fin.ext_iff]; exact h
      exact ⟨fun hEq ↦ absurd hEq hne, fun hEq ↦ by omega⟩

/-- Within `n < 3 ^ t.length`, `stewartGet t n = .hole` if and only if `n = holeIndex t`. -/
@[simp, grind =] theorem stewartGet_eq_hole_iff {t : List StewartPattern} {n : ℕ}
    (hn : n < 3 ^ t.length) : stewartGet t n = .hole ↔ n = holeIndex t := by
  rw [stewartGet_eq_hole_iff_mod, Nat.mod_eq_of_lt hn]

/-- Within `n < 3 ^ t.length`, `stewartGet t n` is boolean if and only if `n ≠ holeIndex t`. -/
@[grind =] theorem isBoolean_stewartGet_iff {t : List StewartPattern} {n : ℕ}
    (hn : n < 3 ^ t.length) : (stewartGet t n).isBoolean = true ↔ n ≠ holeIndex t := by
  rw [StewartSymbol.isBoolean_eq_true_iff, ne_eq, stewartGet_eq_hole_iff hn]

/-- Fundamental block-substitution formula for `stewartGet (t₁ ++ t₂) n`. -/
theorem stewartGet_append (t₁ t₂ : List StewartPattern) (n : ℕ) :
    stewartGet (t₁ ++ t₂) n =
      if n % 3 ^ t₁.length = holeIndex t₁ then stewartGet t₂ (n / 3 ^ t₁.length)
      else stewartGet t₁ (n % 3 ^ t₁.length) := by
  induction t₁ generalizing n with
  | nil => simp [Nat.mod_one n]
  | cons g t₁ ih =>
    rw [List.cons_append, stewartGet_cons, stewartGet_cons, List.length_cons, pow_succ',
      holeIndex_cons]
    have hg : (g.holePos : ℕ) < 3 := g.holePos.isLt
    have hlt : holeIndex t₁ < 3 ^ t₁.length := holeIndex_lt t₁
    have hmod3 : (n % (3 * 3 ^ t₁.length)) % 3 = n % 3 := Nat.mod_mul_right_mod n 3 (3 ^ t₁.length)
    have hdiv3 : (n % (3 * 3 ^ t₁.length)) / 3 = (n / 3) % 3 ^ t₁.length :=
      Nat.mod_mul_right_div_self n 3 (3 ^ t₁.length)
    have hfin : Fin.ofNat 3 (n % (3 * 3 ^ t₁.length)) = Fin.ofNat 3 n := Fin.ext hmod3
    rw [hmod3, hfin]
    split_ifs with h h2 h2
    · rw [ih (n / 3), Nat.div_div_eq_div_mul]
      have h3 : (n / 3) % 3 ^ t₁.length = holeIndex t₁ := by omega
      simp [h3]
    · rw [ih (n / 3), hdiv3, stewartGet_mod]
      have h3 : (n / 3) % 3 ^ t₁.length ≠ holeIndex t₁ := by
        have := Nat.div_add_mod (n % (3 * 3 ^ t₁.length)) 3; omega
      simp [h3]
    · exfalso; omega
    · rfl

/-- Pointwise recursive characterization of $T(tg)$ on appending a single pattern `g`. -/
theorem stewartGet_concat (t : List StewartPattern) (g : StewartPattern) (n : ℕ) :
    stewartGet (t ++ [g]) n =
      if n % 3 ^ t.length = holeIndex t then g.patternGet (Fin.ofNat 3 (n / 3 ^ t.length))
      else stewartGet t (n % 3 ^ t.length) := by
  rw [stewartGet_append, stewartGet_singleton]

/-- Indexing characterization of `(stewartWord (t ++ [g]))[n]`. -/
theorem getElem_stewartWord_concat (t : List StewartPattern) (g : StewartPattern) {n : ℕ}
    (hn : n < (stewartWord (t ++ [g])).length) :
    (stewartWord (t ++ [g]))[n] =
      if n % 3 ^ t.length = holeIndex t then g.patternGet (Fin.ofNat 3 (n / 3 ^ t.length))
      else (stewartWord t)[n % 3 ^ t.length]'(by
        rw [length_stewartWord]; exact Nat.mod_lt n (Nat.pow_pos (by decide))) := by
  rw [getElem_stewartWord, stewartGet_concat, getElem_stewartWord]

/-- Replaces successive `.hole` symbols in `y` from left to right using the entries of `rep`. -/
def replaceHoles : List StewartSymbol → List StewartSymbol → List StewartSymbol
  | [], _ => []
  | .hole :: ys, [] => .hole :: replaceHoles ys []
  | .hole :: ys, r :: rs => r :: replaceHoles ys rs
  | .zero :: ys, rs => .zero :: replaceHoles ys rs
  | .one :: ys, rs => .one :: replaceHoles ys rs

@[simp] theorem replaceHoles_nil_left (rep : List StewartSymbol) : replaceHoles [] rep = [] := rfl
@[simp] theorem replaceHoles_zero_cons (ys rep : List StewartSymbol) :
    replaceHoles (.zero :: ys) rep = .zero :: replaceHoles ys rep := rfl
@[simp] theorem replaceHoles_one_cons (ys rep : List StewartSymbol) :
    replaceHoles (.one :: ys) rep = .one :: replaceHoles ys rep := rfl
@[simp] theorem replaceHoles_hole_cons_cons (ys : List StewartSymbol) (r : StewartSymbol)
    (rs : List StewartSymbol) :
    replaceHoles (.hole :: ys) (r :: rs) = r :: replaceHoles ys rs := rfl

private theorem replaceHoles_append_of_isBoolean {a b rep : List StewartSymbol}
    (ha : IsBooleanWord a) : replaceHoles (a ++ b) rep = a ++ replaceHoles b rep := by
  induction a with
  | nil => rfl
  | cons s a ih =>
    simp only [isBooleanWord_cons] at ha
    cases s with
    | zero => simpa using ih ha.2
    | one => simpa using ih ha.2
    | hole => simp at ha

private theorem replaceHoles_block {a b rest : List StewartSymbol} (ha : IsBooleanWord a)
    (hb : IsBooleanWord b) (r : StewartSymbol) (rs : List StewartSymbol) :
    replaceHoles ((a ++ [.hole] ++ b) ++ rest) (r :: rs) =
      (a ++ [r] ++ b) ++ replaceHoles rest rs := by
  rw [List.append_assoc, List.append_assoc, replaceHoles_append_of_isBoolean ha,
    List.singleton_append, replaceHoles_hole_cons_cons, replaceHoles_append_of_isBoolean hb]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem stewartWord_split_hole (t : List StewartPattern) :
    ∃ a b : List StewartSymbol, IsBooleanWord a ∧ IsBooleanWord b ∧ a.length = holeIndex t ∧
      stewartWord t = a ++ [.hole] ++ b ∧ a.length + 1 + b.length = 3 ^ t.length := by
  have hlt : holeIndex t < (stewartWord t).length := by
    rw [length_stewartWord]; exact holeIndex_lt t
  let a := (stewartWord t).take (holeIndex t); let b := (stewartWord t).drop (holeIndex t + 1)
  have hal : a.length = holeIndex t := by
    rw [List.length_take, length_stewartWord, Nat.min_eq_left (holeIndex_lt t).le]
  have hsplit : stewartWord t = a ++ [.hole] ++ b := by
    have h1 := List.take_append_getElem (i := holeIndex t) hlt
    have hget : (stewartWord t)[holeIndex t] = .hole := by
      rw [getElem_stewartWord, stewartGet_holeIndex]
    calc stewartWord t = (stewartWord t).take (holeIndex t + 1) ++ b :=
          (List.take_append_drop _ _).symm
      _ = a ++ [.hole] ++ b := by rw [← h1, hget]
  have hlen : a.length + 1 + b.length = 3 ^ t.length := by
    have h := congrArg List.length hsplit
    simp only [List.length_append, List.length_singleton, length_stewartWord] at h; omega
  refine ⟨a, b, ?_, ?_, hal, hsplit, hlen⟩
  · intro s hs; rcases List.mem_iff_getElem.mp hs with ⟨k, hk, rfl⟩
    rw [List.getElem_take, getElem_stewartWord]
    exact (isBoolean_stewartGet_iff (lt_trans (by omega) (holeIndex_lt t))).mpr (by omega)
  · intro s hs; rcases List.mem_iff_getElem.mp hs with ⟨k, hk, rfl⟩
    rw [List.getElem_drop, getElem_stewartWord]
    exact (isBoolean_stewartGet_iff (by omega : holeIndex t + 1 + k < 3 ^ t.length)).mpr (by omega)

/-- Inductive block-replacement characterization of $T(tg)$ (`fici-arxiv.tex`, Section 3):
$T(tg)$ is obtained from $T(t)^3$ by replacing its three `.hole` symbols in order by $T(g)$. -/
theorem stewartWord_concat_eq_replaceHoles (t : List StewartPattern) (g : StewartPattern) :
    stewartWord (t ++ [g]) =
      replaceHoles (List.replicate 3 (stewartWord t)).flatten (stewartWord [g]) := by
  rcases stewartWord_split_hole t with ⟨a, b, ha, hb, hal, hsplit, hlen⟩
  let blk (s : StewartSymbol) : List StewartSymbol := a ++ [s] ++ b
  have hrep : replaceHoles (List.replicate 3 (stewartWord t)).flatten (stewartWord [g]) =
      blk (g.patternGet 0) ++ blk (g.patternGet 1) ++ blk (g.patternGet 2) := by
    rw [List.replicate_succ, List.replicate_succ, List.replicate_succ, List.replicate_zero,
      List.flatten_cons, List.flatten_cons, List.flatten_cons, List.flatten_nil, List.append_nil,
      stewartWord_singleton, StewartPattern.patternWord_def, hsplit,
      replaceHoles_block ha hb, replaceHoles_block ha hb]
    have hlast : replaceHoles (a ++ [.hole] ++ b) [g.patternGet 2] = blk (g.patternGet 2) := by
      simpa [blk] using replaceHoles_block ha hb (rest := []) (g.patternGet 2) []
    rw [hlast]; simp only [blk, List.append_assoc]
  rw [hrep]
  have hL : 0 < 3 ^ t.length := Nat.pow_pos (by decide)
  have hblk_len (s : StewartSymbol) : (blk s).length = 3 ^ t.length := by
    simp only [blk, List.length_append, List.length_singleton]; exact hlen
  have hlen_rhs : (blk (g.patternGet 0) ++ blk (g.patternGet 1) ++ blk (g.patternGet 2)).length =
      3 ^ (t ++ [g]).length := by
    simp only [List.length_append, hblk_len, List.length_singleton, pow_succ']; omega
  refine List.ext_getElem (by rw [length_stewartWord, hlen_rhs]) fun n hn₁ _ ↦ ?_
  rw [length_stewartWord, List.length_append, List.length_singleton] at hn₁
  rw [getElem_stewartWord_concat t g (by simpa [length_stewartWord] using hn₁)]
  have hr : n % 3 ^ t.length < 3 ^ t.length := Nat.mod_lt n hL
  have hdiv_mod : 3 ^ t.length * (n / 3 ^ t.length) + n % 3 ^ t.length = n :=
    Nat.div_add_mod n (3 ^ t.length)
  have hq_lt : n / 3 ^ t.length < 3 := by rw [pow_succ] at hn₁; exact Nat.div_lt_of_lt_mul hn₁
  have hblk (s : StewartSymbol) :
      (blk s)[n % 3 ^ t.length]'(by rw [hblk_len]; exact hr) =
        if n % 3 ^ t.length = holeIndex t then s
        else (stewartWord t)[n % 3 ^ t.length]'(by rw [length_stewartWord]; exact hr) := by
    rcases lt_trichotomy (n % 3 ^ t.length) a.length with hlt | heq | hgt
    · have h1 : (blk s)[n % 3 ^ t.length]'(by rw [hblk_len]; exact hr) = a[n % 3 ^ t.length] := by
        simp only [blk, List.append_assoc]; exact List.getElem_append_left hlt
      have h2 : (stewartWord t)[n % 3 ^ t.length]'(by rw [length_stewartWord]; exact hr) =
          a[n % 3 ^ t.length] := by
        simp only [hsplit, List.append_assoc]; exact List.getElem_append_left hlt
      rw [h1, h2]; simp [hal ▸ hlt.ne]
    · have h1 : (blk s)[n % 3 ^ t.length]'(by rw [hblk_len]; exact hr) = s := by
        simp only [blk, List.append_assoc, heq]; rw [List.getElem_append_right le_rfl]; simp
      rw [h1]; simp [hal ▸ heq]
    · have h1 : (blk s)[n % 3 ^ t.length]'(by rw [hblk_len]; exact hr) =
          b[n % 3 ^ t.length - (a ++ [s]).length]'(by simp; omega) :=
        List.getElem_append_right (by simp; omega)
      have h2 : (stewartWord t)[n % 3 ^ t.length]'(by rw [length_stewartWord]; exact hr) =
          b[n % 3 ^ t.length - (a ++ [StewartSymbol.hole]).length]'(by simp; omega) := by
        simp only [hsplit]; exact List.getElem_append_right (by simp; omega)
      rw [h1, h2]; simp [hal ▸ hgt.ne']
  change (if n % 3 ^ t.length = holeIndex t then g.patternGet (Fin.ofNat 3 (n / 3 ^ t.length))
      else (stewartWord t)[n % 3 ^ t.length]'(by rw [length_stewartWord]; exact hr)) = _
  match hq : n / 3 ^ t.length with
  | 0 =>
    rw [hq] at hdiv_mod
    have hnr : n = n % 3 ^ t.length := by omega
    rw [List.getElem_append_left (by rw [List.length_append, hblk_len, hblk_len]; omega),
      List.getElem_append_left (by rw [hblk_len]; omega)]
    refine (hblk (g.patternGet 0)).symm.trans ?_; congr 1; exact hnr.symm
  | 1 =>
    rw [hq] at hdiv_mod
    have hnr : n - 3 ^ t.length = n % 3 ^ t.length := by omega
    rw [List.getElem_append_left (by rw [List.length_append, hblk_len, hblk_len]; omega),
      List.getElem_append_right (by rw [hblk_len]; omega)]
    simp only [hblk_len, hnr]; exact (hblk (g.patternGet 1)).symm
  | 2 =>
    rw [hq] at hdiv_mod
    have hnr : n - 2 * 3 ^ t.length = n % 3 ^ t.length := by omega
    rw [List.getElem_append_right (by rw [List.length_append, hblk_len, hblk_len]; omega)]
    simp only [List.length_append, hblk_len,
      show 3 ^ t.length + 3 ^ t.length = 2 * 3 ^ t.length by omega, hnr]
    exact (hblk (g.patternGet 2)).symm
  | _ + 3 => omega

/-- Explicit evaluation of $T(\texttt{af}) = \texttt{01?011010}$. -/
theorem stewartWord_a_f :
    stewartWord [.a, .f] = [.zero, .one, .hole, .zero, .one, .one, .zero, .one, .zero] := by
  have hr : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := rfl
  simp only [stewartWord, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reducePow, hr,
    List.map_cons, List.map_nil, stewartGet_cons, stewartGet_nil]; decide

/-- Explicit evaluation of $T(\texttt{afe}) = \texttt{01?011010010011010011011010}$. -/
theorem stewartWord_a_f_e :
    stewartWord [.a, .f, .e] =
      [.zero, .one, .hole, .zero, .one, .one, .zero, .one, .zero,
       .zero, .one, .zero, .zero, .one, .one, .zero, .one, .zero,
       .zero, .one, .one, .zero, .one, .one, .zero, .one, .zero] := by
  have hr : List.range 27 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
      18, 19, 20, 21, 22, 23, 24, 25, 26] := rfl
  simp only [stewartWord, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reducePow, hr,
    List.map_cons, List.map_nil, stewartGet_cons, stewartGet_nil]; decide

end Papers.arxiv_2112_12125
