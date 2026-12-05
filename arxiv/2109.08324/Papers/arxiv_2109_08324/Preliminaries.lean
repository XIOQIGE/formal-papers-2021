module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miikka Vilander, "Games for Succinctness of Regular Expressions", arXiv:2109.08324 (v1),
https://arxiv.org/abs/2109.08324 (also published in EPTCS 346, 2021, pp. 258-272,
doi:10.4204/EPTCS.346.17). Original paper copyright (c) 2021 Miikka Vilander, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Computability.RegularExpressions

import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Regular Expressions, Generalized Regular Expressions, and RE over Star-Free Expressions

This module formalizes the syntax, language semantics, syntax-tree size, star count, language
separation, exponential tower function, and word splits from Section 2 of Miikka Vilander,
*Games for Succinctness of Regular Expressions* (`arXiv:2109.08324v1`).

All declarations live in `Papers.arxiv_2109_08324`.

## Main declarations

- `reSize`, `reStarCount`: syntax-tree size and star count of Mathlib's `RegularExpression`.
- `GeneralizedRegularExpression`: generalized regular expressions (GRE) over an alphabet `α`, with
  `matches'`, `size`, `starCount`, `inter`, `IsStarFree`, and `IsReOverStarFree`.
- `LanguageSeparates`: predicate that a language `L` separates `A` from `B` (`A ⊆ L` and
  `B ⊆ Lᶜ`).
- `tower`: the base-2 exponential tower `tower 0 = 1`, `tower (n + 1) = 2 ^ tower n`.
- `splitsN`, `wordSplits`: the sets of `n`-splits and arbitrary finite splits of a word.

## Source correspondence

Corresponds to Section 2 of `regame.tex`:
- Regular expressions (`RegularExpression`), generalized regular expressions
  (`GeneralizedRegularExpression`), star-free expressions (`IsStarFree`), and RE over star-free
  expressions (`IsReOverStarFree`).
- Definition 2.1 (size of a GRE): `GeneralizedRegularExpression.size`, `reSize`.
- Definition 2.2 (separation): `LanguageSeparates`.
- Tower function (`tower`) and word splits (`splitsN`, `wordSplits`).
-/

@[expose] public section

namespace Papers.arxiv_2109_08324

open scoped Computability

section RegExprSize

variable {α : Type*}

/-- The syntax-tree size (reverse Polish length) of a regular expression:
atomic expressions have size `1`, `star` adds `1`, and binary operations add `1` to the sum of
their subexpression sizes. -/
def reSize : RegularExpression α → ℕ
  | 0 => 1
  | 1 => 1
  | .char _ => 1
  | P + Q => reSize P + reSize Q + 1
  | P * Q => reSize P + reSize Q + 1
  | .star P => reSize P + 1

lemma reSize_def (R : RegularExpression α) :
    reSize R = match R with
      | 0 => 1
      | 1 => 1
      | .char _ => 1
      | P + Q => reSize P + reSize Q + 1
      | P * Q => reSize P + reSize Q + 1
      | .star P => reSize P + 1 := by cases R <;> rfl

@[simp, grind =] lemma reSize_zero : reSize (0 : RegularExpression α) = 1 := rfl
@[simp, grind =] lemma reSize_one : reSize (1 : RegularExpression α) = 1 := rfl
@[simp, grind =] lemma reSize_char (a : α) : reSize (RegularExpression.char a) = 1 := rfl
@[simp, grind =] lemma reSize_add (P Q : RegularExpression α) :
    reSize (P + Q) = reSize P + reSize Q + 1 := rfl
@[simp, grind =] lemma reSize_mul (P Q : RegularExpression α) :
    reSize (P * Q) = reSize P + reSize Q + 1 := rfl
@[simp, grind =] lemma reSize_star (P : RegularExpression α) :
    reSize (RegularExpression.star P) = reSize P + 1 := rfl

/-- Every regular expression has positive syntax-tree size. -/
theorem reSize_pos (R : RegularExpression α) : 0 < reSize R := by
  cases R <;> simp [reSize]

/-- The number of Kleene star operators occurring in a regular expression. -/
def reStarCount : RegularExpression α → ℕ
  | 0 => 0
  | 1 => 0
  | .char _ => 0
  | P + Q => reStarCount P + reStarCount Q
  | P * Q => reStarCount P + reStarCount Q
  | .star P => reStarCount P + 1

lemma reStarCount_def (R : RegularExpression α) :
    reStarCount R = match R with
      | 0 => 0
      | 1 => 0
      | .char _ => 0
      | P + Q => reStarCount P + reStarCount Q
      | P * Q => reStarCount P + reStarCount Q
      | .star P => reStarCount P + 1 := by cases R <;> rfl

@[simp, grind =] lemma reStarCount_zero : reStarCount (0 : RegularExpression α) = 0 := rfl
@[simp, grind =] lemma reStarCount_one : reStarCount (1 : RegularExpression α) = 0 := rfl
@[simp, grind =] lemma reStarCount_char (a : α) :
    reStarCount (RegularExpression.char a) = 0 := rfl
@[simp, grind =] lemma reStarCount_add (P Q : RegularExpression α) :
    reStarCount (P + Q) = reStarCount P + reStarCount Q := rfl
@[simp, grind =] lemma reStarCount_mul (P Q : RegularExpression α) :
    reStarCount (P * Q) = reStarCount P + reStarCount Q := rfl
@[simp, grind =] lemma reStarCount_star (P : RegularExpression α) :
    reStarCount (RegularExpression.star P) = reStarCount P + 1 := rfl

/-- The number of stars in a regular expression is strictly smaller than its syntax-tree size. -/
theorem reStarCount_lt_reSize (R : RegularExpression α) : reStarCount R < reSize R := by
  induction R with
  | zero => simp
  | epsilon => simp
  | char _ => simp
  | plus P Q ihP ihQ =>
    change reStarCount P + reStarCount Q < reSize P + reSize Q + 1
    omega
  | comp P Q ihP ihQ =>
    change reStarCount P + reStarCount Q < reSize P + reSize Q + 1
    omega
  | star P ihP =>
    change reStarCount P + 1 < reSize P + 1
    omega

/-- The number of stars in a regular expression is at most its syntax-tree size. -/
theorem reStarCount_le_reSize (R : RegularExpression α) : reStarCount R ≤ reSize R :=
  le_of_lt (reStarCount_lt_reSize R)

end RegExprSize

/-- Generalized regular expressions (GRE) over an alphabet `α`, extending regular expressions with
a complement operator `neg`. -/
inductive GeneralizedRegularExpression (α : Type*) : Type _
  | zero : GeneralizedRegularExpression α
  | epsilon : GeneralizedRegularExpression α
  | char : α → GeneralizedRegularExpression α
  | plus : GeneralizedRegularExpression α → GeneralizedRegularExpression α →
      GeneralizedRegularExpression α
  | comp : GeneralizedRegularExpression α → GeneralizedRegularExpression α →
      GeneralizedRegularExpression α
  | star : GeneralizedRegularExpression α → GeneralizedRegularExpression α
  | neg : GeneralizedRegularExpression α → GeneralizedRegularExpression α

namespace GeneralizedRegularExpression

variable {α : Type*}

instance : Inhabited (GeneralizedRegularExpression α) := ⟨zero⟩
instance : Zero (GeneralizedRegularExpression α) := ⟨zero⟩
instance : One (GeneralizedRegularExpression α) := ⟨epsilon⟩
instance : Add (GeneralizedRegularExpression α) := ⟨plus⟩
instance : Mul (GeneralizedRegularExpression α) := ⟨comp⟩

lemma zero_eq : (zero : GeneralizedRegularExpression α) = 0 := rfl
lemma epsilon_eq : (epsilon : GeneralizedRegularExpression α) = 1 := rfl
lemma plus_eq (P Q : GeneralizedRegularExpression α) : plus P Q = P + Q := rfl
lemma comp_eq (P Q : GeneralizedRegularExpression α) : comp P Q = P * Q := rfl

/-- Intersection shorthand `R₁ ∩ R₂ := ¬(¬R₁ ∪ ¬R₂)` for generalized regular expressions. -/
def inter (P Q : GeneralizedRegularExpression α) : GeneralizedRegularExpression α :=
  neg (neg P + neg Q)

lemma inter_def (P Q : GeneralizedRegularExpression α) :
    P.inter Q = neg (neg P + neg Q) := rfl

/-- The formal language `L(R) : Language α` defined by a generalized regular expression `R`. -/
def matches' : GeneralizedRegularExpression α → Language α
  | zero => 0
  | epsilon => 1
  | char a => {[a]}
  | plus P Q => P.matches' + Q.matches'
  | comp P Q => P.matches' * Q.matches'
  | star P => P.matches'∗
  | neg P => (P.matches')ᶜ

lemma matches'_def (R : GeneralizedRegularExpression α) :
    R.matches' = match R with
      | zero => 0
      | epsilon => 1
      | char a => {[a]}
      | plus P Q => P.matches' + Q.matches'
      | comp P Q => P.matches' * Q.matches'
      | star P => P.matches'∗
      | neg P => (P.matches')ᶜ := by cases R <;> rfl

@[simp, grind =] lemma matches'_zero : (0 : GeneralizedRegularExpression α).matches' = 0 := rfl
@[simp, grind =] lemma matches'_one : (1 : GeneralizedRegularExpression α).matches' = 1 := rfl
@[simp, grind =] lemma matches'_char (a : α) : (char a).matches' = {[a]} := rfl
@[simp, grind =] lemma matches'_add (P Q : GeneralizedRegularExpression α) :
    (P + Q).matches' = P.matches' + Q.matches' := rfl
@[simp, grind =] lemma matches'_mul (P Q : GeneralizedRegularExpression α) :
    (P * Q).matches' = P.matches' * Q.matches' := rfl
@[simp, grind =] lemma matches'_star (P : GeneralizedRegularExpression α) :
    (star P).matches' = P.matches'∗ := rfl
@[simp, grind =] lemma matches'_neg (P : GeneralizedRegularExpression α) :
    (neg P).matches' = (P.matches')ᶜ := rfl

@[simp, grind =] lemma matches'_inter (P Q : GeneralizedRegularExpression α) :
    (P.inter Q).matches' = P.matches' ⊓ Q.matches' := by
  ext w
  simp [inter]

/-- The syntax-tree size (reverse Polish length) of a generalized regular expression. -/
def size : GeneralizedRegularExpression α → ℕ
  | zero => 1
  | epsilon => 1
  | char _ => 1
  | plus P Q => P.size + Q.size + 1
  | comp P Q => P.size + Q.size + 1
  | star P => P.size + 1
  | neg P => P.size + 1

lemma size_def (R : GeneralizedRegularExpression α) :
    R.size = match R with
      | zero => 1
      | epsilon => 1
      | char _ => 1
      | plus P Q => P.size + Q.size + 1
      | comp P Q => P.size + Q.size + 1
      | star P => P.size + 1
      | neg P => P.size + 1 := by cases R <;> rfl

@[simp, grind =] lemma size_zero : (0 : GeneralizedRegularExpression α).size = 1 := rfl
@[simp, grind =] lemma size_one : (1 : GeneralizedRegularExpression α).size = 1 := rfl
@[simp, grind =] lemma size_char (a : α) : (char a).size = 1 := rfl
@[simp, grind =] lemma size_add (P Q : GeneralizedRegularExpression α) :
    (P + Q).size = P.size + Q.size + 1 := rfl
@[simp, grind =] lemma size_mul (P Q : GeneralizedRegularExpression α) :
    (P * Q).size = P.size + Q.size + 1 := rfl
@[simp, grind =] lemma size_star (P : GeneralizedRegularExpression α) :
    (star P).size = P.size + 1 := rfl
@[simp, grind =] lemma size_neg (P : GeneralizedRegularExpression α) :
    (neg P).size = P.size + 1 := rfl

/-- Every generalized regular expression has positive syntax-tree size. -/
theorem size_pos (R : GeneralizedRegularExpression α) : 0 < R.size := by
  cases R <;> simp [size]

/-- The number of Kleene star operators occurring in a generalized regular expression. -/
def starCount : GeneralizedRegularExpression α → ℕ
  | zero => 0
  | epsilon => 0
  | char _ => 0
  | plus P Q => P.starCount + Q.starCount
  | comp P Q => P.starCount + Q.starCount
  | star P => P.starCount + 1
  | neg P => P.starCount

lemma starCount_def (R : GeneralizedRegularExpression α) :
    R.starCount = match R with
      | zero => 0
      | epsilon => 0
      | char _ => 0
      | plus P Q => P.starCount + Q.starCount
      | comp P Q => P.starCount + Q.starCount
      | star P => P.starCount + 1
      | neg P => P.starCount := by cases R <;> rfl

@[simp, grind =] lemma starCount_zero : (0 : GeneralizedRegularExpression α).starCount = 0 := rfl
@[simp, grind =] lemma starCount_one : (1 : GeneralizedRegularExpression α).starCount = 0 := rfl
@[simp, grind =] lemma starCount_char (a : α) : (char a).starCount = 0 := rfl
@[simp, grind =] lemma starCount_add (P Q : GeneralizedRegularExpression α) :
    (P + Q).starCount = P.starCount + Q.starCount := rfl
@[simp, grind =] lemma starCount_mul (P Q : GeneralizedRegularExpression α) :
    (P * Q).starCount = P.starCount + Q.starCount := rfl
@[simp, grind =] lemma starCount_star (P : GeneralizedRegularExpression α) :
    (star P).starCount = P.starCount + 1 := rfl
@[simp, grind =] lemma starCount_neg (P : GeneralizedRegularExpression α) :
    (neg P).starCount = P.starCount := rfl

/-- The number of stars in a generalized regular expression is strictly smaller than its size. -/
theorem starCount_lt_size (R : GeneralizedRegularExpression α) : R.starCount < R.size := by
  induction R with
  | zero => simp [zero_eq]
  | epsilon => simp [epsilon_eq]
  | char _ => simp
  | plus P Q ihP ihQ =>
    change P.starCount + Q.starCount < P.size + Q.size + 1
    omega
  | comp P Q ihP ihQ =>
    change P.starCount + Q.starCount < P.size + Q.size + 1
    omega
  | star P ihP =>
    change P.starCount + 1 < P.size + 1
    omega
  | neg P ihP =>
    change P.starCount < P.size + 1
    omega

/-- The number of stars in a generalized regular expression is at most its size. -/
theorem starCount_le_size (R : GeneralizedRegularExpression α) : R.starCount ≤ R.size :=
  le_of_lt R.starCount_lt_size

/-- Canonical embedding of a `RegularExpression` into `GeneralizedRegularExpression`. -/
def ofRegularExpression : RegularExpression α → GeneralizedRegularExpression α
  | 0 => 0
  | 1 => 1
  | .char a => char a
  | .plus P Q => ofRegularExpression P + ofRegularExpression Q
  | .comp P Q => ofRegularExpression P * ofRegularExpression Q
  | .star P => star (ofRegularExpression P)

@[simp, grind =] lemma matches'_ofRegularExpression (R : RegularExpression α) :
    (ofRegularExpression R).matches' = R.matches' := by
  induction R with
  | zero => rfl
  | epsilon => rfl
  | char _ => rfl
  | plus P Q ihP ihQ =>
    change (ofRegularExpression P).matches' + (ofRegularExpression Q).matches' =
      P.matches' + Q.matches'
    rw [ihP, ihQ]
  | comp P Q ihP ihQ =>
    change (ofRegularExpression P).matches' * (ofRegularExpression Q).matches' =
      P.matches' * Q.matches'
    rw [ihP, ihQ]
  | star P ihP =>
    change (ofRegularExpression P).matches'∗ = P.matches'∗
    rw [ihP]

@[simp, grind =] lemma size_ofRegularExpression (R : RegularExpression α) :
    (ofRegularExpression R).size = reSize R := by
  induction R with
  | zero => rfl
  | epsilon => rfl
  | char _ => rfl
  | plus P Q ihP ihQ =>
    change (ofRegularExpression P).size + (ofRegularExpression Q).size + 1 =
      reSize P + reSize Q + 1
    rw [ihP, ihQ]
  | comp P Q ihP ihQ =>
    change (ofRegularExpression P).size + (ofRegularExpression Q).size + 1 =
      reSize P + reSize Q + 1
    rw [ihP, ihQ]
  | star P ihP =>
    change (ofRegularExpression P).size + 1 = reSize P + 1
    rw [ihP]

@[simp, grind =] lemma starCount_ofRegularExpression (R : RegularExpression α) :
    (ofRegularExpression R).starCount = reStarCount R := by
  induction R with
  | zero => rfl
  | epsilon => rfl
  | char _ => rfl
  | plus P Q ihP ihQ =>
    change (ofRegularExpression P).starCount + (ofRegularExpression Q).starCount =
      reStarCount P + reStarCount Q
    rw [ihP, ihQ]
  | comp P Q ihP ihQ =>
    change (ofRegularExpression P).starCount + (ofRegularExpression Q).starCount =
      reStarCount P + reStarCount Q
    rw [ihP, ihQ]
  | star P ihP =>
    change (ofRegularExpression P).starCount + 1 = reStarCount P + 1
    rw [ihP]

/-- A generalized regular expression is star-free iff it contains no Kleene star operator. -/
def IsStarFree (R : GeneralizedRegularExpression α) : Prop :=
  R.starCount = 0

lemma isStarFree_iff (R : GeneralizedRegularExpression α) :
    R.IsStarFree ↔ R.starCount = 0 := Iff.rfl

lemma isStarFree_zero : (0 : GeneralizedRegularExpression α).IsStarFree := rfl
lemma isStarFree_one : (1 : GeneralizedRegularExpression α).IsStarFree := rfl
lemma isStarFree_char (a : α) : (char a).IsStarFree := rfl
@[simp, grind =] lemma isStarFree_add {P Q : GeneralizedRegularExpression α} :
    (P + Q).IsStarFree ↔ P.IsStarFree ∧ Q.IsStarFree := by
  simp [IsStarFree]
@[simp, grind =] lemma isStarFree_mul {P Q : GeneralizedRegularExpression α} :
    (P * Q).IsStarFree ↔ P.IsStarFree ∧ Q.IsStarFree := by
  simp [IsStarFree]
@[simp] lemma isStarFree_star (P : GeneralizedRegularExpression α) :
    ¬ (star P).IsStarFree := by
  simp [IsStarFree]
@[simp, grind =] lemma isStarFree_neg {P : GeneralizedRegularExpression α} :
    (neg P).IsStarFree ↔ P.IsStarFree := Iff.rfl

/-- An RE over star-free expression is a generalized regular expression in which no Kleene star
occurs inside the scope of a complement operator. Equivalently, it is generated by the grammar
`R ::= R ∪ R | R R | R* | S` over star-free expressions `S`. -/
inductive IsReOverStarFree : GeneralizedRegularExpression α → Prop
  | of_isStarFree {S : GeneralizedRegularExpression α} (h : S.IsStarFree) : IsReOverStarFree S
  | plus {P Q : GeneralizedRegularExpression α} (hP : IsReOverStarFree P)
      (hQ : IsReOverStarFree Q) : IsReOverStarFree (P + Q)
  | comp {P Q : GeneralizedRegularExpression α} (hP : IsReOverStarFree P)
      (hQ : IsReOverStarFree Q) : IsReOverStarFree (P * Q)
  | star {P : GeneralizedRegularExpression α} (hP : IsReOverStarFree P) :
      IsReOverStarFree (star P)

@[simp] lemma isReOverStarFree_zero :
    (0 : GeneralizedRegularExpression α).IsReOverStarFree :=
  .of_isStarFree isStarFree_zero

@[simp] lemma isReOverStarFree_one :
    (1 : GeneralizedRegularExpression α).IsReOverStarFree :=
  .of_isStarFree isStarFree_one

@[simp] lemma isReOverStarFree_char (a : α) :
    (char a).IsReOverStarFree :=
  .of_isStarFree (isStarFree_char a)

@[simp] lemma isReOverStarFree_add_iff {P Q : GeneralizedRegularExpression α} :
    (P + Q).IsReOverStarFree ↔ P.IsReOverStarFree ∧ Q.IsReOverStarFree := by
  constructor
  · intro h
    cases h with
    | of_isStarFree hS =>
      rw [isStarFree_add] at hS
      exact ⟨.of_isStarFree hS.1, .of_isStarFree hS.2⟩
    | plus hP hQ => exact ⟨hP, hQ⟩
  · rintro ⟨hP, hQ⟩
    exact .plus hP hQ

@[simp] lemma isReOverStarFree_mul_iff {P Q : GeneralizedRegularExpression α} :
    (P * Q).IsReOverStarFree ↔ P.IsReOverStarFree ∧ Q.IsReOverStarFree := by
  constructor
  · intro h
    cases h with
    | of_isStarFree hS =>
      rw [isStarFree_mul] at hS
      exact ⟨.of_isStarFree hS.1, .of_isStarFree hS.2⟩
    | comp hP hQ => exact ⟨hP, hQ⟩
  · rintro ⟨hP, hQ⟩
    exact .comp hP hQ

@[simp] lemma isReOverStarFree_star_iff {P : GeneralizedRegularExpression α} :
    (star P).IsReOverStarFree ↔ P.IsReOverStarFree := by
  constructor
  · intro h
    cases h with
    | of_isStarFree hS => exact absurd hS (isStarFree_star P)
    | star hP => exact hP
  · exact .star

@[simp] lemma isReOverStarFree_neg_iff {P : GeneralizedRegularExpression α} :
    (neg P).IsReOverStarFree ↔ P.IsStarFree := by
  constructor
  · intro h
    cases h with
    | of_isStarFree hS => exact hS
  · intro h
    exact .of_isStarFree h

/-- Every ordinary regular expression is an RE over star-free expression. -/
theorem isReOverStarFree_ofRegularExpression (R : RegularExpression α) :
    (ofRegularExpression R).IsReOverStarFree := by
  induction R with
  | zero => exact isReOverStarFree_zero
  | epsilon => exact isReOverStarFree_one
  | char a => exact isReOverStarFree_char a
  | plus _ _ ihP ihQ => exact .plus ihP ihQ
  | comp _ _ ihP ihQ => exact .comp ihP ihQ
  | star _ ihP => exact .star ihP

end GeneralizedRegularExpression

section Separation

variable {α : Type*}

/-- A language `L` separates `A` from `B` if every word in `A` belongs to `L` and no word in `B`
belongs to `L` (equivalently `A ≤ L` and `B ≤ Lᶜ`). -/
def LanguageSeparates (L A B : Language α) : Prop :=
  (∀ w ∈ A, w ∈ L) ∧ (∀ w ∈ B, w ∉ L)

lemma languageSeparates_def (L A B : Language α) :
    LanguageSeparates L A B ↔ (∀ w ∈ A, w ∈ L) ∧ (∀ w ∈ B, w ∉ L) := Iff.rfl

lemma languageSeparates_iff_le (L A B : Language α) :
    LanguageSeparates L A B ↔ A ≤ L ∧ B ≤ Lᶜ := Iff.rfl

/-- A language `L` separates `A` from `Aᶜ` if and only if `L = A`. -/
theorem languageSeparates_compl_iff_eq (L A : Language α) :
    LanguageSeparates L A Aᶜ ↔ L = A := by
  constructor
  · rintro ⟨hA, hAc⟩
    ext w
    constructor
    · intro hw
      by_contra hnot
      exact hAc w hnot hw
    · exact fun hw => hA w hw
  · rintro rfl
    exact ⟨fun _ h => h, fun _ h => h⟩

/-- Monotonicity of separation under shrinking the sets `A` and `B`. -/
theorem LanguageSeparates.mono {L A A' B B' : Language α} (h : LanguageSeparates L A B)
    (hA : A' ≤ A) (hB : B' ≤ B) : LanguageSeparates L A' B' :=
  ⟨fun w hw => h.1 w (hA hw), fun w hw => h.2 w (hB hw)⟩

/-- Complementing a separating language swaps the roles of `A` and `B`. -/
theorem languageSeparates_compl_left_iff (L A B : Language α) :
    LanguageSeparates Lᶜ A B ↔ LanguageSeparates L B A :=
  ⟨fun ⟨h1, h2⟩ => ⟨fun w hw => not_not.mp (h2 w hw), h1⟩,
   fun ⟨h1, h2⟩ => ⟨h2, fun w hw => not_not.mpr (h1 w hw)⟩⟩

/-- Separated sets are disjoint. -/
theorem LanguageSeparates.disjoint {L A B : Language α} (h : LanguageSeparates L A B) :
    Disjoint A B :=
  disjoint_iff_inf_le.mpr fun w ⟨hwA, hwB⟩ => h.2 w hwB (h.1 w hwA)

end Separation

/-- The base-2 exponential tower function: `tower 0 = 1` and `tower (n + 1) = 2 ^ tower n`. -/
def tower : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 ^ tower n

lemma tower_def (n : ℕ) :
    tower n = match n with
      | 0 => 1
      | m + 1 => 2 ^ tower m := by cases n <;> rfl

@[simp, grind =] lemma tower_zero : tower 0 = 1 := rfl
@[simp, grind =] lemma tower_succ (n : ℕ) : tower (n + 1) = 2 ^ tower n := rfl

/-- Every value of the tower function is positive. -/
theorem tower_pos (n : ℕ) : 0 < tower n := by
  cases n with
  | zero => decide
  | succ m => exact Nat.two_pow_pos _

/-- The tower function is strictly increasing. -/
theorem tower_lt_tower_succ (n : ℕ) : tower n < tower (n + 1) := by
  rw [tower_succ]
  exact Nat.lt_two_pow_self

/-- Strict monotonicity of the tower function. -/
theorem tower_strictMono : StrictMono tower :=
  strictMono_nat_of_lt_succ tower_lt_tower_succ

section Splits

variable {α : Type*}

/-- The set of `n`-splits of a word `w`: lists of length `n` whose concatenation equals `w`. -/
def splitsN (n : ℕ) (w : List α) : Set (List (List α)) :=
  {ws | ws.length = n ∧ ws.flatten = w}

lemma splitsN_def (n : ℕ) (w : List α) :
    splitsN n w = {ws | ws.length = n ∧ ws.flatten = w} := rfl

@[simp, grind =] lemma mem_splitsN {n : ℕ} {w : List α} {ws : List (List α)} :
    ws ∈ splitsN n w ↔ ws.length = n ∧ ws.flatten = w := Iff.rfl

/-- The set of all finite splits of a word `w`: lists of words whose concatenation equals `w`. -/
def wordSplits (w : List α) : Set (List (List α)) :=
  {ws | ws.flatten = w}

lemma wordSplits_def (w : List α) :
    wordSplits w = {ws | ws.flatten = w} := rfl

@[simp, grind =] lemma mem_wordSplits {w : List α} {ws : List (List α)} :
    ws ∈ wordSplits w ↔ ws.flatten = w := Iff.rfl

/-- `wordSplits w` is the union of `splitsN n w` over all `n : ℕ`. -/
theorem wordSplits_eq_iUnion_splitsN (w : List α) :
    wordSplits w = ⋃ n : ℕ, splitsN n w := by
  ext ws
  simp [wordSplits, splitsN]

/-- A 2-split `(w₁, w₂)` of `w` corresponds to `[w₁, w₂] ∈ splitsN 2 w`. -/
theorem mem_splitsN_two_iff {w w₁ w₂ : List α} :
    [w₁, w₂] ∈ splitsN 2 w ↔ w₁ ++ w₂ = w := by
  simp [splitsN]

end Splits

end Papers.arxiv_2109_08324
