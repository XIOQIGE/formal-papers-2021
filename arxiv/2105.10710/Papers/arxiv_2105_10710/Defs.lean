module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Addea Gupta, "Diophantus Equations and
   Partially Ordered Sets", arXiv:2105.10710, https://arxiv.org/abs/2105.10710. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Majorization Partial Order Definitions on Positive Integer Sequences

Core definitions and order-theoretic properties for finite sequences of positive integers
(`PosSeq`, `PosSeq.IsNonIncreasing`, `PosSeq.IsStrictlyDecreasing`, `Majorizes`, and
`instPartialOrderPosSeq`) from Section 1 (`Project.tex`, lines 68–75) of Addea Gupta,
*Diophantus Equations and Partially Ordered Sets* (`arXiv:2105.10710`).
-/

public section

open scoped Nat

namespace Papers.arxiv_2105_10710

/-- A finite sequence of positive integers, represented as a `List ℕ+`. -/
@[ext, nolint defsWithUnderscore]
structure PosSeq where
  /-- The underlying list of positive integers. -/
  toList : List ℕ+
  deriving DecidableEq

attribute [nolint defsWithUnderscore]
  PosSeq.toList instDecidableEqPosSeq instDecidableEqPosSeq.decEq

namespace PosSeq

/-- Construct a `PosSeq` from a `List ℕ+`. -/
@[nolint defsWithUnderscore]
abbrev ofList (l : List ℕ+) : PosSeq := ⟨l⟩

/-- The length of a finite sequence of positive integers. -/
@[nolint defsWithUnderscore]
def length (a : PosSeq) : ℕ := a.toList.length

theorem length_def (a : PosSeq) : a.length = a.toList.length := by rfl

@[simp]
theorem length_ofList (l : List ℕ+) : (ofList l).length = l.length := by rfl

/-- The sum of the entries of a sequence of positive integers. -/
@[nolint defsWithUnderscore]
def sum (a : PosSeq) : ℕ := (a.toList.map PNat.val).sum

theorem sum_def (a : PosSeq) : a.sum = (a.toList.map PNat.val).sum := by rfl

theorem sum_ofList (l : List ℕ+) : (ofList l).sum = (l.map PNat.val).sum := by rfl

@[simp]
theorem sum_nil : (ofList []).sum = 0 := by rfl

@[simp]
theorem sum_cons (x : ℕ+) (l : List ℕ+) :
    (ofList (x :: l)).sum = (x : ℕ) + (ofList l).sum := by
  simp [sum]

theorem sum_append (l₁ l₂ : List ℕ+) :
    (ofList (l₁ ++ l₂)).sum = (ofList l₁).sum + (ofList l₂).sum := by
  simp [sum, List.map_append, List.sum_append]

/-- The prefix of length `i` of a sequence of positive integers. -/
@[nolint defsWithUnderscore]
def take (a : PosSeq) (i : ℕ) : PosSeq := ofList (a.toList.take i)

theorem take_def (a : PosSeq) (i : ℕ) : a.take i = ofList (a.toList.take i) := by rfl

@[simp]
theorem take_ofList (l : List ℕ+) (i : ℕ) : (ofList l).take i = ofList (l.take i) := by rfl

/-- The suffix after dropping `i` entries of a sequence of positive integers. -/
@[nolint defsWithUnderscore]
def drop (a : PosSeq) (i : ℕ) : PosSeq := ofList (a.toList.drop i)

theorem drop_def (a : PosSeq) (i : ℕ) : a.drop i = ofList (a.toList.drop i) := by rfl

@[simp]
theorem drop_ofList (l : List ℕ+) (i : ℕ) : (ofList l).drop i = ofList (l.drop i) := by rfl

/-- The product of the entries of a sequence of positive integers. -/
@[nolint defsWithUnderscore]
def prod (a : PosSeq) : ℕ := (a.toList.map PNat.val).prod

theorem prod_def (a : PosSeq) : a.prod = (a.toList.map PNat.val).prod := by rfl

@[simp]
theorem prod_nil : (ofList []).prod = 1 := by rfl

@[simp]
theorem prod_cons (x : ℕ+) (l : List ℕ+) :
    (ofList (x :: l)).prod = (x : ℕ) * (ofList l).prod := by
  simp [prod]

theorem prod_append (l₁ l₂ : List ℕ+) :
    (ofList (l₁ ++ l₂)).prod = (ofList l₁).prod * (ofList l₂).prod := by
  simp [prod, List.map_append, List.prod_append]

theorem prod_pos (a : PosSeq) : 0 < a.prod := by
  rcases a with ⟨l⟩
  induction l with
  | nil => simp
  | cons x xs ih => rw [prod_cons]; exact Nat.mul_pos x.pos ih

/-- The product of factorials `a₁! ⋯ aₙ!` of the entries of `a`. -/
@[nolint defsWithUnderscore]
def factorialProd (a : PosSeq) : ℕ := (a.toList.map fun x : ℕ+ ↦ (x : ℕ)!).prod

theorem factorialProd_def (a : PosSeq) :
    a.factorialProd = (a.toList.map fun x : ℕ+ ↦ (x : ℕ)!).prod := by rfl

@[simp]
theorem factorialProd_nil : (ofList []).factorialProd = 1 := by rfl

@[simp]
theorem factorialProd_cons (x : ℕ+) (l : List ℕ+) :
    (ofList (x :: l)).factorialProd = (x : ℕ)! * (ofList l).factorialProd := by
  simp [factorialProd]

theorem factorialProd_append (l₁ l₂ : List ℕ+) :
    (ofList (l₁ ++ l₂)).factorialProd =
      (ofList l₁).factorialProd * (ofList l₂).factorialProd := by
  simp [factorialProd, List.map_append, List.prod_append]

theorem factorialProd_pos (a : PosSeq) : 0 < a.factorialProd := by
  rcases a with ⟨l⟩
  induction l with
  | nil => simp
  | cons x xs ih => rw [factorialProd_cons]; exact Nat.mul_pos (Nat.factorial_pos _) ih

theorem sum_ge_length (a : PosSeq) : a.length ≤ a.sum := by
  rcases a with ⟨l⟩
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [length_ofList, List.length_cons, sum_cons]
    have hx : 1 ≤ (x : ℕ) := x.pos
    change xs.length ≤ (ofList xs).sum at ih
    omega

theorem sum_eq_length_iff (a : PosSeq) : a.sum = a.length ↔ ∀ x ∈ a.toList, x = 1 := by
  rcases a with ⟨l⟩
  induction l with
  | nil => simp
  | cons x xs ih =>
    change (ofList xs).sum = (ofList xs).length ↔ ∀ y ∈ xs, y = 1 at ih
    simp only [sum_cons, length_ofList, List.length_cons, List.mem_cons, forall_eq_or_imp]
    have hx : 1 ≤ (x : ℕ) := x.pos
    have hxs : (ofList xs).length ≤ (ofList xs).sum := (ofList xs).sum_ge_length
    simp only [length_ofList] at hxs ih
    constructor
    · intro h
      have hx1 : (x : ℕ) = 1 := by omega
      exact ⟨PNat.eq hx1, ih.mp (by omega)⟩
    · rintro ⟨rfl, h2⟩
      have := ih.mpr h2
      simp only [PNat.val_ofNat]
      omega

/-- A finite sequence of positive integers is non-increasing (`a₁ ≥ a₂ ≥ ⋯ ≥ aₙ`). -/
@[nolint defsWithUnderscore]
def IsNonIncreasing (a : PosSeq) : Prop := a.toList.Pairwise (· ≥ ·)

theorem isNonIncreasing_def (a : PosSeq) :
    a.IsNonIncreasing ↔ a.toList.Pairwise (· ≥ ·) := Iff.rfl

@[simp]
theorem isNonIncreasing_ofList (l : List ℕ+) :
    (ofList l).IsNonIncreasing ↔ l.Pairwise (· ≥ ·) := Iff.rfl

/-- A finite sequence of positive integers is strictly decreasing (`a₁ > a₂ > ⋯ > aₙ`). -/
@[nolint defsWithUnderscore]
def IsStrictlyDecreasing (a : PosSeq) : Prop := a.toList.Pairwise (· > ·)

theorem isStrictlyDecreasing_def (a : PosSeq) :
    a.IsStrictlyDecreasing ↔ a.toList.Pairwise (· > ·) := Iff.rfl

@[simp]
theorem isStrictlyDecreasing_ofList (l : List ℕ+) :
    (ofList l).IsStrictlyDecreasing ↔ l.Pairwise (· > ·) := Iff.rfl

theorem ext_getElem_iff {a b : PosSeq} :
    a = b ↔
      a.length = b.length ∧
        ∀ (j : ℕ) (ha : j < a.length) (hb : j < b.length), a.toList[j] = b.toList[j] := by
  rw [PosSeq.ext_iff, List.ext_getElem_iff]
  rfl

theorem IsStrictlyDecreasing.isNonIncreasing {a : PosSeq} (h : a.IsStrictlyDecreasing) :
    a.IsNonIncreasing := h.imp fun hlt ↦ le_of_lt hlt

theorem IsNonIncreasing.take {a : PosSeq} (ha : a.IsNonIncreasing) (i : ℕ) :
    (a.take i).IsNonIncreasing := List.Pairwise.take ha

theorem IsNonIncreasing.drop {a : PosSeq} (ha : a.IsNonIncreasing) (i : ℕ) :
    (a.drop i).IsNonIncreasing := List.Pairwise.drop ha

end PosSeq

/-- Variable-length majorization `(a₁, …, aₙ) ≻ (b₁, …, bₖ)` on sequences of positive integers:
`n ≤ k`, every prefix sum `a₁ + ⋯ + aᵢ ≥ b₁ + ⋯ + bᵢ` for `i ≤ n`, and total sum
`a₁ + ⋯ + aₙ ≥ b₁ + ⋯ + bₖ`. -/
@[nolint defsWithUnderscore]
def Majorizes (a b : PosSeq) : Prop :=
  a.length ≤ b.length ∧
    (∀ i ≤ a.length, (a.take i).sum ≥ (b.take i).sum) ∧
    a.sum ≥ b.sum

theorem majorizes_def (a b : PosSeq) :
    Majorizes a b ↔
      a.length ≤ b.length ∧
        (∀ i ≤ a.length, (a.take i).sum ≥ (b.take i).sum) ∧
        a.sum ≥ b.sum :=
  Iff.rfl

namespace Majorizes

theorem refl (a : PosSeq) : Majorizes a a :=
  ⟨le_rfl, fun _ _ ↦ le_rfl, le_rfl⟩

theorem trans {a b c : PosSeq} (hab : Majorizes a b) (hbc : Majorizes b c) :
    Majorizes a c :=
  ⟨hab.1.trans hbc.1, fun i hi ↦ (hbc.2.1 i (hi.trans hab.1)).trans (hab.2.1 i hi),
    hbc.2.2.trans hab.2.2⟩

private theorem eq_of_prefix_sums_eq :
    ∀ {l₁ l₂ : List ℕ+}, l₁.length = l₂.length →
      (∀ i ≤ l₁.length, (PosSeq.ofList (l₁.take i)).sum = (PosSeq.ofList (l₂.take i)).sum) →
      l₁ = l₂
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, hpre => by
    have h1 := hpre 1 (by simp)
    simp only [List.take_succ_cons, List.take_zero, PosSeq.sum_cons, PosSeq.sum_nil,
      add_zero] at h1
    obtain rfl : x = y := PNat.eq h1
    congr 1
    refine eq_of_prefix_sums_eq (by simpa using hlen) fun i hi ↦ ?_
    have hi' := hpre (i + 1) (by simpa using hi)
    simp only [List.take_succ_cons, PosSeq.sum_cons] at hi'
    omega

theorem antisymm {a b : PosSeq} (hab : Majorizes a b) (hba : Majorizes b a) : a = b := by
  rcases a with ⟨l₁⟩; rcases b with ⟨l₂⟩; congr 1
  exact eq_of_prefix_sums_eq (le_antisymm hab.1 hba.1) fun i hi ↦
    le_antisymm (hba.2.1 i (hi.trans hab.1)) (hab.2.1 i hi)

theorem eq_nil_of_left_eq_nil {a b : PosSeq} (hab : Majorizes a b) (ha : a = PosSeq.ofList []) :
    b = PosSeq.ofList [] := by
  subst ha
  have hsum : b.sum = 0 := by simpa using hab.2.2
  have hlen : b.length = 0 := le_antisymm (hsum ▸ b.sum_ge_length) (Nat.zero_le _)
  ext1; exact List.eq_nil_of_length_eq_zero hlen

theorem one_le_length_of_ne {a b : PosSeq} (hab : Majorizes a b) (hne : a ≠ b) :
    1 ≤ a.length := by
  by_contra hlt
  have ha0 : a.length = 0 := by omega
  have ha : a = PosSeq.ofList [] := by ext1; exact List.eq_nil_of_length_eq_zero ha0
  exact hne (ha.trans (hab.eq_nil_of_left_eq_nil ha).symm)

theorem two_le_sum_add_of_ne {a b : PosSeq} (hab : Majorizes a b) (hne : a ≠ b) :
    2 ≤ a.sum + b.sum := by
  have ha1 : 1 ≤ a.length := hab.one_le_length_of_ne hne
  have hb1 : 1 ≤ b.length := ha1.trans hab.1
  have has := a.sum_ge_length; have hbs := b.sum_ge_length; omega

end Majorizes

/-- The majorization partial order on `PosSeq` (`b ≤ a ↔ Majorizes a b`). -/
@[nolint defsWithUnderscore]
instance instPartialOrderPosSeq : PartialOrder PosSeq where
  le b a := Majorizes a b
  le_refl := Majorizes.refl
  le_trans _ _ _ hcb hba := Majorizes.trans hba hcb
  le_antisymm _ _ hba hab := Majorizes.antisymm hab hba

@[simp]
theorem posSeq_le_iff (a b : PosSeq) : b ≤ a ↔ Majorizes a b := Iff.rfl

end Papers.arxiv_2105_10710
