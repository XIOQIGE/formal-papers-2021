module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Ismael Quispe Urure, Tatiana
   Aparecida Gouveia, "Superidentities for the algebras $UT_2$ and $UT_3$ on a finite field",
   arXiv:2105.03359 (v1), https://arxiv.org/abs/2105.03359. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.PolynomialIdentity.NonUnital
public import Mathlib.Data.List.Sort

/-!
# Commutator Straightening and Basis Decomposition in Non-Unital Free Algebras

This module develops left-normed variable commutators, ordered variable commutators,
multihomogeneous Jacobi straightening (both in Lie-metabelian form and associative product form),
and the sorted monomial-times-commutator spanning decomposition in `NonUnitalFreeAlgebra R X` over
an arbitrary commutative ring `R` and linearly ordered alphabet `X`.

## Main declarations

- `Papers.arxiv_2105_03359.neProd`: left-associated product of a list in a non-unital semiring
  (`0` on `[]`).
- `Papers.arxiv_2105_03359.varCommutator`, `Papers.arxiv_2105_03359.IsVarCommutator`:
  left-normed commutator $[x_1, \dots, x_m]$ of variables in `NonUnitalFreeAlgebra R X`.
- `Papers.arxiv_2105_03359.IsOrderedVarList`,
  `Papers.arxiv_2105_03359.IsOrderedVarCommutator`: ordered variable lists
  $x_1 > x_2 \le x_3 \le \dots \le x_m$ and their associated commutators.
- `Papers.arxiv_2105_03359.DoubleCommLieTerm`,
  `Papers.arxiv_2105_03359.varCommutator_mem_ordered_sup_doubleComm`: multihomogeneous Lie-bracket
  straightening modulo iterated Lie brackets of pairs of ordered commutators.
- `Papers.arxiv_2105_03359.OrderedCommProdTerm`,
  `Papers.arxiv_2105_03359.varCommutator_mem_ordered_sup_prod`,
  `Papers.arxiv_2105_03359.varCommutator_eq_ordered_add_prod`: multihomogeneous associative
  commutator straightening into ordered commutators plus products of at least two ordered
  commutators.
- `Papers.arxiv_2105_03359.BasisSpanGen`,
  `Papers.arxiv_2105_03359.span_basisSpanGen_eq_top`,
  `Papers.arxiv_2105_03359.mem_span_sorted_mul_commutators`: spanning of
  `NonUnitalFreeAlgebra R X` by sorted generator products, commutator products, and their products.

## Source correspondence

- Equation `\label{basis}` (Section 1, lines 129–139): `BasisSpanGen`,
  `span_basisSpanGen_eq_top`, `mem_span_sorted_mul_commutators`.
- Ordered variable commutators (Section 1, lines 214–220): `IsOrderedVarList`,
  `IsOrderedVarCommutator`.
- Lemma 1.3 `\label{lema comutador ordenado}` (Section 1, lines 196–200):
  `varCommutator_mem_ordered_sup_doubleComm`, `varCommutator_mem_ordered_sup_prod`,
  `varCommutator_eq_ordered_add_prod`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_03359

/-! ### 1. Nonempty list products and variable commutators -/

section NeProd

variable {A B : Type*} [NonUnitalSemiring A] [NonUnitalSemiring B]

/-- Left-associated product of a list in a non-unital semiring, sending `[]` to `0` and
`a :: as` to `as.foldl (· * ·) a`. -/
def neProd : List A → A
  | [] => 0
  | a :: as => as.foldl (· * ·) a

/-- Definitional formula for `neProd`. -/
theorem neProd_def (l : List A) :
    neProd l = match l with | [] => 0 | a :: as => as.foldl (· * ·) a := by
  cases l <;> rfl

@[simp, grind =]
theorem neProd_nil : neProd ([] : List A) = 0 := rfl

@[simp, grind =]
theorem neProd_singleton (a : A) : neProd [a] = a := rfl

private theorem foldl_mul_assoc (l : List A) (a b : A) :
    l.foldl (· * ·) (a * b) = a * l.foldl (· * ·) b := by
  induction l generalizing b with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons, mul_assoc]
    exact ih (b * c)

@[simp, grind =]
theorem neProd_cons_cons (a b : A) (rest : List A) :
    neProd (a :: b :: rest) = a * neProd (b :: rest) := by
  simp only [neProd, List.foldl_cons]
  exact foldl_mul_assoc rest a b

/-- Appending a single element to a nonempty list multiplies `neProd` on the right. -/
@[simp]
theorem neProd_append_singleton_of_ne_nil {l : List A} (hl : l ≠ []) (z : A) :
    neProd (l ++ [z]) = neProd l * z := by
  cases l with
  | nil => contradiction
  | cons a as => simp [neProd, List.foldl_append]

/-- Multiplying nonempty list products concatenates the underlying lists. -/
theorem neProd_append_of_ne_nil {l₁ l₂ : List A} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    neProd (l₁ ++ l₂) = neProd l₁ * neProd l₂ := by
  induction l₁ with
  | nil => contradiction
  | cons a as ih =>
    cases as with
    | nil =>
      cases l₂ with
      | nil => contradiction
      | cons b bs => simp [neProd_cons_cons]
    | cons a' as' =>
      have ih' := ih (List.cons_ne_nil _ _)
      rw [List.cons_append] at ih'
      rw [List.cons_append, List.cons_append, neProd_cons_cons, neProd_cons_cons, ih', mul_assoc]

/-- Any non-unital semiring homomorphism preserves `neProd`. -/
theorem map_neProd {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B]
    (φ : F) (l : List A) : φ (neProd l) = neProd (l.map φ) := by
  induction l with
  | nil => simp [map_zero]
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      simp only [List.map_cons, neProd_cons_cons, map_mul, ih]

end NeProd

section VarCommutator

private def lieBracket {A : Type*} [NonUnitalRing A] (a b : A) : A := a * b - b * a
private theorem lieBracket_def {A : Type*} [NonUnitalRing A] (a b : A) :
    lieBracket a b = a * b - b * a := rfl
private theorem lieBracket_add_left {A : Type*} [NonUnitalRing A] (a₁ a₂ b : A) :
    lieBracket (a₁ + a₂) b = lieBracket a₁ b + lieBracket a₂ b := by
  simp only [lieBracket_def, add_mul, mul_add]; abel
private theorem lieBracket_neg_right {A : Type*} [NonUnitalRing A] (a b : A) :
    lieBracket a (-b) = -lieBracket a b := by simp only [lieBracket_def, neg_mul, mul_neg]; abel
private theorem lieBracket_sub_left {A : Type*} [NonUnitalRing A] (a₁ a₂ b : A) :
    lieBracket (a₁ - a₂) b = lieBracket a₁ b - lieBracket a₂ b := by
  simp only [lieBracket_def, sub_mul, mul_sub]; abel
private theorem lieBracket_smul_left {R A : Type*} [CommRing R] [NonUnitalRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (r : R) (a b : A) :
    lieBracket (r • a) b = r • lieBracket a b := by
  simp [lieBracket_def, smul_mul_assoc, mul_smul_comm, smul_sub]
private theorem lieBracket_jacobi {A : Type*} [NonUnitalRing A] (a b c : A) :
    lieBracket (lieBracket a b) c =
      lieBracket (lieBracket a c) b + lieBracket a (lieBracket b c) := by
  simp only [lieBracket_def, sub_mul, mul_sub, mul_assoc]; abel
private theorem lieBracket_mul_left {A : Type*} [NonUnitalRing A] (a b c : A) :
    lieBracket (a * b) c = a * lieBracket b c + lieBracket a c * b := by
  simp only [lieBracket_def, sub_mul, mul_sub, mul_assoc]; abel

/-- Left-normed commutator $[x_1, \dots, x_m]$ of a list of variables in
`NonUnitalFreeAlgebra R X`, sending `[]` to `0` and `x :: xs` to
`xs.foldl (fun acc y ↦ acc * of y - of y * acc) (of x)`. -/
noncomputable def varCommutator (R : Type*) [CommRing R] {X : Type*} :
    List X → NonUnitalFreeAlgebra R X
  | [] => 0
  | x :: xs =>
    xs.foldl (fun acc y ↦ acc * NonUnitalFreeAlgebra.of y - NonUnitalFreeAlgebra.of y * acc)
      (NonUnitalFreeAlgebra.of x)

/-- Definitional formula for `varCommutator`. -/
theorem varCommutator_def (R : Type*) [CommRing R] {X : Type*} (l : List X) :
    varCommutator R l = match l with
      | [] => 0
      | x :: xs => xs.foldl (fun acc y ↦ acc * NonUnitalFreeAlgebra.of y -
          NonUnitalFreeAlgebra.of y * acc) (NonUnitalFreeAlgebra.of x) := by cases l <;> rfl

@[simp, grind =]
theorem varCommutator_nil (R : Type*) [CommRing R] {X : Type*} :
    varCommutator R ([] : List X) = 0 := rfl
@[simp, grind =]
theorem varCommutator_singleton (R : Type*) [CommRing R] {X : Type*} (x : X) :
    varCommutator R [x] = NonUnitalFreeAlgebra.of x := rfl
@[simp, grind =]
theorem varCommutator_pair (R : Type*) [CommRing R] {X : Type*} (x y : X) :
    varCommutator R [x, y] =
      NonUnitalFreeAlgebra.of x * NonUnitalFreeAlgebra.of y -
        NonUnitalFreeAlgebra.of y * NonUnitalFreeAlgebra.of x := rfl

/-- Extending a nonempty variable list by `z` brackets `varCommutator R l` on the right with
`NonUnitalFreeAlgebra.of z`. -/
@[simp]
theorem varCommutator_append_singleton (R : Type*) [CommRing R] {X : Type*}
    {l : List X} (hl : l ≠ []) (z : X) :
    varCommutator R (l ++ [z]) =
      varCommutator R l * NonUnitalFreeAlgebra.of z -
        NonUnitalFreeAlgebra.of z * varCommutator R l := by
  cases l with | nil => contradiction | cons x xs => simp [varCommutator, List.foldl_append]

/-- Variable renaming commutes with `varCommutator`. -/
@[simp, grind =]
theorem rename_varCommutator (R : Type*) [CommRing R] {X Y : Type*} (e : X → Y) (l : List X) :
    NonUnitalFreeAlgebra.rename e (varCommutator R l) = varCommutator R (l.map e) := by
  cases l with
  | nil => simp
  | cons x xs =>
    simp only [varCommutator, List.map_cons]
    have hfold : ∀ (ys : List X) (acc : NonUnitalFreeAlgebra R X),
        NonUnitalFreeAlgebra.rename e
          (ys.foldl
            (fun a y ↦ a * NonUnitalFreeAlgebra.of y - NonUnitalFreeAlgebra.of y * a) acc) =
          (ys.map e).foldl
            (fun a y ↦ a * NonUnitalFreeAlgebra.of y - NonUnitalFreeAlgebra.of y * a)
            (NonUnitalFreeAlgebra.rename e acc) := by
      intro ys; induction ys with
      | nil => intro acc; rfl
      | cons y ys ih => intro acc; simp only [List.foldl_cons, List.map_cons, ih, map_sub,
          map_mul, NonUnitalFreeAlgebra.rename_of]
    rw [hfold, NonUnitalFreeAlgebra.rename_of]

/-- An element `p : NonUnitalFreeAlgebra R X` is a **commutator of variables** if
`p = varCommutator R l` for some list `l` of length at least `2`. -/
def IsVarCommutator (R : Type*) [CommRing R] {X : Type*}
    (p : NonUnitalFreeAlgebra R X) : Prop :=
  ∃ l : List X, 2 ≤ l.length ∧ p = varCommutator R l

/-- Definitional formula for `IsVarCommutator`. -/
theorem isVarCommutator_def (R : Type*) [CommRing R] {X : Type*}
    (p : NonUnitalFreeAlgebra R X) :
    IsVarCommutator R p = (∃ l : List X, 2 ≤ l.length ∧ p = varCommutator R l) := rfl
@[grind =]
theorem isVarCommutator_iff (R : Type*) [CommRing R] {X : Type*}
    {p : NonUnitalFreeAlgebra R X} :
    IsVarCommutator R p ↔ ∃ l : List X, 2 ≤ l.length ∧ p = varCommutator R l := Iff.rfl

/-- Bracketing a commutator of variables on the right with a generator produces a commutator of
variables. -/
theorem IsVarCommutator.bracket_of {R : Type*} [CommRing R] {X : Type*}
    {p : NonUnitalFreeAlgebra R X} (hp : IsVarCommutator R p) (z : X) :
    IsVarCommutator R (p * NonUnitalFreeAlgebra.of z - NonUnitalFreeAlgebra.of z * p) := by
  obtain ⟨l, hl, rfl⟩ := hp
  exact ⟨l ++ [z], by simp; omega, (varCommutator_append_singleton R (by
    intro h; simp [h] at hl) z).symm⟩

/-- A list of variables `[x₁, x₂, …, xₘ]` is **ordered** if `m ≥ 2`, `x₂ < x₁`, and
`x₂ ≤ x₃ ≤ ⋯ ≤ xₘ`. -/
def IsOrderedVarList {X : Type*} [LinearOrder X] (l : List X) : Prop :=
  match l with | x₁ :: x₂ :: rest => x₂ < x₁ ∧ List.Pairwise (· ≤ ·) (x₂ :: rest) | _ => False

/-- Definitional formula for `IsOrderedVarList`. -/
theorem isOrderedVarList_def {X : Type*} [LinearOrder X] (l : List X) :
    IsOrderedVarList l =
      match l with
      | x₁ :: x₂ :: rest => x₂ < x₁ ∧ List.Pairwise (· ≤ ·) (x₂ :: rest)
      | _ => False := rfl

@[simp]
theorem not_isOrderedVarList_nil {X : Type*} [LinearOrder X] :
    ¬ IsOrderedVarList ([] : List X) := id
@[simp]
theorem not_isOrderedVarList_singleton {X : Type*} [LinearOrder X] (x : X) :
    ¬ IsOrderedVarList [x] := id

@[simp, grind =]
theorem isOrderedVarList_cons_cons_iff {X : Type*} [LinearOrder X]
    (x₁ x₂ : X) (rest : List X) :
    IsOrderedVarList (x₁ :: x₂ :: rest) ↔ x₂ < x₁ ∧ List.Pairwise (· ≤ ·) (x₂ :: rest) :=
  Iff.rfl

/-- Every ordered variable list has length at least `2`. -/
theorem IsOrderedVarList.two_le_length {X : Type*} [LinearOrder X] {l : List X}
    (hl : IsOrderedVarList l) : 2 ≤ l.length := by
  rcases l with _ | ⟨x₁, _ | ⟨x₂, rest⟩⟩
  · cases hl
  · cases hl
  · simp

/-- An element `p : NonUnitalFreeAlgebra R X` is an **ordered commutator of variables** if
`p = varCommutator R l` for some ordered variable list `l`. -/
def IsOrderedVarCommutator (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (p : NonUnitalFreeAlgebra R X) : Prop :=
  ∃ l : List X, IsOrderedVarList l ∧ p = varCommutator R l

/-- Definitional formula for `IsOrderedVarCommutator`. -/
theorem isOrderedVarCommutator_def (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (p : NonUnitalFreeAlgebra R X) :
    IsOrderedVarCommutator R p = (∃ l : List X, IsOrderedVarList l ∧ p = varCommutator R l) := rfl

@[grind =]
theorem isOrderedVarCommutator_iff (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    {p : NonUnitalFreeAlgebra R X} :
    IsOrderedVarCommutator R p ↔ ∃ l : List X, IsOrderedVarList l ∧ p = varCommutator R l :=
  Iff.rfl

/-- Every ordered commutator of variables is a commutator of variables. -/
theorem IsOrderedVarCommutator.isVarCommutator {R : Type*} [CommRing R]
    {X : Type*} [LinearOrder X] {p : NonUnitalFreeAlgebra R X}
    (hp : IsOrderedVarCommutator R p) : IsVarCommutator R p := by
  obtain ⟨l, hl, rfl⟩ := hp
  exact ⟨l, hl.two_le_length, rfl⟩

end VarCommutator

/-! ### 2. Multihomogeneous Lie-bracket and associative commutator straightening -/

section Straightening

/-- Inductive family of iterated Lie-bracket terms generated by Lie brackets `[c₁, c₂]` of two
ordered variable commutators, tracking the exact concatenated list of variables. -/
inductive DoubleCommLieTerm (R : Type*) [CommRing R] {X : Type*} [LinearOrder X] :
    List X → NonUnitalFreeAlgebra R X → Prop
  | base {l₁ l₂ : List X} :
      IsOrderedVarList l₁ → IsOrderedVarList l₂ →
      DoubleCommLieTerm R (l₁ ++ l₂)
        (varCommutator R l₁ * varCommutator R l₂ - varCommutator R l₂ * varCommutator R l₁)
  | bracket_var {m : List X} {q : NonUnitalFreeAlgebra R X} (z : X) :
      DoubleCommLieTerm R m q →
      DoubleCommLieTerm R (m ++ [z])
        (q * NonUnitalFreeAlgebra.of z - NonUnitalFreeAlgebra.of z * q)
  | bracket_comm {m₁ m₂ : List X} {q : NonUnitalFreeAlgebra R X} :
      DoubleCommLieTerm R m₁ q → 2 ≤ m₂.length →
      DoubleCommLieTerm R (m₁ ++ m₂)
        (q * varCommutator R m₂ - varCommutator R m₂ * q)

/-- Every `DoubleCommLieTerm` has variable list of length at least `4`. -/
theorem DoubleCommLieTerm.four_le_length {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    {m : List X} {q : NonUnitalFreeAlgebra R X} (h : DoubleCommLieTerm R m q) :
    4 ≤ m.length := by
  induction h with
  | base h₁ h₂ =>
    have := h₁.two_le_length
    have := h₂.two_le_length
    simp only [List.length_append]
    omega
  | bracket_var _ _ ih =>
    simp only [List.length_append, List.length_singleton]
    omega
  | bracket_comm _ hm₂ ih =>
    simp only [List.length_append]
    omega

/-- `R`-submodule spanned by ordered variable commutators `varCommutator R l'` whose variable list
`l'` is a permutation of `l`. -/
noncomputable def orderedCommSpan (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (l : List X) : Submodule R (NonUnitalFreeAlgebra R X) :=
  Submodule.span R {p | ∃ l' : List X, l'.Perm l ∧ IsOrderedVarList l' ∧ p = varCommutator R l'}

/-- Definitional formula for `orderedCommSpan`. -/
theorem orderedCommSpan_def (R : Type*) [CommRing R] {X : Type*} [LinearOrder X] (l : List X) :
    orderedCommSpan R l =
      Submodule.span R
        {p | ∃ l' : List X, l'.Perm l ∧ IsOrderedVarList l' ∧ p = varCommutator R l'} := rfl

/-- `R`-submodule spanned by `DoubleCommLieTerm` elements whose variable list is a permutation of
`l`. -/
noncomputable def doubleCommLieSpan (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (l : List X) : Submodule R (NonUnitalFreeAlgebra R X) :=
  Submodule.span R {q | ∃ m : List X, m.Perm l ∧ DoubleCommLieTerm R m q}

/-- Definitional formula for `doubleCommLieSpan`. -/
theorem doubleCommLieSpan_def (R : Type*) [CommRing R] {X : Type*} [LinearOrder X] (l : List X) :
    doubleCommLieSpan R l =
      Submodule.span R {q | ∃ m : List X, m.Perm l ∧ DoubleCommLieTerm R m q} := rfl

private theorem orderedCommSpan_congr_perm {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    {l₁ l₂ : List X} (h : l₁.Perm l₂) : orderedCommSpan R l₁ = orderedCommSpan R l₂ :=
  le_antisymm
    (Submodule.span_mono fun _ ⟨l', hp, ho, he⟩ ↦ ⟨l', hp.trans h, ho, he⟩)
    (Submodule.span_mono fun _ ⟨l', hp, ho, he⟩ ↦ ⟨l', hp.trans h.symm, ho, he⟩)

private theorem doubleCommLieSpan_congr_perm {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    {l₁ l₂ : List X} (h : l₁.Perm l₂) : doubleCommLieSpan R l₁ = doubleCommLieSpan R l₂ :=
  le_antisymm
    (Submodule.span_mono fun _ ⟨m, hp, hq⟩ ↦ ⟨m, hp.trans h, hq⟩)
    (Submodule.span_mono fun _ ⟨m, hp, hq⟩ ↦ ⟨m, hp.trans h.symm, hq⟩)

private theorem lieBracket_span_mem {R : Type*} [CommRing R] {X : Type*}
    {S : Set (NonUnitalFreeAlgebra R X)} {T : Submodule R (NonUnitalFreeAlgebra R X)}
    {u : NonUnitalFreeAlgebra R X} (hu : u ∈ Submodule.span R S) (b : NonUnitalFreeAlgebra R X)
    (hgen : ∀ w ∈ S, lieBracket w b ∈ T) : lieBracket u b ∈ T := by
  induction hu using Submodule.span_induction with
  | zero =>
    have h0 : lieBracket (0 : NonUnitalFreeAlgebra R X) b = 0 := by simp [lieBracket_def]
    rw [h0]; exact T.zero_mem
  | add x y _ _ ihx ihy => rw [lieBracket_add_left]; exact T.add_mem ihx ihy
  | smul r x _ ihx => rw [lieBracket_smul_left]; exact T.smul_mem r ihx
  | mem w hw => exact hgen w hw

private theorem lieBracket_of_mem_doubleCommLieSpan {R : Type*} [CommRing R]
    {X : Type*} [LinearOrder X] {l : List X} {q : NonUnitalFreeAlgebra R X}
    (hq : q ∈ doubleCommLieSpan R l) (z : X) :
    lieBracket q (NonUnitalFreeAlgebra.of z) ∈ doubleCommLieSpan R (l ++ [z]) :=
  lieBracket_span_mem hq _ fun _ hmem ↦ by
    rcases hmem with ⟨m, hm, hu⟩
    exact Submodule.subset_span ⟨m ++ [z], hm.append_right [z], hu.bracket_var z⟩

private theorem lieBracket_comm_mem_doubleCommLieSpan {R : Type*} [CommRing R]
    {X : Type*} [LinearOrder X] {l₁ m₂ : List X} {q : NonUnitalFreeAlgebra R X}
    (hq : q ∈ doubleCommLieSpan R l₁) (hm₂ : 2 ≤ m₂.length) :
    lieBracket q (varCommutator R m₂) ∈ doubleCommLieSpan R (l₁ ++ m₂) :=
  lieBracket_span_mem hq _ fun _ hmem ↦ by
    rcases hmem with ⟨m₁, hm₁, hu⟩
    exact Submodule.subset_span ⟨m₁ ++ m₂, hm₁.append_right m₂, hu.bracket_comm hm₂⟩

private theorem lieBracket_pair_mem_doubleCommLieSpan {R : Type*} [CommRing R]
    {X : Type*} [LinearOrder X] {l₁ : List X} {u : NonUnitalFreeAlgebra R X}
    (hu : u ∈ orderedCommSpan R l₁ ⊔ doubleCommLieSpan R l₁) (a b : X) :
    lieBracket u (varCommutator R [a, b]) ∈ doubleCommLieSpan R (l₁ ++ [a, b]) := by
  have hord_case : ∀ {x y : X}, y < x →
      lieBracket u (varCommutator R [x, y]) ∈ doubleCommLieSpan R (l₁ ++ [x, y]) := by
    intro x y hxy
    have hxy_ord : IsOrderedVarList [x, y] := ⟨hxy, List.pairwise_singleton _ _⟩
    rw [Submodule.mem_sup] at hu
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := hu
    rw [lieBracket_add_left]
    refine add_mem (lieBracket_span_mem hu₁ _ fun _ hmem ↦ by
      rcases hmem with ⟨l', hl', ho, rfl⟩
      exact Submodule.subset_span ⟨l' ++ [x, y], hl'.append_right [x, y], .base ho hxy_ord⟩)
      (lieBracket_comm_mem_doubleCommLieSpan hu₂ (by simp))
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hswap : varCommutator R [a, b] = -varCommutator R [b, a] := by simp [varCommutator_pair]
    have hperm : (l₁ ++ [b, a]).Perm (l₁ ++ [a, b]) :=
      List.Perm.refl l₁ |>.append (List.Perm.swap a b [])
    rw [hswap, lieBracket_neg_right, ← doubleCommLieSpan_congr_perm hperm]
    exact neg_mem (hord_case hab)
  · have hself : varCommutator R [a, a] = 0 := by simp [varCommutator_pair]
    have h0 : lieBracket u 0 = 0 := by simp [lieBracket_def]
    rw [hself, h0]; exact Submodule.zero_mem _
  · exact hord_case hba

private noncomputable def foldLie {R : Type*} [CommRing R] {X : Type*}
    (u : NonUnitalFreeAlgebra R X) (tail : List X) : NonUnitalFreeAlgebra R X :=
  tail.foldl (fun acc z ↦ lieBracket acc (NonUnitalFreeAlgebra.of z)) u

private theorem foldLie_cons {R : Type*} [CommRing R] {X : Type*}
    (u : NonUnitalFreeAlgebra R X) (z : X) (zs : List X) :
    foldLie u (z :: zs) = foldLie (lieBracket u (NonUnitalFreeAlgebra.of z)) zs := rfl

private theorem foldLie_sub {R : Type*} [CommRing R] {X : Type*}
    (u₁ u₂ : NonUnitalFreeAlgebra R X) (tail : List X) :
    foldLie (u₁ - u₂) tail = foldLie u₁ tail - foldLie u₂ tail := by
  induction tail generalizing u₁ u₂ with
  | nil => rfl
  | cons z zs ih => simp only [foldLie_cons, lieBracket_sub_left, ih]

private theorem varCommutator_append_eq_foldLie (R : Type*) [CommRing R] {X : Type*}
    {pfx : List X} (hpfx : pfx ≠ []) (tail : List X) :
    varCommutator R (pfx ++ tail) = foldLie (varCommutator R pfx) tail := by
  cases pfx with
  | nil => contradiction
  | cons x xs => simp [varCommutator, foldLie, lieBracket_def, List.foldl_append]

private theorem foldLie_mem_doubleCommLieSpan {R : Type*} [CommRing R]
    {X : Type*} [LinearOrder X] {l : List X} {q : NonUnitalFreeAlgebra R X}
    (hq : q ∈ doubleCommLieSpan R l) (tail : List X) :
    foldLie q tail ∈ doubleCommLieSpan R (l ++ tail) := by
  induction tail generalizing l q with
  | nil => rw [List.append_nil]; exact hq
  | cons z zs ih =>
    rw [foldLie_cons]
    simpa [List.append_assoc] using ih (lieBracket_of_mem_doubleCommLieSpan hq z)

private theorem adj_swap_mem_doubleCommLieSpan {R : Type*} [CommRing R]
    {X : Type*} [LinearOrder X] {pfx : List X} (hpfx : pfx ≠ [])
    (hu : varCommutator R pfx ∈ orderedCommSpan R pfx ⊔ doubleCommLieSpan R pfx)
    (a b : X) (sfx : List X) :
    varCommutator R (pfx ++ a :: b :: sfx) - varCommutator R (pfx ++ b :: a :: sfx) ∈
      doubleCommLieSpan R (pfx ++ a :: b :: sfx) := by
  rw [varCommutator_append_eq_foldLie R hpfx, varCommutator_append_eq_foldLie R hpfx,
    foldLie_cons, foldLie_cons, foldLie_cons, foldLie_cons, ← foldLie_sub]
  have hjac :
      lieBracket (lieBracket (varCommutator R pfx) (NonUnitalFreeAlgebra.of a))
          (NonUnitalFreeAlgebra.of b) -
        lieBracket (lieBracket (varCommutator R pfx) (NonUnitalFreeAlgebra.of b))
          (NonUnitalFreeAlgebra.of a) =
        lieBracket (varCommutator R pfx) (varCommutator R [a, b]) := by
    rw [lieBracket_jacobi (varCommutator R pfx) (NonUnitalFreeAlgebra.of a)
      (NonUnitalFreeAlgebra.of b)]
    simp [varCommutator_pair, lieBracket_def]
  rw [hjac]
  simpa [List.append_assoc] using
    foldLie_mem_doubleCommLieSpan (lieBracket_pair_mem_doubleCommLieSpan hu a b) sfx

private def ordIns {X : Type*} [LinearOrder X] (z : X) : List X → List X
  | [] => [z]
  | y :: ys => if z ≤ y then z :: y :: ys else y :: ordIns z ys

private theorem ordIns_perm {X : Type*} [LinearOrder X] (z : X) (ys : List X) :
    (ordIns z ys).Perm (z :: ys) := by
  induction ys with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [ordIns]; split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons y).trans (List.Perm.swap z y ys)

private theorem mem_ordIns_iff {X : Type*} [LinearOrder X] {z w : X} {ys : List X} :
    w ∈ ordIns z ys ↔ w = z ∨ w ∈ ys :=
  (ordIns_perm z ys).mem_iff.trans List.mem_cons

private theorem pairwise_ordIns {X : Type*} [LinearOrder X] (z : X) {ys : List X}
    (hys : ys.Pairwise (· ≤ ·)) : (ordIns z ys).Pairwise (· ≤ ·) := by
  induction ys with
  | nil => exact List.pairwise_singleton _ _
  | cons y ys ih =>
    rw [List.pairwise_cons] at hys
    simp only [ordIns]; split_ifs with hzy
    · rw [List.pairwise_cons, List.pairwise_cons]
      exact ⟨fun w hw ↦ by
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hzy
        · exact hzy.trans (hys.1 w hw'), hys⟩
    · have hyz : y ≤ z := le_of_not_ge hzy
      rw [List.pairwise_cons]
      refine ⟨fun w hw ↦ ?_, ih hys.2⟩
      rcases mem_ordIns_iff.mp hw with rfl | hw'
      · exact hyz
      · exact hys.1 w hw'

private theorem push_last_to_front_mem {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    {N : ℕ}
    (ih : ∀ m : List X, 2 ≤ m.length → m.length < N →
      varCommutator R m ∈ orderedCommSpan R m ⊔ doubleCommLieSpan R m)
    (pfx ys : List X) (z : X) (hpfx : 2 ≤ pfx.length)
    (hlen : (pfx ++ ys ++ [z]).length = N) :
    varCommutator R (pfx ++ ys ++ [z]) - varCommutator R (pfx ++ z :: ys) ∈
      doubleCommLieSpan R (pfx ++ ys ++ [z]) := by
  induction ys generalizing pfx with
  | nil => simp
  | cons y ys' ih_ys =>
    have hpfx_ne : pfx ≠ [] := by intro h; simp [h] at hpfx
    have hpfx' : 2 ≤ (pfx ++ [y]).length := by simp; omega
    have hlen' : ((pfx ++ [y]) ++ ys' ++ [z]).length = N := by
      simpa [List.append_assoc] using hlen
    have hstep1 := ih_ys (pfx ++ [y]) hpfx' hlen'
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hstep1
    have hpfx_lt : pfx.length < N := by
      simp only [List.length_append, List.length_cons] at hlen; omega
    have hstep2 := adj_swap_mem_doubleCommLieSpan hpfx_ne (ih pfx hpfx hpfx_lt) y z ys'
    have hperm : (pfx ++ y :: z :: ys').Perm (pfx ++ (y :: ys' ++ [z])) :=
      List.Perm.refl pfx |>.append (List.Perm.cons y (by
        simpa using (List.perm_append_singleton z ys').symm))
    rw [doubleCommLieSpan_congr_perm hperm] at hstep2
    have hsum := add_mem hstep1 hstep2
    have heq :
        (varCommutator R (pfx ++ (y :: (ys' ++ [z]))) - varCommutator R (pfx ++ y :: z :: ys')) +
          (varCommutator R (pfx ++ y :: z :: ys') - varCommutator R (pfx ++ z :: y :: ys')) =
        varCommutator R (pfx ++ (y :: ys') ++ [z]) - varCommutator R (pfx ++ z :: y :: ys') := by
      simp only [List.append_assoc, List.cons_append]; abel
    rw [heq] at hsum; simpa [List.append_assoc] using hsum

private theorem ordIns_after_pfx_mem {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    {N : ℕ}
    (ih : ∀ m : List X, 2 ≤ m.length → m.length < N →
      varCommutator R m ∈ orderedCommSpan R m ⊔ doubleCommLieSpan R m)
    (pfx ys : List X) (z : X) (hpfx : 2 ≤ pfx.length)
    (hlen : (pfx ++ z :: ys).length = N) :
    varCommutator R (pfx ++ z :: ys) - varCommutator R (pfx ++ ordIns z ys) ∈
      doubleCommLieSpan R (pfx ++ z :: ys) := by
  induction ys generalizing pfx with
  | nil => simp [ordIns]
  | cons y ys' ih_ys =>
    simp only [ordIns]; split_ifs with hzy
    · simp
    · have hpfx_ne : pfx ≠ [] := by intro h; simp [h] at hpfx
      have hpfx_lt : pfx.length < N := by
        simp only [List.length_append, List.length_cons] at hlen; omega
      have hswap := adj_swap_mem_doubleCommLieSpan hpfx_ne (ih pfx hpfx hpfx_lt) z y ys'
      have hpfx' : 2 ≤ (pfx ++ [y]).length := by simp; omega
      have hlen' : ((pfx ++ [y]) ++ z :: ys').length = N := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
      have hrec := ih_ys (pfx ++ [y]) hpfx' hlen'
      simp only [List.append_assoc, List.cons_append, List.nil_append] at hrec
      have hperm : (pfx ++ y :: z :: ys').Perm (pfx ++ z :: y :: ys') :=
        List.Perm.refl pfx |>.append (List.Perm.swap z y ys')
      rw [doubleCommLieSpan_congr_perm hperm] at hrec
      have hsum := add_mem hswap hrec
      have heq :
          (varCommutator R (pfx ++ z :: y :: ys') - varCommutator R (pfx ++ y :: z :: ys')) +
            (varCommutator R (pfx ++ y :: z :: ys') -
              varCommutator R (pfx ++ y :: ordIns z ys')) =
          varCommutator R (pfx ++ z :: y :: ys') -
            varCommutator R (pfx ++ y :: ordIns z ys') := by abel
      rwa [heq] at hsum

/-- **Multihomogeneous Lie-bracket commutator straightening**: every variable commutator
`varCommutator R l` (`2 ≤ l.length`) belongs to the sum of `orderedCommSpan R l` and
`doubleCommLieSpan R l`. -/
theorem varCommutator_mem_ordered_sup_doubleComm (R : Type*) [CommRing R]
    {X : Type*} [LinearOrder X] {l : List X} (hl : 2 ≤ l.length) :
    varCommutator R l ∈ orderedCommSpan R l ⊔ doubleCommLieSpan R l := by
  have hmain : ∀ N : ℕ, ∀ m : List X, 2 ≤ m.length → m.length = N →
      varCommutator R m ∈ orderedCommSpan R m ⊔ doubleCommLieSpan R m := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro m hm hN
      have ih' : ∀ k : List X, 2 ≤ k.length → k.length < N →
          varCommutator R k ∈ orderedCommSpan R k ⊔ doubleCommLieSpan R k :=
        fun k hk hlt ↦ ih k.length hlt k hk rfl
      rcases Nat.eq_or_lt_of_le hm with hlen2 | hgt2
      · rcases m with _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩
        · simp at hlen2
        · simp at hlen2
        · rcases lt_trichotomy x₁ x₂ with h12 | rfl | h21
          · have hswap : varCommutator R [x₁, x₂] = -varCommutator R [x₂, x₁] := by
              simp [varCommutator_pair]
            rw [hswap]
            exact neg_mem (Submodule.mem_sup_left (Submodule.subset_span
              ⟨[x₂, x₁], List.Perm.swap x₁ x₂ [], ⟨h12, List.pairwise_singleton _ _⟩, rfl⟩))
          · have h0 : varCommutator R [x₁, x₁] = 0 := by simp [varCommutator_pair]
            rw [h0]; exact Submodule.zero_mem _
          · exact Submodule.mem_sup_left (Submodule.subset_span
              ⟨[x₁, x₂], List.Perm.refl _, ⟨h21, List.pairwise_singleton _ _⟩, rfl⟩)
        · simp at hlen2
      · have hex : ∃ (l₀ : List X) (z : X), m = l₀ ++ [z] := by
          rcases hm_rev : m.reverse with _ | ⟨z, rev₀⟩
          · have : m = [] := List.reverse_eq_nil_iff.mp hm_rev; simp [this] at hgt2
          · exact ⟨rev₀.reverse, z, by simpa using congrArg List.reverse hm_rev⟩
        obtain ⟨l₀, z, rfl⟩ := hex
        have hl₀_len : 2 ≤ l₀.length := by simp at hgt2; omega
        have hl₀_lt : l₀.length < N := by rw [← hN]; simp
        have hl₀_ne : l₀ ≠ [] := by intro h; simp [h] at hl₀_len
        obtain ⟨u₁, hu₁, u₂, hu₂, hequ⟩ := Submodule.mem_sup.mp (ih' l₀ hl₀_len hl₀_lt)
        have hstep : varCommutator R (l₀ ++ [z]) =
            lieBracket u₁ (NonUnitalFreeAlgebra.of z) +
              lieBracket u₂ (NonUnitalFreeAlgebra.of z) := by
          rw [varCommutator_append_singleton R hl₀_ne z, ← lieBracket_def, ← hequ,
            lieBracket_add_left]
        rw [hstep]
        clear hequ hstep
        refine add_mem (lieBracket_span_mem hu₁ _ fun _ hmem ↦ by
            obtain ⟨l', hl'_perm, hl'_ord, rfl⟩ := hmem
            rcases l' with _ | ⟨x₁, _ | ⟨x₂, ys⟩⟩
            · cases hl'_ord
            · cases hl'_ord
            · obtain ⟨hx₂x₁, hp_x₂ys⟩ := hl'_ord
              rw [List.pairwise_cons] at hp_x₂ys
              obtain ⟨hx₂_le_ys, hp_ys⟩ := hp_x₂ys
              have hcomm_eq :
                  lieBracket (varCommutator R (x₁ :: x₂ :: ys)) (NonUnitalFreeAlgebra.of z) =
                    varCommutator R ([x₁, x₂] ++ ys ++ [z]) := by
                rw [lieBracket_def, ← varCommutator_append_singleton R (List.cons_ne_nil _ _) z]
                rfl
              rw [hcomm_eq]
              have htot_perm : ([x₁, x₂] ++ ys ++ [z]).Perm (l₀ ++ [z]) := by
                simpa [List.append_assoc] using hl'_perm.append_right [z]
              have htot_len : ([x₁, x₂] ++ ys ++ [z]).length = N := by
                rw [htot_perm.length_eq, hN]
              have hpush := push_last_to_front_mem ih' [x₁, x₂] ys z (by simp) htot_len
              rw [doubleCommLieSpan_congr_perm htot_perm] at hpush
              have hfront_perm : ([x₁, x₂] ++ z :: ys).Perm (l₀ ++ [z]) :=
                (List.Perm.refl [x₁, x₂] |>.append
                  (List.perm_append_singleton z ys).symm).trans htot_perm
              have hfront_len : ([x₁, x₂] ++ z :: ys).length = N := by
                rw [hfront_perm.length_eq, hN]
              have hsub_add : ∀ {A B : NonUnitalFreeAlgebra R X},
                  A - B ∈ doubleCommLieSpan R (l₀ ++ [z]) →
                  B ∈ orderedCommSpan R (l₀ ++ [z]) ⊔ doubleCommLieSpan R (l₀ ++ [z]) →
                  A ∈ orderedCommSpan R (l₀ ++ [z]) ⊔ doubleCommLieSpan R (l₀ ++ [z]) :=
                fun hAB hB ↦ by
                  have := add_mem (Submodule.mem_sup_right hAB) hB
                  rwa [sub_add_cancel] at this
              refine hsub_add hpush ?_
              rcases le_or_gt x₂ z with hx₂z | hzx₂
              · have hins := ordIns_after_pfx_mem ih' [x₁, x₂] ys z (by simp) hfront_len
                rw [doubleCommLieSpan_congr_perm hfront_perm] at hins
                refine hsub_add hins (Submodule.mem_sup_left (Submodule.subset_span
                  ⟨x₁ :: x₂ :: ordIns z ys,
                    (List.Perm.refl [x₁, x₂] |>.append (ordIns_perm z ys)).trans hfront_perm,
                    ⟨hx₂x₁, List.pairwise_cons.mpr ⟨fun w hw ↦ ?_, pairwise_ordIns z hp_ys⟩⟩,
                    rfl⟩))
                rcases mem_ordIns_iff.mp hw with rfl | hw'
                · exact hx₂z
                · exact hx₂_le_ys w hw'
              · have hjac :
                    varCommutator R ([x₁, x₂] ++ z :: ys) =
                      varCommutator R (x₁ :: z :: x₂ :: ys) -
                        varCommutator R ([x₂, z] ++ x₁ :: ys) := by
                  have h2ne : ∀ a b : X, [a, b] ≠ [] := fun _ _ ↦ List.cons_ne_nil _ _
                  change varCommutator R ([x₁, x₂] ++ (z :: ys)) =
                    varCommutator R ([x₁, z] ++ (x₂ :: ys)) -
                      varCommutator R ([x₂, z] ++ (x₁ :: ys))
                  rw [varCommutator_append_eq_foldLie R (h2ne x₁ x₂),
                    varCommutator_append_eq_foldLie R (h2ne x₁ z),
                    varCommutator_append_eq_foldLie R (h2ne x₂ z),
                    foldLie_cons, foldLie_cons, foldLie_cons, ← foldLie_sub]
                  congr 1; simp only [varCommutator_pair, lieBracket_def, sub_mul, mul_sub,
                    mul_assoc]
                  abel
                rw [hjac]
                have hterm1 : varCommutator R (x₁ :: z :: x₂ :: ys) ∈
                    orderedCommSpan R (l₀ ++ [z]) ⊔ doubleCommLieSpan R (l₀ ++ [z]) := by
                  refine Submodule.mem_sup_left (Submodule.subset_span ⟨x₁ :: z :: x₂ :: ys,
                    (List.Perm.cons x₁ (List.Perm.swap x₂ z ys)).trans hfront_perm,
                    ⟨hzx₂.trans hx₂x₁, List.pairwise_cons.mpr ⟨fun w hw ↦ ?_,
                      List.pairwise_cons.mpr ⟨hx₂_le_ys, hp_ys⟩⟩⟩, rfl⟩)
                  rcases List.mem_cons.mp hw with rfl | hw'
                  · exact hzx₂.le
                  · exact hzx₂.le.trans (hx₂_le_ys w hw')
                have hterm2_perm : ([x₂, z] ++ x₁ :: ys).Perm (l₀ ++ [z]) :=
                  ((List.Perm.cons x₂ (List.Perm.swap x₁ z ys)).trans
                    (List.Perm.swap x₁ x₂ (z :: ys))).trans hfront_perm
                have hins2 := ordIns_after_pfx_mem ih' [x₂, z] ys x₁ (by simp)
                  (by rw [hterm2_perm.length_eq, hN])
                rw [doubleCommLieSpan_congr_perm hterm2_perm] at hins2
                have hterm2 : varCommutator R ([x₂, z] ++ x₁ :: ys) ∈
                    orderedCommSpan R (l₀ ++ [z]) ⊔ doubleCommLieSpan R (l₀ ++ [z]) := by
                  refine hsub_add hins2 (Submodule.mem_sup_left (Submodule.subset_span
                    ⟨x₂ :: z :: ordIns x₁ ys,
                      (List.Perm.refl [x₂, z] |>.append (ordIns_perm x₁ ys)).trans hterm2_perm,
                      ⟨hzx₂, List.pairwise_cons.mpr ⟨fun w hw ↦ ?_, pairwise_ordIns x₁ hp_ys⟩⟩,
                      rfl⟩))
                  rcases mem_ordIns_iff.mp hw with rfl | hw'
                  · exact (hzx₂.trans hx₂x₁).le
                  · exact hzx₂.le.trans (hx₂_le_ys w hw')
                exact sub_mem hterm1 hterm2)
          (Submodule.mem_sup_right (lieBracket_of_mem_doubleCommLieSpan hu₂ z))
  exact hmain l.length l hl rfl

/-- `OrderedCommProdTerm R k m p` states that `p` is the product `neProd` of `k` ordered variable
commutators whose underlying ordered variable lists concatenate to `m`. -/
def OrderedCommProdTerm (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (k : ℕ) (m : List X) (p : NonUnitalFreeAlgebra R X) : Prop :=
  ∃ ls : List (List X), ls.length = k ∧ (∀ l ∈ ls, IsOrderedVarList l) ∧
    ls.flatten = m ∧ p = neProd (ls.map (varCommutator R))

/-- Definitional formula for `OrderedCommProdTerm`. -/
theorem orderedCommProdTerm_def (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (k : ℕ) (m : List X) (p : NonUnitalFreeAlgebra R X) :
    OrderedCommProdTerm R k m p =
      (∃ ls : List (List X), ls.length = k ∧ (∀ l ∈ ls, IsOrderedVarList l) ∧
        ls.flatten = m ∧ p = neProd (ls.map (varCommutator R))) := rfl

/-- Every `OrderedCommProdTerm R k m p` is a `neProd` of `k` elements satisfying
`IsOrderedVarCommutator R`. -/
theorem OrderedCommProdTerm.exists_neProd_ordered {R : Type*} [CommRing R]
    {X : Type*} [LinearOrder X] {k : ℕ} {m : List X} {p : NonUnitalFreeAlgebra R X}
    (hp : OrderedCommProdTerm R k m p) :
    ∃ cs : List (NonUnitalFreeAlgebra R X),
      cs.length = k ∧ (∀ c ∈ cs, IsOrderedVarCommutator R c) ∧ p = neProd cs := by
  obtain ⟨ls, hlen, hord, _, rfl⟩ := hp
  refine ⟨ls.map (varCommutator R), by simp [hlen], ?_, rfl⟩
  intro c hc; obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc; exact ⟨l, hord l hl, rfl⟩

/-- `R`-submodule spanned by products of at least two ordered variable commutators whose
concatenated variable list is a permutation of `l`. -/
noncomputable def orderedCommProdSpan (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (l : List X) : Submodule R (NonUnitalFreeAlgebra R X) :=
  Submodule.span R {p | ∃ (k : ℕ) (m : List X), 2 ≤ k ∧ m.Perm l ∧ OrderedCommProdTerm R k m p}

/-- Definitional formula for `orderedCommProdSpan`. -/
theorem orderedCommProdSpan_def (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    (l : List X) :
    orderedCommProdSpan R l =
      Submodule.span R
        {p | ∃ (k : ℕ) (m : List X), 2 ≤ k ∧ m.Perm l ∧ OrderedCommProdTerm R k m p} := rfl

private theorem orderedCommProdSpan_congr_perm {R : Type*} [CommRing R]
    {X : Type*} [LinearOrder X] {l₁ l₂ : List X} (h : l₁.Perm l₂) :
    orderedCommProdSpan R l₁ = orderedCommProdSpan R l₂ :=
  le_antisymm
    (Submodule.span_mono fun _ ⟨k, m, hk, hm, hp⟩ ↦ ⟨k, m, hk, hm.trans h, hp⟩)
    (Submodule.span_mono fun _ ⟨k, m, hk, hm, hp⟩ ↦ ⟨k, m, hk, hm.trans h.symm, hp⟩)

private noncomputable def orderedAtLeastOneSpan (R : Type*) [CommRing R]
    {X : Type*} [LinearOrder X] (l : List X) : Submodule R (NonUnitalFreeAlgebra R X) :=
  Submodule.span R {p | ∃ (k : ℕ) (m : List X), 1 ≤ k ∧ m.Perm l ∧ OrderedCommProdTerm R k m p}

private theorem sup_ordered_eq_atLeastOneSpan {R : Type*} [CommRing R]
    {X : Type*} [LinearOrder X] (l : List X) :
    orderedCommSpan R l ⊔ orderedCommProdSpan R l = orderedAtLeastOneSpan R l := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · refine Submodule.span_mono fun p hp ↦ ?_
      obtain ⟨l', hl', ho, rfl⟩ := hp
      exact ⟨1, l', le_rfl, hl', ⟨[l'], rfl, by simp [ho], by simp, rfl⟩⟩
    · refine Submodule.span_mono fun p hp ↦ ?_
      obtain ⟨k, m, hk, hm, hp⟩ := hp
      exact ⟨k, m, by omega, hm, hp⟩
  · refine Submodule.span_le.mpr fun p hp ↦ ?_
    obtain ⟨k, m, hk, hm, ⟨ls, rfl, hord, rfl, rfl⟩⟩ := hp
    rcases Nat.eq_or_lt_of_le hk with h1 | h2
    · rcases ls with _ | ⟨l₁, _ | _⟩
      · simp at h1
      · simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hm
        exact Submodule.mem_sup_left (Submodule.subset_span
          ⟨l₁, hm, hord l₁ List.mem_cons_self, rfl⟩)
      · simp at h1
    · exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨ls.length, ls.flatten, h2, hm, ⟨ls, rfl, hord, rfl, rfl⟩⟩)

private theorem mul_mem_orderedCommProdSpan {R : Type*} [CommRing R]
    {X : Type*} [LinearOrder X] {l₁ l₂ : List X} {u v : NonUnitalFreeAlgebra R X}
    (hu : u ∈ orderedAtLeastOneSpan R l₁) (hv : v ∈ orderedAtLeastOneSpan R l₂) :
    u * v ∈ orderedCommProdSpan R (l₁ ++ l₂) := by
  induction hu using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ iha ihb => rw [add_mul]; exact add_mem iha ihb
  | smul r a _ iha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r iha
  | mem a ha =>
    obtain ⟨k₁, m₁, hk₁, hm₁, ⟨ls₁, rfl, hord₁, rfl, rfl⟩⟩ := ha
    induction hv using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add c d _ _ ihc ihd => rw [mul_add]; exact add_mem ihc ihd
    | smul r c _ ihc => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ihc
    | mem b hb =>
      obtain ⟨k₂, m₂, hk₂, hm₂, ⟨ls₂, rfl, hord₂, rfl, rfl⟩⟩ := hb
      have hne₁ : ls₁.map (varCommutator R) ≠ [] := by
        intro h; rw [List.map_eq_nil_iff] at h; simp [h] at hk₁
      have hne₂ : ls₂.map (varCommutator R) ≠ [] := by
        intro h; rw [List.map_eq_nil_iff] at h; simp [h] at hk₂
      rw [← neProd_append_of_ne_nil hne₁ hne₂, ← List.map_append]
      refine Submodule.subset_span ⟨(ls₁ ++ ls₂).length, (ls₁ ++ ls₂).flatten,
        by simp; omega, by rw [List.flatten_append]; exact hm₁.append hm₂,
        ⟨ls₁ ++ ls₂, rfl, fun l hl ↦ ?_, rfl, rfl⟩⟩
      rcases List.mem_append.mp hl with hl₁ | hl₂
      · exact hord₁ l hl₁
      · exact hord₂ l hl₂

private theorem lieBracket_neProd_of_mem {R : Type*} [CommRing R]
    {X : Type*} [LinearOrder X] (ls : List (List X)) (z : X)
    (hls : 1 ≤ ls.length) (hord : ∀ l ∈ ls, IsOrderedVarList l)
    (hstep : ∀ l ∈ ls, varCommutator R (l ++ [z]) ∈ orderedAtLeastOneSpan R (l ++ [z])) :
    lieBracket (neProd (ls.map (varCommutator R))) (NonUnitalFreeAlgebra.of z) ∈
      if 2 ≤ ls.length then orderedCommProdSpan R (ls.flatten ++ [z])
      else orderedAtLeastOneSpan R (ls.flatten ++ [z]) := by
  induction ls with
  | nil => simp at hls
  | cons l₁ rest ih =>
    cases rest with
    | nil =>
      simp only [List.length_singleton, Nat.not_ofNat_le_one, ↓reduceIte, List.map_cons,
        List.map_nil, neProd_singleton, List.flatten_cons, List.flatten_nil, List.append_nil]
      have hne : l₁ ≠ [] := by
        have := (hord l₁ List.mem_cons_self).two_le_length; intro h; simp [h] at this
      rw [lieBracket_def, ← varCommutator_append_singleton R hne z]
      exact hstep l₁ List.mem_cons_self
    | cons l₂ tail =>
      simp only [List.length_cons, Nat.le_add_left, ↓reduceIte, List.map_cons, neProd_cons_cons,
        lieBracket_mul_left, List.flatten_cons]
      have hl₁_ord : IsOrderedVarList l₁ := hord l₁ List.mem_cons_self
      have hl₁_mem : varCommutator R l₁ ∈ orderedAtLeastOneSpan R l₁ :=
        Submodule.subset_span ⟨1, l₁, le_rfl, List.Perm.refl _,
          ⟨[l₁], rfl, by simp [hl₁_ord], by simp, rfl⟩⟩
      have hrest_ih := ih (by simp) (fun l hl ↦ hord l (List.mem_cons_of_mem _ hl))
        (fun l hl ↦ hstep l (List.mem_cons_of_mem _ hl))
      have hrest_at1 :
          lieBracket (neProd ((l₂ :: tail).map (varCommutator R))) (NonUnitalFreeAlgebra.of z) ∈
            orderedAtLeastOneSpan R ((l₂ :: tail).flatten ++ [z]) := by
        split_ifs at hrest_ih with h2
        · rw [← sup_ordered_eq_atLeastOneSpan]; exact Submodule.mem_sup_right hrest_ih
        · exact hrest_ih
      have hterm1 :
          varCommutator R l₁ *
            lieBracket (neProd ((l₂ :: tail).map (varCommutator R)))
              (NonUnitalFreeAlgebra.of z) ∈
            orderedCommProdSpan R ((l₁ ++ (l₂ :: tail).flatten) ++ [z]) := by
        simpa [List.append_assoc] using mul_mem_orderedCommProdSpan hl₁_mem hrest_at1
      have hl₁_ne : l₁ ≠ [] := by
        have := hl₁_ord.two_le_length; intro h; simp [h] at this
      have hl₁_z :
          lieBracket (varCommutator R l₁) (NonUnitalFreeAlgebra.of z) ∈
            orderedAtLeastOneSpan R (l₁ ++ [z]) := by
        rw [lieBracket_def, ← varCommutator_append_singleton R hl₁_ne z]
        exact hstep l₁ List.mem_cons_self
      have hrest_prod :
          neProd ((l₂ :: tail).map (varCommutator R)) ∈
            orderedAtLeastOneSpan R (l₂ :: tail).flatten :=
        Submodule.subset_span ⟨(l₂ :: tail).length, (l₂ :: tail).flatten, by simp,
          List.Perm.refl _, ⟨l₂ :: tail, rfl,
            fun l hl ↦ hord l (List.mem_cons_of_mem _ hl), rfl, rfl⟩⟩
      have hterm2_raw := mul_mem_orderedCommProdSpan hl₁_z hrest_prod
      have hperm2 :
          ((l₁ ++ [z]) ++ (l₂ :: tail).flatten).Perm ((l₁ ++ (l₂ :: tail).flatten) ++ [z]) := by
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.refl l₁ |>.append (List.perm_append_singleton z _).symm
      rw [orderedCommProdSpan_congr_perm hperm2] at hterm2_raw
      exact add_mem hterm1 hterm2_raw

/-- Every `DoubleCommLieTerm R m q` belongs to `orderedCommProdSpan R m`. -/
theorem DoubleCommLieTerm.mem_orderedCommProdSpan {R : Type*} [CommRing R]
    {X : Type*} [LinearOrder X] {m : List X} {q : NonUnitalFreeAlgebra R X}
    (hq : DoubleCommLieTerm R m q) : q ∈ orderedCommProdSpan R m := by
  have hmain : ∀ N : ℕ, ∀ {m' : List X} {q' : NonUnitalFreeAlgebra R X},
      DoubleCommLieTerm R m' q' → m'.length = N → q' ∈ orderedCommProdSpan R m' := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro m' q' hterm hN
      have hvar_lt : ∀ k : List X, 2 ≤ k.length → k.length < N →
          varCommutator R k ∈ orderedAtLeastOneSpan R k := by
        intro k hk hlt
        rw [← sup_ordered_eq_atLeastOneSpan]
        have hstr := varCommutator_mem_ordered_sup_doubleComm R hk
        have hle : doubleCommLieSpan R k ≤ orderedCommProdSpan R k := by
          refine Submodule.span_le.mpr ?_
          rintro u ⟨m₀, hm₀, hu⟩
          have hm₀_lt : m₀.length < N := by rwa [hm₀.length_eq]
          rw [← orderedCommProdSpan_congr_perm hm₀]
          exact ih m₀.length hm₀_lt hu rfl
        exact sup_le_sup_left hle _ hstr
      cases hterm with
      | @base l₁ l₂ hl₁ hl₂ =>
        have hp1 : varCommutator R l₁ * varCommutator R l₂ ∈
            orderedCommProdSpan R (l₁ ++ l₂) :=
          Submodule.subset_span ⟨2, l₁ ++ l₂, le_rfl, List.Perm.refl _,
            ⟨[l₁, l₂], rfl, by simp [hl₁, hl₂], by simp, by simp [neProd_cons_cons]⟩⟩
        have hp2 : varCommutator R l₂ * varCommutator R l₁ ∈
            orderedCommProdSpan R (l₁ ++ l₂) :=
          Submodule.subset_span ⟨2, l₂ ++ l₁, le_rfl, List.perm_append_comm,
            ⟨[l₂, l₁], rfl, by simp [hl₁, hl₂], by simp, by simp [neProd_cons_cons]⟩⟩
        exact sub_mem hp1 hp2
      | @bracket_var m₀ q₀ z hq₀ =>
        change lieBracket q₀ (NonUnitalFreeAlgebra.of z) ∈ orderedCommProdSpan R (m₀ ++ [z])
        have hm₀_lt : m₀.length < N := by rw [← hN]; simp
        have hq₀_span : q₀ ∈ orderedCommProdSpan R m₀ := ih m₀.length hm₀_lt hq₀ rfl
        clear hq₀
        refine lieBracket_span_mem hq₀_span _ fun p hp ↦ ?_
        obtain ⟨k, m₁, hk, hm₁, ⟨ls, rfl, hord, rfl, rfl⟩⟩ := hp
        have hstep : ∀ l ∈ ls,
            varCommutator R (l ++ [z]) ∈ orderedAtLeastOneSpan R (l ++ [z]) := by
          intro l hl
          have hl_two : 2 ≤ l.length := (hord l hl).two_le_length
          have hsum_ge : l.length + 2 ≤ ls.flatten.length := by
            rcases ls with _ | ⟨a, _ | ⟨b, rest⟩⟩
            · simp at hk
            · simp at hk
            · simp only [List.mem_cons, List.flatten_cons, List.length_append] at hl ⊢
              rcases hl with rfl | rfl | hl'
              · have := (hord b (List.mem_cons_of_mem _ List.mem_cons_self)).two_le_length; omega
              · have := (hord a List.mem_cons_self).two_le_length; omega
              · have ha := (hord a List.mem_cons_self).two_le_length
                have hl_le := (List.sublist_flatten_of_mem hl').length_le; omega
          have hflat_len : ls.flatten.length = m₀.length := hm₁.length_eq
          have hlt : (l ++ [z]).length < N := by
            rw [← hN]; simp only [List.length_append, List.length_singleton]; omega
          exact hvar_lt (l ++ [z]) (by simp; omega) hlt
        have hres := lieBracket_neProd_of_mem ls z (by omega) hord hstep
        simp only [hk, ↓reduceIte] at hres
        rwa [orderedCommProdSpan_congr_perm (hm₁.append_right [z])] at hres
      | @bracket_comm m₁ m₂ q₁ hq₁ hm₂ =>
        have hm₁_four := hq₁.four_le_length
        have hm₁_lt : m₁.length < N := by rw [← hN, List.length_append]; omega
        have hm₂_lt : m₂.length < N := by rw [← hN, List.length_append]; omega
        have hq₁_at1 : q₁ ∈ orderedAtLeastOneSpan R m₁ := by
          rw [← sup_ordered_eq_atLeastOneSpan]
          exact Submodule.mem_sup_right (ih m₁.length hm₁_lt hq₁ rfl)
        have hm₂_at1 : varCommutator R m₂ ∈ orderedAtLeastOneSpan R m₂ :=
          hvar_lt m₂ hm₂ hm₂_lt
        have hp1 := mul_mem_orderedCommProdSpan hq₁_at1 hm₂_at1
        have hp2 := mul_mem_orderedCommProdSpan hm₂_at1 hq₁_at1
        rw [orderedCommProdSpan_congr_perm List.perm_append_comm] at hp2
        exact sub_mem hp1 hp2
  exact hmain m.length hq rfl

/-- **Multihomogeneous associative commutator straightening**: every variable commutator
`varCommutator R l` (`2 ≤ l.length`) belongs to the sum of `orderedCommSpan R l` and
`orderedCommProdSpan R l`. -/
theorem varCommutator_mem_ordered_sup_prod (R : Type*) [CommRing R]
    {X : Type*} [LinearOrder X] {l : List X} (hl : 2 ≤ l.length) :
    varCommutator R l ∈ orderedCommSpan R l ⊔ orderedCommProdSpan R l := by
  have hle : doubleCommLieSpan R l ≤ orderedCommProdSpan R l := by
    refine Submodule.span_le.mpr ?_
    rintro q ⟨m, hm, hq⟩
    rw [← orderedCommProdSpan_congr_perm hm]
    exact hq.mem_orderedCommProdSpan
  exact sup_le_sup_left hle _ (varCommutator_mem_ordered_sup_doubleComm R hl)

/-- Additive decomposition form of multihomogeneous commutator straightening: every variable
commutator `varCommutator R l` (`2 ≤ l.length`) splits as `v + v'` with `v ∈ orderedCommSpan R l`
and `v' ∈ orderedCommProdSpan R l`. -/
theorem varCommutator_eq_ordered_add_prod (R : Type*) [CommRing R]
    {X : Type*} [LinearOrder X] {l : List X} (hl : 2 ≤ l.length) :
    ∃ v v' : NonUnitalFreeAlgebra R X,
      v ∈ orderedCommSpan R l ∧ v' ∈ orderedCommProdSpan R l ∧
        varCommutator R l = v + v' := by
  obtain ⟨v, hv, v', hv', heq⟩ := Submodule.mem_sup.mp (varCommutator_mem_ordered_sup_prod R hl)
  exact ⟨v, v', hv, hv', heq.symm⟩

/-- Plain Lemma 1.3 decomposition (forgetting multidegree): every commutator of variables `p` in
`NonUnitalFreeAlgebra R X` splits as `v + v'` where `v` lies in the `R`-span of ordered variable
commutators and `v'` lies in the `R`-span of products `neProd cs` of at least two ordered variable
commutators. -/
theorem isVarCommutator_eq_ordered_add_prod {R : Type*} [CommRing R]
    {X : Type*} [LinearOrder X] {p : NonUnitalFreeAlgebra R X} (hp : IsVarCommutator R p) :
    ∃ v v' : NonUnitalFreeAlgebra R X,
      v ∈ Submodule.span R {q | IsOrderedVarCommutator R q} ∧
      v' ∈ Submodule.span R
        {q | ∃ cs : List (NonUnitalFreeAlgebra R X),
          2 ≤ cs.length ∧ (∀ c ∈ cs, IsOrderedVarCommutator R c) ∧ q = neProd cs} ∧
      p = v + v' := by
  obtain ⟨l, hl, rfl⟩ := hp
  obtain ⟨v, v', hv, hv', heq⟩ := varCommutator_eq_ordered_add_prod R hl
  refine ⟨v, v', ?_, ?_, heq⟩
  · refine Submodule.span_mono ?_ hv
    rintro _ ⟨l', _, ho, he⟩
    exact ⟨l', ho, he⟩
  · refine Submodule.span_mono ?_ hv'
    rintro _ ⟨k, _, hk, _, hprod⟩
    obtain ⟨cs, hlen, hcs, rfl⟩ := hprod.exists_neProd_ordered
    exact ⟨cs, hlen ▸ hk, hcs, rfl⟩

end Straightening

/-! ### 3. Spanning by sorted generator products and variable commutator products -/

section BasisSpan

/-- Inductive predicate for the three generator families of `NonUnitalFreeAlgebra R X`:
nonempty sorted generator products, nonempty products of variable commutators, and products of a
nonempty sorted generator product with a nonempty product of variable commutators. -/
inductive BasisSpanGen (R : Type*) [CommRing R] {X : Type*} [LinearOrder X] :
    NonUnitalFreeAlgebra R X → Prop
  | sorted_vars (xs : List X) :
      xs ≠ [] → xs.Pairwise (· ≤ ·) →
      BasisSpanGen R (neProd (xs.map NonUnitalFreeAlgebra.of))
  | comm_prod (ps : List (NonUnitalFreeAlgebra R X)) :
      ps ≠ [] → (∀ p ∈ ps, IsVarCommutator R p) →
      BasisSpanGen R (neProd ps)
  | sorted_vars_mul_comm_prod (xs : List X) (ps : List (NonUnitalFreeAlgebra R X)) :
      xs ≠ [] → xs.Pairwise (· ≤ ·) → ps ≠ [] → (∀ p ∈ ps, IsVarCommutator R p) →
      BasisSpanGen R (neProd (xs.map NonUnitalFreeAlgebra.of) * neProd ps)

/-- Equivalence characterizing `BasisSpanGen R f` as the three-way disjunction of sorted generator
products, commutator products, and their products. -/
@[grind =]
theorem basisSpanGen_iff (R : Type*) [CommRing R] {X : Type*} [LinearOrder X]
    {f : NonUnitalFreeAlgebra R X} :
    BasisSpanGen R f ↔
      (∃ xs : List X, xs ≠ [] ∧ xs.Pairwise (· ≤ ·) ∧
        f = neProd (xs.map NonUnitalFreeAlgebra.of)) ∨
      (∃ ps : List (NonUnitalFreeAlgebra R X), ps ≠ [] ∧ (∀ p ∈ ps, IsVarCommutator R p) ∧
        f = neProd ps) ∨
      (∃ (xs : List X) (ps : List (NonUnitalFreeAlgebra R X)),
        xs ≠ [] ∧ xs.Pairwise (· ≤ ·) ∧ ps ≠ [] ∧ (∀ p ∈ ps, IsVarCommutator R p) ∧
        f = neProd (xs.map NonUnitalFreeAlgebra.of) * neProd ps) := by
  constructor
  · rintro (⟨xs, hxs, hp⟩ | ⟨ps, hps, hc⟩ | ⟨xs, ps, hxs, hp, hps, hc⟩)
    · exact Or.inl ⟨xs, hxs, hp, rfl⟩
    · exact Or.inr (Or.inl ⟨ps, hps, hc, rfl⟩)
    · exact Or.inr (Or.inr ⟨xs, ps, hxs, hp, hps, hc, rfl⟩)
  · rintro (⟨xs, hxs, hp, rfl⟩ | ⟨ps, hps, hc, rfl⟩ | ⟨xs, ps, hxs, hp, hps, hc, rfl⟩)
    · exact .sorted_vars xs hxs hp
    · exact .comm_prod ps hps hc
    · exact .sorted_vars_mul_comm_prod xs ps hxs hp hps hc

private noncomputable def commProdSpan (R X : Type*) [CommRing R] :
    Submodule R (NonUnitalFreeAlgebra R X) :=
  Submodule.span R {q | ∃ qs : List (NonUnitalFreeAlgebra R X),
    qs ≠ [] ∧ (∀ c ∈ qs, IsVarCommutator R c) ∧ q = neProd qs}

private theorem mul_mem_commProdSpan_left {R X : Type*} [CommRing R]
    {p u : NonUnitalFreeAlgebra R X} (hp : IsVarCommutator R p) (hu : u ∈ commProdSpan R X) :
    p * u ∈ commProdSpan R X := by
  induction hu using Submodule.span_induction with
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ iha ihb => rw [mul_add]; exact add_mem iha ihb
  | smul r a _ iha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r iha
  | mem q hq =>
    obtain ⟨qs, hqs_ne, hqs_c, rfl⟩ := hq
    rcases qs with _ | ⟨q₁, qs'⟩
    · contradiction
    · rw [← neProd_cons_cons]
      refine Submodule.subset_span ⟨p :: q₁ :: qs', List.cons_ne_nil _ _, ?_, rfl⟩
      intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
      · exact hp
      · exact hqs_c c hc'

private theorem mul_mem_commProdSpan {R X : Type*} [CommRing R]
    {u v : NonUnitalFreeAlgebra R X} (hu : u ∈ commProdSpan R X) (hv : v ∈ commProdSpan R X) :
    u * v ∈ commProdSpan R X := by
  induction hu using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ iha ihb => rw [add_mul]; exact add_mem iha ihb
  | smul r a _ iha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r iha
  | mem a ha =>
    obtain ⟨ps, hps_ne, hps_c, rfl⟩ := ha
    induction hv using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add c d _ _ ihc ihd => rw [mul_add]; exact add_mem ihc ihd
    | smul r c _ ihc => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ihc
    | mem b hb =>
      obtain ⟨qs, hqs_ne, hqs_c, rfl⟩ := hb
      rw [← neProd_append_of_ne_nil hps_ne hqs_ne]
      refine Submodule.subset_span ⟨ps ++ qs, by simp [hps_ne], ?_, rfl⟩
      intro c hc; rcases List.mem_append.mp hc with hc₁ | hc₂
      · exact hps_c c hc₁
      · exact hqs_c c hc₂

private theorem commProdSpan_mul_of {R X : Type*} [CommRing R]
    {v : NonUnitalFreeAlgebra R X} (hv : v ∈ commProdSpan R X) (y : X) :
    ∃ u ∈ commProdSpan R X,
      v * NonUnitalFreeAlgebra.of y = NonUnitalFreeAlgebra.of y * v + u := by
  induction hv using Submodule.span_induction with
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ iha ihb =>
    obtain ⟨ua, hua, ha⟩ := iha
    obtain ⟨ub, hub, hb⟩ := ihb
    exact ⟨ua + ub, add_mem hua hub, by rw [add_mul, ha, hb, mul_add]; abel⟩
  | smul r a _ iha =>
    obtain ⟨ua, hua, ha⟩ := iha
    exact ⟨r • ua, Submodule.smul_mem _ r hua, by
      rw [smul_mul_assoc, ha, smul_add, mul_smul_comm]⟩
  | mem q hq =>
    obtain ⟨ps, hps_ne, hps_c, rfl⟩ := hq
    induction ps with
    | nil => contradiction
    | cons p rest ih =>
      have hp : IsVarCommutator R p := hps_c p List.mem_cons_self
      let p' := p * NonUnitalFreeAlgebra.of y - NonUnitalFreeAlgebra.of y * p
      cases rest with
      | nil =>
        refine ⟨p', Submodule.subset_span ⟨[p'], List.cons_ne_nil _ _, ?_, rfl⟩, by
          simp only [neProd_singleton, p']; abel⟩
        intro c hc; rcases List.mem_singleton.mp hc with rfl; exact hp.bracket_of y
      | cons p₂ rest' =>
        have hrc : ∀ c ∈ p₂ :: rest', IsVarCommutator R c :=
          fun c hc ↦ hps_c c (List.mem_cons_of_mem _ hc)
        obtain ⟨u, hu, heq⟩ := ih (List.cons_ne_nil _ _) hrc
        have hp'_rest : p' * neProd (p₂ :: rest') ∈ commProdSpan R X := by
          rw [← neProd_cons_cons]
          refine Submodule.subset_span ⟨p' :: p₂ :: rest', List.cons_ne_nil _ _, ?_, rfl⟩
          intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
          · exact hp.bracket_of y
          · exact hrc c hc'
        refine ⟨p * u + p' * neProd (p₂ :: rest'),
          add_mem (mul_mem_commProdSpan_left hp hu) hp'_rest, ?_⟩
        rw [neProd_cons_cons, mul_assoc, heq, mul_add]
        simp only [p', sub_mul, mul_assoc]; abel

private theorem sorted_mul_commProdSpan_mem {R : Type*} [CommRing R] {X : Type*}
    (xs : List X) {w : NonUnitalFreeAlgebra R X} (hw : w ∈ commProdSpan R X)
    {S : Set (NonUnitalFreeAlgebra R X)}
    (hgen : ∀ qs : List (NonUnitalFreeAlgebra R X), qs ≠ [] →
      (∀ c ∈ qs, IsVarCommutator R c) →
      neProd (xs.map NonUnitalFreeAlgebra.of) * neProd qs ∈ S) :
    neProd (xs.map NonUnitalFreeAlgebra.of) * w ∈ Submodule.span R S := by
  induction hw using Submodule.span_induction with
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ iha ihb => rw [mul_add]; exact add_mem iha ihb
  | smul r a _ iha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r iha
  | mem q hq =>
    obtain ⟨qs, hqs, hqs_c, rfl⟩ := hq
    exact Submodule.subset_span (hgen qs hqs hqs_c)

private theorem mul_commProdSpan_mem_basisSpan {R : Type*} [CommRing R]
    {X : Type*} [LinearOrder X] {f v : NonUnitalFreeAlgebra R X}
    (hf : f ∈ Submodule.span R {g | BasisSpanGen R g}) (hv : v ∈ commProdSpan R X) :
    f * v ∈ Submodule.span R {g | BasisSpanGen R g} := by
  induction hf using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ iha ihb => rw [add_mul]; exact add_mem iha ihb
  | smul r a _ iha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r iha
  | mem g hg =>
    rcases hg with ⟨xs, hxs, hxs_ord⟩ | ⟨ps, hps, hps_c⟩ | ⟨xs, ps, hxs, hxs_ord, hps, hps_c⟩
    · exact sorted_mul_commProdSpan_mem xs hv fun qs hqs hqs_c ↦
        .sorted_vars_mul_comm_prod xs qs hxs hxs_ord hqs hqs_c
    · refine Submodule.span_mono ?_
        (mul_mem_commProdSpan (Submodule.subset_span ⟨ps, hps, hps_c, rfl⟩) hv)
      rintro _ ⟨qs, hqs, hc, rfl⟩; exact .comm_prod qs hqs hc
    · rw [mul_assoc]
      exact sorted_mul_commProdSpan_mem xs
        (mul_mem_commProdSpan (Submodule.subset_span ⟨ps, hps, hps_c, rfl⟩) hv) fun qs hqs hqs_c ↦
        .sorted_vars_mul_comm_prod xs qs hxs hxs_ord hqs hqs_c

private noncomputable def commTailSpan (R X : Type*) [CommRing R] [LinearOrder X]
    (N : ℕ) : Submodule R (NonUnitalFreeAlgebra R X) :=
  Submodule.span R {f |
    (∃ ps : List (NonUnitalFreeAlgebra R X),
      ps ≠ [] ∧ (∀ p ∈ ps, IsVarCommutator R p) ∧ f = neProd ps) ∨
    (∃ (ks : List X) (ps : List (NonUnitalFreeAlgebra R X)),
      ks ≠ [] ∧ ks.length < N ∧ ks.Pairwise (· ≤ ·) ∧ ps ≠ [] ∧
      (∀ p ∈ ps, IsVarCommutator R p) ∧
      f = neProd (ks.map NonUnitalFreeAlgebra.of) * neProd ps)}

private theorem mul_commProdSpan_mem_commTailSpan {R X : Type*} [CommRing R] [LinearOrder X]
    {N : ℕ} {u v : NonUnitalFreeAlgebra R X}
    (hu : u ∈ commTailSpan R X N) (hv : v ∈ commProdSpan R X) :
    u * v ∈ commTailSpan R X N := by
  induction hu using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ iha ihb => rw [add_mul]; exact add_mem iha ihb
  | smul r a _ iha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r iha
  | mem g hg =>
    rcases hg with ⟨ps, hps, hps_c, rfl⟩ | ⟨ks, ps, hks, hlt, hord, hps, hps_c, rfl⟩
    · exact Submodule.span_mono (fun _ h ↦ Or.inl h)
        (mul_mem_commProdSpan (Submodule.subset_span ⟨ps, hps, hps_c, rfl⟩) hv)
    · rw [mul_assoc]
      exact sorted_mul_commProdSpan_mem ks
        (mul_mem_commProdSpan (Submodule.subset_span ⟨ps, hps, hps_c, rfl⟩) hv) fun qs hqs hqs_c ↦
        Or.inr ⟨ks, qs, hks, hlt, hord, hqs, hqs_c, rfl⟩

private theorem sorted_vars_mul_of_eq_ordIns (R : Type*) [CommRing R]
    {X : Type*} [LinearOrder X] (xs : List X) (hxs : xs ≠ [])
    (hxs_ord : xs.Pairwise (· ≤ ·)) (y : X) :
    ∃ u ∈ commTailSpan R X xs.length,
      neProd (xs.map NonUnitalFreeAlgebra.of) * NonUnitalFreeAlgebra.of y =
        neProd ((ordIns y xs).map NonUnitalFreeAlgebra.of) + u := by
  have hmain : ∀ N : ℕ, ∀ (zs : List X) (w : X),
      zs ≠ [] → zs.Pairwise (· ≤ ·) → zs.length = N →
      ∃ u ∈ commTailSpan R X N,
        neProd (zs.map NonUnitalFreeAlgebra.of) * NonUnitalFreeAlgebra.of w =
          neProd ((ordIns w zs).map NonUnitalFreeAlgebra.of) + u := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro zs w hzs hzs_ord hlen
      have hex : ∃ (zs₀ : List X) (x : X), zs = zs₀ ++ [x] := by
        rcases hrev : zs.reverse with _ | ⟨x, rev₀⟩
        · exact absurd (List.reverse_eq_nil_iff.mp hrev) hzs
        · exact ⟨rev₀.reverse, x, by simpa using congrArg List.reverse hrev⟩
      obtain ⟨zs₀, x, rfl⟩ := hex
      cases zs₀ with
      | nil =>
        have hN1 : N = 1 := by simpa using hlen.symm
        subst hN1
        simp only [List.nil_append, List.map_cons, List.map_nil, neProd_singleton, ordIns]
        split_ifs with hwx
        · refine ⟨neProd [varCommutator R [x, w]], ?_, by
            simp only [List.map_cons, List.map_nil, neProd_cons_cons, neProd_singleton,
              varCommutator_pair]; abel⟩
          refine Submodule.subset_span (Or.inl ⟨[varCommutator R [x, w]],
            List.cons_ne_nil _ _, ?_, rfl⟩)
          intro p hp; rcases List.mem_singleton.mp hp with rfl; exact ⟨[x, w], by simp, rfl⟩
        · exact ⟨0, Submodule.zero_mem _, by simp [neProd_cons_cons]⟩
      | cons z₀ zs₀' =>
        have hzs₀_ne : z₀ :: zs₀' ≠ [] := List.cons_ne_nil _ _
        have hmap_ne : (z₀ :: zs₀').map (NonUnitalFreeAlgebra.of (R := R)) ≠ [] := by simp
        have hzs₀_lt : (z₀ :: zs₀').length < N := by rw [← hlen]; simp
        have hzs₀_ord : (z₀ :: zs₀').Pairwise (· ≤ ·) := (List.pairwise_append.mp hzs_ord).1
        have hx_ge : ∀ a ∈ z₀ :: zs₀', a ≤ x := fun a ha ↦
          (List.pairwise_append.mp hzs_ord).2.2 a ha x (List.mem_singleton.mpr rfl)
        have hordIns_append : ∀ (ks : List X), (∀ a ∈ ks, a ≤ x) →
            ordIns w (ks ++ [x]) = if w ≤ x then ordIns w ks ++ [x] else ks ++ [x, w] := by
          intro ks hks; induction ks with
          | nil => simp only [List.nil_append, ordIns]; split_ifs <;> rfl
          | cons k ks' ihk =>
            have hk_le : k ≤ x := hks k List.mem_cons_self
            have hks'_le : ∀ a ∈ ks', a ≤ x := fun a ha ↦ hks a (List.mem_cons_of_mem _ ha)
            simp only [List.cons_append, ordIns]
            by_cases hwk : w ≤ k
            · simp [hwk, hwk.trans hk_le]
            · simp only [hwk, ↓reduceIte, ihk hks'_le]; split_ifs <;> rfl
        rw [hordIns_append (z₀ :: zs₀') hx_ge]
        split_ifs with hwx
        · have hN_ge2 : 2 ≤ N := by rw [← hlen]; simp
          obtain ⟨u₀, hu₀_mem, hu₀_eq⟩ := ih _ hzs₀_lt (z₀ :: zs₀') w hzs₀_ne hzs₀_ord rfl
          have hu₀_mul_x : u₀ * NonUnitalFreeAlgebra.of x ∈ commTailSpan R X N := by
            clear hu₀_eq
            induction hu₀_mem using Submodule.span_induction with
            | zero => rw [zero_mul]; exact Submodule.zero_mem _
            | add a b _ _ iha ihb => rw [add_mul]; exact add_mem iha ihb
            | smul r a _ iha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r iha
            | mem g hg =>
              rcases hg with ⟨ps, hps, hps_c, rfl⟩ | ⟨ks, ps, hks, hks_lt, hks_ord, hps, hps_c, rfl⟩
              · obtain ⟨u', hu'_mem, hu'_eq⟩ :=
                  commProdSpan_mul_of (Submodule.subset_span ⟨ps, hps, hps_c, rfl⟩) x
                rw [hu'_eq]
                exact add_mem (Submodule.subset_span (Or.inr ⟨[x], ps, List.cons_ne_nil _ _,
                  by simp; omega, List.pairwise_singleton _ _, hps, hps_c, rfl⟩))
                  (Submodule.span_mono (fun _ h ↦ Or.inl h) hu'_mem)
              · obtain ⟨u', hu'_mem, hu'_eq⟩ :=
                  commProdSpan_mul_of (Submodule.subset_span ⟨ps, hps, hps_c, rfl⟩) x
                rw [mul_assoc, hu'_eq, mul_add, ← mul_assoc]
                have hks_lt_N : ks.length < N := Nat.lt_trans hks_lt hzs₀_lt
                obtain ⟨u_ks, hu_ks_mem, hu_ks_eq⟩ := ih _ hks_lt_N ks x hks hks_ord rfl
                rw [hu_ks_eq, add_mul]
                have hord_len : (ordIns x ks).length < N := by
                  rw [(ordIns_perm x ks).length_eq, List.length_cons]; omega
                have hord_ne : ordIns x ks ≠ [] := by
                  intro h; have := (ordIns_perm x ks).length_eq; simp [h] at this
                have ht1 : neProd ((ordIns x ks).map NonUnitalFreeAlgebra.of) * neProd ps ∈
                    commTailSpan R X N :=
                  Submodule.subset_span (Or.inr ⟨ordIns x ks, ps, hord_ne, hord_len,
                    pairwise_ordIns x hks_ord, hps, hps_c, rfl⟩)
                have hu_ks_N : u_ks ∈ commTailSpan R X N := by
                  refine Submodule.span_mono ?_ hu_ks_mem
                  rintro _ (h1 | ⟨ms, qs, h1, h2, h3, h4, h5, h6⟩)
                  · exact Or.inl h1
                  · exact Or.inr ⟨ms, qs, h1, Nat.lt_trans h2 hks_lt_N, h3, h4, h5, h6⟩
                have ht2 := mul_commProdSpan_mem_commTailSpan hu_ks_N
                  (Submodule.subset_span ⟨ps, hps, hps_c, rfl⟩)
                have ht3 : neProd (ks.map NonUnitalFreeAlgebra.of) * u' ∈ commTailSpan R X N :=
                  sorted_mul_commProdSpan_mem ks hu'_mem fun qs hqs hqs_c ↦
                    Or.inr ⟨ks, qs, hks, hks_lt_N, hks_ord, hqs, hqs_c, rfl⟩
                exact add_mem (add_mem ht1 ht2) ht3
          have hcomm_xw_mem :
              neProd ((z₀ :: zs₀').map NonUnitalFreeAlgebra.of) *
                neProd [varCommutator R [x, w]] ∈ commTailSpan R X N := by
            refine Submodule.subset_span (Or.inr ⟨z₀ :: zs₀', [varCommutator R [x, w]],
              hzs₀_ne, hzs₀_lt, hzs₀_ord, List.cons_ne_nil _ _, ?_, rfl⟩)
            intro p hp; rcases List.mem_singleton.mp hp with rfl; exact ⟨[x, w], by simp, rfl⟩
          refine ⟨u₀ * NonUnitalFreeAlgebra.of x +
            neProd ((z₀ :: zs₀').map NonUnitalFreeAlgebra.of) * neProd [varCommutator R [x, w]],
            add_mem hu₀_mul_x hcomm_xw_mem, ?_⟩
          have hord_map_ne :
              (ordIns w (z₀ :: zs₀')).map (NonUnitalFreeAlgebra.of (R := R)) ≠ [] := by
            intro h; rw [List.map_eq_nil_iff] at h
            have := (ordIns_perm w (z₀ :: zs₀')).length_eq; simp [h] at this
          have h1 : (((z₀ :: zs₀') ++ [x]).map (NonUnitalFreeAlgebra.of (R := R))) =
              (z₀ :: zs₀').map NonUnitalFreeAlgebra.of ++ [NonUnitalFreeAlgebra.of x] := by simp
          have h2 : ((ordIns w (z₀ :: zs₀') ++ [x]).map (NonUnitalFreeAlgebra.of (R := R))) =
              (ordIns w (z₀ :: zs₀')).map NonUnitalFreeAlgebra.of ++
                [NonUnitalFreeAlgebra.of x] := by simp
          rw [h1, neProd_append_singleton_of_ne_nil hmap_ne,
            h2, neProd_append_singleton_of_ne_nil hord_map_ne]
          have hsplit :
              (neProd ((z₀ :: zs₀').map (NonUnitalFreeAlgebra.of (R := R))) *
                NonUnitalFreeAlgebra.of x) * NonUnitalFreeAlgebra.of w =
              (neProd ((z₀ :: zs₀').map NonUnitalFreeAlgebra.of) * NonUnitalFreeAlgebra.of w) *
                NonUnitalFreeAlgebra.of x +
              neProd ((z₀ :: zs₀').map NonUnitalFreeAlgebra.of) *
                neProd [varCommutator R [x, w]] := by
            simp only [neProd_singleton, varCommutator_pair, mul_sub, mul_assoc]; abel
          rw [hsplit, hu₀_eq, add_mul, add_assoc]
        · refine ⟨0, Submodule.zero_mem _, ?_⟩
          have h1 : (((z₀ :: zs₀') ++ [x]).map (NonUnitalFreeAlgebra.of (R := R))) =
              (z₀ :: zs₀').map NonUnitalFreeAlgebra.of ++ [NonUnitalFreeAlgebra.of x] := by simp
          rw [add_zero, h1, neProd_append_singleton_of_ne_nil hmap_ne, mul_assoc]
          have hxw_eq : NonUnitalFreeAlgebra.of (R := R) x * NonUnitalFreeAlgebra.of w =
              neProd ([x, w].map NonUnitalFreeAlgebra.of) := by simp [neProd_cons_cons]
          rw [hxw_eq, ← neProd_append_of_ne_nil hmap_ne (by simp), ← List.map_append]
  exact hmain xs.length xs y hxs hxs_ord rfl

private theorem mul_of_mem_basisSpan {R : Type*} [CommRing R]
    {X : Type*} [LinearOrder X] {f : NonUnitalFreeAlgebra R X}
    (hf : f ∈ Submodule.span R {g | BasisSpanGen R g}) (y : X) :
    f * NonUnitalFreeAlgebra.of y ∈ Submodule.span R {g | BasisSpanGen R g} := by
  have hsorted : ∀ (xs : List X), xs ≠ [] → xs.Pairwise (· ≤ ·) → ∀ z : X,
      neProd (xs.map NonUnitalFreeAlgebra.of) * NonUnitalFreeAlgebra.of z ∈
        Submodule.span R {g | BasisSpanGen R g} := by
    intro xs hxs hxs_ord z
    obtain ⟨u, hu_mem, hu_eq⟩ := sorted_vars_mul_of_eq_ordIns R xs hxs hxs_ord z
    rw [hu_eq]
    have hord_ne : ordIns z xs ≠ [] := by
      intro h; have := (ordIns_perm z xs).length_eq; simp [h] at this
    refine add_mem
      (Submodule.subset_span (.sorted_vars (ordIns z xs) hord_ne (pairwise_ordIns z hxs_ord))) ?_
    refine Submodule.span_mono ?_ hu_mem
    rintro _ (⟨ps, hps, hc, rfl⟩ | ⟨ks, ps, hks, _, hord, hps, hc, rfl⟩)
    · exact .comm_prod ps hps hc
    · exact .sorted_vars_mul_comm_prod ks ps hks hord hps hc
  induction hf using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add a b _ _ iha ihb => rw [add_mul]; exact add_mem iha ihb
  | smul r a _ iha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r iha
  | mem g hg =>
    rcases hg with ⟨xs, hxs, hxs_ord⟩ | ⟨ps, hps, hps_c⟩ | ⟨xs, ps, hxs, hxs_ord, hps, hps_c⟩
    · exact hsorted xs hxs hxs_ord y
    · obtain ⟨u, hu_mem, hu_eq⟩ :=
        commProdSpan_mul_of (Submodule.subset_span ⟨ps, hps, hps_c, rfl⟩) y
      rw [hu_eq]
      refine add_mem
        (Submodule.subset_span (.sorted_vars_mul_comm_prod [y] ps (List.cons_ne_nil _ _)
          (List.pairwise_singleton _ _) hps hps_c)) ?_
      refine Submodule.span_mono ?_ hu_mem
      rintro _ ⟨qs, hqs, hc, rfl⟩; exact .comm_prod qs hqs hc
    · obtain ⟨u, hu_mem, hu_eq⟩ :=
        commProdSpan_mul_of (Submodule.subset_span ⟨ps, hps, hps_c, rfl⟩) y
      rw [mul_assoc, hu_eq, mul_add, ← mul_assoc]
      exact add_mem
        (mul_commProdSpan_mem_basisSpan (hsorted xs hxs hxs_ord y)
          (Submodule.subset_span ⟨ps, hps, hps_c, rfl⟩))
        (mul_commProdSpan_mem_basisSpan
          (Submodule.subset_span (.sorted_vars xs hxs hxs_ord)) hu_mem)

/-- **Spanning of `NonUnitalFreeAlgebra R X` by sorted generator products and variable commutator
products**: the `R`-linear span of `BasisSpanGen R` equals `⊤`. -/
theorem span_basisSpanGen_eq_top (R : Type*) [CommRing R] {X : Type*} [LinearOrder X] :
    Submodule.span R {f : NonUnitalFreeAlgebra R X | BasisSpanGen R f} = ⊤ := by
  rw [eq_top_iff]
  rintro f -
  induction f using MonoidAlgebra.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add a b iha ihb => exact add_mem iha ihb
  | single w r =>
    have h1 : MonoidAlgebra.single w r =
        r • (MonoidAlgebra.single w 1 : NonUnitalFreeAlgebra R X) := by
      ext u; simp [MonoidAlgebra.coeff_single]
    rw [h1]
    refine Submodule.smul_mem _ r ?_
    have hlist : ∀ l : List X, ∀ x : X,
        neProd ((x :: l).map (NonUnitalFreeAlgebra.of (R := R))) ∈
          Submodule.span R {g | BasisSpanGen R g} := by
      intro l
      induction l using List.reverseRecOn with
      | nil =>
        intro x
        exact Submodule.subset_span
          (.sorted_vars [x] (List.cons_ne_nil _ _) (List.pairwise_singleton _ _))
      | append_singleton ys z ih =>
        intro x
        have hmap_ne : (x :: ys).map (NonUnitalFreeAlgebra.of (R := R)) ≠ [] := by simp
        have happ : (x :: (ys ++ [z])).map (NonUnitalFreeAlgebra.of (R := R)) =
            (x :: ys).map NonUnitalFreeAlgebra.of ++ [NonUnitalFreeAlgebra.of z] := by simp
        rw [happ, neProd_append_singleton_of_ne_nil hmap_ne]
        exact mul_of_mem_basisSpan (ih x) z
    have hsingle_eq : ∀ u' : FreeSemigroup X,
        (MonoidAlgebra.single u' 1 : NonUnitalFreeAlgebra R X) =
          neProd ((u'.toFreeMonoid.toList).map NonUnitalFreeAlgebra.of) := by
      intro u'
      induction u' using FreeSemigroup.recOnMul with
      | ih1 x => rfl
      | ih2 x v _ ihv =>
        have hmul : (MonoidAlgebra.single (FreeSemigroup.of x * v) 1 :
            NonUnitalFreeAlgebra R X) =
            NonUnitalFreeAlgebra.of x * MonoidAlgebra.single v 1 := by
          rw [NonUnitalFreeAlgebra.of_def, MonoidAlgebra.single_mul_single, one_mul]
        rw [hmul, ihv]
        rcases hv : v.toFreeMonoid.toList with _ | ⟨y, ys⟩
        · obtain ⟨a, as⟩ := v
          simp [FreeSemigroup.toFreeMonoid_mk_eq_cons] at hv
        · have hto : (FreeSemigroup.of x * v).toFreeMonoid.toList = x :: y :: ys := by
            rw [map_mul, FreeMonoid.toList_mul, FreeSemigroup.toFreeMonoid_of,
              FreeMonoid.toList_of, hv]
            rfl
          simp only [hto, List.map_cons, neProd_cons_cons]
    rw [hsingle_eq w]
    obtain ⟨x, xs⟩ := w
    simpa [FreeSemigroup.toFreeMonoid_mk_eq_cons] using hlist xs x

/-- Every element `f : NonUnitalFreeAlgebra R X` belongs to the `R`-linear span of sorted generator
products `neProd (xs.map of)`, variable commutator products `neProd ps`, and their products
`neProd (xs.map of) * neProd ps`. -/
theorem mem_span_sorted_mul_commutators {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    (f : NonUnitalFreeAlgebra R X) :
    f ∈ Submodule.span R {g : NonUnitalFreeAlgebra R X |
      (∃ xs : List X, xs ≠ [] ∧ xs.Pairwise (· ≤ ·) ∧
        g = neProd (xs.map NonUnitalFreeAlgebra.of)) ∨
      (∃ ps : List (NonUnitalFreeAlgebra R X), ps ≠ [] ∧ (∀ p ∈ ps, IsVarCommutator R p) ∧
        g = neProd ps) ∨
      (∃ (xs : List X) (ps : List (NonUnitalFreeAlgebra R X)),
        xs ≠ [] ∧ xs.Pairwise (· ≤ ·) ∧ ps ≠ [] ∧ (∀ p ∈ ps, IsVarCommutator R p) ∧
        g = neProd (xs.map NonUnitalFreeAlgebra.of) * neProd ps)} :=
  Submodule.span_mono (fun _ hg ↦ (basisSpanGen_iff R).mp hg)
    (by rw [span_basisSpanGen_eq_top]; trivial)

/-- Every polynomial in `NonUnitalFreeAlgebra R X` decomposes as `f₁ + f₂ + f₃` in the `R`-spans of
sorted generator products, commutator products, and sorted-generator-times-commutator products. -/
theorem eq_sum_sorted_mul_commutators {R : Type*} [CommRing R] {X : Type*} [LinearOrder X]
    (f : NonUnitalFreeAlgebra R X) :
    ∃ f₁ f₂ f₃ : NonUnitalFreeAlgebra R X,
      f₁ ∈ Submodule.span R {g | ∃ xs : List X, xs ≠ [] ∧ xs.Pairwise (· ≤ ·) ∧
        g = neProd (xs.map NonUnitalFreeAlgebra.of)} ∧
      f₂ ∈ Submodule.span R {g | ∃ ps : List (NonUnitalFreeAlgebra R X),
        ps ≠ [] ∧ (∀ p ∈ ps, IsVarCommutator R p) ∧ g = neProd ps} ∧
      f₃ ∈ Submodule.span R {g | ∃ (xs : List X) (ps : List (NonUnitalFreeAlgebra R X)),
        xs ≠ [] ∧ xs.Pairwise (· ≤ ·) ∧ ps ≠ [] ∧ (∀ p ∈ ps, IsVarCommutator R p) ∧
        g = neProd (xs.map NonUnitalFreeAlgebra.of) * neProd ps} ∧
      f = f₁ + f₂ + f₃ := by
  have hmem : f ∈ Submodule.span R {g | BasisSpanGen R g} := by
    rw [span_basisSpanGen_eq_top]; trivial
  induction hmem using Submodule.span_induction with
  | zero => exact ⟨0, 0, 0, by simp⟩
  | mem g hg =>
    rcases hg with ⟨xs, hxs, hord⟩ | ⟨ps, hps, hc⟩ | ⟨xs, ps, hxs, hord, hps, hc⟩
    · exact ⟨_, 0, 0, Submodule.subset_span ⟨xs, hxs, hord, rfl⟩, by simp, by simp, by simp⟩
    · exact ⟨0, _, 0, by simp, Submodule.subset_span ⟨ps, hps, hc, rfl⟩, by simp, by simp⟩
    · exact ⟨0, 0, _, by simp, by simp,
        Submodule.subset_span ⟨xs, ps, hxs, hord, hps, hc, rfl⟩, by simp⟩
  | add a b _ _ iha ihb =>
    obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, rfl⟩ := iha
    obtain ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃, rfl⟩ := ihb
    exact ⟨a₁ + b₁, a₂ + b₂, a₃ + b₃, add_mem ha₁ hb₁, add_mem ha₂ hb₂, add_mem ha₃ hb₃, by abel⟩
  | smul r a _ iha =>
    obtain ⟨a₁, a₂, a₃, ha₁, ha₂, ha₃, rfl⟩ := iha
    exact ⟨r • a₁, r • a₂, r • a₃, Submodule.smul_mem _ r ha₁, Submodule.smul_mem _ r ha₂,
      Submodule.smul_mem _ r ha₃, by simp [smul_add]⟩

end BasisSpan

end Papers.arxiv_2105_03359
