module

/- Source paper attribution (adapted work):
Title: Sheffer operation in relational systems
Authors: Ivan Chajda, Helmut Länger
Source: arXiv:2101.12079 (v1), https://arxiv.org/abs/2101.12079
Copyright: Copyright (c) 2021 Ivan Chajda, Helmut Länger
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Order.Lattice.OrthomodularPoset.Saturated
public import Papers.arxiv_2101_12079.TwistKleene

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Kleene Relational Systems, Kleene Posets, and `P_a(A)` Twist Embeddings

This module formalizes the second half of Section 5 (Kleene relational systems, Kleene posets,
and the $P_a(\mathbf{A})$ Kleene twist-product embedding and subsystem, lines 570–624) of Ivan
Chajda and Helmut Länger, *Sheffer operation in relational systems* (`arXiv:2101.12079v1`):

1. **Subset-lifted binary relations and Kleene relational systems**:
   - `RelSet`, `relSet_def`, `relSet_iff`: subset lifting
     $(B, C) \in R :\iff B \times C \subseteq R$.
   - `IsKleeneRelSystem`, `isKleeneRelSystem_def`, `isKleeneRelSystem_iff`: relational systems
     with an antitone involution satisfying $(L(x, x'), U(y, y')) \in R$ for all $x, y \in A$.
   - `lowerCone_le_eq_lowerBounds`, `upperCone_le_eq_upperBounds`: identification of order cones
     with Mathlib `lowerBounds` and `upperBounds`.
2. **Kleene posets, Kleene lattices, and finite separating witnesses**:
   - `IsKleenePoset`, `isKleenePoset_def`, `isKleenePoset_iff`, `isKleenePoset_iff_cones`,
     `IsKleenePoset.isDistributivePoset`: Larmerová–Rachůnek distributive posets
     (`Order.IsDistributivePoset`) with antitone involution satisfying $L(x, x') \le U(y, y')$.
   - `kleenePoset_isKleeneRelSystem`, `kleeneLattice_isKleenePoset`,
     `kleeneLattice_isKleeneRelSystem`: every Kleene poset and `KleeneLattice` is a Kleene
     relational system.
   - `NonLatticeKleenePoset`, `nonLatticeKleenePoset_not_hasSup`,
     `nonLatticeKleenePoset_isDistributivePoset`, `nonLatticeKleenePoset_isKleenePoset`,
     `nonLatticeKleenePoset_isKleeneRelSystem`: six-element non-lattice distributive Kleene poset
     (`bot < {a, b} < {c, d} < top`), plus `deMorganDiamond_not_isKleenePoset`.
3. **The $P_a(\mathbf{A})$ Kleene twist-product, embedding, and subsystem**:
   - `paSubset`, `paSubset_def`, `mem_paSubset_iff`, `twistInv_mem_paSubset`,
     `mk_anchor_mem_paSubset`: $P_a(\mathbf{A}) := \{(x, y) \in A^2 \mid (L(x, y), a),
     (a, U(x, y)) \in R\}$ and closure under `twistInv` and $x \mapsto (x, a)$.
   - `paTwistInv`, `paTwistRel`, `paKleeneRelSystem`, `paKleeneRelSystem_isKleene`: directed
     relational system with involution on $P_a(\mathbf{A})$ (requiring reflexivity
     `∀ x : A, R x x`; see `Papers/arxiv_2101_12079/Errata.lean`) and Kleene property under
     transitivity of `R`.
   - `paTwistEmbedding`, `paSubsystemEmbedding`, `pa_isSubsystem_twist`: canonical `RelEmbedding`
     $x \mapsto (x, a)$ when `R a a`, and subsystem inclusion of $(P_a(\mathbf{A}), T, {}^*)$
     into $(A^2, S, {}^*)$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2101.12079v1`):

- Section 5, Subset-lifted relation & Kleene posets (lines 570–583): `RelSet`,
  `IsKleenePoset`, `isKleenePoset_iff_cones`, `kleeneLattice_isKleenePoset`.
- Section 5, Definition (i)–(ii) & Remark (lines 584–598): `IsKleeneRelSystem`, `paSubset`,
  `kleenePoset_isKleeneRelSystem`, `kleeneLattice_isKleeneRelSystem`.
- Section 5, Theorem (i)–(ii) & Subsystem Remark (lines 602–624): `paKleeneRelSystem`,
  `paKleeneRelSystem_isKleene`, `paTwistEmbedding`, `paSubsystemEmbedding`, `pa_isSubsystem_twist`.
-/

@[expose] public section

namespace Papers.arxiv_2101_12079

open PaperLib

section KleeneRelationalSystems

/-- Subset-lifted binary relation $(B, C) \in R :\iff B \times C \subseteq R$. -/
def RelSet {A : Type*} (R : A → A → Prop) (B C : Set A) : Prop :=
  ∀ x ∈ B, ∀ y ∈ C, R x y

/-- Definitional unfolding of `RelSet`. -/
theorem relSet_def {A : Type*} (R : A → A → Prop) (B C : Set A) :
    RelSet R B C = ∀ x ∈ B, ∀ y ∈ C, R x y := rfl

/-- Characterization of `RelSet`. -/
@[simp, grind =]
lemma relSet_iff {A : Type*} {R : A → A → Prop} {B C : Set A} :
    RelSet R B C ↔ ∀ x ∈ B, ∀ y ∈ C, R x y := Iff.rfl

/-- A relational system `(A, R, inv)` with an antitone involution is a **Kleene relational
system** if $(L(x, x'), U(y, y')) \in R$ for all $x, y \in A$. -/
def IsKleeneRelSystem {A : Type*} (R : A → A → Prop) (inv : A → A) : Prop :=
  IsRelInvolution R inv ∧
    ∀ x y : A, RelSet R (lowerCone R x (inv x)) (upperCone R y (inv y))

/-- Definitional unfolding of `IsKleeneRelSystem`. -/
theorem isKleeneRelSystem_def {A : Type*} (R : A → A → Prop) (inv : A → A) :
    IsKleeneRelSystem R inv =
      (IsRelInvolution R inv ∧
        ∀ x y : A, RelSet R (lowerCone R x (inv x)) (upperCone R y (inv y))) := rfl

/-- Characterization of `IsKleeneRelSystem`. -/
@[simp, grind =]
lemma isKleeneRelSystem_iff {A : Type*} {R : A → A → Prop} {inv : A → A} :
    IsKleeneRelSystem R inv ↔
      IsRelInvolution R inv ∧
        ∀ x y : A, RelSet R (lowerCone R x (inv x)) (upperCone R y (inv y)) := Iff.rfl

/-- In any partial order `P`, `lowerCone (· ≤ ·) x y` coincides with `lowerBounds {x, y}`. -/
@[simp, grind =]
lemma lowerCone_le_eq_lowerBounds {P : Type*} [PartialOrder P] (x y : P) :
    lowerCone (fun u v : P ↦ u ≤ v) x y = lowerBounds {x, y} := by
  ext z
  simp only [mem_lowerCone_iff, mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq]

/-- In any partial order `P`, `upperCone (· ≤ ·) x y` coincides with `upperBounds {x, y}`. -/
@[simp, grind =]
lemma upperCone_le_eq_upperBounds {P : Type*} [PartialOrder P] (x y : P) :
    upperCone (fun u v : P ↦ u ≤ v) x y = upperBounds {x, y} := by
  ext z
  simp only [mem_upperCone_iff, mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq]

end KleeneRelationalSystems

section KleenePosets

/-- A distributive poset `(P, ≤, inv)` with antitone involution is a **Kleene poset** if
$L(x, x') \le U(y, y')$ for all $x, y \in P$. -/
def IsKleenePoset {P : Type*} [PartialOrder P] (inv : P → P) : Prop :=
  Order.IsDistributivePoset P ∧
    IsRelInvolution (fun x y : P ↦ x ≤ y) inv ∧
    ∀ x y : P, RelSet (fun u v : P ↦ u ≤ v)
      (lowerBounds {x, inv x}) (upperBounds {y, inv y})

/-- Definitional unfolding of `IsKleenePoset`. -/
theorem isKleenePoset_def {P : Type*} [PartialOrder P] (inv : P → P) :
    IsKleenePoset inv =
      (Order.IsDistributivePoset P ∧
        IsRelInvolution (fun x y : P ↦ x ≤ y) inv ∧
        ∀ x y : P, RelSet (fun u v : P ↦ u ≤ v)
          (lowerBounds {x, inv x}) (upperBounds {y, inv y})) := rfl

/-- Characterization of `IsKleenePoset`. -/
@[simp, grind =]
lemma isKleenePoset_iff {P : Type*} [PartialOrder P] {inv : P → P} :
    IsKleenePoset inv ↔
      Order.IsDistributivePoset P ∧
        IsRelInvolution (fun x y : P ↦ x ≤ y) inv ∧
        ∀ x y : P, RelSet (fun u v : P ↦ u ≤ v)
          (lowerBounds {x, inv x}) (upperBounds {y, inv y}) := Iff.rfl

/-- Cone characterization of `IsKleenePoset` rewriting `lowerBounds`/`upperBounds` via
`lowerCone` and `upperCone`. -/
theorem isKleenePoset_iff_cones {P : Type*} [PartialOrder P] {inv : P → P} :
    IsKleenePoset inv ↔
      Order.IsDistributivePoset P ∧
        IsRelInvolution (fun x y : P ↦ x ≤ y) inv ∧
        ∀ x y : P, RelSet (fun u v : P ↦ u ≤ v)
          (lowerCone (fun u v : P ↦ u ≤ v) x (inv x))
          (upperCone (fun u v : P ↦ u ≤ v) y (inv y)) := by
  simp only [isKleenePoset_iff, lowerCone_le_eq_lowerBounds, upperCone_le_eq_upperBounds]

/-- Every Kleene poset is a distributive poset (`Order.IsDistributivePoset`). -/
theorem IsKleenePoset.isDistributivePoset {P : Type*} [PartialOrder P] {inv : P → P}
    (h : IsKleenePoset inv) : Order.IsDistributivePoset P :=
  h.1

/-- Every Kleene poset `(P, ≤, inv)` is a Kleene relational system. -/
theorem kleenePoset_isKleeneRelSystem {P : Type*} [PartialOrder P] {inv : P → P}
    (h : IsKleenePoset inv) :
    IsKleeneRelSystem (fun x y : P ↦ x ≤ y) inv :=
  (isKleenePoset_iff_cones.mp h).2

/-- Every `KleeneLattice` is a Kleene poset with respect to `InvolutionLattice.inv`. -/
theorem kleeneLattice_isKleenePoset (L : Type*) [KleeneLattice L] :
    IsKleenePoset (InvolutionLattice.inv (L := L)) := by
  refine ⟨inferInstance,
    ⟨fun _ _ h ↦ InvolutionLattice.inv_antitone h, InvolutionLattice.inv_inv⟩,
    fun x y z hz v hv ↦ ?_⟩
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq] at hz
  simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq] at hv
  exact (le_inf hz.1 hz.2).trans
    ((PseudoKleeneAlgebra.kleene_cond x y).trans (sup_le hv.1 hv.2))

/-- Every `KleeneLattice` is a Kleene relational system with respect to `InvolutionLattice.inv`. -/
theorem kleeneLattice_isKleeneRelSystem (L : Type*) [KleeneLattice L] :
    IsKleeneRelSystem (fun x y : L ↦ x ≤ y) InvolutionLattice.inv :=
  kleenePoset_isKleeneRelSystem (kleeneLattice_isKleenePoset L)

/-- Six-element non-lattice distributive Kleene poset `bot < {a, b} < {c, d} < top` with
`a ∥ b` and `c ∥ d`. -/
inductive NonLatticeKleenePoset : Type
  /-- Minimum element `bot`. -/
  | bot : NonLatticeKleenePoset
  /-- Lower atom `a`. -/
  | a : NonLatticeKleenePoset
  /-- Lower atom `b`. -/
  | b : NonLatticeKleenePoset
  /-- Upper coatom `c`. -/
  | c : NonLatticeKleenePoset
  /-- Upper coatom `d`. -/
  | d : NonLatticeKleenePoset
  /-- Maximum element `top`. -/
  | top : NonLatticeKleenePoset
  deriving DecidableEq

namespace NonLatticeKleenePoset

/-- Finite enumeration of `NonLatticeKleenePoset`. -/
instance instFintype : Fintype NonLatticeKleenePoset where
  elems := {.bot, .a, .b, .c, .d, .top}
  complete x := by cases x <;> simp

/-- Decidable Boolean ordering on `NonLatticeKleenePoset`. -/
def le : NonLatticeKleenePoset → NonLatticeKleenePoset → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a => true
  | .a, .c => true
  | .a, .d => true
  | .b, .b => true
  | .b, .c => true
  | .b, .d => true
  | .c, .c => true
  | .d, .d => true
  | _, _ => false

/-- Partial order on `NonLatticeKleenePoset`. -/
instance instPartialOrder : PartialOrder NonLatticeKleenePoset where
  le x y := le x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide

/-- Decidability of `≤` on `NonLatticeKleenePoset`. -/
instance instDecidableLE :
    DecidableRel (· ≤ · : NonLatticeKleenePoset → NonLatticeKleenePoset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (le x y = true))

/-- Kleene involution on `NonLatticeKleenePoset` swapping `bot ↔ top`, `a ↔ c`, and `b ↔ d`. -/
def inv : NonLatticeKleenePoset → NonLatticeKleenePoset
  | .bot => .top
  | .a => .c
  | .b => .d
  | .c => .a
  | .d => .b
  | .top => .bot

end NonLatticeKleenePoset

/-- `{.a, .b}` has no least upper bound in `NonLatticeKleenePoset` (since `c` and `d` are
incomparable minimal upper bounds), so `NonLatticeKleenePoset` is not a lattice. -/
theorem nonLatticeKleenePoset_not_hasSup :
    ¬ ∃ s : NonLatticeKleenePoset, IsLUB {NonLatticeKleenePoset.a, .b} s := by
  rintro ⟨s, hs⟩
  have ha : NonLatticeKleenePoset.a ≤ s := hs.1 (Set.mem_insert NonLatticeKleenePoset.a {.b})
  have hb : NonLatticeKleenePoset.b ≤ s := hs.1 (Set.mem_insert_of_mem NonLatticeKleenePoset.a rfl)
  have hc : s ≤ NonLatticeKleenePoset.c :=
    hs.2 fun x hx ↦ by rcases hx with rfl | rfl <;> decide
  have hd : s ≤ NonLatticeKleenePoset.d :=
    hs.2 fun x hx ↦ by rcases hx with rfl | rfl <;> decide
  cases s <;> revert ha hb hc hd <;> decide

private def nlForall (p : NonLatticeKleenePoset → Bool) : Bool :=
  p .bot && p .a && p .b && p .c && p .d && p .top

private lemma nlForall_eq_true (p : NonLatticeKleenePoset → Bool) :
    nlForall p = true ↔ ∀ x : NonLatticeKleenePoset, p x = true := by
  simp only [nlForall, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ x
    cases x <;> assumption
  · intro h
    exact ⟨⟨⟨⟨⟨h .bot, h .a⟩, h .b⟩, h .c⟩, h .d⟩, h .top⟩

private lemma bool_imp_iff (a b : Bool) :
    (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

private def nlDistLhs (x y z w : NonLatticeKleenePoset) : Bool :=
  nlForall fun u ↦
    !((NonLatticeKleenePoset.le x u && NonLatticeKleenePoset.le y u) || (u == z)) ||
      NonLatticeKleenePoset.le w u

private def nlDistRhs (x y z w : NonLatticeKleenePoset) : Bool :=
  nlForall fun u ↦
    !(nlForall fun t ↦
        !((NonLatticeKleenePoset.le t x && NonLatticeKleenePoset.le t z) ||
          (NonLatticeKleenePoset.le t y && NonLatticeKleenePoset.le t z)) ||
          NonLatticeKleenePoset.le t u) ||
      NonLatticeKleenePoset.le w u

private lemma nlDistLhs_iff (x y z w : NonLatticeKleenePoset) :
    nlDistLhs x y z w = true ↔
      w ∈ lowerBounds (upperBounds {x, y} ∪ {z}) := by
  simp only [nlDistLhs, nlForall_eq_true, bool_imp_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, mem_lowerBounds, Set.mem_union,
    mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  rfl

private lemma nlDistRhs_iff (x y z w : NonLatticeKleenePoset) :
    nlDistRhs x y z w = true ↔
      w ∈ lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z})) := by
  simp only [nlDistRhs, nlForall_eq_true, bool_imp_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, mem_lowerBounds, mem_upperBounds, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  rfl

private lemma nlDist_eq (x y z w : NonLatticeKleenePoset) :
    nlDistLhs x y z w = nlDistRhs x y z w := by
  cases x <;> cases y <;> cases z <;> cases w <;> rfl

/-- `NonLatticeKleenePoset` is a distributive poset (`Order.IsDistributivePoset`). -/
theorem nonLatticeKleenePoset_isDistributivePoset :
    Order.IsDistributivePoset NonLatticeKleenePoset where
  lowerBounds_upperBounds_union_singleton x y z := by
    ext w
    rw [← nlDistLhs_iff, ← nlDistRhs_iff, nlDist_eq]

private lemma nlKleene_all :
    ∀ x y z v : NonLatticeKleenePoset,
      z ≤ x → z ≤ x.inv → y ≤ v → y.inv ≤ v → z ≤ v := by
  decide

/-- `NonLatticeKleenePoset` equipped with `NonLatticeKleenePoset.inv` is a Kleene poset. -/
theorem nonLatticeKleenePoset_isKleenePoset :
    IsKleenePoset NonLatticeKleenePoset.inv := by
  refine ⟨nonLatticeKleenePoset_isDistributivePoset,
    ⟨fun x y ↦ by cases x <;> cases y <;> decide, fun x ↦ by cases x <;> rfl⟩,
    fun x y z hz v hv ↦ ?_⟩
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq] at hz
  simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq] at hv
  exact nlKleene_all x y z v hz.1 hz.2 hv.1 hv.2

/-- `NonLatticeKleenePoset` with `NonLatticeKleenePoset.inv` is a Kleene relational system. -/
theorem nonLatticeKleenePoset_isKleeneRelSystem :
    IsKleeneRelSystem (fun x y : NonLatticeKleenePoset ↦ x ≤ y) NonLatticeKleenePoset.inv :=
  kleenePoset_isKleeneRelSystem nonLatticeKleenePoset_isKleenePoset

/-- Sharpness witness: `DeMorganDiamond` with `DeMorganDiamond.inv` is a distributive bounded
involution lattice that is not a Kleene poset. -/
theorem deMorganDiamond_not_isKleenePoset : ¬ IsKleenePoset DeMorganDiamond.inv := by
  intro h
  let x : DeMorganDiamond := ⟨true, false⟩
  let y : DeMorganDiamond := ⟨false, true⟩
  have hx : x ∈ lowerBounds {x, DeMorganDiamond.inv x} := by
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨le_rfl, by decide⟩
  have hy : y ∈ upperBounds {y, DeMorganDiamond.inv y} := by
    simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨le_rfl, by decide⟩
  have hxy : x ≤ y := h.2.2 x y x hx y hy
  exact absurd hxy (by decide)

end KleenePosets

section PaKleeneTwist

/-- The subset $P_a(\mathbf{A}) := \{(x, y) \in A^2 \mid (L(x, y), a), (a, U(x, y)) \in R\}$
of the twist-product $A \times A$. -/
def paSubset {A : Type*} (R : A → A → Prop) (a : A) : Set (A × A) :=
  {p : A × A | RelSet R (lowerCone R p.1 p.2) {a} ∧ RelSet R {a} (upperCone R p.1 p.2)}

/-- Definitional unfolding of `paSubset`. -/
theorem paSubset_def {A : Type*} (R : A → A → Prop) (a : A) :
    paSubset R a =
      {p : A × A | RelSet R (lowerCone R p.1 p.2) {a} ∧ RelSet R {a} (upperCone R p.1 p.2)} := rfl

/-- Membership characterization for `paSubset`. -/
@[simp, grind =]
lemma mem_paSubset_iff {A : Type*} {R : A → A → Prop} {a : A} {p : A × A} :
    p ∈ paSubset R a ↔
      (∀ z ∈ lowerCone R p.1 p.2, R z a) ∧ (∀ y ∈ upperCone R p.1 p.2, R a y) := by
  simp only [paSubset, Set.mem_ofPred_eq, relSet_iff, Set.mem_singleton_iff, forall_eq]

/-- `paSubset R a` is closed under the twist involution `twistInv`. -/
theorem twistInv_mem_paSubset {A : Type*} {R : A → A → Prop} {a : A} {p : A × A}
    (hp : p ∈ paSubset R a) : twistInv p ∈ paSubset R a := by
  rw [mem_paSubset_iff] at hp ⊢
  refine ⟨fun z hz ↦ hp.1 z ?_, fun y hy ↦ hp.2 y ?_⟩
  · rw [mem_lowerCone_iff] at hz ⊢
    exact ⟨hz.2, hz.1⟩
  · rw [mem_upperCone_iff] at hy ⊢
    exact ⟨hy.2, hy.1⟩

/-- Every pair `(x, a)` anchored at `a` belongs to `paSubset R a`. -/
theorem mk_anchor_mem_paSubset {A : Type*} {R : A → A → Prop} (x a : A) :
    (x, a) ∈ paSubset R a := by
  rw [mem_paSubset_iff]
  exact ⟨fun _ hz ↦ (mem_lowerCone_iff.mp hz).2, fun _ hy ↦ (mem_upperCone_iff.mp hy).2⟩

/-- Restriction of the twist-product involution `twistInv` to `paSubset R a`. -/
def paTwistInv {A : Type*} {R : A → A → Prop} {a : A} (p : paSubset R a) : paSubset R a :=
  ⟨twistInv p.1, twistInv_mem_paSubset p.2⟩

/-- Definitional unfolding of `paTwistInv`. -/
theorem paTwistInv_def {A : Type*} {R : A → A → Prop} {a : A} (p : paSubset R a) :
    paTwistInv p = ⟨twistInv p.1, twistInv_mem_paSubset p.2⟩ := rfl

/-- Coercion of `paTwistInv p` to `A × A` equals `twistInv p.1`. -/
@[simp, grind =]
lemma paTwistInv_coe {A : Type*} {R : A → A → Prop} {a : A} (p : paSubset R a) :
    (paTwistInv p : A × A) = twistInv p.1 := rfl

/-- Restriction of the twist-product relation `twistRel R` to `paSubset R a`
($T := S \cap (P_a(\mathbf{A}))^2$). -/
def paTwistRel {A : Type*} (R : A → A → Prop) (a : A) (p q : paSubset R a) : Prop :=
  twistRel R p.1 q.1

/-- Definitional unfolding of `paTwistRel`. -/
theorem paTwistRel_def {A : Type*} (R : A → A → Prop) (a : A) (p q : paSubset R a) :
    paTwistRel R a p q = twistRel R p.1 q.1 := rfl

/-- Characterization of `paTwistRel`. -/
@[simp, grind =]
lemma paTwistRel_iff {A : Type*} {R : A → A → Prop} {a : A} {p q : paSubset R a} :
    paTwistRel R a p q ↔ twistRel R p.1 q.1 := Iff.rfl

/-- If `(A, R)` is a reflexive, directed, transitive relational system and `a : A`, then
$(P_a(\mathbf{A}), T, {}^*)$ is a directed relational system with involution
(`Theorem`, part (i)). -/
def paKleeneRelSystem {A : Type*} (R : A → A → Prop) (a : A)
    (hrefl : ∀ x : A, R x x) (hdir : IsRelDirected R)
    (htrans : ∀ ⦃x y z : A⦄, R x y → R y z → R x z) :
    DirectedRelSystemWithInv (paSubset R a) :=
  let hanti : IsRelAntitone (paTwistRel R a) paTwistInv := fun _ _ hpq ↦ ⟨hpq.2, hpq.1⟩
  let hinv_inv : ∀ p : paSubset R a, paTwistInv (paTwistInv p) = p :=
    fun _ ↦ Subtype.ext rfl
  let hupper : ∀ p q : paSubset R a, (upperCone (paTwistRel R a) p q).Nonempty := by
    intro p q
    obtain ⟨w₁, hw₁p, hw₁q⟩ := hdir.1 p.1.1 q.1.1
    obtain ⟨u, hwu, hau⟩ := hdir.1 w₁ a
    obtain ⟨w₂, hw₂p, hw₂q⟩ := hdir.2 p.1.2 q.1.2
    obtain ⟨v, hvw, hva⟩ := hdir.2 w₂ a
    have hmem : (u, v) ∈ paSubset R a := by
      rw [mem_paSubset_iff]
      exact ⟨fun z hz ↦ htrans hz.2 hva, fun y hy ↦ htrans hau hy.1⟩
    exact ⟨⟨(u, v), hmem⟩, ⟨htrans hw₁p hwu, htrans hvw hw₂p⟩,
      ⟨htrans hw₁q hwu, htrans hvw hw₂q⟩⟩
  { nonempty := ⟨⟨(a, a), mk_anchor_mem_paSubset a a⟩⟩
    rel := paTwistRel R a
    inv := paTwistInv
    rel_refl := fun p ↦ ⟨hrefl p.1.1, hrefl p.1.2⟩
    upper_nonempty := hupper
    lower_nonempty :=
      (IsRelDirected.of_upperCone_nonempty_of_involution ⟨hanti, hinv_inv⟩ hupper).2
    inv_antitone := hanti
    inv_inv := hinv_inv }

/-- Evaluation of `(paKleeneRelSystem R a hrefl hdir htrans).rel`. -/
@[simp, grind =]
lemma paKleeneRelSystem_rel {A : Type*} (R : A → A → Prop) (a : A)
    (hrefl : ∀ x : A, R x x) (hdir : IsRelDirected R)
    (htrans : ∀ ⦃x y z : A⦄, R x y → R y z → R x z) :
    (paKleeneRelSystem R a hrefl hdir htrans).rel = paTwistRel R a := rfl

/-- Evaluation of `(paKleeneRelSystem R a hrefl hdir htrans).inv`. -/
@[simp, grind =]
lemma paKleeneRelSystem_inv {A : Type*} (R : A → A → Prop) (a : A)
    (hrefl : ∀ x : A, R x x) (hdir : IsRelDirected R)
    (htrans : ∀ ⦃x y z : A⦄, R x y → R y z → R x z) :
    (paKleeneRelSystem R a hrefl hdir htrans).inv = paTwistInv := rfl

/-- Under transitivity of `R`, $(P_a(\mathbf{A}), T, {}^*)$ is a Kleene relational system
(`Theorem`, part (i)). -/
theorem paKleeneRelSystem_isKleene {A : Type*} (R : A → A → Prop) (a : A)
    (hrefl : ∀ x : A, R x x) (hdir : IsRelDirected R)
    (htrans : ∀ ⦃x y z : A⦄, R x y → R y z → R x z) :
    IsKleeneRelSystem (paKleeneRelSystem R a hrefl hdir htrans).rel
      (paKleeneRelSystem R a hrefl hdir htrans).inv := by
  refine ⟨⟨fun _ _ hpq ↦ ⟨hpq.2, hpq.1⟩, fun _ ↦ Subtype.ext rfl⟩,
    fun ⟨⟨b, c⟩, hbc⟩ ⟨⟨d, e⟩, hde⟩ ⟨⟨z₁, z₂⟩, hz⟩ hzl ⟨⟨v₁, v₂⟩, hv⟩ hvu ↦ ?_⟩
  rw [mem_paSubset_iff] at hbc hde hz hv
  simp only [paKleeneRelSystem_rel, paKleeneRelSystem_inv, mem_lowerCone_iff, mem_upperCone_iff,
    paTwistRel_iff, twistRel_iff, paTwistInv_coe, twistInv_mk] at hzl hvu ⊢
  have h1 : z₁ ∈ lowerCone R b c := ⟨hzl.1.1, hzl.2.1⟩
  have h2 : z₂ ∈ upperCone R b c := ⟨hzl.2.2, hzl.1.2⟩
  have h3 : v₁ ∈ upperCone R d e := ⟨hvu.1.1, hvu.2.1⟩
  have h4 : v₂ ∈ lowerCone R d e := ⟨hvu.2.2, hvu.1.2⟩
  exact ⟨htrans (hbc.1 z₁ h1) (hde.2 v₁ h3), htrans (hde.1 v₂ h4) (hbc.2 z₂ h2)⟩

/-- If `R a a` holds at the anchor element `a : A`, then $x \mapsto (x, a)$ is a relational
embedding `R ↪r paTwistRel R a` (`Theorem`, part (ii)). -/
def paTwistEmbedding {A : Type*} (R : A → A → Prop) {a : A} (haa : R a a) :
    R ↪r paTwistRel R a where
  toFun x := ⟨(x, a), mk_anchor_mem_paSubset x a⟩
  inj' x y hxy := (Prod.mk.inj (Subtype.mk.inj hxy)).1
  map_rel_iff' := by
    intro x y
    simp only [paTwistRel_iff, twistRel_iff]
    exact ⟨fun hxy ↦ hxy.1, fun hxy ↦ ⟨hxy, haa⟩⟩

/-- Evaluation of `paTwistEmbedding` on `x : A`. -/
@[simp]
lemma paTwistEmbedding_apply {A : Type*} (R : A → A → Prop) {a : A} (haa : R a a) (x : A) :
    paTwistEmbedding R haa x = ⟨(x, a), mk_anchor_mem_paSubset x a⟩ := rfl

/-- Canonical subtype relational embedding of `(P_a(A), T)` into the twist-product
`(A × A, twistRel R)`. -/
def paSubsystemEmbedding {A : Type*} (R : A → A → Prop) (a : A) :
    paTwistRel R a ↪r twistRel R :=
  Subtype.relEmbedding (twistRel R) (· ∈ paSubset R a)

/-- Evaluation of `paSubsystemEmbedding` on `p : paSubset R a`. -/
@[simp]
lemma paSubsystemEmbedding_apply {A : Type*} (R : A → A → Prop) (a : A)
    (p : paSubset R a) :
    paSubsystemEmbedding R a p = p.1 := rfl

/-- `(P_a(A), T, *)` is a relational subsystem of the twist-product `(A × A, twistRel R, *)`
(`main.tex`, line 623). -/
theorem pa_isSubsystem_twist {A : Type*} (R : A → A → Prop) (a : A) :
    IsStrongRelHom (paTwistRel R a) (twistRel R) (paSubsystemEmbedding R a) ∧
      IsRelInvHom (paTwistRel R a) paTwistInv (twistRel R) twistInv
        (paSubsystemEmbedding R a) :=
  ⟨RelEmbedding.isStrongRelHom (paSubsystemEmbedding R a), ⟨fun _ _ h ↦ h, fun _ ↦ rfl⟩⟩

end PaKleeneTwist

end Papers.arxiv_2101_12079
