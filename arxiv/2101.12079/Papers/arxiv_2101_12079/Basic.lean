module

/- Source paper attribution (adapted work):
Title: Sheffer operation in relational systems
Authors: Ivan Chajda, Helmut Länger
Source: arXiv:2101.12079 (v1), https://arxiv.org/abs/2101.12079
Copyright: Copyright (c) 2021 Ivan Chajda, Helmut Länger
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Order.Lattice.InvolutionLattice

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Sheffer Operations, Involution Lattices, and Directed Relational Systems

This module formalizes Section 2 of Ivan Chajda and Helmut Länger, *Sheffer operation in relational
systems* (`arXiv:2101.12079v1`):

1. **Sheffer operations and Sheffer groupoids (`ShefferGroupoid`)**: a nonempty carrier `A` equipped
   with a binary operation `stroke` ($x \mid y$) satisfying $(x \mid y) \mid (x \mid x) = x$ and
   $(x \mid y) \mid (y \mid y) = y$, together with the four-element non-commutative example `Ex1`,
   the derived Sheffer operations $x \mid y := x' \vee y'$ and $x \mid y := x' \wedge y'$ on any
   `InvolutionLattice` (and in particular on any `BooleanAlgebra`), and the independence of the two
   defining axioms on `Fin 2` and `Fin 3`.
2. **Upper/lower cones and directed relational systems with involution**: `upperCone`, `lowerCone`,
   `IsRelDirected`, `IsRelInvolution`, the duality `lowerCone_eq_image_upperCone`, and the class
   `DirectedRelSystemWithInv` (``–``).

## Main declarations

- `ShefferGroupoid`, `ShefferGroupoid.stroke`, `ShefferGroupoid.stroke_self_left`,
  `ShefferGroupoid.stroke_self_right`, `ShefferGroupoid.stroke_idem_idem`: Sheffer groupoid class
  and basic derived laws.
- `Ex1`, `Ex1.instShefferGroupoid`: four-element non-commutative Sheffer groupoid (``).
- `involutionLatticeShefferJoin`, `involutionLatticeShefferMeet`,
  `involutionLatticeShefferJoin_groupoid`, `involutionLatticeShefferMeet_groupoid`: Sheffer
  groupoids from antitone involutions on lattices, and `booleanAlgebraShefferJoin_groupoid`.
- `sheffer_ax1_not_implies_ax2`, `sheffer_ax2_not_implies_ax1`: independence of the two Sheffer
  axioms.
- `upperCone`, `lowerCone`, `IsRelDirected`, `IsRelAntitone`, `IsRelInvolution`,
  `lowerCone_eq_image_upperCone`, `IsRelDirected.of_upperCone_nonempty_of_involution`,
  `DirectedRelSystemWithInv`: cones, directedness, antitone involutions, and directed relational
  systems with involution.

## Source correspondence

Anchored to `main.tex` (`arXiv:2101.12079v1`):

- Section 2, Definition `` (``, ``): `ShefferGroupoid`,
  `ShefferGroupoid.stroke_self_left`, `ShefferGroupoid.stroke_self_right`.
- Section 2, Example ``: `Ex1`, `Ex1.stroke`, `Ex1.instShefferGroupoid`.
- Section 2, Boolean algebra remark (lines 71–75, 103): `booleanAlgebraShefferJoin_groupoid`.
- Section 2, Lemma (lines 114–120): `involutionLatticeShefferJoin_groupoid`,
  `involutionLatticeShefferMeet_groupoid`.
- Section 2, Lemma (lines 140–142): `sheffer_ax1_not_implies_ax2`, `sheffer_ax2_not_implies_ax1`.
- Section 2, upper/lower cones & duality remark (lines 160–165): `upperCone`, `lowerCone`,
  `IsRelDirected`, `IsRelAntitone`, `IsRelInvolution`, `lowerCone_eq_image_upperCone`,
  `IsRelDirected.of_upperCone_nonempty_of_involution`.
- Section 2, Definition (``–``, lines 167–174):
  `DirectedRelSystemWithInv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_12079

section ShefferGroupoids

/-- A **Sheffer groupoid** is a nonempty set `A` equipped with a binary operation `stroke`
($x \mid y$) satisfying $(x \mid y) \mid (x \mid x) = x$ and $(x \mid y) \mid (y \mid y) = y$. -/
class ShefferGroupoid (A : Type*) where
  /-- Nonemptiness of the carrier of a Sheffer groupoid. -/
  nonempty : Nonempty A
  /-- The binary Sheffer operation $x \mid y$. -/
  stroke : A → A → A
  /-- First Sheffer identity: $(x \mid y) \mid (x \mid x) = x$. -/
  stroke_self_left : ∀ x y : A, stroke (stroke x y) (stroke x x) = x
  /-- Second Sheffer identity: $(x \mid y) \mid (y \mid y) = y$. -/
  stroke_self_right : ∀ x y : A, stroke (stroke x y) (stroke y y) = y

namespace ShefferGroupoid

/-- First Sheffer identity in `simp`-normal form: `(x | y) | (x | x) = x`. -/
@[simp]
lemma stroke_self_left_eq {A : Type*} [ShefferGroupoid A] (x y : A) :
    stroke (stroke x y) (stroke x x) = x :=
  stroke_self_left x y

/-- Second Sheffer identity in `simp`-normal form: `(x | y) | (y | y) = y`. -/
@[simp]
lemma stroke_self_right_eq {A : Type*} [ShefferGroupoid A] (x y : A) :
    stroke (stroke x y) (stroke y y) = y :=
  stroke_self_right x y

/-- Every `ShefferGroupoid A` has a `Nonempty A` instance. -/
instance instNonempty {A : Type*} [ShefferGroupoid A] : Nonempty A :=
  ShefferGroupoid.nonempty

/-- In any Sheffer groupoid, `(x | x) | (x | x) = x`. -/
theorem stroke_idem_idem {A : Type*} [ShefferGroupoid A] (x : A) :
    stroke (stroke x x) (stroke x x) = x :=
  stroke_self_left x x

end ShefferGroupoid

/-- Four-element carrier $\{a, b, c, d\}$ for the non-commutative Sheffer groupoid example. -/
inductive Ex1 : Type
  /-- Element `a`. -/
  | a
  /-- Element `b`. -/
  | b
  /-- Element `c`. -/
  | c
  /-- Element `d`. -/
  | d
  deriving DecidableEq

namespace Ex1

/-- Enumeration of `Ex1` as a four-element `Fintype`. -/
instance instFintype : Fintype Ex1 where
  elems := {.a, .b, .c, .d}
  complete x := by cases x <;> simp

/-- `Ex1` is nontrivial. -/
instance instNontrivial : Nontrivial Ex1 :=
  ⟨⟨.a, .b, by decide⟩⟩

/-- Binary operation on `Ex1` from the multiplication table in the source. -/
def stroke : Ex1 → Ex1 → Ex1
  | .a, .a => .a
  | .a, .b => .c
  | .a, .c => .d
  | .a, .d => .c
  | .b, .a => .c
  | .b, .b => .b
  | .b, .c => .d
  | .b, .d => .c
  | .c, .a => .a
  | .c, .b => .b
  | .c, .c => .d
  | .c, .d => .c
  | .d, .a => .a
  | .d, .b => .b
  | .d, .c => .d
  | .d, .d => .c

/-- `Ex1` equipped with `Ex1.stroke` is a Sheffer groupoid. -/
instance instShefferGroupoid : ShefferGroupoid Ex1 where
  nonempty := ⟨.a⟩
  stroke := stroke
  stroke_self_left x y := by cases x <;> cases y <;> rfl
  stroke_self_right x y := by cases x <;> cases y <;> rfl

/-- Evaluation of `ShefferGroupoid.stroke` on `Ex1` agrees with `Ex1.stroke`. -/
@[simp]
lemma stroke_eq (x y : Ex1) : ShefferGroupoid.stroke x y = stroke x y := rfl

end Ex1

end ShefferGroupoids

section InvolutionLatticeSheffer

open InvolutionLattice

/-- Dual Sheffer operation $x \mid_{\vee} y := x' \vee y'$ on an involution lattice. -/
def involutionLatticeShefferJoin {L : Type*} [InvolutionLattice L] (x y : L) : L :=
  inv x ⊔ inv y

/-- Definitional unfolding of `involutionLatticeShefferJoin`. -/
theorem involutionLatticeShefferJoin_def {L : Type*} [InvolutionLattice L] (x y : L) :
    involutionLatticeShefferJoin x y = inv x ⊔ inv y := rfl

/-- Conjunctive Sheffer operation $x \mid_{\wedge} y := x' \wedge y'$ on an involution lattice. -/
def involutionLatticeShefferMeet {L : Type*} [InvolutionLattice L] (x y : L) : L :=
  inv x ⊓ inv y

/-- Definitional unfolding of `involutionLatticeShefferMeet`. -/
theorem involutionLatticeShefferMeet_def {L : Type*} [InvolutionLattice L] (x y : L) :
    involutionLatticeShefferMeet x y = inv x ⊓ inv y := rfl

/-- On any nonempty involution lattice $(L, \vee, \wedge, {}')$, the operation
$x \mid y := x' \vee y'$ makes $L$ a Sheffer groupoid. -/
@[instance_reducible]
def involutionLatticeShefferJoin_groupoid (L : Type*) [InvolutionLattice L]
    [Nonempty L] : ShefferGroupoid L where
  nonempty := inferInstance
  stroke := involutionLatticeShefferJoin
  stroke_self_left x y := by
    simp only [involutionLatticeShefferJoin, sup_idem, inv_sup, InvolutionLattice.inv_inv]
    rw [sup_comm]
    exact sup_inf_self
  stroke_self_right x y := by
    simp only [involutionLatticeShefferJoin, sup_idem, inv_sup, InvolutionLattice.inv_inv]
    rw [sup_comm, inf_comm]
    exact sup_inf_self

/-- On any nonempty involution lattice $(L, \vee, \wedge, {}')$, the operation
$x \mid y := x' \wedge y'$ makes $L$ a Sheffer groupoid. -/
@[instance_reducible]
def involutionLatticeShefferMeet_groupoid (L : Type*) [InvolutionLattice L]
    [Nonempty L] : ShefferGroupoid L where
  nonempty := inferInstance
  stroke := involutionLatticeShefferMeet
  stroke_self_left x y := by
    simp only [involutionLatticeShefferMeet, inf_idem, inv_inf, InvolutionLattice.inv_inv]
    rw [inf_comm]
    exact inf_sup_self
  stroke_self_right x y := by
    simp only [involutionLatticeShefferMeet, inf_idem, inv_inf, InvolutionLattice.inv_inv]
    rw [inf_comm, sup_comm]
    exact inf_sup_self

/-- Every Boolean algebra with $x \mid y := x^c \vee y^c$ forms a Sheffer groupoid. -/
@[instance_reducible]
def booleanAlgebraShefferJoin_groupoid (B : Type*) [BooleanAlgebra B] :
    ShefferGroupoid B :=
  involutionLatticeShefferJoin_groupoid B

end InvolutionLatticeSheffer

section AxiomIndependence

/-- The first Sheffer identity does not imply the second: on `Fin 2` with `x | y := x`,
`(x | y) | (x | x) = x` holds for all `x, y`, while `(0 | 1) | (1 | 1) = 0 ≠ 1`. -/
theorem sheffer_ax1_not_implies_ax2 :
    ∃ (A : Type) (_ : Nonempty A) (op : A → A → A),
      (∀ x y : A, op (op x y) (op x x) = x) ∧
      ¬ (∀ x y : A, op (op x y) (op y y) = y) := by
  refine ⟨Fin 2, ⟨0⟩, (fun x _ ↦ x), fun _ _ ↦ rfl, fun h ↦ ?_⟩
  have h01 := h 0 1
  revert h01
  decide

private def ax2IndepOp : Fin 3 → Fin 3 → Fin 3
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 2
  | 1, 0 => 2
  | 1, 1 => 1
  | 1, 2 => 2
  | 2, 0 => 0
  | 2, 1 => 0
  | 2, 2 => 2
  | _, _ => 0

/-- The second Sheffer identity does not imply the first: on `Fin 3` with `ax2IndepOp`,
`(x | y) | (y | y) = y` holds for all `x, y`, while `(0 | 1) | (0 | 0) = 1 | 0 = 2 ≠ 0`. -/
theorem sheffer_ax2_not_implies_ax1 :
    ∃ (A : Type) (_ : Nonempty A) (op : A → A → A),
      (∀ x y : A, op (op x y) (op y y) = y) ∧
      ¬ (∀ x y : A, op (op x y) (op x x) = x) := by
  refine ⟨Fin 3, ⟨0⟩, ax2IndepOp, fun x y ↦ ?_, fun h ↦ ?_⟩
  · fin_cases x <;> fin_cases y <;> rfl
  · have h01 := h 0 1
    revert h01
    decide

end AxiomIndependence

section RelationalSystems

/-- Upper cone $U_R(a, b) = \{x \in A \mid (a, x) \in R \land (b, x) \in R\}$. -/
def upperCone {A : Type*} (R : A → A → Prop) (a b : A) : Set A :=
  {x : A | R a x ∧ R b x}

/-- Definitional unfolding of `upperCone`. -/
theorem upperCone_def {A : Type*} (R : A → A → Prop) (a b : A) :
    upperCone R a b = {x : A | R a x ∧ R b x} := rfl

/-- Membership characterization for `upperCone`. -/
@[simp, grind =]
lemma mem_upperCone_iff {A : Type*} {R : A → A → Prop} {a b x : A} :
    x ∈ upperCone R a b ↔ R a x ∧ R b x := Iff.rfl

/-- Lower cone $L_R(a, b) = \{x \in A \mid (x, a) \in R \land (x, b) \in R\}$. -/
def lowerCone {A : Type*} (R : A → A → Prop) (a b : A) : Set A :=
  {x : A | R x a ∧ R x b}

/-- Definitional unfolding of `lowerCone`. -/
theorem lowerCone_def {A : Type*} (R : A → A → Prop) (a b : A) :
    lowerCone R a b = {x : A | R x a ∧ R x b} := rfl

/-- Membership characterization for `lowerCone`. -/
@[simp, grind =]
lemma mem_lowerCone_iff {A : Type*} {R : A → A → Prop} {a b x : A} :
    x ∈ lowerCone R a b ↔ R x a ∧ R x b := Iff.rfl

/-- A relational system `(A, R)` is **directed** if every pair `x, y : A` has both a nonempty
upper cone $U(x, y)$ and a nonempty lower cone $L(x, y)$. -/
def IsRelDirected {A : Type*} (R : A → A → Prop) : Prop :=
  (∀ x y : A, (upperCone R x y).Nonempty) ∧ (∀ x y : A, (lowerCone R x y).Nonempty)

/-- Definitional unfolding of `IsRelDirected`. -/
theorem isRelDirected_def {A : Type*} (R : A → A → Prop) :
    IsRelDirected R =
      ((∀ x y : A, (upperCone R x y).Nonempty) ∧ (∀ x y : A, (lowerCone R x y).Nonempty)) := rfl

/-- Characterization of `IsRelDirected`. -/
@[simp, grind =]
lemma isRelDirected_iff {A : Type*} {R : A → A → Prop} :
    IsRelDirected R ↔
      (∀ x y : A, (upperCone R x y).Nonempty) ∧ (∀ x y : A, (lowerCone R x y).Nonempty) :=
  Iff.rfl

/-- A unary operation `inv : A → A` is **antitone** with respect to `R` if
$R\, x\, y \implies R\, y'\, x'$. -/
def IsRelAntitone {A : Type*} (R : A → A → Prop) (inv : A → A) : Prop :=
  ∀ ⦃x y : A⦄, R x y → R (inv y) (inv x)

/-- Definitional unfolding of `IsRelAntitone`. -/
theorem isRelAntitone_def {A : Type*} (R : A → A → Prop) (inv : A → A) :
    IsRelAntitone R inv = ∀ ⦃x y : A⦄, R x y → R (inv y) (inv x) := rfl

/-- Characterization of `IsRelAntitone`. -/
@[simp, grind =]
lemma isRelAntitone_iff {A : Type*} {R : A → A → Prop} {inv : A → A} :
    IsRelAntitone R inv ↔ ∀ ⦃x y : A⦄, R x y → R (inv y) (inv x) := Iff.rfl

/-- A unary operation `inv : A → A` is an **involution** on `(A, R)` if it is antitone with
respect to `R` and satisfies $x'' = x$ for all $x \in A$. -/
def IsRelInvolution {A : Type*} (R : A → A → Prop) (inv : A → A) : Prop :=
  IsRelAntitone R inv ∧ ∀ x : A, inv (inv x) = x

/-- Definitional unfolding of `IsRelInvolution`. -/
theorem isRelInvolution_def {A : Type*} (R : A → A → Prop) (inv : A → A) :
    IsRelInvolution R inv = (IsRelAntitone R inv ∧ ∀ x : A, inv (inv x) = x) := rfl

/-- Characterization of `IsRelInvolution`. -/
@[simp, grind =]
lemma isRelInvolution_iff {A : Type*} {R : A → A → Prop} {inv : A → A} :
    IsRelInvolution R inv ↔ IsRelAntitone R inv ∧ ∀ x : A, inv (inv x) = x := Iff.rfl

/-- Equivalence $R\, x'\, y' \iff R\, y\, x$ under an involution on `(A, R)`. -/
lemma IsRelInvolution.rel_inv_inv_iff {A : Type*} {R : A → A → Prop} {inv : A → A}
    (h : IsRelInvolution R inv) {x y : A} : R (inv x) (inv y) ↔ R y x :=
  ⟨fun hxy ↦ by simpa only [h.2 x, h.2 y] using h.1 hxy, fun hyx ↦ h.1 hyx⟩

/-- In a relational system `(A, R)` equipped with an involution `inv`, the lower cone satisfies
$L(x, y) = \mathrm{inv} '' U(x', y')$. -/
theorem lowerCone_eq_image_upperCone {A : Type*} {R : A → A → Prop} {inv : A → A}
    (h : IsRelInvolution R inv) (x y : A) :
    lowerCone R x y = inv '' upperCone R (inv x) (inv y) := by
  ext z
  simp only [mem_lowerCone_iff, Set.mem_image, mem_upperCone_iff]
  constructor
  · rintro ⟨hzx, hzy⟩
    refine ⟨inv z, ⟨?_, ?_⟩, h.2 z⟩
    · simpa only [h.2 z] using h.1 hzx
    · simpa only [h.2 z] using h.1 hzy
  · rintro ⟨u, ⟨hux, huy⟩, rfl⟩
    exact ⟨by simpa only [h.2 x] using h.1 hux, by simpa only [h.2 y] using h.1 huy⟩

/-- In a relational system `(A, R)` with an involution `inv`, if every pair has a nonempty upper
cone then `(A, R)` is directed (every lower cone is also nonempty). -/
theorem IsRelDirected.of_upperCone_nonempty_of_involution {A : Type*} {R : A → A → Prop}
    {inv : A → A} (hinv : IsRelInvolution R inv)
    (hU : ∀ x y : A, (upperCone R x y).Nonempty) : IsRelDirected R := by
  refine ⟨hU, fun x y ↦ ?_⟩
  rw [lowerCone_eq_image_upperCone hinv x y]
  exact (hU (inv x) (inv y)).image inv

/-- A **directed relational system with involution** $(A, R, {}')$ is a nonempty carrier `A`
equipped with a reflexive, directed binary relation `rel` and an antitone involution `inv`. -/
@[ext]
structure DirectedRelSystemWithInv (A : Type*) where
  /-- Nonemptiness of the carrier. -/
  nonempty : Nonempty A
  /-- The underlying binary relation $R$ on `A`. -/
  rel : A → A → Prop
  /-- The unary involution operation $x \mapsto x'$ on `A`. -/
  inv : A → A
  /-- Reflexivity of $R$. -/
  rel_refl : ∀ x : A, rel x x
  /-- Upper-directedness: $U(x, y) \ne \emptyset$ for all $x, y$. -/
  upper_nonempty : ∀ x y : A, (upperCone rel x y).Nonempty
  /-- Lower-directedness: $L(x, y) \ne \emptyset$ for all $x, y$. -/
  lower_nonempty : ∀ x y : A, (lowerCone rel x y).Nonempty
  /-- Antitonicity of `inv`: $R\, x\, y \implies R\, y'\, x'$. -/
  inv_antitone : ∀ ⦃x y : A⦄, rel x y → rel (inv y) (inv x)
  /-- Involutivity of `inv`: $x'' = x$ for all $x$. -/
  inv_inv : ∀ x : A, inv (inv x) = x

namespace DirectedRelSystemWithInv

/-- Directedness of a `DirectedRelSystemWithInv`. -/
theorem isRelDirected {A : Type*} (S : DirectedRelSystemWithInv A) : IsRelDirected S.rel :=
  ⟨S.upper_nonempty, S.lower_nonempty⟩

/-- The involution axioms of a `DirectedRelSystemWithInv`. -/
theorem isRelInvolution {A : Type*} (S : DirectedRelSystemWithInv A) :
    IsRelInvolution S.rel S.inv :=
  ⟨S.inv_antitone, S.inv_inv⟩

/-- Equivalence $R\, x'\, y' \iff R\, y\, x$ in any `DirectedRelSystemWithInv`. -/
@[simp]
lemma rel_inv_inv_iff {A : Type*} (S : DirectedRelSystemWithInv A) {x y : A} :
    S.rel (S.inv x) (S.inv y) ↔ S.rel y x :=
  S.isRelInvolution.rel_inv_inv_iff

/-- Equivalence $R\, x\, y' \iff R\, y\, x'$ in any `DirectedRelSystemWithInv`. -/
lemma rel_inv_right_iff {A : Type*} (S : DirectedRelSystemWithInv A) {x y : A} :
    S.rel x (S.inv y) ↔ S.rel y (S.inv x) := by
  simpa only [S.inv_inv x] using S.rel_inv_inv_iff (x := S.inv x) (y := y)

/-- Equivalence $R\, x'\, y \iff R\, y'\, x$ in any `DirectedRelSystemWithInv`. -/
lemma rel_inv_left_iff {A : Type*} (S : DirectedRelSystemWithInv A) {x y : A} :
    S.rel (S.inv x) y ↔ S.rel (S.inv y) x := by
  simpa only [S.inv_inv y] using S.rel_inv_inv_iff (x := x) (y := S.inv y)

/-- Lower cone formula $L(x, y) = \mathrm{inv} '' U(x', y')$ in a `DirectedRelSystemWithInv`. -/
theorem lowerCone_eq {A : Type*} (S : DirectedRelSystemWithInv A) (x y : A) :
    lowerCone S.rel x y = S.inv '' upperCone S.rel (S.inv x) (S.inv y) :=
  lowerCone_eq_image_upperCone S.isRelInvolution x y

/-- Every nonempty `InvolutionLattice` canonically forms a `DirectedRelSystemWithInv`. -/
def ofInvolutionLattice (L : Type*) [InvolutionLattice L] [Nonempty L] :
    DirectedRelSystemWithInv L where
  nonempty := inferInstance
  rel := (· ≤ ·)
  inv := InvolutionLattice.inv
  rel_refl := le_refl
  upper_nonempty x y := ⟨x ⊔ y, le_sup_left, le_sup_right⟩
  lower_nonempty x y := ⟨x ⊓ y, inf_le_left, inf_le_right⟩
  inv_antitone _ _ h := InvolutionLattice.inv_antitone h
  inv_inv := InvolutionLattice.inv_inv

end DirectedRelSystemWithInv

end RelationalSystems

end Papers.arxiv_2101_12079
