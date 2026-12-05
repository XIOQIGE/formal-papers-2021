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

public import Papers.arxiv_2101_12079.Basic

import Mathlib.Tactic.FinCases

/-!
# Representation of Directed Relational Systems by Sheffer Groupoids

This module formalizes Section 3 of Ivan Chajda and Helmut Länger, *Sheffer operation in relational
systems* (`arXiv:2101.12079v1`):

1. **From Sheffer groupoids to directed relational systems with involution (`Theorem \ref{th2}`)**:
   given a Sheffer groupoid `A`, defining $x' := x \mid x$ (`invOfSheffer`) and
   $R := \{(x, y) \mid x' \mid y' = y\}$ (`relOfSheffer`) yields a directed relational system with
   involution `inducedRelSystem A`, specialized explicitly to the four-element example `Ex1`.
2. **Operations assigned to directed relational systems with involution**: `IsAssignedShefferOp`,
   classical choice construction `assignedOp`, characterization `isAssignedShefferOp_iff`
   (`Lemma \ref{lem1}`), dual lower-cone condition `isAssignedShefferOp_lowerCone_iff`, the
   proof that every assigned operation makes `A` a Sheffer groupoid (`assignedGroupoid`,
   `Theorem \ref{th1}`), and exact round-trip recovery `inducedRelSystem_assignedGroupoid_eq`
   (`Theorem \ref{th3}`).
3. **Partial round-trip on Sheffer groupoids and non-uniqueness**: `assignedOp_eq_of_stroke_eq_self`
   showing $x \circ y = x \mid y$ whenever $x \mid y = y \mid y$, and the explicit four-element
   counterexample `ex1_assigned_ne_stroke` showing that $x \circ y$ need not coincide with
   $x \mid y$ in general.

## Main declarations

- `invOfSheffer`, `relOfSheffer`, `inducedRelSystem`: involution and binary relation induced by a
  `ShefferGroupoid` (``).
- `ex1_inducedRelSystem_rel_iff`, `ex1_inducedRelSystem_inv`: explicit computation of the
  relational system induced by `Ex1`.
- `IsAssignedShefferOp`, `isAssignedShefferOp_iff`, `isAssignedShefferOp_lowerCone_iff`:
  characterization of operations assigned to a `DirectedRelSystemWithInv` (``).
- `assignedOp`, `assignedGroupoid`: assigned Sheffer operation and Sheffer groupoid
  (`Theorem \ref{th1}`).
- `inducedRelSystem_assignedGroupoid_eq`, `inducedRelSystem_of_isAssigned`: exact recovery
  $\mathbb{R}(\mathbb{G}(A)) = A$ (``).
- `assignedOp_eq_of_stroke_eq_self`, `ex1_assigned_ne_stroke`: partial coincidence on Sheffer
  groupoids and non-uniqueness counterexample on `Ex1`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2101.12079v1`):

- Section 3, Theorem ``: `invOfSheffer`, `relOfSheffer`, `inducedRelSystem`.
- Section 3, Example (lines 194–196): `ex1_inducedRelSystem_rel_iff`,
  `ex1_inducedRelSystem_inv`.
- Section 3, Assigned operation & Lemma ``: `IsAssignedShefferOp`, `assignedOp`,
  `isAssignedShefferOp_assignedOp`, `isAssignedShefferOp_iff`,
  `isAssignedShefferOp_lowerCone_iff`.
- Section 3, Theorem ``: `IsAssignedShefferOp.toShefferGroupoid`, `assignedGroupoid`.
- Section 3, Theorem ``: `inducedRelSystem_of_isAssigned`,
  `inducedRelSystem_assignedGroupoid_eq`.
- Section 3, Theorem (lines 252–254): `assignedOp_eq_of_stroke_eq_self`.
- Section 3, Example (lines 269–282): `ex1_upperCone_a_b`, `ex1AltStroke`,
  `ex1AltStroke_isAssigned`, `ex1_assigned_ne_stroke`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_12079

section InducedRelationalSystem

/-- The involution $x' := x \mid x$ induced by a Sheffer groupoid operation. -/
def invOfSheffer {A : Type*} [ShefferGroupoid A] (x : A) : A :=
  ShefferGroupoid.stroke x x

/-- Definitional unfolding of `invOfSheffer`. -/
theorem invOfSheffer_def {A : Type*} [ShefferGroupoid A] (x : A) :
    invOfSheffer x = ShefferGroupoid.stroke x x := rfl

/-- Applying `invOfSheffer` twice yields the identity in any Sheffer groupoid. -/
@[simp, grind =]
theorem invOfSheffer_invOfSheffer {A : Type*} [ShefferGroupoid A] (x : A) :
    invOfSheffer (invOfSheffer x) = x :=
  ShefferGroupoid.stroke_idem_idem x

/-- Left Sheffer identity written using `invOfSheffer`: `(x | y) | x' = x`. -/
@[simp]
lemma stroke_invOfSheffer_left {A : Type*} [ShefferGroupoid A] (x y : A) :
    ShefferGroupoid.stroke (ShefferGroupoid.stroke x y) (invOfSheffer x) = x :=
  ShefferGroupoid.stroke_self_left x y

/-- Right Sheffer identity written using `invOfSheffer`: `(x | y) | y' = y`. -/
@[simp]
lemma stroke_invOfSheffer_right {A : Type*} [ShefferGroupoid A] (x y : A) :
    ShefferGroupoid.stroke (ShefferGroupoid.stroke x y) (invOfSheffer y) = y :=
  ShefferGroupoid.stroke_self_right x y

/-- The binary relation $R := \{(x, y) \mid x' \mid y' = y\}$ induced by a Sheffer groupoid. -/
def relOfSheffer {A : Type*} [ShefferGroupoid A] (x y : A) : Prop :=
  ShefferGroupoid.stroke (invOfSheffer x) (invOfSheffer y) = y

/-- Definitional unfolding of `relOfSheffer`. -/
theorem relOfSheffer_def {A : Type*} [ShefferGroupoid A] (x y : A) :
    relOfSheffer x y = (ShefferGroupoid.stroke (invOfSheffer x) (invOfSheffer y) = y) := rfl

/-- Characterization of `relOfSheffer` in terms of `ShefferGroupoid.stroke`. -/
@[simp, grind =]
lemma relOfSheffer_iff {A : Type*} [ShefferGroupoid A] {x y : A} :
    relOfSheffer x y ↔ ShefferGroupoid.stroke (invOfSheffer x) (invOfSheffer y) = y := Iff.rfl

/-- Characterization of `relOfSheffer` on primed elements: `R x' y' ↔ x | y = y'`. -/
lemma relOfSheffer_inv_inv_iff {A : Type*} [ShefferGroupoid A] {x y : A} :
    relOfSheffer (invOfSheffer x) (invOfSheffer y) ↔
      ShefferGroupoid.stroke x y = invOfSheffer y := by
  simp only [relOfSheffer_iff, invOfSheffer_invOfSheffer]

/-- Every Sheffer groupoid `A` induces a directed relational system with involution
$\mathbb{R}(\mathbf{A}) = (A, R, {}')$ where $x' = x \mid x$ and
$(x, y) \in R \iff x' \mid y' = y$. -/
def inducedRelSystem (A : Type*) [ShefferGroupoid A] : DirectedRelSystemWithInv A :=
  let hanti : IsRelAntitone (relOfSheffer (A := A)) invOfSheffer := by
    intro x y hxy
    rw [relOfSheffer_iff, invOfSheffer_invOfSheffer, invOfSheffer_invOfSheffer]
    rw [relOfSheffer_iff] at hxy
    conv_lhs => rw [← hxy]
    have hsl := ShefferGroupoid.stroke_self_left (invOfSheffer x) (invOfSheffer y)
    rwa [← invOfSheffer_def, invOfSheffer_invOfSheffer] at hsl
  let hupper : ∀ a b : A, (upperCone (relOfSheffer (A := A)) a b).Nonempty := by
    intro a b
    refine ⟨ShefferGroupoid.stroke (invOfSheffer a) (invOfSheffer b), ?_, ?_⟩
    · have h1 : relOfSheffer (invOfSheffer (ShefferGroupoid.stroke (invOfSheffer a)
          (invOfSheffer b))) (invOfSheffer a) := by
        rw [relOfSheffer_iff, invOfSheffer_invOfSheffer, invOfSheffer_invOfSheffer]
        simpa only [invOfSheffer_invOfSheffer] using
          stroke_invOfSheffer_left (invOfSheffer a) (invOfSheffer b)
      simpa only [invOfSheffer_invOfSheffer] using hanti h1
    · have h2 : relOfSheffer (invOfSheffer (ShefferGroupoid.stroke (invOfSheffer a)
          (invOfSheffer b))) (invOfSheffer b) := by
        rw [relOfSheffer_iff, invOfSheffer_invOfSheffer, invOfSheffer_invOfSheffer]
        simpa only [invOfSheffer_invOfSheffer] using
          stroke_invOfSheffer_right (invOfSheffer a) (invOfSheffer b)
      simpa only [invOfSheffer_invOfSheffer] using hanti h2
  { nonempty := ShefferGroupoid.nonempty
    rel := relOfSheffer
    inv := invOfSheffer
    rel_refl := fun x ↦ by
      simp only [relOfSheffer_iff, invOfSheffer_def, ShefferGroupoid.stroke_idem_idem]
    upper_nonempty := hupper
    lower_nonempty :=
      (IsRelDirected.of_upperCone_nonempty_of_involution
        ⟨hanti, invOfSheffer_invOfSheffer⟩ hupper).2
    inv_antitone := hanti
    inv_inv := invOfSheffer_invOfSheffer }

/-- Evaluation of the relation of `inducedRelSystem`. -/
@[simp, grind =]
lemma inducedRelSystem_rel (A : Type*) [ShefferGroupoid A] :
    (inducedRelSystem A).rel = relOfSheffer := rfl

/-- Evaluation of the involution of `inducedRelSystem`. -/
@[simp, grind =]
lemma inducedRelSystem_inv (A : Type*) [ShefferGroupoid A] :
    (inducedRelSystem A).inv = invOfSheffer := rfl

/-- Explicit involution induced by `Ex1`: `a' = a`, `b' = b`, `c' = d`, `d' = c`. -/
@[simp]
lemma ex1_inducedRelSystem_inv (x : Ex1) :
    (inducedRelSystem Ex1).inv x =
      match x with
      | .a => .a
      | .b => .b
      | .c => .d
      | .d => .c := by
  cases x <;> rfl

/-- Explicit computation of the relation induced by `Ex1`: `Ex1 × Ex1 \ {(a, b), (b, a)}`. -/
theorem ex1_inducedRelSystem_rel_iff (x y : Ex1) :
    (inducedRelSystem Ex1).rel x y ↔ ¬ (x = .a ∧ y = .b) ∧ ¬ (x = .b ∧ y = .a) := by
  rw [inducedRelSystem_rel, relOfSheffer_iff]
  have htable : ∀ u v : Ex1,
      ShefferGroupoid.stroke (invOfSheffer u) (invOfSheffer v) = v ↔
        ¬ (u = .a ∧ v = .b) ∧ ¬ (u = .b ∧ v = .a) := by
    decide
  exact htable x y

end InducedRelationalSystem

section AssignedOperation

/-- A binary operation `op` on a directed relational system with involution `S` is **assigned**
to `S` if $x \mid y = y'$ whenever $(x', y') \in R$, and $x \mid y \in U(x', y')$ otherwise. -/
def IsAssignedShefferOp {A : Type*} (S : DirectedRelSystemWithInv A) (op : A → A → A) : Prop :=
  ∀ x y : A,
    (S.rel (S.inv x) (S.inv y) → op x y = S.inv y) ∧
    (¬ S.rel (S.inv x) (S.inv y) → op x y ∈ upperCone S.rel (S.inv x) (S.inv y))

/-- Definitional unfolding of `IsAssignedShefferOp`. -/
theorem isAssignedShefferOp_def {A : Type*} (S : DirectedRelSystemWithInv A) (op : A → A → A) :
    IsAssignedShefferOp S op =
      (∀ x y : A,
        (S.rel (S.inv x) (S.inv y) → op x y = S.inv y) ∧
        (¬ S.rel (S.inv x) (S.inv y) → op x y ∈ upperCone S.rel (S.inv x) (S.inv y))) := rfl

/-- Construct an operation assigned to a directed relational system with involution `S` by setting
$x \mid y := y'$ when $(x', y') \in R$ and choosing an element of $U(x', y')$ otherwise. -/
noncomputable def assignedOp {A : Type*} (S : DirectedRelSystemWithInv A) (x y : A) : A :=
  by
    classical
    exact if S.rel (S.inv x) (S.inv y) then S.inv y
      else (S.upper_nonempty (S.inv x) (S.inv y)).some

/-- Definitional unfolding of `assignedOp`. -/
theorem assignedOp_def {A : Type*} (S : DirectedRelSystemWithInv A) (x y : A) :
    assignedOp S x y =
      @ite A (S.rel (S.inv x) (S.inv y)) (Classical.propDecidable _) (S.inv y)
        (S.upper_nonempty (S.inv x) (S.inv y)).some := rfl

/-- `assignedOp S` is an operation assigned to `S`. -/
theorem isAssignedShefferOp_assignedOp {A : Type*} (S : DirectedRelSystemWithInv A) :
    IsAssignedShefferOp S (assignedOp S) := by
  classical
  intro x y
  dsimp [assignedOp]
  split_ifs with h
  · exact ⟨fun _ ↦ rfl, fun hn ↦ (hn h).elim⟩
  · exact ⟨fun h' ↦ (h h').elim, fun _ ↦ (S.upper_nonempty (S.inv x) (S.inv y)).some_mem⟩

/-- Characterization of assigned operations: `op` is assigned to `S` if and only if
(i) $(x, y) \in R \iff x' \mid y' = y$ for all $x, y$, and (ii) $x \mid y \in U(x', y')$ for all
$x, y$. -/
theorem isAssignedShefferOp_iff {A : Type*} (S : DirectedRelSystemWithInv A) (op : A → A → A) :
    IsAssignedShefferOp S op ↔
      (∀ x y : A, S.rel x y ↔ op (S.inv x) (S.inv y) = y) ∧
      (∀ x y : A, op x y ∈ upperCone S.rel (S.inv x) (S.inv y)) := by
  constructor
  · intro hop
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · constructor
      · intro hxy
        have hinv : S.rel (S.inv (S.inv x)) (S.inv (S.inv y)) := by
          simpa only [S.inv_inv x, S.inv_inv y] using hxy
        simpa only [S.inv_inv y] using (hop (S.inv x) (S.inv y)).1 hinv
      · intro heq
        by_contra hnot
        have hnot' : ¬ S.rel (S.inv (S.inv x)) (S.inv (S.inv y)) := by
          simpa only [S.inv_inv x, S.inv_inv y] using hnot
        have hmem := (hop (S.inv x) (S.inv y)).2 hnot'
        rw [heq, mem_upperCone_iff, S.inv_inv x, S.inv_inv y] at hmem
        exact hnot hmem.1
    · by_cases hrel : S.rel (S.inv x) (S.inv y)
      · rw [(hop x y).1 hrel, mem_upperCone_iff]
        exact ⟨hrel, S.rel_refl (S.inv y)⟩
      · exact (hop x y).2 hrel
  · rintro ⟨h1, h2⟩ x y
    refine ⟨fun hrel ↦ ?_, fun _ ↦ h2 x y⟩
    have heq := (h1 (S.inv x) (S.inv y)).mp hrel
    simpa only [S.inv_inv x, S.inv_inv y] using heq

/-- Under `IsAssignedShefferOp S op`, `(x, y) ∈ R ↔ x' | y' = y`. -/
lemma IsAssignedShefferOp.rel_iff {A : Type*} {S : DirectedRelSystemWithInv A} {op : A → A → A}
    (hop : IsAssignedShefferOp S op) {x y : A} :
    S.rel x y ↔ op (S.inv x) (S.inv y) = y :=
  ((isAssignedShefferOp_iff S op).mp hop).1 x y

/-- Under `IsAssignedShefferOp S op`, `op x y ∈ U(x', y')`. -/
lemma IsAssignedShefferOp.mem_upperCone {A : Type*} {S : DirectedRelSystemWithInv A}
    {op : A → A → A} (hop : IsAssignedShefferOp S op) (x y : A) :
    op x y ∈ upperCone S.rel (S.inv x) (S.inv y) :=
  ((isAssignedShefferOp_iff S op).mp hop).2 x y

/-- Under `IsAssignedShefferOp S op`, `op x x = x'`. -/
lemma IsAssignedShefferOp.op_self {A : Type*} {S : DirectedRelSystemWithInv A} {op : A → A → A}
    (hop : IsAssignedShefferOp S op) (x : A) : op x x = S.inv x :=
  (hop x x).1 (S.rel_refl (S.inv x))

/-- For an operation `op` satisfying `op z z = S.inv z`, the upper-cone condition
`x | y ∈ U(x', y')` is equivalent to `(x | y) | (x | y) ∈ L(x, y)` for all `x, y : A`. -/
theorem isAssignedShefferOp_lowerCone_iff {A : Type*} (S : DirectedRelSystemWithInv A)
    {op : A → A → A} (hop_self : ∀ z : A, op z z = S.inv z) :
    (∀ x y : A, op x y ∈ upperCone S.rel (S.inv x) (S.inv y)) ↔
      (∀ x y : A, op (op x y) (op x y) ∈ lowerCone S.rel x y) := by
  simp only [hop_self, mem_upperCone_iff, mem_lowerCone_iff]
  constructor
  · intro h x y
    obtain ⟨hx, hy⟩ := h x y
    exact ⟨by simpa only [S.inv_inv x] using S.inv_antitone hx,
      by simpa only [S.inv_inv y] using S.inv_antitone hy⟩
  · intro h x y
    obtain ⟨hx, hy⟩ := h x y
    exact ⟨by simpa only [S.inv_inv (op x y)] using S.inv_antitone hx,
      by simpa only [S.inv_inv (op x y)] using S.inv_antitone hy⟩

/-- Every operation assigned to a directed relational system with involution `S` defines a
`ShefferGroupoid` structure on `A`. -/
@[instance_reducible]
def IsAssignedShefferOp.toShefferGroupoid {A : Type*} (S : DirectedRelSystemWithInv A)
    {op : A → A → A} (hop : IsAssignedShefferOp S op) : ShefferGroupoid A where
  nonempty := S.nonempty
  stroke := op
  stroke_self_left x y := by
    rw [hop.op_self x]
    have hmem := hop.mem_upperCone x y
    rw [mem_upperCone_iff] at hmem
    have hinv : S.rel (S.inv (op x y)) x := by
      simpa only [S.inv_inv x] using S.inv_antitone hmem.1
    have heq := hop.rel_iff.mp hinv
    simpa only [S.inv_inv (op x y)] using heq
  stroke_self_right x y := by
    rw [hop.op_self y]
    have hmem := hop.mem_upperCone x y
    rw [mem_upperCone_iff] at hmem
    have hinv : S.rel (S.inv (op x y)) y := by
      simpa only [S.inv_inv y] using S.inv_antitone hmem.2
    have heq := hop.rel_iff.mp hinv
    simpa only [S.inv_inv (op x y)] using heq

/-- The canonical `ShefferGroupoid` structure $\mathbb{G}(S)$ assigned to `S`. -/
@[instance_reducible]
noncomputable def assignedGroupoid {A : Type*} (S : DirectedRelSystemWithInv A) :
    ShefferGroupoid A :=
  (isAssignedShefferOp_assignedOp S).toShefferGroupoid S

/-- Applying `inducedRelSystem` to any Sheffer groupoid formed from an assigned operation `op`
recovers the original directed relational system with involution `S` identically. -/
theorem inducedRelSystem_of_isAssigned {A : Type*} (S : DirectedRelSystemWithInv A)
    {op : A → A → A} (hop : IsAssignedShefferOp S op) :
    @inducedRelSystem A (hop.toShefferGroupoid S) = S := by
  let _ : ShefferGroupoid A := hop.toShefferGroupoid S
  have hinv : ∀ z : A, @invOfSheffer A (hop.toShefferGroupoid S) z = S.inv z :=
    fun z ↦ hop.op_self z
  ext x y
  · constructor <;> intro h
    · rw [inducedRelSystem_rel, relOfSheffer_iff, hinv x, hinv y] at h
      exact hop.rel_iff.mpr h
    · rw [inducedRelSystem_rel, relOfSheffer_iff, hinv x, hinv y]
      exact hop.rel_iff.mp h
  · exact hinv x

/-- Round-trip identity $\mathbb{R}(\mathbb{G}(S)) = S$ for any directed relational system with
involution `S`. -/
@[simp]
theorem inducedRelSystem_assignedGroupoid_eq {A : Type*} (S : DirectedRelSystemWithInv A) :
    @inducedRelSystem A (assignedGroupoid S) = S :=
  inducedRelSystem_of_isAssigned S (isAssignedShefferOp_assignedOp S)

end AssignedOperation

section GroupoidRoundTrip

/-- Partial coincidence $\mathbb{G}(\mathbb{R}(A)) = (A, \circ)$: for any Sheffer groupoid `A` and
any operation `op` assigned to `inducedRelSystem A`, `op x y = x | y` whenever `x | y = y | y`. -/
theorem assignedOp_eq_of_stroke_eq_self {A : Type*} [ShefferGroupoid A] {op : A → A → A}
    (hop : IsAssignedShefferOp (inducedRelSystem A) op) {x y : A}
    (hxy : ShefferGroupoid.stroke x y = ShefferGroupoid.stroke y y) :
    op x y = ShefferGroupoid.stroke x y := by
  have h1 : ShefferGroupoid.stroke x y = invOfSheffer y := hxy
  have h2 : (inducedRelSystem A).rel ((inducedRelSystem A).inv x)
      ((inducedRelSystem A).inv y) := by
    rw [inducedRelSystem_rel, inducedRelSystem_inv, relOfSheffer_inv_inv_iff]
    exact h1
  have h3 : op x y = (inducedRelSystem A).inv y := (hop x y).1 h2
  exact h3.trans h1.symm

/-- Explicit upper cone computation in the induced system of `Ex1`: $U(a, b) = \{c, d\}$. -/
theorem ex1_upperCone_a_b :
    upperCone (inducedRelSystem Ex1).rel .a .b = {.c, .d} := by
  ext z
  simp only [mem_upperCone_iff, ex1_inducedRelSystem_rel_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  cases z <;> decide

/-- Alternative operation table on `Ex1` where `a | b = d` and `b | a = d`, differing from
`Ex1.stroke` while still assigned to `inducedRelSystem Ex1`. -/
def ex1AltStroke : Ex1 → Ex1 → Ex1
  | .a, .b => .d
  | .b, .a => .d
  | x, y => Ex1.stroke x y

/-- `ex1AltStroke` is also assigned to `inducedRelSystem Ex1`. -/
theorem ex1AltStroke_isAssigned :
    IsAssignedShefferOp (inducedRelSystem Ex1) ex1AltStroke := by
  intro x y
  simp only [mem_upperCone_iff, ex1_inducedRelSystem_rel_iff, ex1_inducedRelSystem_inv]
  cases x <;> cases y <;> decide

/-- Non-uniqueness of $\mathbb{G}(\mathbb{R}(A))$: on `Ex1`, `ex1AltStroke` is assigned to
`inducedRelSystem Ex1` yet differs from `Ex1.stroke` at `(a, b)`. -/
theorem ex1_assigned_ne_stroke :
    ∃ op : Ex1 → Ex1 → Ex1,
      IsAssignedShefferOp (inducedRelSystem Ex1) op ∧
      op .a .b ≠ ShefferGroupoid.stroke .a .b :=
  ⟨ex1AltStroke, ex1AltStroke_isAssigned, by decide⟩

end GroupoidRoundTrip

end Papers.arxiv_2101_12079
