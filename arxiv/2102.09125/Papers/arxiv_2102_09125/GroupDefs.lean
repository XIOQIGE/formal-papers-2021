module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Farida Kachapova, "Formalizing Groups in Type Theory",
arXiv:2102.09125 (2021-02-17), https://arxiv.org/abs/2102.09125. Original paper
copyright (c) 2021 Farida Kachapova, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.MinimalAxioms
public import Papers.arxiv_2102_09125.Section2

/-!
# Definitions of a Group, Examples, and Basic Properties (`arXiv:2102.09125`)

Lean 4 (`v4.36.0-rc2`, `module` system, standard axioms only) formalization of Section 3
("Definition of a Group. Properties and Examples") and its Appendix proofs from Farida Kachapova,
*Formalizing Groups in Type Theory* (`arXiv:2102.09125`, 2021).

This module formalizes and compares all three group formulations from the paper—type-level groups,
dependent subset groups, and total-operation subset groups (`IsSubsetGroup`, the paper's Main
Definition of Group)—together with canonical bridges to Mathlib's `Semigroup`, `Monoid`, `Group`,
`CommGroup`, `Units`, `Function.End`, and `Equiv.Perm`, the group of invertible elements of a
monoid, the permutation group of a type, and basic group cancellation and inversion identities.

## Main declarations (`namespace Papers.arxiv_2102_09125`)

* Type-level structures: `Papers.arxiv_2102_09125.IsAssoc`, `Papers.arxiv_2102_09125.IsCommut`,
`Papers.arxiv_2102_09125.IsTypeSemigroup`, `Papers.arxiv_2102_09125.IsIdentity`,
  `Papers.arxiv_2102_09125.IsTypeMonoid`,
`Papers.arxiv_2102_09125.IsInverse`, `Papers.arxiv_2102_09125.IsInvertible`,
  `Papers.arxiv_2102_09125.IsTypeGroup`,
  `Papers.arxiv_2102_09125.IsTypeAbelianGroup`, with `_def`/`_iff` APIs and Mathlib converters
  (`IsTypeSemigroup.toSemigroup`, `IsTypeMonoid.toMonoid`, `IsTypeGroup.toGroup`,
  `IsTypeAbelianGroup.toCommGroup`, `isInvertible_iff_isUnit`).
* Uniqueness and examples: `Papers.arxiv_2102_09125.eq_of_isIdentity`,
  `Papers.arxiv_2102_09125.eq_of_isInverse`,
  `Papers.arxiv_2102_09125.isTypeMonoid_inter`, `Papers.arxiv_2102_09125.isTypeMonoid_union`,
  `Papers.arxiv_2102_09125.isTypeMonoid_comp`, `Papers.arxiv_2102_09125.compEndMulEquiv`,
  `Papers.arxiv_2102_09125.isTypeAbelianGroup_int`.
* Dependent subset groups: `Papers.arxiv_2102_09125.Closure1Dep`,
  `Papers.arxiv_2102_09125.Closure2Dep`,
`Papers.arxiv_2102_09125.AssocDep`, `Papers.arxiv_2102_09125.IsDepSemigroup`,
  `Papers.arxiv_2102_09125.IsDepIdentity`,
`Papers.arxiv_2102_09125.IsDepMonoid`, `Papers.arxiv_2102_09125.IsDepInverse1`,
  `Papers.arxiv_2102_09125.IsDepInverseProp`,
  `Papers.arxiv_2102_09125.IsDepGroup`, and `Papers.arxiv_2102_09125.IsDepGroup.toGroup`.
* Main subset groups: `Papers.arxiv_2102_09125.Closure1`, `Papers.arxiv_2102_09125.IsInverse0`,
  `Papers.arxiv_2102_09125.Closure2`,
`Papers.arxiv_2102_09125.AssocOn`, `Papers.arxiv_2102_09125.CommutOn`,
  `Papers.arxiv_2102_09125.IsSubsetSemigroup`,
`Papers.arxiv_2102_09125.IsSubsetIdentity`, `Papers.arxiv_2102_09125.IsSubsetMonoid`,
  `Papers.arxiv_2102_09125.IsSubsetInverse`,
  `Papers.arxiv_2102_09125.IsSubsetInverseProp`, `Papers.arxiv_2102_09125.IsSubsetGroup`,
  `Papers.arxiv_2102_09125.IsSubsetAbelianGroup`, with Mathlib bridges (`IsSubsetGroup.toGroup`,
  `IsSubsetAbelianGroup.toCommGroup`, `isSubsetGroup_of_group`,
  `isSubsetGroup_iff_nonempty_group`).
* Invertible elements and definition reductions: `Papers.arxiv_2102_09125.invSet`,
  `Papers.arxiv_2102_09125.monoidInv`,
  `Papers.arxiv_2102_09125.isSubsetGroup_invSet`, `Papers.arxiv_2102_09125.invSetMulEquivUnits`,
`Papers.arxiv_2102_09125.IsTypeGroup.isSubsetGroup_univ`,
  `Papers.arxiv_2102_09125.IsDepGroup.isSubsetGroup_extend`.
* Permutation groups: `Papers.arxiv_2102_09125.permSet`, `Papers.arxiv_2102_09125.permInv`,
`Papers.arxiv_2102_09125.isInverse_permInv`,
  `Papers.arxiv_2102_09125.isInvertible_comp_iff_mem_permSet`,
  `Papers.arxiv_2102_09125.permTotalInv`, `Papers.arxiv_2102_09125.isSubsetGroup_permSet`,
  `Papers.arxiv_2102_09125.permSetMulEquivPerm`.
* Technical projections and basic group consequences:
  `Papers.arxiv_2102_09125.IsSubsetGroup.one_mem`,
`Papers.arxiv_2102_09125.IsSubsetGroup.assoc_on`,
  `Papers.arxiv_2102_09125.IsSubsetGroup.inv_mem`,
`Papers.arxiv_2102_09125.IsSubsetGroup.mul_one_on`,
  `Papers.arxiv_2102_09125.IsSubsetGroup.one_mul_on`,
`Papers.arxiv_2102_09125.IsSubsetGroup.inverse0_on`,
  `Papers.arxiv_2102_09125.IsSubsetGroup.mul_inv_on`,
`Papers.arxiv_2102_09125.IsSubsetGroup.inv_mul_on`,
  `Papers.arxiv_2102_09125.IsSubsetGroup.mul_mem`,
  `Papers.arxiv_2102_09125.IsSubsetGroup.eq_inv_mul_of_mul_eq`,
  `Papers.arxiv_2102_09125.IsSubsetGroup.eq_mul_inv_of_mul_eq`,
  `Papers.arxiv_2102_09125.IsSubsetGroup.eq_inv_of_mul_eq_one_right`,
  `Papers.arxiv_2102_09125.IsSubsetGroup.eq_inv_of_mul_eq_one_left`,
`Papers.arxiv_2102_09125.IsSubsetGroup.mul_inv_rev_on`,
  `Papers.arxiv_2102_09125.IsSubsetGroup.inv_inv_on`,
`Papers.arxiv_2102_09125.IsSubsetGroup.eq_one_of_mul_self_on`,
  `Papers.arxiv_2102_09125.IsSubsetGroup.inv_one_on`.
* Non-vacuity witness: `Papers.arxiv_2102_09125.section3_nonvacuity_witness` on `permSet (Fin 3)`
  and
  `Equiv.Perm (Fin 3)`.

## Source correspondence

From `Groups.tex` (Section 3 and Appendix):

* ``: `IsAssoc`, `IsCommut`, `IsTypeSemigroup`, `IsIdentity`,
  `IsTypeMonoid`, `IsInverse`, `IsInvertible`, `IsTypeGroup`, `IsTypeAbelianGroup`.
* ``: `eq_of_isIdentity`, `eq_of_isInverse`.
* ``: `isTypeMonoid_inter`, `isTypeMonoid_union`.
* `` & ``: Lean's `id` and `(· ∘ ·)`,
  `isTypeMonoid_comp`, `isTypeMonoid_functionEnd`, `compEndMulEquiv`.
* ``: `isTypeAbelianGroup_int`.
* ``: `Closure1Dep`, `Closure2Dep`, `AssocDep`, `IsDepSemigroup`,
  `IsDepIdentity`, `IsDepMonoid`, `IsDepInverse1`, `IsDepInverseProp`, `IsDepGroup`.
* ``: `Closure1`, `IsInverse0`, `Closure2`, `AssocOn`, `CommutOn`,
  `IsSubsetSemigroup`, `IsSubsetIdentity`, `IsSubsetMonoid`, `IsSubsetInverse`,
  `IsSubsetInverseProp`, `IsSubsetGroup`, `IsSubsetAbelianGroup`.
* ``: `invSet`, `monoidInv`, `isSubsetGroup_invSet`,
  `invSetMulEquivUnits`.
* ``: `IsTypeGroup.isSubsetGroup_univ`.
* ``: `IsDepGroup.isSubsetGroup_extend`.
* ``: Lean/Mathlib `Function.Injective`, `Function.Surjective`,
  `Function.Bijective`.
* ``: `permSet`, `mem_permSet_iff`.
* ``: `permInv`, `isInverse_permInv`.
* ``: `isInvertible_comp_iff_mem_permSet`.
* ``: `permTotalInv`, `isSubsetGroup_permSet`,
  `permSetMulEquivPerm`.
* ``: `IsSubsetGroup.one_mem`, `IsSubsetGroup.assoc_on`,
  `IsSubsetGroup.inv_mem`, `IsSubsetGroup.mul_one_on`, `IsSubsetGroup.one_mul_on`,
  `IsSubsetGroup.inverse0_on`, `IsSubsetGroup.mul_inv_on`, `IsSubsetGroup.inv_mul_on`,
  `IsSubsetGroup.mul_mem`.
* ``: `IsSubsetGroup.eq_inv_mul_of_mul_eq`,
  `IsSubsetGroup.eq_mul_inv_of_mul_eq`, `IsSubsetGroup.eq_inv_of_mul_eq_one_right`,
  `IsSubsetGroup.eq_inv_of_mul_eq_one_left`, `IsSubsetGroup.mul_inv_rev_on`,
  `IsSubsetGroup.inv_inv_on`, `IsSubsetGroup.eq_one_of_mul_self_on`,
  `IsSubsetGroup.inv_one_on` (parts 1–2 omit the unused `z ∈ G` binder).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_09125

/-! ### Group as a type -/

/-- Associativity of a binary operation `mul : S → S → S`. -/
def IsAssoc {S : Type*} (mul : S → S → S) : Prop :=
  ∀ x y z : S, mul (mul x y) z = mul x (mul y z)

lemma isAssoc_def {S : Type*} (mul : S → S → S) :
    IsAssoc mul = (∀ x y z : S, mul (mul x y) z = mul x (mul y z)) := rfl

lemma isAssoc_iff {S : Type*} {mul : S → S → S} :
    IsAssoc mul ↔ ∀ x y z : S, mul (mul x y) z = mul x (mul y z) := Iff.rfl

/-- Commutativity of a binary operation `mul : S → S → S`. -/
def IsCommut {S : Type*} (mul : S → S → S) : Prop :=
  ∀ x y : S, mul x y = mul y x

lemma isCommut_def {S : Type*} (mul : S → S → S) :
    IsCommut mul = (∀ x y : S, mul x y = mul y x) := rfl

lemma isCommut_iff {S : Type*} {mul : S → S → S} :
    IsCommut mul ↔ ∀ x y : S, mul x y = mul y x := Iff.rfl

/-- `IsTypeSemigroup mul` holds when `(S, mul)` is a semigroup, i.e. `mul` is associative. -/
def IsTypeSemigroup {S : Type*} (mul : S → S → S) : Prop :=
  IsAssoc mul

lemma isTypeSemigroup_def {S : Type*} (mul : S → S → S) :
    IsTypeSemigroup mul = IsAssoc mul := rfl

lemma isTypeSemigroup_iff {S : Type*} {mul : S → S → S} :
    IsTypeSemigroup mul ↔ IsAssoc mul := Iff.rfl

/-- Canonical Mathlib `Semigroup S` instance constructed from `IsTypeSemigroup mul`. -/
@[implicit_reducible]
def IsTypeSemigroup.toSemigroup {S : Type*} {mul : S → S → S} (h : IsTypeSemigroup mul) :
    Semigroup S where
  mul := mul
  mul_assoc := h

lemma IsTypeSemigroup.toSemigroup_mul {S : Type*} {mul : S → S → S}
    (h : IsTypeSemigroup mul) (x y : S) :
    h.toSemigroup.mul x y = mul x y := rfl

/-- Any Mathlib `Semigroup S` satisfies `IsTypeSemigroup (· * ·)`. -/
theorem isTypeSemigroup_of_semigroup {S : Type*} [Semigroup S] :
    IsTypeSemigroup (· * · : S → S → S) :=
  mul_assoc

/-- `IsIdentity mul e` asserts that `e : S` is a two-sided identity for `mul`. -/
def IsIdentity {S : Type*} (mul : S → S → S) (e : S) : Prop :=
  ∀ x : S, mul x e = x ∧ mul e x = x

lemma isIdentity_def {S : Type*} (mul : S → S → S) (e : S) :
    IsIdentity mul e = (∀ x : S, mul x e = x ∧ mul e x = x) := rfl

lemma isIdentity_iff {S : Type*} {mul : S → S → S} {e : S} :
    IsIdentity mul e ↔ ∀ x : S, mul x e = x ∧ mul e x = x := Iff.rfl

/-- `IsTypeMonoid mul e` asserts that `(S, mul, e)` is a monoid. -/
def IsTypeMonoid {S : Type*} (mul : S → S → S) (e : S) : Prop :=
  IsTypeSemigroup mul ∧ IsIdentity mul e

lemma isTypeMonoid_def {S : Type*} (mul : S → S → S) (e : S) :
    IsTypeMonoid mul e = (IsTypeSemigroup mul ∧ IsIdentity mul e) := rfl

lemma isTypeMonoid_iff {S : Type*} {mul : S → S → S} {e : S} :
    IsTypeMonoid mul e ↔ IsTypeSemigroup mul ∧ IsIdentity mul e := Iff.rfl

/-- Associativity projection for `Papers.arxiv_2102_09125.IsTypeMonoid`. -/
lemma IsTypeMonoid.assoc {S : Type*} {mul : S → S → S} {e : S}
    (hm : IsTypeMonoid mul e) (x y z : S) : mul (mul x y) z = mul x (mul y z) :=
  hm.1 x y z

/-- Right identity projection for `Papers.arxiv_2102_09125.IsTypeMonoid`. -/
lemma IsTypeMonoid.mul_one {S : Type*} {mul : S → S → S} {e : S}
    (hm : IsTypeMonoid mul e) (x : S) : mul x e = x :=
  (hm.2 x).1

/-- Left identity projection for `Papers.arxiv_2102_09125.IsTypeMonoid`. -/
lemma IsTypeMonoid.one_mul {S : Type*} {mul : S → S → S} {e : S}
    (hm : IsTypeMonoid mul e) (x : S) : mul e x = x :=
  (hm.2 x).2

/-- Canonical Mathlib `Monoid S` constructed from `IsTypeMonoid mul e`. -/
@[implicit_reducible]
def IsTypeMonoid.toMonoid {S : Type*} {mul : S → S → S} {e : S} (h : IsTypeMonoid mul e) :
    Monoid S :=
  { h.1.toSemigroup with
    one := e
    mul_one := fun x ↦ (h.2 x).1
    one_mul := fun x ↦ (h.2 x).2 }

/-- Any Mathlib `Monoid S` satisfies `IsTypeMonoid (· * ·) 1`. -/
theorem isTypeMonoid_of_monoid {S : Type*} [Monoid S] :
    IsTypeMonoid (· * · : S → S → S) 1 :=
  ⟨mul_assoc, fun x ↦ ⟨mul_one x, one_mul x⟩⟩

/-- `IsInverse mul e x y` asserts that `y` is a two-sided inverse of `x` with respect to
`(mul, e)`. -/
def IsInverse {S : Type*} (mul : S → S → S) (e x y : S) : Prop :=
  mul x y = e ∧ mul y x = e

lemma isInverse_def {S : Type*} (mul : S → S → S) (e x y : S) :
    IsInverse mul e x y = (mul x y = e ∧ mul y x = e) := rfl

lemma isInverse_iff {S : Type*} {mul : S → S → S} {e x y : S} :
    IsInverse mul e x y ↔ mul x y = e ∧ mul y x = e := Iff.rfl

/-- `IsInvertible mul e x` asserts that `x` has a two-sided inverse with respect to `(mul, e)`. -/
def IsInvertible {S : Type*} (mul : S → S → S) (e x : S) : Prop :=
  ∃ y : S, IsInverse mul e x y

lemma isInvertible_def {S : Type*} (mul : S → S → S) (e x : S) :
    IsInvertible mul e x = ∃ y : S, IsInverse mul e x y := rfl

lemma isInvertible_iff {S : Type*} {mul : S → S → S} {e x : S} :
    IsInvertible mul e x ↔ ∃ y : S, IsInverse mul e x y := Iff.rfl

/-- In a Mathlib `Monoid S`, `IsInvertible (· * ·) 1 x` coincides with `IsUnit x`. -/
theorem isInvertible_iff_isUnit {S : Type*} [Monoid S] {x : S} :
    IsInvertible (· * · : S → S → S) 1 x ↔ IsUnit x :=
  isUnit_iff_exists.symm

/-- `IsTypeGroup mul e inv` asserts that `(S, mul, e, inv)` is a group. -/
def IsTypeGroup {S : Type*} (mul : S → S → S) (e : S) (inv : S → S) : Prop :=
  IsTypeMonoid mul e ∧ ∀ x : S, IsInverse mul e x (inv x)

lemma isTypeGroup_def {S : Type*} (mul : S → S → S) (e : S) (inv : S → S) :
    IsTypeGroup mul e inv = (IsTypeMonoid mul e ∧ ∀ x : S, IsInverse mul e x (inv x)) := rfl

lemma isTypeGroup_iff {S : Type*} {mul : S → S → S} {e : S} {inv : S → S} :
    IsTypeGroup mul e inv ↔ IsTypeMonoid mul e ∧ ∀ x : S, IsInverse mul e x (inv x) := Iff.rfl

/-- Canonical Mathlib `Group S` constructed from `IsTypeGroup mul e inv`. -/
@[implicit_reducible]
def IsTypeGroup.toGroup {S : Type*} {mul : S → S → S} {e : S} {inv : S → S}
    (h : IsTypeGroup mul e inv) : Group S :=
  @Group.ofLeftAxioms S ⟨mul⟩ ⟨inv⟩ ⟨e⟩ h.1.1 (fun x ↦ (h.1.2 x).2) (fun x ↦ (h.2 x).2)

/-- Any Mathlib `Group S` satisfies `IsTypeGroup (· * ·) 1 Inv.inv`. -/
theorem isTypeGroup_of_group {S : Type*} [Group S] :
    IsTypeGroup (· * · : S → S → S) 1 Inv.inv :=
  ⟨isTypeMonoid_of_monoid, fun x ↦ ⟨mul_inv_cancel x, inv_mul_cancel x⟩⟩

/-- `IsTypeAbelianGroup mul e inv` asserts that `(S, mul, e, inv)` is a commutative group. -/
def IsTypeAbelianGroup {S : Type*} (mul : S → S → S) (e : S) (inv : S → S) : Prop :=
  IsTypeGroup mul e inv ∧ IsCommut mul

lemma isTypeAbelianGroup_def {S : Type*} (mul : S → S → S) (e : S) (inv : S → S) :
    IsTypeAbelianGroup mul e inv = (IsTypeGroup mul e inv ∧ IsCommut mul) := rfl

lemma isTypeAbelianGroup_iff {S : Type*} {mul : S → S → S} {e : S} {inv : S → S} :
    IsTypeAbelianGroup mul e inv ↔ IsTypeGroup mul e inv ∧ IsCommut mul := Iff.rfl

/-- Canonical Mathlib `CommGroup S` constructed from `IsTypeAbelianGroup mul e inv`. -/
@[implicit_reducible]
def IsTypeAbelianGroup.toCommGroup {S : Type*} {mul : S → S → S} {e : S} {inv : S → S}
    (h : IsTypeAbelianGroup mul e inv) : CommGroup S :=
  let _ : Group S := h.1.toGroup
  { mul_comm := fun a b ↦ h.2 a b }

lemma IsTypeAbelianGroup.toCommGroup_mul {S : Type*} {mul : S → S → S} {e : S} {inv : S → S}
    (h : IsTypeAbelianGroup mul e inv) (x y : S) :
    h.toCommGroup.mul x y = mul x y := rfl

/-- Any Mathlib `CommGroup S` satisfies `IsTypeAbelianGroup (· * ·) 1 Inv.inv`. -/
theorem isTypeAbelianGroup_of_commGroup {S : Type*} [CommGroup S] :
    IsTypeAbelianGroup (· * · : S → S → S) 1 Inv.inv :=
  ⟨isTypeGroup_of_group, mul_comm⟩

/-- Uniqueness of the identity element for a binary operation `mul : S → S → S`. -/
theorem eq_of_isIdentity {S : Type*} {mul : S → S → S} {e d : S}
    (he : IsIdentity mul e) (hd : IsIdentity mul d) : e = d :=
  ((hd e).2).symm.trans (he d).1

/-- Uniqueness of the two-sided inverse of `b : S` in a type-level monoid `(S, mul, e)`. -/
theorem eq_of_isInverse {S : Type*} {mul : S → S → S} {e : S}
    (hm : IsTypeMonoid mul e) {b x y : S}
    (hx : IsInverse mul e b x) (hy : IsInverse mul e b y) : x = y := by
  calc
    x = mul e x := (hm.one_mul x).symm
    _ = mul (mul y b) x := by rw [hy.2]
    _ = mul y (mul b x) := hm.assoc y b x
    _ = mul y e := by rw [hx.1]
    _ = y := hm.mul_one y

/-- The power set `Set M` with intersection and `Set.univ` is a commutative monoid. -/
theorem isTypeMonoid_inter (M : Type*) :
    IsTypeMonoid (fun X Y : Set M ↦ X ∩ Y) Set.univ ∧ IsCommut (fun X Y : Set M ↦ X ∩ Y) :=
  ⟨⟨Set.inter_assoc, fun X ↦ ⟨Set.inter_univ X, Set.univ_inter X⟩⟩, Set.inter_comm⟩

/-- The power set `Set M` with union and `∅` is a commutative monoid. -/
theorem isTypeMonoid_union (M : Type*) :
    IsTypeMonoid (fun X Y : Set M ↦ X ∪ Y) ∅ ∧ IsCommut (fun X Y : Set M ↦ X ∪ Y) :=
  ⟨⟨Set.union_assoc, fun X ↦ ⟨Set.union_empty X, Set.empty_union X⟩⟩, Set.union_comm⟩

/-- Functions `M → M` under composition `(· ∘ ·)` and `id` form a monoid. -/
theorem isTypeMonoid_comp (M : Type*) :
    IsTypeMonoid (fun f g : M → M ↦ f ∘ g) id :=
  ⟨fun _ _ _ ↦ rfl, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- Mathlib's `Function.End M` satisfies `IsTypeMonoid (· * ·) 1`. -/
theorem isTypeMonoid_functionEnd (M : Type*) :
    IsTypeMonoid (· * · : Function.End M → Function.End M → Function.End M) 1 :=
  isTypeMonoid_of_monoid

/-- Multiplicative equivalence identifying `(M → M, ∘, id)` (via `isTypeMonoid_comp`) with
Mathlib's `Function.End M`. -/
def compEndMulEquiv (M : Type*) :
    let _ : Monoid (M → M) := (isTypeMonoid_comp M).toMonoid
    (M → M) ≃* Function.End M :=
  let _ : Monoid (M → M) := (isTypeMonoid_comp M).toMonoid
  { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_mul' := fun _ _ ↦ rfl }

lemma compEndMulEquiv_apply (M : Type*) (f : M → M) :
    let _ : Monoid (M → M) := (isTypeMonoid_comp M).toMonoid
    compEndMulEquiv M f = f := rfl

lemma compEndMulEquiv_symm_apply (M : Type*) (f : Function.End M) :
    let _ : Monoid (M → M) := (isTypeMonoid_comp M).toMonoid
    (compEndMulEquiv M).symm f = f := rfl

/-- The integers `ℤ` under addition `(· + ·)` with identity `0` and negation `(-·)` form an
abelian group. -/
theorem isTypeAbelianGroup_int :
    IsTypeAbelianGroup (· + · : ℤ → ℤ → ℤ) 0 (-·) :=
  ⟨⟨⟨add_assoc, fun x ↦ ⟨add_zero x, zero_add x⟩⟩,
    fun x ↦ ⟨add_neg_cancel x, neg_add_cancel x⟩⟩, add_comm⟩

/-! ### Dependent subset groups -/

/-- Closure under a dependent unary inverse `inv : ∀ x : S, x ∈ G → S` on `G : Set S`. -/
def Closure1Dep {S : Type*} (G : Set S) (inv : ∀ x : S, x ∈ G → S) : Prop :=
  ∀ (x : S) (p : x ∈ G), inv x p ∈ G

lemma closure1Dep_def {S : Type*} (G : Set S) (inv : ∀ x : S, x ∈ G → S) :
    Closure1Dep G inv = ∀ (x : S) (p : x ∈ G), inv x p ∈ G := rfl

lemma closure1Dep_iff {S : Type*} {G : Set S} {inv : ∀ x : S, x ∈ G → S} :
    Closure1Dep G inv ↔ ∀ (x : S) (p : x ∈ G), inv x p ∈ G := Iff.rfl

/-- Closure under a dependent binary multiplication
`mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S` on `G : Set S`. -/
def Closure2Dep {S : Type*} (G : Set S)
    (mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S) : Prop :=
  ∀ (x : S) (p : x ∈ G) (y : S) (q : y ∈ G), mult x p y q ∈ G

lemma closure2Dep_def {S : Type*} (G : Set S)
    (mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S) :
    Closure2Dep G mult = ∀ (x : S) (p : x ∈ G) (y : S) (q : y ∈ G), mult x p y q ∈ G := rfl

lemma closure2Dep_iff {S : Type*} {G : Set S}
    {mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S} :
    Closure2Dep G mult ↔ ∀ (x : S) (p : x ∈ G) (y : S) (q : y ∈ G), mult x p y q ∈ G := Iff.rfl

/-- Associativity for a dependent binary operation
`mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S` on `G : Set S`. -/
def AssocDep {S : Type*} (G : Set S)
    (mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S) : Prop :=
  ∀ (x : S) (p : x ∈ G) (y : S) (q : y ∈ G) (u : mult x p y q ∈ G)
    (z : S) (r : z ∈ G) (v : mult y q z r ∈ G),
    mult (mult x p y q) u z r = mult x p (mult y q z r) v

lemma assocDep_def {S : Type*} (G : Set S)
    (mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S) :
    AssocDep G mult =
      (∀ (x : S) (p : x ∈ G) (y : S) (q : y ∈ G) (u : mult x p y q ∈ G)
        (z : S) (r : z ∈ G) (v : mult y q z r ∈ G),
        mult (mult x p y q) u z r = mult x p (mult y q z r) v) := rfl

lemma assocDep_iff {S : Type*} {G : Set S}
    {mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S} :
    AssocDep G mult ↔
      ∀ (x : S) (p : x ∈ G) (y : S) (q : y ∈ G) (u : mult x p y q ∈ G)
        (z : S) (r : z ∈ G) (v : mult y q z r ∈ G),
        mult (mult x p y q) u z r = mult x p (mult y q z r) v := Iff.rfl

/-- Dependent semigroup structure on `G : Set S`: proof-irrelevance consistency, closure, and
associativity for `mult`. -/
def IsDepSemigroup {S : Type*} (G : Set S)
    (mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S) : Prop :=
  Consistent2 G mult ∧ Closure2Dep G mult ∧ AssocDep G mult

lemma isDepSemigroup_def {S : Type*} (G : Set S)
    (mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S) :
    IsDepSemigroup G mult = (Consistent2 G mult ∧ Closure2Dep G mult ∧ AssocDep G mult) := rfl

lemma isDepSemigroup_iff {S : Type*} {G : Set S}
    {mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S} :
    IsDepSemigroup G mult ↔ Consistent2 G mult ∧ Closure2Dep G mult ∧ AssocDep G mult := Iff.rfl

/-- Identity property for a dependent binary operation `mult` on `G : Set S` at `e : S`. -/
def IsDepIdentity {S : Type*} (G : Set S)
    (mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S) (e : S) : Prop :=
  e ∈ G ∧ ∀ (x : S) (p : x ∈ G) (q : e ∈ G), mult x p e q = x ∧ mult e q x p = x

lemma isDepIdentity_def {S : Type*} (G : Set S)
    (mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S) (e : S) :
    IsDepIdentity G mult e =
      (e ∈ G ∧ ∀ (x : S) (p : x ∈ G) (q : e ∈ G), mult x p e q = x ∧ mult e q x p = x) := rfl

lemma isDepIdentity_iff {S : Type*} {G : Set S}
    {mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S} {e : S} :
    IsDepIdentity G mult e ↔
      e ∈ G ∧ ∀ (x : S) (p : x ∈ G) (q : e ∈ G), mult x p e q = x ∧ mult e q x p = x := Iff.rfl

/-- Dependent monoid structure on `G : Set S` with dependent multiplication `mult` and
identity `e`. -/
def IsDepMonoid {S : Type*} (G : Set S)
    (mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S) (e : S) : Prop :=
  IsDepSemigroup G mult ∧ IsDepIdentity G mult e

lemma isDepMonoid_def {S : Type*} (G : Set S)
    (mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S) (e : S) :
    IsDepMonoid G mult e = (IsDepSemigroup G mult ∧ IsDepIdentity G mult e) := rfl

lemma isDepMonoid_iff {S : Type*} {G : Set S}
    {mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S} {e : S} :
    IsDepMonoid G mult e ↔ IsDepSemigroup G mult ∧ IsDepIdentity G mult e := Iff.rfl

/-- Inverse law for a dependent unary inverse `inv` and binary multiplication `mult` on `G` with
identity `e`. -/
def IsDepInverse1 {S : Type*} (G : Set S)
    (mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S) (e : S)
    (inv : ∀ x : S, x ∈ G → S) : Prop :=
  ∀ (x : S) (p : x ∈ G) (q : inv x p ∈ G),
    mult x p (inv x p) q = e ∧ mult (inv x p) q x p = e

lemma isDepInverse1_def {S : Type*} (G : Set S)
    (mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S) (e : S) (inv : ∀ x : S, x ∈ G → S) :
    IsDepInverse1 G mult e inv =
      (∀ (x : S) (p : x ∈ G) (q : inv x p ∈ G),
        mult x p (inv x p) q = e ∧ mult (inv x p) q x p = e) := rfl

lemma isDepInverse1_iff {S : Type*} {G : Set S}
    {mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S} {e : S} {inv : ∀ x : S, x ∈ G → S} :
    IsDepInverse1 G mult e inv ↔
      ∀ (x : S) (p : x ∈ G) (q : inv x p ∈ G),
        mult x p (inv x p) q = e ∧ mult (inv x p) q x p = e := Iff.rfl

/-- Dependent inverse properties (`Consistent1`, `Closure1Dep`, and `IsDepInverse1`) on
`G : Set S`. -/
def IsDepInverseProp {S : Type*} (G : Set S)
    (mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S) (e : S)
    (inv : ∀ x : S, x ∈ G → S) : Prop :=
  Consistent1 G inv ∧ Closure1Dep G inv ∧ IsDepInverse1 G mult e inv

lemma isDepInverseProp_def {S : Type*} (G : Set S)
    (mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S) (e : S) (inv : ∀ x : S, x ∈ G → S) :
    IsDepInverseProp G mult e inv =
      (Consistent1 G inv ∧ Closure1Dep G inv ∧ IsDepInverse1 G mult e inv) := rfl

lemma isDepInverseProp_iff {S : Type*} {G : Set S}
    {mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S} {e : S} {inv : ∀ x : S, x ∈ G → S} :
    IsDepInverseProp G mult e inv ↔
      Consistent1 G inv ∧ Closure1Dep G inv ∧ IsDepInverse1 G mult e inv := Iff.rfl

/-- Dependent group structure on a subset `G : Set S` with dependent operations `mult` and
`inv`. -/
def IsDepGroup {S : Type*} (G : Set S)
    (mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S) (e : S)
    (inv : ∀ x : S, x ∈ G → S) : Prop :=
  IsDepMonoid G mult e ∧ IsDepInverseProp G mult e inv

lemma isDepGroup_def {S : Type*} (G : Set S)
    (mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S) (e : S) (inv : ∀ x : S, x ∈ G → S) :
    IsDepGroup G mult e inv = (IsDepMonoid G mult e ∧ IsDepInverseProp G mult e inv) := rfl

lemma isDepGroup_iff {S : Type*} {G : Set S}
    {mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S} {e : S} {inv : ∀ x : S, x ∈ G → S} :
    IsDepGroup G mult e inv ↔ IsDepMonoid G mult e ∧ IsDepInverseProp G mult e inv := Iff.rfl

/-- Canonical Mathlib `Group ↥G` induced by a dependent subset group `IsDepGroup G mult e inv`. -/
@[implicit_reducible]
def IsDepGroup.toGroup {S : Type*} {G : Set S}
    {mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S} {e : S}
    {inv : ∀ x : S, x ∈ G → S} (h : IsDepGroup G mult e inv) : Group ↥G :=
  @Group.ofLeftAxioms ↥G
    ⟨fun a b ↦ ⟨mult a.1 a.2 b.1 b.2, h.1.1.2.1 a.1 a.2 b.1 b.2⟩⟩
    ⟨fun a ↦ ⟨inv a.1 a.2, h.2.2.1 a.1 a.2⟩⟩
    ⟨⟨e, h.1.2.1⟩⟩
    (fun a b c ↦ Subtype.ext (h.1.1.2.2 a.1 a.2 b.1 b.2 _ c.1 c.2 _))
    (fun a ↦ Subtype.ext ((h.1.2.2 a.1 a.2 h.1.2.1).2))
    (fun a ↦ Subtype.ext ((h.2.2.2 a.1 a.2 (h.2.2.1 a.1 a.2)).2))

lemma IsDepGroup.toGroup_coe_mul {S : Type*} {G : Set S}
    {mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S} {e : S} {inv : ∀ x : S, x ∈ G → S}
    (h : IsDepGroup G mult e inv) (a b : ↥G) :
    let _ : Group ↥G := h.toGroup
    ((a * b : ↥G) : S) = mult a.1 a.2 b.1 b.2 := rfl

lemma IsDepGroup.toGroup_coe_one {S : Type*} {G : Set S}
    {mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S} {e : S} {inv : ∀ x : S, x ∈ G → S}
    (h : IsDepGroup G mult e inv) :
    let _ : Group ↥G := h.toGroup
    ((1 : ↥G) : S) = e := rfl

lemma IsDepGroup.toGroup_coe_inv {S : Type*} {G : Set S}
    {mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S} {e : S} {inv : ∀ x : S, x ∈ G → S}
    (h : IsDepGroup G mult e inv) (a : ↥G) :
    let _ : Group ↥G := h.toGroup
    ((a⁻¹ : ↥G) : S) = inv a.1 a.2 := rfl

/-! ### Main definition of a group as a subset -/

/-- Closure of `G : Set S` under a total unary operation `inv : S → S`. -/
def Closure1 {S : Type*} (G : Set S) (inv : S → S) : Prop :=
  ∀ x ∈ G, inv x ∈ G

lemma closure1_def {S : Type*} (G : Set S) (inv : S → S) :
    Closure1 G inv = ∀ x ∈ G, inv x ∈ G := rfl

lemma closure1_iff {S : Type*} {G : Set S} {inv : S → S} :
    Closure1 G inv ↔ ∀ x ∈ G, inv x ∈ G := Iff.rfl

lemma Closure1.mem {S : Type*} {G : Set S} {inv : S → S}
    (h : Closure1 G inv) {x : S} (hx : x ∈ G) : inv x ∈ G := h x hx

/-- `IsInverse0 mul e x y` asserts that `mul x y = e` and `mul y x = e`. -/
def IsInverse0 {S : Type*} (mul : S → S → S) (e x y : S) : Prop :=
  mul x y = e ∧ mul y x = e

lemma isInverse0_def {S : Type*} (mul : S → S → S) (e x y : S) :
    IsInverse0 mul e x y = (mul x y = e ∧ mul y x = e) := rfl

lemma isInverse0_iff {S : Type*} {mul : S → S → S} {e x y : S} :
    IsInverse0 mul e x y ↔ mul x y = e ∧ mul y x = e := Iff.rfl

lemma isInverse0_iff_isInverse {S : Type*} {mul : S → S → S} {e x y : S} :
    IsInverse0 mul e x y ↔ IsInverse mul e x y := Iff.rfl

/-- Closure of `G : Set S` under a total binary operation `mul : S → S → S`. -/
def Closure2 {S : Type*} (G : Set S) (mul : S → S → S) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, mul x y ∈ G

lemma closure2_def {S : Type*} (G : Set S) (mul : S → S → S) :
    Closure2 G mul = ∀ x ∈ G, ∀ y ∈ G, mul x y ∈ G := rfl

lemma closure2_iff {S : Type*} {G : Set S} {mul : S → S → S} :
    Closure2 G mul ↔ ∀ x ∈ G, ∀ y ∈ G, mul x y ∈ G := Iff.rfl

lemma Closure2.mem {S : Type*} {G : Set S} {mul : S → S → S}
    (h : Closure2 G mul) {x y : S} (hx : x ∈ G) (hy : y ∈ G) : mul x y ∈ G := h x hx y hy

/-- Associativity of `mul : S → S → S` restricted to elements of `G : Set S`. -/
def AssocOn {S : Type*} (G : Set S) (mul : S → S → S) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, mul (mul x y) z = mul x (mul y z)

lemma assocOn_def {S : Type*} (G : Set S) (mul : S → S → S) :
    AssocOn G mul = ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, mul (mul x y) z = mul x (mul y z) := rfl

lemma assocOn_iff {S : Type*} {G : Set S} {mul : S → S → S} :
    AssocOn G mul ↔ ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, mul (mul x y) z = mul x (mul y z) := Iff.rfl

lemma AssocOn.eq {S : Type*} {G : Set S} {mul : S → S → S} (h : AssocOn G mul)
    {x y z : S} (hx : x ∈ G) (hy : y ∈ G) (hz : z ∈ G) :
    mul (mul x y) z = mul x (mul y z) := h x hx y hy z hz

/-- Commutativity of `mul : S → S → S` restricted to elements of `G : Set S`. -/
def CommutOn {S : Type*} (G : Set S) (mul : S → S → S) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, mul x y = mul y x

lemma commutOn_def {S : Type*} (G : Set S) (mul : S → S → S) :
    CommutOn G mul = ∀ x ∈ G, ∀ y ∈ G, mul x y = mul y x := rfl

lemma commutOn_iff {S : Type*} {G : Set S} {mul : S → S → S} :
    CommutOn G mul ↔ ∀ x ∈ G, ∀ y ∈ G, mul x y = mul y x := Iff.rfl

lemma CommutOn.eq {S : Type*} {G : Set S} {mul : S → S → S} (h : CommutOn G mul)
    {x y : S} (hx : x ∈ G) (hy : y ∈ G) : mul x y = mul y x := h x hx y hy

/-- Subset semigroup predicate: `G : Set S` is closed and associative under `mul`. -/
def IsSubsetSemigroup {S : Type*} (G : Set S) (mul : S → S → S) : Prop :=
  Closure2 G mul ∧ AssocOn G mul

lemma isSubsetSemigroup_def {S : Type*} (G : Set S) (mul : S → S → S) :
    IsSubsetSemigroup G mul = (Closure2 G mul ∧ AssocOn G mul) := rfl

lemma isSubsetSemigroup_iff {S : Type*} {G : Set S} {mul : S → S → S} :
    IsSubsetSemigroup G mul ↔ Closure2 G mul ∧ AssocOn G mul := Iff.rfl

/-- Subset identity predicate: `e ∈ G` and `e` acts as a two-sided identity on `G`. -/
def IsSubsetIdentity {S : Type*} (G : Set S) (mul : S → S → S) (e : S) : Prop :=
  e ∈ G ∧ ∀ x ∈ G, mul x e = x ∧ mul e x = x

lemma isSubsetIdentity_def {S : Type*} (G : Set S) (mul : S → S → S) (e : S) :
    IsSubsetIdentity G mul e = (e ∈ G ∧ ∀ x ∈ G, mul x e = x ∧ mul e x = x) := rfl

lemma isSubsetIdentity_iff {S : Type*} {G : Set S} {mul : S → S → S} {e : S} :
    IsSubsetIdentity G mul e ↔ e ∈ G ∧ ∀ x ∈ G, mul x e = x ∧ mul e x = x := Iff.rfl

/-- Subset monoid predicate: `(G, mul, e)` is a subset semigroup with identity `e`. -/
def IsSubsetMonoid {S : Type*} (G : Set S) (mul : S → S → S) (e : S) : Prop :=
  IsSubsetSemigroup G mul ∧ IsSubsetIdentity G mul e

lemma isSubsetMonoid_def {S : Type*} (G : Set S) (mul : S → S → S) (e : S) :
    IsSubsetMonoid G mul e = (IsSubsetSemigroup G mul ∧ IsSubsetIdentity G mul e) := rfl

lemma isSubsetMonoid_iff {S : Type*} {G : Set S} {mul : S → S → S} {e : S} :
    IsSubsetMonoid G mul e ↔ IsSubsetSemigroup G mul ∧ IsSubsetIdentity G mul e := Iff.rfl

/-- Inverse law on `G`: every `x ∈ G` satisfies `IsInverse0 mul e x (inv x)`. -/
def IsSubsetInverse {S : Type*} (G : Set S) (mul : S → S → S) (e : S) (inv : S → S) : Prop :=
  ∀ x ∈ G, IsInverse0 mul e x (inv x)

lemma isSubsetInverse_def {S : Type*} (G : Set S) (mul : S → S → S) (e : S) (inv : S → S) :
    IsSubsetInverse G mul e inv = ∀ x ∈ G, IsInverse0 mul e x (inv x) := rfl

lemma isSubsetInverse_iff {S : Type*} {G : Set S} {mul : S → S → S} {e : S} {inv : S → S} :
    IsSubsetInverse G mul e inv ↔ ∀ x ∈ G, IsInverse0 mul e x (inv x) := Iff.rfl

/-- Subset inverse properties: `G` is closed under `inv` and satisfies `IsSubsetInverse`. -/
def IsSubsetInverseProp {S : Type*} (G : Set S) (mul : S → S → S) (e : S)
    (inv : S → S) : Prop :=
  Closure1 G inv ∧ IsSubsetInverse G mul e inv

lemma isSubsetInverseProp_def {S : Type*} (G : Set S) (mul : S → S → S) (e : S)
    (inv : S → S) :
    IsSubsetInverseProp G mul e inv = (Closure1 G inv ∧ IsSubsetInverse G mul e inv) := rfl

lemma isSubsetInverseProp_iff {S : Type*} {G : Set S} {mul : S → S → S} {e : S}
    {inv : S → S} :
    IsSubsetInverseProp G mul e inv ↔ Closure1 G inv ∧ IsSubsetInverse G mul e inv := Iff.rfl

/-- Main definition of a group as a subset `G : Set S` equipped with ambient operations
`mul : S → S → S`, identity `e : S`, and inverse `inv : S → S`. -/
def IsSubsetGroup {S : Type*} (G : Set S) (mul : S → S → S) (e : S) (inv : S → S) : Prop :=
  IsSubsetMonoid G mul e ∧ IsSubsetInverseProp G mul e inv

lemma isSubsetGroup_def {S : Type*} (G : Set S) (mul : S → S → S) (e : S) (inv : S → S) :
    IsSubsetGroup G mul e inv = (IsSubsetMonoid G mul e ∧ IsSubsetInverseProp G mul e inv) := rfl

lemma isSubsetGroup_iff {S : Type*} {G : Set S} {mul : S → S → S} {e : S} {inv : S → S} :
    IsSubsetGroup G mul e inv ↔ IsSubsetMonoid G mul e ∧ IsSubsetInverseProp G mul e inv := Iff.rfl

lemma isSubsetGroup_iff_axioms {S : Type*} {G : Set S} {mul : S → S → S} {e : S}
    {inv : S → S} :
    IsSubsetGroup G mul e inv ↔
      Closure2 G mul ∧ AssocOn G mul ∧ (e ∈ G ∧ ∀ x ∈ G, mul x e = x ∧ mul e x = x) ∧
        Closure1 G inv ∧ ∀ x ∈ G, mul x (inv x) = e ∧ mul (inv x) x = e :=
  ⟨fun ⟨⟨⟨hc2, ha⟩, hi⟩, ⟨hc1, hinv⟩⟩ ↦ ⟨hc2, ha, hi, hc1, hinv⟩,
    fun ⟨hc2, ha, hi, hc1, hinv⟩ ↦ ⟨⟨⟨hc2, ha⟩, hi⟩, ⟨hc1, hinv⟩⟩⟩

/-- Constructor for `Papers.arxiv_2102_09125.IsSubsetGroup` from the flat subset group axioms. -/
lemma IsSubsetGroup.of_axioms {S : Type*} {G : Set S} {mul : S → S → S} {e : S} {inv : S → S}
    (hc2 : Closure2 G mul) (ha : AssocOn G mul)
    (hid : e ∈ G ∧ ∀ x ∈ G, mul x e = x ∧ mul e x = x)
    (hc1 : Closure1 G inv) (hinv : ∀ x ∈ G, mul x (inv x) = e ∧ mul (inv x) x = e) :
    IsSubsetGroup G mul e inv :=
  isSubsetGroup_iff_axioms.mpr ⟨hc2, ha, hid, hc1, hinv⟩

/-- Abelian subset group predicate: `IsSubsetGroup G mul e inv` together with commutativity on
`G`. -/
def IsSubsetAbelianGroup {S : Type*} (G : Set S) (mul : S → S → S) (e : S)
    (inv : S → S) : Prop :=
  IsSubsetGroup G mul e inv ∧ CommutOn G mul

lemma isSubsetAbelianGroup_def {S : Type*} (G : Set S) (mul : S → S → S) (e : S)
    (inv : S → S) :
    IsSubsetAbelianGroup G mul e inv = (IsSubsetGroup G mul e inv ∧ CommutOn G mul) := rfl

lemma isSubsetAbelianGroup_iff {S : Type*} {G : Set S} {mul : S → S → S} {e : S}
    {inv : S → S} :
    IsSubsetAbelianGroup G mul e inv ↔ IsSubsetGroup G mul e inv ∧ CommutOn G mul := Iff.rfl

/-- Canonical Mathlib `Group ↥G` induced by `IsSubsetGroup G mul e inv`. -/
@[implicit_reducible]
def IsSubsetGroup.toGroup {S : Type*} {G : Set S} {mul : S → S → S} {e : S}
    {inv : S → S} (h : IsSubsetGroup G mul e inv) : Group ↥G :=
  @Group.ofLeftAxioms ↥G
    ⟨fun a b ↦ ⟨mul a.1 b.1, h.1.1.1 a.1 a.2 b.1 b.2⟩⟩
    ⟨fun a ↦ ⟨inv a.1, h.2.1 a.1 a.2⟩⟩
    ⟨⟨e, h.1.2.1⟩⟩
    (fun a b c ↦ Subtype.ext (h.1.1.2 a.1 a.2 b.1 b.2 c.1 c.2))
    (fun a ↦ Subtype.ext (h.1.2.2 a.1 a.2).2)
    (fun a ↦ Subtype.ext (h.2.2 a.1 a.2).2)

lemma IsSubsetGroup.toGroup_coe_mul {S : Type*} {G : Set S} {mul : S → S → S} {e : S}
    {inv : S → S} (h : IsSubsetGroup G mul e inv) (a b : ↥G) :
    let _ : Group ↥G := h.toGroup
    ((a * b : ↥G) : S) = mul a.1 b.1 := rfl

lemma IsSubsetGroup.toGroup_coe_one {S : Type*} {G : Set S} {mul : S → S → S} {e : S}
    {inv : S → S} (h : IsSubsetGroup G mul e inv) :
    let _ : Group ↥G := h.toGroup
    ((1 : ↥G) : S) = e := rfl

lemma IsSubsetGroup.toGroup_coe_inv {S : Type*} {G : Set S} {mul : S → S → S} {e : S}
    {inv : S → S} (h : IsSubsetGroup G mul e inv) (a : ↥G) :
    let _ : Group ↥G := h.toGroup
    ((a⁻¹ : ↥G) : S) = inv a.1 := rfl

/-- Canonical Mathlib `CommGroup ↥G` induced by `IsSubsetAbelianGroup G mul e inv`. -/
@[implicit_reducible]
def IsSubsetAbelianGroup.toCommGroup {S : Type*} {G : Set S} {mul : S → S → S} {e : S}
    {inv : S → S} (h : IsSubsetAbelianGroup G mul e inv) : CommGroup ↥G :=
  let _ : Group ↥G := h.1.toGroup
  { mul_comm := fun a b ↦ Subtype.ext (h.2 a.1 a.2 b.1 b.2) }

lemma IsSubsetAbelianGroup.toCommGroup_coe_mul {S : Type*} {G : Set S} {mul : S → S → S}
    {e : S} {inv : S → S} (h : IsSubsetAbelianGroup G mul e inv) (a b : ↥G) :
    let _ : CommGroup ↥G := h.toCommGroup
    ((a * b : ↥G) : S) = mul a.1 b.1 := rfl

/-- Any Mathlib `Group S` gives `IsSubsetGroup Set.univ (· * ·) 1 Inv.inv`. -/
theorem isSubsetGroup_of_group {S : Type*} [Group S] :
    IsSubsetGroup (Set.univ : Set S) (· * ·) 1 Inv.inv :=
  ⟨⟨⟨fun _ _ _ _ ↦ Set.mem_univ _, fun x _ y _ z _ ↦ mul_assoc x y z⟩,
    ⟨Set.mem_univ _, fun x _ ↦ ⟨mul_one x, one_mul x⟩⟩⟩,
    ⟨fun _ _ ↦ Set.mem_univ _, fun x _ ↦ ⟨mul_inv_cancel x, inv_mul_cancel x⟩⟩⟩

/-- A subset `G : Set S` supports an `IsSubsetGroup` structure if and only if `↥G` admits a
Mathlib `Group` structure. -/
theorem isSubsetGroup_iff_nonempty_group {S : Type*} (G : Set S) :
    (∃ (mul : S → S → S) (e : S) (inv : S → S), IsSubsetGroup G mul e inv) ↔
      Nonempty (Group ↥G) := by
  constructor
  · rintro ⟨mul, e, inv, h⟩
    exact ⟨h.toGroup⟩
  · rintro ⟨g⟩
    let _ : Group ↥G := g
    let e : S := (1 : ↥G).1
    let mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S :=
      fun x hx y hy ↦ (⟨x, hx⟩ * ⟨y, hy⟩ : ↥G).1
    let invf : ∀ x : S, x ∈ G → S := fun x hx ↦ (⟨x, hx⟩⁻¹ : ↥G).1
    refine ⟨extendFn2 G mult e, e, extendFn1 G invf e, ?_⟩
    rw [isSubsetGroup_iff_axioms]
    refine ⟨?_, ?_, ⟨(1 : ↥G).2, ?_⟩, ?_, ?_⟩
    · intro x hx y hy
      rw [extendFn2_apply_mem hx hy]
      exact (⟨x, hx⟩ * ⟨y, hy⟩ : ↥G).2
    · intro x hx y hy z hz
      have hxy : mult x hx y hy ∈ G := (⟨x, hx⟩ * ⟨y, hy⟩ : ↥G).2
      have hyz : mult y hy z hz ∈ G := (⟨y, hy⟩ * ⟨z, hz⟩ : ↥G).2
      rw [extendFn2_apply_mem hx hy, extendFn2_apply_mem hxy hz,
        extendFn2_apply_mem hy hz, extendFn2_apply_mem hx hyz]
      exact congrArg Subtype.val (mul_assoc (⟨x, hx⟩ : ↥G) ⟨y, hy⟩ ⟨z, hz⟩)
    · intro x hx
      rw [extendFn2_apply_mem hx (1 : ↥G).2, extendFn2_apply_mem (1 : ↥G).2 hx]
      exact ⟨congrArg Subtype.val (mul_one (⟨x, hx⟩ : ↥G)),
        congrArg Subtype.val (one_mul (⟨x, hx⟩ : ↥G))⟩
    · intro x hx
      rw [extendFn1_apply_mem hx]
      exact (⟨x, hx⟩⁻¹ : ↥G).2
    · intro x hx
      have hix : invf x hx ∈ G := (⟨x, hx⟩⁻¹ : ↥G).2
      rw [extendFn1_apply_mem hx, extendFn2_apply_mem hx hix, extendFn2_apply_mem hix hx]
      exact ⟨congrArg Subtype.val (mul_inv_cancel (⟨x, hx⟩ : ↥G)),
        congrArg Subtype.val (inv_mul_cancel (⟨x, hx⟩ : ↥G))⟩

/-! ### Invertible elements of a monoid and equivalence of definitions -/

/-- Set of all invertible elements of `(S, mul, e)`. -/
def invSet {S : Type*} (mul : S → S → S) (e : S) : Set S :=
  {x | IsInvertible mul e x}

lemma invSet_def {S : Type*} (mul : S → S → S) (e : S) :
    invSet mul e = {x | IsInvertible mul e x} := rfl

/-- Membership characterization for `Papers.arxiv_2102_09125.invSet`. -/
@[simp, grind =]
lemma mem_invSet_iff {S : Type*} {mul : S → S → S} {e : S} {x : S} :
    x ∈ invSet mul e ↔ IsInvertible mul e x := Iff.rfl

/-- Existence and uniqueness of the two-sided inverse of `x ∈ invSet mul e` in a monoid. -/
lemma existsUnique_isInverse {S : Type*} {mul : S → S → S} {e : S}
    (hm : IsTypeMonoid mul e) {x : S} (hx : x ∈ invSet mul e) :
    ∃! y : S, IsInverse mul e x y := by
  obtain ⟨y, hy⟩ := hx
  exact ⟨y, hy, fun z hz ↦ (eq_of_isInverse hm hy hz).symm⟩

/-- Total inversion function on a type-level monoid `(S, mul, e)`, mapping each invertible
element `x ∈ invSet mul e` to its unique two-sided inverse and every non-invertible element
to `e`. -/
noncomputable def monoidInv {S : Type*} (mul : S → S → S) (e : S)
    (hm : IsTypeMonoid mul e) : S → S :=
  extendFn1 (invSet mul e) (fun _ hx ↦ Classical.choose (existsUnique_isInverse hm hx).exists) e

lemma monoidInv_def {S : Type*} (mul : S → S → S) (e : S) (hm : IsTypeMonoid mul e) :
    monoidInv mul e hm =
      extendFn1 (invSet mul e) (fun _ hx ↦ Classical.choose (existsUnique_isInverse hm hx).exists)
        e := rfl

/-- Evaluation of `Papers.arxiv_2102_09125.monoidInv` outside `invSet mul e`. -/
@[simp, grind =]
lemma monoidInv_apply_notMem {S : Type*} {mul : S → S → S} {e : S}
    (hm : IsTypeMonoid mul e) {x : S} (hx : x ∉ invSet mul e) :
    monoidInv mul e hm x = e :=
  extendFn1_apply_notMem hx

/-- For every `x ∈ invSet mul e`, `monoidInv mul e hm x` is a two-sided inverse of `x`. -/
theorem isInverse_monoidInv {S : Type*} {mul : S → S → S} {e : S}
    (hm : IsTypeMonoid mul e) {x : S} (hx : x ∈ invSet mul e) :
    IsInverse mul e x (monoidInv mul e hm x) := by
  rw [monoidInv_def, extendFn1_apply_mem hx]
  exact Classical.choose_spec (existsUnique_isInverse hm hx).exists

/-- Any two-sided inverse `y` of `x` in the monoid `(S, mul, e)` equals
`monoidInv mul e hm x`. -/
theorem monoidInv_eq_of_isInverse {S : Type*} {mul : S → S → S} {e : S}
    (hm : IsTypeMonoid mul e) {x y : S} (hy : IsInverse mul e x y) :
    monoidInv mul e hm x = y :=
  eq_of_isInverse hm (isInverse_monoidInv hm ⟨y, hy⟩) hy

/-- The set `invSet mul e` of invertible elements of a type-level monoid `(S, mul, e)` is a
group under `(mul, e, monoidInv mul e hm)`. -/
theorem isSubsetGroup_invSet {S : Type*} {mul : S → S → S} {e : S}
    (hm : IsTypeMonoid mul e) :
    IsSubsetGroup (invSet mul e) mul e (monoidInv mul e hm) := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩
  · rintro x ⟨z₁, hz₁⟩ y ⟨z₂, hz₂⟩
    refine ⟨mul z₂ z₁, ?_, ?_⟩
    · calc
        mul (mul x y) (mul z₂ z₁) = mul (mul (mul x y) z₂) z₁ := (hm.assoc (mul x y) z₂ z₁).symm
        _ = mul (mul x (mul y z₂)) z₁ := by rw [hm.assoc x y z₂]
        _ = mul (mul x e) z₁ := by rw [hz₂.1]
        _ = mul x z₁ := by rw [hm.mul_one x]
        _ = e := hz₁.1
    · calc
        mul (mul z₂ z₁) (mul x y) = mul z₂ (mul z₁ (mul x y)) := hm.assoc z₂ z₁ (mul x y)
        _ = mul z₂ (mul (mul z₁ x) y) := by rw [hm.assoc z₁ x y]
        _ = mul z₂ (mul e y) := by rw [hz₁.2]
        _ = mul z₂ y := by rw [hm.one_mul y]
        _ = e := hz₂.2
  · intro x _ y _ z _
    exact hm.assoc x y z
  · exact ⟨e, hm.mul_one e, hm.one_mul e⟩
  · intro x _
    exact hm.2 x
  · intro x hx
    have hinv := isInverse_monoidInv hm hx
    exact ⟨x, hinv.2, hinv.1⟩
  · intro x hx
    exact isInverse_monoidInv hm hx

/-- Multiplicative equivalence between the group `↥(invSet mul e)` and Mathlib's `Units S`
under the `Monoid S` instance induced by `hm : IsTypeMonoid mul e`. -/
noncomputable def invSetMulEquivUnits {S : Type*} {mul : S → S → S} {e : S}
    (hm : IsTypeMonoid mul e) :
    let _ : Group ↥(invSet mul e) := (isSubsetGroup_invSet hm).toGroup
    let _ : Monoid S := hm.toMonoid
    ↥(invSet mul e) ≃* Units S :=
  let _ : Group ↥(invSet mul e) := (isSubsetGroup_invSet hm).toGroup
  let _ : Monoid S := hm.toMonoid
  { toFun := fun x ↦
      ⟨x.1, monoidInv mul e hm x.1, (isInverse_monoidInv hm x.2).1,
        (isInverse_monoidInv hm x.2).2⟩
    invFun := fun u ↦ ⟨u.1, ⟨u.2, u.3, u.4⟩⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ Units.ext rfl
    map_mul' := fun _ _ ↦ Units.ext rfl }

lemma invSetMulEquivUnits_apply_val {S : Type*} {mul : S → S → S} {e : S}
    (hm : IsTypeMonoid mul e) (x : ↥(invSet mul e)) :
    let _ : Group ↥(invSet mul e) := (isSubsetGroup_invSet hm).toGroup
    let _ : Monoid S := hm.toMonoid
    ((invSetMulEquivUnits hm x : Units S) : S) = x.1 := rfl

lemma invSetMulEquivUnits_symm_apply_coe {S : Type*} {mul : S → S → S} {e : S}
    (hm : IsTypeMonoid mul e) (u : let _ : Monoid S := hm.toMonoid; Units S) :
    let _ : Group ↥(invSet mul e) := (isSubsetGroup_invSet hm).toGroup
    let _ : Monoid S := hm.toMonoid
    (((invSetMulEquivUnits hm).symm u : ↥(invSet mul e)) : S) = u.1 := rfl

/-- Any type-level group `(S, mul, e, inv)` satisfies the subset group definition on `Set.univ`. -/
theorem IsTypeGroup.isSubsetGroup_univ {S : Type*} {mul : S → S → S} {e : S} {inv : S → S}
    (h : IsTypeGroup mul e inv) :
    IsSubsetGroup (Set.univ : Set S) mul e inv :=
  ⟨⟨⟨fun _ _ _ _ ↦ Set.mem_univ _, fun x _ y _ z _ ↦ h.1.1 x y z⟩,
    ⟨Set.mem_univ _, fun x _ ↦ h.1.2 x⟩⟩,
    ⟨fun _ _ ↦ Set.mem_univ _, fun x _ ↦ h.2 x⟩⟩

/-- Any type-level abelian group satisfies `IsSubsetAbelianGroup` on `Set.univ`. -/
theorem IsTypeAbelianGroup.isSubsetAbelianGroup_univ {S : Type*} {mul : S → S → S} {e : S}
    {inv : S → S} (h : IsTypeAbelianGroup mul e inv) :
    IsSubsetAbelianGroup (Set.univ : Set S) mul e inv :=
  ⟨h.1.isSubsetGroup_univ, fun x _ y _ ↦ h.2 x y⟩

/-- Extending the operations of a dependent subset group `IsDepGroup G mult e inv` to `S` via
`extendFn1` and `extendFn2` yields a subset group `IsSubsetGroup` on `G`. -/
theorem IsDepGroup.isSubsetGroup_extend {S : Type*} {G : Set S}
    {mult : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → S} {e : S}
    {inv : ∀ x : S, x ∈ G → S} (h : IsDepGroup G mult e inv) :
    IsSubsetGroup G (extendFn2 G mult e) e (extendFn1 G inv e) := by
  refine ⟨⟨⟨?_, ?_⟩, ⟨h.1.2.1, ?_⟩⟩, ⟨?_, ?_⟩⟩
  · intro x hx y hy
    rw [extendFn2_apply_mem hx hy]
    exact h.1.1.2.1 x hx y hy
  · intro x hx y hy z hz
    have hxy : mult x hx y hy ∈ G := h.1.1.2.1 x hx y hy
    have hyz : mult y hy z hz ∈ G := h.1.1.2.1 y hy z hz
    rw [extendFn2_apply_mem hx hy, extendFn2_apply_mem hxy hz,
      extendFn2_apply_mem hy hz, extendFn2_apply_mem hx hyz]
    exact h.1.1.2.2 x hx y hy hxy z hz hyz
  · intro x hx
    rw [extendFn2_apply_mem hx h.1.2.1, extendFn2_apply_mem h.1.2.1 hx]
    exact h.1.2.2 x hx h.1.2.1
  · intro x hx
    rw [extendFn1_apply_mem hx]
    exact h.2.2.1 x hx
  · intro x hx
    have hix : inv x hx ∈ G := h.2.2.1 x hx
    rw [isInverse0_iff, extendFn1_apply_mem hx, extendFn2_apply_mem hx hix,
      extendFn2_apply_mem hix hx]
    exact h.2.2.2 x hx hix

/-! ### Group of permutations -/

/-- Set of all permutations (bijective self-maps) on a type `M`. -/
def permSet (M : Type*) : Set (M → M) :=
  {f | Function.Bijective f}

lemma permSet_def (M : Type*) :
    permSet M = {f | Function.Bijective f} := rfl

/-- Membership characterization for `Papers.arxiv_2102_09125.permSet`. -/
@[simp, grind =]
lemma mem_permSet_iff {M : Type*} {f : M → M} :
    f ∈ permSet M ↔ Function.Bijective f := Iff.rfl

/-- Inverse function of a permutation `f ∈ permSet M`. -/
noncomputable def permInv {M : Type*} (f : M → M) (hf : f ∈ permSet M) : M → M :=
  fun y ↦ Classical.choose (hf.2 y)

lemma permInv_def {M : Type*} (f : M → M) (hf : f ∈ permSet M) :
    permInv f hf = fun y ↦ Classical.choose (hf.2 y) := rfl

/-- Right-inverse property `f (permInv f hf y) = y`. -/
lemma apply_permInv {M : Type*} (f : M → M) (hf : f ∈ permSet M) (y : M) :
    f (permInv f hf y) = y :=
  Classical.choose_spec (hf.2 y)

/-- Left-inverse property `permInv f hf (f x) = x`. -/
@[simp]
lemma permInv_apply {M : Type*} (f : M → M) (hf : f ∈ permSet M) (x : M) :
    permInv f hf (f x) = x :=
  hf.1 (apply_permInv f hf (f x))

/-- `permInv f hf` is a two-sided inverse of `f` under composition `(· ∘ ·)` with identity `id`. -/
theorem isInverse_permInv {M : Type*} (f : M → M) (hf : f ∈ permSet M) :
    IsInverse (fun g h : M → M ↦ g ∘ h) id f (permInv f hf) :=
  ⟨funext (apply_permInv f hf), funext (permInv_apply f hf)⟩

/-- A self-map `f : M → M` is invertible in the composition monoid `(M → M, ∘, id)` if and only
if `f ∈ permSet M`. -/
theorem isInvertible_comp_iff_mem_permSet {M : Type*} (f : M → M) :
    IsInvertible (fun g h : M → M ↦ g ∘ h) id f ↔ f ∈ permSet M := by
  constructor
  · rintro ⟨g, hfg, hgf⟩
    refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ⟨g y, congrFun hfg y⟩⟩
    have h1 := congrFun hgf x₁
    have h2 := congrFun hgf x₂
    simp only [Function.comp_apply, id_eq] at h1 h2
    rw [← h1, hx, h2]
  · intro hf
    exact ⟨permInv f hf, isInverse_permInv f hf⟩

/-- Total inversion operation on `M → M` restricting to permutation inversion on `permSet M` and
taking the value `id` outside `permSet M`. -/
noncomputable def permTotalInv (M : Type*) : (M → M) → (M → M) :=
  monoidInv (fun f g : M → M ↦ f ∘ g) id (isTypeMonoid_comp M)

lemma permTotalInv_def (M : Type*) :
    permTotalInv M = monoidInv (fun f g : M → M ↦ f ∘ g) id (isTypeMonoid_comp M) := rfl

/-- Evaluation of `Papers.arxiv_2102_09125.permTotalInv` on a non-bijective function. -/
@[simp, grind =]
lemma permTotalInv_apply_notMem {M : Type*} {f : M → M} (hf : f ∉ permSet M) :
    permTotalInv M f = id := by
  rw [permTotalInv_def]
  exact monoidInv_apply_notMem (isTypeMonoid_comp M)
    (fun h ↦ hf ((isInvertible_comp_iff_mem_permSet f).mp h))

/-- `permTotalInv M f` equals `permInv f hf` for `f ∈ permSet M`. -/
theorem permTotalInv_eq_permInv {M : Type*} {f : M → M} (hf : f ∈ permSet M) :
    permTotalInv M f = permInv f hf := by
  rw [permTotalInv_def]
  exact monoidInv_eq_of_isInverse (isTypeMonoid_comp M) (isInverse_permInv f hf)

/-- Left-inverse composition identity for `permTotalInv M f` when `f ∈ permSet M`. -/
theorem permTotalInv_comp_self {M : Type*} {f : M → M} (hf : f ∈ permSet M) :
    permTotalInv M f ∘ f = id := by
  rw [permTotalInv_eq_permInv hf]
  exact (isInverse_permInv f hf).2

/-- Right-inverse composition identity for `permTotalInv M f` when `f ∈ permSet M`. -/
theorem self_comp_permTotalInv {M : Type*} {f : M → M} (hf : f ∈ permSet M) :
    f ∘ permTotalInv M f = id := by
  rw [permTotalInv_eq_permInv hf]
  exact (isInverse_permInv f hf).1

/-- The set `permSet M` of all bijections on `M` is a group under composition `(· ∘ ·)`,
identity `id`, and inverse `permTotalInv M`. -/
theorem isSubsetGroup_permSet (M : Type*) :
    IsSubsetGroup (permSet M) (fun f g : M → M ↦ f ∘ g) id (permTotalInv M) := by
  have heq : invSet (fun f g : M → M ↦ f ∘ g) id = permSet M :=
    Set.ext isInvertible_comp_iff_mem_permSet
  rw [permTotalInv_def, ← heq]
  exact isSubsetGroup_invSet (isTypeMonoid_comp M)

/-- Multiplicative equivalence between `↥(permSet M)` (with the `Group` instance from
`isSubsetGroup_permSet M`) and Mathlib's `Equiv.Perm M`. -/
noncomputable def permSetMulEquivPerm (M : Type*) :
    let _ : Group ↥(permSet M) := (isSubsetGroup_permSet M).toGroup
    ↥(permSet M) ≃* Equiv.Perm M :=
  let _ : Group ↥(permSet M) := (isSubsetGroup_permSet M).toGroup
  { toFun := fun f ↦
      ⟨f.1, permInv f.1 f.2, permInv_apply f.1 f.2, apply_permInv f.1 f.2⟩
    invFun := fun p ↦ ⟨p, p.bijective⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ Equiv.ext fun _ ↦ rfl
    map_mul' := fun _ _ ↦ Equiv.ext fun _ ↦ rfl }

lemma permSetMulEquivPerm_apply_coe (M : Type*) (f : ↥(permSet M)) :
    let _ : Group ↥(permSet M) := (isSubsetGroup_permSet M).toGroup
    ((permSetMulEquivPerm M f : Equiv.Perm M) : M → M) = f.1 := rfl

lemma permSetMulEquivPerm_symm_apply_coe (M : Type*) (p : Equiv.Perm M) :
    let _ : Group ↥(permSet M) := (isSubsetGroup_permSet M).toGroup
    (((permSetMulEquivPerm M).symm p : ↥(permSet M)) : M → M) = p := rfl

/-! ### Basic properties of groups -/

section BasicProperties

variable {S : Type*} {G : Set S} {mul : S → S → S} {e : S} {inv : S → S}

/-- Identity membership projection from `Papers.arxiv_2102_09125.IsSubsetGroup`. -/
lemma IsSubsetGroup.one_mem (u : IsSubsetGroup G mul e inv) : e ∈ G := u.1.2.1

/-- Restricted associativity projection from `Papers.arxiv_2102_09125.IsSubsetGroup`. -/
lemma IsSubsetGroup.assoc_on (u : IsSubsetGroup G mul e inv) : AssocOn G mul := u.1.1.2

/-- Elementwise associativity on `G` from `Papers.arxiv_2102_09125.IsSubsetGroup`. -/
lemma IsSubsetGroup.mul_assoc_on (u : IsSubsetGroup G mul e inv) {x y z : S}
    (hx : x ∈ G) (hy : y ∈ G) (hz : z ∈ G) :
    mul (mul x y) z = mul x (mul y z) := u.1.1.2 x hx y hy z hz

/-- Closure under `inv` projection from `Papers.arxiv_2102_09125.IsSubsetGroup`. -/
lemma IsSubsetGroup.inv_mem (u : IsSubsetGroup G mul e inv) {x : S} (hx : x ∈ G) :
    inv x ∈ G := u.2.1 x hx

/-- Right identity equation on `G` from `Papers.arxiv_2102_09125.IsSubsetGroup`. -/
lemma IsSubsetGroup.mul_one_on (u : IsSubsetGroup G mul e inv) {x : S} (hx : x ∈ G) :
    mul x e = x := (u.1.2.2 x hx).1

/-- Left identity equation on `G` from `Papers.arxiv_2102_09125.IsSubsetGroup`. -/
lemma IsSubsetGroup.one_mul_on (u : IsSubsetGroup G mul e inv) {x : S} (hx : x ∈ G) :
    mul e x = x := (u.1.2.2 x hx).2

/-- Two-sided inverse property on `G` from `Papers.arxiv_2102_09125.IsSubsetGroup`. -/
lemma IsSubsetGroup.inverse0_on (u : IsSubsetGroup G mul e inv) {x : S} (hx : x ∈ G) :
    IsInverse0 mul e x (inv x) := u.2.2 x hx

/-- Right inverse equation on `G` from `Papers.arxiv_2102_09125.IsSubsetGroup`. -/
lemma IsSubsetGroup.mul_inv_on (u : IsSubsetGroup G mul e inv) {x : S} (hx : x ∈ G) :
    mul x (inv x) = e := (u.2.2 x hx).1

/-- Left inverse equation on `G` from `Papers.arxiv_2102_09125.IsSubsetGroup`. -/
lemma IsSubsetGroup.inv_mul_on (u : IsSubsetGroup G mul e inv) {x : S} (hx : x ∈ G) :
    mul (inv x) x = e := (u.2.2 x hx).2

/-- Closure under `mul` projection from `Papers.arxiv_2102_09125.IsSubsetGroup`. -/
lemma IsSubsetGroup.mul_mem (u : IsSubsetGroup G mul e inv) {x y : S}
    (hx : x ∈ G) (hy : y ∈ G) : mul x y ∈ G := u.1.1.1 x hx y hy

/-- Underlying `IsSubsetGroup` projection from `Papers.arxiv_2102_09125.IsSubsetAbelianGroup`. -/
lemma IsSubsetAbelianGroup.toIsSubsetGroup (u : IsSubsetAbelianGroup G mul e inv) :
    IsSubsetGroup G mul e inv := u.1

/-- Restricted commutativity projection from `Papers.arxiv_2102_09125.IsSubsetAbelianGroup`. -/
lemma IsSubsetAbelianGroup.commut_on (u : IsSubsetAbelianGroup G mul e inv) :
    CommutOn G mul := u.2

/-- Elementwise commutativity on `G` from `Papers.arxiv_2102_09125.IsSubsetAbelianGroup`. -/
lemma IsSubsetAbelianGroup.mul_comm_on (u : IsSubsetAbelianGroup G mul e inv) {x y : S}
    (hx : x ∈ G) (hy : y ∈ G) : mul x y = mul y x := u.2 x hx y hy

/-- Left cancellation / solving `mul x y = z` for `y = mul (inv x) z` in a subset group. -/
theorem IsSubsetGroup.eq_inv_mul_of_mul_eq (u : IsSubsetGroup G mul e inv) {x y z : S}
    (hx : x ∈ G) (hy : y ∈ G) (h : mul x y = z) :
    y = mul (inv x) z := by
  calc
    y = mul e y := (u.one_mul_on hy).symm
    _ = mul (mul (inv x) x) y := by rw [u.inv_mul_on hx]
    _ = mul (inv x) (mul x y) := u.mul_assoc_on (u.inv_mem hx) hx hy
    _ = mul (inv x) z := by rw [h]

/-- Right cancellation / solving `mul y x = z` for `y = mul z (inv x)` in a subset group. -/
theorem IsSubsetGroup.eq_mul_inv_of_mul_eq (u : IsSubsetGroup G mul e inv) {x y z : S}
    (hx : x ∈ G) (hy : y ∈ G) (h : mul y x = z) :
    y = mul z (inv x) := by
  calc
    y = mul y e := (u.mul_one_on hy).symm
    _ = mul y (mul x (inv x)) := by rw [u.mul_inv_on hx]
    _ = mul (mul y x) (inv x) := (u.mul_assoc_on hy hx (u.inv_mem hx)).symm
    _ = mul z (inv x) := by rw [h]

/-- Uniqueness of right inverse: if `x, y ∈ G` and `mul x y = e`, then `y = inv x`. -/
theorem IsSubsetGroup.eq_inv_of_mul_eq_one_right (u : IsSubsetGroup G mul e inv) {x y : S}
    (hx : x ∈ G) (hy : y ∈ G) (h : mul x y = e) :
    y = inv x :=
  (u.eq_inv_mul_of_mul_eq hx hy h).trans (u.mul_one_on (u.inv_mem hx))

/-- Uniqueness of left inverse: if `x, y ∈ G` and `mul y x = e`, then `y = inv x`. -/
theorem IsSubsetGroup.eq_inv_of_mul_eq_one_left (u : IsSubsetGroup G mul e inv) {x y : S}
    (hx : x ∈ G) (hy : y ∈ G) (h : mul y x = e) :
    y = inv x :=
  (u.eq_mul_inv_of_mul_eq hx hy h).trans (u.one_mul_on (u.inv_mem hx))

/-- Inverse of a product in a subset group: `inv (mul x y) = mul (inv y) (inv x)` for
`x, y ∈ G`. -/
theorem IsSubsetGroup.mul_inv_rev_on (u : IsSubsetGroup G mul e inv) {x y : S}
    (hx : x ∈ G) (hy : y ∈ G) :
    inv (mul x y) = mul (inv y) (inv x) := by
  have hxy : mul x y ∈ G := u.mul_mem hx hy
  have hiyx : mul (inv y) (inv x) ∈ G := u.mul_mem (u.inv_mem hy) (u.inv_mem hx)
  have hprod : mul (mul (inv y) (inv x)) (mul x y) = e := by
    calc
      mul (mul (inv y) (inv x)) (mul x y)
          = mul (inv y) (mul (inv x) (mul x y)) :=
            u.mul_assoc_on (u.inv_mem hy) (u.inv_mem hx) hxy
      _ = mul (inv y) (mul (mul (inv x) x) y) := by
            rw [u.mul_assoc_on (u.inv_mem hx) hx hy]
      _ = mul (inv y) (mul e y) := by rw [u.inv_mul_on hx]
      _ = mul (inv y) y := by rw [u.one_mul_on hy]
      _ = e := u.inv_mul_on hy
  exact (u.eq_inv_of_mul_eq_one_left hxy hiyx hprod).symm

/-- Involution of inversion in a subset group: `inv (inv x) = x` for `x ∈ G`. -/
theorem IsSubsetGroup.inv_inv_on (u : IsSubsetGroup G mul e inv) {x : S} (hx : x ∈ G) :
    inv (inv x) = x :=
  (u.eq_inv_of_mul_eq_one_right (u.inv_mem hx) hx (u.inv_mul_on hx)).symm

/-- Only the identity is idempotent in a subset group: if `x ∈ G` and `mul x x = x`, then
`x = e`. -/
theorem IsSubsetGroup.eq_one_of_mul_self_on (u : IsSubsetGroup G mul e inv) {x : S}
    (hx : x ∈ G) (h : mul x x = x) :
    x = e :=
  (u.eq_inv_mul_of_mul_eq hx hx h).trans (u.inv_mul_on hx)

/-- The inverse of the identity in a subset group is the identity: `inv e = e`. -/
theorem IsSubsetGroup.inv_one_on (u : IsSubsetGroup G mul e inv) :
    inv e = e :=
  (u.eq_inv_of_mul_eq_one_right u.one_mem u.one_mem (u.mul_one_on u.one_mem)).symm

end BasicProperties

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness for Section 3 on the non-abelian symmetric group of `Fin 3`:
1. `permSet (Fin 3)` is an `IsSubsetGroup` under composition `(· ∘ ·)`, `id`, and
   `permTotalInv (Fin 3)`, and is connected to `Equiv.Perm (Fin 3)` via `permSetMulEquivPerm`.
2. `permSet (Fin 3)` is not abelian (`¬ IsSubsetAbelianGroup`), witnessed by two non-commuting
   transpositions `swap 0 1` and `swap 1 2` whose products disagree both in `permSet (Fin 3)` and
   in `Equiv.Perm (Fin 3)`.
3. The ambient function space `Fin 3 → Fin 3` cannot form an `IsTypeGroup` under `(· ∘ ·)` and
   `id`, demonstrating that `IsSubsetGroup` strictly generalizes `IsTypeGroup`. -/
theorem section3_nonvacuity_witness :
    let G := permSet (Fin 3)
    let mul : (Fin 3 → Fin 3) → (Fin 3 → Fin 3) → (Fin 3 → Fin 3) := fun f g ↦ f ∘ g
    let inv := permTotalInv (Fin 3)
    let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
    let τ : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2
    let _ : Group ↥G := (isSubsetGroup_permSet (Fin 3)).toGroup
    IsSubsetGroup G mul id inv ∧
      ¬ IsSubsetAbelianGroup G mul id inv ∧
      (¬ ∃ inv' : (Fin 3 → Fin 3) → (Fin 3 → Fin 3), IsTypeGroup mul id inv') ∧
      (⇑σ ∈ G ∧ ⇑τ ∈ G ∧ mul (⇑σ) (⇑τ) ≠ mul (⇑τ) (⇑σ)) ∧
      σ * τ ≠ τ * σ ∧
      (permSetMulEquivPerm (Fin 3)).symm σ * (permSetMulEquivPerm (Fin 3)).symm τ ≠
        (permSetMulEquivPerm (Fin 3)).symm τ * (permSetMulEquivPerm (Fin 3)).symm σ := by
  intro G mul inv σ τ
  let _ : Group ↥G := (isSubsetGroup_permSet (Fin 3)).toGroup
  have hgrp : IsSubsetGroup G mul id inv := isSubsetGroup_permSet (Fin 3)
  have hσ : (⇑σ : Fin 3 → Fin 3) ∈ G := σ.bijective
  have hτ : (⇑τ : Fin 3 → Fin 3) ∈ G := τ.bijective
  have hneq_fun : mul (⇑σ) (⇑τ) ≠ mul (⇑τ) (⇑σ) := by
    intro h
    have h0 : σ (τ 0) = τ (σ 0) := congrFun h (0 : Fin 3)
    exact absurd h0 (by decide)
  have hnot_ab : ¬ IsSubsetAbelianGroup G mul id inv := by
    intro hab
    exact hneq_fun (hab.mul_comm_on hσ hτ)
  have hnot_type_grp : ¬ ∃ inv' : (Fin 3 → Fin 3) → (Fin 3 → Fin 3), IsTypeGroup mul id inv' := by
    rintro ⟨inv', htg⟩
    let c : Fin 3 → Fin 3 := fun _ ↦ 0
    have hc_inv : IsInvertible mul id c := ⟨inv' c, htg.2 c⟩
    have hc_mem : c ∈ G := (isInvertible_comp_iff_mem_permSet c).mp hc_inv
    have h01 : (0 : Fin 3) = (1 : Fin 3) := hc_mem.1 (rfl : c 0 = c 1)
    exact absurd h01 (by decide)
  have hneq_perm : σ * τ ≠ τ * σ := by
    intro h
    exact hneq_fun (congrArg Equiv.toFun h)
  have hneq_sub :
      (permSetMulEquivPerm (Fin 3)).symm σ * (permSetMulEquivPerm (Fin 3)).symm τ ≠
        (permSetMulEquivPerm (Fin 3)).symm τ * (permSetMulEquivPerm (Fin 3)).symm σ := by
    intro h
    exact hneq_perm ((permSetMulEquivPerm (Fin 3)).symm.injective h)
  exact ⟨hgrp, hnot_ab, hnot_type_grp, ⟨hσ, hτ, hneq_fun⟩, hneq_perm, hneq_sub⟩

end Papers.arxiv_2102_09125
