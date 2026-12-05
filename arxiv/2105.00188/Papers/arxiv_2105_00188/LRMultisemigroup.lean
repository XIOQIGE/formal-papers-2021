module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uli Fahrenberg, Christian Johnsen, Georg
   Struth, Krzysztof Ziemiański, "lr-Multisemigroups and Modal Convolution Algebras",
   arXiv:2105.00188 (v1), https://arxiv.org/abs/2105.00188. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00188.Defs

/-!
# $\ell r$-Multisemigroups, Multimonoids, and Modal Semigroups

Units and morphisms in unital multimagmas and multimonoids, opposition duality (`LROp`), laws of
$\ell r$-multimagmas and $\ell r$-multisemigroups, equivalence between multimonoids and
$\ell r$-multisemigroups, and Schweizer–Sklar function systems and modal semigroups.

## Main declarations

- `units_mcomp_self`, `defined_iff_eq_of_mem_units`, `units_eq_setOf_isLeftUnit`,
  `existsUnique_leftUnit`, `existsUnique_rightUnit`, `isMultimagmaHom_iff_mem`,
  `IsUnitalMultimagmaHom`, `IsBoundedUnitalMultimagmaHom`, `LROp`.
- `leftMap_rightMap`, `rightMap_leftMap`, `leftMap_idem`, `rightMap_idem`,
  `rightMap_mcomp_leftMap_comm`, `leftImage_mcomp_leftMap`, `weak_twisted_left`,
  `LRMultimagma.toUnitalMultimagma`, `weak_locality_left`, `cond_locality_left`, `locality_left`,
  `twisted_left`, `isLocalMultimagma_iff_isLRLocal`, `isLRLocal_iff_image_subset`.
- `Multimonoid.toLRMultisemigroup`, `LRMultisemigroup.toMultimonoid`,
  `multimonoidEquivLRMultisemigroup`, `SchweizerSklarPreSystem`, `FunctionSystem`,
  `DomainSemigroup`, `ModalSemigroup`, `modalSemigroupEquivClosedPreSystem`,
  `exists_schweizerSklarPreSystem_not_export`.

## Source correspondence

`chantale.tex` (`arXiv:2105.00188v1`): Section 2 (460–553), Section 3
(`\ref{P:lr-magma-props}`–`\ref{P:lr-semigroup-rel-monoid}`, 677–867), Appendix A.1 (3155–3197).

## Formalization Notes

- Line 534: `e ⊙ e = {e}` requires `e ∈ E` in `UnitalMultimagma` (`units_mcomp_self`).
- Lines 3194–3196: `SchweizerSklarPreSystem` without `(3c)` need not satisfy `(D3)`
  (`exists_schweizerSklarPreSystem_not_export`); repaired in `modalSemigroupEquivClosedPreSystem`.
-/

public section

namespace Papers.arxiv_2105_00188

open Multimagma (mcomp)
open UnitalMultimagma (units)
open LRMultimagma (leftMap rightMap)

universe u v

/-! ### 1. Units and Morphisms in Multimagmas and Multimonoids -/

section UnitalMultimagmaTheory
variable {X : Type u} [UnitalMultimagma X]
private lemma eq_units_l {e x y : X} (he : e ∈ units) (h : x ∈ mcomp e y) : x = y :=
  Set.mem_singleton_iff.mp (UnitalMultimagma.units_mcompLeft y ▸ mem_mcompRight_iff.mpr ⟨e, he, h⟩)
private lemma eq_units_r {e x y : X} (he : e ∈ units) (h : x ∈ mcomp y e) : x = y :=
  Set.mem_singleton_iff.mp (UnitalMultimagma.mcompLeft_units y ▸ mem_mcompLeft_iff.mpr ⟨e, he, h⟩)
private lemma mcomp_singleton_l {e x : X} (he : e ∈ units) (h : x ∈ mcomp e x) : mcomp e x = {x} :=
  Set.Subset.antisymm (fun _ hw ↦ Set.mem_singleton_iff.mpr (eq_units_l he hw))
    (Set.singleton_subset_iff.mpr h)
private lemma mcomp_singleton_r {e x : X} (he : e ∈ units) (h : x ∈ mcomp x e) : mcomp x e = {x} :=
  Set.Subset.antisymm (fun _ hw ↦ Set.mem_singleton_iff.mpr (eq_units_r he hw))
    (Set.singleton_subset_iff.mpr h)
/-- Every unit `e ∈ E` in a unital multimagma satisfies `e ⊙ e = {e}`. -/
theorem units_mcomp_self {e : X} (he : e ∈ units) : mcomp e e = {e} := by
  rcases mem_mcompLeft_iff.mp ((UnitalMultimagma.mcompLeft_units e).symm ▸ Set.mem_singleton e)
    with ⟨e', _, hee'⟩
  obtain rfl : e = e' := eq_units_l he hee'; exact mcomp_singleton_l he hee'
/-- Every unit `e ∈ E` in a unital multimagma satisfies `Defined e e`. -/
theorem defined_self_of_mem_units {e : X} (he : e ∈ units) : Defined e e := by
  rw [defined_iff, units_mcomp_self he]; exact Set.singleton_nonempty e
/-- Every `e ∈ UnitalMultimagma.units` is a left unit. -/
theorem isLeftUnit_of_mem_units {e : X} (he : e ∈ units) : IsLeftUnit e := by
  exact isLeftUnit_iff.mpr ⟨⟨e, units_mcomp_self he ▸ Set.mem_singleton e⟩,
    fun _ _ h ↦ eq_units_l he h⟩
/-- Every `e ∈ UnitalMultimagma.units` is a right unit. -/
theorem isRightUnit_of_mem_units {e : X} (he : e ∈ units) : IsRightUnit e := by
  exact isRightUnit_iff.mpr ⟨⟨e, units_mcomp_self he ▸ Set.mem_singleton e⟩,
    fun _ _ h ↦ eq_units_r he h⟩
/-- Every `e ∈ UnitalMultimagma.units` is a two-sided unit. -/
theorem isTwoSidedUnit_of_mem_units {e : X} (he : e ∈ units) : IsTwoSidedUnit e := by
  exact isTwoSidedUnit_iff.mpr ⟨isLeftUnit_of_mem_units he, isRightUnit_of_mem_units he⟩
/-- Orthogonality of units: for `e, e' ∈ E`, `Defined e e' ↔ e = e'`. -/
theorem defined_iff_eq_of_mem_units {e e' : X} (he : e ∈ units) (he' : e' ∈ units) :
    Defined e e' ↔ e = e' := by
  rw [defined_iff]
  exact ⟨fun ⟨_, hz⟩ ↦ (eq_units_r he' hz).symm.trans (eq_units_l he hz),
    fun h ↦ h ▸ defined_iff.mp (defined_self_of_mem_units he)⟩
/-- In a unital multimagma (and multimonoid), `E` equals the set of left units. -/
theorem units_eq_setOf_isLeftUnit : units (X := X) = {e : X | IsLeftUnit e} := by
  ext e; refine ⟨isLeftUnit_of_mem_units, fun he ↦ ?_⟩
  rcases mem_mcompLeft_iff.mp ((UnitalMultimagma.mcompLeft_units e).symm ▸ Set.mem_singleton e)
    with ⟨e', he', hee'⟩; exact ((isLeftUnit_iff.mp he).2 hee') ▸ he'
/-- In a unital multimagma (and multimonoid), `E` equals the set of right units. -/
theorem units_eq_setOf_isRightUnit : units (X := X) = {e : X | IsRightUnit e} := by
  ext e; refine ⟨isRightUnit_of_mem_units, fun he ↦ ?_⟩
  rcases mem_mcompRight_iff.mp ((UnitalMultimagma.units_mcompLeft e).symm ▸ Set.mem_singleton e)
    with ⟨e', he', hee'⟩; exact ((isRightUnit_iff.mp he).2 hee') ▸ he'
/-- In a unital multimagma (and multimonoid), `E` equals the set of two-sided units. -/
theorem units_eq_setOf_isTwoSidedUnit : units (X := X) = {e : X | IsTwoSidedUnit e} := by
  ext e; exact ⟨isTwoSidedUnit_of_mem_units,
    fun h ↦ units_eq_setOf_isLeftUnit (X := X) ▸ (isTwoSidedUnit_iff.mp h).1⟩
end UnitalMultimagmaTheory

section MultimonoidUnits
variable {X : Type u} [Multimonoid X]
/-- Every element `x` of a multimonoid admits a unique `e ∈ E` with `x ∈ e ⊙ x`. -/
theorem existsUnique_leftUnit (x : X) : ∃! e : X, e ∈ units ∧ x ∈ mcomp e x := by
  rcases mem_mcompRight_iff.mp ((UnitalMultimagma.units_mcompLeft x).symm ▸ Set.mem_singleton x)
    with ⟨e, he, hxe⟩
  refine ⟨e, ⟨he, hxe⟩, fun e' ⟨he', hxe'⟩ ↦ ?_⟩
  have ha : x ∈ mcompLeft e' (mcomp e x) := mem_mcompLeft_iff.mpr ⟨x, hxe, hxe'⟩
  rw [mcompLeft_def, ← Multisemigroup.mcomp_assoc, ← mcompRight_def, mem_mcompRight_iff] at ha
  rcases ha with ⟨u, hu, _⟩; exact (defined_iff_eq_of_mem_units he' he).mp (defined_iff.mpr ⟨u, hu⟩)
/-- Singleton form of `existsUnique_leftUnit`: `∃! e ∈ E, e ⊙ x = {x}`. -/
theorem existsUnique_leftUnit_eq_singleton (x : X) : ∃! e : X, e ∈ units ∧ mcomp e x = {x} := by
  rcases existsUnique_leftUnit x with ⟨e, ⟨he, hxe⟩, huniq⟩
  exact ⟨e, ⟨he, mcomp_singleton_l he hxe⟩,
    fun e' ⟨he', hs⟩ ↦ huniq e' ⟨he', hs ▸ Set.mem_singleton x⟩⟩
/-- Every element `x` of a multimonoid admits a unique `e ∈ E` with `x ∈ x ⊙ e`. -/
theorem existsUnique_rightUnit (x : X) : ∃! e : X, e ∈ units ∧ x ∈ mcomp x e := by
  rcases mem_mcompLeft_iff.mp ((UnitalMultimagma.mcompLeft_units x).symm ▸ Set.mem_singleton x)
    with ⟨e, he, hxe⟩
  refine ⟨e, ⟨he, hxe⟩, fun e' ⟨he', hxe'⟩ ↦ ?_⟩
  have ha : x ∈ mcompRight (mcomp x e) e' := mem_mcompRight_iff.mpr ⟨x, hxe, hxe'⟩
  rw [mcompRight_def, Multisemigroup.mcomp_assoc x e e', ← mcompLeft_def, mem_mcompLeft_iff] at ha
  rcases ha with ⟨u, hu, _⟩
  exact ((defined_iff_eq_of_mem_units he he').mp (defined_iff.mpr ⟨u, hu⟩)).symm
/-- Singleton form of `existsUnique_rightUnit`: `∃! e ∈ E, x ⊙ e = {x}`. -/
theorem existsUnique_rightUnit_eq_singleton (x : X) : ∃! e : X, e ∈ units ∧ mcomp x e = {x} := by
  rcases existsUnique_rightUnit x with ⟨e, ⟨he, hxe⟩, huniq⟩
  exact ⟨e, ⟨he, mcomp_singleton_r he hxe⟩,
    fun e' ⟨he', hs⟩ ↦ huniq e' ⟨he', hs ▸ Set.mem_singleton x⟩⟩
end MultimonoidUnits

/-- Elementwise characterization of multimagma morphisms: `x ∈ y ⊙ z → f(x) ∈ f(y) ⊙ f(z)`. -/
theorem isMultimagmaHom_iff_mem {X : Type u} {Y : Type v} [Multimagma X] [Multimagma Y]
    {f : X → Y} : IsMultimagmaHom f ↔ ∀ x y z : X, x ∈ mcomp y z → f x ∈ mcomp (f y) (f z) := by
  rw [isMultimagmaHom_iff]; refine ⟨fun hf x y z hx ↦ hf y z (Set.mem_image_of_mem f hx), ?_⟩
  rintro hf y z _ ⟨x, hx, rfl⟩; exact hf x y z hx
section UnitalMorphisms
variable {X : Type u} {Y : Type v} [UnitalMultimagma X] [UnitalMultimagma Y]
/-- Morphism of unital multimagmas: a multimagma morphism preserving units (`f '' E_X ⊆ E_Y`). -/
def IsUnitalMultimagmaHom (f : X → Y) : Prop :=
  IsMultimagmaHom f ∧ ∀ ⦃e : X⦄, e ∈ units → f e ∈ units
lemma isUnitalMultimagmaHom_def (f : X → Y) :
    IsUnitalMultimagmaHom f = (IsMultimagmaHom f ∧ ∀ ⦃e : X⦄, e ∈ units → f e ∈ units) := by rfl
@[simp] lemma isUnitalMultimagmaHom_iff {f : X → Y} :
    IsUnitalMultimagmaHom f ↔ IsMultimagmaHom f ∧ ∀ ⦃e : X⦄, e ∈ units → f e ∈ units := by rfl
/-- Bounded morphism of unital multimagmas preserving and reflecting units (`f '' E_X = E_Y`). -/
def IsBoundedUnitalMultimagmaHom (f : X → Y) : Prop :=
  IsBoundedMultimagmaHom f ∧ (∀ ⦃e : X⦄, e ∈ units → f e ∈ units) ∧
    ∀ ⦃e : Y⦄, e ∈ units → ∃ e' ∈ units, f e' = e
lemma isBoundedUnitalMultimagmaHom_def (f : X → Y) :
    IsBoundedUnitalMultimagmaHom f = (IsBoundedMultimagmaHom f ∧
      (∀ ⦃e : X⦄, e ∈ units → f e ∈ units) ∧ ∀ ⦃e : Y⦄, e ∈ units → ∃ e' ∈ units, f e' = e) := by
  rfl
@[simp] lemma isBoundedUnitalMultimagmaHom_iff {f : X → Y} :
    IsBoundedUnitalMultimagmaHom f ↔ IsBoundedMultimagmaHom f ∧
      (∀ ⦃e : X⦄, e ∈ units → f e ∈ units) ∧ ∀ ⦃e : Y⦄, e ∈ units → ∃ e' ∈ units, f e' = e := by
  rfl
/-- Bounded unital multimagma morphisms are characterized by `f '' E_X = E_Y`. -/
theorem isBoundedUnitalMultimagmaHom_iff_image_units {f : X → Y} :
    IsBoundedUnitalMultimagmaHom f ↔ IsBoundedMultimagmaHom f ∧ f '' units = units := by
  rw [isBoundedUnitalMultimagmaHom_iff]
  refine ⟨fun ⟨hb, hp, hr⟩ ↦ ⟨hb, Set.Subset.antisymm (by rintro _ ⟨e, he, rfl⟩; exact hp he) hr⟩,
    fun ⟨hb, hi⟩ ↦ ⟨hb, fun e he ↦ hi ▸ ⟨e, he, rfl⟩, fun e he ↦ by rwa [← hi] at he⟩⟩
/-- Unit reflection along `range f` for any unital multimagma morphism. -/
theorem IsUnitalMultimagmaHom.exists_unit_eq_of_apply_mem_units {f : X → Y}
    (hf : IsUnitalMultimagmaHom f) {x : X} (hfx : f x ∈ units) : ∃ e' ∈ units, f e' = f x := by
  rcases isUnitalMultimagmaHom_iff.mp hf with ⟨hm, hpres⟩
  rcases mem_mcompRight_iff.mp ((UnitalMultimagma.units_mcompLeft x).symm ▸ Set.mem_singleton x)
    with ⟨e', he', hxe'⟩
  exact ⟨e', he', (defined_iff_eq_of_mem_units (hpres he') hfx).mp
    (defined_iff.mpr ⟨f x, isMultimagmaHom_iff_mem.mp hm x e' x hxe'⟩)⟩
end UnitalMorphisms

/-! ### 2. Opposition Duality (`LROp`) -/

/-- Opposition wrapper `(X, ⊙ᵒᵖ, r, ℓ)` swapping composition arguments and `leftMap`/`rightMap`. -/
structure LROp (X : Type u) : Type u where
  /-- Underlying element of `X`. -/ unop : X
/-- Wrap an element of `X` in `LROp X`. -/
def LROp.op {X : Type u} (x : X) : LROp X := ⟨x⟩
@[ext] lemma LROp.ext {X : Type u} {a b : LROp X} (h : a.unop = b.unop) : a = b := by
  cases a; cases b; cases h; rfl
@[simp] lemma LROp.unop_op {X : Type u} (x : X) : (LROp.op x).unop = x := by rfl
@[simp] lemma LROp.op_unop {X : Type u} (x : LROp X) : LROp.op x.unop = x := by rfl
/-- Opposite multimagma composition `x ⊙ᵒᵖ y = {z | z.unop ∈ y.unop ⊙ x.unop}`. -/
instance LROp.instMultimagma {X : Type u} [Multimagma X] : Multimagma (LROp X) where
  mcomp x y := {z : LROp X | z.unop ∈ mcomp y.unop x.unop}
@[simp] lemma LROp.mem_mcomp_iff {X : Type u} [Multimagma X] {x y z : LROp X} :
    z ∈ mcomp x y ↔ z.unop ∈ mcomp y.unop x.unop := by rfl
/-- Definedness in `LROp X` reverses the arguments. -/
theorem LROp.defined_iff {X : Type u} [Multimagma X] {x y : LROp X} :
    Defined x y ↔ Defined y.unop x.unop := by
  rw [Papers.arxiv_2105_00188.defined_iff, Papers.arxiv_2105_00188.defined_iff]
  exact ⟨fun ⟨z, hz⟩ ↦ ⟨z.unop, hz⟩, fun ⟨w, hw⟩ ↦ ⟨LROp.op w, hw⟩⟩
/-- Multisemigroups are closed under `LROp`. -/
instance LROp.instMultisemigroup {X : Type u} [Multisemigroup X] : Multisemigroup (LROp X) where
  mcomp_assoc a b c := Set.ext fun z ↦ by
    have ha := Multisemigroup.mcomp_assoc c.unop b.unop a.unop
    simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, LROp.mem_mcomp_iff]
    refine ⟨fun ⟨u, hu, hz⟩ ↦ ?_, fun ⟨v, hv, hz⟩ ↦ ?_⟩
    · rcases Hyperop.mem_hopRight_iff.mp (ha ▸ Hyperop.mem_hopLeft_iff.mpr ⟨u.unop, hu, hz⟩)
        with ⟨v, hv', hz'⟩; exact ⟨LROp.op v, hv', hz'⟩
    · rcases Hyperop.mem_hopLeft_iff.mp (ha ▸ Hyperop.mem_hopRight_iff.mpr ⟨v.unop, hv, hz⟩)
        with ⟨u, hu', hz'⟩; exact ⟨LROp.op u, hu', hz'⟩
/-- $\ell r$-multimagmas are closed under `LROp`, interchanging `leftMap` and `rightMap`. -/
instance LROp.instLRMultimagma {X : Type u} [LRMultimagma X] : LRMultimagma (LROp X) where
  leftMap x := LROp.op (rightMap x.unop); rightMap x := LROp.op (leftMap x.unop)
  defined_imp_right_eq_left _ _ h :=
    congrArg LROp.op (LRMultimagma.defined_imp_right_eq_left (LROp.defined_iff.mp h)).symm
  leftMap_mcomp_self x := by ext z; simp [LRMultimagma.self_mcomp_rightMap, LROp.ext_iff]
  self_mcomp_rightMap x := by ext z; simp [LRMultimagma.leftMap_mcomp_self, LROp.ext_iff]
/-- $\ell r$-multisemigroups are closed under `LROp`. -/
instance LROp.instLRMultisemigroup {X : Type u} [LRMultisemigroup X] : LRMultisemigroup (LROp X) :=
  {}
/-- $\ell r$-locality is self-dual under `LROp`. -/
theorem LROp.isLRLocal_iff {X : Type u} [LRMultimagma X] :
    IsLRLocal (LROp X) ↔ IsLRLocal X := by
  rw [Papers.arxiv_2105_00188.isLRLocal_iff, Papers.arxiv_2105_00188.isLRLocal_iff]
  exact ⟨fun h x y hxy ↦ LROp.defined_iff.mp (h (congrArg LROp.op hxy.symm)),
    fun h x y hxy ↦ LROp.defined_iff.mpr (h (congrArg LROp.unop hxy).symm)⟩
/-- Local $\ell r$-multisemigroups are closed under `LROp`. -/
instance LROp.instLocalLRMultisemigroup {X : Type u} [LocalLRMultisemigroup X] :
    LocalLRMultisemigroup (LROp X) :=
  { lr_local := LROp.isLRLocal_iff.mpr LocalLRMultisemigroup.lr_local }
/-- Partiality is self-dual under `LROp`. -/
theorem LROp.isPartialOp_iff {X : Type u} [Multimagma X] :
    IsPartialOp (LROp X) ↔ IsPartialOp X := by
  rw [Papers.arxiv_2105_00188.isPartialOp_iff, Papers.arxiv_2105_00188.isPartialOp_iff]
  exact ⟨fun h x y _ ha _ hb ↦ congrArg LROp.unop (h (LROp.op y) (LROp.op x) ha hb),
    fun h x y _ ha _ hb ↦ LROp.ext (h y.unop x.unop ha hb)⟩
/-- Totality (single-valuedness) is self-dual under `LROp`. -/
theorem LROp.isTotalSingleOp_iff {X : Type u} [Multimagma X] :
    IsTotalSingleOp (LROp X) ↔ IsTotalSingleOp X := by
  rw [Papers.arxiv_2105_00188.isTotalSingleOp_iff, Papers.arxiv_2105_00188.isTotalSingleOp_iff]
  exact ⟨fun h x y ↦ let ⟨z, hz⟩ := h (LROp.op y) (LROp.op x)
    ⟨z.unop, Set.ext fun w ↦ by simpa [LROp.ext_iff] using Set.ext_iff.mp hz (LROp.op w)⟩,
    fun h x y ↦ let ⟨w, hw⟩ := h y.unop x.unop
      ⟨LROp.op w, Set.ext fun z ↦ by simpa [LROp.ext_iff] using Set.ext_iff.mp hw z.unop⟩⟩

/-! ### 3. Properties of $\ell r$-Multimagmas -/

section LRMultimagmaProps
variable {X : Type u} [LRMultimagma X]
private lemma defined_leftMap_self (x : X) : Defined (leftMap x) x := by
  rw [defined_iff, LRMultimagma.leftMap_mcomp_self]; exact Set.singleton_nonempty x
private lemma defined_self_rightMap (x : X) : Defined x (rightMap x) := by
  rw [defined_iff, LRMultimagma.self_mcomp_rightMap]; exact Set.singleton_nonempty x
private lemma mcomp_eq_empty_of_ne {x y : X} (h : rightMap x ≠ leftMap y) : mcomp x y = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦
    h (LRMultimagma.defined_imp_right_eq_left (defined_iff.mpr ⟨z, hz⟩))
/-- Compatibility law `ℓ(r(x)) = r(x)`. -/
@[simp] theorem leftMap_rightMap (x : X) : leftMap (rightMap x) = rightMap x := by
  exact (LRMultimagma.defined_imp_right_eq_left (defined_self_rightMap x)).symm
/-- Compatibility law `r(ℓ(x)) = ℓ(x)`. -/
@[simp] theorem rightMap_leftMap (x : X) : rightMap (leftMap x) = leftMap x := by
  exact LRMultimagma.defined_imp_right_eq_left (defined_leftMap_self x)
/-- Retraction law `ℓ(ℓ(x)) = ℓ(x)`. -/
@[simp] theorem leftMap_idem (x : X) : leftMap (leftMap x) = leftMap x := by
  rw [← rightMap_leftMap x, leftMap_rightMap, rightMap_leftMap]
/-- Retraction law `r(r(x)) = r(x)`. -/
@[simp] theorem rightMap_idem (x : X) : rightMap (rightMap x) = rightMap x := by
  rw [← leftMap_rightMap x, rightMap_leftMap, leftMap_rightMap]
/-- Idempotency law `ℓ(x) ⊙ ℓ(x) = {ℓ(x)}`. -/
@[simp] theorem leftMap_mcomp_leftMap_self (x : X) : mcomp (leftMap x) (leftMap x) = {leftMap x} :=
  by simpa using LRMultimagma.leftMap_mcomp_self (leftMap x)
/-- Idempotency law `r(x) ⊙ r(x) = {r(x)}`. -/
@[simp] theorem rightMap_mcomp_rightMap_self (x : X) :
    mcomp (rightMap x) (rightMap x) = {rightMap x} := by
  simpa using LRMultimagma.self_mcomp_rightMap (rightMap x)
/-- Definedness characterization `r(x) = ℓ(y) ↔ D_{r(x)ℓ(y)}`. -/
theorem rightMap_eq_leftMap_iff_defined (x y : X) :
    rightMap x = leftMap y ↔ Defined (rightMap x) (leftMap y) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa using LRMultimagma.defined_imp_right_eq_left h⟩
  rw [defined_iff, h, leftMap_mcomp_leftMap_self]; exact Set.singleton_nonempty _
/-- Definedness `D_{xy}` implies `D_{r(x)ℓ(y)}`. -/
theorem defined_imp_defined_rightMap_leftMap {x y : X} (h : Defined x y) :
    Defined (rightMap x) (leftMap y) := by
  exact (rightMap_eq_leftMap_iff_defined x y).mp (LRMultimagma.defined_imp_right_eq_left h)
/-- Orthogonality of source elements: `D_{ℓ(x)ℓ(y)} ↔ ℓ(x) = ℓ(y)`. -/
theorem defined_leftMap_leftMap_iff (x y : X) :
    Defined (leftMap x) (leftMap y) ↔ leftMap x = leftMap y := by
  simpa using (rightMap_eq_leftMap_iff_defined (leftMap x) y).symm
/-- Orthogonality of target elements: `D_{r(x)r(y)} ↔ r(x) = r(y)`. -/
theorem defined_rightMap_rightMap_iff (x y : X) :
    Defined (rightMap x) (rightMap y) ↔ rightMap x = rightMap y := by
  simpa using (rightMap_eq_leftMap_iff_defined x (rightMap y)).symm
/-- Commutativity law `r(x) ⊙ ℓ(y) = ℓ(y) ⊙ r(x)`. -/
theorem rightMap_mcomp_leftMap_comm (x y : X) :
    mcomp (rightMap x) (leftMap y) = mcomp (leftMap y) (rightMap x) := by
  if h : rightMap x = leftMap y then rw [h]
  else rw [mcomp_eq_empty_of_ne (by simpa using h),
    mcomp_eq_empty_of_ne (by simpa [eq_comm] using h)]
/-- Commutativity law `ℓ(x) ⊙ ℓ(y) = ℓ(y) ⊙ ℓ(x)`. -/
theorem leftMap_mcomp_leftMap_comm (x y : X) :
    mcomp (leftMap x) (leftMap y) = mcomp (leftMap y) (leftMap x) := by
  simpa only [rightMap_leftMap] using rightMap_mcomp_leftMap_comm (leftMap x) y
/-- Commutativity law `r(x) ⊙ r(y) = r(y) ⊙ r(x)`. -/
theorem rightMap_mcomp_rightMap_comm (x y : X) :
    mcomp (rightMap x) (rightMap y) = mcomp (rightMap y) (rightMap x) := by
  simpa only [leftMap_rightMap] using rightMap_mcomp_leftMap_comm x (rightMap y)
/-- Left export law `ℓ(ℓ(x) ⊙ y) = ℓ(x) ⊙ ℓ(y)`. -/
theorem leftImage_mcomp_leftMap (x y : X) :
    leftImage (mcomp (leftMap x) y) = mcomp (leftMap x) (leftMap y) := by
  if h : leftMap x = leftMap y then
    rw [h, LRMultimagma.leftMap_mcomp_self, leftMap_mcomp_leftMap_self, leftImage_def,
      Set.image_singleton]
  else rw [mcomp_eq_empty_of_ne (by simpa using h), mcomp_eq_empty_of_ne (by simpa using h),
    leftImage_def, Set.image_empty]
/-- Right export law `r(x ⊙ r(y)) = r(x) ⊙ r(y)`. -/
theorem rightImage_mcomp_rightMap (x y : X) :
    rightImage (mcomp x (rightMap y)) = mcomp (rightMap x) (rightMap y) := by
  if h : rightMap x = rightMap y then
    rw [← h, LRMultimagma.self_mcomp_rightMap, rightMap_mcomp_rightMap_self, rightImage_def,
      Set.image_singleton]
  else rw [mcomp_eq_empty_of_ne (by simpa using h), mcomp_eq_empty_of_ne (by simpa using h),
    rightImage_def, Set.image_empty]
/-- Weak left twisted law `ℓ(x ⊙ y) ⊙ x ⊆ x ⊙ ℓ(y)`. -/
theorem weak_twisted_left (x y : X) :
    mcompRight (leftImage (mcomp x y)) x ⊆ mcomp x (leftMap y) := by
  intro w hw; rcases mem_mcompRight_iff.mp hw with ⟨u, hu, hwu⟩
  rcases mem_leftImage_iff.mp hu with ⟨z, hz, rfl⟩
  have hzx : leftMap z = leftMap x := by
    simpa using LRMultimagma.defined_imp_right_eq_left (defined_iff.mpr ⟨w, hwu⟩)
  rw [hzx, LRMultimagma.leftMap_mcomp_self] at hwu
  rw [Set.mem_singleton_iff.mp hwu, ← LRMultimagma.defined_imp_right_eq_left
    (defined_iff.mpr ⟨z, hz⟩), LRMultimagma.self_mcomp_rightMap]; exact Set.mem_singleton x
/-- Weak right twisted law `x ⊙ r(y ⊙ x) ⊆ r(y) ⊙ x`. -/
theorem weak_twisted_right (x y : X) :
    mcompLeft x (rightImage (mcomp y x)) ⊆ mcomp (rightMap y) x := by
  intro w hw; rcases mem_mcompLeft_iff.mp hw with ⟨u, hu, hwu⟩
  rcases mem_rightImage_iff.mp hu with ⟨z, hz, rfl⟩
  have hxz : rightMap x = rightMap z := by
    simpa using LRMultimagma.defined_imp_right_eq_left (defined_iff.mpr ⟨w, hwu⟩)
  rw [← hxz, LRMultimagma.self_mcomp_rightMap] at hwu
  rw [Set.mem_singleton_iff.mp hwu, LRMultimagma.defined_imp_right_eq_left
    (defined_iff.mpr ⟨z, hz⟩), LRMultimagma.leftMap_mcomp_self]; exact Set.mem_singleton x
/-- Fixed points of `leftMap` and `rightMap` coincide: `ℓ(x) = x ↔ r(x) = x`. -/
theorem leftMap_eq_self_iff_rightMap_eq_self {x : X} : leftMap x = x ↔ rightMap x = x := by
  exact ⟨fun h ↦ by rw [← h, rightMap_leftMap], fun h ↦ by rw [← h, leftMap_rightMap]⟩
/-- Equality of left and right unit sets `X_ℓ = X_r`. -/
theorem leftUnits_eq_rightUnits : leftUnits X = rightUnits X := by
  ext x; simp [leftMap_eq_self_iff_rightMap_eq_self]
/-- `X_ℓ` equals `Set.range leftMap`. -/
theorem leftUnits_eq_range_leftMap : leftUnits X = Set.range (leftMap (X := X)) := by
  ext x; simp only [mem_leftUnits_iff, Set.mem_range]
  exact ⟨fun h ↦ ⟨x, h⟩, fun ⟨y, hy⟩ ↦ hy ▸ leftMap_idem y⟩
/-- `X_r` equals `Set.range rightMap`. -/
theorem rightUnits_eq_range_rightMap : rightUnits X = Set.range (rightMap (X := X)) := by
  ext x; simp only [mem_rightUnits_iff, Set.mem_range]
  exact ⟨fun h ↦ ⟨x, h⟩, fun ⟨y, hy⟩ ↦ hy ▸ rightMap_idem y⟩
private lemma leftMap_mem_leftUnits (x : X) : leftMap x ∈ leftUnits X := by simp
private lemma rightMap_mem_rightUnits (x : X) : rightMap x ∈ rightUnits X := by simp
/-- Left unit action in an $\ell r$-multimagma: `y ∈ e ⊙ x ↔ e = ℓ(x) ∧ y = x`. -/
theorem mem_mcomp_of_mem_leftUnits {e x y : X} (he : e ∈ leftUnits X) :
    y ∈ mcomp e x ↔ e = leftMap x ∧ y = x := by
  have her := leftMap_eq_self_iff_rightMap_eq_self.mp (mem_leftUnits_iff.mp he)
  refine ⟨fun hy ↦ ?_, ?_⟩
  · have h_eq : e = leftMap x := by
      simpa [her] using LRMultimagma.defined_imp_right_eq_left (defined_iff.mpr ⟨y, hy⟩)
    rw [h_eq, LRMultimagma.leftMap_mcomp_self] at hy; exact ⟨h_eq, Set.mem_singleton_iff.mp hy⟩
  · rintro ⟨rfl, rfl⟩; rw [LRMultimagma.leftMap_mcomp_self]; exact Set.mem_singleton y
/-- Right unit action in an $\ell r$-multimagma: `y ∈ x ⊙ e ↔ e = r(x) ∧ y = x`. -/
theorem mem_mcomp_of_mem_rightUnits {e x y : X} (he : e ∈ rightUnits X) :
    y ∈ mcomp x e ↔ e = rightMap x ∧ y = x := by
  have hel := leftMap_eq_self_iff_rightMap_eq_self.mpr (mem_rightUnits_iff.mp he)
  refine ⟨fun hy ↦ ?_, ?_⟩
  · have h_eq : rightMap x = e := by
      simpa [hel] using LRMultimagma.defined_imp_right_eq_left (defined_iff.mpr ⟨y, hy⟩)
    rw [← h_eq, LRMultimagma.self_mcomp_rightMap] at hy
    exact ⟨h_eq.symm, Set.mem_singleton_iff.mp hy⟩
  · rintro ⟨rfl, rfl⟩; rw [LRMultimagma.self_mcomp_rightMap]; exact Set.mem_singleton y
/-- Inclusion `ℓ(x ⊙ ℓ(y)) ⊆ ℓ(x ⊙ y)` already implies `IsLRLocal X` in any $\ell r$-multimagma. -/
theorem isLRLocal_of_leftImage_subset
    (h : ∀ x y : X, leftImage (mcomp x (leftMap y)) ⊆ leftImage (mcomp x y)) : IsLRLocal X := by
  rw [isLRLocal_iff]; intro x y hxy
  rcases mem_leftImage_iff.mp (h x y (hxy ▸ (LRMultimagma.self_mcomp_rightMap x).symm ▸
    mem_leftImage_iff.mpr ⟨x, Set.mem_singleton x, rfl⟩)) with ⟨z, hz, _⟩
  exact defined_iff.mpr ⟨z, hz⟩
/-- Equational locality implies `IsLRLocal X` in any $\ell r$-multimagma. -/
theorem isLRLocal_of_equational_locality
    (hl : ∀ x y : X, leftImage (mcomp x y) = leftImage (mcomp x (leftMap y))) : IsLRLocal X := by
  exact isLRLocal_of_leftImage_subset fun x y ↦ (hl x y).symm.subset
end LRMultimagmaProps

/-- Every $\ell r$-multimagma forms a unital multimagma with unit set `E = X_ℓ = X_r`. -/
@[instance_reducible]
def LRMultimagma.toUnitalMultimagma (X : Type u) [LRMultimagma X] : UnitalMultimagma X where
  units := leftUnits X
  units_mcompLeft x := Set.ext fun y ↦ by
    simp only [mem_mcompRight_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, he, hy⟩ ↦ ((mem_mcomp_of_mem_leftUnits he).mp hy).2, fun hy ↦ hy ▸
      ⟨leftMap y, leftMap_mem_leftUnits y,
        (LRMultimagma.leftMap_mcomp_self y).symm ▸ Set.mem_singleton y⟩⟩
  mcompLeft_units x := Set.ext fun y ↦ by
    rw [leftUnits_eq_rightUnits]; simp only [mem_mcompLeft_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, he, hy⟩ ↦ ((mem_mcomp_of_mem_rightUnits he).mp hy).2, fun hy ↦ hy ▸
      ⟨rightMap y, rightMap_mem_rightUnits y,
        (LRMultimagma.self_mcomp_rightMap y).symm ▸ Set.mem_singleton y⟩⟩

/-- A multimagma morphism between $\ell r$-multimagmas is an $\ell r$-multimagma morphism iff it
maps `leftUnits X` into `leftUnits Y`. -/
theorem isLRMultimagmaHom_iff_mapsTo_leftUnits {X : Type u} {Y : Type v}
    [LRMultimagma X] [LRMultimagma Y] {f : X → Y} :
    IsLRMultimagmaHom f ↔ IsMultimagmaHom f ∧ ∀ ⦃e : X⦄, e ∈ leftUnits X → f e ∈ leftUnits Y := by
  rw [isLRMultimagmaHom_iff]
  refine ⟨fun ⟨hf, hl, _⟩ ↦ ⟨hf, fun e he ↦ ?_⟩, fun ⟨hf, hu⟩ ↦ ⟨hf, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [mem_leftUnits_iff] at he ⊢; rw [← hl e, he]
  · exact ((mem_mcomp_of_mem_leftUnits (hu (leftMap_mem_leftUnits x))).mp
      (isMultimagmaHom_iff_mem.mp hf x _ x
        ((LRMultimagma.leftMap_mcomp_self x).symm ▸ Set.mem_singleton x))).1
  · have hfr : f (rightMap x) ∈ rightUnits Y := (leftUnits_eq_rightUnits (X := Y)) ▸
      hu ((leftUnits_eq_rightUnits (X := X)).symm ▸ rightMap_mem_rightUnits x)
    exact ((mem_mcomp_of_mem_rightUnits hfr).mp (isMultimagmaHom_iff_mem.mp hf x x _
      ((LRMultimagma.self_mcomp_rightMap x).symm ▸ Set.mem_singleton x))).1

/-! ### 4. Properties of $\ell r$-Multisemigroups and Local $\ell r$-Multisemigroups -/

section LRMultisemigroupProps
variable {X : Type u} [LRMultisemigroup X]
lemma leftMap_eq_of_mem_mcomp {x y z : X} (hz : z ∈ mcomp x y) : leftMap z = leftMap x := by
  have hz' : z ∈ Hyperop.hopRight mcomp (mcomp (leftMap x) x) y := by
    rw [LRMultimagma.leftMap_mcomp_self, Hyperop.hopRight_singleton]; exact hz
  rw [Multisemigroup.mcomp_assoc, Hyperop.mem_hopLeft_iff] at hz'; rcases hz' with ⟨_, _, hzv⟩
  rcases (mem_mcomp_of_mem_leftUnits (leftMap_mem_leftUnits x)).mp hzv with ⟨hlx, rfl⟩
  exact hlx.symm
lemma rightMap_eq_of_mem_mcomp {x y z : X} (hz : z ∈ mcomp x y) : rightMap z = rightMap y := by
  exact congrArg LROp.unop
    (leftMap_eq_of_mem_mcomp (X := LROp X) (x := LROp.op y) (y := LROp.op x) (z := LROp.op z) hz)
/-- Singleton upper bound `ℓ(x ⊙ y) ⊆ {ℓ(x)}`. -/
theorem leftImage_mcomp_subset_singleton (x y : X) : leftImage (mcomp x y) ⊆ {leftMap x} := by
  intro u hu; rcases mem_leftImage_iff.mp hu with ⟨z, hz, rfl⟩
  exact Set.mem_singleton_iff.mpr (leftMap_eq_of_mem_mcomp hz)
/-- Singleton upper bound `r(x ⊙ y) ⊆ {r(y)}`. -/
theorem rightImage_mcomp_subset_singleton (x y : X) : rightImage (mcomp x y) ⊆ {rightMap y} := by
  intro u hu; rcases mem_rightImage_iff.mp hu with ⟨z, hz, rfl⟩
  exact Set.mem_singleton_iff.mpr (rightMap_eq_of_mem_mcomp hz)
/-- Conditional singleton law `D_{xy} → ℓ(x ⊙ y) = {ℓ(x)}`. -/
theorem leftImage_mcomp_eq_singleton {x y : X} (h : Defined x y) :
    leftImage (mcomp x y) = {leftMap x} := by
  rcases defined_iff.mp h with ⟨z, hz⟩
  exact Set.Subset.antisymm (leftImage_mcomp_subset_singleton x y)
    (Set.singleton_subset_iff.mpr (mem_leftImage_iff.mpr ⟨z, hz, leftMap_eq_of_mem_mcomp hz⟩))
/-- Conditional singleton law `D_{xy} → r(x ⊙ y) = {r(y)}`. -/
theorem rightImage_mcomp_eq_singleton {x y : X} (h : Defined x y) :
    rightImage (mcomp x y) = {rightMap y} := by
  rcases defined_iff.mp h with ⟨z, hz⟩
  exact Set.Subset.antisymm (rightImage_mcomp_subset_singleton x y)
    (Set.singleton_subset_iff.mpr (mem_rightImage_iff.mpr ⟨z, hz, rightMap_eq_of_mem_mcomp hz⟩))
/-- Weak left locality `ℓ(x ⊙ y) ⊆ ℓ(x ⊙ ℓ(y))`. -/
theorem weak_locality_left (x y : X) : leftImage (mcomp x y) ⊆ leftImage (mcomp x (leftMap y)) := by
  intro u hu; rcases mem_leftImage_iff.mp hu with ⟨z, hz, rfl⟩
  rw [← LRMultimagma.defined_imp_right_eq_left (defined_iff.mpr ⟨z, hz⟩),
    LRMultimagma.self_mcomp_rightMap, leftMap_eq_of_mem_mcomp hz]
  exact mem_leftImage_iff.mpr ⟨x, Set.mem_singleton x, rfl⟩
/-- Weak right locality `r(x ⊙ y) ⊆ r(r(x) ⊙ y)`. -/
theorem weak_locality_right (x y : X) :
    rightImage (mcomp x y) ⊆ rightImage (mcomp (rightMap x) y) := by
  intro u hu; rcases mem_rightImage_iff.mp hu with ⟨z, hz, rfl⟩
  rw [LRMultimagma.defined_imp_right_eq_left (defined_iff.mpr ⟨z, hz⟩),
    LRMultimagma.leftMap_mcomp_self, rightMap_eq_of_mem_mcomp hz]
  exact mem_rightImage_iff.mpr ⟨y, Set.mem_singleton y, rfl⟩
/-- Conditional left locality `D_{xy} → ℓ(x ⊙ y) = ℓ(x ⊙ ℓ(y))`. -/
theorem cond_locality_left {x y : X} (h : Defined x y) :
    leftImage (mcomp x y) = leftImage (mcomp x (leftMap y)) := by
  rw [leftImage_mcomp_eq_singleton h, ← LRMultimagma.defined_imp_right_eq_left h,
    LRMultimagma.self_mcomp_rightMap, leftImage_def, Set.image_singleton]
/-- Conditional right locality `D_{xy} → r(x ⊙ y) = r(r(x) ⊙ y)`. -/
theorem cond_locality_right {x y : X} (h : Defined x y) :
    rightImage (mcomp x y) = rightImage (mcomp (rightMap x) y) := by
  rw [rightImage_mcomp_eq_singleton h, LRMultimagma.defined_imp_right_eq_left h,
    LRMultimagma.leftMap_mcomp_self, rightImage_def, Set.image_singleton]
/-- Conditional left twisted law `D_{xy} → ℓ(x ⊙ y) ⊙ x = x ⊙ ℓ(y)`. -/
theorem cond_twisted_left {x y : X} (h : Defined x y) :
    mcompRight (leftImage (mcomp x y)) x = mcomp x (leftMap y) := by
  rw [leftImage_mcomp_eq_singleton h, mcompRight_singleton, LRMultimagma.leftMap_mcomp_self,
    ← LRMultimagma.defined_imp_right_eq_left h, LRMultimagma.self_mcomp_rightMap]
/-- Conditional right twisted law `D_{xy} → y ⊙ r(x ⊙ y) = r(x) ⊙ y`. -/
theorem cond_twisted_right {x y : X} (h : Defined x y) :
    mcompLeft y (rightImage (mcomp x y)) = mcomp (rightMap x) y := by
  rw [rightImage_mcomp_eq_singleton h, mcompLeft_singleton, LRMultimagma.self_mcomp_rightMap,
    LRMultimagma.defined_imp_right_eq_left h, LRMultimagma.leftMap_mcomp_self]
/-- Multimagma locality and $\ell r$-locality coincide in any $\ell r$-multisemigroup. -/
theorem isLocalMultimagma_iff_isLRLocal : IsLocalMultimagma X ↔ IsLRLocal X := by
  rw [isLocalMultimagma_iff, isLRLocal_iff]
  refine ⟨fun hloc x y hxy ↦ ?_, fun hlr _ _ _ _ hu hyz ↦
    hlr ((rightMap_eq_of_mem_mcomp hu).trans (LRMultimagma.defined_imp_right_eq_left hyz))⟩
  exact hloc (hxy ▸ (LRMultimagma.self_mcomp_rightMap x).symm ▸ Set.mem_singleton x)
    (defined_leftMap_self y)
end LRMultisemigroupProps

section LocalLRMultisemigroupProps
variable {X : Type u} [LocalLRMultisemigroup X]
private lemma lr_def {x y : X} (h : rightMap x = leftMap y) : Defined x y :=
  isLRLocal_iff.mp LocalLRMultisemigroup.lr_local h
/-- Equational left locality `ℓ(x ⊙ y) = ℓ(x ⊙ ℓ(y))` in a local $\ell r$-multisemigroup. -/
theorem locality_left (x y : X) : leftImage (mcomp x y) = leftImage (mcomp x (leftMap y)) := by
  if h : rightMap x = leftMap y then exact cond_locality_left (lr_def h)
  else rw [mcomp_eq_empty_of_ne h, mcomp_eq_empty_of_ne (by simpa using h)]
/-- Equational right locality `r(x ⊙ y) = r(r(x) ⊙ y)` in a local $\ell r$-multisemigroup. -/
theorem locality_right (x y : X) : rightImage (mcomp x y) = rightImage (mcomp (rightMap x) y) := by
  if h : rightMap x = leftMap y then exact cond_locality_right (lr_def h)
  else rw [mcomp_eq_empty_of_ne h, mcomp_eq_empty_of_ne (by simpa using h)]
/-- Left twisted law `ℓ(x ⊙ y) ⊙ x = x ⊙ ℓ(y)` in a local $\ell r$-multisemigroup. -/
theorem twisted_left (x y : X) : mcompRight (leftImage (mcomp x y)) x = mcomp x (leftMap y) := by
  if h : rightMap x = leftMap y then exact cond_twisted_left (lr_def h)
  else rw [mcomp_eq_empty_of_ne h, mcomp_eq_empty_of_ne (by simpa using h), leftImage_def,
    Set.image_empty, mcompRight_empty]
/-- Right twisted law `y ⊙ r(x ⊙ y) = r(x) ⊙ y` in a local $\ell r$-multisemigroup. -/
theorem twisted_right (x y : X) : mcompLeft y (rightImage (mcomp x y)) = mcomp (rightMap x) y := by
  if h : rightMap x = leftMap y then exact cond_twisted_right (lr_def h)
  else rw [mcomp_eq_empty_of_ne h, mcomp_eq_empty_of_ne (by simpa using h), rightImage_def,
    Set.image_empty, mcompLeft_empty]
/-- In a local $\ell r$-multisemigroup, `D_{r(x)ℓ(y)}` implies `D_{xy}`. -/
theorem defined_of_defined_rightMap_leftMap {x y : X}
    (h : Defined (rightMap x) (leftMap y)) : Defined x y := by
  exact lr_def ((rightMap_eq_leftMap_iff_defined x y).mpr h)
/-- In a local $\ell r$-multisemigroup, `D_{xy} ↔ D_{r(x)ℓ(y)}`. -/
theorem defined_iff_defined_rightMap_leftMap (x y : X) :
    Defined x y ↔ Defined (rightMap x) (leftMap y) := by
  exact ⟨defined_imp_defined_rightMap_leftMap, defined_of_defined_rightMap_leftMap⟩
end LocalLRMultisemigroupProps

/-- An $\ell r$-multisemigroup is $\ell r$-local iff `ℓ(x ⊙ ℓ(y)) ⊆ ℓ(x ⊙ y)` and
`r(r(x) ⊙ y) ⊆ r(x ⊙ y)` hold for all `x, y`. -/
theorem isLRLocal_iff_image_subset {X : Type u} [LRMultisemigroup X] :
    IsLRLocal X ↔
      (∀ x y : X, leftImage (mcomp x (leftMap y)) ⊆ leftImage (mcomp x y)) ∧
      ∀ x y : X, rightImage (mcomp (rightMap x) y) ⊆ rightImage (mcomp x y) := by
  refine ⟨fun hloc ↦ ?_, fun ⟨hl, _⟩ ↦ isLRLocal_of_leftImage_subset hl⟩
  let _ : LocalLRMultisemigroup X := { lr_local := hloc }
  exact ⟨fun x y ↦ (locality_left x y).symm.subset, fun x y ↦ (locality_right x y).symm.subset⟩
/-- An $\ell r$-multisemigroup is $\ell r$-local iff the equational locality laws hold. -/
theorem isLRLocal_iff_equational_locality {X : Type u} [LRMultisemigroup X] :
    IsLRLocal X ↔
      (∀ x y : X, leftImage (mcomp x y) = leftImage (mcomp x (leftMap y))) ∧
      ∀ x y : X, rightImage (mcomp x y) = rightImage (mcomp (rightMap x) y) := by
  refine ⟨fun hloc ↦ ?_, fun ⟨hl, _⟩ ↦ isLRLocal_of_equational_locality hl⟩
  let _ : LocalLRMultisemigroup X := { lr_local := hloc }; exact ⟨locality_left, locality_right⟩

/-! ### 5. Correspondence Between Multimonoids and $\ell r$-Multisemigroups -/

/-- Unique left-unit source map `ℓ(x)` associated to a multimonoid. -/
noncomputable def Multimonoid.leftMap {X : Type u} [Multimonoid X] (x : X) : X :=
  (existsUnique_leftUnit x).choose
/-- Unique right-unit target map `r(x)` associated to a multimonoid. -/
noncomputable def Multimonoid.rightMap {X : Type u} [Multimonoid X] (x : X) : X :=
  (existsUnique_rightUnit x).choose
lemma Multimonoid.eq_leftMap_iff {X : Type u} [Multimonoid X] {e x : X} :
    e = Multimonoid.leftMap x ↔ e ∈ units ∧ x ∈ mcomp e x := by
  exact ⟨fun h ↦ h ▸ (existsUnique_leftUnit x).choose_spec.1,
    (existsUnique_leftUnit x).choose_spec.2 e⟩
lemma Multimonoid.eq_rightMap_iff {X : Type u} [Multimonoid X] {e x : X} :
    e = Multimonoid.rightMap x ↔ e ∈ units ∧ x ∈ mcomp x e := by
  exact ⟨fun h ↦ h ▸ (existsUnique_rightUnit x).choose_spec.1,
    (existsUnique_rightUnit x).choose_spec.2 e⟩
/-- Every multimonoid `(X, ⊙, E)` induces an $\ell r$-multisemigroup with unique units in `E`. -/
@[instance_reducible]
noncomputable def Multimonoid.toLRMultisemigroup (X : Type u) [Multimonoid X] :
    LRMultisemigroup X where
  mcomp := mcomp; mcomp_assoc := Multisemigroup.mcomp_assoc
  leftMap := Multimonoid.leftMap; rightMap := Multimonoid.rightMap
  defined_imp_right_eq_left x y h := by
    rcases defined_iff.mp h with ⟨z, hz⟩
    have hs : Multimonoid.rightMap x ∈ units ∧ x ∈ mcomp x (Multimonoid.rightMap x) :=
      (existsUnique_rightUnit x).choose_spec.1
    have hz' : z ∈ Hyperop.hopRight mcomp (mcomp x (Multimonoid.rightMap x)) y := by
      rw [mcomp_singleton_r hs.1 hs.2, Hyperop.hopRight_singleton]; exact hz
    rcases Hyperop.mem_hopLeft_iff.mp (Multisemigroup.mcomp_assoc x _ y ▸ hz') with ⟨w, hwy, _⟩
    obtain rfl : w = y := eq_units_l hs.1 hwy; exact Multimonoid.eq_leftMap_iff.mpr ⟨hs.1, hwy⟩
  leftMap_mcomp_self x := mcomp_singleton_l
    (existsUnique_leftUnit x).choose_spec.1.1 (existsUnique_leftUnit x).choose_spec.1.2
  self_mcomp_rightMap x := mcomp_singleton_r
    (existsUnique_rightUnit x).choose_spec.1.1 (existsUnique_rightUnit x).choose_spec.1.2
/-- Every $\ell r$-multisemigroup `(X, ⊙, ℓ, r)` induces a multimonoid with `E = X_ℓ = X_r`. -/
@[instance_reducible]
def LRMultisemigroup.toMultimonoid (X : Type u) [LRMultisemigroup X] : Multimonoid X :=
  { toMultisemigroup := inferInstance, __ := LRMultimagma.toUnitalMultimagma X }
private lemma multimonoid_ext {X : Type u} {a b : Multimonoid X}
    (hm : a.mcomp = b.mcomp) (hu : a.units = b.units) : a = b := by
  rcases a with @⟨@⟨@⟨_⟩, _⟩, _, _, _⟩; rcases b with @⟨@⟨@⟨_⟩, _⟩, _, _, _⟩
  cases hm; cases hu; rfl
private lemma lrMultisemigroup_ext {X : Type u} {a b : LRMultisemigroup X}
    (hm : a.mcomp = b.mcomp) (hl : a.leftMap = b.leftMap) (hr : a.rightMap = b.rightMap) :
    a = b := by
  rcases a with @⟨@⟨@⟨_⟩, _, _, _, _, _⟩, _⟩; rcases b with @⟨@⟨@⟨_⟩, _, _, _, _, _⟩, _⟩
  cases hm; cases hl; cases hr; rfl
/-- In `Multimonoid.toLRMultisemigroup X`, `leftUnits` recovers `UnitalMultimagma.units`. -/
theorem Multimonoid.toLRMultisemigroup_leftUnits {X : Type u} [Multimonoid X] :
    @leftUnits X (Multimonoid.toLRMultisemigroup X).toLRMultimagma = units (X := X) := by
  ext e; rw [@mem_leftUnits_iff X (Multimonoid.toLRMultisemigroup X).toLRMultimagma]
  exact ⟨fun h ↦ h ▸ (existsUnique_leftUnit e).choose_spec.1.1, fun he ↦
    (Multimonoid.eq_leftMap_iff.mpr ⟨he, units_mcomp_self he ▸ Set.mem_singleton e⟩).symm⟩
/-- Round-trip identity `LRMultisemigroup.toMultimonoid ∘ Multimonoid.toLRMultisemigroup = id`. -/
theorem Multimonoid.toLRMultisemigroup_toMultimonoid {X : Type u} (m : Multimonoid X) :
    @LRMultisemigroup.toMultimonoid X (@Multimonoid.toLRMultisemigroup X m) = m := by
  exact multimonoid_ext rfl (@Multimonoid.toLRMultisemigroup_leftUnits X m)
/-- Round-trip identity on `leftMap` for `LRMultisemigroup.toMultimonoid`. -/
theorem LRMultisemigroup.toMultimonoid_leftMap {X : Type u} [LRMultisemigroup X] (x : X) :
    @Multimonoid.leftMap X (LRMultisemigroup.toMultimonoid X) x = leftMap x := by
  refine ((@Multimonoid.eq_leftMap_iff X (LRMultisemigroup.toMultimonoid X) _ x).mpr
    ⟨leftMap_mem_leftUnits x, ?_⟩).symm
  change x ∈ mcomp (leftMap x) x; rw [LRMultimagma.leftMap_mcomp_self]; exact Set.mem_singleton x
/-- Round-trip identity on `rightMap` for `LRMultisemigroup.toMultimonoid`. -/
theorem LRMultisemigroup.toMultimonoid_rightMap {X : Type u} [LRMultisemigroup X] (x : X) :
    @Multimonoid.rightMap X (LRMultisemigroup.toMultimonoid X) x = rightMap x := by
  refine ((@Multimonoid.eq_rightMap_iff X (LRMultisemigroup.toMultimonoid X) _ x).mpr ⟨?_, ?_⟩).symm
  · change rightMap x ∈ leftUnits X; rw [leftUnits_eq_rightUnits]; exact rightMap_mem_rightUnits x
  · change x ∈ mcomp x (rightMap x); rw [LRMultimagma.self_mcomp_rightMap]; exact rfl
/-- Round-trip identity `Multimonoid.toLRMultisemigroup ∘ LRMultisemigroup.toMultimonoid = id`. -/
theorem LRMultisemigroup.toMultimonoid_toLRMultisemigroup {X : Type u} (s : LRMultisemigroup X) :
    @Multimonoid.toLRMultisemigroup X (@LRMultisemigroup.toMultimonoid X s) = s := by
  exact lrMultisemigroup_ext rfl (funext (@LRMultisemigroup.toMultimonoid_leftMap X s))
    (funext (@LRMultisemigroup.toMultimonoid_rightMap X s))
/-- Bijective equivalence between `Multimonoid X` and `LRMultisemigroup X`. -/
noncomputable def multimonoidEquivLRMultisemigroup (X : Type u) :
    Multimonoid X ≃ LRMultisemigroup X :=
  ⟨fun m ↦ @Multimonoid.toLRMultisemigroup X m, fun s ↦ @LRMultisemigroup.toMultimonoid X s,
    Multimonoid.toLRMultisemigroup_toMultimonoid, LRMultisemigroup.toMultimonoid_toLRMultisemigroup⟩
/-- Locality is preserved under `Multimonoid.toLRMultisemigroup`. -/
theorem Multimonoid.isLocalMultimagma_iff_toLRMultisemigroup_isLRLocal
    {X : Type u} [Multimonoid X] :
    IsLocalMultimagma X ↔ @IsLRLocal X (Multimonoid.toLRMultisemigroup X).toLRMultimagma := by
  exact @isLocalMultimagma_iff_isLRLocal X (Multimonoid.toLRMultisemigroup X)

/-! ### 6. Schweizer–Sklar Function Systems and Modal Semigroups -/

/-- A Schweizer–Sklar pre-function system: a semigroup `(X, *)` equipped with `leftOp, rightOp`
satisfying compatibility, absorption, locality, and left-right commutativity. -/
class SchweizerSklarPreSystem (X : Type u) extends Semigroup X where
  /-- Left unary operation `L : X → X`. -/ leftOp : X → X
  /-- Right unary operation `R : X → X`. -/ rightOp : X → X
  /-- Compatibility `L(R(x)) = R(x)`. -/ leftOp_rightOp : ∀ x : X, leftOp (rightOp x) = rightOp x
  /-- Compatibility `R(L(x)) = L(x)`. -/ rightOp_leftOp : ∀ x : X, rightOp (leftOp x) = leftOp x
  /-- Left absorption `L(x) * x = x`. -/ leftOp_mul_self : ∀ x : X, leftOp x * x = x
  /-- Right absorption `x * R(x) = x`. -/ self_mul_rightOp : ∀ x : X, x * rightOp x = x
  /-- Left locality. -/ leftOp_mul_leftOp : ∀ x y : X, leftOp (x * leftOp y) = leftOp (x * y)
  /-- Right locality. -/ rightOp_rightOp_mul : ∀ x y : X, rightOp (rightOp x * y) = rightOp (x * y)
  /-- Left-right commutativity. -/
  leftOp_mul_rightOp_comm : ∀ x y : X, leftOp x * rightOp y = rightOp y * leftOp x

/-- A Schweizer–Sklar function system `(X, *, L, R)` adding `y * R(x * y) = R(x) * y`. -/
class FunctionSystem (X : Type u) extends SchweizerSklarPreSystem X where
  /-- Twisted law `y * R(x * y) = R(x) * y`. -/
  mul_rightOp_mul : ∀ x y : X, y * rightOp (x * y) = rightOp x * y

/-- A domain semigroup `(X, *, dom)` in the sense of Desharnais, Jipsen, and Struth. -/
class DomainSemigroup (X : Type u) extends Semigroup X where
  /-- Domain operation `dom : X → X`. -/ dom : X → X
  /-- Domain absorption `dom(x) * x = x`. -/ dom_mul_self : ∀ x : X, dom x * x = x
  /-- Domain locality. -/ dom_mul_dom : ∀ x y : X, dom (x * y) = dom (x * dom y)
  /-- Domain export. -/ dom_export : ∀ x y : X, dom (dom x * y) = dom x * dom y
  /-- Domain commutativity. -/ dom_comm : ∀ x y : X, dom x * dom y = dom y * dom x

/-- A modal semigroup `(X, *, dom, cod)`: a domain semigroup with compatible dual `cod`. -/
class ModalSemigroup (X : Type u) extends DomainSemigroup X where
  /-- Codomain operation `cod : X → X`. -/ cod : X → X
  /-- Codomain absorption `x * cod(x) = x`. -/ self_mul_cod : ∀ x : X, x * cod x = x
  /-- Codomain locality. -/ cod_cod_mul : ∀ x y : X, cod (x * y) = cod (cod x * y)
  /-- Codomain export. -/ cod_export : ∀ x y : X, cod (x * cod y) = cod x * cod y
  /-- Codomain commutativity. -/ cod_comm : ∀ x y : X, cod x * cod y = cod y * cod x
  /-- Compatibility `dom(cod(x)) = cod(x)`. -/ dom_cod : ∀ x : X, dom (cod x) = cod x
  /-- Compatibility `cod(dom(x)) = dom(x)`. -/ cod_dom : ∀ x : X, cod (dom x) = dom x

section FunctionSystems
open SchweizerSklarPreSystem (leftOp rightOp)
open DomainSemigroup (dom)
open ModalSemigroup (cod)
section PreSystemHelpers
variable {X : Type u} [SchweizerSklarPreSystem X]
private lemma preSystem_rightOp_idem (x : X) : rightOp (rightOp x) = rightOp x := by
  rw [← SchweizerSklarPreSystem.leftOp_rightOp x, SchweizerSklarPreSystem.rightOp_leftOp,
    SchweizerSklarPreSystem.leftOp_rightOp]
private lemma preSystem_leftOp_comm (x y : X) : leftOp x * leftOp y = leftOp y * leftOp x := by
  rw [← SchweizerSklarPreSystem.rightOp_leftOp y, SchweizerSklarPreSystem.leftOp_mul_rightOp_comm,
    SchweizerSklarPreSystem.rightOp_leftOp]
private lemma preSystem_rightOp_comm (x y : X) : rightOp x * rightOp y = rightOp y * rightOp x := by
  rw [← SchweizerSklarPreSystem.leftOp_rightOp x, SchweizerSklarPreSystem.leftOp_mul_rightOp_comm,
    SchweizerSklarPreSystem.leftOp_rightOp]
end PreSystemHelpers
/-- A `SchweizerSklarPreSystem` with multiplicatively closed `leftOp`-fixed points is modal. -/
@[instance_reducible]
def SchweizerSklarPreSystem.toModalSemigroupOfMulClosed (X : Type u) [SchweizerSklarPreSystem X]
    (hclosed : ∀ x y : X,
      SchweizerSklarPreSystem.leftOp
          (SchweizerSklarPreSystem.leftOp x * SchweizerSklarPreSystem.leftOp y) =
        SchweizerSklarPreSystem.leftOp x * SchweizerSklarPreSystem.leftOp y) :
    ModalSemigroup X where
  dom := SchweizerSklarPreSystem.leftOp; cod := SchweizerSklarPreSystem.rightOp
  dom_mul_self := SchweizerSklarPreSystem.leftOp_mul_self
  dom_mul_dom x y := (SchweizerSklarPreSystem.leftOp_mul_leftOp x y).symm
  dom_export x y := by rw [← SchweizerSklarPreSystem.leftOp_mul_leftOp, hclosed]
  dom_comm := preSystem_leftOp_comm; self_mul_cod := SchweizerSklarPreSystem.self_mul_rightOp
  cod_cod_mul x y := (SchweizerSklarPreSystem.rightOp_rightOp_mul x y).symm
  cod_export x y := by
    rw [← SchweizerSklarPreSystem.rightOp_rightOp_mul]
    have hl : SchweizerSklarPreSystem.leftOp
        (SchweizerSklarPreSystem.rightOp x * SchweizerSklarPreSystem.rightOp y) =
        SchweizerSklarPreSystem.rightOp x * SchweizerSklarPreSystem.rightOp y := by
      simpa only [SchweizerSklarPreSystem.leftOp_rightOp] using
        hclosed (SchweizerSklarPreSystem.rightOp x) (SchweizerSklarPreSystem.rightOp y)
    rw [← hl, SchweizerSklarPreSystem.rightOp_leftOp, hl]
  cod_comm := preSystem_rightOp_comm; dom_cod := SchweizerSklarPreSystem.leftOp_rightOp
  cod_dom := SchweizerSklarPreSystem.rightOp_leftOp
/-- Every Schweizer–Sklar `FunctionSystem` forms a `ModalSemigroup`. -/
@[instance_reducible]
def FunctionSystem.toModalSemigroup (X : Type u) [FunctionSystem X] : ModalSemigroup X :=
  SchweizerSklarPreSystem.toModalSemigroupOfMulClosed X fun x y ↦ by
    let u := leftOp x; let v := leftOp y
    have h1 : u * rightOp (u * v) = u * v := by
      rw [preSystem_leftOp_comm x y, FunctionSystem.mul_rightOp_mul,
        SchweizerSklarPreSystem.rightOp_leftOp y, ← preSystem_leftOp_comm x y]
    have h2 : rightOp (u * v) = u * v := by
      have h3 := FunctionSystem.mul_rightOp_mul u (rightOp (u * v))
      rw [SchweizerSklarPreSystem.rightOp_leftOp x, h1] at h3
      exact (by simpa [preSystem_rightOp_idem] using
        SchweizerSklarPreSystem.self_mul_rightOp (rightOp (u * v)) :
          rightOp (u * v) * rightOp (u * v) = rightOp (u * v)).symm.trans h3
    conv_lhs => rw [← h2]; exact (SchweizerSklarPreSystem.leftOp_rightOp (u * v)).trans h2
/-- Every `ModalSemigroup` forms a `SchweizerSklarPreSystem`. -/
@[instance_reducible]
def ModalSemigroup.toSchweizerSklarPreSystem (X : Type u) [ModalSemigroup X] :
    SchweizerSklarPreSystem X where
  leftOp := dom; rightOp := cod; leftOp_rightOp := ModalSemigroup.dom_cod
  rightOp_leftOp := ModalSemigroup.cod_dom; leftOp_mul_self := DomainSemigroup.dom_mul_self
  self_mul_rightOp := ModalSemigroup.self_mul_cod
  leftOp_mul_leftOp x y := (DomainSemigroup.dom_mul_dom x y).symm
  rightOp_rightOp_mul x y := (ModalSemigroup.cod_cod_mul x y).symm
  leftOp_mul_rightOp_comm x y := by
    rw [← ModalSemigroup.dom_cod y, DomainSemigroup.dom_comm, ModalSemigroup.dom_cod]
/-- Equivalence between `ModalSemigroup X` and multiplicatively closed `SchweizerSklarPreSystem`. -/
def modalSemigroupEquivClosedPreSystem (X : Type u) : ModalSemigroup X ≃
    {S : SchweizerSklarPreSystem X //
      ∀ x y : X, S.leftOp (S.leftOp x * S.leftOp y) = S.leftOp x * S.leftOp y} where
  toFun M := ⟨@ModalSemigroup.toSchweizerSklarPreSystem X M, fun x y ↦ by
    let _ := M; change dom (dom x * dom y) = dom x * dom y
    rw [DomainSemigroup.dom_export, ← ModalSemigroup.cod_dom y, ModalSemigroup.dom_cod,
      ModalSemigroup.cod_dom]⟩
  invFun S := @SchweizerSklarPreSystem.toModalSemigroupOfMulClosed X S.1 S.2
  left_inv M := by cases M; cases ‹DomainSemigroup X›; cases ‹Semigroup X›; cases ‹Mul X›; rfl
  right_inv S := by rcases S with ⟨S, _⟩; ext : 1; cases S; cases ‹Semigroup X›; cases ‹Mul X›; rfl
/-- Equivalence between `FunctionSystem X` and twisted `ModalSemigroup X` structures. -/
def functionSystemEquivTwistedModalSemigroup (X : Type u) :
    FunctionSystem X ≃ {M : ModalSemigroup X // ∀ x y : X, y * M.cod (x * y) = M.cod x * y} where
  toFun F := ⟨@FunctionSystem.toModalSemigroup X F, F.mul_rightOp_mul⟩
  invFun M := { toSchweizerSklarPreSystem := @ModalSemigroup.toSchweizerSklarPreSystem X M.1
                mul_rightOp_mul := M.2 }
  left_inv F := by
    cases F; cases ‹SchweizerSklarPreSystem X›; cases ‹Semigroup X›; cases ‹Mul X›; rfl
  right_inv M := by
    rcases M with ⟨M, _⟩; ext : 1
    cases M; cases ‹DomainSemigroup X›; cases ‹Semigroup X›; cases ‹Mul X›; rfl
private inductive ThreeElem : Type | e | f | z
/-- Counterexample: a `SchweizerSklarPreSystem` need not satisfy `L(L(x) * y) = L(x) * L(y)`. -/
theorem exists_schweizerSklarPreSystem_not_export :
    ∃ (X : Type) (_ : SchweizerSklarPreSystem X),
      ¬∀ x y : X, leftOp (leftOp x * y) = leftOp x * leftOp y := by
  let mul3 : ThreeElem → ThreeElem → ThreeElem | .e, .e => .e | .f, .f => .f | _, _ => .z
  let op3 : ThreeElem → ThreeElem | .f => .f | _ => .e
  refine ⟨ThreeElem, {
    mul := mul3, mul_assoc := fun a b c ↦ by cases a <;> cases b <;> cases c <;> rfl
    leftOp := op3, rightOp := op3
    leftOp_rightOp := fun a ↦ by cases a <;> rfl, rightOp_leftOp := fun a ↦ by cases a <;> rfl
    leftOp_mul_self := fun a ↦ by cases a <;> rfl, self_mul_rightOp := fun a ↦ by cases a <;> rfl
    leftOp_mul_leftOp := fun a b ↦ by cases a <;> cases b <;> rfl
    rightOp_rightOp_mul := fun a b ↦ by cases a <;> cases b <;> rfl
    leftOp_mul_rightOp_comm := fun a b ↦ by cases a <;> cases b <;> rfl
  }, fun h ↦ by cases h .e .f⟩
private inductive FourArrow : Type | id0 | id1 | arr | zero
private def fourArrowMul : FourArrow → FourArrow → FourArrow
  | .id0, .id0 => .id0
  | .id1, .id1 => .id1
  | .id0, .arr => .arr
  | .arr, .id1 => .arr
  | _, _ => .zero
private def fourArrowLeft : FourArrow → FourArrow
  | .id0 => .id0 | .id1 => .id1 | .arr => .id0 | .zero => .zero
private def fourArrowRight : FourArrow → FourArrow
  | .id0 => .id0 | .id1 => .id1 | .arr => .id1 | .zero => .zero
@[instance_reducible]
private def fourArrowFS : FunctionSystem FourArrow where
  mul := fourArrowMul
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  leftOp := fourArrowLeft
  rightOp := fourArrowRight
  leftOp_rightOp a := by cases a <;> rfl
  rightOp_leftOp a := by cases a <;> rfl
  leftOp_mul_self a := by cases a <;> rfl
  self_mul_rightOp a := by cases a <;> rfl
  leftOp_mul_leftOp a b := by cases a <;> cases b <;> rfl
  rightOp_rightOp_mul a b := by cases a <;> cases b <;> rfl
  leftOp_mul_rightOp_comm a b := by cases a <;> cases b <;> rfl
  mul_rightOp_mul a b := by cases a <;> cases b <;> rfl
/-- Concrete non-degenerate `FunctionSystem` witness on `FourArrow` (walking arrow with zero),
exhibiting `leftOp ≠ rightOp`, non-commutative multiplication, and distinct `leftOp`-units. -/
theorem functionSystem_nondegenerate_witness :
    ∃ (X : Type) (fs : FunctionSystem X), ∃ x y : X,
      fs.leftOp x ≠ fs.rightOp x ∧ x * y ≠ y * x ∧ fs.leftOp x ≠ fs.leftOp y := by
  refine ⟨FourArrow, fourArrowFS, .arr, .id1, ?_, ?_, ?_⟩ <;> intro h <;> cases h
/-- Concrete non-degenerate `ModalSemigroup` and `DomainSemigroup` witness induced from
`FunctionSystem` on `FourArrow`, verifying `functionSystemEquivTwistedModalSemigroup` and
`modalSemigroupEquivClosedPreSystem` on concrete elements. -/
theorem modalSemigroup_and_domainSemigroup_nondegenerate_witness :
    ∃ (X : Type) (fs : FunctionSystem X),
      let ms : ModalSemigroup X := @FunctionSystem.toModalSemigroup X fs
      let ds : DomainSemigroup X := ms.toDomainSemigroup
      ∃ x y : X,
        ds.dom x ≠ ms.cod x ∧ x * y ≠ y * x ∧ ds.dom x ≠ ds.dom y ∧
        ds.dom x * x = x ∧ x * ms.cod x = x ∧
        (functionSystemEquivTwistedModalSemigroup X fs).1.dom x ≠
          (functionSystemEquivTwistedModalSemigroup X fs).1.cod x ∧
        y * (functionSystemEquivTwistedModalSemigroup X fs).1.cod (x * y) =
          (functionSystemEquivTwistedModalSemigroup X fs).1.cod x * y ∧
        (functionSystemEquivTwistedModalSemigroup X).symm
          (functionSystemEquivTwistedModalSemigroup X fs) = fs ∧
        (modalSemigroupEquivClosedPreSystem X ms).1.leftOp x ≠
          (modalSemigroupEquivClosedPreSystem X ms).1.rightOp x ∧
        (modalSemigroupEquivClosedPreSystem X ms).1.leftOp (ds.dom x * ds.dom y) =
          ds.dom x * ds.dom y ∧
        (modalSemigroupEquivClosedPreSystem X).symm
          (modalSemigroupEquivClosedPreSystem X ms) = ms := by
  refine ⟨FourArrow, fourArrowFS, .arr, .id1,
    (by intro h; cases h), (by intro h; cases h), (by intro h; cases h), rfl, rfl,
    (by intro h; cases h), fourArrowFS.mul_rightOp_mul .arr .id1,
    (functionSystemEquivTwistedModalSemigroup FourArrow).left_inv fourArrowFS,
    (by intro h; cases h), rfl,
    (modalSemigroupEquivClosedPreSystem FourArrow).left_inv _⟩
end FunctionSystems

end Papers.arxiv_2105_00188
