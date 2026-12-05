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

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2105_00188.Carriers
public import Papers.arxiv_2105_00188.LRMultisemigroup
public import Papers.arxiv_2105_00188.ModalQuantale
public import Papers.arxiv_2105_00188.PowersetQuantale
public import Papers.arxiv_2105_00188.Convolution

/-!
# Categorical, Monoid, and Matrix $\ell r$-Multisemigroup Examples

Formalizes categorical, monoid, broken-monoid, and Elgot matrix examples from Sections 2, 3, 4,
6, and 7 of Uli Fahrenberg, Christian Johnsen, Georg Struth, and Krzysztof Ziemiański,
*$\ell r$-Multisemigroups and Modal Convolution Algebras* (`arXiv:2105.00188v1`).

## Main declarations

- `SmallCatMorphism`: morphism carrier of a small category `C`, its local partial
  $\ell r$-multisemigroup structure, `domElemEquivSet`, and modal quantale liftings.
- `LocalPartialCat`: object-free category reconstruction from any local partial
  $\ell r$-multisemigroup, together with `equivSmallCatMorphism`.
- `not_modalQuantale_of_singleton_unit`: obstruction to modal powerset quantales when the sole
  unit has a non-idempotent / undefined element.
- `MonoidCarrier`, `TwoElemMonoid`, `BrokenMon`: one-object categories vs. the two-element broken
  monoid refuting domain locality.
- `ElgotMatrix`: Elgot's heterogeneous matrix theory over a semiring `S`.

## Source correspondence

- `chantale.tex` (`arXiv:2105.00188v1`):
  - Section 2: small categories and monoids.
  - Section 3 (`\label{S:lr-semigroups}`, Proposition `\ref{P:cat-lr}`): equivalence between
    small categories and local partial $\ell r$-multisemigroups.
  - Section 6: `BrokenMon` counterexample to modal powerset lifting.
  - Section 9: Elgot matrix theories `ElgotMatrix`.
-/

public section

namespace Papers.arxiv_2105_00188

open Multimagma (mcomp)
open LRMultimagma (leftMap rightMap)
open CategoryTheory

universe u v w

/-! ### 1. Small Categories and Object-Free Categories -/

/-- Morphism carrier `(src, tgt, hom)` of a small category `C`. -/
structure SmallCatMorphism (C : Type u) [Category.{v} C] : Type (max u v) where
  /-- Source object. -/ src : C
  /-- Target object. -/ tgt : C
  /-- Underlying morphism `src ⟶ tgt`. -/ hom : src ⟶ tgt

namespace SmallCatMorphism

variable {C : Type u} [Category.{v} C]

/-- Extensionality for `SmallCatMorphism C`. -/
@[ext]
theorem ext {f g : SmallCatMorphism C} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (hh : HEq f.hom g.hom) : f = g := by
  cases f; cases g; cases hs; cases ht; cases hh; rfl

/-- Diagrammatic composition `{f ≫ eqToHom h ≫ g}` on `SmallCatMorphism C`. -/
instance instMultimagma : Multimagma (SmallCatMorphism C) where
  mcomp f g :=
    {k : SmallCatMorphism C |
      ∃ h : f.tgt = g.src, k = ⟨f.src, g.tgt, f.hom ≫ eqToHom h ≫ g.hom⟩}

@[simp]
lemma mem_mcomp_iff {f g k : SmallCatMorphism C} :
    k ∈ mcomp f g ↔
      ∃ h : f.tgt = g.src, k = ⟨f.src, g.tgt, f.hom ≫ eqToHom h ≫ g.hom⟩ := by rfl

/-- Partiality of categorical composition on `SmallCatMorphism C`. -/
theorem isPartialOp_smallCatMorphism (C : Type u) [Category.{v} C] :
    IsPartialOp (SmallCatMorphism C) := by
  rw [isPartialOp_iff]; rintro f g _ ⟨h₁, rfl⟩ _ ⟨h₂, rfl⟩; cases Subsingleton.elim h₁ h₂; rfl

/-- Associativity of partial composition on `SmallCatMorphism C`. -/
instance instMultisemigroup : Multisemigroup (SmallCatMorphism C) where
  mcomp_assoc a b c := by
    ext k; simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, ⟨hab, rfl⟩, hbc, rfl⟩
      refine ⟨⟨b.src, c.tgt, b.hom ≫ eqToHom hbc ≫ c.hom⟩, ⟨hbc, rfl⟩, hab, ?_⟩
      cases a; cases b; cases c; dsimp at hab hbc; subst hab hbc; simp [Category.assoc]
    · rintro ⟨v, ⟨hbc, rfl⟩, hab, rfl⟩
      refine ⟨⟨a.src, b.tgt, a.hom ≫ eqToHom hab ≫ b.hom⟩, ⟨hab, rfl⟩, hbc, ?_⟩
      cases a; cases b; cases c; dsimp at hab hbc; subst hab hbc; simp [Category.assoc]

/-- $\ell r$-multimagma structure on `SmallCatMorphism C`. -/
instance instLRMultimagma : LRMultimagma (SmallCatMorphism C) where
  leftMap f := ⟨f.src, f.src, 𝟙 f.src⟩
  rightMap f := ⟨f.tgt, f.tgt, 𝟙 f.tgt⟩
  defined_imp_right_eq_left x y h := by
    rcases defined_iff.mp h with ⟨_, hab, _⟩
    cases x; cases y; dsimp at hab; subst hab; rfl
  leftMap_mcomp_self f := Set.ext fun k ↦ by
    rw [mem_mcomp_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, hk⟩ ↦ by cases h; simpa using hk, fun hk ↦ ⟨rfl, by rw [hk]; simp⟩⟩
  self_mcomp_rightMap f := Set.ext fun k ↦ by
    rw [mem_mcomp_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, hk⟩ ↦ by cases h; simpa using hk, fun hk ↦ ⟨rfl, by rw [hk]; simp⟩⟩

@[simp]
lemma leftMap_apply (f : SmallCatMorphism C) :
    leftMap f = ⟨f.src, f.src, 𝟙 f.src⟩ := by rfl

@[simp]
lemma rightMap_apply (f : SmallCatMorphism C) :
    rightMap f = ⟨f.tgt, f.tgt, 𝟙 f.tgt⟩ := by rfl

/-- $\ell r$-multisemigroup structure on `SmallCatMorphism C`. -/
instance instLRMultisemigroup : LRMultisemigroup (SmallCatMorphism C) := {}

/-- Local $\ell r$-multisemigroup structure on `SmallCatMorphism C`. -/
instance instLocalLRMultisemigroup : LocalLRMultisemigroup (SmallCatMorphism C) where
  lr_local := isLRLocal_iff.mpr fun f g h ↦ by
    have hst : f.tgt = g.src := congrArg SmallCatMorphism.src h
    exact defined_iff.mpr ⟨⟨f.src, g.tgt, f.hom ≫ eqToHom hst ≫ g.hom⟩, hst, rfl⟩

/-- Left units of `SmallCatMorphism C` are precisely the identity morphisms `⟨x, x, 𝟙 x⟩`. -/
theorem mem_leftUnits_smallCatMorphism_iff (f : SmallCatMorphism C) :
    f ∈ leftUnits (SmallCatMorphism C) ↔ ∃ x : C, f = ⟨x, x, 𝟙 x⟩ := by
  rw [mem_leftUnits_iff]; exact ⟨fun h ↦ ⟨f.src, h.symm⟩, fun ⟨x, hx⟩ ↦ by subst hx; rfl⟩

/-- Order isomorphism identifying `DomElem (PowQuantale (SmallCatMorphism C))` with `Set C`. -/
def domElemEquivSet (C : Type u) [Category.{v} C] :
    DomElem (PowQuantale (SmallCatMorphism C)) ≃o Set C where
  toFun ρ := {c : C | SmallCatMorphism.mk c c (𝟙 c) ∈ ρ.val}
  invFun S := ⟨PowQuantale.ofSet {f | ∃ c ∈ S, f = ⟨c, c, 𝟙 c⟩}, by
    rw [PowQuantale.domElements_eq_subidentities]; rintro f ⟨c, _, rfl⟩
    exact (mem_leftUnits_smallCatMorphism_iff _).mpr ⟨c, rfl⟩⟩
  left_inv ρ := by
    ext f; simp only [PowQuantale.mem_toSet, Set.mem_ofPred_eq]
    refine ⟨fun ⟨c, hc, hf⟩ ↦ hf ▸ hc, fun hf ↦ ?_⟩
    have hsub : ρ.val.toSet ⊆ leftUnits (SmallCatMorphism C) := by
      set A := ρ.val
      have h : A ∈ domElements (PowQuantale (SmallCatMorphism C)) := ρ.prop
      rwa [PowQuantale.domElements_eq_subidentities] at h
    rcases (mem_leftUnits_smallCatMorphism_iff f).mp (hsub hf) with ⟨c, rfl⟩
    exact ⟨c, hf, rfl⟩
  right_inv S := by ext c; simp
  map_rel_iff' {ρ σ} := by
    change ({c : C | ⟨c, c, 𝟙 c⟩ ∈ ρ.val} ⊆ {c : C | ⟨c, c, 𝟙 c⟩ ∈ σ.val}) ↔ ρ ≤ σ
    rw [← DomElem.val_le_val, PowQuantale.le_iff]
    refine ⟨fun h f hf ↦ ?_, fun h c hc ↦ h hc⟩
    have hsub : ρ.val.toSet ⊆ leftUnits (SmallCatMorphism C) := by
      set A := ρ.val
      have hp : A ∈ domElements (PowQuantale (SmallCatMorphism C)) := ρ.prop
      rwa [PowQuantale.domElements_eq_subidentities] at hp
    rcases (mem_leftUnits_smallCatMorphism_iff f).mp (hsub hf) with ⟨c, rfl⟩
    exact h hf

/-- Modal powerset quantale lifting over `SmallCatMorphism C`. -/
@[instance_reducible]
def powModalQuantale (C : Type u) [Category.{v} C] :
    ModalQuantale (PowQuantale (SmallCatMorphism C)) := inferInstance

/-- Modal convolution lifting over `SmallCatMorphism C`. -/
@[instance_reducible]
noncomputable def convModalQuantale (C : Type u) [Category.{v} C] (Q : Type w)
    [CompleteLattice Q] [ModalQuantale Q] : ModalQuantale (Conv (SmallCatMorphism C) Q) :=
  inferInstance

end SmallCatMorphism

/-- Object wrapper `{e : X // e ∈ leftUnits X}` reconstructing a category from a local partial
$\ell r$-multisemigroup. -/
@[ext]
structure LocalPartialCat (X : Type u) [LRMultimagma X] : Type u where
  /-- Underlying unit element. -/ obj : X
  /-- Witness `obj ∈ leftUnits X`. -/ mem_leftUnits : obj ∈ leftUnits X

namespace LocalPartialCat

/-- Equivalence between `LocalPartialCat X` and `{e : X // e ∈ leftUnits X}`. -/
def equivSubtype (X : Type u) [LRMultimagma X] :
    LocalPartialCat X ≃ {e : X // e ∈ leftUnits X} :=
  ⟨fun e ↦ ⟨e.obj, e.mem_leftUnits⟩, fun e ↦ ⟨e.1, e.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Chosen unique composite in a local $\ell r$-multisemigroup when `rightMap x = leftMap y`. -/
noncomputable def partialComp {X : Type u} [LocalLRMultisemigroup X]
    (x y : X) (h : rightMap x = leftMap y) : X :=
  (defined_iff.mp (isLRLocal_iff.mp LocalLRMultisemigroup.lr_local h)).choose

/-- Membership witness `partialComp x y h ∈ mcomp x y`. -/
lemma partialComp_mem {X : Type u} [LocalLRMultisemigroup X]
    (x y : X) (h : rightMap x = leftMap y) : partialComp x y h ∈ mcomp x y :=
  (defined_iff.mp (isLRLocal_iff.mp LocalLRMultisemigroup.lr_local h)).choose_spec

/-- Uniqueness of `partialComp` under `IsPartialOp X`. -/
lemma partialComp_eq_of_mem {X : Type u} [LocalLRMultisemigroup X] (hpart : IsPartialOp X)
    {x y z : X} (h : rightMap x = leftMap y) (hz : z ∈ mcomp x y) : partialComp x y h = z :=
  isPartialOp_iff.mp hpart x y (partialComp_mem x y h) hz

/-- Category instance on `LocalPartialCat X` induced by a local partial
$\ell r$-multisemigroup. -/
@[expose, reducible]
noncomputable def category {X : Type u} [LocalLRMultisemigroup X] (hpart : IsPartialOp X) :
    Category (LocalPartialCat X) where
  Hom e₁ e₂ := {x : X // leftMap x = e₁.obj ∧ rightMap x = e₂.obj}
  id e := ⟨e.obj, mem_leftUnits_iff.mp e.mem_leftUnits,
    leftMap_eq_self_iff_rightMap_eq_self.mp (mem_leftUnits_iff.mp e.mem_leftUnits)⟩
  comp f g :=
    ⟨partialComp f.1 g.1 (f.2.2.trans g.2.1.symm),
      (leftMap_eq_of_mem_mcomp (partialComp_mem f.1 g.1 _)).trans f.2.1,
      (rightMap_eq_of_mem_mcomp (partialComp_mem f.1 g.1 _)).trans g.2.2⟩
  id_comp {e₁ _} f := Subtype.ext <| partialComp_eq_of_mem hpart _ <| by
    change f.1 ∈ mcomp e₁.obj f.1
    have h : mcomp (leftMap f.1) f.1 = {f.1} := LRMultimagma.leftMap_mcomp_self f.1
    rw [f.2.1] at h
    rw [h]; exact Set.mem_singleton f.1
  comp_id {_ e₂} f := Subtype.ext <| partialComp_eq_of_mem hpart _ <| by
    change f.1 ∈ mcomp f.1 e₂.obj
    have h : mcomp f.1 (rightMap f.1) = {f.1} := LRMultimagma.self_mcomp_rightMap f.1
    rw [f.2.2] at h
    rw [h]; exact Set.mem_singleton f.1
  assoc f g k := Subtype.ext <| by
    have hfg : rightMap f.1 = leftMap g.1 := f.2.2.trans g.2.1.symm
    have hgk : rightMap g.1 = leftMap k.1 := g.2.2.trans k.2.1.symm
    have h₁ := partialComp_mem f.1 g.1 hfg
    have h₂ : rightMap (partialComp f.1 g.1 hfg) = leftMap k.1 :=
      (rightMap_eq_of_mem_mcomp h₁).trans hgk
    have hhop : partialComp (partialComp f.1 g.1 hfg) k.1 h₂ ∈
        Hyperop.hopRight mcomp (mcomp f.1 g.1) k.1 :=
      Hyperop.mem_hopRight_iff.mpr ⟨partialComp f.1 g.1 hfg, h₁, partialComp_mem _ k.1 h₂⟩
    rw [Multisemigroup.mcomp_assoc, Hyperop.mem_hopLeft_iff] at hhop
    rcases hhop with ⟨v, hvgk, hfv⟩
    rw [(partialComp_eq_of_mem hpart hgk hvgk).symm] at hfv
    have h₃ : rightMap f.1 = leftMap (partialComp g.1 k.1 hgk) :=
      f.2.2.trans (g.2.1.symm.trans (leftMap_eq_of_mem_mcomp (partialComp_mem g.1 k.1 hgk)).symm)
    change partialComp (partialComp f.1 g.1 hfg) k.1 h₂ =
      partialComp f.1 (partialComp g.1 k.1 hgk) h₃
    exact (partialComp_eq_of_mem hpart h₃ hfv).symm

/-- Composition in `LocalPartialCat X` witnesses membership in `mcomp f.1 g.1`. -/
@[simp]
theorem category_comp_mem {X : Type u} [LocalLRMultisemigroup X] (hpart : IsPartialOp X)
    {a b c : LocalPartialCat X}
    (f : {x : X // leftMap x = a.obj ∧ rightMap x = b.obj})
    (g : {x : X // leftMap x = b.obj ∧ rightMap x = c.obj}) :
    (@CategoryStruct.comp _ (category hpart).toCategoryStruct a b c f g).1 ∈ mcomp f.1 g.1 :=
  partialComp_mem f.1 g.1 (f.2.2.trans g.2.1.symm)

/-- Equivalence `X ≃ SmallCatMorphism (LocalPartialCat X)`. -/
noncomputable def equivSmallCatMorphism {X : Type u} [LocalLRMultisemigroup X]
    (hpart : IsPartialOp X) :
    let _ : Category (LocalPartialCat X) := category hpart
    X ≃ SmallCatMorphism (LocalPartialCat X) :=
  let _ : Category (LocalPartialCat X) := category hpart
  { toFun x := ⟨⟨leftMap x, by simp⟩, ⟨rightMap x, by simp [leftUnits_eq_rightUnits]⟩,
      ⟨x, rfl, rfl⟩⟩
    invFun m := m.hom.1
    left_inv _ := rfl
    right_inv m := by
      rcases m with ⟨⟨s₀, hs₀⟩, ⟨t₀, ht₀⟩, ⟨x, hx₁, hx₂⟩⟩
      dsimp only at hx₁ hx₂
      subst hx₁ hx₂
      rfl }

private lemma hom_heq {X : Type u} [LocalLRMultisemigroup X]
    {a₁ b₁ a₂ b₂ : LocalPartialCat X} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : {u : X // leftMap u = a₁.obj ∧ rightMap u = b₁.obj})
    (g : {u : X // leftMap u = a₂.obj ∧ rightMap u = b₂.obj})
    (hval : f.1 = g.1) : HEq f g := by
  subst ha hb; exact heq_of_eq (Subtype.ext hval)

private lemma comp_eqToHom_comp_val {X : Type u} [LocalLRMultisemigroup X] (hpart : IsPartialOp X)
    {a b b' c : LocalPartialCat X} (h : b = b')
    (f : {u : X // leftMap u = a.obj ∧ rightMap u = b.obj})
    (g : {u : X // leftMap u = b'.obj ∧ rightMap u = c.obj})
    (hfg : rightMap f.1 = leftMap g.1) :
    let _ : Category (LocalPartialCat X) := category hpart
    (@CategoryStruct.comp _ (category hpart).toCategoryStruct a b c f
      (@CategoryStruct.comp _ (category hpart).toCategoryStruct b b' c (eqToHom h) g)).1 =
      partialComp f.1 g.1 hfg := by
  intro _
  subst h
  rw [eqToHom_refl, Category.id_comp]
  rfl

/-- `equivSmallCatMorphism` is an $\ell r$-multimagma isomorphism. -/
theorem equivSmallCatMorphism_isLRMultimagmaHom {X : Type u} [LocalLRMultisemigroup X]
    (hpart : IsPartialOp X) :
    let _ : Category (LocalPartialCat X) := category hpart
    IsLRMultimagmaHom (equivSmallCatMorphism hpart) := by
  let _ : Category (LocalPartialCat X) := category hpart
  rw [isLRMultimagmaHom_iff, isMultimagmaHom_iff]
  refine ⟨fun x y _ ⟨z, hz, hzx⟩ ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · subst hzx
    have hxy : rightMap x = leftMap y :=
      LRMultimagma.defined_imp_right_eq_left (defined_iff.mpr ⟨z, hz⟩)
    have hl : leftMap z = leftMap x := leftMap_eq_of_mem_mcomp hz
    have hr : rightMap z = rightMap y := rightMap_eq_of_mem_mcomp hz
    refine ⟨LocalPartialCat.ext hxy, SmallCatMorphism.ext (LocalPartialCat.ext hl)
      (LocalPartialCat.ext hr) ?_⟩
    refine hom_heq (LocalPartialCat.ext hl) (LocalPartialCat.ext hr) _ _ ?_
    change z = (@CategoryStruct.comp _ (category hpart).toCategoryStruct _ _ _ _
      (@CategoryStruct.comp _ (category hpart).toCategoryStruct _ _ _
        (eqToHom (LocalPartialCat.ext hxy)) _)).1
    rw [comp_eqToHom_comp_val hpart (LocalPartialCat.ext hxy) _ _ hxy]
    exact (partialComp_eq_of_mem hpart hxy hz).symm
  · exact SmallCatMorphism.ext (LocalPartialCat.ext (leftMap_idem x))
      (LocalPartialCat.ext (rightMap_leftMap x))
      (hom_heq (LocalPartialCat.ext (leftMap_idem x)) (LocalPartialCat.ext (rightMap_leftMap x))
        _ _ rfl)
  · exact SmallCatMorphism.ext (LocalPartialCat.ext (leftMap_rightMap x))
      (LocalPartialCat.ext (rightMap_idem x))
      (hom_heq (LocalPartialCat.ext (leftMap_rightMap x)) (LocalPartialCat.ext (rightMap_idem x))
        _ _ rfl)

end LocalPartialCat

/-! ### 2. Monoids as One-Object Categories vs. the Broken Monoid -/

/-- No `ModalQuantale (PowQuantale X)` extends `PowQuantale.instUnitalQuantale` when `X` has a
unique unit `e` and an element `a` with `a ⊙ a = ∅`. -/
theorem not_modalQuantale_of_singleton_unit {X : Type u} [LRMultisemigroup X] {e a : X}
    (hlu : leftUnits X = {e}) (haa : mcomp a a = ∅)
    (M : ModalQuantale (PowQuantale X))
    (hU : M.toUnitalQuantale = PowQuantale.instUnitalQuantale) : False := by
  let A : PowQuantale X := .ofSet {a}
  have he1 : e ∈ (1 : PowQuantale X).toSet := by
    rw [PowQuantale.toSet_one, hlu]; exact Set.mem_singleton e
  have hAA : A * A = ⊥ := PowQuantale.ext <| Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
    rw [PowQuantale.toSet_mul, mem_mcompSet_iff] at hz
    rcases hz with ⟨x, hx, y, hy, hz⟩
    rw [PowQuantale.mem_toSet, PowQuantale.mem_ofSet, Set.mem_singleton_iff] at hx hy
    subst hx hy; rw [haa] at hz; exact hz
  have hmul : ∀ u v : PowQuantale X,
      @HMul.hMul _ _ _ (@instHMul _ M.toModalPrequantale.toMul) u v = u * v := by
    intro u v
    have h := congrArg (fun U : UnitalQuantale (PowQuantale X) ↦ U.toMul.mul u v) hU
    exact h
  have hone : @OfNat.ofNat (PowQuantale X) 1 (@One.toOfNat1 _ M.toModalPrequantale.toOne) = 1 :=
    congrArg (fun U : UnitalQuantale (PowQuantale X) ↦ U.toOne.one) hU
  have hdm : @ModalPrequantale.dom _ _ M.toModalPrequantale A = 1 := by
    have hne : @ModalPrequantale.dom _ _ M.toModalPrequantale A ≠ ⊥ := fun h ↦ by
      have hle := @ModalPrequantale.le_dom_mul _ _ M.toModalPrequantale A
      rw [h, hmul, NonUnitalPrequantale.bot_mul] at hle
      exact hle (rfl : a ∈ A.toSet)
    have hle1 : @ModalPrequantale.dom _ _ M.toModalPrequantale A ≤ 1 := by
      have hle := @ModalPrequantale.dom_le_one _ _ M.toModalPrequantale A
      rwa [hone] at hle
    have hneS : (@ModalPrequantale.dom _ _ M.toModalPrequantale A).toSet.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h ↦ hne (PowQuantale.ext (by simpa using h))
    obtain ⟨x, hx⟩ := hneS
    have hxe : x = e := by
      have := hle1 hx; rwa [PowQuantale.toSet_one, hlu, Set.mem_singleton_iff] at this
    exact le_antisymm hle1 fun y hy ↦ by
      rw [PowQuantale.toSet_one, hlu, Set.mem_singleton_iff] at hy; exact hy ▸ hxe ▸ hx
  have hloc := @ModalQuantale.dom_locality _ _ M A A
  change @ModalPrequantale.dom _ _ M.toModalPrequantale
      (@HMul.hMul _ _ _ (@instHMul _ M.toModalPrequantale.toMul)
        A (@ModalPrequantale.dom _ _ M.toModalPrequantale A)) =
    @ModalPrequantale.dom _ _ M.toModalPrequantale
      (@HMul.hMul _ _ _ (@instHMul _ M.toModalPrequantale.toMul) A A) at hloc
  rw [hdm, hmul, hmul, mul_one, hAA,
    @ModalPrequantale.dom_bot _ _ M.toModalPrequantale, hdm] at hloc
  rw [hloc] at he1; exact he1

/-- Thin wrapper viewing any monoid `(M, *, 1)` as a one-object local partial category. -/
@[ext]
structure MonoidCarrier (M : Type u) : Type u where
  /-- Wrap `m : M`. -/ ofMonoid ::
  /-- Underlying element. -/ toMonoid : M
  deriving DecidableEq

namespace MonoidCarrier

/-- Equivalence `MonoidCarrier M ≃ M`. -/
def equiv (M : Type u) : MonoidCarrier M ≃ M := ⟨toMonoid, ofMonoid, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Singleton-valued multiplication on `MonoidCarrier M`. -/
instance instMultimagma {M : Type u} [Mul M] : Multimagma (MonoidCarrier M) where
  mcomp x y := {ofMonoid (x.toMonoid * y.toMonoid)}

@[simp]
lemma mem_mcomp_iff {M : Type u} [Mul M] {x y z : MonoidCarrier M} :
    z ∈ mcomp x y ↔ z = ofMonoid (x.toMonoid * y.toMonoid) := by rfl

/-- Multisemigroup structure on `MonoidCarrier M`. -/
instance instMultisemigroup {M : Type u} [Semigroup M] : Multisemigroup (MonoidCarrier M) where
  mcomp_assoc a b c := by
    ext z; simp [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, mul_assoc]

/-- $\ell r$-multimagma structure on `MonoidCarrier M`. -/
instance instLRMultimagma {M : Type u} [Monoid M] : LRMultimagma (MonoidCarrier M) where
  leftMap _ := ofMonoid 1
  rightMap _ := ofMonoid 1
  defined_imp_right_eq_left _ _ _ := rfl
  leftMap_mcomp_self x := by ext z; simp [MonoidCarrier.ext_iff]
  self_mcomp_rightMap x := by ext z; simp [MonoidCarrier.ext_iff]

@[simp]
private lemma leftMap_eq {M : Type u} [Monoid M] (x : MonoidCarrier M) :
    leftMap x = ofMonoid 1 := by rfl

/-- $\ell r$-multisemigroup structure on `MonoidCarrier M`. -/
instance instLRMultisemigroup {M : Type u} [Monoid M] : LRMultisemigroup (MonoidCarrier M) := {}

/-- Local $\ell r$-multisemigroup structure on `MonoidCarrier M` for any monoid `M`. -/
instance instLocalLRMultisemigroup {M : Type u} [Monoid M] :
    LocalLRMultisemigroup (MonoidCarrier M) where
  lr_local := isLRLocal_iff.mpr fun x y _ ↦
    defined_iff.mpr ⟨ofMonoid (x.toMonoid * y.toMonoid), rfl⟩

/-- Partiality of `MonoidCarrier M`. -/
theorem isPartialOp (M : Type u) [Monoid M] : IsPartialOp (MonoidCarrier M) := by
  rw [isPartialOp_iff]; intro x y _ h₁ _ h₂; exact h₁.trans h₂.symm

/-- Totality (single-valuedness) of `MonoidCarrier M`. -/
theorem isTotalSingleOp (M : Type u) [Monoid M] : IsTotalSingleOp (MonoidCarrier M) := by
  rw [isTotalSingleOp_iff]; intro x y; exact ⟨ofMonoid (x.toMonoid * y.toMonoid), rfl⟩

/-- `leftUnits (MonoidCarrier M) = {ofMonoid 1}`. -/
theorem leftUnits_eq (M : Type u) [Monoid M] :
    leftUnits (MonoidCarrier M) = {ofMonoid 1} := by
  ext x; simp [mem_leftUnits_iff, eq_comm]

/-- Multimonoid structure on `MonoidCarrier M` with unique unit `ofMonoid 1`. -/
instance instMultimonoid {M : Type u} [Monoid M] : Multimonoid (MonoidCarrier M) where
  toMultisemigroup := instMultisemigroup
  units := {ofMonoid 1}
  units_mcompLeft x := Set.ext fun z ↦ by
    simp [MonoidCarrier.ext_iff, eq_comm]
  mcompLeft_units x := Set.ext fun z ↦ by
    simp [MonoidCarrier.ext_iff, eq_comm]

end MonoidCarrier

/-- The two-element idempotent monoid `{one, a}` with `a * a = a`. -/
inductive TwoElemMonoid : Type
  | /-- Identity `1`. -/ one
  | /-- Idempotent `a`. -/ a
  deriving DecidableEq

namespace TwoElemMonoid

/-- Binary multiplication on `TwoElemMonoid` with `a * a = a`. -/
def mul : TwoElemMonoid → TwoElemMonoid → TwoElemMonoid
  | .one, y => y | x, .one => x | .a, .a => .a

/-- Monoid instance on `TwoElemMonoid` with `a * a = a`. -/
instance instMonoid : Monoid TwoElemMonoid where
  one := .one; mul := mul
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl

/-- In `MonoidCarrier TwoElemMonoid`, `a ⊙ a = {a}`. -/
theorem mcomp_a_a :
    mcomp (MonoidCarrier.ofMonoid TwoElemMonoid.a) (MonoidCarrier.ofMonoid TwoElemMonoid.a) =
      {MonoidCarrier.ofMonoid TwoElemMonoid.a} := by
  change ({MonoidCarrier.ofMonoid (TwoElemMonoid.a * TwoElemMonoid.a)} : Set _) = _
  rfl

end TwoElemMonoid

/-- The two-element broken monoid `{one, a}` with partial composition `a ⊙ a = ∅`. -/
inductive BrokenMon : Type
  | /-- Identity `1`. -/ one
  | /-- Element `a` with `a ⊙ a = ∅`. -/ a
  deriving DecidableEq

namespace BrokenMon

/-- Partial composition on `BrokenMon`: `1` is a two-sided unit and `a ⊙ a = ∅`. -/
def comp : BrokenMon → BrokenMon → Set BrokenMon
  | .one, y => {y} | x, .one => {x} | .a, .a => ∅

/-- Multimagma structure on `BrokenMon`. -/
instance instMultimagma : Multimagma BrokenMon where
  mcomp := comp

/-- Multisemigroup structure on `BrokenMon`. -/
instance instMultisemigroup : Multisemigroup BrokenMon where
  mcomp_assoc x y z := by
    ext w; cases x <;> cases y <;> cases z <;> cases w <;> simp [mcomp, comp]

/-- $\ell r$-multimagma structure on `BrokenMon`. -/
instance instLRMultimagma : LRMultimagma BrokenMon where
  leftMap _ := .one
  rightMap _ := .one
  defined_imp_right_eq_left _ _ _ := rfl
  leftMap_mcomp_self x := by cases x <;> rfl
  self_mcomp_rightMap x := by cases x <;> rfl

@[simp]
private lemma leftMap_eq (x : BrokenMon) : leftMap x = .one := by rfl

/-- $\ell r$-multisemigroup structure on `BrokenMon`. -/
instance instLRMultisemigroup : LRMultisemigroup BrokenMon := {}

/-- Partiality of `BrokenMon`. -/
theorem isPartialOp : IsPartialOp BrokenMon := by
  rw [isPartialOp_iff]; intro x y; cases x <;> cases y <;> simp [mcomp, comp]

/-- $\ell r$-locality fails in `BrokenMon`. -/
theorem not_isLRLocal : ¬ IsLRLocal BrokenMon := by
  rw [isLRLocal_iff]; intro h
  rcases defined_iff.mp (h (x := .a) (y := .a) rfl) with ⟨z, hz⟩; cases hz

/-- Weakly local modal quantale structure on `PowQuantale BrokenMon`. -/
@[instance_reducible]
noncomputable def powQuantaleWeaklyLocal : WeaklyLocalModalQuantale (PowQuantale BrokenMon) :=
  inferInstance

/-- For `A = {a}` in `PowQuantale BrokenMon`, `powDom (A * powDom A) ≠ powDom (A * A)`. -/
theorem powDom_locality_ne :
    let A : PowQuantale BrokenMon := .ofSet {.a}
    PowQuantale.powDom (A * PowQuantale.powDom A) ≠ PowQuantale.powDom (A * A) := by
  intro A h
  have h1 : PowQuantale.powDom (A * PowQuantale.powDom A) = 1 := by
    apply PowQuantale.ext; ext x; cases x <;> simp [A, mcomp, comp]
  have h2 : PowQuantale.powDom (A * A) = ⊥ := by
    apply PowQuantale.ext; ext x; cases x <;> simp [A, mcomp, comp]
  rw [h1, h2] at h
  have hmem : BrokenMon.one ∈ (1 : PowQuantale BrokenMon).toSet := by simp [mem_leftUnits_iff]
  rw [h] at hmem; simp at hmem

/-- `PowQuantale BrokenMon` admits no `ModalQuantale` extending
`PowQuantale.instUnitalQuantale`. -/
theorem not_modalQuantale :
    ∀ (M : ModalQuantale (PowQuantale BrokenMon)),
      M.toUnitalQuantale = PowQuantale.instUnitalQuantale → False :=
  not_modalQuantale_of_singleton_unit (e := .one) (a := .a)
    (by ext x; cases x <;> simp [mem_leftUnits_iff]) rfl

end BrokenMon

/-! ### 3. Elgot Matrix Theories -/

/-- Heterogeneous matrix carrier `⋃_{m, n} S^{m × n}` forming Elgot's matrix theory. -/
structure ElgotMatrix (S : Type u) : Type u where
  /-- Row count. -/ rows : ℕ
  /-- Column count. -/ cols : ℕ
  /-- Matrix entries. -/ mat : Matrix (Fin rows) (Fin cols) S

namespace ElgotMatrix

/-- Extensionality for `ElgotMatrix S`. -/
@[ext]
theorem ext {S : Type u} {A B : ElgotMatrix S} (hr : A.rows = B.rows) (hc : A.cols = B.cols)
    (hm : HEq A.mat B.mat) : A = B := by
  cases A; cases B; cases hr; cases hc; cases hm; rfl

/-- Partial matrix multiplication on `ElgotMatrix S`. -/
instance instMultimagma {S : Type u} [Semiring S] : Multimagma (ElgotMatrix S) where
  mcomp A B :=
    {C : ElgotMatrix S | ∃ h : A.cols = B.rows, C = ⟨A.rows, B.cols, A.mat * (h.symm ▸ B.mat)⟩}

@[simp]
lemma mem_mcomp_iff {S : Type u} [Semiring S] {A B C : ElgotMatrix S} :
    C ∈ mcomp A B ↔ ∃ h : A.cols = B.rows, C = ⟨A.rows, B.cols, A.mat * (h.symm ▸ B.mat)⟩ := by
  rfl

/-- Multisemigroup structure on `ElgotMatrix S`. -/
instance instMultisemigroup {S : Type u} [Semiring S] : Multisemigroup (ElgotMatrix S) where
  mcomp_assoc A B C := by
    ext D; simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, mem_mcomp_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨U, ⟨hab, rfl⟩, hbc, rfl⟩
      refine ⟨⟨B.rows, C.cols, B.mat * (hbc.symm ▸ C.mat)⟩, ⟨hbc, rfl⟩, hab, ?_⟩
      cases A; cases B; cases C; dsimp at hab hbc; subst hab hbc
      exact ElgotMatrix.ext rfl rfl (heq_of_eq (Matrix.mul_assoc _ _ _))
    · rintro ⟨V, ⟨hbc, rfl⟩, hab, rfl⟩
      refine ⟨⟨A.rows, B.cols, A.mat * (hab.symm ▸ B.mat)⟩, ⟨hab, rfl⟩, hbc, ?_⟩
      cases A; cases B; cases C; dsimp at hab hbc; subst hab hbc
      exact ElgotMatrix.ext rfl rfl (heq_of_eq (Matrix.mul_assoc _ _ _).symm)

/-- $\ell r$-multimagma structure on `ElgotMatrix S` with `ℓ(A) = I_m`, `r(A) = I_n`. -/
instance instLRMultimagma {S : Type u} [Semiring S] : LRMultimagma (ElgotMatrix S) where
  leftMap A := ⟨A.rows, A.rows, 1⟩
  rightMap A := ⟨A.cols, A.cols, 1⟩
  defined_imp_right_eq_left A B h := by
    rcases defined_iff.mp h with ⟨_, hab, _⟩
    cases A; cases B; dsimp at hab; subst hab; rfl
  leftMap_mcomp_self A := Set.ext fun C ↦ by
    rw [mem_mcomp_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨h, hc⟩ ↦ ?_, fun hc ↦ ⟨rfl, ?_⟩⟩
    · subst hc; cases Subsingleton.elim h rfl; simp
    · rw [hc]; exact ElgotMatrix.ext rfl rfl (heq_of_eq (Matrix.one_mul A.mat).symm)
  self_mcomp_rightMap A := Set.ext fun C ↦ by
    rw [mem_mcomp_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨h, hc⟩ ↦ ?_, fun hc ↦ ⟨rfl, ?_⟩⟩
    · subst hc; cases Subsingleton.elim h rfl; simp
    · rw [hc]; exact ElgotMatrix.ext rfl rfl (heq_of_eq (Matrix.mul_one A.mat).symm)

/-- $\ell r$-multisemigroup structure on `ElgotMatrix S`. -/
instance instLRMultisemigroup {S : Type u} [Semiring S] : LRMultisemigroup (ElgotMatrix S) := {}

/-- Local $\ell r$-multisemigroup structure on `ElgotMatrix S`. -/
instance instLocalLRMultisemigroup {S : Type u} [Semiring S] :
    LocalLRMultisemigroup (ElgotMatrix S) where
  lr_local := isLRLocal_iff.mpr fun A B h ↦ by
    have hab : A.cols = B.rows := congrArg ElgotMatrix.rows h
    exact defined_iff.mpr ⟨⟨A.rows, B.cols, A.mat * (hab.symm ▸ B.mat)⟩, hab, rfl⟩

/-- Partiality of `ElgotMatrix S`. -/
theorem isPartialOp (S : Type u) [Semiring S] : IsPartialOp (ElgotMatrix S) := by
  rw [isPartialOp_iff]; rintro A B _ ⟨h₁, rfl⟩ _ ⟨h₂, rfl⟩; cases Subsingleton.elim h₁ h₂; rfl

/-- Explicit left identity formula `leftMap ⟨m, n, M⟩ = ⟨m, m, 1⟩`. -/
@[simp]
theorem leftMap_mk {S : Type u} [Semiring S] (m n : ℕ) (M : Matrix (Fin m) (Fin n) S) :
    leftMap (⟨m, n, M⟩ : ElgotMatrix S) = ⟨m, m, 1⟩ := by rfl

/-- Explicit right identity formula `rightMap ⟨m, n, M⟩ = ⟨n, n, 1⟩`. -/
@[simp]
theorem rightMap_mk {S : Type u} [Semiring S] (m n : ℕ) (M : Matrix (Fin m) (Fin n) S) :
    rightMap (⟨m, n, M⟩ : ElgotMatrix S) = ⟨n, n, 1⟩ := by rfl

end ElgotMatrix

end Papers.arxiv_2105_00188
