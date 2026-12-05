module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostia Chardonnet, Louis Lemonnier, Benoît
   Valiron, "Categorical Semantics of Reversible Pattern-Matching", arXiv:2109.05837,
   https://arxiv.org/abs/2109.05837, DOI: https://doi.org/10.4204/EPTCS.351.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.PEquiv
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Category
public import Papers.arxiv_2109_05837.InverseCategory
public import Papers.arxiv_2109_05837.PatternMatching
public import Papers.arxiv_2109_05837.RigCategory

import Mathlib.Logic.Equiv.Sum

/-!
# The Category `PInj` and Kastl's Representation Theorem (`arXiv:2109.05837`, Section 2.2)

This module constructs the canonical join inverse rig category `PInj` of sets (types) and
partial injective functions (`PEquiv`), its set-universe variant `PInjSet`, and proves
Kastl's representation theorem (`th:kastl`, Kastl 1979) unconditionally under standard
Lean axioms.

## Main definitions

- `PInj`, `PInjHom`: category of types in `Type u` and partial bijections (`PEquiv`),
  equipped with `RestrictionCategory`, `InverseCategory`, `JoinInverseCategory`,
  `MonoidalCategory`, `SymmetricCategory`, `DisjointnessTensor`, and `JoinInverseRigCategory`
  instances.
- `PInjSet`, `PInjSetHom`: category of subsets of a universe type `U` and partial bijections.
- `ConcreteSubcategory`, `StrictCatIso`: subcategories and strict isomorphisms of categories.
- `kastlFunctor`: faithful restriction/inverse functor `C ⥤ PInj.{v}` for any locally small
  inverse category `C`.
- `KastlSubcat`: concrete subcategory of `PInjSet (Σ A : C, KastlObj A)` strictly isomorphic
  to `C`.

## Main results

- `pinj_id1_ne_zero`, `pinj_id1_snd`, `pinj_id1_lnd`: non-degeneracy and strong/linear
  non-decomposability of `𝟙 (𝟙_ PInj)`.
- `kastlFunctor_faithful`, `kastlFunctor_isRestrictionFunctor`: faithfulness and restriction
  preservation of `kastlFunctor : C ⥤ PInj.{v}` for arbitrary locally small inverse categories.
- `kastl_iso_subcategory`: Theorem `th:kastl` — every locally small inverse category is
  strictly isomorphic to a concrete subcategory of `PInjSet`.
-/

public section

namespace Papers.arxiv_2109_05837

open CategoryTheory MonoidalCategory

universe u v v' w

/-! ### The Join Inverse Rig Category `PInj` -/

/-- The category `PInj` of sets (types in `Type u`) and partial injective functions (`PEquiv`). -/
structure PInj : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u

/-- Morphisms in `PInj`: partial bijections (`PEquiv`) between carrier types. -/
@[ext] structure PInjHom (A B : PInj.{u}) : Type u where
  /-- Underlying partial bijection. -/
  toPEquiv : A.carrier ≃. B.carrier

instance (A B : PInj.{u}) : FunLike (PInjHom A B) A.carrier (Option B.carrier) where
  coe f := f.toPEquiv
  coe_injective f g h := by
    cases f; cases g
    congr 1
    exact PEquiv.ext (congrFun h)

theorem PInjHom.ext_apply {A B : PInj.{u}} {f g : PInjHom A B}
    (h : ∀ a, f.toPEquiv a = g.toPEquiv a) : f = g :=
  PInjHom.ext (PEquiv.ext h)

instance : Category.{u} PInj.{u} where
  Hom A B := PInjHom A B
  id A := ⟨PEquiv.refl A.carrier⟩
  comp f g := ⟨f.toPEquiv.trans g.toPEquiv⟩
  id_comp f := PInjHom.ext (PEquiv.refl_trans f.toPEquiv)
  comp_id f := PInjHom.ext (PEquiv.trans_refl f.toPEquiv)
  assoc f g h := PInjHom.ext (PEquiv.trans_assoc f.toPEquiv g.toPEquiv h.toPEquiv)

@[simp] theorem pinj_id_toPEquiv (A : PInj.{u}) :
    (𝟙 A : PInjHom A A).toPEquiv = PEquiv.refl A.carrier := rfl

@[simp] theorem pinj_comp_toPEquiv {A B D : PInj.{u}} (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).toPEquiv = f.toPEquiv.trans g.toPEquiv := rfl

@[simp] theorem pinj_id_apply (A : PInj.{u}) (a : A.carrier) :
    (𝟙 A : PInjHom A A).toPEquiv a = some a := rfl

/-- Pointwise evaluation of composition in `PInj`. -/
theorem pinj_comp_apply {A B D : PInj.{u}} (f : A ⟶ B) (g : B ⟶ D) (a : A.carrier) :
    (f ≫ g).toPEquiv a = (f.toPEquiv a).bind g.toPEquiv := rfl

instance : RestrictionCategory PInj.{u} where
  res f := ⟨f.toPEquiv.trans f.toPEquiv.symm⟩
  res_comp_self f := PInjHom.ext_apply fun a ↦ by
    change ((f.toPEquiv a).bind f.toPEquiv.symm).bind f.toPEquiv = f.toPEquiv a
    cases h : f.toPEquiv a with
    | none => rfl
    | some b =>
      have hsym : f.toPEquiv.symm b = some a := (PEquiv.eq_some_iff f.toPEquiv).mpr h
      simp [hsym, h]
  res_comm f g := PInjHom.ext_apply fun a ↦ by
    change ((f.toPEquiv a).bind f.toPEquiv.symm).bind
        (fun x ↦ (g.toPEquiv x).bind g.toPEquiv.symm) =
      ((g.toPEquiv a).bind g.toPEquiv.symm).bind
        (fun x ↦ (f.toPEquiv x).bind f.toPEquiv.symm)
    cases hf : f.toPEquiv a with
    | none =>
      cases hg : g.toPEquiv a with
      | none => rfl
      | some c =>
        have hgs : g.toPEquiv.symm c = some a := (PEquiv.eq_some_iff g.toPEquiv).mpr hg
        simp [hgs, hf]
    | some b =>
      have hfs : f.toPEquiv.symm b = some a := (PEquiv.eq_some_iff f.toPEquiv).mpr hf
      cases hg : g.toPEquiv a with
      | none => simp [hfs, hg]
      | some c =>
        have hgs : g.toPEquiv.symm c = some a := (PEquiv.eq_some_iff g.toPEquiv).mpr hg
        simp [hfs, hgs, hf, hg]
  res_comp_res f g := PInjHom.ext_apply fun a ↦ by
    change ((((g.toPEquiv a).bind g.toPEquiv.symm).bind f.toPEquiv).bind
        (fun y ↦ (f.toPEquiv.symm y).bind
          (fun x ↦ (g.toPEquiv.symm.symm x).bind g.toPEquiv.symm))) =
      ((g.toPEquiv a).bind g.toPEquiv.symm).bind
        (fun x ↦ (f.toPEquiv x).bind f.toPEquiv.symm)
    cases hg : g.toPEquiv a with
    | none => rfl
    | some c =>
      have hgs : g.toPEquiv.symm c = some a := (PEquiv.eq_some_iff g.toPEquiv).mpr hg
      cases hf : f.toPEquiv a with
      | none => simp [hgs, hf]
      | some b =>
        have hfs : f.toPEquiv.symm b = some a := (PEquiv.eq_some_iff f.toPEquiv).mpr hf
        simp [hgs, hf, hfs, hg]
  comp_res f h := PInjHom.ext_apply fun a ↦ by
    change (f.toPEquiv a).bind (fun b ↦ (h.toPEquiv b).bind h.toPEquiv.symm) =
      (((f.toPEquiv a).bind h.toPEquiv).bind
        (fun d ↦ (h.toPEquiv.symm d).bind f.toPEquiv.symm)).bind f.toPEquiv
    cases hf : f.toPEquiv a with
    | none => rfl
    | some b =>
      have hfs : f.toPEquiv.symm b = some a := (PEquiv.eq_some_iff f.toPEquiv).mpr hf
      cases hh : h.toPEquiv b with
      | none => simp [hh]
      | some d =>
        have hhs : h.toPEquiv.symm d = some b := (PEquiv.eq_some_iff h.toPEquiv).mpr hh
        simp only [Option.bind_some, hh, hhs, hfs, hf]

instance : InverseCategory PInj.{u} where
  pinv f := ⟨f.toPEquiv.symm⟩
  comp_pinv _ := rfl
  pinv_comp f := PInjHom.ext <| by
    change f.toPEquiv.symm.trans f.toPEquiv = f.toPEquiv.symm.trans f.toPEquiv.symm.symm
    rw [PEquiv.symm_symm]

@[simp] theorem pinj_pinv_toPEquiv {A B : PInj.{u}} (f : A ⟶ B) :
    (pinv f).toPEquiv = f.toPEquiv.symm := rfl

theorem pinj_res_apply {A B : PInj.{u}} (f : A ⟶ B) (a : A.carrier) :
    (res f).toPEquiv a = if (f.toPEquiv a).isSome then some a else none := by
  change (f.toPEquiv.trans f.toPEquiv.symm) a = _
  cases h : f.toPEquiv a with
  | none => simp [PEquiv.trans, h]
  | some b =>
    have hs : f.toPEquiv.symm b = some a := (PEquiv.eq_some_iff f.toPEquiv).mpr h
    simp [PEquiv.trans, h, hs]

theorem pinj_resLE_iff {A B : PInj.{u}} {f g : A ⟶ B} :
    ResLE f g ↔ ∀ a b, f.toPEquiv a = some b → g.toPEquiv a = some b := by
  rw [resLE_iff]
  constructor
  · intro hle a b hab
    have h1 := congrArg (fun k : A ⟶ B ↦ k.toPEquiv a) hle
    simp only [pinj_comp_apply, pinj_res_apply, hab, Option.isSome_some, ↓reduceIte,
      Option.bind_some] at h1
    exact h1
  · intro h
    refine PInjHom.ext_apply fun a ↦ ?_
    simp only [pinj_comp_apply, pinj_res_apply]
    cases hf : f.toPEquiv a with
    | none => simp
    | some b =>
      simp only [Option.isSome_some, ↓reduceIte, Option.bind_some]
      exact h a b hf

theorem pinj_resCompat_iff {A B : PInj.{u}} {f g : A ⟶ B} :
    ResCompat f g ↔ ∀ a b₁ b₂, f.toPEquiv a = some b₁ → g.toPEquiv a = some b₂ → b₁ = b₂ := by
  rw [resCompat_iff]
  constructor
  · intro hc a b₁ b₂ hf hg
    have h1 := congrArg (fun k : A ⟶ B ↦ k.toPEquiv a) hc
    simp only [pinj_comp_apply, pinj_res_apply, hf, hg, Option.isSome_some, ↓reduceIte,
      Option.bind_some, Option.some.injEq] at h1
    exact h1
  · intro h
    refine PInjHom.ext_apply fun a ↦ ?_
    simp only [pinj_comp_apply, pinj_res_apply]
    cases hf : f.toPEquiv a with
    | none =>
      cases hg : g.toPEquiv a with
      | none => simp
      | some b₂ => simp [hf]
    | some b₁ =>
      cases hg : g.toPEquiv a with
      | none => simp [hg]
      | some b₂ =>
        simp only [Option.isSome_some, ↓reduceIte, Option.bind_some]
        rw [hf, hg, h a b₁ b₂ hf hg]

/-- Join of an inverse-compatible set of morphisms in `PInj`. -/
noncomputable def pinjSJoin {A B : PInj.{u}} (S : Set (A ⟶ B)) (hS : SetInvCompat S) :
    A ⟶ B := by
  classical
  have hS' := (setInvCompat_iff S).mp hS
  refine ⟨{
    toFun := fun a ↦
      if h : ∃ f ∈ S, (f.toPEquiv a).isSome then (h.choose).toPEquiv a else none
    invFun := fun b ↦
      if h : ∃ f ∈ S, (f.toPEquiv.symm b).isSome then (h.choose).toPEquiv.symm b else none
    inv := ?_ }⟩
  intro a b
  constructor
  · intro hinv
    split_ifs at hinv with hb
    obtain ⟨hfS, _⟩ := hb.choose_spec
    have hfa : (hb.choose).toPEquiv a = some b := (PEquiv.eq_some_iff hb.choose.toPEquiv).mp hinv
    have ha : ∃ f ∈ S, (f.toPEquiv a).isSome := ⟨hb.choose, hfS, by simp [hfa]⟩
    simp only [ha, ↓reduceDIte]
    obtain ⟨hgS, hgSome⟩ := ha.choose_spec
    cases hga : (ha.choose).toPEquiv a with
    | none => simp [hga] at hgSome
    | some b' =>
      have hc := ((invCompat_iff _ _).mp (hS' ha.choose hgS hb.choose hfS)).1
      rw [(pinj_resCompat_iff.mp hc) a b' b hga hfa]
  · intro hto
    split_ifs at hto with ha
    obtain ⟨hfS, _⟩ := ha.choose_spec
    have hfb : (ha.choose).toPEquiv.symm b = some a :=
      (PEquiv.eq_some_iff ha.choose.toPEquiv).mpr hto
    have hb : ∃ f ∈ S, (f.toPEquiv.symm b).isSome := ⟨ha.choose, hfS, by simp [hfb]⟩
    simp only [hb, ↓reduceDIte]
    obtain ⟨hgS, hgSome⟩ := hb.choose_spec
    cases hgb : (hb.choose).toPEquiv.symm b with
    | none => simp [hgb] at hgSome
    | some a' =>
      have hc := ((invCompat_iff _ _).mp (hS' hb.choose hgS ha.choose hfS)).2
      rw [(pinj_resCompat_iff.mp hc) b a' a hgb hfb]

theorem pinjSJoin_eq_some_iff {A B : PInj.{u}} {S : Set (A ⟶ B)} (hS : SetInvCompat S)
    (a : A.carrier) (b : B.carrier) :
    (pinjSJoin S hS).toPEquiv a = some b ↔ ∃ f ∈ S, f.toPEquiv a = some b := by
  classical
  have hS' := (setInvCompat_iff S).mp hS
  constructor
  · intro h
    change (if h : ∃ f ∈ S, (f.toPEquiv a).isSome then (h.choose).toPEquiv a else none) = some b
      at h
    split_ifs at h with ha
    exact ⟨ha.choose, ha.choose_spec.1, h⟩
  · rintro ⟨f, hfS, hfa⟩
    change (if h : ∃ f ∈ S, (f.toPEquiv a).isSome then (h.choose).toPEquiv a else none) = some b
    have ha : ∃ g ∈ S, (g.toPEquiv a).isSome := ⟨f, hfS, by simp [hfa]⟩
    simp only [ha, ↓reduceDIte]
    obtain ⟨hgS, hgSome⟩ := ha.choose_spec
    cases hga : (ha.choose).toPEquiv a with
    | none => simp [hga] at hgSome
    | some b' =>
      have hc := ((invCompat_iff _ _).mp (hS' ha.choose hgS f hfS)).1
      rw [(pinj_resCompat_iff.mp hc) a b' b hga hfa]

noncomputable instance : JoinInverseCategory PInj.{u} where
  sJoin := pinjSJoin
  le_sJoin hS s hs := pinj_resLE_iff.mpr fun a b hab ↦
    (pinjSJoin_eq_some_iff hS a b).mpr ⟨s, hs, hab⟩
  sJoin_le hS t ht := pinj_resLE_iff.mpr fun a b hab ↦ by
    rcases (pinjSJoin_eq_some_iff hS a b).mp hab with ⟨s, hs, hsab⟩
    exact pinj_resLE_iff.mp (ht s hs) a b hsab
  res_sJoin {A B} S hS := PInjHom.ext_apply fun a ↦ Option.ext fun a' ↦ by
    rw [pinj_res_apply, pinjSJoin_eq_some_iff]
    constructor
    · intro h
      split_ifs at h with hsome
      injection h with ha'
      subst ha'
      cases hj : (pinjSJoin S hS).toPEquiv a with
      | none => simp [hj] at hsome
      | some b =>
        rcases (pinjSJoin_eq_some_iff hS a b).mp hj with ⟨f, hfS, hfa⟩
        exact ⟨res f, ⟨f, hfS, rfl⟩, by simp [pinj_res_apply, hfa]⟩
    · rintro ⟨_, ⟨f, hfS, rfl⟩, hra⟩
      rw [pinj_res_apply] at hra
      split_ifs at hra with hfsome
      injection hra with ha'
      subst ha'
      cases hfa : f.toPEquiv a with
      | none => simp [hfa] at hfsome
      | some b =>
        have hj : (pinjSJoin S hS).toPEquiv a = some b :=
          (pinjSJoin_eq_some_iff hS a b).mpr ⟨f, hfS, hfa⟩
        simp [hj]
  sJoin_comp {A B D} S hS f := PInjHom.ext_apply fun a ↦ Option.ext fun d ↦ by
    change (pinjSJoin S hS ≫ f).toPEquiv a = some d ↔
      (pinjSJoin ((· ≫ f) '' S) (setInvCompat_comp_right f hS)).toPEquiv a = some d
    rw [pinj_comp_apply, Option.bind_eq_some_iff, pinjSJoin_eq_some_iff]
    constructor
    · rintro ⟨b, hjb, hfd⟩
      rcases (pinjSJoin_eq_some_iff hS a b).mp hjb with ⟨s, hsS, hsab⟩
      exact ⟨s ≫ f, ⟨s, hsS, rfl⟩, by
        rw [pinj_comp_apply, hsab, Option.bind_some, hfd]⟩
    · rintro ⟨_, ⟨s, hsS, rfl⟩, hkd⟩
      rw [pinj_comp_apply, Option.bind_eq_some_iff] at hkd
      rcases hkd with ⟨b, hsab, hfd⟩
      exact ⟨b, (pinjSJoin_eq_some_iff hS a b).mpr ⟨s, hsS, hsab⟩, hfd⟩
  comp_sJoin {A B D} g S hS := PInjHom.ext_apply fun d ↦ Option.ext fun b ↦ by
    change (g ≫ pinjSJoin S hS).toPEquiv d = some b ↔
      (pinjSJoin ((g ≫ ·) '' S) (setInvCompat_comp_left g hS)).toPEquiv d = some b
    rw [pinj_comp_apply, Option.bind_eq_some_iff, pinjSJoin_eq_some_iff]
    constructor
    · rintro ⟨a, hga, hjb⟩
      rcases (pinjSJoin_eq_some_iff hS a b).mp hjb with ⟨s, hsS, hsab⟩
      exact ⟨g ≫ s, ⟨s, hsS, rfl⟩, by
        rw [pinj_comp_apply, hga, Option.bind_some, hsab]⟩
    · rintro ⟨_, ⟨s, hsS, rfl⟩, hkb⟩
      rw [pinj_comp_apply, Option.bind_eq_some_iff] at hkb
      rcases hkb with ⟨a, hga, hsab⟩
      exact ⟨a, hga, (pinjSJoin_eq_some_iff hS a b).mpr ⟨s, hsS, hsab⟩⟩

theorem pinj_sJoin_eq_some_iff {A B : PInj.{u}} {S : Set (A ⟶ B)} (hS : SetInvCompat S)
    (a : A.carrier) (b : B.carrier) :
    (sJoin S hS).toPEquiv a = some b ↔ ∃ f ∈ S, f.toPEquiv a = some b :=
  pinjSJoin_eq_some_iff hS a b

theorem pinj_zeroHom_apply (A B : PInj.{u}) (a : A.carrier) :
    (zeroHom A B).toPEquiv a = none := by
  rw [zeroHom_eq_sJoin]
  cases h : (sJoin (∅ : Set (A ⟶ B)) setInvCompat_empty).toPEquiv a with
  | none => rfl
  | some b =>
    rcases (pinj_sJoin_eq_some_iff setInvCompat_empty a b).mp h with ⟨_, hf, _⟩
    exact False.elim hf

theorem pinj_binJoin_eq_some_iff {A B : PInj.{u}} {f g : A ⟶ B} (h : InvCompat f g)
    (a : A.carrier) (b : B.carrier) :
    (binJoin f g h).toPEquiv a = some b ↔ f.toPEquiv a = some b ∨ g.toPEquiv a = some b := by
  have heq : sJoin {f, g} (setInvCompat_pair h) = binJoin f g h := by
    refine sJoin_eq_of_isLUB (setInvCompat_pair h) ?_ ?_
    · intro s hs
      rcases hs with rfl | rfl
      · exact le_binJoin_left h
      · exact le_binJoin_right h
    · intro t ht
      exact binJoin_le h (ht f (Set.mem_insert f {g}))
        (ht g (Set.mem_insert_of_mem f (Set.mem_singleton g)))
  rw [← heq, pinj_sJoin_eq_some_iff]
  simp

/-- Cartesian product of two partial bijections. -/
def pequivProdMap {α₁ β₁ α₂ β₂ : Type u} (f : α₁ ≃. β₁) (g : α₂ ≃. β₂) :
    (α₁ × α₂) ≃. (β₁ × β₂) where
  toFun p := (f p.1).bind fun b₁ ↦ (g p.2).map fun b₂ ↦ (b₁, b₂)
  invFun q := (f.symm q.1).bind fun a₁ ↦ (g.symm q.2).map fun a₂ ↦ (a₁, a₂)
  inv p q := by
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff]
    constructor
    · rintro ⟨a₁, ha₁, a₂, ha₂, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨q.1, (PEquiv.eq_some_iff f).mp ha₁, q.2, (PEquiv.eq_some_iff g).mp ha₂, rfl⟩
    · rintro ⟨b₁, hb₁, b₂, hb₂, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      exact ⟨p.1, (PEquiv.eq_some_iff f).mpr hb₁, p.2, (PEquiv.eq_some_iff g).mpr hb₂, rfl⟩

@[simp] theorem pequivProdMap_apply {α₁ β₁ α₂ β₂ : Type u} (f : α₁ ≃. β₁) (g : α₂ ≃. β₂)
    (p : α₁ × α₂) :
    pequivProdMap f g p = (f p.1).bind fun b₁ ↦ (g p.2).map fun b₂ ↦ (b₁, b₂) := by rfl

/-- Disjoint union of two partial bijections. -/
def pequivSumMap {α₁ β₁ α₂ β₂ : Type u} (f : α₁ ≃. β₁) (g : α₂ ≃. β₂) :
    (α₁ ⊕ α₂) ≃. (β₁ ⊕ β₂) where
  toFun
    | .inl a => (f a).map Sum.inl
    | .inr a => (g a).map Sum.inr
  invFun
    | .inl b => (f.symm b).map Sum.inl
    | .inr b => (g.symm b).map Sum.inr
  inv x y := by
    cases x <;> cases y <;> simp [PEquiv.eq_some_iff]

@[simp] theorem pequivSumMap_inl {α₁ β₁ α₂ β₂ : Type u} (f : α₁ ≃. β₁) (g : α₂ ≃. β₂) (a : α₁) :
    pequivSumMap f g (.inl a) = (f a).map Sum.inl := by rfl

@[simp] theorem pequivSumMap_inr {α₁ β₁ α₂ β₂ : Type u} (f : α₁ ≃. β₁) (g : α₂ ≃. β₂) (a : α₂) :
    pequivSumMap f g (.inr a) = (g a).map Sum.inr := by rfl

/-- Left sum injection as a partial bijection. -/
def pequivInl (α β : Type u) : α ≃. (α ⊕ β) where
  toFun a := some (.inl a)
  invFun
    | .inl a => some a
    | .inr _ => none
  inv a x := by
    cases x <;> simp [eq_comm]

@[simp] theorem pequivInl_apply (α β : Type u) (a : α) :
    pequivInl α β a = some (.inl a) := by rfl

@[simp] theorem pequivInl_symm_inl (α β : Type u) (a : α) :
    (pequivInl α β).symm (.inl a) = some a := by rfl

@[simp] theorem pequivInl_symm_inr (α β : Type u) (b : β) :
    (pequivInl α β).symm (.inr b) = none := by rfl

/-- Right sum injection as a partial bijection. -/
def pequivInr (α β : Type u) : β ≃. (α ⊕ β) where
  toFun b := some (.inr b)
  invFun
    | .inl _ => none
    | .inr b => some b
  inv b x := by
    cases x <;> simp [eq_comm]

@[simp] theorem pequivInr_apply (α β : Type u) (b : β) :
    pequivInr α β b = some (.inr b) := by rfl

@[simp] theorem pequivInr_symm_inl (α β : Type u) (a : α) :
    (pequivInr α β).symm (.inl a) = none := by rfl

@[simp] theorem pequivInr_symm_inr (α β : Type u) (b : β) :
    (pequivInr α β).symm (.inr b) = some b := by rfl

/-- Lift an equivalence `α ≃ β` to an isomorphism in `PInj`. -/
def pinjIsoOfEquiv {A B : PInj.{u}} (e : A.carrier ≃ B.carrier) : A ≅ B where
  hom := ⟨e.toPEquiv⟩
  inv := ⟨e.symm.toPEquiv⟩
  hom_inv_id := PInjHom.ext_apply fun a ↦ by
    change (some (e a)).bind (fun b ↦ some (e.symm b)) = some a
    simp
  inv_hom_id := PInjHom.ext_apply fun b ↦ by
    change (some (e.symm b)).bind (fun a ↦ some (e a)) = some b
    simp

@[simp] theorem pinjIsoOfEquiv_hom_apply {A B : PInj.{u}} (e : A.carrier ≃ B.carrier)
    (a : A.carrier) : (pinjIsoOfEquiv e).hom.toPEquiv a = some (e a) := by rfl

@[simp] theorem pinjIsoOfEquiv_inv_apply {A B : PInj.{u}} (e : A.carrier ≃ B.carrier)
    (b : B.carrier) : (pinjIsoOfEquiv e).inv.toPEquiv b = some (e.symm b) := by rfl

instance : MonoidalCategory PInj.{u} where
  tensorObj A B := ⟨A.carrier × B.carrier⟩
  tensorUnit := ⟨PUnit.{u + 1}⟩
  tensorHom f g := ⟨pequivProdMap f.toPEquiv g.toPEquiv⟩
  whiskerLeft A _ _ g := ⟨pequivProdMap (PEquiv.refl A.carrier) g.toPEquiv⟩
  whiskerRight f B := ⟨pequivProdMap f.toPEquiv (PEquiv.refl B.carrier)⟩
  associator A B D := pinjIsoOfEquiv (Equiv.prodAssoc A.carrier B.carrier D.carrier)
  leftUnitor A := pinjIsoOfEquiv (Equiv.punitProd A.carrier)
  rightUnitor A := pinjIsoOfEquiv (Equiv.prodPUnit A.carrier)
  tensorHom_def := fun f g ↦ PInjHom.ext_apply fun ⟨a, b⟩ ↦ by
    change pequivProdMap f.toPEquiv g.toPEquiv (a, b) =
      (pequivProdMap f.toPEquiv (PEquiv.refl _) (a, b)).bind
        (pequivProdMap (PEquiv.refl _) g.toPEquiv)
    simp only [pequivProdMap_apply, PEquiv.refl_apply]
    cases f.toPEquiv a <;> cases hg : g.toPEquiv b <;> simp [hg]
  id_tensorHom_id := fun _ _ ↦ PInjHom.ext_apply fun ⟨a, b⟩ ↦ by
    change pequivProdMap (PEquiv.refl _) (PEquiv.refl _) (a, b) = some (a, b)
    simp
  tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ PInjHom.ext_apply fun ⟨a, b⟩ ↦ by
    change (pequivProdMap f₁.toPEquiv f₂.toPEquiv (a, b)).bind
        (pequivProdMap g₁.toPEquiv g₂.toPEquiv) =
      pequivProdMap (f₁.toPEquiv.trans g₁.toPEquiv) (f₂.toPEquiv.trans g₂.toPEquiv) (a, b)
    simp only [pequivProdMap_apply, PEquiv.trans]
    cases hf₁ : f₁.toPEquiv a <;> cases hf₂ : f₂.toPEquiv b <;> simp [hf₁, hf₂]
  whiskerLeft_id := fun _ _ ↦ PInjHom.ext_apply fun ⟨a, b⟩ ↦ by
    change pequivProdMap (PEquiv.refl _) (PEquiv.refl _) (a, b) = some (a, b)
    simp
  id_whiskerRight := fun _ _ ↦ PInjHom.ext_apply fun ⟨a, b⟩ ↦ by
    change pequivProdMap (PEquiv.refl _) (PEquiv.refl _) (a, b) = some (a, b)
    simp
  associator_naturality := fun f₁ f₂ f₃ ↦ PInjHom.ext_apply fun ⟨⟨a, b⟩, d⟩ ↦ by
    change (pequivProdMap (pequivProdMap f₁.toPEquiv f₂.toPEquiv) f₃.toPEquiv ((a, b), d)).bind
        (fun x ↦ some (Equiv.prodAssoc _ _ _ x)) =
      (some (Equiv.prodAssoc _ _ _ ((a, b), d))).bind
        (pequivProdMap f₁.toPEquiv (pequivProdMap f₂.toPEquiv f₃.toPEquiv))
    simp only [pequivProdMap_apply, Equiv.prodAssoc_apply, Option.bind_some]
    cases f₁.toPEquiv a <;> cases f₂.toPEquiv b <;> cases f₃.toPEquiv d <;> simp
  leftUnitor_naturality := fun f ↦ PInjHom.ext_apply fun ⟨u, a⟩ ↦ by
    change (pequivProdMap (PEquiv.refl _) f.toPEquiv (u, a)).bind
        (fun x ↦ some (Equiv.punitProd _ x)) =
      (some (Equiv.punitProd _ (u, a))).bind f.toPEquiv
    simp only [pequivProdMap_apply, PEquiv.refl_apply, Equiv.punitProd_apply, Option.bind_some]
    cases f.toPEquiv a <;> simp
  rightUnitor_naturality := fun f ↦ PInjHom.ext_apply fun ⟨a, u⟩ ↦ by
    change (pequivProdMap f.toPEquiv (PEquiv.refl _) (a, u)).bind
        (fun x ↦ some (Equiv.prodPUnit _ x)) =
      (some (Equiv.prodPUnit _ (a, u))).bind f.toPEquiv
    simp only [pequivProdMap_apply, PEquiv.refl_apply, Equiv.prodPUnit_apply, Option.bind_some]
    cases f.toPEquiv a <;> simp
  pentagon := fun _ _ _ _ ↦ PInjHom.ext_apply fun ⟨⟨⟨a, b⟩, c⟩, d⟩ ↦ by rfl
  triangle := fun _ _ ↦ PInjHom.ext_apply fun ⟨⟨a, _⟩, b⟩ ↦ by rfl

instance : SymmetricCategory PInj.{u} where
  braiding A B := pinjIsoOfEquiv (Equiv.prodComm A.carrier B.carrier)
  braiding_naturality_right := fun X _ _ f ↦ PInjHom.ext_apply fun ⟨a, b⟩ ↦ by
    change (pequivProdMap (PEquiv.refl X.carrier) f.toPEquiv (a, b)).bind
        (fun x ↦ some (Equiv.prodComm _ _ x)) =
      (some (Equiv.prodComm _ _ (a, b))).bind
        (pequivProdMap f.toPEquiv (PEquiv.refl X.carrier))
    simp only [pequivProdMap_apply, PEquiv.refl_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Option.bind_some]
    cases f.toPEquiv b <;> simp
  braiding_naturality_left := fun f X ↦ PInjHom.ext_apply fun ⟨a, b⟩ ↦ by
    change (pequivProdMap f.toPEquiv (PEquiv.refl X.carrier) (a, b)).bind
        (fun x ↦ some (Equiv.prodComm _ _ x)) =
      (some (Equiv.prodComm _ _ (a, b))).bind
        (pequivProdMap (PEquiv.refl X.carrier) f.toPEquiv)
    simp only [pequivProdMap_apply, PEquiv.refl_apply, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Option.bind_some]
    cases f.toPEquiv a <;> simp
  hexagon_forward := fun _ _ _ ↦ PInjHom.ext_apply fun ⟨⟨a, b⟩, c⟩ ↦ by rfl
  hexagon_reverse := fun _ _ _ ↦ PInjHom.ext_apply fun ⟨a, ⟨b, c⟩⟩ ↦ by rfl
  symmetry := fun _ _ ↦ PInjHom.ext_apply fun ⟨a, b⟩ ↦ by rfl

noncomputable instance : DisjointnessTensor PInj.{u} where
  sumFunctor :=
    { obj := fun p ↦ ⟨p.1.carrier ⊕ p.2.carrier⟩
      map := fun fg ↦ ⟨pequivSumMap fg.1.toPEquiv fg.2.toPEquiv⟩
      map_id := fun _ ↦ PInjHom.ext_apply fun x ↦ by cases x <;> rfl
      map_comp := fun f g ↦ PInjHom.ext_apply fun x ↦ by
        cases x with
        | inl a =>
          change ((f.1.toPEquiv a).bind g.1.toPEquiv).map Sum.inl =
            ((f.1.toPEquiv a).map Sum.inl).bind (pequivSumMap g.1.toPEquiv g.2.toPEquiv)
          cases f.1.toPEquiv a <;> rfl
        | inr b =>
          change ((f.2.toPEquiv b).bind g.2.toPEquiv).map Sum.inr =
            ((f.2.toPEquiv b).map Sum.inr).bind (pequivSumMap g.1.toPEquiv g.2.toPEquiv)
          cases f.2.toPEquiv b <;> rfl }
  zeroObj := ⟨PEmpty.{u + 1}⟩
  sumLeftUnitor A := pinjIsoOfEquiv (Equiv.emptySum PEmpty A.carrier)
  sumRightUnitor A := pinjIsoOfEquiv (Equiv.sumEmpty A.carrier PEmpty)
  inl A B := ⟨pequivInl A.carrier B.carrier⟩
  inr A B := ⟨pequivInr A.carrier B.carrier⟩
  inl_total A B := (isTotal_iff _).mpr (PInjHom.ext_apply fun a ↦ by
    change ((pequivInl A.carrier B.carrier a).bind (pequivInl A.carrier B.carrier).symm) = some a
    simp)
  inr_total A B := (isTotal_iff _).mpr (PInjHom.ext_apply fun b ↦ by
    change ((pequivInr A.carrier B.carrier b).bind (pequivInr A.carrier B.carrier).symm) = some b
    simp)
  inl_inr_disjoint A B := PInjHom.ext_apply fun x ↦ by
    rw [pinj_zeroHom_apply]
    change (((pequivInl A.carrier B.carrier).symm x).bind (pequivInl A.carrier B.carrier)).bind
      (fun y ↦ ((pequivInr A.carrier B.carrier).symm y).bind (pequivInr A.carrier B.carrier)) = none
    cases x <;> simp

noncomputable instance : JoinInverseRigCategory PInj.{u} where
  tensorHom_sJoin_right := fun f _ hS ↦ PInjHom.ext_apply fun ⟨a, c⟩ ↦ Option.ext fun q ↦ by
    change pequivProdMap f.toPEquiv (sJoin _ hS).toPEquiv (a, c) = some q ↔
      (sJoin _ (setInvCompat_tensorHom_right f hS)).toPEquiv (a, c) = some q
    rw [pinj_sJoin_eq_some_iff, pequivProdMap_apply, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨b, hfb, hmap⟩
      rw [Option.map_eq_some_iff] at hmap
      rcases hmap with ⟨d, hjd, rfl⟩
      rcases (pinj_sJoin_eq_some_iff hS c d).mp hjd with ⟨g, hgS, hgc⟩
      exact ⟨f ⊗ₘ g, ⟨g, hgS, rfl⟩, by
        change pequivProdMap f.toPEquiv g.toPEquiv (a, c) = some (b, d)
        simp [hfb, hgc]⟩
    · rintro ⟨_, ⟨g, hgS, rfl⟩, hfg⟩
      change pequivProdMap f.toPEquiv g.toPEquiv (a, c) = some q at hfg
      rw [pequivProdMap_apply, Option.bind_eq_some_iff] at hfg
      rcases hfg with ⟨b, hfb, hmap⟩
      rw [Option.map_eq_some_iff] at hmap
      rcases hmap with ⟨d, hgc, rfl⟩
      exact ⟨b, hfb, Option.map_eq_some_iff.mpr
        ⟨d, (pinj_sJoin_eq_some_iff hS c d).mpr ⟨g, hgS, hgc⟩, rfl⟩⟩
  tensorHom_sJoin_left := fun hS g ↦ PInjHom.ext_apply fun ⟨a, c⟩ ↦ Option.ext fun q ↦ by
    change pequivProdMap (sJoin _ hS).toPEquiv g.toPEquiv (a, c) = some q ↔
      (sJoin _ (setInvCompat_tensorHom_left hS g)).toPEquiv (a, c) = some q
    rw [pinj_sJoin_eq_some_iff, pequivProdMap_apply, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨b, hjb, hmap⟩
      rw [Option.map_eq_some_iff] at hmap
      rcases hmap with ⟨d, hgc, rfl⟩
      rcases (pinj_sJoin_eq_some_iff hS a b).mp hjb with ⟨f, hfS, hfa⟩
      exact ⟨f ⊗ₘ g, ⟨f, hfS, rfl⟩, by
        change pequivProdMap f.toPEquiv g.toPEquiv (a, c) = some (b, d)
        simp [hfa, hgc]⟩
    · rintro ⟨_, ⟨f, hfS, rfl⟩, hfg⟩
      change pequivProdMap f.toPEquiv g.toPEquiv (a, c) = some q at hfg
      rw [pequivProdMap_apply, Option.bind_eq_some_iff] at hfg
      rcases hfg with ⟨b, hfa, hmap⟩
      rw [Option.map_eq_some_iff] at hmap
      rcases hmap with ⟨d, hgc, rfl⟩
      exact ⟨b, (pinj_sJoin_eq_some_iff hS a b).mpr ⟨f, hfS, hfa⟩,
        Option.map_eq_some_iff.mpr ⟨d, hgc, rfl⟩⟩
  sumMap_sJoin_right := fun f _ hS hne ↦ PInjHom.ext_apply fun x ↦ Option.ext fun y ↦ by
    change pequivSumMap f.toPEquiv (sJoin _ hS).toPEquiv x = some y ↔
      (sJoin _ (setInvCompat_sumMap_right f hS)).toPEquiv x = some y
    rw [pinj_sJoin_eq_some_iff]
    cases x with
    | inl a =>
      simp only [pequivSumMap_inl, Option.map_eq_some_iff]
      constructor
      · rintro ⟨b, hfb, rfl⟩
        rcases hne with ⟨g₀, hg₀⟩
        exact ⟨sumMap f g₀, ⟨g₀, hg₀, rfl⟩, by
          change pequivSumMap f.toPEquiv g₀.toPEquiv (.inl a) = some (.inl b)
          simp [hfb]⟩
      · rintro ⟨_, ⟨g, _, rfl⟩, hfg⟩
        change pequivSumMap f.toPEquiv g.toPEquiv (.inl a) = some y at hfg
        simpa [pequivSumMap_inl] using hfg
    | inr c =>
      simp only [pequivSumMap_inr, Option.map_eq_some_iff]
      constructor
      · rintro ⟨d, hjd, rfl⟩
        rcases (pinj_sJoin_eq_some_iff hS c d).mp hjd with ⟨g, hgS, hgc⟩
        exact ⟨sumMap f g, ⟨g, hgS, rfl⟩, by
          change pequivSumMap f.toPEquiv g.toPEquiv (.inr c) = some (.inr d)
          simp [hgc]⟩
      · rintro ⟨_, ⟨g, hgS, rfl⟩, hfg⟩
        change pequivSumMap f.toPEquiv g.toPEquiv (.inr c) = some y at hfg
        simp only [pequivSumMap_inr, Option.map_eq_some_iff] at hfg
        rcases hfg with ⟨d, hgc, rfl⟩
        exact ⟨d, (pinj_sJoin_eq_some_iff hS c d).mpr ⟨g, hgS, hgc⟩, rfl⟩
  sumMap_sJoin_left := fun hS g hne ↦ PInjHom.ext_apply fun x ↦ Option.ext fun y ↦ by
    change pequivSumMap (sJoin _ hS).toPEquiv g.toPEquiv x = some y ↔
      (sJoin _ (setInvCompat_sumMap_left hS g)).toPEquiv x = some y
    rw [pinj_sJoin_eq_some_iff]
    cases x with
    | inl a =>
      simp only [pequivSumMap_inl, Option.map_eq_some_iff]
      constructor
      · rintro ⟨b, hjb, rfl⟩
        rcases (pinj_sJoin_eq_some_iff hS a b).mp hjb with ⟨f, hfS, hfa⟩
        exact ⟨sumMap f g, ⟨f, hfS, rfl⟩, by
          change pequivSumMap f.toPEquiv g.toPEquiv (.inl a) = some (.inl b)
          simp [hfa]⟩
      · rintro ⟨_, ⟨f, hfS, rfl⟩, hfg⟩
        change pequivSumMap f.toPEquiv g.toPEquiv (.inl a) = some y at hfg
        simp only [pequivSumMap_inl, Option.map_eq_some_iff] at hfg
        rcases hfg with ⟨b, hfa, rfl⟩
        exact ⟨b, (pinj_sJoin_eq_some_iff hS a b).mpr ⟨f, hfS, hfa⟩, rfl⟩
    | inr c =>
      simp only [pequivSumMap_inr, Option.map_eq_some_iff]
      constructor
      · rintro ⟨d, hgd, rfl⟩
        rcases hne with ⟨f₀, hf₀⟩
        exact ⟨sumMap f₀ g, ⟨f₀, hf₀, rfl⟩, by
          change pequivSumMap f₀.toPEquiv g.toPEquiv (.inr c) = some (.inr d)
          simp [hgd]⟩
      · rintro ⟨_, ⟨f, _, rfl⟩, hfg⟩
        change pequivSumMap f.toPEquiv g.toPEquiv (.inr c) = some y at hfg
        simpa [pequivSumMap_inr] using hfg
  sumMap_zero_zero A₁ B₁ A₂ B₂ := PInjHom.ext_apply fun x ↦ by
    rw [pinj_zeroHom_apply]
    cases x with
    | inl a =>
      change ((zeroHom A₁ B₁).toPEquiv a).map Sum.inl = none
      rw [pinj_zeroHom_apply]
      rfl
    | inr c =>
      change ((zeroHom A₂ B₂).toPEquiv c).map Sum.inr = none
      rw [pinj_zeroHom_apply]
      rfl
  distribIso A B D := pinjIsoOfEquiv (Equiv.prodSumDistrib A.carrier B.carrier D.carrier)

/-- In `PInj`, `𝟙 1 ≠ 0_{1, 1}`. -/
theorem pinj_id1_ne_zero : 𝟙 (𝟙_ PInj.{u}) ≠ zeroHom (𝟙_ PInj.{u}) (𝟙_ PInj.{u}) := by
  intro h
  have h1 := congrArg (fun f : 𝟙_ PInj.{u} ⟶ 𝟙_ PInj.{u} ↦ f.toPEquiv PUnit.unit) h
  rw [pinj_id_apply, pinj_zeroHom_apply] at h1
  simp at h1

/-- In `PInj`, `𝟙 1` is strongly non-decomposable (since `Hom(1, 1) = {0, 𝟙 1}`). -/
theorem pinj_id1_snd : IsStronglyNonDecomposable (𝟙 (𝟙_ PInj.{u})) := by
  rw [isStronglyNonDecomposable_iff_le_eq_zero_or_eq]
  intro f _
  cases h : f.toPEquiv PUnit.unit with
  | none =>
    left
    refine PInjHom.ext_apply fun ⟨⟩ ↦ ?_
    rw [pinj_zeroHom_apply]
    exact h
  | some u =>
    cases u
    right
    exact PInjHom.ext_apply fun ⟨⟩ ↦ h

/-- In `PInj`, `𝟙 1` is linearly non-decomposable. -/
theorem pinj_id1_lnd : IsLinearlyNonDecomposable (𝟙 (𝟙_ PInj.{u})) :=
  snd_implies_lnd pinj_id1_snd

/-! ### Theorem `th:kastl` (Kastl 1979): Representation of Locally Small Inverse Categories -/

/-- A restriction idempotent `e : A ⟶ A` (`res e = e`) paired with its carrier object `A`. -/
abbrev ResIdem (C : Type u) [Category.{v} C] [RestrictionCategory C] : Type max u v :=
  Σ A : C, { e : A ⟶ A // res e = e }

section Kastl

variable {C : Type u} [Category.{v} C] [RestrictionCategory C] [InverseCategory C]

/-- Partial isomorphism equivalence between restriction idempotents `(A, e)` and `(B, e')`:
there exists `u : A ⟶ B` with `res u = e` and `res (pinv u) = e'`. -/
def ResIdemRel (p q : ResIdem C) : Prop :=
  ∃ u : p.1 ⟶ q.1, res u = p.2.1 ∧ res (pinv u) = q.2.1

theorem resIdemRel_equivalence : Equivalence (ResIdemRel (C := C)) where
  refl p := ⟨p.2.1, p.2.2, by
    calc res (pinv p.2.1)
        = res (pinv (res p.2.1)) := by rw [p.2.2]
      _ = res (res p.2.1) := by rw [pinv_res]
      _ = p.2.1 := by rw [res_res, p.2.2]⟩
  symm := by
    rintro p q ⟨u, hu₁, hu₂⟩
    exact ⟨pinv u, hu₂, by rwa [pinv_pinv]⟩
  trans := by
    rintro p q r ⟨u, hu₁, hu₂⟩ ⟨v, hv₁, hv₂⟩
    refine ⟨u ≫ v, ?_, ?_⟩
    · calc res (u ≫ v)
          = res (u ≫ res v) := res_comp_eq u v
        _ = res (u ≫ res (pinv u)) := by rw [hv₁, hu₂]
        _ = res (u ≫ (pinv u ≫ u)) := by rw [pinv_comp]
        _ = res ((u ≫ pinv u) ≫ u) := by rw [Category.assoc]
        _ = res (res u ≫ u) := by rw [comp_pinv]
        _ = res u := by rw [res_comp_self]
        _ = p.2.1 := hu₁
    · rw [pinv_comp_eq]
      calc res (pinv v ≫ pinv u)
          = res (pinv v ≫ res (pinv u)) := res_comp_eq (pinv v) (pinv u)
        _ = res (pinv v ≫ res v) := by rw [hu₂, hv₁]
        _ = res (pinv v ≫ (v ≫ pinv v)) := by rw [comp_pinv]
        _ = res ((pinv v ≫ v) ≫ pinv v) := by rw [Category.assoc]
        _ = res (res (pinv v) ≫ pinv v) := by rw [pinv_comp]
        _ = res (pinv v) := by rw [res_comp_self]
        _ = r.2.1 := hv₂

/-- Setoid on restriction idempotents induced by `ResIdemRel`. -/
local instance instResIdemSetoid : Setoid (ResIdem C) :=
  ⟨ResIdemRel, resIdemRel_equivalence⟩

/-- Chosen representative `(R, e_R)` for the partial-isomorphism class of `(A, e)`. -/
noncomputable def kastlRep (A : C) (e : { e : A ⟶ A // res e = e }) : ResIdem C :=
  (Quotient.mk instResIdemSetoid ⟨A, e⟩).out

theorem kastlRep_rel (A : C) (e : { e : A ⟶ A // res e = e }) :
    ResIdemRel (kastlRep A e) ⟨A, e⟩ :=
  Quotient.exact (Quotient.out_eq (Quotient.mk instResIdemSetoid ⟨A, e⟩))

theorem kastlRep_eq_of_rel {A B : C} {e : { e : A ⟶ A // res e = e }}
    {e' : { e : B ⟶ B // res e = e }} (h : ResIdemRel ⟨A, e⟩ ⟨B, e'⟩) :
    kastlRep A e = kastlRep B e' := by
  unfold kastlRep
  rw [Quotient.sound h]

/-- Elements of the small carrier set `KastlObj A : Type v` representing object `A` in `PInj`. -/
@[ext] structure KastlObj (A : C) : Type v where
  /-- A restriction idempotent `e : A ⟶ A`. -/
  idem : { e : A ⟶ A // res e = e }
  /-- A partial isomorphism from the chosen representative of `(A, e)` to `A`. -/
  hom : (kastlRep A idem).1 ⟶ A
  /-- Domain restriction equals the representative idempotent. -/
  res_hom : res hom = (kastlRep A idem).2.1
  /-- Codomain restriction equals `idem`. -/
  res_pinv_hom : res (pinv hom) = idem.1

private theorem kastlObj_eq {A : C} {x y : KastlObj A}
    (hi : x.idem = y.idem)
    (hh : x.hom = eqToHom (congrArg Sigma.fst (congrArg (kastlRep A) hi)) ≫ y.hom) : x = y := by
  cases x
  cases y
  simp only at hi
  subst hi
  simpa using hh

private theorem pinv_eqToHom {X Y : C} (h : X = Y) : pinv (eqToHom h) = eqToHom h.symm := by
  subst h
  exact pinv_id X

omit [InverseCategory C] in
private theorem res_eqToHom_comp_idem {p q : ResIdem C} (h : p = q) :
    res (eqToHom (congrArg Sigma.fst h) ≫ q.2.1) = p.2.1 := by
  subst h
  simp [p.2.2]

private theorem res_pinv_eqToHom_comp {X Y Z : C} (h : X = Y) (g : Y ⟶ Z) :
    res (pinv (eqToHom h ≫ g)) = res (pinv g) := by
  subst h
  simp

/-- Forward step of the Kastl partial bijection `kastlMap f` when `x.idem ≤ res f`. -/
private noncomputable def kastlApply {A B : C} (f : A ⟶ B) (x : KastlObj A)
    (hx : ResLE x.idem.1 (res f)) : KastlObj B := by
  let e' : { e : B ⟶ B // res e = e } := ⟨res (pinv (x.hom ≫ f)), res_res _⟩
  have hdom : res (x.hom ≫ f) = (kastlRep A x.idem).2.1 := by
    have hx' : x.idem.1 ≫ res f = x.idem.1 := by
      have h1 := (resLE_iff x.idem.1 (res f)).mp hx
      rwa [x.idem.2] at h1
    calc res (x.hom ≫ f)
        = res (x.hom ≫ res f) := res_comp_eq x.hom f
      _ = res (x.hom ≫ (x.idem.1 ≫ res f)) := by
        rw [← x.res_pinv_hom, ← pinv_comp, ← Category.assoc, ← Category.assoc,
          comp_pinv, res_comp_self]
      _ = res (x.hom ≫ x.idem.1) := by rw [hx']
      _ = res (x.hom ≫ res (pinv x.hom)) := by rw [x.res_pinv_hom]
      _ = res (x.hom ≫ (pinv x.hom ≫ x.hom)) := by rw [pinv_comp]
      _ = res ((x.hom ≫ pinv x.hom) ≫ x.hom) := by rw [Category.assoc]
      _ = res (res x.hom ≫ x.hom) := by rw [comp_pinv]
      _ = res x.hom := by rw [res_comp_self]
      _ = (kastlRep A x.idem).2.1 := x.res_hom
  have hrel : ResIdemRel ⟨A, x.idem⟩ ⟨B, e'⟩ :=
    resIdemRel_equivalence.trans (resIdemRel_equivalence.symm (kastlRep_rel A x.idem))
      ⟨x.hom ≫ f, hdom, rfl⟩
  have hrep : kastlRep B e' = kastlRep A x.idem := (kastlRep_eq_of_rel hrel).symm
  have hobj : (kastlRep B e').1 = (kastlRep A x.idem).1 := congrArg Sigma.fst hrep
  refine
    { idem := e'
      hom := eqToHom hobj ≫ x.hom ≫ f
      res_hom := ?_
      res_pinv_hom := ?_ }
  · calc res (eqToHom hobj ≫ x.hom ≫ f)
        = res (eqToHom hobj ≫ res (x.hom ≫ f)) := res_comp_eq _ _
      _ = res (eqToHom hobj ≫ (kastlRep A x.idem).2.1) := by rw [hdom]
      _ = (kastlRep B e').2.1 := res_eqToHom_comp_idem hrep
  · exact res_pinv_eqToHom_comp hobj (x.hom ≫ f)

private theorem kastlApply_idem {A B : C} (f : A ⟶ B) (x : KastlObj A)
    (hx : ResLE x.idem.1 (res f)) :
    (kastlApply f x hx).idem.1 = res (pinv (x.hom ≫ f)) := rfl

private theorem kastlApply_hom {A B : C} (f : A ⟶ B) (x : KastlObj A)
    (hx : ResLE x.idem.1 (res f)) :
    ∃ h : (kastlRep B (kastlApply f x hx).idem).1 = (kastlRep A x.idem).1,
      (kastlApply f x hx).hom = eqToHom h ≫ x.hom ≫ f :=
  ⟨_, rfl⟩

private theorem kastlApply_cancel {A B : C} (f : A ⟶ B) (x : KastlObj A)
    (hx : ResLE x.idem.1 (res f)) :
    ∃ hy : ResLE (kastlApply f x hx).idem.1 (res (pinv f)),
      kastlApply (pinv f) (kastlApply f x hx) hy = x := by
  have hy : ResLE (kastlApply f x hx).idem.1 (res (pinv f)) := by
    rw [kastlApply_idem, pinv_comp_eq, resLE_iff, res_res]
    exact res_comp_absorb (pinv f) (pinv x.hom)
  refine ⟨hy, ?_⟩
  have hx' : x.idem.1 ≫ res f = x.idem.1 := by
    have h1 := (resLE_iff x.idem.1 (res f)).mp hx
    rwa [x.idem.2] at h1
  have hxfp : (x.hom ≫ f) ≫ pinv f = x.hom := by
    calc (x.hom ≫ f) ≫ pinv f
        = x.hom ≫ res f := by rw [Category.assoc, comp_pinv]
      _ = x.hom ≫ (res (pinv x.hom) ≫ res f) := by
        rw [← Category.assoc, ← pinv_comp, ← Category.assoc, comp_pinv, res_comp_self]
      _ = x.hom ≫ (x.idem.1 ≫ res f) := by rw [x.res_pinv_hom]
      _ = x.hom ≫ x.idem.1 := by rw [hx']
      _ = x.hom ≫ res (pinv x.hom) := by rw [x.res_pinv_hom]
      _ = x.hom := by rw [← pinv_comp, ← Category.assoc, comp_pinv, res_comp_self]
  rcases kastlApply_hom f x hx with ⟨h₁, hhom₁⟩
  rcases kastlApply_hom (pinv f) (kastlApply f x hx) hy with ⟨h₂, hhom₂⟩
  have hidem : (kastlApply (pinv f) (kastlApply f x hx) hy).idem = x.idem := by
    apply Subtype.ext
    rw [kastlApply_idem, hhom₁, Category.assoc, hxfp, res_pinv_eqToHom_comp, x.res_pinv_hom]
  refine kastlObj_eq hidem ?_
  rw [hhom₂, hhom₁, Category.assoc, hxfp]
  simp only [← Category.assoc, eqToHom_trans]

/-- Morphism action of the Kastl functor as a partial bijection `KastlObj A ≃. KastlObj B`. -/
noncomputable def kastlMap {A B : C} (f : A ⟶ B) : KastlObj A ≃. KastlObj B := by
  classical
  refine
    { toFun := fun x ↦ if hx : ResLE x.idem.1 (res f) then some (kastlApply f x hx) else none
      invFun := fun y ↦
        if hy : ResLE y.idem.1 (res (pinv f)) then some (kastlApply (pinv f) y hy) else none
      inv := ?_ }
  intro x y
  constructor
  · intro hinv
    split_ifs at hinv with hy
    injection hinv with hxy
    subst hxy
    rcases kastlApply_cancel (pinv f) y hy with ⟨hx, hback⟩
    have hx' : ResLE (kastlApply (pinv f) y hy).idem.1 (res f) := by
      simpa only [pinv_pinv] using hx
    have hback' : kastlApply f (kastlApply (pinv f) y hy) hx' = y := by
      have : ∀ (g : A ⟶ B) (hg : g = pinv (pinv f))
          (hxg : ResLE (kastlApply (pinv f) y hy).idem.1 (res g)),
          kastlApply g (kastlApply (pinv f) y hy) hxg = y := by
        intro g hg hxg
        subst hg
        exact hback
      exact this f (pinv_pinv f).symm hx'
    simp only [hx', ↓reduceDIte, hback']
  · intro hto
    split_ifs at hto with hx
    injection hto with hyx
    subst hyx
    rcases kastlApply_cancel f x hx with ⟨hy, hback⟩
    simp only [hy, ↓reduceDIte, hback]

/-- Kastl's functor `C ⥤ PInj.{v}` for any locally small inverse category `C`. -/
noncomputable def kastlFunctor : C ⥤ PInj.{v} where
  obj A := ⟨KastlObj A⟩
  map f := ⟨kastlMap f⟩
  map_id A := PInjHom.ext_apply fun x ↦ by
    classical
    have hx : ResLE x.idem.1 (res (𝟙 A)) := by
      rw [resLE_iff, res_id, Category.comp_id, x.idem.2]
    change (if hx : ResLE x.idem.1 (res (𝟙 A)) then some (kastlApply (𝟙 A) x hx) else none) =
      some x
    simp only [hx, ↓reduceDIte, Option.some.injEq]
    have hidem : (kastlApply (𝟙 A) x hx).idem = x.idem := by
      apply Subtype.ext
      rw [kastlApply_idem, Category.comp_id, x.res_pinv_hom]
    refine kastlObj_eq hidem ?_
    rcases kastlApply_hom (𝟙 A) x hx with ⟨_, hhom₁⟩
    rw [hhom₁, Category.comp_id]
  map_comp {A B D} f g := PInjHom.ext_apply fun x ↦ by
    classical
    change (if hfg : ResLE x.idem.1 (res (f ≫ g)) then some (kastlApply (f ≫ g) x hfg) else none) =
      ((if hf : ResLE x.idem.1 (res f) then some (kastlApply f x hf) else none).bind
        fun y ↦ if hg : ResLE y.idem.1 (res g) then some (kastlApply g y hg) else none)
    have hdom_iff : ResLE x.idem.1 (res (f ≫ g)) ↔
        ∃ hf : ResLE x.idem.1 (res f), ResLE (kastlApply f x hf).idem.1 (res g) := by
      constructor
      · intro hfg
        have hf : ResLE x.idem.1 (res f) :=
          resLE_trans hfg ((resLE_iff _ _).mpr (by rw [res_res, res_comp_absorb]))
        refine ⟨hf, ?_⟩
        change ResLE (res (pinv (x.hom ≫ f))) (res g)
        rw [resLE_iff, res_res]
        have hfg' : x.idem.1 ≫ res (f ≫ g) = x.idem.1 := by
          have h1 := (resLE_iff _ _).mp hfg
          rwa [x.idem.2] at h1
        have h1 : x.hom ≫ res (f ≫ g) = x.hom := by
          calc x.hom ≫ res (f ≫ g)
              = (x.hom ≫ res (pinv x.hom)) ≫ res (f ≫ g) := by
                rw [← pinv_comp, ← Category.assoc, comp_pinv, res_comp_self]
            _ = x.hom ≫ (x.idem.1 ≫ res (f ≫ g)) := by rw [Category.assoc, x.res_pinv_hom]
            _ = x.hom ≫ x.idem.1 := by rw [hfg']
            _ = x.hom ≫ res (pinv x.hom) := by rw [x.res_pinv_hom]
            _ = x.hom := by rw [← pinv_comp, ← Category.assoc, comp_pinv, res_comp_self]
        calc res (pinv (x.hom ≫ f)) ≫ res g
            = (pinv (x.hom ≫ f) ≫ (x.hom ≫ f)) ≫ res g := by rw [pinv_comp]
          _ = pinv (x.hom ≫ f) ≫ x.hom ≫ (f ≫ res g) := by simp only [Category.assoc]
          _ = pinv (x.hom ≫ f) ≫ x.hom ≫ (res (f ≫ g) ≫ f) := by rw [comp_res]
          _ = pinv (x.hom ≫ f) ≫ (x.hom ≫ res (f ≫ g)) ≫ f := by simp only [Category.assoc]
          _ = pinv (x.hom ≫ f) ≫ x.hom ≫ f := by rw [h1]
          _ = res (pinv (x.hom ≫ f)) := pinv_comp _
      · rintro ⟨hf, hg⟩
        change ResLE (res (pinv (x.hom ≫ f))) (res g) at hg
        rw [resLE_iff, x.idem.2]
        have hf' : x.idem.1 ≫ res f = x.idem.1 := by
          have h1 := (resLE_iff _ _).mp hf
          rwa [x.idem.2] at h1
        have hg' : res (pinv (x.hom ≫ f)) ≫ res g = res (pinv (x.hom ≫ f)) := by
          have h1 := (resLE_iff _ _).mp hg
          rwa [res_res] at h1
        have hxf : (x.hom ≫ f) ≫ res g = x.hom ≫ f := by
          calc (x.hom ≫ f) ≫ res g
              = ((x.hom ≫ f) ≫ res (pinv (x.hom ≫ f))) ≫ res g := by
                rw [← pinv_comp, ← Category.assoc, comp_pinv, res_comp_self]
            _ = (x.hom ≫ f) ≫ (res (pinv (x.hom ≫ f)) ≫ res g) := Category.assoc _ _ _
            _ = (x.hom ≫ f) ≫ res (pinv (x.hom ≫ f)) := by rw [hg']
            _ = x.hom ≫ f := by rw [← pinv_comp, ← Category.assoc, comp_pinv, res_comp_self]
        have hleft : x.hom ≫ res (f ≫ g) = ((x.hom ≫ f) ≫ res g) ≫ pinv f := by
          calc x.hom ≫ res (f ≫ g)
              = x.hom ≫ (res (f ≫ g) ≫ res f) := by rw [res_comp_absorb]
            _ = x.hom ≫ (res (f ≫ g) ≫ (f ≫ pinv f)) := by rw [comp_pinv]
            _ = (x.hom ≫ (res (f ≫ g) ≫ f)) ≫ pinv f := by simp only [Category.assoc]
            _ = (x.hom ≫ (f ≫ res g)) ≫ pinv f := by rw [← comp_res]
            _ = ((x.hom ≫ f) ≫ res g) ≫ pinv f := by simp only [Category.assoc]
        calc x.idem.1 ≫ res (f ≫ g)
            = res (pinv x.hom) ≫ res (f ≫ g) := by rw [x.res_pinv_hom]
          _ = (pinv x.hom ≫ x.hom) ≫ res (f ≫ g) := by rw [pinv_comp]
          _ = pinv x.hom ≫ (x.hom ≫ res (f ≫ g)) := Category.assoc _ _ _
          _ = pinv x.hom ≫ (((x.hom ≫ f) ≫ res g) ≫ pinv f) := by rw [hleft]
          _ = pinv x.hom ≫ ((x.hom ≫ f) ≫ pinv f) := by rw [hxf]
          _ = pinv x.hom ≫ (x.hom ≫ res f) := by rw [Category.assoc, comp_pinv]
          _ = (pinv x.hom ≫ x.hom) ≫ res f := (Category.assoc _ _ _).symm
          _ = res (pinv x.hom) ≫ res f := by rw [pinv_comp]
          _ = x.idem.1 ≫ res f := by rw [x.res_pinv_hom]
          _ = x.idem.1 := hf'
    by_cases hfg : ResLE x.idem.1 (res (f ≫ g))
    · rcases hdom_iff.mp hfg with ⟨hf, hg⟩
      simp only [hfg, hf, hg, ↓reduceDIte, Option.bind_some, Option.some.injEq]
      rcases kastlApply_hom f x hf with ⟨h₁, hhom₁⟩
      rcases kastlApply_hom g (kastlApply f x hf) hg with ⟨h₂, hhom₂⟩
      rcases kastlApply_hom (f ≫ g) x hfg with ⟨h₃, hhom₃⟩
      have hidem : (kastlApply (f ≫ g) x hfg).idem =
          (kastlApply g (kastlApply f x hf) hg).idem := by
        apply Subtype.ext
        rw [kastlApply_idem, kastlApply_idem, hhom₁, Category.assoc, Category.assoc,
          res_pinv_eqToHom_comp]
      refine kastlObj_eq hidem ?_
      rw [hhom₃, hhom₂, hhom₁]
      simp only [Category.assoc, eqToHom_trans_assoc]
    · simp only [hfg, ↓reduceDIte]
      by_cases hf : ResLE x.idem.1 (res f)
      · have hng : ¬ ResLE (kastlApply f x hf).idem.1 (res g) :=
          fun hg ↦ hfg (hdom_iff.mpr ⟨hf, hg⟩)
        simp only [hf, hng, ↓reduceDIte, Option.bind_some]
      · simp only [hf, ↓reduceDIte, Option.bind_none]

/-- Faithfulness of Kastl's functor `C ⥤ PInj.{v}`. -/
instance kastlFunctor_faithful : (kastlFunctor (C := C)).Faithful where
  map_injective {A B} f g hfg := by
    classical
    have hmap : kastlMap f = kastlMap g := congrArg PInjHom.toPEquiv hfg
    have hle : ∀ (u v : A ⟶ B), kastlMap u = kastlMap v → ResLE u v := by
      intro u v huv
      let e : { e : A ⟶ A // res e = e } := ⟨res u, res_res u⟩
      rcases kastlRep_rel A e with ⟨s, hs₁, hs₂⟩
      let x : KastlObj A := ⟨e, s, hs₁, hs₂⟩
      have hxu : ResLE x.idem.1 (res u) := resLE_refl (res u)
      have happ := congrArg (fun k : KastlObj A ≃. KastlObj B ↦ k x) huv
      change (if h : ResLE x.idem.1 (res u) then some (kastlApply u x h) else none) =
        (if h : ResLE x.idem.1 (res v) then some (kastlApply v x h) else none) at happ
      simp only [hxu, ↓reduceDIte] at happ
      split_ifs at happ with hxv
      injection happ with hobj
      have hhom : s ≫ u = s ≫ v := by
        have hhom' : ∀ {y₁ y₂ : KastlObj B}, y₁ = y₂ →
            ∀ (h₁ : (kastlRep B y₁.idem).1 = (kastlRep A e).1)
              (h₂ : (kastlRep B y₂.idem).1 = (kastlRep A e).1),
            y₁.hom = eqToHom h₁ ≫ s ≫ u →
            y₂.hom = eqToHom h₂ ≫ s ≫ v →
            s ≫ u = s ≫ v := by
          rintro y₁ y₂ rfl h₁ h₂ hy₁ hy₂
          have heq : eqToHom h₁ ≫ s ≫ u = eqToHom h₂ ≫ s ≫ v := hy₁.symm.trans hy₂
          exact (cancel_epi (eqToHom h₁)).mp heq
        exact hhom' hobj _ _ rfl rfl
      rw [resLE_iff]
      calc res u ≫ v
          = res (pinv s) ≫ v := by rw [hs₂]
        _ = (pinv s ≫ s) ≫ v := by rw [pinv_comp]
        _ = pinv s ≫ (s ≫ v) := Category.assoc _ _ _
        _ = pinv s ≫ (s ≫ u) := by rw [hhom]
        _ = (pinv s ≫ s) ≫ u := (Category.assoc _ _ _).symm
        _ = res (pinv s) ≫ u := by rw [pinv_comp]
        _ = res u ≫ u := by rw [hs₂]
        _ = u := res_comp_self u
    exact resLE_antisymm (hle f g hmap) (hle g f hmap.symm)

theorem kastlFunctor_isRestrictionFunctor : IsRestrictionFunctor (kastlFunctor (C := C)) :=
  functor_isRestrictionFunctor kastlFunctor

/-! ### Strict Isomorphism onto a Concrete Subcategory of `PInjSet` (`th:kastl`) -/

/-- Category `PInjSet U` of subsets of a universe `U` and partial injective maps between them. -/
structure PInjSet (U : Type w) : Type w where
  /-- The underlying subset of `U`. -/
  carrier : Set U

/-- Morphisms in `PInjSet U`: partial bijections between subsets of `U`. -/
@[ext] structure PInjSetHom {U : Type w} (A B : PInjSet U) : Type w where
  /-- Underlying partial bijection. -/
  toPEquiv : A.carrier ≃. B.carrier

theorem PInjSetHom.ext_apply {U : Type w} {A B : PInjSet U} {f g : PInjSetHom A B}
    (h : ∀ a, f.toPEquiv a = g.toPEquiv a) : f = g :=
  PInjSetHom.ext (PEquiv.ext h)

instance (U : Type w) : Category.{w} (PInjSet U) where
  Hom A B := PInjSetHom A B
  id A := ⟨PEquiv.refl A.carrier⟩
  comp f g := ⟨f.toPEquiv.trans g.toPEquiv⟩
  id_comp f := PInjSetHom.ext (PEquiv.refl_trans f.toPEquiv)
  comp_id f := PInjSetHom.ext (PEquiv.trans_refl f.toPEquiv)
  assoc f g h := PInjSetHom.ext (PEquiv.trans_assoc f.toPEquiv g.toPEquiv h.toPEquiv)

/-- A concrete subcategory of a category `D`: a subset of objects and a subset of morphisms
between them closed under identities and composition. -/
structure ConcreteSubcategory (D : Type u) [Category.{v} D] : Type max u v where
  /-- Set of objects of the subcategory. -/
  obj : Set D
  /-- Set of morphisms of the subcategory between two objects in `obj`. -/
  hom : ∀ {X Y : D}, X ∈ obj → Y ∈ obj → Set (X ⟶ Y)
  /-- Closure under identity morphisms. -/
  id_mem : ∀ {X : D} (hX : X ∈ obj), 𝟙 X ∈ hom hX hX
  /-- Closure under composition. -/
  comp_mem : ∀ {X Y Z : D} {hX : X ∈ obj} {hY : Y ∈ obj} {hZ : Z ∈ obj}
    {f : X ⟶ Y} {g : Y ⟶ Z}, f ∈ hom hX hY → g ∈ hom hY hZ → f ≫ g ∈ hom hX hZ

/-- Object type of a concrete subcategory. -/
abbrev ConcreteSubcategory.Obj {D : Type u} [Category.{v} D]
    (S : ConcreteSubcategory D) : Type u :=
  { X : D // X ∈ S.obj }

instance {D : Type u} [Category.{v} D] (S : ConcreteSubcategory D) :
    Category.{v} S.Obj where
  Hom X Y := { f : X.1 ⟶ Y.1 // f ∈ S.hom X.2 Y.2 }
  id X := ⟨𝟙 X.1, S.id_mem X.2⟩
  comp f g := ⟨f.1 ≫ g.1, S.comp_mem f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

private theorem subcat_eqToHom {D : Type u} [Category.{v} D] {S : ConcreteSubcategory D}
    {X Y : S.Obj} (h : X = Y) :
    (eqToHom h : X ⟶ Y).1 = eqToHom (congrArg Subtype.val h) := by
  subst h
  rfl

/-- Strict isomorphism of categories (`toFun ⋙ invFun = 𝟭 C` and `invFun ⋙ toFun = 𝟭 D`). -/
structure StrictCatIso (C : Type u) (D : Type w) [Category.{v} C] [Category.{v'} D] where
  /-- Forward functor `C ⥤ D`. -/
  toFun : C ⥤ D
  /-- Inverse functor `D ⥤ C`. -/
  invFun : D ⥤ C
  /-- Left strict inverse law. -/
  left_inv : toFun ⋙ invFun = 𝟭 C
  /-- Right strict inverse law. -/
  right_inv : invFun ⋙ toFun = 𝟭 D

end Kastl

/-- Ambient universe type for the set-theoretic Kastl embedding of `C`. -/
abbrev KastlUniv (C : Type u) [Category.{v} C] [RestrictionCategory C] [InverseCategory C] :
    Type max u v :=
  Σ A : C, KastlObj A

section KastlSet

variable {C : Type u} [Category.{v} C] [RestrictionCategory C] [InverseCategory C]

/-- The subset of `KastlUniv C` assigned to an object `A : C`. -/
def kastlSetObj (A : C) : PInjSet (KastlUniv C) :=
  ⟨{ p | p.1 = A }⟩

/-- Every object `A : C` maps to a nonempty set `kastlSetObj A`. -/
theorem kastlSetObj_nonempty (A : C) : (kastlSetObj A).carrier.Nonempty := by
  let e : { e : A ⟶ A // res e = e } := ⟨𝟙 A, res_id A⟩
  rcases kastlRep_rel A e with ⟨s, hs₁, hs₂⟩
  exact ⟨⟨A, ⟨e, s, hs₁, hs₂⟩⟩, rfl⟩

/-- The object map `kastlSetObj` is injective. -/
theorem kastlSetObj_injective : Function.Injective (kastlSetObj (C := C)) := by
  intro A B h
  rcases kastlSetObj_nonempty A with ⟨p, hp⟩
  have hp' : p ∈ (kastlSetObj B).carrier := by
    have hset : (kastlSetObj A).carrier = (kastlSetObj B).carrier := congrArg PInjSet.carrier h
    rwa [← hset]
  exact hp.symm.trans hp'

/-- Equivalence between `KastlObj A` and the subtype `(kastlSetObj A).carrier`. -/
def kastlSetEquiv (A : C) : KastlObj A ≃ (kastlSetObj A).carrier where
  toFun x := ⟨⟨A, x⟩, rfl⟩
  invFun p := p.2 ▸ p.1.2
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨⟨B, x⟩, rfl⟩
    rfl

/-- Transport of `kastlMap f` to a morphism in `PInjSet (KastlUniv C)`. -/
noncomputable def kastlSetMap {A B : C} (f : A ⟶ B) : kastlSetObj A ⟶ kastlSetObj B :=
  ⟨(kastlSetEquiv A).symm.toPEquiv.trans ((kastlMap f).trans (kastlSetEquiv B).toPEquiv)⟩

private theorem kastlSetMap_id (A : C) : kastlSetMap (𝟙 A) = 𝟙 (kastlSetObj A) :=
  PInjSetHom.ext_apply fun p ↦ by
    have hid : kastlMap (𝟙 A) = PEquiv.refl (KastlObj A) :=
      congrArg PInjHom.toPEquiv ((kastlFunctor (C := C)).map_id A)
    change (((kastlSetEquiv A).symm.toPEquiv.trans
      ((kastlMap (𝟙 A)).trans (kastlSetEquiv A).toPEquiv)) p) = some p
    simp [hid, Equiv.toPEquiv, PEquiv.trans]

private theorem kastlSetMap_comp {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    kastlSetMap (f ≫ g) = kastlSetMap f ≫ kastlSetMap g :=
  PInjSetHom.ext <| by
    have hcomp : kastlMap (f ≫ g) = (kastlMap f).trans (kastlMap g) :=
      congrArg PInjHom.toPEquiv ((kastlFunctor (C := C)).map_comp f g)
    have hmid : (kastlSetEquiv B).toPEquiv.trans (kastlSetEquiv B).symm.toPEquiv =
        PEquiv.refl (KastlObj B) := PEquiv.ext fun x ↦ by
      simp [Equiv.toPEquiv, PEquiv.trans]
    change (kastlSetEquiv A).symm.toPEquiv.trans
        ((kastlMap (f ≫ g)).trans (kastlSetEquiv D).toPEquiv) =
      ((kastlSetEquiv A).symm.toPEquiv.trans ((kastlMap f).trans (kastlSetEquiv B).toPEquiv)).trans
        ((kastlSetEquiv B).symm.toPEquiv.trans ((kastlMap g).trans (kastlSetEquiv D).toPEquiv))
    rw [hcomp]
    simp only [PEquiv.trans_assoc]
    rw [← PEquiv.trans_assoc (kastlSetEquiv B).toPEquiv, hmid, PEquiv.refl_trans]

private theorem kastlSetMap_eqToHom {A B : C} (h : A = B) :
    kastlSetMap (eqToHom h) = eqToHom (congrArg kastlSetObj h) := by
  subst h
  exact kastlSetMap_id A

end KastlSet

/-- Image subcategory of `PInjSet (KastlUniv C)` under the Kastl representation. -/
noncomputable def KastlSubcat (C : Type u) [Category.{v} C]
    [RestrictionCategory C] [InverseCategory C] :
    ConcreteSubcategory (PInjSet (KastlUniv C)) where
  obj := { X | ∃ A : C, X = kastlSetObj A }
  hom {X Y} _ _ := { φ | ∃ (A B : C) (hA : X = kastlSetObj A) (hB : Y = kastlSetObj B)
    (f : A ⟶ B), φ = eqToHom hA ≫ kastlSetMap f ≫ eqToHom hB.symm }
  id_mem {X} hX := by
    rcases hX with ⟨A, rfl⟩
    refine ⟨A, A, rfl, rfl, 𝟙 A, ?_⟩
    simp [kastlSetMap_id]
  comp_mem {X Y Z} _ _ _ {φ ψ} hφ hψ := by
    rcases hφ with ⟨A, B, rfl, rfl, f, rfl⟩
    rcases hψ with ⟨B', D, hBB', rfl, g, rfl⟩
    have hB : B = B' := kastlSetObj_injective hBB'
    subst hB
    refine ⟨A, D, rfl, rfl, f ≫ g, ?_⟩
    simp [kastlSetMap_comp]

section KastlIso

variable {C : Type u} [Category.{v} C] [RestrictionCategory C] [InverseCategory C]

/-- Kastl's Representation Theorem (`th:kastl`, Kastl 1979): every locally small inverse
category `C` is strictly isomorphic to a concrete subcategory of `PInjSet (KastlUniv C)`. -/
noncomputable def kastl_iso_subcategory : StrictCatIso C (KastlSubcat C).Obj := by
  let toF : C ⥤ (KastlSubcat C).Obj :=
    { obj := fun A ↦ ⟨kastlSetObj A, A, rfl⟩
      map := fun {A B} f ↦ ⟨kastlSetMap f, A, B, rfl, rfl, f, by simp⟩
      map_id := fun A ↦ Subtype.ext (kastlSetMap_id A)
      map_comp := fun f g ↦ Subtype.ext (kastlSetMap_comp f g) }
  have hmap_inj : ∀ {A B : C} {f g : A ⟶ B}, kastlSetMap f = kastlSetMap g → f = g := by
    intro A B f g hfg
    apply (kastlFunctor (C := C)).map_injective
    refine PInjHom.ext_apply fun (x : KastlObj A) ↦ ?_
    have h1 := congrArg (fun k : kastlSetObj A ⟶ kastlSetObj B ↦
      (k.toPEquiv (kastlSetEquiv A x)).bind (kastlSetEquiv B).symm.toPEquiv) hfg
    change ((((kastlMap f) ((kastlSetEquiv A).symm ((kastlSetEquiv A) x))).bind
        (kastlSetEquiv B).toPEquiv).bind (kastlSetEquiv B).symm.toPEquiv) =
      ((((kastlMap g) ((kastlSetEquiv A).symm ((kastlSetEquiv A) x))).bind
        (kastlSetEquiv B).toPEquiv).bind (kastlSetEquiv B).symm.toPEquiv) at h1
    rw [(kastlSetEquiv A).symm_apply_apply] at h1
    change kastlMap f x = kastlMap g x
    cases hf : kastlMap f x <;> cases hg : kastlMap g x
    · rfl
    · simp [hf, hg, Equiv.toPEquiv] at h1
    · simp [hf, hg, Equiv.toPEquiv] at h1
    · simpa [hf, hg, Equiv.toPEquiv] using h1
  let invObj : (KastlSubcat C).Obj → C := fun X ↦ X.2.choose
  have hinvObj_spec : ∀ X : (KastlSubcat C).Obj, X.1 = kastlSetObj (invObj X) :=
    fun X ↦ X.2.choose_spec
  have hinvObj_toF : ∀ A : C, invObj (toF.obj A) = A :=
    fun A ↦ kastlSetObj_injective (hinvObj_spec (toF.obj A)).symm
  have hinvMap_ex : ∀ {X Y : (KastlSubcat C).Obj} (φ : X ⟶ Y),
      ∃ f : invObj X ⟶ invObj Y,
        φ.1 = eqToHom (hinvObj_spec X) ≫ kastlSetMap f ≫ eqToHom (hinvObj_spec Y).symm := by
    intro X Y φ
    rcases φ.2 with ⟨A, B, hA, hB, f, hf⟩
    have hAX : A = invObj X := kastlSetObj_injective (hA.symm.trans (hinvObj_spec X))
    have hBY : B = invObj Y := kastlSetObj_injective (hB.symm.trans (hinvObj_spec Y))
    subst hAX hBY
    exact ⟨f, hf⟩
  let invF : (KastlSubcat C).Obj ⥤ C :=
    { obj := invObj
      map := fun φ ↦ (hinvMap_ex φ).choose
      map_id := fun X ↦ by
        apply hmap_inj
        have hspec := (hinvMap_ex (𝟙 X)).choose_spec
        rw [kastlSetMap_id]
        have h1 : eqToHom (hinvObj_spec X) ≫ kastlSetMap (hinvMap_ex (𝟙 X)).choose ≫
            eqToHom (hinvObj_spec X).symm = 𝟙 X.1 := hspec.symm
        have h2 : kastlSetMap (hinvMap_ex (𝟙 X)).choose =
            eqToHom (hinvObj_spec X).symm ≫ 𝟙 X.1 ≫ eqToHom (hinvObj_spec X) := by
          rw [← h1]
          simp [Category.assoc]
        simpa using h2
      map_comp := fun {X Y Z} φ ψ ↦ by
        apply hmap_inj
        set f₁ := (hinvMap_ex φ).choose
        set f₂ := (hinvMap_ex ψ).choose
        set f₁₂ := (hinvMap_ex (φ ≫ ψ)).choose
        have hφ : φ.1 = eqToHom (hinvObj_spec X) ≫ kastlSetMap f₁ ≫ eqToHom (hinvObj_spec Y).symm :=
          (hinvMap_ex φ).choose_spec
        have hψ : ψ.1 = eqToHom (hinvObj_spec Y) ≫ kastlSetMap f₂ ≫ eqToHom (hinvObj_spec Z).symm :=
          (hinvMap_ex ψ).choose_spec
        have hφψ : (φ ≫ ψ).1 =
            eqToHom (hinvObj_spec X) ≫ kastlSetMap f₁₂ ≫ eqToHom (hinvObj_spec Z).symm :=
          (hinvMap_ex (φ ≫ ψ)).choose_spec
        rw [kastlSetMap_comp]
        have h1 : eqToHom (hinvObj_spec X) ≫ kastlSetMap f₁₂ ≫ eqToHom (hinvObj_spec Z).symm =
            eqToHom (hinvObj_spec X) ≫ (kastlSetMap f₁ ≫ kastlSetMap f₂) ≫
            eqToHom (hinvObj_spec Z).symm := by
          rw [← hφψ]
          change φ.1 ≫ ψ.1 = _
          rw [hφ, hψ]
          simp [Category.assoc]
        exact (cancel_mono (eqToHom (hinvObj_spec Z).symm)).mp
          ((cancel_epi (eqToHom (hinvObj_spec X))).mp h1) }
  refine ⟨toF, invF, ?_, ?_⟩
  · refine CategoryTheory.Functor.ext (fun A ↦ hinvObj_toF A) (fun {A B} f ↦ ?_)
    apply hmap_inj
    have hspec := (hinvMap_ex (toF.map f)).choose_spec
    change kastlSetMap (invF.map (toF.map f)) =
      kastlSetMap (eqToHom (hinvObj_toF A) ≫ f ≫ eqToHom (hinvObj_toF B).symm)
    rw [kastlSetMap_comp, kastlSetMap_comp, kastlSetMap_eqToHom, kastlSetMap_eqToHom]
    change kastlSetMap f =
      eqToHom (hinvObj_spec (toF.obj A)) ≫
      kastlSetMap (invF.map (toF.map f)) ≫
      eqToHom (hinvObj_spec (toF.obj B)).symm at hspec
    have h2 : kastlSetMap (invF.map (toF.map f)) =
        eqToHom (hinvObj_spec (toF.obj A)).symm ≫ kastlSetMap f ≫
        eqToHom (hinvObj_spec (toF.obj B)) := by
      rw [hspec]
      simp [Category.assoc]
    simpa only [eqToHom_trans, eqToHom_refl] using h2
  · refine CategoryTheory.Functor.ext (fun X ↦ Subtype.ext (hinvObj_spec X).symm)
      (fun {X Y} φ ↦ Subtype.ext ?_)
    have hspec := (hinvMap_ex φ).choose_spec
    change kastlSetMap (invF.map φ) =
      (eqToHom (Subtype.ext (hinvObj_spec X).symm : toF.obj (invF.obj X) = X)).1 ≫ φ.1 ≫
      (eqToHom (Subtype.ext (hinvObj_spec Y).symm : toF.obj (invF.obj Y) = Y).symm).1
    rw [subcat_eqToHom, subcat_eqToHom, hspec]
    change kastlSetMap (hinvMap_ex φ).choose = _
    simp [Category.assoc]

end KastlIso

end Papers.arxiv_2109_05837

end
