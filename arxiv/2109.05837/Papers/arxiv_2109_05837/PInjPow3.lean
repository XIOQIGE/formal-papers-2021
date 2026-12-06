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

public import Papers.arxiv_2109_05837.Kastl

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The Coproduct-Free Model `PInjPow3` (`arXiv:2109.05837`, Example 5.1 / `ex:nocopro`)

This module constructs `PInjPow3`, the full symmetric monoidal join-inverse subcategory of `PInj`
on sets of cardinality `3 ^ n` (`ex:nocopro`, `main.tex:1342-1362`), proves that `PInjPow3` admits
no binary coproducts (`pinjPow3_no_binary_coproduct`), proves that `⊗` preserves joins and that
`PInjPow3` is linearly and strongly pattern-matching, and constructs total, pairwise
codomain-disjoint constant morphisms for the `(⊗, α, β)` language of `ex:nocopro`.
-/

public section

namespace Papers.arxiv_2109_05837

open CategoryTheory
open MonoidalCategory

/-- Objects of the full subcategory `PInjPow3` of `PInj` on sets of cardinality `3 ^ n`
(`ex:nocopro`, `main.tex:1342-1362`). -/
structure PInjPow3 : Type where
  /-- Exponent `n` giving carrier `Fin (3 ^ n)`. -/
  exp : ℕ

/-- Underlying `PInj.{0}` object `Fin (3 ^ A.exp)` of an object of `PInjPow3`. -/
@[expose] def PInjPow3.toPInj (A : PInjPow3) : PInj.{0} :=
  ⟨Fin (3 ^ A.exp)⟩

/-- Morphisms in `PInjPow3`: arbitrary `PInj` morphisms between `Fin (3 ^ A.exp)` and
`Fin (3 ^ B.exp)` (`ex:nocopro`). -/
@[ext] structure PInjPow3Hom (A B : PInjPow3) : Type where
  /-- Underlying morphism in `PInj.{0}`. -/
  toPInjHom : A.toPInj ⟶ B.toPInj

instance : Category.{0} PInjPow3 where
  Hom A B := PInjPow3Hom A B
  id A := ⟨𝟙 A.toPInj⟩
  comp f g := ⟨f.toPInjHom ≫ g.toPInjHom⟩
  id_comp f := PInjPow3Hom.ext (Category.id_comp f.toPInjHom)
  comp_id f := PInjPow3Hom.ext (Category.comp_id f.toPInjHom)
  assoc f g h := PInjPow3Hom.ext (Category.assoc f.toPInjHom g.toPInjHom h.toPInjHom)

@[simp] theorem pinjPow3_id_toPInjHom (A : PInjPow3) :
    (𝟙 A : A ⟶ A).toPInjHom = 𝟙 A.toPInj := by rfl

@[simp] theorem pinjPow3_comp_toPInjHom {A B D : PInjPow3} (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).toPInjHom = f.toPInjHom ≫ g.toPInjHom := by rfl

theorem pinjPow3_toPInjHom_inj {A B : PInjPow3} {f g : A ⟶ B}
    (h : f.toPInjHom = g.toPInjHom) : f = g :=
  PInjPow3Hom.ext h

instance : RestrictionCategory PInjPow3 where
  res f := ⟨res f.toPInjHom⟩
  res_comp_self f := PInjPow3Hom.ext (res_comp_self f.toPInjHom)
  res_comm f g := PInjPow3Hom.ext (res_comm f.toPInjHom g.toPInjHom)
  res_comp_res f g := PInjPow3Hom.ext (res_comp_res f.toPInjHom g.toPInjHom)
  comp_res f g := PInjPow3Hom.ext (comp_res f.toPInjHom g.toPInjHom)

@[simp] theorem pinjPow3_res_toPInjHom {A B : PInjPow3} (f : A ⟶ B) :
    (res f).toPInjHom = res f.toPInjHom := by rfl

instance : InverseCategory PInjPow3 where
  pinv f := ⟨pinv f.toPInjHom⟩
  comp_pinv f := PInjPow3Hom.ext (comp_pinv f.toPInjHom)
  pinv_comp f := PInjPow3Hom.ext (pinv_comp f.toPInjHom)

@[simp] theorem pinjPow3_pinv_toPInjHom {A B : PInjPow3} (f : A ⟶ B) :
    (pinv f).toPInjHom = pinv f.toPInjHom := by rfl

/-- Restriction order in `PInjPow3` agrees with `PInj`. -/
theorem pinjPow3_resLE_iff {A B : PInjPow3} (f g : A ⟶ B) :
    ResLE f g ↔ ResLE f.toPInjHom g.toPInjHom := by
  rw [resLE_iff, resLE_iff]
  constructor
  · intro h
    have h' := congrArg PInjPow3Hom.toPInjHom h
    simpa only [pinjPow3_comp_toPInjHom, pinjPow3_res_toPInjHom] using h'
  · intro h
    exact PInjPow3Hom.ext h

/-- Restriction compatibility in `PInjPow3` agrees with `PInj`. -/
theorem pinjPow3_resCompat_iff {A B : PInjPow3} (f g : A ⟶ B) :
    ResCompat f g ↔ ResCompat f.toPInjHom g.toPInjHom := by
  rw [resCompat_iff, resCompat_iff]
  constructor
  · intro h
    have h' := congrArg PInjPow3Hom.toPInjHom h
    simpa only [pinjPow3_comp_toPInjHom, pinjPow3_res_toPInjHom] using h'
  · intro h
    exact PInjPow3Hom.ext h

/-- Inverse compatibility in `PInjPow3` agrees with `PInj`. -/
theorem pinjPow3_invCompat_iff {A B : PInjPow3} (f g : A ⟶ B) :
    InvCompat f g ↔ InvCompat f.toPInjHom g.toPInjHom := by
  rw [invCompat_iff, invCompat_iff, pinjPow3_resCompat_iff, pinjPow3_resCompat_iff,
    pinjPow3_pinv_toPInjHom, pinjPow3_pinv_toPInjHom]

/-- Setwise inverse compatibility in `PInjPow3` agrees with `PInj`. -/
theorem pinjPow3_setInvCompat_iff {A B : PInjPow3} {S : Set (A ⟶ B)} :
    SetInvCompat S ↔ SetInvCompat (PInjPow3Hom.toPInjHom '' S) := by
  rw [setInvCompat_iff, setInvCompat_iff]
  constructor
  · rintro h _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    exact (pinjPow3_invCompat_iff f g).mp (h f hf g hg)
  · intro h f hf g hg
    exact (pinjPow3_invCompat_iff f g).mpr (h _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩)

noncomputable instance : JoinInverseCategory PInjPow3 where
  sJoin S hS := ⟨sJoin (PInjPow3Hom.toPInjHom '' S) (pinjPow3_setInvCompat_iff.mp hS)⟩
  le_sJoin := fun hS f hf ↦ by
    rw [pinjPow3_resLE_iff]
    exact le_sJoin (pinjPow3_setInvCompat_iff.mp hS) ⟨f, hf, rfl⟩
  sJoin_le := fun hS t ht ↦ by
    rw [pinjPow3_resLE_iff]
    refine sJoin_le (pinjPow3_setInvCompat_iff.mp hS) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact (pinjPow3_resLE_iff s t).mp (ht s hs)
  res_sJoin := fun {_ _} {S} hS ↦ PInjPow3Hom.ext (by
    change res (sJoin (PInjPow3Hom.toPInjHom '' S) (pinjPow3_setInvCompat_iff.mp hS)) =
      sJoin (PInjPow3Hom.toPInjHom '' (res (C := PInjPow3) '' S)) _
    rw [res_sJoin]
    refine sJoin_congr _ _ ?_
    ext x
    simp only [Set.mem_image, exists_exists_and_eq_and]
    rfl)
  sJoin_comp := fun {_ _ _} {S} hS f ↦ PInjPow3Hom.ext (by
    change (sJoin (PInjPow3Hom.toPInjHom '' S) (pinjPow3_setInvCompat_iff.mp hS)) ≫ f.toPInjHom =
      sJoin (PInjPow3Hom.toPInjHom '' ((· ≫ f) '' S)) _
    rw [sJoin_comp]
    refine sJoin_congr _ _ ?_
    ext x
    simp only [Set.mem_image, exists_exists_and_eq_and, pinjPow3_comp_toPInjHom]
    rfl)
  comp_sJoin := fun {_ _ _} g {S} hS ↦ PInjPow3Hom.ext (by
    change g.toPInjHom ≫ (sJoin (PInjPow3Hom.toPInjHom '' S) (pinjPow3_setInvCompat_iff.mp hS)) =
      sJoin (PInjPow3Hom.toPInjHom '' ((g ≫ ·) '' S)) _
    rw [comp_sJoin]
    refine sJoin_congr _ _ ?_
    ext x
    simp only [Set.mem_image, exists_exists_and_eq_and, pinjPow3_comp_toPInjHom]
    rfl)

@[simp] theorem pinjPow3_sJoin_toPInjHom {A B : PInjPow3} {S : Set (A ⟶ B)}
    (hS : SetInvCompat S) :
    (sJoin S hS).toPInjHom =
      sJoin (PInjPow3Hom.toPInjHom '' S) (pinjPow3_setInvCompat_iff.mp hS) := by rfl

private theorem pinjPow3_zeroHom_toPInjHom (A B : PInjPow3) :
    (zeroHom A B).toPInjHom = zeroHom A.toPInj B.toPInj := by
  rw [zeroHom_eq_sJoin, pinjPow3_sJoin_toPInjHom, zeroHom_eq_sJoin]
  refine sJoin_congr _ _ ?_
  simp

private theorem pinjPow3_zeroHom_apply (A B : PInjPow3) (a : Fin (3 ^ A.exp)) :
    (zeroHom A B).toPInjHom.toPEquiv a = none := by
  rw [pinjPow3_zeroHom_toPInjHom]
  exact pinj_zeroHom_apply A.toPInj B.toPInj a

/-- Lift a `PInj` isomorphism between `A.toPInj` and `B.toPInj` to a `PInjPow3` isomorphism. -/
def pinjPow3IsoOfPInj {A B : PInjPow3} (e : A.toPInj ≅ B.toPInj) : A ≅ B where
  hom := ⟨e.hom⟩
  inv := ⟨e.inv⟩
  hom_inv_id := PInjPow3Hom.ext e.hom_inv_id
  inv_hom_id := PInjPow3Hom.ext e.inv_hom_id

/-- Canonical `PInj` isomorphism witnessing `3 ^ m * 3 ^ n = 3 ^ (m + n)`. -/
def pinjPow3TensorIso (A B : PInjPow3) :
    A.toPInj ⊗ B.toPInj ≅ (⟨A.exp + B.exp⟩ : PInjPow3).toPInj :=
  pinjIsoOfEquiv
    (finProdFinEquiv.trans
      { toFun := Fin.cast (pow_add 3 A.exp B.exp).symm
        invFun := Fin.cast (pow_add 3 A.exp B.exp)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })

/-- Canonical `PInj` isomorphism witnessing `1 ≅ Fin (3 ^ 0)`. -/
def pinjPow3UnitIso : 𝟙_ PInj.{0} ≅ (⟨0⟩ : PInjPow3).toPInj :=
  pinjIsoOfEquiv
    { toFun := fun _ ↦ ⟨0, by decide⟩
      invFun := fun _ ↦ PUnit.unit
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Fin.ext (Nat.lt_one_iff.mp x.isLt).symm }

/-- Associator isomorphism in `PInjPow3` transported from `PInj`. -/
def pinjPow3Assoc (A B D : PInjPow3) :
    (⟨(A.exp + B.exp) + D.exp⟩ : PInjPow3) ≅ ⟨A.exp + (B.exp + D.exp)⟩ :=
  pinjPow3IsoOfPInj <|
    (pinjPow3TensorIso ⟨A.exp + B.exp⟩ D).symm ≪≫
      ((pinjPow3TensorIso A B).symm ⊗ᵢ Iso.refl D.toPInj) ≪≫
      (α_ A.toPInj B.toPInj D.toPInj) ≪≫
      (Iso.refl A.toPInj ⊗ᵢ pinjPow3TensorIso B D) ≪≫
      (pinjPow3TensorIso A ⟨B.exp + D.exp⟩)

/-- Left unitor isomorphism in `PInjPow3` transported from `PInj`. -/
def pinjPow3LeftUnitor (A : PInjPow3) : (⟨0 + A.exp⟩ : PInjPow3) ≅ A :=
  pinjPow3IsoOfPInj <|
    (pinjPow3TensorIso ⟨0⟩ A).symm ≪≫
      (pinjPow3UnitIso.symm ⊗ᵢ Iso.refl A.toPInj) ≪≫ (λ_ A.toPInj)

/-- Right unitor isomorphism in `PInjPow3` transported from `PInj`. -/
def pinjPow3RightUnitor (A : PInjPow3) : (⟨A.exp + 0⟩ : PInjPow3) ≅ A :=
  pinjPow3IsoOfPInj <|
    (pinjPow3TensorIso A ⟨0⟩).symm ≪≫
      (Iso.refl A.toPInj ⊗ᵢ pinjPow3UnitIso.symm) ≪≫ (ρ_ A.toPInj)

/-- Symmetry braiding isomorphism in `PInjPow3` transported from `PInj`. -/
def pinjPow3Braiding (A B : PInjPow3) :
    (⟨A.exp + B.exp⟩ : PInjPow3) ≅ ⟨B.exp + A.exp⟩ :=
  pinjPow3IsoOfPInj <|
    (pinjPow3TensorIso A B).symm ≪≫ (β_ A.toPInj B.toPInj) ≪≫ (pinjPow3TensorIso B A)

/-- Tensor product of morphisms in `PInjPow3`. -/
def pinjPow3TensorHom {A₁ B₁ A₂ B₂ : PInjPow3} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    (⟨A₁.exp + A₂.exp⟩ : PInjPow3) ⟶ ⟨B₁.exp + B₂.exp⟩ :=
  ⟨(pinjPow3TensorIso A₁ A₂).inv ≫ (f.toPInjHom ⊗ₘ g.toPInjHom) ≫
    (pinjPow3TensorIso B₁ B₂).hom⟩

/-- Left whiskering in `PInjPow3`. -/
def pinjPow3WhiskerLeft (A : PInjPow3) {B₁ B₂ : PInjPow3} (g : B₁ ⟶ B₂) :
    (⟨A.exp + B₁.exp⟩ : PInjPow3) ⟶ ⟨A.exp + B₂.exp⟩ :=
  ⟨(pinjPow3TensorIso A B₁).inv ≫ (A.toPInj ◁ g.toPInjHom) ≫
    (pinjPow3TensorIso A B₂).hom⟩

/-- Right whiskering in `PInjPow3`. -/
def pinjPow3WhiskerRight {A₁ A₂ : PInjPow3} (f : A₁ ⟶ A₂) (B : PInjPow3) :
    (⟨A₁.exp + B.exp⟩ : PInjPow3) ⟶ ⟨A₂.exp + B.exp⟩ :=
  ⟨(pinjPow3TensorIso A₁ B).inv ≫ (f.toPInjHom ▷ B.toPInj) ≫
    (pinjPow3TensorIso A₂ B).hom⟩

private theorem pinjPow3TensorHom_toPInjHom {A₁ B₁ A₂ B₂ : PInjPow3}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    (pinjPow3TensorHom f g).toPInjHom =
      (pinjPow3TensorIso A₁ A₂).inv ≫ (f.toPInjHom ⊗ₘ g.toPInjHom) ≫
        (pinjPow3TensorIso B₁ B₂).hom := rfl

private theorem pinjPow3WhiskerLeft_toPInjHom (A : PInjPow3) {B₁ B₂ : PInjPow3}
    (g : B₁ ⟶ B₂) :
    (pinjPow3WhiskerLeft A g).toPInjHom =
      (pinjPow3TensorIso A B₁).inv ≫ (A.toPInj ◁ g.toPInjHom) ≫
        (pinjPow3TensorIso A B₂).hom := rfl

private theorem pinjPow3WhiskerRight_toPInjHom {A₁ A₂ : PInjPow3}
    (f : A₁ ⟶ A₂) (B : PInjPow3) :
    (pinjPow3WhiskerRight f B).toPInjHom =
      (pinjPow3TensorIso A₁ B).inv ≫ (f.toPInjHom ▷ B.toPInj) ≫
        (pinjPow3TensorIso A₂ B).hom := rfl

private theorem pinjPow3Assoc_hom_eq (A B D : PInjPow3) :
    (pinjPow3Assoc A B D).hom.toPInjHom =
      (pinjPow3TensorIso ⟨A.exp + B.exp⟩ D).inv ≫
        ((pinjPow3TensorIso A B).inv ⊗ₘ 𝟙 D.toPInj) ≫
        (α_ A.toPInj B.toPInj D.toPInj).hom ≫
        (𝟙 A.toPInj ⊗ₘ (pinjPow3TensorIso B D).hom) ≫
        (pinjPow3TensorIso A ⟨B.exp + D.exp⟩).hom := by
  simp only [pinjPow3Assoc, pinjPow3IsoOfPInj, Iso.trans_hom, tensorIso_hom, Iso.symm_hom,
    Iso.refl_hom]

private theorem pinjPow3Assoc_inv_eq (A B D : PInjPow3) :
    (pinjPow3Assoc A B D).inv.toPInjHom =
      (pinjPow3TensorIso A ⟨B.exp + D.exp⟩).inv ≫
        (𝟙 A.toPInj ⊗ₘ (pinjPow3TensorIso B D).inv) ≫
        (α_ A.toPInj B.toPInj D.toPInj).inv ≫
        ((pinjPow3TensorIso A B).hom ⊗ₘ 𝟙 D.toPInj) ≫
        (pinjPow3TensorIso ⟨A.exp + B.exp⟩ D).hom := by
  simp only [pinjPow3Assoc, pinjPow3IsoOfPInj, Iso.trans_inv, tensorIso_inv, Iso.symm_inv,
    Iso.refl_inv, Category.assoc]

private theorem pinjPow3LeftUnitor_hom_eq (A : PInjPow3) :
    (pinjPow3LeftUnitor A).hom.toPInjHom =
      (pinjPow3TensorIso ⟨0⟩ A).inv ≫
        (pinjPow3UnitIso.inv ⊗ₘ 𝟙 A.toPInj) ≫ (λ_ A.toPInj).hom := by
  simp only [pinjPow3LeftUnitor, pinjPow3IsoOfPInj, Iso.trans_hom, tensorIso_hom, Iso.symm_hom,
    Iso.refl_hom]

private theorem pinjPow3RightUnitor_hom_eq (A : PInjPow3) :
    (pinjPow3RightUnitor A).hom.toPInjHom =
      (pinjPow3TensorIso A ⟨0⟩).inv ≫
        (𝟙 A.toPInj ⊗ₘ pinjPow3UnitIso.inv) ≫ (ρ_ A.toPInj).hom := by
  simp only [pinjPow3RightUnitor, pinjPow3IsoOfPInj, Iso.trans_hom, tensorIso_hom, Iso.symm_hom,
    Iso.refl_hom]

private theorem pinjPow3Braiding_hom_eq (A B : PInjPow3) :
    (pinjPow3Braiding A B).hom.toPInjHom =
      (pinjPow3TensorIso A B).inv ≫ (β_ A.toPInj B.toPInj).hom ≫
        (pinjPow3TensorIso B A).hom := by
  simp only [pinjPow3Braiding, pinjPow3IsoOfPInj, Iso.trans_hom, Iso.symm_hom]

instance : MonoidalCategory PInjPow3 where
  tensorObj A B := ⟨A.exp + B.exp⟩
  tensorUnit := ⟨0⟩
  tensorHom := pinjPow3TensorHom
  whiskerLeft := pinjPow3WhiskerLeft
  whiskerRight := pinjPow3WhiskerRight
  associator := pinjPow3Assoc
  leftUnitor := pinjPow3LeftUnitor
  rightUnitor := pinjPow3RightUnitor
  tensorHom_def f g := PInjPow3Hom.ext (by
    simp only [pinjPow3_comp_toPInjHom, pinjPow3TensorHom_toPInjHom,
      pinjPow3WhiskerRight_toPInjHom, pinjPow3WhiskerLeft_toPInjHom,
      Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.tensorHom_def_assoc])
  id_tensorHom_id A B := PInjPow3Hom.ext (by
    simp [pinjPow3TensorHom_toPInjHom])
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := PInjPow3Hom.ext (by
    simp only [pinjPow3_comp_toPInjHom, pinjPow3TensorHom_toPInjHom,
      Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc])
  whiskerLeft_id A B := PInjPow3Hom.ext (by
    simp [pinjPow3WhiskerLeft_toPInjHom])
  id_whiskerRight A B := PInjPow3Hom.ext (by
    simp [pinjPow3WhiskerRight_toPInjHom])
  associator_naturality {A₁ A₂ A₃ B₁ B₂ B₃} f₁ f₂ f₃ := PInjPow3Hom.ext (by
    let μ := pinjPow3TensorIso
    simp only [pinjPow3_comp_toPInjHom, pinjPow3TensorHom_toPInjHom, pinjPow3Assoc_hom_eq,
      Category.assoc, Iso.hom_inv_id_assoc]
    have hL : (((μ A₁ A₂).inv ≫ (f₁.toPInjHom ⊗ₘ f₂.toPInjHom) ≫ (μ B₁ B₂).hom) ⊗ₘ
          f₃.toPInjHom) ≫ ((μ B₁ B₂).inv ⊗ₘ 𝟙 B₃.toPInj) =
        ((μ A₁ A₂).inv ⊗ₘ 𝟙 A₃.toPInj) ≫ ((f₁.toPInjHom ⊗ₘ f₂.toPInjHom) ⊗ₘ f₃.toPInjHom) := by
      rw [← Category.id_comp f₃.toPInjHom, MonoidalCategory.tensorHom_comp_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom]
      simp [Category.assoc]
    have hR : (𝟙 A₁.toPInj ⊗ₘ (μ A₂ A₃).hom) ≫
        (f₁.toPInjHom ⊗ₘ ((μ A₂ A₃).inv ≫ (f₂.toPInjHom ⊗ₘ f₃.toPInjHom) ≫ (μ B₂ B₃).hom)) =
        (f₁.toPInjHom ⊗ₘ (f₂.toPInjHom ⊗ₘ f₃.toPInjHom)) ≫
        (𝟙 B₁.toPInj ⊗ₘ (μ B₂ B₃).hom) := by
      rw [← Category.comp_id f₁.toPInjHom, ← Category.id_comp f₁.toPInjHom,
        MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]
      simp
    rw [reassoc_of% hL, reassoc_of% hR]
    simp only [MonoidalCategory.associator_naturality_assoc]
    rfl)
  leftUnitor_naturality {A B} f := PInjPow3Hom.ext (by
    simp only [pinjPow3_comp_toPInjHom, pinjPow3WhiskerLeft_toPInjHom,
      pinjPow3LeftUnitor_hom_eq, Category.assoc, Iso.hom_inv_id_assoc]
    have h1 : ((⟨0⟩ : PInjPow3).toPInj ◁ f.toPInjHom) ≫ (pinjPow3UnitIso.inv ⊗ₘ 𝟙 B.toPInj) =
        (pinjPow3UnitIso.inv ⊗ₘ 𝟙 A.toPInj) ≫ (𝟙 (𝟙_ PInj.{0}) ⊗ₘ f.toPInjHom) := by
      rw [← MonoidalCategory.id_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]
      simp
    rw [reassoc_of% h1, MonoidalCategory.id_tensorHom,
      MonoidalCategory.leftUnitor_naturality])
  rightUnitor_naturality {A B} f := PInjPow3Hom.ext (by
    simp only [pinjPow3_comp_toPInjHom, pinjPow3WhiskerRight_toPInjHom,
      pinjPow3RightUnitor_hom_eq, Category.assoc, Iso.hom_inv_id_assoc]
    have h1 : (f.toPInjHom ▷ (⟨0⟩ : PInjPow3).toPInj) ≫ (𝟙 B.toPInj ⊗ₘ pinjPow3UnitIso.inv) =
        (𝟙 A.toPInj ⊗ₘ pinjPow3UnitIso.inv) ≫ (f.toPInjHom ⊗ₘ 𝟙 (𝟙_ PInj.{0})) := by
      rw [← MonoidalCategory.tensorHom_id,
        MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]
      simp
    rw [reassoc_of% h1, MonoidalCategory.tensorHom_id,
      MonoidalCategory.rightUnitor_naturality])
  pentagon A B C D := PInjPow3Hom.ext (by
    let μ := pinjPow3TensorIso
    simp only [pinjPow3_comp_toPInjHom, pinjPow3WhiskerRight_toPInjHom,
      pinjPow3WhiskerLeft_toPInjHom, pinjPow3Assoc_hom_eq, Category.assoc,
      MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
      Iso.hom_inv_id_assoc]
    have hL1 : ((μ A ⟨B.exp + C.exp⟩).hom ▷ D.toPInj) ≫
        ((μ A ⟨B.exp + C.exp⟩).inv ⊗ₘ 𝟙 D.toPInj) = 𝟙 _ := by
      rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom]
      simp
    have hL2 : (𝟙 A.toPInj ⊗ₘ (μ ⟨B.exp + C.exp⟩ D).hom) ≫
        (A.toPInj ◁ (μ ⟨B.exp + C.exp⟩ D).inv) = 𝟙 _ := by
      rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]
      simp
    have hL3 : ((𝟙 A.toPInj ⊗ₘ (μ B C).hom) ▷ D.toPInj) ≫ (α_ A.toPInj _ D.toPInj).hom =
        (α_ A.toPInj (B.toPInj ⊗ C.toPInj) D.toPInj).hom ≫
        (A.toPInj ◁ ((μ B C).hom ▷ D.toPInj)) := by
      rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom,
        ← MonoidalCategory.tensorHom_id]
      exact MonoidalCategory.associator_naturality (𝟙 A.toPInj) (μ B C).hom (𝟙 D.toPInj)
    have hL4 : (A.toPInj ◁ ((μ B C).hom ▷ D.toPInj)) ≫
        (A.toPInj ◁ ((μ B C).inv ⊗ₘ 𝟙 D.toPInj)) = 𝟙 _ := by
      rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.tensorHom_id,
        MonoidalCategory.tensorHom_comp_tensorHom]
      simp
    have hnatR1 : (α_ (⟨A.exp + B.exp⟩ : PInjPow3).toPInj C.toPInj D.toPInj).hom ≫
        ((μ A B).inv ▷ (C.toPInj ⊗ D.toPInj)) =
        (((μ A B).inv ⊗ₘ 𝟙 C.toPInj) ▷ D.toPInj) ≫
        (α_ (A.toPInj ⊗ B.toPInj) C.toPInj D.toPInj).hom := by
      rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.tensorHom_id,
        ← MonoidalCategory.id_tensorHom_id]
      exact (MonoidalCategory.associator_naturality (μ A B).inv (𝟙 C.toPInj) (𝟙 D.toPInj)).symm
    have hnatR2 : ((A.toPInj ⊗ B.toPInj) ◁ (μ C D).hom) ≫
        (α_ A.toPInj B.toPInj (⟨C.exp + D.exp⟩ : PInjPow3).toPInj).hom =
        (α_ A.toPInj B.toPInj (C.toPInj ⊗ D.toPInj)).hom ≫
        (A.toPInj ◁ (𝟙 B.toPInj ⊗ₘ (μ C D).hom)) := by
      rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.id_tensorHom,
        ← MonoidalCategory.id_tensorHom_id]
      exact MonoidalCategory.associator_naturality (𝟙 A.toPInj) (𝟙 B.toPInj) (μ C D).hom
    have hR1 : (𝟙 (⟨A.exp + B.exp⟩ : PInjPow3).toPInj ⊗ₘ (μ C D).hom) ≫
        ((μ A B).inv ⊗ₘ 𝟙 (⟨C.exp + D.exp⟩ : PInjPow3).toPInj) =
        ((μ A B).inv ▷ (C.toPInj ⊗ D.toPInj)) ≫ ((A.toPInj ⊗ B.toPInj) ◁ (μ C D).hom) := by
      rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]
      simp
    have hL1' : ((μ A ⟨B.exp + C.exp⟩).hom ▷ D.toPInj) ≫
        ((μ A ⟨B.exp + C.exp⟩).inv ⊗ₘ 𝟙 D.toPInj) ≫
        (α_ A.toPInj (⟨B.exp + C.exp⟩ : PInjPow3).toPInj D.toPInj).hom =
        (α_ A.toPInj (⟨B.exp + C.exp⟩ : PInjPow3).toPInj D.toPInj).hom := by
      rw [reassoc_of% hL1]
    rw [reassoc_of% hL1', reassoc_of% hL2, reassoc_of% hL3, reassoc_of% hL4,
      reassoc_of% hR1, reassoc_of% hnatR1, reassoc_of% hnatR2, MonoidalCategory.pentagon_assoc,
      MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
    rfl)
  triangle A B := PInjPow3Hom.ext (by
    let μ := pinjPow3TensorIso
    simp only [pinjPow3_comp_toPInjHom, pinjPow3WhiskerLeft_toPInjHom,
      pinjPow3WhiskerRight_toPInjHom, pinjPow3Assoc_hom_eq, pinjPow3LeftUnitor_hom_eq,
      pinjPow3RightUnitor_hom_eq, Category.assoc, MonoidalCategory.comp_whiskerRight,
      MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_assoc]
    have h1 : (𝟙 A.toPInj ⊗ₘ (μ ⟨0⟩ B).hom) ≫ (A.toPInj ◁ (μ ⟨0⟩ B).inv) = 𝟙 _ := by
      rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]
      simp
    have hna : (α_ A.toPInj (⟨0⟩ : PInjPow3).toPInj B.toPInj).hom ≫
        (A.toPInj ◁ (pinjPow3UnitIso.inv ⊗ₘ 𝟙 B.toPInj)) =
        ((𝟙 A.toPInj ⊗ₘ pinjPow3UnitIso.inv) ▷ B.toPInj) ≫
        (α_ A.toPInj (𝟙_ PInj.{0}) B.toPInj).hom := by
      rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id]
      exact (MonoidalCategory.associator_naturality
        (𝟙 A.toPInj) pinjPow3UnitIso.inv (𝟙 B.toPInj)).symm
    have htri : (α_ A.toPInj (𝟙_ PInj.{0}) B.toPInj).hom ≫ (A.toPInj ◁ (λ_ B.toPInj).hom) =
        (ρ_ A.toPInj).hom ▷ B.toPInj :=
      MonoidalCategory.triangle A.toPInj B.toPInj
    rw [reassoc_of% h1, reassoc_of% hna, reassoc_of% htri, MonoidalCategory.tensorHom_id])

@[simp] theorem pinjPow3_tensorHom_toPInjHom {A₁ B₁ A₂ B₂ : PInjPow3}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    (f ⊗ₘ g).toPInjHom =
      (pinjPow3TensorIso A₁ A₂).inv ≫ (f.toPInjHom ⊗ₘ g.toPInjHom) ≫
        (pinjPow3TensorIso B₁ B₂).hom := by rfl

@[simp] theorem pinjPow3_whiskerLeft_toPInjHom (A : PInjPow3) {B₁ B₂ : PInjPow3}
    (g : B₁ ⟶ B₂) :
    (A ◁ g).toPInjHom =
      (pinjPow3TensorIso A B₁).inv ≫ (A.toPInj ◁ g.toPInjHom) ≫
        (pinjPow3TensorIso A B₂).hom := by rfl

@[simp] theorem pinjPow3_whiskerRight_toPInjHom {A₁ A₂ : PInjPow3}
    (f : A₁ ⟶ A₂) (B : PInjPow3) :
    (f ▷ B).toPInjHom =
      (pinjPow3TensorIso A₁ B).inv ≫ (f.toPInjHom ▷ B.toPInj) ≫
        (pinjPow3TensorIso A₂ B).hom := by rfl

@[simp] theorem pinjPow3_associator_hom_toPInjHom (A B D : PInjPow3) :
    (α_ A B D).hom.toPInjHom = (pinjPow3Assoc A B D).hom.toPInjHom := by rfl

@[simp] theorem pinjPow3_associator_inv_toPInjHom (A B D : PInjPow3) :
    (α_ A B D).inv.toPInjHom = (pinjPow3Assoc A B D).inv.toPInjHom := by rfl

theorem pinjPow3_hexagon_forward (A B D : PInjPow3) :
    (α_ A B D).hom ≫ (pinjPow3Braiding A (B ⊗ D)).hom ≫ (α_ B D A).hom =
      ((pinjPow3Braiding A B).hom ▷ D) ≫
        (α_ B A D).hom ≫ (B ◁ (pinjPow3Braiding A D).hom) := by
  apply PInjPow3Hom.ext
  let μ := pinjPow3TensorIso
  simp only [pinjPow3_comp_toPInjHom, pinjPow3_whiskerLeft_toPInjHom,
    pinjPow3_whiskerRight_toPInjHom, pinjPow3_associator_hom_toPInjHom,
    pinjPow3Assoc_hom_eq, pinjPow3Braiding_hom_eq,
    Category.assoc, MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  dsimp only [MonoidalCategoryStruct.tensorObj]
  simp only [Iso.hom_inv_id_assoc]
  have hL3 : ((μ B D).hom ▷ A.toPInj) ≫ ((μ B D).inv ⊗ₘ 𝟙 A.toPInj) = 𝟙 _ := by
    rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom]
    simp
  have hR1 : ((μ B A).hom ▷ D.toPInj) ≫ ((μ B A).inv ⊗ₘ 𝟙 D.toPInj) = 𝟙 _ := by
    rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom]
    simp
  have hR2 : (𝟙 B.toPInj ⊗ₘ (μ A D).hom) ≫ (B.toPInj ◁ (μ A D).inv) = 𝟙 _ := by
    rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]
    simp
  have hnatL'' : (𝟙 A.toPInj ⊗ₘ (μ B D).hom) ≫
      (β_ A.toPInj (⟨B.exp + D.exp⟩ : PInjPow3).toPInj).hom =
      (β_ A.toPInj (B.toPInj ⊗ D.toPInj)).hom ≫ ((μ B D).hom ▷ A.toPInj) := by
    rw [MonoidalCategory.id_tensorHom]
    exact BraidedCategory.braiding_naturality_right A.toPInj (μ B D).hom
  rw [reassoc_of% hnatL'', reassoc_of% hL3, reassoc_of% hR1, reassoc_of% hR2,
    BraidedCategory.hexagon_forward_assoc, MonoidalCategory.tensorHom_id,
    MonoidalCategory.id_tensorHom]

theorem pinjPow3_hexagon_reverse (A B D : PInjPow3) :
    (α_ A B D).inv ≫ (pinjPow3Braiding (A ⊗ B) D).hom ≫ (α_ D A B).inv =
      (A ◁ (pinjPow3Braiding B D).hom) ≫
        (α_ A D B).inv ≫ ((pinjPow3Braiding A D).hom ▷ B) := by
  apply PInjPow3Hom.ext
  let μ := pinjPow3TensorIso
  simp only [pinjPow3_comp_toPInjHom, pinjPow3_whiskerLeft_toPInjHom,
    pinjPow3_whiskerRight_toPInjHom, pinjPow3_associator_inv_toPInjHom,
    pinjPow3Assoc_inv_eq, pinjPow3Braiding_hom_eq,
    Category.assoc, MonoidalCategory.comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  dsimp only [MonoidalCategoryStruct.tensorObj]
  simp only [Iso.hom_inv_id_assoc]
  have hnatL' : ((μ A B).hom ⊗ₘ 𝟙 D.toPInj) ≫
      (β_ (⟨A.exp + B.exp⟩ : PInjPow3).toPInj D.toPInj).hom =
      (β_ (A.toPInj ⊗ B.toPInj) D.toPInj).hom ≫ (D.toPInj ◁ (μ A B).hom) := by
    rw [MonoidalCategory.tensorHom_id]
    exact BraidedCategory.braiding_naturality_left (μ A B).hom D.toPInj
  have hL2' : (D.toPInj ◁ (μ A B).hom) ≫ (𝟙 D.toPInj ⊗ₘ (μ A B).inv) = 𝟙 _ := by
    rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]
    simp
  have hR1 : (A.toPInj ◁ (μ D B).hom) ≫ (𝟙 A.toPInj ⊗ₘ (μ D B).inv) = 𝟙 _ := by
    rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom]
    simp
  have hR2 : ((μ A D).hom ⊗ₘ 𝟙 B.toPInj) ≫ ((μ A D).inv ▷ B.toPInj) = 𝟙 _ := by
    rw [← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom]
    simp
  rw [reassoc_of% hnatL', reassoc_of% hL2', reassoc_of% hR1, reassoc_of% hR2,
    BraidedCategory.hexagon_reverse_assoc, MonoidalCategory.id_tensorHom,
    MonoidalCategory.tensorHom_id]

instance : SymmetricCategory PInjPow3 where
  braiding := pinjPow3Braiding
  braiding_naturality_right {X Y₁ Y₂} f := PInjPow3Hom.ext (by
    simp only [pinjPow3_comp_toPInjHom, pinjPow3_whiskerLeft_toPInjHom,
      pinjPow3_whiskerRight_toPInjHom, pinjPow3Braiding_hom_eq,
      Category.assoc, Iso.hom_inv_id_assoc]
    rw [BraidedCategory.braiding_naturality_right_assoc])
  braiding_naturality_left {X₁ X₂} f Y := PInjPow3Hom.ext (by
    simp only [pinjPow3_comp_toPInjHom, pinjPow3_whiskerLeft_toPInjHom,
      pinjPow3_whiskerRight_toPInjHom, pinjPow3Braiding_hom_eq,
      Category.assoc, Iso.hom_inv_id_assoc]
    rw [BraidedCategory.braiding_naturality_left_assoc])
  hexagon_forward := pinjPow3_hexagon_forward
  hexagon_reverse := pinjPow3_hexagon_reverse
  symmetry A B := PInjPow3Hom.ext (by
    simp only [pinjPow3_comp_toPInjHom, pinjPow3Braiding_hom_eq, pinjPow3_id_toPInjHom,
      Category.assoc, Iso.hom_inv_id_assoc]
    rw [SymmetricCategory.symmetry_assoc, Iso.inv_hom_id])

/-- In `PInjPow3`, `⊗` preserves joins on the right (`ex:nocopro`). -/
theorem pinjPow3_tensorHom_sJoin_right {A₁ B₁ A₂ B₂ : PInjPow3} (f : A₁ ⟶ B₁)
    {S : Set (A₂ ⟶ B₂)} (hS : SetInvCompat S) :
    f ⊗ₘ sJoin S hS = sJoin ((f ⊗ₘ ·) '' S) (setInvCompat_tensorHom_right f hS) := by
  apply PInjPow3Hom.ext
  have hL : (f ⊗ₘ sJoin S hS).toPInjHom =
      (pinjPow3TensorIso A₁ A₂).inv ≫
        (f.toPInjHom ⊗ₘ
          sJoin (PInjPow3Hom.toPInjHom '' S) (pinjPow3_setInvCompat_iff.mp hS)) ≫
        (pinjPow3TensorIso B₁ B₂).hom := rfl
  rw [hL, JoinInverseRigCategory.tensorHom_sJoin_right (C := PInj.{0}) f.toPInjHom
      (pinjPow3_setInvCompat_iff.mp hS),
    sJoin_comp (C := PInj.{0}), comp_sJoin (C := PInj.{0}), pinjPow3_sJoin_toPInjHom]
  refine sJoin_congr _ _ ?_
  ext z
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨f ⊗ₘ g, ⟨g, hg, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨g.toPInjHom, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-- In `PInjPow3`, `⊗` preserves joins on the left (`ex:nocopro`). -/
theorem pinjPow3_tensorHom_sJoin_left {A₁ B₁ A₂ B₂ : PInjPow3}
    {S : Set (A₁ ⟶ B₁)} (hS : SetInvCompat S) (g : A₂ ⟶ B₂) :
    sJoin S hS ⊗ₘ g = sJoin ((· ⊗ₘ g) '' S) (setInvCompat_tensorHom_left hS g) := by
  apply PInjPow3Hom.ext
  have hL : (sJoin S hS ⊗ₘ g).toPInjHom =
      (pinjPow3TensorIso A₁ A₂).inv ≫
        (sJoin (PInjPow3Hom.toPInjHom '' S) (pinjPow3_setInvCompat_iff.mp hS) ⊗ₘ
          g.toPInjHom) ≫
        (pinjPow3TensorIso B₁ B₂).hom := rfl
  rw [hL, JoinInverseRigCategory.tensorHom_sJoin_left (C := PInj.{0})
      (pinjPow3_setInvCompat_iff.mp hS) g.toPInjHom,
    sJoin_comp (C := PInj.{0}), comp_sJoin (C := PInj.{0}), pinjPow3_sJoin_toPInjHom]
  refine sJoin_congr _ _ ?_
  ext z
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨f ⊗ₘ g, ⟨f, hf, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨f.toPInjHom, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-- `PInjPow3` is linearly pattern-matching without having coproducts (`ex:nocopro`). -/
theorem pinjPow3_isLinearlyPatternMatching : IsLinearlyPatternMatching PInjPow3 :=
  joinInverseCategory_linearlyPatternMatching

/-- `PInjPow3` is strongly pattern-matching without having coproducts (`ex:nocopro`). -/
theorem pinjPow3_isStronglyPatternMatching : IsStronglyPatternMatching PInjPow3 :=
  joinInverseCategory_stronglyPatternMatching

/-- Constant `c_α : 1 ⟶ ⟦α⟧` (`⟨0⟩ ⟶ ⟨0⟩`) for the one-constant enum type `α` (`ex:nocopro`). -/
def pinjPow3AlphaConst : (⟨0⟩ : PInjPow3) ⟶ ⟨0⟩ := 𝟙 (⟨0⟩ : PInjPow3)

/-- Three constants `c_β^i : 1 ⟶ ⟦β⟧` (`⟨0⟩ ⟶ ⟨1⟩`, i.e., `Fin 1 ⟶ Fin 3`) for `β`
(`ex:nocopro`, `main.tex:1344-1350`). -/
def pinjPow3BetaConst (i : Fin 3) : (⟨0⟩ : PInjPow3) ⟶ ⟨1⟩ :=
  ⟨⟨{ toFun := fun _ ↦ some ⟨i.val, by rw [pow_one]; exact i.isLt⟩
      invFun := fun (b : Fin (3 ^ 1)) ↦
        if b.val = i.val then some ⟨0, by decide⟩ else none
      inv := fun a (b : Fin (3 ^ 1)) ↦ by
        have ha : a = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
        subst ha
        by_cases hbi : b.val = i.val
        · have hb : b = ⟨i.val, by rw [pow_one]; exact i.isLt⟩ := Fin.ext hbi
          subst hb
          simp
        · simp only [hbi, ↓reduceIte]
          constructor
          · intro h
            cases h
          · intro h
            exact absurd (congrArg Fin.val (Option.some.inj h)).symm hbi }⟩⟩

private theorem pinjPow3BetaConst_apply (i : Fin 3) (a : Fin (3 ^ 0)) :
    (pinjPow3BetaConst i).toPInjHom.toPEquiv a =
      some ⟨i.val, by rw [pow_one]; exact i.isLt⟩ := rfl

private theorem pinjPow3BetaConst_symm_apply (i : Fin 3) (b : Fin (3 ^ 1)) :
    (pinjPow3BetaConst i).toPInjHom.toPEquiv.symm b =
      if b.val = i.val then some ⟨0, by decide⟩ else none := rfl

/-- Each `c_β^i` is total (`ex:nocopro`). -/
theorem pinjPow3_betaConst_total (i : Fin 3) : IsTotal (pinjPow3BetaConst i) := by
  rw [isTotal_iff]
  apply PInjPow3Hom.ext
  refine PInjHom.ext_apply fun a ↦ ?_
  have ha : a = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp a.isLt)
  subst ha
  change ((pinjPow3BetaConst i).toPInjHom.toPEquiv ⟨0, by decide⟩).bind
      (pinjPow3BetaConst i).toPInjHom.toPEquiv.symm = some ⟨0, by decide⟩
  rw [pinjPow3BetaConst_apply]
  dsimp only [Option.bind]
  rw [pinjPow3BetaConst_symm_apply]
  simp

/-- Distinct constants `c_β^i, c_β^j` have disjoint codomains (`ex:nocopro`). -/
theorem pinjPow3_betaConst_disjoint {i j : Fin 3} (hij : i ≠ j) :
    DisjointHom (pinv (pinjPow3BetaConst i)) (pinv (pinjPow3BetaConst j)) := by
  rw [disjointHom_iff]
  apply PInjPow3Hom.ext
  refine PInjHom.ext_apply fun (b : Fin (3 ^ 1)) ↦ ?_
  have hz : (zeroHom (⟨1⟩ : PInjPow3) ⟨1⟩).toPInjHom.toPEquiv b = none :=
    pinjPow3_zeroHom_apply ⟨1⟩ ⟨1⟩ b
  rw [hz]
  change (((pinjPow3BetaConst i).toPInjHom.toPEquiv.symm b).bind
      (pinjPow3BetaConst i).toPInjHom.toPEquiv).bind
    (fun y ↦ ((pinjPow3BetaConst j).toPInjHom.toPEquiv.symm y).bind
      (pinjPow3BetaConst j).toPInjHom.toPEquiv) = none
  rw [pinjPow3BetaConst_symm_apply]
  split_ifs with hbi
  · dsimp only [Option.bind]
    rw [pinjPow3BetaConst_apply]
    dsimp only [Option.bind]
    rw [pinjPow3BetaConst_symm_apply]
    have hbj : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    simp [hbj]
  · rfl

/-- In `PInjPow3`, `𝟙 ⟨0⟩` (on `Fin 1`) is strongly non-decomposable (`ex:nocopro`). -/
theorem pinjPow3_id1_snd : IsStronglyNonDecomposable (𝟙 (⟨0⟩ : PInjPow3)) := by
  rw [isStronglyNonDecomposable_iff_le_eq_zero_or_eq]
  intro f _
  let z0 : Fin (3 ^ (0 : ℕ)) := ⟨0, by decide⟩
  cases hf : f.toPInjHom.toPEquiv z0 with
  | none =>
    left
    apply PInjPow3Hom.ext
    refine PInjHom.ext_apply fun x ↦ ?_
    have hx : x = z0 := Fin.ext (Nat.lt_one_iff.mp x.isLt)
    rw [hx, hf]
    exact (pinjPow3_zeroHom_apply ⟨0⟩ ⟨0⟩ z0).symm
  | some y =>
    right
    apply PInjPow3Hom.ext
    refine PInjHom.ext_apply fun x ↦ ?_
    have hx : x = z0 := Fin.ext (Nat.lt_one_iff.mp x.isLt)
    have hy : y = z0 := Fin.ext (Nat.lt_one_iff.mp y.isLt)
    rw [hx, hf, hy]
    rfl

private def finSingletonPEquiv {n : ℕ} (x : Fin n) : Fin n ≃. Fin 1 where
  toFun a := if a = x then some ⟨0, by decide⟩ else none
  invFun _ := some x
  inv a b := by
    have hb : b = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hb
    by_cases hax : a = x
    · subst hax; simp
    · simp [hax, Ne.symm hax]

private theorem finSingletonPEquiv_apply {n : ℕ} (x a : Fin n) :
    finSingletonPEquiv x a = if a = x then some ⟨0, by decide⟩ else none := rfl

/-- Example `ex:nocopro` (`main.tex:1352-1354`): `PInjPow3` does not admit a binary coproduct of
`⟨0⟩` (`Fin 1`) with itself. -/
theorem pinjPow3_no_binary_coproduct :
    ∀ (S : PInjPow3) (i₁ i₂ : (⟨0⟩ : PInjPow3) ⟶ S),
      ¬ (∀ (Z : PInjPow3) (f₁ f₂ : (⟨0⟩ : PInjPow3) ⟶ Z),
        ∃! u : S ⟶ Z, i₁ ≫ u = f₁ ∧ i₂ ≫ u = f₂) := by
  rintro ⟨e⟩ i₁ i₂ hcop
  let P0 : PInjPow3 := ⟨0⟩
  let S : PInjPow3 := ⟨e⟩
  let z0 : Fin (3 ^ (0 : ℕ)) := ⟨0, by decide⟩
  cases h1 : i₁.toPInjHom.toPEquiv z0 with
  | none =>
    rcases hcop P0 (𝟙 P0) (zeroHom P0 P0) with ⟨u, ⟨hu1, _⟩, _⟩
    have hev := congrArg (fun k : P0 ⟶ P0 ↦ k.toPInjHom.toPEquiv z0) hu1
    change (i₁.toPInjHom.toPEquiv z0).bind u.toPInjHom.toPEquiv = some z0 at hev
    rw [h1] at hev
    cases hev
  | some x₁ =>
    cases h2 : i₂.toPInjHom.toPEquiv z0 with
    | none =>
      rcases hcop P0 (zeroHom P0 P0) (𝟙 P0) with ⟨u, ⟨_, hu2⟩, _⟩
      have hev := congrArg (fun k : P0 ⟶ P0 ↦ k.toPInjHom.toPEquiv z0) hu2
      change (i₂.toPInjHom.toPEquiv z0).bind u.toPInjHom.toPEquiv = some z0 at hev
      rw [h2] at hev
      cases hev
    | some x₂ =>
      have hne : x₁ ≠ x₂ := by
        intro heq
        rcases hcop P0 (𝟙 P0) (zeroHom P0 P0) with ⟨u, ⟨hu1, hu2⟩, _⟩
        have hev1 := congrArg (fun k : P0 ⟶ P0 ↦ k.toPInjHom.toPEquiv z0) hu1
        have hev2 := congrArg (fun k : P0 ⟶ P0 ↦ k.toPInjHom.toPEquiv z0) hu2
        change (i₁.toPInjHom.toPEquiv z0).bind u.toPInjHom.toPEquiv = some z0 at hev1
        change (i₂.toPInjHom.toPEquiv z0).bind u.toPInjHom.toPEquiv =
          (zeroHom P0 P0).toPInjHom.toPEquiv z0 at hev2
        rw [h1, Option.bind_some] at hev1
        rw [h2, Option.bind_some, ← heq, hev1, pinjPow3_zeroHom_apply] at hev2
        cases hev2
      have hcard : 3 ≤ 3 ^ e := by
        cases e with
        | zero =>
          exfalso
          apply hne
          exact Fin.ext ((Nat.lt_one_iff.mp x₁.isLt).trans (Nat.lt_one_iff.mp x₂.isLt).symm)
        | succ k =>
          calc 3 = 3 ^ 1 := by decide
            _ ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.zero_le k))
      have hex3 : ∃ x₃ : Fin (3 ^ e), x₃ ≠ x₁ ∧ x₃ ≠ x₂ := by
        let a0 : Fin (3 ^ e) := ⟨0, by omega⟩
        let a1 : Fin (3 ^ e) := ⟨1, by omega⟩
        let a2 : Fin (3 ^ e) := ⟨2, by omega⟩
        have ha01 : a0 ≠ a1 := fun h ↦ by
          have hv := congrArg Fin.val h; simp [a0, a1] at hv
        have ha02 : a0 ≠ a2 := fun h ↦ by
          have hv := congrArg Fin.val h; simp [a0, a2] at hv
        have ha12 : a1 ≠ a2 := fun h ↦ by
          have hv := congrArg Fin.val h; simp [a1, a2] at hv
        by_cases h0 : a0 ≠ x₁ ∧ a0 ≠ x₂
        · exact ⟨a0, h0⟩
        · by_cases h1' : a1 ≠ x₁ ∧ a1 ≠ x₂
          · exact ⟨a1, h1'⟩
          · have hx0 : a0 = x₁ ∨ a0 = x₂ := by tauto
            have hx1 : a1 = x₁ ∨ a1 = x₂ := by tauto
            refine ⟨a2, ?_, ?_⟩
            · intro ha2
              rcases hx0 with rfl | rfl <;> rcases hx1 with h' | h'
              · exact ha01 h'.symm
              · exact ha02 ha2.symm
              · exact ha12 (h'.trans ha2.symm)
              · exact ha01 h'.symm
            · intro ha2
              rcases hx0 with rfl | rfl <;> rcases hx1 with h' | h'
              · exact ha01 h'.symm
              · exact ha12 (h'.trans ha2.symm)
              · exact ha02 ha2.symm
              · exact ha01 h'.symm
      rcases hex3 with ⟨x₃, hx31, hx32⟩
      let u₁ : S ⟶ P0 := zeroHom S P0
      let u₂ : S ⟶ P0 := ⟨⟨finSingletonPEquiv x₃⟩⟩
      have hu1_spec : i₁ ≫ u₁ = zeroHom P0 P0 ∧ i₂ ≫ u₁ = zeroHom P0 P0 :=
        ⟨comp_zeroHom i₁, comp_zeroHom i₂⟩
      have hu2_spec : i₁ ≫ u₂ = zeroHom P0 P0 ∧ i₂ ≫ u₂ = zeroHom P0 P0 := by
        constructor
        · apply PInjPow3Hom.ext
          refine PInjHom.ext_apply fun a ↦ ?_
          have ha : a = z0 := Fin.ext (Nat.lt_one_iff.mp a.isLt)
          rw [ha]
          change (i₁.toPInjHom.toPEquiv z0).bind u₂.toPInjHom.toPEquiv =
            (zeroHom P0 P0).toPInjHom.toPEquiv z0
          rw [h1, Option.bind_some, pinjPow3_zeroHom_apply]
          let x₁' : Fin (3 ^ e) := x₁
          change (if x₁' = x₃ then some z0 else none) = none
          have hne₁ : x₁' ≠ x₃ := Ne.symm hx31
          simp [hne₁]
        · apply PInjPow3Hom.ext
          refine PInjHom.ext_apply fun a ↦ ?_
          have ha : a = z0 := Fin.ext (Nat.lt_one_iff.mp a.isLt)
          rw [ha]
          change (i₂.toPInjHom.toPEquiv z0).bind u₂.toPInjHom.toPEquiv =
            (zeroHom P0 P0).toPInjHom.toPEquiv z0
          rw [h2, Option.bind_some, pinjPow3_zeroHom_apply]
          let x₂' : Fin (3 ^ e) := x₂
          change (if x₂' = x₃ then some z0 else none) = none
          have hne₂ : x₂' ≠ x₃ := Ne.symm hx32
          simp [hne₂]
      rcases hcop P0 (zeroHom P0 P0) (zeroHom P0 P0) with ⟨u, _, huniq⟩
      have heq : u₁ = u₂ := (huniq u₁ hu1_spec).trans (huniq u₂ hu2_spec).symm
      have hev := congrArg (fun k : S ⟶ P0 ↦ k.toPInjHom.toPEquiv x₃) heq
      have hz1 : u₁.toPInjHom.toPEquiv x₃ = none := pinjPow3_zeroHom_apply S P0 x₃
      have hz2 : u₂.toPInjHom.toPEquiv x₃ = some z0 := by
        change finSingletonPEquiv x₃ x₃ = some z0
        rw [finSingletonPEquiv_apply]
        simp [z0]
      rw [hz1, hz2] at hev
      cases hev

end Papers.arxiv_2109_05837

end
