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

public import Papers.arxiv_2109_05837.PIdPlus

import Mathlib.Tactic.FinCases

/-!
# The `SubPId⊕_{a,b,c}` Model (`arXiv:2109.05837`, Example 4.16)

This module constructs `SubPId⊕_{a,b,c}` (`ex:pidsub`, `main.tex:1667-1676`), the join inverse rig
subcategory of `PId⊕_{Fin 3}` whose morphisms carry only labels from `{{0}, {0, 1}, {0, 1, 2}}`
(representing `{a}`, `{a, b}`, and `{a, b, c}`). It provides a non-trivial adequate model of
reversible pattern-matching in which `𝟙 1` is linearly non-decomposable (`lnd`) and nonzero, yet
strictly not strongly non-decomposable (`¬ snd`).

## Main definitions

- `AllowedSubPIdLabel`: predicate for the three linearly ordered labels `{0}`, `{0, 1}`, `Set.univ`.
- `SubPIdPlus`, `SubPIdPlusHom`: objects and morphisms of `SubPId⊕_{a,b,c}`.

## Main results

- `subPIdPlus_id1_ne_zero`: `𝟙 1 ≠ 0` in `SubPId⊕_{a,b,c}`.
- `subPIdPlus_id1_lnd`: `𝟙 1` is linearly non-decomposable in `SubPId⊕_{a,b,c}`.
- `subPIdPlus_id1_not_snd`: `𝟙 1` is not strongly non-decomposable in `SubPId⊕_{a,b,c}`.
-/

public section

namespace Papers.arxiv_2109_05837

open CategoryTheory
open MonoidalCategory
open BraidedCategory

universe u

/-- The three non-empty allowed label sets `{0}`, `{0, 1}`, and `{0, 1, 2}` (representing
`{a}`, `{a, b}`, and `{a, b, c}`) in `SubPId⊕_{a,b,c}` (`ex:pidsub`). -/
def AllowedSubPIdLabel (X : Set (Fin 3)) : Prop :=
  X = ({0} : Set (Fin 3)) ∨ X = {0, 1} ∨ X = Set.univ

/-- `Set.univ` is an allowed label in `SubPId⊕_{a,b,c}`. -/
theorem allowedSubPIdLabel_univ : AllowedSubPIdLabel Set.univ := Or.inr (Or.inr rfl)

/-- Allowed labels in `SubPId⊕_{a,b,c}` are closed under binary intersection. -/
theorem allowedSubPIdLabel_inter {X Y : Set (Fin 3)}
    (hX : AllowedSubPIdLabel X) (hY : AllowedSubPIdLabel Y) :
    AllowedSubPIdLabel (X ∩ Y) := by
  rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
  · left; simp
  · left; ext i; fin_cases i <;> simp
  · left; simp
  · left; ext i; fin_cases i <;> simp
  · right; left; simp
  · right; left; simp
  · left; simp
  · right; left; simp
  · right; right; simp

/-- Allowed labels in `SubPId⊕_{a,b,c}` are linearly ordered by inclusion. -/
theorem allowedSubPIdLabel_total {X Y : Set (Fin 3)}
    (hX : AllowedSubPIdLabel X) (hY : AllowedSubPIdLabel Y) : X ⊆ Y ∨ Y ⊆ X := by
  rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
  · left; exact Set.Subset.refl _
  · left
    intro i hi
    simp only [Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
    exact Or.inl hi
  · left; exact Set.subset_univ _
  · right
    intro i hi
    simp only [Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff] at hi ⊢
    exact Or.inl hi
  · left; exact Set.Subset.refl _
  · left; exact Set.subset_univ _
  · right; exact Set.subset_univ _
  · right; exact Set.subset_univ _
  · left; exact Set.Subset.refl _

private theorem allowedSubPIdLabel_iUnion {ι : Sort*} {F : ι → Set (Fin 3)}
    (hne : Nonempty ι) (hF : ∀ i, AllowedSubPIdLabel (F i)) :
    AllowedSubPIdLabel (⋃ i, F i) := by
  by_cases h2 : ∃ i, F i = Set.univ
  · rcases h2 with ⟨i, hi⟩
    right; right
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨i, by rw [hi]; trivial⟩
  · by_cases h1 : ∃ i, F i = ({0, 1} : Set (Fin 3))
    · rcases h1 with ⟨i, hi⟩
      right; left
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨j, hxj⟩
        rcases hF j with hj | hj | hj
        · rw [hj] at hxj
          simp only [Fin.isValue, Set.mem_insert_iff, Set.mem_singleton_iff] at hxj ⊢
          exact Or.inl hxj
        · rwa [hj] at hxj
        · exact False.elim (h2 ⟨j, hj⟩)
      · intro hx
        exact ⟨i, by rwa [hi]⟩
    · left
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨j, hxj⟩
        rcases hF j with hj | hj | hj
        · rwa [hj] at hxj
        · exact False.elim (h1 ⟨j, hj⟩)
        · exact False.elim (h2 ⟨j, hj⟩)
      · intro hx
        rcases hne with ⟨i₀⟩
        rcases hF i₀ with hi₀ | hi₀ | hi₀
        · exact ⟨i₀, by rwa [hi₀]⟩
        · exact False.elim (h1 ⟨i₀, hi₀⟩)
        · exact False.elim (h2 ⟨i₀, hi₀⟩)

/-- Objects of `SubPId⊕_{a,b,c}` (`ex:pidsub`, `main.tex:1667-1676`). -/
structure SubPIdPlus : Type (u + 1) where
  /-- The underlying carrier type. -/
  carrier : Type u

/-- Morphisms in `SubPId⊕_{a,b,c}`: morphisms of `PId⊕_{Fin 3}` whose labels on their domain
belong to `{{0}, {0, 1}, {0, 1, 2}}`. -/
@[ext] structure SubPIdPlusHom (A B : SubPIdPlus.{u}) : Type u where
  /-- The underlying `PId⊕_{Fin 3}` morphism. -/
  toPIdPlus : (⟨A.carrier⟩ : PIdPlus.{u} (Fin 3)) ⟶ ⟨B.carrier⟩
  /-- Every point in the domain carries one of the three allowed labels. -/
  label_allowed : ∀ a, (toPIdPlus.toPEquiv a).isSome → AllowedSubPIdLabel (toPIdPlus.label a)

instance : Category.{u} SubPIdPlus.{u} where
  Hom A B := SubPIdPlusHom A B
  id A := ⟨𝟙 (⟨A.carrier⟩ : PIdPlus.{u} (Fin 3)), fun _ _ ↦ allowedSubPIdLabel_univ⟩
  comp f g :=
    ⟨f.toPIdPlus ≫ g.toPIdPlus, fun a hsome ↦ by
      rw [pidPlus_comp_label]
      change ((f.toPIdPlus.toPEquiv a).bind g.toPIdPlus.toPEquiv).isSome at hsome
      cases hf : f.toPIdPlus.toPEquiv a with
      | none => simp [hf] at hsome
      | some b =>
        simp only [hf, Option.bind_some] at hsome
        simp only [hsome, ↓reduceIte]
        exact allowedSubPIdLabel_inter (f.label_allowed a (by simp [hf]))
          (g.label_allowed b hsome)⟩
  id_comp f := SubPIdPlusHom.ext (Category.id_comp f.toPIdPlus)
  comp_id f := SubPIdPlusHom.ext (Category.comp_id f.toPIdPlus)
  assoc f g h := SubPIdPlusHom.ext (Category.assoc f.toPIdPlus g.toPIdPlus h.toPIdPlus)

/-- Underlying `PId⊕_{Fin 3}` morphism of an identity in `SubPId⊕_{a,b,c}`. -/
@[simp] theorem subPIdPlus_id_toPIdPlus (A : SubPIdPlus.{u}) :
    (𝟙 A : A ⟶ A).toPIdPlus = 𝟙 (⟨A.carrier⟩ : PIdPlus.{u} (Fin 3)) := by rfl

/-- Underlying `PId⊕_{Fin 3}` morphism of a composite in `SubPId⊕_{a,b,c}`. -/
@[simp] theorem subPIdPlus_comp_toPIdPlus {A B D : SubPIdPlus.{u}} (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).toPIdPlus = f.toPIdPlus ≫ g.toPIdPlus := by rfl

instance : RestrictionCategory SubPIdPlus.{u} where
  res f := ⟨res f.toPIdPlus, fun a hsome ↦ by
    rw [pidPlus_res_toPEquiv] at hsome
    rw [pidPlus_res_label]
    cases hf : f.toPIdPlus.toPEquiv a with
    | none => simp [pequivRes_apply, hf] at hsome
    | some _ => exact f.label_allowed a (by simp [hf])⟩
  res_comp_self f := SubPIdPlusHom.ext (res_comp_self f.toPIdPlus)
  res_comm f g := SubPIdPlusHom.ext (res_comm f.toPIdPlus g.toPIdPlus)
  res_comp_res f g := SubPIdPlusHom.ext (res_comp_res f.toPIdPlus g.toPIdPlus)
  comp_res f g := SubPIdPlusHom.ext (comp_res f.toPIdPlus g.toPIdPlus)

/-- Underlying `PId⊕_{Fin 3}` morphism of a restriction in `SubPId⊕_{a,b,c}`. -/
@[simp] theorem subPIdPlus_res_toPIdPlus {A B : SubPIdPlus.{u}} (f : A ⟶ B) :
    (res f).toPIdPlus = res f.toPIdPlus := by rfl

instance : InverseCategory SubPIdPlus.{u} where
  pinv f := ⟨pinv f.toPIdPlus, fun b hsome ↦ by
    rw [pidPlus_pinv_toPEquiv] at hsome
    rw [pidPlus_pinv_label]
    cases hsym : f.toPIdPlus.toPEquiv.symm b with
    | none => simp [hsym] at hsome
    | some a =>
      have hfwd := (PEquiv.eq_some_iff f.toPIdPlus.toPEquiv).mp hsym
      exact f.label_allowed a (by simp [hfwd])⟩
  comp_pinv f := SubPIdPlusHom.ext (comp_pinv f.toPIdPlus)
  pinv_comp f := SubPIdPlusHom.ext (pinv_comp f.toPIdPlus)

/-- Underlying `PId⊕_{Fin 3}` morphism of a partial inverse in `SubPId⊕_{a,b,c}`. -/
@[simp] theorem subPIdPlus_pinv_toPIdPlus {A B : SubPIdPlus.{u}} (f : A ⟶ B) :
    (pinv f).toPIdPlus = pinv f.toPIdPlus := by rfl

/-- Restriction order in `SubPId⊕_{a,b,c}` agrees with the restriction order in `PId⊕_{Fin 3}`. -/
theorem subPIdPlus_resLE_iff {A B : SubPIdPlus.{u}} (f g : A ⟶ B) :
    ResLE f g ↔ ResLE f.toPIdPlus g.toPIdPlus := by
  rw [resLE_iff, resLE_iff]
  constructor
  · intro h
    simpa only [subPIdPlus_comp_toPIdPlus, subPIdPlus_res_toPIdPlus] using
      congrArg SubPIdPlusHom.toPIdPlus h
  · intro h
    exact SubPIdPlusHom.ext (by simpa only [subPIdPlus_comp_toPIdPlus, subPIdPlus_res_toPIdPlus])

/-- Inverse compatibility in `SubPId⊕_{a,b,c}` agrees with `PId⊕_{Fin 3}`. -/
theorem subPIdPlus_invCompat_iff {A B : SubPIdPlus.{u}} (f g : A ⟶ B) :
    InvCompat f g ↔ InvCompat f.toPIdPlus g.toPIdPlus := by
  rw [invCompat_iff, invCompat_iff]
  simp only [resCompat_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by simpa only [subPIdPlus_comp_toPIdPlus, subPIdPlus_res_toPIdPlus] using
        congrArg SubPIdPlusHom.toPIdPlus h₁,
      by simpa only [subPIdPlus_comp_toPIdPlus, subPIdPlus_res_toPIdPlus,
        subPIdPlus_pinv_toPIdPlus] using congrArg SubPIdPlusHom.toPIdPlus h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨SubPIdPlusHom.ext (by
        simpa only [subPIdPlus_comp_toPIdPlus, subPIdPlus_res_toPIdPlus] using h₁),
      SubPIdPlusHom.ext (by
        simpa only [subPIdPlus_comp_toPIdPlus, subPIdPlus_res_toPIdPlus,
          subPIdPlus_pinv_toPIdPlus] using h₂)⟩

/-- Image of an inverse-compatible set of `SubPId⊕_{a,b,c}` morphisms in `PId⊕_{Fin 3}` is
inverse-compatible. -/
theorem setInvCompat_subPIdPlus_val {A B : SubPIdPlus.{u}} {T : Set (A ⟶ B)}
    (hT : SetInvCompat T) : SetInvCompat (SubPIdPlusHom.toPIdPlus '' T) := by
  rw [setInvCompat_iff] at hT ⊢
  rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
  exact (subPIdPlus_invCompat_iff f g).mp (hT f hf g hg)

/-- Join of an inverse-compatible set of morphisms in `SubPId⊕_{a,b,c}`. -/
@[expose] noncomputable def subPIdPlusSJoin {A B : SubPIdPlus.{u}}
    (T : Set (A ⟶ B)) (hT : SetInvCompat T) : A ⟶ B where
  toPIdPlus := sJoin (SubPIdPlusHom.toPIdPlus '' T) (setInvCompat_subPIdPlus_val hT)
  label_allowed a hsome := by
    cases hj : (sJoin (SubPIdPlusHom.toPIdPlus '' T)
        (setInvCompat_subPIdPlus_val hT)).toPEquiv a with
    | none => simp [hj] at hsome
    | some b =>
      rcases (pidPlus_sJoin_toPEquiv_eq_some_iff _ a b).mp hj with ⟨_, ⟨f₀, hf₀, rfl⟩, hf₀a⟩
      rw [pidPlus_sJoin_label]
      let ι := { f : A ⟶ B // f ∈ T ∧ (f.toPIdPlus.toPEquiv a).isSome }
      have hne : Nonempty ι := ⟨⟨f₀, hf₀, by simp [hf₀a]⟩⟩
      have heq : (⋃ (g ∈ SubPIdPlusHom.toPIdPlus '' T) (_ : (g.toPEquiv a).isSome), g.label a) =
          ⋃ i : ι, i.1.toPIdPlus.label a := by
        ext s
        simp only [Set.mem_iUnion, Set.mem_image]
        constructor
        · rintro ⟨_, ⟨f, hf, rfl⟩, hfsome, hs⟩
          exact ⟨⟨f, hf, hfsome⟩, hs⟩
        · rintro ⟨⟨f, hf, hfsome⟩, hs⟩
          exact ⟨f.toPIdPlus, ⟨f, hf, rfl⟩, hfsome, hs⟩
      rw [heq]
      exact allowedSubPIdLabel_iUnion hne fun i ↦ i.1.label_allowed a i.2.2

noncomputable instance : JoinInverseCategory SubPIdPlus.{u} where
  sJoin := subPIdPlusSJoin
  le_sJoin hT f hf := (subPIdPlus_resLE_iff _ _).mpr
    (le_sJoin (setInvCompat_subPIdPlus_val hT) ⟨f, hf, rfl⟩)
  sJoin_le hT g hg := (subPIdPlus_resLE_iff _ _).mpr
    (sJoin_le (setInvCompat_subPIdPlus_val hT) (by
      rintro _ ⟨f, hf, rfl⟩
      exact (subPIdPlus_resLE_iff f g).mp (hg f hf)))
  res_sJoin := fun {_ _} {T} hT ↦ SubPIdPlusHom.ext (by
    change res (sJoin _ _) = sJoin _ _
    rw [res_sJoin]
    exact sJoin_congr _ _ (by rw [Set.image_image, Set.image_image]; rfl))
  sJoin_comp := fun {_ _ _} {T} hT g ↦ SubPIdPlusHom.ext (by
    change sJoin _ _ ≫ g.toPIdPlus = sJoin _ _
    rw [sJoin_comp]
    exact sJoin_congr _ _ (by rw [Set.image_image, Set.image_image]; rfl))
  comp_sJoin := fun {_ _ _} g {T} hT ↦ SubPIdPlusHom.ext (by
    change g.toPIdPlus ≫ sJoin _ _ = sJoin _ _
    rw [comp_sJoin]
    exact sJoin_congr _ _ (by rw [Set.image_image, Set.image_image]; rfl))

/-- Underlying `PId⊕_{Fin 3}` morphism of a join in `SubPId⊕_{a,b,c}`. -/
theorem subPIdPlus_sJoin_toPIdPlus {A B : SubPIdPlus.{u}} {T : Set (A ⟶ B)} (hT : SetInvCompat T) :
    (sJoin T hT).toPIdPlus =
      sJoin (SubPIdPlusHom.toPIdPlus '' T) (setInvCompat_subPIdPlus_val hT) := by rfl

/-- Underlying `PId⊕_{Fin 3}` morphism of a zero morphism in `SubPId⊕_{a,b,c}`. -/
theorem subPIdPlus_zeroHom_toPIdPlus (A B : SubPIdPlus.{u}) :
    (zeroHom A B).toPIdPlus = zeroHom (⟨A.carrier⟩ : PIdPlus.{u} (Fin 3)) ⟨B.carrier⟩ := by
  rw [zeroHom_eq_sJoin, zeroHom_eq_sJoin, subPIdPlus_sJoin_toPIdPlus]
  exact sJoin_congr _ _ (Set.image_empty _)

/-- Lift an equivalence `A.carrier ≃ B.carrier` to an isomorphism in `SubPId⊕_{a,b,c}`. -/
@[expose] def subPIdPlusIsoOfEquiv {A B : SubPIdPlus.{u}} (e : A.carrier ≃ B.carrier) : A ≅ B where
  hom := ⟨(pidPlusIsoOfEquiv (S := Fin 3) (A := ⟨A.carrier⟩) (B := ⟨B.carrier⟩) e).hom,
    fun _ _ ↦ allowedSubPIdLabel_univ⟩
  inv := ⟨(pidPlusIsoOfEquiv (S := Fin 3) (A := ⟨A.carrier⟩) (B := ⟨B.carrier⟩) e).inv,
    fun _ _ ↦ allowedSubPIdLabel_univ⟩
  hom_inv_id := SubPIdPlusHom.ext
    (pidPlusIsoOfEquiv (S := Fin 3) (A := ⟨A.carrier⟩) (B := ⟨B.carrier⟩) e).hom_inv_id
  inv_hom_id := SubPIdPlusHom.ext
    (pidPlusIsoOfEquiv (S := Fin 3) (A := ⟨A.carrier⟩) (B := ⟨B.carrier⟩) e).inv_hom_id

/-- Tensor product of morphisms in `SubPId⊕_{a,b,c}`. -/
@[expose] def subPIdPlusTensorHom {A₁ B₁ A₂ B₂ : SubPIdPlus.{u}}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    (⟨A₁.carrier × A₂.carrier⟩ : SubPIdPlus.{u}) ⟶ ⟨B₁.carrier × B₂.carrier⟩ where
  toPIdPlus := f.toPIdPlus ⊗ₘ g.toPIdPlus
  label_allowed p hsome := by
    rw [pidPlus_tensorHom_toPEquiv] at hsome
    rw [pidPlus_tensorHom_label]
    cases hf : f.toPIdPlus.toPEquiv p.1 with
    | none => simp [pequivProdMap_apply, hf] at hsome
    | some _ =>
      cases hg : g.toPIdPlus.toPEquiv p.2 with
      | none => simp [pequivProdMap_apply, hf, hg] at hsome
      | some _ =>
        simp only [Option.isSome_some, and_self, ↓reduceIte]
        exact allowedSubPIdLabel_inter (f.label_allowed p.1 (by simp [hf]))
          (g.label_allowed p.2 (by simp [hg]))

instance : MonoidalCategory SubPIdPlus.{u} where
  tensorObj A B := ⟨A.carrier × B.carrier⟩
  tensorUnit := ⟨PUnit.{u + 1}⟩
  tensorHom := subPIdPlusTensorHom
  whiskerLeft A _ _ g := subPIdPlusTensorHom (𝟙 A) g
  whiskerRight f B := subPIdPlusTensorHom f (𝟙 B)
  associator A B D := subPIdPlusIsoOfEquiv (Equiv.prodAssoc A.carrier B.carrier D.carrier)
  leftUnitor A := subPIdPlusIsoOfEquiv (Equiv.punitProd A.carrier)
  rightUnitor A := subPIdPlusIsoOfEquiv (Equiv.prodPUnit A.carrier)
  tensorHom_def f g := SubPIdPlusHom.ext (MonoidalCategory.tensorHom_def f.toPIdPlus g.toPIdPlus)
  id_tensorHom_id A B := SubPIdPlusHom.ext
    (MonoidalCategory.id_tensorHom_id (⟨A.carrier⟩ : PIdPlus.{u} (Fin 3)) ⟨B.carrier⟩)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := SubPIdPlusHom.ext
    (MonoidalCategory.tensorHom_comp_tensorHom f₁.toPIdPlus f₂.toPIdPlus g₁.toPIdPlus g₂.toPIdPlus)
  whiskerLeft_id A B := SubPIdPlusHom.ext
    (MonoidalCategory.whiskerLeft_id (⟨A.carrier⟩ : PIdPlus.{u} (Fin 3)) ⟨B.carrier⟩)
  id_whiskerRight A B := SubPIdPlusHom.ext
    (MonoidalCategory.id_whiskerRight (⟨A.carrier⟩ : PIdPlus.{u} (Fin 3)) ⟨B.carrier⟩)
  associator_naturality f₁ f₂ f₃ := SubPIdPlusHom.ext
    (MonoidalCategory.associator_naturality f₁.toPIdPlus f₂.toPIdPlus f₃.toPIdPlus)
  leftUnitor_naturality f := SubPIdPlusHom.ext
    (MonoidalCategory.leftUnitor_naturality f.toPIdPlus)
  rightUnitor_naturality f := SubPIdPlusHom.ext
    (MonoidalCategory.rightUnitor_naturality f.toPIdPlus)
  pentagon A B D E := SubPIdPlusHom.ext
    (MonoidalCategory.pentagon
      (⟨A.carrier⟩ : PIdPlus.{u} (Fin 3)) ⟨B.carrier⟩ ⟨D.carrier⟩ ⟨E.carrier⟩)
  triangle A B := SubPIdPlusHom.ext
    (MonoidalCategory.triangle (⟨A.carrier⟩ : PIdPlus.{u} (Fin 3)) ⟨B.carrier⟩)

/-- Underlying `PId⊕_{Fin 3}` morphism of a tensor product in `SubPId⊕_{a,b,c}`. -/
@[simp] theorem subPIdPlus_tensorHom_toPIdPlus {A₁ B₁ A₂ B₂ : SubPIdPlus.{u}}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    (f ⊗ₘ g).toPIdPlus = f.toPIdPlus ⊗ₘ g.toPIdPlus := by rfl

instance : SymmetricCategory SubPIdPlus.{u} where
  braiding A B := subPIdPlusIsoOfEquiv (Equiv.prodComm A.carrier B.carrier)
  braiding_naturality_right := fun X _ _ f ↦ SubPIdPlusHom.ext
    (BraidedCategory.braiding_naturality_right (⟨X.carrier⟩ : PIdPlus.{u} (Fin 3)) f.toPIdPlus)
  braiding_naturality_left := fun f X ↦ SubPIdPlusHom.ext
    (BraidedCategory.braiding_naturality_left f.toPIdPlus (⟨X.carrier⟩ : PIdPlus.{u} (Fin 3)))
  hexagon_forward := fun A B D ↦ SubPIdPlusHom.ext
    (BraidedCategory.hexagon_forward (⟨A.carrier⟩ : PIdPlus.{u} (Fin 3)) ⟨B.carrier⟩ ⟨D.carrier⟩)
  hexagon_reverse := fun A B D ↦ SubPIdPlusHom.ext
    (BraidedCategory.hexagon_reverse (⟨A.carrier⟩ : PIdPlus.{u} (Fin 3)) ⟨B.carrier⟩ ⟨D.carrier⟩)
  symmetry := fun A B ↦ SubPIdPlusHom.ext
    (SymmetricCategory.symmetry (⟨A.carrier⟩ : PIdPlus.{u} (Fin 3)) ⟨B.carrier⟩)

/-- Disjointness sum bifunctor on `SubPId⊕_{a,b,c}`. -/
@[expose] noncomputable def subPIdPlusSumFunctor :
    SubPIdPlus.{u} × SubPIdPlus.{u} ⥤ SubPIdPlus.{u} where
  obj p := ⟨p.1.carrier ⊕ p.2.carrier⟩
  map fg := ⟨sumMap fg.1.toPIdPlus fg.2.toPIdPlus, fun x hsome ↦ by
    rw [pidPlus_sumMap_toPEquiv] at hsome
    cases x with
    | inl a =>
      rw [pidPlus_sumMap_label_inl]
      exact fg.1.label_allowed a (by simpa [pequivSumMap_inl] using hsome)
    | inr b =>
      rw [pidPlus_sumMap_label_inr]
      exact fg.2.label_allowed b (by simpa [pequivSumMap_inr] using hsome)⟩
  map_id p := SubPIdPlusHom.ext
    (DisjointnessTensor.sumFunctor.map_id
      ((⟨p.1.carrier⟩ : PIdPlus.{u} (Fin 3)), (⟨p.2.carrier⟩ : PIdPlus.{u} (Fin 3))))
  map_comp {X Y Z} f g := SubPIdPlusHom.ext (by
    change sumMap (f.1.toPIdPlus ≫ g.1.toPIdPlus) (f.2.toPIdPlus ≫ g.2.toPIdPlus) =
      sumMap f.1.toPIdPlus f.2.toPIdPlus ≫ sumMap g.1.toPIdPlus g.2.toPIdPlus
    exact DisjointnessTensor.sumFunctor.map_comp
      (X := ((⟨X.1.carrier⟩ : PIdPlus.{u} (Fin 3)), ⟨X.2.carrier⟩))
      (Y := ((⟨Y.1.carrier⟩ : PIdPlus.{u} (Fin 3)), ⟨Y.2.carrier⟩))
      (Z := ((⟨Z.1.carrier⟩ : PIdPlus.{u} (Fin 3)), ⟨Z.2.carrier⟩))
      (f.1.toPIdPlus, f.2.toPIdPlus) (g.1.toPIdPlus, g.2.toPIdPlus))

noncomputable instance : DisjointnessTensor SubPIdPlus.{u} where
  sumFunctor := subPIdPlusSumFunctor
  zeroObj := ⟨PEmpty.{u + 1}⟩
  sumLeftUnitor A := subPIdPlusIsoOfEquiv (Equiv.emptySum PEmpty A.carrier)
  sumRightUnitor A := subPIdPlusIsoOfEquiv (Equiv.sumEmpty A.carrier PEmpty)
  inl A B := ⟨DisjointnessTensor.inl (⟨A.carrier⟩ : PIdPlus.{u} (Fin 3)) ⟨B.carrier⟩,
    fun _ _ ↦ allowedSubPIdLabel_univ⟩
  inr A B := ⟨DisjointnessTensor.inr (⟨A.carrier⟩ : PIdPlus.{u} (Fin 3)) ⟨B.carrier⟩,
    fun _ _ ↦ allowedSubPIdLabel_univ⟩
  inl_total A B := (isTotal_iff _).mpr (SubPIdPlusHom.ext
    ((isTotal_iff _).mp
      (DisjointnessTensor.inl_total (⟨A.carrier⟩ : PIdPlus.{u} (Fin 3)) ⟨B.carrier⟩)))
  inr_total A B := (isTotal_iff _).mpr (SubPIdPlusHom.ext
    ((isTotal_iff _).mp
      (DisjointnessTensor.inr_total (⟨A.carrier⟩ : PIdPlus.{u} (Fin 3)) ⟨B.carrier⟩)))
  inl_inr_disjoint A B := by
    refine SubPIdPlusHom.ext ?_
    have h := DisjointnessTensor.inl_inr_disjoint (⟨A.carrier⟩ : PIdPlus.{u} (Fin 3)) ⟨B.carrier⟩
    change res (pinv (DisjointnessTensor.inl (⟨A.carrier⟩ : PIdPlus.{u} (Fin 3)) ⟨B.carrier⟩)) ≫
        res (pinv (DisjointnessTensor.inr (⟨A.carrier⟩ : PIdPlus.{u} (Fin 3)) ⟨B.carrier⟩)) =
      (zeroHom (⟨A.carrier ⊕ B.carrier⟩ : SubPIdPlus.{u}) ⟨A.carrier ⊕ B.carrier⟩).toPIdPlus
    rw [subPIdPlus_zeroHom_toPIdPlus]
    exact h

/-- Underlying `PId⊕_{Fin 3}` morphism of a sum map in `SubPId⊕_{a,b,c}`. -/
@[simp] theorem subPIdPlus_sumMap_toPIdPlus {A₁ B₁ A₂ B₂ : SubPIdPlus.{u}}
    (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    (sumMap f g).toPIdPlus = sumMap f.toPIdPlus g.toPIdPlus := by rfl

noncomputable instance : JoinInverseRigCategory SubPIdPlus.{u} where
  tensorHom_sJoin_right := fun {_ _ _ _} f {T} hT ↦ SubPIdPlusHom.ext (by
    rw [subPIdPlus_tensorHom_toPIdPlus, subPIdPlus_sJoin_toPIdPlus, subPIdPlus_sJoin_toPIdPlus,
      JoinInverseRigCategory.tensorHom_sJoin_right]
    exact sJoin_congr _ _ (by rw [Set.image_image, Set.image_image]; rfl))
  tensorHom_sJoin_left := fun {_ _ _ _} {T} hT g ↦ SubPIdPlusHom.ext (by
    rw [subPIdPlus_tensorHom_toPIdPlus, subPIdPlus_sJoin_toPIdPlus, subPIdPlus_sJoin_toPIdPlus,
      JoinInverseRigCategory.tensorHom_sJoin_left]
    exact sJoin_congr _ _ (by rw [Set.image_image, Set.image_image]; rfl))
  sumMap_sJoin_right := fun {_ _ _ _} f {T} hT hne ↦ SubPIdPlusHom.ext (by
    rw [subPIdPlus_sumMap_toPIdPlus, subPIdPlus_sJoin_toPIdPlus, subPIdPlus_sJoin_toPIdPlus,
      JoinInverseRigCategory.sumMap_sJoin_right f.toPIdPlus _ (hne.image _)]
    exact sJoin_congr _ _ (by rw [Set.image_image, Set.image_image]; rfl))
  sumMap_sJoin_left := fun {_ _ _ _} {T} hT g hne ↦ SubPIdPlusHom.ext (by
    rw [subPIdPlus_sumMap_toPIdPlus, subPIdPlus_sJoin_toPIdPlus, subPIdPlus_sJoin_toPIdPlus,
      JoinInverseRigCategory.sumMap_sJoin_left _ g.toPIdPlus (hne.image _)]
    exact sJoin_congr _ _ (by rw [Set.image_image, Set.image_image]; rfl))
  sumMap_zero_zero A₁ B₁ A₂ B₂ := SubPIdPlusHom.ext (by
    rw [subPIdPlus_sumMap_toPIdPlus, subPIdPlus_zeroHom_toPIdPlus,
      subPIdPlus_zeroHom_toPIdPlus, subPIdPlus_zeroHom_toPIdPlus]
    exact JoinInverseRigCategory.sumMap_zero_zero _ _ _ _)
  distribIso A B D := subPIdPlusIsoOfEquiv (Equiv.prodSumDistrib A.carrier B.carrier D.carrier)

/-- In `SubPId⊕_{a,b,c}`, `𝟙 1 ≠ 0` (`ex:pidsub`). -/
theorem subPIdPlus_id1_ne_zero :
    𝟙 (𝟙_ SubPIdPlus.{u}) ≠ zeroHom (𝟙_ SubPIdPlus.{u}) (𝟙_ SubPIdPlus.{u}) := by
  intro h
  have h1 := congrArg (fun k : 𝟙_ SubPIdPlus.{u} ⟶ 𝟙_ SubPIdPlus.{u} ↦
    k.toPIdPlus.toPEquiv PUnit.unit) h
  rw [subPIdPlus_id_toPIdPlus, subPIdPlus_zeroHom_toPIdPlus, pidPlus_id_toPEquiv,
    pidPlus_zeroHom_toPEquiv] at h1
  cases h1

/-- Example `ex:pidsub` (`main.tex:1667-1676`): in `SubPId⊕_{a,b,c}`, `𝟙 1` is linearly
non-decomposable (`lnd`). -/
theorem subPIdPlus_id1_lnd : IsLinearlyNonDecomposable (𝟙 (𝟙_ SubPIdPlus.{u})) := by
  rw [isLinearlyNonDecomposable_iff]
  intro f g _ _
  rw [subPIdPlus_resLE_iff, subPIdPlus_resLE_iff, pidPlus_resLE_iff, pidPlus_resLE_iff]
  cases hf : f.toPIdPlus.toPEquiv PUnit.unit with
  | none =>
    left
    refine ⟨(fun u _ hu ↦ by cases u; rw [hf] at hu; cases hu),
      (fun u hu ↦ by cases u; simp [hf] at hu)⟩
  | some u₁ =>
    cases u₁
    cases hg : g.toPIdPlus.toPEquiv PUnit.unit with
    | none =>
      right
      refine ⟨(fun u _ hu ↦ by cases u; rw [hg] at hu; cases hu),
        (fun u hu ↦ by cases u; simp [hg] at hu)⟩
    | some u₂ =>
      cases u₂
      rcases allowedSubPIdLabel_total (f.label_allowed PUnit.unit (by simp [hf]))
          (g.label_allowed PUnit.unit (by simp [hg])) with hsub | hsub
      · left
        exact ⟨(fun u b _ ↦ by cases u; cases b; exact hg),
          (fun u _ ↦ by cases u; exact hsub)⟩
      · right
        exact ⟨(fun u b _ ↦ by cases u; cases b; exact hf),
          (fun u _ ↦ by cases u; exact hsub)⟩

/-- Example `ex:pidsub` (`main.tex:1667-1676`): in `SubPId⊕_{a,b,c}`, `𝟙 1` is NOT strongly
non-decomposable (`¬ snd`). -/
theorem subPIdPlus_id1_not_snd : ¬ IsStronglyNonDecomposable (𝟙 (𝟙_ SubPIdPlus.{u})) := by
  rw [isStronglyNonDecomposable_iff_le_eq_zero_or_eq]
  push Not
  let f : 𝟙_ SubPIdPlus.{u} ⟶ 𝟙_ SubPIdPlus.{u} :=
    ⟨⟨PEquiv.refl _, fun _ ↦ ({0} : Set (Fin 3)), fun _ h ↦ nomatch h⟩,
      fun _ _ ↦ Or.inl rfl⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [subPIdPlus_resLE_iff, pidPlus_resLE_iff]
    exact ⟨fun _ _ h ↦ h, fun _ _ ↦ Set.subset_univ _⟩
  · intro hz
    have h1 := congrArg (fun k : 𝟙_ SubPIdPlus.{u} ⟶ 𝟙_ SubPIdPlus.{u} ↦
      k.toPIdPlus.toPEquiv PUnit.unit) hz
    rw [subPIdPlus_zeroHom_toPIdPlus, pidPlus_zeroHom_toPEquiv] at h1
    cases h1
  · intro hid
    have h1 := congrArg (fun k : 𝟙_ SubPIdPlus.{u} ⟶ 𝟙_ SubPIdPlus.{u} ↦
      (1 : Fin 3) ∈ k.toPIdPlus.label PUnit.unit) hid
    simp [f] at h1

end Papers.arxiv_2109_05837

end
