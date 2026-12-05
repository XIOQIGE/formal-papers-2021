module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Neal Broodryk, "Characterization of
   coextensive varieties of universal algebras II", arXiv:2104.12188,
   https://arxiv.org/abs/2104.12188. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12188.Defs
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Extensive
public import Mathlib.CategoryTheory.Limits.Shapes.DisjointCoproduct
import Mathlib.CategoryTheory.Limits.Opposites

/-!
# Coextensive Categories, Equivalent Conditions, and Reflection of Monomorphisms

Formalization of Section 1 (`coextensive.tex:63–236`) and Proposition 3.5
(`coextensive.tex:653–685`) of D. N. Broodryk, *Characterization of coextensive varieties of
universal algebras II* (`arXiv:2104.12188`).
-/

public section

namespace Papers.arxiv_2104_12188

open CategoryTheory CategoryTheory.Limits Opposite

section PushoutsAlongProjections

universe v u

/-- Pushouts along `Limits.prod.snd` exist whenever pushouts along `Limits.prod.fst` exist, by
transporting along the binary product braiding `X ⨯ Y ≅ Y ⨯ X`. -/
theorem hasPushout_prod_snd_of_hasPushout_prod_fst {C : Type u} [Category.{v} C]
    [HasBinaryProducts C]
    [hpo : ∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k]
    {X Y Z : C} (h : X ⨯ Y ⟶ Z) : HasPushout (Limits.prod.snd : X ⨯ Y ⟶ Y) h := by
  let b : Y ⨯ X ≅ X ⨯ Y := Limits.prod.braiding Y X
  have _ : HasPushout (Limits.prod.fst : Y ⨯ X ⟶ Y) (b.hom ≫ h) := hpo (b.hom ≫ h)
  have h1 := IsPushout.of_hasPushout (Limits.prod.fst : Y ⨯ X ⟶ Y) (b.hom ≫ h)
  let inl := pushout.inl (Limits.prod.fst : Y ⨯ X ⟶ Y) (b.hom ≫ h)
  let inr := pushout.inr (Limits.prod.fst : Y ⨯ X ⟶ Y) (b.hom ≫ h)
  have h2 : IsPushout (Limits.prod.snd : X ⨯ Y ⟶ Y) h inl inr :=
    h1.of_iso b (Iso.refl Y) (Iso.refl Z) (Iso.refl _)
      (by simp [b]) (by simp) (by simp [inl]) (by simp [inr])
  exact h2.hasPushout

/-- Local instance providing `HasPushout Limits.prod.snd h` from pushouts along
`Limits.prod.fst`. -/
local instance instHasPushoutProdSnd {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    [∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k]
    {X Y Z : C} (h : X ⨯ Y ⟶ Z) : HasPushout (Limits.prod.snd : X ⨯ Y ⟶ Y) h :=
  hasPushout_prod_snd_of_hasPushout_prod_fst h

/-- Local instance providing `HasPushoutsAlong Limits.prod.fst` from pushouts along
`Limits.prod.fst`. -/
local instance instHasPushoutsAlongProdFst {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    [∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k]
    (X Y : C) : HasPushoutsAlong (Limits.prod.fst : X ⨯ Y ⟶ X) :=
  fun h ↦ hasPushout_symmetry (Limits.prod.fst : X ⨯ Y ⟶ X) h

/-- Local instance providing `HasPushoutsAlong Limits.prod.snd` from pushouts along
`Limits.prod.fst`. -/
local instance instHasPushoutsAlongProdSnd {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    [∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k]
    (X Y : C) : HasPushoutsAlong (Limits.prod.snd : X ⨯ Y ⟶ Y) :=
  fun h ↦ hasPushout_symmetry (Limits.prod.snd : X ⨯ Y ⟶ Y) h

/-- Left adjoint `L : Under (X ⨯ Y) ⥤ Under X × Under Y` to `underProdFunctor C X Y`, sending a
morphism `h : X ⨯ Y ⟶ Z` to its pushouts along `prod.fst` and `prod.snd` (`coextensive.tex:65`,
Diagram 1). -/
@[expose] noncomputable def underPushoutFunctor (C : Type u) [Category.{v} C] [HasBinaryProducts C]
    [∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k]
    (X Y : C) : Under (X ⨯ Y) ⥤ Under X × Under Y :=
  Functor.prod' (Under.pushout (Limits.prod.fst : X ⨯ Y ⟶ X))
    (Under.pushout (Limits.prod.snd : X ⨯ Y ⟶ Y))

/-- First component of `(underPushoutFunctor C X Y).obj h`. -/
@[simp, grind =]
theorem underPushoutFunctor_obj_fst {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    [∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k]
    (X Y : C) (h : Under (X ⨯ Y)) :
    ((underPushoutFunctor C X Y).obj h).1 =
      (Under.pushout (Limits.prod.fst : X ⨯ Y ⟶ X)).obj h := by
  rfl

/-- Second component of `(underPushoutFunctor C X Y).obj h`. -/
@[simp, grind =]
theorem underPushoutFunctor_obj_snd {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    [∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k]
    (X Y : C) (h : Under (X ⨯ Y)) :
    ((underPushoutFunctor C X Y).obj h).2 =
      (Under.pushout (Limits.prod.snd : X ⨯ Y ⟶ Y)).obj h := by
  rfl

/-- First component of `(underPushoutFunctor C X Y).map φ`. -/
@[simp, grind =]
theorem underPushoutFunctor_map_fst {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    [∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k]
    (X Y : C) {h₁ h₂ : Under (X ⨯ Y)} (φ : h₁ ⟶ h₂) :
    ((underPushoutFunctor C X Y).map φ).1 =
      (Under.pushout (Limits.prod.fst : X ⨯ Y ⟶ X)).map φ := by
  rfl

/-- Second component of `(underPushoutFunctor C X Y).map φ`. -/
@[simp, grind =]
theorem underPushoutFunctor_map_snd {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    [∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k]
    (X Y : C) {h₁ h₂ : Under (X ⨯ Y)} (φ : h₁ ⟶ h₂) :
    ((underPushoutFunctor C X Y).map φ).2 =
      (Under.pushout (Limits.prod.snd : X ⨯ Y ⟶ Y)).map φ := by
  rfl

private noncomputable def projHomFst {C : Type u} [Category.{v} C] [HasBinaryProducts C] {X Y : C}
    {h : Under (X ⨯ Y)} {p : Under X × Under Y}
    (ψ : h ⟶ (underProdFunctor C X Y).obj p) :
    h ⟶ (Under.map (Limits.prod.fst : X ⨯ Y ⟶ X)).obj p.1 :=
  Under.homMk (ψ.right ≫ (Limits.prod.fst : p.1.right ⨯ p.2.right ⟶ p.1.right)) <|
    (Category.assoc h.hom ψ.right _).symm.trans <|
      (congrArg (· ≫ Limits.prod.fst) (Under.w ψ)).trans
        (Limits.prod.map_fst p.1.hom p.2.hom)

private noncomputable def projHomSnd {C : Type u} [Category.{v} C] [HasBinaryProducts C] {X Y : C}
    {h : Under (X ⨯ Y)} {p : Under X × Under Y}
    (ψ : h ⟶ (underProdFunctor C X Y).obj p) :
    h ⟶ (Under.map (Limits.prod.snd : X ⨯ Y ⟶ Y)).obj p.2 :=
  Under.homMk (ψ.right ≫ (Limits.prod.snd : p.1.right ⨯ p.2.right ⟶ p.2.right)) <|
    (Category.assoc h.hom ψ.right _).symm.trans <|
      (congrArg (· ≫ Limits.prod.snd) (Under.w ψ)).trans
        (Limits.prod.map_snd p.1.hom p.2.hom)

/-- The coslice pushout-product adjunction `L ⊣ ×` between `underPushoutFunctor C X Y` and
`underProdFunctor C X Y` (`coextensive.tex:65–143`, Diagrams 1–2). -/
noncomputable def underPushoutProdAdj (C : Type u) [Category.{v} C] [HasBinaryProducts C]
    [∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k]
    (X Y : C) : underPushoutFunctor C X Y ⊣ underProdFunctor C X Y :=
  let adj₁ := Under.mapPushoutAdj (Limits.prod.fst : X ⨯ Y ⟶ X)
  let adj₂ := Under.mapPushoutAdj (Limits.prod.snd : X ⨯ Y ⟶ Y)
  Adjunction.mkOfHomEquiv
    { homEquiv := fun h p ↦
        { toFun := fun φ ↦
            let u₁ := adj₁.homEquiv h p.1 φ.1
            let u₂ := adj₂.homEquiv h p.2 φ.2
            Under.homMk (U := h) (V := (underProdFunctor C X Y).obj p)
              (Limits.prod.lift u₁.right u₂.right) (by
                apply Limits.prod.hom_ext
                · exact (Category.assoc _ _ _).trans <|
                    (congrArg (h.hom ≫ ·) (Limits.prod.lift_fst _ _)).trans <|
                      (Under.w u₁).trans (Limits.prod.map_fst p.1.hom p.2.hom).symm
                · exact (Category.assoc _ _ _).trans <|
                    (congrArg (h.hom ≫ ·) (Limits.prod.lift_snd _ _)).trans <|
                      (Under.w u₂).trans (Limits.prod.map_snd p.1.hom p.2.hom).symm)
          invFun := fun ψ ↦
            ((adj₁.homEquiv h p.1).symm (projHomFst ψ),
             (adj₂.homEquiv h p.2).symm (projHomSnd ψ))
          left_inv := fun φ ↦ by
            apply Prod.ext
            · apply (adj₁.homEquiv h p.1).injective
              rw [Equiv.apply_symm_apply]
              apply Under.UnderMorphism.ext
              exact Limits.prod.lift_fst _ _
            · apply (adj₂.homEquiv h p.2).injective
              rw [Equiv.apply_symm_apply]
              apply Under.UnderMorphism.ext
              exact Limits.prod.lift_snd _ _
          right_inv := fun ψ ↦ by
            apply Under.UnderMorphism.ext
            apply Limits.prod.hom_ext
            · have h1 := congrArg Under.Hom.right
                ((adj₁.homEquiv h p.1).apply_symm_apply (projHomFst ψ))
              exact (Limits.prod.lift_fst _ _).trans h1
            · have h2 := congrArg Under.Hom.right
                ((adj₂.homEquiv h p.2).apply_symm_apply (projHomSnd ψ))
              exact (Limits.prod.lift_snd _ _).trans h2 }
      homEquiv_naturality_left_symm := fun {h' h p} α ψ ↦ by
        apply Prod.ext
        · have h1 := adj₁.homEquiv_naturality_left_symm α (projHomFst ψ)
          refine (congrArg (adj₁.homEquiv h' p.1).symm ?_).trans h1
          apply Under.UnderMorphism.ext
          exact Category.assoc _ _ _
        · have h2 := adj₂.homEquiv_naturality_left_symm α (projHomSnd ψ)
          refine (congrArg (adj₂.homEquiv h' p.2).symm ?_).trans h2
          apply Under.UnderMorphism.ext
          exact Category.assoc _ _ _
      homEquiv_naturality_right := fun {h p p'} φ β ↦ by
        apply Under.UnderMorphism.ext
        apply Limits.prod.hom_ext
        · have h1 := congrArg Under.Hom.right (adj₁.homEquiv_naturality_right φ.1 β.1)
          let l := Limits.prod.lift ((adj₁.homEquiv h p.1 φ.1).right)
            ((adj₂.homEquiv h p.2 φ.2).right)
          exact (Limits.prod.lift_fst _ _).trans <| h1.trans <|
            (congrArg (· ≫ β.1.right) (Limits.prod.lift_fst _ _)).symm.trans <|
              (Category.assoc l Limits.prod.fst β.1.right).trans <|
                (congrArg (l ≫ ·) (Limits.prod.map_fst β.1.right β.2.right)).symm.trans
                  (Category.assoc l (Limits.prod.map β.1.right β.2.right) Limits.prod.fst).symm
        · have h2 := congrArg Under.Hom.right (adj₂.homEquiv_naturality_right φ.2 β.2)
          let l := Limits.prod.lift ((adj₁.homEquiv h p.1 φ.1).right)
            ((adj₂.homEquiv h p.2 φ.2).right)
          exact (Limits.prod.lift_snd _ _).trans <| h2.trans <|
            (congrArg (· ≫ β.2.right) (Limits.prod.lift_snd _ _)).symm.trans <|
              (Category.assoc l Limits.prod.snd β.2.right).trans <|
                (congrArg (l ≫ ·) (Limits.prod.map_snd β.1.right β.2.right)).symm.trans
                  (Category.assoc l (Limits.prod.map β.1.right β.2.right) Limits.prod.snd).symm }

/-- Explicit formula for the underlying morphism of the unit `η_h` of `underPushoutProdAdj C X Y`
(`coextensive.tex:141`, Diagram 2): the product lift of the two first pushout injections. -/
@[simp, grind =]
theorem underPushoutProdAdj_unit_app_right {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    [∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k]
    (X Y : C) (h : Under (X ⨯ Y)) :
    ((underPushoutProdAdj C X Y).unit.app h).right =
      Limits.prod.lift
        (pushout.inl h.hom (Limits.prod.fst : X ⨯ Y ⟶ X))
        (pushout.inl h.hom (Limits.prod.snd : X ⨯ Y ⟶ Y)) := by
  let adj₁ := Under.mapPushoutAdj (Limits.prod.fst : X ⨯ Y ⟶ X)
  let adj₂ := Under.mapPushoutAdj (Limits.prod.snd : X ⨯ Y ⟶ Y)
  have h1 : (adj₁.homEquiv h ((Under.pushout (Limits.prod.fst : X ⨯ Y ⟶ X)).obj h)
      (𝟙 ((Under.pushout (Limits.prod.fst : X ⨯ Y ⟶ X)).obj h))).right =
      pushout.inl h.hom (Limits.prod.fst : X ⨯ Y ⟶ X) := by
    have e1 : adj₁.homEquiv h _ (𝟙 _) = adj₁.unit.app h := by simp [adj₁.homEquiv_unit]
    exact (congrArg Under.Hom.right e1).trans
      (congrArg Under.Hom.right (Under.mapPushoutAdj_unit_app _ h))
  have h2 : (adj₂.homEquiv h ((Under.pushout (Limits.prod.snd : X ⨯ Y ⟶ Y)).obj h)
      (𝟙 ((Under.pushout (Limits.prod.snd : X ⨯ Y ⟶ Y)).obj h))).right =
      pushout.inl h.hom (Limits.prod.snd : X ⨯ Y ⟶ Y) := by
    have e2 : adj₂.homEquiv h _ (𝟙 _) = adj₂.unit.app h := by simp [adj₂.homEquiv_unit]
    exact (congrArg Under.Hom.right e2).trans
      (congrArg Under.Hom.right (Under.mapPushoutAdj_unit_app _ h))
  exact congrArg₂ Limits.prod.lift h1 h2

/-- Explicit formula for the first component `ε_f` of the counit of `underPushoutProdAdj C X Y`
(`coextensive.tex:135`, Diagram 2). -/
@[simp, grind =]
theorem underPushoutProdAdj_counit_app_fst_right {C : Type u} [Category.{v} C]
    [HasBinaryProducts C]
    [∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k]
    (X Y : C) (p : Under X × Under Y) :
    (((underPushoutProdAdj C X Y).counit.app p).1).right =
      pushout.desc (Limits.prod.fst : p.1.right ⨯ p.2.right ⟶ p.1.right) p.1.hom
        (Limits.prod.map_fst p.1.hom p.2.hom) := by
  let adj₁ := Under.mapPushoutAdj (Limits.prod.fst : X ⨯ Y ⟶ X)
  let target : (Under.pushout (Limits.prod.fst : X ⨯ Y ⟶ X)).obj
      ((underProdFunctor C X Y).obj p) ⟶ p.1 :=
    Under.homMk (pushout.desc (Limits.prod.fst : p.1.right ⨯ p.2.right ⟶ p.1.right) p.1.hom
      (Limits.prod.map_fst p.1.hom p.2.hom)) (pushout.inr_desc _ _ _)
  have hsymm : (adj₁.homEquiv ((underProdFunctor C X Y).obj p) p.1).symm
      (projHomFst (𝟙 ((underProdFunctor C X Y).obj p))) = target := by
    rw [Equiv.symm_apply_eq]
    apply Under.UnderMorphism.ext
    have hmap : (adj₁.homEquiv ((underProdFunctor C X Y).obj p) p.1 target).right =
        pushout.inl (Limits.prod.map p.1.hom p.2.hom) (Limits.prod.fst : X ⨯ Y ⟶ X) ≫
          target.right := by
      rw [adj₁.homEquiv_unit]
      exact congrArg (· ≫ target.right)
        (congrArg Under.Hom.right (Under.mapPushoutAdj_unit_app _ ((underProdFunctor C X Y).obj p)))
    exact (Category.id_comp _).trans <| (pushout.inl_desc _ _ _).symm.trans hmap.symm
  exact congrArg Under.Hom.right hsymm

/-- Explicit formula for the second component `ε_g` of the counit of `underPushoutProdAdj C X Y`
(`coextensive.tex:136`, Diagram 2). -/
@[simp, grind =]
theorem underPushoutProdAdj_counit_app_snd_right {C : Type u} [Category.{v} C]
    [HasBinaryProducts C]
    [∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k]
    (X Y : C) (p : Under X × Under Y) :
    (((underPushoutProdAdj C X Y).counit.app p).2).right =
      pushout.desc (Limits.prod.snd : p.1.right ⨯ p.2.right ⟶ p.2.right) p.2.hom
        (Limits.prod.map_snd p.1.hom p.2.hom) := by
  let adj₂ := Under.mapPushoutAdj (Limits.prod.snd : X ⨯ Y ⟶ Y)
  let target : (Under.pushout (Limits.prod.snd : X ⨯ Y ⟶ Y)).obj
      ((underProdFunctor C X Y).obj p) ⟶ p.2 :=
    Under.homMk (pushout.desc (Limits.prod.snd : p.1.right ⨯ p.2.right ⟶ p.2.right) p.2.hom
      (Limits.prod.map_snd p.1.hom p.2.hom)) (pushout.inr_desc _ _ _)
  have hsymm : (adj₂.homEquiv ((underProdFunctor C X Y).obj p) p.2).symm
      (projHomSnd (𝟙 ((underProdFunctor C X Y).obj p))) = target := by
    rw [Equiv.symm_apply_eq]
    apply Under.UnderMorphism.ext
    have hmap : (adj₂.homEquiv ((underProdFunctor C X Y).obj p) p.2 target).right =
        pushout.inl (Limits.prod.map p.1.hom p.2.hom) (Limits.prod.snd : X ⨯ Y ⟶ Y) ≫
          target.right := by
      rw [adj₂.homEquiv_unit]
      exact congrArg (· ≫ target.right)
        (congrArg Under.Hom.right (Under.mapPushoutAdj_unit_app _ ((underProdFunctor C X Y).obj p)))
    exact (Category.id_comp _).trans <| (pushout.inl_desc _ _ _).symm.trans hmap.symm
  exact congrArg Under.Hom.right hsymm

/-- Equivalence of `underProdFunctor C X Y` is characterized by natural-isomorphism invertibility
of both the unit `η` and counit `ε` of `underPushoutProdAdj C X Y` (`coextensive.tex:98`). -/
theorem underProdFunctor_isEquivalence_iff_isIso_unit_counit {C : Type u} [Category.{v} C]
    [HasBinaryProducts C]
    [∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k]
    (X Y : C) :
    (underProdFunctor C X Y).IsEquivalence ↔
      IsIso (underPushoutProdAdj C X Y).unit ∧ IsIso (underPushoutProdAdj C X Y).counit := by
  let adj := underPushoutProdAdj C X Y
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ ?_⟩
  let e : Under (X ⨯ Y) ≌ Under X × Under Y :=
    { functor := underPushoutFunctor C X Y
      inverse := underProdFunctor C X Y
      unitIso := asIso adj.unit
      counitIso := asIso adj.counit
      functor_unitIso_comp := fun h ↦ adj.left_triangle_components h }
  exact e.isEquivalence_inverse

end PushoutsAlongProjections

section CoextensivePushoutsAndDiagrams

universe v u

/-- In any category with a terminal object and binary products where `underProdFunctor C X Y` is an
equivalence, every morphism `h : X ⨯ Y ⟶ Z` admits a pushout along `Limits.prod.fst : X ⨯ Y ⟶ X`
(without assuming `[HasPushouts C]`). -/
theorem hasPushout_prod_fst_of_underProdFunctor_isEquivalence {C : Type u} [Category.{v} C]
    [HasTerminal C] [HasBinaryProducts C] {X Y Z : C}
    (heq : (underProdFunctor C X Y).IsEquivalence) (h : X ⨯ Y ⟶ Z) :
    HasPushout (Limits.prod.fst : X ⨯ Y ⟶ X) h := by
  have : (underProdFunctor C X Y).IsEquivalence := heq
  let F := underProdFunctor C X Y
  let e := F.asEquivalence
  let P := e.inverse.obj (Under.mk h)
  let isoZ : Under.mk h ≅ F.obj P := e.counitIso.symm.app (Under.mk h)
  let inl : X ⟶ P.1.right := P.1.hom
  let inr : Z ⟶ P.1.right := isoZ.hom.right ≫ Limits.prod.fst
  have hw : (Limits.prod.fst : X ⨯ Y ⟶ X) ≫ inl = h ≫ inr := by
    have hz := congrArg (· ≫ Limits.prod.fst) (Under.w isoZ.hom)
    exact ((Limits.prod.map_fst P.1.hom P.2.hom).symm.trans hz.symm).trans
      (Category.assoc _ _ _)
  have hp : IsPushout (Limits.prod.fst : X ⨯ Y ⟶ X) h inl inr := by
    refine IsPushout.mk' hw (fun {W} φ φ' hφ hφ' ↦ ?_) (fun {W} a b hab ↦ ?_)
    · let Q : Under X × Under Y := (Under.mk (inl ≫ φ), Under.mk (terminal.from Y))
      let α₁ : P ⟶ Q := (Under.homMk φ rfl, Under.homMk (terminal.from P.2.right)
        (terminal.hom_ext _ _))
      let α₂ : P ⟶ Q := (Under.homMk φ' hφ.symm, Under.homMk (terminal.from P.2.right)
        (terminal.hom_ext _ _))
      have hF : F.map α₁ = F.map α₂ := by
        rw [← cancel_epi isoZ.hom]
        apply Under.UnderMorphism.ext
        apply Limits.prod.hom_ext
        · exact (Category.assoc _ _ _).trans <|
            (congrArg (isoZ.hom.right ≫ ·) (Limits.prod.map_fst _ _)).trans <|
              (Category.assoc _ _ _).symm.trans <| hφ'.trans <|
                (Category.assoc _ _ _).trans <|
                  (congrArg (isoZ.hom.right ≫ ·) (Limits.prod.map_fst _ _)).symm.trans
                    (Category.assoc _ _ _).symm
        · exact terminal.hom_ext _ _
      exact congrArg (fun m ↦ m.1.right) (F.map_injective hF)
    · let Q : Under X × Under Y := (Under.mk a, Under.mk (terminal.from Y))
      let ψ : Under.mk h ⟶ F.obj Q := Under.homMk (Limits.prod.lift b (terminal.from Z)) <| by
        apply Limits.prod.hom_ext
        · exact (Category.assoc _ _ _).trans <|
            (congrArg (h ≫ ·) (Limits.prod.lift_fst _ _)).trans <|
              hab.symm.trans (Limits.prod.map_fst a (terminal.from Y)).symm
        · exact terminal.hom_ext _ _
      obtain ⟨γ, hγ⟩ := F.map_surjective (isoZ.inv ≫ ψ)
      refine ⟨γ.1.right, Under.w γ.1, ?_⟩
      have h1 : isoZ.hom ≫ F.map γ = ψ := by rw [hγ, Iso.hom_inv_id_assoc]
      have h2 := congrArg (· ≫ Limits.prod.fst) (congrArg Under.Hom.right h1)
      exact (Category.assoc isoZ.hom.right Limits.prod.fst γ.1.right).trans <|
        (congrArg (isoZ.hom.right ≫ ·) (Limits.prod.map_fst _ _)).symm.trans <|
          (Category.assoc _ _ _).symm.trans <| h2.trans (Limits.prod.lift_fst _ _)
  exact hp.hasPushout

/-- In any coextensive category `C`, pushouts along `Limits.prod.fst` exist automatically without
assuming `[HasPushouts C]`. -/
theorem IsCoextensive.hasPushout_prod_fst {C : Type u} [Category.{v} C] [HasFiniteProducts C]
    (hC : IsCoextensive C) {X Y Z : C} (h : X ⨯ Y ⟶ Z) :
    HasPushout (Limits.prod.fst : X ⨯ Y ⟶ X) h :=
  hasPushout_prod_fst_of_underProdFunctor_isEquivalence ((isCoextensive_iff C).mp hC X Y) h

/-- In any coextensive category `C`, pushouts along `Limits.prod.snd` exist automatically without
assuming `[HasPushouts C]`. -/
theorem IsCoextensive.hasPushout_prod_snd {C : Type u} [Category.{v} C] [HasFiniteProducts C]
    (hC : IsCoextensive C) {X Y Z : C} (h : X ⨯ Y ⟶ Z) :
    HasPushout (Limits.prod.snd : X ⨯ Y ⟶ Y) h := by
  have : ∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k :=
    fun k ↦ hC.hasPushout_prod_fst k
  exact hasPushout_prod_snd_of_hasPushout_prod_fst h

private theorem pushouts_of_fullyFaithful_underProdFunctor {C : Type u} [Category.{v} C]
    [HasBinaryProducts C] {X Y A' Z B' : C} (ff : (underProdFunctor C X Y).FullyFaithful)
    (f : X ⟶ A') (h : X ⨯ Y ⟶ Z) (g : Y ⟶ B') (p₁ : Z ⟶ A') (p₂ : Z ⟶ B')
    (hf : (Limits.prod.fst : X ⨯ Y ⟶ X) ≫ f = h ≫ p₁)
    (hg : (Limits.prod.snd : X ⨯ Y ⟶ Y) ≫ g = h ≫ p₂)
    (hlim : IsLimit (BinaryFan.mk p₁ p₂)) :
    IsPushout (Limits.prod.fst : X ⨯ Y ⟶ X) h f p₁ ∧
      IsPushout (Limits.prod.snd : X ⨯ Y ⟶ Y) h g p₂ := by
  let F := underProdFunctor C X Y
  let P : Under X × Under Y := (Under.mk f, Under.mk g)
  let eZ : Z ≅ A' ⨯ B' := (limit.isoLimitCone ⟨BinaryFan.mk p₁ p₂, hlim⟩).symm
  have he1 : eZ.hom ≫ Limits.prod.fst = p₁ :=
    limit.isoLimitCone_inv_π ⟨BinaryFan.mk p₁ p₂, hlim⟩ ⟨WalkingPair.left⟩
  have he2 : eZ.hom ≫ Limits.prod.snd = p₂ :=
    limit.isoLimitCone_inv_π ⟨BinaryFan.mk p₁ p₂, hlim⟩ ⟨WalkingPair.right⟩
  have hcomm : h ≫ eZ.hom = Limits.prod.map f g := by
    apply Limits.prod.hom_ext
    · exact (Category.assoc _ _ _).trans <|
        (congrArg (h ≫ ·) he1).trans <| hf.symm.trans (Limits.prod.map_fst f g).symm
    · exact (Category.assoc _ _ _).trans <|
        (congrArg (h ≫ ·) he2).trans <| hg.symm.trans (Limits.prod.map_snd f g).symm
  let isoH : Under.mk h ≅ F.obj P := Under.isoMk eZ hcomm
  refine ⟨IsPushout.mk' hf (fun {W} u v hu hv ↦ ?_) (fun {W} a b hab ↦ ?_),
          IsPushout.mk' hg (fun {W} u v hu hv ↦ ?_) (fun {W} a b hab ↦ ?_)⟩
  · let Q' : Under X × Under Y := (Under.mk (f ≫ u), Under.mk g)
    let β₁ : P ⟶ Q' := (Under.homMk u rfl, 𝟙 (Under.mk g))
    let β₂ : P ⟶ Q' := (Under.homMk v hu.symm, 𝟙 (Under.mk g))
    have hF : F.map β₁ = F.map β₂ := by
      rw [← cancel_epi isoH.hom]
      apply Under.UnderMorphism.ext
      apply Limits.prod.hom_ext
      · exact (Category.assoc _ _ _).trans <|
          (congrArg (eZ.hom ≫ ·) (Limits.prod.map_fst u (𝟙 B'))).trans <|
            (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ u) he1).trans <| hv.trans <|
              (congrArg (· ≫ v) he1).symm.trans <| (Category.assoc _ _ _).trans <|
                (congrArg (eZ.hom ≫ ·) (Limits.prod.map_fst v (𝟙 B'))).symm.trans
                  (Category.assoc _ _ _).symm
      · exact (Category.assoc _ _ _).trans <|
          (congrArg (eZ.hom ≫ ·) (Limits.prod.map_snd u (𝟙 B'))).trans <|
            (congrArg (eZ.hom ≫ ·) (Limits.prod.map_snd v (𝟙 B'))).symm.trans
              (Category.assoc _ _ _).symm
    exact congrArg (fun m ↦ m.1.right) (ff.map_injective hF)
  · let Q' : Under X × Under Y := (Under.mk a, Under.mk g)
    let ψ : F.obj P ⟶ F.obj Q' :=
      Under.homMk (eZ.inv ≫ Limits.prod.lift b p₂) <| by
        change Limits.prod.map f g ≫ eZ.inv ≫ Limits.prod.lift b p₂ = Limits.prod.map a g
        rw [← hcomm, Category.assoc, Iso.hom_inv_id_assoc]
        apply Limits.prod.hom_ext
        · exact (Category.assoc _ _ _).trans <|
            (congrArg (h ≫ ·) (Limits.prod.lift_fst _ _)).trans <|
              hab.symm.trans (Limits.prod.map_fst a g).symm
        · exact (Category.assoc _ _ _).trans <|
            (congrArg (h ≫ ·) (Limits.prod.lift_snd _ _)).trans <|
              hg.symm.trans (Limits.prod.map_snd a g).symm
    let γ := ff.preimage ψ
    have hγ := congrArg Under.Hom.right (ff.map_preimage ψ)
    refine ⟨γ.1.right, Under.w γ.1, ?_⟩
    have h1 := congrArg (fun m ↦ eZ.hom ≫ m ≫ Limits.prod.fst) hγ
    have hlhs : eZ.hom ≫ (F.map γ).right ≫ Limits.prod.fst = p₁ ≫ γ.1.right :=
      (congrArg (eZ.hom ≫ ·) (Limits.prod.map_fst γ.1.right γ.2.right)).trans <|
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ γ.1.right) he1)
    have hrhs : eZ.hom ≫ ψ.right ≫ Limits.prod.fst = b :=
      (congrArg (eZ.hom ≫ ·)
        ((Category.assoc eZ.inv _ _).trans
          (congrArg (eZ.inv ≫ ·) (Limits.prod.lift_fst b p₂)))).trans
        (eZ.hom_inv_id_assoc b)
    exact hlhs.symm.trans (h1.trans hrhs)
  · let Q' : Under X × Under Y := (Under.mk f, Under.mk (g ≫ u))
    let β₁ : P ⟶ Q' := (𝟙 (Under.mk f), Under.homMk u rfl)
    let β₂ : P ⟶ Q' := (𝟙 (Under.mk f), Under.homMk v hu.symm)
    have hF : F.map β₁ = F.map β₂ := by
      rw [← cancel_epi isoH.hom]
      apply Under.UnderMorphism.ext
      apply Limits.prod.hom_ext
      · exact (Category.assoc _ _ _).trans <|
          (congrArg (eZ.hom ≫ ·) (Limits.prod.map_fst (𝟙 A') u)).trans <|
            (congrArg (eZ.hom ≫ ·) (Limits.prod.map_fst (𝟙 A') v)).symm.trans
              (Category.assoc _ _ _).symm
      · exact (Category.assoc _ _ _).trans <|
          (congrArg (eZ.hom ≫ ·) (Limits.prod.map_snd (𝟙 A') u)).trans <|
            (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ u) he2).trans <| hv.trans <|
              (congrArg (· ≫ v) he2).symm.trans <| (Category.assoc _ _ _).trans <|
                (congrArg (eZ.hom ≫ ·) (Limits.prod.map_snd (𝟙 A') v)).symm.trans
                  (Category.assoc _ _ _).symm
    exact congrArg (fun m ↦ m.2.right) (ff.map_injective hF)
  · let Q' : Under X × Under Y := (Under.mk f, Under.mk a)
    let ψ : F.obj P ⟶ F.obj Q' :=
      Under.homMk (eZ.inv ≫ Limits.prod.lift p₁ b) <| by
        change Limits.prod.map f g ≫ eZ.inv ≫ Limits.prod.lift p₁ b = Limits.prod.map f a
        rw [← hcomm, Category.assoc, Iso.hom_inv_id_assoc]
        apply Limits.prod.hom_ext
        · exact (Category.assoc _ _ _).trans <|
            (congrArg (h ≫ ·) (Limits.prod.lift_fst _ _)).trans <|
              hf.symm.trans (Limits.prod.map_fst f a).symm
        · exact (Category.assoc _ _ _).trans <|
            (congrArg (h ≫ ·) (Limits.prod.lift_snd _ _)).trans <|
              hab.symm.trans (Limits.prod.map_snd f a).symm
    let γ := ff.preimage ψ
    have hγ := congrArg Under.Hom.right (ff.map_preimage ψ)
    refine ⟨γ.2.right, Under.w γ.2, ?_⟩
    have h2 := congrArg (fun m ↦ eZ.hom ≫ m ≫ Limits.prod.snd) hγ
    have hlhs : eZ.hom ≫ (F.map γ).right ≫ Limits.prod.snd = p₂ ≫ γ.2.right :=
      (congrArg (eZ.hom ≫ ·) (Limits.prod.map_snd γ.1.right γ.2.right)).trans <|
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ γ.2.right) he2)
    have hrhs : eZ.hom ≫ ψ.right ≫ Limits.prod.snd = b :=
      (congrArg (eZ.hom ≫ ·)
        ((Category.assoc eZ.inv _ _).trans
          (congrArg (eZ.inv ≫ ·) (Limits.prod.lift_snd p₁ b)))).trans
        (eZ.hom_inv_id_assoc b)
    exact hlhs.symm.trans (h2.trans hrhs)

/-- Left coextensivity (`IsLeftCoextensive C`, Diagram 3 forward direction) holds if and only if
for all `X, Y : C`, the coslice product functor `underProdFunctor C X Y` is fully faithful
(`coextensive.tex:210, 214`). -/
theorem isLeftCoextensive_iff_forall_full_faithful (C : Type u) [Category.{v} C]
    [HasBinaryProducts C] :
    IsLeftCoextensive C ↔ ∀ X Y : C, Nonempty (underProdFunctor C X Y).FullyFaithful := by
  rw [isLeftCoextensive_iff]
  refine ⟨fun hL X Y ↦ ?_, fun hFF X Y A' Z B' f h g p₁ p₂ hf hg ⟨hlim⟩ ↦
    pushouts_of_fullyFaithful_underProdFunctor (Classical.choice (hFF X Y)) f h g p₁ p₂ hf hg hlim⟩
  refine ⟨{ preimage := fun {p q} ψ ↦ ?_, map_preimage := ?_, preimage_map := ?_ }⟩
  · have hp := hL p.1.hom (Limits.prod.map p.1.hom p.2.hom) p.2.hom
      Limits.prod.fst Limits.prod.snd
      (Limits.prod.map_fst _ _).symm (Limits.prod.map_snd _ _).symm ⟨prodIsProd _ _⟩
    have hw1 : (Limits.prod.fst : X ⨯ Y ⟶ X) ≫ q.1.hom =
        Limits.prod.map p.1.hom p.2.hom ≫ (ψ.right ≫ Limits.prod.fst) := by
      have hw := congrArg (· ≫ Limits.prod.fst) (Under.w ψ)
      exact ((Limits.prod.map_fst q.1.hom q.2.hom).symm.trans hw.symm).trans
        (Category.assoc _ _ _)
    have hw2 : (Limits.prod.snd : X ⨯ Y ⟶ Y) ≫ q.2.hom =
        Limits.prod.map p.1.hom p.2.hom ≫ (ψ.right ≫ Limits.prod.snd) := by
      have hw := congrArg (· ≫ Limits.prod.snd) (Under.w ψ)
      exact ((Limits.prod.map_snd q.1.hom q.2.hom).symm.trans hw.symm).trans
        (Category.assoc _ _ _)
    exact (Under.homMk (hp.1.desc q.1.hom (ψ.right ≫ Limits.prod.fst) hw1)
             (hp.1.inl_desc _ _ _),
           Under.homMk (hp.2.desc q.2.hom (ψ.right ≫ Limits.prod.snd) hw2)
             (hp.2.inl_desc _ _ _))
  · intro p q ψ
    apply Under.UnderMorphism.ext
    apply Limits.prod.hom_ext
    · exact (Limits.prod.map_fst _ _).trans (IsPushout.inr_desc _ _ _ _)
    · exact (Limits.prod.map_snd _ _).trans (IsPushout.inr_desc _ _ _ _)
  · intro p q φ
    have hp := hL p.1.hom (Limits.prod.map p.1.hom p.2.hom) p.2.hom
      Limits.prod.fst Limits.prod.snd
      (Limits.prod.map_fst _ _).symm (Limits.prod.map_snd _ _).symm ⟨prodIsProd _ _⟩
    apply Prod.ext
    · apply Under.UnderMorphism.ext
      apply hp.1.hom_ext
      · exact (hp.1.inl_desc _ _ _).trans (Under.w φ.1).symm
      · exact (hp.1.inr_desc _ _ _).trans (Limits.prod.map_fst φ.1.right φ.2.right)
    · apply Under.UnderMorphism.ext
      apply hp.2.hom_ext
      · exact (hp.2.inl_desc _ _ _).trans (Under.w φ.2).symm
      · exact (hp.2.inr_desc _ _ _).trans (Limits.prod.map_snd φ.1.right φ.2.right)

/-- When pushouts along binary product projections exist, `IsLeftCoextensive C` holds if and only if
the counit `ε` of `underPushoutProdAdj C X Y` is a natural isomorphism for all `X, Y : C`
(`coextensive.tex:210, 214`). -/
theorem isLeftCoextensive_iff_counit_isIso (C : Type u) [Category.{v} C] [HasBinaryProducts C]
    [∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k] :
    IsLeftCoextensive C ↔ ∀ X Y : C, IsIso (underPushoutProdAdj C X Y).counit := by
  rw [isLeftCoextensive_iff_forall_full_faithful]
  refine forall_congr' fun X ↦ forall_congr' fun Y ↦ ?_
  let adj := underPushoutProdAdj C X Y
  refine ⟨fun ⟨ff⟩ ↦ ?_, fun _ ↦ ⟨adj.fullyFaithfulROfIsIsoCounit⟩⟩
  have := ff.full
  have := ff.faithful
  exact inferInstance

/-- Helper equivalence between `IsLimit (BinaryFan.mk p₁ p₂)` and `IsIso (Limits.prod.lift p₁ p₂)`.
-/
private theorem nonempty_isLimit_binaryFan_iff_isIso_lift {C : Type u} [Category.{v} C]
    [HasBinaryProducts C] {Z A' B' : C} (p₁ : Z ⟶ A') (p₂ : Z ⟶ B') :
    Nonempty (IsLimit (BinaryFan.mk p₁ p₂)) ↔ IsIso (Limits.prod.lift p₁ p₂) := by
  refine ⟨fun ⟨hlim⟩ ↦ ?_, fun hiso ↦ ?_⟩
  · let e : Z ≅ A' ⨯ B' := (limit.isoLimitCone ⟨BinaryFan.mk p₁ p₂, hlim⟩).symm
    have he1 : e.hom ≫ Limits.prod.fst = p₁ :=
      limit.isoLimitCone_inv_π ⟨BinaryFan.mk p₁ p₂, hlim⟩ ⟨WalkingPair.left⟩
    have he2 : e.hom ≫ Limits.prod.snd = p₂ :=
      limit.isoLimitCone_inv_π ⟨BinaryFan.mk p₁ p₂, hlim⟩ ⟨WalkingPair.right⟩
    have heq : Limits.prod.lift p₁ p₂ = e.hom := by
      apply Limits.prod.hom_ext
      · exact (Limits.prod.lift_fst _ _).trans he1.symm
      · exact (Limits.prod.lift_snd _ _).trans he2.symm
    rw [heq]
    infer_instance
  · let e : Z ≅ A' ⨯ B' := asIso (Limits.prod.lift p₁ p₂)
    refine ⟨IsLimit.ofIsoLimit (prodIsProd A' B') (BinaryFan.ext e.symm ?_ ?_)⟩
    · exact ((e.inv_comp_eq.mpr (Limits.prod.lift_fst p₁ p₂).symm).symm :
        Limits.prod.fst = e.inv ≫ p₁)
    · exact ((e.inv_comp_eq.mpr (Limits.prod.lift_snd p₁ p₂).symm).symm :
        Limits.prod.snd = e.inv ≫ p₂)

/-- When pushouts along binary product projections exist, `IsRightCoextensive C` holds if and only
if the unit `η` of `underPushoutProdAdj C X Y` is a natural isomorphism for all `X, Y : C`
(`coextensive.tex:211, 214`). -/
theorem isRightCoextensive_iff_unit_isIso (C : Type u) [Category.{v} C] [HasFiniteProducts C]
    [hpo : ∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k] :
    IsRightCoextensive C ↔ ∀ X Y : C, IsIso (underPushoutProdAdj C X Y).unit := by
  have _ : ∀ {X Y : C}, HasPushoutsAlong (Limits.prod.fst : X ⨯ Y ⟶ X) :=
    fun {X Y _} k ↦ hasPushout_symmetry (Limits.prod.fst : X ⨯ Y ⟶ X) k
  have _ : ∀ {X Y : C}, HasPushoutsAlong (Limits.prod.snd : X ⨯ Y ⟶ Y) :=
    fun {X Y _} k ↦
      @hasPushout_symmetry _ _ _ _ _ _ _ (hasPushout_prod_snd_of_hasPushout_prod_fst k)
  rw [isRightCoextensive_iff]
  refine ⟨fun ⟨_, hR⟩ X Y ↦ ?_, fun hU ↦ ⟨hpo, fun X Y A' Z B' f h g p₁ p₂ hp₁ hp₂ ↦ ?_⟩⟩
  · refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (underPushoutProdAdj C X Y).unit fun h ↦ ?_
    have hp1 : IsPushout (Limits.prod.fst : X ⨯ Y ⟶ X) h.hom
        (pushout.inr h.hom (Limits.prod.fst : X ⨯ Y ⟶ X))
        (pushout.inl h.hom (Limits.prod.fst : X ⨯ Y ⟶ X)) :=
      (IsPushout.of_hasPushout h.hom (Limits.prod.fst : X ⨯ Y ⟶ X)).flip
    have hp2 : IsPushout (Limits.prod.snd : X ⨯ Y ⟶ Y) h.hom
        (pushout.inr h.hom (Limits.prod.snd : X ⨯ Y ⟶ Y))
        (pushout.inl h.hom (Limits.prod.snd : X ⨯ Y ⟶ Y)) :=
      (IsPushout.of_hasPushout h.hom (Limits.prod.snd : X ⨯ Y ⟶ Y)).flip
    have hlim := hR _ h.hom _ _ _ hp1 hp2
    have hiso : IsIso (((underPushoutProdAdj C X Y).unit.app h).right) := by
      rw [underPushoutProdAdj_unit_app_right]
      exact (nonempty_isLimit_binaryFan_iff_isIso_lift _ _).mp hlim
    exact (Under.isoMk (asIso (((underPushoutProdAdj C X Y).unit.app h).right))
      (Under.w ((underPushoutProdAdj C X Y).unit.app h))).isIso_hom
  · have _ : IsIso (underPushoutProdAdj C X Y).unit := hU X Y
    have hiso_unit : IsIso (((underPushoutProdAdj C X Y).unit.app (Under.mk h)).right) :=
      (Under.forget (X ⨯ Y)).map_isIso ((underPushoutProdAdj C X Y).unit.app (Under.mk h))
    rw [underPushoutProdAdj_unit_app_right] at hiso_unit
    change IsIso (Limits.prod.lift (pushout.inl h (Limits.prod.fst : X ⨯ Y ⟶ X))
      (pushout.inl h (Limits.prod.snd : X ⨯ Y ⟶ Y))) at hiso_unit
    have hp1_std : IsPushout (Limits.prod.fst : X ⨯ Y ⟶ X) h
        (pushout.inr h (Limits.prod.fst : X ⨯ Y ⟶ X))
        (pushout.inl h (Limits.prod.fst : X ⨯ Y ⟶ X)) :=
      (IsPushout.of_hasPushout h (Limits.prod.fst : X ⨯ Y ⟶ X)).flip
    have hp2_std : IsPushout (Limits.prod.snd : X ⨯ Y ⟶ Y) h
        (pushout.inr h (Limits.prod.snd : X ⨯ Y ⟶ Y))
        (pushout.inl h (Limits.prod.snd : X ⨯ Y ⟶ Y)) :=
      (IsPushout.of_hasPushout h (Limits.prod.snd : X ⨯ Y ⟶ Y)).flip
    let e₁ := hp1_std.isoIsPushout _ _ hp₁
    let e₂ := hp2_std.isoIsPushout _ _ hp₂
    have heq : Limits.prod.lift p₁ p₂ =
        Limits.prod.lift (pushout.inl h (Limits.prod.fst : X ⨯ Y ⟶ X))
          (pushout.inl h (Limits.prod.snd : X ⨯ Y ⟶ Y)) ≫ Limits.prod.map e₁.hom e₂.hom := by
      apply Limits.prod.hom_ext
      · rw [Limits.prod.lift_fst, Category.assoc, Limits.prod.map_fst,
          Limits.prod.lift_fst_assoc, IsPushout.inr_isoIsPushout_hom]
      · rw [Limits.prod.lift_snd, Category.assoc, Limits.prod.map_snd,
          Limits.prod.lift_snd_assoc, IsPushout.inr_isoIsPushout_hom]
    rw [nonempty_isLimit_binaryFan_iff_isIso_lift, heq]
    exact IsIso.comp_isIso

/-- A category `C` with finite products is coextensive if and only if it is both left and right
coextensive (`coextensive.tex:214`). -/
theorem isCoextensive_iff_left_and_right (C : Type u) [Category.{v} C] [HasFiniteProducts C] :
    IsCoextensive C ↔ IsLeftCoextensive C ∧ IsRightCoextensive C := by
  refine ⟨fun hC ↦ ?_, fun ⟨hL, hR⟩ ↦ ?_⟩
  · have _ : ∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k :=
      fun k ↦ hC.hasPushout_prod_fst k
    rw [isLeftCoextensive_iff_counit_isIso, isRightCoextensive_iff_unit_isIso]
    refine ⟨fun X Y ↦ ?_, fun X Y ↦ ?_⟩
    · exact ((underProdFunctor_isEquivalence_iff_isIso_unit_counit X Y).mp
        ((isCoextensive_iff C).mp hC X Y)).2
    · exact ((underProdFunctor_isEquivalence_iff_isIso_unit_counit X Y).mp
        ((isCoextensive_iff C).mp hC X Y)).1
  · have _ : ∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k :=
      ((isRightCoextensive_iff C).mp hR).1
    rw [isCoextensive_iff]
    intro X Y
    rw [underProdFunctor_isEquivalence_iff_isIso_unit_counit]
    exact ⟨(isRightCoextensive_iff_unit_isIso C).mp hR X Y,
      (isLeftCoextensive_iff_counit_isIso C).mp hL X Y⟩

/-- Diagram (3) characterization of coextensive categories when pushouts along binary product
projections exist (`coextensive.tex:145–165`): `C` is coextensive if and only if
`CoextensivityAt C X Y` holds for all objects `X, Y : C`. -/
theorem isCoextensive_iff_forall_coextensivityAt (C : Type u) [Category.{v} C]
    [HasFiniteProducts C]
    [hpo : ∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k] :
    IsCoextensive C ↔ ∀ X Y : C, CoextensivityAt C X Y := by
  rw [isCoextensive_iff_left_and_right, isLeftCoextensive_iff, isRightCoextensive_iff]
  simp only [coextensivityAt_iff, coextensivityForHom_iff]
  exact ⟨fun ⟨hL, _, hR⟩ X Y Z h A' B' f g p₁ p₂ hf hg ↦
    ⟨fun hlim ↦ hL f h g p₁ p₂ hf hg hlim, fun ⟨hp₁, hp₂⟩ ↦ hR f h g p₁ p₂ hp₁ hp₂⟩,
    fun hAt ↦ ⟨fun X Y A' Z B' f h g p₁ p₂ hf hg hlim ↦ (hAt X Y h f g p₁ p₂ hf hg).mp hlim,
      hpo, fun X Y A' Z B' f h g p₁ p₂ hp₁ hp₂ ↦
        (hAt X Y h f g p₁ p₂ hp₁.w hp₂.w).mpr ⟨hp₁, hp₂⟩⟩⟩

/-- Unconditional Diagram (3) characterization without pre-assuming pushouts: a category `C` with
finite products is coextensive if and only if pushouts along `Limits.prod.fst` exist and
`CoextensivityAt C X Y` holds for all `X, Y : C`. -/
theorem isCoextensive_iff_hasPushouts_and_forall_coextensivityAt (C : Type u) [Category.{v} C]
    [HasFiniteProducts C] :
    IsCoextensive C ↔
      (∀ {X Y Z : C} (h : X ⨯ Y ⟶ Z), HasPushout (Limits.prod.fst : X ⨯ Y ⟶ X) h) ∧
        ∀ X Y : C, CoextensivityAt C X Y := by
  refine ⟨fun hC ↦ ?_, fun ⟨hpo, hAt⟩ ↦ ?_⟩
  · have _ : ∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k :=
      fun k ↦ hC.hasPushout_prod_fst k
    exact ⟨fun h ↦ hC.hasPushout_prod_fst h, (isCoextensive_iff_forall_coextensivityAt C).mp hC⟩
  · have _ : ∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k := hpo
    exact (isCoextensive_iff_forall_coextensivityAt C).mpr hAt

end CoextensivePushoutsAndDiagrams

section OppositeDualityAndCLW

universe v u

private theorem hasFiniteCoproducts_op_of_hasFiniteProducts (C : Type u) [Category.{v} C]
    [HasFiniteProducts C] : HasFiniteCoproducts Cᵒᵖ := by
  refine ⟨fun n ↦ ?_⟩
  have _ : HasLimitsOfShape (Discrete (Fin n))ᵒᵖ C :=
    hasLimitsOfShape_of_equivalence (Discrete.opposite (Fin n)).symm
  exact hasColimitsOfShape_op_of_hasLimitsOfShape

private noncomputable abbrev opBinaryCofan {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : C) : BinaryCofan (op X) (op Y) :=
  BinaryCofan.mk (Limits.prod.fst : X ⨯ Y ⟶ X).op (Limits.prod.snd : X ⨯ Y ⟶ Y).op

@[simp]
private theorem opBinaryCofan_inl {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : C) : (opBinaryCofan X Y).inl = (Limits.prod.fst : X ⨯ Y ⟶ X).op :=
  BinaryCofan.mk_inl _ _

@[simp]
private theorem opBinaryCofan_inr {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : C) : (opBinaryCofan X Y).inr = (Limits.prod.snd : X ⨯ Y ⟶ Y).op :=
  BinaryCofan.mk_inr _ _

private noncomputable def opProdIsCoprod {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (X Y : C) : IsColimit (opBinaryCofan X Y) :=
  BinaryCofan.IsColimit.mk _
    (fun f g ↦ (Limits.prod.lift f.unop g.unop).op)
    (fun f g ↦ by simp [← op_comp])
    (fun f g ↦ by simp [← op_comp])
    (fun f g m h₁ h₂ ↦ Quiver.Hom.unop_inj <| by
      apply Limits.prod.hom_ext
      · simpa [unop_comp] using congrArg Quiver.Hom.unop h₁
      · simpa [unop_comp] using congrArg Quiver.Hom.unop h₂)

private noncomputable def isColimitOpOfBinaryFan {C : Type u} [Category.{v} C] {Z A B : C}
    {p₁ : Z ⟶ A} {p₂ : Z ⟶ B} (h : IsLimit (BinaryFan.mk p₁ p₂)) :
    IsColimit (BinaryCofan.mk p₁.op p₂.op) :=
  BinaryCofan.IsColimit.mk _
    (fun f g ↦ (h.lift (BinaryFan.mk f.unop g.unop)).op)
    (fun f g ↦ Quiver.Hom.unop_inj (by
      simpa [unop_comp] using h.fac (BinaryFan.mk f.unop g.unop) ⟨WalkingPair.left⟩))
    (fun f g ↦ Quiver.Hom.unop_inj (by
      simpa [unop_comp] using h.fac (BinaryFan.mk f.unop g.unop) ⟨WalkingPair.right⟩))
    (fun f g m h₁ h₂ ↦ Quiver.Hom.unop_inj <| h.uniq (BinaryFan.mk f.unop g.unop) m.unop <| by
      rintro ⟨_ | _⟩
      · simpa [unop_comp] using congrArg Quiver.Hom.unop h₁
      · simpa [unop_comp] using congrArg Quiver.Hom.unop h₂)

private noncomputable def isLimitUnopOfBinaryCofan {C : Type u} [Category.{v} C] {Z A B : Cᵒᵖ}
    {i₁ : A ⟶ Z} {i₂ : B ⟶ Z} (h : IsColimit (BinaryCofan.mk i₁ i₂)) :
    IsLimit (BinaryFan.mk i₁.unop i₂.unop) :=
  BinaryFan.IsLimit.mk _
    (fun f g ↦ (h.desc (BinaryCofan.mk f.op g.op)).unop)
    (fun f g ↦ Quiver.Hom.op_inj (by
      simpa [op_comp] using h.fac (BinaryCofan.mk f.op g.op) ⟨WalkingPair.left⟩))
    (fun f g ↦ Quiver.Hom.op_inj (by
      simpa [op_comp] using h.fac (BinaryCofan.mk f.op g.op) ⟨WalkingPair.right⟩))
    (fun f g m h₁ h₂ ↦ Quiver.Hom.op_inj <| h.uniq (BinaryCofan.mk f.op g.op) m.op <| by
      rintro ⟨_ | _⟩
      · simpa [op_comp] using congrArg Quiver.Hom.op h₁
      · simpa [op_comp] using congrArg Quiver.Hom.op h₂)

private theorem epi_of_mono_op_hom {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y)
    (hm : Mono f.op) : Epi f :=
  ⟨fun g h hgh ↦ Quiver.Hom.op_inj
    ((@cancel_mono _ _ _ _ _ f.op hm _ _).mp
      (by simpa only [op_comp] using congrArg Quiver.Hom.op hgh))⟩

private theorem mono_op_of_epi_hom {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y)
    (he : Epi f) : Mono f.op :=
  ⟨fun g h hgh ↦ Quiver.Hom.unop_inj
    ((@cancel_epi _ _ _ _ _ f he _ _).mp
      (by simpa only [unop_comp, Quiver.Hom.unop_op] using congrArg Quiver.Hom.unop hgh))⟩

private theorem hasPullbacksOfInclusions_op {C : Type u} [Category.{v} C] [HasFiniteProducts C]
    [HasBinaryCoproducts Cᵒᵖ]
    (hpo : ∀ {X Y Z : C} (h : X ⨯ Y ⟶ Z), HasPushout (Limits.prod.fst : X ⨯ Y ⟶ X) h) :
    HasPullbacksOfInclusions Cᵒᵖ := by
  refine { hasPullbackInl := fun {X Y Z} f ↦ ?_ }
  let e : X ⨿ Y ≅ op (X.unop ⨯ Y.unop) :=
    { hom := coprod.desc (Limits.prod.fst : X.unop ⨯ Y.unop ⟶ X.unop).op
        (Limits.prod.snd : X.unop ⨯ Y.unop ⟶ Y.unop).op
      inv := (Limits.prod.lift (coprod.inl : X ⟶ X ⨿ Y).unop
        (coprod.inr : Y ⟶ X ⨿ Y).unop).op
      hom_inv_id := by ext <;> simp [← op_comp]
      inv_hom_id := Quiver.Hom.unop_inj <| by
        apply Limits.prod.hom_ext
        · simp only [unop_comp, Category.assoc, Quiver.Hom.unop_op, Limits.prod.lift_fst,
            unop_id, Category.id_comp]
          exact (unop_comp.symm.trans (congrArg Quiver.Hom.unop (coprod.inl_desc _ _))).trans
            (Quiver.Hom.unop_op _)
        · simp only [unop_comp, Category.assoc, Quiver.Hom.unop_op, Limits.prod.lift_snd,
            unop_id, Category.id_comp]
          exact (unop_comp.symm.trans (congrArg Quiver.Hom.unop (coprod.inr_desc _ _))).trans
            (Quiver.Hom.unop_op _) }
  have he : (coprod.inl : X ⟶ X ⨿ Y) ≫ e.hom =
      (Limits.prod.fst : X.unop ⨯ Y.unop ⟶ X.unop).op := coprod.inl_desc _ _
  let k : X.unop ⨯ Y.unop ⟶ Z.unop := (f ≫ e.hom).unop
  have _ : HasPushout (Limits.prod.fst : X.unop ⨯ Y.unop ⟶ X.unop) k := hpo k
  have hp : IsPullback
      (pushout.inl (Limits.prod.fst : X.unop ⨯ Y.unop ⟶ X.unop) k).op
      (pushout.inr (Limits.prod.fst : X.unop ⨯ Y.unop ⟶ X.unop) k).op
      (Limits.prod.fst : X.unop ⨯ Y.unop ⟶ X.unop).op (f ≫ e.hom) := by
    simpa only [k, Quiver.Hom.op_unop] using
      (IsPushout.of_hasPushout (Limits.prod.fst : X.unop ⨯ Y.unop ⟶ X.unop) k).flip.op
  have hp' : IsPullback
      (pushout.inl (Limits.prod.fst : X.unop ⨯ Y.unop ⟶ X.unop) k).op
      (pushout.inr (Limits.prod.fst : X.unop ⨯ Y.unop ⟶ X.unop) k).op
      (coprod.inl : X ⟶ X ⨿ Y) f :=
    hp.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e.symm
      (by simp) (by simp) (by simp [← he]) (by simp)
  exact hp'.hasPullback

private theorem hasPushout_prod_fst_of_hasPullbacksOfInclusions_op {C : Type u} [Category.{v} C]
    [HasFiniteProducts C] [HasBinaryCoproducts Cᵒᵖ] [HasPullbacksOfInclusions Cᵒᵖ]
    {X Y Z : C} (h : X ⨯ Y ⟶ Z) : HasPushout (Limits.prod.fst : X ⨯ Y ⟶ X) h := by
  let e : op (X ⨯ Y) ≅ op X ⨿ op Y :=
    { hom := (Limits.prod.lift (coprod.inl : op X ⟶ op X ⨿ op Y).unop
        (coprod.inr : op Y ⟶ op X ⨿ op Y).unop).op
      inv := coprod.desc (Limits.prod.fst : X ⨯ Y ⟶ X).op (Limits.prod.snd : X ⨯ Y ⟶ Y).op
      hom_inv_id := Quiver.Hom.unop_inj <| by
        apply Limits.prod.hom_ext
        · simp only [unop_comp, Category.assoc, Quiver.Hom.unop_op, Limits.prod.lift_fst,
            unop_id, Category.id_comp]
          exact (unop_comp.symm.trans (congrArg Quiver.Hom.unop (coprod.inl_desc _ _))).trans
            (Quiver.Hom.unop_op _)
        · simp only [unop_comp, Category.assoc, Quiver.Hom.unop_op, Limits.prod.lift_snd,
            unop_id, Category.id_comp]
          exact (unop_comp.symm.trans (congrArg Quiver.Hom.unop (coprod.inr_desc _ _))).trans
            (Quiver.Hom.unop_op _)
      inv_hom_id := by ext <;> simp [← op_comp] }
  have he : (Limits.prod.fst : X ⨯ Y ⟶ X).op ≫ e.hom = coprod.inl := by
    simp [e, ← op_comp]
  have hp := IsPullback.of_hasPullback (coprod.inl : op X ⟶ op X ⨿ op Y) (h.op ≫ e.hom)
  have hp' : IsPullback (pullback.fst _ _) (pullback.snd _ _)
      (Limits.prod.fst : X ⨯ Y ⟶ X).op h.op :=
    hp.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e.symm
      (by simp) (by simp) (by simp [← he]) (by simp)
  have hp'' : IsPushout (Limits.prod.fst : X ⨯ Y ⟶ X) h
      (pullback.fst (coprod.inl : op X ⟶ op X ⨿ op Y) (h.op ≫ e.hom)).unop
      (pullback.snd (coprod.inl : op X ⟶ op X ⨿ op Y) (h.op ≫ e.hom)).unop := by
    simpa only [Quiver.Hom.unop_op] using hp'.flip.unop
  exact hp''.hasPushout

private theorem binaryCofan_isUniversal_iff {D : Type u} [Category.{v} D] {X Y : D}
    (c : BinaryCofan X Y) :
    IsUniversalColimit c ↔
      ∀ {X' Y' : D} (c' : BinaryCofan X' Y') (αX : X' ⟶ X) (αY : Y' ⟶ Y) (f : c'.pt ⟶ c.pt),
        αX ≫ c.inl = c'.inl ≫ f → αY ≫ c.inr = c'.inr ≫ f →
        IsPullback c'.inl αX f c.inl → IsPullback c'.inr αY f c.inr →
        Nonempty (IsColimit c') := by
  refine ⟨fun H X' Y' c' αX αY f hX hY hp1 hp2 ↦
    H c' (mapPair αX αY) f (by ext ⟨⟨⟩⟩ <;> dsimp <;> assumption) (.of_discrete _)
      (by rintro ⟨⟨⟩⟩; exacts [hp1, hp2]),
    fun H F' c' α f hα _ hp ↦ ?_⟩
  let X' := F'.obj ⟨WalkingPair.left⟩
  let Y' := F'.obj ⟨WalkingPair.right⟩
  have hF' : F' = pair X' Y' := by
    apply CategoryTheory.Functor.hext
    · rintro ⟨⟨⟩⟩ <;> rfl
    · rintro ⟨⟨⟩⟩ ⟨j⟩ ⟨⟨rfl : _ = j⟩⟩ <;> simp [X', Y']
  clear_value X' Y'
  subst hF'
  change BinaryCofan X' Y' at c'
  exact H c' (α.app ⟨WalkingPair.left⟩) (α.app ⟨WalkingPair.right⟩) f
    (NatTrans.congr_app hα ⟨WalkingPair.left⟩) (NatTrans.congr_app hα ⟨WalkingPair.right⟩)
    (hp ⟨WalkingPair.left⟩) (hp ⟨WalkingPair.right⟩)

/-- A category `C` with finite products is right coextensive (`HasCoUniversalProducts C`) if and
only if its opposite category `Cᵒᵖ` is finitary pre-extensive (`FinitaryPreExtensive Cᵒᵖ`). -/
theorem isRightCoextensive_iff_finitaryPreExtensive_op (C : Type u) [Category.{v} C]
    [HasFiniteProducts C] :
    IsRightCoextensive C ↔ FinitaryPreExtensive Cᵒᵖ := by
  let _ := hasFiniteCoproducts_op_of_hasFiniteProducts C
  rw [isRightCoextensive_iff]
  refine ⟨fun ⟨hpo, hR⟩ ↦ ?_, fun hPre ↦ ?_⟩
  · have _ := hasPullbacksOfInclusions_op hpo
    refine { universal' := fun {X Y} c hc ↦ ?_ }
    let c0 : BinaryCofan X Y := opBinaryCofan X.unop Y.unop
    let hc0 : IsColimit c0 := opProdIsCoprod X.unop Y.unop
    let e : c0.pt ≅ c.pt := hc0.coconePointUniqueUpToIso hc
    have he1 : c0.inl = c.inl ≫ e.inv :=
      e.eq_comp_inv.mpr (hc0.comp_coconePointUniqueUpToIso_hom hc ⟨WalkingPair.left⟩)
    have he2 : c0.inr = c.inr ≫ e.inv :=
      e.eq_comp_inv.mpr (hc0.comp_coconePointUniqueUpToIso_hom hc ⟨WalkingPair.right⟩)
    have hc_std : IsUniversalColimit c0 := by
      rw [binaryCofan_isUniversal_iff]
      intro X' Y' c' αX αY f _ _ hp1 hp2
      have hp1' : IsPushout (Limits.prod.fst : X.unop ⨯ Y.unop ⟶ X.unop)
          f.unop αX.unop c'.inl.unop := by
        simpa [c0] using hp1.unop
      have hp2' : IsPushout (Limits.prod.snd : X.unop ⨯ Y.unop ⟶ Y.unop)
          f.unop αY.unop c'.inr.unop := by
        simpa [c0] using hp2.unop
      obtain ⟨hlim⟩ := hR αX.unop f.unop αY.unop c'.inl.unop c'.inr.unop hp1' hp2'
      exact ⟨(isColimitOpOfBinaryFan hlim).ofIsoColimit
        (BinaryCofan.ext (Iso.refl _) (by simp) (by simp))⟩
    exact hc_std.of_iso (BinaryCofan.ext e he1 he2)
  · refine ⟨fun h ↦ hasPushout_prod_fst_of_hasPullbacksOfInclusions_op h,
      fun X Y A' Z B' f h g p₁ p₂ hp₁ hp₂ ↦ ?_⟩
    have huniv := FinitaryPreExtensive.universal' (opBinaryCofan X Y) (opProdIsCoprod X Y)
    rw [binaryCofan_isUniversal_iff] at huniv
    let c' : BinaryCofan (op A') (op B') := BinaryCofan.mk p₁.op p₂.op
    have hX : f.op ≫ (opBinaryCofan X Y).inl = c'.inl ≫ h.op := by
      simpa [c'] using congrArg Quiver.Hom.op hp₁.w
    have hY : g.op ≫ (opBinaryCofan X Y).inr = c'.inr ≫ h.op := by
      simpa [c'] using congrArg Quiver.Hom.op hp₂.w
    have hp1' : IsPullback c'.inl f.op h.op (opBinaryCofan X Y).inl := by
      simpa [c'] using hp₁.op
    have hp2' : IsPullback c'.inr g.op h.op (opBinaryCofan X Y).inr := by
      simpa [c'] using hp₂.op
    obtain ⟨hcolim⟩ := huniv c' f.op g.op h.op hX hY hp1' hp2'
    exact ⟨isLimitUnopOfBinaryCofan hcolim⟩

/-- A category `C` with finite products is coextensive if and only if its opposite category `Cᵒᵖ`
is finitary extensive (`FinitaryExtensive Cᵒᵖ`, `coextensive.tex:60, 165`). -/
theorem isCoextensive_iff_finitaryExtensive_op (C : Type u) [Category.{v} C]
    [HasFiniteProducts C] :
    IsCoextensive C ↔ FinitaryExtensive Cᵒᵖ := by
  let _ := hasFiniteCoproducts_op_of_hasFiniteProducts C
  rw [isCoextensive_iff_hasPushouts_and_forall_coextensivityAt]
  refine ⟨fun ⟨hpo, hAt⟩ ↦ ?_, fun hExt ↦ ?_⟩
  · have _ := hasPullbacksOfInclusions_op hpo
    refine { van_kampen' := fun {X Y} c hc ↦ ?_ }
    let c0 : BinaryCofan X Y := opBinaryCofan X.unop Y.unop
    let hc0 : IsColimit c0 := opProdIsCoprod X.unop Y.unop
    let e : c0.pt ≅ c.pt := hc0.coconePointUniqueUpToIso hc
    have he1 : c0.inl = c.inl ≫ e.inv :=
      e.eq_comp_inv.mpr (hc0.comp_coconePointUniqueUpToIso_hom hc ⟨WalkingPair.left⟩)
    have he2 : c0.inr = c.inr ≫ e.inv :=
      e.eq_comp_inv.mpr (hc0.comp_coconePointUniqueUpToIso_hom hc ⟨WalkingPair.right⟩)
    have hvk : IsVanKampenColimit c0 := by
      rw [BinaryCofan.isVanKampen_iff]
      intro X' Y' c' αX αY f hX hY
      have hX' : (Limits.prod.fst : X.unop ⨯ Y.unop ⟶ X.unop) ≫ αX.unop =
          f.unop ≫ c'.inl.unop := by
        simpa [c0, unop_comp] using (congrArg Quiver.Hom.unop hX)
      have hY' : (Limits.prod.snd : X.unop ⨯ Y.unop ⟶ Y.unop) ≫ αY.unop =
          f.unop ≫ c'.inr.unop := by
        simpa [c0, unop_comp] using (congrArg Quiver.Hom.unop hY)
      have hiff := coextensivityForHom_iff.mp
        ((coextensivityAt_iff.mp (hAt X.unop Y.unop)) f.unop)
        αX.unop αY.unop c'.inl.unop c'.inr.unop hX' hY'
      refine ⟨fun ⟨hcol⟩ ↦ ?_, fun ⟨hp1, hp2⟩ ↦ ?_⟩
      · have hcol' : IsColimit (BinaryCofan.mk c'.inl c'.inr) :=
          hcol.ofIsoColimit (BinaryCofan.ext (Iso.refl _) (by simp) (by simp))
        obtain ⟨hp1, hp2⟩ := hiff.mp ⟨isLimitUnopOfBinaryCofan hcol'⟩
        exact ⟨by simpa [c0] using hp1.op, by simpa [c0] using hp2.op⟩
      · have hp1' : IsPushout (Limits.prod.fst : X.unop ⨯ Y.unop ⟶ X.unop)
            f.unop αX.unop c'.inl.unop := by
          simpa [c0] using hp1.unop
        have hp2' : IsPushout (Limits.prod.snd : X.unop ⨯ Y.unop ⟶ Y.unop)
            f.unop αY.unop c'.inr.unop := by
          simpa [c0] using hp2.unop
        obtain ⟨hlim⟩ := hiff.mpr ⟨hp1', hp2'⟩
        exact ⟨(isColimitOpOfBinaryFan hlim).ofIsoColimit
          (BinaryCofan.ext (Iso.refl _) (by simp) (by simp))⟩
    exact hvk.of_iso (BinaryCofan.ext e he1 he2)
  · refine ⟨fun h ↦ hasPushout_prod_fst_of_hasPullbacksOfInclusions_op h, fun X Y ↦ ?_⟩
    rw [coextensivityAt_iff]
    intro Z h
    rw [coextensivityForHom_iff]
    intro A' B' f g p₁ p₂ hf hg
    have hvk := FinitaryExtensive.van_kampen' (opBinaryCofan X Y) (opProdIsCoprod X Y)
    rw [BinaryCofan.isVanKampen_iff] at hvk
    let c' : BinaryCofan (op A') (op B') := BinaryCofan.mk p₁.op p₂.op
    have hX : f.op ≫ (opBinaryCofan X Y).inl = c'.inl ≫ h.op := by
      simpa [c'] using congrArg Quiver.Hom.op hf
    have hY : g.op ≫ (opBinaryCofan X Y).inr = c'.inr ≫ h.op := by
      simpa [c'] using congrArg Quiver.Hom.op hg
    have hiff := hvk c' f.op g.op h.op hX hY
    refine ⟨fun ⟨hlim⟩ ↦ ?_, fun ⟨hp1, hp2⟩ ↦ ?_⟩
    · obtain ⟨hp1, hp2⟩ := hiff.mp ⟨isColimitOpOfBinaryFan hlim⟩
      exact ⟨by simpa [c'] using hp1.unop, by simpa [c'] using hp2.unop⟩
    · obtain ⟨hcol⟩ := hiff.mpr ⟨by simpa [c'] using hp1.op,
        by simpa [c'] using hp2.op⟩
      exact ⟨isLimitUnopOfBinaryCofan hcol⟩

/-- Every coextensive category has strict terminal objects (`coextensive.tex:65`, dual to
`hasStrictInitialObjects_of_finitaryExtensive`). -/
theorem IsCoextensive.hasStrictTerminalObjects {C : Type u} [Category.{v} C]
    [HasFiniteProducts C] (hC : IsCoextensive C) : HasStrictTerminalObjects C := by
  have _ : FinitaryExtensive Cᵒᵖ := (isCoextensive_iff_finitaryExtensive_op C).mp hC
  have _ : HasStrictInitialObjects Cᵒᵖ := inferInstance
  refine ⟨fun {T A} f hT ↦ ?_⟩
  have hI : IsInitial (op T) := IsInitial.ofUniqueHom (fun Z ↦ (hT.from Z.unop).op)
    (fun Z g ↦ Quiver.Hom.unop_inj (hT.hom_ext g.unop _))
  have _ : IsIso f.op := hI.isIso_to f.op
  exact isIso_of_op f

/-- Proposition 1.1 (``, `coextensive.tex:167–204`, Diagram 4): in a
category `C` with finite products, pushouts along binary product projections, and an initial object
`I`, `C` is coextensive if and only if it satisfies the coextensivity condition
`CoextensivityAt C I I` at `I` and `I` (proved directly by pushout pasting on Diagram 4). -/
theorem isCoextensive_iff_coextensivityAt_of_isInitial (C : Type u) [Category.{v} C]
    [HasFiniteProducts C]
    [∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k]
    {I : C} (hI : IsInitial I) :
    IsCoextensive C ↔ CoextensivityAt C I I := by
  rw [isCoextensive_iff_forall_coextensivityAt]
  refine ⟨fun h ↦ h I I, fun hII X Y ↦ ?_⟩
  rw [coextensivityAt_iff] at hII ⊢
  intro S h
  rw [coextensivityForHom_iff]
  intro A' B' f g p₁ p₂ hf hg
  let iX : I ⟶ X := hI.to X
  let iY : I ⟶ Y := hI.to Y
  have h13 : IsPushout (Limits.prod.fst : I ⨯ I ⟶ I) (Limits.prod.map iX iY)
      iX (Limits.prod.fst : X ⨯ Y ⟶ X) ∧
      IsPushout (Limits.prod.snd : I ⨯ I ⟶ I) (Limits.prod.map iX iY)
      iY (Limits.prod.snd : X ⨯ Y ⟶ Y) :=
    ((coextensivityForHom_iff.mp (hII (Limits.prod.map iX iY)))
      iX iY Limits.prod.fst Limits.prod.snd
      (Limits.prod.map_fst _ _).symm (Limits.prod.map_snd _ _).symm).mp ⟨prodIsProd X Y⟩
  have hw_big1 : (Limits.prod.fst : I ⨯ I ⟶ I) ≫ (iX ≫ f) =
      (Limits.prod.map iX iY ≫ h) ≫ p₁ := by
    rw [← Category.assoc, ← Limits.prod.map_fst iX iY, Category.assoc, hf, Category.assoc]
  have hw_big2 : (Limits.prod.snd : I ⨯ I ⟶ I) ≫ (iY ≫ g) =
      (Limits.prod.map iX iY ≫ h) ≫ p₂ := by
    rw [← Category.assoc, ← Limits.prod.map_snd iX iY, Category.assoc, hg, Category.assoc]
  rw [((coextensivityForHom_iff.mp (hII (Limits.prod.map iX iY ≫ h)))
    (iX ≫ f) (iY ≫ g) p₁ p₂ hw_big1 hw_big2)]
  rw [h13.1.paste_vert_iff hf, h13.2.paste_vert_iff hg]

/-- Chosen-initial corollary of Proposition 1.1 (``,
`coextensive.tex:167–204`): when `[HasInitial C]` and pushouts along binary product projections
exist, `IsCoextensive C ↔ CoextensivityAt C (⊥_ C) (⊥_ C)`. -/
theorem isCoextensive_iff_coextensivityAt_initial (C : Type u) [Category.{v} C]
    [HasFiniteProducts C] [HasInitial C]
    [∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k] :
    IsCoextensive C ↔ CoextensivityAt C (⊥_ C) (⊥_ C) :=
  isCoextensive_iff_coextensivityAt_of_isInitial C initialIsInitial

private theorem coextensivityAt_of_underProdFunctor_isEquivalence {C : Type u} [Category.{v} C]
    [HasBinaryProducts C] (X Y : C) [heq : (underProdFunctor C X Y).IsEquivalence] :
    CoextensivityAt C X Y := by
  let F := underProdFunctor C X Y
  let e := F.asEquivalence
  let ff : F.FullyFaithful := .ofFullyFaithful F
  rw [coextensivityAt_iff]
  intro Z h
  rw [coextensivityForHom_iff]
  intro A' B' f g p₁ p₂ hf hg
  refine ⟨fun ⟨hlim⟩ ↦ pushouts_of_fullyFaithful_underProdFunctor ff f h g p₁ p₂ hf hg hlim,
    fun ⟨hp₁, hp₂⟩ ↦ ?_⟩
  let P := e.inverse.obj (Under.mk h)
  let isoZ : Under.mk h ≅ F.obj P := e.counitIso.symm.app (Under.mk h)
  let eRight : Z ≅ P.1.right ⨯ P.2.right :=
    { hom := isoZ.hom.right
      inv := isoZ.inv.right
      hom_inv_id := congrArg Under.Hom.right isoZ.hom_inv_id
      inv_hom_id := congrArg Under.Hom.right isoZ.inv_hom_id }
  have hcomm : h ≫ eRight.hom = Limits.prod.map P.1.hom P.2.hom := Under.w isoZ.hom
  have hpP := pushouts_of_fullyFaithful_underProdFunctor ff P.1.hom
    (Limits.prod.map P.1.hom P.2.hom) P.2.hom Limits.prod.fst Limits.prod.snd
    (Limits.prod.map_fst _ _).symm (Limits.prod.map_snd _ _).symm (prodIsProd P.1.right P.2.right)
  have hpZ₁ : IsPushout (Limits.prod.fst : X ⨯ Y ⟶ X) h P.1.hom
      (eRight.hom ≫ Limits.prod.fst) :=
    hpP.1.of_iso (Iso.refl _) (Iso.refl _) eRight.symm (Iso.refl _)
      (by simp) (by simp [← hcomm]) (by simp) (by simp)
  have hpZ₂ : IsPushout (Limits.prod.snd : X ⨯ Y ⟶ Y) h P.2.hom
      (eRight.hom ≫ Limits.prod.snd) :=
    hpP.2.of_iso (Iso.refl _) (Iso.refl _) eRight.symm (Iso.refl _)
      (by simp) (by simp [← hcomm]) (by simp) (by simp)
  let e₁ : P.1.right ≅ A' := hpZ₁.isoIsPushout _ _ hp₁
  let e₂ : P.2.right ≅ B' := hpZ₂.isoIsPushout _ _ hp₂
  let eProd : P.1.right ⨯ P.2.right ≅ A' ⨯ B' := Limits.prod.mapIso e₁ e₂
  have heq_lift : Limits.prod.lift p₁ p₂ = eRight.hom ≫ eProd.hom := by
    apply Limits.prod.hom_ext
    · rw [Limits.prod.lift_fst, Category.assoc, Limits.prod.mapIso_hom, Limits.prod.map_fst,
        ← Category.assoc eRight.hom, IsPushout.inr_isoIsPushout_hom]
    · rw [Limits.prod.lift_snd, Category.assoc, Limits.prod.mapIso_hom, Limits.prod.map_snd,
        ← Category.assoc eRight.hom, IsPushout.inr_isoIsPushout_hom]
  rw [nonempty_isLimit_binaryFan_iff_isIso_lift, heq_lift]
  exact (eRight ≪≫ eProd).isIso_hom

/-- Pushout-free formulation of Proposition 1.1 (``,
`coextensive.tex:167–204`): in any category `C` with finite products and an initial object `I`
(without pre-assuming `HasPushouts`), `C` is coextensive if and only if pushouts along
`Limits.prod.fst : I ⨯ I ⟶ I` exist and `CoextensivityAt C I I` holds. -/
theorem isCoextensive_iff_hasPushout_and_coextensivityAt_of_isInitial (C : Type u)
    [Category.{v} C] [HasFiniteProducts C] {I : C} (hI : IsInitial I) :
    IsCoextensive C ↔
      (∀ {W : C} (k : I ⨯ I ⟶ W), HasPushout (Limits.prod.fst : I ⨯ I ⟶ I) k) ∧
        CoextensivityAt C I I := by
  refine ⟨fun hC ↦ ?_, fun ⟨hpoI, hII⟩ ↦ ?_⟩
  · have _ : ∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k :=
      fun k ↦ hC.hasPushout_prod_fst k
    exact ⟨fun k ↦ hC.hasPushout_prod_fst k,
      (isCoextensive_iff_coextensivityAt_of_isInitial C hI).mp hC⟩
  · have _ : ∀ {X Y S : C} (h : X ⨯ Y ⟶ S), HasPushout (Limits.prod.fst : X ⨯ Y ⟶ X) h := by
      intro X Y S h
      let iX : I ⟶ X := hI.to X
      let iY : I ⟶ Y := hI.to Y
      have h13 := ((coextensivityForHom_iff.mp ((coextensivityAt_iff.mp hII)
          (Limits.prod.map iX iY)))
        iX iY Limits.prod.fst Limits.prod.snd
        (Limits.prod.map_fst _ _).symm (Limits.prod.map_snd _ _).symm).mp ⟨prodIsProd X Y⟩
      have _ : HasPushout (Limits.prod.fst : I ⨯ I ⟶ I) (Limits.prod.map iX iY ≫ h) :=
        hpoI (Limits.prod.map iX iY ≫ h)
      have hp_big := IsPushout.of_hasPushout (Limits.prod.fst : I ⨯ I ⟶ I)
        (Limits.prod.map iX iY ≫ h)
      let f := h13.1.desc (pushout.inl _ _) (h ≫ pushout.inr _ _)
        (hp_big.w.trans (Category.assoc _ _ _))
      have hf_inl : iX ≫ f = pushout.inl _ _ := h13.1.inl_desc _ _ _
      have hf_inr : (Limits.prod.fst : X ⨯ Y ⟶ X) ≫ f = h ≫ pushout.inr _ _ :=
        h13.1.inr_desc _ _ _
      exact ((h13.1.paste_vert_iff hf_inr).mp (by simpa only [hf_inl] using hp_big)).hasPushout
    exact (isCoextensive_iff_coextensivityAt_of_isInitial C hI).mpr hII

/-- Functorial formulation of Proposition 1.1 (``,
`coextensive.tex:167–204`) with zero pushout assumptions: in any category `C` with finite products
and an initial object `I`, `C` is coextensive if and only if `underProdFunctor C I I` is an
equivalence of categories. -/
theorem isCoextensive_iff_underProdFunctor_isEquivalence_of_isInitial (C : Type u)
    [Category.{v} C] [HasFiniteProducts C] {I : C} (hI : IsInitial I) :
    IsCoextensive C ↔ (underProdFunctor C I I).IsEquivalence := by
  refine ⟨fun hC ↦ (isCoextensive_iff C).mp hC I I, fun heq ↦ ?_⟩
  rw [isCoextensive_iff_hasPushout_and_coextensivityAt_of_isInitial C hI]
  exact ⟨fun k ↦ hasPushout_prod_fst_of_underProdFunctor_isEquivalence heq k,
    coextensivityAt_of_underProdFunctor_isEquivalence I I⟩

/-- Having co-disjoint products (`HasCoDisjointProducts C`, Diagram 5, `coextensive.tex:218–232`)
is equivalent to `BinaryCoproductsDisjoint Cᵒᵖ` in the opposite category (when pushouts along binary
product projections exist in `C`, so that intersections of coproduct injections exist in `Cᵒᵖ`). -/
theorem hasCoDisjointProducts_iff_binaryCoproductsDisjoint_op (C : Type u) [Category.{v} C]
    [HasFiniteProducts C]
    [hpo : ∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k] :
    HasCoDisjointProducts C ↔ BinaryCoproductsDisjoint Cᵒᵖ := by
  let _ := hasFiniteCoproducts_op_of_hasFiniteProducts C
  rw [hasCoDisjointProducts_iff]
  have hTermInit : IsInitial (op (⊤_ C)) :=
    IsInitial.ofUniqueHom (fun Z ↦ (terminal.from Z.unop).op)
      (fun Z g ↦ Quiver.Hom.unop_inj (terminal.hom_ext g.unop _))
  refine ⟨fun ⟨hepi, hpush⟩ ↦ ?_, fun hdisj ↦ ⟨fun X Y ↦ ?_, fun X Y ↦ ?_⟩⟩
  · refine BinaryCoproductsDisjoint.mk fun X Y ↦ ?_
    let c : BinaryCofan X Y := opBinaryCofan X.unop Y.unop
    let hc : IsColimit c := opProdIsCoprod X.unop Y.unop
    have _ : Mono c.inl := by
      rw [opBinaryCofan_inl]
      exact mono_op_of_epi_hom _ (hepi X.unop Y.unop).1
    have _ : Mono c.inr := by
      rw [opBinaryCofan_inr]
      exact mono_op_of_epi_hom _ (hepi X.unop Y.unop).2
    have hp : IsPullback (terminal.from X.unop).op (terminal.from Y.unop).op c.inl c.inr := by
      simpa [c] using (hpush X.unop Y.unop).flip.op
    exact BinaryCoproductDisjoint.of_binaryCofan hc hp.isLimit hTermInit
  · let c : BinaryCofan (op X) (op Y) := opBinaryCofan X Y
    let hc : IsColimit c := opProdIsCoprod X Y
    have hm1 : Mono c.inl := Mono.cofanInl_of_binaryCoproductDisjoint hc
    have hm2 : Mono c.inr := Mono.cofanInr_of_binaryCoproductDisjoint hc
    rw [opBinaryCofan_inl] at hm1
    rw [opBinaryCofan_inr] at hm2
    exact ⟨epi_of_mono_op_hom (Limits.prod.fst : X ⨯ Y ⟶ X) hm1,
      epi_of_mono_op_hom (Limits.prod.snd : X ⨯ Y ⟶ Y) hm2⟩
  · let c : BinaryCofan (op X) (op Y) := opBinaryCofan X Y
    let hc : IsColimit c := opProdIsCoprod X Y
    let fam : WalkingPair → Cᵒᵖ := fun j ↦ WalkingPair.casesOn j (op X) (op Y)
    let cf : Cofan fam := Cofan.mk (op (X ⨯ Y)) fun j ↦
      WalkingPair.casesOn j (Limits.prod.fst : X ⨯ Y ⟶ X).op (Limits.prod.snd : X ⨯ Y ⟶ Y).op
    have hcf : IsColimit cf :=
      hc.ofIsoColimit (Cocone.ext (Iso.refl _) (by rintro ⟨_ | _⟩ <;> simp [cf, fam, c]))
    have _ : HasPushout (Limits.prod.fst : X ⨯ Y ⟶ X) (Limits.prod.snd : X ⨯ Y ⟶ Y) :=
      hpo Limits.prod.snd
    have _ : HasPullback (cf.inj WalkingPair.left) (cf.inj WalkingPair.right) :=
      (IsPushout.of_hasPushout (Limits.prod.fst : X ⨯ Y ⟶ X)
        Limits.prod.snd).flip.op.hasPullback
    have hp : IsPullback (hTermInit.to (op X)) (hTermInit.to (op Y))
        (cf.inj WalkingPair.left) (cf.inj WalkingPair.right) :=
      CoproductDisjoint.isPullback_of_isInitial hcf hTermInit
        (i := WalkingPair.left) (j := WalkingPair.right) (by decide)
    have htX : (hTermInit.to (op X)).unop = terminal.from X := terminal.hom_ext _ _
    have htY : (hTermInit.to (op Y)).unop = terminal.from Y := terminal.hom_ext _ _
    have hp' : IsPushout (cf.inj WalkingPair.left).unop (cf.inj WalkingPair.right).unop
        (hTermInit.to (op X)).unop (hTermInit.to (op Y)).unop := hp.flip.unop
    simpa [cf, htX, htY] using hp'

/-- In a category with co-disjoint and co-universal products, pushing out `Limits.prod.map f g`
along `Limits.prod.fst : X ⨯ Y ⟶ X` yields `f : X ⟶ A` and `Limits.prod.fst : A ⨯ B ⟶ A`
(dual of `[CLW]` Prop. 2.14). -/
private theorem isPushout_prod_map_of_coDisjoint_coUniversal {C : Type u} [Category.{v} C]
    [HasFiniteProducts C] (hDisj : HasCoDisjointProducts C) (hUniv : IsRightCoextensive C)
    {X Y A B : C} (f : X ⟶ A) (g : Y ⟶ B) :
    IsPushout (Limits.prod.fst : X ⨯ Y ⟶ X) (Limits.prod.map f g)
      f (Limits.prod.fst : A ⨯ B ⟶ A) := by
  obtain ⟨hpo, _⟩ := (isRightCoextensive_iff C).mp hUniv
  obtain ⟨hepi, hpushTerm⟩ := (hasCoDisjointProducts_iff C).mp hDisj
  have _ : FinitaryPreExtensive Cᵒᵖ :=
    (isRightCoextensive_iff_finitaryPreExtensive_op C).mp hUniv
  have _ : HasStrictInitialObjects Cᵒᵖ := inferInstance
  have hStrictTerm : HasStrictTerminalObjects C := by
    refine ⟨fun {T W} k hT ↦ ?_⟩
    have hI : IsInitial (op T) := IsInitial.ofUniqueHom (fun Z ↦ (hT.from Z.unop).op)
      (fun Z m ↦ Quiver.Hom.unop_inj (hT.hom_ext m.unop _))
    have _ : IsIso k.op := hI.isIso_to k.op
    exact isIso_of_op k
  have _ : Epi (Limits.prod.fst : X ⨯ Y ⟶ X) := (hepi X Y).1
  have hp1 : IsPushout (Limits.prod.fst : X ⨯ Y ⟶ X) (Limits.prod.fst ≫ f)
      f (𝟙 A) :=
    IsPushout.of_horiz_isIso_epi ⟨by rw [Category.comp_id]⟩
  have hp_xy : IsPushout (Limits.prod.fst : X ⨯ Y ⟶ X) (Limits.prod.snd : X ⨯ Y ⟶ Y)
      (terminal.from X) (terminal.from Y) := hpushTerm X Y
  have hp_g : IsPushout (terminal.from Y) g (𝟙 (⊤_ C)) (terminal.from B) := by
    have hcomm_g : terminal.from Y ≫ 𝟙 (⊤_ C) = g ≫ terminal.from B := terminal.hom_ext _ _
    refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hcomm_g
      (fun s ↦ s.inl)
      (fun s ↦ Category.id_comp s.inl)
      (fun s ↦ ?_)
      (fun s m hm₁ _ ↦ (Category.id_comp m).symm.trans hm₁))
    have _ : IsIso s.inl := hStrictTerm.out s.inl terminalIsTerminal
    have hTermPt : IsTerminal s.pt := IsTerminal.ofIso terminalIsTerminal (asIso s.inl)
    exact hTermPt.hom_ext _ _
  have hp2 : IsPushout (Limits.prod.fst : X ⨯ Y ⟶ X) (Limits.prod.snd ≫ g)
      (terminal.from X) (terminal.from B) := by
    have hp_paste := hp_xy.paste_vert hp_g
    simpa only [Category.comp_id] using hp_paste
  let _ := hasFiniteCoproducts_op_of_hasFiniteProducts C
  have _ : HasPushout (Limits.prod.fst : X ⨯ Y ⟶ X) (Limits.prod.map f g) :=
    hpo (Limits.prod.map f g)
  have _ : HasPullback (Limits.prod.fst : X ⨯ Y ⟶ X).op (Limits.prod.map f g).op :=
    (IsPushout.of_hasPushout (Limits.prod.fst : X ⨯ Y ⟶ X)
      (Limits.prod.map f g)).flip.op.hasPullback
  let fam : WalkingPair → Cᵒᵖ := fun j ↦ WalkingPair.casesOn j (op A) (op B)
  let a : Cofan fam := Cofan.mk (op (A ⨯ B)) fun j ↦
    WalkingPair.casesOn j (Limits.prod.fst : A ⨯ B ⟶ A).op (Limits.prod.snd : A ⨯ B ⟶ B).op
  have ha_colim : IsColimit a :=
    (opProdIsCoprod A B).ofIsoColimit
      (Cocone.ext (Iso.refl _) (by rintro ⟨_ | _⟩ <;> simp [a, fam]))
  have hau : IsUniversalColimit a := FinitaryPreExtensive.isUniversal_finiteCoproducts ha_colim
  let P : WalkingPair → Cᵒᵖ := fun j ↦ WalkingPair.casesOn j (op A) (op (⊤_ C))
  let fibF : ∀ i, fam i ⟶ op (X ⨯ Y) := fun i ↦
    WalkingPair.casesOn i
      (f.op ≫ (Limits.prod.fst : X ⨯ Y ⟶ X).op)
      (g.op ≫ (Limits.prod.snd : X ⨯ Y ⟶ Y).op)
  let q₁ : ∀ i, P i ⟶ op X := fun i ↦
    WalkingPair.casesOn i f.op (terminal.from X).op
  let q₂ : ∀ i, P i ⟶ fam i := fun i ↦
    WalkingPair.casesOn i (𝟙 (op A)) (terminal.from B).op
  have hP : ∀ i, IsPullback (q₁ i) (q₂ i) (Limits.prod.fst : X ⨯ Y ⟶ X).op (fibF i) := by
    intro i
    cases i
    · simpa [q₁, q₂, fibF] using hp1.flip.op
    · simpa [q₁, q₂, fibF] using hp2.flip.op
  let d : Cofan P := Cofan.mk (op A) fun i ↦
    WalkingPair.casesOn i (𝟙 (op A)) (terminal.from A).op
  have hd : IsColimit d :=
    Cofan.IsColimit.mk d (fun s ↦ s.inj WalkingPair.left)
      (fun s i ↦ by
        cases i
        · exact Category.id_comp _
        · exact Quiver.Hom.unop_inj (terminal.hom_ext _ _))
      (fun s m hm ↦ (Category.id_comp m).symm.trans (hm WalkingPair.left))
  have hdesc := hau.isPullback_of_isColimit_left fibF (Limits.prod.map f g).op
    (Limits.prod.fst : X ⨯ Y ⟶ X).op q₁ q₂ hP hd (fun i ↦ by
      cases i
      · exact Quiver.Hom.unop_inj (Limits.prod.map_fst f g)
      · exact Quiver.Hom.unop_inj (Limits.prod.map_snd f g))
  have hd1 : Cofan.IsColimit.desc hd q₁ = f.op :=
    (Category.id_comp _).symm.trans (Cofan.IsColimit.fac hd q₁ WalkingPair.left)
  have hd2 : Cofan.IsColimit.desc hd (fun i ↦ q₂ i ≫ a.inj i) =
      (Limits.prod.fst : A ⨯ B ⟶ A).op :=
    (Category.id_comp _).symm.trans
      ((Cofan.IsColimit.fac hd (fun i ↦ q₂ i ≫ a.inj i) WalkingPair.left).trans
        (Category.id_comp _))
  rw [hd1, hd2] at hdesc
  exact hdesc.unop.flip

/-- The Carboni–Lack–Walters theorem (`[CLW]`, `coextensive.tex:235`): a category `C` with finite
products is coextensive if and only if it has co-disjoint and co-universal products. -/
theorem isCoextensive_iff_coDisjoint_and_coUniversal (C : Type u) [Category.{v} C]
    [HasFiniteProducts C] :
    IsCoextensive C ↔ HasCoDisjointProducts C ∧ HasCoUniversalProducts C := by
  let _ := hasFiniteCoproducts_op_of_hasFiniteProducts C
  refine ⟨fun hC ↦ ?_, fun ⟨hDisj, hUniv⟩ ↦ ?_⟩
  · have _ : FinitaryExtensive Cᵒᵖ := (isCoextensive_iff_finitaryExtensive_op C).mp hC
    have hRight : HasCoUniversalProducts C := by
      rw [hasCoUniversalProducts_iff, isRightCoextensive_iff_finitaryPreExtensive_op]
      infer_instance
    have _ : ∀ {U V W : C} (k : U ⨯ V ⟶ W), HasPushout (Limits.prod.fst : U ⨯ V ⟶ U) k :=
      fun k ↦ hC.hasPushout_prod_fst k
    exact ⟨(hasCoDisjointProducts_iff_binaryCoproductsDisjoint_op C).mpr inferInstance, hRight⟩
  · rw [hasCoUniversalProducts_iff] at hUniv
    rw [isCoextensive_iff_left_and_right]
    refine ⟨?_, hUniv⟩
    rw [isLeftCoextensive_iff]
    intro X Y A' Z B' f h g p₁ p₂ hf hg ⟨hlim⟩
    let eZ : Z ≅ A' ⨯ B' := (limit.isoLimitCone ⟨BinaryFan.mk p₁ p₂, hlim⟩).symm
    have he1 : eZ.hom ≫ Limits.prod.fst = p₁ :=
      limit.isoLimitCone_inv_π ⟨BinaryFan.mk p₁ p₂, hlim⟩ ⟨WalkingPair.left⟩
    have he2 : eZ.hom ≫ Limits.prod.snd = p₂ :=
      limit.isoLimitCone_inv_π ⟨BinaryFan.mk p₁ p₂, hlim⟩ ⟨WalkingPair.right⟩
    have hcomm : h ≫ eZ.hom = Limits.prod.map f g := by
      apply Limits.prod.hom_ext
      · rw [Category.assoc, he1, Limits.prod.map_fst]
        exact hf.symm
      · rw [Category.assoc, he2, Limits.prod.map_snd]
        exact hg.symm
    have hp_fst := isPushout_prod_map_of_coDisjoint_coUniversal hDisj hUniv f g
    have hp_snd : IsPushout (Limits.prod.snd : X ⨯ Y ⟶ Y) (Limits.prod.map f g)
        g (Limits.prod.snd : A' ⨯ B' ⟶ B') := by
      have hp_swap := isPushout_prod_map_of_coDisjoint_coUniversal hDisj hUniv g f
      exact hp_swap.of_iso (Limits.prod.braiding Y X) (Iso.refl Y) (Limits.prod.braiding B' A')
        (Iso.refl B') (by simp) (by simp) (by simp) (by simp)
    exact ⟨hp_fst.of_iso (Iso.refl _) (Iso.refl _) eZ.symm (Iso.refl _)
            (by simp) (by simp [← hcomm]) (by simp) (by simp [← he1]),
           hp_snd.of_iso (Iso.refl _) (Iso.refl _) eZ.symm (Iso.refl _)
            (by simp) (by simp [← hcomm]) (by simp) (by simp [← he2])⟩

/-- In any coextensive category `C`, every first binary product projection
`Limits.prod.fst : X ⨯ Y ⟶ X` is an epimorphism (`coextensive.tex:218, 235`). -/
theorem IsCoextensive.epi_prod_fst {C : Type u} [Category.{v} C] [HasFiniteProducts C]
    (hC : IsCoextensive C) (X Y : C) : Epi (Limits.prod.fst : X ⨯ Y ⟶ X) :=
  (((hasCoDisjointProducts_iff C).mp
    ((isCoextensive_iff_coDisjoint_and_coUniversal C).mp hC).1).1 X Y).1

/-- In any coextensive category `C`, every second binary product projection
`Limits.prod.snd : X ⨯ Y ⟶ Y` is an epimorphism (`coextensive.tex:218, 235`). -/
theorem IsCoextensive.epi_prod_snd {C : Type u} [Category.{v} C] [HasFiniteProducts C]
    (hC : IsCoextensive C) (X Y : C) : Epi (Limits.prod.snd : X ⨯ Y ⟶ Y) :=
  (((hasCoDisjointProducts_iff C).mp
    ((isCoextensive_iff_coDisjoint_and_coUniversal C).mp hC).1).1 X Y).2

end OppositeDualityAndCLW

section ProductReflectMono

universe v u

/-- Proposition 3.5 (``, `coextensive.tex:653–685`, Diagram 11): in a
category `C` with binary products in which all binary product projections are epimorphisms, for any
morphisms `f : X ⟶ A` and `g : Y ⟶ B`, `Limits.prod.map f g` is a monomorphism if and only if both
`f` and `g` are monomorphisms. -/
theorem mono_prod_map_iff {C : Type u} [Category.{v} C] [HasBinaryProducts C]
    (hepi : ∀ U V : C, Epi (Limits.prod.fst : U ⨯ V ⟶ U) ∧ Epi (Limits.prod.snd : U ⨯ V ⟶ V))
    {X Y A B : C} (f : X ⟶ A) (g : Y ⟶ B) :
    Mono (Limits.prod.map f g) ↔ Mono f ∧ Mono g := by
  refine ⟨fun hfg ↦ ⟨⟨fun {Z} h h' hh ↦ ?_⟩, ⟨fun {Z} h h' hh ↦ ?_⟩⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩
  · -- Diagram (11) (`coextensive.tex:657–684`) for `f`:
    have _ : Epi (Limits.prod.fst : Z ⨯ Y ⟶ Z) := (hepi Z Y).1
    have heq_prod : Limits.prod.map h (𝟙 Y) ≫ Limits.prod.map f g =
        Limits.prod.map h' (𝟙 Y) ≫ Limits.prod.map f g := by
      rw [Limits.prod.map_map, Limits.prod.map_map, Category.id_comp, hh]
    have heq_map : Limits.prod.map h (𝟙 Y) = Limits.prod.map h' (𝟙 Y) :=
      (cancel_mono (Limits.prod.map f g)).mp heq_prod
    have heq_fst : (Limits.prod.fst : Z ⨯ Y ⟶ Z) ≫ h = Limits.prod.fst ≫ h' := by
      rw [← Limits.prod.map_fst h (𝟙 Y), heq_map, Limits.prod.map_fst]
    exact (cancel_epi (Limits.prod.fst : Z ⨯ Y ⟶ Z)).mp heq_fst
  · -- Symmetric Diagram (11) argument (`coextensive.tex:684`) for `g`:
    have _ : Epi (Limits.prod.snd : X ⨯ Z ⟶ Z) := (hepi X Z).2
    have heq_prod : Limits.prod.map (𝟙 X) h ≫ Limits.prod.map f g =
        Limits.prod.map (𝟙 X) h' ≫ Limits.prod.map f g := by
      rw [Limits.prod.map_map, Limits.prod.map_map, Category.id_comp, hh]
    have heq_map : Limits.prod.map (𝟙 X) h = Limits.prod.map (𝟙 X) h' :=
      (cancel_mono (Limits.prod.map f g)).mp heq_prod
    have heq_snd : (Limits.prod.snd : X ⨯ Z ⟶ Z) ≫ h = Limits.prod.snd ≫ h' := by
      rw [← Limits.prod.map_snd (𝟙 X) h, heq_map, Limits.prod.map_snd]
    exact (cancel_epi (Limits.prod.snd : X ⨯ Z ⟶ Z)).mp heq_snd

/-- Corollary of Proposition 3.5 (``) for coextensive categories: in any
coextensive category `C`, `Limits.prod.map f g` is a monomorphism if and only if both `f` and `g`
are monomorphisms. -/
theorem IsCoextensive.mono_prod_map_iff {C : Type u} [Category.{v} C] [HasFiniteProducts C]
    (hC : IsCoextensive C) {X Y A B : C} (f : X ⟶ A) (g : Y ⟶ B) :
    Mono (Limits.prod.map f g) ↔ Mono f ∧ Mono g :=
  Papers.arxiv_2104_12188.mono_prod_map_iff
    (fun U V ↦ ⟨hC.epi_prod_fst U V, hC.epi_prod_snd U V⟩) f g

end ProductReflectMono

end Papers.arxiv_2104_12188
