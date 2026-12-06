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

public import Papers.arxiv_2109_05837.Language
public import Papers.arxiv_2109_05837.InverseCategory
public import Papers.arxiv_2109_05837.RigCategory

import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.CategoryTheory.Coherence

/-!
# Denotational Semantics of Types, Values, Isos, and Terms (`arXiv:2109.05837`, Sections 3.3–3.4)

This module formalizes the denotational semantics of types, contexts, values, pattern-matching
clauses, isos, and closed terms in any `JoinInverseRigCategory`, together with context
permutation invariance, orthogonality, clause compatibility, and syntactic/partial inversion.

## Main definitions

- `EnumInterpretation`, `minimalEnumInterpretation`: interpretations of enumeration signatures
  (and of the minimal `unit`-only language) in a join inverse rig category.
- `denoteType`, `denoteCtx`, `ctxSplitIso`, `denoteVal`: semantics of value types, typing
  contexts, linear context splittings, and well-typed values (Section 3.3).
- `denoteClause`, `isoClauseSet`, `denoteIso`, `denoteTerm`: semantics of pattern clauses,
  well-typed isos, and closed terms (`def:deniso`, Section 3.4).

## Main results

- `denoteVal_total`: every well-typed value has a total denotation.
- `denoteVal_perm`: context permutation invariance for value denotations.
- `denoteVal_ortho`: orthogonal values have disjoint codomains (`lem:ortho`).
- `denoteClause_eq_any_ctx`: clause denotations are independent of context ordering.
- `denoteClause_invCompat`: clauses with orthogonal left and right patterns are
  inverse-compatible (`lem:compcompa`).
- `denoteIso_two_clauses`: two-clause iso denotation equals the binary join (matching
  `ex:pattern`).
- `denoteIso_inv`: syntactic inversion denotes partial inversion (`⟦ω⁻¹⟧ = ⟦ω⟧°`).
-/

public section

namespace Papers.arxiv_2109_05837

open CategoryTheory
open MonoidalCategory
open BraidedCategory

universe u v w uC vC

/-! ### Auxiliary Lemmas on Isomorphisms and Symmetric Monoidal Coherence -/

section IsoAndMonoidalHelpers

variable {C : Type uC} [Category.{vC} C]

private theorem pinv_iso_hom [RestrictionCategory C] [InverseCategory C] {X Y : C} (e : X ≅ Y) :
    pinv e.hom = e.inv :=
  (pinv_eq_of_regular (by simp) (by simp)).symm

private theorem isTotal_iso_hom [RestrictionCategory C] [InverseCategory C] {X Y : C}
    (e : X ≅ Y) : IsTotal e.hom := by
  rw [isTotal_iff, ← comp_pinv, pinv_iso_hom, e.hom_inv_id]

private theorem res_comp_iso_hom [RestrictionCategory C] [InverseCategory C]
    {X Y Z : C} (f : X ⟶ Y) (e : Y ≅ Z) : res (f ≫ e.hom) = res f := by
  rw [res_comp_eq, (isTotal_iso_hom e).eq, Category.comp_id]

private theorem res_comp_iso_inv [RestrictionCategory C] [InverseCategory C]
    {X Y Z : C} (f : X ⟶ Y) (e : Z ≅ Y) : res (f ≫ e.inv) = res f :=
  res_comp_iso_hom f e.symm

private theorem swap_pull_right [MonoidalCategory C] [SymmetricCategory C]
    {X Y : C} (P Q : C) (f : X ⟶ Y) :
    ((α_ P Q X).inv ≫ ((β_ P Q).hom ⊗ₘ 𝟙 X) ≫ (α_ Q P X).hom) ≫ (𝟙 Q ⊗ₘ (𝟙 P ⊗ₘ f)) =
    (𝟙 P ⊗ₘ (𝟙 Q ⊗ₘ f)) ≫ ((α_ P Q Y).inv ≫ ((β_ P Q).hom ⊗ₘ 𝟙 Y) ≫ (α_ Q P Y).hom) := by
  have hswap : (β_ P Q).hom ⊗ₘ f = (𝟙 (P ⊗ Q) ⊗ₘ f) ≫ ((β_ P Q).hom ⊗ₘ 𝟙 Y) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  simp only [Category.assoc]
  rw [← associator_naturality (𝟙 Q) (𝟙 P) f, id_tensorHom_id,
    ← Category.assoc ((β_ P Q).hom ⊗ₘ 𝟙 X), tensorHom_comp_tensorHom,
    Category.comp_id, Category.id_comp, hswap, ← id_tensorHom_id P Q]
  simp only [Category.assoc]
  rw [← associator_inv_naturality_assoc (𝟙 P) (𝟙 Q) f]

private theorem id_tensorHom_comp [MonoidalCategory C] {A X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (𝟙 A ⊗ₘ (f ≫ g)) = (𝟙 A ⊗ₘ f) ≫ (𝟙 A ⊗ₘ g) := by
  rw [tensorHom_comp_tensorHom, Category.id_comp]

private theorem tensor_pull_comp [MonoidalCategory C] {A B X Y Z : C}
    (f : X ⟶ Y) (g : B ⊗ Y ⟶ Z) :
    (𝟙 A ⊗ₘ (𝟙 B ⊗ₘ f) ≫ g) = (𝟙 A ⊗ₘ (𝟙 B ⊗ₘ f)) ≫ (𝟙 A ⊗ₘ g) :=
  id_tensorHom_comp (𝟙 B ⊗ₘ f) g

private theorem swap_left_left_coherence [MonoidalCategory C] [SymmetricCategory C]
    (P Q D₁ D₂ : C) :
    ((α_ P Q (D₁ ⊗ D₂)).inv ≫ ((β_ P Q).hom ⊗ₘ 𝟙 (D₁ ⊗ D₂)) ≫ (α_ Q P (D₁ ⊗ D₂)).hom) ≫
      (𝟙 Q ⊗ₘ (α_ P D₁ D₂).inv) ≫ (α_ Q (P ⊗ D₁) D₂).inv =
    (𝟙 P ⊗ₘ (α_ Q D₁ D₂).inv) ≫ (α_ P (Q ⊗ D₁) D₂).inv ≫
      (((α_ P Q D₁).inv ≫ ((β_ P Q).hom ⊗ₘ 𝟙 D₁) ≫ (α_ Q P D₁).hom) ⊗ₘ 𝟙 D₂) := by
  simp only [id_tensorHom, tensorHom_id, Category.assoc]
  have hnat : (β_ P Q).hom ▷ (D₁ ⊗ D₂) ≫ (α_ (Q ⊗ P) D₁ D₂).inv =
      (α_ (P ⊗ Q) D₁ D₂).inv ≫ ((β_ P Q).hom ▷ D₁) ▷ D₂ :=
    associator_inv_naturality_left (β_ P Q).hom D₁ D₂
  have hl : (α_ Q P (D₁ ⊗ D₂)).hom ≫ Q ◁ (α_ P D₁ D₂).inv ≫ (α_ Q (P ⊗ D₁) D₂).inv =
      (α_ (Q ⊗ P) D₁ D₂).inv ≫ (α_ Q P D₁).hom ▷ D₂ := by monoidal
  have hr : P ◁ (α_ Q D₁ D₂).inv ≫ (α_ P (Q ⊗ D₁) D₂).inv ≫ (α_ P Q D₁).inv ▷ D₂ =
      (α_ P Q (D₁ ⊗ D₂)).inv ≫ (α_ (P ⊗ Q) D₁ D₂).inv := by monoidal
  rw [hl, ← Category.assoc ((β_ P Q).hom ▷ (D₁ ⊗ D₂)), hnat]
  simp only [Category.assoc, comp_whiskerRight]
  rw [← Category.assoc (P ◁ (α_ Q D₁ D₂).inv), ← Category.assoc _ ((α_ P Q D₁).inv ▷ D₂),
    Category.assoc (P ◁ (α_ Q D₁ D₂).inv), hr]
  simp only [Category.assoc]

private theorem swap_left_right_coherence [MonoidalCategory C] [SymmetricCategory C]
    (P Q D₁ D₂ : C) :
    ((α_ P Q (D₁ ⊗ D₂)).inv ≫ ((β_ P Q).hom ⊗ₘ 𝟙 (D₁ ⊗ D₂)) ≫ (α_ Q P (D₁ ⊗ D₂)).hom) ≫
      (𝟙 Q ⊗ₘ (α_ P D₁ D₂).inv) ≫ (α_ Q (P ⊗ D₁) D₂).inv ≫
      ((β_ Q (P ⊗ D₁)).hom ⊗ₘ 𝟙 D₂) ≫ (α_ (P ⊗ D₁) Q D₂).hom =
    (𝟙 P ⊗ₘ ((α_ Q D₁ D₂).inv ≫ ((β_ Q D₁).hom ⊗ₘ 𝟙 D₂) ≫ (α_ D₁ Q D₂).hom)) ≫
      (α_ P D₁ (Q ⊗ D₂)).inv := by
  simp only [id_tensorHom, tensorHom_id, Category.assoc]
  rw [braiding_tensor_right_hom Q P D₁]
  simp only [comp_whiskerRight, Category.assoc]
  have h1 : (α_ Q P (D₁ ⊗ D₂)).hom ≫ Q ◁ (α_ P D₁ D₂).inv ≫ (α_ Q (P ⊗ D₁) D₂).inv ≫
      (α_ Q P D₁).inv ▷ D₂ = (α_ (Q ⊗ P) D₁ D₂).inv := by monoidal
  have h1a : (α_ Q P (D₁ ⊗ D₂)).hom ≫ Q ◁ (α_ P D₁ D₂).inv ≫ (α_ Q (P ⊗ D₁) D₂).inv ≫
      (α_ Q P D₁).inv ▷ D₂ ≫
      ((β_ Q P).hom ▷ D₁ ▷ D₂ ≫ (α_ P Q D₁).hom ▷ D₂ ≫ (P ◁ (β_ Q D₁).hom) ▷ D₂ ≫
        (α_ P D₁ Q).inv ▷ D₂ ≫ (α_ (P ⊗ D₁) Q D₂).hom) =
      (α_ (Q ⊗ P) D₁ D₂).inv ≫
      ((β_ Q P).hom ▷ D₁ ▷ D₂ ≫ (α_ P Q D₁).hom ▷ D₂ ≫ (P ◁ (β_ Q D₁).hom) ▷ D₂ ≫
        (α_ P D₁ Q).inv ▷ D₂ ≫ (α_ (P ⊗ D₁) Q D₂).hom) := by
    have := congrArg (· ≫ ((β_ Q P).hom ▷ D₁ ▷ D₂ ≫ (α_ P Q D₁).hom ▷ D₂ ≫
      (P ◁ (β_ Q D₁).hom) ▷ D₂ ≫ (α_ P D₁ Q).inv ▷ D₂ ≫ (α_ (P ⊗ D₁) Q D₂).hom)) h1
    simpa only [Category.assoc] using this
  rw [h1a]
  have hnat : (β_ P Q).hom ▷ (D₁ ⊗ D₂) ≫ (α_ (Q ⊗ P) D₁ D₂).inv =
      (α_ (P ⊗ Q) D₁ D₂).inv ≫ ((β_ P Q).hom ▷ D₁) ▷ D₂ :=
    associator_inv_naturality_left (β_ P Q).hom D₁ D₂
  rw [← Category.assoc ((β_ P Q).hom ▷ (D₁ ⊗ D₂)), hnat]
  simp only [Category.assoc]
  have hsym : ((β_ P Q).hom ▷ D₁) ▷ D₂ ≫ ((β_ Q P).hom ▷ D₁) ▷ D₂ = 𝟙 _ := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, SymmetricCategory.symmetry P Q,
      id_whiskerRight, id_whiskerRight]
  rw [← Category.assoc (((β_ P Q).hom ▷ D₁) ▷ D₂), hsym, Category.id_comp]
  have h2 : (α_ P Q (D₁ ⊗ D₂)).inv ≫ (α_ (P ⊗ Q) D₁ D₂).inv ≫ (α_ P Q D₁).hom ▷ D₂ =
      P ◁ (α_ Q D₁ D₂).inv ≫ (α_ P (Q ⊗ D₁) D₂).inv := by monoidal
  rw [← Category.assoc (α_ P Q (D₁ ⊗ D₂)).inv, ← Category.assoc _ ((α_ P Q D₁).hom ▷ D₂),
    Category.assoc (α_ P Q (D₁ ⊗ D₂)).inv, h2]
  simp only [Category.assoc, whiskerLeft_comp]
  congr 1
  have hnat2 : (α_ P (Q ⊗ D₁) D₂).inv ≫ (P ◁ (β_ Q D₁).hom) ▷ D₂ =
      P ◁ ((β_ Q D₁).hom ▷ D₂) ≫ (α_ P (D₁ ⊗ Q) D₂).inv :=
    (associator_inv_naturality_middle P (β_ Q D₁).hom D₂).symm
  rw [← Category.assoc (α_ P (Q ⊗ D₁) D₂).inv, hnat2]
  simp only [Category.assoc]
  congr 1
  monoidal

private theorem swap_right_right_coherence [MonoidalCategory C] [SymmetricCategory C]
    (P Q D₁ D₂ : C) :
    ((α_ P Q (D₁ ⊗ D₂)).inv ≫ ((β_ P Q).hom ⊗ₘ 𝟙 (D₁ ⊗ D₂)) ≫ (α_ Q P (D₁ ⊗ D₂)).hom) ≫
      (𝟙 Q ⊗ₘ ((α_ P D₁ D₂).inv ≫ ((β_ P D₁).hom ⊗ₘ 𝟙 D₂) ≫ (α_ D₁ P D₂).hom)) ≫
      (α_ Q D₁ (P ⊗ D₂)).inv ≫ ((β_ Q D₁).hom ⊗ₘ 𝟙 (P ⊗ D₂)) ≫ (α_ D₁ Q (P ⊗ D₂)).hom =
    (𝟙 P ⊗ₘ ((α_ Q D₁ D₂).inv ≫ ((β_ Q D₁).hom ⊗ₘ 𝟙 D₂) ≫ (α_ D₁ Q D₂).hom)) ≫
      (α_ P D₁ (Q ⊗ D₂)).inv ≫ ((β_ P D₁).hom ⊗ₘ 𝟙 (Q ⊗ D₂)) ≫ (α_ D₁ P (Q ⊗ D₂)).hom ≫
      (𝟙 D₁ ⊗ₘ ((α_ P Q D₂).inv ≫ ((β_ P Q).hom ⊗ₘ 𝟙 D₂) ≫ (α_ Q P D₂).hom)) := by
  simp only [id_tensorHom, tensorHom_id, whiskerLeft_comp, Category.assoc]
  have hyb := yang_baxter P Q D₁
  have hnat_l : (β_ P Q).hom ▷ (D₁ ⊗ D₂) ≫ (α_ (Q ⊗ P) D₁ D₂).inv =
      (α_ (P ⊗ Q) D₁ D₂).inv ≫ ((β_ P Q).hom ▷ D₁) ▷ D₂ :=
    associator_inv_naturality_left (β_ P Q).hom D₁ D₂
  have hstep1 : (α_ Q P (D₁ ⊗ D₂)).hom ≫ Q ◁ (α_ P D₁ D₂).inv =
      (α_ (Q ⊗ P) D₁ D₂).inv ≫ (α_ Q P D₁).hom ▷ D₂ ≫ (α_ Q (P ⊗ D₁) D₂).hom := by monoidal
  have hstep2 : (α_ Q (P ⊗ D₁) D₂).hom ≫ Q ◁ ((β_ P D₁).hom ▷ D₂) =
      (Q ◁ (β_ P D₁).hom) ▷ D₂ ≫ (α_ Q (D₁ ⊗ P) D₂).hom :=
    (associator_naturality_middle Q (β_ P D₁).hom D₂).symm
  have hstep3 : (α_ Q (D₁ ⊗ P) D₂).hom ≫ Q ◁ (α_ D₁ P D₂).hom ≫ (α_ Q D₁ (P ⊗ D₂)).inv =
      (α_ Q D₁ P).inv ▷ D₂ ≫ (α_ (Q ⊗ D₁) P D₂).hom := by monoidal
  have hstep4 : (α_ (Q ⊗ D₁) P D₂).hom ≫ (β_ Q D₁).hom ▷ (P ⊗ D₂) =
      ((β_ Q D₁).hom ▷ P) ▷ D₂ ≫ (α_ (D₁ ⊗ Q) P D₂).hom :=
    (associator_naturality_left (β_ Q D₁).hom P D₂).symm
  have hstep5 : (α_ (D₁ ⊗ Q) P D₂).hom ≫ (α_ D₁ Q (P ⊗ D₂)).hom =
      (α_ D₁ Q P).hom ▷ D₂ ≫ (α_ D₁ (Q ⊗ P) D₂).hom ≫ D₁ ◁ (α_ Q P D₂).hom := by monoidal
  have hLHS :
      (α_ P Q (D₁ ⊗ D₂)).inv ≫ (β_ P Q).hom ▷ (D₁ ⊗ D₂) ≫ (α_ Q P (D₁ ⊗ D₂)).hom ≫
        Q ◁ (α_ P D₁ D₂).inv ≫ Q ◁ ((β_ P D₁).hom ▷ D₂) ≫ Q ◁ (α_ D₁ P D₂).hom ≫
        (α_ Q D₁ (P ⊗ D₂)).inv ≫ (β_ Q D₁).hom ▷ (P ⊗ D₂) ≫ (α_ D₁ Q (P ⊗ D₂)).hom =
      (α_ P Q (D₁ ⊗ D₂)).inv ≫ (α_ (P ⊗ Q) D₁ D₂).inv ≫
        (((β_ P Q).hom ▷ D₁ ≫ (α_ Q P D₁).hom ≫ Q ◁ (β_ P D₁).hom ≫
          (α_ Q D₁ P).inv ≫ (β_ Q D₁).hom ▷ P ≫ (α_ D₁ Q P).hom) ▷ D₂) ≫
        (α_ D₁ (Q ⊗ P) D₂).hom ≫ D₁ ◁ (α_ Q P D₂).hom := by
    rw [← Category.assoc (α_ Q P (D₁ ⊗ D₂)).hom, hstep1]
    simp only [Category.assoc]
    rw [← Category.assoc ((β_ P Q).hom ▷ (D₁ ⊗ D₂)), hnat_l]
    simp only [Category.assoc]
    rw [← Category.assoc (α_ Q (P ⊗ D₁) D₂).hom, hstep2]
    simp only [Category.assoc]
    rw [← Category.assoc (α_ Q (D₁ ⊗ P) D₂).hom, ← Category.assoc _ (α_ Q D₁ (P ⊗ D₂)).inv,
      Category.assoc (α_ Q (D₁ ⊗ P) D₂).hom, hstep3]
    simp only [Category.assoc]
    rw [← Category.assoc (α_ (Q ⊗ D₁) P D₂).hom, hstep4]
    simp only [Category.assoc, hstep5, comp_whiskerRight]
  have hr1 : P ◁ (α_ Q D₁ D₂).inv ≫ P ◁ ((β_ Q D₁).hom ▷ D₂) =
      (α_ P Q (D₁ ⊗ D₂)).inv ≫ (α_ (P ⊗ Q) D₁ D₂).inv ≫ (α_ P Q D₁).hom ▷ D₂ ≫
        (P ◁ (β_ Q D₁).hom) ▷ D₂ ≫ (α_ P (D₁ ⊗ Q) D₂).hom := by
    have ha : (α_ P Q (D₁ ⊗ D₂)).inv ≫ (α_ (P ⊗ Q) D₁ D₂).inv ≫ (α_ P Q D₁).hom ▷ D₂ =
        P ◁ (α_ Q D₁ D₂).inv ≫ (α_ P (Q ⊗ D₁) D₂).inv := by monoidal
    rw [← Category.assoc (α_ P Q (D₁ ⊗ D₂)).inv, ← Category.assoc _ ((α_ P Q D₁).hom ▷ D₂),
      Category.assoc (α_ P Q (D₁ ⊗ D₂)).inv, ha]
    simp only [Category.assoc]
    congr 1
    rw [← Category.assoc (α_ P (Q ⊗ D₁) D₂).inv,
      ← associator_inv_naturality_middle P (β_ Q D₁).hom D₂, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hr2 : (α_ P (D₁ ⊗ Q) D₂).hom ≫ P ◁ (α_ D₁ Q D₂).hom ≫ (α_ P D₁ (Q ⊗ D₂)).inv =
      (α_ P D₁ Q).inv ▷ D₂ ≫ (α_ (P ⊗ D₁) Q D₂).hom := by monoidal
  have hr3 : (α_ (P ⊗ D₁) Q D₂).hom ≫ (β_ P D₁).hom ▷ (Q ⊗ D₂) =
      ((β_ P D₁).hom ▷ Q) ▷ D₂ ≫ (α_ (D₁ ⊗ P) Q D₂).hom :=
    (associator_naturality_left (β_ P D₁).hom Q D₂).symm
  have hr4 : (α_ (D₁ ⊗ P) Q D₂).hom ≫ (α_ D₁ P (Q ⊗ D₂)).hom ≫ D₁ ◁ (α_ P Q D₂).inv =
      (α_ D₁ P Q).hom ▷ D₂ ≫ (α_ D₁ (P ⊗ Q) D₂).hom := by monoidal
  have hr5 : (α_ D₁ (P ⊗ Q) D₂).hom ≫ D₁ ◁ ((β_ P Q).hom ▷ D₂) =
      (D₁ ◁ (β_ P Q).hom) ▷ D₂ ≫ (α_ D₁ (Q ⊗ P) D₂).hom :=
    (associator_naturality_middle D₁ (β_ P Q).hom D₂).symm
  have hRHS :
      P ◁ (α_ Q D₁ D₂).inv ≫ P ◁ ((β_ Q D₁).hom ▷ D₂) ≫ P ◁ (α_ D₁ Q D₂).hom ≫
        (α_ P D₁ (Q ⊗ D₂)).inv ≫ (β_ P D₁).hom ▷ (Q ⊗ D₂) ≫ (α_ D₁ P (Q ⊗ D₂)).hom ≫
        D₁ ◁ (α_ P Q D₂).inv ≫ D₁ ◁ ((β_ P Q).hom ▷ D₂) ≫ D₁ ◁ (α_ Q P D₂).hom =
      (α_ P Q (D₁ ⊗ D₂)).inv ≫ (α_ (P ⊗ Q) D₁ D₂).inv ≫
        (((α_ P Q D₁).hom ≫ P ◁ (β_ Q D₁).hom ≫ (α_ P D₁ Q).inv ≫
          (β_ P D₁).hom ▷ Q ≫ (α_ D₁ P Q).hom ≫ D₁ ◁ (β_ P Q).hom) ▷ D₂) ≫
        (α_ D₁ (Q ⊗ P) D₂).hom ≫ D₁ ◁ (α_ Q P D₂).hom := by
    rw [← Category.assoc (P ◁ (α_ Q D₁ D₂).inv), hr1]
    simp only [Category.assoc]
    rw [← Category.assoc (α_ P (D₁ ⊗ Q) D₂).hom, ← Category.assoc _ (α_ P D₁ (Q ⊗ D₂)).inv,
      Category.assoc (α_ P (D₁ ⊗ Q) D₂).hom, hr2]
    simp only [Category.assoc]
    rw [← Category.assoc (α_ (P ⊗ D₁) Q D₂).hom, hr3]
    simp only [Category.assoc]
    rw [← Category.assoc (α_ (D₁ ⊗ P) Q D₂).hom, ← Category.assoc _ (D₁ ◁ (α_ P Q D₂).inv),
      Category.assoc (α_ (D₁ ⊗ P) Q D₂).hom, hr4]
    simp only [Category.assoc]
    rw [← Category.assoc (α_ D₁ (P ⊗ Q) D₂).hom, hr5]
    simp only [Category.assoc, comp_whiskerRight]
  rw [hLHS, hRHS]
  have hyb' : (β_ P Q).hom ▷ D₁ ≫ (α_ Q P D₁).hom ≫ Q ◁ (β_ P D₁).hom ≫
      (α_ Q D₁ P).inv ≫ (β_ Q D₁).hom ▷ P ≫ (α_ D₁ Q P).hom =
      (α_ P Q D₁).hom ≫ P ◁ (β_ Q D₁).hom ≫ (α_ P D₁ Q).inv ≫
      (β_ P D₁).hom ▷ Q ≫ (α_ D₁ P Q).hom ≫ D₁ ◁ (β_ P Q).hom := by
    rw [← cancel_epi (α_ P Q D₁).inv]
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hyb
  rw [hyb']

end IsoAndMonoidalHelpers

/-! ### Section 3.3: Interpretation of Types, Contexts, and Values -/

/-- An interpretation of an enumeration signature `S` in a join inverse rig category `C`
(Section 3.3, `main.tex:1087-1095`). Each constant `c` of enum type `α` is interpreted as a
total morphism `1 ⟶ obj α`, and distinct constants of the same enum type have disjoint
codomains (`DisjointHom (pinv (const α c)) (pinv (const α d))`). -/
structure EnumInterpretation (S : EnumSig.{u, v}) (C : Type uC) [Category.{vC} C]
    [RestrictionCategory C] [InverseCategory C] [JoinInverseCategory C]
    [MonoidalCategory C] [SymmetricCategory C] [DisjointnessTensor C]
    [JoinInverseRigCategory C] where
  /-- Object `⟦α⟧` interpreting each enumeration base type `α`. -/
  obj : S.EnumTy → C
  /-- Morphism `⟦c_α⟧ : 1 ⟶ ⟦α⟧` interpreting each constant `c` of type `α`. -/
  const : ∀ (α : S.EnumTy), S.Const α → (𝟙_ C ⟶ obj α)
  /-- Each constant interpretation is total. -/
  const_total : ∀ (α : S.EnumTy) (c : S.Const α), IsTotal (const α c)
  /-- Distinct constants of the same enum type have disjoint codomains. -/
  const_disjoint : ∀ (α : S.EnumTy) {c d : S.Const α},
    c ≠ d → DisjointHom (pinv (const α c)) (pinv (const α d))

/-- The canonical interpretation of the minimal `unit`-only language (`main.tex:1611-1615`):
`⟦unit⟧ = 1` and `⟦()⟧ = 𝟙 1`. -/
def minimalEnumInterpretation (C : Type uC) [Category.{vC} C]
    [RestrictionCategory C] [InverseCategory C] [JoinInverseCategory C]
    [MonoidalCategory C] [SymmetricCategory C] [DisjointnessTensor C]
    [JoinInverseRigCategory C] :
    EnumInterpretation minimalEnumSig C where
  obj _ := 𝟙_ C
  const _ _ := 𝟙 (𝟙_ C)
  const_total _ _ := isTotal_id (𝟙_ C)
  const_disjoint := fun _ _ _ h ↦ False.elim (h rfl)

section Semantics

variable {S : EnumSig.{u, v}} {Var : Type w}
variable {C : Type uC} [Category.{vC} C]
variable [RestrictionCategory C] [InverseCategory C] [JoinInverseCategory C]
variable [MonoidalCategory C] [SymmetricCategory C] [DisjointnessTensor C]
variable [JoinInverseRigCategory C]

/-- Denotation `⟦a⟧` of a value type `a` (Section 3.3). -/
abbrev denoteType (I : EnumInterpretation S C) : ValType S → C
  | .enum α => I.obj α
  | .sum a b => sumObj (denoteType I a) (denoteType I b)
  | .prod a b => denoteType I a ⊗ denoteType I b

/-- Denotation `⟦Δ⟧` of a linear typing context `Δ` as a right-nested tensor product with
unit `1` (Section 3.3). -/
abbrev denoteCtx (I : EnumInterpretation S C) : Ctx S Var → C
  | [] => 𝟙_ C
  | (_, a) :: Δ => denoteType I a ⊗ denoteCtx I Δ

private theorem ctxSplit_nil_inv {Δ₁ Δ₂ : Ctx S Var} (h : CtxSplit ([] : Ctx S Var) Δ₁ Δ₂) :
    Δ₁ = [] ∧ Δ₂ = [] := by
  cases h
  exact ⟨rfl, rfl⟩

private theorem ctxSplit_cons_left_inv {p : Var × ValType S} {Δ Δ₁ Δ₂ : Ctx S Var}
    (h : CtxSplit (p :: Δ) Δ₁ Δ₂) (hmem : p.1 ∈ Δ₁.map Prod.fst) :
    ∃ Δ₁', Δ₁ = p :: Δ₁' ∧ CtxSplit Δ Δ₁' Δ₂ := by
  cases h with
  | left _ _ hsp => exact ⟨_, rfl, hsp⟩
  | right _ hnot hsp =>
    rcases List.mem_map.mp hmem with ⟨q, hq, hqp⟩
    exact False.elim (hnot q ((hsp.mem_iff q).mpr (.inl hq)) hqp)

private theorem ctxSplit_cons_right_inv {p : Var × ValType S} {Δ Δ₁ Δ₂ : Ctx S Var}
    (h : CtxSplit (p :: Δ) Δ₁ Δ₂) (hnotmem : p.1 ∉ Δ₁.map Prod.fst) :
    ∃ Δ₂', Δ₂ = p :: Δ₂' ∧ CtxSplit Δ Δ₁ Δ₂' := by
  cases h with
  | left _ _ _ =>
    exact False.elim (hnotmem (List.mem_map.mpr ⟨p, List.mem_cons_self, rfl⟩))
  | right _ _ hsp => exact ⟨_, rfl, hsp⟩

/-- Canonical symmetric-monoidal isomorphism `⟦Δ⟧ ≅ ⟦Δ₁⟧ ⊗ ⟦Δ₂⟧` associated with a linear
context split `CtxSplit Δ Δ₁ Δ₂`. -/
noncomputable def ctxSplitIso (I : EnumInterpretation S C) :
    ∀ {Δ Δ₁ Δ₂ : Ctx S Var}, CtxSplit Δ Δ₁ Δ₂ →
      (denoteCtx I Δ ≅ denoteCtx I Δ₁ ⊗ denoteCtx I Δ₂)
  | [], Δ₁, Δ₂, h =>
    have hnil := ctxSplit_nil_inv h
    (λ_ (𝟙_ C)).symm ≪≫
      eqToIso (show (𝟙_ C ⊗ 𝟙_ C : C) = denoteCtx I Δ₁ ⊗ denoteCtx I Δ₂ by
        rw [hnil.1, hnil.2])
  | p :: Δ, Δ₁, Δ₂, h => by
    classical
    by_cases hmem : p.1 ∈ Δ₁.map Prod.fst
    · have hinv := ctxSplit_cons_left_inv h hmem
      have hΔ₁ : Δ₁ = p :: Δ₁.tail := by
        rcases hinv with ⟨Δ₁', rfl, _⟩
        rfl
      have hsp' : CtxSplit Δ Δ₁.tail Δ₂ := by
        rcases hinv with ⟨Δ₁', rfl, hsp'⟩
        exact hsp'
      exact
        (Iso.refl (denoteType I p.2) ⊗ᵢ ctxSplitIso I hsp') ≪≫
        (α_ (denoteType I p.2) (denoteCtx I Δ₁.tail) (denoteCtx I Δ₂)).symm ≪≫
        eqToIso (show ((denoteType I p.2 ⊗ denoteCtx I Δ₁.tail) ⊗ denoteCtx I Δ₂ : C) =
          denoteCtx I Δ₁ ⊗ denoteCtx I Δ₂ by rw [hΔ₁]; rfl)
    · have hinv := ctxSplit_cons_right_inv h hmem
      have hΔ₂ : Δ₂ = p :: Δ₂.tail := by
        rcases hinv with ⟨Δ₂', rfl, _⟩
        rfl
      have hsp' : CtxSplit Δ Δ₁ Δ₂.tail := by
        rcases hinv with ⟨Δ₂', rfl, hsp'⟩
        exact hsp'
      exact
        (Iso.refl (denoteType I p.2) ⊗ᵢ ctxSplitIso I hsp') ≪≫
        (α_ (denoteType I p.2) (denoteCtx I Δ₁) (denoteCtx I Δ₂.tail)).symm ≪≫
        (β_ (denoteType I p.2) (denoteCtx I Δ₁) ⊗ᵢ Iso.refl (denoteCtx I Δ₂.tail)) ≪≫
        α_ (denoteCtx I Δ₁) (denoteType I p.2) (denoteCtx I Δ₂.tail) ≪≫
        eqToIso (show (denoteCtx I Δ₁ ⊗ (denoteType I p.2 ⊗ denoteCtx I Δ₂.tail) : C) =
          denoteCtx I Δ₁ ⊗ denoteCtx I Δ₂ by rw [hΔ₂]; rfl)

theorem ctxSplitIso_nil (I : EnumInterpretation S C) :
    ctxSplitIso I (CtxSplit.nil (S := S) (Var := Var)) = (λ_ (𝟙_ C)).symm := by
  have hhom :
      (ctxSplitIso I (CtxSplit.nil (S := S) (Var := Var))).hom = (λ_ (𝟙_ C)).symm.hom := by
    simp [ctxSplitIso]
  exact CategoryTheory.Iso.ext hhom

theorem ctxSplitIso_left (I : EnumInterpretation S C) (p : Var × ValType S)
    {Δ Δ₁ Δ₂ : Ctx S Var} (hnot : ∀ q ∈ Δ, q.1 ≠ p.1) (hsp : CtxSplit Δ Δ₁ Δ₂) :
    ctxSplitIso I (CtxSplit.left p hnot hsp) =
      (Iso.refl (denoteType I p.2) ⊗ᵢ ctxSplitIso I hsp) ≪≫
      (α_ (denoteType I p.2) (denoteCtx I Δ₁) (denoteCtx I Δ₂)).symm := by
  have hhom :
      (ctxSplitIso I (CtxSplit.left p hnot hsp)).hom =
        ((Iso.refl (denoteType I p.2) ⊗ᵢ ctxSplitIso I hsp) ≪≫
          (α_ (denoteType I p.2) (denoteCtx I Δ₁) (denoteCtx I Δ₂)).symm).hom := by
    simp [ctxSplitIso, eqToIso]
  exact CategoryTheory.Iso.ext hhom

theorem ctxSplitIso_right (I : EnumInterpretation S C) (p : Var × ValType S)
    {Δ Δ₁ Δ₂ : Ctx S Var} (hnot : ∀ q ∈ Δ, q.1 ≠ p.1) (hsp : CtxSplit Δ Δ₁ Δ₂) :
    ctxSplitIso I (CtxSplit.right p hnot hsp) =
      (Iso.refl (denoteType I p.2) ⊗ᵢ ctxSplitIso I hsp) ≪≫
      (α_ (denoteType I p.2) (denoteCtx I Δ₁) (denoteCtx I Δ₂)).symm ≪≫
      (β_ (denoteType I p.2) (denoteCtx I Δ₁) ⊗ᵢ Iso.refl (denoteCtx I Δ₂)) ≪≫
      α_ (denoteCtx I Δ₁) (denoteType I p.2) (denoteCtx I Δ₂) := by
  have hnotmem : p.1 ∉ Δ₁.map Prod.fst := by
    intro hm
    rcases List.mem_map.mp hm with ⟨q, hq, hqp⟩
    exact hnot q ((hsp.mem_iff q).mpr (.inl hq)) hqp
  ext
  simp [ctxSplitIso, hnotmem, eqToIso]

private theorem valTyping_const_inv {Δ : Ctx S Var} {α : S.EnumTy} {c : S.Const α}
    {a : ValType S} (h : ValTyping Δ (.const α c) a) : Δ = [] ∧ a = .enum α := by
  cases h
  exact ⟨rfl, rfl⟩

private theorem valTyping_var_inv {Δ : Ctx S Var} {x : Var} {a : ValType S}
    (h : ValTyping Δ (.var x) a) : Δ = [(x, a)] := by
  cases h
  rfl

private theorem valTyping_inl_inv {Δ : Ctx S Var} {v : Val S Var} {a b : ValType S}
    (h : ValTyping Δ (.inl v) (.sum a b)) : ValTyping Δ v a := by
  cases h with | inl hv => exact hv

private theorem valTyping_inr_inv {Δ : Ctx S Var} {v : Val S Var} {a b : ValType S}
    (h : ValTyping Δ (.inr v) (.sum a b)) : ValTyping Δ v b := by
  cases h with | inr hv => exact hv

private theorem valTyping_pair_inv [DecidableEq Var] {Δ : Ctx S Var} {v₁ v₂ : Val S Var}
    {a b : ValType S} (h : ValTyping Δ (.pair v₁ v₂) (.prod a b)) :
    ValTyping (Δ.filter (fun p ↦ decide (p.1 ∈ v₁.freeVars))) v₁ a ∧
    ValTyping (Δ.filter (fun p ↦ decide (p.1 ∉ v₁.freeVars))) v₂ b ∧
    CtxSplit Δ (Δ.filter (fun p ↦ decide (p.1 ∈ v₁.freeVars)))
      (Δ.filter (fun p ↦ decide (p.1 ∉ v₁.freeVars))) := by
  cases h with
  | pair h₁ h₂ hsp =>
    rcases hsp.eq_filter_of_valTyping h₁ with ⟨rfl, rfl⟩
    exact ⟨h₁, h₂, hsp⟩

/-- Denotation `⟦Δ ⊢_v v : a⟧ : ⟦Δ⟧ ⟶ ⟦a⟧` of a well-typed value (Section 3.3). -/
noncomputable def denoteVal (I : EnumInterpretation S C) :
    ∀ {Δ : Ctx S Var} {v : Val S Var} {a : ValType S},
      ValTyping Δ v a → (denoteCtx I Δ ⟶ denoteType I a)
  | Δ, .const α c, a, h =>
    have hinv := valTyping_const_inv h
    eqToHom (congrArg (denoteCtx I) hinv.1) ≫ I.const α c ≫
      eqToHom (congrArg (denoteType I) hinv.2.symm)
  | Δ, .var x, a, h =>
    have hinv := valTyping_var_inv h
    eqToHom (congrArg (denoteCtx I) hinv) ≫ (ρ_ (denoteType I a)).hom
  | _, .inl _, .sum a b, h =>
    denoteVal I (valTyping_inl_inv h) ≫ DisjointnessTensor.inl (denoteType I a) (denoteType I b)
  | _, .inl _, .enum _, h => nomatch h
  | _, .inl _, .prod _ _, h => nomatch h
  | _, .inr _, .sum a b, h =>
    denoteVal I (valTyping_inr_inv h) ≫ DisjointnessTensor.inr (denoteType I a) (denoteType I b)
  | _, .inr _, .enum _, h => nomatch h
  | _, .inr _, .prod _ _, h => nomatch h
  | Δ, .pair v₁ v₂, .prod a b, h => by
    classical
    have hinv := valTyping_pair_inv h
    exact (ctxSplitIso I hinv.2.2).hom ≫
      (denoteVal I hinv.1 ⊗ₘ denoteVal I hinv.2.1)
  | _, .pair _ _, .enum _, h => nomatch h
  | _, .pair _ _, .sum _ _, h => nomatch h

theorem denoteVal_eq_of_eq (I : EnumInterpretation S C) {Δ : Ctx S Var}
    {v₁ v₂ : Val S Var} {a : ValType S} (heq : v₁ = v₂)
    (h₁ : ValTyping Δ v₁ a) (h₂ : ValTyping Δ v₂ a) :
    denoteVal I h₁ = denoteVal I h₂ := by
  subst heq
  show denoteVal I h₁ = denoteVal I h₂
  rfl

@[simp] theorem denoteVal_const (I : EnumInterpretation S C) (α : S.EnumTy) (c : S.Const α) :
    denoteVal I (ValTyping.const (Var := Var) α c) = I.const α c := by
  simp [denoteVal]

@[simp] theorem denoteVal_var (I : EnumInterpretation S C) (x : Var) (a : ValType S) :
    denoteVal I (ValTyping.var (S := S) x a) = (ρ_ (denoteType I a)).hom := by
  simp [denoteVal]

@[simp] theorem denoteVal_inl (I : EnumInterpretation S C) {Δ : Ctx S Var} {v : Val S Var}
    {a b : ValType S} (h : ValTyping Δ v a) :
    denoteVal I (ValTyping.inl (b := b) h) =
      denoteVal I h ≫ DisjointnessTensor.inl (denoteType I a) (denoteType I b) := by
  rfl

@[simp] theorem denoteVal_inr (I : EnumInterpretation S C) {Δ : Ctx S Var} {v : Val S Var}
    {a b : ValType S} (h : ValTyping Δ v b) :
    denoteVal I (ValTyping.inr (a := a) h) =
      denoteVal I h ≫ DisjointnessTensor.inr (denoteType I a) (denoteType I b) := by
  rfl

theorem denoteVal_pair (I : EnumInterpretation S C) {Δ Δ₁ Δ₂ : Ctx S Var}
    {v₁ v₂ : Val S Var} {a b : ValType S}
    (h₁ : ValTyping Δ₁ v₁ a) (h₂ : ValTyping Δ₂ v₂ b) (hsp : CtxSplit Δ Δ₁ Δ₂) :
    denoteVal I (ValTyping.pair h₁ h₂ hsp) =
      (ctxSplitIso I hsp).hom ≫ (denoteVal I h₁ ⊗ₘ denoteVal I h₂) := by
  classical
  rcases hsp.eq_filter_of_valTyping h₁ with ⟨hΔ₁, hΔ₂⟩
  subst hΔ₁ hΔ₂
  rfl

theorem denoteVal_pair_closed (I : EnumInterpretation S C) {v₁ v₂ : Val S Var}
    {a b : ValType S} (h₁ : ValTyping [] v₁ a) (h₂ : ValTyping [] v₂ b) :
    denoteVal I (ValTyping.pair h₁ h₂ .nil) =
      (λ_ (𝟙_ C)).inv ≫ (denoteVal I h₁ ⊗ₘ denoteVal I h₂) := by
  rw [denoteVal_pair I h₁ h₂ .nil, ctxSplitIso_nil]
  rfl

/-- Every well-typed value denotes a total morphism. -/
theorem denoteVal_total (I : EnumInterpretation S C) {Δ : Ctx S Var} {v : Val S Var}
    {a : ValType S} (h : ValTyping Δ v a) : IsTotal (denoteVal I h) := by
  induction h with
  | const α c =>
    rw [denoteVal_const]
    exact I.const_total α c
  | var x a =>
    rw [denoteVal_var]
    exact isTotal_iso_hom (ρ_ (denoteType I a))
  | inl hv ih =>
    rw [denoteVal_inl I hv]
    exact isTotal_comp ih (DisjointnessTensor.inl_total _ _)
  | inr hv ih =>
    rw [denoteVal_inr I hv]
    exact isTotal_comp ih (DisjointnessTensor.inr_total _ _)
  | pair h₁ h₂ hsp ih₁ ih₂ =>
    rw [denoteVal_pair I h₁ h₂ hsp]
    exact isTotal_comp (isTotal_iso_hom (ctxSplitIso I hsp)) (isTotal_tensorHom ih₁ ih₂)

/-! ### Context Permutation Invariance -/

/-- Adjacent transposition isomorphism `⟦p :: q :: Δ⟧ ≅ ⟦q :: p :: Δ⟧`. -/
def swapCtxIso (I : EnumInterpretation S C) (p q : Var × ValType S) (Δ : Ctx S Var) :
    denoteCtx I (p :: q :: Δ) ≅ denoteCtx I (q :: p :: Δ) :=
  (α_ (denoteType I p.2) (denoteType I q.2) (denoteCtx I Δ)).symm ≪≫
    (β_ (denoteType I p.2) (denoteType I q.2) ⊗ᵢ Iso.refl (denoteCtx I Δ)) ≪≫
    α_ (denoteType I q.2) (denoteType I p.2) (denoteCtx I Δ)

private theorem swapCtxIso_comp_swapCtxIso (I : EnumInterpretation S C)
    (p q : Var × ValType S) (Δ : Ctx S Var) :
    (swapCtxIso I p q Δ).hom ≫ (swapCtxIso I q p Δ).hom = 𝟙 (denoteCtx I (p :: q :: Δ)) := by
  unfold swapCtxIso
  simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc ((β_ _ _).hom ⊗ₘ 𝟙 _), tensorHom_comp_tensorHom,
    SymmetricCategory.symmetry, Category.comp_id, id_tensorHom_id, Category.id_comp,
    Iso.inv_hom_id]

private inductive CtxPermIso (I : EnumInterpretation S C) :
    ∀ (Δ₁ Δ₂ : Ctx S Var), (denoteCtx I Δ₁ ≅ denoteCtx I Δ₂) → Prop
  | refl (Δ : Ctx S Var) : CtxPermIso I Δ Δ (Iso.refl (denoteCtx I Δ))
  | trans {Δ₁ Δ₂ Δ₃ : Ctx S Var} {e₁ : denoteCtx I Δ₁ ≅ denoteCtx I Δ₂}
      {e₂ : denoteCtx I Δ₂ ≅ denoteCtx I Δ₃} :
      CtxPermIso I Δ₁ Δ₂ e₁ → CtxPermIso I Δ₂ Δ₃ e₂ → CtxPermIso I Δ₁ Δ₃ (e₁ ≪≫ e₂)
  | swap (p q : Var × ValType S) (Δ : Ctx S Var) :
      CtxPermIso I (p :: q :: Δ) (q :: p :: Δ) (swapCtxIso I p q Δ)
  | cons (p : Var × ValType S) {Δ₁ Δ₂ : Ctx S Var} {e : denoteCtx I Δ₁ ≅ denoteCtx I Δ₂} :
      CtxPermIso I Δ₁ Δ₂ e →
      CtxPermIso I (p :: Δ₁) (p :: Δ₂) (Iso.refl (denoteType I p.2) ⊗ᵢ e)

private theorem CtxPermIso.perm {I : EnumInterpretation S C} {Δ₁ Δ₂ : Ctx S Var}
    {e : denoteCtx I Δ₁ ≅ denoteCtx I Δ₂} (h : CtxPermIso I Δ₁ Δ₂ e) : Δ₁.Perm Δ₂ := by
  induction h with
  | refl _ => exact .refl _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | swap p q Δ => exact List.Perm.swap q p Δ
  | cons p _ ih => exact ih.cons p

private theorem CtxPermIso.exists_of_perm (I : EnumInterpretation S C)
    {Δ₁ Δ₂ : Ctx S Var} (h : Δ₁.Perm Δ₂) : ∃ e, CtxPermIso I Δ₁ Δ₂ e := by
  induction h with
  | nil => exact ⟨Iso.refl _, .refl []⟩
  | cons p _ ih =>
    rcases ih with ⟨e, he⟩
    exact ⟨Iso.refl _ ⊗ᵢ e, .cons p he⟩
  | swap q p Δ => exact ⟨swapCtxIso I p q Δ, .swap p q Δ⟩
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁, he₁⟩
    rcases ih₂ with ⟨e₂, he₂⟩
    exact ⟨e₁ ≪≫ e₂, .trans he₁ he₂⟩

private theorem CtxPermIso.eq_refl_nil_aux {I : EnumInterpretation S C}
    {Δ₁ Δ₂ : Ctx S Var} {e : denoteCtx I Δ₁ ≅ denoteCtx I Δ₂}
    (h : CtxPermIso I Δ₁ Δ₂ e) :
    ∀ (h₁ : Δ₁ = []) (h₂ : Δ₂ = []),
      e.hom = eqToHom (congrArg (denoteCtx I) h₁) ≫ eqToHom (congrArg (denoteCtx I) h₂).symm := by
  induction h with
  | refl _ =>
    intro h₁ _
    subst h₁
    simp
  | @trans Δa Δb Δc e₁ e₂ h₁ _ ih₁ ih₂ =>
    intro ha hc
    subst ha hc
    have hb : Δb = [] := (List.Perm.nil_eq h₁.perm).symm
    subst hb
    simp [ih₁ rfl rfl, ih₂ rfl rfl]
  | swap _ _ _ => intro h₁ _; cases h₁
  | cons _ _ _ => intro h₁ _; cases h₁

private theorem CtxPermIso.eq_refl_nil {I : EnumInterpretation S C}
    {e : denoteCtx I ([] : Ctx S Var) ≅ denoteCtx I []}
    (h : CtxPermIso I [] [] e) : e.hom = 𝟙 (𝟙_ C) := by
  simpa using h.eq_refl_nil_aux rfl rfl

private theorem CtxPermIso.eq_refl_singleton_aux {I : EnumInterpretation S C}
    {Δ₁ Δ₂ : Ctx S Var} {e : denoteCtx I Δ₁ ≅ denoteCtx I Δ₂}
    (h : CtxPermIso I Δ₁ Δ₂ e) :
    ∀ (p : Var × ValType S) (h₁ : Δ₁ = [p]) (h₂ : Δ₂ = [p]),
      e.hom = eqToHom (congrArg (denoteCtx I) h₁) ≫
        eqToHom (congrArg (denoteCtx I) h₂).symm := by
  induction h with
  | refl _ =>
    intro p h₁ _
    subst h₁
    simp
  | @trans Δa Δb Δc e₁ e₂ h₁ _ ih₁ ih₂ =>
    intro p ha hc
    subst ha hc
    have hb : Δb = [p] := (List.Perm.singleton_eq h₁.perm).symm
    subst hb
    simp [ih₁ p rfl rfl, ih₂ p rfl rfl]
  | swap _ _ _ => intro _ h₁ _; cases h₁
  | @cons q Δa Δb e' h' =>
    intro p h₁ h₂
    injection h₁ with hqp ha
    injection h₂ with _ hb
    subst hqp ha hb
    simp [h'.eq_refl_nil]

private theorem CtxPermIso.eq_refl_singleton {I : EnumInterpretation S C}
    {p : Var × ValType S} {e : denoteCtx I [p] ≅ denoteCtx I [p]}
    (h : CtxPermIso I [p] [p] e) : e.hom = 𝟙 (denoteCtx I [p]) := by
  simpa using h.eq_refl_singleton_aux p rfl rfl

private theorem ctxSplit_unique_of_perm {Δ Δ₁ Δ₂ Δ₁' Δ₂' : Ctx S Var}
    (h : CtxSplit Δ Δ₁ Δ₂) (h' : CtxSplit Δ Δ₁' Δ₂')
    (hp₁ : Δ₁.Perm Δ₁') (hp₂ : Δ₂.Perm Δ₂') : Δ₁ = Δ₁' ∧ Δ₂ = Δ₂' := by
  classical
  have hdisj := h.disjoint_fst
  have h1 : Δ.filter (fun q ↦ decide (q.1 ∈ Δ₁.map Prod.fst)) = Δ₁ :=
    h.filter_left (fun x ↦ decide (x ∈ Δ₁.map Prod.fst))
      (fun q hq ↦ decide_eq_true (List.mem_map.mpr ⟨q, hq, rfl⟩))
      (fun q hq ↦ decide_eq_false fun hm ↦ hdisj q.1 hm (List.mem_map.mpr ⟨q, hq, rfl⟩))
  have h1' : Δ.filter (fun q ↦ decide (q.1 ∈ Δ₁.map Prod.fst)) = Δ₁' :=
    h'.filter_left (fun x ↦ decide (x ∈ Δ₁.map Prod.fst))
      (fun q hq ↦ decide_eq_true ((hp₁.map Prod.fst).mem_iff.mpr (List.mem_map.mpr ⟨q, hq, rfl⟩)))
      (fun q hq ↦ decide_eq_false fun hm ↦
        hdisj q.1 hm ((hp₂.map Prod.fst).mem_iff.mpr (List.mem_map.mpr ⟨q, hq, rfl⟩)))
  have h2 : Δ.filter (fun q ↦ decide (q.1 ∈ Δ₂.map Prod.fst)) = Δ₂ :=
    h.filter_right (fun x ↦ decide (x ∈ Δ₂.map Prod.fst))
      (fun q hq ↦ decide_eq_false fun hm ↦ hdisj q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩) hm)
      (fun q hq ↦ decide_eq_true (List.mem_map.mpr ⟨q, hq, rfl⟩))
  have h2' : Δ.filter (fun q ↦ decide (q.1 ∈ Δ₂.map Prod.fst)) = Δ₂' :=
    h'.filter_right (fun x ↦ decide (x ∈ Δ₂.map Prod.fst))
      (fun q hq ↦ decide_eq_false fun hm ↦
        hdisj q.1 ((hp₁.map Prod.fst).mem_iff.mpr (List.mem_map.mpr ⟨q, hq, rfl⟩)) hm)
      (fun q hq ↦ decide_eq_true ((hp₂.map Prod.fst).mem_iff.mpr (List.mem_map.mpr ⟨q, hq, rfl⟩)))
  exact ⟨h1.symm.trans h1', h2.symm.trans h2'⟩

private theorem CtxPermIso.split {I : EnumInterpretation S C} {Δ Δ' : Ctx S Var}
    {e : denoteCtx I Δ ≅ denoteCtx I Δ'} (he : CtxPermIso I Δ Δ' e)
    {Δ₁ Δ₂ Δ₁' Δ₂' : Ctx S Var}
    (hsp : CtxSplit Δ Δ₁ Δ₂) (hsp' : CtxSplit Δ' Δ₁' Δ₂')
    (hp₁ : Δ₁.Perm Δ₁') (hp₂ : Δ₂.Perm Δ₂') :
    ∃ (e₁ : denoteCtx I Δ₁ ≅ denoteCtx I Δ₁') (e₂ : denoteCtx I Δ₂ ≅ denoteCtx I Δ₂'),
      CtxPermIso I Δ₁ Δ₁' e₁ ∧ CtxPermIso I Δ₂ Δ₂' e₂ ∧
      e.hom ≫ (ctxSplitIso I hsp').hom = (ctxSplitIso I hsp).hom ≫ (e₁.hom ⊗ₘ e₂.hom) := by
  induction he generalizing Δ₁ Δ₂ Δ₁' Δ₂' with
  | refl Δ =>
    rcases ctxSplit_unique_of_perm hsp hsp' hp₁ hp₂ with ⟨rfl, rfl⟩
    refine ⟨Iso.refl _, Iso.refl _, .refl _, .refl _, ?_⟩
    simp
  | @trans Δa Δb Δc e₁ e₂ h₁ h₂ ih₁ ih₂ =>
    rcases hsp.of_perm h₁.perm with ⟨Δ₁m, Δ₂m, hp₁m, hp₂m, hspm⟩
    rcases ih₁ hsp hspm hp₁m hp₂m with ⟨e₁l, e₂l, he₁l, he₂l, hcomml⟩
    rcases ih₂ hspm hsp' (hp₁m.symm.trans hp₁) (hp₂m.symm.trans hp₂) with
      ⟨e₁r, e₂r, he₁r, he₂r, hcommr⟩
    refine ⟨e₁l ≪≫ e₁r, e₂l ≪≫ e₂r, .trans he₁l he₁r, .trans he₂l he₂r, ?_⟩
    simp only [Iso.trans_hom, Category.assoc]
    rw [hcommr, ← Category.assoc e₁.hom, hcomml, Category.assoc, tensorHom_comp_tensorHom]
  | cons p he' ih =>
    cases hsp with
    | left _ hnot₁ hsp₀ =>
      cases hsp' with
      | left _ hnot₂ hsp₀' =>
        rcases ih hsp₀ hsp₀' hp₁.cons_inv hp₂ with ⟨e₁, e₂, he₁, he₂, hcomm⟩
        refine ⟨Iso.refl (denoteType I p.2) ⊗ᵢ e₁, e₂, .cons p he₁, he₂, ?_⟩
        rw [ctxSplitIso_left I p hnot₁ hsp₀, ctxSplitIso_left I p hnot₂ hsp₀']
        simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom, Category.assoc]
        rw [← Category.assoc (𝟙 _ ⊗ₘ _), tensorHom_comp_tensorHom, Category.id_comp, hcomm,
          id_tensorHom_comp, Category.assoc, associator_inv_naturality]
      | right _ hnot₂ hsp₀' =>
        exact False.elim (hnot₂ p ((hsp₀'.mem_iff p).mpr (.inl (hp₁.mem_iff.mp List.mem_cons_self)))
          rfl)
    | right _ hnot₁ hsp₀ =>
      cases hsp' with
      | left _ hnot₂ hsp₀' =>
        exact False.elim (hnot₁ p ((hsp₀.mem_iff p).mpr (.inl (hp₁.mem_iff.mpr List.mem_cons_self)))
          rfl)
      | right _ hnot₂ hsp₀' =>
        rcases ih hsp₀ hsp₀' hp₁ hp₂.cons_inv with ⟨e₁, e₂, he₁, he₂, hcomm⟩
        refine ⟨e₁, Iso.refl (denoteType I p.2) ⊗ᵢ e₂, he₁, .cons p he₂, ?_⟩
        rw [ctxSplitIso_right I p hnot₁ hsp₀, ctxSplitIso_right I p hnot₂ hsp₀']
        simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom, Category.assoc]
        rw [← Category.assoc (𝟙 _ ⊗ₘ _), tensorHom_comp_tensorHom, Category.id_comp, hcomm,
          id_tensorHom_comp, Category.assoc]
        congr 1
        rw [associator_inv_naturality_assoc, ← Category.assoc ((𝟙 _ ⊗ₘ e₁.hom) ⊗ₘ e₂.hom),
          tensorHom_comp_tensorHom, Category.comp_id]
        have hbr : (𝟙 (denoteType I p.2) ⊗ₘ e₁.hom) ≫ (β_ (denoteType I p.2) _).hom =
            (β_ (denoteType I p.2) _).hom ≫ (e₁.hom ⊗ₘ 𝟙 (denoteType I p.2)) := by
          simpa only [id_tensorHom, tensorHom_id] using
            braiding_naturality_right (denoteType I p.2) e₁.hom
        rw [hbr, ← Category.id_comp e₂.hom, ← tensorHom_comp_tensorHom, Category.id_comp,
          Category.assoc, associator_naturality]
  | swap p q Δ =>
    have hnd := hsp.nodup_fst
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map,
      not_or, not_exists, not_and] at hnd
    have hpq : p.1 ≠ q.1 := hnd.1.1
    cases hsp with
    | left _ hp_not hsp₁ =>
      cases hsp₁ with
      | left _ hq_not hsp₀ =>
        cases hsp' with
        | left _ hq_not' hsp₁' =>
          cases hsp₁' with
          | left _ hp_not' hsp₀' =>
            have hp₁' := ((List.Perm.swap q p _).symm.trans hp₁).cons_inv.cons_inv
            rcases ctxSplit_unique_of_perm hsp₀ hsp₀' hp₁' hp₂ with ⟨rfl, rfl⟩
            refine ⟨swapCtxIso I p q _, Iso.refl _, .swap p q _, .refl _, ?_⟩
            rw [ctxSplitIso_left I q hq_not' (CtxSplit.left p hp_not' hsp₀'),
              ctxSplitIso_left I p hp_not' hsp₀',
              ctxSplitIso_left I p hp_not (CtxSplit.left q hq_not hsp₀),
              ctxSplitIso_left I q hq_not hsp₀]
            unfold swapCtxIso
            simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom, Category.assoc]
            rw [tensor_pull_comp, tensor_pull_comp]
            have hp' :=
              swap_pull_right (denoteType I p.2) (denoteType I q.2) (ctxSplitIso I hsp₀).hom
            calc (α_ (denoteType I p.2) (denoteType I q.2) (denoteCtx I Δ)).inv ≫
                    ((β_ (denoteType I p.2) (denoteType I q.2)).hom ⊗ₘ 𝟙 (denoteCtx I Δ)) ≫
                    (α_ (denoteType I q.2) (denoteType I p.2) (denoteCtx I Δ)).hom ≫
                    ((𝟙 (denoteType I q.2) ⊗ₘ (𝟙 (denoteType I p.2) ⊗ₘ (ctxSplitIso I hsp₀).hom)) ≫
                    (𝟙 (denoteType I q.2) ⊗ₘ (α_ (denoteType I p.2) _ _).inv)) ≫
                    (α_ (denoteType I q.2) _ _).inv
                = (((α_ (denoteType I p.2) (denoteType I q.2) (denoteCtx I Δ)).inv ≫
                    ((β_ (denoteType I p.2) (denoteType I q.2)).hom ⊗ₘ 𝟙 (denoteCtx I Δ)) ≫
                    (α_ (denoteType I q.2) (denoteType I p.2) (denoteCtx I Δ)).hom) ≫
                    (𝟙 (denoteType I q.2) ⊗ₘ (𝟙 (denoteType I p.2) ⊗ₘ (ctxSplitIso I hsp₀).hom))) ≫
                    (𝟙 (denoteType I q.2) ⊗ₘ (α_ (denoteType I p.2) _ _).inv) ≫
                    (α_ (denoteType I q.2) _ _).inv := by simp only [Category.assoc]
              _ = (𝟙 (denoteType I p.2) ⊗ₘ (𝟙 (denoteType I q.2) ⊗ₘ (ctxSplitIso I hsp₀).hom)) ≫
                    (((α_ (denoteType I p.2) (denoteType I q.2) _).inv ≫
                    ((β_ (denoteType I p.2) (denoteType I q.2)).hom ⊗ₘ 𝟙 _) ≫
                    (α_ (denoteType I q.2) (denoteType I p.2) _).hom) ≫
                    (𝟙 (denoteType I q.2) ⊗ₘ (α_ (denoteType I p.2) _ _).inv) ≫
                    (α_ (denoteType I q.2) _ _).inv) := by rw [hp']; simp only [Category.assoc]
              _ = _ := by
                rw [swap_left_left_coherence]
                simp only [Category.assoc]
          | right _ _ hsp₀' =>
            have hpmem : p.1 ∈ List.map Prod.fst (q :: _) :=
              List.mem_map.mpr ⟨p, hp₁.mem_iff.mp List.mem_cons_self, rfl⟩
            simp only [List.map_cons, List.mem_cons] at hpmem
            rcases hpmem with heq | htail
            · exact False.elim (hpq heq)
            · rcases List.mem_map.mp htail with ⟨r, hr, hrp⟩
              exact False.elim (hp_not r
                (List.mem_cons_of_mem q ((hsp₀'.mem_iff r).mpr (.inl hr))) hrp)
        | right _ _ hsp₁' =>
          have hmem : q ∈ _ := hp₁.mem_iff.mp (List.mem_cons_of_mem p List.mem_cons_self)
          cases hsp₁' with
          | left _ _ hsp₀' =>
            simp only [List.mem_cons] at hmem
            rcases hmem with hqp | htail
            · exact False.elim (hpq (congrArg Prod.fst hqp).symm)
            · exact False.elim (hq_not q ((hsp₀'.mem_iff q).mpr (.inl htail)) rfl)
          | right _ _ hsp₀' =>
            exact False.elim (hq_not q ((hsp₀'.mem_iff q).mpr (.inl hmem)) rfl)
      | right _ hq_not hsp₀ =>
        cases hsp' with
        | left _ _ hsp₁' =>
          have hmem : q ∈ _ := hp₁.mem_iff.mpr List.mem_cons_self
          simp only [List.mem_cons] at hmem
          rcases hmem with hqp | htail
          · exact False.elim (hpq (congrArg Prod.fst hqp).symm)
          · exact False.elim (hq_not q ((hsp₀.mem_iff q).mpr (.inl htail)) rfl)
        | right _ hq_not' hsp₁' =>
          cases hsp₁' with
          | left _ hp_not' hsp₀' =>
            rcases ctxSplit_unique_of_perm hsp₀ hsp₀' hp₁.cons_inv hp₂.cons_inv with ⟨rfl, rfl⟩
            refine ⟨Iso.refl _, Iso.refl _, .refl _, .refl _, ?_⟩
            rw [ctxSplitIso_right I q hq_not' (CtxSplit.left p hp_not' hsp₀'),
              ctxSplitIso_left I p hp_not' hsp₀',
              ctxSplitIso_left I p hp_not (CtxSplit.right q hq_not hsp₀),
              ctxSplitIso_right I q hq_not hsp₀]
            unfold swapCtxIso
            simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom,
              id_tensorHom_id, Category.comp_id]
            rw [tensor_pull_comp, tensor_pull_comp]
            have hp' :=
              swap_pull_right (denoteType I p.2) (denoteType I q.2) (ctxSplitIso I hsp₀).hom
            calc ((α_ _ _ _).inv ≫ ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom) ≫
                    ((𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ (ctxSplitIso I hsp₀).hom)) ≫
                    (𝟙 _ ⊗ₘ (α_ _ _ _).inv)) ≫
                    (α_ _ _ _).inv ≫ ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom
                = (((α_ _ _ _).inv ≫ ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom) ≫
                    (𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ (ctxSplitIso I hsp₀).hom))) ≫
                    (𝟙 _ ⊗ₘ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫
                    ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom := by simp only [Category.assoc]
              _ = (𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ (ctxSplitIso I hsp₀).hom)) ≫
                    (((α_ _ _ _).inv ≫ ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom) ≫
                    (𝟙 _ ⊗ₘ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫
                    ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom) := by
                  rw [hp']; simp only [Category.assoc]
              _ = _ := by
                rw [swap_left_right_coherence]
                simp only [Category.assoc]
          | right _ _ hsp₀' =>
            exact False.elim (hp_not p (List.mem_cons_of_mem q
              ((hsp₀'.mem_iff p).mpr (.inl (hp₁.mem_iff.mp List.mem_cons_self)))) rfl)
    | right _ hp_not hsp₁ =>
      cases hsp₁ with
      | left _ hq_not hsp₀ =>
        cases hsp' with
        | left _ hq_not' hsp₁' =>
          cases hsp₁' with
          | left _ _ hsp₀' =>
            have hmem : p ∈ _ := hp₁.mem_iff.mpr (List.mem_cons_of_mem q List.mem_cons_self)
            simp only [List.mem_cons] at hmem
            rcases hmem with hpq' | htail
            · exact False.elim (hpq (congrArg Prod.fst hpq'))
            · exact False.elim (hp_not p
                (List.mem_cons_of_mem q ((hsp₀.mem_iff p).mpr (.inl htail))) rfl)
          | right _ hp_not' hsp₀' =>
            rcases ctxSplit_unique_of_perm hsp₀ hsp₀' hp₁.cons_inv hp₂.cons_inv with ⟨rfl, rfl⟩
            refine ⟨Iso.refl _, Iso.refl _, .refl _, .refl _, ?_⟩
            rw [ctxSplitIso_left I q hq_not' (CtxSplit.right p hp_not' hsp₀'),
              ctxSplitIso_right I p hp_not' hsp₀',
              ctxSplitIso_right I p hp_not (CtxSplit.left q hq_not hsp₀),
              ctxSplitIso_left I q hq_not hsp₀]
            simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom,
              id_tensorHom_id, Category.comp_id]
            rw [← cancel_epi (swapCtxIso I q p Δ).hom, ← Category.assoc,
              swapCtxIso_comp_swapCtxIso, Category.id_comp]
            unfold swapCtxIso
            simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom]
            rw [tensor_pull_comp, tensor_pull_comp]
            have hp' :=
              swap_pull_right (denoteType I q.2) (denoteType I p.2) (ctxSplitIso I hsp₀).hom
            symm
            calc ((α_ _ _ _).inv ≫ ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom) ≫
                    ((𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ (ctxSplitIso I hsp₀).hom)) ≫
                    (𝟙 _ ⊗ₘ (α_ _ _ _).inv)) ≫
                    (α_ _ _ _).inv ≫ ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom
                = (((α_ _ _ _).inv ≫ ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom) ≫
                    (𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ (ctxSplitIso I hsp₀).hom))) ≫
                    (𝟙 _ ⊗ₘ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫
                    ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom := by simp only [Category.assoc]
              _ = (𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ (ctxSplitIso I hsp₀).hom)) ≫
                    (((α_ _ _ _).inv ≫ ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom) ≫
                    (𝟙 _ ⊗ₘ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫
                    ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom) := by
                  rw [hp']; simp only [Category.assoc]
              _ = _ := by
                rw [swap_left_right_coherence]
                simp only [Category.assoc]
        | right _ _ hsp₁' =>
          have hmem : q ∈ _ := hp₂.mem_iff.mpr List.mem_cons_self
          simp only [List.mem_cons] at hmem
          rcases hmem with hqp | htail
          · exact False.elim (hpq (congrArg Prod.fst hqp).symm)
          · exact False.elim (hq_not q ((hsp₀.mem_iff q).mpr (.inr htail)) rfl)
      | right _ hq_not hsp₀ =>
        cases hsp' with
        | left _ _ hsp₁' =>
          exact False.elim (hq_not q
            ((hsp₀.mem_iff q).mpr (.inl (hp₁.mem_iff.mpr List.mem_cons_self))) rfl)
        | right _ hq_not' hsp₁' =>
          cases hsp₁' with
          | left _ _ hsp₀' =>
            exact False.elim (hp_not p (List.mem_cons_of_mem q
              ((hsp₀.mem_iff p).mpr (.inl (hp₁.mem_iff.mpr List.mem_cons_self)))) rfl)
          | right _ hp_not' hsp₀' =>
            have hp₂' := ((List.Perm.swap q p _).symm.trans hp₂).cons_inv.cons_inv
            rcases ctxSplit_unique_of_perm hsp₀ hsp₀' hp₁ hp₂' with ⟨rfl, rfl⟩
            refine ⟨Iso.refl _, swapCtxIso I p q _, .refl _, .swap p q _, ?_⟩
            rw [ctxSplitIso_right I q hq_not' (CtxSplit.right p hp_not' hsp₀'),
              ctxSplitIso_right I p hp_not' hsp₀',
              ctxSplitIso_right I p hp_not (CtxSplit.right q hq_not hsp₀),
              ctxSplitIso_right I q hq_not hsp₀]
            unfold swapCtxIso
            simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom, Iso.symm_hom]
            rw [tensor_pull_comp, tensor_pull_comp]
            have hp' :=
              swap_pull_right (denoteType I p.2) (denoteType I q.2) (ctxSplitIso I hsp₀).hom
            calc ((α_ _ _ _).inv ≫ ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom) ≫
                    ((𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ (ctxSplitIso I hsp₀).hom)) ≫
                    (𝟙 _ ⊗ₘ ((α_ _ _ _).inv ≫ ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom))) ≫
                    (α_ _ _ _).inv ≫ ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom
                = (((α_ _ _ _).inv ≫ ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom) ≫
                    (𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ (ctxSplitIso I hsp₀).hom))) ≫
                    (𝟙 _ ⊗ₘ ((α_ _ _ _).inv ≫ ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom)) ≫
                    (α_ _ _ _).inv ≫ ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom := by
                  simp only [Category.assoc]
              _ = (𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ (ctxSplitIso I hsp₀).hom)) ≫
                    (((α_ _ _ _).inv ≫ ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom) ≫
                    (𝟙 _ ⊗ₘ ((α_ _ _ _).inv ≫ ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom)) ≫
                    (α_ _ _ _).inv ≫ ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom) := by
                  rw [hp']; simp only [Category.assoc]
              _ = _ := by
                rw [swap_right_right_coherence]
                simp only [Category.assoc]

private theorem CtxPermIso.denoteVal {I : EnumInterpretation S C}
    {Δ₁ Δ₂ : Ctx S Var} {e : denoteCtx I Δ₁ ≅ denoteCtx I Δ₂}
    (he : CtxPermIso I Δ₁ Δ₂ e) {v : Val S Var} {a : ValType S}
    (h₁ : ValTyping Δ₁ v a) (h₂ : ValTyping Δ₂ v a) :
    e.hom ≫ denoteVal I h₂ = denoteVal I h₁ := by
  induction v generalizing Δ₁ Δ₂ a with
  | const α c =>
    rcases valTyping_const_inv h₁ with ⟨rfl, rfl⟩
    rcases valTyping_const_inv h₂ with ⟨rfl, _⟩
    rw [he.eq_refl_nil, Category.id_comp]
  | var x =>
    have h1 := valTyping_var_inv h₁
    have h2 := valTyping_var_inv h₂
    subst h1 h2
    rw [he.eq_refl_singleton, Category.id_comp]
  | inl v ih =>
    cases h₁ with | inl h₁' =>
    cases h₂ with | inl h₂' =>
    rw [denoteVal_inl I h₁', denoteVal_inl I h₂', ← Category.assoc, ih he h₁' h₂']
  | inr v ih =>
    cases h₁ with | inr h₁' =>
    cases h₂ with | inr h₂' =>
    rw [denoteVal_inr I h₁', denoteVal_inr I h₂', ← Category.assoc, ih he h₁' h₂']
  | pair v₁ v₂ ih₁ ih₂ =>
    cases h₁ with | pair h₁l h₁r hsp₁ =>
    cases h₂ with | pair h₂l h₂r hsp₂ =>
    have hp₁ := h₁l.perm_canonCtx.trans h₂l.perm_canonCtx.symm
    have hp₂ := h₁r.perm_canonCtx.trans h₂r.perm_canonCtx.symm
    rcases he.split hsp₁ hsp₂ hp₁ hp₂ with ⟨e₁, e₂, he₁, he₂, hcomm⟩
    rw [denoteVal_pair I h₁l h₁r hsp₁, denoteVal_pair I h₂l h₂r hsp₂,
      ← Category.assoc, hcomm, Category.assoc,
      tensorHom_comp_tensorHom, ih₁ he₁ h₁l h₂l, ih₂ he₂ h₁r h₂r]

/-- Context permutation invariance for value denotations: if `Δ₁.Perm Δ₂`, there is a
canonical isomorphism `e : ⟦Δ₁⟧ ≅ ⟦Δ₂⟧` intertwining `denoteVal` on all well-typed values. -/
theorem denoteVal_perm (I : EnumInterpretation S C) {Δ₁ Δ₂ : Ctx S Var}
    (hperm : Δ₁.Perm Δ₂) :
    ∃ e : denoteCtx I Δ₁ ≅ denoteCtx I Δ₂,
      ∀ (v : Val S Var) (a : ValType S) (h₁ : ValTyping Δ₁ v a) (h₂ : ValTyping Δ₂ v a),
        e.hom ≫ denoteVal I h₂ = denoteVal I h₁ := by
  rcases CtxPermIso.exists_of_perm I hperm with ⟨e, he⟩
  exact ⟨e, fun _ _ h₁ h₂ ↦ he.denoteVal h₁ h₂⟩

/-! ### Section 3.3–3.4: Orthogonality, Clause Compatibility, and Iso Semantics -/

/-- Orthogonality lemma (`lem:ortho`, `main.tex:1151-1153`): orthogonal well-typed values of
the same type have disjoint codomains (`res (⟦v₁⟧°) ≫ res (⟦v₂⟧°) = 0`). -/
theorem denoteVal_ortho (I : EnumInterpretation S C)
    {Δ₁ Δ₂ : Ctx S Var} {v₁ v₂ : Val S Var} {a : ValType S}
    (h₁ : ValTyping Δ₁ v₁ a) (h₂ : ValTyping Δ₂ v₂ a) (horth : ValOrth v₁ v₂) :
    DisjointHom (pinv (denoteVal I h₁)) (pinv (denoteVal I h₂)) := by
  induction horth generalizing Δ₁ Δ₂ a with
  | @const α c d hne =>
    rcases valTyping_const_inv h₁ with ⟨rfl, rfl⟩
    rcases valTyping_const_inv h₂ with ⟨rfl, _⟩
    rw [denoteVal_const, denoteVal_const]
    exact I.const_disjoint α hne
  | inl_inr _ _ =>
    cases h₁ with | inl h₁' =>
    cases h₂ with | inr h₂' =>
    rw [denoteVal_inl I h₁', denoteVal_inr I h₂', pinv_comp_eq, pinv_comp_eq]
    exact disjointHom_comp_right (pinv (denoteVal I h₁')) (pinv (denoteVal I h₂'))
      ((disjointHom_iff _ _).mpr (DisjointnessTensor.inl_inr_disjoint _ _))
  | inr_inl _ _ =>
    cases h₁ with | inr h₁' =>
    cases h₂ with | inl h₂' =>
    rw [denoteVal_inr I h₁', denoteVal_inl I h₂', pinv_comp_eq, pinv_comp_eq]
    exact disjointHom_symm (disjointHom_comp_right (pinv (denoteVal I h₂'))
      (pinv (denoteVal I h₁'))
      ((disjointHom_iff _ _).mpr (DisjointnessTensor.inl_inr_disjoint _ _)))
  | inl _ ih =>
    cases h₁ with | inl h₁' =>
    cases h₂ with | inl h₂' =>
    rw [denoteVal_inl I h₁', denoteVal_inl I h₂', pinv_comp_eq, pinv_comp_eq]
    exact disjointHom_comp_left (pinv (DisjointnessTensor.inl _ _)) (ih h₁' h₂')
  | inr _ ih =>
    cases h₁ with | inr h₁' =>
    cases h₂ with | inr h₂' =>
    rw [denoteVal_inr I h₁', denoteVal_inr I h₂', pinv_comp_eq, pinv_comp_eq]
    exact disjointHom_comp_left (pinv (DisjointnessTensor.inr _ _)) (ih h₁' h₂')
  | pair_right _ _ _ ih =>
    cases h₁ with | pair h₁l h₁r hsp₁ =>
    cases h₂ with | pair h₂l h₂r hsp₂ =>
    rw [denoteVal_pair I h₁l h₁r hsp₁, denoteVal_pair I h₂l h₂r hsp₂,
      pinv_comp_eq, pinv_comp_eq, pinv_iso_hom, pinv_iso_hom, disjointHom_iff,
      res_comp_iso_inv, res_comp_iso_inv,
      ← tensorHom_pinv, ← tensorHom_pinv, tensorHom_res, tensorHom_res,
      tensorHom_comp_tensorHom, (disjointHom_iff _ _).mp (ih h₁r h₂r), tensorHom_zero_right]
  | pair_left _ _ _ ih =>
    cases h₁ with | pair h₁l h₁r hsp₁ =>
    cases h₂ with | pair h₂l h₂r hsp₂ =>
    rw [denoteVal_pair I h₁l h₁r hsp₁, denoteVal_pair I h₂l h₂r hsp₂,
      pinv_comp_eq, pinv_comp_eq, pinv_iso_hom, pinv_iso_hom, disjointHom_iff,
      res_comp_iso_inv, res_comp_iso_inv,
      ← tensorHom_pinv, ← tensorHom_pinv, tensorHom_res, tensorHom_res,
      tensorHom_comp_tensorHom, (disjointHom_iff _ _).mp (ih h₁l h₂l), tensorHom_zero_left]

/-- Denotation of a single pattern-matching clause `v ↔ v'` in a shared typing context `Δ`:
`⟦v'⟧ ∘ ⟦v⟧°` (diagrammatic order `pinv (denoteVal I hv) ≫ denoteVal I hv'`). -/
noncomputable def denoteClause (I : EnumInterpretation S C) {Δ : Ctx S Var}
    {v v' : Val S Var} {a b : ValType S}
    (hv : ValTyping Δ v a) (hv' : ValTyping Δ v' b) :
    denoteType I a ⟶ denoteType I b :=
  pinv (denoteVal I hv) ≫ denoteVal I hv'

theorem denoteClause_eq (I : EnumInterpretation S C) {Δ : Ctx S Var}
    {v v' : Val S Var} {a b : ValType S}
    (hv : ValTyping Δ v a) (hv' : ValTyping Δ v' b) :
    denoteClause I hv hv' = pinv (denoteVal I hv) ≫ denoteVal I hv' := by rfl

/-- Clause denotation is independent of the context ordering `Δ` (`Δ₁` vs `Δ₂`). -/
theorem denoteClause_eq_any_ctx (I : EnumInterpretation S C)
    {Δ₁ Δ₂ : Ctx S Var} {v v' : Val S Var} {a b : ValType S}
    (hv₁ : ValTyping Δ₁ v a) (hv₁' : ValTyping Δ₁ v' b)
    (hv₂ : ValTyping Δ₂ v a) (hv₂' : ValTyping Δ₂ v' b) :
    denoteClause I hv₁ hv₁' = denoteClause I hv₂ hv₂' := by
  have hperm : Δ₁.Perm Δ₂ := hv₁.perm_canonCtx.trans hv₂.perm_canonCtx.symm
  rcases denoteVal_perm I hperm with ⟨e, he⟩
  unfold denoteClause
  rw [← he v a hv₁ hv₂, ← he v' b hv₁' hv₂', pinv_comp_eq, pinv_iso_hom, Category.assoc,
    Iso.inv_hom_id_assoc]

/-- Clause compatibility (`lem:compcompa`, `main.tex:1235-1239`): if `v₁ ⊥ v₂` and `v₁' ⊥ v₂'`,
then `⟦v₁'⟧ ∘ ⟦v₁⟧° ≍ ⟦v₂'⟧ ∘ ⟦v₂⟧°`. -/
theorem denoteClause_invCompat (I : EnumInterpretation S C)
    {Δ₁ Δ₂ : Ctx S Var} {v₁ v₁' v₂ v₂' : Val S Var} {a b : ValType S}
    (hv₁ : ValTyping Δ₁ v₁ a) (hv₁' : ValTyping Δ₁ v₁' b)
    (hv₂ : ValTyping Δ₂ v₂ a) (hv₂' : ValTyping Δ₂ v₂' b)
    (horth : ValOrth v₁ v₂) (horth' : ValOrth v₁' v₂') :
    InvCompat (denoteClause I hv₁ hv₁') (denoteClause I hv₂ hv₂') := by
  rw [invCompat_iff]
  unfold denoteClause
  refine ⟨?_, ?_⟩
  · exact resCompat_of_disjointHom
      (disjointHom_comp_right (denoteVal I hv₁') (denoteVal I hv₂')
        (denoteVal_ortho I hv₁ hv₂ horth))
  · rw [pinv_comp_eq, pinv_comp_eq, pinv_pinv, pinv_pinv]
    exact resCompat_of_disjointHom
      (disjointHom_comp_right (denoteVal I hv₁) (denoteVal I hv₂)
        (denoteVal_ortho I hv₁' hv₂' horth'))

/-- The set of clause denotations `{ ⟦vᵢ'⟧ ∘ ⟦vᵢ⟧° | (vᵢ, vᵢ') ∈ ω.clauses }` of a
well-typed iso `ω : a ↔ b`. -/
def isoClauseSet (I : EnumInterpretation S C) {ω : Iso S Var} {a b : ValType S}
    (_hω : IsoTyping ω a b) : Set (denoteType I a ⟶ denoteType I b) :=
  { f | ∃ (c : Val S Var × Val S Var) (_hc : c ∈ ω.clauses)
      (Δ : Ctx S Var) (hv : ValTyping Δ c.1 a) (hv' : ValTyping Δ c.2 b),
      f = denoteClause I hv hv' }

theorem mem_isoClauseSet_iff (I : EnumInterpretation S C) {ω : Iso S Var} {a b : ValType S}
    (hω : IsoTyping ω a b) (f : denoteType I a ⟶ denoteType I b) :
    f ∈ isoClauseSet I hω ↔
      ∃ (c : Val S Var × Val S Var) (_hc : c ∈ ω.clauses)
        (Δ : Ctx S Var) (hv : ValTyping Δ c.1 a) (hv' : ValTyping Δ c.2 b),
        f = denoteClause I hv hv' := by rfl

/-- Clause denotations of a well-typed iso form an inverse-compatible set. -/
theorem isoClauseSet_invCompat (I : EnumInterpretation S C) {ω : Iso S Var} {a b : ValType S}
    (hω : IsoTyping ω a b) : SetInvCompat (isoClauseSet I hω) := by
  rw [setInvCompat_iff]
  have hω' := isoTyping_iff.mp hω
  rintro f ⟨c₁, hc₁, Δ₁, hv₁, hv₁', rfl⟩ g ⟨c₂, hc₂, Δ₂, hv₂, hv₂', rfl⟩
  rcases List.getElem_of_mem hc₁ with ⟨i, hi, heq₁⟩
  rcases List.getElem_of_mem hc₂ with ⟨j, hj, heqj⟩
  by_cases hij : i = j
  · subst hij
    have hc : c₁ = c₂ := heq₁.symm.trans heqj
    subst hc
    rw [denoteClause_eq_any_ctx I hv₁ hv₁' hv₂ hv₂']
    exact invCompat_refl _
  · have horth := hω'.2 i j hi hj hij
    rw [heq₁, heqj] at horth
    exact denoteClause_invCompat I hv₁ hv₁' hv₂ hv₂' horth.1 horth.2

/-- Denotation `⟦⊢_ω ω : a ↔ b⟧ = ⋁ᵢ ⟦vᵢ'⟧ ∘ ⟦vᵢ⟧°` of a well-typed iso
(`def:deniso`, `eq:defisoden`, `main.tex:1249-1261`). -/
noncomputable def denoteIso (I : EnumInterpretation S C) {ω : Iso S Var} {a b : ValType S}
    (hω : IsoTyping ω a b) : denoteType I a ⟶ denoteType I b :=
  sJoin (isoClauseSet I hω) (isoClauseSet_invCompat I hω)

theorem denoteIso_eq_sJoin (I : EnumInterpretation S C) {ω : Iso S Var} {a b : ValType S}
    (hω : IsoTyping ω a b) :
    denoteIso I hω = sJoin (isoClauseSet I hω) (isoClauseSet_invCompat I hω) := by rfl

/-- For a two-clause iso `{ | v₁ ↔ v₁' | v₂ ↔ v₂' }`, `denoteIso` is the binary join of its
two clause denotations (matching `ex:pattern`). -/
theorem denoteIso_two_clauses (I : EnumInterpretation S C)
    {Δ₁ Δ₂ : Ctx S Var} {v₁ v₁' v₂ v₂' : Val S Var} {a b : ValType S}
    (hv₁ : ValTyping Δ₁ v₁ a) (hv₁' : ValTyping Δ₁ v₁' b)
    (hv₂ : ValTyping Δ₂ v₂ a) (hv₂' : ValTyping Δ₂ v₂' b)
    (hω : IsoTyping ⟨[(v₁, v₁'), (v₂, v₂')]⟩ a b)
    (hcompat : InvCompat (denoteClause I hv₁ hv₁') (denoteClause I hv₂ hv₂')) :
    denoteIso I hω = binJoin (denoteClause I hv₁ hv₁') (denoteClause I hv₂ hv₂') hcompat := by
  unfold denoteIso
  refine sJoin_eq_of_isLUB (isoClauseSet_invCompat I hω) ?_ ?_
  · rintro f ⟨c, hc, Δ, hvc, hvc', rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rw [denoteClause_eq_any_ctx I hvc hvc' hv₁ hv₁']
      exact le_binJoin_left hcompat
    · rw [denoteClause_eq_any_ctx I hvc hvc' hv₂ hv₂']
      exact le_binJoin_right hcompat
  · intro t ht
    refine binJoin_le hcompat
      (ht _ ⟨(v₁, v₁'), List.mem_cons_self, Δ₁, hv₁, hv₁', rfl⟩)
      (ht _ ⟨(v₂, v₂'), List.mem_cons_of_mem _ List.mem_cons_self, Δ₂, hv₂, hv₂', rfl⟩)

/-- Syntactic inversion `ω⁻¹` denotes partial inversion (`⟦ω⁻¹⟧ = ⟦ω⟧°`). -/
theorem denoteIso_inv (I : EnumInterpretation S C) {ω : Iso S Var} {a b : ValType S}
    (hω : IsoTyping ω a b) :
    denoteIso I (iso_inv_typing hω) = pinv (denoteIso I hω) := by
  unfold denoteIso
  rw [pinv_sJoin]
  refine sJoin_congr _ _ ?_
  ext g
  simp only [isoClauseSet, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨⟨v', v⟩, hc, Δ, hv', hv, rfl⟩
    simp only [Iso.inv_clauses, List.mem_map] at hc
    rcases hc with ⟨⟨u, u'⟩, hu, hswap⟩
    rcases Prod.mk.inj hswap with ⟨rfl, rfl⟩
    refine ⟨denoteClause I hv hv', ⟨(u, u'), hu, Δ, hv, hv', rfl⟩, ?_⟩
    unfold denoteClause
    rw [pinv_comp_eq, pinv_pinv]
  · rintro ⟨_, ⟨⟨v, v'⟩, hc, Δ, hv, hv', rfl⟩, rfl⟩
    refine ⟨(v', v), ?_, Δ, hv', hv, ?_⟩
    · simp only [Iso.inv_clauses, List.mem_map]
      exact ⟨(v, v'), hc, rfl⟩
    · unfold denoteClause
      rw [pinv_comp_eq, pinv_pinv]

theorem termTyping_val_inv {v : Val S Var} {a : ValType S}
    (h : TermTyping (.val v) a) : ValTyping [] v a := by
  cases h with | val hv => exact hv

theorem termTyping_app_inv {ω : Iso S Var} {t : Term S Var} {b : ValType S}
    (h : TermTyping (.app ω t) b) : ∃ a, TermTyping t a ∧ IsoTyping ω a b := by
  cases h with | app ht hω => exact ⟨_, ht, hω⟩

/-- Denotation `⟦⊢_v t : a⟧ : 1 ⟶ ⟦a⟧` of a closed well-typed term
(`def:deniso`, `main.tex:1262-1266`). -/
noncomputable def denoteTerm (I : EnumInterpretation S C) :
    ∀ {t : Term S Var} {a : ValType S}, TermTyping t a → (𝟙_ C ⟶ denoteType I a)
  | .val _, _, h => denoteVal I (termTyping_val_inv h)
  | .app _ _, _, h =>
    have hex := termTyping_app_inv h
    denoteTerm I hex.choose_spec.1 ≫ denoteIso I hex.choose_spec.2

@[simp] theorem denoteTerm_val (I : EnumInterpretation S C) {v : Val S Var} {a : ValType S}
    (hv : ValTyping [] v a) :
    denoteTerm I (TermTyping.val hv) = denoteVal I hv := by rfl

theorem denoteTerm_app_choose (I : EnumInterpretation S C) {ω : Iso S Var} {t : Term S Var}
    {b : ValType S} (h : TermTyping (.app ω t) b) :
    denoteTerm I h =
      denoteTerm I (termTyping_app_inv h).choose_spec.1 ≫
      denoteIso I (termTyping_app_inv h).choose_spec.2 := by rfl

end Semantics

end Papers.arxiv_2109_05837

end
