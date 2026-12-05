module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew M. Pitts, S. C. Steenkamp,
   "Constructing Initial Algebras Using Inflationary Iteration", arXiv:2105.03252,
   https://arxiv.org/abs/2105.03252, DOI: https://doi.org/10.4204/EPTCS.372.7. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Papers.arxiv_2105_03252.Size

/-!
# Adámek's Classical Ordinal Iteration

This module formalizes Section 1 of Andrew M. Pitts and S. C. Steenkamp,
*"Constructing Initial Algebras Using Inflationary Iteration"* (`arXiv:2105.03252`):

- Adámek's classical transfinite iteration `(F^α 0)_{α ∈ Ord}` with links
  `i_α : F^α 0 ⟶ F(F^α 0)` (`ordinalIter`, `ordinalLink`), constructed uniformly by
  transfinite recursion on prefixes `OrdinalPrefix F α`;
- Theorem 1.1 (first part): if `i_α` is an isomorphism for some ordinal `α`, then
  `(F^α 0, i_α⁻¹)` is an initial `F`-algebra (`adamek_initialAlgebra_of_isIso`);
- Theorem 1.1 (second part): if `F` preserves colimits of shape `α` for a limit ordinal `α`,
  then `i_α` is an isomorphism and `(F^α 0, i_α⁻¹)` is an initial `F`-algebra
  (`adamek_initialAlgebra_of_preservesColimit`).

## Main declarations

- `OrdinalPrefix`, `ordinalPrefix`, `ordinalIter`, `ordinalLink`, `ordinalHom`, `ordinalDiagram`:
  Adámek's transfinite chain and connecting links.
- `ordinalIter_zero`, `ordinalIter_add_one`, `ordinalIter_limit`: defining equations for the
  objects `F^α 0` at zero, successor, and limit ordinals.
- `ordinalLink_zero`, `ordinalLink_add_one`, `ι_ordinalLink_limit`: defining equations for the
  connecting links `i_α : F^α 0 ⟶ F(F^α 0)` at zero, successor, and limit ordinals.
- `adamek_initialAlgebra_of_isIso`, `adamek_initialAlgebra_of_preservesColimit`: Adámek's
  initial-algebra theorems.

## Source correspondence

- `content.tex`:
  - ``: `ordinalIter`, `ordinalIter_zero`, `ordinalIter_add_one`,
    `ordinalIter_limit`.
  - ``: `ordinalLink`, `ordinalLink_zero`, `ordinalLink_add_one`,
    `ι_ordinalLink_limit`.
  - Theorem 1.1: `adamek_initialAlgebra_of_isIso`, `adamek_initialAlgebra_of_preservesColimit`.

## Formalization Notes

None.
-/

public section

universe u v w

namespace Papers.arxiv_2105_03252

open CategoryTheory CategoryTheory.Limits

section OrdinalIteration

variable {C : Type v} [Category.{w} C]

/-- Canonical equivalence between `SizeCat { β : Ordinal.{u} // β < α }` and the `Type u`-small
thin category `SizeCat α.ToType`. -/
noncomputable def ordinalIioSizeCatEquiv (α : Ordinal.{u}) :
    SizeCat { β : Ordinal.{u} // β < α } ≌ SizeCat α.ToType where
  functor :=
    { obj b := SizeCat.of (Ordinal.ToType.mk b.toVal)
      map {_ _} f :=
        ⟨⟨match f.down.down with
          | Or.inl h => Or.inl (congrArg Ordinal.ToType.mk h)
          | Or.inr h => Or.inr (Ordinal.ToType.mk.strictMono h)⟩⟩
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  inverse :=
    { obj b := SizeCat.of b.toVal.toOrd
      map {_ _} f :=
        ⟨⟨match f.down.down with
          | Or.inl h => Or.inl (congrArg Ordinal.ToType.toOrd h)
          | Or.inr h => Or.inr (Ordinal.ToType.mk.symm.strictMono h)⟩⟩
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }
  unitIso := NatIso.ofComponents
    (fun b ↦ eqToIso (congrArg SizeCat.of (Ordinal.ToType.mk.symm_apply_apply b.toVal).symm))
    (fun _ ↦ Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents
    (fun b ↦ eqToIso (congrArg SizeCat.of (Ordinal.ToType.mk.apply_symm_apply b.toVal)))
    (fun _ ↦ Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- Every category with `Type u`-small colimits has colimits of shape
`SizeCat { β : Ordinal.{u} // β < α }`, via the equivalence `ordinalIioSizeCatEquiv α`. -/
instance instHasColimitsOfShapeOrdinalIio [HasColimitsOfSize.{u, u} C] (α : Ordinal.{u}) :
    HasColimitsOfShape (SizeCat { β : Ordinal.{u} // β < α }) C :=
  hasColimitsOfShape_of_equivalence (ordinalIioSizeCatEquiv α).symm

local instance instHasInitialOfSmallColimits [HasColimitsOfSize.{u, u} C] : HasInitial C :=
  have := hasColimitsOfSizeShrink.{0, 0, u, u} C
  inferInstance

/-- Prefix diagram on `{ β : Ordinal // β < o }` extracted from an ordinal chain. -/
@[expose] def ordinalPrefixDiagram (o : Ordinal.{u}) (obj : ∀ β < o, C)
    (hom : ∀ {γ β : Ordinal.{u}} (hγβ : γ ≤ β) (hβα : β < o),
      obj γ (hγβ.trans_lt hβα) ⟶ obj β hβα)
    (hom_trans : ∀ {δ γ β : Ordinal.{u}} (h1 : δ ≤ γ) (h2 : γ ≤ β) (h3 : β < o),
      hom h1 (h2.trans_lt h3) ≫ hom h2 h3 = hom (h1.trans h2) h3) :
    SemiDiagram { β : Ordinal.{u} // β < o } C where
  obj b := obj b.1 b.2
  map {_ b} hcb := hom (le_of_lt hcb) b.2
  map_comp {_ _ b} hdc hcb _ := hom_trans (le_of_lt hdc) (le_of_lt hcb) b.2

private lemma ordinalPrefixDiagram_toFunctor_ext {o : Ordinal.{u}}
    {D₁ D₂ : SemiDiagram { β : Ordinal.{u} // β < o } C}
    (hobj : ∀ b : { β : Ordinal.{u} // β < o }, D₁.obj b = D₂.obj b)
    (hmap : ∀ {c b : { β : Ordinal.{u} // β < o }} (hcb : c.1 < b.1),
      D₁.map hcb = eqToHom (hobj c) ≫ D₂.map hcb ≫ eqToHom (hobj b).symm) :
    D₁.toFunctor = D₂.toFunctor := by
  refine CategoryTheory.Functor.ext
    (h_obj := fun x ↦ (D₁.toFunctor_obj x.toVal).trans
      ((hobj x.toVal).trans (D₂.toFunctor_obj x.toVal).symm))
    (h_map := fun x y f ↦ ?_)
  classical
  obtain ⟨⟨x, hx⟩⟩ := x; obtain ⟨⟨y, hy⟩⟩ := y
  by_cases hxy : x = y
  · subst hxy; have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      eqToHom_trans, eqToHom_refl]
  · have hxy' : x < y := lt_of_le_of_ne (by
      rcases f.down.down with h | h
      · exact le_of_eq (congrArg Subtype.val h)
      · exact le_of_lt h) hxy
    have hlt : (⟨x, hx⟩ : { β : Ordinal.{u} // β < o }) < ⟨y, hy⟩ := hxy'
    have hf : f = SizeCat.homOfLt hlt := Subsingleton.elim _ _
    subst hf
    exact (D₁.toFunctor_map_homOfLt hlt).trans
      (by rw [D₂.toFunctor_map_homOfLt]; exact hmap hlt)

private lemma ordinalPrefixDiagram_cocone_naturality {o : Ordinal.{u}}
    (D : SemiDiagram { β : Ordinal.{u} // β < o } C) (X : C)
    (app : ∀ b : { β : Ordinal.{u} // β < o }, D.obj b ⟶ X)
    (nat : ∀ {c b : { β : Ordinal.{u} // β < o }} (hcb : c.1 < b.1),
      D.map hcb ≫ app b = app c)
    {x y : SizeCat { β : Ordinal.{u} // β < o }} (f : x ⟶ y) :
    D.toFunctor.map f ≫ app y.toVal = app x.toVal ≫ ((Functor.const _).obj X).map f := by
  classical
  obtain ⟨⟨x, hx⟩⟩ := x; obtain ⟨⟨y, hy⟩⟩ := y
  by_cases hxy : x = y
  · subst hxy; have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
  · have hxy' : x < y := lt_of_le_of_ne (by
      rcases f.down.down with h | h
      · exact le_of_eq (congrArg Subtype.val h)
      · exact le_of_lt h) hxy
    have hlt : (⟨x, hx⟩ : { β : Ordinal.{u} // β < o }) < ⟨y, hy⟩ := hxy'
    have hf : f = SizeCat.homOfLt hlt := Subsingleton.elim _ _
    subst hf; simp [nat hlt]

/-- Inductive prefix of Adámek's ordinal iteration up to ordinal `α`. -/
structure OrdinalPrefix (F : C ⥤ C) [HasColimitsOfSize.{u, u} C]
    (α : Ordinal.{u}) where
  /-- Objects `F^β 0` for `β ≤ α`. -/
  obj : ∀ (β : Ordinal.{u}), β ≤ α → C
  /-- Connecting links `i_β : F^β 0 ⟶ F(F^β 0)` for `β ≤ α`. -/
  link : ∀ (β : Ordinal.{u}) (h : β ≤ α), obj β h ⟶ F.obj (obj β h)
  /-- Transition morphisms `F^γ 0 ⟶ F^β 0` for `γ ≤ β ≤ α`. -/
  hom : ∀ {γ β : Ordinal.{u}} (hγβ : γ ≤ β) (hβα : β ≤ α), obj γ (hγβ.trans hβα) ⟶ obj β hβα
  /-- Identity transition morphism. -/
  hom_refl : ∀ (β : Ordinal.{u}) (h : β ≤ α), hom le_rfl h = 𝟙 _
  /-- Composition of transition morphisms. -/
  hom_trans : ∀ {δ γ β : Ordinal.{u}} (h1 : δ ≤ γ) (h2 : γ ≤ β) (h3 : β ≤ α),
    hom h1 (h2.trans h3) ≫ hom h2 h3 = hom (h1.trans h2) h3
  /-- Naturality of connecting links along transition morphisms. -/
  hom_link : ∀ {γ β : Ordinal.{u}} (hγβ : γ ≤ β) (hβα : β ≤ α),
    hom hγβ hβα ≫ link β hβα = link γ (hγβ.trans hβα) ≫ F.map (hom hγβ hβα)
  /-- Base value at `0`. -/
  obj_zero : obj 0 (zero_le : 0 ≤ α) = ⊥_ C
  /-- Successor value at `β + 1`. -/
  obj_add_one : ∀ (β : Ordinal.{u}) (h : β + 1 ≤ α),
    obj (β + 1) h = F.obj (obj β ((Order.lt_add_one_iff.mpr le_rfl).le.trans h))
  /-- Successor link factorization. -/
  succ_hom_link : ∀ {γ β : Ordinal.{u}} (hγβ : γ < β) (hβα : β ≤ α),
    hom (Order.add_one_le_of_lt hγβ) hβα ≫ link β hβα =
      eqToHom (obj_add_one γ ((Order.add_one_le_of_lt hγβ).trans hβα)) ≫
        F.map (hom (le_of_lt hγβ) hβα)
  /-- Limit value at a limit ordinal `o`. -/
  obj_limit : ∀ (o : Ordinal.{u}), Order.IsSuccLimit o → (hoα : o ≤ α) →
    obj o hoα = colimit (ordinalPrefixDiagram o
      (fun β hβo ↦ obj β (le_of_lt (hβo.trans_le hoα)))
      (fun {_ β} h1 (h3 : β < o) ↦ hom h1 (le_of_lt (h3.trans_le hoα)))
      (fun {_ _ β} h1 h2 (h3 : β < o) ↦ hom_trans h1 h2 (le_of_lt (h3.trans_le hoα)))).toFunctor
  /-- Link at `0`. -/
  link_zero : link 0 (zero_le : 0 ≤ α) =
    eqToHom obj_zero ≫ initial.to (F.obj (⊥_ C)) ≫ eqToHom (congrArg F.obj obj_zero).symm
  /-- Link at `β + 1`. -/
  link_add_one : ∀ (β : Ordinal.{u}) (h : β + 1 ≤ α),
    link (β + 1) h =
      eqToHom (obj_add_one β h) ≫
        F.map (link β ((Order.lt_add_one_iff.mpr le_rfl).le.trans h)) ≫
        eqToHom (congrArg F.obj (obj_add_one β h)).symm
  /-- Transition morphism `F^β 0 ⟶ F^{β + 1} 0`. -/
  hom_add_one : ∀ (β : Ordinal.{u}) (h : β + 1 ≤ α),
    hom (Order.lt_add_one_iff.mpr le_rfl).le h =
      link β ((Order.lt_add_one_iff.mpr le_rfl).le.trans h) ≫ eqToHom (obj_add_one β h).symm
  /-- Transition morphism into a limit stage `o`. -/
  hom_limit_iota : ∀ (o : Ordinal.{u}) (ho : Order.IsSuccLimit o) (hoα : o ≤ α)
    (β : Ordinal.{u}) (hβo : β < o),
    hom (le_of_lt hβo) hoα =
      colimit.ι (ordinalPrefixDiagram o
        (fun δ hδo ↦ obj δ (le_of_lt (hδo.trans_le hoα)))
        (fun {_ δ} h1 (h3 : δ < o) ↦ hom h1 (le_of_lt (h3.trans_le hoα)))
        (fun {_ _ δ} h1 h2 (h3 : δ < o) ↦ hom_trans h1 h2 (le_of_lt (h3.trans_le hoα)))).toFunctor
        (SizeCat.of ⟨β, hβo⟩) ≫ eqToHom (obj_limit o ho hoα).symm

private lemma colimit_ι_congr {J : Type*} [Category* J]
    {D₁ D₂ : J ⥤ C} [HasColimit D₁] [HasColimit D₂] (hD : D₁ = D₂) (j : J)
    {b : C} (hb₁ : colimit D₁ = b) (hb₂ : colimit D₂ = b) :
    colimit.ι D₁ j ≫ eqToHom hb₁ =
    eqToHom (congrArg (fun D : J ⥤ C ↦ D.obj j) hD) ≫ colimit.ι D₂ j ≫ eqToHom hb₂ := by
  subst hD; simp

private lemma ordinalPrefix_agree {F : C ⥤ C}
    [HasColimitsOfSize.{u, u} C] {α₁ α₂ : Ordinal.{u}}
    (p₁ : OrdinalPrefix F α₁) (p₂ : OrdinalPrefix F α₂) :
    ∀ {β : Ordinal.{u}} (h1 : β ≤ α₁) (h2 : β ≤ α₂),
      ∃ (hobj : p₁.obj β h1 = p₂.obj β h2),
        (p₁.link β h1 =
          eqToHom hobj ≫ p₂.link β h2 ≫ eqToHom (congrArg F.obj hobj).symm) ∧
        ∀ {γ : Ordinal.{u}} (hγβ : γ ≤ β)
          (hobjγ : p₁.obj γ (hγβ.trans h1) = p₂.obj γ (hγβ.trans h2)),
          p₁.hom hγβ h1 = eqToHom hobjγ ≫ p₂.hom hγβ h2 ≫ eqToHom hobj.symm := by
  intro β
  induction β using Ordinal.limitRecOn with
  | zero =>
    intro h1 h2
    refine ⟨p₁.obj_zero.trans p₂.obj_zero.symm, ?_, ?_⟩
    · rw [p₁.link_zero, p₂.link_zero]; simp
    · intro γ hγ0 _; obtain rfl : γ = 0 := nonpos_iff_eq_zero.mp hγ0
      rw [p₁.hom_refl, p₂.hom_refl]; simp
  | add_one δ ih =>
    intro h1 h2
    have hδ : δ ≤ δ + 1 := (Order.lt_add_one_iff.mpr le_rfl).le
    obtain ⟨hobjδ, hlinkδ, hhomδ⟩ := ih (hδ.trans h1) (hδ.trans h2)
    have hobj : p₁.obj (δ + 1) h1 = p₂.obj (δ + 1) h2 := by
      rw [p₁.obj_add_one δ h1, p₂.obj_add_one δ h2, hobjδ]
    refine ⟨hobj, ?_, ?_⟩
    · rw [p₁.link_add_one δ h1, p₂.link_add_one δ h2, hlinkδ]
      simp [F.map_comp, eqToHom_map]
    · intro γ hγ hobjγ
      rcases eq_or_lt_of_le hγ with rfl | hlt
      · rw [p₁.hom_refl, p₂.hom_refl]; simp
      · have hγδ : γ ≤ δ := Order.lt_add_one_iff.mp hlt
        rw [← p₁.hom_trans hγδ hδ h1, ← p₂.hom_trans hγδ hδ h2,
          hhomδ hγδ hobjγ, p₁.hom_add_one δ h1, p₂.hom_add_one δ h2, hlinkδ]
        simp
  | limit o ho ih =>
    intro h1 h2
    let D₁ := (ordinalPrefixDiagram o
      (fun β hβo ↦ p₁.obj β (le_of_lt (hβo.trans_le h1)))
      (fun {_ β} h1' (h3' : β < o) ↦ p₁.hom h1' (le_of_lt (h3'.trans_le h1)))
      (fun {_ _ β} h1' h2' (h3' : β < o) ↦
        p₁.hom_trans h1' h2' (le_of_lt (h3'.trans_le h1)))).toFunctor
    let D₂ := (ordinalPrefixDiagram o
      (fun β hβo ↦ p₂.obj β (le_of_lt (hβo.trans_le h2)))
      (fun {_ β} h1' (h3' : β < o) ↦ p₂.hom h1' (le_of_lt (h3'.trans_le h2)))
      (fun {_ _ β} h1' h2' (h3' : β < o) ↦
        p₂.hom_trans h1' h2' (le_of_lt (h3'.trans_le h2)))).toFunctor
    have hsub : ∀ {β : Ordinal.{u}} (hβo : β < o),
        p₁.obj β (le_of_lt (hβo.trans_le h1)) = p₂.obj β (le_of_lt (hβo.trans_le h2)) :=
      fun hβo ↦ (ih _ hβo _ _).1
    have hD : D₁ = D₂ := ordinalPrefixDiagram_toFunctor_ext (fun b ↦ hsub b.2) fun {c b} hcb ↦
      (ih b.1 b.2 _ _).2.2 (le_of_lt hcb) (hsub c.2)
    have hobj : p₁.obj o h1 = p₂.obj o h2 :=
      (p₁.obj_limit o ho h1).trans
        ((congrArg (fun D ↦ colimit D) hD).trans (p₂.obj_limit o ho h2).symm)
    have hhom : ∀ {γ : Ordinal.{u}} (hγo : γ ≤ o)
        (hobjγ : p₁.obj γ (hγo.trans h1) = p₂.obj γ (hγo.trans h2)),
        p₁.hom hγo h1 = eqToHom hobjγ ≫ p₂.hom hγo h2 ≫ eqToHom hobj.symm := by
      intro γ hγo hobjγ
      rcases eq_or_lt_of_le hγo with rfl | hlt
      · rw [p₁.hom_refl, p₂.hom_refl]; simp
      · have hc := colimit_ι_congr hD (SizeCat.of ⟨γ, hlt⟩)
          (p₁.obj_limit o ho h1).symm ((p₂.obj_limit o ho h2).symm.trans hobj.symm)
        have hstep : colimit.ι D₂ (SizeCat.of ⟨γ, hlt⟩) ≫
            eqToHom ((p₂.obj_limit o ho h2).symm.trans hobj.symm) =
            p₂.hom (le_of_lt hlt) h2 ≫ eqToHom hobj.symm := by
          have h := congrArg (· ≫ eqToHom hobj.symm) (p₂.hom_limit_iota o ho h2 γ hlt)
          exact (by rw [← eqToHom_trans, ← Category.assoc] :
            colimit.ι D₂ (SizeCat.of ⟨γ, hlt⟩) ≫
              eqToHom ((p₂.obj_limit o ho h2).symm.trans hobj.symm) =
            (colimit.ι D₂ (SizeCat.of ⟨γ, hlt⟩) ≫ eqToHom (p₂.obj_limit o ho h2).symm) ≫
              eqToHom hobj.symm).trans h.symm
        exact (p₁.hom_limit_iota o ho h1 γ hlt).trans
          (hc.trans (congrArg (eqToHom hobjγ ≫ ·) hstep))
    refine ⟨hobj, ?_, hhom⟩
    rw [← Iso.cancel_iso_hom_left (eqToIso (p₁.obj_limit o ho h1)).symm]
    simp only [Iso.symm_hom, eqToIso.inv]
    refine colimit.hom_ext fun ⟨⟨γ, hγo⟩⟩ ↦ ?_
    have hiota₁ : ∀ {Y : C} (f : p₁.obj o h1 ⟶ Y),
        colimit.ι D₁ (SizeCat.of ⟨γ, hγo⟩) ≫ eqToHom (p₁.obj_limit o ho h1).symm ≫ f =
          p₁.hom (le_of_lt hγo) h1 ≫ f := fun f ↦
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (p₁.hom_limit_iota o ho h1 γ hγo).symm)
    change colimit.ι D₁ (SizeCat.of ⟨γ, hγo⟩) ≫ _ = colimit.ι D₁ (SizeCat.of ⟨γ, hγo⟩) ≫ _
    rw [hiota₁ (p₁.link o h1), hiota₁ (eqToHom hobj ≫ p₂.link o h2 ≫
      eqToHom (congrArg F.obj hobj).symm)]
    calc
      p₁.hom (le_of_lt hγo) h1 ≫ p₁.link o h1
        = p₁.link γ (le_of_lt (hγo.trans_le h1)) ≫ F.map (p₁.hom (le_of_lt hγo) h1) :=
          p₁.hom_link (le_of_lt hγo) h1
      _ = (eqToHom (hsub hγo) ≫ p₂.link γ (le_of_lt (hγo.trans_le h2)) ≫
            eqToHom (congrArg F.obj (hsub hγo)).symm) ≫
            F.map (eqToHom (hsub hγo) ≫ p₂.hom (le_of_lt hγo) h2 ≫ eqToHom hobj.symm) := by
          rw [(ih γ hγo _ _).2.1, hhom (le_of_lt hγo) (hsub hγo)]
      _ = eqToHom (hsub hγo) ≫ (p₂.hom (le_of_lt hγo) h2 ≫ p₂.link o h2) ≫
            F.map (eqToHom hobj.symm) := by
          simp only [F.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
            eqToHom_refl, Category.id_comp]
          rw [← Category.assoc (p₂.link γ _), ← p₂.hom_link (le_of_lt hγo) h2, Category.assoc]
      _ = p₁.hom (le_of_lt hγo) h1 ≫
            eqToHom hobj ≫ p₂.link o h2 ≫ eqToHom (congrArg F.obj hobj).symm := by
          rw [hhom (le_of_lt hγo) (hsub hγo)]; simp [eqToHom_map]

private noncomputable def prefixZero (F : C ⥤ C)
    [HasColimitsOfSize.{u, u} C] : OrdinalPrefix F 0 where
  obj _ _ := ⊥_ C
  link _ _ := initial.to _
  hom _ _ := 𝟙 _
  hom_refl _ _ := rfl
  hom_trans _ _ _ := Category.id_comp _
  hom_link _ _ := initial.hom_ext _ _
  obj_zero := rfl
  obj_add_one _ h := False.elim (not_lt_bot (lt_of_lt_of_le (Order.lt_add_one_iff.mpr le_rfl) h))
  succ_hom_link hγβ hβα := False.elim (not_lt_bot (hγβ.trans_le hβα))
  obj_limit _ ho ho0 := False.elim (Ordinal.not_isSuccLimit_zero (nonpos_iff_eq_zero.mp ho0 ▸ ho))
  link_zero := by simp
  link_add_one _ h := False.elim (not_lt_bot (lt_of_lt_of_le (Order.lt_add_one_iff.mpr le_rfl) h))
  hom_add_one _ h := False.elim (not_lt_bot (lt_of_lt_of_le (Order.lt_add_one_iff.mpr le_rfl) h))
  hom_limit_iota _ ho ho0 _ _ :=
    False.elim (Ordinal.not_isSuccLimit_zero (nonpos_iff_eq_zero.mp ho0 ▸ ho))

private noncomputable def prefixAddOne {F : C ⥤ C}
    [HasColimitsOfSize.{u, u} C] {o : Ordinal.{u}} (ih : OrdinalPrefix F o) :
    OrdinalPrefix F (o + 1) := by
  let obj' (β : Ordinal.{u}) (h : β ≤ o + 1) : C :=
    if hle : β ≤ o then ih.obj β hle else F.obj (ih.obj o le_rfl)
  have hobj_gt : ∀ (β : Ordinal.{u}) (h : β ≤ o + 1) (hle : ¬ β ≤ o),
      obj' β h = F.obj (ih.obj o le_rfl) := fun _ _ hle ↦ dite_eq_right hle
  let link' (β : Ordinal.{u}) (h : β ≤ o + 1) : obj' β h ⟶ F.obj (obj' β h) :=
    if hle : β ≤ o then
      eqToHom (dite_eq_left hle) ≫ ih.link β hle ≫
        eqToHom (congrArg F.obj (dite_eq_left hle)).symm
    else eqToHom (hobj_gt β h hle) ≫ F.map (ih.link o le_rfl) ≫
      eqToHom (congrArg F.obj (hobj_gt β h hle)).symm
  let homToTop {β : Ordinal.{u}} (h : β ≤ o + 1) : obj' β h ⟶ F.obj (ih.obj o le_rfl) :=
    if hle : β ≤ o then eqToHom (dite_eq_left hle) ≫ ih.hom hle le_rfl ≫ ih.link o le_rfl
    else eqToHom (hobj_gt β h hle)
  let hom' {γ β : Ordinal.{u}} (hγβ : γ ≤ β) (hβα : β ≤ o + 1) :
      obj' γ (hγβ.trans hβα) ⟶ obj' β hβα :=
    if hle : β ≤ o then
      eqToHom (dite_eq_left (hγβ.trans hle)) ≫ ih.hom hγβ hle ≫ eqToHom (dite_eq_left hle).symm
    else homToTop (hγβ.trans hβα) ≫ eqToHom (hobj_gt β hβα hle).symm
  have hhom_trans : ∀ {δ γ β : Ordinal.{u}} (h1 : δ ≤ γ) (h2 : γ ≤ β) (h3 : β ≤ o + 1),
      hom' h1 (h2.trans h3) ≫ hom' h2 h3 = hom' (h1.trans h2) h3 := by
    intro δ γ β h1 h2 h3
    by_cases hβ : β ≤ o
    · simp only [hom', dite_eq_left hβ, dite_eq_left (h2.trans hβ), Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (ih.hom h1 _), ih.hom_trans]
    · by_cases hγ : γ ≤ o
      · simp only [hom', homToTop, dite_eq_right hβ, dite_eq_left hγ,
          dite_eq_left (h1.trans hγ), Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
        rw [← Category.assoc (ih.hom h1 _), ih.hom_trans]
      · simp [hom', homToTop, hβ, hγ]
  have hlimit_diag : ∀ {l : Ordinal.{u}} (hlα : l ≤ o + 1) (hlo : l ≤ o),
      (ordinalPrefixDiagram l
        (fun δ hδl ↦ obj' δ (le_of_lt (hδl.trans_le hlα)))
        (fun {_ β} h1' (h3' : β < l) ↦ hom' h1' (le_of_lt (h3'.trans_le hlα)))
        (fun {_ _ β} h1' h2' (h3' : β < l) ↦
          hhom_trans h1' h2' (le_of_lt (h3'.trans_le hlα)))).toFunctor =
      (ordinalPrefixDiagram l
        (fun δ hδl ↦ ih.obj δ (le_of_lt (hδl.trans_le hlo)))
        (fun {_ β} h1' (h3' : β < l) ↦ ih.hom h1' (le_of_lt (h3'.trans_le hlo)))
        (fun {_ _ β} h1' h2' (h3' : β < l) ↦
          ih.hom_trans h1' h2' (le_of_lt (h3'.trans_le hlo)))).toFunctor :=
    fun hlα hlo ↦ ordinalPrefixDiagram_toFunctor_ext
      (fun x ↦ dite_eq_left (le_of_lt (x.2.trans_le hlo))) fun {c b} hcb ↦ by
      simp [ordinalPrefixDiagram, hom', le_of_lt (b.2.trans_le hlo)]
  have hobj_add_one : ∀ (β : Ordinal.{u}) (h : β + 1 ≤ o + 1),
      obj' (β + 1) h = F.obj (obj' β ((Order.lt_add_one_iff.mpr le_rfl).le.trans h)) := by
    intro β h
    by_cases hle : β + 1 ≤ o
    · simp only [obj', dite_eq_left hle,
        dite_eq_left ((Order.lt_add_one_iff.mpr le_rfl).le.trans hle)]
      exact ih.obj_add_one β hle
    · have hβeq : β = o :=
        le_antisymm (Order.lt_add_one_iff.mp ((Order.lt_add_one_iff.mpr le_rfl).trans_le h))
          (Order.lt_add_one_iff.mp (not_le.mp hle))
      subst hβeq
      simp only [obj', dite_eq_right (not_le_of_gt (Order.lt_add_one_iff.mpr le_rfl)),
        dite_eq_left le_rfl]
  refine
    { obj := obj', link := link', hom := hom', hom_trans := hhom_trans
      hom_refl := fun β h ↦ by by_cases hle : β ≤ o <;> simp [hom', homToTop, hle, ih.hom_refl]
      hom_link := fun {γ β} hγβ hβα ↦ by
        by_cases hβ : β ≤ o
        · simp only [hom', link', dite_eq_left hβ, dite_eq_left (hγβ.trans hβ), Category.assoc]
          rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Category.assoc (ih.hom _ hβ),
            ih.hom_link hγβ hβ]; simp [F.map_comp, eqToHom_map]
        · by_cases hγ : γ ≤ o
          · simp only [hom', homToTop, link', dite_eq_right hβ, dite_eq_left hγ, Category.assoc]
            rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
              ← Category.assoc (ih.hom hγ le_rfl), ih.hom_link hγ le_rfl]
            simp [F.map_comp, eqToHom_map]
          · simp only [hom', homToTop, link', dite_eq_right hβ, dite_eq_right hγ, Category.assoc]
            simp [eqToHom_map]
      obj_zero := by simp only [obj', dite_eq_left (zero_le : 0 ≤ o)]; exact ih.obj_zero
      obj_add_one := hobj_add_one
      succ_hom_link := fun {γ β} hγβ hβα ↦ by
        by_cases hβ : β ≤ o
        · simp only [hom', link', dite_eq_left hβ, Category.assoc]
          rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
            ← Category.assoc (ih.hom _ hβ), ih.succ_hom_link hγβ hβ]
          simp [F.map_comp, eqToHom_map]
        · have hβeq : β = o + 1 := le_antisymm hβα (Order.add_one_le_of_lt (not_le.mp hβ))
          have hγo : γ ≤ o := Order.lt_add_one_iff.mp (hβeq ▸ hγβ)
          by_cases hγ1 : γ + 1 ≤ o
          · have hγlt : γ < o := Order.add_one_le_iff.mp hγ1
            simp only [hom', homToTop, link', dite_eq_right hβ, dite_eq_left hγ1,
              dite_eq_left hγo, Category.assoc]
            rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
              ← Category.assoc (ih.hom hγ1 le_rfl), ih.succ_hom_link hγlt le_rfl]
            simp [F.map_comp, eqToHom_map]
          · have hγeq : γ = o := le_antisymm hγo (Order.lt_add_one_iff.mp (not_le.mp hγ1))
            subst hγeq
            simp only [hom', homToTop, link', dite_eq_right hβ, dite_eq_right hγ1,
              dite_eq_left hγo, Category.assoc]
            simp [F.map_comp, eqToHom_map, ih.hom_refl]
      obj_limit := fun l hl hlα ↦ by
        have hlo : l ≤ o := Order.lt_add_one_iff.mp (lt_of_le_of_ne hlα fun h ↦
          Order.not_isSuccLimit_add_one o (h ▸ hl))
        simp only [obj', dite_eq_left hlo]; rw [ih.obj_limit l hl hlo, hlimit_diag hlα hlo]
      link_zero := by
        simp only [link', dite_eq_left (zero_le : 0 ≤ o)]
        rw [ih.link_zero]; simp
      link_add_one := fun β h ↦ by
        by_cases hle : β + 1 ≤ o
        · simp only [link', dite_eq_left hle,
            dite_eq_left ((Order.lt_add_one_iff.mpr le_rfl).le.trans hle)]
          rw [ih.link_add_one β hle]; simp [F.map_comp, eqToHom_map]
        · have hβeq : β = o :=
            le_antisymm (Order.lt_add_one_iff.mp ((Order.lt_add_one_iff.mpr le_rfl).trans_le h))
              (Order.lt_add_one_iff.mp (not_le.mp hle))
          subst hβeq; simp [link', not_le_of_gt (Order.lt_add_one_iff.mpr le_rfl), eqToHom_map]
      hom_add_one := fun β h ↦ by
        by_cases hle : β + 1 ≤ o
        · simp only [hom', link', dite_eq_left hle,
            dite_eq_left ((Order.lt_add_one_iff.mpr le_rfl).le.trans hle), Category.assoc]
          rw [ih.hom_add_one β hle]; simp
        · have hβeq : β = o :=
            le_antisymm (Order.lt_add_one_iff.mp ((Order.lt_add_one_iff.mpr le_rfl).trans_le h))
              (Order.lt_add_one_iff.mp (not_le.mp hle))
          subst hβeq
          simp [hom', homToTop, link',
            not_le_of_gt (Order.lt_add_one_iff.mpr le_rfl), ih.hom_refl]
      hom_limit_iota := fun l hl hlα β hβl ↦ by
        have hlo : l ≤ o := Order.lt_add_one_iff.mp (lt_of_le_of_ne hlα fun h ↦
          Order.not_isSuccLimit_add_one o (h ▸ hl))
        have hD := hlimit_diag hlα hlo
        have hobj_l : obj' l hlα = ih.obj l hlo := dite_eq_left hlo
        have hobj_β : obj' β ((le_of_lt hβl).trans hlα) =
            ih.obj β ((le_of_lt hβl).trans hlo) :=
          dite_eq_left ((le_of_lt hβl).trans hlo)
        let D_ih := (ordinalPrefixDiagram l
          (fun δ hδl ↦ ih.obj δ (le_of_lt (hδl.trans_le hlo)))
          (fun {_ β} h1' (h3' : β < l) ↦ ih.hom h1' (le_of_lt (h3'.trans_le hlo)))
          (fun {_ _ β} h1' h2' (h3' : β < l) ↦
            ih.hom_trans h1' h2' (le_of_lt (h3'.trans_le hlo)))).toFunctor
        have hlim : obj' l hlα = colimit (ordinalPrefixDiagram l
            (fun δ hδl ↦ obj' δ (le_of_lt (hδl.trans_le hlα)))
            (fun {_ β} h1' (h3' : β < l) ↦ hom' h1' (le_of_lt (h3'.trans_le hlα)))
            (fun {_ _ β} h1' h2' (h3' : β < l) ↦
              hhom_trans h1' h2' (le_of_lt (h3'.trans_le hlα)))).toFunctor := by
          simp only [obj', dite_eq_left hlo]; rw [ih.obj_limit l hl hlo, hD]
        have hc := colimit_ι_congr hD (SizeCat.of ⟨β, hβl⟩)
          hlim.symm ((ih.obj_limit l hl hlo).symm.trans hobj_l.symm)
        have hstep : colimit.ι D_ih (SizeCat.of ⟨β, hβl⟩) ≫
            eqToHom ((ih.obj_limit l hl hlo).symm.trans hobj_l.symm) =
            ih.hom (le_of_lt hβl) hlo ≫ eqToHom hobj_l.symm := by
          have h := congrArg (· ≫ eqToHom hobj_l.symm) (ih.hom_limit_iota l hl hlo β hβl)
          exact (by rw [← eqToHom_trans, ← Category.assoc] :
            colimit.ι D_ih (SizeCat.of ⟨β, hβl⟩) ≫
              eqToHom ((ih.obj_limit l hl hlo).symm.trans hobj_l.symm) =
            (colimit.ι D_ih (SizeCat.of ⟨β, hβl⟩) ≫ eqToHom (ih.obj_limit l hl hlo).symm) ≫
              eqToHom hobj_l.symm).trans h.symm
        simp only [hom', dite_eq_left hlo]
        exact (hc.trans (congrArg (eqToHom hobj_β ≫ ·) hstep)).symm }

private noncomputable def prefixLimit {F : C ⥤ C}
    [HasColimitsOfSize.{u, u} C] {o : Ordinal.{u}} (ho : Order.IsSuccLimit o)
    (ih : ∀ o' < o, OrdinalPrefix F o') : OrdinalPrefix F o := by
  let subDiag : SemiDiagram { β : Ordinal.{u} // β < o } C :=
    { obj := fun b ↦ (ih b.1 b.2).obj b.1 le_rfl
      map := fun {c b} hcb ↦
        eqToHom (ordinalPrefix_agree (ih c.1 c.2) (ih b.1 b.2) le_rfl (le_of_lt hcb)).1 ≫
          (ih b.1 b.2).hom (le_of_lt hcb) le_rfl
      map_comp := fun {d c b} hdc hcb _ ↦ by
        have hcd := ordinalPrefix_agree (ih d.1 d.2) (ih c.1 c.2) le_rfl (le_of_lt hdc)
        have hdb := ordinalPrefix_agree (ih d.1 d.2) (ih b.1 b.2)
          le_rfl (le_of_lt (hdc.trans hcb))
        have hcb' := ordinalPrefix_agree (ih c.1 c.2) (ih b.1 b.2) le_rfl (le_of_lt hcb)
        rw [Category.assoc, ← Category.assoc ((ih c.1 c.2).hom _ _),
          hcb'.2.2 (le_of_lt hdc) (hcd.1.symm.trans hdb.1)]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [(ih b.1 b.2).hom_trans] }
  let limIota (γ : Ordinal.{u}) (hγ : γ < o) :
      (ih γ hγ).obj γ le_rfl ⟶ colimit subDiag.toFunctor :=
    colimit.ι subDiag.toFunctor (SizeCat.of ⟨γ, hγ⟩)
  have hlimIota_w : ∀ {γ β : Ordinal.{u}} (hγβ : γ < β) (hβ : β < o),
      eqToHom (ordinalPrefix_agree (ih γ (hγβ.trans hβ)) (ih β hβ) le_rfl (le_of_lt hγβ)).1 ≫
        (ih β hβ).hom (le_of_lt hγβ) le_rfl ≫ limIota β hβ = limIota γ (hγβ.trans hβ) := by
    intro γ β hγβ hβ
    have hlt : (⟨γ, hγβ.trans hβ⟩ : { β : Ordinal.{u} // β < o }) < ⟨β, hβ⟩ := hγβ
    have h := colimit.w subDiag.toFunctor (SizeCat.homOfLt hlt)
    rw [SemiDiagram.toFunctor_map_homOfLt] at h
    exact (Category.assoc _ _ _).symm.trans h
  let limCocone : Cocone subDiag.toFunctor :=
    { pt := F.obj (colimit subDiag.toFunctor)
      ι :=
        { app := fun b ↦
            (ih b.toVal.1 b.toVal.2).link b.toVal.1 le_rfl ≫
              F.map (limIota b.toVal.1 b.toVal.2)
          naturality := fun {x y} f ↦ ordinalPrefixDiagram_cocone_naturality subDiag
            (F.obj (colimit subDiag.toFunctor))
            (fun b ↦ (ih b.1 b.2).link b.1 le_rfl ≫ F.map (limIota b.1 b.2))
            (fun {c b} hcb ↦ by
              have hagr := ordinalPrefix_agree (ih c.1 c.2) (ih b.1 b.2) le_rfl (le_of_lt hcb)
              have hw' : (ih b.1 b.2).hom (le_of_lt hcb) le_rfl ≫ limIota b.1 b.2 =
                  eqToHom hagr.1.symm ≫ limIota c.1 c.2 := by
                rw [← Iso.cancel_iso_hom_left (eqToIso hagr.1)]
                simpa only [eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl,
                  Category.id_comp] using hlimIota_w hcb b.2
              change (eqToHom hagr.1 ≫ (ih b.1 b.2).hom (le_of_lt hcb) le_rfl) ≫
                  (ih b.1 b.2).link b.1 le_rfl ≫ F.map (limIota b.1 b.2) =
                (ih c.1 c.2).link c.1 le_rfl ≫ F.map (limIota c.1 c.2)
              rw [Category.assoc, ← Category.assoc ((ih b.1 b.2).hom _ _),
                (ih b.1 b.2).hom_link, Category.assoc, ← F.map_comp, hagr.2.1, hw']
              simp only [F.map_comp, eqToHom_map, Category.assoc]) f } }
  let limLink : colimit subDiag.toFunctor ⟶ F.obj (colimit subDiag.toFunctor) :=
    colimit.desc subDiag.toFunctor limCocone
  have hlimLink_fac : ∀ (γ : Ordinal.{u}) (hγ : γ < o),
      limIota γ hγ ≫ limLink = (ih γ hγ).link γ le_rfl ≫ F.map (limIota γ hγ) :=
    fun γ hγ ↦ colimit.ι_desc limCocone (SizeCat.of ⟨γ, hγ⟩)
  let obj' (β : Ordinal.{u}) (h : β ≤ o) : C :=
    if hlt : β < o then (ih β hlt).obj β le_rfl else colimit subDiag.toFunctor
  have hobj_lt : ∀ (β : Ordinal.{u}) (h : β ≤ o) (hlt : β < o),
      obj' β h = (ih β hlt).obj β le_rfl := fun _ _ hlt ↦ dite_eq_left hlt
  have hobj_ge : ∀ (β : Ordinal.{u}) (h : β ≤ o) (hlt : ¬ β < o),
      obj' β h = colimit subDiag.toFunctor := fun _ _ hlt ↦ dite_eq_right hlt
  let link' (β : Ordinal.{u}) (h : β ≤ o) : obj' β h ⟶ F.obj (obj' β h) :=
    if hlt : β < o then
      eqToHom (hobj_lt β h hlt) ≫ (ih β hlt).link β le_rfl ≫
        eqToHom (congrArg F.obj (hobj_lt β h hlt)).symm
    else eqToHom (hobj_ge β h hlt) ≫ limLink ≫
      eqToHom (congrArg F.obj (hobj_ge β h hlt)).symm
  let hom' {γ β : Ordinal.{u}} (hγβ : γ ≤ β) (hβα : β ≤ o) :
      obj' γ (hγβ.trans hβα) ⟶ obj' β hβα :=
    if hβ : β < o then
      eqToHom (hobj_lt γ (hγβ.trans hβα) (hγβ.trans_lt hβ)) ≫
        eqToHom (ordinalPrefix_agree (ih γ (hγβ.trans_lt hβ)) (ih β hβ) le_rfl hγβ).1 ≫
        (ih β hβ).hom hγβ le_rfl ≫ eqToHom (hobj_lt β hβα hβ).symm
    else if hγ : γ < o then
      eqToHom (hobj_lt γ (hγβ.trans hβα) hγ) ≫ limIota γ hγ ≫ eqToHom (hobj_ge β hβα hβ).symm
    else eqToHom (by
      have hγeq : γ = o := le_antisymm (hγβ.trans hβα) (not_lt.mp hγ)
      have hβeq : β = o := le_antisymm hβα (not_lt.mp hβ)
      subst γ; subst β; rfl)
  have hhom_trans : ∀ {δ γ β : Ordinal.{u}} (h1 : δ ≤ γ) (h2 : γ ≤ β) (h3 : β ≤ o),
      hom' h1 (h2.trans h3) ≫ hom' h2 h3 = hom' (h1.trans h2) h3 := by
    intro δ γ β h1 h2 h3
    by_cases hβ : β < o
    · have hγ : γ < o := h2.trans_lt hβ; have hδ : δ < o := h1.trans_lt hγ
      have hagr := ordinalPrefix_agree (ih γ hγ) (ih β hβ) le_rfl h2
      have hagr' := ordinalPrefix_agree (ih δ hδ) (ih γ hγ) le_rfl h1
      have hagr_δβ := ordinalPrefix_agree (ih δ hδ) (ih β hβ) le_rfl (h1.trans h2)
      simp only [hom', dite_eq_left hβ, dite_eq_left hγ, Category.assoc, eqToHom_trans_assoc]
      rw [← Category.assoc ((ih γ hγ).hom h1 le_rfl), hagr.2.2 h1 (hagr'.1.symm.trans hagr_δβ.1)]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc ((ih β hβ).hom h1 _), (ih β hβ).hom_trans]
    · by_cases hγ : γ < o
      · have hδ : δ < o := h1.trans_lt hγ
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · simp [hom', hβ, hγ, (ih δ hδ).hom_refl]
        · simp only [hom', dite_eq_right hβ, dite_eq_left hγ, dite_eq_left hδ]
          rw [Category.assoc]; congr 1
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← Category.assoc ((ih γ hγ).hom _ _), ← Category.assoc (eqToHom _),
            hlimIota_w hlt hγ]
      · have hγeq : γ = o := le_antisymm (h2.trans h3) (not_lt.mp hγ)
        have hβeq : β = o := le_antisymm h3 (not_lt.mp hβ)
        subst γ; subst β
        simp only [hom', dite_eq_right (lt_irrefl o)]
        by_cases hδ : δ < o <;> simp [hδ]
  have hlimit_diag : ∀ {l : Ordinal.{u}} (hlα : l ≤ o) (hlo : l < o),
      (ordinalPrefixDiagram l
        (fun δ hδl ↦ obj' δ (le_of_lt (hδl.trans_le hlα)))
        (fun {_ β} h1' (h3' : β < l) ↦ hom' h1' (le_of_lt (h3'.trans_le hlα)))
        (fun {_ _ β} h1' h2' (h3' : β < l) ↦
          hhom_trans h1' h2' (le_of_lt (h3'.trans_le hlα)))).toFunctor =
      (ordinalPrefixDiagram l
        (fun δ hδl ↦ (ih l hlo).obj δ (le_of_lt hδl))
        (fun {_ β} h1' (h3' : β < l) ↦ (ih l hlo).hom h1' (le_of_lt h3'))
        (fun {_ _ β} h1' h2' (h3' : β < l) ↦
          (ih l hlo).hom_trans h1' h2' (le_of_lt h3'))).toFunctor :=
    fun {l} hlα hlo ↦ ordinalPrefixDiagram_toFunctor_ext
      (fun x ↦ (hobj_lt x.1 (le_of_lt (x.2.trans_le hlα)) (x.2.trans hlo)).trans
        (ordinalPrefix_agree (ih x.1 (x.2.trans hlo)) (ih l hlo) le_rfl (le_of_lt x.2)).1)
      fun {c b} hcb ↦ by
        have hagr := ordinalPrefix_agree (ih b.1 (b.2.trans hlo)) (ih l hlo) le_rfl (le_of_lt b.2)
        have hagr_c := ordinalPrefix_agree (ih c.1 (c.2.trans hlo)) (ih l hlo)
          le_rfl (le_of_lt (hcb.trans b.2))
        have hagr_cb := ordinalPrefix_agree (ih c.1 (c.2.trans hlo)) (ih b.1 (b.2.trans hlo))
          le_rfl (le_of_lt hcb)
        simp only [ordinalPrefixDiagram, hom', dite_eq_left (b.2.trans hlo)]
        rw [hagr.2.2 (le_of_lt hcb) (hagr_cb.1.symm.trans hagr_c.1)]; simp
  have htop_diag :
      (ordinalPrefixDiagram o
        (fun δ hδo ↦ obj' δ (le_of_lt (hδo.trans_le le_rfl)))
        (fun {_ β} h1' (h3' : β < o) ↦ hom' h1' (le_of_lt (h3'.trans_le le_rfl)))
        (fun {_ _ β} h1' h2' (h3' : β < o) ↦
          hhom_trans h1' h2' (le_of_lt (h3'.trans_le le_rfl)))).toFunctor =
      subDiag.toFunctor :=
    ordinalPrefixDiagram_toFunctor_ext
      (fun x ↦ hobj_lt x.1 (le_of_lt x.2) x.2)
      fun {c b} hcb ↦ by
        simp [ordinalPrefixDiagram, subDiag, hom', b.2]
  have hobj_add_one : ∀ (β : Ordinal.{u}) (h : β + 1 ≤ o),
      obj' (β + 1) h = F.obj (obj' β ((Order.lt_add_one_iff.mpr le_rfl).le.trans h)) := by
    intro β h
    have hβ1 : β + 1 < o := lt_of_le_of_ne h fun heq ↦
      Order.not_isSuccLimit_add_one β (heq ▸ ho)
    have hβ : β < o := (Order.lt_add_one_iff.mpr le_rfl).trans hβ1
    have hagr := ordinalPrefix_agree (ih β hβ) (ih (β + 1) hβ1) le_rfl
      (Order.lt_add_one_iff.mpr le_rfl).le
    simp only [obj', dite_eq_left hβ1, dite_eq_left hβ]
    rw [(ih (β + 1) hβ1).obj_add_one β le_rfl, hagr.1]
  refine
    { obj := obj', link := link', hom := hom', hom_trans := hhom_trans
      hom_refl := fun β h ↦ by
        by_cases hβ : β < o
        · simp [hom', hβ, (ih β hβ).hom_refl]
        · simp [hom', hβ]
      hom_link := fun {γ β} hγβ hβα ↦ by
        by_cases hβ : β < o
        · have hγ : γ < o := hγβ.trans_lt hβ
          have hagr := ordinalPrefix_agree (ih γ hγ) (ih β hβ) le_rfl hγβ
          simp only [hom', link', dite_eq_left hβ, dite_eq_left hγ, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← Category.assoc ((ih β hβ).hom hγβ le_rfl), (ih β hβ).hom_link, hagr.2.1]
          simp [F.map_comp, eqToHom_map]
        · by_cases hγ : γ < o
          · simp only [hom', link', dite_eq_right hβ, dite_eq_left hγ, Category.assoc,
              eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
            rw [← Category.assoc (limIota γ hγ), hlimLink_fac γ hγ]
            simp [F.map_comp, eqToHom_map]
          · have hγeq : γ = o := le_antisymm (hγβ.trans hβα) (not_lt.mp hγ)
            have hβeq : β = o := le_antisymm hβα (not_lt.mp hβ)
            subst γ; subst β; simp [hom', link']
      obj_zero := by
        have h0 : (0 : Ordinal.{u}) < o := ho.bot_lt
        simp only [obj', dite_eq_left h0]
        exact (ih 0 h0).obj_zero
      obj_add_one := hobj_add_one
      succ_hom_link := fun {γ β} hγβ hβα ↦ by
        by_cases hβ : β < o
        · simp only [hom', link', dite_eq_left hβ, Category.assoc, eqToHom_trans_assoc,
            eqToHom_refl, Category.id_comp]
          rw [← Category.assoc ((ih β hβ).hom _ le_rfl), (ih β hβ).succ_hom_link hγβ le_rfl]
          simp [F.map_comp, eqToHom_map]
        · have hβeq : β = o := le_antisymm hβα (not_lt.mp hβ)
          have hγo : γ < o := hβeq ▸ hγβ
          have hγ1o : γ + 1 < o := ho.add_one_lt hγo
          have hγle : γ ≤ γ + 1 := (Order.lt_add_one_iff.mpr le_rfl).le
          have hγlt : γ < γ + 1 := Order.lt_add_one_iff.mpr le_rfl
          have hagr := ordinalPrefix_agree (ih γ hγo) (ih (γ + 1) hγ1o) le_rfl hγle
          simp only [hom', link', dite_eq_right hβ, dite_eq_left hγ1o, dite_eq_left hγo,
            Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [← Category.assoc (limIota (γ + 1) hγ1o), hlimLink_fac (γ + 1) hγ1o,
            (ih (γ + 1) hγ1o).link_add_one γ le_rfl]
          have hw' : (ih (γ + 1) hγ1o).hom hγle le_rfl ≫ limIota (γ + 1) hγ1o =
              eqToHom hagr.1.symm ≫ limIota γ hγo := by
            rw [← Iso.cancel_iso_hom_left (eqToIso hagr.1)]
            simpa only [eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl,
              Category.id_comp] using hlimIota_w hγlt hγ1o
          have hstep : F.map ((ih (γ + 1) hγ1o).link γ hγle) ≫
              eqToHom (congrArg F.obj ((ih (γ + 1) hγ1o).obj_add_one γ le_rfl)).symm ≫
              F.map (limIota (γ + 1) hγ1o) =
              eqToHom (congrArg F.obj hagr.1).symm ≫ F.map (limIota γ hγo) := by
            have h1 : eqToHom (congrArg F.obj ((ih (γ + 1) hγ1o).obj_add_one γ le_rfl)).symm =
                F.map (eqToHom ((ih (γ + 1) hγ1o).obj_add_one γ le_rfl).symm) :=
              (eqToHom_map F _).symm
            rw [h1, ← F.map_comp, ← F.map_comp, ← Category.assoc,
              ← (ih (γ + 1) hγ1o).hom_add_one γ le_rfl, hw', F.map_comp, eqToHom_map]
          have hstep' := congrArg (· ≫ eqToHom (congrArg F.obj (hobj_ge β hβα hβ)).symm) hstep
          simp only [Category.assoc] at hstep'
          simp only [Category.assoc, eqToHom_trans_assoc]
          rw [hstep']
          simp [F.map_comp, eqToHom_map]
      obj_limit := fun l hl hlα ↦ by
        rcases eq_or_lt_of_le hlα with rfl | hlo
        · exact (hobj_ge l le_rfl (lt_irrefl l)).trans
            (congrArg (fun D ↦ colimit D) htop_diag.symm)
        · exact (hobj_lt l hlα hlo).trans
            (((ih l hlo).obj_limit l hl le_rfl).trans
              (congrArg (fun D ↦ colimit D) (hlimit_diag hlα hlo).symm))
      link_zero := by
        have h0 : (0 : Ordinal.{u}) < o := ho.bot_lt
        simp only [link', dite_eq_left h0]
        rw [(ih 0 h0).link_zero]; simp
      link_add_one := fun β h ↦ by
        have hβ1 : β + 1 < o := lt_of_le_of_ne h fun heq ↦
          Order.not_isSuccLimit_add_one β (heq ▸ ho)
        have hβ : β < o := (Order.lt_add_one_iff.mpr le_rfl).trans hβ1
        have hagr := ordinalPrefix_agree (ih β hβ) (ih (β + 1) hβ1) le_rfl
          (Order.lt_add_one_iff.mpr le_rfl).le
        simp only [link', dite_eq_left hβ1, dite_eq_left hβ]
        rw [(ih (β + 1) hβ1).link_add_one β le_rfl, hagr.2.1]; simp [F.map_comp, eqToHom_map]
      hom_add_one := fun β h ↦ by
        have hβ1 : β + 1 < o := lt_of_le_of_ne h fun heq ↦
          Order.not_isSuccLimit_add_one β (heq ▸ ho)
        have hβ : β < o := (Order.lt_add_one_iff.mpr le_rfl).trans hβ1
        have hagr := ordinalPrefix_agree (ih β hβ) (ih (β + 1) hβ1) le_rfl
          (Order.lt_add_one_iff.mpr le_rfl).le
        simp only [hom', link', dite_eq_left hβ1, dite_eq_left hβ, Category.assoc]
        rw [(ih (β + 1) hβ1).hom_add_one β le_rfl, hagr.2.1]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      hom_limit_iota := fun l hl hlα β hβl ↦ by
        rcases eq_or_lt_of_le hlα with rfl | hlo
        · have hlim : obj' l le_rfl = colimit (ordinalPrefixDiagram l
              (fun δ hδl ↦ obj' δ (le_of_lt (hδl.trans_le le_rfl)))
              (fun {_ β} h1' (h3' : β < l) ↦ hom' h1' (le_of_lt (h3'.trans_le le_rfl)))
              (fun {_ _ β} h1' h2' (h3' : β < l) ↦
                hhom_trans h1' h2' (le_of_lt (h3'.trans_le le_rfl)))).toFunctor :=
            (hobj_ge l le_rfl (lt_irrefl l)).trans (congrArg (fun D ↦ colimit D) htop_diag.symm)
          have hc := colimit_ι_congr htop_diag (SizeCat.of ⟨β, hβl⟩)
            hlim.symm (hobj_ge l le_rfl (lt_irrefl l)).symm
          have hhom_lhs : hom' (le_of_lt hβl) le_rfl =
              eqToHom (hobj_lt β (le_of_lt hβl) hβl) ≫ limIota β hβl ≫
                eqToHom (hobj_ge l le_rfl (lt_irrefl l)).symm := by
            simp only [hom', dite_eq_right (lt_irrefl l), dite_eq_left hβl]
          exact hhom_lhs.trans hc.symm
        · have hβo : β < o := hβl.trans hlo
          have hD := hlimit_diag hlα hlo
          have hagr := ordinalPrefix_agree (ih β hβo) (ih l hlo) le_rfl (le_of_lt hβl)
          let D_ih := (ordinalPrefixDiagram l
            (fun δ hδl ↦ (ih l hlo).obj δ (le_of_lt hδl))
            (fun {_ β} h1' (h3' : β < l) ↦ (ih l hlo).hom h1' (le_of_lt h3'))
            (fun {_ _ β} h1' h2' (h3' : β < l) ↦
              (ih l hlo).hom_trans h1' h2' (le_of_lt h3'))).toFunctor
          have hlim : obj' l hlα = colimit (ordinalPrefixDiagram l
              (fun δ hδl ↦ obj' δ (le_of_lt (hδl.trans_le hlα)))
              (fun {_ β} h1' (h3' : β < l) ↦ hom' h1' (le_of_lt (h3'.trans_le hlα)))
              (fun {_ _ β} h1' h2' (h3' : β < l) ↦
                hhom_trans h1' h2' (le_of_lt (h3'.trans_le hlα)))).toFunctor :=
            (hobj_lt l hlα hlo).trans
              (((ih l hlo).obj_limit l hl le_rfl).trans (congrArg (fun D ↦ colimit D) hD.symm))
          have hc := colimit_ι_congr hD (SizeCat.of ⟨β, hβl⟩)
            hlim.symm (((ih l hlo).obj_limit l hl le_rfl).symm.trans (hobj_lt l hlα hlo).symm)
          have hstep : colimit.ι D_ih (SizeCat.of ⟨β, hβl⟩) ≫
              eqToHom (((ih l hlo).obj_limit l hl le_rfl).symm.trans (hobj_lt l hlα hlo).symm) =
              (ih l hlo).hom (le_of_lt hβl) le_rfl ≫ eqToHom (hobj_lt l hlα hlo).symm := by
            have h := congrArg (· ≫ eqToHom (hobj_lt l hlα hlo).symm)
              ((ih l hlo).hom_limit_iota l hl le_rfl β hβl)
            exact (by rw [← eqToHom_trans, ← Category.assoc] :
              colimit.ι D_ih (SizeCat.of ⟨β, hβl⟩) ≫
                eqToHom (((ih l hlo).obj_limit l hl le_rfl).symm.trans (hobj_lt l hlα hlo).symm) =
              (colimit.ι D_ih (SizeCat.of ⟨β, hβl⟩) ≫
                eqToHom ((ih l hlo).obj_limit l hl le_rfl).symm) ≫
                eqToHom (hobj_lt l hlα hlo).symm).trans h.symm
          have hhom_lhs : hom' (le_of_lt hβl) hlα =
              eqToHom ((hobj_lt β ((le_of_lt hβl).trans hlα) hβo).trans hagr.1) ≫
                (ih l hlo).hom (le_of_lt hβl) le_rfl ≫ eqToHom (hobj_lt l hlα hlo).symm := by
            simp only [hom', dite_eq_left hlo, eqToHom_trans_assoc]
          exact hhom_lhs.trans (hc.trans (congrArg
            (eqToHom ((hobj_lt β ((le_of_lt hβl).trans hlα) hβo).trans hagr.1) ≫ ·) hstep)).symm }

/-- Construct the ordinal prefix of Adámek's iteration up to `α`. -/
noncomputable def ordinalPrefix (F : C ⥤ C) [HasColimitsOfSize.{u, u} C] (α : Ordinal.{u}) :
    OrdinalPrefix F α :=
  Ordinal.limitRecOn α (prefixZero F) (fun _ ih ↦ prefixAddOne ih)
    (fun _ ho ih ↦ prefixLimit ho ih)

/-- The `α`-th stage `F^α 0` of Adámek's classical transfinite iteration
(``). -/
noncomputable def ordinalIter (F : C ⥤ C) [HasColimitsOfSize.{u, u} C]
    (α : Ordinal.{u}) : C :=
  (ordinalPrefix F α).obj α le_rfl

/-- The connecting link `i_α : F^α 0 ⟶ F(F^α 0)` in Adámek's classical ordinal iteration
(``). -/
noncomputable def ordinalLink (F : C ⥤ C) [HasColimitsOfSize.{u, u} C]
    (α : Ordinal.{u}) : ordinalIter F α ⟶ F.obj (ordinalIter F α) :=
  (ordinalPrefix F α).link α le_rfl

/-- Transition morphisms `F^γ 0 ⟶ F^β 0` for `γ ≤ β` along Adámek's ordinal chain. -/
noncomputable def ordinalHom (F : C ⥤ C) [HasColimitsOfSize.{u, u} C]
    {γ β : Ordinal.{u}} (hγβ : γ ≤ β) : ordinalIter F γ ⟶ ordinalIter F β :=
  eqToHom (ordinalPrefix_agree (ordinalPrefix F γ) (ordinalPrefix F β) le_rfl hγβ).1 ≫
    (ordinalPrefix F β).hom hγβ le_rfl

/-- Limit-stage diagram `(F^β 0)_{β < α}` for an ordinal `α`. -/
@[expose] noncomputable def ordinalDiagram (F : C ⥤ C) [HasColimitsOfSize.{u, u} C]
    (α : Ordinal.{u}) : SizeCat { β : Ordinal.{u} // β < α } ⥤ C :=
  (ordinalPrefixDiagram α (fun β _ ↦ ordinalIter F β)
    (fun h1 _ ↦ ordinalHom F h1)
    (fun {δ γ β} h1 h2 _ ↦ by
      simp only [ordinalHom, ordinalIter]
      have hagr := ordinalPrefix_agree (ordinalPrefix F γ) (ordinalPrefix F β) le_rfl h2
      have hagr' := ordinalPrefix_agree (ordinalPrefix F δ) (ordinalPrefix F γ) le_rfl h1
      have hagr'' := ordinalPrefix_agree (ordinalPrefix F δ) (ordinalPrefix F β)
        le_rfl (h1.trans h2)
      rw [Category.assoc, ← Category.assoc ((ordinalPrefix F γ).hom h1 le_rfl),
        hagr.2.2 h1 (hagr'.1.symm.trans hagr''.1)]
      simp [eqToHom_trans_assoc, Category.assoc, (ordinalPrefix F β).hom_trans])).toFunctor

private lemma ordinalPrefix_limitDiagram_eq (F : C ⥤ C) [HasColimitsOfSize.{u, u} C]
    (o : Ordinal.{u}) :
    (ordinalPrefixDiagram o
      (fun δ hδo ↦ (ordinalPrefix F o).obj δ (le_of_lt (hδo.trans_le le_rfl)))
      (fun {_ δ} h1 (h3 : δ < o) ↦
        (ordinalPrefix F o).hom h1 (le_of_lt (h3.trans_le le_rfl)))
      (fun {_ _ δ} h1 h2 (h3 : δ < o) ↦
        (ordinalPrefix F o).hom_trans h1 h2 (le_of_lt (h3.trans_le le_rfl)))).toFunctor =
      ordinalDiagram F o := by
  refine ordinalPrefixDiagram_toFunctor_ext
    (fun b ↦ (ordinalPrefix_agree (ordinalPrefix F b.1) (ordinalPrefix F o)
      le_rfl (le_of_lt b.2)).1.symm)
    fun {c b} hcb ↦ ?_
  have hagr_c := ordinalPrefix_agree (ordinalPrefix F c.1) (ordinalPrefix F o)
    le_rfl (le_of_lt c.2)
  have hagr_b := ordinalPrefix_agree (ordinalPrefix F b.1) (ordinalPrefix F o)
    le_rfl (le_of_lt b.2)
  have hagr_cb := ordinalPrefix_agree (ordinalPrefix F c.1) (ordinalPrefix F b.1)
    le_rfl (le_of_lt hcb)
  have hhom := hagr_b.2.2 (le_of_lt hcb) (hagr_cb.1.symm.trans hagr_c.1)
  change (ordinalPrefix F o).hom (le_of_lt hcb) (le_of_lt b.2) =
    eqToHom hagr_c.1.symm ≫
      (eqToHom hagr_cb.1 ≫ (ordinalPrefix F b.1).hom (le_of_lt hcb) le_rfl) ≫
      eqToHom hagr_b.1
  rw [hhom]
  simp

/-- Base equation `F^0 0 = 0` of Adámek's ordinal iteration (``). -/
theorem ordinalIter_zero (F : C ⥤ C) [HasColimitsOfSize.{u, u} C] :
    ordinalIter F (0 : Ordinal.{u}) = ⊥_ C :=
  (ordinalPrefix F 0).obj_zero

/-- The base stage `F^0 0` of Adámek's ordinal iteration is initial in `C`. -/
noncomputable def isInitial_ordinalIter_zero (F : C ⥤ C) [HasColimitsOfSize.{u, u} C] :
    IsInitial (ordinalIter F (0 : Ordinal.{u})) :=
  initialIsInitial.ofIso (eqToIso (ordinalIter_zero F).symm)

/-- Successor equation `F^{β + 1} 0 = F(F^β 0)` of Adámek's ordinal iteration
(``). -/
theorem ordinalIter_add_one (F : C ⥤ C) [HasColimitsOfSize.{u, u} C] (β : Ordinal.{u}) :
    ordinalIter F (β + 1) = F.obj (ordinalIter F β) := by
  have hagr := ordinalPrefix_agree (ordinalPrefix F β) (ordinalPrefix F (β + 1)) le_rfl
    (Order.lt_add_one_iff.mpr le_rfl).le
  exact ((ordinalPrefix F (β + 1)).obj_add_one β le_rfl).trans (congrArg F.obj hagr.1.symm)

/-- Limit equation `F^o 0 = colim_{β < o} F^β 0` of Adámek's ordinal iteration for a limit
ordinal `o` (``). -/
theorem ordinalIter_limit (F : C ⥤ C) [HasColimitsOfSize.{u, u} C]
    (o : Ordinal.{u}) (ho : Order.IsSuccLimit o) :
    ordinalIter F o = colimit (ordinalDiagram F o) :=
  ((ordinalPrefix F o).obj_limit o ho le_rfl).trans
    (congrArg (fun D ↦ colimit D) (ordinalPrefix_limitDiagram_eq F o))

/-- Base equation for `i_0 : F^0 0 ⟶ F(F^0 0)` (``): it is the unique
morphism out of the initial object. -/
theorem ordinalLink_zero (F : C ⥤ C) [HasColimitsOfSize.{u, u} C] :
    ordinalLink F (0 : Ordinal.{u}) =
      eqToHom (ordinalIter_zero F) ≫ initial.to (F.obj (⊥_ C)) ≫
        eqToHom (congrArg F.obj (ordinalIter_zero F)).symm :=
  (ordinalPrefix F 0).link_zero

/-- Successor equation `i_{β + 1} = F(i_β)` for the connecting links
(``). -/
theorem ordinalLink_add_one (F : C ⥤ C) [HasColimitsOfSize.{u, u} C] (β : Ordinal.{u}) :
    ordinalLink F (β + 1) =
      eqToHom (ordinalIter_add_one F β) ≫ F.map (ordinalLink F β) ≫
        eqToHom (congrArg F.obj (ordinalIter_add_one F β)).symm := by
  have hle : β ≤ β + 1 := (Order.lt_add_one_iff.mpr le_rfl).le
  have hagr := ordinalPrefix_agree (ordinalPrefix F β) (ordinalPrefix F (β + 1)) le_rfl hle
  have hlink : (ordinalPrefix F (β + 1)).link β hle =
      eqToHom hagr.1.symm ≫ (ordinalPrefix F β).link β le_rfl ≫
        eqToHom (congrArg F.obj hagr.1) := by
    rw [← Iso.cancel_iso_hom_left (eqToIso hagr.1)]
    rw [hagr.2.1]
    simp
  dsimp only [ordinalLink, ordinalIter]
  rw [(ordinalPrefix F (β + 1)).link_add_one β le_rfl, hlink]
  simp [F.map_comp, eqToHom_map]

/-- Universal property of `i_o : F^o 0 ⟶ F(F^o 0)` at a limit ordinal `o`
(``): precomposing `i_o` with the `β`-th colimit injection factors as
`i_β` followed by `F` applied to the `β`-th colimit injection. -/
theorem ι_ordinalLink_limit (F : C ⥤ C) [HasColimitsOfSize.{u, u} C]
    (o : Ordinal.{u}) (ho : Order.IsSuccLimit o) {β : Ordinal.{u}} (hβo : β < o) :
    colimit.ι (ordinalDiagram F o) (SizeCat.of ⟨β, hβo⟩) ≫
        eqToHom (ordinalIter_limit F o ho).symm ≫ ordinalLink F o =
      ordinalLink F β ≫
        F.map (colimit.ι (ordinalDiagram F o) (SizeCat.of ⟨β, hβo⟩) ≫
          eqToHom (ordinalIter_limit F o ho).symm) := by
  let p := ordinalPrefix F o
  have hD := ordinalPrefix_limitDiagram_eq F o
  have hagr := ordinalPrefix_agree (ordinalPrefix F β) p le_rfl (le_of_lt hβo)
  have hι : colimit.ι (ordinalDiagram F o) (SizeCat.of ⟨β, hβo⟩) ≫
      eqToHom (ordinalIter_limit F o ho).symm =
      eqToHom hagr.1 ≫ p.hom (le_of_lt hβo) le_rfl :=
    (colimit_ι_congr hD.symm (SizeCat.of ⟨β, hβo⟩)
      (ordinalIter_limit F o ho).symm (p.obj_limit o ho le_rfl).symm).trans
      (congrArg (eqToHom hagr.1 ≫ ·) (p.hom_limit_iota o ho le_rfl β hβo).symm)
  have h1 : colimit.ι (ordinalDiagram F o) (SizeCat.of ⟨β, hβo⟩) ≫
      eqToHom (ordinalIter_limit F o ho).symm ≫ ordinalLink F o =
      (eqToHom hagr.1 ≫ p.hom (le_of_lt hβo) le_rfl) ≫ p.link o le_rfl :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p.link o le_rfl) hι)
  have h2 : (eqToHom hagr.1 ≫ p.hom (le_of_lt hβo) le_rfl) ≫ p.link o le_rfl =
      (ordinalPrefix F β).link β le_rfl ≫
        F.map (eqToHom hagr.1 ≫ p.hom (le_of_lt hβo) le_rfl) := by
    rw [Category.assoc, p.hom_link (le_of_lt hβo) le_rfl, hagr.2.1]
    simp [F.map_comp, eqToHom_map]
  exact h1.trans (h2.trans (congrArg ((ordinalPrefix F β).link β le_rfl ≫ F.map ·) hι.symm))

/-- Adámek's classical initial-algebra theorem: if the connecting link `ordinalLink F α` is an
isomorphism for some ordinal `α`, then `(ordinalIter F α, (ordinalLink F α)⁻¹)` is an initial
`F`-algebra. -/
noncomputable def adamek_initialAlgebra_of_isIso (F : C ⥤ C) [HasColimitsOfSize.{u, u} C]
    (α : Ordinal.{u}) [IsIso (ordinalLink F α)] :
    IsInitial (Endofunctor.Algebra.mk (ordinalIter F α) (inv (ordinalLink F α))) := by
  let p := ordinalPrefix F α
  let IsCoconeAlg (A : Endofunctor.Algebra F) {β : Ordinal.{u}} (hβ : β ≤ α)
      (h : p.obj β hβ ⟶ A.a) : Prop :=
    h = p.link β hβ ≫ F.map h ≫ A.str
  have hrestrict : ∀ (A : Endofunctor.Algebra F) {γ β : Ordinal.{u}} (hγβ : γ ≤ β) (hβ : β ≤ α)
      {h : p.obj β hβ ⟶ A.a}, IsCoconeAlg A hβ h →
      IsCoconeAlg A (hγβ.trans hβ) (p.hom hγβ hβ ≫ h) := by
    intro A γ β hγβ hβ h hh
    dsimp [IsCoconeAlg] at hh ⊢
    calc
      p.hom hγβ hβ ≫ h
        = (p.hom hγβ hβ ≫ p.link β hβ) ≫ F.map h ≫ A.str := by nth_rw 1 [hh]; simp
      _ = p.link γ (hγβ.trans hβ) ≫ F.map (p.hom hγβ hβ ≫ h) ≫ A.str := by
          rw [p.hom_link]; simp [F.map_comp]
  have hunique : ∀ (A : Endofunctor.Algebra F) (β : Ordinal.{u}) (hβ : β ≤ α)
      (h₁ h₂ : p.obj β hβ ⟶ A.a), IsCoconeAlg A hβ h₁ → IsCoconeAlg A hβ h₂ → h₁ = h₂ := by
    intro A β
    induction β using Ordinal.limitRecOn with
    | zero =>
      intro hβ h₁ h₂ _ _
      rw [← Iso.cancel_iso_hom_left (eqToIso p.obj_zero).symm]
      simp only [Iso.symm_hom]; exact initial.hom_ext _ _
    | add_one δ ih =>
      intro hβ h₁ h₂ hh₁ hh₂
      have hδ : δ ≤ δ + 1 := (Order.lt_add_one_iff.mpr le_rfl).le
      have hsucc : ∀ k : p.obj (δ + 1) hβ ⟶ A.a, IsCoconeAlg A hβ k →
          k = eqToHom (p.obj_add_one δ hβ) ≫ F.map (p.hom hδ hβ ≫ k) ≫ A.str := by
        intro k hk; dsimp [IsCoconeAlg] at hk
        nth_rw 1 [hk, p.link_add_one δ hβ, p.hom_add_one δ hβ]
        simp only [F.map_comp, eqToHom_map, Category.assoc]
      rw [hsucc h₁ hh₁, hsucc h₂ hh₂,
        ih (hδ.trans hβ) _ _ (hrestrict A hδ hβ hh₁) (hrestrict A hδ hβ hh₂)]
    | limit o ho ih =>
      intro hβ h₁ h₂ hh₁ hh₂
      rw [← Iso.cancel_iso_hom_left (eqToIso (p.obj_limit o ho hβ)).symm]
      simp only [Iso.symm_hom]
      refine colimit.hom_ext fun ⟨⟨γ, hγo⟩⟩ ↦ ?_
      have hiota : ∀ f : p.obj o hβ ⟶ A.a,
          colimit.ι _ (SizeCat.of (⟨γ, hγo⟩ : { β : Ordinal.{u} // β < o })) ≫
            (eqToIso (p.obj_limit o ho hβ)).inv ≫ f = p.hom (le_of_lt hγo) hβ ≫ f := by
        intro f
        rw [eqToIso.inv, p.hom_limit_iota o ho hβ γ hγo]
        exact (Category.assoc _ _ _).symm
      rw [hiota h₁, hiota h₂]
      exact ih γ hγo _ _ _ (hrestrict A (le_of_lt hγo) hβ hh₁) (hrestrict A (le_of_lt hγo) hβ hh₂)
  let coconeRec (A : Endofunctor.Algebra F) :
      ∀ β : Ordinal.{u}, ∀ hβ : β ≤ α, { h : p.obj β hβ ⟶ A.a // IsCoconeAlg A hβ h } :=
    fun β ↦ Ordinal.limitRecOn β
      (fun _ ↦ by
        refine ⟨eqToHom p.obj_zero ≫ initial.to A.a, ?_⟩
        dsimp [IsCoconeAlg]; rw [p.link_zero]; simp only [Category.assoc]
        congr 1; exact initial.hom_ext _ _)
      (fun δ ih hβ ↦ by
        let hδ := ih ((Order.lt_add_one_iff.mpr le_rfl).le.trans hβ)
        refine ⟨eqToHom (p.obj_add_one δ hβ) ≫ F.map hδ.1 ≫ A.str, ?_⟩
        dsimp [IsCoconeAlg]; rw [p.link_add_one δ hβ]; simp only [Category.assoc]; congr 1
        nth_rw 1 [hδ.2]; simp [F.map_comp, eqToHom_map])
      (fun o ho ih hβ ↦ by
        let D_semi := ordinalPrefixDiagram o
          (fun δ hδo ↦ p.obj δ (le_of_lt (hδo.trans_le hβ)))
          (fun {_ δ} h1 (h3 : δ < o) ↦ p.hom h1 (le_of_lt (h3.trans_le hβ)))
          (fun {_ _ δ} h1 h2 (h3 : δ < o) ↦ p.hom_trans h1 h2 (le_of_lt (h3.trans_le hβ)))
        let c_lim : Cocone D_semi.toFunctor :=
          { pt := A.a
            ι :=
              { app := fun b ↦ (ih b.toVal.1 b.toVal.2 (le_of_lt (b.toVal.2.trans_le hβ))).1
                naturality := fun {x y} f ↦
                  ordinalPrefixDiagram_cocone_naturality D_semi _ _
                    (fun {d b} hlt ↦ hunique A d.1 _ _ _
                      (hrestrict A (le_of_lt hlt) _ (ih b.1 b.2 (le_of_lt (b.2.trans_le hβ))).2)
                      (ih d.1 d.2 (le_of_lt (d.2.trans_le hβ))).2) f } }
        let hlim : p.obj o hβ ⟶ A.a :=
          eqToHom (p.obj_limit o ho hβ) ≫ colimit.desc D_semi.toFunctor c_lim
        refine ⟨hlim, ?_⟩
        dsimp [IsCoconeAlg]
        rw [← Iso.cancel_iso_hom_left (eqToIso (p.obj_limit o ho hβ)).symm]
        simp only [Iso.symm_hom]
        refine colimit.hom_ext fun ⟨⟨γ, hγo⟩⟩ ↦ ?_
        have hiota : ∀ f : p.obj o hβ ⟶ A.a,
            colimit.ι _ (SizeCat.of (⟨γ, hγo⟩ : { β : Ordinal.{u} // β < o })) ≫
              (eqToIso (p.obj_limit o ho hβ)).inv ≫ f = p.hom (le_of_lt hγo) hβ ≫ f := by
          intro f
          rw [eqToIso.inv, p.hom_limit_iota o ho hβ γ hγo]
          exact (Category.assoc _ _ _).symm
        have hγh : p.hom (le_of_lt hγo) hβ ≫ hlim =
            (ih γ hγo (le_of_lt (hγo.trans_le hβ))).1 := by
          have h1 : p.hom (le_of_lt hγo) hβ ≫ hlim =
              (colimit.ι D_semi.toFunctor (SizeCat.of ⟨γ, hγo⟩) ≫
                eqToHom (p.obj_limit o ho hβ).symm) ≫
                eqToHom (p.obj_limit o ho hβ) ≫ colimit.desc D_semi.toFunctor c_lim :=
            congrArg (· ≫ hlim) (p.hom_limit_iota o ho hβ γ hγo)
          have h2 : (colimit.ι D_semi.toFunctor (SizeCat.of ⟨γ, hγo⟩) ≫
                eqToHom (p.obj_limit o ho hβ).symm) ≫
                eqToHom (p.obj_limit o ho hβ) ≫ colimit.desc D_semi.toFunctor c_lim =
              colimit.ι D_semi.toFunctor (SizeCat.of ⟨γ, hγo⟩) ≫
                colimit.desc D_semi.toFunctor c_lim := by
            rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          exact h1.trans (h2.trans (colimit.ι_desc c_lim (SizeCat.of ⟨γ, hγo⟩)))
        rw [hiota hlim, hiota (p.link o hβ ≫ F.map hlim ≫ A.str), hγh,
          (ih γ hγo (le_of_lt (hγo.trans_le hβ))).2, ← hγh]
        simp only [F.map_comp, ← Category.assoc, ← p.hom_link (le_of_lt hγo) hβ]
        rfl)
  refine IsInitial.ofUniqueHom (fun A ↦ ?_) (fun A g ↦ ?_)
  · refine ⟨(coconeRec A α le_rfl).1, ?_⟩
    have h1 : ordinalLink F α ≫ (F.map (coconeRec A α le_rfl).1 ≫ A.str) =
        (coconeRec A α le_rfl).1 := (coconeRec A α le_rfl).2.symm
    exact (IsIso.eq_inv_comp (ordinalLink F α)).mpr h1
  · ext
    have hg : IsCoconeAlg A le_rfl g.f :=
      ((IsIso.eq_inv_comp (ordinalLink F α)).mp g.h).symm
    exact hunique A α le_rfl g.f (coconeRec A α le_rfl).1 hg (coconeRec A α le_rfl).2

/-- If `F` preserves colimits of shape `α` for a limit ordinal `α`, then `i_α` is an
isomorphism. -/
theorem isIso_ordinalLink_of_preservesColimit (F : C ⥤ C) [HasColimitsOfSize.{u, u} C]
    (α : Ordinal.{u}) (ho : Order.IsSuccLimit α)
    [PreservesColimitsOfShape (SizeCat { β : Ordinal.{u} // β < α }) F] :
    IsIso (ordinalLink F α) := by
  let p := ordinalPrefix F α
  let D := (ordinalPrefixDiagram α
    (fun δ hδo ↦ p.obj δ (le_of_lt (hδo.trans_le le_rfl)))
    (fun {_ δ} h1 (h3 : δ < α) ↦ p.hom h1 (le_of_lt (h3.trans_le le_rfl)))
    (fun {_ _ δ} h1 h2 (h3 : δ < α) ↦
      p.hom_trans h1 h2 (le_of_lt (h3.trans_le le_rfl)))).toFunctor
  have hcolimF : IsColimit (F.mapCocone (colimit.cocone D)) :=
    isColimitOfPreserves F (colimit.isColimit D)
  let invLimLink : F.obj (colimit D) ⟶ colimit D :=
    hcolimF.desc
      { pt := colimit D
        ι :=
          { app := fun b ↦
              eqToHom
                (p.obj_add_one b.toVal.1 (le_of_lt (ho.add_one_lt b.toVal.2))).symm ≫
                colimit.ι D (SizeCat.of ⟨b.toVal.1 + 1, ho.add_one_lt b.toVal.2⟩)
            naturality := fun {c b} f ↦ by
              classical
              obtain ⟨⟨c, hc⟩⟩ := c; obtain ⟨⟨b, hb⟩⟩ := b
              by_cases hcb : c = b
              · subst hcb; have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp
              · have hcb' : c < b := lt_of_le_of_ne (by
                  rcases f.down.down with h | h
                  · exact le_of_eq (congrArg Subtype.val h)
                  · exact le_of_lt h) hcb
                have hlt : (⟨c, hc⟩ : { β : Ordinal.{u} // β < α }) < ⟨b, hb⟩ := hcb'
                have hf : f = SizeCat.homOfLt hlt := Subsingleton.elim _ _
                subst hf
                have hc1 : c + 1 < α := ho.add_one_lt hc
                have hb1 : b + 1 < α := ho.add_one_lt hb
                have hlt1 : (⟨c + 1, hc1⟩ : { β : Ordinal.{u} // β < α }) <
                    ⟨b + 1, hb1⟩ := Order.lt_add_one_iff.mpr (Order.add_one_le_of_lt hcb')
                have hcb1 : c + 1 ≤ b + 1 := hlt1.le
                have hnat : F.map (p.hom (le_of_lt hcb') (le_of_lt hb)) ≫
                    eqToHom (p.obj_add_one b (le_of_lt hb1)).symm =
                    eqToHom (p.obj_add_one c (le_of_lt hc1)).symm ≫
                      p.hom hcb1 (le_of_lt hb1) := by
                  rw [← Iso.cancel_iso_hom_left (eqToIso (p.obj_add_one c (le_of_lt hc1)))]
                  simp only [eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
                  rw [← Category.assoc, ← p.succ_hom_link hcb' (le_of_lt hb), Category.assoc,
                    ← p.hom_add_one b (le_of_lt hb1)]
                  exact p.hom_trans _ _ _
                have hw1 : p.hom hcb1 (le_of_lt hb1) ≫ colimit.ι D (SizeCat.of ⟨b + 1, hb1⟩) =
                    colimit.ι D (SizeCat.of ⟨c + 1, hc1⟩) := by
                  have h := colimit.w D (SizeCat.homOfLt hlt1)
                  rw [SemiDiagram.toFunctor_map_homOfLt] at h
                  exact h
                dsimp [Functor.mapCocone]
                rw [Category.comp_id, SemiDiagram.toFunctor_map_homOfLt]
                exact (Category.assoc _ _ _).symm.trans
                  ((congrArg (· ≫ colimit.ι D (SizeCat.of ⟨b + 1, hb1⟩)) hnat).trans
                    ((Category.assoc _ _ _).trans
                      (congrArg (eqToHom (p.obj_add_one c (le_of_lt hc1)).symm ≫ ·) hw1))) } }
  let invLink : F.obj (p.obj α le_rfl) ⟶ p.obj α le_rfl :=
    F.map (eqToHom (p.obj_limit α ho le_rfl)) ≫ invLimLink ≫
      eqToHom (p.obj_limit α ho le_rfl).symm
  have hleft : p.link α le_rfl ≫ invLink = 𝟙 (p.obj α le_rfl) := by
    rw [← Iso.cancel_iso_hom_left (eqToIso (p.obj_limit α ho le_rfl)).symm]
    simp only [Iso.symm_hom]
    refine colimit.hom_ext fun ⟨⟨β, hβα⟩⟩ ↦ ?_
    have hβ1 : β + 1 < α := ho.add_one_lt hβα
    have hβle : β ≤ β + 1 := (Order.lt_add_one_iff.mpr le_rfl).le
    have hiota : ∀ f : p.obj α le_rfl ⟶ p.obj α le_rfl,
        colimit.ι _ (SizeCat.of (⟨β, hβα⟩ : { β : Ordinal.{u} // β < α })) ≫
          (eqToIso (p.obj_limit α ho le_rfl)).inv ≫ f = p.hom (le_of_lt hβα) le_rfl ≫ f := by
      intro f
      rw [eqToIso.inv, p.hom_limit_iota α ho le_rfl β hβα]
      exact (Category.assoc _ _ _).symm
    let ιβ : p.obj β (le_of_lt hβα) ⟶ colimit D := colimit.ι D (SizeCat.of ⟨β, hβα⟩)
    have hstep : F.map (p.hom (le_of_lt hβα) le_rfl) ≫ F.map (eqToHom (p.obj_limit α ho le_rfl)) =
        F.map ιβ := by
      rw [← F.map_comp]
      refine congrArg F.map ?_
      have hι : p.hom (le_of_lt hβα) le_rfl = ιβ ≫ eqToHom (p.obj_limit α ho le_rfl).symm :=
        p.hom_limit_iota α ho le_rfl β hβα
      rw [hι, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hfac : F.map ιβ ≫ invLimLink =
        eqToHom (p.obj_add_one β (le_of_lt hβ1)).symm ≫
          colimit.ι D (SizeCat.of ⟨β + 1, hβ1⟩) :=
      hcolimF.fac _ (SizeCat.of ⟨β, hβα⟩)
    rw [hiota (p.link α le_rfl ≫ invLink), hiota (𝟙 _), Category.comp_id]
    calc
      p.hom (le_of_lt hβα) le_rfl ≫ p.link α le_rfl ≫ invLink
        = (p.hom (le_of_lt hβα) le_rfl ≫ p.link α le_rfl) ≫ invLink :=
          (Category.assoc _ _ _).symm
      _ = p.link β (le_of_lt hβα) ≫
            (F.map (p.hom (le_of_lt hβα) le_rfl) ≫ F.map (eqToHom (p.obj_limit α ho le_rfl))) ≫
            invLimLink ≫ eqToHom (p.obj_limit α ho le_rfl).symm := by
          rw [p.hom_link (le_of_lt hβα) le_rfl]; simp [invLink]
      _ = p.link β (le_of_lt hβα) ≫
            (F.map ιβ ≫ invLimLink) ≫
            eqToHom (p.obj_limit α ho le_rfl).symm := by
          rw [hstep, Category.assoc]
      _ = p.link β (le_of_lt hβα) ≫
            (eqToHom (p.obj_add_one β (le_of_lt hβ1)).symm ≫
              colimit.ι D (SizeCat.of ⟨β + 1, hβ1⟩)) ≫
            eqToHom (p.obj_limit α ho le_rfl).symm :=
          congrArg (fun f ↦ p.link β (le_of_lt hβα) ≫ f ≫
            eqToHom (p.obj_limit α ho le_rfl).symm) hfac
      _ = (p.link β (le_of_lt hβα) ≫ eqToHom (p.obj_add_one β (le_of_lt hβ1)).symm) ≫
            p.hom (le_of_lt hβ1) le_rfl := by
          have h1 : (eqToHom (p.obj_add_one β (le_of_lt hβ1)).symm ≫
              colimit.ι D (SizeCat.of ⟨β + 1, hβ1⟩)) ≫
              eqToHom (p.obj_limit α ho le_rfl).symm =
              eqToHom (p.obj_add_one β (le_of_lt hβ1)).symm ≫
                p.hom (le_of_lt hβ1) le_rfl :=
            (Category.assoc _ _ _).trans
              (congrArg (eqToHom (p.obj_add_one β (le_of_lt hβ1)).symm ≫ ·)
                (p.hom_limit_iota α ho le_rfl (β + 1) hβ1).symm)
          rw [h1, ← Category.assoc]
      _ = p.hom hβle (le_of_lt hβ1) ≫ p.hom (le_of_lt hβ1) le_rfl := by
          rw [← p.hom_add_one]
      _ = p.hom (le_of_lt hβα) le_rfl := p.hom_trans _ _ _
  have hright : invLink ≫ p.link α le_rfl = 𝟙 (F.obj (p.obj α le_rfl)) := by
    rw [← Iso.cancel_iso_hom_left (eqToIso (congrArg F.obj (p.obj_limit α ho le_rfl))).symm]
    simp only [Iso.symm_hom]
    refine hcolimF.hom_ext fun ⟨⟨β, hβα⟩⟩ ↦ ?_
    dsimp [Functor.mapCocone, invLink]
    have hβ1 : β + 1 < α := ho.add_one_lt hβα
    let ιβ : p.obj β (le_of_lt hβα) ⟶ colimit D := colimit.ι D (SizeCat.of ⟨β, hβα⟩)
    let ιβ1 : p.obj (β + 1) (le_of_lt hβ1) ⟶ colimit D := colimit.ι D (SizeCat.of ⟨β + 1, hβ1⟩)
    have hfac : F.map ιβ ≫ invLimLink =
        eqToHom (p.obj_add_one β (le_of_lt hβ1)).symm ≫ ιβ1 :=
      hcolimF.fac _ (SizeCat.of ⟨β, hβα⟩)
    have hι1 : ιβ1 ≫ eqToHom (p.obj_limit α ho le_rfl).symm = p.hom (le_of_lt hβ1) le_rfl :=
      (p.hom_limit_iota α ho le_rfl (β + 1) hβ1).symm
    have hι0 : ιβ ≫ eqToHom (p.obj_limit α ho le_rfl).symm = p.hom (le_of_lt hβα) le_rfl :=
      (p.hom_limit_iota α ho le_rfl β hβα).symm
    have hβle : β ≤ β + 1 := (Order.lt_add_one_iff.mpr le_rfl).le
    change F.map ιβ ≫ (eqToIso (congrArg F.obj (p.obj_limit α ho le_rfl))).inv ≫
        (F.map (eqToHom (p.obj_limit α ho le_rfl)) ≫ invLimLink ≫
          eqToHom (p.obj_limit α ho le_rfl).symm) ≫ p.link α le_rfl =
      F.map ιβ ≫ (eqToIso (congrArg F.obj (p.obj_limit α ho le_rfl))).inv ≫
        𝟙 (F.obj (p.obj α le_rfl))
    simp only [eqToIso.inv, Category.comp_id, Category.assoc]
    calc
      F.map ιβ ≫ eqToHom (congrArg F.obj (p.obj_limit α ho le_rfl)).symm ≫
          F.map (eqToHom (p.obj_limit α ho le_rfl)) ≫ invLimLink ≫
          eqToHom (p.obj_limit α ho le_rfl).symm ≫ p.link α le_rfl
        = (F.map ιβ ≫ invLimLink) ≫
            eqToHom (p.obj_limit α ho le_rfl).symm ≫ p.link α le_rfl := by
          simp [eqToHom_map]
      _ = eqToHom (p.obj_add_one β (le_of_lt hβ1)).symm ≫
            (p.hom (le_of_lt hβ1) le_rfl ≫ p.link α le_rfl) := by
          rw [hfac, Category.assoc, ← Category.assoc ιβ1, hι1]
      _ = eqToHom (p.obj_add_one β (le_of_lt hβ1)).symm ≫
            p.link (β + 1) (le_of_lt hβ1) ≫ F.map (p.hom (le_of_lt hβ1) le_rfl) := by
          rw [p.hom_link]
      _ = F.map (p.link β (le_of_lt hβα)) ≫
            eqToHom (congrArg F.obj (p.obj_add_one β (le_of_lt hβ1))).symm ≫
            F.map (p.hom (le_of_lt hβ1) le_rfl) := by rw [p.link_add_one]; simp
      _ = F.map ((p.link β (le_of_lt hβα) ≫ eqToHom (p.obj_add_one β (le_of_lt hβ1)).symm) ≫
            p.hom (le_of_lt hβ1) le_rfl) := by simp [F.map_comp, eqToHom_map]
      _ = F.map (p.hom hβle (le_of_lt hβ1) ≫ p.hom (le_of_lt hβ1) le_rfl) := by
          rw [← p.hom_add_one]
      _ = F.map ιβ ≫ eqToHom (congrArg F.obj (p.obj_limit α ho le_rfl)).symm := by
          rw [p.hom_trans, ← hι0, F.map_comp, eqToHom_map]
  exact ⟨⟨invLink, hleft, hright⟩⟩

/-- Preserving colimits of shape `SizeCat α.ToType` is equivalent to preserving colimits of shape
`SizeCat { β : Ordinal.{u} // β < α }`. -/
theorem preservesColimitsOfShape_ordinalIio_of_toType (F : C ⥤ C) (α : Ordinal.{u})
    [PreservesColimitsOfShape (SizeCat α.ToType) F] :
    PreservesColimitsOfShape (SizeCat { β : Ordinal.{u} // β < α }) F :=
  preservesColimitsOfShape_of_equiv (ordinalIioSizeCatEquiv α).symm F

/-- Adámek's classical initial-algebra theorem for colimit-preserving endofunctors: if `F`
preserves colimits of shape `α` for a limit ordinal `α`, then `ordinalLink F α` is an isomorphism
and `(ordinalIter F α, (ordinalLink F α)⁻¹)` is an initial `F`-algebra. -/
noncomputable def adamek_initialAlgebra_of_preservesColimit (F : C ⥤ C)
    [HasColimitsOfSize.{u, u} C] (α : Ordinal.{u}) (ho : Order.IsSuccLimit α)
    [PreservesColimitsOfShape (SizeCat { β : Ordinal.{u} // β < α }) F] :
    IsInitial (Endofunctor.Algebra.mk (ordinalIter F α)
      (@inv _ _ _ _ (ordinalLink F α) (isIso_ordinalLink_of_preservesColimit F α ho))) :=
  @adamek_initialAlgebra_of_isIso _ _ F _ α (isIso_ordinalLink_of_preservesColimit F α ho)

/-- Concrete instantiation of Adámek's ordinal-iteration theorem on `Type 0` at `ω`, witnessing
that `HasColimitsOfSize.{0, 0} (Type 0)` suffices directly without universe-level bumping. -/
noncomputable def adamek_initialAlgebra_id_type0 :
    IsInitial (Endofunctor.Algebra.mk (ordinalIter (𝟭 (Type 0)) Ordinal.omega0.{0})
      (@inv _ _ _ _ (ordinalLink (𝟭 (Type 0)) Ordinal.omega0.{0})
        (isIso_ordinalLink_of_preservesColimit (𝟭 (Type 0)) Ordinal.omega0.{0}
          Ordinal.isSuccLimit_omega0))) :=
  adamek_initialAlgebra_of_preservesColimit (𝟭 (Type 0)) Ordinal.omega0.{0}
    Ordinal.isSuccLimit_omega0

end OrdinalIteration

end Papers.arxiv_2105_03252
