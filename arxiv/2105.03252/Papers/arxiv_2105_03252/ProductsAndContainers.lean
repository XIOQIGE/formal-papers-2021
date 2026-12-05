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

public import Papers.arxiv_2105_03252.Size
public import Papers.arxiv_2105_03252.SizedFunctors
public import Papers.arxiv_2105_03252.InflationaryIteration
public import PaperLib.SetTheory.Cardinal.Wisc
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Equalizers
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.Limits.Types.Filtered

/-!
# Equalizers, Products, Limits, and Symmetric Containers of Sized Functors

This module formalizes the limit-closure results and the symmetric-container application from
Section 4 (`content.tex:796-1019`) of Andrew M. Pitts and S. C. Steenkamp, *"Constructing Initial
Algebras Using Inflationary Iteration"* (`arXiv:2105.03252`):

- closure of `Type u`-valued sized functors under equalizers (`isSigmaSized_equalizer`,
  `isSized_equalizer`), via the commutation of filtered `SizeCat κ`-colimits with equalizers in
  `Type u`;
- Theorem 4.13 (``): under `Set.WiscAxiom.{u, u + 1}`, small products of
  `Type u`-valued sized functors are sized (`isSized_prodFunctor`, `isSized_piObj`), proved by
  the paper's constructive double-cover WISC argument (`surjKernel`, `prodColimCan`), together
  with arbitrary small limits via equalizers of products (`isSized_limit`);
- Example 4.14 (``): Gylterud's symmetric containers
  `S_{A,B}(X) = colim_{a ∈ A} X^{B(a)}` (`symContainerDiagram`, `symContainerFunctor`) are sized
  (`isSized_symContainerFunctor`) and admit initial algebras
  (`exists_isInitial_symContainerAlgebra`, `hasInitial_symContainerAlgebra`), illustrated on a
  concrete non-degenerate witness of unordered pairs (`unorderedPairArity`,
  `unorderedPairContainer`).

## Main declarations

- `isSigmaSized_equalizer`, `isSized_equalizer`: equalizers of `Type u`-valued sized functors.
- `prodFunctor`, `prodFunctorIsoPiObj`, `surjKernel`, `prodColimCan`, `isSized_prodFunctor`,
  `isSized_piObj`, `isSized_limit`: small products and small limits of `Type u`-valued sized
  functors via the double-cover WISC construction.
- `powerFunctor`, `symContainerDiagram`, `symContainerFunctor`, `symContainerFunctor_obj_iso`,
  `isSized_powerFunctor`, `isSized_symContainerFunctor`, `exists_isInitial_symContainerAlgebra`,
  `hasInitial_symContainerAlgebra`: symmetric containers are sized and have initial algebras.
- `unorderedPairArity`, `unorderedPairContainer`, `isSized_unorderedPairContainer`,
  `hasInitial_unorderedPairAlgebra`, `unorderedPair_symm`, `unorderedPair_nontrivial`: concrete
  non-degenerate symmetric container witness.

## Source correspondence

- `content.tex`:
  - `content.tex:801-807`: `isSigmaSized_equalizer`, `isSized_equalizer`.
  - `content.tex:807-809`: `isSized_limit`.
  - ``, ``–``: `prodFunctor`,
    `prodFunctorIsoPiObj`, `surjKernel`, `prodColimCan`, `isSized_prodFunctor`, `isSized_piObj`.
  - ``, ``: `powerFunctor`, `symContainerDiagram`,
    `symContainerFunctor`, `symContainerFunctor_obj_iso`, `isSized_powerFunctor`,
    `isSized_symContainerFunctor`, `exists_isInitial_symContainerAlgebra`,
    `hasInitial_symContainerAlgebra`, `unorderedPairArity`, `unorderedPairContainer`.

## Formalization Notes

None.
-/

public section

universe u u₁ v₁

namespace Papers.arxiv_2105_03252

open CategoryTheory CategoryTheory.Limits

section Equalizers

private def eqFunctor {C : Type u₁} [Category.{v₁} C] {F G : C ⥤ Type u} (α β : F ⟶ G) :
    C ⥤ Type u where
  obj X := { y : F.obj X // α.app X y = β.app X y }
  map {X Y} f :=
    TypeCat.ofHom fun y ↦
      ⟨F.map f y.1, by
        have hα := types_congr_hom (α.naturality f) y.1
        have hβ := types_congr_hom (β.naturality f) y.1
        simp only [types_comp_apply] at hα hβ
        rw [hα, hβ, y.2]⟩
  map_id X := by
    ext y
    change F.map (𝟙 X) y.1 = y.1
    simpa only [types_id_apply] using types_congr_hom (F.map_id X) y.1
  map_comp f g := by
    ext y
    change F.map (f ≫ g) y.1 = F.map g (F.map f y.1)
    simpa only [types_comp_apply] using types_congr_hom (F.map_comp f g) y.1

private def eqFunctorFork {C : Type u₁} [Category.{v₁} C] {F G : C ⥤ Type u} (α β : F ⟶ G) :
    Fork α β :=
  Fork.ofι
    ({ app X := TypeCat.ofHom Subtype.val
       naturality _ _ _ := rfl } : eqFunctor α β ⟶ F)
    (by
      ext X y
      exact y.2)

private def isLimitEqFunctorFork {C : Type u₁} [Category.{v₁} C] {F G : C ⥤ Type u}
    (α β : F ⟶ G) : IsLimit (eqFunctorFork α β) :=
  Fork.IsLimit.mk _
    (fun s ↦
      { app X := TypeCat.ofHom fun z ↦
          ⟨s.ι.app X z, by
            have hc := types_congr_hom (NatTrans.congr_app s.condition X) z
            simpa only [NatTrans.comp_app, types_comp_apply] using hc⟩
        naturality {X Y} f := by
          ext z
          apply Subtype.ext
          change s.ι.app Y (s.pt.map f z) = F.map f (s.ι.app X z)
          have hn := types_congr_hom (s.ι.naturality f) z
          simpa only [types_comp_apply] using hn })
    (fun _ ↦ by
      ext X z
      rfl)
    (fun s m hm ↦ by
      ext X z
      apply Subtype.ext
      have h := types_congr_hom (NatTrans.congr_app hm X) z
      change (m.app X z).1 = s.ι.app X z at h
      exact h)

private noncomputable def eqFunctorIsoEqualizer {C : Type u₁} [Category.{v₁} C]
    {F G : C ⥤ Type u} (α β : F ⟶ G) :
    eqFunctor α β ≅ equalizer α β :=
  (limit.isoLimitCone ⟨eqFunctorFork α β, isLimitEqFunctorFork α β⟩).symm

private theorem isSigmaSized_eqFunctor {C : Type u₁} [Category.{v₁} C]
    {F G : C ⥤ Type u} (α β : F ⟶ G) {S₁ S₂ : Signature.{u}}
    (hF : IsSigmaSized S₁ F) (hG : IsSigmaSized S₂ G) :
    IsSigmaSized (S₁.sum S₂) (eqFunctor α β) := by
  intro κ hκ
  obtain ⟨hκ₁, hκ₂⟩ := (isSigFiltered_sum_iff S₁ S₂ κ).mp hκ
  have := hF κ hκ₁
  have := hG κ hκ₂
  refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨?_⟩⟩⟩
  have hcF : IsColimit (F.mapCocone c) := isColimitOfPreserves F hc
  have hcG : IsColimit (G.mapCocone c) := isColimitOfPreserves G hc
  refine Types.FilteredColimit.isColimitOf (D ⋙ eqFunctor α β)
    ((eqFunctor α β).mapCocone c) ?_ ?_
  · intro y
    obtain ⟨i, x, hx⟩ := Types.jointly_surjective_of_isColimit hcF y.1
    have hGeq :
        (G.mapCocone c).ι.app i (α.app (D.obj i) x) =
          (G.mapCocone c).ι.app i (β.app (D.obj i) x) := by
      have hα := types_congr_hom (α.naturality (c.ι.app i)) x
      have hβ := types_congr_hom (β.naturality (c.ι.app i)) x
      simp only [Functor.mapCocone_ι_app, Functor.const_obj_obj, types_comp_apply] at hα hβ ⊢
      have hx' : F.map (c.ι.app i) x = y.1 := hx
      rw [← hα, ← hβ, hx']
      exact y.2
    obtain ⟨k, f, hfk⟩ := (Types.FilteredColimit.isColimit_eq_iff' hcG _ _).mp hGeq
    have heq_k :
        α.app (D.obj k) (F.map (D.map f) x) = β.app (D.obj k) (F.map (D.map f) x) := by
      have hα := types_congr_hom (α.naturality (D.map f)) x
      have hβ := types_congr_hom (β.naturality (D.map f)) x
      simp only [Functor.comp_map, types_comp_apply] at hα hβ hfk
      rw [hα, hβ]
      exact hfk
    refine ⟨k, ⟨F.map (D.map f) x, heq_k⟩, Subtype.ext ?_⟩
    have hw : D.map f ≫ c.ι.app k = c.ι.app i := c.w f
    have hcomp := types_congr_hom (F.map_comp (D.map f) (c.ι.app k)) x
    rw [types_comp_apply] at hcomp
    change y.1 = F.map (c.ι.app k) (F.map (D.map f) x)
    rw [← hcomp, hw]
    exact hx.symm
  · intro i j xi xj hij
    have hF_eq : (F.mapCocone c).ι.app i xi.1 = (F.mapCocone c).ι.app j xj.1 :=
      congrArg Subtype.val hij
    obtain ⟨k, f, g, hfg⟩ := (Types.FilteredColimit.isColimit_eq_iff (D ⋙ F) hcF).mp hF_eq
    exact ⟨k, f, g, Subtype.ext hfg⟩

/-- If `F, G : C ⥤ Type u` are `S₁`-sized and `S₂`-sized respectively, then the equalizer
`equalizer α β` of any parallel pair `α, β : F ⟶ G` is `(S₁.sum S₂)`-sized. -/
theorem isSigmaSized_equalizer {C : Type u₁} [Category.{v₁} C]
    {F G : C ⥤ Type u} (α β : F ⟶ G) {S₁ S₂ : Signature.{u}}
    (hF : IsSigmaSized S₁ F) (hG : IsSigmaSized S₂ G) :
    IsSigmaSized (S₁.sum S₂) (equalizer α β) :=
  (isSigmaSized_eqFunctor α β hF hG).of_natIso (eqFunctorIsoEqualizer α β)

/-- The equalizer `equalizer α β` of any parallel pair `α, β : F ⟶ G` of `Type u`-valued sized
functors is sized. -/
theorem isSized_equalizer {C : Type u₁} [Category.{v₁} C]
    {F G : C ⥤ Type u} (α β : F ⟶ G) (hF : IsSized.{u} F) (hG : IsSized.{u} G) :
    IsSized.{u} (equalizer α β) :=
  let ⟨S₁, h₁⟩ := hF
  let ⟨S₂, h₂⟩ := hG
  ⟨S₁.sum S₂, isSigmaSized_equalizer α β h₁ h₂⟩

end Equalizers

section ProductsAndLimits

/-- Explicit pointwise product functor `c ↦ ∀ x : X, (F x).obj c` for a small family of
`Type u`-valued functors (``). -/
@[expose]
def prodFunctor {C : Type u₁} [Category.{v₁} C] {X : Type u} (F : X → C ⥤ Type u) :
    C ⥤ Type u where
  obj c := ∀ x : X, (F x).obj c
  map f := TypeCat.ofHom fun g x ↦ (F x).map f (g x)
  map_id c := by
    ext g x
    exact types_congr_hom ((F x).map_id c) (g x)
  map_comp f g := by
    ext h x
    exact types_congr_hom ((F x).map_comp f g) (h x)

/-- Object action of `prodFunctor F`. -/
lemma prodFunctor_obj {C : Type u₁} [Category.{v₁} C] {X : Type u} (F : X → C ⥤ Type u) (c : C) :
    (prodFunctor F).obj c = (∀ x : X, (F x).obj c) :=
  rfl

/-- Morphism action of `prodFunctor F` applied pointwise. -/
@[simp]
lemma prodFunctor_map_apply {C : Type u₁} [Category.{v₁} C] {X : Type u}
    (F : X → C ⥤ Type u) {c₁ c₂ : C} (f : c₁ ⟶ c₂) (g : ∀ x : X, (F x).obj c₁) (x : X) :
    (prodFunctor F).map f g x = (F x).map f (g x) :=
  rfl

private def prodFunctorFan {C : Type u₁} [Category.{v₁} C] {X : Type u} (F : X → C ⥤ Type u) :
    Fan F :=
  Fan.mk (prodFunctor F) fun x ↦
    { app _ := TypeCat.ofHom fun g ↦ g x
      naturality _ _ _ := rfl }

private def isLimitProdFunctorFan {C : Type u₁} [Category.{v₁} C] {X : Type u}
    (F : X → C ⥤ Type u) : IsLimit (prodFunctorFan F) :=
  Fan.IsLimit.mk (prodFunctorFan F)
    (fun s ↦
      { app c := TypeCat.ofHom fun z x ↦ (s.proj x).app c z
        naturality {c₁ c₂} f := by
          ext z
          funext x
          change (s.proj x).app c₂ (s.pt.map f z) = (F x).map f ((s.proj x).app c₁ z)
          have hn := types_congr_hom ((s.proj x).naturality f) z
          simpa only [types_comp_apply] using hn })
    (fun _ _ ↦ by
      ext c z
      rfl)
    (fun s m hm ↦ by
      ext c z
      funext x
      have h := types_congr_hom (NatTrans.congr_app (hm x) c) z
      change m.app c z x = (s.proj x).app c z at h
      exact h)

/-- Canonical natural isomorphism between the explicit pointwise product functor `prodFunctor F`
and the categorical product `∏ᶜ F` in `C ⥤ Type u`. -/
noncomputable def prodFunctorIsoPiObj {C : Type u₁} [Category.{v₁} C] {X : Type u}
    (F : X → C ⥤ Type u) :
    prodFunctor F ≅ ∏ᶜ F :=
  (limit.isoLimitCone ⟨prodFunctorFan F, isLimitProdFunctorFan F⟩).symm

/-- The kernel pair `\ker p = { (d₁, d₂) ∈ E × E // p d₁ = p d₂ }` of a function `p : E → X`
(``). -/
abbrev surjKernel {E X : Type u} (p : E → X) : Type u :=
  { z : E × E // p z.1 = p z.2 }

/-- Definitional characterization of `surjKernel`. -/
theorem surjKernel_def {E X : Type u} (p : E → X) :
    surjKernel p = { z : E × E // p z.1 = p z.2 } :=
  rfl

/-- Canonical comparison morphism `colim_{i ∈ κ} (∏_{x ∈ X} F_x(D_i)) ⟶ ∏_{x ∈ X} colim_{i ∈ κ}
F_x(D_i)` (``). -/
noncomputable def prodColimCan {C : Type u₁} [Category.{v₁} C] {κ : Size.{u}}
    {X : Type u} (F : X → C ⥤ Type u) (D : SizeCat κ ⥤ C) :
    colimit (D ⋙ prodFunctor F) ⟶ (∀ x : X, colimit (D ⋙ F x)) :=
  colimit.desc (D ⋙ prodFunctor F)
    { pt := ∀ x : X, colimit (D ⋙ F x)
      ι :=
        { app i := TypeCat.ofHom fun f x ↦ colimit.ι (D ⋙ F x) i (f x)
          naturality {i j} h := by
            ext f
            funext x
            change colimit.ι (D ⋙ F x) j ((F x).map (D.map h) (f x)) =
              colimit.ι (D ⋙ F x) i (f x)
            have hw := types_congr_hom (colimit.w (D ⋙ F x) h) (f x)
            simpa only [Functor.comp_map, types_comp_apply] using hw } }

/-- Evaluation of `prodColimCan` on colimit cocone injections (``). -/
theorem prodColimCan_ι_apply {C : Type u₁} [Category.{v₁} C] {κ : Size.{u}}
    {X : Type u} (F : X → C ⥤ Type u) (D : SizeCat κ ⥤ C)
    (i : SizeCat κ) (f : (D ⋙ prodFunctor F).obj i) (x : X) :
    prodColimCan F D (colimit.ι (D ⋙ prodFunctor F) i f) x =
      colimit.ι (D ⋙ F x) i (f x) := by
  dsimp only [prodColimCan]
  rw [← types_comp_apply, colimit.ι_desc]
  rfl

private lemma colimit_ι_eq_iff_strict {κ : Size.{u}} (G : SizeCat κ ⥤ Type u)
    {i i' : κ} {d : G.obj (SizeCat.of i)} {d' : G.obj (SizeCat.of i')} :
    colimit.ι G (SizeCat.of i) d = colimit.ι G (SizeCat.of i') d' ↔
      ∃ (j : κ) (hij : i < j) (hi'j : i' < j),
        G.map (SizeCat.homOfLt hij) d = G.map (SizeCat.homOfLt hi'j) d' := by
  rw [Types.FilteredColimit.colimit_eq_iff]
  constructor
  · rintro ⟨k, f, g, hfg⟩
    let j : κ := κ.succ k.toVal
    have hkj : k.toVal < j := κ.lt_succ k.toVal
    have hij : i < j := match f.down.down with
      | Or.inl h => by dsimp at h; rwa [h]
      | Or.inr h => κ.lt_trans h hkj
    have hi'j : i' < j := match g.down.down with
      | Or.inl h => by dsimp at h; rwa [h]
      | Or.inr h => κ.lt_trans h hkj
    refine ⟨j, hij, hi'j, ?_⟩
    have hfh : f ≫ SizeCat.homOfLt hkj = SizeCat.homOfLt hij := Subsingleton.elim _ _
    have hgh : g ≫ SizeCat.homOfLt hkj = SizeCat.homOfLt hi'j := Subsingleton.elim _ _
    rw [← hfh, ← hgh, G.map_comp, G.map_comp]
    simp only [types_comp_apply]
    exact congrArg (G.map (SizeCat.homOfLt hkj)) hfg
  · rintro ⟨j, hij, hi'j, h⟩
    exact ⟨SizeCat.of j, SizeCat.homOfLt hij, SizeCat.homOfLt hi'j, h⟩

private lemma map_homOfLt_trans {κ : Size.{u}}
    (G : SizeCat κ ⥤ Type u) {i j k : κ} (hij : i < j) (hjk : j < k) (d : G.obj (SizeCat.of i)) :
    G.map (SizeCat.homOfLt (κ.lt_trans hij hjk)) d =
      G.map (SizeCat.homOfLt hjk) (G.map (SizeCat.homOfLt hij) d) := by
  have hcomp : SizeCat.homOfLt hij ≫ SizeCat.homOfLt hjk =
      SizeCat.homOfLt (κ.lt_trans hij hjk) := Subsingleton.elim _ _
  rw [← hcomp, G.map_comp]
  rfl

private lemma colimit_ι_cast_eq {C : Type u₁} [Category.{v₁} C] {κ : Size.{u}}
    {X : Type u} (F : X → C ⥤ Type u) (D : SizeCat κ ⥤ C)
    (g : ∀ x : X, colimit (D ⋙ F x)) (j : κ)
    {x₁ x₂ : X} (hx : x₁ = x₂)
    {a₁ : (F x₁).obj (D.obj (SizeCat.of j))}
    {a₂ : (F x₂).obj (D.obj (SizeCat.of j))}
    (h₁ : g x₁ = colimit.ι (D ⋙ F x₁) (SizeCat.of j) a₁)
    (h₂ : g x₂ = colimit.ι (D ⋙ F x₂) (SizeCat.of j) a₂) :
    colimit.ι (D ⋙ F x₂) (SizeCat.of j) (hx ▸ a₁) =
      colimit.ι (D ⋙ F x₂) (SizeCat.of j) a₂ := by
  subst hx
  exact h₁.symm.trans h₂

private lemma map_cast_eq {C : Type u₁} [Category.{v₁} C]
    {X : Type u} (F : X → C ⥤ Type u) {c₁ c₂ : C} (m : c₁ ⟶ c₂)
    {x₁ x₂ : X} (hx : x₁ = x₂) (a : (F x₁).obj c₁) :
    (F x₂).map m (hx ▸ a) = hx ▸ ((F x₁).map m a) := by
  subst hx
  rfl

private lemma cast_trans_eq {X : Type u} {P : X → Type u} {x₁ x₂ x : X}
    (h₁ : x₁ = x) (h₂ : x₂ = x) (a₁ : P x₁) (a₂ : P x₂)
    (heq : (h₁.trans h₂.symm) ▸ a₁ = a₂) :
    h₁ ▸ a₁ = h₂ ▸ a₂ := by
  subst h₁
  subst h₂
  exact heq

private lemma colimit_ι_eq_of_cast {C : Type u₁} [Category.{v₁} C] {κ : Size.{u}}
    {X : Type u} (F : X → C ⥤ Type u) (D : SizeCat κ ⥤ C)
    (g : ∀ x : X, colimit (D ⋙ F x)) (k : κ)
    {x₁ x₂ : X} (hx : x₁ = x₂)
    {a : (F x₁).obj (D.obj (SizeCat.of k))} {b : (F x₂).obj (D.obj (SizeCat.of k))}
    (hb : hx ▸ a = b)
    (hg : g x₁ = colimit.ι (D ⋙ F x₁) (SizeCat.of k) a) :
    colimit.ι (D ⋙ F x₂) (SizeCat.of k) b = g x₂ := by
  subst hx
  subst hb
  exact hg.symm

private theorem prodColimCan_injective {C : Type u₁} [Category.{v₁} C] {κ : Size.{u}}
    {X C_W : Type u} {E : C_W → Type u}
    (hW : Set.IsWiscFor.{u, u + 1} X E) (hκW : IsSigFiltered ⟨C_W, E⟩ κ)
    (F : X → C ⥤ Type u) (D : SizeCat κ ⥤ C) :
    Function.Injective (prodColimCan F D) := by
  intro u₁ u₂ heq
  obtain ⟨⟨i⟩, f, rfl⟩ := Types.jointly_surjective' u₁
  obtain ⟨⟨i'⟩, f', rfl⟩ := Types.jointly_surjective' u₂
  have hpoint : ∀ x : X,
      ∃ (j : κ) (hij : i < j) (hi'j : i' < j),
        (D ⋙ F x).map (SizeCat.homOfLt hij) (f x) =
          (D ⋙ F x).map (SizeCat.homOfLt hi'j) (f' x) := by
    intro x
    have hx := congrFun heq x
    rw [prodColimCan_ι_apply, prodColimCan_ι_apply] at hx
    exact (colimit_ι_eq_iff_strict (D ⋙ F x)).mp hx
  let Y : Type u :=
    (x : X) × { j : κ // ∃ (hij : i < j) (hi'j : i' < j),
      (D ⋙ F x).map (SizeCat.homOfLt hij) (f x) =
        (D ⋙ F x).map (SizeCat.homOfLt hi'j) (f' x) }
  have hπ : Function.Surjective (fun y : Y ↦ y.1) := by
    intro x
    obtain ⟨j, hij, hi'j, hj⟩ := hpoint x
    exact ⟨⟨x, ⟨j, hij, hi'j, hj⟩⟩, rfl⟩
  have hW_u : Set.IsWiscFor.{u, u} X E := hW.of_univLE
  obtain ⟨c, s, hs⟩ := hW_u Y (fun y : Y ↦ y.1) hπ
  let p : E c → X := fun z ↦ (s z).1
  let q : E c → κ := fun z ↦ (s z).2.1
  obtain ⟨j₀, hj₀⟩ := hκW c q
  let j : κ := κ.sup j₀ (κ.sup i i')
  have hj₀j : j₀ < j := κ.left_lt_sup j₀ (κ.sup i i')
  have hij : i < j := κ.lt_trans (κ.left_lt_sup i i') (κ.right_lt_sup j₀ (κ.sup i i'))
  have hi'j : i' < j := κ.lt_trans (κ.right_lt_sup i i') (κ.right_lt_sup j₀ (κ.sup i i'))
  refine (colimit_ι_eq_iff_strict (D ⋙ prodFunctor F)).mpr ⟨j, hij, hi'j, ?_⟩
  funext x
  obtain ⟨z, rfl⟩ := hs x
  obtain ⟨hiq, hi'q, hqz⟩ := (s z).2.2
  have hqj : q z < j := κ.lt_trans (hj₀ z) hj₀j
  have h1 : (D ⋙ F (p z)).map (SizeCat.homOfLt hij) (f (p z)) =
      (D ⋙ F (p z)).map (SizeCat.homOfLt hqj)
        ((D ⋙ F (p z)).map (SizeCat.homOfLt hiq) (f (p z))) := by
    simpa only [Subsingleton.elim (SizeCat.homOfLt (κ.lt_trans hiq hqj)) (SizeCat.homOfLt hij)]
      using map_homOfLt_trans (D ⋙ F (p z)) hiq hqj (f (p z))
  have h2 : (D ⋙ F (p z)).map (SizeCat.homOfLt hi'j) (f' (p z)) =
      (D ⋙ F (p z)).map (SizeCat.homOfLt hqj)
        ((D ⋙ F (p z)).map (SizeCat.homOfLt hi'q) (f' (p z))) := by
    simpa only [Subsingleton.elim (SizeCat.homOfLt (κ.lt_trans hi'q hqj)) (SizeCat.homOfLt hi'j)]
      using map_homOfLt_trans (D ⋙ F (p z)) hi'q hqj (f' (p z))
  change (D ⋙ F (p z)).map (SizeCat.homOfLt hij) (f (p z)) =
    (D ⋙ F (p z)).map (SizeCat.homOfLt hi'j) (f' (p z))
  rw [h1, h2, hqz]

private theorem prodColimCan_surjective {C : Type u₁} [Category.{v₁} C] {κ : Size.{u}}
    {X C_W C_W' : Type u} {E : C_W → Type u} {E' : C_W' → Type u}
    (hW : Set.IsWiscFor.{u, u + 1} X E)
    (hW' : ∀ (c : C_W) (p : E c → X), Function.Surjective p →
      Set.IsWiscFor.{u, u + 1} (surjKernel p) E')
    (hκW : IsSigFiltered ⟨C_W, E⟩ κ) (hκW' : IsSigFiltered ⟨C_W', E'⟩ κ)
    (F : X → C ⥤ Type u) (D : SizeCat κ ⥤ C) :
    Function.Surjective (prodColimCan F D) := by
  intro g
  let Y₁ : Type u :=
    (x : X) × (i : κ) × { d : (F x).obj (D.obj (SizeCat.of i)) //
      g x = colimit.ι (D ⋙ F x) (SizeCat.of i) d }
  have hπ₁ : Function.Surjective (fun y : Y₁ ↦ y.1) := by
    intro x
    obtain ⟨⟨i⟩, d, hd⟩ := Types.jointly_surjective' (g x)
    exact ⟨⟨x, i, ⟨d, hd.symm⟩⟩, rfl⟩
  have hW_u : Set.IsWiscFor.{u, u} X E := hW.of_univLE
  obtain ⟨c, s₁, hp⟩ := hW_u Y₁ (fun y : Y₁ ↦ y.1) hπ₁
  let p : E c → X := fun z ↦ (s₁ z).1
  let q₁ : E c → κ := fun z ↦ (s₁ z).2.1
  let q₂ : ∀ z : E c, (F (p z)).obj (D.obj (SizeCat.of (q₁ z))) := fun z ↦ (s₁ z).2.2.1
  have hq : ∀ z : E c, g (p z) = colimit.ι (D ⋙ F (p z)) (SizeCat.of (q₁ z)) (q₂ z) :=
    fun z ↦ (s₁ z).2.2.2
  obtain ⟨j, hj⟩ := hκW c q₁
  let q' : ∀ z : E c, (F (p z)).obj (D.obj (SizeCat.of j)) :=
    fun z ↦ (F (p z)).map (D.map (SizeCat.homOfLt (hj z))) (q₂ z)
  have hq' : ∀ z : E c, g (p z) = colimit.ι (D ⋙ F (p z)) (SizeCat.of j) (q' z) := by
    intro z
    rw [hq z]
    exact Types.colimit_sound (SizeCat.homOfLt (hj z)) rfl
  let Y₂ : Type u :=
    (w : surjKernel p) × { k : κ // ∃ hjk : j < k,
      (F (p w.1.2)).map (D.map (SizeCat.homOfLt hjk)) (w.2 ▸ q' w.1.1) =
        (F (p w.1.2)).map (D.map (SizeCat.homOfLt hjk)) (q' w.1.2) }
  have hπ₂ : Function.Surjective (fun y : Y₂ ↦ y.1) := by
    intro w
    have hcol : colimit.ι (D ⋙ F (p w.1.2)) (SizeCat.of j) (w.2 ▸ q' w.1.1) =
        colimit.ι (D ⋙ F (p w.1.2)) (SizeCat.of j) (q' w.1.2) :=
      colimit_ι_cast_eq F D g j w.2 (hq' w.1.1) (hq' w.1.2)
    obtain ⟨k, hjk, _, hk⟩ := (colimit_ι_eq_iff_strict (D ⋙ F (p w.1.2))).mp hcol
    exact ⟨⟨w, ⟨k, hjk, hk⟩⟩, rfl⟩
  have hW'_u : Set.IsWiscFor.{u, u} (surjKernel p) E' := (hW' c p hp).of_univLE
  obtain ⟨c', s₂, hp'⟩ := hW'_u Y₂ (fun y : Y₂ ↦ y.1) hπ₂
  obtain ⟨k₀, hk₀⟩ := hκW' c' (fun z'' ↦ (s₂ z'').2.1)
  let k : κ := κ.sup j k₀
  have hjk : j < k := κ.left_lt_sup j k₀
  have hk₀k : k₀ < k := κ.right_lt_sup j k₀
  let q'' : ∀ z : E c, (F (p z)).obj (D.obj (SizeCat.of k)) :=
    fun z ↦ (F (p z)).map (D.map (SizeCat.homOfLt hjk)) (q' z)
  have hq'' : ∀ z : E c, g (p z) = colimit.ι (D ⋙ F (p z)) (SizeCat.of k) (q'' z) := by
    intro z
    rw [hq' z]
    exact Types.colimit_sound (SizeCat.homOfLt hjk) rfl
  have hcompat : ∀ w : surjKernel p, w.2 ▸ q'' w.1.1 = q'' w.1.2 := by
    intro w
    obtain ⟨z'', hz''⟩ := hp' w
    dsimp only [Function.comp_apply] at hz''
    subst hz''
    obtain ⟨hjk', heq'⟩ := (s₂ z'').2.2
    have hk'k : (s₂ z'').2.1 < k := κ.lt_trans (hk₀ z'') hk₀k
    have hL := map_homOfLt_trans (D ⋙ F (p (s₂ z'').1.1.2)) hjk' hk'k
      ((s₂ z'').1.2 ▸ q' (s₂ z'').1.1.1)
    have hR := map_homOfLt_trans (D ⋙ F (p (s₂ z'').1.1.2)) hjk' hk'k (q' (s₂ z'').1.1.2)
    dsimp only [q'']
    rw [← map_cast_eq F (D.map (SizeCat.homOfLt hjk)) (s₂ z'').1.2 (q' (s₂ z'').1.1.1)]
    have hsub : SizeCat.homOfLt (κ.lt_trans hjk' hk'k) = SizeCat.homOfLt hjk :=
      Subsingleton.elim _ _
    change (D ⋙ F (p (s₂ z'').1.1.2)).map (SizeCat.homOfLt hjk) _ =
      (D ⋙ F (p (s₂ z'').1.1.2)).map (SizeCat.homOfLt hjk) _
    rw [← hsub, hL, hR]
    exact congrArg ((D ⋙ F (p (s₂ z'').1.1.2)).map (SizeCat.homOfLt hk'k)) heq'
  let Φ' (x : X) (d : (F x).obj (D.obj (SizeCat.of k))) : Prop :=
    ∃ (z : E c) (hz : p z = x), hz ▸ q'' z = d
  have hΦ' : ∀ x : X, ∃! d : (F x).obj (D.obj (SizeCat.of k)), Φ' x d := by
    intro x
    obtain ⟨z₀, hz₀⟩ := hp x
    refine ⟨hz₀ ▸ q'' z₀, ⟨z₀, hz₀, rfl⟩, ?_⟩
    rintro d ⟨z, hz, rfl⟩
    let w : surjKernel p := ⟨(z, z₀), hz.trans hz₀.symm⟩
    exact cast_trans_eq (P := fun x ↦ (F x).obj (D.obj (SizeCat.of k)))
      hz hz₀ (q'' z) (q'' z₀) (hcompat w)
  let f : (D ⋙ prodFunctor F).obj (SizeCat.of k) := fun x ↦ Classical.choose (hΦ' x).exists
  have hf : ∀ x : X, Φ' x (f x) := fun x ↦ Classical.choose_spec (hΦ' x).exists
  refine ⟨colimit.ι (D ⋙ prodFunctor F) (SizeCat.of k) f, ?_⟩
  funext x
  rw [prodColimCan_ι_apply]
  obtain ⟨z, hz, hdz⟩ := hf x
  exact colimit_ι_eq_of_cast F D g k hz hdz (hq'' z)

/-- Assuming `Set.WiscAxiom.{u, u + 1}`, the explicit pointwise product `prodFunctor F` of any
small family `(F x : C ⥤ Type u)_{x : X}` of sized functors is sized (``). -/
theorem isSized_prodFunctor (hwisc : Set.WiscAxiom.{u, u + 1})
    {C : Type u₁} [Category.{v₁} C] {X : Type u}
    (F : X → C ⥤ Type u) (hF : ∀ x : X, IsSized.{u} (F x)) :
    IsSized.{u} (prodFunctor F) := by
  obtain ⟨S, hS⟩ := isSigmaSized_family_of_wisc hwisc F hF
  obtain ⟨C_W, E, hW⟩ := hwisc X
  let I : Type u := (c : C_W) × { p : E c → X // Function.Surjective p }
  obtain ⟨C_W', E', hW'⟩ := exists_uniform_isWiscFor hwisc (fun cp : I ↦ surjKernel cp.2.1)
  refine ⟨S.sum ((Signature.mk C_W E).sum (Signature.mk C_W' E')), fun κ hκ ↦ ?_⟩
  obtain ⟨hκS, hκWW'⟩ := (isSigFiltered_sum_iff S _ κ).mp hκ
  obtain ⟨hκW, hκW'⟩ := (isSigFiltered_sum_iff ⟨C_W, E⟩ ⟨C_W', E'⟩ κ).mp hκWW'
  refine ⟨fun {D} ↦ PreservesColimit.mk' fun hcol ↦ ?_⟩
  have : HasColimit D := hcol
  have hbij : Function.Bijective (prodColimCan F D) :=
    ⟨prodColimCan_injective hW hκW F D,
     prodColimCan_surjective hW (fun c p hp ↦ hW' ⟨c, ⟨p, hp⟩⟩) hκW hκW' F D⟩
  have : IsIso (prodColimCan F D) := (isIso_iff_bijective (prodColimCan F D)).mpr hbij
  have hpres : ∀ x : X, PreservesColimit D (F x) := fun x ↦ (hS x κ hκS).preservesColimit
  let eProd : (∀ x : X, colimit (D ⋙ F x)) ≅ (∀ x : X, (F x).obj (colimit D)) :=
    (Equiv.piCongrRight fun x ↦
      have := hpres x
      (preservesColimitIso (F x) D).symm.toEquiv).toIso
  let eAll : colimit (D ⋙ prodFunctor F) ≅ (prodFunctor F).obj (colimit D) :=
    asIso (prodColimCan F D) ≪≫ eProd
  have heq : eAll.hom = colimit.post D (prodFunctor F) := by
    apply colimit.hom_ext
    intro i
    rw [colimit.ι_post]
    ext f
    funext x
    have := hpres x
    have hinv := types_congr_hom (ι_preservesColimitIso_inv (F x) D i) (f x)
    change (preservesColimitIso (F x) D).inv
        (prodColimCan F D (colimit.ι (D ⋙ prodFunctor F) i f) x) =
      (F x).map (colimit.ι D i) (f x)
    rw [prodColimCan_ι_apply]
    simpa only [types_comp_apply] using hinv
  have : IsIso (colimit.post D (prodFunctor F)) := by
    rw [← heq]
    infer_instance
  exact preservesColimit_of_isIso_post (F := D) (G := prodFunctor F)

/-- Categorical product form of ``: assuming `Set.WiscAxiom.{u, u + 1}`, the
categorical product `∏ᶜ F` in `C ⥤ Type u` of any small family of sized functors is sized. -/
theorem isSized_piObj (hwisc : Set.WiscAxiom.{u, u + 1})
    {C : Type u₁} [Category.{v₁} C] {X : Type u}
    (F : X → C ⥤ Type u) (hF : ∀ x : X, IsSized.{u} (F x)) :
    IsSized.{u} (∏ᶜ F) :=
  (isSized_prodFunctor hwisc F hF).of_natIso (prodFunctorIsoPiObj F)

/-- Closure of `Type u`-valued sized functors under arbitrary small limits, obtained by
expressing `limit F` as an equalizer of small products. -/
theorem isSized_limit (hwisc : Set.WiscAxiom.{u, u + 1})
    {J : Type u} [Category.{u} J] {C : Type u₁} [Category.{v₁} C]
    (F : J ⥤ C ⥤ Type u) (hF : ∀ j : J, IsSized.{u} (F.obj j)) :
    IsSized.{u} (limit F) := by
  let s : (∏ᶜ F.obj) ⟶ (∏ᶜ fun f : Σ p : J × J, p.1 ⟶ p.2 ↦ F.obj f.1.2) :=
    Pi.lift fun f ↦ Pi.π F.obj f.1.1 ≫ F.map f.2
  let t : (∏ᶜ F.obj) ⟶ (∏ᶜ fun f : Σ p : J × J, p.1 ⟶ p.2 ↦ F.obj f.1.2) :=
    Pi.lift fun f ↦ Pi.π F.obj f.1.2
  have hs : ∀ f : Σ p : J × J, p.1 ⟶ p.2,
      s ≫ (limit.cone (Discrete.functor fun f : Σ p : J × J, p.1 ⟶ p.2 ↦ F.obj f.1.2)).π.app ⟨f⟩ =
        (limit.cone (Discrete.functor F.obj)).π.app ⟨f.1.1⟩ ≫ F.map f.2 := by
    intro f
    simp [s, Pi.π]
  have ht : ∀ f : Σ p : J × J, p.1 ⟶ p.2,
      t ≫ (limit.cone (Discrete.functor fun f : Σ p : J × J, p.1 ⟶ p.2 ↦ F.obj f.1.2)).π.app ⟨f⟩ =
        (limit.cone (Discrete.functor F.obj)).π.app ⟨f.1.2⟩ := by
    intro f
    simp [t, Pi.π]
  have hlim : IsLimit (HasLimitOfHasProductsOfHasEqualizers.buildLimit s t hs ht
      (limit.cone (parallelPair s t))) :=
    HasLimitOfHasProductsOfHasEqualizers.buildIsLimit s t hs ht
      (limit.isLimit _) (limit.isLimit _) (limit.isLimit _)
  have e : equalizer s t ≅ limit F := (limit.isoLimitCone ⟨_, hlim⟩).symm
  have h₁ : IsSized.{u} (∏ᶜ F.obj) := isSized_piObj hwisc F.obj hF
  have h₂ : IsSized.{u} (∏ᶜ fun f : Σ p : J × J, p.1 ⟶ p.2 ↦ F.obj f.1.2) :=
    isSized_piObj hwisc (fun f : Σ p : J × J, p.1 ⟶ p.2 ↦ F.obj f.1.2) (fun f ↦ hF f.1.2)
  exact (isSized_equalizer s t h₁ h₂).of_natIso e

end ProductsAndLimits

section SymmetricContainers

/-- The `K`-fold power endofunctor `X ↦ (K → X)` on `Type u`, realized as the constant `K`-indexed
product of the identity functor `𝟭 (Type u)`. -/
@[expose]
def powerFunctor (K : Type u) : Type u ⥤ Type u :=
  prodFunctor (fun _ : K ↦ 𝟭 (Type u))

/-- Under `Set.WiscAxiom.{u, u + 1}`, the power endofunctor `X ↦ (K → X)` is sized for every small
type `K : Type u` (``). -/
theorem isSized_powerFunctor (hwisc : Set.WiscAxiom.{u, u + 1}) (K : Type u) :
    IsSized.{u} (powerFunctor K) :=
  isSized_prodFunctor hwisc (fun _ : K ↦ 𝟭 (Type u)) (fun _ ↦ IsSized.id (Type u))

/-- The diagram `a ↦ (X ↦ (B.obj a → X))` associated to a symmetric container `(A, B)` where
`[Groupoid.{u} A]` and `B : A ⥤ Type u` (``). Morphisms `f : a ⟶ b` act
covariantly on functions `B.obj a → X` via precomposition with `B.map (Groupoid.inv f)`. -/
@[expose]
def symContainerDiagram {A : Type u} [Groupoid.{u} A] (B : A ⥤ Type u) :
    A ⥤ Type u ⥤ Type u where
  obj a := powerFunctor (B.obj a)
  map {a b} f :=
    { app X := TypeCat.ofHom fun φ y ↦ φ (B.map (Groupoid.inv f) y)
      naturality {X Y} g := by
        ext φ
        funext y
        rfl }
  map_id a := by
    ext X φ
    funext y
    have hinv : Groupoid.inv (𝟙 a) = 𝟙 a := by
      rw [Groupoid.inv_eq_inv, IsIso.inv_id]
    have hid := types_congr_hom (B.map_id a) y
    change φ (B.map (Groupoid.inv (𝟙 a)) y) = φ y
    rw [hinv, hid]
    rfl
  map_comp {a b c} f g := by
    ext X φ
    funext y
    have hinv : Groupoid.inv (f ≫ g) = Groupoid.inv g ≫ Groupoid.inv f := by
      rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, IsIso.inv_comp]
    have hcomp := types_congr_hom (B.map_comp (Groupoid.inv g) (Groupoid.inv f)) y
    change φ (B.map (Groupoid.inv (f ≫ g)) y) =
      φ (B.map (Groupoid.inv f) (B.map (Groupoid.inv g) y))
    rw [hinv, hcomp]
    rfl

/-- Object action of `symContainerDiagram B`. -/
lemma symContainerDiagram_obj {A : Type u} [Groupoid.{u} A] (B : A ⥤ Type u) (a : A) :
    (symContainerDiagram B).obj a = powerFunctor (B.obj a) :=
  rfl

/-- Morphism action of `symContainerDiagram B` applied pointwise. -/
@[simp]
lemma symContainerDiagram_map_app_apply {A : Type u} [Groupoid.{u} A] (B : A ⥤ Type u)
    {a b : A} (f : a ⟶ b) (X : Type u) (φ : B.obj a → X) (y : B.obj b) :
    ((symContainerDiagram B).map f).app X φ y = φ (B.map (Groupoid.inv f) y) :=
  rfl

/-- Gylterud's symmetric container endofunctor `S_{A,B}(X) = colim_{a ∈ A} X^{B(a)}`
(``). -/
noncomputable def symContainerFunctor {A : Type u} [Groupoid.{u} A] (B : A ⥤ Type u) :
    Type u ⥤ Type u :=
  colimit (symContainerDiagram B)

/-- Pointwise colimit characterization `S_{A,B}(X) ≅ colim_{a ∈ A} X^{B(a)}`
(``). -/
noncomputable def symContainerFunctor_obj_iso {A : Type u} [Groupoid.{u} A] (B : A ⥤ Type u)
    (X : Type u) :
    (symContainerFunctor B).obj X ≅
      colimit (symContainerDiagram B ⋙ (evaluation (Type u) (Type u)).obj X) :=
  colimitObjIsoColimitCompEvaluation (symContainerDiagram B) X

/-- Under `Set.WiscAxiom.{u, u + 1}`, every symmetric container endofunctor
`symContainerFunctor B` is sized (``). -/
theorem isSized_symContainerFunctor (hwisc : Set.WiscAxiom.{u, u + 1})
    {A : Type u} [Groupoid.{u} A] (B : A ⥤ Type u) :
    IsSized.{u} (symContainerFunctor B) :=
  isSized_colimit hwisc (symContainerDiagram B) (fun a ↦ isSized_powerFunctor hwisc (B.obj a))

/-- Under `Set.WiscAxiom.{u, u + 1}`, every symmetric container endofunctor
`symContainerFunctor B` admits an initial algebra constructed via inflationary iteration over
`plumpSize S` (``). -/
theorem exists_isInitial_symContainerAlgebra (hwisc : Set.WiscAxiom.{u, u + 1})
    {A : Type u} [Groupoid.{u} A] (B : A ⥤ Type u) :
    ∃ I : Endofunctor.Algebra (symContainerFunctor B), Nonempty (IsInitial I) := by
  obtain ⟨S, hS⟩ := isSized_symContainerFunctor hwisc B
  have : PreservesColimitsOfShape (SizeCat (plumpSize S)) (symContainerFunctor B) :=
    hS (plumpSize S) (isSigFiltered_plumpSize S)
  exact ⟨inflIterAlgebra (plumpSize S) (symContainerFunctor B),
    ⟨isInitial_inflIterAlgebra (plumpSize S) (symContainerFunctor B)⟩⟩

/-- Under `Set.WiscAxiom.{u, u + 1}`, the category of algebras of any symmetric container
`symContainerFunctor B` has an initial object (``). -/
theorem hasInitial_symContainerAlgebra (hwisc : Set.WiscAxiom.{u, u + 1})
    {A : Type u} [Groupoid.{u} A] (B : A ⥤ Type u) :
    HasInitial (Endofunctor.Algebra (symContainerFunctor B)) := by
  obtain ⟨_, ⟨hI⟩⟩ := exists_isInitial_symContainerAlgebra hwisc B
  exact hI.hasInitial

section UnorderedPairWitness

/-- Arity functor `SingleObj (Equiv.Perm (Fin 2)) ⥤ Type 0` for the symmetric container of
unordered pairs, assigning the 2-element arity `Fin 2` with the canonical `S₂`-action. -/
@[expose]
def unorderedPairArity : SingleObj (Equiv.Perm (Fin 2)) ⥤ Type 0 where
  obj _ := Fin 2
  map σ := TypeCat.ofHom fun i ↦ Equiv.toFun σ i
  map_id _ := by
    ext i
    rfl
  map_comp σ τ := by
    ext i
    rfl

/-- Object action of `unorderedPairArity`. -/
lemma unorderedPairArity_obj (a : SingleObj (Equiv.Perm (Fin 2))) :
    unorderedPairArity.obj a = Fin 2 :=
  rfl

/-- Morphism action of `unorderedPairArity` applied pointwise. -/
@[simp]
lemma unorderedPairArity_map_apply {a b : SingleObj (Equiv.Perm (Fin 2))} (σ : a ⟶ b)
    (i : Fin 2) :
    unorderedPairArity.map σ i = Equiv.toFun σ i :=
  rfl

/-- The symmetric container endofunctor of unordered pairs `X ↦ X² / S₂`. -/
noncomputable def unorderedPairContainer : Type 0 ⥤ Type 0 :=
  symContainerFunctor unorderedPairArity

/-- The unordered-pair symmetric container is sized (using `Set.wiscAxiom_of_classical`). -/
theorem isSized_unorderedPairContainer : IsSized.{0} unorderedPairContainer :=
  isSized_symContainerFunctor Set.wiscAxiom_of_classical.{0, 1} unorderedPairArity

/-- The unordered-pair symmetric container admits an initial algebra. -/
theorem hasInitial_unorderedPairAlgebra :
    HasInitial (Endofunctor.Algebra unorderedPairContainer) :=
  hasInitial_symContainerAlgebra Set.wiscAxiom_of_classical.{0, 1} unorderedPairArity

/-- Symmetry of the unordered-pair container: swapping the two arguments of a pair `Fin 2 → X`
produces the same element in `unorderedPairContainer.obj X`. -/
theorem unorderedPair_symm (X : Type 0) (x y : X) :
    (colimit.ι (symContainerDiagram unorderedPairArity)
        (SingleObj.star (Equiv.Perm (Fin 2)))).app X
        (fun i : Fin 2 ↦ if i = 0 then x else y) =
      (colimit.ι (symContainerDiagram unorderedPairArity)
        (SingleObj.star (Equiv.Perm (Fin 2)))).app X
        (fun i : Fin 2 ↦ if i = 0 then y else x) := by
  let σ : SingleObj.star (Equiv.Perm (Fin 2)) ⟶ SingleObj.star (Equiv.Perm (Fin 2)) :=
    Equiv.swap (0 : Fin 2) 1
  have hw := types_congr_hom
    (NatTrans.congr_app (colimit.w (symContainerDiagram unorderedPairArity) σ) X)
    (fun i : Fin 2 ↦ if i = 0 then x else y)
  have hact :
      ((symContainerDiagram unorderedPairArity).map σ).app X
          (fun i : Fin 2 ↦ if i = 0 then x else y) =
        (fun i : Fin 2 ↦ if i = 0 then y else x) := by
    funext (i : Fin 2)
    have hinv : Groupoid.inv σ = Equiv.swap (0 : Fin 2) 1 := by
      rw [Groupoid.inv_eq_inv, SingleObj.inv_as_inv]
      exact Equiv.swap_inv (0 : Fin 2) 1
    change (fun j : Fin 2 ↦ if j = 0 then x else y) (unorderedPairArity.map (Groupoid.inv σ) i) =
      if i = 0 then y else x
    rw [hinv, unorderedPairArity_map_apply]
    rcases i with ⟨_ | _ | n, hn⟩
    · change (if Equiv.swap (0 : Fin 2) 1 0 = 0 then x else y) = y
      simp [Equiv.swap_apply_left]
    · change (if Equiv.swap (0 : Fin 2) 1 1 = 0 then x else y) = x
      simp [Equiv.swap_apply_right]
    · omega
  change (colimit.ι (symContainerDiagram unorderedPairArity)
        (SingleObj.star (Equiv.Perm (Fin 2)))).app X
      (((symContainerDiagram unorderedPairArity).map σ).app X
        (fun i : Fin 2 ↦ if i = 0 then x else y)) = _ at hw
  rw [hact] at hw
  exact hw.symm

/-- Non-degeneracy of the unordered-pair container: the unordered pairs `{false, false}` and
`{false, true}` are distinct elements of `unorderedPairContainer.obj Bool`. -/
theorem unorderedPair_nontrivial :
    (colimit.ι (symContainerDiagram unorderedPairArity)
        (SingleObj.star (Equiv.Perm (Fin 2)))).app Bool (fun _ : Fin 2 ↦ false) ≠
      (colimit.ι (symContainerDiagram unorderedPairArity)
        (SingleObj.star (Equiv.Perm (Fin 2)))).app Bool (fun i : Fin 2 ↦ decide (i = 1)) := by
  let G : SingleObj (Equiv.Perm (Fin 2)) ⥤ Type 0 :=
    symContainerDiagram unorderedPairArity ⋙ (evaluation (Type 0) (Type 0)).obj Bool
  let c : Cocone G :=
    { pt := Bool
      ι :=
        { app _ := TypeCat.ofHom fun φ : Fin 2 → Bool ↦ φ 0 || φ 1
          naturality {a b} σ := by
            ext φ
            let τ : Equiv.Perm (Fin 2) := (σ : Equiv.Perm (Fin 2))⁻¹
            have hinv : Groupoid.inv σ = (τ : b ⟶ a) := by
              rw [Groupoid.inv_eq_inv, SingleObj.inv_as_inv]
            change (φ (unorderedPairArity.map (Groupoid.inv σ) (0 : Fin 2)) ||
                φ (unorderedPairArity.map (Groupoid.inv σ) (1 : Fin 2))) =
              (φ (0 : Fin 2) || φ (1 : Fin 2))
            rw [hinv, unorderedPairArity_map_apply, unorderedPairArity_map_apply]
            have h01 : τ 0 ≠ τ 1 := fun h ↦ by
              have h' : (0 : Fin 2) = 1 := τ.injective h
              exact absurd h' (by decide)
            change (φ (τ 0) || φ (τ 1)) = (φ (0 : Fin 2) || φ (1 : Fin 2))
            rcases h0 : τ 0 with ⟨_ | _ | n0, hn0⟩
            · rcases h1 : τ 1 with ⟨_ | _ | n1, hn1⟩
              · exact absurd (h0.trans h1.symm) h01
              · rfl
              · omega
            · rcases h1 : τ 1 with ⟨_ | _ | n1, hn1⟩
              · exact Bool.or_comm _ _
              · exact absurd (h0.trans h1.symm) h01
              · omega
            · omega } }
  intro heq
  let e := symContainerFunctor_obj_iso unorderedPairArity Bool
  have heq' : colimit.ι G (SingleObj.star (Equiv.Perm (Fin 2))) (fun _ : Fin 2 ↦ false) =
      colimit.ι G (SingleObj.star (Equiv.Perm (Fin 2))) (fun i : Fin 2 ↦ decide (i = 1)) := by
    have h1 := types_congr_hom (colimitObjIsoColimitCompEvaluation_ι_app_hom
      (symContainerDiagram unorderedPairArity) (SingleObj.star (Equiv.Perm (Fin 2))) Bool)
      (fun _ : Fin 2 ↦ false)
    have h2 := types_congr_hom (colimitObjIsoColimitCompEvaluation_ι_app_hom
      (symContainerDiagram unorderedPairArity) (SingleObj.star (Equiv.Perm (Fin 2))) Bool)
      (fun i : Fin 2 ↦ decide (i = 1))
    change e.hom ((colimit.ι (symContainerDiagram unorderedPairArity)
        (SingleObj.star (Equiv.Perm (Fin 2)))).app Bool (fun _ : Fin 2 ↦ false)) = _ at h1
    change e.hom ((colimit.ι (symContainerDiagram unorderedPairArity)
        (SingleObj.star (Equiv.Perm (Fin 2)))).app Bool
        (fun i : Fin 2 ↦ decide (i = 1))) = _ at h2
    rw [← h1, ← h2]
    exact congrArg e.hom heq
  have hdesc := congrArg (colimit.desc G c) heq'
  have hf1 := types_congr_hom (colimit.ι_desc c (SingleObj.star (Equiv.Perm (Fin 2))))
    (fun _ : Fin 2 ↦ false)
  have hf2 := types_congr_hom (colimit.ι_desc c (SingleObj.star (Equiv.Perm (Fin 2))))
    (fun i : Fin 2 ↦ decide (i = 1))
  change colimit.desc G c (colimit.ι G (SingleObj.star (Equiv.Perm (Fin 2)))
      (fun _ : Fin 2 ↦ false)) = false at hf1
  change colimit.desc G c (colimit.ι G (SingleObj.star (Equiv.Perm (Fin 2)))
      (fun i : Fin 2 ↦ decide (i = 1))) = true at hf2
  rw [hf1, hf2] at hdesc
  exact Bool.false_ne_true hdesc

end UnorderedPairWitness

end SymmetricContainers

end Papers.arxiv_2105_03252
