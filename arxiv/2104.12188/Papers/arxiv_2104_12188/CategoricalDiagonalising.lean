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
public import Papers.arxiv_2104_12188.DiagonalisingTerms
public import Papers.arxiv_2104_12188.InternalRelations
public import Papers.arxiv_2104_12188.RightCoextensiveVariety

import Papers.arxiv_2104_12188.CoextensiveCategory
import Papers.arxiv_2104_12188.ProductCongruences

/-!
# Categorical Characterization of Diagonalising Terms via Subproduct-Reflexive Relations

Formalization of Proposition 3.9 (``, `coextensive.tex:707–755`,
Diagram 12) from Section 3 of D. N. Broodryk, *Characterization of coextensive varieties of
universal algebras II* (`arXiv:2104.12188`), proved under standard Lean axioms, together with
concrete positive and negative non-vacuity and sharpness witnesses.

## Main declarations

* `hasDiagonalisingTerm_iff_forall_isEquivalence_sprRelRestrictFunctor` (Proposition 3.9,
  ``) and chosen-initial variant
  `hasDiagonalisingTerm_iff_forall_isEquivalence_sprRelRestrictFunctorInitial`.
* `sprRelRestrictFunctor_isEquivalence_commSemiringVariety`: positive witness on
  `commSemiringVariety`.
* `not_forall_isEquivalence_sprRelRestrictFunctor_subsingletonEmptyVariety`: negative sharpness
  witness on `subsingletonEmptyVariety`.

## Source correspondence

* `coextensive.tex` (`arXiv:2104.12188`, `v1`,
  `coextensive.tex:707–755`, Diagram 12, ``).

## Formalization Notes

None in this module (note the minor typographical slip `X^2` for `Y^2` in `coextensive.tex:741`).
-/

public section

namespace Papers.arxiv_2104_12188

open CategoryTheory CategoryTheory.Limits FirstOrder FirstOrder.Language

universe u v w w'

/-! ### Monomorphism, Product-Equivalence, and Subproduct-Reflexive Helpers -/

section Helpers

private theorem injective_of_mono {L : Language.{u, v}} {V : L.Variety}
    {A B : Variety.ModelCat.{u, v, w'} V} (f : A ⟶ B) [Mono f] :
    Function.Injective f.hom := fun a₁ a₂ ha ↦ by
  have heq : Quasivariety.ModelCat.explicitPullbackFst f f ≫ f =
      Quasivariety.ModelCat.explicitPullbackSnd f f ≫ f :=
    Quasivariety.ModelCat.hom_ext fun p ↦ p.2
  exact Quasivariety.ModelCat.congr_hom ((cancel_mono f).mp heq) ⟨(a₁, a₂), ha⟩

private theorem mono_of_injective {L : Language.{u, v}} {V : L.Variety}
    {A B : Variety.ModelCat.{u, v, w'} V} (f : A ⟶ B) (hf : Function.Injective f.hom) :
    Mono f :=
  ⟨fun {_} _ _ hh ↦ Quasivariety.ModelCat.hom_ext fun z ↦
    hf (Quasivariety.ModelCat.congr_hom hh z)⟩

private theorem hom_realize_closedTerm {L : Language.{u, v}} {M N : Type*}
    [L.Structure M] [L.Structure N] (φ : M →[L] N) (c : L.Term Empty) :
    φ (c.realize Empty.elim) = c.realize Empty.elim := by
  rw [← HomClass.realize_term φ]
  exact congrArg c.realize (funext fun e ↦ e.elim)

private theorem realize_mem_substructure {L : Language.{u, v}} {M α : Type*} [L.Structure M]
    (S : L.Substructure M) (t : L.Term α) {v : α → M} (hv : ∀ x, v x ∈ S) :
    t.realize v ∈ S := by
  induction t with
  | var x => exact hv x
  | func f _ ih => exact S.fun_mem f _ ih

private theorem mem_sprSub_iff_fstHomRel_and_sndHomRel {L : Language.{u, v}} {V : L.Variety}
    {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt)
    {A B : Variety.ModelCat.{u, v, w'} V}
    (R : L.Substructure ((A.carrier × B.carrier) × (A.carrier × B.carrier)))
    (hconst : ∀ i : Fin dt.k,
      ((dt.leftVal A.carrier i, dt.rightVal B.carrier i),
       (dt.leftVal A.carrier i, dt.rightVal B.carrier i)) ∈ R)
    (a : A.carrier) (b : B.carrier) (c : A.carrier) (d : B.carrier) :
    ((a, b), (c, d)) ∈ R ↔ (a, c) ∈ fstHomRel R ∧ (b, d) ∈ sndHomRel R := by
  refine ⟨fun h ↦ ⟨mem_fstHomRel_iff.mpr ⟨b, d, h⟩, mem_sndHomRel_iff.mpr ⟨a, c, h⟩⟩,
    fun ⟨hFst, hSnd⟩ ↦ ?_⟩
  obtain ⟨b', d', h₁⟩ := mem_fstHomRel_iff.mp hFst
  obtain ⟨a', c', h₂⟩ := mem_sndHomRel_iff.mp hSnd
  let pConst : Fin dt.k → (A.carrier × B.carrier) × (A.carrier × B.carrier) := fun i ↦
    ((dt.leftVal A.carrier i, dt.rightVal B.carrier i),
     (dt.leftVal A.carrier i, dt.rightVal B.carrier i))
  have hmem : dt.eval ((a, b'), (c, d')) ((a', b), (c', d)) pConst ∈ R := by
    rw [dt.eval_def]
    refine realize_mem_substructure R dt.term fun s ↦ ?_
    cases s with | inl j => fin_cases j <;> assumption | inr i => exact hconst i
  have heval : dt.eval ((a, b'), (c, d')) ((a', b), (c', d)) pConst = ((a, b), (c, d)) := by
    rw [dt.eval_prod, dt.eval_prod, dt.eval_prod]
    exact Prod.ext
      (Prod.ext ((hsat.holdsIn A.carrier A.models_variety).eval_left a a')
        ((hsat.holdsIn B.carrier B.models_variety).eval_right b' b))
      (Prod.ext ((hsat.holdsIn A.carrier A.models_variety).eval_left c c')
        ((hsat.holdsIn B.carrier B.models_variety).eval_right d' d))
  rwa [heval] at hmem

private theorem exists_closedTerm_of_isInitial {L : Language.{u, v}}
    (V : L.Variety) {I : Variety.ModelCat.{u, v, max u w} V} (hI : IsInitial I)
    (x : I.carrier) :
    ∃ c : L.Term Empty, c.realize Empty.elim = x := by
  let eI := hI.uniqueUpToIso (isInitialVarietyInitial.{u, v, w} V)
  obtain ⟨c, hc⟩ := exists_closedTerm_varietyInitial V (eI.hom.hom x)
  exact ⟨c, (hom_realize_closedTerm eI.inv.hom c).symm.trans
    ((congrArg eI.inv.hom hc).trans (Quasivariety.ModelCat.congr_hom eI.hom_inv_id x))⟩

private noncomputable def prodCarrierEquiv {L : Language.{u, v}} {V : L.Variety}
    (X Y : Variety.ModelCat.{u, v, w'} V) :
    ((X ⨯ Y) ⨯ (X ⨯ Y) : Variety.ModelCat.{u, v, w'} V).carrier ≃[L]
      (X.carrier × Y.carrier) × (X.carrier × Y.carrier) :=
  (Language.Equiv.prodCongr (varietyProdEquiv X Y) (varietyProdEquiv X Y)).comp
    (varietyProdEquiv (X ⨯ Y) (X ⨯ Y))

private theorem prodCarrierEquiv_apply {L : Language.{u, v}} {V : L.Variety}
    (X Y : Variety.ModelCat.{u, v, w'} V)
    (z : ((X ⨯ Y) ⨯ (X ⨯ Y) : Variety.ModelCat.{u, v, w'} V).carrier) :
    prodCarrierEquiv X Y z =
      (varietyProdEquiv X Y ((Limits.prod.fst : (X ⨯ Y) ⨯ (X ⨯ Y) ⟶ X ⨯ Y).hom z),
       varietyProdEquiv X Y ((Limits.prod.snd : (X ⨯ Y) ⨯ (X ⨯ Y) ⟶ X ⨯ Y).hom z)) := by
  change Language.Equiv.prodCongr (varietyProdEquiv X Y) (varietyProdEquiv X Y)
    (varietyProdEquiv (X ⨯ Y) (X ⨯ Y) z) = _
  rw [Language.Equiv.prodCongr_apply, fst_varietyProdEquiv, snd_varietyProdEquiv]

private theorem varietyProdEquiv_prod_map {L : Language.{u, v}} {V : L.Variety}
    {A B C D : Variety.ModelCat.{u, v, w'} V} (f : A ⟶ C) (g : B ⟶ D)
    (z : (A ⨯ B : Variety.ModelCat.{u, v, w'} V).carrier) :
    varietyProdEquiv C D ((Limits.prod.map f g).hom z) =
      (f.hom (varietyProdEquiv A B z).1, g.hom (varietyProdEquiv A B z).2) := by
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [fst_varietyProdEquiv, fst_varietyProdEquiv]
    exact Quasivariety.ModelCat.congr_hom (Limits.prod.map_fst f g) z
  · rw [snd_varietyProdEquiv, snd_varietyProdEquiv]
    exact Quasivariety.ModelCat.congr_hom (Limits.prod.map_snd f g) z

private theorem prodCarrierEquiv_comp_diag {L : Language.{u, v}} {V : L.Variety}
    {Z X Y : Variety.ModelCat.{u, v, w'} V} (f : Z ⟶ X ⨯ Y) (z : Z.carrier) :
    prodCarrierEquiv X Y ((f ≫ Limits.prod.lift (𝟙 (X ⨯ Y)) (𝟙 (X ⨯ Y))).hom z) =
      (varietyProdEquiv X Y (f.hom z), varietyProdEquiv X Y (f.hom z)) := by
  rw [prodCarrierEquiv_apply]
  have hp {p : (X ⨯ Y) ⨯ (X ⨯ Y) ⟶ X ⨯ Y}
      (h : Limits.prod.lift (𝟙 (X ⨯ Y)) (𝟙 (X ⨯ Y)) ≫ p = 𝟙 (X ⨯ Y)) :
      p.hom ((f ≫ Limits.prod.lift (𝟙 (X ⨯ Y)) (𝟙 (X ⨯ Y))).hom z) = f.hom z := by
    change (f ≫ Limits.prod.lift (𝟙 (X ⨯ Y)) (𝟙 (X ⨯ Y)) ≫ p).hom z = _
    rw [h, Category.comp_id]
  rw [hp (Limits.prod.lift_fst _ _), hp (Limits.prod.lift_snd _ _)]

private theorem prodCarrierEquiv_prodSwapIso_hom {L : Language.{u, v}} {V : L.Variety}
    (X Y : Variety.ModelCat.{u, v, w'} V)
    (z : ((X ⨯ X) ⨯ (Y ⨯ Y) : Variety.ModelCat.{u, v, w'} V).carrier) :
    prodCarrierEquiv X Y ((prodSwapIso X Y).hom.hom z) =
      (((varietyProdEquiv X X (varietyProdEquiv (X ⨯ X) (Y ⨯ Y) z).1).1,
        (varietyProdEquiv Y Y (varietyProdEquiv (X ⨯ X) (Y ⨯ Y) z).2).1),
       ((varietyProdEquiv X X (varietyProdEquiv (X ⨯ X) (Y ⨯ Y) z).1).2,
        (varietyProdEquiv Y Y (varietyProdEquiv (X ⨯ X) (Y ⨯ Y) z).2).2)) := by
  rw [prodCarrierEquiv_apply]
  have c {A₀ Z : Variety.ModelCat.{u, v, w'} V} {p₁ : (X ⨯ Y) ⨯ (X ⨯ Y) ⟶ X ⨯ Y}
      {p₂ : X ⨯ Y ⟶ Z} {q₁ : (X ⨯ X) ⨯ (Y ⨯ Y) ⟶ A₀} {q₂ : A₀ ⟶ Z}
      (h : (prodSwapIso X Y).hom ≫ p₁ ≫ p₂ = q₁ ≫ q₂) :
      p₂.hom (p₁.hom ((prodSwapIso X Y).hom.hom z)) = q₂.hom (q₁.hom z) :=
    Quasivariety.ModelCat.congr_hom h z
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
    simp only [fst_varietyProdEquiv, snd_varietyProdEquiv]
  · exact c (prodSwapIso_hom_fst_fst X Y)
  · exact c (prodSwapIso_hom_fst_snd X Y)
  · exact c (prodSwapIso_hom_snd_fst X Y)
  · exact c (prodSwapIso_hom_snd_snd X Y)

end Helpers

/-! ### Forward Direction: Diagonalising Term Implies Equivalence -/

section ForwardDirection

private theorem sprRelRestrictFunctor_isEquivalence_of_hasDiagonalisingTerm
    {L : Language.{u, v}} [L.IsAlgebraic] (V : L.Variety) (hdt : HasDiagonalisingTerm V)
    {I : Variety.ModelCat.{u, v, max u w} V} (hI : IsInitial I)
    (X Y : Variety.ModelCat.{u, v, max u w} V) :
    (sprRelRestrictFunctor hI X Y).IsEquivalence := by
  let ffU : (underProdFunctor (Variety.ModelCat.{u, v, max u w} V) I I).FullyFaithful :=
    Classical.choice ((isLeftCoextensive_iff_forall_full_faithful _).mp
      (isLeftCoextensive_of_hasDiagonalisingTerm hdt) I I)
  let ffR := rrelProdRestrictFunctor_fullyFaithful_of_underProdFunctor (hI.to X) (hI.to Y) ffU
  have _ : (sprRelRestrictFunctor hI X Y).Full := ffR.full
  have _ : (sprRelRestrictFunctor hI X Y).Faithful := ffR.faithful
  have _ : (sprRelRestrictFunctor hI X Y).EssSurj := by
    refine ⟨fun r ↦ ?_⟩
    obtain ⟨d, hd, hr⟩ := (rrelProp_iff (Limits.prod.map (hI.to X) (hI.to Y)) r.obj).mp r.property
    let eProd := prodCarrierEquiv X Y
    let dHom := eProd.toHom.comp d.hom
    have hdHom : Function.Injective dHom := eProd.injective.comp (injective_of_mono d)
    let RSub : L.Substructure ((X.carrier × Y.carrier) × (X.carrier × Y.carrier)) := dHom.range
    have hrSub (e e' : I.carrier) :
        (((hI.to X).hom e, (hI.to Y).hom e'), ((hI.to X).hom e, (hI.to Y).hom e')) ∈ RSub := by
      refine ⟨r.obj.hom.hom ((varietyProdEquiv I I).symm (e, e')), ?_⟩
      change eProd ((r.obj.hom ≫ d).hom ((varietyProdEquiv I I).symm (e, e'))) = _
      rw [hr]
      change prodCarrierEquiv X Y _ = _
      rw [prodCarrierEquiv_comp_diag, varietyProdEquiv_prod_map,
        (varietyProdEquiv I I).apply_symm_apply]
    obtain ⟨dt, hsat⟩ := hasDiagonalisingTerm_iff.mp hdt
    have hconst : ∀ i : Fin dt.k,
        ((dt.leftVal X.carrier i, dt.rightVal Y.carrier i),
         (dt.leftVal X.carrier i, dt.rightVal Y.carrier i)) ∈ RSub := fun i ↦ by
      rw [← dt.map_leftVal (hI.to X).hom i, ← dt.map_rightVal (hI.to Y).hom i]
      exact hrSub (dt.leftVal I.carrier i) (dt.rightVal I.carrier i)
    have hdecomp := mem_sprSub_iff_fstHomRel_and_sndHomRel hsat RSub hconst
    let RX : Variety.ModelCat.{u, v, max u w} V := Variety.ModelCat.of V (fstHomRel RSub)
      ((X.models_variety.prod X.models_variety).substructure (fstHomRel RSub))
    let RY : Variety.ModelCat.{u, v, max u w} V := Variety.ModelCat.of V (sndHomRel RSub)
      ((Y.models_variety.prod Y.models_variety).substructure (sndHomRel RSub))
    let d_X : RX ⟶ X ⨯ X := Quasivariety.ModelCat.ofHom
      ((varietyProdEquiv X X).symm.toHom.comp (fstHomRel RSub).subtype.toHom)
    let d_Y : RY ⟶ Y ⨯ Y := Quasivariety.ModelCat.ofHom
      ((varietyProdEquiv Y Y).symm.toHom.comp (sndHomRel RSub).subtype.toHom)
    let r_X : RelObj hI X := ⟨Under.mk (hI.to RX), (rrelProp_iff (hI.to X) _).mpr ⟨d_X,
      mono_of_injective d_X ((varietyProdEquiv X X).symm.injective.comp Subtype.coe_injective),
      hI.hom_ext _ _⟩⟩
    let r_Y : RelObj hI Y := ⟨Under.mk (hI.to RY), (rrelProp_iff (hI.to Y) _).mpr ⟨d_Y,
      mono_of_injective d_Y ((varietyProdEquiv Y Y).symm.injective.comp Subtype.coe_injective),
      hI.hom_ext _ _⟩⟩
    let φHom : RX ⨯ RY ⟶ (X ⨯ Y) ⨯ (X ⨯ Y) := Limits.prod.map d_X d_Y ≫ (prodSwapIso X Y).hom
    have hφHom (z : (RX ⨯ RY).carrier) :
        eProd (φHom.hom z) =
          (((varietyProdEquiv RX RY z).1.1.1, (varietyProdEquiv RX RY z).2.1.1),
           ((varietyProdEquiv RX RY z).1.1.2, (varietyProdEquiv RX RY z).2.1.2)) := by
      change prodCarrierEquiv X Y
        ((prodSwapIso X Y).hom.hom ((Limits.prod.map d_X d_Y).hom z)) = _
      rw [prodCarrierEquiv_prodSwapIso_hom, varietyProdEquiv_prod_map]
      have hX : varietyProdEquiv X X (d_X.hom (varietyProdEquiv RX RY z).1) =
          (varietyProdEquiv RX RY z).1.1 := (varietyProdEquiv X X).apply_symm_apply _
      have hY : varietyProdEquiv Y Y (d_Y.hom (varietyProdEquiv RX RY z).2) =
          (varietyProdEquiv RX RY z).2.1 := (varietyProdEquiv Y Y).apply_symm_apply _
      dsimp only; rw [hX, hY]
    have hφ_mem (z : (RX ⨯ RY).carrier) : eProd (φHom.hom z) ∈ RSub := by
      rw [hφHom z]
      exact (hdecomp _ _ _ _).mpr ⟨(varietyProdEquiv RX RY z).1.2, (varietyProdEquiv RX RY z).2.2⟩
    let e₂ : (RX ⨯ RY).carrier ≃[L] RSub :=
      { toFun := fun z ↦ ⟨eProd (φHom.hom z), hφ_mem z⟩
        invFun := fun ⟨((a, b), (c, d')), h⟩ ↦ (varietyProdEquiv RX RY).symm
          (⟨(a, c), mem_fstHomRel_iff.mpr ⟨b, d', h⟩⟩,
           ⟨(b, d'), mem_sndHomRel_iff.mpr ⟨a, c, h⟩⟩)
        left_inv := fun z ↦ by
          apply (varietyProdEquiv RX RY).injective
          rw [(varietyProdEquiv RX RY).apply_symm_apply]
          simp only [hφHom z]; exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
        right_inv := fun ⟨((a, b), (c, d')), h⟩ ↦ by
          apply Subtype.ext; dsimp only; rw [hφHom, (varietyProdEquiv RX RY).apply_symm_apply]
        map_fun' := fun f xs ↦ Subtype.ext ((eProd.toHom.comp φHom.hom).map_fun f xs)
        map_rel' := fun r _ ↦ isEmptyElim r }
    let e₁ : r.obj.right.carrier ≃[L] RSub :=
      { toEquiv := _root_.Equiv.ofBijective (fun w ↦ ⟨dHom w, w, rfl⟩)
          ⟨fun _ _ hw ↦ hdHom (congrArg Subtype.val hw), fun ⟨_, w, hw⟩ ↦ ⟨w, Subtype.ext hw⟩⟩
        map_fun' := fun f xs ↦ Subtype.ext (dHom.map_fun f xs)
        map_rel' := fun r _ ↦ isEmptyElim r }
    let eRight : RX ⨯ RY ≅ r.obj.right := Quasivariety.ModelCat.isoOfEquiv (e₁.symm.comp e₂)
    have heRight_d : eRight.hom ≫ d = φHom := by
      refine Quasivariety.ModelCat.hom_ext fun z ↦ eProd.injective ?_
      change dHom (eRight.hom.hom z) = eProd (φHom.hom z)
      rw [show eRight.hom.hom z = e₁.symm (e₂ z) from rfl]
      exact congrArg Subtype.val (e₁.apply_symm_apply (e₂ z))
    have hcomm : Limits.prod.map (hI.to RX) (hI.to RY) ≫ eRight.hom = r.obj.hom := by
      apply (cancel_mono d).mp
      rw [Category.assoc, heRight_d, ← Category.assoc, Limits.prod.map_map,
        hI.hom_ext (hI.to RX ≫ d_X) (hI.to X ≫ Limits.prod.lift (𝟙 X) (𝟙 X)),
        hI.hom_ext (hI.to RY ≫ d_Y) (hI.to Y ≫ Limits.prod.lift (𝟙 Y) (𝟙 Y)),
        prod_map_diag_comp_prodSwapIso_hom, hr]
    exact ⟨(r_X, r_Y), ⟨(rrelProp _).isoMk (Under.isoMk eRight hcomm)⟩⟩
  exact { faithful := inferInstance, full := inferInstance, essSurj := inferInstance }

end ForwardDirection

/-! ### Backward Direction: Equivalence Implies Existence of a Diagonalising Term -/

section BackwardDirection

private theorem nonempty_closedTerm_of_forall_sprRel_full
    {L : Language.{u, v}} [L.IsAlgebraic] (V : L.Variety)
    {I : Variety.ModelCat.{u, v, max u w} V} (hI : IsInitial I)
    (hFull : ∀ X Y : Variety.ModelCat.{u, v, max u w} V,
      (sprRelRestrictFunctor hI X Y).Full) :
    Nonempty (L.Term Empty) := by
  by_contra hNo
  have hEmp : IsEmpty (L.Term Empty) := not_nonempty_iff.mp hNo
  obtain ⟨E, hE⟩ := (exists_isEmpty_model_iff_isEmpty_closedTerm.{u, v, max u w} V).mpr hEmp
  have hI_emp : IsEmpty I.carrier := ⟨fun x ↦ hE.false ((hI.to E).hom x)⟩
  have hFunc0 : IsEmpty (L.Functions 0) := ⟨fun f ↦ hEmp.false (Term.func f Fin.elim0)⟩
  let P : Variety.ModelCat.{u, v, max u w} V :=
    Quasivariety.ModelCat.punitObj.{u, v, max u w} V.toQuasivariety
  let d_P : P ⟶ P ⨯ P := Limits.prod.lift (𝟙 P) (𝟙 P)
  have hd_P : Mono d_P := ⟨fun _ _ h ↦ by simpa [d_P] using congrArg (· ≫ Limits.prod.fst) h⟩
  let r_P : RelObj hI P :=
    ⟨Under.mk (hI.to P), (rrelProp_iff (hI.to P) _).mpr ⟨d_P, hd_P, rfl⟩⟩
  let d_E : I ⟶ P ⨯ P := hI.to (P ⨯ P)
  let r_E : RelObj hI P := ⟨Under.mk (𝟙 I), (rrelProp_iff (hI.to P) _).mpr
    ⟨d_E, mono_of_injective d_E (fun x _ _ ↦ hI_emp.elim x), hI.hom_ext _ _⟩⟩
  have hPI_emp : IsEmpty (P ⨯ I : Variety.ModelCat.{u, v, max u w} V).carrier :=
    ⟨fun z ↦ hI_emp.false ((Limits.prod.snd : P ⨯ I ⟶ I).hom z)⟩
  have hII_emp : IsEmpty (I ⨯ I : Variety.ModelCat.{u, v, max u w} V).carrier :=
    ⟨fun z ↦ hI_emp.false ((Limits.prod.fst : I ⨯ I ⟶ I).hom z)⟩
  let ψRight : P ⨯ I ⟶ I ⨯ P := Quasivariety.ModelCat.ofHom
    { toFun := hPI_emp.elim
      map_fun' := fun {n} f xs ↦ match n with
        | 0 => False.elim (hFunc0.false f)
        | _ + 1 => hPI_emp.elim (xs 0)
      map_rel' := fun r _ _ ↦ isEmptyElim r }
  let ψ : (sprRelRestrictFunctor hI P P).obj (r_P, r_E) ⟶
      (sprRelRestrictFunctor hI P P).obj (r_E, r_P) :=
    ObjectProperty.homMk (Under.homMk ψRight (Quasivariety.ModelCat.hom_ext fun z ↦ hII_emp.elim z))
  have _ := hFull P P
  exact hI_emp.false (((sprRelRestrictFunctor hI P P).preimage ψ).1.hom.right.hom PUnit.unit)

private def sprGenTermSubstructure {L : Language.{u, v}} {M I : Type*} [L.Structure M]
    (p₁ p₂ : M) (ι : I × I → M) : L.Substructure M where
  carrier := {z : M | ∃ t : L.Term (Fin 2 ⊕ (I × I)), t.realize (Sum.elim ![p₁, p₂] ι) = z}
  fun_mem {_} f _ hz := by
    choose t ht using hz; exact ⟨Term.func f t, by simp [Term.realize_func, ht]⟩

private theorem exists_finTerm_of_mem_sprClosure {L : Language.{u, v}} {M I : Type*}
    [L.Structure M] {p₁ p₂ : M} {ι : I × I → M} {z : M}
    (hz : z ∈ Substructure.closure L ({p₁, p₂} ∪ Set.range ι)) :
    ∃ (m : ℕ) (t : L.Term (Fin 2 ⊕ Fin m)) (qs : Fin m → I × I),
      t.realize (Sum.elim ![p₁, p₂] (ι ∘ qs)) = z := by
  classical
  have hle : Substructure.closure L ({p₁, p₂} ∪ Set.range ι) ≤
      sprGenTermSubstructure p₁ p₂ ι := by
    refine Substructure.closure_le.mpr ?_
    rintro y ((rfl | rfl) | ⟨q, rfl⟩)
    · exact ⟨Term.var (Sum.inl 0), rfl⟩
    · exact ⟨Term.var (Sum.inl 1), rfl⟩
    · exact ⟨Term.var (Sum.inr q), rfl⟩
  obtain ⟨t₀, ht₀⟩ := hle hz
  let u₂ := t₀.relabel Sum.swap
  let eβ := u₂.varFinsetLeft.equivFin
  let u₃ := u₂.restrictVarLeft eβ
  let qs : Fin u₂.varFinsetLeft.card → I × I := fun j ↦ (eβ.symm j).1
  have hu₃ : u₃.realize (Sum.elim (ι ∘ qs) ![p₁, p₂]) = u₂.realize (Sum.elim ι ![p₁, p₂]) :=
    Term.realize_restrictVarLeft ι fun q ↦ by simp [qs]
  refine ⟨u₂.varFinsetLeft.card, u₃.relabel Sum.swap, qs, ?_⟩
  have hs₁ : Sum.elim ![p₁, p₂] (ι ∘ qs) ∘ Sum.swap = Sum.elim (ι ∘ qs) ![p₁, p₂] :=
    funext fun s ↦ by cases s <;> rfl
  have hs₂ : Sum.elim ι ![p₁, p₂] ∘ Sum.swap = Sum.elim ![p₁, p₂] ι :=
    funext fun s ↦ by cases s <;> rfl
  rw [Term.realize_relabel, hs₁, hu₃, Term.realize_relabel, hs₂, ht₀]

private theorem hasDiagonalisingTerm_of_forall_isEquivalence_sprRelRestrictFunctor
    {L : Language.{u, v}} [L.IsAlgebraic] (V : L.Variety)
    {I : Variety.ModelCat.{u, v, max u w} V} (hI : IsInitial I)
    (hEq : ∀ X Y : Variety.ModelCat.{u, v, max u w} V,
      (sprRelRestrictFunctor hI X Y).IsEquivalence) :
    HasDiagonalisingTerm V := by
  obtain ⟨c₀⟩ : Nonempty (L.Term Empty) :=
    nonempty_closedTerm_of_forall_sprRel_full V hI fun X Y ↦ (hEq X Y).full
  let Fin4 := ULift.{max u w} (Fin 4)
  let X : Variety.ModelCat.{u, v, max u w} V := varietyFree.{u, v, w} V Fin4
  let Y : Variety.ModelCat.{u, v, max u w} V := varietyFree.{u, v, w} V Fin4
  let v (i : Fin 4) : X.carrier := varietyFreeVar.{u, v, w} V Fin4 ⟨i⟩
  let a := v 0; let a' := v 1; let c := v 2; let c' := v 3
  let b : Y.carrier := v 0; let b' : Y.carrier := v 1
  let d : Y.carrier := v 2; let d' : Y.carrier := v 3
  let ι_X : I ⟶ X := hI.to X
  let ι_Y : I ⟶ Y := hI.to Y
  let p₁ : (X.carrier × Y.carrier) × (X.carrier × Y.carrier) := ((a, b'), (c, d'))
  let p₂ : (X.carrier × Y.carrier) × (X.carrier × Y.carrier) := ((a', b), (c', d))
  let ιMap : I.carrier × I.carrier → (X.carrier × Y.carrier) × (X.carrier × Y.carrier) :=
    fun q ↦ ((ι_X.hom q.1, ι_Y.hom q.2), (ι_X.hom q.1, ι_Y.hom q.2))
  let S : L.Substructure ((X.carrier × Y.carrier) × (X.carrier × Y.carrier)) :=
    Substructure.closure L ({p₁, p₂} ∪ Set.range ιMap)
  let R : Variety.ModelCat.{u, v, max u w} V := Variety.ModelCat.of V S
    (((X.models_variety.prod Y.models_variety).prod
      (X.models_variety.prod Y.models_variety)).substructure S)
  let eProd := prodCarrierEquiv X Y
  let d_R : R ⟶ (X ⨯ Y) ⨯ (X ⨯ Y) :=
    Quasivariety.ModelCat.ofHom (eProd.symm.toHom.comp S.subtype.toHom)
  have hd_R : Mono d_R :=
    mono_of_injective d_R (eProd.symm.injective.comp Subtype.coe_injective)
  let rMapBase := (ι_X.hom.prodMap ι_Y.hom).comp (varietyProdEquiv I I).toHom
  let rMap := rMapBase.prod rMapBase
  have hrMap_mem (z : (I ⨯ I : Variety.ModelCat.{u, v, max u w} V).carrier) : rMap z ∈ S :=
    Substructure.subset_closure (Or.inr ⟨varietyProdEquiv I I z, rfl⟩)
  let rHom : I ⨯ I ⟶ R := Quasivariety.ModelCat.ofHom (rMap.codRestrict S hrMap_mem)
  have hcomm_R : rHom ≫ d_R =
      Limits.prod.map ι_X ι_Y ≫ Limits.prod.lift (𝟙 (X ⨯ Y)) (𝟙 (X ⨯ Y)) := by
    refine Quasivariety.ModelCat.hom_ext fun z ↦ eProd.injective ?_
    change eProd (eProd.symm (rMap z)) = prodCarrierEquiv X Y _
    rw [eProd.apply_symm_apply, prodCarrierEquiv_comp_diag, varietyProdEquiv_prod_map]
    rfl
  let R_obj : SPRRelObj hI X Y := ⟨Under.mk rHom, (rrelProp_iff _ _).mpr ⟨d_R, hd_R, hcomm_R⟩⟩
  let F := sprRelRestrictFunctor hI X Y
  have _ := hEq X Y
  let r_pair := F.objPreimage R_obj; let r_X := r_pair.1; let r_Y := r_pair.2
  let e : F.obj (r_X, r_Y) ≅ R_obj := F.objObjPreimageIso R_obj
  have hd_diag {Z : Variety.ModelCat.{u, v, max u w} V} :
      Mono (Limits.prod.lift (𝟙 Z) (𝟙 Z)) :=
    ⟨fun _ _ h ↦ by simpa using congrArg (· ≫ Limits.prod.fst) h⟩
  let X_obj : RelObj hI X :=
    ⟨Under.mk ι_X, (rrelProp_iff ι_X _).mpr ⟨Limits.prod.lift (𝟙 X) (𝟙 X), hd_diag, rfl⟩⟩
  let Y_obj : RelObj hI Y :=
    ⟨Under.mk ι_Y, (rrelProp_iff ι_Y _).mpr ⟨Limits.prod.lift (𝟙 Y) (𝟙 Y), hd_diag, rfl⟩⟩
  let d_1_right := d_R ≫ Limits.prod.fst; let d_2_right := d_R ≫ Limits.prod.snd
  let d_1 : R_obj ⟶ F.obj (X_obj, Y_obj) := ObjectProperty.homMk (Under.homMk d_1_right (by
    change rHom ≫ d_1_right = Limits.prod.map ι_X ι_Y
    rw [← Category.assoc, hcomm_R, Category.assoc, Limits.prod.lift_fst, Category.comp_id]))
  let d_2 : R_obj ⟶ F.obj (X_obj, Y_obj) := ObjectProperty.homMk (Under.homMk d_2_right (by
    change rHom ≫ d_2_right = Limits.prod.map ι_X ι_Y
    rw [← Category.assoc, hcomm_R, Category.assoc, Limits.prod.lift_snd, Category.comp_id]))
  let fg₁ := F.preimage (e.hom ≫ d_1); let fg₂ := F.preimage (e.hom ≫ d_2)
  let eHomRight : r_X.obj.right ⨯ r_Y.obj.right ⟶ R := e.hom.hom.right
  let eInvRight : R ⟶ r_X.obj.right ⨯ r_Y.obj.right := e.inv.hom.right
  have hfg₁ : Limits.prod.map fg₁.1.hom.right fg₁.2.hom.right = eHomRight ≫ d_1_right :=
    congrArg (fun m ↦ m.hom.right) (F.map_preimage (e.hom ≫ d_1))
  have hfg₂ : Limits.prod.map fg₂.1.hom.right fg₂.2.hom.right = eHomRight ≫ d_2_right :=
    congrArg (fun m ↦ m.hom.right) (F.map_preimage (e.hom ≫ d_2))
  let w₁ : R.carrier := ⟨p₁, Substructure.subset_closure (Or.inl (Set.mem_insert _ _))⟩
  let w₂ : R.carrier :=
    ⟨p₂, Substructure.subset_closure (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩
  let u₁ := (varietyProdEquiv r_X.obj.right r_Y.obj.right (eInvRight.hom w₁)).1
  let v₂ := (varietyProdEquiv r_X.obj.right r_Y.obj.right (eInvRight.hom w₂)).2
  let zMix := (varietyProdEquiv r_X.obj.right r_Y.obj.right).symm (u₁, v₂)
  let wMix := eHomRight.hom zMix
  have hinv_hom : eInvRight ≫ eHomRight = 𝟙 R := congrArg (fun m ↦ m.hom.right) e.inv_hom_id
  have hd_val (w : R.carrier) :
      (varietyProdEquiv X Y (d_1_right.hom w), varietyProdEquiv X Y (d_2_right.hom w)) = w.1 := by
    have h : eProd (d_R.hom w) = w.1 := eProd.apply_symm_apply w.1
    rwa [prodCarrierEquiv_apply] at h
  have hmix_eq {fgL : r_X.obj.right ⟶ X} {fgR : r_Y.obj.right ⟶ Y} {dR : R ⟶ X ⨯ Y}
      (hfg : Limits.prod.map fgL fgR = eHomRight ≫ dR) :
      varietyProdEquiv X Y (dR.hom wMix) =
        ((varietyProdEquiv X Y (dR.hom w₁)).1, (varietyProdEquiv X Y (dR.hom w₂)).2) := by
    have hproj (q : R.carrier) :
        (fgL.hom (varietyProdEquiv r_X.obj.right r_Y.obj.right (eInvRight.hom q)).1,
         fgR.hom (varietyProdEquiv r_X.obj.right r_Y.obj.right (eInvRight.hom q)).2) =
          varietyProdEquiv X Y (dR.hom q) := by
      rw [← varietyProdEquiv_prod_map]
      change varietyProdEquiv X Y ((eInvRight ≫ Limits.prod.map fgL fgR).hom q) = _
      rw [hfg, ← Category.assoc, hinv_hom]; rfl
    change varietyProdEquiv X Y ((eHomRight ≫ dR).hom zMix) = _
    rw [← hfg, varietyProdEquiv_prod_map,
      (varietyProdEquiv r_X.obj.right r_Y.obj.right).apply_symm_apply]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · exact congrArg Prod.fst (hproj w₁)
    · exact congrArg Prod.snd (hproj w₂)
  have hmix₁ : varietyProdEquiv X Y (d_1_right.hom wMix) = (a, b) := by
    rw [hmix_eq hfg₁, congrArg (fun p ↦ p.1.1) (hd_val w₁),
      congrArg (fun p ↦ p.1.2) (hd_val w₂)]
  have hmix₂ : varietyProdEquiv X Y (d_2_right.hom wMix) = (c, d) := by
    rw [hmix_eq hfg₂, congrArg (fun p ↦ p.2.1) (hd_val w₁),
      congrArg (fun p ↦ p.2.2) (hd_val w₂)]
  have hmem_mix : ((a, b), (c, d)) ∈ S := by
    have heq : wMix.1 = ((a, b), (c, d)) := by rw [← hd_val wMix, hmix₁, hmix₂]
    exact heq ▸ wMix.2
  obtain ⟨m, t₁, qs, ht₁⟩ := exists_finTerm_of_mem_sprClosure hmem_mix
  choose eL heL using fun i : Fin m ↦ exists_closedTerm_of_isInitial V hI (qs i).1
  choose eR heR using fun i : Fin m ↦ exists_closedTerm_of_isInitial V hI (qs i).2
  let leftC : Fin (m + 1) → L.Term Empty := Fin.snoc eL c₀
  let rightC : Fin (m + 1) → L.Term Empty := Fin.snoc eR c₀
  let dt : DiagonalisingTerm L :=
    { k := m + 1
      k_pos := Nat.le_add_left 1 m
      term := t₁.relabel (Sum.map id Fin.castSucc)
      leftConst := leftC
      rightConst := rightC }
  let pConst : Fin dt.k → (X.carrier × Y.carrier) × (X.carrier × Y.carrier) := fun i ↦
    ((dt.leftVal X.carrier i, dt.rightVal Y.carrier i),
     (dt.leftVal X.carrier i, dt.rightVal Y.carrier i))
  have heval_mix : dt.eval p₁ p₂ pConst = ((a, b), (c, d)) := by
    rw [dt.eval_def, Term.realize_relabel]
    refine Eq.trans ?_ ht₁
    congr 1; funext s; cases s with
    | inl j => fin_cases j <;> rfl
    | inr i =>
      have hL : dt.leftVal X.carrier i.castSucc = ι_X.hom (qs i).1 := by
        rw [dt.leftVal_def]; change (leftC i.castSucc).realize Empty.elim = _
        rw [show leftC i.castSucc = eL i by simp [leftC], ← heL i, hom_realize_closedTerm]
      have hR : dt.rightVal Y.carrier i.castSucc = ι_Y.hom (qs i).2 := by
        rw [dt.rightVal_def]; change (rightC i.castSucc).realize Empty.elim = _
        rw [show rightC i.castSucc = eR i by simp [rightC], ← heR i, hom_realize_closedTerm]
      simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr, pConst, ιMap, hL, hR]
  have hX_left : dt.eval a a' (dt.leftVal X.carrier) = a := by
    have h := congrArg (fun p ↦ p.1.1) heval_mix
    rwa [dt.eval_prod, dt.eval_prod, dt.eval_prod] at h
  have hY_right : dt.eval b' b (dt.rightVal Y.carrier) = b := by
    have h := congrArg (fun p ↦ p.1.2) heval_mix
    rwa [dt.eval_prod, dt.eval_prod, dt.eval_prod] at h
  rw [hasDiagonalisingTerm_iff]
  refine ⟨dt, satisfiesDiagonalisingTerm_iff.mpr fun M _ hM ↦ (dt.holdsIn_iff M).mpr ?_⟩
  let B : Quasivariety.ModelCat.{u, v, u} V.toQuasivariety :=
    ⟨M, (V.toQuasivariety_models_iff M).mpr hM⟩
  let lift (f : Fin 4 → M) : X.carrier →[L] B.carrier :=
    Quasivariety.freeLift (B := B) fun j : Fin4 ↦ f j.down
  have hval (f : Fin 4 → M) (i : Fin 4) : lift f (v i) = f i := by
    change lift f (varietyFreeVar.{u, v, w} V Fin4 ⟨i⟩) = f i
    rw [varietyFreeVar_def]; exact Quasivariety.freeLift_freeVar (B := B) _ (⟨i⟩ : Fin4)
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have h := congrArg (lift ![x, y, x, y]) hX_left
    have hc : lift ![x, y, x, y] ∘ dt.leftVal X.carrier = dt.leftVal M :=
      funext (dt.map_leftVal _)
    dsimp only [a, a'] at h
    rwa [dt.map_eval, hc, hval _ 0, hval _ 1] at h
  · have h := congrArg (lift ![y, x, y, x]) hY_right
    have hc : lift ![y, x, y, x] ∘ dt.rightVal Y.carrier = dt.rightVal M :=
      funext (dt.map_rightVal _)
    dsimp only [b, b'] at h
    rwa [dt.map_eval, hc, hval _ 0, hval _ 1] at h

end BackwardDirection

/-! ### Proposition 3.9 and Concrete Non-Vacuity / Sharpness Witnesses -/

section MainTheoremAndWitnesses

private theorem hasDiagonalisingTerm_iff_forall_isEquivalence_sprRelRestrictFunctor_of_isInitial
    {L : Language.{u, v}} [L.IsAlgebraic] (V : L.Variety)
    {I : Variety.ModelCat.{u, v, max u w} V} (hI : IsInitial I) :
    HasDiagonalisingTerm V ↔
      ∀ X Y : Variety.ModelCat.{u, v, max u w} V,
        (sprRelRestrictFunctor hI X Y).IsEquivalence :=
  ⟨fun hdt X Y ↦ sprRelRestrictFunctor_isEquivalence_of_hasDiagonalisingTerm V hdt hI X Y,
   fun hEq ↦ hasDiagonalisingTerm_of_forall_isEquivalence_sprRelRestrictFunctor V hI hEq⟩

/-- **Proposition 3.9 (``, `coextensive.tex:707–755`)**: a
variety `V` over an algebraic language `L` has a diagonalising term if and only if for all
`X, Y : Variety.ModelCat.{u, v, max u w} V`,
`sprRelRestrictFunctor (isInitialVarietyInitial.{u, v, w} V) X Y` is an equivalence of
categories. -/
theorem hasDiagonalisingTerm_iff_forall_isEquivalence_sprRelRestrictFunctor
    {L : Language.{u, v}} [L.IsAlgebraic] (V : L.Variety) :
    HasDiagonalisingTerm V ↔
      ∀ X Y : Variety.ModelCat.{u, v, max u w} V,
        (sprRelRestrictFunctor (isInitialVarietyInitial.{u, v, w} V) X Y).IsEquivalence :=
  hasDiagonalisingTerm_iff_forall_isEquivalence_sprRelRestrictFunctor_of_isInitial V
    (isInitialVarietyInitial.{u, v, w} V)

/-- Chosen-initial form of Proposition 3.9 (``): `V` has a
diagonalising term if and only if `sprRelRestrictFunctorInitial` is an equivalence for all
`X, Y : Variety.ModelCat.{u, v, max u w} V`. -/
theorem hasDiagonalisingTerm_iff_forall_isEquivalence_sprRelRestrictFunctorInitial
    {L : Language.{u, v}} [L.IsAlgebraic] (V : L.Variety) :
    HasDiagonalisingTerm V ↔
      ∀ X Y : Variety.ModelCat.{u, v, max u w} V,
        (sprRelRestrictFunctorInitial (Variety.ModelCat.{u, v, max u w} V) X Y).IsEquivalence :=
  hasDiagonalisingTerm_iff_forall_isEquivalence_sprRelRestrictFunctor_of_isInitial V
    initialIsInitial

/-- Positive non-vacuity witness: on the variety `commSemiringVariety` of commutative semirings,
`sprRelRestrictFunctor (isInitialVarietyInitial commSemiringVariety) X Y` is an equivalence for
every `X, Y` in every carrier universe `w`. -/
theorem sprRelRestrictFunctor_isEquivalence_commSemiringVariety
    (X Y : Variety.ModelCat.{0, 0, w} commSemiringVariety) :
    (sprRelRestrictFunctor
      (isInitialVarietyInitial.{0, 0, w} commSemiringVariety) X Y).IsEquivalence :=
  ((hasDiagonalisingTerm_iff_forall_isEquivalence_sprRelRestrictFunctor.{0, 0, w}
    commSemiringVariety).mp hasDiagonalisingTerm_commSemiringVariety) X Y

/-- Negative sharpness witness: on `subsingletonEmptyVariety` (which is right coextensive but lacks
closed terms and diagonalising terms), `sprRelRestrictFunctor` fails to be an equivalence for all
`X, Y` in every carrier universe `w`. -/
theorem not_forall_isEquivalence_sprRelRestrictFunctor_subsingletonEmptyVariety :
    ¬ ∀ X Y : Variety.ModelCat.{0, 0, w} subsingletonEmptyVariety,
      (sprRelRestrictFunctor
        (isInitialVarietyInitial.{0, 0, w} subsingletonEmptyVariety) X Y).IsEquivalence := by
  intro hEq
  have hdt : HasDiagonalisingTerm subsingletonEmptyVariety :=
    (hasDiagonalisingTerm_iff_forall_isEquivalence_sprRelRestrictFunctor.{0, 0, w}
      subsingletonEmptyVariety).mpr hEq
  have hCD : HasCoDisjointProducts (Variety.ModelCat.{0, 0, w} subsingletonEmptyVariety) :=
    hasCoDisjointProducts_of_hasDiagonalisingTerm hdt
  have hRC := (isRightCoextensive_and_not_isCoextensive_subsingletonEmptyVariety.{w}).1
  have hNotC := (isRightCoextensive_and_not_isCoextensive_subsingletonEmptyVariety.{w}).2
  exact hNotC ((isCoextensive_iff_coDisjoint_and_coUniversal _).mpr
    ⟨hCD, (hasCoUniversalProducts_iff _).mpr hRC⟩)

end MainTheoremAndWitnesses

end Papers.arxiv_2104_12188
