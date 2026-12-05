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
public import Papers.arxiv_2104_12188.CoextensiveCategory
public import Papers.arxiv_2104_12188.DiagonalisingTerms

/-!
# Classification of Right-Coextensive Varieties That Are Not Coextensive

Formalization of Proposition 2.8 (``, `coextensive.tex:561–586`) of
D. N. Broodryk, *Characterization of coextensive varieties of universal algebras II*
(`arXiv:2104.12188`), proved under standard Lean axioms.

A variety `V` over an algebraic language `L` is right coextensive without being coextensive if and
only if `L` has no closed terms (`IsEmpty (L.Term Empty)`) and `V` satisfies the identity
`x = y`, equivalently if and only if `V` contains an empty algebra and every algebra in `V` is a
subsingleton.

## Main declarations

* `Papers.arxiv_2104_12188.exists_isEmpty_model_iff_isEmpty_closedTerm`: existence of an empty
  `V`-algebra is equivalent to `IsEmpty (L.Term Empty)`.
* `Papers.arxiv_2104_12188.forall_subsingleton_model_iff_satisfiesEq_var`: every `V`-model in
  `Variety.ModelCat.{u, v, max u w} V` is a subsingleton iff `V` satisfies `x = y`.
* `Papers.arxiv_2104_12188.isRightCoextensive_and_not_isCoextensive_iff`: syntactic
  characterization of right-coextensive non-coextensive varieties (Proposition 2.8, part 1).
* `Papers.arxiv_2104_12188.isRightCoextensive_and_not_isCoextensive_iff_subsingleton_models`:
  model-theoretic characterization via empty and subsingleton algebras (Proposition 2.8, part 2).
* `Papers.arxiv_2104_12188.subsingletonEmptyLanguage`,
  `Papers.arxiv_2104_12188.subsingletonEmptyVariety`,
  `Papers.arxiv_2104_12188.isRightCoextensive_and_not_isCoextensive_subsingletonEmptyVariety`:
  non-vacuity witness (the empty-signature variety of sets satisfying `x = y`).

## Source correspondence

* `coextensive.tex` (`arXiv:2104.12188`, `v1`):
  - Proposition 2.8 (`coextensive.tex:561–586`, ``):
    `isRightCoextensive_and_not_isCoextensive_iff`,
    `isRightCoextensive_and_not_isCoextensive_iff_subsingleton_models`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2104_12188

open CategoryTheory CategoryTheory.Limits FirstOrder FirstOrder.Language

section RightCoextensiveClassification

universe u v w w'

private theorem isEmpty_functions_zero_of_isEmpty_closedTerm {L : Language.{u, v}}
    (hEmp : IsEmpty (L.Term Empty)) : IsEmpty (L.Functions 0) :=
  ⟨fun f ↦ hEmp.false (Term.func f Fin.elim0)⟩

private def emptyModelOfIsEmptyClosedTerm {L : Language.{u, v}}
    (V : L.Variety) (hEmp : IsEmpty (L.Term Empty)) :
    Variety.ModelCat.{u, v, w'} V :=
  let empStr : L.Structure PEmpty.{w' + 1} :=
    { funMap := fun {n} f x ↦ match n with
        | 0 => False.elim ((isEmpty_functions_zero_of_isEmpty_closedTerm hEmp).false f)
        | _ + 1 => (x 0).elim
      RelMap := fun _ _ ↦ False }
  have hMod : @Variety.Models L V PEmpty.{w' + 1} empStr := by
    let _ : L.Structure PEmpty.{w' + 1} := empStr
    intro e _ v
    rcases e with ⟨n, t₁, _⟩
    cases n with
    | zero => exact False.elim (hEmp.false (t₁.relabel Fin.elim0))
    | succ _ => exact (v 0).elim
  @Quasivariety.ModelCat.mk L V.toQuasivariety PEmpty.{w' + 1} empStr
    ((@Variety.toQuasivariety_models_iff L V PEmpty.{w' + 1} empStr).mpr hMod)

private def isInitialOfIsEmpty {L : Language.{u, v}} [L.IsAlgebraic] {V : L.Variety}
    (hEmp : IsEmpty (L.Term Empty)) (E : Variety.ModelCat.{u, v, w'} V)
    (hE : IsEmpty E.carrier) : IsInitial E :=
  have hFunc0 : IsEmpty (L.Functions 0) := isEmpty_functions_zero_of_isEmpty_closedTerm hEmp
  IsInitial.ofUniqueHom
    (fun _ ↦ Quasivariety.ModelCat.ofHom
      { toFun := hE.elim
        map_fun' := fun {n} f x ↦ match n with
          | 0 => False.elim (hFunc0.false f)
          | _ + 1 => hE.elim (x 0)
        map_rel' := fun r _ _ ↦ isEmptyElim r })
    (fun _ _ ↦ Quasivariety.ModelCat.hom_ext fun e ↦ hE.elim e)

private theorem hom_of_subsingleton_empty_and_nonempty {L : Language.{u, v}} [L.IsAlgebraic]
    {V : L.Variety} {A B : Variety.ModelCat.{u, v, w'} V}
    (hBsub : Subsingleton B.carrier) (hBne : Nonempty B.carrier) :
    Nonempty (A ⟶ B) :=
  ⟨Quasivariety.ModelCat.ofHom
    { toFun := fun _ ↦ Classical.arbitrary B.carrier
      map_fun' := fun _ _ ↦ hBsub.elim _ _
      map_rel' := fun r _ _ ↦ isEmptyElim r }⟩

private theorem isRightCoextensive_of_isEmpty_closedTerm_and_subsingleton
    {L : Language.{u, v}} [L.IsAlgebraic] {V : L.Variety}
    (hEmp : IsEmpty (L.Term Empty))
    (hSub : ∀ X : Variety.ModelCat.{u, v, w'} V, Subsingleton X.carrier) :
    IsRightCoextensive (Variety.ModelCat.{u, v, w'} V) := by
  rw [isRightCoextensive_iff]
  refine ⟨fun {X Y Z} h ↦ ?_, fun {X Y A' Z B'} f h g p₁ p₂ hp₁ hp₂ ↦ ?_⟩
  · by_cases hXe : IsEmpty X.carrier
    · have hXYe : IsEmpty (X ⨯ Y : Variety.ModelCat.{u, v, w'} V).carrier :=
        ⟨fun z ↦ hXe.false ((Limits.prod.fst : X ⨯ Y ⟶ X).hom z)⟩
      have hfst : Function.Bijective (Limits.prod.fst : X ⨯ Y ⟶ X).hom :=
        ⟨fun z₁ _ _ ↦ hXYe.elim z₁, fun x ↦ hXe.elim x⟩
      have _ : IsIso (Limits.prod.fst : X ⨯ Y ⟶ X) :=
        (Quasivariety.ModelCat.isIso_iff_bijective _).mpr hfst
      exact (IsPushout.of_horiz_isIso (f := (Limits.prod.fst : X ⨯ Y ⟶ X)) (g := h)
        (inl := inv (Limits.prod.fst : X ⨯ Y ⟶ X) ≫ h) (inr := 𝟙 Z) ⟨by simp⟩).hasPushout
    · by_cases hZe : IsEmpty Z.carrier
      · have hXYe : IsEmpty (X ⨯ Y : Variety.ModelCat.{u, v, w'} V).carrier :=
          ⟨fun z ↦ hZe.false (h.hom z)⟩
        let inrZ : Z ⟶ X :=
          Quasivariety.ModelCat.ofHom
            { toFun := hZe.elim
              map_fun' := fun {n} f' xs ↦ match n with
                | 0 => False.elim ((isEmpty_functions_zero_of_isEmpty_closedTerm hEmp).false f')
                | _ + 1 => hZe.elim (xs 0)
              map_rel' := fun r _ _ ↦ isEmptyElim r }
        have hcomm : (Limits.prod.fst : X ⨯ Y ⟶ X) ≫ 𝟙 X = h ≫ inrZ :=
          Quasivariety.ModelCat.hom_ext fun z ↦ hXYe.elim z
        have hp : IsPushout (Limits.prod.fst : X ⨯ Y ⟶ X) h (𝟙 X) inrZ :=
          IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hcomm
            (fun s ↦ s.inl)
            (fun _ ↦ Category.id_comp _)
            (fun _ ↦ Quasivariety.ModelCat.hom_ext fun z ↦ hZe.elim z)
            (fun _ _ hm₁ _ ↦ (Category.id_comp _).symm.trans hm₁))
        exact hp.hasPushout
      · have hZne : Nonempty Z.carrier := not_isEmpty_iff.mp hZe
        obtain ⟨inlXZ⟩ := hom_of_subsingleton_empty_and_nonempty (A := X) (B := Z) (hSub Z) hZne
        have hcomm : (Limits.prod.fst : X ⨯ Y ⟶ X) ≫ inlXZ = h ≫ 𝟙 Z :=
          Quasivariety.ModelCat.hom_ext fun _ ↦ (hSub Z).elim _ _
        have hp : IsPushout (Limits.prod.fst : X ⨯ Y ⟶ X) h inlXZ (𝟙 Z) :=
          IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hcomm
            (fun s ↦ s.inr)
            (fun s ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ (hSub s.pt).elim _ _)
            (fun _ ↦ Category.id_comp _)
            (fun _ _ _ hm₂ ↦ (Category.id_comp _).symm.trans hm₂))
        exact hp.hasPushout
  · rw [nonempty_isLimit_binaryFan_iff_bijective]
    refine ⟨fun z₁ z₂ _ ↦ (hSub Z).elim z₁ z₂, fun ⟨a, b⟩ ↦ ?_⟩
    have hZne : Nonempty Z.carrier := by
      by_contra hZe
      have hZe' : IsEmpty Z.carrier := not_nonempty_iff.mp hZe
      have hXYe : IsEmpty (X ⨯ Y : Variety.ModelCat.{u, v, w'} V).carrier :=
        ⟨fun z ↦ hZe'.false (h.hom z)⟩
      by_cases hXe : IsEmpty X.carrier
      · have hfst : Function.Bijective (Limits.prod.fst : X ⨯ Y ⟶ X).hom :=
          ⟨fun z₁ _ _ ↦ hXYe.elim z₁, fun x ↦ hXe.elim x⟩
        have _ : IsIso (Limits.prod.fst : X ⨯ Y ⟶ X) :=
          (Quasivariety.ModelCat.isIso_iff_bijective _).mpr hfst
        have _ : IsIso p₁ := hp₁.isIso_inr_of_isIso
        exact hZe'.false ((inv p₁).hom a)
      · by_cases hYe : IsEmpty Y.carrier
        · have hsnd : Function.Bijective (Limits.prod.snd : X ⨯ Y ⟶ Y).hom :=
            ⟨fun z₁ _ _ ↦ hXYe.elim z₁, fun y ↦ hYe.elim y⟩
          have _ : IsIso (Limits.prod.snd : X ⨯ Y ⟶ Y) :=
            (Quasivariety.ModelCat.isIso_iff_bijective _).mpr hsnd
          have _ : IsIso p₂ := hp₂.isIso_inr_of_isIso
          exact hZe'.false ((inv p₂).hom b)
        · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hXe
          obtain ⟨y₀⟩ := not_isEmpty_iff.mp hYe
          exact hXYe.false ((varietyProdEquiv X Y).symm (x₀, y₀))
    obtain ⟨z₀⟩ := hZne
    exact ⟨z₀, Prod.ext ((hSub A').elim _ _) ((hSub B').elim _ _)⟩

/-- A variety `V` contains an empty model in `Variety.ModelCat.{u, v, w'} V` if and only if
`L` has no closed terms (`IsEmpty (L.Term Empty)`). -/
theorem exists_isEmpty_model_iff_isEmpty_closedTerm {L : Language.{u, v}}
    (V : L.Variety) :
    (∃ X : Variety.ModelCat.{u, v, w'} V, IsEmpty X.carrier) ↔ IsEmpty (L.Term Empty) :=
  ⟨fun ⟨_, hX⟩ ↦ ⟨fun c ↦ hX.false (c.realize Empty.elim)⟩,
    fun hEmp ↦ ⟨emptyModelOfIsEmptyClosedTerm V hEmp, inferInstanceAs (IsEmpty PEmpty.{w' + 1})⟩⟩

/-- Every model in `Variety.ModelCat.{u, v, max u w} V` is a subsingleton if and only if `V`
satisfies the identity `x = y`. -/
theorem forall_subsingleton_model_iff_satisfiesEq_var {L : Language.{u, v}}
    (V : L.Variety) :
    (∀ X : Variety.ModelCat.{u, v, max u w} V, Subsingleton X.carrier) ↔
      ∀ (M : Type u) [L.Structure M], V.Models M →
        SatisfiesEquation (L := L) M (Term.var (0 : Fin 2)) (Term.var 1) := by
  refine ⟨fun hSub M _ hM ↦ ?_, fun hEq X ↦ ?_⟩
  · let F2 := varietyFree.{u, v, w} V (ULift.{max u w} (Fin 2))
    let B : Quasivariety.ModelCat.{u, v, u} V.toQuasivariety :=
      ⟨M, (V.toQuasivariety_models_iff M).mpr hM⟩
    rw [satisfiesEquation_iff]
    intro v
    let φ : F2.carrier →[L] B.carrier := Quasivariety.freeLift (B := B) (v ∘ ULift.down)
    have h01 : varietyFreeVar.{u, v, w} V (ULift.{max u w} (Fin 2)) ⟨0⟩ =
        varietyFreeVar.{u, v, w} V (ULift.{max u w} (Fin 2)) ⟨1⟩ :=
      (hSub F2).elim _ _
    have hφ := congrArg φ h01
    rw [varietyFreeVar_def, varietyFreeVar_def] at hφ
    exact (Quasivariety.freeLift_freeVar (B := B) (v ∘ ULift.down) ⟨0⟩).symm.trans
      (hφ.trans (Quasivariety.freeLift_freeVar (B := B) (v ∘ ULift.down) ⟨1⟩))
  · let F2u : Variety.ModelCat.{u, v, u} V := V.toQuasivariety.freeObj (Fin 2)
    have hF2 : SatisfiesEquation (L := L) F2u.carrier (Term.var (0 : Fin 2)) (Term.var 1) :=
      hEq F2u.carrier F2u.models_variety
    have h01 : V.toQuasivariety.freeVar (Fin 2) 0 = V.toQuasivariety.freeVar (Fin 2) 1 :=
      satisfiesEquation_iff.mp hF2 (V.toQuasivariety.freeVar (Fin 2))
    refine ⟨fun x y ↦ ?_⟩
    let φ : F2u.carrier →[L] X.carrier := Quasivariety.freeLift (B := X) ![x, y]
    have hφ := congrArg φ h01
    exact (Quasivariety.freeLift_freeVar (B := X) ![x, y] 0).symm.trans
      (hφ.trans (Quasivariety.freeLift_freeVar (B := X) ![x, y] 1))

/-- **Proposition 2.8 (``, `coextensive.tex:561–586`, syntactic form)**:
`Variety.ModelCat.{u, v, max u w} V` is right coextensive without being coextensive if and only if
`L` has no closed terms (`IsEmpty (L.Term Empty)`) and `V` satisfies the identity `x = y`. -/
theorem isRightCoextensive_and_not_isCoextensive_iff {L : Language.{u, v}} [L.IsAlgebraic]
    (V : L.Variety) :
    (IsRightCoextensive (Variety.ModelCat.{u, v, max u w} V) ∧
      ¬ IsCoextensive (Variety.ModelCat.{u, v, max u w} V)) ↔
      IsEmpty (L.Term Empty) ∧
        ∀ (M : Type u) [L.Structure M], V.Models M →
          SatisfiesEquation (L := L) M (Term.var (0 : Fin 2)) (Term.var 1) := by
  refine ⟨fun ⟨hR, hNotC⟩ ↦ ?_, fun ⟨hEmp, hEq⟩ ↦ ?_⟩
  · have hNotCD : ¬ HasCoDisjointProducts (Variety.ModelCat.{u, v, max u w} V) := fun hCD ↦
      hNotC ((isCoextensive_iff_coDisjoint_and_coUniversal _).mpr
        ⟨hCD, (hasCoUniversalProducts_iff _).mpr hR⟩)
    have hEmp : IsEmpty (L.Term Empty) :=
      not_nonempty_iff.mp
        (mt (hasCoDisjointProducts_max_iff_nonempty_closedTerm.{u, v, w} V).mpr hNotCD)
    have hSub : ∀ X : Variety.ModelCat.{u, v, max u w} V, Subsingleton X.carrier := by
      intro X
      let E : Variety.ModelCat.{u, v, max u w} V := emptyModelOfIsEmptyClosedTerm V hEmp
      let hInit : IsInitial E := isInitialOfIsEmpty hEmp E (inferInstanceAs (IsEmpty PEmpty))
      have hEEe : IsEmpty (E ⨯ E : Variety.ModelCat.{u, v, max u w} V).carrier :=
        ⟨fun z ↦ PEmpty.elim ((Limits.prod.fst : E ⨯ E ⟶ E).hom z)⟩
      have hfst : Function.Bijective (Limits.prod.fst : E ⨯ E ⟶ E).hom :=
        ⟨fun z _ _ ↦ hEEe.elim z, fun e ↦ PEmpty.elim e⟩
      have hsnd : Function.Bijective (Limits.prod.snd : E ⨯ E ⟶ E).hom :=
        ⟨fun z _ _ ↦ hEEe.elim z, fun e ↦ PEmpty.elim e⟩
      have _ : IsIso (Limits.prod.fst : E ⨯ E ⟶ E) :=
        (Quasivariety.ModelCat.isIso_iff_bijective _).mpr hfst
      have _ : IsIso (Limits.prod.snd : E ⨯ E ⟶ E) :=
        (Quasivariety.ModelCat.isIso_iff_bijective _).mpr hsnd
      let iX : E ⟶ X := hInit.to X
      have sqL : IsPushout (Limits.prod.fst : E ⨯ E ⟶ E) (Limits.prod.fst ≫ iX) iX (𝟙 X) :=
        IsPushout.of_horiz_isIso ⟨by rw [Category.comp_id]⟩
      have sqR : IsPushout (Limits.prod.snd : E ⨯ E ⟶ E) (Limits.prod.fst ≫ iX) iX (𝟙 X) :=
        IsPushout.of_horiz_isIso ⟨Quasivariety.ModelCat.hom_ext fun z ↦ hEEe.elim z⟩
      have hlim := ((isRightCoextensive_iff _).mp hR).2 iX (Limits.prod.fst ≫ iX) iX
        (𝟙 X) (𝟙 X) sqL sqR
      have hbij := (nonempty_isLimit_binaryFan_iff_bijective (𝟙 X) (𝟙 X)).mp hlim
      refine ⟨fun x y ↦ ?_⟩
      obtain ⟨z, hz⟩ := hbij.2 (x, y)
      exact (congrArg Prod.fst hz).symm.trans (congrArg Prod.snd hz)
    exact ⟨hEmp, (forall_subsingleton_model_iff_satisfiesEq_var.{u, v, w} V).mp hSub⟩
  · have hSub : ∀ X : Variety.ModelCat.{u, v, max u w} V, Subsingleton X.carrier :=
      (forall_subsingleton_model_iff_satisfiesEq_var.{u, v, w} V).mpr hEq
    refine ⟨isRightCoextensive_of_isEmpty_closedTerm_and_subsingleton hEmp hSub, fun hC ↦ ?_⟩
    have hCD := ((isCoextensive_iff_coDisjoint_and_coUniversal _).mp hC).1
    obtain ⟨c₀⟩ := (hasCoDisjointProducts_max_iff_nonempty_closedTerm.{u, v, w} V).mp hCD
    exact hEmp.false c₀

/-- **Proposition 2.8 (``, `coextensive.tex:561–586`, model-theoretic
form)**: `Variety.ModelCat.{u, v, max u w} V` is right coextensive without being coextensive if and
only if `V` contains an empty algebra and every algebra in `V` is a subsingleton (contains only the
empty algebra and singleton algebras). -/
theorem isRightCoextensive_and_not_isCoextensive_iff_subsingleton_models
    {L : Language.{u, v}} [L.IsAlgebraic] (V : L.Variety) :
    (IsRightCoextensive (Variety.ModelCat.{u, v, max u w} V) ∧
      ¬ IsCoextensive (Variety.ModelCat.{u, v, max u w} V)) ↔
      (∃ X : Variety.ModelCat.{u, v, max u w} V, IsEmpty X.carrier) ∧
        ∀ X : Variety.ModelCat.{u, v, max u w} V, Subsingleton X.carrier := by
  rw [isRightCoextensive_and_not_isCoextensive_iff,
    exists_isEmpty_model_iff_isEmpty_closedTerm,
    forall_subsingleton_model_iff_satisfiesEq_var]

end RightCoextensiveClassification

/-! ### Non-Vacuity Witness -/

section Witness

universe w

/-- Empty first-order language with no function symbols and no relation symbols. -/
def subsingletonEmptyLanguage : Language.{0, 0} :=
  ⟨fun _ ↦ PEmpty, fun _ ↦ PEmpty⟩

/-- Definitional unfolding of `subsingletonEmptyLanguage`. -/
theorem subsingletonEmptyLanguage_def :
    subsingletonEmptyLanguage = ⟨fun _ ↦ PEmpty, fun _ ↦ PEmpty⟩ := by
  rfl

/-- `subsingletonEmptyLanguage` is an algebraic language. -/
instance instIsAlgebraicSubsingletonEmptyLanguage : subsingletonEmptyLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty PEmpty)

/-- The variety of subsingleton (or empty) sets over the empty signature
`subsingletonEmptyLanguage`, cut out by the single equation `x = y`. -/
def subsingletonEmptyVariety : subsingletonEmptyLanguage.Variety :=
  ⟨{⟨2, Term.var 0, Term.var 1⟩}⟩

/-- Definitional unfolding of `subsingletonEmptyVariety`. -/
theorem subsingletonEmptyVariety_def :
    subsingletonEmptyVariety = ⟨{⟨2, Term.var 0, Term.var 1⟩}⟩ := by
  rfl

private theorem isEmpty_closedTerm_subsingletonEmptyLanguage :
    IsEmpty (subsingletonEmptyLanguage.Term Empty) :=
  ⟨fun t ↦ by
    cases t with
    | var e => exact e.elim
    | func f _ => exact f.elim⟩

/-- Concrete non-vacuity witness for Proposition 2.8: `subsingletonEmptyVariety` is right
coextensive without being coextensive in every carrier universe `w`. -/
theorem isRightCoextensive_and_not_isCoextensive_subsingletonEmptyVariety :
    IsRightCoextensive (Variety.ModelCat.{0, 0, w} subsingletonEmptyVariety) ∧
      ¬ IsCoextensive (Variety.ModelCat.{0, 0, w} subsingletonEmptyVariety) := by
  rw [isRightCoextensive_and_not_isCoextensive_iff.{0, 0, w}]
  refine ⟨isEmpty_closedTerm_subsingletonEmptyLanguage, fun M _ hM ↦ ?_⟩
  exact hM ⟨2, Term.var 0, Term.var 1⟩ (Set.mem_singleton _)

end Witness

end Papers.arxiv_2104_12188
