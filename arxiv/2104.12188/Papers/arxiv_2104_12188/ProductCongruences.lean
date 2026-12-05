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
# Free-Algebra Pushouts, Diagonalising Terms, and Product Congruences

Second part of Section 2 (`coextensive.tex:275–383`) and Proposition 3.3 (`coextensive.tex:624–640`)
of D. N. Broodryk, *Characterization of coextensive varieties of universal algebras II*
(`arXiv:2104.12188`), proved under standard Lean axioms.

## Source correspondence

* `coextensive.tex:275`: `isCoextensive_commSemiringVariety`.
* `coextensive.tex:285–310` (Diagram 6): `isPushout_diagramSix_left`, `isPushout_diagramSix_right`.
* `coextensive.tex:312–326` (Proposition 2.2, ``):
  `exists_closedTerm_varietyInitial`, `exists_term_diagramSixObj`, `exists_finTerm_diagramSixObj`,
  `hasDiagonalisingTerm_of_isCoextensive`, `etaHom_deltaMap`, `isIso_etaHom_iff_bijective_deltaMap`.
* `coextensive.tex:328–382` (Proposition 2.3, ``, Diagram 7):
  `IsReflexiveHomRel`, `fstHomRel`, `sndHomRel`, `exists_reflexiveHomRel_prod_decomp`,
  `exists_congruence_prod_decomp`, `quotientProdCongruenceEquiv`,
  `coextensivityForHom_of_surjective`.
* `coextensive.tex:624–640` (Proposition 3.3, ``):
  `hasCoDisjointProducts_of_hasDiagonalisingTerm`, `isLeftCoextensive_of_hasDiagonalisingTerm`,
  `diagonalisingTerm_properties`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for Section 3 items).
-/

public section

namespace Papers.arxiv_2104_12188

open CategoryTheory CategoryTheory.Limits FirstOrder FirstOrder.Language

universe u v w w₁ w₂

/-! ### Coextensivity of Commutative Semirings -/

/-- The variety of commutative semirings is coextensive in every carrier universe `w`. -/
theorem isCoextensive_commSemiringVariety :
    IsCoextensive (Variety.ModelCat.{0, 0, w} commSemiringVariety) :=
  (isCoextensive_iff_coDisjoint_and_coUniversal _).mpr
    ⟨hasCoDisjointProducts_commSemiringVariety, hasCoUniversalProducts_commSemiringVariety⟩

/-! ### Free-Algebra Pushout Squares and Term Generation -/

private theorem isPushout_diagramSix_aux {L : Language.{u, v}} [L.IsAlgebraic] (V : L.Variety)
    (X : Type (max u w)) (π : varietyInitialSq.{u, v, w} V ⟶ varietyInitial.{u, v, w} V)
    (proj : diagramSixObj V X ⟶ varietyFree V X)
    (hinl : (coprod.inl : varietyFree V X ⟶ diagramSixObj V X) ≫ proj = 𝟙 (varietyFree V X))
    (hinr : (coprod.inr : varietyInitialSq.{u, v, w} V ⟶ diagramSixObj V X) ≫ proj =
      π ≫ (isInitialVarietyInitial.{u, v, w} V).to (varietyFree V X)) :
    IsPushout π (coprod.inr : varietyInitialSq.{u, v, w} V ⟶ diagramSixObj V X)
      ((isInitialVarietyInitial.{u, v, w} V).to (varietyFree V X)) proj := by
  let hI := isInitialVarietyInitial.{u, v, w} V
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hinr.symm
    (fun s ↦ (coprod.inl : varietyFree V X ⟶ diagramSixObj V X) ≫ s.inr) (fun _ ↦ hI.hom_ext _ _)
    (fun s ↦ by
      apply coprod.hom_ext
      · rw [← Category.assoc, hinl, Category.id_comp]
      · rw [← Category.assoc, hinr, Category.assoc,
            hI.hom_ext (hI.to (varietyFree V X) ≫ _) s.inl, s.condition])
    (fun s m _ hm₂ ↦ by rw [← hm₂, ← Category.assoc, hinl, Category.id_comp]))

/-- First-projection pushout square of `varietyInitialSq V` into `diagramSixObj V X`. -/
theorem isPushout_diagramSix_left {L : Language.{u, v}} [L.IsAlgebraic] (V : L.Variety)
    (X : Type (max u w)) :
    IsPushout (Limits.prod.fst : varietyInitialSq.{u, v, w} V ⟶ varietyInitial.{u, v, w} V)
      (coprod.inr : varietyInitialSq.{u, v, w} V ⟶ diagramSixObj V X)
      ((isInitialVarietyInitial.{u, v, w} V).to (varietyFree V X)) (diagramSixLeftProj V X) :=
  isPushout_diagramSix_aux V X Limits.prod.fst (diagramSixLeftProj V X)
    (inl_diagramSixLeftProj V X) (inr_diagramSixLeftProj V X)

/-- Second-projection pushout square of `varietyInitialSq V` into `diagramSixObj V X`. -/
theorem isPushout_diagramSix_right {L : Language.{u, v}} [L.IsAlgebraic] (V : L.Variety)
    (X : Type (max u w)) :
    IsPushout (Limits.prod.snd : varietyInitialSq.{u, v, w} V ⟶ varietyInitial.{u, v, w} V)
      (coprod.inr : varietyInitialSq.{u, v, w} V ⟶ diagramSixObj V X)
      ((isInitialVarietyInitial.{u, v, w} V).to (varietyFree V X)) (diagramSixRightProj V X) :=
  isPushout_diagramSix_aux V X Limits.prod.snd (diagramSixRightProj V X)
    (inl_diagramSixRightProj V X) (inr_diagramSixRightProj V X)

private def closedTermSubstructure (L : Language.{u, v}) (M : Type*) [L.Structure M] :
    L.Substructure M where
  carrier := {x : M | ∃ c : L.Term Empty, c.realize Empty.elim = x}
  fun_mem {_} f _ hx := by
    choose c hc using hx; exact ⟨Term.func f c, by simp [Term.realize_func, hc]⟩

/-- Every element of `varietyInitial V` is the realization of a closed term `c : L.Term Empty`. -/
theorem exists_closedTerm_varietyInitial {L : Language.{u, v}} (V : L.Variety)
    (a : (varietyInitial.{u, v, w} V).carrier) :
    ∃ c : L.Term Empty, c.realize Empty.elim = a := by
  let F₀ := varietyInitial.{u, v, w} V; let S := closedTermSubstructure L F₀.carrier
  let SObj := Variety.ModelCat.of V S (F₀.models_variety.substructure S)
  let sec : F₀ ⟶ SObj := (isInitialVarietyInitial.{u, v, w} V).to SObj
  have ha : (sec.hom a).1 = a := Quasivariety.ModelCat.congr_hom
    ((isInitialVarietyInitial.{u, v, w} V).hom_ext
      (sec ≫ Quasivariety.ModelCat.ofHom S.subtype.toHom) (𝟙 F₀)) a
  obtain ⟨c, hc⟩ := (sec.hom a).2
  exact ⟨c, hc.trans ha⟩

private def diagramSixTermSubstructure {L : Language.{u, v}} [L.IsAlgebraic]
    (V : L.Variety) (X : Type (max u w)) : L.Substructure (diagramSixObj V X).carrier where
  carrier := {z : (diagramSixObj V X).carrier |
    ∃ u : L.Term (X ⊕ (varietyInitialSq.{u, v, w} V).carrier),
      u.realize (Sum.elim
        (fun x : X ↦ (coprod.inl : varietyFree V X ⟶ diagramSixObj V X).hom (varietyFreeVar V X x))
        (coprod.inr : varietyInitialSq.{u, v, w} V ⟶ diagramSixObj V X).hom) = z}
  fun_mem {_} f _ hz := by
    choose u hu using hz; exact ⟨Term.func f u, by simp [Term.realize_func, hu]⟩

/-- Every element of `diagramSixObj V X` is realized by a term in `X` and `varietyInitialSq V`. -/
theorem exists_term_diagramSixObj {L : Language.{u, v}} [L.IsAlgebraic]
    (V : L.Variety) (X : Type (max u w)) (z : (diagramSixObj V X).carrier) :
    ∃ u : L.Term (X ⊕ (varietyInitialSq.{u, v, w} V).carrier),
      u.realize (Sum.elim
        (fun x : X ↦ (coprod.inl : varietyFree V X ⟶ diagramSixObj V X).hom (varietyFreeVar V X x))
        (coprod.inr : varietyInitialSq.{u, v, w} V ⟶ diagramSixObj V X).hom) = z := by
  let FX := varietyFree V X; let F₀Sq := varietyInitialSq.{u, v, w} V; let D := diagramSixObj V X
  let S := diagramSixTermSubstructure V X
  let SObj := Variety.ModelCat.of V S (D.models_variety.substructure S)
  let subHom : SObj ⟶ D := Quasivariety.ModelCat.ofHom S.subtype.toHom
  let genMap : X → SObj.carrier := fun x ↦
    ⟨(coprod.inl : FX ⟶ D).hom (varietyFreeVar V X x), Term.var (Sum.inl x), rfl⟩
  let s₁ : FX ⟶ SObj := Quasivariety.ModelCat.ofHom (Quasivariety.freeLift (B := SObj) genMap)
  have hs₁ : s₁ ≫ subHom = (coprod.inl : FX ⟶ D) := by
    refine Quasivariety.ModelCat.hom_ext fun y ↦ DFunLike.congr_fun
      (Quasivariety.freeObj_hom_ext fun x ↦ ?_) y
    change (Quasivariety.freeLift (B := SObj) genMap (V.toQuasivariety.freeVar X x)).1 =
      (coprod.inl : FX ⟶ D).hom (V.toQuasivariety.freeVar X x)
    rw [Quasivariety.freeLift_freeVar, ← varietyFreeVar_def]
  let s₂ : F₀Sq ⟶ SObj := Quasivariety.ModelCat.ofHom
    { toFun := fun c ↦ ⟨(coprod.inr : F₀Sq ⟶ D).hom c, Term.var (Sum.inr c), rfl⟩
      map_fun' := fun f cs ↦ Subtype.ext ((coprod.inr : F₀Sq ⟶ D).hom.map_fun f cs)
      map_rel' := fun r _ _ ↦ isEmptyElim r }
  have hsec : coprod.desc s₁ s₂ ≫ subHom = 𝟙 D := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, hs₁, Category.comp_id]
    · rw [coprod.inr_desc_assoc]; exact Quasivariety.ModelCat.hom_ext fun _ ↦ rfl
  obtain ⟨u, hu⟩ := ((coprod.desc s₁ s₂).hom z).2
  exact ⟨u, hu.trans (Quasivariety.ModelCat.congr_hom hsec z)⟩

private theorem exists_finSum_term {L : Language.{u, v}} {α β M : Type*} [L.Structure M]
    (u : L.Term (α ⊕ β)) (vα : α → M) (vβ : β → M) :
    ∃ (n m : ℕ) (u' : L.Term (Fin n ⊕ Fin m)) (xs : Fin n → α) (cs : Fin m → β),
      u'.realize (Sum.elim (vα ∘ xs) (vβ ∘ cs)) = u.realize (Sum.elim vα vβ) := by
  classical
  let eα := u.varFinsetLeft.equivFin; let u₁ := u.restrictVarLeft eα
  let xs : Fin u.varFinsetLeft.card → α := fun i ↦ (eα.symm i).1
  have hu₁ : u₁.realize (Sum.elim (vα ∘ xs) vβ) = u.realize (Sum.elim vα vβ) :=
    Term.realize_restrictVarLeft vα fun a ↦ by simp [xs]
  let u₂ := u₁.relabel Sum.swap; let eβ := u₂.varFinsetLeft.equivFin
  let u₃ := u₂.restrictVarLeft eβ
  let cs : Fin u₂.varFinsetLeft.card → β := fun j ↦ (eβ.symm j).1
  have hu₃ : u₃.realize (Sum.elim (vβ ∘ cs) (vα ∘ xs)) = u₂.realize (Sum.elim vβ (vα ∘ xs)) :=
    Term.realize_restrictVarLeft vβ fun b ↦ by simp [cs]
  refine ⟨u.varFinsetLeft.card, u₂.varFinsetLeft.card, u₃.relabel Sum.swap, xs, cs, ?_⟩
  have hs₁ : Sum.elim (vα ∘ xs) (vβ ∘ cs) ∘ Sum.swap = Sum.elim (vβ ∘ cs) (vα ∘ xs) := by
    funext s; cases s <;> rfl
  have hs₂ : Sum.elim vβ (vα ∘ xs) ∘ Sum.swap = Sum.elim (vα ∘ xs) vβ := by
    funext s; cases s <;> rfl
  rw [Term.realize_relabel, hs₁, hu₃, Term.realize_relabel, hs₂, hu₁]

/-- Every element of `diagramSixObj V X` is realized by an `(n + m)`-ary term evaluated at `n`
generators in `X` and `m` constant pairs in `varietyInitialSq V`. -/
theorem exists_finTerm_diagramSixObj {L : Language.{u, v}} [L.IsAlgebraic]
    (V : L.Variety) (X : Type (max u w)) (z : (diagramSixObj V X).carrier) :
    ∃ (n m : ℕ) (u : L.Term (Fin n ⊕ Fin m)) (xs : Fin n → X)
      (cs : Fin m → (varietyInitialSq.{u, v, w} V).carrier),
      u.realize (Sum.elim
        (fun i ↦ (coprod.inl : varietyFree V X ⟶ diagramSixObj V X).hom (varietyFreeVar V X (xs i)))
        (fun j ↦ (coprod.inr : varietyInitialSq.{u, v, w} V ⟶ diagramSixObj V X).hom (cs j))) =
        z := by
  obtain ⟨u, hu⟩ := exists_term_diagramSixObj V X z
  obtain ⟨n, m, u', xs, cs, hu'⟩ := exists_finSum_term u
    (fun x : X ↦ (coprod.inl : varietyFree V X ⟶ diagramSixObj V X).hom (varietyFreeVar V X x))
    (coprod.inr : varietyInitialSq.{u, v, w} V ⟶ diagramSixObj V X).hom
  exact ⟨n, m, u', xs, cs, hu'.trans hu⟩

private theorem diagramSixProj_deltaMap_aux {L : Language.{u, v}} [L.IsAlgebraic]
    {V : L.Variety} {dt : DiagonalisingTerm L} (X : Type (max u w))
    (proj : diagramSixObj V X ⟶ varietyFree V X)
    (π : varietyInitialSq.{u, v, w} V ⟶ varietyInitial.{u, v, w} V)
    (hinl : (coprod.inl : varietyFree V X ⟶ diagramSixObj V X) ≫ proj = 𝟙 (varietyFree V X))
    (hinr : (coprod.inr : varietyInitialSq.{u, v, w} V ⟶ diagramSixObj V X) ≫ proj =
      π ≫ (isInitialVarietyInitial.{u, v, w} V).to (varietyFree V X))
    (val : Fin dt.k → (varietyFree V X).carrier)
    (hπ : ∀ i, ((isInitialVarietyInitial.{u, v, w} V).to (varietyFree V X)).hom
      (π.hom (initialConstPair.{u, v, w} V dt i)) = val i)
    (p : (varietyFree V X).carrier × (varietyFree V X).carrier) :
    proj.hom (deltaMap V dt X p) = dt.eval p.1 p.2 val := by
  let inlHom := (coprod.inl : varietyFree V X ⟶ diagramSixObj V X).hom
  let inrHom := (coprod.inr : varietyInitialSq.{u, v, w} V ⟶ diagramSixObj V X).hom
  have hl (x) : proj.hom (inlHom x) = x := Quasivariety.ModelCat.congr_hom hinl x
  have hr : proj.hom ∘ (fun i ↦ inrHom (initialConstPair.{u, v, w} V dt i)) = val :=
    funext fun i ↦ (Quasivariety.ModelCat.congr_hom hinr _).trans (hπ i)
  rw [deltaMap_def, dt.map_eval, hl p.1, hl p.2, hr]

/-- Applying `diagramSixLeftProj V X` to `deltaMap V dt X p` recovers `p.1`. -/
theorem diagramSixLeftProj_deltaMap {L : Language.{u, v}} [L.IsAlgebraic]
    {V : L.Variety} {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt)
    (X : Type (max u w)) (p : (varietyFree V X).carrier × (varietyFree V X).carrier) :
    (diagramSixLeftProj V X).hom (deltaMap V dt X p) = p.1 :=
  (diagramSixProj_deltaMap_aux X (diagramSixLeftProj V X) Limits.prod.fst
    (inl_diagramSixLeftProj V X) (inr_diagramSixLeftProj V X) _
    (fun i ↦ by rw [fst_initialConstPair, dt.map_leftVal]) p).trans
    ((hsat.holdsIn _ (varietyFree V X).models_variety).eval_left p.1 p.2)

/-- Applying `diagramSixRightProj V X` to `deltaMap V dt X p` recovers `p.2`. -/
theorem diagramSixRightProj_deltaMap {L : Language.{u, v}} [L.IsAlgebraic]
    {V : L.Variety} {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt)
    (X : Type (max u w)) (p : (varietyFree V X).carrier × (varietyFree V X).carrier) :
    (diagramSixRightProj V X).hom (deltaMap V dt X p) = p.2 :=
  (diagramSixProj_deltaMap_aux X (diagramSixRightProj V X) Limits.prod.snd
    (inl_diagramSixRightProj V X) (inr_diagramSixRightProj V X) _
    (fun i ↦ by rw [snd_initialConstPair, dt.map_rightVal]) p).trans
    ((hsat.holdsIn _ (varietyFree V X).models_variety).eval_right p.1 p.2)

/-- Right-inverse identity `η_X(δ_X(x, y)) = (x, y)` across `varietyProdEquiv`. -/
theorem etaHom_deltaMap {L : Language.{u, v}} [L.IsAlgebraic]
    {V : L.Variety} {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt)
    (X : Type (max u w)) (p : (varietyFree V X).carrier × (varietyFree V X).carrier) :
    varietyProdEquiv (varietyFree V X) (varietyFree V X)
      ((etaHom V X).hom (deltaMap V dt X p)) = p :=
  Prod.ext
    ((fst_varietyProdEquiv _ _ _).trans ((Quasivariety.ModelCat.congr_hom (etaHom_fst V X) _).trans
      (diagramSixLeftProj_deltaMap hsat X p)))
    ((snd_varietyProdEquiv _ _ _).trans ((Quasivariety.ModelCat.congr_hom (etaHom_snd V X) _).trans
      (diagramSixRightProj_deltaMap hsat X p)))

/-- Categorical-product form of `etaHom_deltaMap` via `(varietyProdEquiv _ _).symm`. -/
theorem etaHom_deltaMap_eq_symm {L : Language.{u, v}} [L.IsAlgebraic]
    {V : L.Variety} {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt)
    (X : Type (max u w)) (p : (varietyFree V X).carrier × (varietyFree V X).carrier) :
    (etaHom V X).hom (deltaMap V dt X p) =
      (varietyProdEquiv (varietyFree V X) (varietyFree V X)).symm p :=
  (varietyProdEquiv (varietyFree V X) (varietyFree V X)).eq_symm_apply.mpr
    (etaHom_deltaMap hsat X p)

/-- When `V` satisfies `dt`, `etaHom V X` is an isomorphism iff `deltaMap V dt X` is bijective. -/
theorem isIso_etaHom_iff_bijective_deltaMap {L : Language.{u, v}} [L.IsAlgebraic]
    {V : L.Variety} {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt)
    (X : Type (max u w)) :
    IsIso (etaHom V X) ↔ Function.Bijective (deltaMap V dt X) := by
  rw [Quasivariety.ModelCat.isIso_iff_bijective]
  let e := varietyProdEquiv (varietyFree V X) (varietyFree V X)
  have hcomp_bij : Function.Bijective (etaHom V X).hom ↔
      Function.Bijective (e ∘ (etaHom V X).hom) :=
    ⟨fun h ↦ e.bijective.comp h, fun h ↦ by
      rw [show (etaHom V X).hom = e.symm ∘ (e ∘ (etaHom V X).hom) from
        funext fun _ ↦ (e.symm_apply_apply _).symm]
      exact e.symm.bijective.comp h⟩
  rw [hcomp_bij]
  have hrinv : Function.LeftInverse (e ∘ (etaHom V X).hom) (deltaMap V dt X) :=
    etaHom_deltaMap hsat X
  refine ⟨fun hbij ↦ ⟨hrinv.injective, fun z ↦ ⟨e ((etaHom V X).hom z),
      hbij.1 (hrinv (e ((etaHom V X).hom z)))⟩⟩,
    fun hδ ↦ ⟨fun z₁ z₂ hz ↦ ?_, hrinv.surjective⟩⟩
  obtain ⟨p₁, rfl⟩ := hδ.2 z₁; obtain ⟨p₂, rfl⟩ := hδ.2 z₂
  rw [(hrinv p₁).symm.trans (hz.trans (hrinv p₂))]

/-! ### Coextensive Varieties Have Diagonalising Terms -/

/-- Every coextensive variety over an algebraic language possesses a diagonalising term. -/
theorem hasDiagonalisingTerm_of_isCoextensive {L : Language.{u, v}} [L.IsAlgebraic]
    (V : L.Variety) (hCoex : IsCoextensive (Variety.ModelCat.{u, v, max u w} V)) :
    HasDiagonalisingTerm V := by
  let X := ULift.{max u w} (Fin 2); let FX := varietyFree V X
  let F₀ := varietyInitial.{u, v, w} V; let F₀Sq := varietyInitialSq.{u, v, w} V
  let D := diagramSixObj V X
  have hRight := ((isCoextensive_iff_left_and_right _).mp hCoex).2
  obtain ⟨c₀⟩ : Nonempty (L.Term Empty) :=
    (hasCoDisjointProducts_max_iff_nonempty_closedTerm V).mp
      ((isCoextensive_iff_coDisjoint_and_coUniversal _).mp hCoex).1
  have hlim := ((isRightCoextensive_iff _).mp hRight).2
    ((isInitialVarietyInitial.{u, v, w} V).to FX) coprod.inr
    ((isInitialVarietyInitial.{u, v, w} V).to FX)
    (diagramSixLeftProj V X) (diagramSixRightProj V X)
    (isPushout_diagramSix_left V X) (isPushout_diagramSix_right V X)
  obtain ⟨z, hz⟩ := ((nonempty_isLimit_binaryFan_iff_bijective
    (diagramSixLeftProj V X) (diagramSixRightProj V X)).mp hlim).2
    (varietyFreeVar V X ⟨0⟩, varietyFreeVar V X ⟨1⟩)
  have hz₁ : (diagramSixLeftProj V X).hom z = varietyFreeVar V X ⟨0⟩ := congrArg Prod.fst hz
  have hz₂ : (diagramSixRightProj V X).hom z = varietyFreeVar V X ⟨1⟩ := congrArg Prod.snd hz
  obtain ⟨n, m, u', xs, cs, hu'⟩ := exists_finTerm_diagramSixObj V X z
  let u₃ : L.Term (Fin 2 ⊕ Fin m) := u'.relabel (Sum.map (ULift.down ∘ xs) id)
  have hu₃ : u₃.realize (Sum.elim
      (fun j : Fin 2 ↦ (coprod.inl : FX ⟶ D).hom (varietyFreeVar V X ⟨j⟩))
      ((coprod.inr : F₀Sq ⟶ D).hom ∘ cs)) = z := by
    have hmap : Sum.elim (fun j : Fin 2 ↦ (coprod.inl : FX ⟶ D).hom (varietyFreeVar V X ⟨j⟩))
        ((coprod.inr : F₀Sq ⟶ D).hom ∘ cs) ∘ Sum.map (ULift.down ∘ xs) id =
      Sum.elim (fun i ↦ (coprod.inl : FX ⟶ D).hom (varietyFreeVar V X (xs i)))
        (fun j ↦ (coprod.inr : F₀Sq ⟶ D).hom (cs j)) := by funext s; cases s <;> rfl
    rw [Term.realize_relabel, hmap, hu']
  choose eL heL using fun i : Fin m ↦
    exists_closedTerm_varietyInitial V ((Limits.prod.fst : F₀Sq ⟶ F₀).hom (cs i))
  choose eR heR using fun i : Fin m ↦
    exists_closedTerm_varietyInitial V ((Limits.prod.snd : F₀Sq ⟶ F₀).hom (cs i))
  let dt : DiagonalisingTerm L :=
    { k := m + 1, k_pos := Nat.le_add_left 1 m
      term := u₃.relabel (Sum.map id Fin.castSucc)
      leftConst := Fin.snoc eL c₀, rightConst := Fin.snoc eR c₀ }
  have hclosed_FX (c : L.Term Empty) :
      ((isInitialVarietyInitial.{u, v, w} V).to FX).hom (c.realize Empty.elim) =
        c.realize Empty.elim := by
    rw [← HomClass.realize_term ((isInitialVarietyInitial.{u, v, w} V).to FX).hom]
    exact congrArg c.realize (funext fun e ↦ e.elim)
  have hFX_eval (proj : D ⟶ FX) (π : F₀Sq ⟶ F₀)
      (hinl : (coprod.inl : FX ⟶ D) ≫ proj = 𝟙 FX)
      (hinr : (coprod.inr : F₀Sq ⟶ D) ≫ proj = π ≫ (isInitialVarietyInitial.{u, v, w} V).to FX)
      (eC : Fin m → L.Term Empty) (heC : ∀ i, (eC i).realize Empty.elim = π.hom (cs i))
      (val : Fin dt.k → FX.carrier)
      (hval : ∀ i : Fin m, val i.castSucc = (eC i).realize Empty.elim)
      {target : FX.carrier} (htarget : proj.hom z = target) :
      dt.eval (varietyFreeVar V X ⟨0⟩) (varietyFreeVar V X ⟨1⟩) val = target := by
    have hproj := congrArg proj.hom hu₃
    rw [← HomClass.realize_term proj.hom, htarget] at hproj
    refine Eq.trans ?_ hproj
    rw [dt.eval_def, Term.realize_relabel]; congr 1; funext s; cases s with
    | inl j => fin_cases j <;> exact (Quasivariety.ModelCat.congr_hom hinl _).symm
    | inr i =>
      have h₁ : proj.hom ((coprod.inr : F₀Sq ⟶ D).hom (cs i)) =
          ((isInitialVarietyInitial.{u, v, w} V).to FX).hom (π.hom (cs i)) :=
        Quasivariety.ModelCat.congr_hom hinr (cs i)
      rw [← heC i, hclosed_FX] at h₁
      simp only [Function.comp_apply, Sum.map_inr, Sum.elim_inr, hval i, h₁]
  have hFX_left := hFX_eval (diagramSixLeftProj V X) Limits.prod.fst
    (inl_diagramSixLeftProj V X) (inr_diagramSixLeftProj V X) eL heL (dt.leftVal FX.carrier)
    (fun i ↦ by simp [dt.leftVal_def, dt]) hz₁
  have hFX_right := hFX_eval (diagramSixRightProj V X) Limits.prod.snd
    (inl_diagramSixRightProj V X) (inr_diagramSixRightProj V X) eR heR (dt.rightVal FX.carrier)
    (fun i ↦ by simp [dt.rightVal_def, dt]) hz₂
  rw [hasDiagonalisingTerm_iff]; refine ⟨dt, ?_⟩
  rw [satisfiesDiagonalisingTerm_iff]; intro M _ hM; rw [dt.holdsIn_iff]
  let B : Quasivariety.ModelCat.{u, v, u} V.toQuasivariety :=
    ⟨M, (V.toQuasivariety_models_iff M).mpr hM⟩
  let liftXY (x y : M) : FX.carrier →[L] B :=
    Quasivariety.freeLift (B := B) fun a ↦ ![x, y] a.down
  have hlift₀ (x y : M) : liftXY x y (varietyFreeVar V X ⟨0⟩) = x := by
    rw [varietyFreeVar_def]
    exact Quasivariety.freeLift_freeVar (B := B) (fun a : X ↦ ![x, y] a.down) (⟨0⟩ : X)
  have hlift₁ (x y : M) : liftXY x y (varietyFreeVar V X ⟨1⟩) = y := by
    rw [varietyFreeVar_def]
    exact Quasivariety.freeLift_freeVar (B := B) (fun a : X ↦ ![x, y] a.down) (⟨1⟩ : X)
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have h := congrArg (liftXY x y) hFX_left
    rwa [dt.map_eval, show liftXY x y ∘ dt.leftVal FX.carrier = dt.leftVal M from
      funext (dt.map_leftVal (liftXY x y)), hlift₀, hlift₁] at h
  · have h := congrArg (liftXY x y) hFX_right
    rwa [dt.map_eval, show liftXY x y ∘ dt.rightVal FX.carrier = dt.rightVal M from
      funext (dt.map_rightVal (liftXY x y)), hlift₀, hlift₁] at h

/-! ### Left Coextensivity of Varieties with a Diagonalising Term -/

private theorem isPushout_prod_map_fst_of_satisfiesDiagonalisingTerm
    {L : Language.{u, v}} [L.IsAlgebraic] {V : L.Variety} {dt : DiagonalisingTerm L}
    (hsat : SatisfiesDiagonalisingTerm V dt)
    {X Y A' B' : Variety.ModelCat.{u, v, w} V} (f : X ⟶ A') (g : Y ⟶ B') :
    IsPushout (Limits.prod.fst : X ⨯ Y ⟶ X) (Limits.prod.map f g)
      f (Limits.prod.fst : A' ⨯ B' ⟶ A') := by
  let eXY := varietyProdEquiv X Y; let eAB := varietyProdEquiv A' B'
  let x₀ : X.carrier := dt.leftVal X.carrier ⟨0, dt.k_pos⟩
  let y₀ : Y.carrier := dt.leftVal Y.carrier ⟨0, dt.k_pos⟩
  have hmap_symm (x : X.carrier) (y : Y.carrier) :
      (Limits.prod.map f g).hom (eXY.symm (x, y)) = eAB.symm (f.hom x, g.hom y) := by
    refine eAB.injective ((Prod.ext ?_ ?_).trans (eAB.apply_symm_apply _).symm)
    · exact (fst_varietyProdEquiv _ _ _).trans
        ((Quasivariety.ModelCat.congr_hom (Limits.prod.map_fst f g) _).trans
          (congrArg f.hom (fst_varietyProdEquiv_symm X Y (x, y))))
    · exact (snd_varietyProdEquiv _ _ _).trans
        ((Quasivariety.ModelCat.congr_hom (Limits.prod.map_snd f g) _).trans
          (congrArg g.hom (snd_varietyProdEquiv_symm X Y (x, y))))
  have hcond_of (s : PushoutCocone (Limits.prod.fst : X ⨯ Y ⟶ X) (Limits.prod.map f g))
      (x : X.carrier) (y : Y.carrier) :
      s.inl.hom x = s.inr.hom (eAB.symm (f.hom x, g.hom y)) := by
    have hp : s.inl.hom ((Limits.prod.fst : X ⨯ Y ⟶ X).hom (eXY.symm (x, y))) =
        s.inr.hom ((Limits.prod.map f g).hom (eXY.symm (x, y))) :=
      Quasivariety.ModelCat.congr_hom s.condition (eXY.symm (x, y))
    rwa [fst_varietyProdEquiv_symm, hmap_symm] at hp
  have hindep (s : PushoutCocone (Limits.prod.fst : X ⨯ Y ⟶ X) (Limits.prod.map f g))
      (a : A'.carrier) (b : B'.carrier) :
      s.inr.hom (eAB.symm (a, b)) = s.inr.hom (eAB.symm (a, g.hom y₀)) := by
    have hpair : (a, b) = dt.eval (a, g.hom y₀) (f.hom x₀, b)
        (fun i ↦ (f.hom (dt.leftVal X.carrier i), g.hom (dt.rightVal Y.carrier i))) := by
      rw [dt.eval_prod]; refine Prod.ext ?_ ?_
      · change a = dt.eval a (f.hom x₀) (f.hom ∘ dt.leftVal X.carrier)
        rw [show f.hom ∘ dt.leftVal X.carrier = dt.leftVal A'.carrier from
          funext (dt.map_leftVal f.hom)]
        exact ((hsat.holdsIn A'.carrier A'.models_variety).eval_left a (f.hom x₀)).symm
      · change b = dt.eval (g.hom y₀) b (g.hom ∘ dt.rightVal Y.carrier)
        rw [show g.hom ∘ dt.rightVal Y.carrier = dt.rightVal B'.carrier from
          funext (dt.map_rightVal g.hom)]
        exact ((hsat.holdsIn B'.carrier B'.models_variety).eval_right (g.hom y₀) b).symm
    have hmap := congrArg (s.inr.hom.comp eAB.symm.toHom) hpair
    rw [dt.map_eval, show (s.inr.hom.comp eAB.symm.toHom) ∘
        (fun i ↦ (f.hom (dt.leftVal X.carrier i), g.hom (dt.rightVal Y.carrier i))) =
        dt.leftVal s.pt.carrier from
      funext fun i ↦ (hcond_of s _ _).symm.trans (dt.map_leftVal s.inl.hom i)] at hmap
    exact hmap.trans ((hsat.holdsIn s.pt.carrier s.pt.models_variety).eval_left _ _)
  let desc (s : PushoutCocone (Limits.prod.fst : X ⨯ Y ⟶ X) (Limits.prod.map f g)) : A' ⟶ s.pt :=
    Quasivariety.ModelCat.ofHom
      { toFun := fun a ↦ s.inr.hom (eAB.symm (a, g.hom y₀))
        map_fun' := fun {n} op as ↦
          (hindep s (Structure.funMap op as)
            (Structure.funMap op (fun _ : Fin n ↦ g.hom y₀))).symm.trans
            ((s.inr.hom.comp eAB.symm.toHom).map_fun op (fun j ↦ (as j, g.hom y₀)))
        map_rel' := fun r _ _ ↦ isEmptyElim r }
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk (Limits.prod.map_fst f g).symm desc
    (fun s ↦ Quasivariety.ModelCat.hom_ext fun x ↦ (hcond_of s x y₀).symm)
    (fun s ↦ Quasivariety.ModelCat.hom_ext fun z ↦ by
      change s.inr.hom (eAB.symm ((Limits.prod.fst : A' ⨯ B' ⟶ A').hom z, g.hom y₀)) = s.inr.hom z
      rw [← fst_varietyProdEquiv A' B' z, ← hindep s (eAB z).1 (eAB z).2, eAB.symm_apply_apply z])
    (fun s m _ hm₂ ↦ Quasivariety.ModelCat.hom_ext fun a ↦ by
      have hm : m.hom ((Limits.prod.fst : A' ⨯ B' ⟶ A').hom (eAB.symm (a, g.hom y₀))) = _ :=
        Quasivariety.ModelCat.congr_hom hm₂ (eAB.symm (a, g.hom y₀))
      rwa [fst_varietyProdEquiv_symm] at hm))

/-- Every variety over an algebraic language possessing a diagonalising term is left coextensive. -/
theorem isLeftCoextensive_of_hasDiagonalisingTerm {L : Language.{u, v}} [L.IsAlgebraic]
    {V : L.Variety} (hdt : HasDiagonalisingTerm V) :
    IsLeftCoextensive (Variety.ModelCat.{u, v, w} V) := by
  obtain ⟨dt, hsat⟩ := hasDiagonalisingTerm_iff.mp hdt
  rw [isLeftCoextensive_iff]
  intro X Y A' Z B' f h g p₁ p₂ hf hg ⟨hlim⟩
  let eZ : Z ≅ A' ⨯ B' := (limit.isoLimitCone ⟨BinaryFan.mk p₁ p₂, hlim⟩).symm
  have he₁ : eZ.hom ≫ Limits.prod.fst = p₁ :=
    limit.isoLimitCone_inv_π ⟨BinaryFan.mk p₁ p₂, hlim⟩ ⟨WalkingPair.left⟩
  have he₂ : eZ.hom ≫ Limits.prod.snd = p₂ :=
    limit.isoLimitCone_inv_π ⟨BinaryFan.mk p₁ p₂, hlim⟩ ⟨WalkingPair.right⟩
  have hcomm : h ≫ eZ.hom = Limits.prod.map f g := by
    apply Limits.prod.hom_ext
    · rw [Category.assoc, he₁, Limits.prod.map_fst]; exact hf.symm
    · rw [Category.assoc, he₂, Limits.prod.map_snd]; exact hg.symm
  have hp_fst := isPushout_prod_map_fst_of_satisfiesDiagonalisingTerm hsat f g
  have hp_snd : IsPushout (Limits.prod.snd : X ⨯ Y ⟶ Y) (Limits.prod.map f g)
      g (Limits.prod.snd : A' ⨯ B' ⟶ B') :=
    (isPushout_prod_map_fst_of_satisfiesDiagonalisingTerm hsat g f).of_iso
      (Limits.prod.braiding Y X) (Iso.refl Y) (Limits.prod.braiding B' A') (Iso.refl B')
      (by simp) (by simp) (by simp) (by simp)
  exact ⟨hp_fst.of_iso (Iso.refl _) (Iso.refl _) eZ.symm (Iso.refl _)
          (by simp) (by simp [← hcomm]) (by simp) (by simp [← he₁]),
         hp_snd.of_iso (Iso.refl _) (Iso.refl _) eZ.symm (Iso.refl _)
          (by simp) (by simp [← hcomm]) (by simp) (by simp [← he₂])⟩

/-! ### Reflexive Homomorphic Relations, Product Congruences, and Surjective Homomorphisms -/

/-- A homomorphic relation `R : L.Substructure (M × M)` is reflexive if `∀ x, (x, x) ∈ R`. -/
def IsReflexiveHomRel {L : Language.{u, v}} {M : Type*} [L.Structure M]
    (R : L.Substructure (M × M)) : Prop := ∀ x : M, (x, x) ∈ R

/-- Definitional equality for `IsReflexiveHomRel`. -/
theorem isReflexiveHomRel_def {L : Language.{u, v}} {M : Type*} [L.Structure M]
    (R : L.Substructure (M × M)) : IsReflexiveHomRel R = ∀ x : M, (x, x) ∈ R := by rfl

/-- Characterization of `IsReflexiveHomRel R` as membership of all diagonal pairs `(x, x)`. -/
@[simp, grind =] theorem isReflexiveHomRel_iff {L : Language.{u, v}} {M : Type*} [L.Structure M]
    {R : L.Substructure (M × M)} : IsReflexiveHomRel R ↔ ∀ x : M, (x, x) ∈ R := by rfl

/-- First-projection homomorphic relation `R_A = π₁(R)` induced by `R ⊆ (A × B) × (A × B)`. -/
def fstHomRel {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] (R : L.Substructure ((A × B) × (A × B))) :
    L.Substructure (A × A) where
  carrier := {p : A × A | ∃ b d : B, ((p.1, b), (p.2, d)) ∈ R}
  fun_mem {_} f ps hps := by
    choose bs ds hmem using hps
    exact ⟨Structure.funMap f bs, Structure.funMap f ds,
      R.fun_mem f (fun i ↦ (((ps i).1, bs i), ((ps i).2, ds i))) hmem⟩

/-- Membership in `fstHomRel R` holds iff the pair lifts to `R` for some coordinates in `B`. -/
@[simp, grind =] theorem mem_fstHomRel_iff {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] {R : L.Substructure ((A × B) × (A × B))} {p : A × A} :
    p ∈ fstHomRel R ↔ ∃ b d : B, ((p.1, b), (p.2, d)) ∈ R := by rfl

/-- Second-projection homomorphic relation `R_B = π₂(R)` induced by `R ⊆ (A × B) × (A × B)`. -/
def sndHomRel {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] (R : L.Substructure ((A × B) × (A × B))) :
    L.Substructure (B × B) where
  carrier := {q : B × B | ∃ a c : A, ((a, q.1), (c, q.2)) ∈ R}
  fun_mem {_} f qs hqs := by
    choose as cs hmem using hqs
    exact ⟨Structure.funMap f as, Structure.funMap f cs,
      R.fun_mem f (fun i ↦ ((as i, (qs i).1), (cs i, (qs i).2))) hmem⟩

/-- Membership in `sndHomRel R` holds iff the pair lifts to `R` for some coordinates in `A`. -/
@[simp, grind =] theorem mem_sndHomRel_iff {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] {R : L.Substructure ((A × B) × (A × B))} {q : B × B} :
    q ∈ sndHomRel R ↔ ∃ a c : A, ((a, q.1), (c, q.2)) ∈ R := by rfl

private theorem realize_mem_substructure {L : Language.{u, v}} {M α : Type*} [L.Structure M]
    (S : L.Substructure M) (t : L.Term α) {v : α → M} (hv : ∀ x, v x ∈ S) :
    t.realize v ∈ S := by
  induction t with
  | var x => exact hv x
  | func f _ ih => exact S.fun_mem f _ ih

/-- Explicit projection decomposition `R = fstHomRel R × sndHomRel R` for a reflexive homomorphic
relation `R` on `A × B` in a variety with a diagonalising term. -/
theorem mem_homRel_iff_fstHomRel_and_sndHomRel {L : Language.{u, v}} {V : L.Variety}
    (hdt : HasDiagonalisingTerm V) {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] (hA : V.Models A) (hB : V.Models B)
    (R : L.Substructure ((A × B) × (A × B))) (hR : IsReflexiveHomRel R)
    (a : A) (b : B) (c : A) (d : B) :
    ((a, b), (c, d)) ∈ R ↔ (a, c) ∈ fstHomRel R ∧ (b, d) ∈ sndHomRel R := by
  refine ⟨fun h ↦ ⟨⟨b, d, h⟩, ⟨a, c, h⟩⟩, fun ⟨⟨b', d', h₁⟩, ⟨a', c', h₂⟩⟩ ↦ ?_⟩
  obtain ⟨dt, hsat⟩ := hasDiagonalisingTerm_iff.mp hdt
  let pConst : Fin dt.k → (A × B) × (A × B) := fun i ↦
    ((dt.leftVal A i, dt.rightVal B i), (dt.leftVal A i, dt.rightVal B i))
  have hmem : dt.eval ((a, b'), (c, d')) ((a', b), (c', d)) pConst ∈ R := by
    rw [dt.eval_def]
    refine realize_mem_substructure R dt.term fun s ↦ ?_
    cases s with
    | inl j => fin_cases j <;> assumption
    | inr i => exact isReflexiveHomRel_iff.mp hR (dt.leftVal A i, dt.rightVal B i)
  have heval : dt.eval ((a, b'), (c, d')) ((a', b), (c', d)) pConst = ((a, b), (c, d)) := by
    rw [dt.eval_prod, dt.eval_prod, dt.eval_prod]
    exact Prod.ext
      (Prod.ext ((hsat.holdsIn A hA).eval_left a a') ((hsat.holdsIn B hB).eval_right b' b))
      (Prod.ext ((hsat.holdsIn A hA).eval_left c c') ((hsat.holdsIn B hB).eval_right d' d))
  rwa [heval] at hmem

/-- In a variety with a diagonalising term, every reflexive homomorphic relation `R` on `A × B`
decomposes as `R_A × R_B` for reflexive homomorphic relations `R_A` on `A` and `R_B` on `B`. -/
theorem exists_reflexiveHomRel_prod_decomp {L : Language.{u, v}} {V : L.Variety}
    (hdt : HasDiagonalisingTerm V) {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] (hA : V.Models A) (hB : V.Models B)
    (R : L.Substructure ((A × B) × (A × B))) (hR : IsReflexiveHomRel R) :
    ∃ (RA : L.Substructure (A × A)) (RB : L.Substructure (B × B)),
      IsReflexiveHomRel RA ∧ IsReflexiveHomRel RB ∧
      ∀ (a : A) (b : B) (c : A) (d : B),
        ((a, b), (c, d)) ∈ R ↔ (a, c) ∈ RA ∧ (b, d) ∈ RB := by
  obtain ⟨dt, _⟩ := hasDiagonalisingTerm_iff.mp hdt
  obtain ⟨a₀⟩ := dt.nonempty_of_term A; obtain ⟨b₀⟩ := dt.nonempty_of_term B
  exact ⟨fstHomRel R, sndHomRel R,
    isReflexiveHomRel_iff.mpr (fun a ↦ ⟨b₀, b₀, isReflexiveHomRel_iff.mp hR (a, b₀)⟩),
    isReflexiveHomRel_iff.mpr (fun b ↦ ⟨a₀, a₀, isReflexiveHomRel_iff.mp hR (a₀, b)⟩),
    mem_homRel_iff_fstHomRel_and_sndHomRel hdt hA hB R hR⟩

private def congruenceOfSubstructure {L : Language.{u, v}} {M : Type*} [L.Structure M]
    (S : L.Substructure (M × M)) (hrefl : ∀ x, (x, x) ∈ S)
    (hsymm : ∀ {x y}, (x, y) ∈ S → (y, x) ∈ S)
    (htrans : ∀ {x y z}, (x, y) ∈ S → (y, z) ∈ S → (x, z) ∈ S) : L.Congruence M where
  r x y := (x, y) ∈ S
  iseqv := ⟨hrefl, hsymm, htrans⟩
  fun_equiv' {_} f {x y} hxy := S.fun_mem f (fun i ↦ (x i, y i)) hxy

/-- In a variety with a diagonalising term, every congruence `E` on `A × B` decomposes as
`E_A × E_B` for congruences `E_A` on `A` and `E_B` on `B`. -/
theorem exists_congruence_prod_decomp {L : Language.{u, v}} {V : L.Variety}
    (hdt : HasDiagonalisingTerm V) {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] (hA : V.Models A) (hB : V.Models B)
    (E : L.Congruence (A × B)) :
    ∃ (EA : L.Congruence A) (EB : L.Congruence B),
      ∀ p q : A × B, E p q ↔ EA p.1 q.1 ∧ EB p.2 q.2 := by
  let RE : L.Substructure ((A × B) × (A × B)) :=
    { carrier := {pq | E pq.1 pq.2}, fun_mem := fun {_} f _ hpqs ↦ E.fun_equiv f hpqs }
  have hdecomp := mem_homRel_iff_fstHomRel_and_sndHomRel hdt hA hB RE
    (isReflexiveHomRel_iff.mpr E.refl)
  obtain ⟨dt, _⟩ := hasDiagonalisingTerm_iff.mp hdt
  obtain ⟨a₀⟩ := dt.nonempty_of_term A; obtain ⟨b₀⟩ := dt.nonempty_of_term B
  have hreflA (a : A) : (a, a) ∈ fstHomRel RE := ⟨b₀, b₀, E.refl (a, b₀)⟩
  have hreflB (b : B) : (b, b) ∈ sndHomRel RE := ⟨a₀, a₀, E.refl (a₀, b)⟩
  refine ⟨congruenceOfSubstructure (fstHomRel RE) hreflA (fun ⟨b, d, h⟩ ↦ ⟨d, b, E.symm h⟩)
      (fun {a₁ a₂ a₃} h₁₂ h₂₃ ↦ ⟨b₀, b₀, E.trans ((hdecomp a₁ b₀ a₂ b₀).mpr ⟨h₁₂, hreflB b₀⟩)
        ((hdecomp a₂ b₀ a₃ b₀).mpr ⟨h₂₃, hreflB b₀⟩)⟩),
    congruenceOfSubstructure (sndHomRel RE) hreflB (fun ⟨a, c, h⟩ ↦ ⟨c, a, E.symm h⟩)
      (fun {b₁ b₂ b₃} h₁₂ h₂₃ ↦ ⟨a₀, a₀, E.trans ((hdecomp a₀ b₁ a₀ b₂).mpr ⟨hreflA a₀, h₁₂⟩)
        ((hdecomp a₀ b₂ a₀ b₃).mpr ⟨hreflA a₀, h₂₃⟩)⟩),
    fun ⟨a, b⟩ ⟨c, d⟩ ↦ hdecomp a b c d⟩

/-- Canonical `L`-isomorphism `(A × B) / E ≃[L] (A / E_A) × (B / E_B)` when `E = E_A × E_B`. -/
def quotientProdCongruenceEquiv {L : Language.{u, v}} {A : Type w₁} {B : Type w₂}
    [L.Structure A] [L.Structure B] {E : L.Congruence (A × B)}
    {EA : L.Congruence A} {EB : L.Congruence B}
    (hE : ∀ p q : A × B, E p q ↔ EA p.1 q.1 ∧ EB p.2 q.2) :
    E.Quotient ≃[L] EA.Quotient × EB.Quotient where
  toFun := E.lift
    ((EA.quotMk.comp (Language.Hom.fst L A B)).prod (EB.quotMk.comp (Language.Hom.snd L A B)))
    (fun p q hpq ↦ Prod.ext (EA.toQuotient_eq_iff.mpr ((hE p q).mp hpq).1)
      (EB.toQuotient_eq_iff.mpr ((hE p q).mp hpq).2))
  invFun q := _root_.Quotient.liftOn₂ q.1 q.2 (fun a b ↦ E.toQuotient (a, b))
    (fun a₁ b₁ a₂ b₂ ha hb ↦ E.toQuotient_eq_iff.mpr ((hE (a₁, b₁) (a₂, b₂)).mpr ⟨ha, hb⟩))
  left_inv q := by induction q using Congruence.induction_on with | h _ => rfl
  right_inv q := by
    rcases q with ⟨qa, qb⟩
    induction qa using Congruence.induction_on with | h _ =>
    induction qb using Congruence.induction_on with | h _ => rfl
  map_fun' {_} f qs := by
    induction qs using Congruence.induction_on_fin with | h ps =>
    rw [E.funMap_toQuotient]
    exact Prod.ext (EA.funMap_toQuotient f (fun i ↦ (ps i).1)).symm
      (EB.funMap_toQuotient f (fun i ↦ (ps i).2)).symm
  map_rel' {_} r qs := by
    induction qs using Congruence.induction_on_fin with | h ps =>
    change (Structure.RelMap r (fun i ↦ EA.toQuotient (ps i).1) ∧
        Structure.RelMap r (fun i ↦ EB.toQuotient (ps i).2)) ↔
      Structure.RelMap r (fun i ↦ E.toQuotient (ps i))
    rw [EA.relMap_toQuotient, EB.relMap_toQuotient, E.relMap_toQuotient]
    exact ⟨fun ⟨⟨qa, ha, hra⟩, ⟨qb, hb, hrb⟩⟩ ↦
        ⟨fun i ↦ (qa i, qb i), fun i ↦ (hE (ps i) (qa i, qb i)).mpr ⟨ha i, hb i⟩, ⟨hra, hrb⟩⟩,
      fun ⟨qs', hqs', hr⟩ ↦
        ⟨⟨fun i ↦ (qs' i).1, fun i ↦ ((hE (ps i) (qs' i)).mp (hqs' i)).1, hr.1⟩,
         ⟨fun i ↦ (qs' i).2, fun i ↦ ((hE (ps i) (qs' i)).mp (hqs' i)).2, hr.2⟩⟩⟩

/-- Evaluation of `quotientProdCongruenceEquiv` on a quotient class `E.toQuotient p`. -/
@[simp, grind =] theorem quotientProdCongruenceEquiv_toQuotient {L : Language.{u, v}}
    {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B] {E : L.Congruence (A × B)}
    {EA : L.Congruence A} {EB : L.Congruence B}
    (hE : ∀ p q : A × B, E p q ↔ EA p.1 q.1 ∧ EB p.2 q.2) (p : A × B) :
    quotientProdCongruenceEquiv hE (E.toQuotient p) = (EA.toQuotient p.1, EB.toQuotient p.2) := by
  rfl

/-- Evaluation of `(quotientProdCongruenceEquiv hE).symm` on a pair of quotient classes. -/
@[simp, grind =] theorem quotientProdCongruenceEquiv_symm_toQuotient {L : Language.{u, v}}
    {A : Type w₁} {B : Type w₂} [L.Structure A] [L.Structure B]
    {E : L.Congruence (A × B)} {EA : L.Congruence A} {EB : L.Congruence B}
    (hE : ∀ p q : A × B, E p q ↔ EA p.1 q.1 ∧ EB p.2 q.2) (a : A) (b : B) :
    (quotientProdCongruenceEquiv hE).symm (EA.toQuotient a, EB.toQuotient b) =
      E.toQuotient (a, b) := by
  rfl

private theorem isPushout_proj_quotient {L : Language.{u, v}}
    {V : L.Variety} {A B C X₀ : Variety.ModelCat.{u, v, w} V}
    (π : A ⨯ B ⟶ X₀) (proj : A.carrier × B.carrier → X₀.carrier)
    (hπ : ∀ z, π.hom z = proj (varietyProdEquiv A B z))
    (q : A ⨯ B ⟶ C) (qCart : A.carrier × B.carrier →[L] C.carrier)
    (hq_eq : ∀ z, q.hom z = qCart (varietyProdEquiv A B z)) (hqCart : Function.Surjective qCart)
    (sect : X₀.carrier → A.carrier × B.carrier) (hsect : ∀ x, proj (sect x) = x)
    (EX : L.Congruence X₀.carrier)
    (hker : ∀ x₁ x₂, EX x₁ x₂ → qCart (sect x₁) = qCart (sect x₂))
    (πQ : C ⟶ Variety.ModelCat.of V EX.Quotient (X₀.models_variety.quotient EX))
    (hπQ : ∀ p, πQ.hom (qCart p) = EX.toQuotient (proj p)) :
    IsPushout π q (Quasivariety.ModelCat.ofHom EX.quotMk) πQ := by
  have hcomm : π ≫ Quasivariety.ModelCat.ofHom EX.quotMk = q ≫ πQ :=
    Quasivariety.ModelCat.hom_ext fun z ↦ by
      change EX.toQuotient (π.hom z) = πQ.hom (q.hom z)
      rw [hπ z, hq_eq z, hπQ]
  have hcond (s : PushoutCocone π q) (p : A.carrier × B.carrier) :
      s.inl.hom (proj p) = s.inr.hom (qCart p) := by
    have hp : s.inl.hom (π.hom ((varietyProdEquiv A B).symm p)) =
        s.inr.hom (q.hom ((varietyProdEquiv A B).symm p)) :=
      Quasivariety.ModelCat.congr_hom s.condition ((varietyProdEquiv A B).symm p)
    rwa [hπ, hq_eq, (varietyProdEquiv A B).apply_symm_apply] at hp
  exact IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hcomm
    (fun s ↦ Quasivariety.ModelCat.ofHom (EX.lift s.inl.hom fun x₁ x₂ hx ↦
      (congrArg s.inl.hom (hsect x₁).symm).trans ((hcond s (sect x₁)).trans
        ((congrArg s.inr.hom (hker x₁ x₂ hx)).trans
          ((hcond s (sect x₂)).symm.trans (congrArg s.inl.hom (hsect x₂)))))))
    (fun _ ↦ Quasivariety.ModelCat.hom_ext fun _ ↦ rfl)
    (fun s ↦ Quasivariety.ModelCat.hom_ext fun c ↦ by
      obtain ⟨p, rfl⟩ := hqCart c
      change EX.lift s.inl.hom _ (πQ.hom (qCart p)) = s.inr.hom (qCart p)
      rw [hπQ]; exact hcond s p)
    (fun _ m hm₁ _ ↦ Quasivariety.ModelCat.hom_ext fun qx ↦ by
      induction qx using Congruence.induction_on with | h x =>
      exact Quasivariety.ModelCat.congr_hom hm₁ x))

/-- In a variety `V` over an algebraic language possessing a diagonalising term,
`Variety.ModelCat V` satisfies `CoextensivityForHom q` along every surjective `q : A ⨯ B ⟶ C`. -/
theorem coextensivityForHom_of_surjective {L : Language.{u, v}} [L.IsAlgebraic]
    {V : L.Variety} (hdt : HasDiagonalisingTerm V)
    {A B C : Variety.ModelCat.{u, v, w} V} (q : A ⨯ B ⟶ C)
    (hq : Function.Surjective q.hom) :
    CoextensivityForHom q := by
  rw [coextensivityForHom_iff]
  intro A' B' f g p₁ p₂ hf hg
  refine ⟨fun hlim ↦ (isLeftCoextensive_iff _).mp (isLeftCoextensive_of_hasDiagonalisingTerm hdt)
      f q g p₁ p₂ hf hg hlim, fun ⟨hp₁, hp₂⟩ ↦ ?_⟩
  let qCart : A.carrier × B.carrier →[L] C.carrier := q.hom.comp (varietyProdEquiv A B).symm.toHom
  have hq_eq (z : ((A ⨯ B : Variety.ModelCat.{u, v, w} V)).carrier) :
      q.hom z = qCart (varietyProdEquiv A B z) :=
    (congrArg q.hom ((varietyProdEquiv A B).symm_apply_apply z)).symm
  have hqCart : Function.Surjective qCart := hq.comp (varietyProdEquiv A B).symm.surjective
  let E : L.Congruence (A.carrier × B.carrier) := Congruence.ker qCart
  let eKer : E.Quotient ≃[L] C.carrier := Congruence.quotientKerEquivOfSurjective qCart hqCart
  obtain ⟨EA, EB, hE⟩ := exists_congruence_prod_decomp hdt A.models_variety B.models_variety E
  let QA := Variety.ModelCat.of V EA.Quotient (A.models_variety.quotient EA)
  let QB := Variety.ModelCat.of V EB.Quotient (B.models_variety.quotient EB)
  let eProd : C.carrier ≃[L] QA.carrier × QB.carrier :=
    (quotientProdCongruenceEquiv hE).comp eKer.symm
  have heProd_qCart (p : A.carrier × B.carrier) :
      eProd (qCart p) = (EA.toQuotient p.1, EB.toQuotient p.2) := by
    change quotientProdCongruenceEquiv hE
      ((Congruence.quotientKerEquivOfSurjective qCart hqCart).symm (qCart p)) = _
    rw [Congruence.quotientKerEquivOfSurjective_symm_apply, quotientProdCongruenceEquiv_toQuotient]
  let π₁ : C ⟶ QA := Quasivariety.ModelCat.ofHom
    ((Language.Hom.fst L QA.carrier QB.carrier).comp eProd.toHom)
  let π₂ : C ⟶ QB := Quasivariety.ModelCat.ofHom
    ((Language.Hom.snd L QA.carrier QB.carrier).comp eProd.toHom)
  obtain ⟨dt, _⟩ := hasDiagonalisingTerm_iff.mp hdt
  obtain ⟨a₀⟩ := dt.nonempty_of_term A.carrier; obtain ⟨b₀⟩ := dt.nonempty_of_term B.carrier
  have sq₁ := isPushout_proj_quotient (Limits.prod.fst : A ⨯ B ⟶ A) Prod.fst
    (fun z ↦ (fst_varietyProdEquiv A B z).symm) q qCart hq_eq hqCart (fun a ↦ (a, b₀))
    (fun _ ↦ rfl) EA
    (fun a₁ a₂ ha ↦ (Congruence.ker_rel qCart).mp ((hE (a₁, b₀) (a₂, b₀)).mpr ⟨ha, EB.refl b₀⟩))
    π₁ (fun p ↦ congrArg Prod.fst (heProd_qCart p))
  have sq₂ := isPushout_proj_quotient (Limits.prod.snd : A ⨯ B ⟶ B) Prod.snd
    (fun z ↦ (snd_varietyProdEquiv A B z).symm) q qCart hq_eq hqCart (fun b ↦ (a₀, b))
    (fun _ ↦ rfl) EB
    (fun b₁ b₂ hb ↦ (Congruence.ker_rel qCart).mp ((hE (a₀, b₁) (a₀, b₂)).mpr ⟨EA.refl a₀, hb⟩))
    π₂ (fun p ↦ congrArg Prod.snd (heProd_qCart p))
  let iA : QA ≅ A' := IsPushout.isoIsPushout _ _ sq₁ hp₁
  let iB : QB ≅ B' := IsPushout.isoIsPushout _ _ sq₂ hp₂
  have hπ₁ : π₁ ≫ iA.hom = p₁ := IsPushout.inr_isoIsPushout_hom _ _ sq₁ hp₁
  have hπ₂ : π₂ ≫ iB.hom = p₂ := IsPushout.inr_isoIsPushout_hom _ _ sq₂ hp₂
  have hiA := (Quasivariety.ModelCat.isIso_iff_bijective iA.hom).mp inferInstance
  have hiB := (Quasivariety.ModelCat.isIso_iff_bijective iB.hom).mp inferInstance
  rw [nonempty_isLimit_binaryFan_iff_bijective, show (fun c : C.carrier ↦ (p₁.hom c, p₂.hom c)) =
      Prod.map iA.hom.hom iB.hom.hom ∘ eProd from
    funext fun c ↦ Prod.ext (Quasivariety.ModelCat.congr_hom hπ₁ c).symm
      (Quasivariety.ModelCat.congr_hom hπ₂ c).symm]
  exact (hiA.prodMap hiB).comp eProd.bijective

/-- Every variety over an algebraic language with a diagonalising term has co-disjoint products. -/
theorem hasCoDisjointProducts_of_hasDiagonalisingTerm {L : Language.{u, v}} [L.IsAlgebraic]
    {V : L.Variety} (hdt : HasDiagonalisingTerm V) :
    HasCoDisjointProducts (Variety.ModelCat.{u, v, w} V) := by
  obtain ⟨dt, _⟩ := hasDiagonalisingTerm_iff.mp hdt
  exact (hasCoDisjointProducts_iff_nonempty_closedTerm V).mpr ⟨dt.leftConst ⟨0, dt.k_pos⟩⟩

/-- In any variety `V` over an algebraic language possessing a diagonalising term, all five
structural properties hold: (1) co-disjoint products, (2) left coextensivity, (3) product
decomposition of reflexive homomorphic relations, (4) product decomposition of congruences, and
(5) the coextensivity condition along all surjective homomorphisms. -/
theorem diagonalisingTerm_properties {L : Language.{u, v}} [L.IsAlgebraic]
    {V : L.Variety} (hdt : HasDiagonalisingTerm V) :
    HasCoDisjointProducts (Variety.ModelCat.{u, v, w} V) ∧
    IsLeftCoextensive (Variety.ModelCat.{u, v, w} V) ∧
    (∀ (A B : Variety.ModelCat.{u, v, w} V)
        (R : L.Substructure ((A.carrier × B.carrier) × (A.carrier × B.carrier))),
      IsReflexiveHomRel R →
        ∃ (RA : L.Substructure (A.carrier × A.carrier))
          (RB : L.Substructure (B.carrier × B.carrier)),
          IsReflexiveHomRel RA ∧ IsReflexiveHomRel RB ∧
          ∀ a b c d, ((a, b), (c, d)) ∈ R ↔ (a, c) ∈ RA ∧ (b, d) ∈ RB) ∧
    (∀ (A B : Variety.ModelCat.{u, v, w} V) (E : L.Congruence (A.carrier × B.carrier)),
      ∃ (EA : L.Congruence A.carrier) (EB : L.Congruence B.carrier),
        ∀ p q : A.carrier × B.carrier, E p q ↔ EA p.1 q.1 ∧ EB p.2 q.2) ∧
    (∀ ⦃A B C : Variety.ModelCat.{u, v, w} V⦄ (q : A ⨯ B ⟶ C),
      Function.Surjective q.hom → CoextensivityForHom q) :=
  ⟨hasCoDisjointProducts_of_hasDiagonalisingTerm hdt,
   isLeftCoextensive_of_hasDiagonalisingTerm hdt,
   fun A B R hR ↦ exists_reflexiveHomRel_prod_decomp hdt A.models_variety B.models_variety R hR,
   fun A B E ↦ exists_congruence_prod_decomp hdt A.models_variety B.models_variety E,
   fun _ _ _ q hq ↦ coextensivityForHom_of_surjective hdt q hq⟩

/-- Concrete non-vacuity witness: `commSemiringVariety` possesses a diagonalising term. -/
theorem hasDiagonalisingTerm_commSemiringVariety :
    HasDiagonalisingTerm commSemiringVariety :=
  hasDiagonalisingTerm_of_isCoextensive.{0, 0, 0} commSemiringVariety
    isCoextensive_commSemiringVariety

end Papers.arxiv_2104_12188
