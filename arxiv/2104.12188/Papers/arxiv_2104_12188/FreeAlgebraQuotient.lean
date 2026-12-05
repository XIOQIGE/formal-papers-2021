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
public import Papers.arxiv_2104_12188.ProductCongruences

import TauCeti.ModelTheory.Term.Substitution

/-!
# Sufficiency of Diagram (6) and Quotient Presentation of `F(X) ⨿ (F(∅) ⨯ F(∅))`

Formalization of Propositions 2.4–2.6 (`coextensive.tex:384–484`) of D. N. Broodryk,
*Characterization of coextensive varieties of universal algebras II* (`arXiv:2104.12188`, `v1`),
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_12188.isCoextensive_iff_forall_isIso_etaHom`: Proposition 2.4
  (``): a variety with a diagonalising term is coextensive if and
  only if `etaHom V X` is an isomorphism for all `X`.
* `Papers.arxiv_2104_12188.isCoextensive_iff_deltaMap_hom_and_diag`: Proposition 2.5
  (``): coextensivity of `V` is equivalent to possession of a
  diagonalising term `dt` whose induced map `deltaMap V dt X` is a homomorphism fixing the
  generators on the diagonal.
* `Papers.arxiv_2104_12188.propSixRel`, `Papers.arxiv_2104_12188.propSixCongruence`,
  `Papers.arxiv_2104_12188.propSixQuotient`, `Papers.arxiv_2104_12188.diagramSixIsoPropSix`:
  Proposition 2.6 (``): presentation of `F(X) ⨿ (F(∅) ⨯ F(∅))` as a
  congruence quotient `F(X ⊕ Fin dt.k) / E`.

## Source correspondence

* `coextensive.tex` (`arXiv:2104.12188`, `v1`):
  - Proposition 2.4 (`coextensive.tex:384–434`, ``):
    `isCoextensive_iff_forall_isIso_etaHom`.
  - Proposition 2.5 (`coextensive.tex:438–463`, ``):
    `isCoextensive_iff_deltaMap_hom_and_diag`.
  - Proposition 2.6 (`coextensive.tex:467–484`, ``):
    `propSixRel`, `propSixCongruence`, `propSixQuotient`, `diagramSixIsoPropSix`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2104_12188

open CategoryTheory CategoryTheory.Limits FirstOrder FirstOrder.Language

universe u v w

/-! ### Proposition 2.4: Sufficiency of Diagram (6) Isomorphisms -/

section PropositionSufficient

/-- **Proposition 2.4 (``, `coextensive.tex:384–434`)**: a variety
`V` over an algebraic language `L` possessing a diagonalising term is coextensive in
`Variety.ModelCat.{u, v, max u w} V` if and only if `etaHom V X` is an isomorphism for all
`X : Type (max u w)`. -/
theorem isCoextensive_iff_forall_isIso_etaHom {L : Language.{u, v}} [L.IsAlgebraic]
    {V : L.Variety} (hdt : HasDiagonalisingTerm V) :
    IsCoextensive (Variety.ModelCat.{u, v, max u w} V) ↔
      ∀ X : Type (max u w), IsIso (etaHom V X) := by
  refine ⟨fun hCoex X ↦ ?_, fun hIso ↦ ?_⟩
  · have hRight := ((isCoextensive_iff_left_and_right _).mp hCoex).2
    have hlim := ((isRightCoextensive_iff _).mp hRight).2
      ((isInitialVarietyInitial.{u, v, w} V).to (varietyFree V X)) coprod.inr
      ((isInitialVarietyInitial.{u, v, w} V).to (varietyFree V X))
      (diagramSixLeftProj V X) (diagramSixRightProj V X)
      (isPushout_diagramSix_left V X) (isPushout_diagramSix_right V X)
    have hbij := (nonempty_isLimit_binaryFan_iff_bijective
      (diagramSixLeftProj V X) (diagramSixRightProj V X)).mp hlim
    have heq : (etaHom V X).hom =
        (varietyProdEquiv (varietyFree V X) (varietyFree V X)).symm ∘
          (fun z ↦ ((diagramSixLeftProj V X).hom z, (diagramSixRightProj V X).hom z)) := by
      funext z
      refine (varietyProdEquiv (varietyFree V X) (varietyFree V X)).injective ?_
      rw [Function.comp_apply,
        (varietyProdEquiv (varietyFree V X) (varietyFree V X)).apply_symm_apply]
      exact Prod.ext
        ((fst_varietyProdEquiv _ _ _).trans
          (Quasivariety.ModelCat.congr_hom (etaHom_fst V X) z))
        ((snd_varietyProdEquiv _ _ _).trans
          (Quasivariety.ModelCat.congr_hom (etaHom_snd V X) z))
    rw [Quasivariety.ModelCat.isIso_iff_bijective, heq]
    exact (varietyProdEquiv (varietyFree V X) (varietyFree V X)).symm.bijective.comp hbij
  · rw [isCoextensive_iff_coextensivityAt_of_isInitial _ (isInitialVarietyInitial.{u, v, w} V)]
    rw [coextensivityAt_iff]
    intro A i
    rw [coextensivityForHom_iff]
    intro A₁ A₂ f₁ f₂ p₁ p₂ hf₁ hf₂
    let X : Type (max u w) := A.carrier
    let FX := varietyFree V X
    let F₀ := varietyInitial.{u, v, w} V
    let F₀Sq := varietyInitialSq.{u, v, w} V
    let D := diagramSixObj V X
    let εA : FX ⟶ A := Quasivariety.ModelCat.ofHom (Quasivariety.freeLift (B := A) id)
    let j : D ⟶ A := coprod.desc εA i
    have _ : IsIso (etaHom V X) := hIso X
    let q : (FX ⨯ FX : Variety.ModelCat.{u, v, max u w} V) ⟶ A := inv (etaHom V X) ≫ j
    have hq : Function.Surjective q.hom := by
      intro a
      refine ⟨(etaHom V X).hom ((coprod.inl : FX ⟶ D).hom (varietyFreeVar V X a)), ?_⟩
      change ((coprod.inl : FX ⟶ D) ≫ etaHom V X ≫ q).hom (varietyFreeVar V X a) = a
      rw [show etaHom V X ≫ q = j from IsIso.hom_inv_id_assoc (etaHom V X) j, coprod.inl_desc]
      change Quasivariety.freeLift (B := A) id (varietyFreeVar V X a) = a
      rw [varietyFreeVar_def, Quasivariety.freeLift_freeVar]; rfl
    let ι₀ : F₀ ⟶ FX := (isInitialVarietyInitial.{u, v, w} V).to FX
    let in_sq : F₀Sq ⟶ (FX ⨯ FX : Variety.ModelCat.{u, v, max u w} V) :=
      (coprod.inr : F₀Sq ⟶ D) ≫ etaHom V X
    have hinq : in_sq ≫ q = i := by
      dsimp only [in_sq, q]
      rw [Category.assoc, IsIso.hom_inv_id_assoc]
      exact coprod.inr_desc εA i
    let f' : FX ⟶ A₁ := εA ≫ p₁
    let g' : FX ⟶ A₂ := εA ≫ p₂
    have hq₁ : (Limits.prod.fst : FX ⨯ FX ⟶ FX) ≫ f' = q ≫ p₁ := by
      rw [← cancel_epi (etaHom V X), ← Category.assoc, etaHom_fst, ← Category.assoc]
      change diagramSixLeftProj V X ≫ f' = (etaHom V X ≫ q) ≫ p₁
      rw [IsIso.hom_inv_id_assoc]
      apply coprod.hom_ext
      · rw [inl_diagramSixLeftProj_assoc, coprod.inl_desc_assoc]
      · rw [inr_diagramSixLeftProj_assoc, coprod.inr_desc_assoc,
          (isInitialVarietyInitial.{u, v, w} V).hom_ext (ι₀ ≫ f') f₁, hf₁]
    have hq₂ : (Limits.prod.snd : FX ⨯ FX ⟶ FX) ≫ g' = q ≫ p₂ := by
      rw [← cancel_epi (etaHom V X), ← Category.assoc, etaHom_snd, ← Category.assoc]
      change diagramSixRightProj V X ≫ g' = (etaHom V X ≫ q) ≫ p₂
      rw [IsIso.hom_inv_id_assoc]
      apply coprod.hom_ext
      · rw [inl_diagramSixRightProj_assoc, coprod.inl_desc_assoc]
      · rw [inr_diagramSixRightProj_assoc, coprod.inr_desc_assoc,
          (isInitialVarietyInitial.{u, v, w} V).hom_ext (ι₀ ≫ g') f₂, hf₂]
    have sqTop₁ : IsPushout
        (Limits.prod.fst : F₀Sq ⟶ F₀) in_sq ι₀ (Limits.prod.fst : FX ⨯ FX ⟶ FX) :=
      (isPushout_diagramSix_left V X).of_iso (Iso.refl F₀Sq) (Iso.refl F₀)
        (asIso (etaHom V X)) (Iso.refl FX)
        (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])
        (by rw [Iso.refl_hom, Category.id_comp, asIso_hom])
        (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])
        (by rw [Iso.refl_hom, Category.comp_id, asIso_hom, etaHom_fst])
    have sqTop₂ : IsPushout
        (Limits.prod.snd : F₀Sq ⟶ F₀) in_sq ι₀ (Limits.prod.snd : FX ⨯ FX ⟶ FX) :=
      (isPushout_diagramSix_right V X).of_iso (Iso.refl F₀Sq) (Iso.refl F₀)
        (asIso (etaHom V X)) (Iso.refl FX)
        (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])
        (by rw [Iso.refl_hom, Category.id_comp, asIso_hom])
        (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp])
        (by rw [Iso.refl_hom, Category.comp_id, asIso_hom, etaHom_snd])
    have hMain := coextensivityForHom_iff.mp (coextensivityForHom_of_surjective hdt q hq)
      f' g' p₁ p₂ hq₁ hq₂
    have hPaste₁ : IsPushout (Limits.prod.fst : FX ⨯ FX ⟶ FX) q f' p₁ ↔
        IsPushout (Limits.prod.fst : F₀Sq ⟶ F₀) i f₁ p₁ := by
      have hp := sqTop₁.paste_vert_iff hq₁
      rw [hinq, (isInitialVarietyInitial.{u, v, w} V).hom_ext (ι₀ ≫ f') f₁] at hp
      exact hp.symm
    have hPaste₂ : IsPushout (Limits.prod.snd : FX ⨯ FX ⟶ FX) q g' p₂ ↔
        IsPushout (Limits.prod.snd : F₀Sq ⟶ F₀) i f₂ p₂ := by
      have hp := sqTop₂.paste_vert_iff hq₂
      rw [hinq, (isInitialVarietyInitial.{u, v, w} V).hom_ext (ι₀ ≫ g') f₂] at hp
      exact hp.symm
    exact hMain.trans (and_congr hPaste₁ hPaste₂)

end PropositionSufficient

/-! ### Proposition 2.5: Homomorphic `δ` and Diagonal Preservation -/

section PropositionDelta

private theorem realize_mem_substructure' {L : Language.{u, v}} {M α : Type*} [L.Structure M]
    (S : L.Substructure M) (t : L.Term α) {v : α → M} (hv : ∀ x, v x ∈ S) :
    t.realize v ∈ S := by
  induction t with
  | var x => exact hv x
  | func f _ ih => exact S.fun_mem f _ ih

/-- **Proposition 2.5 (``, `coextensive.tex:438–463`)**: a variety `V`
over an algebraic language `L` is coextensive in `Variety.ModelCat.{u, v, max u w} V` if and only
if `V` has a diagonalising term `dt` such that for every `X : Type (max u w)`, `deltaMap V dt X`
fixes the generators on the diagonal (`δ(x, x) = inl x`) and is an `L`-homomorphism
`F(X) × F(X) →[L] F(X) ⨿ (F(∅) ⨯ F(∅))`. -/
theorem isCoextensive_iff_deltaMap_hom_and_diag {L : Language.{u, v}} [L.IsAlgebraic]
    (V : L.Variety) :
    IsCoextensive (Variety.ModelCat.{u, v, max u w} V) ↔
      ∃ dt : DiagonalisingTerm L, SatisfiesDiagonalisingTerm V dt ∧
        ∀ X : Type (max u w),
          (∀ x : X, deltaMap V dt X (varietyFreeVar V X x, varietyFreeVar V X x) =
            (coprod.inl : varietyFree V X ⟶ diagramSixObj V X).hom (varietyFreeVar V X x)) ∧
          ∃ φ : (varietyFree V X).carrier × (varietyFree V X).carrier →[L]
              (diagramSixObj V X).carrier,
            ⇑φ = deltaMap V dt X := by
  refine ⟨fun hCoex ↦ ?_, fun ⟨dt, hsat, hX⟩ ↦ ?_⟩
  · have hdt := hasDiagonalisingTerm_of_isCoextensive V hCoex
    obtain ⟨dt, hsat⟩ := hasDiagonalisingTerm_iff.mp hdt
    have hIso := (isCoextensive_iff_forall_isIso_etaHom hdt).mp hCoex
    refine ⟨dt, hsat, fun X ↦ ?_⟩
    have _ : IsIso (etaHom V X) := hIso X
    have hInj : Function.Injective (etaHom V X).hom :=
      ((Quasivariety.ModelCat.isIso_iff_bijective (etaHom V X)).mp inferInstance).1
    let φ : (varietyFree V X).carrier × (varietyFree V X).carrier →[L]
        (diagramSixObj V X).carrier :=
      (inv (etaHom V X)).hom.comp (varietyProdEquiv (varietyFree V X) (varietyFree V X)).symm.toHom
    have hφ : ⇑φ = deltaMap V dt X := by
      funext p
      apply hInj
      have hInv : (inv (etaHom V X) ≫ etaHom V X).hom
          ((varietyProdEquiv (varietyFree V X) (varietyFree V X)).symm p) =
          (varietyProdEquiv (varietyFree V X) (varietyFree V X)).symm p :=
        Quasivariety.ModelCat.congr_hom (IsIso.inv_hom_id (etaHom V X)) _
      exact hInv.trans (etaHom_deltaMap_eq_symm hsat X p).symm
    refine ⟨fun x ↦ hInj ((varietyProdEquiv _ _).injective ?_), φ, hφ⟩
    rw [etaHom_deltaMap hsat X]
    refine Prod.ext ?_ ?_
    · exact (((fst_varietyProdEquiv _ _ _).trans
        (Quasivariety.ModelCat.congr_hom (etaHom_fst V X) _)).trans
        (Quasivariety.ModelCat.congr_hom (inl_diagramSixLeftProj V X) _)).symm
    · exact (((snd_varietyProdEquiv _ _ _).trans
        (Quasivariety.ModelCat.congr_hom (etaHom_snd V X) _)).trans
        (Quasivariety.ModelCat.congr_hom (inl_diagramSixRightProj V X) _)).symm
  · rw [isCoextensive_iff_forall_isIso_etaHom (hasDiagonalisingTerm_iff.mpr ⟨dt, hsat⟩)]
    intro X
    rw [isIso_etaHom_iff_bijective_deltaMap hsat X]
    refine ⟨Function.LeftInverse.injective
      (g := fun y ↦ varietyProdEquiv _ _ ((etaHom V X).hom y))
      (etaHom_deltaMap hsat X), fun z ↦ ?_⟩
    obtain ⟨hdiag, φ, hφ⟩ := hX X
    let FX := varietyFree V X
    let F₀ := varietyInitial.{u, v, w} V
    let F₀Sq := varietyInitialSq.{u, v, w} V
    let D := diagramSixObj V X
    let inlFX : FX.carrier →[L] D.carrier := (coprod.inl : FX ⟶ D).hom
    let diagHom : FX.carrier →[L] D.carrier :=
      φ.comp ((Language.Hom.id L FX.carrier).prod (Language.Hom.id L FX.carrier))
    have hdiagAll : ∀ y : FX.carrier, deltaMap V dt X (y, y) = inlFX y := by
      have heq : diagHom = inlFX := Quasivariety.freeObj_hom_ext fun x ↦ by
        rw [← varietyFreeVar_def]
        change φ (varietyFreeVar V X x, varietyFreeVar V X x) = inlFX (varietyFreeVar V X x)
        rw [hφ]; exact hdiag x
      intro y
      have hy := DFunLike.congr_fun heq y
      change φ (y, y) = inlFX y at hy
      rwa [hφ] at hy
    let ι₀ : F₀ ⟶ FX := (isInitialVarietyInitial.{u, v, w} V).to FX
    let diag₀ : F₀ ⟶ F₀Sq := Limits.prod.lift (𝟙 F₀) (𝟙 F₀)
    have hι_comm : ι₀ ≫ (coprod.inl : FX ⟶ D) = diag₀ ≫ (coprod.inr : F₀Sq ⟶ D) :=
      (isInitialVarietyInitial.{u, v, w} V).hom_ext _ _
    have hinrAll : ∀ p : F₀Sq.carrier,
        deltaMap V dt X (ι₀.hom ((Limits.prod.fst : F₀Sq ⟶ F₀).hom p),
          ι₀.hom ((Limits.prod.snd : F₀Sq ⟶ F₀).hom p)) =
        (coprod.inr : F₀Sq ⟶ D).hom p := by
      intro p
      let w : F₀.carrier := (Limits.prod.fst : F₀Sq ⟶ F₀).hom p
      let w' : F₀.carrier := (Limits.prod.snd : F₀Sq ⟶ F₀).hom p
      have hl : (coprod.inl : FX ⟶ D).hom (ι₀.hom w) = (coprod.inr : F₀Sq ⟶ D).hom (diag₀.hom w) :=
        Quasivariety.ModelCat.congr_hom hι_comm w
      have hr : (coprod.inl : FX ⟶ D).hom (ι₀.hom w') =
          (coprod.inr : F₀Sq ⟶ D).hom (diag₀.hom w') :=
        Quasivariety.ModelCat.congr_hom hι_comm w'
      rw [deltaMap_def]
      change dt.eval ((coprod.inl : FX ⟶ D).hom (ι₀.hom w))
          ((coprod.inl : FX ⟶ D).hom (ι₀.hom w'))
          (fun i ↦ (coprod.inr : F₀Sq ⟶ D).hom (initialConstPair.{u, v, w} V dt i)) =
        (coprod.inr : F₀Sq ⟶ D).hom p
      rw [hl, hr, show (fun i ↦ (coprod.inr : F₀Sq ⟶ D).hom
          (initialConstPair.{u, v, w} V dt i)) =
          (coprod.inr : F₀Sq ⟶ D).hom ∘ initialConstPair.{u, v, w} V dt from rfl,
        ← dt.map_eval (coprod.inr : F₀Sq ⟶ D).hom]
      congr 1
      apply (varietyProdEquiv F₀ F₀).injective
      change (varietyProdEquiv F₀ F₀).toHom _ = (varietyProdEquiv F₀ F₀) p
      rw [dt.map_eval, dt.eval_prod]
      have hdiag₁ : (varietyProdEquiv F₀ F₀ (diag₀.hom w)).1 = w :=
        (fst_varietyProdEquiv _ _ _).trans
          (Quasivariety.ModelCat.congr_hom (Limits.prod.lift_fst (𝟙 F₀) (𝟙 F₀)) w)
      have hdiag₂ : (varietyProdEquiv F₀ F₀ (diag₀.hom w')).2 = w' :=
        (snd_varietyProdEquiv _ _ _).trans
          (Quasivariety.ModelCat.congr_hom (Limits.prod.lift_snd (𝟙 F₀) (𝟙 F₀)) w')
      have hc₁ : Prod.fst ∘ ((varietyProdEquiv F₀ F₀).toHom ∘ initialConstPair.{u, v, w} V dt) =
          dt.leftVal F₀.carrier := funext fun i ↦
        (fst_varietyProdEquiv _ _ _).trans (fst_initialConstPair V dt i)
      have hc₂ : Prod.snd ∘ ((varietyProdEquiv F₀ F₀).toHom ∘ initialConstPair.{u, v, w} V dt) =
          dt.rightVal F₀.carrier := funext fun i ↦
        (snd_varietyProdEquiv _ _ _).trans (snd_initialConstPair V dt i)
      refine Prod.ext ?_ ?_
      · change dt.eval (varietyProdEquiv F₀ F₀ (diag₀.hom w)).1
            (varietyProdEquiv F₀ F₀ (diag₀.hom w')).1 _ = (varietyProdEquiv F₀ F₀ p).1
        rw [hdiag₁, hc₁, (hsat.holdsIn F₀.carrier F₀.models_variety).eval_left]
        exact (fst_varietyProdEquiv F₀ F₀ p).symm
      · change dt.eval (varietyProdEquiv F₀ F₀ (diag₀.hom w)).2
            (varietyProdEquiv F₀ F₀ (diag₀.hom w')).2 _ = (varietyProdEquiv F₀ F₀ p).2
        rw [hdiag₂, hc₂, (hsat.holdsIn F₀.carrier F₀.models_variety).eval_right]
        exact (snd_varietyProdEquiv F₀ F₀ p).symm
    obtain ⟨t, ht⟩ := exists_term_diagramSixObj V X z
    have hzmem : z ∈ φ.range := by
      rw [← ht]
      refine realize_mem_substructure' φ.range t fun s ↦ ?_
      cases s with
      | inl x =>
        exact ⟨(varietyFreeVar V X x, varietyFreeVar V X x),
          by rw [hφ]; exact hdiag x⟩
      | inr p =>
        exact ⟨(ι₀.hom ((Limits.prod.fst : F₀Sq ⟶ F₀).hom p),
            ι₀.hom ((Limits.prod.snd : F₀Sq ⟶ F₀).hom p)),
          by rw [hφ]; exact hinrAll p⟩
    obtain ⟨p, hp⟩ := hzmem
    exact ⟨p, by rw [← hφ]; exact hp⟩

end PropositionDelta

/-! ### Proposition 2.6: Quotient Presentation of `F(X) ⨿ (F(∅) ⨯ F(∅))` -/

section PropositionQuotient

/-- Generating relation `R` of Proposition 2.6 (`coextensive.tex:468`) on
`varietyFree V (X ⊕ Fin dt.k)`, relating `v(c₁, …, cₖ)` to
`t(v(e₁, …, eₖ), v(e₁', …, eₖ'), c₁, …, cₖ)` for every `k`-ary term `v : L.Term (Fin dt.k)`. -/
def propSixRel {L : Language.{u, v}} (V : L.Variety) (dt : DiagonalisingTerm L)
    (X : Type (max u w)) (a b : (varietyFree.{u, v, w} V (X ⊕ Fin dt.k)).carrier) : Prop :=
  ∃ v : L.Term (Fin dt.k),
    a = v.realize (fun i ↦ varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k) (Sum.inr i)) ∧
    b = dt.eval
      (v.realize (dt.leftVal (varietyFree.{u, v, w} V (X ⊕ Fin dt.k)).carrier))
      (v.realize (dt.rightVal (varietyFree.{u, v, w} V (X ⊕ Fin dt.k)).carrier))
      (fun i ↦ varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k) (Sum.inr i))

/-- Definitional unfolding of `propSixRel`. -/
theorem propSixRel_def {L : Language.{u, v}} (V : L.Variety) (dt : DiagonalisingTerm L)
    (X : Type (max u w)) (a b : (varietyFree.{u, v, w} V (X ⊕ Fin dt.k)).carrier) :
    propSixRel V dt X a b =
      (∃ v : L.Term (Fin dt.k),
        a = v.realize (fun i ↦ varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k) (Sum.inr i)) ∧
        b = dt.eval
          (v.realize (dt.leftVal (varietyFree.{u, v, w} V (X ⊕ Fin dt.k)).carrier))
          (v.realize (dt.rightVal (varietyFree.{u, v, w} V (X ⊕ Fin dt.k)).carrier))
          (fun i ↦ varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k) (Sum.inr i))) := by
  rfl

/-- Characterization of `propSixRel V dt X a b`. -/
@[simp, grind =]
theorem propSixRel_iff {L : Language.{u, v}} (V : L.Variety) (dt : DiagonalisingTerm L)
    (X : Type (max u w)) (a b : (varietyFree.{u, v, w} V (X ⊕ Fin dt.k)).carrier) :
    propSixRel V dt X a b ↔
      ∃ v : L.Term (Fin dt.k),
        a = v.realize (fun i ↦ varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k) (Sum.inr i)) ∧
        b = dt.eval
          (v.realize (dt.leftVal (varietyFree.{u, v, w} V (X ⊕ Fin dt.k)).carrier))
          (v.realize (dt.rightVal (varietyFree.{u, v, w} V (X ⊕ Fin dt.k)).carrier))
          (fun i ↦ varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k) (Sum.inr i)) := by
  rfl

/-- The congruence `E` on `varietyFree V (X ⊕ Fin dt.k)` generated by `propSixRel V dt X`
(`coextensive.tex:467–468`). -/
def propSixCongruence {L : Language.{u, v}} (V : L.Variety) (dt : DiagonalisingTerm L)
    (X : Type (max u w)) : L.Congruence (varietyFree.{u, v, w} V (X ⊕ Fin dt.k)).carrier :=
  Congruence.conGen (propSixRel V dt X)

/-- Definitional unfolding of `propSixCongruence`. -/
theorem propSixCongruence_def {L : Language.{u, v}} (V : L.Variety) (dt : DiagonalisingTerm L)
    (X : Type (max u w)) :
    propSixCongruence V dt X = Congruence.conGen (propSixRel V dt X) := by
  rfl

/-- The quotient `V`-algebra `F(X ⊕ Fin dt.k) / E` (`coextensive.tex:467`). -/
@[expose] def propSixQuotient {L : Language.{u, v}} (V : L.Variety) (dt : DiagonalisingTerm L)
    (X : Type (max u w)) : Variety.ModelCat.{u, v, max u w} V :=
  Variety.ModelCat.of V (propSixCongruence V dt X).Quotient
    ((varietyFree.{u, v, w} V (X ⊕ Fin dt.k)).models_variety.quotient
      (propSixCongruence V dt X))

/-- Definitional unfolding of `propSixQuotient`. -/
theorem propSixQuotient_def {L : Language.{u, v}} (V : L.Variety) (dt : DiagonalisingTerm L)
    (X : Type (max u w)) :
    propSixQuotient V dt X =
      Variety.ModelCat.of V (propSixCongruence V dt X).Quotient
        ((varietyFree.{u, v, w} V (X ⊕ Fin dt.k)).models_variety.quotient
          (propSixCongruence V dt X)) := by
  rfl

/-- Carrier coercion of `propSixQuotient V dt X`. -/
@[simp, grind =]
theorem coe_propSixQuotient {L : Language.{u, v}} (V : L.Variety) (dt : DiagonalisingTerm L)
    (X : Type (max u w)) :
    (propSixQuotient V dt X).carrier = (propSixCongruence V dt X).Quotient := by
  rfl

private noncomputable def propSixProjHom {L : Language.{u, v}} [L.IsAlgebraic]
    {V : L.Variety} {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt)
    (X : Type (max u w)) :
    propSixQuotient V dt X ⟶ diagramSixObj V X :=
  let FX := varietyFree V X
  let F₀ := varietyInitial.{u, v, w} V
  let F₀Sq := varietyInitialSq.{u, v, w} V
  let D := diagramSixObj V X
  let FXC := varietyFree.{u, v, w} V (X ⊕ Fin dt.k)
  let p : FXC.carrier →[L] D.carrier :=
    Quasivariety.freeLift (B := D)
      (Sum.elim (fun x ↦ (coprod.inl : FX ⟶ D).hom (varietyFreeVar V X x))
        (fun i ↦ (coprod.inr : F₀Sq ⟶ D).hom (initialConstPair.{u, v, w} V dt i)))
  have hp_le : propSixCongruence V dt X ≤ Congruence.ker p := by
    rw [propSixCongruence_def, Congruence.conGen_le_iff]
    rintro a b ⟨v, rfl, rfl⟩
    rw [Congruence.ker_rel, ← HomClass.realize_term p, dt.map_eval p,
      ← HomClass.realize_term p, ← HomClass.realize_term p]
    have hcomp : p ∘ (fun i ↦ varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k) (Sum.inr i)) =
        (coprod.inr : F₀Sq ⟶ D).hom ∘ initialConstPair.{u, v, w} V dt := funext fun i ↦ by
      dsimp only [Function.comp_apply, p]
      rw [varietyFreeVar_def, Quasivariety.freeLift_freeVar]; rfl
    have hL : p ∘ dt.leftVal FXC.carrier = dt.leftVal D.carrier := funext (dt.map_leftVal p)
    have hR : p ∘ dt.rightVal FXC.carrier = dt.rightVal D.carrier := funext (dt.map_rightVal p)
    rw [hcomp, hL, hR]
    let diag₀ : F₀ ⟶ F₀Sq := Limits.prod.lift (𝟙 F₀) (𝟙 F₀)
    let w : F₀.carrier := v.realize (dt.leftVal F₀.carrier)
    let w' : F₀.carrier := v.realize (dt.rightVal F₀.carrier)
    have hw : v.realize (dt.leftVal D.carrier) =
        (coprod.inr : F₀Sq ⟶ D).hom (diag₀.hom w) := by
      rw [← HomClass.realize_term diag₀.hom, ← HomClass.realize_term (coprod.inr : F₀Sq ⟶ D).hom]
      congr 1
      funext i
      exact (dt.map_leftVal ((coprod.inr : F₀Sq ⟶ D).hom.comp diag₀.hom) i).symm
    have hw' : v.realize (dt.rightVal D.carrier) =
        (coprod.inr : F₀Sq ⟶ D).hom (diag₀.hom w') := by
      rw [← HomClass.realize_term diag₀.hom, ← HomClass.realize_term (coprod.inr : F₀Sq ⟶ D).hom]
      congr 1
      funext i
      exact (dt.map_rightVal ((coprod.inr : F₀Sq ⟶ D).hom.comp diag₀.hom) i).symm
    rw [hw, hw', HomClass.realize_term (coprod.inr : F₀Sq ⟶ D).hom,
      ← dt.map_eval (coprod.inr : F₀Sq ⟶ D).hom]
    congr 1
    apply (varietyProdEquiv F₀ F₀).injective
    change (varietyProdEquiv F₀ F₀).toHom _ = (varietyProdEquiv F₀ F₀).toHom _
    rw [← HomClass.realize_term (varietyProdEquiv F₀ F₀).toHom, Term.realize_prod,
      dt.map_eval (varietyProdEquiv F₀ F₀).toHom, dt.eval_prod]
    have hcL : (fun i ↦ ((varietyProdEquiv F₀ F₀) (initialConstPair.{u, v, w} V dt i)).1) =
        dt.leftVal F₀.carrier := funext fun i ↦
      (fst_varietyProdEquiv _ _ _).trans (fst_initialConstPair V dt i)
    have hcR : (fun i ↦ ((varietyProdEquiv F₀ F₀) (initialConstPair.{u, v, w} V dt i)).2) =
        dt.rightVal F₀.carrier := funext fun i ↦
      (snd_varietyProdEquiv _ _ _).trans (snd_initialConstPair V dt i)
    have hdiag₁ : (varietyProdEquiv F₀ F₀ (diag₀.hom w)).1 = w :=
      (fst_varietyProdEquiv _ _ _).trans
        (Quasivariety.ModelCat.congr_hom (Limits.prod.lift_fst (𝟙 F₀) (𝟙 F₀)) w)
    have hdiag₂ : (varietyProdEquiv F₀ F₀ (diag₀.hom w')).2 = w' :=
      (snd_varietyProdEquiv _ _ _).trans
        (Quasivariety.ModelCat.congr_hom (Limits.prod.lift_snd (𝟙 F₀) (𝟙 F₀)) w')
    have hcompL : Prod.fst ∘ ((varietyProdEquiv F₀ F₀).toHom ∘
        initialConstPair.{u, v, w} V dt) = dt.leftVal F₀.carrier := hcL
    have hcompR : Prod.snd ∘ ((varietyProdEquiv F₀ F₀).toHom ∘
        initialConstPair.{u, v, w} V dt) = dt.rightVal F₀.carrier := hcR
    refine Prod.ext ?_ ?_
    · change v.realize (fun i ↦ (varietyProdEquiv F₀ F₀ (initialConstPair V dt i)).1) =
          dt.eval (varietyProdEquiv F₀ F₀ (diag₀.hom w)).1
            (varietyProdEquiv F₀ F₀ (diag₀.hom w')).1 _
      rw [hcL, hdiag₁, hcompL, (hsat.holdsIn F₀.carrier F₀.models_variety).eval_left]
    · change v.realize (fun i ↦ (varietyProdEquiv F₀ F₀ (initialConstPair V dt i)).2) =
          dt.eval (varietyProdEquiv F₀ F₀ (diag₀.hom w)).2
            (varietyProdEquiv F₀ F₀ (diag₀.hom w')).2 _
      rw [hcR, hdiag₂, hcompR, (hsat.holdsIn F₀.carrier F₀.models_variety).eval_right]
  Quasivariety.ModelCat.ofHom ((propSixCongruence V dt X).lift p hp_le)

private noncomputable def propSixInvHom {L : Language.{u, v}} [L.IsAlgebraic]
    {V : L.Variety} {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt)
    (X : Type (max u w)) :
    diagramSixObj V X ⟶ propSixQuotient V dt X :=
  let FX := varietyFree V X
  let F₀ := varietyInitial.{u, v, w} V
  let F₀Sq := varietyInitialSq.{u, v, w} V
  let FXC := varietyFree.{u, v, w} V (X ⊕ Fin dt.k)
  let Q := propSixQuotient V dt X
  let E := propSixCongruence V dt X
  let cVal : Fin dt.k → FXC.carrier := fun i ↦ varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k) (Sum.inr i)
  let ψ₁ : FX ⟶ Q :=
    Quasivariety.ModelCat.ofHom (Quasivariety.freeLift (B := Q)
      (fun x ↦ E.quotMk (varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k) (Sum.inl x))))
  let ι₀ : F₀ ⟶ FXC := (isInitialVarietyInitial.{u, v, w} V).to FXC
  let ψ₂ : F₀Sq ⟶ Q :=
    Quasivariety.ModelCat.ofHom
      { toFun := fun p ↦ E.quotMk (dt.eval
          (ι₀.hom ((Limits.prod.fst : F₀Sq ⟶ F₀).hom p))
          (ι₀.hom ((Limits.prod.snd : F₀Sq ⟶ F₀).hom p)) cVal)
        map_fun' := fun {n} f ps ↦ by
          choose cw hcw using fun j : Fin n ↦
            exists_closedTerm_varietyInitial V ((Limits.prod.fst : F₀Sq ⟶ F₀).hom (ps j))
          choose cw' hcw' using fun j : Fin n ↦
            exists_closedTerm_varietyInitial V ((Limits.prod.snd : F₀Sq ⟶ F₀).hom (ps j))
          let v : L.Term (Fin dt.k) := Term.func f (fun j : Fin n ↦
            dt.term.subst (Sum.elim
              ![(cw j).relabel Empty.elim, (cw' j).relabel Empty.elim] Term.var))
          have hc_eq (c : L.Term Empty) :
              ι₀.hom (c.realize Empty.elim) = c.realize Empty.elim := by
            rw [← HomClass.realize_term ι₀.hom]
            exact congrArg c.realize (funext fun e ↦ e.elim)
          have hce (val : Fin dt.k → FXC.carrier) (c : L.Term Empty) :
              (c.relabel Empty.elim).realize val = ι₀.hom (c.realize Empty.elim) := by
            rw [Term.realize_relabel, show val ∘ Empty.elim = Empty.elim from
              funext fun e ↦ e.elim, hc_eq]
          have hv_c : v.realize cVal =
              Structure.funMap f (fun j ↦ dt.eval
                (ι₀.hom ((Limits.prod.fst : F₀Sq ⟶ F₀).hom (ps j)))
                (ι₀.hom ((Limits.prod.snd : F₀Sq ⟶ F₀).hom (ps j))) cVal) := by
            simp only [v, Term.realize_func]
            congr 1; funext j
            rw [Term.realize_subst, dt.eval_def]
            congr 1; funext s
            cases s with
            | inl idx =>
              fin_cases idx
              · change ((cw j).relabel Empty.elim).realize cVal =
                    ι₀.hom ((Limits.prod.fst : F₀Sq ⟶ F₀).hom (ps j))
                rw [hce cVal (cw j), hcw j]
              · change ((cw' j).relabel Empty.elim).realize cVal =
                    ι₀.hom ((Limits.prod.snd : F₀Sq ⟶ F₀).hom (ps j))
                rw [hce cVal (cw' j), hcw' j]
            | inr i => rfl
          have hι_fst : ι₀.hom ((Limits.prod.fst : F₀Sq ⟶ F₀).hom (Structure.funMap f ps)) =
              v.realize (dt.leftVal FXC.carrier) := by
            rw [(Limits.prod.fst : F₀Sq ⟶ F₀).hom.map_fun, ι₀.hom.map_fun]
            simp only [v, Term.realize_func]
            congr 1; funext j
            rw [Term.realize_subst]
            have hstep : dt.eval (ι₀.hom ((cw j).realize Empty.elim))
                (ι₀.hom ((cw' j).realize Empty.elim)) (dt.leftVal FXC.carrier) =
                ι₀.hom ((Limits.prod.fst : F₀Sq ⟶ F₀).hom (ps j)) := by
              rw [hcw j]
              exact (hsat.holdsIn FXC.carrier FXC.models_variety).eval_left _ _
            change ι₀.hom ((Limits.prod.fst : F₀Sq ⟶ F₀).hom (ps j)) = _
            rw [← hstep, dt.eval_def]
            congr 1; funext s
            cases s with
            | inl idx =>
              fin_cases idx
              · change ι₀.hom ((cw j).realize Empty.elim) =
                    ((cw j).relabel Empty.elim).realize (dt.leftVal FXC.carrier)
                exact (hce (dt.leftVal FXC.carrier) (cw j)).symm
              · change ι₀.hom ((cw' j).realize Empty.elim) =
                    ((cw' j).relabel Empty.elim).realize (dt.leftVal FXC.carrier)
                exact (hce (dt.leftVal FXC.carrier) (cw' j)).symm
            | inr i => rfl
          have hι_snd : ι₀.hom ((Limits.prod.snd : F₀Sq ⟶ F₀).hom (Structure.funMap f ps)) =
              v.realize (dt.rightVal FXC.carrier) := by
            rw [(Limits.prod.snd : F₀Sq ⟶ F₀).hom.map_fun, ι₀.hom.map_fun]
            simp only [v, Term.realize_func]
            congr 1; funext j
            rw [Term.realize_subst]
            have hstep : dt.eval (ι₀.hom ((cw j).realize Empty.elim))
                (ι₀.hom ((cw' j).realize Empty.elim)) (dt.rightVal FXC.carrier) =
                ι₀.hom ((Limits.prod.snd : F₀Sq ⟶ F₀).hom (ps j)) := by
              rw [hcw' j]
              exact (hsat.holdsIn FXC.carrier FXC.models_variety).eval_right _ _
            change ι₀.hom ((Limits.prod.snd : F₀Sq ⟶ F₀).hom (ps j)) = _
            rw [← hstep, dt.eval_def]
            congr 1; funext s
            cases s with
            | inl idx =>
              fin_cases idx
              · change ι₀.hom ((cw j).realize Empty.elim) =
                    ((cw j).relabel Empty.elim).realize (dt.rightVal FXC.carrier)
                exact (hce (dt.rightVal FXC.carrier) (cw j)).symm
              · change ι₀.hom ((cw' j).realize Empty.elim) =
                    ((cw' j).relabel Empty.elim).realize (dt.rightVal FXC.carrier)
                exact (hce (dt.rightVal FXC.carrier) (cw' j)).symm
            | inr i => rfl
          change E.quotMk (dt.eval _ _ cVal) =
            Structure.funMap f (fun j ↦ E.quotMk (dt.eval _ _ cVal))
          rw [E.funMap_quotMk, ← hv_c, hι_fst, hι_snd, E.quotMk_eq_iff]
          exact E.symm (Congruence.le_conGen_of_rel ⟨v, rfl, rfl⟩)
        map_rel' := fun r _ _ ↦ isEmptyElim r }
  coprod.desc ψ₁ ψ₂

private theorem propSixProjHom_quotMk {L : Language.{u, v}} [L.IsAlgebraic] {V : L.Variety}
    {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt) (X : Type (max u w))
    (y : (varietyFree.{u, v, w} V (X ⊕ Fin dt.k)).carrier) :
    (propSixProjHom hsat X).hom ((propSixCongruence V dt X).quotMk y) =
      Quasivariety.freeLift (B := diagramSixObj V X)
        (Sum.elim
          (fun x ↦ (coprod.inl : varietyFree V X ⟶ diagramSixObj V X).hom (varietyFreeVar V X x))
          (fun i ↦ (coprod.inr : varietyInitialSq.{u, v, w} V ⟶ diagramSixObj V X).hom
            (initialConstPair.{u, v, w} V dt i))) y :=
  rfl

private theorem propSixInvHom_inl_var {L : Language.{u, v}} [L.IsAlgebraic] {V : L.Variety}
    {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt) (X : Type (max u w))
    (x : X) :
    (propSixInvHom hsat X).hom
        ((coprod.inl : varietyFree V X ⟶ diagramSixObj V X).hom (varietyFreeVar V X x)) =
      (propSixCongruence V dt X).quotMk
        (varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k) (Sum.inl x)) := by
  change ((coprod.inl : varietyFree V X ⟶ diagramSixObj V X) ≫ propSixInvHom hsat X).hom
      (varietyFreeVar V X x) = _
  rw [show (coprod.inl : varietyFree V X ⟶ diagramSixObj V X) ≫ propSixInvHom hsat X =
      Quasivariety.ModelCat.ofHom (Quasivariety.freeLift (B := propSixQuotient V dt X)
        (fun a : X ↦ ((propSixCongruence V dt X).quotMk
          (varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k) (Sum.inl a)) :
          (propSixQuotient V dt X).carrier))) from coprod.inl_desc _ _,
    Quasivariety.ModelCat.ofHom_hom, varietyFreeVar_def]
  exact Quasivariety.freeLift_freeVar _ x

private theorem propSixInvHom_inr {L : Language.{u, v}} [L.IsAlgebraic] {V : L.Variety}
    {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt) (X : Type (max u w))
    (q : (varietyInitialSq.{u, v, w} V).carrier) :
    (propSixInvHom hsat X).hom
        ((coprod.inr : varietyInitialSq.{u, v, w} V ⟶ diagramSixObj V X).hom q) =
      (propSixCongruence V dt X).quotMk (dt.eval
        (((isInitialVarietyInitial.{u, v, w} V).to
          (varietyFree.{u, v, w} V (X ⊕ Fin dt.k))).hom
          ((Limits.prod.fst :
            varietyInitialSq.{u, v, w} V ⟶ varietyInitial.{u, v, w} V).hom q))
        (((isInitialVarietyInitial.{u, v, w} V).to
          (varietyFree.{u, v, w} V (X ⊕ Fin dt.k))).hom
          ((Limits.prod.snd :
            varietyInitialSq.{u, v, w} V ⟶ varietyInitial.{u, v, w} V).hom q))
        (fun i ↦ varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k) (Sum.inr i))) :=
  Quasivariety.ModelCat.congr_hom (coprod.inr_desc _ _) q

private theorem propSixProjHom_eval {L : Language.{u, v}} [L.IsAlgebraic] {V : L.Variety}
    {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt) (X : Type (max u w))
    (x y : (varietyFree.{u, v, w} V (X ⊕ Fin dt.k)).carrier)
    (z : Fin dt.k → (varietyFree.{u, v, w} V (X ⊕ Fin dt.k)).carrier) :
    (propSixProjHom hsat X).hom ((propSixCongruence V dt X).quotMk (dt.eval x y z)) =
      dt.eval ((propSixProjHom hsat X).hom ((propSixCongruence V dt X).quotMk x))
        ((propSixProjHom hsat X).hom ((propSixCongruence V dt X).quotMk y))
        (fun i ↦ (propSixProjHom hsat X).hom ((propSixCongruence V dt X).quotMk (z i))) := by
  rw [propSixProjHom_quotMk, dt.map_eval]; rfl

/-- **Proposition 2.6 (``, `coextensive.tex:467–484`)**: when `V` satisfies
`dt`, the pushout object `diagramSixObj V X = F(X) ⨿ (F(∅) ⨯ F(∅))` is canonically isomorphic in
`Variety.ModelCat.{u, v, max u w} V` to the quotient `propSixQuotient V dt X` of `F(X ⊕ Fin dt.k)`
modulo `propSixCongruence V dt X`. -/
noncomputable def diagramSixIsoPropSix {L : Language.{u, v}} [L.IsAlgebraic] {V : L.Variety}
    {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt) (X : Type (max u w)) :
    diagramSixObj V X ≅ propSixQuotient V dt X :=
  let FX := varietyFree V X
  let F₀ := varietyInitial.{u, v, w} V
  let F₀Sq := varietyInitialSq.{u, v, w} V
  let D := diagramSixObj V X
  let FXC := varietyFree.{u, v, w} V (X ⊕ Fin dt.k)
  let Q := propSixQuotient V dt X
  let E := propSixCongruence V dt X
  let cVal : Fin dt.k → FXC.carrier := fun i ↦ varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k) (Sum.inr i)
  let pBar : Q ⟶ D := propSixProjHom hsat X
  let ψ : D ⟶ Q := propSixInvHom hsat X
  have hpψ_inl : (coprod.inl : FX ⟶ D) ≫ ψ ≫ pBar = (coprod.inl : FX ⟶ D) := by
    refine Quasivariety.ModelCat.hom_ext fun y ↦ DFunLike.congr_fun
      (Quasivariety.freeObj_hom_ext fun x ↦ ?_) y
    dsimp only [ψ, pBar, Quasivariety.ModelCat.comp_hom, Language.Hom.comp_apply]
    rw [← varietyFreeVar_def, propSixInvHom_inl_var, propSixProjHom_quotMk,
      varietyFreeVar_def, Quasivariety.freeLift_freeVar]; rfl
  have hpψ_inr : (coprod.inr : F₀Sq ⟶ D) ≫ ψ ≫ pBar = (coprod.inr : F₀Sq ⟶ D) := by
    refine Quasivariety.ModelCat.hom_ext fun q ↦ ?_
    let ι₀ : F₀ ⟶ FXC := (isInitialVarietyInitial.{u, v, w} V).to FXC
    let diag₀ : F₀ ⟶ F₀Sq := Limits.prod.lift (𝟙 F₀) (𝟙 F₀)
    let w : F₀.carrier := (Limits.prod.fst : F₀Sq ⟶ F₀).hom q
    let w' : F₀.carrier := (Limits.prod.snd : F₀Sq ⟶ F₀).hom q
    have hl : (propSixProjHom hsat X).hom (E.quotMk (ι₀.hom w)) =
        (coprod.inr : F₀Sq ⟶ D).hom (diag₀.hom w) :=
      Quasivariety.ModelCat.congr_hom ((isInitialVarietyInitial.{u, v, w} V).hom_ext
        (ι₀ ≫ Quasivariety.ModelCat.ofHom (A := FXC) (B := Q) E.quotMk ≫
          propSixProjHom hsat X)
        (diag₀ ≫ (coprod.inr : F₀Sq ⟶ D))) w
    have hr : (propSixProjHom hsat X).hom (E.quotMk (ι₀.hom w')) =
        (coprod.inr : F₀Sq ⟶ D).hom (diag₀.hom w') :=
      Quasivariety.ModelCat.congr_hom ((isInitialVarietyInitial.{u, v, w} V).hom_ext
        (ι₀ ≫ Quasivariety.ModelCat.ofHom (A := FXC) (B := Q) E.quotMk ≫
          propSixProjHom hsat X)
        (diag₀ ≫ (coprod.inr : F₀Sq ⟶ D))) w'
    have hc (i : Fin dt.k) : (propSixProjHom hsat X).hom (E.quotMk (cVal i)) =
        (coprod.inr : F₀Sq ⟶ D).hom (initialConstPair.{u, v, w} V dt i) := by
      rw [propSixProjHom_quotMk, show cVal i = varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k)
        (Sum.inr i) from rfl, varietyFreeVar_def, Quasivariety.freeLift_freeVar]; rfl
    dsimp only [ψ, pBar, Quasivariety.ModelCat.comp_hom, Language.Hom.comp_apply]
    rw [propSixInvHom_inr, propSixProjHom_eval, hl, hr, funext hc,
      show (fun i ↦ (coprod.inr : F₀Sq ⟶ D).hom (initialConstPair.{u, v, w} V dt i)) =
        (coprod.inr : F₀Sq ⟶ D).hom ∘ initialConstPair.{u, v, w} V dt from rfl,
      ← dt.map_eval (coprod.inr : F₀Sq ⟶ D).hom]
    congr 1
    apply (varietyProdEquiv F₀ F₀).injective
    change (varietyProdEquiv F₀ F₀).toHom _ = (varietyProdEquiv F₀ F₀) q
    rw [dt.map_eval (varietyProdEquiv F₀ F₀).toHom, dt.eval_prod]
    have hdiag₁ : (varietyProdEquiv F₀ F₀ (diag₀.hom w)).1 = w :=
      (fst_varietyProdEquiv _ _ _).trans
        (Quasivariety.ModelCat.congr_hom (Limits.prod.lift_fst (𝟙 F₀) (𝟙 F₀)) w)
    have hdiag₂ : (varietyProdEquiv F₀ F₀ (diag₀.hom w')).2 = w' :=
      (snd_varietyProdEquiv _ _ _).trans
        (Quasivariety.ModelCat.congr_hom (Limits.prod.lift_snd (𝟙 F₀) (𝟙 F₀)) w')
    have hc₁ : Prod.fst ∘ ((varietyProdEquiv F₀ F₀).toHom ∘ initialConstPair.{u, v, w} V dt) =
        dt.leftVal F₀.carrier := funext fun i ↦
      (fst_varietyProdEquiv _ _ _).trans (fst_initialConstPair V dt i)
    have hc₂ : Prod.snd ∘ ((varietyProdEquiv F₀ F₀).toHom ∘ initialConstPair.{u, v, w} V dt) =
        dt.rightVal F₀.carrier := funext fun i ↦
      (snd_varietyProdEquiv _ _ _).trans (snd_initialConstPair V dt i)
    refine Prod.ext ?_ ?_
    · change dt.eval (varietyProdEquiv F₀ F₀ (diag₀.hom w)).1
          (varietyProdEquiv F₀ F₀ (diag₀.hom w')).1 _ = (varietyProdEquiv F₀ F₀ q).1
      rw [hdiag₁, hc₁, (hsat.holdsIn F₀.carrier F₀.models_variety).eval_left]
      exact (fst_varietyProdEquiv F₀ F₀ q).symm
    · change dt.eval (varietyProdEquiv F₀ F₀ (diag₀.hom w)).2
          (varietyProdEquiv F₀ F₀ (diag₀.hom w')).2 _ = (varietyProdEquiv F₀ F₀ q).2
      rw [hdiag₂, hc₂, (hsat.holdsIn F₀.carrier F₀.models_variety).eval_right]
      exact (snd_varietyProdEquiv F₀ F₀ q).symm
  { hom := ψ
    inv := pBar
    hom_inv_id := coprod.hom_ext
      (by rw [hpψ_inl, Category.comp_id])
      (by rw [hpψ_inr, Category.comp_id])
    inv_hom_id := by
      refine Quasivariety.ModelCat.hom_ext fun z ↦ DFunLike.congr_fun
        (Congruence.hom_ext (Quasivariety.freeObj_hom_ext fun s ↦ ?_)) z
      cases s with
      | inl x =>
        have heq : (propSixInvHom hsat X).hom ((propSixProjHom hsat X).hom
            (E.quotMk (V.toQuasivariety.freeVar (X ⊕ Fin dt.k) (Sum.inl x)))) =
            E.quotMk (V.toQuasivariety.freeVar (X ⊕ Fin dt.k) (Sum.inl x)) := by
          rw [propSixProjHom_quotMk, Quasivariety.freeLift_freeVar]
          change (propSixInvHom hsat X).hom ((coprod.inl : FX ⟶ D).hom (varietyFreeVar V X x)) = _
          rw [propSixInvHom_inl_var, varietyFreeVar_def]
        exact heq
      | inr i =>
        have hrel : propSixCongruence V dt X (cVal i)
            (dt.eval (dt.leftVal FXC.carrier i) (dt.rightVal FXC.carrier i) cVal) :=
          Congruence.le_conGen_of_rel (R := propSixRel V dt X) ⟨Term.var i, rfl, rfl⟩
        have heq : (propSixInvHom hsat X).hom ((propSixProjHom hsat X).hom
            (E.quotMk (cVal i))) = E.quotMk (cVal i) := by
          have hp : (propSixProjHom hsat X).hom (E.quotMk (cVal i)) =
              (coprod.inr : F₀Sq ⟶ D).hom (initialConstPair.{u, v, w} V dt i) := by
            rw [propSixProjHom_quotMk, show cVal i = varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k)
              (Sum.inr i) from rfl, varietyFreeVar_def, Quasivariety.freeLift_freeVar]; rfl
          rw [hp, propSixInvHom_inr]
          refine Eq.trans ?_ (E.quotMk_eq_iff.mpr (E.symm hrel))
          refine congrArg E.quotMk (congrArg₂ (fun x y ↦ dt.eval x y cVal) ?_ ?_)
          · rw [fst_initialConstPair]; exact dt.map_leftVal _ i
          · rw [snd_initialConstPair]; exact dt.map_rightVal _ i
        dsimp only [pBar, ψ, Quasivariety.ModelCat.comp_hom, Language.Hom.comp_apply,
          Quasivariety.ModelCat.id_hom, Language.Hom.id_apply]
        rw [← varietyFreeVar_def]
        exact heq }

/-- Image of an `X`-generator under `diagramSixIsoPropSix hsat X`. -/
@[simp]
theorem diagramSixIsoPropSix_hom_inl_var {L : Language.{u, v}} [L.IsAlgebraic] {V : L.Variety}
    {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt)
    (X : Type (max u w)) (x : X) :
    (diagramSixIsoPropSix hsat X).hom.hom
        ((coprod.inl : varietyFree V X ⟶ diagramSixObj V X).hom (varietyFreeVar V X x)) =
      (propSixCongruence V dt X).toQuotient
        (varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k) (Sum.inl x)) :=
  propSixInvHom_inl_var hsat X x

/-- Image of `initialConstPair V dt i` under `diagramSixIsoPropSix hsat X`. -/
@[simp]
theorem diagramSixIsoPropSix_hom_inr_initialConstPair {L : Language.{u, v}} [L.IsAlgebraic]
    {V : L.Variety} {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt)
    (X : Type (max u w)) (i : Fin dt.k) :
    (diagramSixIsoPropSix hsat X).hom.hom
        ((coprod.inr : varietyInitialSq.{u, v, w} V ⟶ diagramSixObj V X).hom
          (initialConstPair.{u, v, w} V dt i)) =
      (propSixCongruence V dt X).toQuotient
        (varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k) (Sum.inr i)) := by
  have h := Quasivariety.ModelCat.congr_hom (diagramSixIsoPropSix hsat X).inv_hom_id
    ((propSixCongruence V dt X).toQuotient
      (varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k) (Sum.inr i)))
  have hinv : (diagramSixIsoPropSix hsat X).inv.hom
      ((propSixCongruence V dt X).toQuotient
        (varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k) (Sum.inr i))) =
      (coprod.inr : varietyInitialSq.{u, v, w} V ⟶ diagramSixObj V X).hom
        (initialConstPair.{u, v, w} V dt i) := by
    change (propSixProjHom hsat X).hom ((propSixCongruence V dt X).quotMk
        (varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k) (Sum.inr i))) = _
    rw [propSixProjHom_quotMk, varietyFreeVar_def, Quasivariety.freeLift_freeVar]; rfl
  rwa [← hinv]

/-- Image of a left generator class under `(diagramSixIsoPropSix hsat X).inv`. -/
@[simp]
theorem diagramSixIsoPropSix_inv_toQuotient_inl {L : Language.{u, v}} [L.IsAlgebraic]
    {V : L.Variety} {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt)
    (X : Type (max u w)) (x : X) :
    (diagramSixIsoPropSix hsat X).inv.hom
        ((propSixCongruence V dt X).toQuotient
          (varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k) (Sum.inl x))) =
      (coprod.inl : varietyFree V X ⟶ diagramSixObj V X).hom (varietyFreeVar V X x) := by
  change (propSixProjHom hsat X).hom ((propSixCongruence V dt X).quotMk
      (varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k) (Sum.inl x))) = _
  rw [propSixProjHom_quotMk, varietyFreeVar_def, Quasivariety.freeLift_freeVar]; rfl

/-- Image of a right constant generator class under `(diagramSixIsoPropSix hsat X).inv`. -/
@[simp]
theorem diagramSixIsoPropSix_inv_toQuotient_inr {L : Language.{u, v}} [L.IsAlgebraic]
    {V : L.Variety} {dt : DiagonalisingTerm L} (hsat : SatisfiesDiagonalisingTerm V dt)
    (X : Type (max u w)) (i : Fin dt.k) :
    (diagramSixIsoPropSix hsat X).inv.hom
        ((propSixCongruence V dt X).toQuotient
          (varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k) (Sum.inr i))) =
      (coprod.inr : varietyInitialSq.{u, v, w} V ⟶ diagramSixObj V X).hom
        (initialConstPair.{u, v, w} V dt i) := by
  change (propSixProjHom hsat X).hom ((propSixCongruence V dt X).quotMk
      (varietyFreeVar.{u, v, w} V (X ⊕ Fin dt.k) (Sum.inr i))) = _
  rw [propSixProjHom_quotMk, varietyFreeVar_def, Quasivariety.freeLift_freeVar]; rfl

end PropositionQuotient

end Papers.arxiv_2104_12188
