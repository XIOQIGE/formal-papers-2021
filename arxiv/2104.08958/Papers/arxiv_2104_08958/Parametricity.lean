module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David McAllester, "Dependent Type Theory as
   Related to the Bourbaki Notions of Structure and Isomorphism", arXiv:2104.08958,
   https://arxiv.org/abs/2104.08958. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_08958.ParametricityStage

/-!
# Fundamental Theorem of Parametricity and Well-Formed Substitution for BTT

This module closes the mutual stage-`k` well-formedness induction (`paramAt : ∀ k, ParamAt k`)
establishing the Fundamental Theorem of Parametricity for all well-formed contexts, classes, sets,
and expressions of Bourbaki Type Theory (`arXiv:2104.08958`, Sections 3.1, 3.7, and 4.1–4.2),
together with general semantic substitution (`eval_subst0_of_wf`) without any `isoDepth = 0`
restriction.

## Main results

- `wfCtx_ctxParam`: every well-formed context satisfies `CtxParam Γ`.
- `isClass_ctxParam`: every well-formed class extends `CtxParam`.
- `hasType_setType_goodSet`, `hasType_setType_setShape`: every well-formed set satisfies
  `GoodSet` and `SetShape` (the structural core of Lemma 2).
- `isType_goodType`: every well-formed type (set or class) satisfies `GoodType`.
- `parametricity_typeIso`: every well-formed typed term `Γ ⊨ e : σ` is preserved by every
  context isomorphism `CtxIso Γ θ` via `TypeIso θ σ (isoOfTerm θ e σ)`.
- `parametricity_set_elem`: set-typed terms satisfy `evalElem θ.env₂ e = evalTransport θ s ...`.
- `parametricity_bool`: Boolean expressions are invariant under all context isomorphisms.
- `eval_subst0_of_wf`: general semantic substitution `eval ρ (subst0 u e) = eval (Env.cons ...)`
  for all well-formed expressions `e` (including `.isoEq` at arbitrary depth).

## References

- David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
  Isomorphism*, `arXiv:2104.08958`, Sections 3.1, 3.7, and 4.1–4.2.
-/

namespace Papers.arxiv_2104_08958

universe u

public section

section StageInductionFinish

private lemma paramAt_elemParam_bool_helper {k : ℕ} (ih : ParamAt.{u} k)
    {Γ₀ : Ctx} {e₀ σ₀ : Expr}
    (hΓ : WfAt.{u} (k + 1) (.ctx Γ₀)) (hσ : IsTypeFrom.{u} (WfAt.{u} (k + 1)) Γ₀ σ₀)
    (he : HasTypeFrom.{u} (WfAt.{u} (k + 1)) Γ₀ e₀ σ₀)
    (hbool : ∀ ρ : Env.{u}, Sat Γ₀ ρ → bttMem (evalElem ρ e₀) (eval ρ .boolType))
    (heq : ∀ θ' : IsoEnv.{u}, CtxIso Γ₀ θ' → evalElem θ'.env₁ e₀ = evalElem θ'.env₂ e₀)
    {θ : IsoEnv.{u}} (hθ : CtxIso Γ₀ θ) : TypeIso θ σ₀ (isoOfTerm θ e₀ σ₀) := by
  have hP := paramAt_ctx_step ih hΓ
  have hSorts : ∀ p τ₀, walkClassType p σ₀ = some τ₀ → stripSub τ₀ = .setType →
      GoodSet.{u} Γ₀ (applyProjPath p e₀) ∧ SetShape.{u} Γ₀ (applyProjPath p e₀) :=
    fun p τ₀ hw hst ↦ paramAt_proj_setGood ih e₀ p hΓ he.2.1 fun ρ hρ ↦
      bttMem_followPath_of_walkClassType p σ₀ τ₀ ρ _ hw hst (he.2.2.2 ρ hρ)
  simpa [liftedCtx_id_lift] using (typeIso_coherence hP ⟨θ.env₁, (ctxIso_sat hθ).1⟩ σ₀
    (fun ρ₀ _ ↦ LiftedCtx.id Γ₀ ρ₀) (fun ρ₀ _ ↦ LiftedCtx.id Γ₀ ρ₀) hP
    ((goodType_of_not_isClassShape rfl).mpr ⟨goodSet_boolType Γ₀, .boolType rfl⟩)
    (paramAt_goodType_step ih hσ)
    (fun ρ₀ _ θ' hθ' _ ↦ by
      simp only [liftedCtx_id_lift]
      exact ⟨(typeIso_of_not_isClassShape rfl).mpr ⟨evalElem θ'.env₁ e₀,
          evalElem θ'.env₂ e₀, rfl, hbool _ (ctxIso_sat hθ').1, hbool _ (ctxIso_sat hθ').2,
          by rw [evalTransport_boolType θ' rfl]; exact (heq θ' hθ').symm⟩,
        hbool _ (ctxIso_sat hθ').1, hbool _ (ctxIso_sat hθ').2⟩)
    (fun _ _ θ' hθ' _ ↦ by
      simp only [liftedCtx_id_lift]
      exact ⟨he.2.2.2 _ (ctxIso_sat hθ').1, he.2.2.2 _ (ctxIso_sat hθ').2⟩)
    hSorts θ.env₁ (ctxIso_sat hθ).1 θ hθ rfl).2

private lemma paramAt_elemParam_set_helper {k : ℕ} (ih : ParamAt.{u} k)
    {Γ₀ : Ctx} {e₀ σ₀ : Expr}
    (hΓ : WfAt.{u} (k + 1) (.ctx Γ₀)) (hσ : IsTypeFrom.{u} (WfAt.{u} (k + 1)) Γ₀ σ₀)
    (he : HasTypeFrom.{u} (WfAt.{u} (k + 1)) Γ₀ e₀ σ₀)
    (hset : ∀ ρ : Env.{u}, Sat Γ₀ ρ → bttMem (evalElem ρ e₀) (eval ρ .setType))
    {θ : IsoEnv.{u}} (hθ : CtxIso Γ₀ θ) : TypeIso θ σ₀ (isoOfTerm θ e₀ σ₀) := by
  have hP := paramAt_ctx_step ih hΓ
  have gs := (paramAt_proj_setGood ih e₀ [] hΓ he.2.1
    fun ρ hρ ↦ by rw [followPath_nil]; exact hset ρ hρ).1
  have hSorts : ∀ p τ₀, walkClassType p σ₀ = some τ₀ → stripSub τ₀ = .setType →
      GoodSet.{u} Γ₀ (applyProjPath p e₀) ∧ SetShape.{u} Γ₀ (applyProjPath p e₀) :=
    fun p τ₀ hw hst ↦ paramAt_proj_setGood ih e₀ p hΓ he.2.1 fun ρ hρ ↦
      bttMem_followPath_of_walkClassType p σ₀ τ₀ ρ _ hw hst (he.2.2.2 ρ hρ)
  simpa [liftedCtx_id_lift] using (typeIso_coherence hP ⟨θ.env₁, (ctxIso_sat hθ).1⟩ σ₀
    (fun ρ₀ _ ↦ LiftedCtx.id Γ₀ ρ₀) (fun ρ₀ _ ↦ LiftedCtx.id Γ₀ ρ₀) (σ₁ := .setType) (e := e₀) hP
    trivial (paramAt_goodType_step ih hσ)
    (fun _ _ θ' hθ' _ ↦ by
      simp only [liftedCtx_id_lift]
      exact ⟨typeIso_setType.mpr ⟨_, _, _, rfl,
          goodSet_mkFunVal_mem_semBijSet hP gs hθ'⟩,
        hset _ (ctxIso_sat hθ').1, hset _ (ctxIso_sat hθ').2⟩)
    (fun _ _ θ' hθ' _ ↦ by
      simp only [liftedCtx_id_lift]
      exact ⟨he.2.2.2 _ (ctxIso_sat hθ').1, he.2.2.2 _ (ctxIso_sat hθ').2⟩)
    hSorts θ.env₁ (ctxIso_sat hθ).1 θ hθ rfl).2

private lemma paramAt_elemParam_step {k : ℕ} (ih : ParamAt.{u} k) :
    ∀ {Γ : Ctx} {e σ : Expr},
    IsTypeFrom.{u} (WfAt.{u} (k + 1)) Γ σ → HasTypeFrom.{u} (WfAt.{u} (k + 1)) Γ e σ →
    ∀ θ : IsoEnv.{u}, CtxIso Γ θ → TypeIso θ σ (isoOfTerm θ e σ) := by
  intro Γ e σ hσ he θ hθ
  have hΓ : WfAt.{u} (k + 1) (.ctx Γ) := he.1
  have hP : CtxParam.{u} Γ := paramAt_ctx_step ih hΓ
  have hSat : ∃ ρ : Env.{u}, Sat Γ ρ := ⟨θ.env₁, (ctxIso_sat hθ).1⟩
  have hgσ : GoodType.{u} Γ σ := paramAt_goodType_step ih hσ
  have hSorts : ∀ p τ₀, walkClassType p σ = some τ₀ → stripSub τ₀ = .setType →
      GoodSet.{u} Γ (applyProjPath p e) ∧ SetShape.{u} Γ (applyProjPath p e) :=
    fun p τ₀ hw hst ↦ paramAt_proj_setGood ih e p hΓ he.2.1 fun ρ hρ ↦
      bttMem_followPath_of_walkClassType p σ τ₀ ρ _ hw hst (he.2.2.2 ρ hρ)
  have hEmptyContra : ∀ (he0 : ∀ ρ : Env.{u}, Sat Γ ρ → evalElem ρ e = ∅), False := fun he0 ↦ by
    obtain ⟨θf, _, _, hfr⟩ := ctxParam_exists_fresh hP (ctxIso_sat hθ).1 {∅}
    have hm := he.2.2.2 θf.env₂ hfr.1
    rw [he0 _ hfr.1] at hm
    exact not_bttMem_empty_of_goodType hgσ hfr hm
  cases e with
  | var i =>
    obtain ⟨τ, hl⟩ := Option.isSome_iff_exists.mp he.2.1.2
    have hgτ := paramAt_goodType_of_lookupVar ih hΓ hl
    simpa [liftedCtx_id_lift] using (typeIso_coherence hP hSat σ
      (fun ρ₀ _ ↦ LiftedCtx.id Γ ρ₀) (fun ρ₀ _ ↦ LiftedCtx.id Γ ρ₀) hP hgτ hgσ
      (fun _ _ θ' hθ' _ ↦ by
        simp only [liftedCtx_id_lift]
        have ht := typeIso_of_lookupVar hθ' hl
        have hv := typeIso_val_mem ht
        have hiso := isoOfTerm_eq_isoProj_of_typeIso (p := []) ht
        simp at hiso
        exact ⟨hiso.symm ▸ ht, by simpa [IsoEnv.env₁_at] using hv.1,
          by simpa [IsoEnv.env₂_at] using hv.2⟩)
      (fun _ _ θ' hθ' _ ↦ by
        simp only [liftedCtx_id_lift]
        exact ⟨he.2.2.2 _ (ctxIso_sat hθ').1, he.2.2.2 _ (ctxIso_sat hθ').2⟩)
      hSorts θ.env₁ (ctxIso_sat hθ).1 θ hθ rfl).2
  | setType =>
    exact False.elim (hEmptyContra fun ρ _ ↦ by
      have hcls := semSett_isCls.{u}
      cases h' : semSett.{u} with
      | elem _ => rw [h'] at hcls; simp at hcls
      | cls _ => simp [evalElem_eq_toElem, eval_setType, h'])
  | boolType =>
    exact paramAt_elemParam_set_helper ih hΓ hσ he
      (fun ρ _ ↦ by simpa [evalElem_eq_toElem, eval_boolType,
        eval_setType] using semBool_mem_semSett.{u})
      hθ
  | boolLit b =>
    exact paramAt_elemParam_bool_helper ih hΓ hσ he
      (fun ρ _ ↦ by rw [eval_boolType, bttMem_semBool]; exact ⟨b, by simp⟩)
      (fun _ _ ↦ by simp) hθ
  | sigma v w =>
    by_cases hc : (isClassShape v || isClassShape w) = true
    · exact False.elim (hEmptyContra fun ρ _ ↦ by
        have his := eval_isCls_eq_isClassShape (.sigma v w) ρ
        rw [isClassShape_sigma, hc] at his
        cases hev : eval ρ (.sigma v w) with
        | elem _ => rw [hev] at his; simp at his
        | cls _ => simp [evalElem_eq_toElem, hev])
    · have hnv : isClassShape v = false := by cases hv : isClassShape v <;> simp_all
      have hnw : isClassShape w = false := by cases hw : isClassShape w <;> simp_all
      have hvSet : HasTypeFrom.{u} (WfAt.{u} k) Γ v .setType :=
        he.2.1.1.elim id fun h ↦ absurd h.2.2 (by rw [hnv]; decide)
      have hwSet : HasTypeFrom.{u} (WfAt.{u} k) (.decl v :: Γ) w .setType :=
        he.2.1.2.elim id fun h ↦ absurd h.2.2 (by rw [hnw]; decide)
      have hgs := goodSet_sigma (ih.setGood ⟨hvSet.1, hvSet.2.1, hvSet.2.2.2⟩).1
        (ih.setGood ⟨hwSet.1, hwSet.2.1, hwSet.2.2.2⟩).1 hnv hnw
      exact paramAt_elemParam_set_helper ih hΓ hσ he
        (fun ρ hρ ↦ by rw [eval_setType]; exact hgs.isSet ρ hρ) hθ
  | pi v w =>
    have hnv := isClassShape_false_of_bttMem_setType (he.2.1.1.2.2.2 θ.env₁ (ctxIso_sat hθ).1)
    have hgs := goodSet_pi (ih.setGood ⟨he.2.1.1.1, he.2.1.1.2.1, he.2.1.1.2.2.2⟩).1
      (ih.setGood ⟨he.2.1.2.1, he.2.1.2.2.1, he.2.1.2.2.2.2⟩).1 hnv hP.symm
    exact paramAt_elemParam_set_helper ih hΓ hσ he
      (fun ρ hρ ↦ by rw [eval_setType]; exact hgs.isSet ρ hρ) hθ
  | sub τ φ =>
    by_cases hc : isClassShape τ = true
    · exact False.elim (hEmptyContra fun ρ _ ↦ by
        have his := eval_isCls_eq_isClassShape (.sub τ φ) ρ
        rw [isClassShape_sub, hc] at his
        cases hev : eval ρ (.sub τ φ) with
        | elem _ => rw [hev] at his; simp at his
        | cls _ => simp [evalElem_eq_toElem, hev])
    · have hnc : isClassShape τ = false := Bool.eq_false_iff.mpr hc
      have hτSet : HasTypeFrom.{u} (WfAt.{u} k) Γ τ .setType :=
        he.2.1.1.elim id fun h ↦ absurd h.2.2 hc
      have hgs := goodSet_sub (ih.setGood ⟨hτSet.1, hτSet.2.1, hτSet.2.2.2⟩).1 hnc
        (fun θ' hθ' ↦ paramAt_bool_eq ih he.2.1.2 hθ')
      exact paramAt_elemParam_set_helper ih hΓ hσ he
        (fun ρ hρ ↦ by rw [eval_setType]; exact hgs.isSet ρ hρ) hθ
  | pair u w =>
    obtain ⟨σ₀, τ₀, hσ₀, hτ₀, hu, hw⟩ := he.2.1
    have hgσ₀ : GoodType.{u} Γ σ₀ := paramAt_goodType ih hσ₀
    have hgτ₀ : GoodType.{u} (.decl σ₀ :: Γ) τ₀ := paramAt_goodType ih hτ₀
    have hP₀ : CtxParam.{u} (.decl σ₀ :: Γ) := paramAt_ctx_step ih hσ₀
    have hnc_u : isClassShape u = false := by
      by_contra hc
      have hc' : isClassShape u = true := by cases h' : isClassShape u <;> simp_all
      obtain ⟨θf, _, _, hfr⟩ := ctxParam_exists_fresh hP (ctxIso_sat hθ).1 {∅}
      have his := eval_isCls_eq_isClassShape u θf.env₂
      rw [hc'] at his
      cases hev : eval θf.env₂ u with
      | elem _ => rw [hev] at his; simp at his
      | cls _ =>
        have hm := hu.2.2.2 θf.env₂ hfr.1
        rw [show evalElem θf.env₂ u = ∅ by simp [evalElem_eq_toElem, hev]] at hm
        exact not_bttMem_empty_of_goodType hgσ₀ hfr hm
    have hSorts_u : ∀ p τ', walkClassType p σ₀ = some τ' → stripSub τ' = .setType →
        GoodSet.{u} Γ (applyProjPath p u) ∧ SetShape.{u} Γ (applyProjPath p u) :=
      fun p τ' hw' hst' ↦ paramAt_proj_setGood ih u p hΓ (wfAt_mono (Nat.le_succ k) _ hu.2.1)
        fun ρ hρ ↦ bttMem_followPath_of_walkClassType p σ₀ τ' ρ _ hw' hst' (hu.2.2.2 ρ hρ)
    have hsub_ev : ∀ ρ : Env.{u}, Sat Γ ρ →
        eval ρ (subst0 u τ₀) = eval (Env.cons (evalElem ρ u) ρ) τ₀ := by
      intro ρ hρ
      have hτwf : WfAt.{u} k (.expr (.decl σ₀ :: Γ) τ₀) := by rcases hτ₀ with h | h <;> exact h.2.1
      rw [← psubst_substAt_zero, ← Env.insertAt_zero]
      exact ih.substEval (d := 0) hτwf hρ
        (by rw [Env.insertAt_zero]; exact sat_cons_decl.mpr ⟨hρ, hu.2.2.2 ρ hρ⟩)
        (fun _ ↦ by simp) hnc_u (fun p' τ'' hw'' hst'' ↦ (hSorts_u p' τ'' hw'' hst'').1)
        fun p' hp' ↦ by
          obtain ⟨_, τ₁, hl₁, hw₁, hst₁⟩ := hp'
          simp only [lookupVar_cons_decl_zero, Option.some.injEq] at hl₁; subst hl₁
          rw [walkClassType_shift] at hw₁
          cases hw₂ : walkClassType p' σ₀ with
          | none => rw [hw₂] at hw₁; cases hw₁
          | some τ₂ =>
            rw [hw₂, Option.map_some, Option.some.injEq] at hw₁; subst hw₁
            rw [stripSub_shift] at hst₁
            have hst₂ : stripSub τ₂ = .setType := by
              cases h' : stripSub τ₂ with
              | setType => rfl
              | _ => rw [h'] at hst₁; cases hst₁
            exact ⟨τ₂, rfl, hst₂⟩
    have hSorts_w : ∀ p τ', walkClassType p τ₀ = some τ' → stripSub τ' = .setType →
        GoodSet.{u} Γ (applyProjPath p w) ∧ SetShape.{u} Γ (applyProjPath p w) :=
      fun p τ' hw' hst' ↦
        paramAt_proj_setGood ih w p hΓ (wfAt_mono (Nat.le_succ k) _ hw.2.1) fun ρ hρ ↦ by
          simpa only [eval_setType] using
            bttMem_followPath_of_walkClassType p τ₀ τ' (Env.cons (evalElem ρ u) ρ) _ hw' hst'
              (hsub_ev ρ hρ ▸ hw.2.2.2 ρ hρ)
    have hsub_isType : IsTypeFrom.{u} (WfAt.{u} k) Γ (subst0 u τ₀) := by
      by_cases hct : isClassShape (subst0 u τ₀) = true
      · exact Or.inr ⟨hw.1, hw.2.2.1, hct⟩
      · have hct' : isClassShape τ₀ = false := by
          have h := isClassShape_psubst (isClassShape_substAt (d := 0) hnc_u) τ₀
          rw [psubst_substAt_zero] at h; rw [← h]; exact Bool.eq_false_iff.mpr hct
        have hτSet : HasTypeFrom.{u} (WfAt.{u} k) (.decl σ₀ :: Γ) τ₀ .setType :=
          hτ₀.elim id fun h ↦ absurd h.2.2 (by rw [hct']; decide)
        have hstWf : WfAt.{u} k (.expr Γ .setType) := by
          cases k with
          | zero => exact False.elim hw.1
          | succ k' => exact wfAt_ctx_of_expr_pred hw.2.1
        exact Or.inl ⟨hw.1, hw.2.2.1, hstWf, fun ρ hρ ↦ by
          have := hτSet.2.2.2 (Env.cons (evalElem ρ u) ρ) (sat_cons_decl.mpr ⟨hρ, hu.2.2.2 ρ hρ⟩)
          simpa [evalElem_eq_toElem, hsub_ev ρ hρ, eval_setType] using this⟩
    let Lu : ∀ ρ₀, Sat Γ ρ₀ → LiftedCtx.{u} Γ (.decl σ₀ :: Γ) ρ₀ 0 1 := fun ρ₀ _ ↦
      (LiftedCtx.id Γ ρ₀).consTerm
        (fun θ' hθ' _ ↦ by simpa [liftedCtx_id_lift] using ih.elemParam hσ₀ hu θ' hθ')
        (fun θ' hθ' he1' ↦ he1' ▸ (isoOfTerm_vals_gen (hu.2.2.2 _ (ctxIso_sat hθ').1)
          (hu.2.2.2 _ (ctxIso_sat hθ').2)).1)
        (fun θ' hθ' _ ↦ (isoOfTerm_vals_gen (hu.2.2.2 _ (ctxIso_sat hθ').1)
          (hu.2.2.2 _ (ctxIso_sat hθ').2)).2)
        (fun θ' hθ' _ hid ↦ (isoOfTerm_isIdTree_and_typeIso hgσ₀ hθ' hid
          (hu.2.2.2 _ (ctxIso_sat hθ').1) (fun p τ' hw' hst' ↦ (hSorts_u p τ' hw' hst').1)).1)
        hSorts_u
    have htw : ∀ θ' : IsoEnv.{u}, CtxIso Γ θ' →
        TypeIso (IsoEnv.cons (isoOfTerm θ' u σ₀) θ') τ₀ (isoOfTerm θ' w τ₀) := fun θ' hθ' ↦ by
      have hcoh := (typeIso_coherence hP hSat τ₀ (fun ρ₀ _ ↦ LiftedCtx.id Γ ρ₀) Lu hP
        (paramAt_goodType ih hsub_isType) hgτ₀
        (fun _ _ θ'' hθ'' _ ↦ by
          simp only [liftedCtx_id_lift]
          exact ⟨ih.elemParam hsub_isType hw θ'' hθ'',
            hw.2.2.2 _ (ctxIso_sat hθ'').1, hw.2.2.2 _ (ctxIso_sat hθ'').2⟩)
        (fun _ _ θ'' hθ'' _ ↦ by
          have hv := isoOfTerm_vals_gen (θ := θ'') (e := u) (σ := σ₀)
            (hu.2.2.2 _ (ctxIso_sat hθ'').1) (hu.2.2.2 _ (ctxIso_sat hθ'').2)
          simp only [Lu, liftedCtx_consTerm_lift, liftedCtx_id_lift, IsoEnv.env₁_cons,
            IsoEnv.env₂_cons, hv.1, hv.2, ← hsub_ev _ (ctxIso_sat hθ'').1,
            ← hsub_ev _ (ctxIso_sat hθ'').2]
          exact ⟨hw.2.2.2 _ (ctxIso_sat hθ'').1, hw.2.2.2 _ (ctxIso_sat hθ'').2⟩)
        hSorts_w θ'.env₁ (ctxIso_sat hθ').1 θ' hθ' rfl).2
      simpa [Lu, liftedCtx_consTerm_lift, liftedCtx_id_lift] using hcoh
    have hσ₁ : IsTypeFrom.{u} (WfAt.{u} (k + 1)) Γ (.sigma σ₀ τ₀) := by
      by_cases hc : (isClassShape σ₀ || isClassShape τ₀) = true
      · exact Or.inr ⟨hΓ, ⟨hσ₀, hτ₀⟩, hc⟩
      · have hnc1 : isClassShape σ₀ = false := by cases h1 : isClassShape σ₀ <;> simp_all
        have hnc2 : isClassShape τ₀ = false := by cases h2 : isClassShape τ₀ <;> simp_all
        have hs1 : HasTypeFrom.{u} (WfAt.{u} k) Γ σ₀ .setType :=
          hσ₀.elim id fun h ↦ absurd h.2.2 (by rw [hnc1]; decide)
        have hs2 : HasTypeFrom.{u} (WfAt.{u} k) (.decl σ₀ :: Γ) τ₀ .setType :=
          hτ₀.elim id fun h ↦ absurd h.2.2 (by rw [hnc2]; decide)
        have hgs := goodSet_sigma (ih.setGood ⟨hs1.1, hs1.2.1, hs1.2.2.2⟩).1
          (ih.setGood ⟨hs2.1, hs2.2.1, hs2.2.2.2⟩).1 hnc1 hnc2
        exact Or.inl ⟨hΓ, ⟨hσ₀, hτ₀⟩, wfAt_ctx_of_expr_pred he.2.2.1,
          fun ρ hρ ↦ by rw [eval_setType]; exact hgs.isSet ρ hρ⟩
    have hpair_mem : ∀ ρ : Env.{u}, Sat Γ ρ →
        bttMem (evalElem ρ (.pair u w)) (eval ρ (.sigma σ₀ τ₀)) := fun ρ hρ ↦ by
      rw [eval_sigma, bttMem_semSigma]
      exact ⟨evalElem ρ u, evalElem ρ w, by simp,
        hu.2.2.2 ρ hρ, hsub_ev ρ hρ ▸ hw.2.2.2 ρ hρ⟩
    simpa [liftedCtx_id_lift] using (typeIso_coherence hP hSat σ
      (fun ρ₀ _ ↦ LiftedCtx.id Γ ρ₀) (fun ρ₀ _ ↦ LiftedCtx.id Γ ρ₀) hP
      (paramAt_goodType_step ih hσ₁) hgσ
      (fun _ _ θ' hθ' _ ↦ by
        simp only [liftedCtx_id_lift]
        refine ⟨?_, hpair_mem _ (ctxIso_sat hθ').1, hpair_mem _ (ctxIso_sat hθ').2⟩
        by_cases hc : (isClassShape σ₀ || isClassShape τ₀) = true
        · have hiso : isoOfTerm θ' (.pair u w) (.sigma σ₀ τ₀) =
              .pair (isoOfTerm θ' (.fst (.pair u w)) σ₀) (isoOfTerm θ' (.snd (.pair u w)) τ₀) := by
            simp [hc]
          rw [hiso]
          have hf := isoOfTerm_eq_of_projHead_eval_eq θ' σ₀ (.fst (.pair u w)) u
            (by rw [projHead_fst, projHead_pair])
            (by simp [fstVal_valPair])
            (by simp [fstVal_valPair])
          have hs := isoOfTerm_eq_of_projHead_eval_eq θ' τ₀ (.snd (.pair u w)) w
            (by rw [projHead_snd, projHead_pair])
            (by simp [sndVal_valPair])
            (by simp [sndVal_valPair])
          rw [hf, hs]
          exact (typeIso_sigma_of_isClassShape hc).mpr
            ⟨_, _, rfl, ih.elemParam hσ₀ hu θ' hθ', htw θ' hθ'⟩
        · have hnc1 : isClassShape σ₀ = false := by cases h1 : isClassShape σ₀ <;> simp_all
          have hnc2 : isClassShape τ₀ = false := by cases h2 : isClassShape τ₀ <;> simp_all
          have htu := ih.elemParam hσ₀ hu θ' hθ'
          have htw' := htw θ' hθ'
          rw [isoOfTerm_of_not_isClassShape hnc1, typeIso_of_not_isClassShape hnc1] at htu
          rw [isoOfTerm_of_not_isClassShape hnc1, isoOfTerm_of_not_isClassShape hnc2,
            typeIso_of_not_isClassShape hnc2] at htw'
          obtain ⟨_, _, hfu, _, _, htru⟩ := htu
          obtain ⟨_, _, hfw, _, _, htrw⟩ := htw'
          simp only [IsoTree.fixed.injEq] at hfu hfw
          have htr1 : evalTransport θ' σ₀ (evalElem θ'.env₁ u) = evalElem θ'.env₂ u := by
            rw [hfu.1, hfu.2]; exact htru.symm
          have htr2 : evalTransport (IsoEnv.cons (.fixed (evalElem θ'.env₁ u)
              (evalElem θ'.env₂ u)) θ') τ₀ (evalElem θ'.env₁ w) = evalElem θ'.env₂ w := by
            rw [hfw.1, hfw.2]; exact htrw.symm
          have hnc : isClassShape (.sigma σ₀ τ₀) = false := by simp [hnc1, hnc2]
          rw [isoOfTerm_of_not_isClassShape hnc, typeIso_of_not_isClassShape hnc]
          refine ⟨_, _, rfl, hpair_mem _ (ctxIso_sat hθ').1, hpair_mem _ (ctxIso_sat hθ').2, ?_⟩
          rw [evalTransport_sigma θ' rfl]
          simp only [evalElem_eq_toElem, eval_pair, SemVal.toElem_elem, fstVal_valPair,
            sndVal_valPair]
          simp only [evalElem_eq_toElem] at htr1 htr2
          rw [htr1, htr2])
      (fun _ _ θ' hθ' _ ↦ by
        simp only [liftedCtx_id_lift]
        exact ⟨he.2.2.2 _ (ctxIso_sat hθ').1, he.2.2.2 _ (ctxIso_sat hθ').2⟩)
      hSorts θ.env₁ (ctxIso_sat hθ).1 θ hθ rfl).2
  | fst r =>
    obtain ⟨σ₀, τ₀, hσ₀, hτ₀, hr⟩ := he.2.1
    have hσ₁ : IsTypeFrom.{u} (WfAt.{u} k) Γ (.sigma σ₀ τ₀) := by
      by_cases hc : (isClassShape σ₀ || isClassShape τ₀) = true
      · exact Or.inr ⟨hr.1, hr.2.2.1, hc⟩
      · have hnc1 : isClassShape σ₀ = false := by cases h1 : isClassShape σ₀ <;> simp_all
        have hnc2 : isClassShape τ₀ = false := by cases h2 : isClassShape τ₀ <;> simp_all
        have hs1 : HasTypeFrom.{u} (WfAt.{u} k) Γ σ₀ .setType :=
          hσ₀.elim id fun h ↦ absurd h.2.2 (by rw [hnc1]; decide)
        have hs2 : HasTypeFrom.{u} (WfAt.{u} k) (.decl σ₀ :: Γ) τ₀ .setType :=
          hτ₀.elim id fun h ↦ absurd h.2.2 (by rw [hnc2]; decide)
        have hgs := goodSet_sigma (ih.setGood ⟨hs1.1, hs1.2.1, hs1.2.2.2⟩).1
          (ih.setGood ⟨hs2.1, hs2.2.1, hs2.2.2.2⟩).1 hnc1 hnc2
        have hstWf : WfAt.{u} k (.expr Γ .setType) := by
          cases k with
          | zero => exact False.elim hr.1
          | succ k' => exact wfAt_ctx_of_expr_pred hr.2.1
        exact Or.inl ⟨hr.1, hr.2.2.1, hstWf, fun ρ hρ ↦ by rw [eval_setType]; exact hgs.isSet ρ hρ⟩
    have hfst_ti : ∀ θ' : IsoEnv.{u}, CtxIso Γ θ' →
        TypeIso θ' σ₀ (isoOfTerm θ' (.fst r) σ₀) ∧
        bttMem (evalElem θ'.env₁ (.fst r)) (eval θ'.env₁ σ₀) ∧
        bttMem (evalElem θ'.env₂ (.fst r)) (eval θ'.env₂ σ₀) := by
      intro θ' hθ'
      have htr := ih.elemParam hσ₁ hr θ' hθ'
      have hm1 := hr.2.2.2 _ (ctxIso_sat hθ').1
      have hm2 := hr.2.2.2 _ (ctxIso_sat hθ').2
      rw [eval_sigma, bttMem_semSigma] at hm1 hm2
      obtain ⟨a₁, b₁, ha1, ha1m, _⟩ := hm1
      obtain ⟨a₂, b₂, ha2, ha2m, _⟩ := hm2
      have hf1 : evalElem θ'.env₁ (.fst r) = a₁ := by
        simp only [evalElem_eq_toElem, eval_fst, SemVal.toElem_elem]
        exact (congrArg fstVal ha1).trans (fstVal_valPair a₁ b₁)
      have hf2 : evalElem θ'.env₂ (.fst r) = a₂ := by
        simp only [evalElem_eq_toElem, eval_fst, SemVal.toElem_elem]
        exact (congrArg fstVal ha2).trans (fstVal_valPair a₂ b₂)
      refine ⟨?_, hf1.symm ▸ ha1m, hf2.symm ▸ ha2m⟩
      by_cases hc : (isClassShape σ₀ || isClassShape τ₀) = true
      · have hiso : isoOfTerm θ' r (.sigma σ₀ τ₀) =
            .pair (isoOfTerm θ' (.fst r) σ₀) (isoOfTerm θ' (.snd r) τ₀) := by simp [hc]
        rw [hiso, typeIso_sigma_of_isClassShape hc] at htr
        obtain ⟨t₁, t₂, hp, ht₁, _⟩ := htr
        simp only [IsoTree.pair.injEq] at hp; exact hp.1 ▸ ht₁
      · have hnc1 : isClassShape σ₀ = false := by cases h1 : isClassShape σ₀ <;> simp_all
        have hnc2 : isClassShape τ₀ = false := by cases h2 : isClassShape τ₀ <;> simp_all
        have hnc : isClassShape (.sigma σ₀ τ₀) = false := by simp [hnc1, hnc2]
        rw [isoOfTerm_of_not_isClassShape hnc, typeIso_of_not_isClassShape hnc] at htr
        obtain ⟨_, _, hfx, _, _, htr'⟩ := htr
        simp only [IsoTree.fixed.injEq] at hfx
        rw [← hfx.1, ← hfx.2, evalTransport_sigma θ' rfl, ha1, ha2,
          fstVal_valPair, valPair_inj] at htr'
        rw [isoOfTerm_of_not_isClassShape hnc1, typeIso_of_not_isClassShape hnc1]
        exact ⟨_, _, rfl, hf1.symm ▸ ha1m, hf2.symm ▸ ha2m, by rw [hf1, hf2]; exact htr'.1⟩
    simpa [liftedCtx_id_lift] using (typeIso_coherence hP hSat σ
      (fun ρ₀ _ ↦ LiftedCtx.id Γ ρ₀) (fun ρ₀ _ ↦ LiftedCtx.id Γ ρ₀) hP
      (paramAt_goodType ih hσ₀) hgσ
      (fun _ _ θ' hθ' _ ↦ by simp only [liftedCtx_id_lift]; exact hfst_ti θ' hθ')
      (fun _ _ θ' hθ' _ ↦ by
        simp only [liftedCtx_id_lift]
        exact ⟨he.2.2.2 _ (ctxIso_sat hθ').1, he.2.2.2 _ (ctxIso_sat hθ').2⟩)
      hSorts θ.env₁ (ctxIso_sat hθ).1 θ hθ rfl).2
  | snd r =>
    obtain ⟨σ₀, τ₀, hσ₀, hτ₀, hr⟩ := he.2.1
    have hgσ₀ : GoodType.{u} Γ σ₀ := paramAt_goodType ih hσ₀
    have hgτ₀ : GoodType.{u} (.decl σ₀ :: Γ) τ₀ := paramAt_goodType ih hτ₀
    have hP₀ : CtxParam.{u} (.decl σ₀ :: Γ) := paramAt_ctx_step ih hσ₀
    have hσ₁ : IsTypeFrom.{u} (WfAt.{u} k) Γ (.sigma σ₀ τ₀) := by
      by_cases hc : (isClassShape σ₀ || isClassShape τ₀) = true
      · exact Or.inr ⟨hr.1, hr.2.2.1, hc⟩
      · have hnc1 : isClassShape σ₀ = false := by cases h1 : isClassShape σ₀ <;> simp_all
        have hnc2 : isClassShape τ₀ = false := by cases h2 : isClassShape τ₀ <;> simp_all
        have hs1 : HasTypeFrom.{u} (WfAt.{u} k) Γ σ₀ .setType :=
          hσ₀.elim id fun h ↦ absurd h.2.2 (by rw [hnc1]; decide)
        have hs2 : HasTypeFrom.{u} (WfAt.{u} k) (.decl σ₀ :: Γ) τ₀ .setType :=
          hτ₀.elim id fun h ↦ absurd h.2.2 (by rw [hnc2]; decide)
        have hgs := goodSet_sigma (ih.setGood ⟨hs1.1, hs1.2.1, hs1.2.2.2⟩).1
          (ih.setGood ⟨hs2.1, hs2.2.1, hs2.2.2.2⟩).1 hnc1 hnc2
        have hstWf : WfAt.{u} k (.expr Γ .setType) := by
          cases k with
          | zero => exact False.elim hr.1
          | succ k' => exact wfAt_ctx_of_expr_pred hr.2.1
        exact Or.inl ⟨hr.1, hr.2.2.1, hstWf, fun ρ hρ ↦ by rw [eval_setType]; exact hgs.isSet ρ hρ⟩
    have hpair_ti : ∀ θ' : IsoEnv.{u}, CtxIso Γ θ' →
        TypeIso θ' σ₀ (isoOfTerm θ' (.fst r) σ₀) ∧
        TypeIso (IsoEnv.cons (isoOfTerm θ' (.fst r) σ₀) θ') τ₀ (isoOfTerm θ' (.snd r) τ₀) ∧
        bttMem (evalElem θ'.env₁ (.fst r)) (eval θ'.env₁ σ₀) ∧
        bttMem (evalElem θ'.env₂ (.fst r)) (eval θ'.env₂ σ₀) ∧
        bttMem (evalElem θ'.env₁ (.snd r))
          (eval (Env.cons (evalElem θ'.env₁ (.fst r)) θ'.env₁) τ₀) ∧
        bttMem (evalElem θ'.env₂ (.snd r))
          (eval (Env.cons (evalElem θ'.env₂ (.fst r)) θ'.env₂) τ₀) := by
      intro θ' hθ'
      have htr := ih.elemParam hσ₁ hr θ' hθ'
      have hm1 := hr.2.2.2 _ (ctxIso_sat hθ').1
      have hm2 := hr.2.2.2 _ (ctxIso_sat hθ').2
      rw [eval_sigma, bttMem_semSigma] at hm1 hm2
      obtain ⟨a₁, b₁, ha1, ha1m, hb1m⟩ := hm1
      obtain ⟨a₂, b₂, ha2, ha2m, hb2m⟩ := hm2
      have hf1 : evalElem θ'.env₁ (.fst r) = a₁ := by
        simp only [evalElem_eq_toElem, eval_fst, SemVal.toElem_elem]
        exact (congrArg fstVal ha1).trans (fstVal_valPair a₁ b₁)
      have hs1 : evalElem θ'.env₁ (.snd r) = b₁ := by
        simp only [evalElem_eq_toElem, eval_snd, SemVal.toElem_elem]
        exact (congrArg sndVal ha1).trans (sndVal_valPair a₁ b₁)
      have hf2 : evalElem θ'.env₂ (.fst r) = a₂ := by
        simp only [evalElem_eq_toElem, eval_fst, SemVal.toElem_elem]
        exact (congrArg fstVal ha2).trans (fstVal_valPair a₂ b₂)
      have hs2 : evalElem θ'.env₂ (.snd r) = b₂ := by
        simp only [evalElem_eq_toElem, eval_snd, SemVal.toElem_elem]
        exact (congrArg sndVal ha2).trans (sndVal_valPair a₂ b₂)
      refine ⟨?_, ?_, hf1.symm ▸ ha1m, hf2.symm ▸ ha2m,
        hs1.symm ▸ hf1.symm ▸ hb1m, hs2.symm ▸ hf2.symm ▸ hb2m⟩
      · by_cases hc : (isClassShape σ₀ || isClassShape τ₀) = true
        · have hiso : isoOfTerm θ' r (.sigma σ₀ τ₀) =
              .pair (isoOfTerm θ' (.fst r) σ₀) (isoOfTerm θ' (.snd r) τ₀) := by simp [hc]
          rw [hiso, typeIso_sigma_of_isClassShape hc] at htr
          obtain ⟨t₁, t₂, hp, ht₁, _⟩ := htr
          simp only [IsoTree.pair.injEq] at hp; exact hp.1 ▸ ht₁
        · have hnc1 : isClassShape σ₀ = false := by cases h1 : isClassShape σ₀ <;> simp_all
          have hnc2 : isClassShape τ₀ = false := by cases h2 : isClassShape τ₀ <;> simp_all
          have hnc : isClassShape (.sigma σ₀ τ₀) = false := by simp [hnc1, hnc2]
          rw [isoOfTerm_of_not_isClassShape hnc, typeIso_of_not_isClassShape hnc] at htr
          obtain ⟨_, _, hfx, _, _, htr'⟩ := htr
          simp only [IsoTree.fixed.injEq] at hfx
          rw [← hfx.1, ← hfx.2, evalTransport_sigma θ' rfl, ha1, ha2,
            fstVal_valPair, valPair_inj] at htr'
          rw [isoOfTerm_of_not_isClassShape hnc1, typeIso_of_not_isClassShape hnc1]
          exact ⟨_, _, rfl, hf1.symm ▸ ha1m, hf2.symm ▸ ha2m, by rw [hf1, hf2]; exact htr'.1⟩
      · by_cases hc : (isClassShape σ₀ || isClassShape τ₀) = true
        · have hiso : isoOfTerm θ' r (.sigma σ₀ τ₀) =
              .pair (isoOfTerm θ' (.fst r) σ₀) (isoOfTerm θ' (.snd r) τ₀) := by simp [hc]
          rw [hiso, typeIso_sigma_of_isClassShape hc] at htr
          obtain ⟨t₁, t₂, hp, _, ht₂⟩ := htr
          simp only [IsoTree.pair.injEq] at hp; rw [← hp.1, ← hp.2] at ht₂; exact ht₂
        · have hnc1 : isClassShape σ₀ = false := by cases h1 : isClassShape σ₀ <;> simp_all
          have hnc2 : isClassShape τ₀ = false := by cases h2 : isClassShape τ₀ <;> simp_all
          have hnc : isClassShape (.sigma σ₀ τ₀) = false := by simp [hnc1, hnc2]
          rw [isoOfTerm_of_not_isClassShape hnc, typeIso_of_not_isClassShape hnc] at htr
          obtain ⟨_, _, hfx, _, _, htr'⟩ := htr
          simp only [IsoTree.fixed.injEq] at hfx
          rw [← hfx.1, ← hfx.2, evalTransport_sigma θ' rfl, ha1, ha2,
            fstVal_valPair, sndVal_valPair, valPair_inj] at htr'
          rw [isoOfTerm_of_not_isClassShape hnc1, isoOfTerm_of_not_isClassShape hnc2,
            typeIso_of_not_isClassShape hnc2]
          refine ⟨_, _, rfl, by simpa [IsoEnv.env₁_cons, hf1, hs1] using hb1m,
            by simpa [IsoEnv.env₂_cons, hf2, hs2] using hb2m, ?_⟩
          rw [hf1, hf2, hs1, hs2, htr'.1]; exact htr'.2
    have hSorts_f : ∀ p τ', walkClassType p σ₀ = some τ' → stripSub τ' = .setType →
        GoodSet.{u} Γ (applyProjPath p (.fst r)) ∧ SetShape.{u} Γ (applyProjPath p (.fst r)) :=
      fun p τ' hw' hst' ↦ paramAt_proj_setGood ih r (false :: p) hΓ
        (wfAt_mono (Nat.le_succ k) _ hr.2.1) fun ρ hρ ↦ by
          have hm := hr.2.2.2 ρ hρ
          rw [eval_sigma, bttMem_semSigma] at hm
          obtain ⟨a, b, hab, ha, _⟩ := hm
          have hres := bttMem_followPath_of_walkClassType p σ₀ τ' ρ a hw' hst' ha
          simpa only [followPath_cons_false, hab, fstVal_valPair] using hres
    let Lf : ∀ ρ₀, Sat Γ ρ₀ → LiftedCtx.{u} Γ (.decl σ₀ :: Γ) ρ₀ 0 1 := fun ρ₀ _ ↦
      (LiftedCtx.id Γ ρ₀).consTerm (τ := σ₀) (u := .fst r)
        (fun θ' hθ' _ ↦ by rw [liftedCtx_id_lift]; exact (hpair_ti θ' hθ').1)
        (fun θ' hθ' he1' ↦ he1' ▸ (isoOfTerm_vals_gen (hpair_ti θ' hθ').2.2.1
          (hpair_ti θ' hθ').2.2.2.1).1)
        (fun θ' hθ' _ ↦ (isoOfTerm_vals_gen (hpair_ti θ' hθ').2.2.1
          (hpair_ti θ' hθ').2.2.2.1).2)
        (fun θ' hθ' _ hid ↦ (isoOfTerm_isIdTree_and_typeIso hgσ₀ hθ' hid
          (hpair_ti θ' hθ').2.2.1 (fun p τ' hw' hst' ↦ (hSorts_f p τ' hw' hst').1)).1)
        hSorts_f
    simpa [liftedCtx_id_lift] using
      (typeIso_coherence hP hSat σ Lf (fun ρ₀ _ ↦ LiftedCtx.id Γ ρ₀) hP₀ hgτ₀ hgσ
      (fun _ _ θ' hθ' _ ↦ by
        have h := hpair_ti θ' hθ'
        have hv := isoOfTerm_vals_gen (θ := θ') (e := .fst r) (σ := σ₀) h.2.2.1 h.2.2.2.1
        simp only [Lf, liftedCtx_consTerm_lift, liftedCtx_id_lift]
        exact ⟨h.2.1, by simpa [IsoEnv.env₁_cons, hv.1] using h.2.2.2.2.1,
          by simpa [IsoEnv.env₂_cons, hv.2] using h.2.2.2.2.2⟩)
      (fun _ _ θ' hθ' _ ↦ by
        simp only [liftedCtx_id_lift]
        exact ⟨he.2.2.2 _ (ctxIso_sat hθ').1, he.2.2.2 _ (ctxIso_sat hθ').2⟩)
      hSorts θ.env₁ (ctxIso_sat hθ).1 θ hθ rfl).2
  | lam s body =>
    obtain ⟨u, hs, hu, hb⟩ := he.2.1
    have hns := isClassShape_false_of_bttMem_setType (hs.2.2.2 θ.env₁ (ctxIso_sat hθ).1)
    obtain ⟨gs, ss⟩ := ih.setGood ⟨hs.1, hs.2.1, hs.2.2.2⟩
    obtain ⟨gu, su⟩ := ih.setGood ⟨hu.1, hu.2.1, hu.2.2.2⟩
    have hpi_g := goodSet_pi gs gu hns hP.symm
    have hpi_s : SetShape.{u} Γ (.pi s u) :=
      .pi rfl hns gs gu ss su
        (show exprSize s < exprSize (.pi s u) by simp)
        (show exprSize u < exprSize (.pi s u) by simp)
    have hlam_mem : ∀ ρ : Env.{u}, Sat Γ ρ → bttMem (evalElem ρ (.lam s body)) (eval ρ (.pi s u)) :=
      fun ρ hρ ↦ by
        rw [eval_pi, bttMem_valSet]; simp only [evalElem_eq_toElem, eval_lam, SemVal.toElem_elem]
        refine mkFunVal_mem_semPiSet.mpr fun a ha ↦ ?_
        have ham := (bttMem_iff_mem_unSetVal (gs.isSet ρ hρ) a).mpr ha
        exact (bttMem_iff_mem_unSetVal (gu.isSet _ (sat_cons_decl.mpr ⟨hρ, ham⟩)) _).mp
          (hb.2.2.2 (Env.cons a ρ) (sat_cons_decl.mpr ⟨hρ, ham⟩))
    have hlam_tr : ∀ θ' : IsoEnv.{u}, CtxIso Γ θ' →
        evalElem θ'.env₂ (.lam s body) =
          evalTransport θ' (.pi s u) (evalElem θ'.env₁ (.lam s body)) := by
      intro θ' hθ'
      rw [evalTransport_pi θ' rfl]
      simp only [evalElem_eq_toElem, eval_lam, SemVal.toElem_elem]
      apply mkFunVal_congr; intro z' hz'
      have hθ's := hP.symm θ' hθ'
      have hz'm := (bttMem_iff_mem_unSetVal (gs.isSet _ (ctxIso_sat hθ').2) z').mpr hz'
      have ham : bttMem (evalTransport θ'.symm s z') (eval θ'.env₁ s) := by
        have := gs.mapMem _ hθ's z' (by simpa using hz'm); simpa using this
      have ha := (bttMem_iff_mem_unSetVal (gs.isSet _ (ctxIso_sat hθ').1) _).mp ham
      set a := evalTransport θ'.symm s z'
      have htr_z' : evalTransport θ' s a = z' := gs.symmRight θ' hθ' hθ's z' hz'm
      have hinv : invOnSet (unSetVal (evalElem θ'.env₁ s)) (evalTransport θ' s) z' = a := by
        rw [← htr_z']
        refine invOnSet_apply ha fun x hx y hy hxy ↦ ?_
        have hxm := (bttMem_iff_mem_unSetVal (gs.isSet _ (ctxIso_sat hθ').1) x).mpr hx
        have hym := (bttMem_iff_mem_unSetVal (gs.isSet _ (ctxIso_sat hθ').1) y).mpr hy
        rw [← gs.symmLeft θ' hθ' hθ's x hxm, ← gs.symmLeft θ' hθ' hθ's y hym, hxy]
      rw [evalElem_eq_toElem] at hinv ha
      rw [hinv, appVal_mkFunVal ha]
      have hθ'ext : CtxIso (.decl s :: Γ) (IsoEnv.cons (.fixed a z') θ') := by
        have hc := ctxIso_cons hθ' ((typeIso_of_not_isClassShape hns).mpr
          ⟨a, evalTransport θ' s a, rfl, ham, gs.mapMem _ hθ' a ham, rfl⟩)
        rwa [htr_z'] at hc
      have hnu : isClassShape u = false :=
        isClassShape_false_of_bttMem_setType (hu.2.2.2 _ (ctxIso_sat hθ'ext).1)
      have htb := ih.elemParam (Or.inl hu) hb (IsoEnv.cons (.fixed a z') θ') hθ'ext
      rw [isoOfTerm_of_not_isClassShape hnu, typeIso_of_not_isClassShape hnu] at htb
      obtain ⟨_, _, hfx, _, _, htrb⟩ := htb
      simp only [IsoTree.fixed.injEq] at hfx
      rw [← hfx.1, ← hfx.2] at htrb
      simpa [evalElem_eq_toElem, IsoEnv.env₁_cons, IsoEnv.env₂_cons] using htrb
    simpa [liftedCtx_id_lift] using (typeIso_coherence hP hSat σ
      (fun ρ₀ _ ↦ LiftedCtx.id Γ ρ₀) (fun ρ₀ _ ↦ LiftedCtx.id Γ ρ₀) hP
      ((goodType_of_not_isClassShape rfl).mpr ⟨hpi_g, hpi_s⟩) hgσ
      (fun _ _ θ' hθ' _ ↦ by
        simp only [liftedCtx_id_lift]
        exact ⟨(typeIso_of_not_isClassShape rfl).mpr
            ⟨_, _, rfl, hlam_mem _ (ctxIso_sat hθ').1,
              hlam_mem _ (ctxIso_sat hθ').2, hlam_tr θ' hθ'⟩,
          hlam_mem _ (ctxIso_sat hθ').1, hlam_mem _ (ctxIso_sat hθ').2⟩)
      (fun _ _ θ' hθ' _ ↦ by
        simp only [liftedCtx_id_lift]
        exact ⟨he.2.2.2 _ (ctxIso_sat hθ').1, he.2.2.2 _ (ctxIso_sat hθ').2⟩)
      hSorts θ.env₁ (ctxIso_sat hθ).1 θ hθ rfl).2
  | app f a =>
    obtain ⟨s, u, hs, hu, hf, ha⟩ := he.2.1
    have hns := isClassShape_false_of_bttMem_setType (hs.2.2.2 θ.env₁ (ctxIso_sat hθ).1)
    obtain ⟨gs, ss⟩ := ih.setGood ⟨hs.1, hs.2.1, hs.2.2.2⟩
    obtain ⟨gu, su⟩ := ih.setGood ⟨hu.1, hu.2.1, hu.2.2.2⟩
    have hP₀ : CtxParam.{u} (.decl s :: Γ) := ctxParam_decl_set hP gs hns
    have hpi_isType : IsTypeFrom.{u} (WfAt.{u} k) Γ (.pi s u) := by
      have hstWf : WfAt.{u} k (.expr Γ .setType) := by
        cases k with
        | zero => exact False.elim hf.1
        | succ k' => exact wfAt_ctx_of_expr_pred hf.2.1
      have hgp := goodSet_pi gs gu hns hP.symm
      exact Or.inl ⟨hf.1, hf.2.2.1, hstWf, fun ρ hρ ↦ by rw [eval_setType]; exact hgp.isSet ρ hρ⟩
    have hnu : isClassShape u = false :=
      isClassShape_false_of_bttMem_setType
        (hu.2.2.2 _ (sat_cons_decl.mpr ⟨(ctxIso_sat hθ).1, ha.2.2.2 _ (ctxIso_sat hθ).1⟩))
    let La : ∀ ρ₀, Sat Γ ρ₀ → LiftedCtx.{u} Γ (.decl s :: Γ) ρ₀ 0 1 := fun ρ₀ _ ↦
      (LiftedCtx.id Γ ρ₀).consTerm (τ := s) (u := a)
        (fun θ' hθ' _ ↦ by rw [liftedCtx_id_lift]; exact ih.elemParam (Or.inl hs) ha θ' hθ')
        (fun θ' _ he1' ↦ by rw [isoOfTerm_of_not_isClassShape hns, he1']; rfl)
        (fun θ' _ _ ↦ by rw [isoOfTerm_of_not_isClassShape hns]; rfl)
        (fun θ' hθ' _ hid ↦ (isoOfTerm_isIdTree_and_typeIso
          ((goodType_of_not_isClassShape hns).mpr ⟨gs, ss⟩) hθ' hid
          (ha.2.2.2 _ (ctxIso_sat hθ').1) (fun p τ' hw' hst' ↦ by
            have := walkClassType_not_isClassShape hns hw' hst'; exact False.elim this)).1)
        (fun p τ' hw' hst' ↦ False.elim (walkClassType_not_isClassShape hns hw' hst'))
    have happ_ti : ∀ ρ₀ (hρ₀ : Sat Γ ρ₀) (θ' : IsoEnv.{u}), CtxIso Γ θ' → θ'.env₁ = ρ₀ →
        TypeIso ((La ρ₀ hρ₀).lift θ') u (isoOfTerm θ' (.app f a) u) ∧
        bttMem (evalElem θ'.env₁ (.app f a)) (eval ((La ρ₀ hρ₀).lift θ').env₁ u) ∧
        bttMem (evalElem θ'.env₂ (.app f a)) (eval ((La ρ₀ hρ₀).lift θ').env₂ u) := by
      intro ρ₀ hρ₀ θ' hθ' _
      have htf := ih.elemParam hpi_isType hf θ' hθ'
      have hta := ih.elemParam (Or.inl hs) ha θ' hθ'
      rw [isoOfTerm_of_not_isClassShape rfl, typeIso_of_not_isClassShape rfl] at htf
      rw [isoOfTerm_of_not_isClassShape hns, typeIso_of_not_isClassShape hns] at hta
      obtain ⟨_, _, hffx, hf1m, hf2m, htrf⟩ := htf
      obtain ⟨_, _, hafx, ha1m, ha2m, htra⟩ := hta
      simp only [IsoTree.fixed.injEq] at hffx hafx
      rw [← hffx.1] at htrf hf1m; rw [← hffx.2] at htrf hf2m
      rw [← hafx.1] at htra ha1m; rw [← hafx.2] at htra ha2m
      have ha1u := (bttMem_iff_mem_unSetVal (gs.isSet _ (ctxIso_sat hθ').1) _).mp ha1m
      have ha2u := (bttMem_iff_mem_unSetVal (gs.isSet _ (ctxIso_sat hθ').2) _).mp ha2m
      rw [evalElem_eq_toElem] at ha1u ha2u
      rw [eval_pi, bttMem_valSet] at hf1m hf2m
      have hm1 := (bttMem_iff_mem_unSetVal
        (gu.isSet _ (sat_cons_decl.mpr ⟨(ctxIso_sat hθ').1, ha1m⟩)) _).mpr
        (by simpa only [evalElem_eq_toElem] using appVal_mem_of_mem_semPiSet hf1m ha1u)
      have hm2 := (bttMem_iff_mem_unSetVal
        (gu.isSet _ (sat_cons_decl.mpr ⟨(ctxIso_sat hθ').2, ha2m⟩)) _).mpr
        (by simpa only [evalElem_eq_toElem] using appVal_mem_of_mem_semPiSet hf2m ha2u)
      have hLift : (La ρ₀ hρ₀).lift θ' =
          IsoEnv.cons (.fixed (evalElem θ'.env₁ a) (evalElem θ'.env₂ a)) θ' := by
        simp [La, liftedCtx_consTerm_lift, liftedCtx_id_lift, isoOfTerm_of_not_isClassShape hns]
      rw [hLift]
      refine ⟨?_, by simpa [evalElem_eq_toElem] using hm1, by simpa [evalElem_eq_toElem] using hm2⟩
      rw [isoOfTerm_of_not_isClassShape hnu, typeIso_of_not_isClassShape hnu]
      refine ⟨_, _, rfl, by simpa [evalElem_eq_toElem] using hm1,
        by simpa [evalElem_eq_toElem] using hm2, ?_⟩
      have hθ's := hP.symm θ' hθ'
      have hinv : invOnSet (unSetVal (eval θ'.env₁ s).toElem) (evalTransport θ' s)
          (evalElem θ'.env₂ a) = evalElem θ'.env₁ a := by
        rw [htra]
        refine invOnSet_apply ha1u fun x hx y hy hxy ↦ ?_
        have hxm := (bttMem_iff_mem_unSetVal (gs.isSet _ (ctxIso_sat hθ').1) x).mpr
          (by simpa only [evalElem_eq_toElem] using hx)
        have hym := (bttMem_iff_mem_unSetVal (gs.isSet _ (ctxIso_sat hθ').1) y).mpr
          (by simpa only [evalElem_eq_toElem] using hy)
        rw [← gs.symmLeft θ' hθ' hθ's x hxm, ← gs.symmLeft θ' hθ' hθ's y hym, hxy]
      simp only [evalElem_eq_toElem, eval_app, SemVal.toElem_elem]
      simp only [evalElem_eq_toElem] at htrf hinv ha2u
      rw [htrf, evalTransport_pi θ' rfl]
      simp only [evalElem_eq_toElem]
      rw [appVal_mkFunVal ha2u, hinv]
    simpa [liftedCtx_id_lift] using
      (typeIso_coherence hP hSat σ La (fun ρ₀ _ ↦ LiftedCtx.id Γ ρ₀) hP₀
      ((goodType_of_not_isClassShape hnu).mpr ⟨gu, su⟩) hgσ happ_ti
      (fun _ _ θ' hθ' _ ↦ by
        simp only [liftedCtx_id_lift]
        exact ⟨he.2.2.2 _ (ctxIso_sat hθ').1, he.2.2.2 _ (ctxIso_sat hθ').2⟩)
      hSorts θ.env₁ (ctxIso_sat hθ).1 θ hθ rfl).2
  | eq a b =>
    obtain ⟨s, hs, ha, hb⟩ := he.2.1
    have hns := isClassShape_false_of_bttMem_setType (hs.2.2.2 θ.env₁ (ctxIso_sat hθ).1)
    obtain ⟨gs, _⟩ := ih.setGood ⟨hs.1, hs.2.1, hs.2.2.2⟩
    refine paramAt_elemParam_bool_helper ih hΓ hσ he
      (fun ρ _ ↦ by
        rw [eval_boolType, bttMem_semBool]; simp only [evalElem_eq_toElem, eval_eq,
          SemVal.toElem_elem]
        exact (mem_semBoolSet _).mp (valProp_mem_semBoolSet _))
      (fun θ' hθ' ↦ ?_) hθ
    have hta := ih.elemParam (Or.inl hs) ha θ' hθ'
    have htb := ih.elemParam (Or.inl hs) hb θ' hθ'
    rw [isoOfTerm_of_not_isClassShape hns, typeIso_of_not_isClassShape hns] at hta htb
    obtain ⟨_, _, hfa, ha1m, _, htra⟩ := hta
    obtain ⟨_, _, hfb, hb1m, _, htrb⟩ := htb
    simp only [IsoTree.fixed.injEq] at hfa hfb
    rw [← hfa.1] at htra ha1m; rw [← hfa.2] at htra
    rw [← hfb.1] at htrb hb1m; rw [← hfb.2] at htrb
    have hθ's := hP.symm θ' hθ'
    simp only [evalElem_eq_toElem, eval_eq, SemVal.toElem_elem]
    simp only [evalElem_eq_toElem] at htra htrb ha1m hb1m
    congr 1; apply propext; constructor
    · intro h; rw [htra, htrb, h]
    · intro h; rw [htra, htrb] at h
      rw [← gs.symmLeft θ' hθ' hθ's _ ha1m, ← gs.symmLeft θ' hθ' hθ's _ hb1m, h]
  | isoEq τ n m =>
    obtain ⟨hτ, hn, hm⟩ := he.2.1
    have hgτ := paramAt_goodType ih (Or.inr hτ)
    have hPτ := ih.classParam hτ
    have hdir : ∀ θ' : IsoEnv.{u}, CtxIso Γ θ' →
        eval θ'.env₁ (.isoEq τ n m) = .elem (valBool true) →
        eval θ'.env₂ (.isoEq τ n m) = .elem (valBool true) := by
      intro θ' hθ' h1
      rw [eval_isoEq_eq_true_iff_exists_typeIso hτ.2.2 (hn.2.2.2 _ (ctxIso_sat hθ').1)
        (hm.2.2.2 _ (ctxIso_sat hθ').1)] at h1
      obtain ⟨t, ht_of, htv1, htv2⟩ := h1
      obtain ⟨θ_id, hθ_id, hid1, hid2, hid⟩ := hP.idIso θ'.env₁ (ctxIso_sat hθ').1
      have hrep_id : ∀ j, IsoEnv.ofEnv θ'.env₁ j = θ_id j ∨
          (IsIdTree (θ_id j) ∧ IsoEnv.ofEnv θ'.env₁ j = .fixed (θ_id j).val₁ (θ_id j).val₁) :=
        fun j ↦ Or.inr ⟨hid j, by
          have h := congrFun hid1 j; simp only [IsoEnv.env₁_at] at h
          simp [IsoEnv.ofEnv_at, IsoEnv.env₁_at, h]⟩
      have ht_id : TypeIso θ_id τ t :=
        (typeIso_eq_of_replace_idTrees hP hgτ hθ_id hrep_id).mp ht_of
      let θ'r := θ'.restrict (numVars Γ)
      let θ_idr := θ_id.restrict (numVars Γ)
      have hθ'r : CtxIso Γ θ'r := paramAt_ctxIso_restrict ih hΓ le_rfl hθ'
      have hθ_idr : CtxIso Γ θ_idr := paramAt_ctxIso_restrict ih hΓ le_rfl hθ_id
      have ht_n := ih.elemParam (Or.inr hτ) hn θ' hθ'
      have ht_m := ih.elemParam (Or.inr hτ) hm θ' hθ'
      have hvn := isoOfTerm_vals_gen (hn.2.2.2 _ (ctxIso_sat hθ').1) (hn.2.2.2 _ (ctxIso_sat hθ').2)
      have hvm := isoOfTerm_vals_gen (hm.2.2.2 _ (ctxIso_sat hθ').1) (hm.2.2.2 _ (ctxIso_sat hθ').2)
      have h1c : CtxIso (.decl τ :: Γ) (IsoEnv.cons (isoOfTerm θ' n τ) θ'r) :=
        ctxIso_cons hθ'r ((typeIso_restrict hP hgτ hθ' le_rfl).mpr ht_n)
      have h1cs := hPτ.symm _ h1c
      have h2c : CtxIso (.decl τ :: Γ) (IsoEnv.cons t θ_idr) :=
        ctxIso_cons hθ_idr ((typeIso_restrict hP hgτ hθ_id le_rfl).mpr ht_id)
      have h3c : CtxIso (.decl τ :: Γ) (IsoEnv.cons (isoOfTerm θ' m τ) θ'r) :=
        ctxIso_cons hθ'r ((typeIso_restrict hP hgτ hθ' le_rfl).mpr ht_m)
      have hmid23 : (IsoEnv.cons t θ_idr).env₂ = (IsoEnv.cons (isoOfTerm θ' m τ) θ'r).env₁ := by
        funext j; cases j with
        | zero => simp [IsoEnv.env₁_at, IsoEnv.env₂_at, hvm.1, htv2]
        | succ j =>
          have h1 : (θ_idr j).val₂ = θ_id.env₂ j :=
            congrFun (isoEnv_env₂_restrict (numVars Γ) θ_id) j
          have h2 : (θ'r j).val₁ = θ'.env₁ j :=
            congrFun (isoEnv_env₁_restrict (numVars Γ) θ') j
          simpa [IsoEnv.env₁_at, IsoEnv.env₂_at, h1, h2] using congrFun hid2 j
      have hsh23 : ∀ j, SameShape (IsoEnv.cons t θ_idr j)
          (IsoEnv.cons (isoOfTerm θ' m τ) θ'r j) := by
        intro j; cases j with
        | zero => exact typeIso_sameShape h2c.2 h3c.2 (congrFun hmid23 0)
        | succ j =>
          exact (sameShape_and_valid_restrict hθ_id hθ' hid2 j).1
      have h23c := hPτ.trans _ _ h2c h3c hmid23 hsh23
      have hmid123 : (IsoEnv.cons (isoOfTerm θ' n τ) θ'r).symm.env₂ =
          ((IsoEnv.cons t θ_idr).trans (IsoEnv.cons (isoOfTerm θ' m τ) θ'r)).env₁ := by
        rw [(isoEnv_env_trans hsh23).1]
        funext j; cases j with
        | zero => simp [IsoEnv.env₁_at, IsoEnv.env₂_at, IsoEnv.symm_at, hvn.1, htv1]
        | succ j =>
          have h1 : (θ'r j).val₁ = θ'.env₁ j :=
            congrFun (isoEnv_env₁_restrict (numVars Γ) θ') j
          have h2 : (θ_idr j).val₁ = θ_id.env₁ j :=
            congrFun (isoEnv_env₁_restrict (numVars Γ) θ_id) j
          simpa [IsoEnv.env₁_at, IsoEnv.env₂_at, IsoEnv.symm_at, isoTree_val₂_symm, h1, h2] using
            (congrFun hid1 j).symm
      have hid_r : ∀ j, IsIdTree (θ_idr j) := fun j ↦ by
        simp only [IsoEnv.restrict_at, θ_idr]; split_ifs
        · exact hid j
        · rw [isIdTree_val_eq (hid j)]; exact .fixed _
      have hsh_sym_id : ∀ {a b : IsoTree.{u}},
          IsIdTree a → SameShape a b → SameShape b.symm (a.trans b) := by
        intro a b ha hsh; induction hsh with
        | fixed => exact .fixed _ _ _ _
        | sort A₁ A₂ A₃ f g =>
          cases ha; exact .sort A₃ A₁ A₃ _ _
        | pair _ _ ih1 ih2 =>
          cases ha with | pair ha1 ha2 => exact .pair (ih1 ha1) (ih2 ha2)
      have hsh123 : ∀ j, SameShape ((IsoEnv.cons (isoOfTerm θ' n τ) θ'r).symm j)
          (((IsoEnv.cons t θ_idr).trans (IsoEnv.cons (isoOfTerm θ' m τ) θ'r)) j) := by
        intro j; cases j with
        | zero => exact typeIso_sameShape h1cs.2 h23c.2 (congrFun hmid123 0)
        | succ j =>
          exact hsh_sym_id (hid_r j) (sameShape_and_valid_restrict hθ_id hθ' hid2 j).1
      have hcomp := hPτ.trans _ _ h1cs h23c hmid123 hsh123
      let θ_tail : IsoEnv.{u} := fun j ↦
        ((IsoEnv.cons (isoOfTerm θ' n τ) θ'r).symm.trans
          ((IsoEnv.cons t θ_idr).trans (IsoEnv.cons (isoOfTerm θ' m τ) θ'r))) (j + 1)
      have hid_comp : ∀ {a b : IsoTree.{u}},
          ValidIsoTree b → IsIdTree a → SameShape a b → IsIdTree (b.symm.trans (a.trans b)) := by
        intro a b hb ha hsh; induction hsh with
        | fixed v₁ v₂ w₁ w₂ =>
          change IsIdTree (.fixed w₂ w₂); exact .fixed w₂
        | sort A₁ A₂ A₃ f g =>
          cases ha; cases hb with
          | sort hg =>
            change IsIdTree (.sort A₃ A₃ (compBij A₃ (invBij A₁ A₃ g) (compBij A₁ (idBij A₁) g)))
            have hcmp : compBij A₃ (invBij A₁ A₃ g) (compBij A₁ (idBij A₁) g) = idBij A₃ := by
              apply ext_semPiSet
                (mem_semBijSet.mp (compBij_mem_semBijSet (invBij_mem_semBijSet hg)
                  (compBij_mem_semBijSet (idBij_mem_semBijSet A₁) hg))).1
                (mem_semBijSet.mp (idBij_mem_semBijSet A₃)).1
              intro y hy
              rw [appVal_compBij hy]
              have hx : appVal (invBij A₁ A₃ g) y ∈ A₁ :=
                appVal_mem_of_mem_semPiSet (mem_semBijSet.mp (invBij_mem_semBijSet hg)).1 hy
              rw [appVal_compBij hx, appVal_idBij hx, appVal_apply_invBij hg hy, appVal_idBij hy]
            rw [hcmp]; exact .sort A₃
        | pair _ _ ih1 ih2 =>
          cases hb with
          | pair hb1 hb2 =>
            cases ha with | pair ha1 ha2 => exact .pair (ih1 hb1 ha1) (ih2 hb2 ha2)
      have htail_id : ∀ j, IsIdTree (θ_tail j) := fun j ↦
        hid_comp (sameShape_and_valid_restrict hθ' (hP.symm _ hθ') (by rw [isoEnv_env₁_symm]) j).2
          (hid_r j) (sameShape_and_valid_restrict hθ_id hθ' hid2 j).1
      have htail_e1 : θ_tail.env₁ = θ'.env₂ := by
        funext j
        have h := congrFun (isoEnv_env_trans hsh123).1 (j + 1)
        simp only [θ_tail, IsoEnv.env₁_at] at h ⊢
        rw [h]
        have h2 : (θ'r j).val₂ = θ'.env₂ j := congrFun (isoEnv_env₂_restrict (numVars Γ) θ') j
        simpa [IsoEnv.symm_at, isoTree_val₁_symm] using h2
      have hrep_t : ∀ j, IsoEnv.ofEnv θ'.env₂ j = θ_tail j ∨
          (IsIdTree (θ_tail j) ∧ IsoEnv.ofEnv θ'.env₂ j = .fixed (θ_tail j).val₁ (θ_tail j).val₁) :=
        fun j ↦ Or.inr ⟨htail_id j, by
          have h := congrFun htail_e1 j; simp only [IsoEnv.env₁_at] at h
          simp [IsoEnv.ofEnv_at, ← h]⟩
      have ht_res := (typeIso_eq_of_replace_idTrees hP hgτ hcomp.1 hrep_t).mpr hcomp.2
      rw [eval_isoEq_eq_true_iff_exists_typeIso hτ.2.2 (hn.2.2.2 _ (ctxIso_sat hθ').2)
        (hm.2.2.2 _ (ctxIso_sat hθ').2)]
      refine ⟨_, ht_res, ?_, ?_⟩
      · have h := congrFun (isoEnv_env_trans hsh123).1 0
        simp [IsoEnv.env₁_at, IsoEnv.symm_at, isoTree_val₁_symm] at h
        simpa [IsoEnv.trans_at, IsoEnv.symm_at, hvn.2] using h
      · have h := congrFun (isoEnv_env_trans hsh123).2 0
        have h' := congrFun (isoEnv_env_trans hsh23).2 0
        simp [IsoEnv.env₂_at] at h h'
        simpa [IsoEnv.trans_at, hvm.2] using h.trans h'
    refine paramAt_elemParam_bool_helper ih hΓ hσ he
      (fun ρ _ ↦ by
        rw [eval_boolType, bttMem_semBool]; simp only [evalElem_eq_toElem, eval_isoEq,
          SemVal.toElem_elem]
        exact (mem_semBoolSet _).mp (valProp_mem_semBoolSet _))
      (fun θ' hθ' ↦ ?_) hθ
    have hiff : eval θ'.env₁ (.isoEq τ n m) = .elem (valBool true) ↔
        eval θ'.env₂ (.isoEq τ n m) = .elem (valBool true) :=
      ⟨hdir θ' hθ', fun h2 ↦ by
        have := hdir θ'.symm (hP.symm θ' hθ') (by simpa using h2); simpa using this⟩
    simp only [evalElem_eq_toElem, eval_isoEq, SemVal.toElem_elem]
    have hp : (eval θ'.env₁ (.isoEq τ n m) = .elem (valBool true)) =
        (eval θ'.env₂ (.isoEq τ n m) = .elem (valBool true)) := propext hiff
    rw [eval_isoEq, eval_isoEq, SemVal.elem.injEq, SemVal.elem.injEq,
      valProp_eq_true, valProp_eq_true] at hp
    exact congrArg valProp hp
  | forallE τ φ =>
    obtain ⟨hτ, hφ⟩ := he.2.1
    have hgτ := paramAt_goodType ih hτ
    refine paramAt_elemParam_bool_helper ih hΓ hσ he
      (fun ρ _ ↦ by
        rw [eval_boolType, bttMem_semBool]; simp only [evalElem_eq_toElem, eval_forallE,
          SemVal.toElem_elem]
        exact (mem_semBoolSet _).mp (valProp_mem_semBoolSet _))
      (fun θ' hθ' ↦ ?_) hθ
    simp only [evalElem_eq_toElem, eval_forallE, SemVal.toElem_elem]
    congr 1; apply propext; constructor
    · intro h a₂ ha₂
      obtain ⟨t, ht, htv1⟩ := exists_typeIso_left hgτ (hP.symm θ' hθ') (by simpa using ha₂)
      have hts := (paramAt_ctx_step ih (Γ := .decl τ :: Γ) hτ).symm _
        (ctxIso_cons (hP.symm θ' hθ') ht)
      have hpe := paramAt_bool_eq ih hφ hts
      have ha1 : bttMem t.val₂ (eval θ'.env₁ τ) := by simpa using (typeIso_val_mem ht).2
      have hv := h t.val₂ ha1
      rw [isoEnv_env₁_symm, isoEnv_env₂_symm, IsoEnv.env₂_cons, IsoEnv.env₁_cons,
        isoEnv_env₂_symm, isoEnv_env₁_symm, htv1] at hpe
      exact hpe.symm.trans hv
    · intro h a₁ ha₁
      obtain ⟨t, ht, htv1⟩ := exists_typeIso_left hgτ hθ' ha₁
      have hpe := paramAt_bool_eq ih hφ (ctxIso_cons hθ' ht)
      have hv := h t.val₂ (typeIso_val_mem ht).2
      rw [IsoEnv.env₁_cons, IsoEnv.env₂_cons, htv1] at hpe
      exact hpe.trans hv
  | existsE τ φ =>
    obtain ⟨hτ, hφ⟩ := he.2.1
    have hgτ := paramAt_goodType ih hτ
    refine paramAt_elemParam_bool_helper ih hΓ hσ he
      (fun ρ _ ↦ by
        rw [eval_boolType, bttMem_semBool]; simp only [evalElem_eq_toElem, eval_existsE,
          SemVal.toElem_elem]
        exact (mem_semBoolSet _).mp (valProp_mem_semBoolSet _))
      (fun θ' hθ' ↦ ?_) hθ
    simp only [evalElem_eq_toElem, eval_existsE, SemVal.toElem_elem]
    congr 1; apply propext; constructor
    · rintro ⟨a₁, ha₁, hφ₁⟩
      obtain ⟨t, ht, htv1⟩ := exists_typeIso_left hgτ hθ' ha₁
      have hpe := paramAt_bool_eq ih hφ (ctxIso_cons hθ' ht)
      rw [IsoEnv.env₁_cons, IsoEnv.env₂_cons, htv1] at hpe
      exact ⟨t.val₂, (typeIso_val_mem ht).2, hpe.symm.trans hφ₁⟩
    · rintro ⟨a₂, ha₂, hφ₂⟩
      obtain ⟨t, ht, htv1⟩ := exists_typeIso_left hgτ (hP.symm θ' hθ') (by simpa using ha₂)
      have hts := (paramAt_ctx_step ih (Γ := .decl τ :: Γ) hτ).symm _
        (ctxIso_cons (hP.symm θ' hθ') ht)
      have hpe := paramAt_bool_eq ih hφ hts
      rw [isoEnv_env₁_symm, isoEnv_env₂_symm, IsoEnv.env₂_cons, IsoEnv.env₁_cons,
        isoEnv_env₂_symm, isoEnv_env₁_symm, htv1] at hpe
      exact ⟨t.val₂, by simpa using (typeIso_val_mem ht).2, hpe.trans hφ₂⟩
  | notE φ =>
    refine paramAt_elemParam_bool_helper ih hΓ hσ he
      (fun ρ _ ↦ by
        rw [eval_boolType, bttMem_semBool]; simp only [evalElem_eq_toElem, eval_notE,
          SemVal.toElem_elem]
        exact (mem_semBoolSet _).mp (valProp_mem_semBoolSet _))
      (fun θ' hθ' ↦ by simp [evalElem_eq_toElem, eval_notE, paramAt_bool_eq ih he.2.1 hθ']) hθ
  | orE φ ψ =>
    refine paramAt_elemParam_bool_helper ih hΓ hσ he
      (fun ρ _ ↦ by
        rw [eval_boolType, bttMem_semBool]; simp only [evalElem_eq_toElem, eval_orE,
          SemVal.toElem_elem]
        exact (mem_semBoolSet _).mp (valProp_mem_semBoolSet _))
      (fun θ' hθ' ↦ by
        simp [evalElem_eq_toElem, eval_orE, paramAt_bool_eq ih he.2.1.1 hθ',
          paramAt_bool_eq ih he.2.1.2 hθ']) hθ
  | andE φ ψ =>
    refine paramAt_elemParam_bool_helper ih hΓ hσ he
      (fun ρ _ ↦ by
        rw [eval_boolType, bttMem_semBool]; simp only [evalElem_eq_toElem, eval_andE,
          SemVal.toElem_elem]
        exact (mem_semBoolSet _).mp (valProp_mem_semBoolSet _))
      (fun θ' hθ' ↦ by
        simp [evalElem_eq_toElem, eval_andE, paramAt_bool_eq ih he.2.1.1 hθ',
          paramAt_bool_eq ih he.2.1.2 hθ']) hθ
  | impE φ ψ =>
    refine paramAt_elemParam_bool_helper ih hΓ hσ he
      (fun ρ _ ↦ by
        rw [eval_boolType, bttMem_semBool]; simp only [evalElem_eq_toElem, eval_impE,
          SemVal.toElem_elem]
        exact (mem_semBoolSet _).mp (valProp_mem_semBoolSet _))
      (fun θ' hθ' ↦ by
        simp [evalElem_eq_toElem, eval_impE, paramAt_bool_eq ih he.2.1.1 hθ',
          paramAt_bool_eq ih he.2.1.2 hθ']) hθ
  | iffE φ ψ =>
    refine paramAt_elemParam_bool_helper ih hΓ hσ he
      (fun ρ _ ↦ by
        rw [eval_boolType, bttMem_semBool]; simp only [evalElem_eq_toElem, eval_iffE,
          SemVal.toElem_elem]
        exact (mem_semBoolSet _).mp (valProp_mem_semBoolSet _))
      (fun θ' hθ' ↦ by
        simp [evalElem_eq_toElem, eval_iffE, paramAt_bool_eq ih he.2.1.1 hθ',
          paramAt_bool_eq ih he.2.1.2 hθ']) hθ
  | theE s φ =>
    obtain ⟨hs, hφ, huniq⟩ := he.2.1
    have hns := isClassShape_false_of_bttMem_setType (hs.2.2.2 θ.env₁ (ctxIso_sat hθ).1)
    obtain ⟨gs, ss⟩ := ih.setGood ⟨hs.1, hs.2.1, hs.2.2.2⟩
    have hthe_spec : ∀ ρ : Env.{u}, Sat Γ ρ →
        bttMem (evalElem ρ (.theE s φ)) (eval ρ s) ∧
        eval (Env.cons (evalElem ρ (.theE s φ)) ρ) φ = .elem (valBool true) := fun ρ hρ ↦ by
      obtain ⟨a, ha, _⟩ := huniq ρ hρ
      simpa [evalElem_eq_toElem, eval_theE] using theVal_spec (P := fun x ↦ bttMem x (eval ρ s) ∧
        eval (Env.cons x ρ) φ = .elem (valBool true)) ⟨a, ha⟩
    have hthe_tr : ∀ θ' : IsoEnv.{u}, CtxIso Γ θ' →
        evalElem θ'.env₂ (.theE s φ) = evalTransport θ' s (evalElem θ'.env₁ (.theE s φ)) := by
      intro θ' hθ'
      obtain ⟨ha1, hφ1⟩ := hthe_spec _ (ctxIso_sat hθ').1
      let a₁ := evalElem θ'.env₁ (.theE s φ)
      let a₂ := evalTransport θ' s a₁
      have ha2 : bttMem a₂ (eval θ'.env₂ s) := gs.mapMem θ' hθ' a₁ ha1
      have hθ'ext : CtxIso (.decl s :: Γ) (IsoEnv.cons (.fixed a₁ a₂) θ') :=
        ctxIso_cons hθ' ((typeIso_of_not_isClassShape hns).mpr ⟨a₁, a₂, rfl, ha1, ha2, rfl⟩)
      have hφ2 : eval (Env.cons a₂ θ'.env₂) φ = .elem (valBool true) := by
        have hpe := paramAt_bool_eq ih hφ hθ'ext
        rw [IsoEnv.env₁_cons, IsoEnv.env₂_cons] at hpe
        exact hpe.symm.trans hφ1
      obtain ⟨b, _, hbuniq⟩ := huniq _ (ctxIso_sat hθ').2
      obtain ⟨h2m, h2φ⟩ := hthe_spec _ (ctxIso_sat hθ').2
      exact (hbuniq _ ⟨h2m, h2φ⟩).trans (hbuniq a₂ ⟨ha2, hφ2⟩).symm
    simpa [liftedCtx_id_lift] using (typeIso_coherence hP hSat σ
      (fun ρ₀ _ ↦ LiftedCtx.id Γ ρ₀) (fun ρ₀ _ ↦ LiftedCtx.id Γ ρ₀) hP
      ((goodType_of_not_isClassShape hns).mpr ⟨gs, ss⟩) hgσ
      (fun _ _ θ' hθ' _ ↦ by
        simp only [liftedCtx_id_lift, isoOfTerm_of_not_isClassShape hns]
        exact ⟨(typeIso_of_not_isClassShape hns).mpr
            ⟨_, _, rfl, (hthe_spec _ (ctxIso_sat hθ').1).1, (hthe_spec _ (ctxIso_sat hθ').2).1,
              hthe_tr θ' hθ'⟩,
          (hthe_spec _ (ctxIso_sat hθ').1).1, (hthe_spec _ (ctxIso_sat hθ').2).1⟩)
      (fun _ _ θ' hθ' _ ↦ by
        simp only [liftedCtx_id_lift]
        exact ⟨he.2.2.2 _ (ctxIso_sat hθ').1, he.2.2.2 _ (ctxIso_sat hθ').2⟩)
      hSorts θ.env₁ (ctxIso_sat hθ).1 θ hθ rfl).2

private lemma paramAt_substEval_step {k : ℕ} (ih : ParamAt.{u} k) :
    ∀ {Γ₀ Γ_ext : Ctx} {σ u e : Expr} {d : ℕ} {ρ₀ ρ' : Env.{u}},
    WfAt.{u} (k + 1) (.expr Γ_ext e) →
    Sat Γ₀ ρ₀ → Sat Γ_ext (Env.insertAt d (evalElem ρ₀ u) ρ') →
    (∀ j, ρ' (d + j) = ρ₀ j) →
    isClassShape u = false →
    (∀ p τ₀, walkClassType p σ = some τ₀ → stripSub τ₀ = .setType →
      GoodSet.{u} Γ₀ (applyProjPath p u)) →
    (∀ p, IsSortPath Γ_ext d p →
      ∃ τ₀, walkClassType p σ = some τ₀ ∧ stripSub τ₀ = .setType) →
    eval ρ' (psubst (substAt d u) e) = eval (Env.insertAt d (evalElem ρ₀ u) ρ') e := by
  intro Γ₀ Γ_ext σ u e d ρ₀ ρ' he hρ₀ hSat hTail hnc_u hSortU hSortD
  have hTail_cons : ∀ a j, Env.cons a ρ' (d + 1 + j) = ρ₀ j := fun a j ↦ by
    have : d + 1 + j = (d + j) + 1 := by omega
    rw [this, Env.cons_succ]; exact hTail j
  have hSort_cons : ∀ τ p, IsSortPath (.decl τ :: Γ_ext) (d + 1) p →
      ∃ τ₀, walkClassType p σ = some τ₀ ∧ stripSub τ₀ = .setType :=
    fun _ p hp ↦ hSortD p (isSortPath_of_decl_succ hp)
  cases e with
  | var i =>
    change eval ρ' (substAt d u i) = eval (Env.insertAt d (evalElem ρ₀ u) ρ') (.var i)
    rw [substAt_at, eval_var, Env.insertAt_at]
    by_cases h1 : i < d
    · simp [h1, eval_var]
    · by_cases h2 : i = d
      · subst h2; simp only [lt_irrefl, ↓reduceIte]
        rw [eval_shift_add_eq i ρ' ρ₀ u hTail, eval_eq_elem_of_not_isClassShape hnc_u]
      · simp [h1, h2, eval_var]
  | setType | boolType | boolLit _ => simp
  | sigma τ γ =>
    have hτw : WfAt.{u} k (.expr Γ_ext τ) := by rcases he.1 with h | h <;> exact h.2.1
    have hγw : WfAt.{u} k (.expr (.decl τ :: Γ_ext) γ) := by rcases he.2 with h | h <;> exact h.2.1
    have hτ := ih.substEval hτw hρ₀ hSat hTail hnc_u hSortU hSortD
    have hτ_ty : (eval ρ' (psubst (substAt d u) τ)).isCls = true ∨
        ∃ s, eval ρ' (psubst (substAt d u) τ) = .elem (valSet s) := by
      rw [hτ]
      rcases he.1 with hset | hcls
      · have hnc := isClassShape_false_of_bttMem_setType (hset.2.2.2 _ hSat)
        have hmem := hset.2.2.2 _ hSat; rw [eval_setType, bttMem_semSett] at hmem
        obtain ⟨S, hS⟩ := hmem
        exact Or.inr ⟨S, by rw [eval_eq_elem_of_not_isClassShape hnc, hS]⟩
      · exact Or.inl ((eval_isCls_eq_isClassShape τ _).trans hcls.2.2)
    have hγ_eq : ∀ a, bttMem a (eval ρ' (psubst (substAt d u) τ)) →
        eval (Env.cons a ρ') (psubst (substAt (d + 1) u) γ) =
        eval (Env.cons a (Env.insertAt d (evalElem ρ₀ u) ρ')) γ := fun a ha ↦ by
      have hγ := ih.substEval hγw hρ₀
        (by rw [← Env.cons_insertAt]; exact sat_cons_decl.mpr ⟨hSat, hτ ▸ ha⟩)
        (hTail_cons a) hnc_u hSortU (hSort_cons τ)
      rwa [← Env.cons_insertAt] at hγ
    rw [psubst_sigma, liftSub_substAt, eval_sigma, eval_sigma]
    refine semSigma_congr hτ hτ_ty hγ_eq ?_
    by_cases hcg : isClassShape γ = true
    · refine Or.inr ⟨⟨∅, ?_⟩, ⟨∅, ?_⟩⟩
      · rw [eval_isCls_eq_isClassShape, isClassShape_psubst (isClassShape_substAt hnc_u)]; exact hcg
      · rw [eval_isCls_eq_isClassShape]; exact hcg
    · have hng : isClassShape γ = false := Bool.eq_false_iff.mpr hcg
      have hγSet : HasTypeFrom.{u} (WfAt.{u} k) (.decl τ :: Γ_ext) γ .setType :=
        he.2.elim id fun h ↦ absurd h.2.2 hcg
      refine Or.inl ⟨fun x ↦ ⟨?_, ?_⟩, fun x hx ↦ ?_⟩
      · rw [eval_isCls_eq_isClassShape, isClassShape_psubst (isClassShape_substAt hnc_u)]; exact hng
      · rw [eval_isCls_eq_isClassShape]; exact hng
      · rw [hγ_eq x hx]
        have hmem := hγSet.2.2.2 (Env.cons x (Env.insertAt d (evalElem ρ₀ u) ρ'))
          (sat_cons_decl.mpr ⟨hSat, hτ ▸ hx⟩)
        rw [eval_setType, bttMem_semSett] at hmem
        obtain ⟨S, hS⟩ := hmem
        exact ⟨S, by rw [eval_eq_elem_of_not_isClassShape hng, hS]⟩
  | pair a b =>
    obtain ⟨_, _, _, _, ha, hb⟩ := he
    simp [eval_pair, evalElem_eq_toElem,
      ih.substEval ha.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD,
      ih.substEval hb.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD]
  | fst r =>
    obtain ⟨_, _, _, _, hr⟩ := he
    simp [eval_fst, evalElem_eq_toElem, ih.substEval hr.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD]
  | snd r =>
    obtain ⟨_, _, _, _, hr⟩ := he
    simp [eval_snd, evalElem_eq_toElem, ih.substEval hr.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD]
  | pi v w =>
    have hv := ih.substEval he.1.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD
    rw [psubst_pi, liftSub_substAt, eval_pi, eval_pi, evalElem_eq_toElem, evalElem_eq_toElem, hv]
    have hgv := (ih.setGood ⟨he.1.1, he.1.2.1, he.1.2.2.2⟩).1
    congr 2; refine semPiSet_congr rfl fun a ha ↦ ?_
    have ham := (bttMem_iff_mem_unSetVal (hgv.isSet _ hSat) a).mpr
      (by simpa [evalElem_eq_toElem] using ha)
    have hw := ih.substEval he.2.2.1 hρ₀
      (by rw [← Env.cons_insertAt]; exact sat_cons_decl.mpr ⟨hSat, ham⟩)
      (hTail_cons a) hnc_u hSortU (hSort_cons v)
    rw [← Env.cons_insertAt] at hw
    simp [evalElem_eq_toElem, hw]
  | lam s body =>
    obtain ⟨_, hs, _, hb⟩ := he
    have hse := ih.substEval hs.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD
    have hgs := (ih.setGood ⟨hs.1, hs.2.1, hs.2.2.2⟩).1
    rw [psubst_lam, liftSub_substAt, eval_lam, eval_lam, evalElem_eq_toElem, evalElem_eq_toElem,
      hse]
    congr 1; refine mkFunVal_congr fun a ha ↦ ?_
    have ham := (bttMem_iff_mem_unSetVal (hgs.isSet _ hSat) a).mpr
      (by simpa [evalElem_eq_toElem] using ha)
    have hbe := ih.substEval hb.2.1 hρ₀
      (by rw [← Env.cons_insertAt]; exact sat_cons_decl.mpr ⟨hSat, ham⟩)
      (hTail_cons a) hnc_u hSortU (hSort_cons s)
    rw [← Env.cons_insertAt] at hbe
    simp [evalElem_eq_toElem, hbe]
  | app f a =>
    obtain ⟨_, _, _, _, hf, ha⟩ := he
    simp [eval_app, evalElem_eq_toElem,
      ih.substEval hf.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD,
      ih.substEval ha.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD]
  | sub τ φ =>
    have hτw : WfAt.{u} k (.expr Γ_ext τ) := by rcases he.1 with h | h <;> exact h.2.1
    have hτ := ih.substEval hτw hρ₀ hSat hTail hnc_u hSortU hSortD
    rw [psubst_sub, liftSub_substAt, eval_sub, eval_sub]
    refine semSub_congr hτ fun a ha ↦ ?_
    have hφ := ih.substEval he.2.2.1 hρ₀
      (by rw [← Env.cons_insertAt]; exact sat_cons_decl.mpr ⟨hSat, hτ ▸ ha⟩)
      (hTail_cons a) hnc_u hSortU (hSort_cons τ)
    rw [← Env.cons_insertAt] at hφ; rw [hφ]
  | eq a b =>
    obtain ⟨_, _, ha, hb⟩ := he
    simp [eval_eq, evalElem_eq_toElem,
      ih.substEval ha.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD,
      ih.substEval hb.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD]
  | isoEq τ n m =>
    obtain ⟨hτ, hn, hm⟩ := he
    have hτe := ih.substEval hτ.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD
    have hne := ih.substEval hn.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD
    have hme := ih.substEval hm.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD
    have hc' : isClassShape (psubst (substAt d u) τ) = true := by
      rw [isClassShape_psubst (isClassShape_substAt hnc_u)]; exact hτ.2.2
    have hP_ext : CtxParam.{u} Γ_ext := ih.ctx hτ.1
    obtain ⟨θ_id, hIsoD, he1, _, hid⟩ := hP_ext.idIso (Env.insertAt d (evalElem ρ₀ u) ρ') hSat
    have hfx_eq : isoEnvInsertAt d (.fixed (evalElem ρ₀ u) (evalElem ρ₀ u)) (IsoEnv.ofEnv ρ') =
        IsoEnv.ofEnv (Env.insertAt d (evalElem ρ₀ u) ρ') := by
      funext j; simp only [isoEnvInsertAt_at, IsoEnv.ofEnv_at, Env.insertAt_at]; split_ifs <;> rfl
    have hrep : ∀ j, isoEnvInsertAt d (.fixed (evalElem ρ₀ u) (evalElem ρ₀ u)) (IsoEnv.ofEnv ρ') j =
        θ_id j ∨ (IsIdTree (θ_id j) ∧
          isoEnvInsertAt d (.fixed (evalElem ρ₀ u) (evalElem ρ₀ u)) (IsoEnv.ofEnv ρ') j =
            .fixed (θ_id j).val₁ (θ_id j).val₁) := fun j ↦
      Or.inr ⟨hid j, by rw [hfx_eq]; simp [IsoEnv.ofEnv_at, ← congrFun he1 j, IsoEnv.env₁_at]⟩
    have hPclosed : ∀ Γ' s' v w, WfAt.{u} k (.expr Γ' s') →
        (projHead s' = .sigma v w ∨ projHead s' = .pi v w) →
        WfAt.{u} k (.expr Γ' v) ∧ WfAt.{u} k (.expr (.decl v :: Γ') w) :=
      fun _ _ _ _ hw hph ↦ wfAt_projHead_subterms hw hph
    have hPsub : ∀ Γ' τ₁ φ, WfAt.{u} k (.expr Γ' (.sub τ₁ φ)) →
        WfAt.{u} k (.expr Γ' τ₁) ∧ WfAt.{u} k (.expr (.decl τ₁ :: Γ') φ) := by
      intro Γ' τ₁ φ hw; cases k with
      | zero => exact False.elim hw
      | succ k' =>
        have h1 : WfAt.{u} k' (.expr Γ' τ₁) := by rcases hw.1 with h | h <;> exact h.2.1
        exact ⟨wfAt_mono (Nat.le_succ k') _ h1, wfAt_mono (Nat.le_succ k') _ hw.2.2.1⟩
    have hPsigma : ∀ Γ' τ₁ γ, WfAt.{u} k (.expr Γ' (.sigma τ₁ γ)) →
        WfAt.{u} k (.expr Γ' τ₁) ∧ WfAt.{u} k (.expr (.decl τ₁ :: Γ') γ) := by
      intro Γ' τ₁ γ hw; cases k with
      | zero => exact False.elim hw
      | succ k' =>
        have h1 : WfAt.{u} k' (.expr Γ' τ₁) := by rcases hw.1 with h | h <;> exact h.2.1
        have h2 : WfAt.{u} k' (.expr (.decl τ₁ :: Γ') γ) := by
          rcases hw.2 with h | h <;> exact h.2.1
        exact ⟨wfAt_mono (Nat.le_succ k') _ h1, wfAt_mono (Nat.le_succ k') _ h2⟩
    have hti_iff : ∀ t : IsoTree.{u},
        TypeIso (IsoEnv.ofEnv ρ') (psubst (substAt d u) τ) t ↔
        TypeIso (IsoEnv.ofEnv (Env.insertAt d (evalElem ρ₀ u) ρ')) τ t := fun t ↦ by
      rw [← hfx_eq]
      exact typeIso_of_fixed_tail_substAt hPclosed hPsub hPsigma hnc_u hρ₀ hSortU
        (fun Γ' j sub ρ'' hsub hS hSD hT ↦ ih.substEval hsub hρ₀ hS hT hnc_u hSortU hSD)
        (paramAt_goodType ih (Or.inr hτ)) hP_ext hτ.2.1
        (fun j ↦ by simp [IsoEnv.ofEnv_at, hTail j]) hIsoD hrep hSortD
    have hiff : eval ρ' (.isoEq (psubst (substAt d u) τ) (psubst (substAt d u) n)
          (psubst (substAt d u) m)) = .elem (valBool true) ↔
        eval (Env.insertAt d (evalElem ρ₀ u) ρ') (.isoEq τ n m) = .elem (valBool true) := by
      rw [eval_isoEq_eq_true_iff_exists_typeIso hc'
            (by simpa [evalElem_eq_toElem, hτe, hne] using hn.2.2.2 _ hSat)
            (by simpa [evalElem_eq_toElem, hτe, hme] using hm.2.2.2 _ hSat),
          eval_isoEq_eq_true_iff_exists_typeIso hτ.2.2 (hn.2.2.2 _ hSat) (hm.2.2.2 _ hSat)]
      exact exists_congr fun t ↦ by simp [hti_iff t, evalElem_eq_toElem, hne, hme]
    change eval ρ' (.isoEq (psubst (substAt d u) τ) (psubst (substAt d u) n)
      (psubst (substAt d u) m)) = _
    have hp := propext hiff
    rw [eval_isoEq, eval_isoEq, SemVal.elem.injEq, SemVal.elem.injEq,
      valProp_eq_true, valProp_eq_true] at hp
    rw [eval_isoEq, eval_isoEq, hp]
  | forallE τ φ =>
    have hτw : WfAt.{u} k (.expr Γ_ext τ) := by rcases he.1 with h | h <;> exact h.2.1
    have hτ := ih.substEval hτw hρ₀ hSat hTail hnc_u hSortU hSortD
    rw [psubst_forallE, liftSub_substAt, eval_forallE, eval_forallE, hτ]
    congr 2; apply propext
    exact forall_congr' fun a ↦ imp_congr_right fun ha ↦ by
      have hφ := ih.substEval he.2.2.1 hρ₀
        (by rw [← Env.cons_insertAt]; exact sat_cons_decl.mpr ⟨hSat, ha⟩)
        (hTail_cons a) hnc_u hSortU (hSort_cons τ)
      rw [← Env.cons_insertAt] at hφ; rw [hφ]
  | existsE τ φ =>
    have hτw : WfAt.{u} k (.expr Γ_ext τ) := by rcases he.1 with h | h <;> exact h.2.1
    have hτ := ih.substEval hτw hρ₀ hSat hTail hnc_u hSortU hSortD
    rw [psubst_existsE, liftSub_substAt, eval_existsE, eval_existsE, hτ]
    congr 2; apply propext
    exact exists_congr fun a ↦ and_congr_right fun ha ↦ by
      have hφ := ih.substEval he.2.2.1 hρ₀
        (by rw [← Env.cons_insertAt]; exact sat_cons_decl.mpr ⟨hSat, ha⟩)
        (hTail_cons a) hnc_u hSortU (hSort_cons τ)
      rw [← Env.cons_insertAt] at hφ; rw [hφ]
  | notE φ =>
    simp [eval_notE, ih.substEval he.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD]
  | orE φ ψ =>
    simp [eval_orE,
      ih.substEval he.1.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD,
      ih.substEval he.2.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD]
  | andE φ ψ =>
    simp [eval_andE,
      ih.substEval he.1.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD,
      ih.substEval he.2.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD]
  | impE φ ψ =>
    simp [eval_impE,
      ih.substEval he.1.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD,
      ih.substEval he.2.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD]
  | iffE φ ψ =>
    simp [eval_iffE,
      ih.substEval he.1.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD,
      ih.substEval he.2.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD]
  | theE s φ =>
    obtain ⟨hs, hφ, _⟩ := he
    have hse := ih.substEval hs.2.1 hρ₀ hSat hTail hnc_u hSortU hSortD
    rw [psubst_theE, liftSub_substAt, eval_theE, eval_theE, hse]
    congr 1; apply theVal_congr; intro a
    exact and_congr_right fun ha ↦ by
      have hφe := ih.substEval hφ.2.1 hρ₀
        (by rw [← Env.cons_insertAt]; exact sat_cons_decl.mpr ⟨hSat, ha⟩)
        (hTail_cons a) hnc_u hSortU (hSort_cons s)
      rw [← Env.cons_insertAt] at hφe; rw [hφe]

/-- Stage-`k` mutual parametricity and substitution invariant holds for all `k : ℕ`. -/
theorem paramAt : ∀ k : ℕ, ParamAt.{u} k
  | 0 =>
    { ctx := fun h ↦ False.elim h
      classParam := fun h ↦ False.elim h.1
      setGood := fun h ↦ False.elim h.1
      elemParam := fun _ h ↦ False.elim h.1
      substEval := fun h ↦ False.elim h }
  | k + 1 =>
    let ih := paramAt k
    { ctx := paramAt_ctx_step ih
      classParam := paramAt_classParam_step ih
      setGood := fun ⟨hΓ, hs, hmem⟩ ↦
        paramAt_proj_setGood ih _ [] hΓ hs fun ρ hρ ↦ by rw [followPath_nil]; exact hmem ρ hρ
      elemParam := paramAt_elemParam_step ih
      substEval := paramAt_substEval_step ih }

end StageInductionFinish

section FundamentalTheorems

private lemma pack_hasType {Γ : Ctx} {e σ : Expr} (h : HasType.{u} Γ e σ) :
    ∃ k, HasTypeFrom.{u} (WfAt.{u} k) Γ e σ := by
  obtain ⟨⟨k1, h1⟩, ⟨k2, h2⟩, ⟨k3, h3⟩, h4⟩ := h
  exact ⟨max k1 (max k2 k3), wfAt_mono (le_max_left _ _) _ h1,
    wfAt_mono (le_trans (le_max_left _ _) (le_max_right _ _)) _ h2,
    wfAt_mono (le_trans (le_max_right _ _) (le_max_right _ _)) _ h3, h4⟩

private lemma pack_isClass {Γ : Ctx} {σ : Expr} (h : IsClass.{u} Γ σ) :
    ∃ k, IsClassFrom (WfAt.{u} k) Γ σ := by
  obtain ⟨⟨k1, h1⟩, ⟨k2, h2⟩, h3⟩ := h
  exact ⟨max k1 k2, wfAt_mono (le_max_left _ _) _ h1, wfAt_mono (le_max_right _ _) _ h2, h3⟩

private lemma pack_isType {Γ : Ctx} {σ : Expr} (h : IsType.{u} Γ σ) :
    ∃ k, IsTypeFrom.{u} (WfAt.{u} k) Γ σ := by
  rcases h with h | h
  · obtain ⟨k, hk⟩ := pack_hasType h; exact ⟨k, Or.inl hk⟩
  · obtain ⟨k, hk⟩ := pack_isClass h; exact ⟨k, Or.inr hk⟩

/-- Every well-formed context `Γ` satisfies `CtxParam Γ`. -/
theorem wfCtx_ctxParam {Γ : Ctx} (hΓ : WfCtx.{u} Γ) : CtxParam.{u} Γ := by
  obtain ⟨k, hk⟩ := hΓ; exact (paramAt k).ctx hk

/-- Every well-formed class expression `Γ ⊨ σ : Class` extends `CtxParam` to `.decl σ :: Γ`. -/
theorem isClass_ctxParam {Γ : Ctx} {σ : Expr} (hσ : IsClass.{u} Γ σ) :
    CtxParam.{u} (.decl σ :: Γ) := by
  obtain ⟨k, hk⟩ := pack_isClass hσ; exact (paramAt k).classParam hk

/-- Every well-formed set expression `Γ ⊨ s : Set` satisfies `GoodSet Γ s`. -/
theorem hasType_setType_goodSet {Γ : Ctx} {s : Expr} (hs : HasType.{u} Γ s .setType) :
    GoodSet.{u} Γ s := by
  obtain ⟨k, hk⟩ := pack_hasType hs
  exact ((paramAt k).setGood ⟨hk.1, hk.2.1, hk.2.2.2⟩).1

/-- Every well-formed set expression `Γ ⊨ s : Set` satisfies `SetShape Γ s`. -/
theorem hasType_setType_setShape {Γ : Ctx} {s : Expr} (hs : HasType.{u} Γ s .setType) :
    SetShape.{u} Γ s := by
  obtain ⟨k, hk⟩ := pack_hasType hs
  exact ((paramAt k).setGood ⟨hk.1, hk.2.1, hk.2.2.2⟩).2

/-- Every well-formed type `Γ ⊨ σ : U_i` (set or class) satisfies `GoodType Γ σ`. -/
theorem isType_goodType {Γ : Ctx} {σ : Expr} (hσ : IsType.{u} Γ σ) : GoodType.{u} Γ σ := by
  obtain ⟨k, hk⟩ := pack_isType hσ; exact paramAt_goodType (paramAt k) hk

/-- **Fundamental Theorem of Parametricity for BTT**: every well-formed typed expression
`Γ ⊨ e : σ` (for any set or class `σ`) is preserved by every context isomorphism `CtxIso Γ θ` via
`TypeIso θ σ (isoOfTerm θ e σ)`. -/
theorem parametricity_typeIso {Γ : Ctx} {e σ : Expr}
    (hσ : IsType.{u} Γ σ) (he : HasType.{u} Γ e σ) {θ : IsoEnv.{u}} (hθ : CtxIso Γ θ) :
    TypeIso θ σ (isoOfTerm θ e σ) := by
  obtain ⟨k1, h1⟩ := pack_isType hσ
  obtain ⟨k2, h2⟩ := pack_hasType he
  let k := max k1 k2
  exact (paramAt k).elemParam (isTypeFrom_mono (wfAt_mono (le_max_left _ _)) h1)
    (hasTypeFrom_mono (wfAt_mono (le_max_right _ _)) h2) θ hθ

/-- **Set-Element Parametricity**: for any well-formed set `Γ ⊨ s : Set` and element `Γ ⊨ e : s`,
every context isomorphism `CtxIso Γ θ` transports `evalElem θ.env₁ e` to `evalElem θ.env₂ e`. -/
theorem parametricity_set_elem {Γ : Ctx} {e s : Expr}
    (hs : HasType.{u} Γ s .setType) (he : HasType.{u} Γ e s) {θ : IsoEnv.{u}} (hθ : CtxIso Γ θ) :
    evalElem θ.env₂ e = evalTransport θ s (evalElem θ.env₁ e) := by
  have hns := isClassShape_false_of_bttMem_setType (hs.2.2.2 θ.env₁ (ctxIso_sat hθ).1)
  have ht := parametricity_typeIso (Or.inl hs) he hθ
  rw [isoOfTerm_of_not_isClassShape hns, typeIso_of_not_isClassShape hns] at ht
  obtain ⟨_, _, hfx, _, _, htr⟩ := ht
  simp only [IsoTree.fixed.injEq] at hfx
  rw [← hfx.1, ← hfx.2] at htr; exact htr

/-- **Boolean Parametricity**: every well-formed Boolean expression `Γ ⊨ φ : Bool` is invariant
under all context isomorphisms `CtxIso Γ θ`. -/
theorem parametricity_bool {Γ : Ctx} {φ : Expr}
    (hφ : HasType.{u} Γ φ .boolType) {θ : IsoEnv.{u}} (hθ : CtxIso Γ θ) :
    eval θ.env₁ φ = eval θ.env₂ φ := by
  obtain ⟨k, hk⟩ := pack_hasType hφ
  exact paramAt_bool_eq (paramAt k) hk hθ

/-- **General Well-Formed Substitution**: for any well-formed expression `e` in `.decl σ :: Γ`
(including `.isoEq` at arbitrary depth) and any well-formed term `Γ ⊨ u : σ`, semantic evaluation
commutes with `subst0 u e`. -/
theorem eval_subst0_of_wf {Γ : Ctx} {σ u e : Expr}
    (hσ : IsType.{u} Γ σ) (hu : HasType.{u} Γ u σ) (he : WfExpr.{u} (.decl σ :: Γ) e)
    {ρ : Env.{u}} (hρ : Sat Γ ρ) :
    eval ρ (subst0 u e) = eval (Env.cons (evalElem ρ u) ρ) e := by
  have hP := wfCtx_ctxParam hu.1
  have hgσ := isType_goodType hσ
  have hnc_u : isClassShape u = false := by
    by_contra hc
    have hc' : isClassShape u = true := by cases h' : isClassShape u <;> simp_all
    obtain ⟨θf, _, _, hfr⟩ := ctxParam_exists_fresh hP hρ {∅}
    have his := eval_isCls_eq_isClassShape u θf.env₂
    rw [hc'] at his
    cases hev : eval θf.env₂ u with
    | elem _ => rw [hev] at his; simp at his
    | cls _ =>
      have hm := hu.2.2.2 θf.env₂ hfr.1
      rw [show evalElem θf.env₂ u = ∅ by simp [evalElem_eq_toElem, hev]] at hm
      exact not_bttMem_empty_of_goodType hgσ hfr hm
  obtain ⟨k1, hu1⟩ := pack_hasType hu
  obtain ⟨k2, he2⟩ := he
  let k := max k1 k2
  have hu' : HasTypeFrom.{u} (WfAt.{u} k) Γ u σ :=
    hasTypeFrom_mono (wfAt_mono (le_max_left k1 k2)) hu1
  have he' : WfAt.{u} k (.expr (.decl σ :: Γ) e) :=
    wfAt_mono (le_max_right k1 k2) _ he2
  rw [← psubst_substAt_zero, ← Env.insertAt_zero]
  refine (paramAt k).substEval (σ := σ) (d := 0) he' hρ
    (by rw [Env.insertAt_zero]; exact sat_cons_decl.mpr ⟨hρ, hu.2.2.2 ρ hρ⟩)
    (fun _ ↦ by simp) hnc_u ?_ ?_
  · intro p τ₀ hw hst
    exact (paramAt_proj_setGood (paramAt k) u p (wfAt_mono (Nat.le_succ k) _ hu'.1)
      (wfAt_mono (Nat.le_succ k) _ hu'.2.1) fun ρ' hρ' ↦
        bttMem_followPath_of_walkClassType p σ τ₀ ρ' _ hw hst (hu.2.2.2 ρ' hρ')).1
  · intro p hp
    obtain ⟨_, τ₁, hl₁, hw₁, hst₁⟩ := hp
    simp only [lookupVar_cons_decl_zero, Option.some.injEq] at hl₁; subst hl₁
    rw [walkClassType_shift] at hw₁
    cases hw₂ : walkClassType p σ with
    | none => rw [hw₂] at hw₁; cases hw₁
    | some τ₂ =>
      rw [hw₂, Option.map_some, Option.some.injEq] at hw₁; subst hw₁
      rw [stripSub_shift] at hst₁
      have hst₂ : stripSub τ₂ = .setType := by
        cases h' : stripSub τ₂ with
        | setType => rfl
        | _ => rw [h'] at hst₁; cases hst₁
      exact ⟨τ₂, rfl, hst₂⟩

end FundamentalTheorems

end

end Papers.arxiv_2104_08958
