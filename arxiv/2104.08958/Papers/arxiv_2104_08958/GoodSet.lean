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

public import Papers.arxiv_2104_08958.ParametricityBase

/-!
# Functorial Set Transport Algebra

This module defines `GoodSet`, the functorial bijectivity, identity, and freshness specification
for Bourbaki semantic transport `evalTransport` on BTT set expressions, and proves closure across
all BTT set formers (`Bool`, sort projections, `Σ`, `Π`, subsets, and weakening).

## Main definitions

- `GoodSet`: functoriality, invertibility, composition, identity, and freshness contract for
  `evalTransport` on a set expression in context `Γ`.

## Main results

- `eval_isCls_eq_isClassShape`: `(eval ρ e).isCls = isClassShape e` for all expressions and
  environments.
- `evalTransport_eq_of_projHead_eq`: `evalTransport` depends only on `projHead`.
- `goodSet_boolType`, `goodSet_sortPath`, `goodSet_sigma`, `goodSet_pi`, `goodSet_sub`,
  `goodSet_of_projHead_eval_eq`, `goodSet_weaken_decl`, `goodSet_weaken_assume`.

## References

- David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
  Isomorphism*, `arXiv:2104.08958`, Sections 3.4, 3.7, and 4.1.
-/

namespace Papers.arxiv_2104_08958

universe u

public section

section GoodSetAlgebra

/-- Complete functoriality, bijectivity, identity, and freshness specification for `evalTransport`
on a set expression `s` in context `Γ`. -/
structure GoodSet (Γ : Ctx) (s : Expr) : Prop where
  /-- Every environment satisfying `Γ` interprets `s` as a tagged set (`bttMem _ semSett`). -/
  isSet : ∀ ρ : Env.{u}, Sat Γ ρ → bttMem (evalElem ρ s) semSett.{u}
  /-- `evalTransport θ s` maps `eval θ.env₁ s` into `eval θ.env₂ s`. -/
  mapMem : ∀ θ : IsoEnv.{u}, CtxIso Γ θ → ∀ y,
    bttMem y (eval θ.env₁ s) → bttMem (evalTransport θ s y) (eval θ.env₂ s)
  /-- `evalTransport θ.symm s` left-inverts `evalTransport θ s`. -/
  symmLeft : ∀ θ : IsoEnv.{u}, CtxIso Γ θ → CtxIso Γ θ.symm → ∀ y,
    bttMem y (eval θ.env₁ s) → evalTransport θ.symm s (evalTransport θ s y) = y
  /-- `evalTransport θ.symm s` right-inverts `evalTransport θ s`. -/
  symmRight : ∀ θ : IsoEnv.{u}, CtxIso Γ θ → CtxIso Γ θ.symm → ∀ y',
    bttMem y' (eval θ.env₂ s) → evalTransport θ s (evalTransport θ.symm s y') = y'
  /-- `evalTransport` respects composition `θ₁.trans θ₂` on matching shapes. -/
  transEq : ∀ θ₁ θ₂ : IsoEnv.{u}, CtxIso Γ θ₁ → CtxIso Γ θ₂ → CtxIso Γ (θ₁.trans θ₂) →
    θ₁.env₂ = θ₂.env₁ → (∀ k, SameShape (θ₁ k) (θ₂ k)) →
    ∀ y, bttMem y (eval θ₁.env₁ s) →
      evalTransport (θ₁.trans θ₂) s y = evalTransport θ₂ s (evalTransport θ₁ s y)
  /-- `evalTransport` is the identity on any identity-shaped `IsoEnv`. -/
  idEq : ∀ θ : IsoEnv.{u}, CtxIso Γ θ → (∀ k, IsIdTree (θ k)) →
    ∀ y, bttMem y (eval θ.env₁ s) → evalTransport θ s y = y
  /-- `evalTransport` is the identity on `IsoEnv.ofEnv ρ`. -/
  ofEnvEq : ∀ ρ : Env.{u}, Sat Γ ρ → ∀ y,
    bttMem y (eval ρ s) → evalTransport (IsoEnv.ofEnv ρ) s y = y
  /-- Fresh interpretations of `Γ` contain no `valSet` anywhere inside elements of `s`, and never
  contain `∅` when `∅ ∈ B`. -/
  freshNoValSet : ∀ B (ρ : Env.{u}), FreshEnv Γ B ρ → ∀ y,
    bttMem y (eval ρ s) → NoValSet y ∧ (∅ ∈ B → y ≠ ∅)

/-- Helper: `bttMem (evalElem ρ s) semSett` means `eval ρ s = .elem (valSet S)`. -/
theorem eval_eq_valSet_of_bttMem_semSett {ρ : Env.{u}} {s : Expr}
    (h : bttMem (evalElem ρ s) semSett.{u}) :
    eval ρ s = .elem (valSet (unSetVal (evalElem ρ s))) := by
  rw [bttMem_semSett] at h
  obtain ⟨S, hS⟩ := h
  cases hv : eval ρ s with
  | cls C =>
    simp only [evalElem_eq_toElem, hv, SemVal.toElem_cls] at hS
    exact absurd hS.symm (valSet_ne_empty S)
  | elem v =>
    simp only [evalElem_eq_toElem, hv, SemVal.toElem_elem] at hS ⊢
    rw [hS, unSetVal_valSet]

/-- For a set expression, `bttMem y (eval ρ s)` is equivalent to `y ∈ unSetVal (evalElem ρ s)`. -/
theorem bttMem_iff_mem_unSetVal {ρ : Env.{u}} {s : Expr}
    (h : bttMem (evalElem ρ s) semSett.{u}) (y : ZFSet.{u}) :
    bttMem y (eval ρ s) ↔ y ∈ unSetVal (evalElem ρ s) := by
  have heq := eval_eq_valSet_of_bttMem_semSett h
  conv_lhs => rw [heq]
  exact bttMem_valSet y _

/-- `GoodSet` for `.boolType`. -/
theorem goodSet_boolType (Γ : Ctx) : GoodSet.{u} Γ .boolType where
  isSet _ _ := by rw [evalElem_eq_toElem, eval_boolType]; exact semBool_mem_semSett
  mapMem _ _ y hy := by simpa [eval_boolType, evalTransport_boolType] using hy
  symmLeft _ _ _ y _ := by simp [evalTransport_boolType]
  symmRight _ _ _ y' _ := by simp [evalTransport_boolType]
  transEq _ _ _ _ _ _ _ y _ := by simp [evalTransport_boolType]
  idEq _ _ _ y _ := by simp [evalTransport_boolType]
  ofEnvEq _ _ y _ := by simp [evalTransport_boolType]
  freshNoValSet _ _ _ y hy := by
    rw [eval_boolType, bttMem_semBool] at hy
    obtain ⟨b, rfl⟩ := hy
    exact ⟨noValSet_valBool b, fun _ ↦ valBool_ne_empty b⟩

/-- `GoodSet` for any sort projection `applyProjPath p (.var i)` with `IsSortPath Γ i p`. -/
theorem goodSet_sortPath {Γ : Ctx} {i : ℕ} {p : List Bool} (hp : IsSortPath Γ i p) :
    GoodSet.{u} Γ (applyProjPath p (.var i)) := by
  have hph : projHead (applyProjPath p (.var i)) = applyProjPath p (.var i) :=
    projHead_applyProjPath_var p i
  have hne := applyProjPath_var_ne_forms p i
  have hnot : applyProjPath p (.var i) ≠ .boolType ∧ applyProjPath p (.var i) ≠ .setType ∧
      (∀ v w, applyProjPath p (.var i) ≠ .sigma v w) ∧
      (∀ v w, applyProjPath p (.var i) ≠ .pi v w) :=
    ⟨hne.1, hne.2.1, hne.2.2.2.1, hne.2.2.2.2⟩
  have heval_eq : ∀ ρ : Env.{u}, Sat Γ ρ →
      ∃ A, eval ρ (applyProjPath p (.var i)) = .elem (valSet A) := by
    intro ρ hρ
    obtain ⟨σ, τ, hl, hw, hs⟩ := hp
    have hmem : bttMem (ρ i) (eval ρ σ) := bttMem_of_lookupVar hρ hl
    have aux : ∀ (q : List Bool) (σ' τ' : Expr) (ρ' : Env.{u}) (v : ZFSet.{u}),
        bttMem v (eval ρ' σ') → walkClassType q σ' = some τ' → stripSub τ' = .setType →
        ∃ A, followPath q v = valSet A := by
      intro q; induction q with
      | nil =>
        intro σ' τ' ρ' v hv hw' hs'
        have h : σ' = τ' := by simpa using hw'
        subst h
        clear hw hl hw'; induction σ' with
        | setType => rw [eval_setType, bttMem_semSett] at hv; simpa using hv
        | sub σ₁ _ ih =>
          rw [eval_sub, bttMem_semSub] at hv; exact ih hv.1 hs'
        | _ => cases hs'
      | cons d q ihq =>
        intro σ' τ' ρ' v hv hw' hs'
        induction σ' with
        | sub σ₁ _ ih =>
          have hw' : isClassShape σ₁ = true ∧ walkClassType (d :: q) σ₁ = some τ' := by
            simpa using hw'
          rw [eval_sub, bttMem_semSub] at hv; exact ih hv.1 hw'.2
        | sigma σ₁ σ₂ _ _ =>
          cases d with
          | false =>
            have hw' : (isClassShape σ₁ = true ∨ isClassShape σ₂ = true) ∧
                walkClassType q σ₁ = some τ' := by simpa using hw'
            rw [eval_sigma, bttMem_semSigma] at hv
            obtain ⟨a, _, rfl, ha, _⟩ := hv
            simpa using ihq σ₁ τ' ρ' a ha hw'.2 hs'
          | true =>
            have hw' : (isClassShape σ₁ = true ∨ isClassShape σ₂ = true) ∧
                walkClassType q σ₂ = some τ' := by simpa using hw'
            rw [eval_sigma, bttMem_semSigma] at hv
            obtain ⟨a, b, rfl, _, hb⟩ := hv
            simpa using ihq σ₂ τ' (Env.cons a ρ') b hb hw'.2 hs'
        | _ => cases d <;> cases hw'
    obtain ⟨A, hA⟩ := aux p σ τ ρ (ρ i) hmem hw hs
    have hv : evalElem ρ (applyProjPath p (.var i)) = valSet A := by
      rw [evalElem_applyProjPath]; simpa using hA
    have hev : eval ρ (applyProjPath p (.var i)) =
        .elem (evalElem ρ (applyProjPath p (.var i))) := by
      have htpAux : ∀ (r : List Bool) (e : Expr),
          IsTupleExpr e → IsTupleExpr (applyProjPath r e) := by
        intro r; induction r with
        | nil => intro e he; exact he
        | cons b r ihr => intro e he; cases b <;> exact ihr _ he
      exact eval_eq_elem_of_isTupleExpr ρ (htpAux p (.var i) trivial)
    exact ⟨A, hev.trans (congrArg SemVal.elem hv)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨A, hA⟩ := heval_eq ρ hρ
    simp [evalElem_eq_toElem, hA]
  · intro θ hθ y hy
    obtain ⟨A₁, A₂, f, htree, hf, hv1, hv2⟩ := ctxIso_sort_of_isSortPath hθ hp
    rw [evalTransport_sort θ hph hnot htree]
    have h1 : eval θ.env₁ (applyProjPath p (.var i)) = .elem (valSet A₁) := by
      obtain ⟨A, hA⟩ := heval_eq θ.env₁ (ctxIso_sat hθ).1
      rw [hA]; simp only [evalElem_eq_toElem, hA, SemVal.toElem_elem] at hv1; rw [hv1]
    have h2 : eval θ.env₂ (applyProjPath p (.var i)) = .elem (valSet A₂) := by
      obtain ⟨A, hA⟩ := heval_eq θ.env₂ (ctxIso_sat hθ).2
      rw [hA]; simp only [evalElem_eq_toElem, hA, SemVal.toElem_elem] at hv2; rw [hv2]
    rw [h1, bttMem_valSet] at hy; rw [h2, bttMem_valSet]
    exact appVal_mem_of_mem_semPiSet (mem_semBijSet.mp hf).1 hy
  · intro θ hθ _ y hy
    obtain ⟨A₁, A₂, f, htree, hf, hv1, _⟩ := ctxIso_sort_of_isSortPath hθ hp
    have htreeS : isoProj θ.symm (applyProjPath p (.var i)) = .sort A₂ A₁ (invBij A₁ A₂ f) := by
      rw [isoProj_applyProjPath, isoProj_var] at htree ⊢
      change followIsoTree p (θ i).symm = _
      rw [followIsoTree_symm, htree]; rfl
    rw [evalTransport_sort θ hph hnot htree, evalTransport_sort θ.symm hph hnot htreeS]
    have h1 : eval θ.env₁ (applyProjPath p (.var i)) = .elem (valSet A₁) := by
      obtain ⟨A, hA⟩ := heval_eq θ.env₁ (ctxIso_sat hθ).1
      rw [hA]; simp only [evalElem_eq_toElem, hA, SemVal.toElem_elem] at hv1; rw [hv1]
    rw [h1, bttMem_valSet] at hy
    exact appVal_invBij_apply hf hy
  · intro θ hθ _ y' hy'
    obtain ⟨A₁, A₂, f, htree, hf, _, hv2⟩ := ctxIso_sort_of_isSortPath hθ hp
    have htreeS : isoProj θ.symm (applyProjPath p (.var i)) = .sort A₂ A₁ (invBij A₁ A₂ f) := by
      rw [isoProj_applyProjPath, isoProj_var] at htree ⊢
      change followIsoTree p (θ i).symm = _
      rw [followIsoTree_symm, htree]; rfl
    rw [evalTransport_sort θ.symm hph hnot htreeS, evalTransport_sort θ hph hnot htree]
    have h2 : eval θ.env₂ (applyProjPath p (.var i)) = .elem (valSet A₂) := by
      obtain ⟨A, hA⟩ := heval_eq θ.env₂ (ctxIso_sat hθ).2
      rw [hA]; simp only [evalElem_eq_toElem, hA, SemVal.toElem_elem] at hv2; rw [hv2]
    rw [h2, bttMem_valSet] at hy'
    exact appVal_apply_invBij hf hy'
  · intro θ₁ θ₂ hθ₁ hθ₂ _ hmid hsh y hy
    obtain ⟨A₁, A₂, f, htree1, hf, hv1, hv2⟩ := ctxIso_sort_of_isSortPath hθ₁ hp
    obtain ⟨B₁, B₂, g, htree2, hg, hw1, _⟩ := ctxIso_sort_of_isSortPath hθ₂ hp
    have hAB : A₂ = B₁ := by
      have := hv2.symm.trans
        ((congrArg (fun ρ ↦ evalElem ρ (applyProjPath p (.var i))) hmid).trans hw1)
      exact valSet_inj.mp this
    subst hAB
    have htreeT : isoProj (θ₁.trans θ₂) (applyProjPath p (.var i)) =
        .sort A₁ B₂ (compBij A₁ f g) := by
      rw [isoProj_applyProjPath, isoProj_var] at htree1 htree2 ⊢
      change followIsoTree p ((θ₁ i).trans (θ₂ i)) = _
      rw [followIsoTree_trans p (hsh i), htree1, htree2]; rfl
    rw [evalTransport_sort _ hph hnot htreeT, evalTransport_sort _ hph hnot htree1,
      evalTransport_sort _ hph hnot htree2]
    have h1 : eval θ₁.env₁ (applyProjPath p (.var i)) = .elem (valSet A₁) := by
      obtain ⟨A, hA⟩ := heval_eq θ₁.env₁ (ctxIso_sat hθ₁).1
      rw [hA]; simp only [evalElem_eq_toElem, hA, SemVal.toElem_elem] at hv1; rw [hv1]
    rw [h1, bttMem_valSet] at hy
    exact appVal_compBij hy
  · intro θ hθ hid y hy
    obtain ⟨A₁, A₂, f, htree, _, hv1, _⟩ := ctxIso_sort_of_isSortPath hθ hp
    have hidP : IsIdTree (followIsoTree p (θ i)) := isIdTree_followIsoTree p (hid i)
    rw [isoProj_applyProjPath, isoProj_var] at htree
    rw [htree] at hidP
    cases hidP
    rw [evalTransport_sort θ hph hnot (by simpa [isoProj_applyProjPath] using htree)]
    have h1 : eval θ.env₁ (applyProjPath p (.var i)) = .elem (valSet A₁) := by
      obtain ⟨A, hA⟩ := heval_eq θ.env₁ (ctxIso_sat hθ).1
      rw [hA]; simp only [evalElem_eq_toElem, hA, SemVal.toElem_elem] at hv1; rw [hv1]
    rw [h1, bttMem_valSet] at hy
    exact appVal_idBij hy
  · intro ρ _ y _
    have hns : ∀ A₁ A₂ f, isoProj (IsoEnv.ofEnv ρ) (applyProjPath p (.var i)) ≠ .sort A₁ A₂ f := by
      intro A₁ A₂ f heq
      have hfix : ∀ (q : List Bool) (v : ZFSet.{u}),
          ∃ w, followIsoTree q (.fixed v v) = .fixed w w := by
        intro q; induction q with
        | nil => intro v; exact ⟨v, rfl⟩
        | cons d q ih => intro v; cases d <;> exact ih _
      obtain ⟨w, hw⟩ := hfix p (ρ i)
      rw [isoProj_applyProjPath, isoProj_var] at heq
      change followIsoTree p (.fixed (ρ i) (ρ i)) = .sort A₁ A₂ f at heq
      rw [hw] at heq; cases heq
    rw [evalTransport_applyIsoProj _ hph hnot, applyIsoProj_of_not_sort hns]
  · intro B ρ hfresh y hy
    obtain ⟨A, hA⟩ := heval_eq ρ hfresh.1
    rw [hA, bttMem_valSet] at hy
    have hfr : IsFreshVal B y := hfresh.2 i p hp y (by simpa [evalElem_eq_toElem, hA] using hy)
    exact ⟨noValSet_of_isFreshVal hfr, fun h0 heq ↦ hfr.1 (heq ▸ h0)⟩

/-- Every expression `e` evaluates to a class iff `isClassShape e = true`. -/
theorem eval_isCls_eq_isClassShape : ∀ (e : Expr) (ρ : Env.{u}),
    (eval ρ e).isCls = isClassShape e
  | .setType, _ => by simp [eval_setType, isClassShape]
  | .sub τ φ, ρ => by
      have ih := eval_isCls_eq_isClassShape τ ρ
      rw [eval_sub]
      cases hτ : eval ρ τ with
      | cls C =>
        rw [hτ] at ih; simp only [SemVal.isCls_cls] at ih
        rw [semSub_cls, SemVal.isCls_cls, isClassShape_sub, ← ih]
      | elem v =>
        rw [hτ] at ih; simp only [SemVal.isCls_elem] at ih
        by_cases hv : ∃ s, v = valSet s
        · obtain ⟨s, rfl⟩ := hv
          rw [semSub_valSet, SemVal.isCls_elem, isClassShape_sub, ← ih]
        · rw [semSub_of_not_valSet (fun s h ↦ hv ⟨s, h⟩), SemVal.isCls_elem, isClassShape_sub, ← ih]
  | .sigma τ γ, ρ => by
      rw [eval_sigma]
      cases hτ : isClassShape τ <;> cases hγ : isClassShape γ
      · simp only [isClassShape_sigma, hτ, hγ, Bool.or_self]
        exact semSigma_isCls_false
          ((eval_isCls_eq_isClassShape τ ρ).trans hτ)
          (fun a ↦ (eval_isCls_eq_isClassShape γ (Env.cons a ρ)).trans hγ)
      · simp only [isClassShape_sigma, hτ, hγ, Bool.false_or]
        exact semSigma_isCls_of_right (a := ∅)
          ((eval_isCls_eq_isClassShape γ (Env.cons ∅ ρ)).trans hγ)
      · simp only [isClassShape_sigma, hτ, hγ, Bool.true_or]
        exact semSigma_isCls_of_left ((eval_isCls_eq_isClassShape τ ρ).trans hτ)
      · simp only [isClassShape_sigma, hτ, hγ, Bool.or_self]
        exact semSigma_isCls_of_left ((eval_isCls_eq_isClassShape τ ρ).trans hτ)
  | .var _, _ => by simp [eval_var]
  | .boolType, _ => by
      rw [eval_boolType]; change _ = false
      cases hb : semBool.{u} with
      | elem _ => exact SemVal.isCls_elem _
      | cls C =>
        have hm := semBool_mem_semSett.{u}
        rw [hb, SemVal.toElem_cls, bttMem_semSett] at hm
        obtain ⟨s, hs⟩ := hm; exact absurd hs.symm (valSet_ne_empty s)
  | .boolLit _, _ => by simp [eval_boolLit]
  | .pair _ _, _ => by simp [eval_pair]
  | .fst _, _ => by simp [eval_fst]
  | .snd _, _ => by simp [eval_snd]
  | .pi _ _, _ => by simp [eval_pi]
  | .lam _ _, _ => by simp [eval_lam]
  | .app _ _, _ => by simp [eval_app]
  | .eq _ _, _ => by simp [eval_eq]
  | .isoEq _ _ _, _ => by simp [eval_isoEq]
  | .forallE _ _, _ => by simp [eval_forallE]
  | .existsE _ _, _ => by simp [eval_existsE]
  | .notE _, _ => by simp [eval_notE]
  | .orE _ _, _ => by simp [eval_orE]
  | .andE _ _, _ => by simp [eval_andE]
  | .impE _ _, _ => by simp [eval_impE]
  | .iffE _ _, _ => by simp [eval_iffE]
  | .theE _ _, _ => by simp [eval_theE]

/-- `GoodSet` for `.sigma v w` given `GoodSet Γ v` and `GoodSet (.decl v :: Γ) w` (with
`isClassShape v = false` and `isClassShape w = false`). -/
theorem goodSet_sigma {Γ : Ctx} {v w : Expr}
    (hv : GoodSet.{u} Γ v) (hw : GoodSet.{u} (.decl v :: Γ) w)
    (hnv : isClassShape v = false) (hnw : isClassShape w = false) :
    GoodSet.{u} Γ (.sigma v w) := by
  have hph : projHead (.sigma v w) = .sigma v w := rfl
  have hcons : ∀ {θ : IsoEnv.{u}} (_ : CtxIso Γ θ) {a : ZFSet.{u}}
      (_ : bttMem a (eval θ.env₁ v)),
      CtxIso (.decl v :: Γ) (IsoEnv.cons (.fixed a (evalTransport θ v a)) θ) :=
    fun {θ} hθ {a} ha ↦
      ctxIso_cons hθ ((typeIso_of_not_isClassShape hnv).mpr
        ⟨a, evalTransport θ v a, rfl, ha, hv.mapMem _ hθ a ha, rfl⟩)
  have hconsS : ∀ {θ : IsoEnv.{u}} (hθ : CtxIso Γ θ) (hθs : CtxIso Γ θ.symm) {a : ZFSet.{u}}
      (ha : bttMem a (eval θ.env₁ v)),
      CtxIso (.decl v :: Γ) (IsoEnv.cons (.fixed a (evalTransport θ v a)) θ).symm := by
    intro θ hθ hθs a ha
    have hsym : (IsoEnv.cons (.fixed a (evalTransport θ v a)) θ).symm =
        IsoEnv.cons (.fixed (evalTransport θ v a) a) θ.symm := by
      funext k; cases k <;> rfl
    rw [hsym]
    refine ctxIso_cons hθs ((typeIso_of_not_isClassShape hnv).mpr
      ⟨evalTransport θ v a, a, rfl, ?_, ?_, ?_⟩)
    · rw [isoEnv_env₁_symm]; exact hv.mapMem _ hθ a ha
    · rw [isoEnv_env₂_symm]; exact ha
    · exact (hv.symmLeft _ hθ hθs a ha).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    have hV := eval_eq_valSet_of_bttMem_semSett (hv.isSet ρ hρ)
    rw [evalElem_eq_toElem, eval_sigma, hV,
        semSigma_valSet_of_mem (fun a ↦ (eval_isCls_eq_isClassShape w (Env.cons a ρ)).trans hnw)
        (fun a ha ↦ ⟨unSetVal (evalElem (Env.cons a ρ) w),
          eval_eq_valSet_of_bttMem_semSett
            (hw.isSet _ ⟨hρ, (bttMem_iff_mem_unSetVal (hv.isSet ρ hρ) a).mpr ha⟩)⟩)]
    simp
  · intro θ hθ y hy
    rw [eval_sigma, bttMem_semSigma] at hy ⊢
    obtain ⟨a, b, rfl, ha, hb⟩ := hy
    rw [evalTransport_sigma θ hph, fstVal_valPair, sndVal_valPair]
    refine ⟨evalTransport θ v a, _, rfl, hv.mapMem _ hθ a ha, ?_⟩
    have hc := hcons hθ ha
    have hm := hw.mapMem _ hc b (by simpa using hb)
    simpa using hm
  · intro θ hθ hθs y hy
    rw [eval_sigma, bttMem_semSigma] at hy
    obtain ⟨a, b, rfl, ha, hb⟩ := hy
    rw [evalTransport_sigma θ hph, evalTransport_sigma θ.symm hph,
      fstVal_valPair, sndVal_valPair, fstVal_valPair, sndVal_valPair]
    have ha1 := hv.symmLeft _ hθ hθs a ha
    rw [ha1]
    have hsym : IsoEnv.cons (.fixed (evalTransport θ v a) a) θ.symm =
        (IsoEnv.cons (.fixed a (evalTransport θ v a)) θ).symm := by funext k; cases k <;> rfl
    rw [hsym]
    exact congrArg (valPair a)
      (hw.symmLeft _ (hcons hθ ha) (hconsS hθ hθs ha) b (by simpa using hb))
  · intro θ hθ hθs y' hy'
    rw [eval_sigma, bttMem_semSigma] at hy'
    obtain ⟨a', b', rfl, ha', hb'⟩ := hy'
    rw [evalTransport_sigma θ.symm hph, evalTransport_sigma θ hph,
      fstVal_valPair, sndVal_valPair, fstVal_valPair, sndVal_valPair]
    have ha1 := hv.symmRight _ hθ hθs a' ha'
    rw [ha1]
    have ha : bttMem (evalTransport θ.symm v a') (eval θ.env₁ v) := by
      have := hv.mapMem _ hθs a' (by simpa using ha'); simpa using this
    have hcons' : IsoEnv.cons (.fixed (evalTransport θ.symm v a') a') θ =
        IsoEnv.cons (.fixed (evalTransport θ.symm v a')
          (evalTransport θ v (evalTransport θ.symm v a'))) θ := by rw [ha1]
    have hsym : IsoEnv.cons (.fixed a' (evalTransport θ.symm v a')) θ.symm =
        (IsoEnv.cons (.fixed (evalTransport θ.symm v a') a') θ).symm := by
      funext k; cases k <;> rfl
    rw [hcons', hsym, hcons']
    exact congrArg (valPair a')
      (hw.symmRight _ (hcons hθ ha) (hconsS hθ hθs ha) b' (by simpa [ha1] using hb'))
  · intro θ₁ θ₂ hθ₁ hθ₂ hθt hmid hsh y hy
    rw [eval_sigma, bttMem_semSigma] at hy
    obtain ⟨a, b, rfl, ha, hb⟩ := hy
    rw [evalTransport_sigma (θ₁.trans θ₂) hph, evalTransport_sigma θ₁ hph,
      evalTransport_sigma θ₂ hph, fstVal_valPair, sndVal_valPair, fstVal_valPair, sndVal_valPair]
    have ha' := hv.transEq _ _ hθ₁ hθ₂ hθt hmid hsh a ha
    rw [ha']
    have ha1 : bttMem (evalTransport θ₁ v a) (eval θ₂.env₁ v) := by
      rw [← hmid]; exact hv.mapMem _ hθ₁ a ha
    have hc1 := hcons hθ₁ ha
    have hc2 := hcons hθ₂ ha1
    have hct : (IsoEnv.cons (.fixed a (evalTransport θ₁ v a)) θ₁).trans
        (IsoEnv.cons (.fixed (evalTransport θ₁ v a) (evalTransport θ₂ v (evalTransport θ₁ v a)))
          θ₂) =
        IsoEnv.cons (.fixed a (evalTransport θ₂ v (evalTransport θ₁ v a))) (θ₁.trans θ₂) := by
      funext k; cases k <;> rfl
    have hctC : CtxIso (.decl v :: Γ)
        ((IsoEnv.cons (.fixed a (evalTransport θ₁ v a)) θ₁).trans
          (IsoEnv.cons (.fixed (evalTransport θ₁ v a)
            (evalTransport θ₂ v (evalTransport θ₁ v a))) θ₂)) := by
      rw [hct, ← ha']; exact hcons hθt (by rwa [(isoEnv_env_trans hsh).1])
    have hmid' : (IsoEnv.cons (.fixed a (evalTransport θ₁ v a)) θ₁).env₂ =
        (IsoEnv.cons (.fixed (evalTransport θ₁ v a)
          (evalTransport θ₂ v (evalTransport θ₁ v a))) θ₂).env₁ := by
      simp [hmid]
    have hsh' : ∀ k, SameShape (IsoEnv.cons (.fixed a (evalTransport θ₁ v a)) θ₁ k)
        (IsoEnv.cons (.fixed (evalTransport θ₁ v a)
          (evalTransport θ₂ v (evalTransport θ₁ v a))) θ₂ k) := by
      intro k; cases k with
      | zero => exact .fixed _ _ _ _
      | succ k => exact hsh k
    rw [← hct]
    exact congrArg (valPair _)
      (hw.transEq _ _ hc1 hc2 hctC hmid' hsh' b (by simpa using hb))
  · intro θ hθ hid y hy
    rw [eval_sigma, bttMem_semSigma] at hy
    obtain ⟨a, b, rfl, ha, hb⟩ := hy
    rw [evalTransport_sigma θ hph, fstVal_valPair, sndVal_valPair]
    have ha1 := hv.idEq _ hθ hid a ha
    rw [ha1]
    have hc : CtxIso (.decl v :: Γ) (IsoEnv.cons (.fixed a a) θ) := by
      have := hcons hθ ha; rwa [ha1] at this
    have hid' : ∀ k, IsIdTree (IsoEnv.cons (.fixed a a) θ k) := by
      intro k; cases k with
      | zero => exact .fixed a
      | succ k => exact hid k
    exact congrArg (valPair a) (hw.idEq _ hc hid' b (by simpa using hb))
  · intro ρ hρ y hy
    rw [eval_sigma, bttMem_semSigma] at hy
    obtain ⟨a, b, rfl, ha, hb⟩ := hy
    rw [evalTransport_sigma (IsoEnv.ofEnv ρ) hph, fstVal_valPair, sndVal_valPair]
    have ha1 := hv.ofEnvEq ρ hρ a ha
    rw [ha1]
    have hof : IsoEnv.cons (.fixed a a) (IsoEnv.ofEnv ρ) = IsoEnv.ofEnv (Env.cons a ρ) := by
      funext k; cases k <;> rfl
    rw [hof]
    exact congrArg (valPair a) (hw.ofEnvEq (Env.cons a ρ) ⟨hρ, ha⟩ b hb)
  · intro B ρ hfresh y hy
    rw [eval_sigma, bttMem_semSigma] at hy
    obtain ⟨a, b, rfl, ha, hb⟩ := hy
    have hna := (hv.freshNoValSet B ρ hfresh a ha).1
    have hnb := (hw.freshNoValSet B (Env.cons a ρ) (freshEnv_decl_set hnv hfresh ha) b hb).1
    exact ⟨noValSet_valPair hna hnb, fun _ ↦ valPair_ne_empty a b⟩

/-- `GoodSet` for `.pi v w` given `GoodSet Γ v`, `GoodSet (.decl v :: Γ) w`, and context
symmetry `hSymm : ∀ θ, CtxIso Γ θ → CtxIso Γ θ.symm`. -/
theorem goodSet_pi {Γ : Ctx} {v w : Expr}
    (hv : GoodSet.{u} Γ v) (hw : GoodSet.{u} (.decl v :: Γ) w)
    (hnv : isClassShape v = false)
    (hSymm : ∀ θ : IsoEnv.{u}, CtxIso Γ θ → CtxIso Γ θ.symm) :
    GoodSet.{u} Γ (.pi v w) := by
  have hph : projHead (.pi v w) = .pi v w := rfl
  have hinv : ∀ {θ : IsoEnv.{u}} (hθ : CtxIso Γ θ) {z' : ZFSet.{u}},
      z' ∈ unSetVal (evalElem θ.env₂ v) →
      invOnSet (unSetVal (evalElem θ.env₁ v)) (evalTransport θ v) z' =
        evalTransport θ.symm v z' := by
    intro θ hθ z' hz'
    have hθs := hSymm θ hθ
    have hz'm : bttMem z' (eval θ.env₂ v) :=
      (bttMem_iff_mem_unSetVal (hv.isSet θ.env₂ (ctxIso_sat hθ).2) z').mpr hz'
    have ham : bttMem (evalTransport θ.symm v z') (eval θ.env₁ v) := by
      have := hv.mapMem _ hθs z' (by simpa using hz'm); simpa using this
    have ha : evalTransport θ.symm v z' ∈ unSetVal (evalElem θ.env₁ v) :=
      (bttMem_iff_mem_unSetVal (hv.isSet θ.env₁ (ctxIso_sat hθ).1) _).mp ham
    have hr : evalTransport θ v (evalTransport θ.symm v z') = z' :=
      hv.symmRight _ hθ hθs z' hz'm
    conv_lhs => rw [← hr]
    refine invOnSet_apply ha fun x hx y hy hxy ↦ ?_
    have hxm := (bttMem_iff_mem_unSetVal (hv.isSet θ.env₁ (ctxIso_sat hθ).1) x).mpr hx
    have hym := (bttMem_iff_mem_unSetVal (hv.isSet θ.env₁ (ctxIso_sat hθ).1) y).mpr hy
    rw [← hv.symmLeft _ hθ hθs x hxm, ← hv.symmLeft _ hθ hθs y hym, hxy]
  have hcons : ∀ {θ : IsoEnv.{u}} (_ : CtxIso Γ θ) {a : ZFSet.{u}}
      (_ : bttMem a (eval θ.env₁ v)),
      CtxIso (.decl v :: Γ) (IsoEnv.cons (.fixed a (evalTransport θ v a)) θ) :=
    fun {θ} hθ {a} ha ↦
      ctxIso_cons hθ ((typeIso_of_not_isClassShape hnv).mpr
        ⟨a, evalTransport θ v a, rfl, ha, hv.mapMem _ hθ a ha, rfl⟩)
  have hconsS : ∀ {θ : IsoEnv.{u}} (hθ : CtxIso Γ θ) {a : ZFSet.{u}}
      (ha : bttMem a (eval θ.env₁ v)),
      CtxIso (.decl v :: Γ) (IsoEnv.cons (.fixed a (evalTransport θ v a)) θ).symm := by
    intro θ hθ a ha
    have hθs := hSymm θ hθ
    have hsym : (IsoEnv.cons (.fixed a (evalTransport θ v a)) θ).symm =
        IsoEnv.cons (.fixed (evalTransport θ v a) a) θ.symm := by funext k; cases k <;> rfl
    rw [hsym]
    refine ctxIso_cons hθs ((typeIso_of_not_isClassShape hnv).mpr
      ⟨evalTransport θ v a, a, rfl, ?_, ?_, ?_⟩)
    · rw [isoEnv_env₁_symm]; exact hv.mapMem _ hθ a ha
    · rw [isoEnv_env₂_symm]; exact ha
    · exact (hv.symmLeft _ hθ hθs a ha).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ _; simp [evalElem_eq_toElem, eval_pi]
  · intro θ hθ f hf
    rw [eval_pi, bttMem_valSet] at hf ⊢
    rw [evalTransport_pi θ hph, mkFunVal_mem_semPiSet]
    intro z' hz'
    rw [hinv hθ hz']
    have hθs := hSymm θ hθ
    have hz'm : bttMem z' (eval θ.env₂ v) :=
      (bttMem_iff_mem_unSetVal (hv.isSet θ.env₂ (ctxIso_sat hθ).2) z').mpr hz'
    have ham : bttMem (evalTransport θ.symm v z') (eval θ.env₁ v) := by
      have := hv.mapMem _ hθs z' (by simpa using hz'm); simpa using this
    have ha : evalTransport θ.symm v z' ∈ unSetVal (evalElem θ.env₁ v) :=
      (bttMem_iff_mem_unSetVal (hv.isSet θ.env₁ (ctxIso_sat hθ).1) _).mp ham
    have hfa : appVal f (evalTransport θ.symm v z') ∈
        unSetVal (evalElem (Env.cons (evalTransport θ.symm v z') θ.env₁) w) :=
      appVal_mem_of_mem_semPiSet hf ha
    have hfam : bttMem (appVal f (evalTransport θ.symm v z'))
        (eval (Env.cons (evalTransport θ.symm v z') θ.env₁) w) :=
      (bttMem_iff_mem_unSetVal (hw.isSet _ (sat_cons_decl.mpr ⟨(ctxIso_sat hθ).1, ham⟩)) _).mpr hfa
    have hr : evalTransport θ v (evalTransport θ.symm v z') = z' :=
      hv.symmRight _ hθ hθs z' hz'm
    have hcons' : CtxIso (.decl v :: Γ)
        (IsoEnv.cons (.fixed (evalTransport θ.symm v z') z') θ) := by
      have hc := hcons hθ ham; rwa [hr] at hc
    have hm := hw.mapMem _ hcons' _ (by simpa using hfam)
    exact (bttMem_iff_mem_unSetVal
      (hw.isSet _ (sat_cons_decl.mpr ⟨(ctxIso_sat hθ).2, hz'm⟩)) _).mp (by simpa using hm)
  · intro θ hθ hθs f hf
    rw [eval_pi, bttMem_valSet] at hf
    rw [evalTransport_pi θ hph, evalTransport_pi θ.symm hph]
    simp only [isoEnv_env₁_symm, isoEnv_env₂_symm]
    conv_rhs => rw [eq_mkFunVal_of_mem_semPiSet hf]
    apply mkFunVal_congr; intro a ha
    have ham : bttMem a (eval θ.env₁ v) :=
      (bttMem_iff_mem_unSetVal (hv.isSet θ.env₁ (ctxIso_sat hθ).1) a).mpr ha
    have ha'm : bttMem (evalTransport θ v a) (eval θ.env₂ v) := hv.mapMem _ hθ a ham
    have ha' : evalTransport θ v a ∈ unSetVal (evalElem θ.env₂ v) :=
      (bttMem_iff_mem_unSetVal (hv.isSet θ.env₂ (ctxIso_sat hθ).2) _).mp ha'm
    have hinvS : invOnSet (unSetVal (evalElem θ.env₂ v)) (evalTransport θ.symm v) a =
        evalTransport θ v a := by
      conv_lhs => rw [← hv.symmLeft _ hθ hθs a ham]
      refine invOnSet_apply ha' fun x hx y hy hxy ↦ ?_
      have hxm := (bttMem_iff_mem_unSetVal (hv.isSet θ.env₂ (ctxIso_sat hθ).2) x).mpr hx
      have hym := (bttMem_iff_mem_unSetVal (hv.isSet θ.env₂ (ctxIso_sat hθ).2) y).mpr hy
      rw [← hv.symmRight _ hθ hθs x hxm, ← hv.symmRight _ hθ hθs y hym, hxy]
    rw [hinvS, appVal_mkFunVal ha', hinv hθ ha', hv.symmLeft _ hθ hθs a ham]
    have hsym : IsoEnv.cons (.fixed (evalTransport θ v a) a) θ.symm =
        (IsoEnv.cons (.fixed a (evalTransport θ v a)) θ).symm := by funext k; cases k <;> rfl
    rw [hsym]
    have hfa : appVal f a ∈ unSetVal (evalElem (Env.cons a θ.env₁) w) :=
      appVal_mem_of_mem_semPiSet hf ha
    have hfam : bttMem (appVal f a) (eval (Env.cons a θ.env₁) w) :=
      (bttMem_iff_mem_unSetVal (hw.isSet _ (sat_cons_decl.mpr ⟨(ctxIso_sat hθ).1, ham⟩)) _).mpr hfa
    exact hw.symmLeft _ (hcons hθ ham) (hconsS hθ ham) (appVal f a) (by simpa using hfam)
  · intro θ hθ hθs f' hf'
    rw [eval_pi, bttMem_valSet] at hf'
    rw [evalTransport_pi θ.symm hph, evalTransport_pi θ hph]
    simp only [isoEnv_env₁_symm, isoEnv_env₂_symm]
    conv_rhs => rw [eq_mkFunVal_of_mem_semPiSet hf']
    apply mkFunVal_congr; intro a' ha'
    have ha'm : bttMem a' (eval θ.env₂ v) :=
      (bttMem_iff_mem_unSetVal (hv.isSet θ.env₂ (ctxIso_sat hθ).2) a').mpr ha'
    have ham : bttMem (evalTransport θ.symm v a') (eval θ.env₁ v) := by
      have := hv.mapMem _ hθs a' (by simpa using ha'm); simpa using this
    have ha : evalTransport θ.symm v a' ∈ unSetVal (evalElem θ.env₁ v) :=
      (bttMem_iff_mem_unSetVal (hv.isSet θ.env₁ (ctxIso_sat hθ).1) _).mp ham
    have hr : evalTransport θ v (evalTransport θ.symm v a') = a' :=
      hv.symmRight _ hθ hθs a' ha'm
    have hinvS : invOnSet (unSetVal (evalElem θ.env₂ v)) (evalTransport θ.symm v)
        (evalTransport θ.symm v a') = a' := by
      refine invOnSet_apply ha' fun x hx y hy hxy ↦ ?_
      have hxm := (bttMem_iff_mem_unSetVal (hv.isSet θ.env₂ (ctxIso_sat hθ).2) x).mpr hx
      have hym := (bttMem_iff_mem_unSetVal (hv.isSet θ.env₂ (ctxIso_sat hθ).2) y).mpr hy
      rw [← hv.symmRight _ hθ hθs x hxm, ← hv.symmRight _ hθ hθs y hym, hxy]
    rw [hinv hθ ha', appVal_mkFunVal ha, hinvS]
    have hcons' : IsoEnv.cons (.fixed (evalTransport θ.symm v a') a') θ =
        IsoEnv.cons (.fixed (evalTransport θ.symm v a')
          (evalTransport θ v (evalTransport θ.symm v a'))) θ := by rw [hr]
    have hsym : IsoEnv.cons (.fixed a' (evalTransport θ.symm v a')) θ.symm =
        (IsoEnv.cons (.fixed (evalTransport θ.symm v a') a') θ).symm := by
      funext k; cases k <;> rfl
    rw [hcons', hsym, hcons']
    have hfa' : appVal f' a' ∈ unSetVal (evalElem (Env.cons a' θ.env₂) w) :=
      appVal_mem_of_mem_semPiSet hf' ha'
    have hfa'm : bttMem (appVal f' a') (eval (Env.cons a' θ.env₂) w) :=
      (bttMem_iff_mem_unSetVal
        (hw.isSet _ (sat_cons_decl.mpr ⟨(ctxIso_sat hθ).2, ha'm⟩)) _).mpr hfa'
    exact hw.symmRight _ (hcons hθ ham) (hconsS hθ ham) (appVal f' a') (by simpa [hr] using hfa'm)
  · intro θ₁ θ₂ hθ₁ hθ₂ hθt hmid hsh f hf
    rw [eval_pi, bttMem_valSet] at hf
    rw [evalTransport_pi (θ₁.trans θ₂) hph, evalTransport_pi θ₁ hph, evalTransport_pi θ₂ hph]
    obtain ⟨he1, he2⟩ := isoEnv_env_trans hsh
    rw [he1, he2]
    apply mkFunVal_congr; intro z'' hz''
    have hz''m : bttMem z'' (eval θ₂.env₂ v) :=
      (bttMem_iff_mem_unSetVal (hv.isSet θ₂.env₂ (ctxIso_sat hθ₂).2) z'').mpr hz''
    have hθ₂s := hSymm θ₂ hθ₂
    have hθ₁s := hSymm θ₁ hθ₁
    have ha'm₂ : bttMem (evalTransport θ₂.symm v z'') (eval θ₂.env₁ v) := by
      have := hv.mapMem _ hθ₂s z'' (by simpa using hz''m); simpa using this
    have ha'm₁ : bttMem (evalTransport θ₂.symm v z'') (eval θ₁.env₂ v) := hmid.symm ▸ ha'm₂
    have ha'₁ : evalTransport θ₂.symm v z'' ∈ unSetVal (evalElem θ₁.env₂ v) :=
      (bttMem_iff_mem_unSetVal (hv.isSet θ₁.env₂ (ctxIso_sat hθ₁).2) _).mp ha'm₁
    have ham : bttMem (evalTransport θ₁.symm v (evalTransport θ₂.symm v z'')) (eval θ₁.env₁ v) := by
      have := hv.mapMem _ hθ₁s _ (by simpa using ha'm₁); simpa using this
    have ha : evalTransport θ₁.symm v (evalTransport θ₂.symm v z'') ∈
        unSetVal (evalElem θ₁.env₁ v) :=
      (bttMem_iff_mem_unSetVal (hv.isSet θ₁.env₁ (ctxIso_sat hθ₁).1) _).mp ham
    have hr1 : evalTransport θ₁ v (evalTransport θ₁.symm v (evalTransport θ₂.symm v z'')) =
        evalTransport θ₂.symm v z'' := hv.symmRight _ hθ₁ hθ₁s _ ha'm₁
    have hr2 : evalTransport θ₂ v (evalTransport θ₂.symm v z'') = z'' :=
      hv.symmRight _ hθ₂ hθ₂s z'' hz''m
    have hrt : evalTransport (θ₁.trans θ₂) v
        (evalTransport θ₁.symm v (evalTransport θ₂.symm v z'')) = z'' := by
      rw [hv.transEq _ _ hθ₁ hθ₂ hθt hmid hsh _ ham, hr1, hr2]
    have hinvT : invOnSet (unSetVal (evalElem θ₁.env₁ v)) (evalTransport (θ₁.trans θ₂) v) z'' =
        evalTransport θ₁.symm v (evalTransport θ₂.symm v z'') := by
      conv_lhs => rw [← hrt]
      refine invOnSet_apply ha fun x hx y hy hxy ↦ ?_
      have hxm := (bttMem_iff_mem_unSetVal (hv.isSet θ₁.env₁ (ctxIso_sat hθ₁).1) x).mpr hx
      have hym := (bttMem_iff_mem_unSetVal (hv.isSet θ₁.env₁ (ctxIso_sat hθ₁).1) y).mpr hy
      rw [hv.transEq _ _ hθ₁ hθ₂ hθt hmid hsh x hxm,
        hv.transEq _ _ hθ₁ hθ₂ hθt hmid hsh y hym] at hxy
      have h1x : bttMem (evalTransport θ₁ v x) (eval θ₂.env₁ v) :=
        hmid ▸ hv.mapMem _ hθ₁ x hxm
      have h1y : bttMem (evalTransport θ₁ v y) (eval θ₂.env₁ v) :=
        hmid ▸ hv.mapMem _ hθ₁ y hym
      have hxy1 : evalTransport θ₁ v x = evalTransport θ₁ v y := by
        rw [← hv.symmLeft _ hθ₂ hθ₂s _ h1x, ← hv.symmLeft _ hθ₂ hθ₂s _ h1y, hxy]
      rw [← hv.symmLeft _ hθ₁ hθ₁s x hxm, ← hv.symmLeft _ hθ₁ hθ₁s y hym, hxy1]
    rw [hinvT, hinv hθ₂ hz'']
    dsimp only
    rw [appVal_mkFunVal ha'₁, hinv hθ₁ ha'₁]
    set a := evalTransport θ₁.symm v (evalTransport θ₂.symm v z'')
    set a' := evalTransport θ₂.symm v z''
    have hc1 : CtxIso (.decl v :: Γ) (IsoEnv.cons (.fixed a a') θ₁) := by
      have hc := hcons hθ₁ ham; rwa [hr1] at hc
    have hc2 : CtxIso (.decl v :: Γ) (IsoEnv.cons (.fixed a' z'') θ₂) := by
      have hc := hcons hθ₂ ha'm₂; rwa [hr2] at hc
    have hct : (IsoEnv.cons (.fixed a a') θ₁).trans (IsoEnv.cons (.fixed a' z'') θ₂) =
        IsoEnv.cons (.fixed a z'') (θ₁.trans θ₂) := by funext k; cases k <;> rfl
    have hctC : CtxIso (.decl v :: Γ)
        ((IsoEnv.cons (.fixed a a') θ₁).trans (IsoEnv.cons (.fixed a' z'') θ₂)) := by
      rw [hct]; have hc := hcons hθt (by rwa [he1]); rwa [hrt] at hc
    have hmid' : (IsoEnv.cons (.fixed a a') θ₁).env₂ = (IsoEnv.cons (.fixed a' z'') θ₂).env₁ := by
      simp [hmid]
    have hsh' : ∀ k, SameShape (IsoEnv.cons (.fixed a a') θ₁ k)
        (IsoEnv.cons (.fixed a' z'') θ₂ k) := by
      intro k; cases k with
      | zero => exact .fixed _ _ _ _
      | succ k => exact hsh k
    have hfa : appVal f a ∈ unSetVal (evalElem (Env.cons a θ₁.env₁) w) :=
      appVal_mem_of_mem_semPiSet hf ha
    have hfam : bttMem (appVal f a) (eval (Env.cons a θ₁.env₁) w) :=
      (bttMem_iff_mem_unSetVal (hw.isSet _ (sat_cons_decl.mpr ⟨(ctxIso_sat hθ₁).1, ham⟩)) _).mpr hfa
    rw [← hct]
    exact hw.transEq _ _ hc1 hc2 hctC hmid' hsh' (appVal f a) (by simpa using hfam)
  · intro θ hθ hid f hf
    rw [eval_pi, bttMem_valSet] at hf
    have heq : θ.env₁ = θ.env₂ := funext fun k ↦ isIdTree_val_eq (hid k)
    rw [evalTransport_pi θ hph, ← heq]
    conv_rhs => rw [eq_mkFunVal_of_mem_semPiSet hf]
    apply mkFunVal_congr; intro a ha
    have ham : bttMem a (eval θ.env₁ v) :=
      (bttMem_iff_mem_unSetVal (hv.isSet θ.env₁ (ctxIso_sat hθ).1) a).mpr ha
    have hinvId : invOnSet (unSetVal (evalElem θ.env₁ v)) (evalTransport θ v) a = a := by
      conv_lhs => rw [← hv.idEq _ hθ hid a ham]
      refine invOnSet_apply ha fun x hx y hy hxy ↦ ?_
      have hxm := (bttMem_iff_mem_unSetVal (hv.isSet θ.env₁ (ctxIso_sat hθ).1) x).mpr hx
      have hym := (bttMem_iff_mem_unSetVal (hv.isSet θ.env₁ (ctxIso_sat hθ).1) y).mpr hy
      rw [hv.idEq _ hθ hid x hxm, hv.idEq _ hθ hid y hym] at hxy; exact hxy
    rw [hinvId]
    have hc : CtxIso (.decl v :: Γ) (IsoEnv.cons (.fixed a a) θ) := by
      have := hcons hθ ham; rwa [hv.idEq _ hθ hid a ham] at this
    have hid' : ∀ k, IsIdTree (IsoEnv.cons (.fixed a a) θ k) := by
      intro k; cases k with
      | zero => exact .fixed a
      | succ k => exact hid k
    have hfa : appVal f a ∈ unSetVal (evalElem (Env.cons a θ.env₁) w) :=
      appVal_mem_of_mem_semPiSet hf ha
    have hfam : bttMem (appVal f a) (eval (Env.cons a θ.env₁) w) :=
      (bttMem_iff_mem_unSetVal (hw.isSet _ (sat_cons_decl.mpr ⟨(ctxIso_sat hθ).1, ham⟩)) _).mpr hfa
    dsimp only
    exact hw.idEq _ hc hid' (appVal f a) (by simpa using hfam)
  · intro ρ hρ f hf
    rw [eval_pi, bttMem_valSet] at hf
    rw [evalTransport_pi (IsoEnv.ofEnv ρ) hph, IsoEnv.env₁_ofEnv, IsoEnv.env₂_ofEnv]
    conv_rhs => rw [eq_mkFunVal_of_mem_semPiSet hf]
    apply mkFunVal_congr; intro a ha
    have ham : bttMem a (eval ρ v) := (bttMem_iff_mem_unSetVal (hv.isSet ρ hρ) a).mpr ha
    have hinvId : invOnSet (unSetVal (evalElem ρ v)) (evalTransport (IsoEnv.ofEnv ρ) v) a = a := by
      conv_lhs => rw [← hv.ofEnvEq ρ hρ a ham]
      refine invOnSet_apply ha fun x hx y hy hxy ↦ ?_
      have hxm := (bttMem_iff_mem_unSetVal (hv.isSet ρ hρ) x).mpr hx
      have hym := (bttMem_iff_mem_unSetVal (hv.isSet ρ hρ) y).mpr hy
      rw [hv.ofEnvEq ρ hρ x hxm, hv.ofEnvEq ρ hρ y hym] at hxy; exact hxy
    rw [hinvId]
    have hof : IsoEnv.cons (.fixed a a) (IsoEnv.ofEnv ρ) = IsoEnv.ofEnv (Env.cons a ρ) := by
      funext k; cases k <;> rfl
    dsimp only
    rw [hof]
    have hfa : appVal f a ∈ unSetVal (evalElem (Env.cons a ρ) w) :=
      appVal_mem_of_mem_semPiSet hf ha
    have hfam : bttMem (appVal f a) (eval (Env.cons a ρ) w) :=
      (bttMem_iff_mem_unSetVal (hw.isSet _ (sat_cons_decl.mpr ⟨hρ, ham⟩)) _).mpr hfa
    exact hw.ofEnvEq (Env.cons a ρ) (sat_cons_decl.mpr ⟨hρ, ham⟩) (appVal f a) hfam
  · intro B ρ _ f hf
    rw [eval_pi, bttMem_valSet] at hf
    obtain ⟨g, rfl, _⟩ := mem_semPiSet.mp hf
    exact ⟨noValSet_valFun g, fun _ ↦ valFun_ne_empty g⟩

/-- `GoodSet` for `.sub t φ` given `GoodSet Γ t` and parametricity of the Boolean predicate `φ`. -/
theorem goodSet_sub {Γ : Ctx} {t φ : Expr}
    (ht : GoodSet.{u} Γ t) (hnt : isClassShape t = false)
    (hφ : ∀ θ : IsoEnv.{u}, CtxIso (.decl t :: Γ) θ → eval θ.env₁ φ = eval θ.env₂ φ) :
    GoodSet.{u} Γ (.sub t φ) := by
  have htr : ∀ (θ : IsoEnv.{u}) (y : ZFSet.{u}),
      evalTransport θ (.sub t φ) y = evalTransport θ t y := fun θ y ↦ evalTransport_sub θ t φ y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ
    have hT := eval_eq_valSet_of_bttMem_semSett (ht.isSet ρ hρ)
    rw [evalElem_eq_toElem, eval_sub, hT, semSub_valSet]; simp
  · intro θ hθ y hy
    rw [eval_sub, bttMem_semSub] at hy ⊢
    rw [htr]
    refine ⟨ht.mapMem _ hθ y hy.1, ?_⟩
    have hc : CtxIso (.decl t :: Γ) (IsoEnv.cons (.fixed y (evalTransport θ t y)) θ) :=
      ctxIso_cons hθ ((typeIso_of_not_isClassShape hnt).mpr
        ⟨y, evalTransport θ t y, rfl, hy.1, ht.mapMem _ hθ y hy.1, rfl⟩)
    have heq := hφ _ hc
    simp only [IsoEnv.env₁_cons, IsoEnv.env₂_cons, isoTree_val₁_fixed, isoTree_val₂_fixed] at heq
    rw [← heq]; exact hy.2
  · intro θ hθ hθs y hy
    rw [eval_sub, bttMem_semSub] at hy
    rw [htr, htr]; exact ht.symmLeft _ hθ hθs y hy.1
  · intro θ hθ hθs y' hy'
    rw [eval_sub, bttMem_semSub] at hy'
    rw [htr, htr]; exact ht.symmRight _ hθ hθs y' hy'.1
  · intro θ₁ θ₂ hθ₁ hθ₂ hθt hmid hsh y hy
    rw [eval_sub, bttMem_semSub] at hy
    rw [htr, htr, htr]; exact ht.transEq _ _ hθ₁ hθ₂ hθt hmid hsh y hy.1
  · intro θ hθ hid y hy
    rw [eval_sub, bttMem_semSub] at hy
    rw [htr]; exact ht.idEq _ hθ hid y hy.1
  · intro ρ hρ y hy
    rw [eval_sub, bttMem_semSub] at hy
    rw [htr]; exact ht.ofEnvEq ρ hρ y hy.1
  · intro B ρ hfresh y hy
    rw [eval_sub, bttMem_semSub] at hy
    exact ht.freshNoValSet B ρ hfresh y hy.1

/-- `evalTransport` depends only on `projHead s`. -/
theorem evalTransport_eq_of_projHead_eq (θ : IsoEnv.{u}) {s t : Expr}
    (h : projHead s = projHead t) (y : ZFSet.{u}) :
    evalTransport θ s y = evalTransport θ t y := by
  cases hp : projHead t with
  | boolType => rw [evalTransport_boolType θ (h.trans hp), evalTransport_boolType θ hp]
  | setType => rw [evalTransport_setType θ (h.trans hp), evalTransport_setType θ hp]
  | sigma v w => rw [evalTransport_sigma θ (h.trans hp), evalTransport_sigma θ hp]
  | pi v w => rw [evalTransport_pi θ (h.trans hp), evalTransport_pi θ hp]
  | _ =>
    have hnot : projHead t ≠ .boolType ∧ projHead t ≠ .setType ∧
        (∀ v w, projHead t ≠ .sigma v w) ∧ (∀ v w, projHead t ≠ .pi v w) := by
      rw [hp]; exact ⟨Expr.noConfusion, Expr.noConfusion, fun _ _ ↦ Expr.noConfusion,
        fun _ _ ↦ Expr.noConfusion⟩
    rw [evalTransport_applyIsoProj θ h hnot, evalTransport_applyIsoProj θ rfl hnot]

/-- `GoodSet` transfers between expressions with identical `projHead` and equal `eval` on `Γ`. -/
theorem goodSet_of_projHead_eval_eq {Γ : Ctx} {s t : Expr}
    (hph : projHead s = projHead t)
    (hev : ∀ ρ : Env.{u}, Sat Γ ρ → eval ρ s = eval ρ t)
    (ht : GoodSet.{u} Γ t) : GoodSet.{u} Γ s := by
  have htr : ∀ (θ : IsoEnv.{u}) (y : ZFSet.{u}), evalTransport θ s y = evalTransport θ t y :=
    fun θ y ↦ evalTransport_eq_of_projHead_eq θ hph y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ; simp only [evalElem_eq_toElem, hev ρ hρ]; exact ht.isSet ρ hρ
  · intro θ hθ y hy
    rw [hev _ (ctxIso_sat hθ).1] at hy; rw [hev _ (ctxIso_sat hθ).2, htr]
    exact ht.mapMem _ hθ y hy
  · intro θ hθ hθs y hy
    rw [hev _ (ctxIso_sat hθ).1] at hy; rw [htr, htr]
    exact ht.symmLeft _ hθ hθs y hy
  · intro θ hθ hθs y' hy'
    rw [hev _ (ctxIso_sat hθ).2] at hy'; rw [htr, htr]
    exact ht.symmRight _ hθ hθs y' hy'
  · intro θ₁ θ₂ hθ₁ hθ₂ hθt hmid hsh y hy
    rw [hev _ (ctxIso_sat hθ₁).1] at hy; rw [htr, htr, htr]
    exact ht.transEq _ _ hθ₁ hθ₂ hθt hmid hsh y hy
  · intro θ hθ hid y hy
    rw [hev _ (ctxIso_sat hθ).1] at hy; rw [htr]
    exact ht.idEq _ hθ hid y hy
  · intro ρ hρ y hy
    rw [hev ρ hρ] at hy; rw [htr]
    exact ht.ofEnvEq ρ hρ y hy
  · intro B ρ hfresh y hy
    rw [hev ρ hfresh.1] at hy
    exact ht.freshNoValSet B ρ hfresh y hy

/-- Weakening `GoodSet` across a variable declaration `.decl σ :: Γ`. -/
theorem goodSet_weaken_decl {Γ : Ctx} {σ s : Expr} (hs : GoodSet.{u} Γ s) :
    GoodSet.{u} (.decl σ :: Γ) (shift 1 0 s) := by
  have htr : ∀ (θ : IsoEnv.{u}) (y : ZFSet.{u}),
      evalTransport θ (shift 1 0 s) y = evalTransport (fun k ↦ θ (k + 1)) s y := by
    intro θ y
    have hcons : IsoEnv.cons (θ 0) (fun k ↦ θ (k + 1)) = θ := by funext k; cases k <;> rfl
    conv_lhs => rw [← hcons]
    exact evalTransport_shift_one _ _ _ _
  have hev : ∀ (ρ : Env.{u}), eval ρ (shift 1 0 s) = eval ρ.tail s := by
    intro ρ
    have hcons : Env.cons (ρ 0) ρ.tail = ρ := by funext k; cases k <;> rfl
    conv_lhs => rw [← hcons]
    exact eval_shift_one _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ; simp only [evalElem_eq_toElem, hev]; exact hs.isSet ρ.tail hρ.1
  · intro θ hθ y hy
    rw [hev] at hy ⊢; rw [htr]
    exact hs.mapMem (fun k ↦ θ (k + 1)) hθ.1 y hy
  · intro θ hθ hθs y hy
    rw [hev] at hy; rw [htr, htr]
    exact hs.symmLeft (fun k ↦ θ (k + 1)) hθ.1 hθs.1 y hy
  · intro θ hθ hθs y' hy'
    rw [hev] at hy'; rw [htr, htr]
    exact hs.symmRight (fun k ↦ θ (k + 1)) hθ.1 hθs.1 y' hy'
  · intro θ₁ θ₂ hθ₁ hθ₂ hθt hmid hsh y hy
    rw [hev] at hy; rw [htr, htr, htr]
    exact hs.transEq (fun k ↦ θ₁ (k + 1)) (fun k ↦ θ₂ (k + 1)) hθ₁.1 hθ₂.1 hθt.1
      (funext fun k ↦ congrFun hmid (k + 1)) (fun k ↦ hsh (k + 1)) y hy
  · intro θ hθ hid y hy
    rw [hev] at hy; rw [htr]
    exact hs.idEq (fun k ↦ θ (k + 1)) hθ.1 (fun k ↦ hid (k + 1)) y hy
  · intro ρ hρ y hy
    rw [hev] at hy; rw [htr]
    exact hs.ofEnvEq ρ.tail hρ.1 y hy
  · intro B ρ hfresh y hy
    rw [hev] at hy
    have hft : FreshEnv Γ B ρ.tail := ⟨hfresh.1.1, fun i p hp z hz ↦ by
      have hp' := isSortPath_decl_succ (σ := σ) hp
      have he : evalElem ρ (applyProjPath p (.var (i + 1))) =
          evalElem ρ.tail (applyProjPath p (.var i)) := by
        rw [evalElem_applyProjPath, evalElem_applyProjPath]
        simp [Env.tail_at]
      exact hfresh.2 (i + 1) p hp' z (he.symm ▸ hz)⟩
    exact hs.freshNoValSet B ρ.tail hft y hy

/-- Weakening `GoodSet` across an assumption `.assume φ :: Γ`. -/
theorem goodSet_weaken_assume {Γ : Ctx} {φ s : Expr} (hs : GoodSet.{u} Γ s) :
    GoodSet.{u} (.assume φ :: Γ) s where
  isSet ρ hρ := hs.isSet ρ hρ.1
  mapMem θ hθ := hs.mapMem θ hθ.1
  symmLeft θ hθ hθs := hs.symmLeft θ hθ.1 hθs.1
  symmRight θ hθ hθs := hs.symmRight θ hθ.1 hθs.1
  transEq θ₁ θ₂ hθ₁ hθ₂ hθt := hs.transEq θ₁ θ₂ hθ₁.1 hθ₂.1 hθt.1
  idEq θ hθ := hs.idEq θ hθ.1
  ofEnvEq ρ hρ := hs.ofEnvEq ρ hρ.1
  freshNoValSet B ρ hfresh :=
    hs.freshNoValSet B ρ ⟨hfresh.1.1, fun i p hp ↦ hfresh.2 i p (isSortPath_assume hp)⟩

end GoodSetAlgebra

end

end Papers.arxiv_2104_08958
