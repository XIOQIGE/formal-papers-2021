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

public import Papers.arxiv_2104_08958.ParametricityLift

/-!
# Class Context Parametricity and Identity-Tree Replacement

This module extends `CtxParam` across class declarations (`Set`, class `S`, and class `Σ`),
establishes `isoOfTerm` agreement on variable projections, and proves `evalTransport` invariance
under replacing identity `IsoTree` slots by `.fixed`.

## Main definitions

- `ValidIsoTree`: inductive predicate asserting every `.sort A₁ A₂ f` leaf satisfies
  `f ∈ semBijSet A₁ A₂`.

## Main results

- `ctxParam_decl_setType`, `ctxParam_decl_sub`, `ctxParam_decl_sigma`: `CtxParam` closure under
  all three class-formation constructors.
- `isoOfTerm_eq_isoProj_of_typeIso`: `isoOfTerm` agrees with `isoProj` on any variable projection.
- `evalTransport_eq_of_replace_idTrees`: replacing `IsIdTree` slots with `.fixed` preserves
  `evalTransport` on every `SetShape`/`GoodSet` expression.

## References

- David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
  Isomorphism*, `arXiv:2104.08958`, Sections 3.1 and 4.1.
-/

namespace Papers.arxiv_2104_08958

universe u

public section

section ClassCtxParam

/-- Extending `CtxParam Γ` with a sort declaration `.decl .setType :: Γ`. -/
theorem ctxParam_decl_setType {Γ : Ctx} (hΓ : CtxParam.{u} Γ) :
    CtxParam.{u} (.decl .setType :: Γ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ ⟨h1, h2⟩
    refine ⟨hΓ.symm (fun k ↦ θ (k + 1)) h1, ?_⟩
    rw [typeIso_setType] at h2 ⊢
    obtain ⟨A₁, A₂, f, h0, hf⟩ := h2
    exact ⟨A₂, A₁, invBij A₁ A₂ f, by change (θ 0).symm = _; rw [h0]; rfl,
      invBij_mem_semBijSet hf⟩
  · intro θ₁ θ₂ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ hmid hsh
    let θ₁t : IsoEnv.{u} := fun k ↦ θ₁ (k + 1)
    let θ₂t : IsoEnv.{u} := fun k ↦ θ₂ (k + 1)
    have hmidT : θ₁t.env₂ = θ₂t.env₁ := funext fun k ↦ congrFun hmid (k + 1)
    refine ⟨hΓ.trans θ₁t θ₂t h1a h2a hmidT (fun k ↦ hsh (k + 1)), ?_⟩
    rw [typeIso_setType] at h1b h2b ⊢
    obtain ⟨A₁, A₂, f, h01, hf⟩ := h1b
    obtain ⟨B₁, B₂, g, h02, hg⟩ := h2b
    have hAB : A₂ = B₁ := by
      have h0 := congrFun hmid 0
      simpa [IsoEnv.env₁_at, IsoEnv.env₂_at, h01, h02] using h0
    subst hAB
    exact ⟨A₁, B₂, compBij A₁ f g, by change (θ₁ 0).trans (θ₂ 0) = _; rw [h01, h02]; rfl,
      compBij_mem_semBijSet hf hg⟩
  · intro ρ F ⟨hρt, hρ0⟩ hF
    rw [eval_setType, bttMem_semSett] at hρ0
    obtain ⟨A₀, hA₀⟩ := hρ0
    obtain ⟨θt, hθt, he1, hslots⟩ := hΓ.lift ρ.tail (fun i ↦ F (i + 1)) hρt (fun i ↦ hF (i + 1))
    let t₀ : IsoTree.{u} := .sort A₀ (F 0 [] A₀).1 (F 0 [] A₀).2
    refine ⟨IsoEnv.cons t₀ θt, ?_, ?_, ?_⟩
    · exact ctxIso_cons hθt (typeIso_setType.mpr ⟨A₀, (F 0 [] A₀).1, (F 0 [] A₀).2, rfl,
        hF 0 [] A₀⟩)
    · funext k; cases k with
      | zero => simpa [IsoEnv.env₁_at, t₀] using hA₀.symm
      | succ k => exact congrFun he1 k
    · intro i p hp
      cases i with
      | zero =>
        obtain ⟨σ, τ, hl, hw, _⟩ := hp
        simp only [lookupVar_cons_decl_zero, Option.some.injEq] at hl; subst hl
        cases p with
        | nil =>
          refine ⟨A₀, by simp [hA₀], ?_⟩
          simp [t₀]
        | cons d p => cases d <;> simp at hw
      | succ i =>
        obtain ⟨A, hA, htr⟩ := hslots i p (isSortPath_of_decl_succ hp)
        refine ⟨A, ?_, ?_⟩
        · rw [evalElem_applyProjPath]; rw [evalElem_applyProjPath] at hA
          simpa [Env.tail_at] using hA
        · rw [isoProj_applyProjPath]; rw [isoProj_applyProjPath] at htr
          simpa using htr
  · intro ρ ⟨hρt, hρ0⟩
    rw [eval_setType, bttMem_semSett] at hρ0
    obtain ⟨A₀, hA₀⟩ := hρ0
    obtain ⟨θt, hθt, he1, he2, hid⟩ := hΓ.idIso ρ.tail hρt
    refine ⟨IsoEnv.cons (.sort A₀ A₀ (idBij A₀)) θt, ?_, ?_, ?_, ?_⟩
    · exact ctxIso_cons hθt (typeIso_setType.mpr ⟨A₀, A₀, idBij A₀, rfl, idBij_mem_semBijSet A₀⟩)
    · funext k; cases k with
      | zero => simpa [IsoEnv.env₁_at] using hA₀.symm
      | succ k => exact congrFun he1 k
    · funext k; cases k with
      | zero => simpa [IsoEnv.env₂_at] using hA₀.symm
      | succ k => exact congrFun he2 k
    · intro k; cases k with
      | zero => exact .sort A₀
      | succ k => exact hid k

/-- Extending `CtxParam` across a class comprehension `.decl (.sub τ φ) :: Γ`. -/
theorem ctxParam_decl_sub {Γ : Ctx} {τ φ : Expr} (hΓτ : CtxParam.{u} (.decl τ :: Γ))
    (hcτ : isClassShape τ = true)
    (hφ : ∀ θ : IsoEnv.{u}, CtxIso (.decl τ :: Γ) θ → eval θ.env₁ φ = eval θ.env₂ φ) :
    CtxParam.{u} (.decl (.sub τ φ) :: Γ) := by
  have hcons_eq : ∀ (θ : IsoEnv.{u}),
      Env.cons (θ 0).val₁ (IsoEnv.env₁ (fun k ↦ θ (k + 1))) = θ.env₁ ∧
      Env.cons (θ 0).val₂ (IsoEnv.env₂ (fun k ↦ θ (k + 1))) = θ.env₂ := fun θ ↦
    ⟨funext fun k ↦ by cases k <;> rfl, funext fun k ↦ by cases k <;> rfl⟩
  have hsort_eq : ∀ i p, IsSortPath (.decl (.sub τ φ) :: Γ) i p →
      IsSortPath (.decl τ :: Γ) i p := by
    intro i p hp
    cases i with
    | zero =>
      obtain ⟨σ, τ', hl, hw, hst⟩ := hp
      simp only [lookupVar_cons_decl_zero, Option.some.injEq] at hl; subst hl
      cases p with
      | nil =>
        have h : shift 1 0 (τ.sub φ) = τ' := by simpa using hw
        subst h
        exact ⟨shift 1 0 τ, shift 1 0 τ, rfl, by simp, hst⟩
      | cons d p =>
        have hw' : walkClassType (d :: p) (shift 1 0 τ) = some τ' := by
          simpa [isClassShape_shift, hcτ] using hw
        exact ⟨shift 1 0 τ, τ', rfl, hw', hst⟩
    | succ i => exact isSortPath_decl_succ (isSortPath_of_decl_succ hp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ ⟨h1, h2⟩
    rw [typeIso_sub_of_isClassShape hcτ] at h2
    obtain ⟨hτ, hφ1, hφ2⟩ := h2
    have hs := hΓτ.symm θ ⟨h1, hτ⟩
    refine ⟨hs.1, (typeIso_sub_of_isClassShape hcτ).mpr ⟨hs.2, ?_, ?_⟩⟩
    · rw [(hcons_eq θ.symm).1, isoEnv_env₁_symm]; rw [(hcons_eq θ).2] at hφ2; exact hφ2
    · rw [(hcons_eq θ.symm).2, isoEnv_env₂_symm]; rw [(hcons_eq θ).1] at hφ1; exact hφ1
  · intro θ₁ θ₂ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩ hmid hsh
    rw [typeIso_sub_of_isClassShape hcτ] at h1b h2b
    have ht := hΓτ.trans θ₁ θ₂ ⟨h1a, h1b.1⟩ ⟨h2a, h2b.1⟩ hmid hsh
    refine ⟨ht.1, (typeIso_sub_of_isClassShape hcτ).mpr ⟨ht.2, ?_, ?_⟩⟩
    · rw [(hcons_eq _).1, (isoEnv_env_trans hsh).1]; rw [(hcons_eq θ₁).1] at h1b; exact h1b.2.1
    · rw [(hcons_eq _).2, (isoEnv_env_trans hsh).2]; rw [(hcons_eq θ₂).2] at h2b; exact h2b.2.2
  · intro ρ F ⟨hρt, hρ0⟩ hF
    rw [eval_sub, bttMem_semSub] at hρ0
    have hρ' : Sat (.decl τ :: Γ) ρ := ⟨hρt, hρ0.1⟩
    obtain ⟨θ, hθ, he1, hslots⟩ := hΓτ.lift ρ F hρ' hF
    have hφ1 : eval θ.env₁ φ = .elem (valBool true) := by
      rw [he1]; have hce : Env.cons (ρ 0) ρ.tail = ρ := funext fun k ↦ by cases k <;> rfl
      rw [← hce]; exact hρ0.2
    have hφ2 : eval θ.env₂ φ = .elem (valBool true) := (hφ θ hθ).symm.trans hφ1
    refine ⟨θ, ⟨hθ.1, (typeIso_sub_of_isClassShape hcτ).mpr
      ⟨hθ.2, (hcons_eq θ).1.symm ▸ hφ1, (hcons_eq θ).2.symm ▸ hφ2⟩⟩, he1,
      fun i p hp ↦ hslots i p (hsort_eq i p hp)⟩
  · intro ρ ⟨hρt, hρ0⟩
    rw [eval_sub, bttMem_semSub] at hρ0
    obtain ⟨θ, hθ, he1, he2, hid⟩ := hΓτ.idIso ρ ⟨hρt, hρ0.1⟩
    have hce : Env.cons (ρ 0) ρ.tail = ρ := funext fun k ↦ by cases k <;> rfl
    have hφρ : eval ρ φ = .elem (valBool true) := hce ▸ hρ0.2
    refine ⟨θ, ⟨hθ.1, (typeIso_sub_of_isClassShape hcτ).mpr
      ⟨hθ.2, (hcons_eq θ).1.symm ▸ he1.symm ▸ hφρ, (hcons_eq θ).2.symm ▸ he2.symm ▸ hφρ⟩⟩,
      he1, he2, hid⟩

/-- Extending `CtxParam` across a class dependent sum `.decl (.sigma τ γ) :: Γ` from
`CtxParam (.decl γ :: .decl τ :: Γ)`. -/
theorem ctxParam_decl_sigma {Γ : Ctx} {τ γ : Expr}
    (hΓγ : CtxParam.{u} (.decl γ :: .decl τ :: Γ))
    (hc : (isClassShape τ || isClassShape γ) = true) :
    CtxParam.{u} (.decl (.sigma τ γ) :: Γ) := by
  have toFlat : ∀ {θ : IsoEnv.{u}}, CtxIso (.decl (.sigma τ γ) :: Γ) θ →
      ∃ t₁ t₂, θ 0 = .pair t₁ t₂ ∧
        CtxIso (.decl γ :: .decl τ :: Γ) (IsoEnv.cons t₂ (IsoEnv.cons t₁ (fun k ↦ θ (k + 1)))) := by
    intro θ ⟨h1, h2⟩
    rw [typeIso_sigma_of_isClassShape hc] at h2
    obtain ⟨t₁, t₂, h0, ht₁, ht₂⟩ := h2
    exact ⟨t₁, t₂, h0, ctxIso_cons (ctxIso_cons h1 ht₁) ht₂⟩
  have fromFlat : ∀ {θ' : IsoEnv.{u}}, CtxIso (.decl γ :: .decl τ :: Γ) θ' →
      CtxIso (.decl (.sigma τ γ) :: Γ)
        (IsoEnv.cons (.pair (θ' 1) (θ' 0)) (fun k ↦ θ' (k + 2))) := by
    intro θ' ⟨⟨h1, h2⟩, h3⟩
    have hcons : IsoEnv.cons (θ' 1) (fun k ↦ θ' (k + 2)) = fun k ↦ θ' (k + 1) := by
      funext k; cases k <;> rfl
    exact ctxIso_cons h1 ((typeIso_sigma_of_isClassShape hc).mpr
      ⟨θ' 1, θ' 0, rfl, h2, hcons.symm ▸ h3⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ hθ
    obtain ⟨t₁, t₂, h0, hfl⟩ := toFlat hθ
    have hfls := hΓγ.symm _ hfl
    have heq : IsoEnv.cons
        (.pair ((IsoEnv.cons t₂ (IsoEnv.cons t₁ (fun k ↦ θ (k + 1)))).symm 1)
          ((IsoEnv.cons t₂ (IsoEnv.cons t₁ (fun k ↦ θ (k + 1)))).symm 0))
        (fun k ↦ (IsoEnv.cons t₂ (IsoEnv.cons t₁ (fun k ↦ θ (k + 1)))).symm (k + 2)) = θ.symm := by
      funext k; cases k with
      | zero => change .pair t₁.symm t₂.symm = (θ 0).symm; rw [h0]; rfl
      | succ k => rfl
    exact heq ▸ fromFlat hfls
  · intro θ₁ θ₂ hθ₁ hθ₂ hmid hsh
    obtain ⟨a₁, b₁, h01, hfl1⟩ := toFlat hθ₁
    obtain ⟨a₂, b₂, h02, hfl2⟩ := toFlat hθ₂
    have h0 := congrFun hmid 0
    simp only [IsoEnv.env₁_at, IsoEnv.env₂_at, h01, h02, isoTree_val₁_pair, isoTree_val₂_pair,
      valPair_inj] at h0
    have hmid' : (IsoEnv.cons b₁ (IsoEnv.cons a₁ (fun k ↦ θ₁ (k + 1)))).env₂ =
        (IsoEnv.cons b₂ (IsoEnv.cons a₂ (fun k ↦ θ₂ (k + 1)))).env₁ := by
      funext k; match k with
      | 0 => exact h0.2
      | 1 => exact h0.1
      | k + 2 => exact congrFun hmid (k + 1)
    have hsh0 := hsh 0
    rw [h01, h02] at hsh0
    cases hsh0 with
    | pair hsha hshb =>
      have hsh' : ∀ k, SameShape (IsoEnv.cons b₁ (IsoEnv.cons a₁ (fun k ↦ θ₁ (k + 1))) k)
          (IsoEnv.cons b₂ (IsoEnv.cons a₂ (fun k ↦ θ₂ (k + 1))) k) := by
        rintro (_ | _ | k)
        · exact hshb
        · exact hsha
        · exact hsh (k + 1)
      have hflt := hΓγ.trans _ _ hfl1 hfl2 hmid' hsh'
      have heq : IsoEnv.cons (.pair (a₁.trans a₂) (b₁.trans b₂))
          (fun k ↦ (θ₁ (k + 1)).trans (θ₂ (k + 1))) = θ₁.trans θ₂ := by
        funext k; cases k with
        | zero => change .pair (a₁.trans a₂) (b₁.trans b₂) = (θ₁ 0).trans (θ₂ 0); rw [h01, h02]; rfl
        | succ k => rfl
      exact heq ▸ fromFlat hflt
  · intro ρ F ⟨hρt, hρ0⟩ hF
    rw [eval_sigma, bttMem_semSigma] at hρ0
    obtain ⟨a, b, hρ0eq, ha, hb⟩ := hρ0
    let ρ' : Env.{u} := Env.cons b (Env.cons a ρ.tail)
    have hρ' : Sat (.decl γ :: .decl τ :: Γ) ρ' := ⟨⟨hρt, ha⟩, hb⟩
    let F' : ℕ → List Bool → ZFSet.{u} → ZFSet.{u} × ZFSet.{u} := fun i p A ↦
      match i with
      | 0 => F 0 (true :: p) A
      | 1 => F 0 (false :: p) A
      | i + 2 => F (i + 1) p A
    have hF' : ∀ i p A, (F' i p A).2 ∈ semBijSet A (F' i p A).1 := by
      intro i p A; match i with
      | 0 => exact hF 0 (true :: p) A
      | 1 => exact hF 0 (false :: p) A
      | i + 2 => exact hF (i + 1) p A
    obtain ⟨θ', hθ', he1', hslots'⟩ := hΓγ.lift ρ' F' hρ' hF'
    let θ : IsoEnv.{u} := IsoEnv.cons (.pair (θ' 1) (θ' 0)) (fun k ↦ θ' (k + 2))
    refine ⟨θ, fromFlat hθ', ?_, ?_⟩
    · funext k; cases k with
      | zero =>
        change valPair (θ' 1).val₁ (θ' 0).val₁ = ρ 0
        have h1 := congrFun he1' 1
        have h0 := congrFun he1' 0
        simp only [IsoEnv.env₁_at, ρ', Env.cons_zero, Env.cons_succ] at h0 h1
        rw [h1, h0, hρ0eq]
      | succ k =>
        have hk := congrFun he1' (k + 2)
        simpa [θ, IsoEnv.env₁_at, ρ', Env.tail_at] using hk
    · intro i p hp
      cases i with
      | zero =>
        obtain ⟨σ, τ', hl, hw, hst⟩ := hp
        simp only [lookupVar_cons_decl_zero, Option.some.injEq] at hl; subst hl
        cases p with
        | nil =>
          have h : shift 1 0 (τ.sigma γ) = τ' := by simpa using hw
          subst h
          simp at hst
        | cons d p =>
          cases d with
          | false =>
            have hw' : walkClassType p (shift 1 0 τ) = some τ' := by
              simpa [isClassShape_shift, hc] using hw
            have hp1 : IsSortPath (.decl γ :: .decl τ :: Γ) 1 p := by
              refine ⟨shift 1 0 (shift 1 0 τ), shift 1 (0 + p.count true) τ', ?_, ?_, ?_⟩
              · simp
              · rw [walkClassType_shift, hw']; rfl
              · rw [stripSub_shift, hst]; rfl
            obtain ⟨A, hA, htr⟩ := hslots' 1 p hp1
            refine ⟨A, ?_, ?_⟩
            · rw [evalElem_applyProjPath]; rw [evalElem_applyProjPath] at hA
              simpa [ρ', hρ0eq] using hA
            · rw [isoProj_applyProjPath]; rw [isoProj_applyProjPath] at htr
              simpa [θ, F'] using htr
          | true =>
            have hw' : walkClassType p (shift 1 1 γ) = some τ' := by
              simpa [isClassShape_shift, hc] using hw
            rw [walkClassType_shift] at hw'
            cases hw₀ : walkClassType p γ with
            | none => rw [hw₀] at hw'; cases hw'
            | some τ₀ =>
              rw [hw₀, Option.map_some, Option.some.injEq] at hw'; subst hw'
              rw [stripSub_shift] at hst
              have hst₀ : stripSub τ₀ = .setType := by
                cases h : stripSub τ₀ with
                | setType => rfl
                | _ => rw [h] at hst; cases hst
              have hp0 : IsSortPath (.decl γ :: .decl τ :: Γ) 0 p := by
                refine ⟨shift 1 0 γ, shift 1 (0 + p.count true) τ₀, rfl, ?_, ?_⟩
                · rw [walkClassType_shift, hw₀]; rfl
                · rw [stripSub_shift, hst₀]; rfl
              obtain ⟨A, hA, htr⟩ := hslots' 0 p hp0
              refine ⟨A, ?_, ?_⟩
              · rw [evalElem_applyProjPath]; rw [evalElem_applyProjPath] at hA
                simpa [ρ', hρ0eq] using hA
              · rw [isoProj_applyProjPath]; rw [isoProj_applyProjPath] at htr
                simpa [θ, F'] using htr
      | succ i =>
        have hp2 : IsSortPath (.decl γ :: .decl τ :: Γ) (i + 2) p :=
          isSortPath_decl_succ (isSortPath_decl_succ (isSortPath_of_decl_succ hp))
        obtain ⟨A, hA, htr⟩ := hslots' (i + 2) p hp2
        refine ⟨A, ?_, ?_⟩
        · rw [evalElem_applyProjPath]; rw [evalElem_applyProjPath] at hA
          simpa [ρ', Env.tail_at] using hA
        · rw [isoProj_applyProjPath]; rw [isoProj_applyProjPath] at htr
          simpa [θ, F'] using htr
  · intro ρ ⟨hρt, hρ0⟩
    rw [eval_sigma, bttMem_semSigma] at hρ0
    obtain ⟨a, b, hρ0eq, ha, hb⟩ := hρ0
    let ρ' : Env.{u} := Env.cons b (Env.cons a ρ.tail)
    obtain ⟨θ', hθ', he1', he2', hid'⟩ := hΓγ.idIso ρ' ⟨⟨hρt, ha⟩, hb⟩
    let θ : IsoEnv.{u} := IsoEnv.cons (.pair (θ' 1) (θ' 0)) (fun k ↦ θ' (k + 2))
    refine ⟨θ, fromFlat hθ', ?_, ?_, ?_⟩
    · funext k; cases k with
      | zero =>
        change valPair (θ' 1).val₁ (θ' 0).val₁ = ρ 0
        have h1 := congrFun he1' 1; have h0 := congrFun he1' 0
        simp only [IsoEnv.env₁_at, ρ', Env.cons_zero, Env.cons_succ] at h0 h1
        rw [h1, h0, hρ0eq]
      | succ k => simpa [θ, IsoEnv.env₁_at, ρ', Env.tail_at] using congrFun he1' (k + 2)
    · funext k; cases k with
      | zero =>
        change valPair (θ' 1).val₂ (θ' 0).val₂ = ρ 0
        have h1 := congrFun he2' 1; have h0 := congrFun he2' 0
        simp only [IsoEnv.env₂_at, ρ', Env.cons_zero, Env.cons_succ] at h0 h1
        rw [h1, h0, hρ0eq]
      | succ k => simpa [θ, IsoEnv.env₂_at, ρ', Env.tail_at] using congrFun he2' (k + 2)
    · intro k; cases k with
      | zero => exact .pair (hid' 1) (hid' 0)
      | succ k => exact hid' (k + 2)

end ClassCtxParam

section LookupAndIdTreeReplacement

private lemma evalElem_applyProjPath_var_eq {θ : IsoEnv.{u}} {p : List Bool} {i : ℕ}
    {t : IsoTree.{u}} (htree : isoProj θ (applyProjPath p (.var i)) = t) :
    evalElem θ.env₁ (applyProjPath p (.var i)) = t.val₁ ∧
    evalElem θ.env₂ (applyProjPath p (.var i)) = t.val₂ := by
  constructor
  · rw [evalElem_applyProjPath]; simp only [evalElem_eq_toElem, eval_var, SemVal.toElem_elem]
    have := congrArg IsoTree.val₁ htree
    rw [isoProj_applyProjPath, isoProj_var, isoTree_val₁_followIsoTree] at this
    simpa [IsoEnv.env₁_at] using this
  · rw [evalElem_applyProjPath]; simp only [evalElem_eq_toElem, eval_var, SemVal.toElem_elem]
    have := congrArg IsoTree.val₂ htree
    rw [isoProj_applyProjPath, isoProj_var, isoTree_val₂_followIsoTree] at this
    simpa [IsoEnv.env₂_at] using this

/-- Generalized `isoOfTerm = isoProj` on variable projections across arbitrary type environments. -/
theorem isoOfTerm_eq_isoProj_of_typeIso_gen :
    ∀ {σ : Expr} {θ θ' : IsoEnv.{u}} {p : List Bool} {i : ℕ},
    TypeIso θ' σ (isoProj θ (applyProjPath p (.var i))) →
    isoOfTerm θ (applyProjPath p (.var i)) σ = isoProj θ (applyProjPath p (.var i))
  | .setType, θ, _, p, i, ht => by
      rw [typeIso_setType] at ht
      obtain ⟨A₁, A₂, f, htree, hf⟩ := ht
      have hne := applyProjPath_var_ne_forms p i
      have hnot : applyProjPath p (.var i) ≠ .boolType ∧ applyProjPath p (.var i) ≠ .setType ∧
          (∀ v w, applyProjPath p (.var i) ≠ .sigma v w) ∧
          (∀ v w, applyProjPath p (.var i) ≠ .pi v w) :=
        ⟨hne.1, hne.2.1, hne.2.2.2.1, hne.2.2.2.2⟩
      obtain ⟨hv1, hv2⟩ := evalElem_applyProjPath_var_eq htree
      have hfun : mkFunVal A₁ (evalTransport θ (applyProjPath p (.var i))) =
          mkFunVal A₁ (appVal f) :=
        mkFunVal_congr fun y _ ↦ evalTransport_sort θ (projHead_applyProjPath_var p i) hnot htree y
      rw [htree]
      simp [hv1, hv2, unSetVal_valSet, hfun, ← eq_mkFunVal_of_mem_semPiSet (mem_semBijSet.mp hf).1]
  | .sub τ φ, θ, _, p, i, ht => by
      by_cases hc : isClassShape τ = true
      · rw [typeIso_sub_of_isClassShape hc] at ht
        rw [← isoOfTerm_eq_isoProj_of_typeIso_gen ht.1]
        simp [hc]
      · have hnf : isClassShape (.sub τ φ) = false := Bool.eq_false_iff.mpr hc
        rw [isoOfTerm_of_not_isClassShape hnf]
        rw [typeIso_of_not_isClassShape hnf] at ht
        obtain ⟨v₁, v₂, htree, _, _, _⟩ := ht
        obtain ⟨hv1, hv2⟩ := evalElem_applyProjPath_var_eq htree
        rw [htree, hv1, hv2]; rfl
  | .sigma τ γ, θ, θ', p, i, ht => by
      by_cases hc : (isClassShape τ || isClassShape γ) = true
      · rw [typeIso_sigma_of_isClassShape hc] at ht
        obtain ⟨t₁, t₂, htree, ht₁, ht₂⟩ := ht
        have app_snoc : ∀ (q : List Bool) (e : Expr) (d : Bool),
            applyProjPath (q ++ [d]) e =
              if d then .snd (applyProjPath q e) else .fst (applyProjPath q e) := by
          intro q; induction q with
          | nil => intro e d; cases d <;> rfl
          | cons b q ih => intro e d; cases b <;> exact ih _ d
        have hfst_p : .fst (applyProjPath p (.var i)) = applyProjPath (p ++ [false]) (.var i) := by
          rw [app_snoc]; rfl
        have hsnd_p : .snd (applyProjPath p (.var i)) = applyProjPath (p ++ [true]) (.var i) := by
          rw [app_snoc]; rfl
        have h1 : isoOfTerm θ (.fst (applyProjPath p (.var i))) τ = t₁ := by
          have ht₁' : TypeIso θ' τ (isoProj θ (applyProjPath (p ++ [false]) (.var i))) := by
            rw [← hfst_p, isoProj_fst, htree]; exact ht₁
          have := isoOfTerm_eq_isoProj_of_typeIso_gen ht₁'
          rw [← hfst_p, isoProj_fst, htree] at this
          simpa using this
        have h2 : isoOfTerm θ (.snd (applyProjPath p (.var i))) γ = t₂ := by
          have ht₂' : TypeIso (IsoEnv.cons t₁ θ') γ
              (isoProj θ (applyProjPath (p ++ [true]) (.var i))) := by
            rw [← hsnd_p, isoProj_snd, htree]; exact ht₂
          have := isoOfTerm_eq_isoProj_of_typeIso_gen ht₂'
          rw [← hsnd_p, isoProj_snd, htree] at this
          simpa using this
        simp [hc, ↓reduceIte, h1, h2, htree]
      · have hnf : isClassShape (.sigma τ γ) = false := Bool.eq_false_iff.mpr hc
        rw [isoOfTerm_of_not_isClassShape hnf]
        rw [typeIso_of_not_isClassShape hnf] at ht
        obtain ⟨v₁, v₂, htree, _, _, _⟩ := ht
        obtain ⟨hv1, hv2⟩ := evalElem_applyProjPath_var_eq htree
        rw [htree, hv1, hv2]; rfl
  | .var _, θ, _, p, i, ht | .boolType, θ, _, p, i, ht | .boolLit _, θ, _, p, i, ht
  | .pair _ _, θ, _, p, i, ht | .fst _, θ, _, p, i, ht | .snd _, θ, _, p, i, ht
  | .pi _ _, θ, _, p, i, ht | .lam _ _, θ, _, p, i, ht | .app _ _, θ, _, p, i, ht
  | .eq _ _, θ, _, p, i, ht | .isoEq _ _ _, θ, _, p, i, ht | .forallE _ _, θ, _, p, i, ht
  | .existsE _ _, θ, _, p, i, ht | .notE _, θ, _, p, i, ht | .orE _ _, θ, _, p, i, ht
  | .andE _ _, θ, _, p, i, ht | .impE _ _, θ, _, p, i, ht | .iffE _ _, θ, _, p, i, ht
  | .theE _ _, θ, _, p, i, ht => by
      rw [isoOfTerm_of_not_isClassShape rfl]
      rw [typeIso_of_not_isClassShape rfl] at ht
      obtain ⟨v₁, v₂, htree, _, _, _⟩ := ht
      obtain ⟨hv1, hv2⟩ := evalElem_applyProjPath_var_eq htree
      rw [htree, hv1, hv2]; rfl

/-- On any variable projection `applyProjPath p (.var i)` whose `isoProj` satisfies `TypeIso θ σ`,
`isoOfTerm` reproduces `isoProj` identically. -/
theorem isoOfTerm_eq_isoProj_of_typeIso {σ : Expr} {θ : IsoEnv.{u}} {p : List Bool} {i : ℕ}
    (ht : TypeIso θ σ (isoProj θ (applyProjPath p (.var i)))) :
    isoOfTerm θ (applyProjPath p (.var i)) σ = isoProj θ (applyProjPath p (.var i)) :=
  isoOfTerm_eq_isoProj_of_typeIso_gen ht

/-- An `IsoTree` is valid when every `.sort A₁ A₂ f` leaf has `f ∈ semBijSet A₁ A₂`. -/
inductive ValidIsoTree : IsoTree.{u} → Prop where
  /-- Fixed values are always valid. -/
  | fixed (v₁ v₂ : ZFSet.{u}) : ValidIsoTree (.fixed v₁ v₂)
  /-- Sort leaves must carry bijections `f ∈ semBijSet A₁ A₂`. -/
  | sort {A₁ A₂ f : ZFSet.{u}} : f ∈ semBijSet A₁ A₂ → ValidIsoTree (.sort A₁ A₂ f)
  /-- Pairs of valid trees are valid. -/
  | pair {a b : IsoTree.{u}} : ValidIsoTree a → ValidIsoTree b → ValidIsoTree (.pair a b)

/-- Every `TypeIso θ σ t` produces a `ValidIsoTree t`. -/
theorem validIsoTree_of_typeIso : ∀ {σ : Expr} {θ : IsoEnv.{u}} {t : IsoTree.{u}},
    TypeIso θ σ t → ValidIsoTree t
  | .setType, _, _, ht => by
      rw [typeIso_setType] at ht
      obtain ⟨_, _, _, rfl, hf⟩ := ht; exact .sort hf
  | .sub τ φ, _, _, ht => by
      by_cases hc : isClassShape τ = true
      · rw [typeIso_sub_of_isClassShape hc] at ht; exact validIsoTree_of_typeIso ht.1
      · have hnf : isClassShape (.sub τ φ) = false := Bool.eq_false_iff.mpr hc
        rw [typeIso_of_not_isClassShape hnf] at ht
        obtain ⟨_, _, rfl, _, _, _⟩ := ht; exact .fixed _ _
  | .sigma τ γ, _, _, ht => by
      by_cases hc : (isClassShape τ || isClassShape γ) = true
      · rw [typeIso_sigma_of_isClassShape hc] at ht
        obtain ⟨_, _, rfl, h1, h2⟩ := ht
        exact .pair (validIsoTree_of_typeIso h1) (validIsoTree_of_typeIso h2)
      · have hnf : isClassShape (.sigma τ γ) = false := Bool.eq_false_iff.mpr hc
        rw [typeIso_of_not_isClassShape hnf] at ht
        obtain ⟨_, _, rfl, _, _, _⟩ := ht; exact .fixed _ _
  | .var _, _, _, ht | .boolType, _, _, ht | .boolLit _, _, _, ht | .pair _ _, _, _, ht
  | .fst _, _, _, ht | .snd _, _, _, ht | .pi _ _, _, _, ht | .lam _ _, _, _, ht
  | .app _ _, _, _, ht | .eq _ _, _, _, ht | .isoEq _ _ _, _, _, ht | .forallE _ _, _, _, ht
  | .existsE _ _, _, _, ht | .notE _, _, _, ht | .orE _ _, _, _, ht | .andE _ _, _, _, ht
  | .impE _ _, _, _, ht | .iffE _ _, _, _, ht | .theE _ _, _, _, ht => by
      rw [typeIso_of_not_isClassShape rfl] at ht
      obtain ⟨_, _, rfl, _, _, _⟩ := ht; exact .fixed _ _

/-- Every variable in a `CtxIso Γ θ` has a `ValidIsoTree` when every bound slot is valid
(specifically, for any `Γ` and `θ`, `CtxIso Γ θ` ensures all bound indices `k < numVars Γ` are
valid, and we use `TypeIso` directly for `k`). -/
theorem isIdTree_symm_trans_id_trans : ∀ {t t_id : IsoTree.{u}},
    ValidIsoTree t → IsIdTree t_id → SameShape t t_id → t.val₁ = t_id.val₁ →
    IsIdTree (t.symm.trans (t_id.trans t))
  | .fixed v₁ v₂, .fixed w₁ w₂, _, hid, _, hv => by
      cases hid
      simp only [IsoTree.val₁] at hv; subst hv
      change IsIdTree (.fixed v₂ v₂); exact .fixed v₂
  | .sort A₁ A₂ f, .sort B₁ B₂ g, .sort hf, hid, _, hv => by
      cases hid
      simp only [IsoTree.val₁, valSet_inj] at hv; subst hv
      change IsIdTree (.sort A₂ A₂ (compBij A₂ (invBij A₁ A₂ f) (compBij A₁ (idBij A₁) f)))
      have hcmp : compBij A₂ (invBij A₁ A₂ f) (compBij A₁ (idBij A₁) f) = idBij A₂ := by
        apply ext_semPiSet
          (mem_semBijSet.mp (compBij_mem_semBijSet (invBij_mem_semBijSet hf)
            (compBij_mem_semBijSet (idBij_mem_semBijSet A₁) hf))).1
          (mem_semBijSet.mp (idBij_mem_semBijSet A₂)).1
        intro y hy
        rw [appVal_compBij hy]
        have hx : appVal (invBij A₁ A₂ f) y ∈ A₁ :=
          appVal_mem_of_mem_semPiSet (mem_semBijSet.mp (invBij_mem_semBijSet hf)).1 hy
        rw [appVal_compBij hx, appVal_idBij hx, appVal_apply_invBij hf hy, appVal_idBij hy]
      rw [hcmp]; exact .sort A₂
  | .pair a b, .pair c d, .pair ha hb, .pair hc hd, .pair h1 h2, hv => by
      simp only [isoTree_val₁_pair, valPair_inj] at hv
      exact .pair (isIdTree_symm_trans_id_trans ha hc h1 hv.1)
        (isIdTree_symm_trans_id_trans hb hd h2 hv.2)
  | .fixed _ _, .sort _ _ _, _, _, hsh, _ | .fixed _ _, .pair _ _, _, _, hsh, _
  | .sort _ _ _, .fixed _ _, _, _, hsh, _ | .sort _ _ _, .pair _ _, _, _, hsh, _
  | .pair _ _, .fixed _ _, _, _, hsh, _ | .pair _ _, .sort _ _ _, _, _, hsh, _ => by cases hsh

/-- Replacing any subset of `IsIdTree` slots in a `CtxIso Γ θ₁` with `.fixed` leaves
`evalTransport` unchanged on every `SetShape` + `GoodSet` expression. -/
theorem evalTransport_eq_of_replace_idTrees :
    ∀ {Γ : Ctx} {s : Expr},
    SetShape.{u} Γ s → GoodSet.{u} Γ s → CtxParam.{u} Γ →
    ∀ {θ₁ θ₂ : IsoEnv.{u}} {y : ZFSet.{u}},
    CtxIso Γ θ₁ →
    (∀ k, θ₂ k = θ₁ k ∨ (IsIdTree (θ₁ k) ∧ θ₂ k = .fixed (θ₁ k).val₁ (θ₁ k).val₁)) →
    bttMem y (eval θ₁.env₁ s) →
    evalTransport θ₂ s y = evalTransport θ₁ s y := by
  intro Γ s sh
  induction sh with
  | @boolType Γ s hph =>
    intro _ _ θ₁ θ₂ y _ _ _
    rw [evalTransport_boolType θ₂ hph, evalTransport_boolType θ₁ hph]
  | @sortPath Γ s i p hph hp =>
    intro gs _ θ₁ θ₂ y hθ₁ hrep hy
    have hne := applyProjPath_var_ne_forms p i
    have hnot : applyProjPath p (.var i) ≠ .boolType ∧ applyProjPath p (.var i) ≠ .setType ∧
        (∀ v w, applyProjPath p (.var i) ≠ .sigma v w) ∧
        (∀ v w, applyProjPath p (.var i) ≠ .pi v w) :=
      ⟨hne.1, hne.2.1, hne.2.2.2.1, hne.2.2.2.2⟩
    obtain ⟨A₁, A₂, f, htree, _, hv1, _⟩ := ctxIso_sort_of_isSortPath hθ₁ hp
    rcases hrep i with heq | ⟨hid, hfix⟩
    · have htree₂ : isoProj θ₂ (applyProjPath p (.var i)) = .sort A₁ A₂ f := by
        rw [isoProj_applyProjPath, isoProj_var] at htree ⊢; rwa [heq]
      rw [evalTransport_sort θ₂ hph hnot htree₂, evalTransport_sort θ₁ hph hnot htree]
    · have hidP : IsIdTree (followIsoTree p (θ₁ i)) := isIdTree_followIsoTree p hid
      rw [isoProj_applyProjPath, isoProj_var] at htree
      rw [htree] at hidP
      cases hidP
      have hfixP : ∀ (q : List Bool) (v : ZFSet.{u}),
          ∃ w, followIsoTree q (.fixed v v) = .fixed w w := by
        intro q; induction q with
        | nil => intro v; exact ⟨v, rfl⟩
        | cons d q ih => intro v; cases d <;> exact ih _
      obtain ⟨w, hw⟩ := hfixP p (θ₁ i).val₁
      have hnotS : ∀ B₁ B₂ g, isoProj θ₂ (applyProjPath p (.var i)) ≠ .sort B₁ B₂ g := by
        intro B₁ B₂ g hs
        rw [isoProj_applyProjPath, isoProj_var, hfix, hw] at hs; cases hs
      rw [evalTransport_sort θ₁ hph hnot (by simpa [isoProj_applyProjPath] using htree),
        evalTransport_applyIsoProj θ₂ hph hnot, applyIsoProj_of_not_sort hnotS]
      have hyu : y ∈ A₁ := by
        have hm := hph ▸ mem_unSetVal_projHead θ₁.env₁ s
          ((bttMem_iff_mem_unSetVal (gs.isSet _ (ctxIso_sat hθ₁).1) y).mp hy)
        rwa [hv1, unSetVal_valSet] at hm
      exact (appVal_idBij hyu).symm
  | @sigma Γ s v w hph hnv hnw gv gw sv sw _ _ ihv ihw =>
    intro gs hParam θ₁ θ₂ y hθ₁ hrep hy
    have hgs := goodSet_sigma gv gw hnv hnw
    have hym : bttMem y (eval θ₁.env₁ (.sigma v w)) :=
      (bttMem_iff_mem_unSetVal (hgs.isSet _ (ctxIso_sat hθ₁).1) y).mpr
        (hph ▸ mem_unSetVal_projHead _ s
          ((bttMem_iff_mem_unSetVal (gs.isSet _ (ctxIso_sat hθ₁).1) y).mp hy))
    rw [eval_sigma, bttMem_semSigma] at hym
    obtain ⟨a, b, rfl, ha, hb⟩ := hym
    have hfst := ihv gv hParam hθ₁ hrep ha
    set a' := evalTransport θ₁ v a
    have hθ₁' : CtxIso (.decl v :: Γ) (IsoEnv.cons (.fixed a a') θ₁) :=
      ctxIso_cons hθ₁ ((typeIso_of_not_isClassShape hnv).mpr ⟨a, a', rfl, ha,
        gv.mapMem _ hθ₁ a ha, rfl⟩)
    have hrep' : ∀ k, IsoEnv.cons (.fixed a a') θ₂ k = IsoEnv.cons (.fixed a a') θ₁ k ∨
        (IsIdTree (IsoEnv.cons (.fixed a a') θ₁ k) ∧
          IsoEnv.cons (.fixed a a') θ₂ k =
            .fixed (IsoEnv.cons (.fixed a a') θ₁ k).val₁
              (IsoEnv.cons (.fixed a a') θ₁ k).val₁) := by
      intro k; cases k with
      | zero => exact Or.inl rfl
      | succ k => exact hrep k
    have hsnd := ihw gw (ctxParam_decl_set hParam gv hnv) hθ₁' hrep' (by simpa using hb)
    rw [evalTransport_sigma θ₂ hph, evalTransport_sigma θ₁ hph,
      fstVal_valPair, sndVal_valPair, hfst]
    exact congrArg (valPair a') hsnd
  | @pi Γ s v w hph hnv gv gw _ _ _ _ ihv ihw =>
    intro gs hParam θ₁ θ₂ y hθ₁ hrep hy
    have he1 : θ₂.env₁ = θ₁.env₁ := funext fun k ↦ by
      rcases hrep k with heq | ⟨_, hfix⟩
      · simp [IsoEnv.env₁_at, heq]
      · simp [IsoEnv.env₁_at, hfix]
    have he2 : θ₂.env₂ = θ₁.env₂ := funext fun k ↦ by
      rcases hrep k with heq | ⟨hid, hfix⟩
      · simp [IsoEnv.env₂_at, heq]
      · simp [IsoEnv.env₂_at, hfix, isIdTree_val_eq hid]
    have hgs := goodSet_pi gv gw hnv hParam.symm
    have hym : bttMem y (eval θ₁.env₁ (.pi v w)) :=
      (bttMem_iff_mem_unSetVal (hgs.isSet _ (ctxIso_sat hθ₁).1) y).mpr
        (hph ▸ mem_unSetVal_projHead _ s
          ((bttMem_iff_mem_unSetVal (gs.isSet _ (ctxIso_sat hθ₁).1) y).mp hy))
    rw [eval_pi, bttMem_valSet] at hym
    rw [evalTransport_pi θ₂ hph, evalTransport_pi θ₁ hph, he1, he2]
    apply mkFunVal_congr
    intro z' hz'
    have hθ₁s := hParam.symm _ hθ₁
    have hz'm : bttMem z' (eval θ₁.env₂ v) :=
      (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hθ₁).2) z').mpr hz'
    have ham : bttMem (evalTransport θ₁.symm v z') (eval θ₁.env₁ v) := by
      have := gv.mapMem _ hθ₁s z' (by simpa using hz'm); simpa using this
    have ha : evalTransport θ₁.symm v z' ∈ unSetVal (evalElem θ₁.env₁ v) :=
      (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hθ₁).1) _).mp ham
    set a := evalTransport θ₁.symm v z'
    have htr_z' : evalTransport θ₁ v a = z' := gv.symmRight _ hθ₁ hθ₁s z' hz'm
    have hdom_eq : ∀ x ∈ unSetVal (evalElem θ₁.env₁ v),
        evalTransport θ₂ v x = evalTransport θ₁ v x := fun x hx ↦
      ihv gv hParam hθ₁ hrep ((bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hθ₁).1) x).mpr hx)
    have hinv₂ : invOnSet (unSetVal (evalElem θ₁.env₁ v)) (evalTransport θ₂ v) z' = a := by
      rw [← htr_z', ← hdom_eq a ha]
      refine invOnSet_apply ha fun x hx y hy hxy ↦ ?_
      rw [hdom_eq x hx, hdom_eq y hy] at hxy
      have hxm := (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hθ₁).1) x).mpr hx
      have hym := (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hθ₁).1) y).mpr hy
      rw [← gv.symmLeft _ hθ₁ hθ₁s x hxm, ← gv.symmLeft _ hθ₁ hθ₁s y hym, hxy]
    have hinv₁ : invOnSet (unSetVal (evalElem θ₁.env₁ v)) (evalTransport θ₁ v) z' = a := by
      rw [← htr_z']
      refine invOnSet_apply ha fun x hx y hy hxy ↦ ?_
      have hxm := (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hθ₁).1) x).mpr hx
      have hym := (bttMem_iff_mem_unSetVal (gv.isSet _ (ctxIso_sat hθ₁).1) y).mpr hy
      rw [← gv.symmLeft _ hθ₁ hθ₁s x hxm, ← gv.symmLeft _ hθ₁ hθ₁s y hym, hxy]
    dsimp only
    rw [hinv₂, hinv₁]
    have hθ₁' : CtxIso (.decl v :: Γ) (IsoEnv.cons (.fixed a z') θ₁) := by
      have hc := ctxIso_cons hθ₁ ((typeIso_of_not_isClassShape hnv).mpr
        ⟨a, evalTransport θ₁ v a, rfl, ham, gv.mapMem _ hθ₁ a ham, rfl⟩)
      rwa [htr_z'] at hc
    have hrep' : ∀ k, IsoEnv.cons (.fixed a z') θ₂ k = IsoEnv.cons (.fixed a z') θ₁ k ∨
        (IsIdTree (IsoEnv.cons (.fixed a z') θ₁ k) ∧
          IsoEnv.cons (.fixed a z') θ₂ k =
            .fixed (IsoEnv.cons (.fixed a z') θ₁ k).val₁
              (IsoEnv.cons (.fixed a z') θ₁ k).val₁) := by
      intro k; cases k with
      | zero => exact Or.inl rfl
      | succ k => exact hrep k
    have hfa := appVal_mem_of_mem_semPiSet hym ha
    have hfam : bttMem (appVal y a) (eval (IsoEnv.cons (.fixed a z') θ₁).env₁ w) := by
      simpa using (bttMem_iff_mem_unSetVal
        (gw.isSet _ (sat_cons_decl.mpr ⟨(ctxIso_sat hθ₁).1, ham⟩)) _).mpr hfa
    exact ihw gw (ctxParam_decl_set hParam gv hnv) hθ₁' hrep' hfam
  | emptyCtx h => intro _ _ _ _ _ hθ₁ _ _; exact False.elim (h _ (ctxIso_sat hθ₁).1)

end LookupAndIdTreeReplacement

end

end Papers.arxiv_2104_08958
