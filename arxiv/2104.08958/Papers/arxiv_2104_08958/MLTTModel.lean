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

public import Papers.arxiv_2104_08958.MLTTModelJ

/-!
# Section 4.3: BTT as a Model of Martin-Löf Type Theory (General `U_i` `J` and Expressibility)

Completes Section 4.3 of McAllester (2021) (`main.tex:973-1037`), building on `MLTTModelBase`
and `MLTTModelJ`:

- Semantic `jPrimeSem` and `jOpSem` for arbitrary `U_i`-valued families `τ : U_i` (both sets AND
  classes, `main.tex:981-998, 1018-1024`), with soundness (`soundness_jPrime_type`,
  `soundness_jOp_type`), agreement with `jPrimeExpr` on sets (`jPrimeSem_eq_jPrimeExpr`), and
  MLTT β-reduction (`jOpSem_refl_eq`).
- Reverse expressibility:
  - `jPrime_from_j`: expressing `J'` in terms of `J` (`main.tex:1035`).
  - `trans_from_jPrime`: expressing `Trans` in terms of `J'` (`main.tex:1030-1034`).
- Non-degenerate witness `mltt_j_group_witness` over `groupClass` and `z2GroupVal`.

## Main definitions

- `idIsoOf`, `jPrimeSem`, `jOpSem`: semantic `J'` and `J` for general `U_i` (set/class) families.
- `jArrowFamily`, `jArrowRefl`, `transFromJPrimeTau`: reverse-expressibility encodings.

## Main results

- `soundness_jPrime_type`, `soundness_jOp_type`, `jPrimeSem_eq_jPrimeExpr`, `jOpSem_refl_eq`:
  soundness and β-rule for general `U_i` (set or class) families (`main.tex:981-1025`).
- `jPrime_from_j`, `trans_from_jPrime`: mutual expressibility of `Trans`, `J'`, and `J`
  (`main.tex:1030-1035`).
- `mltt_j_group_witness`: unconditional non-degenerate witness on `ℤ/2ℤ`.

## References

- David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
  Isomorphism*, `arXiv:2104.08958`, Section 4.3.
-/

namespace Papers.arxiv_2104_08958

public section

universe u

section SemanticJForGeneralTypes

/-- Canonical identity context isomorphism for any `ρ` satisfying a well-formed context `Γ`. -/
noncomputable def idIsoOf (Γ : Ctx) (ρ : Env.{u}) : IsoEnv.{u} := by
  classical
  exact if h : ∃ θ : IsoEnv.{u}, CtxIso Γ θ ∧ θ.env₁ = ρ ∧ θ.env₂ = ρ ∧ ∀ k, IsIdTree (θ k) then
    Classical.choose h
  else
    IsoEnv.ofEnv ρ

private theorem idIsoOf_spec {Γ : Ctx} (hΓ : WfCtx.{u} Γ) {ρ : Env.{u}} (hρ : Sat Γ ρ) :
    CtxIso Γ (idIsoOf Γ ρ) ∧ (idIsoOf Γ ρ).env₁ = ρ ∧ (idIsoOf Γ ρ).env₂ = ρ ∧
    ∀ k, IsIdTree (idIsoOf Γ ρ k) := by
  classical
  have hex : ∃ θ : IsoEnv.{u}, CtxIso Γ θ ∧ θ.env₁ = ρ ∧ θ.env₂ = ρ ∧ ∀ k, IsIdTree (θ k) :=
    (wfCtx_ctxParam hΓ).idIso ρ hρ
  simp only [idIsoOf, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- **Semantic `J'` operator for arbitrary `U_i` type families `τ` (sets OR classes,
`main.tex:992-1024`)**: transports any `d ∈ τ[N, N, Refl(σ, N)]` to `τ[N, N', f]`. -/
noncomputable def jPrimeSem (Γ : Ctx) (σ N N' f τ : Expr) (ρ : Env.{u}) (d : ZFSet.{u}) :
    ZFSet.{u} :=
  let T := saTransformWF σ
  let A := evalElem ρ (.fst (subst0 N T.toSA))
  let X := evalElem ρ (.snd (subst0 N T.toSA))
  let A' := evalElem ρ (.fst (subst0 N' T.toSA))
  let X' := evalElem ρ (.snd (subst0 N' T.toSA))
  let fv := evalElem ρ f
  let rv := evalElem ρ (reflIsoExpr σ N)
  evalTransportType
    (IsoEnv.cons (.fixed (valPair X rv) (valPair X' fv))
      (IsoEnv.cons (IsoTree.ofSetPow T.sorts A A' fv) (idIsoOf Γ ρ)))
    (jGammaExpr σ N τ) d

/-- **Semantic `J` operator for arbitrary `U_i` type families `τ` (sets OR classes,
`main.tex:981-988, 1001`)**. -/
noncomputable def jOpSem (Γ : Ctx) (σ N N' f τ δ : Expr) (ρ : Env.{u}) : ZFSet.{u} :=
  jPrimeSem Γ σ N N' f τ ρ (evalElem ρ (subst0 N δ))

/-- **Soundness of Semantic `J'` for ALL `U_i` Type Families (Sets and Classes,
`main.tex:992-998, 1018-1024`)**:
For any well-formed type family `Γ; n:σ; n':σ; g:Id(σ, n, n') ⊨ τ : U_i` (set OR class),
`jPrimeSem` maps every `d ∈ τ[N, N, Refl(σ, N)]` into `τ[N, N', f]`. -/
theorem soundness_jPrime_type {Γ : Ctx} {σ N N' f τ : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hN' : HasType.{u} Γ N' σ)
    (hf : HasType.{u} Γ f (idExpr σ N N')) (hτ : IsType.{u} (jCtx Γ σ) τ)
    {ρ : Env.{u}} (hρ : Sat Γ ρ) {d : ZFSet.{u}}
    (hd : bttMem d (eval ρ (subst3 τ N N (reflIsoExpr σ N)))) :
    bttMem (jPrimeSem Γ σ N N' f τ ρ d) (eval ρ (subst3 τ N N' f)) := by
  set T := saTransformWF σ
  set A := Expr.fst (subst0 N T.toSA)
  set X := Expr.snd (subst0 N T.toSA)
  set A' := Expr.fst (subst0 N' T.toSA)
  set X' := Expr.snd (subst0 N' T.toSA)
  obtain ⟨_, hA, _, _⟩ := hasType_sa_comps hσ hN
  obtain ⟨_, hA', _, _⟩ := hasType_sa_comps hσ hN'
  obtain ⟨hη, hp1, hp2, htr⟩ := hasType_jEtaExpr_and_transport hσ hN hN' hf
  obtain ⟨hγ, hγ_ev⟩ := isType_jGammaExpr_and_eval hσ hN hτ
  obtain ⟨hθ_id, he1, he2, hid⟩ := idIsoOf_spec hN.1 hρ
  have hfm := (bttMem_eval_idExpr hσ hN hN' hρ (evalElem ρ f)).mp (hf.2.2.2 ρ hρ)
  obtain ⟨htA, htv1, htv2⟩ := typeIso_ofSetPow_setPow T.sorts (idIsoOf Γ ρ)
    (evalElem ρ A) (evalElem ρ A') (evalElem ρ f)
    (he1.symm ▸ hA.2.2.2 ρ hρ) (he2.symm ▸ hA'.2.2.2 ρ hρ) hfm.1
  have hnη := isClassShape_false_of_bttMem_setType (hη.2.2.2 (Env.cons (evalElem ρ A) ρ)
    (sat_cons_decl.mpr ⟨hρ, hA.2.2.2 ρ hρ⟩))
  have hθJ : CtxIso (.decl (jEtaExpr σ N) :: .decl (setPow T.sorts) :: Γ)
      (IsoEnv.cons (.fixed (valPair (evalElem ρ X) (evalElem ρ (reflIsoExpr σ N)))
        (valPair (evalElem ρ X') (evalElem ρ f)))
        (IsoEnv.cons (IsoTree.ofSetPow T.sorts (evalElem ρ A) (evalElem ρ A') (evalElem ρ f))
          (idIsoOf Γ ρ))) := by
    refine ctxIso_cons (ctxIso_cons hθ_id htA) ((typeIso_of_not_isClassShape hnη).mpr
      ⟨_, _, rfl, ?_, ?_, ?_⟩)
    · have hm := hp1.2.2.2 ρ hρ
      rw [eval_subst0_of_wf (Or.inr (isClass_setPow hσ.1 T.sorts)) hA hη.2.1 hρ] at hm
      rw [IsoEnv.env₁_cons, htv1, he1]
      simpa [A, X, T] using hm
    · have hm := hp2.2.2.2 ρ hρ
      rw [eval_subst0_of_wf (Or.inr (isClass_setPow hσ.1 T.sorts)) hA' hη.2.1 hρ] at hm
      rw [IsoEnv.env₂_cons, htv2, he2]
      simpa [A', X', T] using hm
    · simpa [A, X, A', X', T] using
        htr ρ hρ (idIsoOf Γ ρ) hθ_id he1 he2 hid
  have hd1 : bttMem d (eval (IsoEnv.cons (.fixed (valPair (evalElem ρ X)
      (evalElem ρ (reflIsoExpr σ N))) (valPair (evalElem ρ X') (evalElem ρ f)))
      (IsoEnv.cons (IsoTree.ofSetPow T.sorts (evalElem ρ A) (evalElem ρ A') (evalElem ρ f))
        (idIsoOf Γ ρ))).env₁ (jGammaExpr σ N τ)) := by
    have hev := hγ_ev N (reflIsoExpr σ N) hN (hasType_reflIsoExpr hσ hN) ρ hρ
    rw [IsoEnv.env₁_cons, isoTree_val₁_fixed, IsoEnv.env₁_cons, htv1, he1]
    have hp_eq : valPair (evalElem ρ X) (evalElem ρ (reflIsoExpr σ N)) =
        evalElem ρ (.pair (.snd (subst0 N T.toSA)) (reflIsoExpr σ N)) := by
      simp [X]
    rw [hp_eq]
    change bttMem d (eval (Env.cons (evalElem ρ (.pair (.snd (subst0 N T.toSA)) (reflIsoExpr σ N)))
      (Env.cons (evalElem ρ (.fst (subst0 N T.toSA))) ρ)) (jGammaExpr σ N τ))
    rw [hev]; exact hd
  have hres := (typeIso_transportIsoTree hγ hθJ hd1).2.2
  have hev2 := hγ_ev N' f hN' hf ρ hρ
  rw [IsoEnv.env₂_cons, isoTree_val₂_fixed, IsoEnv.env₂_cons, htv2, he2] at hres
  have hp_eq2 : valPair (evalElem ρ X') (evalElem ρ f) =
      evalElem ρ (.pair (.snd (subst0 N' T.toSA)) f) := by
    simp [X']
  conv at hres => arg 2; rw [hp_eq2]
  change bttMem (jPrimeSem Γ σ N N' f τ ρ d)
    (eval (Env.cons (evalElem ρ (.pair (.snd (subst0 N' T.toSA)) f))
      (Env.cons (evalElem ρ (.fst (subst0 N' T.toSA))) ρ)) (jGammaExpr σ N τ)) at hres
  rwa [hev2] at hres

/-- **Soundness of Semantic `J` for ALL `U_i` Type Families (Sets and Classes,
`main.tex:981-988`)**. -/
theorem soundness_jOp_type {Γ : Ctx} {σ N N' f τ δ : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hN' : HasType.{u} Γ N' σ)
    (hf : HasType.{u} Γ f (idExpr σ N N')) (hτ : IsType.{u} (jCtx Γ σ) τ)
    (hδ : HasType.{u} (.decl σ :: Γ) δ (jReflTau σ τ))
    {ρ : Env.{u}} (hρ : Sat Γ ρ) :
    bttMem (jOpSem Γ σ N N' f τ δ ρ) (eval ρ (subst3 τ N N' f)) := by
  have hδN : HasType.{u} Γ (subst0 N δ) (subst3 τ N N (reflIsoExpr σ N)) := by
    simpa [subst0_jReflTau] using hasType_subst0 (Or.inr hσ) hN hδ
  exact soundness_jPrime_type hσ hN hN' hf hτ hρ (hδN.2.2.2 ρ hρ)

/-- **Agreement of `jPrimeSem` with Syntactic `jPrimeExpr` on Set Families**. -/
theorem jPrimeSem_eq_jPrimeExpr {Γ : Ctx} {σ N N' f τ : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hN' : HasType.{u} Γ N' σ)
    (hf : HasType.{u} Γ f (idExpr σ N N')) (hτ : HasType.{u} (jCtx Γ σ) τ .setType)
    {ρ : Env.{u}} (hρ : Sat Γ ρ) {d : ZFSet.{u}}
    (hd : bttMem d (eval ρ (subst3 τ N N (reflIsoExpr σ N)))) :
    jPrimeSem Γ σ N N' f τ ρ d = appVal (evalElem ρ (jPrimeExpr σ N N' f τ)) d := by
  obtain ⟨hθ_id, he1, he2, hid⟩ := idIsoOf_spec hN.1 hρ
  have hJp := soundness_jPrime_set hσ hN hN' hf hτ
  have hγ := hasType_jGammaExpr_set hσ hN hτ
  have hA := (hasType_sa_comps hσ hN).2.1
  have hp1 := (hasType_jEtaExpr_and_transport hσ hN hN (hasType_reflIsoExpr hσ hN)).2.1
  have hη := (hasType_jEtaExpr_and_transport hσ hN hN (hasType_reflIsoExpr hσ hN)).1
  have hnc : isClassShape (jGammaExpr σ N τ) = false :=
    isClassShape_false_of_bttMem_setType (hγ.2.2.2
      (Env.cons (evalElem ρ (.pair (.snd (subst0 N (saTransformWF σ).toSA)) (reflIsoExpr σ N)))
        (Env.cons (evalElem ρ (.fst (subst0 N (saTransformWF σ).toSA))) ρ))
      (sat_cons_decl.mpr ⟨sat_cons_decl.mpr ⟨hρ, hA.2.2.2 ρ hρ⟩, by
        have hm := hp1.2.2.2 ρ hρ
        rwa [eval_subst0_of_wf (Or.inr (isClass_setPow hσ.1 _)) hA hη.2.1 hρ] at hm⟩))
  rw [jPrimeSem, evalTransportType_of_not_isClassShape hnc,
    hJp.2.2 ρ hρ (idIsoOf Γ ρ) hθ_id he1 he2 hid d hd]
  simp

/-- **MLTT β-Rule for Semantic `J` on ALL `U_i` Type Families (Sets and Classes)**:
`J(σ, N, N, Refl(σ, N), τ, δ) = δ[N]`. -/
theorem jOpSem_refl_eq {Γ : Ctx} {σ N τ δ : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hτ : IsType.{u} (jCtx Γ σ) τ)
    (hδ : HasType.{u} (.decl σ :: Γ) δ (jReflTau σ τ))
    {ρ : Env.{u}} (hρ : Sat Γ ρ) :
    jOpSem Γ σ N N (reflIsoExpr σ N) τ δ ρ = evalElem ρ (subst0 N δ) := by
  have hrefl := hasType_reflIsoExpr hσ hN
  set T := saTransformWF σ
  set A := Expr.fst (subst0 N T.toSA)
  set X := Expr.snd (subst0 N T.toSA)
  obtain ⟨_, hA, _, _⟩ := hasType_sa_comps hσ hN
  obtain ⟨hη, hp1, _, htr⟩ := hasType_jEtaExpr_and_transport hσ hN hN hrefl
  obtain ⟨hγ, hγ_ev⟩ := isType_jGammaExpr_and_eval hσ hN hτ
  obtain ⟨hθ_id, he1, he2, hid⟩ := idIsoOf_spec hN.1 hρ
  have hfm := (bttMem_eval_idExpr hσ hN hN hρ (evalElem ρ (reflIsoExpr σ N))).mp
    (hrefl.2.2.2 ρ hρ)
  obtain ⟨htA, htv1, htv2⟩ := typeIso_ofSetPow_setPow T.sorts (idIsoOf Γ ρ)
    (evalElem ρ A) (evalElem ρ A) (evalElem ρ (reflIsoExpr σ N))
    (he1.symm ▸ hA.2.2.2 ρ hρ) (he2.symm ▸ hA.2.2.2 ρ hρ) hfm.1
  have hnη := isClassShape_false_of_bttMem_setType (hη.2.2.2 (Env.cons (evalElem ρ A) ρ)
    (sat_cons_decl.mpr ⟨hρ, hA.2.2.2 ρ hρ⟩))
  have hθJ : CtxIso (.decl (jEtaExpr σ N) :: .decl (setPow T.sorts) :: Γ)
      (IsoEnv.cons (.fixed (valPair (evalElem ρ X) (evalElem ρ (reflIsoExpr σ N)))
        (valPair (evalElem ρ X) (evalElem ρ (reflIsoExpr σ N))))
        (IsoEnv.cons (IsoTree.ofSetPow T.sorts (evalElem ρ A) (evalElem ρ A)
          (evalElem ρ (reflIsoExpr σ N))) (idIsoOf Γ ρ))) := by
    refine ctxIso_cons (ctxIso_cons hθ_id htA) ((typeIso_of_not_isClassShape hnη).mpr
      ⟨_, _, rfl, ?_, ?_, ?_⟩)
    · have hm := hp1.2.2.2 ρ hρ
      rw [eval_subst0_of_wf (Or.inr (isClass_setPow hσ.1 T.sorts)) hA hη.2.1 hρ] at hm
      rw [IsoEnv.env₁_cons, htv1, he1]
      simpa [A, X, T] using hm
    · have hm := hp1.2.2.2 ρ hρ
      rw [eval_subst0_of_wf (Or.inr (isClass_setPow hσ.1 T.sorts)) hA hη.2.1 hρ] at hm
      rw [IsoEnv.env₂_cons, htv2, he2]
      simpa [A, X, T] using hm
    · simpa [A, X, T] using htr ρ hρ (idIsoOf Γ ρ) hθ_id he1 he2 hid
  have hidJ : ∀ k, IsIdTree (IsoEnv.cons (.fixed (valPair (evalElem ρ X)
      (evalElem ρ (reflIsoExpr σ N))) (valPair (evalElem ρ X) (evalElem ρ (reflIsoExpr σ N))))
      (IsoEnv.cons (IsoTree.ofSetPow T.sorts (evalElem ρ A) (evalElem ρ A)
        (evalElem ρ (reflIsoExpr σ N))) (idIsoOf Γ ρ)) k) := fun k ↦ by
    match k with
    | 0 => exact .fixed _
    | 1 => exact isIdTree_ofSetPow_reflSetPowExpr T.sorts (hA.2.2.2 ρ hρ)
    | k + 2 => exact hid k
  have hδN : HasType.{u} Γ (subst0 N δ) (subst3 τ N N (reflIsoExpr σ N)) := by
    simpa [subst0_jReflTau] using hasType_subst0 (Or.inr hσ) hN hδ
  have hd1 : bttMem (evalElem ρ (subst0 N δ))
      (eval (IsoEnv.cons (.fixed (valPair (evalElem ρ X) (evalElem ρ (reflIsoExpr σ N)))
        (valPair (evalElem ρ X) (evalElem ρ (reflIsoExpr σ N))))
        (IsoEnv.cons (IsoTree.ofSetPow T.sorts (evalElem ρ A) (evalElem ρ A)
          (evalElem ρ (reflIsoExpr σ N))) (idIsoOf Γ ρ))).env₁ (jGammaExpr σ N τ)) := by
    have hev := hγ_ev N (reflIsoExpr σ N) hN hrefl ρ hρ
    rw [IsoEnv.env₁_cons, isoTree_val₁_fixed, IsoEnv.env₁_cons, htv1, he1]
    have hp_eq : valPair (evalElem ρ X) (evalElem ρ (reflIsoExpr σ N)) =
        evalElem ρ (.pair (.snd (subst0 N T.toSA)) (reflIsoExpr σ N)) := by
      simp [X]
    rw [hp_eq]
    change bttMem (evalElem ρ (subst0 N δ))
      (eval (Env.cons (evalElem ρ (.pair (.snd (subst0 N T.toSA)) (reflIsoExpr σ N)))
        (Env.cons (evalElem ρ (.fst (subst0 N T.toSA))) ρ)) (jGammaExpr σ N τ))
    rw [hev]; exact hδN.2.2.2 ρ hρ
  exact (evalTransportType_idEq hγ hθJ hidJ hd1).2

end SemanticJForGeneralTypes

section ReverseExpressibility

/-- Lifting `τ[n, n', g]` to the arrow family `τ[n, n, Refl(σ, n)] → τ[n, n', g]` in `jCtx Γ σ`,
used to express `J'` in terms of `J` (`main.tex:1035`). -/
@[expose] def jArrowFamily (σ τ : Expr) : Expr :=
  .pi (shift 2 0 (jReflTau σ τ)) (shift 1 0 τ)

/-- Identity section `δ_id[n] := λ x : τ[n, n, Refl(σ, n)], x` in `.decl σ :: Γ`,
used to express `J'` in terms of `J` (`main.tex:1035`). -/
@[expose] def jArrowRefl (σ τ : Expr) : Expr :=
  idBijExpr (jReflTau σ τ)

/-- **Expressing `J'` in terms of `J` (`main.tex:1035`)**:
For any set family `τ` in `jCtx Γ σ`, `J(σ, N, N', f, λ n n' g, τ[n,n,Refl] → τ[n,n',g], λ n, id)`
equals `J'(σ, N, N', f, τ)`. -/
theorem jPrime_from_j {Γ : Ctx} {σ N N' f τ : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hN' : HasType.{u} Γ N' σ)
    (hf : HasType.{u} Γ f (idExpr σ N N')) (hτ : HasType.{u} (jCtx Γ σ) τ .setType) :
    Valid.{u} Γ (.eq (jOpExpr σ N N' f (jArrowFamily σ τ) (jArrowRefl σ τ))
      (jPrimeExpr σ N N' f τ)) := by
  have hctx1 := wfCtx_cons_decl (Or.inr hσ)
  have hσ1 := isClass_weaken_decl hctx1 hσ
  have hv0 : HasType.{u} (.decl σ :: Γ) (.var 0) (shift 1 0 σ) := hasType_var_zero (Or.inr hσ)
  -- Prove `hjRefl : HasType (.decl σ :: Γ) (jReflTau σ τ) .setType` via `wfExpr_psubst_jCtx`!
  have hjRefl : HasType.{u} (.decl σ :: Γ) (jReflTau σ τ) .setType := by
    obtain ⟨hsig, _, hto, _⟩ := saTransformWF_wf hσ
    have hrefl_wf : WfExpr.{u} (.decl σ :: Γ) (reflIsoVar0 σ) := by
      have hPn1 := isClass_setPow hctx1 (saTransformWF σ).sorts
      have hTsa1 := isClass_weaken_decl hctx1
        (isClass_sigma (Or.inr (isClass_setPow hσ.1 (saTransformWF σ).sorts))
          (Or.inl (hasType_sub_set_uncond hsig (saTransformWF_wf hσ).2.1))
          (by simp [isClassShape_setPow]))
      have hstep := (wf_iff_wfStep (.expr (.decl σ :: Γ) (shift 1 0 (saTransformWF σ).saClass))).mp
        hTsa1.2.1
      rw [shift_sigma, shift_setPow] at hstep hto
      exact (hasType_reflSetPowExpr (saTransformWF σ).sorts
        (hasType_fst hstep.1 hstep.2 hto)).2.1
    have hc_mem : ∀ ρ₁ : Env.{u}, Sat (.decl σ :: Γ) ρ₁ →
        bttMem (evalElem ρ₁ (reflIsoVar0 σ))
          (eval (Env.cons (evalElem ρ₁ (.var 0)) (Env.cons (evalElem ρ₁ (.var 0))
            (fun j ↦ ρ₁ (numVars [.decl σ] + j)))) (idVar10Expr σ)) := fun ρ₁ hρ₁ ↦ by
      have hsat2 : Sat (.decl (shift 1 0 σ) :: .decl σ :: Γ)
          (Env.cons (ρ₁ 0) (Env.cons (ρ₁ 0) ρ₁.tail)) :=
        sat_cons_decl.mpr ⟨sat_cons_decl.mpr ⟨hρ₁.1, hρ₁.2⟩, by
          rw [eval_shift_one]; exact hρ₁.2⟩
      have htail : (fun j ↦ ρ₁ (numVars [.decl σ] + j)) = ρ₁.tail := by
        funext j; simp [Env.tail_at, Nat.add_comm]
      rw [htail, show evalElem ρ₁ (.var 0) = ρ₁ 0 from by simp]
      rw [(hasType_idVar10Expr hσ).2 _ hsat2]
      have hPn1 := isClass_setPow hctx1 (saTransformWF σ).sorts
      have hTsa1 := isClass_weaken_decl hctx1
        (isClass_sigma (Or.inr (isClass_setPow hσ.1 (saTransformWF σ).sorts))
          (Or.inl (hasType_sub_set_uncond hsig (saTransformWF_wf hσ).2.1))
          (by simp [isClassShape_setPow]))
      have hstep := (wf_iff_wfStep (.expr (.decl σ :: Γ) (shift 1 0 (saTransformWF σ).saClass))).mp
        hTsa1.2.1
      rw [shift_sigma, shift_setPow] at hstep hto
      have hfst_ty := hasType_fst hstep.1 hstep.2 hto
      have hsnd_sub := hasType_snd hstep.1 hstep.2 hto
      have hsig1 : HasType.{u} (.decl (setPow (saTransformWF σ).sorts) :: .decl σ :: Γ)
          (shift 1 1 (saTransformWF σ).sig) .setType := by
        have h := hasType_weaken_mid_decl (Δ := [.decl (setPow (saTransformWF σ).sorts)]) hctx1 hsig
        simpa [shift_setPow] using h
      have hhrefl := hasType_reflSetPowExpr (saTransformWF σ).sorts hfst_ty
      have hfm : evalElem ρ₁ (reflIsoVar0 σ) ∈
          idSetPowSem (saTransformWF σ).sorts (fstVal (evalElem ρ₁ (saTransformWF σ).toSA))
            (fstVal (evalElem ρ₁ (saTransformWF σ).toSA)) := by
        have hm := hhrefl.2.2.2 ρ₁ hρ₁
        rw [eval_idSetPowExpr _ (hfst_ty.2.2.2 ρ₁ hρ₁) (hfst_ty.2.2.2 ρ₁ hρ₁), bttMem_valSet] at hm
        simpa [reflIsoVar0_eq] using hm
      have htail_eq : (Env.cons (ρ₁ 0) (Env.cons (ρ₁ 0) ρ₁.tail)).tail.tail = ρ₁.tail := rfl
      have hcons_eq : Env.cons (ρ₁ 0) ρ₁.tail = ρ₁ := Env.cons_self_tail ρ₁
      rw [htail_eq]
      simp only [Env.cons_zero, Env.cons_succ, hcons_eq]
      refine ⟨hfm, ?_⟩
      obtain ⟨θ_id, hθ_id, he1, he2, hid⟩ := (wfCtx_ctxParam hσ.1).idIso ρ₁.tail hρ₁.1
      have hfst_tail : bttMem (fstVal (evalElem ρ₁ (saTransformWF σ).toSA))
          (eval ρ₁.tail (setPow (saTransformWF σ).sorts)) := by
        have hm := hfst_ty.2.2.2 ρ₁ hρ₁
        have hsp_ev := eval_shift_one (ρ₁ 0) ρ₁.tail (setPow (saTransformWF σ).sorts)
        rw [shift_setPow, Env.cons_self_tail] at hsp_ev
        rw [hsp_ev] at hm
        simpa using hm
      obtain ⟨htA, htv1, _⟩ := typeIso_ofSetPow_setPow (saTransformWF σ).sorts θ_id
        (fstVal (evalElem ρ₁ (saTransformWF σ).toSA)) (fstVal (evalElem ρ₁ (saTransformWF σ).toSA))
        (evalElem ρ₁ (reflIsoVar0 σ)) (he1.symm ▸ hfst_tail) (he2.symm ▸ hfst_tail) hfm
      have hidA : IsIdTree (IsoTree.ofSetPow (saTransformWF σ).sorts
          (fstVal (evalElem ρ₁ (saTransformWF σ).toSA))
          (fstVal (evalElem ρ₁ (saTransformWF σ).toSA)) (evalElem ρ₁ (reflIsoVar0 σ))) := by
        simpa [reflIsoVar0_eq] using
          isIdTree_ofSetPow_reflSetPowExpr (saTransformWF σ).sorts (hfst_ty.2.2.2 ρ₁ hρ₁)
      have hxs : bttMem (sndVal (evalElem ρ₁ (saTransformWF σ).toSA))
          (eval (IsoEnv.cons (IsoTree.ofSetPow (saTransformWF σ).sorts
            (fstVal (evalElem ρ₁ (saTransformWF σ).toSA))
            (fstVal (evalElem ρ₁ (saTransformWF σ).toSA))
            (evalElem ρ₁ (reflIsoVar0 σ))) θ_id).env₁ (saTransformWF σ).sig) := by
        have hm := hto.2.2.2 ρ₁ hρ₁
        rw [eval_sigma, bttMem_semSigma] at hm
        obtain ⟨a, b, hab, _, hb⟩ := hm
        have hf : fstVal (evalElem ρ₁ (saTransformWF σ).toSA) = a := by
          rw [hab, fstVal_valPair]
        have hs : sndVal (evalElem ρ₁ (saTransformWF σ).toSA) = b := by
          rw [hab, sndVal_valPair]
        rw [shift_sub, eval_sub, bttMem_semSub] at hb
        have hsh : eval (Env.cons a ρ₁) (shift 1 1 (saTransformWF σ).sig) =
            eval (Env.cons a ρ₁.tail) (saTransformWF σ).sig :=
          eval_shift_at_eq 1 1 (saTransformWF σ).sig (ρ₂ := Env.cons a ρ₁.tail)
            (fun k ↦ by cases k with | zero => rfl | succ k => simp [Env.tail_at])
        rw [hsh] at hb
        rw [IsoEnv.env₁_cons, htv1, he1, hf, hs]; exact hb.1
      rw [evalTransport_eq_of_replace_idTrees (hasType_setType_setShape hsig)
        (hasType_setType_goodSet hsig) (wfCtx_ctxParam hsig.1) (ctxIso_cons hθ_id htA)
        (fun k ↦ by
          cases k with
          | zero => exact Or.inl rfl
          | succ k =>
            right; refine ⟨hid k, ?_⟩
            have hk : (θ_id k).val₁ = ρ₁.tail k := congrFun he1 k
            simp [IsoEnv.ofEnv_at, hk]) hxs]
      exact (hasType_setType_goodSet hsig).idEq _ (ctxIso_cons hθ_id htA)
        (fun k ↦ by cases k with | zero => exact hidA | succ k => exact hid k) _ hxs
    have hw := wfExpr_psubst_jCtx (Δ := [.decl σ]) hctx1 hσ hv0 hv0 hrefl_wf hc_mem hτ.2.1
    have hcongr : psubst (fun x ↦ match x with
        | 0 => reflIsoVar0 σ | 1 => .var 0 | 2 => .var 0
        | k + 3 => .var (numVars [.decl σ] + k)) τ = jReflTau σ τ := by
      apply congrArg (fun f ↦ psubst f τ); funext k
      match k with | 0 | 1 | 2 => rfl | k + 3 => simp [Nat.add_comm]
    refine ⟨hctx1, hcongr ▸ hw.1, wfExpr_setType hctx1, fun ρ₁ hρ₁ ↦ ?_⟩
    have hev_j := (congrArg (eval ρ₁) hcongr).symm.trans (hw.2 ρ₁ hρ₁)
    rw [evalElem_eq_toElem, hev_j]
    have hsat_j : Sat (jCtx Γ σ) (Env.cons (evalElem ρ₁ (reflIsoVar0 σ))
        (Env.cons (evalElem ρ₁ (.var 0)) (Env.cons (evalElem ρ₁ (.var 0))
          (fun j ↦ ρ₁ (numVars [.decl σ] + j))))) := by
      have htail : (fun j ↦ ρ₁ (numVars [.decl σ] + j)) = ρ₁.tail := by
        funext j; simp [Env.tail_at, Nat.add_comm]
      have hv : evalElem ρ₁ (.var 0) = ρ₁ 0 := by simp
      refine sat_cons_decl.mpr ⟨sat_cons_decl.mpr ⟨sat_cons_decl.mpr
        ⟨htail.symm ▸ hρ₁.1, by rw [htail, hv]; exact hρ₁.2⟩,
        by rw [eval_shift_one, htail, hv]; exact hρ₁.2⟩, hc_mem ρ₁ hρ₁⟩
    simpa [evalElem_eq_toElem, eval_setType] using hτ.2.2.2 _ hsat_j
  have hJctx := wfCtx_jCtx hσ
  have hjRefl_j : HasType.{u} (jCtx Γ σ) (shift 2 0 (jReflTau σ τ)) .setType := by
    have h := hasType_weaken_append (Δ := [.decl (idVar10Expr σ), .decl (shift 1 0 σ)])
      hJctx hjRefl
    simpa [jCtx_eq] using h
  have hτ_sh : HasType.{u} (.decl (shift 2 0 (jReflTau σ τ)) :: jCtx Γ σ)
      (shift 1 0 τ) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hjRefl_j)) hτ
  have hArr : HasType.{u} (jCtx Γ σ) (jArrowFamily σ τ) .setType :=
    hasType_pi hjRefl_j hτ_sh
  have hArr_refl : jReflTau σ (jArrowFamily σ τ) =
      .pi (jReflTau σ τ) (shift 1 0 (jReflTau σ τ)) := by
    conv_lhs => rw [jReflTau_eq_psubst, jArrowFamily, psubst_pi]
    congr 1
    · rw [shift_eq_psubst, psubst_comp]
      exact (congrArg (fun f ↦ psubst f (jReflTau σ τ)) (funext fun k ↦ by
        cases k with | zero => rfl | succ k => rfl)).trans (psubst_var _)
    · rw [shift_eq_psubst 1 0 τ, psubst_comp, jReflTau_eq_psubst,
        shift_eq_psubst 1 0 (psubst _ τ), psubst_comp]
      exact congrArg (fun f ↦ psubst f τ) (funext fun k ↦ by
        match k with
        | 0 => simp [shift_eq_psubst]
        | 1 | 2 => simp
        | k + 3 => simp)
  have hδ_id : HasType.{u} (.decl σ :: Γ) (jArrowRefl σ τ) (jReflTau σ (jArrowFamily σ τ)) := by
    rw [hArr_refl]
    exact hasType_of_bijExpr hjRefl hjRefl (hasType_idBijExpr hjRefl)
  have hJ_op := soundness_jOp_set hσ hN hN' hf hArr hδ_id
  have hArr_sub : subst3 (jArrowFamily σ τ) N N' f =
      .pi (subst3 τ N N (reflIsoExpr σ N)) (shift 1 0 (subst3 τ N N' f)) := by
    conv_lhs => rw [subst3_eq_psubst, jArrowFamily, psubst_pi]
    congr 1
    · rw [shift_eq_psubst, psubst_comp, ← subst0_jReflTau σ N τ, subst0_eq_psubst]
      exact congrArg (fun g ↦ psubst g (jReflTau σ τ)) (funext fun k ↦ by
        cases k with | zero => rfl | succ k => rfl)
    · rw [shift_eq_psubst 1 0 τ, psubst_comp, subst3_eq_psubst,
        shift_eq_psubst 1 0 (psubst _ τ), psubst_comp]
      exact congrArg (fun g ↦ psubst g τ) (funext fun k ↦ by
        match k with
        | 0 => simp [shift_eq_psubst]
        | 1 => simp [shift_eq_psubst]
        | 2 => simp [shift_eq_psubst]
        | k + 3 => simp)
  rw [hArr_sub] at hJ_op
  have hJp := soundness_jPrime_set hσ hN hN' hf hτ
  have hτ1 := hasType_subst3_set hσ hN hN (hasType_reflIsoExpr hσ hN) hτ
  have hτ2 := hasType_subst3_set hσ hN hN' hf hτ
  have hτ2' : HasType.{u} (.decl (subst3 τ N N (reflIsoExpr σ N)) :: Γ)
      (shift 1 0 (subst3 τ N N' f)) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hτ1)) hτ2
  have hpi := hasType_pi hτ1 hτ2'
  refine ⟨hasType_eq hpi hJ_op hJp.2.1, fun ρ hρ ↦ ?_⟩
  obtain ⟨θ_id, hθ_id, he1, he2, hid⟩ := (wfCtx_ctxParam hN.1).idIso ρ hρ
  rw [eval_eq, SemVal.elem.injEq, valProp_eq_true]
  have hS1 := eval_eq_valSet_of_bttMem_semSett (by simpa [eval_setType] using hτ1.2.2.2 ρ hρ)
  have hL_pi : evalElem ρ (jOpExpr σ N N' f (jArrowFamily σ τ) (jArrowRefl σ τ)) ∈
      semPiSet (unSetVal (evalElem ρ (subst3 τ N N (reflIsoExpr σ N))))
        (fun _ ↦ unSetVal (evalElem ρ (subst3 τ N N' f))) := by
    have hm := hJ_op.2.2.2 ρ hρ
    rw [eval_pi, bttMem_valSet] at hm
    simpa only [evalElem_eq_toElem, eval_shift_one] using hm
  have hR_pi : evalElem ρ (jPrimeExpr σ N N' f τ) ∈
      semPiSet (unSetVal (evalElem ρ (subst3 τ N N (reflIsoExpr σ N))))
        (fun _ ↦ unSetVal (evalElem ρ (subst3 τ N N' f))) := by
    have hm := hJp.2.1.2.2.2 ρ hρ
    rw [eval_pi, bttMem_valSet] at hm
    simpa only [evalElem_eq_toElem, eval_shift_one] using hm
  have hArr_Jp := soundness_jPrime_set hσ hN hN' hf hArr
  have hδN : HasType.{u} Γ (subst0 N (jArrowRefl σ τ))
      (subst3 (jArrowFamily σ τ) N N (reflIsoExpr σ N)) := by
    simpa [subst0_jReflTau] using hasType_subst0 (Or.inr hσ) hN hδ_id
  have hL_ev : evalElem ρ (jOpExpr σ N N' f (jArrowFamily σ τ) (jArrowRefl σ τ)) =
      evalTransport
        (IsoEnv.cons (.fixed (evalElem ρ (.pair (.snd (subst0 N (saTransformWF σ).toSA))
          (reflIsoExpr σ N))) (evalElem ρ (.pair (.snd (subst0 N' (saTransformWF σ).toSA)) f)))
          (IsoEnv.cons (IsoTree.ofSetPow (saTransformWF σ).sorts
            (evalElem ρ (.fst (subst0 N (saTransformWF σ).toSA)))
            (evalElem ρ (.fst (subst0 N' (saTransformWF σ).toSA))) (evalElem ρ f)) θ_id))
        (jGammaExpr σ N (jArrowFamily σ τ)) (evalElem ρ (subst0 N (jArrowRefl σ τ))) := by
    have ha : evalElem ρ (jOpExpr σ N N' f (jArrowFamily σ τ) (jArrowRefl σ τ)) =
        appVal (evalElem ρ (jPrimeExpr σ N N' f (jArrowFamily σ τ)))
          (evalElem ρ (subst0 N (jArrowRefl σ τ))) := by simp [jOpExpr_eq]
    rw [ha]
    exact hArr_Jp.2.2 ρ hρ θ_id hθ_id he1 he2 hid _ (hδN.2.2.2 ρ hρ)
  set θJ := IsoEnv.cons (.fixed (evalElem ρ (.pair (.snd (subst0 N (saTransformWF σ).toSA))
      (reflIsoExpr σ N))) (evalElem ρ (.pair (.snd (subst0 N' (saTransformWF σ).toSA)) f)))
    (IsoEnv.cons (IsoTree.ofSetPow (saTransformWF σ).sorts
      (evalElem ρ (.fst (subst0 N (saTransformWF σ).toSA)))
      (evalElem ρ (.fst (subst0 N' (saTransformWF σ).toSA))) (evalElem ρ f)) θ_id)
  -- Unpack `jGammaExpr σ N (jArrowFamily σ τ)` into a `Π`-type.
  have hjG_pi : jGammaExpr σ N (jArrowFamily σ τ) =
      .pi (shift 2 0 (subst3 τ N N (reflIsoExpr σ N))) (shift 1 0 (jGammaExpr σ N τ)) := by
    conv_lhs => rw [jGammaExpr_eq_psubst, jArrowFamily, psubst_pi]
    congr 1
    · conv_lhs => rw [shift_eq_psubst 2 0 (jReflTau σ τ), psubst_comp]
      conv_rhs => rw [← subst0_jReflTau σ N τ, subst0_eq_psubst, shift_eq_psubst 2 0, psubst_comp]
      exact congrArg (fun g ↦ psubst g (jReflTau σ τ)) (funext fun k ↦ by
        cases k with
        | zero => simp [shift_eq_psubst]
        | succ k => simp)
    · conv_lhs => rw [shift_eq_psubst 1 0 τ, psubst_comp]
      conv_rhs => rw [jGammaExpr_eq_psubst, shift_eq_psubst 1 0, psubst_comp]
      exact congrArg (fun g ↦ psubst g τ) (funext fun k ↦ by
        match k with
        | 0 => simp
        | 1 =>
          simp [↓reduceIte, shift_eq_psubst, psubst_comp]
        | 2 =>
          simp [↓reduceIte, shift_eq_psubst]
        | k + 3 => simp)
  have hδ_id_ev : evalElem ρ (subst0 N (jArrowRefl σ τ)) =
      idBij (unSetVal (evalElem ρ (subst3 τ N N (reflIsoExpr σ N)))) := by
    have hsub : subst0 N (jArrowRefl σ τ) = idBijExpr (subst3 τ N N (reflIsoExpr σ N)) := by
      simp [jArrowRefl, idBijExpr_eq, subst0_eq_psubst, ← subst0_jReflTau σ N τ]
    rw [hsub, evalElem_idBijExpr hS1]
  refine ext_semPiSet hL_pi hR_pi fun y hy ↦ ?_
  have hym : bttMem y (eval ρ (subst3 τ N N (reflIsoExpr σ N))) := by
    rw [hS1, bttMem_valSet]
    rw [evalElem_eq_toElem, hS1, SemVal.toElem_elem, unSetVal_valSet] at hy
    exact hy
  rw [hL_ev, hjG_pi, hδ_id_ev, evalTransport_pi θJ rfl, hJp.2.2 ρ hρ θ_id hθ_id he1 he2 hid y hym]
  have hdom_sh : ∀ e', evalElem e' (shift 2 0 (subst3 τ N N (reflIsoExpr σ N))) =
      evalElem ρ (subst3 τ N N (reflIsoExpr σ N)) →
      unSetVal (evalElem e' (shift 2 0 (subst3 τ N N (reflIsoExpr σ N)))) =
      unSetVal (evalElem ρ (subst3 τ N N (reflIsoExpr σ N))) := fun _ h ↦ congrArg unSetVal h
  have hdom1 : evalElem θJ.env₁ (shift 2 0 (subst3 τ N N (reflIsoExpr σ N))) =
      evalElem ρ (subst3 τ N N (reflIsoExpr σ N)) :=
    congrArg SemVal.toElem (eval_shift_add_eq 2 θJ.env₁ ρ _ (fun j ↦ by
      simpa [θJ, IsoEnv.env₁_at, Nat.add_comm] using congrFun he1 j))
  have hdom2 : evalElem θJ.env₂ (shift 2 0 (subst3 τ N N (reflIsoExpr σ N))) =
      evalElem ρ (subst3 τ N N (reflIsoExpr σ N)) :=
    congrArg SemVal.toElem (eval_shift_add_eq 2 θJ.env₂ ρ _ (fun j ↦ by
      simpa [θJ, IsoEnv.env₂_at, Nat.add_comm] using congrFun he2 j))
  rw [hdom_sh _ hdom1, hdom_sh _ hdom2, appVal_mkFunVal hy]
  have htr_dom : ∀ x ∈ unSetVal (evalElem ρ (subst3 τ N N (reflIsoExpr σ N))),
      evalTransport θJ (shift 2 0 (subst3 τ N N (reflIsoExpr σ N))) x = x := fun x hx ↦ by
    rw [evalTransport_shift_at_eq 2 0 (subst3 τ N N (reflIsoExpr σ N)) x (θ₂ := θ_id)
      (fun j ↦ by simp [θJ])]
    exact (hasType_setType_goodSet hτ1).idEq θ_id hθ_id hid x
      (by
        rw [he1, hS1, bttMem_valSet]
        rw [evalElem_eq_toElem, hS1, SemVal.toElem_elem, unSetVal_valSet] at hx
        exact hx)
  have hinv_y : invOnSet (unSetVal (evalElem ρ (subst3 τ N N (reflIsoExpr σ N))))
      (evalTransport θJ (shift 2 0 (subst3 τ N N (reflIsoExpr σ N)))) y = y := by
    have h1 := htr_dom y hy
    conv_lhs => rw [← h1]
    exact invOnSet_apply (F := evalTransport θJ (shift 2 0 (subst3 τ N N (reflIsoExpr σ N)))) hy
      fun a ha b hb hab ↦ by rwa [htr_dom a ha, htr_dom b hb] at hab
  dsimp only
  rw [hinv_y, appVal_idBij hy,
    evalTransport_shift_at_eq 1 0 (jGammaExpr σ N τ) y (θ₂ := θJ) (fun _ ↦ rfl)]

private theorem saTransformWF_setPow : ∀ (n : ℕ),
    (saTransformWF (setPow n)).sorts = n ∧
    ∀ {ρ : Env.{u}} {A : ZFSet.{u}}, bttMem A (eval ρ (setPow n)) →
      fstVal (evalElem (Env.cons A ρ) (saTransformWF (setPow n)).toSA) = A
  | 0 => ⟨rfl, fun {ρ A} _ ↦ by simp [setPow, saTransformWF, evalElem, eval_pair, eval_var]⟩
  | n + 1 => by
    obtain ⟨ihs, ihf⟩ := saTransformWF_setPow n
    refine ⟨by simp [isClassShape_setPow, ihs],
      fun {ρ A} hA ↦ ?_⟩
    obtain ⟨SA, b, rfl, hb⟩ := (bttMem_eval_setPow (n + 1) ρ A).mp hA
    rw [setPow_succ, saTransformWF_sigma_true_true isClassShape_setType (isClassShape_setPow n)]
    rw [show (saTransformWF .setType).sorts = 0 from rfl]
    simp only [concatSorts_zero, evalElem_pair, evalElem_fst, fstVal_valPair]
    have hW1 : fstVal (evalElem (Env.cons (valPair (valSet SA) b) ρ)
        (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1))
          (saTransformWF .setType).toSA)) = valSet SA := by
      simp
    have hW2 : fstVal (evalElem (Env.cons (valPair (valSet SA) b) ρ)
        (psubst (fun | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))
          (saTransformWF (setPow n)).toSA)) = b := by
      rw [evalElem_psubst_of_isTuple (fun k ↦ by rcases k with _ | _ | _ <;> trivial)]
      have h2 := ihf (ρ := Env.cons (valSet SA) ρ) (by
        have hsh := eval_shift_one (valSet SA) ρ (setPow n)
        rw [shift_setPow] at hsh; rwa [hsh])
      have henv : (fun k ↦ evalElem (Env.cons (valPair (valSet SA) b) ρ)
          (match k with | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))) =
          Env.cons b (Env.cons (valSet SA) ρ) := by
        funext k; match k with
        | 0 => simp
        | 1 => simp
        | k + 2 => simp
      rw [henv]; exact h2
    exact congrArg₂ valPair hW1 hW2

private theorem isoProj_saTransform_setPow_fromSA : ∀ (m : ℕ) (B₁ B₂ g x₁ x₂ : ZFSet.{u})
    (θ' : IsoEnv.{u}),
    isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow m B₁ B₂ g) (.fixed x₁ x₂)) θ')
      (saTransform (setPow m)).fromSA = IsoTree.ofSetPow m B₁ B₂ g
  | 0, _, _, _, _, _, _ => by simp [setPow, saTransform, isoProj, IsoEnv.cons, IsoTree.fst]
  | m + 1, B₁, B₂, g, x₁, x₂, θ' => by
    rw [setPow_succ, saTransform_sigma_true_true isClassShape_setType (isClassShape_setPow m),
      isoProj_pair]
    have h1 : isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow (m + 1) B₁ B₂ g) (.fixed x₁ x₂)) θ')
        (psubst (fun x ↦ match x with
          | 0 => .pair (splitSortsLeft 0 (.fst (.var 0))) (.fst (.snd (.var 0)))
          | k + 1 => .var (k + 1)) (saTransform .setType).fromSA) =
        IsoTree.ofSetPow 0 (fstVal B₁) (fstVal B₂) (fstVal g) := by
      simp
    have h2 : isoProj (IsoEnv.cons (.pair (IsoTree.ofSetPow (m + 1) B₁ B₂ g) (.fixed x₁ x₂)) θ')
        (psubst (fun x ↦ match x with
          | 0 => .pair (splitSortsRight 0 (.fst (.var 0))) (.snd (.snd (.var 0)))
          | 1 => psubst (fun y ↦ match y with
              | 0 => .pair (splitSortsLeft 0 (.fst (.var 0))) (.fst (.snd (.var 0)))
              | k + 1 => .var (k + 1)) (saTransform .setType).fromSA
          | k + 2 => .var (k + 1)) (saTransform (setPow m)).fromSA) =
        IsoTree.ofSetPow m (sndVal B₁) (sndVal B₂) (sndVal g) := by
      rw [isoProj_psubst_of_isTuple
        (θ₂ := IsoEnv.cons (.pair (IsoTree.ofSetPow m (sndVal B₁) (sndVal B₂) (sndVal g))
            (.fixed (sndVal x₁) (sndVal x₂)))
          (IsoEnv.cons (IsoTree.ofSetPow 0 (fstVal B₁) (fstVal B₂) (fstVal g)) θ'))
        (fun k ↦ by
          match k with
          | 0 => simp
          | 1 => exact h1
          | k + 2 => simp)
        (isTupleExpr_saTransform (setPow m)).2]
      exact isoProj_saTransform_setPow_fromSA m (sndVal B₁) (sndVal B₂) (sndVal g)
        (sndVal x₁) (sndVal x₂)
        (IsoEnv.cons (IsoTree.ofSetPow 0 (fstVal B₁) (fstVal B₂) (fstVal g)) θ')
    exact congrArg₂ IsoTree.pair h1 h2

private theorem evalElem_saTransform_setPow_fromSA : ∀ (m : ℕ) {B : ZFSet.{u}} {ρ : Env.{u}},
    bttMem B (eval ρ (setPow m)) → ∀ (x : ZFSet.{u}),
    evalElem (Env.cons (valPair B x) ρ) (saTransform (setPow m)).fromSA = B
  | 0, _, _, _, _ => by simp [setPow, saTransform, evalElem, eval_fst, eval_var]
  | m + 1, B, ρ, hB, x => by
    obtain ⟨SA, b, rfl, hb⟩ := (bttMem_eval_setPow (m + 1) ρ B).mp hB
    rw [setPow_succ, saTransform_sigma_true_true isClassShape_setType (isClassShape_setPow m)]
    have h1 : evalElem (Env.cons (valPair (valPair (valSet SA) b) x) ρ)
        (psubst (fun x ↦ match x with
          | 0 => .pair (splitSortsLeft 0 (.fst (.var 0))) (.fst (.snd (.var 0)))
          | k + 1 => .var (k + 1)) (saTransform .setType).fromSA) = valSet SA := by
      simp
    have h2 : evalElem (Env.cons (valPair (valPair (valSet SA) b) x) ρ)
        (psubst (fun x ↦ match x with
          | 0 => .pair (splitSortsRight 0 (.fst (.var 0))) (.snd (.snd (.var 0)))
          | 1 => psubst (fun y ↦ match y with
              | 0 => .pair (splitSortsLeft 0 (.fst (.var 0))) (.fst (.snd (.var 0)))
              | k + 1 => .var (k + 1)) (saTransform .setType).fromSA
          | k + 2 => .var (k + 1)) (saTransform (setPow m)).fromSA) = b := by
      rw [evalElem_psubst_of_isTuple (fun k ↦ by
        match k with
        | 0 => simp [isTupleExpr_pair_iff]
        | 1 =>
          exact isTupleExpr_psubst (fun j ↦ by
            cases j with
            | zero => simp [isTupleExpr_pair_iff]
            | succ _ => simp) (isTupleExpr_saTransform .setType).2
        | _ + 2 => simp)]
      have henv : (fun k ↦ evalElem (Env.cons (valPair (valPair (valSet SA) b) x) ρ)
          (match k with
          | 0 => .pair (splitSortsRight 0 (.fst (.var 0))) (.snd (.snd (.var 0)))
          | 1 => psubst (fun y ↦ match y with
              | 0 => .pair (splitSortsLeft 0 (.fst (.var 0))) (.fst (.snd (.var 0)))
              | k + 1 => .var (k + 1)) (saTransform .setType).fromSA
          | k + 2 => .var (k + 1))) =
          Env.cons (valPair b (sndVal x)) (Env.cons (valSet SA) ρ) := by
        funext k; match k with
        | 0 => simp
        | 1 => exact h1
        | k + 2 => simp
      rw [henv]
      have hb' : bttMem b (eval (Env.cons (valSet SA) ρ) (setPow m)) := by
        have hsh := eval_shift_one (valSet SA) ρ (setPow m)
        rw [shift_setPow] at hsh; rwa [hsh]
      exact evalElem_saTransform_setPow_fromSA m hb' (sndVal x)
    rw [evalElem_pair]
    exact congrArg₂ valPair h1 h2

/-- Target family `τ[⟨α, x⟩, ⟨β, y⟩, g] := s[β, y]` expressing `Trans` from `J'`
(`main.tex:1032-1034`). -/
@[expose] def transFromJPrimeTau (s : Expr) : Expr :=
  psubst (fun | 0 => .snd (.var 1) | 1 => .fst (.var 1) | k + 2 => .var (k + 3)) s

/-- **Expressing `Trans` in terms of `J'` (`main.tex:1030-1034`)**:
For `σ := Σ_{α:Set^n} u[α]`, `N := ⟨A, X⟩`, `N' := ⟨A', Subst(Set^n, A, A', f, u)(X)⟩`, and
`τ[⟨α, x⟩, ⟨β, y⟩, g] := s[β, y]`,
`Γ ⊨ Trans(Set^n, A, A', f, u, X, s) = J'(σ, N, N', f, τ)`. -/
theorem trans_from_jPrime {Γ : Ctx} {n : ℕ} {A A' f u X s : Expr}
    (hA : HasType.{u} Γ A (setPow n)) (hA' : HasType.{u} Γ A' (setPow n))
    (hf : HasType.{u} Γ f (idSetPowExpr n A A'))
    (hu : HasType.{u} (.decl (setPow n) :: Γ) u .setType)
    (hX : HasType.{u} Γ X (subst0 A u))
    (hs : HasType.{u} (.decl u :: .decl (setPow n) :: Γ) s .setType) :
    let σ := Expr.sigma (setPow n) u
    let X' := Expr.app (substExpr n A A' f u) X
    Valid.{u} Γ (.eq (transExpr n A A' f u X s)
      (jPrimeExpr σ (.pair A X) (.pair A' X') f (transFromJPrimeTau s))) := by
  intro σ X'
  have hPn := isClass_setPow hA.1 n
  have hσ : IsClass.{u} Γ σ :=
    isClass_sigma (Or.inr hPn) (Or.inl hu) (by simp [isClassShape_setPow])
  have hsu := hasType_substExpr_and_eval hA hA' hf hu
  have huA : HasType.{u} Γ (subst0 A u) .setType := by
    simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr hPn) hA hu
  have huA' : HasType.{u} Γ (subst0 A' u) .setType := by
    simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr hPn) hA' hu
  have huA'1 : HasType.{u} (.decl (subst0 A u) :: Γ) (shift 1 0 (subst0 A' u)) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl huA)) huA'
  have hX' : HasType.{u} Γ X' (subst0 A' u) := by
    simpa [X', subst0_shift_one] using hasType_app huA huA'1 (hasType_of_bijExpr huA huA' hsu.1) hX
  have hN : HasType.{u} Γ (.pair A X) σ := hasType_pair (Or.inr hPn) (Or.inl hu) hA hX
  have hN' : HasType.{u} Γ (.pair A' X') σ := hasType_pair (Or.inr hPn) (Or.inl hu) hA' hX'
  -- Prove `hf_id : HasType Γ f (idExpr σ (.pair A X) (.pair A' X'))`.
  have hf_id : HasType.{u} Γ f (idExpr σ (.pair A X) (.pair A' X')) := by
    have hid := hasType_idExpr hσ hN hN'
    refine ⟨hA.1, hf.2.1, hid.2.1, fun ρ hρ ↦ ?_⟩
    obtain ⟨θ_id, hθ_id, he1, he2, hid_t⟩ := (wfCtx_ctxParam hA.1).idIso ρ hρ
    rw [bttMem_eval_idExpr_idIso hσ hN hN' hρ hθ_id he1 he2 hid_t]
    have hnu : isClassShape u = false :=
      isClassShape_false_of_bttMem_setType (hu.2.2.2 (Env.cons (evalElem ρ A) ρ)
        (sat_cons_decl.mpr ⟨hρ, hA.2.2.2 ρ hρ⟩))
    have hsp := saTransformWF_setPow.{u} n
    have hσ_sorts : (saTransformWF σ).sorts = n := by
      simp [σ, isClassShape_setPow, hnu, hsp.1]
    have hto_eq : ∀ (B Y : Expr) (hB : HasType.{u} Γ B (setPow n))
        (hY : HasType.{u} Γ Y (subst0 B u)),
        evalElem ρ (.fst (subst0 (.pair B Y) (saTransformWF σ).toSA)) = evalElem ρ B ∧
        evalElem ρ (.snd (subst0 (.pair B Y) (saTransformWF σ).toSA)) =
          valPair (sndVal (evalElem (Env.cons (evalElem ρ B) ρ) (saTransformWF (setPow n)).toSA))
            (evalElem ρ Y) := fun B Y hB hY ↦ by
      have hM := hasType_pair (Or.inr hPn) (Or.inl hu) hB hY
      have hev := evalElem_subst0_of_wf (Or.inr hσ) hM (saTransformWF_wf hσ).2.2.1.2.1 hρ
      have hto_u : evalElem (Env.cons (valPair (evalElem ρ B) (evalElem ρ Y)) ρ)
          (saTransformWF σ).toSA =
          valPair (evalElem ρ B) (valPair
            (sndVal (evalElem (Env.cons (evalElem ρ B) ρ) (saTransformWF (setPow n)).toSA))
            (evalElem ρ Y)) := by
        have hW : evalElem (Env.cons (valPair (evalElem ρ B) (evalElem ρ Y)) ρ)
            (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1))
              (saTransformWF (setPow n)).toSA) =
            evalElem (Env.cons (evalElem ρ B) ρ) (saTransformWF (setPow n)).toSA := by
          rw [evalElem_psubst_of_isTuple (fun k ↦ by cases k <;> simp)]
          congr 1; funext k; cases k with
          | zero => simp
          | succ k => simp
        have hto_expr : (saTransformWF σ).toSA =
            .pair (.fst (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1))
                (saTransformWF (setPow n)).toSA))
              (.pair (.snd (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1))
                (saTransformWF (setPow n)).toSA)) (.snd (.var 0))) := by
          rw [saTransformWF_sigma_true_false (isClassShape_setPow n) hnu]; rfl
        rw [hto_expr]
        simp only [evalElem_eq_toElem, eval_pair, eval_fst, eval_snd, eval_var, SemVal.toElem_elem,
          Env.cons_zero, sndVal_valPair]
        have hspB := hsp.2 (hB.2.2.2 ρ hρ)
        dsimp only [evalElem_eq_toElem] at hW hspB
        rw [hW, hspB]
      have hpair_ev : evalElem ρ (.pair B Y) = valPair (evalElem ρ B) (evalElem ρ Y) := by
        simp
      rw [hpair_ev, hto_u] at hev
      exact ⟨by
          rw [evalElem_fst]
          exact (congrArg fstVal hev).trans (fstVal_valPair _ _),
        by
          rw [evalElem_snd]
          exact (congrArg sndVal hev).trans (sndVal_valPair _ _)⟩
    have hto1 := hto_eq A X hA hX
    have hto2 := hto_eq A' X' hA' hX'
    have hfm : evalElem ρ f ∈ idSetPowSem n (evalElem ρ A) (evalElem ρ A') := by
      have hm := hf.2.2.2 ρ hρ
      rw [eval_idSetPowExpr n (hA.2.2.2 ρ hρ) (hA'.2.2.2 ρ hρ), bttMem_valSet] at hm; exact hm
    refine ⟨by rw [hσ_sorts, hto1.1, hto2.1]; exact hfm, ?_⟩
    rw [hσ_sorts, hto1.1, hto2.1, hto1.2, hto2.2]
    -- Use `isoTree_sa_correspondence` on `setPow n` + `hsu.2.1` on `u`!
    obtain ⟨htA, htv1, htv2⟩ := typeIso_ofSetPow_setPow n θ_id (evalElem ρ A) (evalElem ρ A')
      (evalElem ρ f) (he1.symm ▸ hA.2.2.2 ρ hρ) (he2.symm ▸ hA'.2.2.2 ρ hρ) hfm
    have htr_sp : evalTransport (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A')
        (evalElem ρ f)) θ_id) (saTransformWF (setPow n)).sig
        (sndVal (evalElem (Env.cons (evalElem ρ A) ρ) (saTransformWF (setPow n)).toSA)) =
        sndVal (evalElem (Env.cons (evalElem ρ A') ρ) (saTransformWF (setPow n)).toSA) := by
      have hcorr := (isoTree_sa_correspondence (setPow n) (isClassShape_setPow n) θ_id
        (evalElem ρ A) (evalElem ρ A') (he1.symm ▸ hA.2.2.2 ρ hρ) (he2.symm ▸ hA'.2.2.2 ρ hρ)).1
        _ htA htv1 htv2
      obtain ⟨f', hf', htr', hfrom'⟩ := hcorr
      have hcore := saTransformWF_eq_core (setPow n)
      have hfst1 : fstVal (evalElem (Env.cons (evalElem ρ A) ρ) (saTransform (setPow n)).toSA) =
          evalElem ρ A := by rw [← hcore.2.1]; exact hsp.2 (hA.2.2.2 ρ hρ)
      have hfst2 : fstVal (evalElem (Env.cons (evalElem ρ A') ρ) (saTransform (setPow n)).toSA) =
          evalElem ρ A' := by rw [← hcore.2.1]; exact hsp.2 (hA'.2.2.2 ρ hρ)
      -- Since `fromSA` recovers `tA` and `saTransformWF_sem_equiv` preserves `evalTransport`,
      -- `f' = evalElem ρ f`.
      rw [he1, he2, ← hcore.1, hsp.1, hfst1, hfst2] at hfrom'
      rw [isoProj_saTransform_setPow_fromSA] at hfrom'
      have hf_eq : f' = evalElem ρ f := by
        have hinj : ∀ (m : ℕ) (B₁ B₂ g₁ g₂ : ZFSet.{u}),
            bttMem B₁ (eval ρ (setPow m)) → bttMem B₂ (eval ρ (setPow m)) →
            g₁ ∈ idSetPowSem m B₁ B₂ → g₂ ∈ idSetPowSem m B₁ B₂ →
            IsoTree.ofSetPow m B₁ B₂ g₁ = IsoTree.ofSetPow m B₁ B₂ g₂ → g₁ = g₂ := by
          intro m; induction m with
          | zero =>
            intro _ _ _ _ _ _ _ _ h
            simp only [isoTree_ofSetPow_zero, IsoTree.sort.injEq] at h
            exact h.2.2
          | succ m ihm =>
            intro B₁ B₂ g₁ g₂ hB₁ hB₂ hg₁ hg₂ h
            obtain ⟨_, b₁, rfl, hb₁⟩ := (bttMem_eval_setPow (m + 1) ρ B₁).mp hB₁
            obtain ⟨_, b₂, rfl, hb₂⟩ := (bttMem_eval_setPow (m + 1) ρ B₂).mp hB₂
            simp only [idSetPowSem_succ, fstVal_valPair, sndVal_valPair, unSetVal_valSet,
              mem_semSigmaSet] at hg₁ hg₂
            obtain ⟨a₁, ha₁, c₁, hc₁, rfl⟩ := hg₁
            obtain ⟨a₂, ha₂, c₂, hc₂, rfl⟩ := hg₂
            simp only [isoTree_ofSetPow_succ, fstVal_valPair, sndVal_valPair, IsoTree.pair.injEq,
              IsoTree.sort.injEq] at h
            exact congrArg₂ valPair h.1.2.2 (ihm b₁ b₂ c₁ c₂ hb₁ hb₂ hc₁ hc₂ h.2)
        exact hinj n _ _ _ _ (hA.2.2.2 ρ hρ) (hA'.2.2.2 ρ hρ)
          (by rwa [he1, he2, ← hcore.1, hsp.1, hfst1, hfst2] at hf') hfm hfrom'
      rw [hf_eq, he1, he2, ← hcore.1, hsp.1, hfst1, hfst2, ← hcore.2.1,
        ← (saTransformWF_sem_equiv (setPow n)).2] at htr'
      exact htr'
    rw [saTransformWF_sigma_true_false (isClassShape_setPow n) hnu]
    rw [evalTransport_sigma _ rfl, fstVal_valPair, sndVal_valPair, evalTransport_sub, htr_sp]
    congr 1
    set θ₁ := IsoEnv.cons (.fixed (sndVal (evalElem (Env.cons (evalElem ρ A) ρ)
        (saTransformWF (setPow n)).toSA)) (sndVal (evalElem (Env.cons (evalElem ρ A') ρ)
        (saTransformWF (setPow n)).toSA)))
      (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f)) θ_id)
    set θ₂ := IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f)) θ_id
    have htr_u : evalTransport θ₂ u (evalElem ρ X) = evalElem ρ X' := by
      have h := hsu.2.1 ρ hρ θ_id hθ_id he1 he2 hid_t (evalElem ρ X) (hX.2.2.2 ρ hρ)
      simpa [X', θ₂] using h.symm
    have hfrom_tup : IsTupleExpr
        (psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
          (saTransformWF (setPow n)).fromSA) := by
      rw [(saTransformWF_eq_core (setPow n)).2.2]
      exact isTupleExpr_psubst (fun j ↦ by cases j <;> simp [isTupleExpr_pair_iff])
        (isTupleExpr_saTransform (setPow n)).2
    have hrel_u : ∀ k, isoProj θ₁ (match k with
        | 0 => psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
            (saTransformWF (setPow n)).fromSA
        | k + 1 => .var (k + 2)) = θ₂ k := fun k ↦ by
      cases k with
      | zero =>
        rw [(saTransformWF_eq_core (setPow n)).2.2,
          isoProj_psubst_of_isTuple
            (θ₂ := IsoEnv.cons (.pair (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A')
              (evalElem ρ f)) (.fixed (sndVal (evalElem (Env.cons (evalElem ρ A) ρ)
                (saTransformWF (setPow n)).toSA)) (sndVal (evalElem (Env.cons (evalElem ρ A') ρ)
                (saTransformWF (setPow n)).toSA)))) θ_id)
            (fun j ↦ by cases j <;> simp [θ₁])
            (isTupleExpr_saTransform (setPow n)).2]
        exact isoProj_saTransform_setPow_fromSA n _ _ _ _ _ θ_id
      | succ k => simp [θ₁, θ₂]
    have he1_u : θ₂.env₁ = fun k ↦ evalElem θ₁.env₁ (match k with
        | 0 => psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
            (saTransformWF (setPow n)).fromSA
        | k + 1 => .var (k + 2)) := by
      funext k; cases k with
      | zero =>
        rw [(saTransformWF_eq_core (setPow n)).2.2,
          evalElem_psubst_of_isTuple (fun j ↦ by cases j <;> simp [isTupleExpr_pair_iff])]
        have henv : (fun j ↦ evalElem θ₁.env₁
            (match j with | 0 => .pair (.var 1) (.var 0) | j + 1 => .var (j + 2))) =
            Env.cons (valPair (evalElem ρ A) (sndVal (evalElem (Env.cons (evalElem ρ A) ρ)
              (saTransformWF (setPow n)).toSA))) ρ := by
          funext j; cases j with
          | zero =>
            simp only [evalElem_pair, evalElem_var, θ₁, IsoEnv.env₁_cons, isoTree_val₁_fixed,
              Env.cons_zero, Env.cons_succ, htv1]
          | succ j =>
            simp only [evalElem_eq_toElem, eval_var, SemVal.toElem_elem, θ₁, IsoEnv.env₁_cons,
              Env.cons_succ]
            exact congrFun he1 j
        rw [henv, evalElem_saTransform_setPow_fromSA n (hA.2.2.2 ρ hρ)]
        simp [θ₂, IsoEnv.env₁_cons, htv1]
      | succ k => simp [θ₁, θ₂, IsoEnv.env₁_cons]
    have he2_u : θ₂.env₂ = fun k ↦ evalElem θ₁.env₂ (match k with
        | 0 => psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2))
            (saTransformWF (setPow n)).fromSA
        | k + 1 => .var (k + 2)) := by
      funext k; cases k with
      | zero =>
        rw [(saTransformWF_eq_core (setPow n)).2.2,
          evalElem_psubst_of_isTuple (fun j ↦ by cases j <;> simp [isTupleExpr_pair_iff])]
        have henv : (fun j ↦ evalElem θ₁.env₂
            (match j with | 0 => .pair (.var 1) (.var 0) | j + 1 => .var (j + 2))) =
            Env.cons (valPair (evalElem ρ A') (sndVal (evalElem (Env.cons (evalElem ρ A') ρ)
              (saTransformWF (setPow n)).toSA))) ρ := by
          funext j; cases j with
          | zero =>
            simp only [evalElem_pair, evalElem_var, θ₁, IsoEnv.env₂_cons, isoTree_val₂_fixed,
              Env.cons_zero, Env.cons_succ, htv2]
          | succ j =>
            simp only [evalElem_eq_toElem, eval_var, SemVal.toElem_elem, θ₁, IsoEnv.env₂_cons,
              Env.cons_succ]
            exact congrFun he2 j
        rw [henv, evalElem_saTransform_setPow_fromSA n (hA'.2.2.2 ρ hρ)]
        simp [θ₂, IsoEnv.env₂_cons, htv2]
      | succ k => simp [θ₁, θ₂, IsoEnv.env₂_cons]
    exact (evalTransport_psubst_of_isTuple_eq u (evalElem ρ X)
      (fun k ↦ by cases k with | zero => exact hfrom_tup | succ _ => simp)
      he1_u he2_u hrel_u).trans htr_u
  -- Type `transFromJPrimeTau s` in `jCtx Γ σ`.
  have hτ_s : HasType.{u} (jCtx Γ σ) (transFromJPrimeTau s) .setType := by
    have hctxJ := wfCtx_jCtx hσ
    have hv1 : HasType.{u} (jCtx Γ σ) (.var 1) (shift 3 0 σ) :=
      hasType_var_of_lookupVar hctxJ (by simp [jCtx_eq, shift_add_zero])
    have hσ3 : IsClass.{u} (jCtx Γ σ) (shift 3 0 σ) := by
      simpa [jCtx_eq] using isClass_weaken_append
        (Δ := [.decl (idVar10Expr σ), .decl (shift 1 0 σ), .decl σ]) hctxJ hσ
    have hstep3 := (wf_iff_wfStep (.expr (jCtx Γ σ) (shift 3 0 σ))).mp hσ3.2.1
    rw [show shift 3 0 σ = .sigma (setPow n) (shift 3 1 u) from by
      simp [σ, shift_setPow]] at hv1 hstep3
    have hfst1 : HasType.{u} (jCtx Γ σ) (.fst (.var 1)) (setPow n) :=
      hasType_fst hstep3.1 hstep3.2 hv1
    have hsnd1 : HasType.{u} (jCtx Γ σ) (.snd (.var 1)) (subst0 (.fst (.var 1)) (shift 3 1 u)) :=
      hasType_snd hstep3.1 hstep3.2 hv1
    have hsub_u : subst0 (.fst (.var 1)) (shift 3 1 u) =
        psubst (fun | 0 => .fst (.var 1) | k + 1 => .var (k + 3)) u := by
      simp only [subst0_eq_psubst, shift_eq_psubst, psubst_comp]
      exact congrArg (fun g ↦ psubst g u) (funext fun k ↦ by
        cases k with
        | zero => simp
        | succ k =>
          have h1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
          simp [h1, ↓reduceIte])
    rw [hsub_u] at hsnd1
    have hfst1' : HasType.{u} (jCtx Γ σ) (.fst (.var 1)) (shift 3 0 (setPow n)) := by
      rwa [shift_setPow]
    have h := hasType_psubst2 (Δ := [.decl (idVar10Expr σ), .decl (shift 1 0 σ), .decl σ]) (d := 3)
      rfl hctxJ (Or.inr hPn) (Or.inl hu) hfst1' hsnd1 hs
    exact h
  have hL := hasType_transExpr_and_eval hA hA' hf hu hX hs
  have hR := soundness_jPrime_set hσ hN hN' hf_id hτ_s
  have hs1 : HasType.{u} Γ (subst2 s A X) .setType := by
    simpa [subst2_eq_psubst] using hasType_subst2 (Or.inr hPn) (Or.inl hu) hA hX hs
  have hs2 : HasType.{u} Γ (subst2 s A' X') .setType := by
    simpa [subst2_eq_psubst] using hasType_subst2 (Or.inr hPn) (Or.inl hu) hA' hX' hs
  have hsub_ev : ∀ (B Y g : Expr) (hB : HasType.{u} Γ B (setPow n))
      (hY : HasType.{u} Γ Y (subst0 B u))
      (hg : HasType.{u} Γ g (idExpr σ (.pair A X) (.pair B Y))) (ρ : Env.{u}), Sat Γ ρ →
      eval ρ (subst3 (transFromJPrimeTau s) (.pair A X) (.pair B Y) g) =
        eval ρ (subst2 s B Y) := fun B Y g hB hY hg ρ hρ ↦ by
    have hM := hasType_pair (Or.inr hPn) (Or.inl hu) hB hY
    rw [(wfExpr_subst3_and_eval hσ hN hM hg hτ_s.2.1).2 ρ hρ,
      eval_subst2_of_wf (Or.inr hPn) (Or.inl hu) hB hY hs.2.1 hρ]
    rw [transFromJPrimeTau, eval_psubst_of_isTuple (fun k ↦ by
      match k with | 0 | 1 | _ + 2 => simp)]
    congr 1; funext k; match k with
    | 0 => simp
    | 1 => simp
    | k + 2 => simp
  have hR_bij : HasType.{u} Γ (jPrimeExpr σ (.pair A X) (.pair A' X') f (transFromJPrimeTau s))
      (bijExpr (subst2 s A X) (subst2 s A' X')) := by
    refine ⟨hA.1, hR.1.2.1, (hasType_bijExpr hs1 hs2).2.1, fun ρ hρ ↦ ?_⟩
    have hm := hR.1.2.2.2 ρ hρ
    have hS1 := eval_eq_valSet_of_bttMem_semSett (by simpa [eval_setType] using hs1.2.2.2 ρ hρ)
    have hS2 := eval_eq_valSet_of_bttMem_semSett (by simpa [eval_setType] using hs2.2.2.2 ρ hρ)
    rw [eval_bijExpr (by rw [hsub_ev A X _ hA hX (hasType_reflIsoExpr hσ hN) ρ hρ]; exact hS1)
      (by rw [hsub_ev A' X' f hA' hX' hf_id ρ hρ]; exact hS2)] at hm
    rwa [eval_bijExpr hS1 hS2]
  refine ⟨hasType_eq (hasType_bijExpr hs1 hs2) hL.1 hR_bij, fun ρ hρ ↦ ?_⟩
  obtain ⟨θ_id, hθ_id, he1, he2, hid⟩ := (wfCtx_ctxParam hA.1).idIso ρ hρ
  rw [eval_eq, SemVal.elem.injEq, valProp_eq_true]
  obtain ⟨S1, S2, hS1e, hS2e, hmfL⟩ := mem_semBijSet_of_hasType_bijExpr hs1 hs2 hL.1 hρ
  obtain ⟨S1', S2', hS1e', hS2e', hmfR⟩ := mem_semBijSet_of_hasType_bijExpr hs1 hs2 hR_bij hρ
  rw [hS1e] at hS1e'; simp only [SemVal.elem.injEq, valSet_inj] at hS1e'; subst hS1e'
  rw [hS2e] at hS2e'; simp only [SemVal.elem.injEq, valSet_inj] at hS2e'; subst hS2e'
  refine ext_semPiSet (mem_semBijSet.mp hmfL).1 (mem_semBijSet.mp hmfR).1 fun y hy ↦ ?_
  have hym : bttMem y (eval ρ (subst2 s A X)) := by rw [hS1e, bttMem_valSet]; exact hy
  have hymR : bttMem y (eval ρ (subst3 (transFromJPrimeTau s) (.pair A X) (.pair A X)
      (reflIsoExpr σ (.pair A X)))) := by
    rw [hsub_ev A X _ hA hX (hasType_reflIsoExpr hσ hN) ρ hρ]; exact hym
  rw [hL.2 ρ hρ θ_id hθ_id he1 he2 hid y hym, hR.2.2 ρ hρ θ_id hθ_id he1 he2 hid y hymR]
  have hnu : isClassShape u = false :=
    isClassShape_false_of_bttMem_setType (hu.2.2.2 (Env.cons (evalElem ρ A) ρ)
      (sat_cons_decl.mpr ⟨hρ, hA.2.2.2 ρ hρ⟩))
  have hsp := saTransformWF_setPow.{u} n
  have hσ_sorts : (saTransformWF σ).sorts = n := by
    simp [σ, isClassShape_setPow, hnu, hsp.1]
  -- Simplify `jGammaExpr σ (.pair A X) (transFromJPrimeTau s)` to a tuple `psubst` of `s`.
  set fromSub : Expr := psubst (fun x ↦ match x with
      | 0 => .pair (.var 1) (.fst (.var 0))
      | k + 1 => .var (k + 2)) (saTransformWF σ).fromSA
  set subS : ℕ → Expr := fun x ↦ match x with
      | 0 => .snd fromSub
      | 1 => .fst fromSub
      | k + 2 => .var (k + 2)
  have hjG_eq : jGammaExpr σ (.pair A X) (transFromJPrimeTau s) = psubst subS s := by
    simp only [jGammaExpr_eq_psubst, transFromJPrimeTau, psubst_comp]
    exact congrArg (fun g ↦ psubst g s) (funext fun k ↦ by
      match k with
      | 0 => simp only [subS, fromSub]; rfl
      | 1 => simp only [subS, fromSub]; rfl
      | k + 2 => simp [subS])
  have hto_eq : ∀ (B Y : Expr), HasType.{u} Γ B (setPow n) →
      HasType.{u} Γ Y (subst0 B u) →
      evalElem ρ (.fst (subst0 (.pair B Y) (saTransformWF σ).toSA)) = evalElem ρ B ∧
      evalElem ρ (.snd (subst0 (.pair B Y) (saTransformWF σ).toSA)) =
        valPair (sndVal (evalElem (Env.cons (evalElem ρ B) ρ) (saTransformWF (setPow n)).toSA))
          (evalElem ρ Y) := fun B Y hB hY ↦ by
    have hM := hasType_pair (Or.inr hPn) (Or.inl hu) hB hY
    have hev := evalElem_subst0_of_wf (Or.inr hσ) hM (saTransformWF_wf hσ).2.2.1.2.1 hρ
    have hto_u : evalElem (Env.cons (valPair (evalElem ρ B) (evalElem ρ Y)) ρ)
        (saTransformWF σ).toSA =
        valPair (evalElem ρ B) (valPair
          (sndVal (evalElem (Env.cons (evalElem ρ B) ρ) (saTransformWF (setPow n)).toSA))
          (evalElem ρ Y)) := by
      have hW : evalElem (Env.cons (valPair (evalElem ρ B) (evalElem ρ Y)) ρ)
          (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1))
            (saTransformWF (setPow n)).toSA) =
          evalElem (Env.cons (evalElem ρ B) ρ) (saTransformWF (setPow n)).toSA := by
        rw [evalElem_psubst_of_isTuple (fun k ↦ by cases k <;> simp)]
        congr 1; funext k; cases k with
        | zero => simp
        | succ k => simp
      have hto_expr : (saTransformWF σ).toSA =
          .pair (.fst (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1))
              (saTransformWF (setPow n)).toSA))
            (.pair (.snd (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1))
              (saTransformWF (setPow n)).toSA)) (.snd (.var 0))) := by
        rw [saTransformWF_sigma_true_false (isClassShape_setPow n) hnu]; rfl
      rw [hto_expr]
      simp only [evalElem_eq_toElem, eval_pair, eval_fst, eval_snd, eval_var, SemVal.toElem_elem,
        Env.cons_zero, sndVal_valPair]
      have hspB := hsp.2 (hB.2.2.2 ρ hρ)
      dsimp only [evalElem_eq_toElem] at hW hspB
      rw [hW, hspB]
    have hpair_ev : evalElem ρ (.pair B Y) = valPair (evalElem ρ B) (evalElem ρ Y) := by
      simp
    rw [hpair_ev, hto_u] at hev
    exact ⟨by
        rw [evalElem_fst]
        exact (congrArg fstVal hev).trans (fstVal_valPair _ _),
      by
        rw [evalElem_snd]
        exact (congrArg sndVal hev).trans (sndVal_valPair _ _)⟩
  have hto1 := hto_eq A X hA hX
  have hto2 := hto_eq A' X' hA' hX'
  have hfm : evalElem ρ f ∈ idSetPowSem n (evalElem ρ A) (evalElem ρ A') := by
    have hm := hf.2.2.2 ρ hρ
    rw [eval_idSetPowExpr n (hA.2.2.2 ρ hρ) (hA'.2.2.2 ρ hρ), bttMem_valSet] at hm; exact hm
  obtain ⟨_, htv1, htv2⟩ := typeIso_ofSetPow_setPow n θ_id (evalElem ρ A) (evalElem ρ A')
    (evalElem ρ f) (he1.symm ▸ hA.2.2.2 ρ hρ) (he2.symm ▸ hA'.2.2.2 ρ hρ) hfm
  set θL := IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'))
    (IsoEnv.cons (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A') (evalElem ρ f)) θ_id)
  set θR := IsoEnv.cons
    (.fixed (evalElem ρ (.pair (.snd (subst0 (.pair A X) (saTransformWF σ).toSA))
        (reflIsoExpr σ (.pair A X))))
      (evalElem ρ (.pair (.snd (subst0 (.pair A' X') (saTransformWF σ).toSA)) f)))
    (IsoEnv.cons (IsoTree.ofSetPow (saTransformWF σ).sorts
      (evalElem ρ (.fst (subst0 (.pair A X) (saTransformWF σ).toSA)))
      (evalElem ρ (.fst (subst0 (.pair A' X') (saTransformWF σ).toSA))) (evalElem ρ f)) θ_id)
  have hfrom_tup : IsTupleExpr fromSub := by
    dsimp only [fromSub]
    rw [(saTransformWF_eq_core σ).2.2]
    exact isTupleExpr_psubst (fun j ↦ by cases j <;> simp [isTupleExpr_pair_iff])
      (isTupleExpr_saTransform σ).2
  have hsub_tup : ∀ k, IsTupleExpr (subS k) := fun k ↦ by
    match k with
    | 0 | 1 => exact hfrom_tup
    | _ + 2 => simp [subS]
  have hfrom_σ : fromSub = .pair
      (psubst (fun x ↦ match x with
          | 0 => .pair (.fst (.pair (.var 1) (.fst (.var 0))))
              (.fst (.snd (.pair (.var 1) (.fst (.var 0)))))
          | k + 1 => .var (k + 2)) (saTransformWF (setPow n)).fromSA)
      (.snd (.snd (.pair (.var 1) (.fst (.var 0))))) := by
    dsimp only [fromSub]
    have hfr : (saTransformWF σ).fromSA =
        .pair (psubst (fun x ↦ match x with
            | 0 => .pair (.fst (.var 0)) (.fst (.snd (.var 0)))
            | k + 1 => .var (k + 1)) (saTransformWF (setPow n)).fromSA)
          (.snd (.snd (.var 0))) := by
      rw [saTransformWF_sigma_true_false (isClassShape_setPow n) hnu]; rfl
    rw [hfr, psubst_pair, psubst_comp]
    refine congrArg₂ Expr.pair (congrArg (fun g ↦ psubst g _) (funext fun j ↦ by
      cases j with
      | zero => rfl
      | succ j => rfl)) rfl
  have h0_eq1 : evalElem ρ (.pair (.snd (subst0 (.pair A X) (saTransformWF σ).toSA))
      (reflIsoExpr σ (.pair A X))) =
      valPair (valPair (sndVal (evalElem (Env.cons (evalElem ρ A) ρ)
        (saTransformWF (setPow n)).toSA)) (evalElem ρ X))
        (evalElem ρ (reflIsoExpr σ (.pair A X))) := by
    rw [evalElem_pair, hto1.2]
  have h0_eq2 : evalElem ρ (.pair (.snd (subst0 (.pair A' X') (saTransformWF σ).toSA)) f) =
      valPair (valPair (sndVal (evalElem (Env.cons (evalElem ρ A') ρ)
        (saTransformWF (setPow n)).toSA)) (evalElem ρ X')) (evalElem ρ f) := by
    rw [evalElem_pair, hto2.2]
  have hrelS : ∀ k, isoProj θR (subS k) = θL k := fun k ↦ by
    match k with
    | 0 =>
      simp only [subS, hfrom_σ, isoProj_snd, isoProj_fst, isoProj_pair, isoProj_var, θR, θL,
        IsoEnv.cons_zero, IsoEnv.cons_succ, isoTree_snd_pair, isoTree_fst_fixed,
        isoTree_snd_fixed, h0_eq1, h0_eq2, fstVal_valPair, sndVal_valPair]
    | 1 =>
      simp only [subS, hfrom_σ, isoProj_fst, isoProj_pair, isoTree_fst_pair, θR, θL,
        IsoEnv.cons_succ]
      rw [hσ_sorts, hto1.1, hto2.1, h0_eq1, h0_eq2, (saTransformWF_eq_core (setPow n)).2.2,
        isoProj_psubst_of_isTuple
          (θ₂ := IsoEnv.cons (.pair (IsoTree.ofSetPow n (evalElem ρ A) (evalElem ρ A')
            (evalElem ρ f)) (.fixed (sndVal (evalElem (Env.cons (evalElem ρ A) ρ)
              (saTransformWF (setPow n)).toSA)) (sndVal (evalElem (Env.cons (evalElem ρ A') ρ)
              (saTransformWF (setPow n)).toSA)))) θ_id)
          (fun j ↦ by
            cases j with
            | zero => simp
            | succ j => simp)
          (isTupleExpr_saTransform (setPow n)).2]
      exact isoProj_saTransform_setPow_fromSA n _ _ _ _ _ θ_id
    | k + 2 => simp [subS, θR, θL]
  have he1S : θL.env₁ = fun k ↦ evalElem θR.env₁ (subS k) := by
    funext k; match k with
    | 0 =>
      simp only [subS, hfrom_σ, evalElem_fst, evalElem_snd, evalElem_pair, evalElem_var, θR, θL,
        IsoEnv.env₁_cons, isoTree_val₁_fixed, Env.cons_zero, h0_eq1, fstVal_valPair, sndVal_valPair]
    | 1 =>
      dsimp only [subS]
      rw [hfrom_σ]
      have h1lhs : θL.env₁ 1 = evalElem ρ A := by simp [θL, IsoEnv.env₁_cons, htv1]
      rw [h1lhs]
      conv_rhs =>
        rw [evalElem_fst, evalElem_pair, fstVal_valPair]
      rw [(saTransformWF_eq_core (setPow n)).2.2,
        evalElem_psubst_of_isTuple (fun j ↦ by cases j <;> simp [isTupleExpr_pair_iff])]
      have henv : (fun j ↦ evalElem θR.env₁
          (match j with
          | 0 => .pair (.fst (.pair (.var 1) (.fst (.var 0))))
              (.fst (.snd (.pair (.var 1) (.fst (.var 0)))))
          | j + 1 => .var (j + 2))) =
          Env.cons (valPair (evalElem ρ A) (sndVal (evalElem (Env.cons (evalElem ρ A) ρ)
            (saTransformWF (setPow n)).toSA))) ρ := by
        funext j; cases j with
        | zero =>
          simp only [evalElem_pair, evalElem_fst, evalElem_snd, evalElem_var, θR, IsoEnv.env₁_cons,
            isoTree_val₁_fixed, Env.cons_zero, Env.cons_succ, hσ_sorts, hto1.1, hto2.1, h0_eq1,
            fstVal_valPair, sndVal_valPair, htv1]
        | succ j =>
          simp only [evalElem_eq_toElem, eval_var, SemVal.toElem_elem, θR, IsoEnv.env₁_cons,
            Env.cons_succ]
          exact congrFun he1 j
      rw [henv, evalElem_saTransform_setPow_fromSA n (hA.2.2.2 ρ hρ)]
    | k + 2 => simp [subS, θR, θL, IsoEnv.env₁_cons]
  have he2S : θL.env₂ = fun k ↦ evalElem θR.env₂ (subS k) := by
    funext k; match k with
    | 0 =>
      simp only [subS, hfrom_σ, evalElem_fst, evalElem_snd, evalElem_pair, evalElem_var, θR, θL,
        IsoEnv.env₂_cons, isoTree_val₂_fixed, Env.cons_zero, h0_eq2, fstVal_valPair, sndVal_valPair]
    | 1 =>
      dsimp only [subS]
      rw [hfrom_σ]
      have h1lhs : θL.env₂ 1 = evalElem ρ A' := by simp [θL, IsoEnv.env₂_cons, htv2]
      rw [h1lhs]
      conv_rhs =>
        rw [evalElem_fst, evalElem_pair, fstVal_valPair]
      rw [(saTransformWF_eq_core (setPow n)).2.2,
        evalElem_psubst_of_isTuple (fun j ↦ by cases j <;> simp [isTupleExpr_pair_iff])]
      have henv : (fun j ↦ evalElem θR.env₂
          (match j with
          | 0 => .pair (.fst (.pair (.var 1) (.fst (.var 0))))
              (.fst (.snd (.pair (.var 1) (.fst (.var 0)))))
          | j + 1 => .var (j + 2))) =
          Env.cons (valPair (evalElem ρ A') (sndVal (evalElem (Env.cons (evalElem ρ A') ρ)
            (saTransformWF (setPow n)).toSA))) ρ := by
        funext j; cases j with
        | zero =>
          simp only [evalElem_pair, evalElem_fst, evalElem_snd, evalElem_var, θR, IsoEnv.env₂_cons,
            isoTree_val₂_fixed, Env.cons_zero, Env.cons_succ, hσ_sorts, hto1.1, hto2.1, h0_eq2,
            fstVal_valPair, sndVal_valPair, htv2]
        | succ j =>
          simp only [evalElem_eq_toElem, eval_var, SemVal.toElem_elem, θR, IsoEnv.env₂_cons,
            Env.cons_succ]
          exact congrFun he2 j
      rw [henv, evalElem_saTransform_setPow_fromSA n (hA'.2.2.2 ρ hρ)]
    | k + 2 => simp [subS, θR, θL, IsoEnv.env₂_cons]
  rw [hjG_eq]
  exact (evalTransport_psubst_of_isTuple_eq s y hsub_tup he1S he2S hrelS).symm

end ReverseExpressibility

section NonDegenerateWitness

/-- Non-degenerate witness instantiating `soundness_jPrime_set`, `soundness_jOp_set`,
`jOpExpr_refl_eq`, `jPrime_from_j`, and `soundness_jPrime_type` (on the proper class family
`τ := magmaClass`) over the concrete 2-element cyclic group `ℤ/2ℤ` (`z2GroupVal`). -/
theorem mltt_j_group_witness :
    let Γ : Ctx := [.decl groupClass]
    let τ_set : Expr := .fst (.var 1)
    let τ_cls : Expr := magmaClass
    Sat.{u} Γ (Env.cons z2GroupVal.{u} (fun _ ↦ ∅)) ∧
    HasType.{u} Γ (jPrimeExpr groupClass (.var 0) (.var 0)
        (reflIsoExpr groupClass (.var 0)) τ_set)
      (bijExpr (subst3 τ_set (.var 0) (.var 0) (reflIsoExpr groupClass (.var 0)))
        (subst3 τ_set (.var 0) (.var 0) (reflIsoExpr groupClass (.var 0)))) ∧
    Valid.{u} Γ (.eq (jOpExpr groupClass (.var 0) (.var 0) (reflIsoExpr groupClass (.var 0))
        (jArrowFamily groupClass τ_set) (jArrowRefl groupClass τ_set))
      (jPrimeExpr groupClass (.var 0) (.var 0) (reflIsoExpr groupClass (.var 0)) τ_set)) ∧
    bttMem.{u} (jPrimeSem Γ groupClass (.var 0) (.var 0) (reflIsoExpr groupClass (.var 0))
        τ_cls (Env.cons z2GroupVal.{u} (fun _ ↦ ∅)) z2GroupVal.{u})
      (eval (Env.cons z2GroupVal.{u} (fun _ ↦ ∅))
        (subst3 τ_cls (.var 0) (.var 0) (reflIsoExpr groupClass (.var 0)))) := by
  intro Γ τ_set τ_cls
  have hG0 := isClass_group wfCtx_nil.{u}
  have hctx := wfCtx_cons_decl (Or.inr hG0)
  have hG := isClass_group hctx
  have hv0 : HasType.{u} Γ (.var 0) groupClass := by
    simpa [Γ, groupClass_eq, magmaClass_eq, groupAxioms_eq] using hasType_var_zero (Or.inr hG0)
  have hrefl := hasType_reflIsoExpr hG hv0
  have hJctx := wfCtx_jCtx hG
  have hτ_set : HasType.{u} (jCtx Γ groupClass) τ_set .setType := by
    have hM := isClass_magma hJctx
    have hstepM := (wf_iff_wfStep (.expr (jCtx Γ groupClass) magmaClass)).mp hM.2.1
    have hG1 : HasType.{u} (jCtx Γ groupClass) (.var 1) groupClass :=
      hasType_var_of_lookupVar hJctx
        (by simp [jCtx_eq, groupClass_eq, magmaClass_eq, groupAxioms_eq])
    exact hasType_fst hstepM.1 hstepM.2 (hasType_sub_elim hM.2.1 hG1)
  have hτ_cls : IsType.{u} (jCtx Γ groupClass) τ_cls := Or.inr (isClass_magma hJctx)
  have hsat : Sat.{u} Γ (Env.cons z2GroupVal.{u} (fun _ ↦ ∅)) :=
    sat_cons_decl.mpr ⟨trivial, z2GroupVal_mem_groupClass (fun _ ↦ ∅)⟩
  have hz2_mag : bttMem z2GroupVal.{u} (eval (Env.cons z2GroupVal.{u} (fun _ ↦ ∅))
      (subst3 τ_cls (.var 0) (.var 0) (reflIsoExpr groupClass (.var 0)))) := by
    have hsub : subst3 τ_cls (.var 0) (.var 0) (reflIsoExpr groupClass (.var 0)) = magmaClass := by
      simp [τ_cls, subst3_eq_psubst, magmaClass_eq]
    rw [hsub]
    have hm := z2GroupVal_mem_groupClass.{u} (Env.cons z2GroupVal.{u} (fun _ ↦ ∅))
    rw [groupClass_eq, eval_sub, bttMem_semSub] at hm
    exact hm.1
  refine ⟨hsat, (soundness_jPrime_set hG hv0 hv0 hrefl hτ_set).1,
    jPrime_from_j hG hv0 hv0 hrefl hτ_set,
    soundness_jPrime_type hG hv0 hv0 hrefl hτ_cls hsat hz2_mag⟩

end NonDegenerateWitness

end

end Papers.arxiv_2104_08958
