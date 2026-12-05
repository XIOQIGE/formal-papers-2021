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

public import Papers.arxiv_2104_08958.Isomorphism

/-!
# Section 4.3 (Base): Generalized `U_i` Transport, `J` Context, and Reflexive Transport

Provides the foundational definitions and lemmas for Section 4.3 of McAllester (2021)
(`main.tex:973-1037`):

- Generalized transport `transportIsoTree` and `evalTransportType` on arbitrary types
  `Γ ⊨ σ : U_i` (sets and classes, `main.tex:1018-1022`), with soundness
  (`typeIso_transportIsoTree`) and identity law (`evalTransportType_idEq`).
- The MLTT `J`-context `jCtx`, `idVar10Expr`, `reflIsoVar0`, `jReflTau`, `subst3`, and parallel
  substitution lemmas (`wfExpr_subst3_and_eval`, `wfExpr_psubst_jCtx`).
- Reflexive transport identity `evalTransport_idSetPowExpr_refl` (`main.tex:1028`).

## Main definitions

- `transportIsoTree`, `evalTransportType`: generalized transport across arbitrary `U_i` types.
- `idVar10Expr`, `jCtx`, `reflIsoVar0`, `jReflTau`, `subst3`: MLTT `J` context and substitution.

## Main results

- `typeIso_transportIsoTree`, `evalTransportType_idEq`: soundness and identity law of `U_i`
  transport.
- `wfCtx_jCtx`, `wfExpr_subst3_and_eval`, `wfExpr_psubst_jCtx`: typing and substitution into `jCtx`.
- `evalTransport_idSetPowExpr_refl`: transport along `idSetPowExpr` preserves `reflSetPowExpr`.

## References

- David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
  Isomorphism*, `arXiv:2104.08958`, Section 4.3.
-/

namespace Papers.arxiv_2104_08958

public section

universe u

section GeneralizedTypeTransport

/-- Generalized transport tree construction on arbitrary types `σ : U_i` (sets and classes,
`main.tex:1018-1022`): preserves sets via `evalTransport`, attaches identity sort bijections on
`Set`, descends through subclasses, and transports dependent `Σ`-class pairs recursively. -/
noncomputable def transportIsoTree : IsoEnv.{u} → Expr → ZFSet.{u} → IsoTree.{u}
  | θ, σ, x =>
    if isClassShape σ then
      match σ with
      | .setType => .sort (unSetVal x) (unSetVal x) (idBij (unSetVal x))
      | .sub τ _ => transportIsoTree θ τ x
      | .sigma τ γ =>
        let t₁ := transportIsoTree θ τ (fstVal x)
        let t₂ := transportIsoTree (IsoEnv.cons t₁ θ) γ (sndVal x)
        .pair t₁ t₂
      | _ => .fixed x x
    else
      .fixed x (evalTransport θ σ x)

/-- Generalized transport value on arbitrary `U_i` types (sets and classes):
for sets (`isClassShape σ = false`), this is definitionally `evalTransport θ σ x`. -/
noncomputable def evalTransportType (θ : IsoEnv.{u}) (σ : Expr) (x : ZFSet.{u}) : ZFSet.{u} :=
  (transportIsoTree θ σ x).val₂

theorem transportIsoTree_of_not_isClassShape {θ : IsoEnv.{u}} {σ : Expr}
    (hnc : isClassShape σ = false) (x : ZFSet.{u}) :
    transportIsoTree θ σ x = .fixed x (evalTransport θ σ x) := by
  unfold transportIsoTree
  simp [hnc]

theorem evalTransportType_of_not_isClassShape {θ : IsoEnv.{u}} {σ : Expr}
    (hnc : isClassShape σ = false) (x : ZFSet.{u}) :
    evalTransportType θ σ x = evalTransport θ σ x := by
  unfold evalTransportType transportIsoTree
  simp [hnc]

/-- **Soundness of Generalized `U_i` Transport (`main.tex:1018-1024`)**:
For every well-formed type `Γ ⊨ σ : U_i` (set OR class), every context isomorphism `CtxIso Γ θ`,
and every `x ∈ eval θ.env₁ σ`, `transportIsoTree θ σ x` is a valid `TypeIso θ σ` with left value
`x` and right value `evalTransportType θ σ x ∈ eval θ.env₂ σ`. -/
theorem typeIso_transportIsoTree : ∀ {Γ : Ctx} {σ : Expr},
    IsType.{u} Γ σ → ∀ {θ : IsoEnv.{u}}, CtxIso Γ θ → ∀ {x : ZFSet.{u}},
    bttMem x (eval θ.env₁ σ) →
    TypeIso θ σ (transportIsoTree θ σ x) ∧
    (transportIsoTree θ σ x).val₁ = x ∧
    bttMem (evalTransportType θ σ x) (eval θ.env₂ σ) := by
  intro Γ σ hσ
  induction σ generalizing Γ with
  | setType =>
    intro θ _ x hx
    rw [eval_setType, bttMem_semSett] at hx
    obtain ⟨S, rfl⟩ := hx
    simp only [transportIsoTree, evalTransportType, isClassShape_setType, ↓reduceIte,
      unSetVal_valSet]
    exact ⟨typeIso_setType.mpr ⟨S, S, idBij S, rfl, idBij_mem_semBijSet S⟩, rfl,
      by rw [eval_setType, bttMem_semSett]; exact ⟨S, rfl⟩⟩
  | sub τ φ ihτ _ =>
    intro θ hθ x hx
    by_cases hc : isClassShape τ = true
    · have hcl : IsClass.{u} Γ (.sub τ φ) := isClass_of_isType_shape hσ hc
      have hstep := (wf_iff_wfStep (.expr Γ (.sub τ φ))).mp hcl.2.1
      rw [eval_sub, bttMem_semSub] at hx
      obtain ⟨ht, hv1, hv2⟩ := ihτ hstep.1 hθ hx.1
      have hpar := parametricity_bool hstep.2 (ctxIso_cons hθ ht)
      have hφ2 : eval (Env.cons (evalTransportType θ τ x) θ.env₂) φ = .elem (valBool true) := by
        have h1 : (IsoEnv.cons (transportIsoTree θ τ x) θ).env₁ = Env.cons x θ.env₁ := by
          simp [IsoEnv.env₁_cons, hv1]
        have h2 : (IsoEnv.cons (transportIsoTree θ τ x) θ).env₂ =
            Env.cons (evalTransportType θ τ x) θ.env₂ := by
          simp [IsoEnv.env₂_cons, evalTransportType]
        rw [h1, h2] at hpar; exact hpar.symm.trans hx.2
      simp only [transportIsoTree, evalTransportType, isClassShape_sub, hc, ↓reduceIte]
      refine ⟨(typeIso_sub_of_isClassShape hc).mpr ⟨ht, hv1.symm ▸ hx.2, hφ2⟩, hv1, ?_⟩
      rw [eval_sub, bttMem_semSub]; exact ⟨hv2, hφ2⟩
    · have hnc : isClassShape (.sub τ φ) = false := by
        simp [Bool.eq_false_iff.mpr hc]
      have hs := hasType_setType_of_isType_shape hσ hnc
      have gs := hasType_setType_goodSet hs
      simp only [transportIsoTree, evalTransportType, hnc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(typeIso_of_not_isClassShape hnc).mpr
        ⟨x, evalTransport θ (.sub τ φ) x, rfl, hx, gs.mapMem θ hθ x hx, rfl⟩,
        rfl, gs.mapMem θ hθ x hx⟩
  | sigma τ γ ihτ ihγ =>
    intro θ hθ x hx
    by_cases hc : (isClassShape τ || isClassShape γ) = true
    · have hcl : IsClass.{u} Γ (.sigma τ γ) := isClass_of_isType_shape hσ hc
      have hstep := (wf_iff_wfStep (.expr Γ (.sigma τ γ))).mp hcl.2.1
      rw [eval_sigma, bttMem_semSigma] at hx
      obtain ⟨a, b, rfl, ha, hb⟩ := hx
      obtain ⟨ht1, h1v1, h1v2⟩ := ihτ hstep.1 hθ ha
      have hθ1 := ctxIso_cons hθ ht1
      have hb1 : bttMem b (eval (IsoEnv.cons (transportIsoTree θ τ a) θ).env₁ γ) := by
        simpa [IsoEnv.env₁_cons, h1v1] using hb
      obtain ⟨ht2, h2v1, h2v2⟩ := ihγ hstep.2 hθ1 hb1
      simp only [transportIsoTree, evalTransportType, isClassShape_sigma, hc, ↓reduceIte,
        fstVal_valPair, sndVal_valPair, isoTree_val₁_pair, isoTree_val₂_pair]
      refine ⟨(typeIso_sigma_of_isClassShape hc).mpr ⟨_, _, rfl, ht1, ht2⟩,
        congrArg₂ valPair h1v1 h2v1, ?_⟩
      rw [eval_sigma, bttMem_semSigma]
      exact ⟨_, _, rfl, h1v2, by simpa [IsoEnv.env₂_cons, evalTransportType] using h2v2⟩
    · have hnc : isClassShape (.sigma τ γ) = false := Bool.eq_false_iff.mpr hc
      have hs := hasType_setType_of_isType_shape hσ hnc
      have gs := hasType_setType_goodSet hs
      simp only [transportIsoTree, evalTransportType, hnc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨(typeIso_of_not_isClassShape hnc).mpr
        ⟨x, evalTransport θ (.sigma τ γ) x, rfl, hx, gs.mapMem θ hθ x hx, rfl⟩,
        rfl, gs.mapMem θ hθ x hx⟩
  | var _ | boolType | boolLit _ | pair _ _ | fst _ | snd _ | pi _ _ | lam _ _ | app _ _
  | eq _ _ | isoEq _ _ _ | forallE _ _ | existsE _ _ | notE _ | orE _ _ | andE _ _
  | impE _ _ | iffE _ _ | theE _ _ =>
    intro θ hθ x hx
    have hs := hasType_setType_of_isType_shape hσ rfl
    have gs := hasType_setType_goodSet hs
    rw [transportIsoTree_of_not_isClassShape rfl, evalTransportType_of_not_isClassShape rfl]
    exact ⟨(typeIso_of_not_isClassShape rfl).mpr
      ⟨x, evalTransport θ _ x, rfl, hx, gs.mapMem θ hθ x hx, rfl⟩,
      rfl, gs.mapMem θ hθ x hx⟩

/-- **Identity Law (β-rule engine) for Generalized `U_i` Transport**:
Whenever every slot in `θ` is an identity tree (`IsIdTree`), `transportIsoTree θ σ x` is an
identity tree and `evalTransportType θ σ x = x` for every well-formed type `σ : U_i`. -/
theorem evalTransportType_idEq : ∀ {Γ : Ctx} {σ : Expr},
    IsType.{u} Γ σ → ∀ {θ : IsoEnv.{u}}, CtxIso Γ θ → (∀ k, IsIdTree (θ k)) →
    ∀ {x : ZFSet.{u}}, bttMem x (eval θ.env₁ σ) →
    IsIdTree (transportIsoTree θ σ x) ∧ evalTransportType θ σ x = x := by
  intro Γ σ hσ
  induction σ generalizing Γ with
  | setType =>
    intro θ _ _ x hx
    rw [eval_setType, bttMem_semSett] at hx
    obtain ⟨S, rfl⟩ := hx
    simp only [transportIsoTree, evalTransportType, isClassShape_setType, ↓reduceIte,
      unSetVal_valSet]
    exact ⟨.sort S, rfl⟩
  | sub τ φ ihτ _ =>
    intro θ hθ hid x hx
    by_cases hc : isClassShape τ = true
    · have hcl : IsClass.{u} Γ (.sub τ φ) := isClass_of_isType_shape hσ hc
      have hstep := (wf_iff_wfStep (.expr Γ (.sub τ φ))).mp hcl.2.1
      rw [eval_sub, bttMem_semSub] at hx
      simp only [transportIsoTree, evalTransportType, isClassShape_sub, hc, ↓reduceIte]
      exact ihτ hstep.1 hθ hid hx.1
    · have hnc : isClassShape (.sub τ φ) = false := by
        simp [Bool.eq_false_iff.mpr hc]
      have hs := hasType_setType_of_isType_shape hσ hnc
      have hid_eq := (hasType_setType_goodSet hs).idEq θ hθ hid x hx
      simp only [transportIsoTree, evalTransportType, hnc, Bool.false_eq_true, ↓reduceIte, hid_eq]
      exact ⟨.fixed x, rfl⟩
  | sigma τ γ ihτ ihγ =>
    intro θ hθ hid x hx
    by_cases hc : (isClassShape τ || isClassShape γ) = true
    · have hcl : IsClass.{u} Γ (.sigma τ γ) := isClass_of_isType_shape hσ hc
      have hstep := (wf_iff_wfStep (.expr Γ (.sigma τ γ))).mp hcl.2.1
      rw [eval_sigma, bttMem_semSigma] at hx
      obtain ⟨a, b, rfl, ha, hb⟩ := hx
      obtain ⟨ht1, h1v1, _⟩ := typeIso_transportIsoTree hstep.1 hθ ha
      obtain ⟨hid1, heq1⟩ := ihτ hstep.1 hθ hid ha
      have hθ1 := ctxIso_cons hθ ht1
      have hid' : ∀ k, IsIdTree (IsoEnv.cons (transportIsoTree θ τ a) θ k) := fun k ↦ by
        cases k with | zero => exact hid1 | succ k => exact hid k
      have hb1 : bttMem b (eval (IsoEnv.cons (transportIsoTree θ τ a) θ).env₁ γ) := by
        simpa [IsoEnv.env₁_cons, h1v1] using hb
      obtain ⟨hid2, heq2⟩ := ihγ hstep.2 hθ1 hid' hb1
      simp only [transportIsoTree, evalTransportType, isClassShape_sigma, hc, ↓reduceIte,
        fstVal_valPair, sndVal_valPair, isoTree_val₂_pair]
      exact ⟨.pair hid1 hid2, congrArg₂ valPair heq1 heq2⟩
    · have hnc : isClassShape (.sigma τ γ) = false := Bool.eq_false_iff.mpr hc
      have hs := hasType_setType_of_isType_shape hσ hnc
      have hid_eq := (hasType_setType_goodSet hs).idEq θ hθ hid x hx
      simp only [transportIsoTree, evalTransportType, hnc, Bool.false_eq_true, ↓reduceIte, hid_eq]
      exact ⟨.fixed x, rfl⟩
  | var _ | boolType | boolLit _ | pair _ _ | fst _ | snd _ | pi _ _ | lam _ _ | app _ _
  | eq _ _ | isoEq _ _ _ | forallE _ _ | existsE _ _ | notE _ | orE _ _ | andE _ _
  | impE _ _ | iffE _ _ | theE _ _ =>
    intro θ hθ hid x hx
    have hs := hasType_setType_of_isType_shape hσ rfl
    have hid_eq := (hasType_setType_goodSet hs).idEq θ hθ hid x hx
    rw [transportIsoTree_of_not_isClassShape rfl, evalTransportType_of_not_isClassShape rfl, hid_eq]
    exact ⟨.fixed x, rfl⟩

end GeneralizedTypeTransport

section JContextAndHelpers

/-- Simultaneous 3-variable substitution `e[a, b, c]` replacing `var 2 ↦ a`, `var 1 ↦ b`,
`var 0 ↦ c`, and shifting `var (k + 3) ↦ var k`. -/
@[expose] def subst3 (e a b c : Expr) : Expr :=
  psubst (fun | 0 => c | 1 => b | 2 => a | k + 3 => .var k) e

/-- Syntactic isomorphism set `Id(σ, n, n')` in context `Γ; n:σ; n':σ` (`main.tex:983, 994`). -/
@[expose] def idVar10Expr (σ : Expr) : Expr :=
  let T := saTransformWF σ
  idSAExpr T.sorts (shift 2 1 T.sig) (shift 1 0 T.toSA) (shift 1 1 T.toSA)

/-- MLTT `J` family context `Γ; n:σ; n':σ; g:Id(σ, n, n')` (`main.tex:983, 994`). -/
@[expose] def jCtx (Γ : Ctx) (σ : Expr) : Ctx :=
  .decl (idVar10Expr σ) :: .decl (shift 1 0 σ) :: .decl σ :: Γ

/-- Reflexivity isomorphism `Refl(σ, n)` in context `Γ; n:σ` (`main.tex:985`). -/
@[expose] def reflIsoVar0 (σ : Expr) : Expr :=
  let T := saTransformWF σ
  reflSetPowExpr T.sorts (.fst T.toSA)

/-- Diagonal family `τ[n, n, Refl(σ, n)]` in context `Γ; n:σ` (`main.tex:985`). -/
@[expose] def jReflTau (σ τ : Expr) : Expr :=
  psubst (fun | 0 => reflIsoVar0 σ | 1 => .var 0 | 2 => .var 0 | k + 3 => .var (k + 1)) τ

/-- Context characterization of `jCtx`. -/
theorem jCtx_eq (Γ : Ctx) (σ : Expr) :
    jCtx Γ σ = .decl (idVar10Expr σ) :: .decl (shift 1 0 σ) :: .decl σ :: Γ := rfl

/-- Parallel-substitution characterization of `subst3`. -/
theorem subst3_eq_psubst (e a b c : Expr) :
    subst3 e a b c = psubst (fun | 0 => c | 1 => b | 2 => a | k + 3 => .var k) e := rfl

/-- Characterization of `reflIsoVar0`. -/
theorem reflIsoVar0_eq (σ : Expr) :
    reflIsoVar0 σ = reflSetPowExpr (saTransformWF σ).sorts (.fst (saTransformWF σ).toSA) := rfl

/-- Parallel-substitution characterization of `jReflTau`. -/
theorem jReflTau_eq_psubst (σ τ : Expr) :
    jReflTau σ τ =
      psubst (fun | 0 => reflIsoVar0 σ | 1 => .var 0 | 2 => .var 0 | k + 3 => .var (k + 1)) τ := rfl

theorem psubst_reflSetPowExpr (θ : ℕ → Expr) : ∀ (n : ℕ) (A : Expr),
    psubst θ (reflSetPowExpr n A) = reflSetPowExpr n (psubst θ A)
  | 0, A => by simp [reflSetPowExpr, idBijExpr, psubst, liftSub]
  | n + 1, A => by
    simp [reflSetPowExpr, idBijExpr, psubst, liftSub, psubst_reflSetPowExpr θ n (.snd A)]

theorem subst0_reflIsoVar0 (σ N : Expr) :
    subst0 N (reflIsoVar0 σ) = reflIsoExpr σ N := by
  simp [reflIsoVar0, reflIsoExpr_eq, subst0_eq_psubst, psubst_reflSetPowExpr]

theorem subst0_jReflTau (σ N τ : Expr) :
    subst0 N (jReflTau σ τ) = subst3 τ N N (reflIsoExpr σ N) := by
  simp only [subst0_eq_psubst, jReflTau, subst3, psubst_comp]
  exact congrArg (fun f ↦ psubst f τ) (funext fun k ↦ by
    match k with
    | 0 => exact subst0_reflIsoVar0 σ N
    | 1 => rfl
    | 2 => rfl
    | k + 3 => rfl)

theorem hasType_idVar10Expr {Γ : Ctx} {σ : Expr} (hσ : IsClass.{u} Γ σ) :
    let Γ₂ := .decl (shift 1 0 σ) :: .decl σ :: Γ
    HasType.{u} Γ₂ (idVar10Expr σ) .setType ∧
    ∀ (ρ : Env.{u}), Sat Γ₂ ρ → ∀ f : ZFSet.{u},
      bttMem f (eval ρ (idVar10Expr σ)) ↔
        f ∈ idSetPowSem (saTransformWF σ).sorts
          (fstVal (evalElem (Env.cons (ρ 1) ρ.tail.tail) (saTransformWF σ).toSA))
          (fstVal (evalElem (Env.cons (ρ 0) ρ.tail.tail) (saTransformWF σ).toSA)) ∧
        evalTransport
          (IsoEnv.cons (IsoTree.ofSetPow (saTransformWF σ).sorts
            (fstVal (evalElem (Env.cons (ρ 1) ρ.tail.tail) (saTransformWF σ).toSA))
            (fstVal (evalElem (Env.cons (ρ 0) ρ.tail.tail) (saTransformWF σ).toSA)) f)
            (IsoEnv.ofEnv ρ.tail.tail))
          (saTransformWF σ).sig
          (sndVal (evalElem (Env.cons (ρ 1) ρ.tail.tail) (saTransformWF σ).toSA)) =
          sndVal (evalElem (Env.cons (ρ 0) ρ.tail.tail) (saTransformWF σ).toSA) := by
  obtain ⟨hsig, hax, hto, _⟩ := saTransformWF_wf hσ
  set T := saTransformWF σ
  have hctx1 := wfCtx_cons_decl (Or.inr hσ)
  have hσ1 := isClass_weaken_decl hctx1 hσ
  have hctx2 := wfCtx_cons_decl (Or.inr hσ1)
  let Γ₂ : Ctx := .decl (shift 1 0 σ) :: .decl σ :: Γ
  have hPn2 := isClass_setPow hctx2 T.sorts
  have hsig2 : HasType.{u} (.decl (setPow T.sorts) :: Γ₂) (shift 2 1 T.sig) .setType := by
    have h := hasType_weaken_mid_append (Δ₀ := [.decl (shift 1 0 σ), .decl σ])
      (Δ := [.decl (setPow T.sorts)]) hctx2 hsig
    simpa [Γ₂, shift_setPow] using h
  have hax2 : HasType.{u} (.decl (shift 2 1 T.sig) :: .decl (setPow T.sorts) :: Γ₂)
      (shift 2 2 T.ax) .boolType := by
    have h := hasType_weaken_mid_append (Δ₀ := [.decl (shift 1 0 σ), .decl σ])
      (Δ := [.decl T.sig, .decl (setPow T.sorts)]) hctx2 hax
    simpa [Γ₂, shift_setPow] using h
  have hη2 : HasType.{u} (.decl (setPow T.sorts) :: Γ₂)
      (.sub (shift 2 1 T.sig) (shift 2 2 T.ax)) .setType :=
    hasType_sub_set_uncond hsig2 hax2
  have hTsa2 : shift 2 0 T.saClass =
      .sigma (setPow T.sorts) (.sub (shift 2 1 T.sig) (shift 2 2 T.ax)) := by
    simp [shift_setPow]
  have hto_n : HasType.{u} Γ₂ (shift 1 0 T.toSA) (shift 2 0 T.saClass) := by
    have h := hasType_weaken_decl hctx2 hto
    change HasType Γ₂ (shift 1 0 T.toSA) (shift 1 0 (shift 1 0 T.saClass)) at h
    rwa [shift_add_zero] at h
  have hto_n' : HasType.{u} Γ₂ (shift 1 1 T.toSA) (shift 2 0 T.saClass) := by
    have h := hasType_weaken_mid_decl (Δ := [.decl σ]) hctx1 hto
    change HasType Γ₂ (shift 1 1 T.toSA) (shift 1 1 (shift 1 0 T.saClass)) at h
    rwa [shift_shift_comm_le 1 1 0 0 T.saClass (Nat.zero_le 0), shift_add_zero] at h
  rw [hTsa2] at hto_n hto_n'
  have hA1 := hasType_fst (Or.inr hPn2) (Or.inl hη2) hto_n
  have hA2 := hasType_fst (Or.inr hPn2) (Or.inl hη2) hto_n'
  have hX1_sub := hasType_snd (Or.inr hPn2) (Or.inl hη2) hto_n
  have hX2_sub := hasType_snd (Or.inr hPn2) (Or.inl hη2) hto_n'
  have hs1 : HasType.{u} Γ₂ (subst0 (.fst (shift 1 0 T.toSA)) (shift 2 1 T.sig)) .setType := by
    simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr hPn2) hA1 hsig2
  have hs2 : HasType.{u} Γ₂ (subst0 (.fst (shift 1 1 T.toSA)) (shift 2 1 T.sig)) .setType := by
    simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr hPn2) hA2 hsig2
  have hX1 := hasType_sub_elim hs1.2.1 (by simpa [subst0_eq_psubst] using hX1_sub)
  have hX2 := hasType_sub_elim hs2.2.1 (by simpa [subst0_eq_psubst] using hX2_sub)
  have hid := hasType_idSAExpr_and_mem hA1 hA2 hsig2 hX1 hX2
  refine ⟨hid.1, fun ρ hρ f ↦ ?_⟩
  rw [idVar10Expr, hid.2.1 ρ hρ f]
  have he1 : evalElem ρ (shift 1 0 T.toSA) = evalElem (Env.cons (ρ 1) ρ.tail.tail) T.toSA := by
    apply congrArg SemVal.toElem
    exact eval_shift_at_eq 1 0 T.toSA (ρ₂ := Env.cons (ρ 1) ρ.tail.tail) fun k ↦ by
      cases k with
      | zero => rfl
      | succ k => simp [Env.tail_at, Nat.add_comm]
  have he2 : evalElem ρ (shift 1 1 T.toSA) = evalElem (Env.cons (ρ 0) ρ.tail.tail) T.toSA := by
    apply congrArg SemVal.toElem
    exact eval_shift_at_eq 1 1 T.toSA (ρ₂ := Env.cons (ρ 0) ρ.tail.tail) fun k ↦ by
      cases k with
      | zero => rfl
      | succ k => simp [Env.tail_at, Nat.add_comm]
  have hf1 : evalElem ρ (.fst (shift 1 0 T.toSA)) =
      fstVal (evalElem (Env.cons (ρ 1) ρ.tail.tail) T.toSA) := by
    rw [evalElem_fst]; exact congrArg fstVal he1
  have hf2 : evalElem ρ (.fst (shift 1 1 T.toSA)) =
      fstVal (evalElem (Env.cons (ρ 0) ρ.tail.tail) T.toSA) := by
    rw [evalElem_fst]; exact congrArg fstVal he2
  have hs1e : evalElem ρ (.snd (shift 1 0 T.toSA)) =
      sndVal (evalElem (Env.cons (ρ 1) ρ.tail.tail) T.toSA) := by
    rw [evalElem_snd]; exact congrArg sndVal he1
  have hs2e : evalElem ρ (.snd (shift 1 1 T.toSA)) =
      sndVal (evalElem (Env.cons (ρ 0) ρ.tail.tail) T.toSA) := by
    rw [evalElem_snd]; exact congrArg sndVal he2
  rw [hf1, hf2, hs1e, hs2e, evalTransport_shift_at_eq 2 1 T.sig _
    (θ₂ := IsoEnv.cons (IsoTree.ofSetPow T.sorts
      (fstVal (evalElem (Env.cons (ρ 1) ρ.tail.tail) T.toSA))
      (fstVal (evalElem (Env.cons (ρ 0) ρ.tail.tail) T.toSA)) f) (IsoEnv.ofEnv ρ.tail.tail))
    (fun k ↦ by
      cases k with
      | zero => rfl
      | succ k => simp [IsoEnv.ofEnv_at, Env.tail_at])]

theorem wfCtx_jCtx {Γ : Ctx} {σ : Expr} (hσ : IsClass.{u} Γ σ) : WfCtx.{u} (jCtx Γ σ) :=
  wfCtx_cons_decl (Or.inl (hasType_idVar10Expr hσ).1)

private theorem sat_jCtx_of_idExpr {Γ : Ctx} {σ N N' f : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hN' : HasType.{u} Γ N' σ)
    (hf : HasType.{u} Γ f (idExpr σ N N')) {ρ : Env.{u}} (hρ : Sat Γ ρ) :
    Sat (jCtx Γ σ)
      (Env.cons (evalElem ρ f) (Env.cons (evalElem ρ N') (Env.cons (evalElem ρ N) ρ))) := by
  have hsat2 : Sat (.decl (shift 1 0 σ) :: .decl σ :: Γ)
      (Env.cons (evalElem ρ N') (Env.cons (evalElem ρ N) ρ)) :=
    sat_cons_decl.mpr ⟨sat_cons_decl.mpr ⟨hρ, hN.2.2.2 ρ hρ⟩, by
      rw [eval_shift_one]; exact hN'.2.2.2 ρ hρ⟩
  refine sat_cons_decl.mpr ⟨hsat2, ?_⟩
  rw [(hasType_idVar10Expr hσ).2 _ hsat2]
  have hfm := (bttMem_eval_idExpr hσ hN hN' hρ (evalElem ρ f)).mp (hf.2.2.2 ρ hρ)
  obtain ⟨_, _, hto, _⟩ := saTransformWF_wf hσ
  have heN := evalElem_subst0_of_wf (Or.inr hσ) hN hto.2.1 hρ
  have heN' := evalElem_subst0_of_wf (Or.inr hσ) hN' hto.2.1 hρ
  have hfN : evalElem ρ (.fst (subst0 N (saTransformWF σ).toSA)) =
      fstVal (evalElem (Env.cons (evalElem ρ N) ρ) (saTransformWF σ).toSA) := by
    rw [evalElem_fst]; exact congrArg fstVal heN
  have hfN' : evalElem ρ (.fst (subst0 N' (saTransformWF σ).toSA)) =
      fstVal (evalElem (Env.cons (evalElem ρ N') ρ) (saTransformWF σ).toSA) := by
    rw [evalElem_fst]; exact congrArg fstVal heN'
  have hsN : evalElem ρ (.snd (subst0 N (saTransformWF σ).toSA)) =
      sndVal (evalElem (Env.cons (evalElem ρ N) ρ) (saTransformWF σ).toSA) := by
    rw [evalElem_snd]; exact congrArg sndVal heN
  have hsN' : evalElem ρ (.snd (subst0 N' (saTransformWF σ).toSA)) =
      sndVal (evalElem (Env.cons (evalElem ρ N') ρ) (saTransformWF σ).toSA) := by
    rw [evalElem_snd]; exact congrArg sndVal heN'
  rw [hfN, hfN', hsN, hsN'] at hfm
  simpa [Env.tail_at] using hfm

private theorem subst0_substAt1_shift20 (f N' N : Expr) :
    subst0 f (psubst (substAt 1 N') (shift 2 0 N)) = N := by
  have h1 : psubst (substAt 1 N') (shift 2 0 N) = shift 1 0 N := by
    rw [shift_eq_psubst 2 0 N, psubst_comp, shift_eq_psubst 1 0 N]
    exact congrArg (fun g ↦ psubst g N) (funext fun j ↦ by
      simp [↓reduceIte, substAt_at, show ¬(j + 2 < 1) by omega, show j + 2 ≠ 1 by omega])
  rw [h1]; exact subst0_shift_one f N

/-- Simultaneous 3-variable substitution well-formedness and evaluation in `jCtx Γ σ`. -/
theorem wfExpr_subst3_and_eval {Γ : Ctx} {σ N N' f e : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hN' : HasType.{u} Γ N' σ)
    (hf : HasType.{u} Γ f (idExpr σ N N')) (he : WfExpr.{u} (jCtx Γ σ) e) :
    WfExpr.{u} Γ (subst3 e N N' f) ∧
    ∀ (ρ : Env.{u}), Sat Γ ρ →
      eval ρ (subst3 e N N' f) =
        eval (Env.cons (evalElem ρ f) (Env.cons (evalElem ρ N') (Env.cons (evalElem ρ N) ρ)))
          e := by
  have hid10 := hasType_idVar10Expr hσ
  have h1 := wfExpr_substAt (Δ := [.decl (idVar10Expr σ), .decl (shift 1 0 σ)]) (Or.inr hσ) hN he
  have hctx_after1 : WfCtx.{u} (substCtx N [.decl (idVar10Expr σ), .decl (shift 1 0 σ)] ++ Γ) :=
    wfCtx_substAt (Δ := [.decl (idVar10Expr σ), .decl (shift 1 0 σ)]) (Or.inr hσ) hN
      (wfCtx_jCtx hσ)
  have hsub_ctx1 : substCtx N [.decl (idVar10Expr σ), .decl (shift 1 0 σ)] ++ Γ =
      .decl (psubst (substAt 1 N) (idVar10Expr σ)) :: .decl σ :: Γ := by
    simp [psubst_substAt_zero, subst0_shift_one]
  rw [hsub_ctx1] at h1 hctx_after1
  have h2 := wfExpr_substAt (Δ := [.decl (psubst (substAt 1 N) (idVar10Expr σ))]) (Or.inr hσ) hN' h1
  have hctx_after2 : WfCtx.{u} (.decl (subst0 N' (psubst (substAt 1 N) (idVar10Expr σ))) :: Γ) := by
    have h := wfCtx_substAt (Δ := [.decl (psubst (substAt 1 N) (idVar10Expr σ))])
      (Or.inr hσ) hN' hctx_after1
    simpa [psubst_substAt_zero] using h
  have hsub_id_wf : WfExpr.{u} Γ (subst0 N' (psubst (substAt 1 N) (idVar10Expr σ))) := by
    have hs := (wf_iff_wfStep (.ctx _)).mp hctx_after2
    rcases hs with h | h <;> exact h.2.1
  have hsub_id_ev : ∀ (ρ : Env.{u}), Sat Γ ρ →
      eval ρ (subst0 N' (psubst (substAt 1 N) (idVar10Expr σ))) =
        eval (Env.cons (evalElem ρ N') (Env.cons (evalElem ρ N) ρ)) (idVar10Expr σ) := fun ρ hρ ↦ by
    have h1_ev := eval_substAt_of_wf (Δ := [.decl (shift 1 0 σ)]) (Or.inr hσ) hN hid10.1.2.1
      (ρ := Env.cons (evalElem ρ N') ρ) (by
        simpa [psubst_substAt_zero, subst0_shift_one] using
          sat_cons_decl.mpr ⟨hρ, hN'.2.2.2 ρ hρ⟩)
    have h1_wf : WfExpr.{u} (.decl σ :: Γ) (psubst (substAt 1 N) (idVar10Expr σ)) := by
      have h := wfExpr_substAt (Δ := [.decl (shift 1 0 σ)]) (Or.inr hσ) hN hid10.1.2.1
      simpa [psubst_substAt_zero, subst0_shift_one] using h
    rw [eval_subst0_of_wf (Or.inr hσ) hN' h1_wf hρ]
    simp only [numVars_cons_decl, numVars_nil] at h1_ev
    rw [h1_ev]
    congr 1; funext k
    match k with
    | 0 => rfl
    | 1 =>
      have ht : (fun j ↦ Env.cons (evalElem ρ N') ρ (1 + j)) = ρ :=
        funext fun j ↦ by rw [Nat.add_comm]; rfl
      simp [Env.insertAt_at, ht]
    | k + 2 => simp [Env.insertAt_at]
  have hf_sub : HasType.{u} Γ f (subst0 N' (psubst (substAt 1 N) (idVar10Expr σ))) := by
    refine ⟨hN.1, hf.2.1, hsub_id_wf, fun ρ hρ ↦ ?_⟩
    rw [hsub_id_ev ρ hρ]
    exact (sat_jCtx_of_idExpr hσ hN hN' hf hρ).2
  have hsub_id_isType : IsType.{u} Γ (subst0 N' (psubst (substAt 1 N) (idVar10Expr σ))) :=
    (wf_iff_wfStep (.ctx _)).mp hctx_after2
  have h3 := wfExpr_subst0 hsub_id_isType hf_sub (by
    simpa [psubst_substAt_zero] using h2)
  have hcomp : subst0 f (psubst (substAt 1 N') (psubst (substAt 2 N) e)) = subst3 e N N' f := by
    simp only [subst0_eq_psubst, subst3, psubst_comp]
    exact congrArg (fun g ↦ psubst g e) (funext fun k ↦ by
      match k with
      | 0 => simp [substAt_at]
      | 1 =>
        simp only [psubst_var_apply, substAt_at, show (1 : ℕ) < 2 by decide, ↓reduceIte,
          lt_irrefl]
        exact subst0_shift_one f N'
      | 2 =>
        have hk2 : substAt 2 N 2 = shift 2 0 N := by simp [substAt_at]
        rw [hk2]
        exact (psubst_comp _ _ (shift 2 0 N)).symm.trans (subst0_substAt1_shift20 f N' N)
      | k + 3 =>
        simp [substAt_at, show ¬(k + 3 < 2) by omega, show k + 3 ≠ 2 by omega, ↓reduceIte])
  rw [hcomp] at h3
  refine ⟨h3, fun ρ hρ ↦ ?_⟩
  rw [← hcomp]
  have h2' : WfExpr.{u} (.decl (subst0 N' (psubst (substAt 1 N) (idVar10Expr σ))) :: Γ)
      (psubst (substAt 1 N') (psubst (substAt 2 N) e)) := by
    simpa [psubst_substAt_zero] using h2
  rw [eval_subst0_of_wf hsub_id_isType hf_sub h2' hρ]
  have hsat_after2 : Sat (.decl (subst0 N' (psubst (substAt 1 N) (idVar10Expr σ))) :: Γ)
      (Env.cons (evalElem ρ f) ρ) := sat_cons_decl.mpr ⟨hρ, hf_sub.2.2.2 ρ hρ⟩
  have hev2 := eval_substAt_of_wf (Δ := [.decl (psubst (substAt 1 N) (idVar10Expr σ))])
    (Or.inr hσ) hN' h1 (ρ := Env.cons (evalElem ρ f) ρ)
    (by simpa [psubst_substAt_zero] using hsat_after2)
  simp only [numVars_cons_decl, numVars_nil] at hev2
  rw [hev2]
  have hsat_after1 : Sat (.decl (psubst (substAt 1 N) (idVar10Expr σ)) :: .decl σ :: Γ)
      (Env.cons (evalElem ρ f) (Env.cons (evalElem ρ N') ρ)) := by
    refine sat_cons_decl.mpr ⟨sat_cons_decl.mpr ⟨hρ, hN'.2.2.2 ρ hρ⟩, ?_⟩
    have hm := hf_sub.2.2.2 ρ hρ
    have h1_wf : WfExpr.{u} (.decl σ :: Γ) (psubst (substAt 1 N) (idVar10Expr σ)) := by
      have h := wfExpr_substAt (Δ := [.decl (shift 1 0 σ)]) (Or.inr hσ) hN hid10.1.2.1
      simpa [psubst_substAt_zero, subst0_shift_one] using h
    rwa [eval_subst0_of_wf (Or.inr hσ) hN' h1_wf hρ] at hm
  have heq_ins1 : Env.insertAt 1 (evalElem (fun j ↦ Env.cons (evalElem ρ f) ρ (1 + j)) N')
      (Env.cons (evalElem ρ f) ρ) = Env.cons (evalElem ρ f) (Env.cons (evalElem ρ N') ρ) := by
    funext k; match k with
    | 0 => rfl
    | 1 =>
      have ht : (fun j ↦ Env.cons (evalElem ρ f) ρ (1 + j)) = ρ := by
        funext j; rw [Nat.add_comm]; rfl
      simp [Env.insertAt_at, ht]
    | k + 2 => simp [Env.insertAt_at]
  rw [heq_ins1]
  have hev1 := eval_substAt_of_wf (Δ := [.decl (idVar10Expr σ), .decl (shift 1 0 σ)])
    (Or.inr hσ) hN he (ρ := Env.cons (evalElem ρ f) (Env.cons (evalElem ρ N') ρ))
    (by rwa [hsub_ctx1])
  simp only [numVars_cons_decl, numVars_nil] at hev1
  rw [hev1]
  congr 1; funext k
  match k with
  | 0 => rfl
  | 1 => rfl
  | 2 =>
    have ht : (fun j ↦ Env.cons (evalElem ρ f) (Env.cons (evalElem ρ N') ρ) (2 + j)) = ρ := by
      funext j; rw [Nat.add_comm]; rfl
    simp [Env.insertAt_at, ht]
  | k + 3 => simp [Env.insertAt_at]

theorem hasType_subst3_set {Γ : Ctx} {σ N N' f τ : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hN' : HasType.{u} Γ N' σ)
    (hf : HasType.{u} Γ f (idExpr σ N N')) (hτ : HasType.{u} (jCtx Γ σ) τ .setType) :
    HasType.{u} Γ (subst3 τ N N' f) .setType := by
  have hwf := (wfExpr_subst3_and_eval hσ hN hN' hf hτ.2.1).1
  refine ⟨hN.1, hwf, wfExpr_setType hN.1, fun ρ hρ ↦ ?_⟩
  rw [evalElem_eq_toElem, (wfExpr_subst3_and_eval hσ hN hN' hf hτ.2.1).2 ρ hρ]
  simpa [evalElem_eq_toElem, eval_setType] using hτ.2.2.2 _ (sat_jCtx_of_idExpr hσ hN hN' hf hρ)

theorem isType_subst3 {Γ : Ctx} {σ N N' f τ : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hN' : HasType.{u} Γ N' σ)
    (hf : HasType.{u} Γ f (idExpr σ N N')) (hτ : IsType.{u} (jCtx Γ σ) τ) :
    IsType.{u} Γ (subst3 τ N N' f) := by
  rcases hτ with hs | hcl
  · exact Or.inl (hasType_subst3_set hσ hN hN' hf hs)
  · exact Or.inr ⟨hN.1, (wfExpr_subst3_and_eval hσ hN hN' hf hcl.2.1).1,
      isClassShape_psubst_of_true _ hcl.2.2⟩

/-- General 3-variable simultaneous substitution into `jCtx Γ σ` from any well-formed context
extension `Δ ++ Γ`, without needing `saTransformWF_shift`. -/
theorem wfExpr_psubst_jCtx {Δ Γ : Ctx} {σ a b c e : Expr}
    (hctx : WfCtx.{u} (Δ ++ Γ)) (hσ : IsClass.{u} Γ σ)
    (ha : HasType.{u} (Δ ++ Γ) a (shift (numVars Δ) 0 σ))
    (hb : HasType.{u} (Δ ++ Γ) b (shift (numVars Δ) 0 σ))
    (hc_wf : WfExpr.{u} (Δ ++ Γ) c)
    (hc_mem : ∀ ρ : Env.{u}, Sat (Δ ++ Γ) ρ →
      bttMem (evalElem ρ c) (eval (Env.cons (evalElem ρ b) (Env.cons (evalElem ρ a)
        (fun j ↦ ρ (numVars Δ + j)))) (idVar10Expr σ)))
    (he : WfExpr.{u} (jCtx Γ σ) e) :
    let sub : ℕ → Expr := fun | 0 => c | 1 => b | 2 => a | k + 3 => .var (numVars Δ + k)
    WfExpr.{u} (Δ ++ Γ) (psubst sub e) ∧
    ∀ ρ : Env.{u}, Sat (Δ ++ Γ) ρ →
      eval ρ (psubst sub e) =
        eval (Env.cons (evalElem ρ c) (Env.cons (evalElem ρ b) (Env.cons (evalElem ρ a)
          (fun j ↦ ρ (numVars Δ + j))))) e := by
  set d := numVars Δ
  have hσd : IsClass.{u} (Δ ++ Γ) (shift d 0 σ) := isClass_weaken_append hctx hσ
  have he_mid0 := wfExpr_weaken_mid_append (Δ₀ := Δ)
    (Δ := [.decl (idVar10Expr σ), .decl (shift 1 0 σ), .decl σ]) hctx he
  have hid10_mid0 := hasType_weaken_mid_append (Δ₀ := Δ)
    (Δ := [.decl (shift 1 0 σ), .decl σ]) hctx (hasType_idVar10Expr hσ).1
  have hsh_comm : shift d 1 (shift 1 0 σ) = shift 1 0 (shift d 0 σ) :=
    shift_shift_comm_le d 1 0 0 σ (Nat.zero_le 0)
  have he_mid : WfExpr.{u}
      (.decl (shift d 2 (idVar10Expr σ)) :: .decl (shift 1 0 (shift d 0 σ)) ::
        .decl (shift d 0 σ) :: (Δ ++ Γ)) (shift d 3 e) := by
    simpa [d, hsh_comm] using he_mid0
  have hid10_mid : HasType.{u}
      (.decl (shift 1 0 (shift d 0 σ)) :: .decl (shift d 0 σ) :: (Δ ++ Γ))
      (shift d 2 (idVar10Expr σ)) .setType := by
    simpa [d, hsh_comm] using hid10_mid0
  have hctx_mid : WfCtx.{u} (.decl (shift d 2 (idVar10Expr σ)) :: .decl (shift 1 0 (shift d 0 σ)) ::
      .decl (shift d 0 σ) :: (Δ ++ Γ)) :=
    wfCtx_cons_decl (Or.inl hid10_mid)
  have h1 := wfExpr_substAt (Δ := [.decl (shift d 2 (idVar10Expr σ)),
    .decl (shift 1 0 (shift d 0 σ))]) (Or.inr hσd) ha he_mid
  have hctx1 : WfCtx.{u} (substCtx a [.decl (shift d 2 (idVar10Expr σ)),
      .decl (shift 1 0 (shift d 0 σ))] ++ (Δ ++ Γ)) :=
    wfCtx_substAt (Δ := [.decl (shift d 2 (idVar10Expr σ)), .decl (shift 1 0 (shift d 0 σ))])
      (Or.inr hσd) ha hctx_mid
  have hsub_ctx1 : substCtx a [.decl (shift d 2 (idVar10Expr σ)),
      .decl (shift 1 0 (shift d 0 σ))] ++ (Δ ++ Γ) =
      .decl (psubst (substAt 1 a) (shift d 2 (idVar10Expr σ))) :: .decl (shift d 0 σ) ::
        (Δ ++ Γ) := by
    simp [psubst_substAt_zero, subst0_shift_one]
  rw [hsub_ctx1] at h1 hctx1
  have h2 := wfExpr_substAt (Δ := [.decl (psubst (substAt 1 a) (shift d 2 (idVar10Expr σ)))])
    (Or.inr hσd) hb h1
  have hctx2 : WfCtx.{u} (.decl (subst0 b (psubst (substAt 1 a) (shift d 2 (idVar10Expr σ)))) ::
      (Δ ++ Γ)) := by
    have h := wfCtx_substAt (Δ := [.decl (psubst (substAt 1 a) (shift d 2 (idVar10Expr σ)))])
      (Or.inr hσd) hb hctx1
    simpa [psubst_substAt_zero] using h
  have hsub_id_isType : IsType.{u} (Δ ++ Γ)
      (subst0 b (psubst (substAt 1 a) (shift d 2 (idVar10Expr σ)))) :=
    (wf_iff_wfStep (.ctx _)).mp hctx2
  have h1_id_wf : WfExpr.{u} (.decl (shift d 0 σ) :: (Δ ++ Γ))
      (psubst (substAt 1 a) (shift d 2 (idVar10Expr σ))) := by
    have h := wfExpr_substAt (Δ := [.decl (shift 1 0 (shift d 0 σ))]) (Or.inr hσd) ha hid10_mid.2.1
    simpa [psubst_substAt_zero, subst0_shift_one] using h
  have hsub_id_ev : ∀ ρ : Env.{u}, Sat (Δ ++ Γ) ρ →
      eval ρ (subst0 b (psubst (substAt 1 a) (shift d 2 (idVar10Expr σ)))) =
        eval (Env.cons (evalElem ρ b) (Env.cons (evalElem ρ a) (fun j ↦ ρ (d + j))))
          (idVar10Expr σ) := fun ρ hρ ↦ by
    rw [eval_subst0_of_wf (Or.inr hσd) hb h1_id_wf hρ]
    have h1_ev := eval_substAt_of_wf (Δ := [.decl (shift 1 0 (shift d 0 σ))])
      (Or.inr hσd) ha hid10_mid.2.1 (ρ := Env.cons (evalElem ρ b) ρ) (by
        simpa [psubst_substAt_zero, subst0_shift_one] using
          sat_cons_decl.mpr ⟨hρ, hb.2.2.2 ρ hρ⟩)
    simp only [numVars_cons_decl, numVars_nil] at h1_ev
    rw [h1_ev]
    exact eval_shift_at_eq d 2 (idVar10Expr σ)
      (ρ₂ := Env.cons (evalElem ρ b) (Env.cons (evalElem ρ a) (fun j ↦ ρ (d + j))))
      fun k ↦ by
        match k with
        | 0 => rfl
        | 1 =>
          have ht : (fun j ↦ Env.cons (evalElem ρ b) ρ (1 + j)) = ρ :=
            funext fun j ↦ by rw [Nat.add_comm]; rfl
          simp [Env.insertAt_at, ht]
        | k + 2 =>
          simp only [show 2 ≤
            k + 2 by omega, ↓reduceIte, Env.insertAt_at, show ¬(k + 2 + d < 1) by omega, show k +
              2 + d ≠ 1 by omega]
          have : k + 2 + d - 1 = (d + k) + 1 := by omega
          rw [this, Env.cons_succ]; rfl
  have hc_ty : HasType.{u} (Δ ++ Γ) c
      (subst0 b (psubst (substAt 1 a) (shift d 2 (idVar10Expr σ)))) :=
    ⟨hctx, hc_wf, by rcases hsub_id_isType with h | h <;> exact h.2.1,
      fun ρ hρ ↦ (hsub_id_ev ρ hρ).symm ▸ hc_mem ρ hρ⟩
  have h3 := wfExpr_subst0 hsub_id_isType hc_ty
    (by simpa [psubst_substAt_zero] using h2)
  have hcomp : subst0 c (psubst (substAt 1 b) (psubst (substAt 2 a) (shift d 3 e))) =
      psubst (fun | 0 => c | 1 => b | 2 => a | k + 3 => .var (d + k)) e := by
    simp only [subst0_eq_psubst, shift_eq_psubst, psubst_comp]
    exact congrArg (fun g ↦ psubst g e) (funext fun k ↦ by
      match k with
      | 0 => simp [substAt_at]
      | 1 =>
        simp only [psubst_var_apply, show ¬(3 ≤ 1) by decide, ↓reduceIte, substAt_at,
          show (1 : ℕ) < 2 by decide, lt_irrefl]
        exact subst0_shift_one c b
      | 2 =>
        simp only [psubst_var_apply, show ¬(3 ≤ 2) by decide, ↓reduceIte]
        have hk2 : substAt 2 a 2 = shift 2 0 a := by simp [substAt_at]
        rw [hk2]
        exact (psubst_comp _ _ (shift 2 0 a)).symm.trans (subst0_substAt1_shift20 c b a)
      | k + 3 =>
        have h1 : 3 ≤ k + 3 := by omega
        have h2 : ¬(k + 3 + d < 2) := by omega
        have h3 : k + 3 + d ≠ 2 := by omega
        have h4 : ¬(k + 3 + d - 1 < 1) := by omega
        have h5 : k + 3 + d - 1 ≠ 1 := by omega
        have h6 : k + 3 + d - 1 - 1 = d + k + 1 := by omega
        simp only [psubst_var_apply, h1, h2, h3, h4, h5, h6, ↓reduceIte, substAt_at])
  rw [hcomp] at h3
  refine ⟨h3, fun ρ hρ ↦ ?_⟩
  rw [← hcomp]
  have h2' : WfExpr.{u} (.decl (subst0 b (psubst (substAt 1 a) (shift d 2 (idVar10Expr σ)))) ::
      (Δ ++ Γ)) (psubst (substAt 1 b) (psubst (substAt 2 a) (shift d 3 e))) := by
    simpa [psubst_substAt_zero] using h2
  rw [eval_subst0_of_wf hsub_id_isType hc_ty h2' hρ]
  have hsat2 : Sat (.decl (subst0 b (psubst (substAt 1 a) (shift d 2 (idVar10Expr σ)))) ::
      (Δ ++ Γ)) (Env.cons (evalElem ρ c) ρ) := sat_cons_decl.mpr ⟨hρ, hc_ty.2.2.2 ρ hρ⟩
  have hev2 := eval_substAt_of_wf (Δ := [.decl (psubst (substAt 1 a) (shift d 2 (idVar10Expr σ)))])
    (Or.inr hσd) hb h1 (ρ := Env.cons (evalElem ρ c) ρ)
    (by simpa [psubst_substAt_zero] using hsat2)
  simp only [numVars_cons_decl, numVars_nil] at hev2; rw [hev2]
  have heq_ins1 : Env.insertAt 1 (evalElem (fun j ↦ Env.cons (evalElem ρ c) ρ (1 + j)) b)
      (Env.cons (evalElem ρ c) ρ) = Env.cons (evalElem ρ c) (Env.cons (evalElem ρ b) ρ) := by
    funext k; match k with
    | 0 => rfl
    | 1 =>
      have ht : (fun j ↦ Env.cons (evalElem ρ c) ρ (1 + j)) = ρ := by
        funext j; rw [Nat.add_comm]; rfl
      simp [Env.insertAt_at, ht]
    | k + 2 => simp [Env.insertAt_at]
  rw [heq_ins1]
  have hsat1 : Sat (.decl (psubst (substAt 1 a) (shift d 2 (idVar10Expr σ))) ::
      .decl (shift d 0 σ) :: (Δ ++ Γ))
      (Env.cons (evalElem ρ c) (Env.cons (evalElem ρ b) ρ)) := by
    refine sat_cons_decl.mpr ⟨sat_cons_decl.mpr ⟨hρ, hb.2.2.2 ρ hρ⟩, ?_⟩
    have hm := hc_ty.2.2.2 ρ hρ
    rwa [eval_subst0_of_wf (Or.inr hσd) hb h1_id_wf hρ] at hm
  have hev1 := eval_substAt_of_wf (Δ := [.decl (shift d 2 (idVar10Expr σ)),
      .decl (shift 1 0 (shift d 0 σ))]) (Or.inr hσd) ha he_mid
    (ρ := Env.cons (evalElem ρ c) (Env.cons (evalElem ρ b) ρ)) (by rwa [hsub_ctx1])
  simp only [numVars_cons_decl, numVars_nil] at hev1; rw [hev1]
  exact eval_shift_at_eq d 3 e
    (ρ₂ := Env.cons (evalElem ρ c) (Env.cons (evalElem ρ b) (Env.cons (evalElem ρ a)
      (fun j ↦ ρ (d + j)))))
    fun k ↦ by
      match k with
      | 0 => rfl
      | 1 => rfl
      | 2 =>
        have ht : (fun j ↦ Env.cons (evalElem ρ c) (Env.cons (evalElem ρ b) ρ) (2 + j)) = ρ := by
          funext j; rw [Nat.add_comm]; rfl
        simp [Env.insertAt_at, ht]
      | k + 3 =>
        simp only [show 3 ≤
          k + 3 by omega, ↓reduceIte, Env.insertAt_at, show ¬(k + 3 + d < 2) by omega, show k + 3 +
            d ≠ 2 by omega]
        have : k + 3 + d - 1 = (d + k) + 2 := by omega
        rw [this]; rfl

end JContextAndHelpers

section TransportReflIdentity

private theorem evalTransport_idSetPowExpr_refl_zero {Γ : Ctx} {A : Expr}
    (hA : HasType.{u} Γ A (setPow 0)) {d k : ℕ} {θ θ_id : IsoEnv.{u}} {ρ : Env.{u}}
    (hρ : Sat Γ ρ) (hθ_id : CtxIso Γ θ_id) (he1 : θ_id.env₁ = ρ) (he2 : θ_id.env₂ = ρ)
    (hid : ∀ j, IsIdTree (θ_id j)) (htail : ∀ j, θ (d + j) = θ_id j)
    {e : Expr} {p : List Bool} {A' f : ZFSet.{u}}
    (hA' : bttMem A' (eval ρ (setPow 0)))
    (hf : f ∈ idSetPowSem 0 (evalElem ρ A) A')
    (hph : ∀ q, projHead (applyProjPath q e) = applyProjPath (p ++ q) (.var k))
    (hiso : isoProj θ (applyProjPath p (.var k)) = IsoTree.ofSetPow 0 (evalElem ρ A) A' f) :
    evalTransport θ (idSetPowExpr 0 (shift d 0 A) e) (evalElem ρ (reflSetPowExpr 0 A)) = f := by
  have hAe := eval_eq_valSet_of_bttMem_semSett
    (by simpa [eval_setType] using hA.2.2.2 ρ hρ)
  obtain ⟨SA', rfl⟩ : ∃ SA', A' = valSet SA' := by
    simpa [eval_setType, bttMem_semSett] using hA'
  set SA := unSetVal (evalElem ρ A)
  have hSA : evalElem ρ A = valSet SA := by
    dsimp only [SA]; rw [evalElem_eq_toElem, hAe, SemVal.toElem_elem, unSetVal_valSet]
  rw [hSA] at hf hiso
  simp only [idSetPowSem_zero, unSetVal_valSet] at hf
  rw [idSetPowExpr_zero, reflSetPowExpr_zero, evalTransport_bijExpr, evalElem_idBijExpr hAe]
  rw [evalTransport_pi θ rfl]
  have hshA1 : evalElem θ.env₁ (shift d 0 A) = valSet SA := by
    have h := eval_shift_add_eq d θ.env₁ ρ A (fun j ↦ by
      simp only [IsoEnv.env₁_at, htail j]; exact congrFun he1 j)
    rw [evalElem_eq_toElem, h, ← evalElem_eq_toElem, hSA]
  have hshA2 : evalElem θ.env₂ (shift d 0 A) = valSet SA := by
    have h := eval_shift_add_eq d θ.env₂ ρ A (fun j ↦ by
      simp only [IsoEnv.env₂_at, htail j]; exact congrFun he2 j)
    rw [evalElem_eq_toElem, h, ← evalElem_eq_toElem, hSA]
  have hdom1 : unSetVal (evalElem θ.env₁ (shift d 0 A)) = SA := by rw [hshA1, unSetVal_valSet]
  have hdom2 : unSetVal (evalElem θ.env₂ (shift d 0 A)) = SA := by rw [hshA2, unSetVal_valSet]
  rw [hdom1, hdom2]
  have htr_id : ∀ x ∈ SA, evalTransport θ (shift d 0 A) x = x := fun x hx ↦ by
    have hx1 : bttMem x (eval θ_id.env₁ A) := by rw [he1, hAe, bttMem_valSet]; exact hx
    rw [evalTransport_shift_at_eq d 0 A x (θ₂ := θ_id) (fun j ↦ by
      simp only [Nat.zero_le, ↓reduceIte, Nat.add_comm]; exact htail j)]
    exact (hasType_setType_goodSet hA).idEq θ_id hθ_id hid x hx1
  have hinv_id : ∀ z' ∈ SA, invOnSet SA (evalTransport θ (shift d 0 A)) z' = z' := fun z' hz' ↦ by
    have h1 : evalTransport θ (shift d 0 A) z' = z' := htr_id z' hz'
    conv_lhs => rw [← h1]
    exact invOnSet_apply (F := evalTransport θ (shift d 0 A)) hz' fun x hx y hy hxy ↦ by
      rwa [htr_id x hx, htr_id y hy] at hxy
  have hph1 : projHead (shift 1 0 e) = applyProjPath p (.var (k + 1)) := by
    have h0 := hph []
    change projHead e = applyProjPath (p ++ []) (.var k) at h0
    rw [List.append_nil] at h0
    rw [projHead_shift_one, h0, shift_applyProjPath]; simp
  have hne := applyProjPath_var_ne_forms p (k + 1)
  have hnot : applyProjPath p (.var (k + 1)) ≠ .boolType ∧
      applyProjPath p (.var (k + 1)) ≠ .setType ∧
      (∀ v w, applyProjPath p (.var (k + 1)) ≠ .sigma v w) ∧
      (∀ v w, applyProjPath p (.var (k + 1)) ≠ .pi v w) :=
    ⟨hne.1, hne.2.1, hne.2.2.2.1, hne.2.2.2.2⟩
  refine ext_semPiSet (mkFunVal_mem_semPiSet.mpr fun z' hz' ↦ ?_) (mem_semBijSet.mp hf).1
    fun z' hz' ↦ ?_
  · dsimp only
    rw [hinv_id z' hz', appVal_idBij hz']
    have hiso1 : isoProj (IsoEnv.cons (.fixed z' z') θ) (applyProjPath p (.var (k + 1))) =
        .sort SA SA' f := by
      rw [isoProj_applyProjPath, isoProj_var, IsoEnv.cons_succ]
      rw [isoProj_applyProjPath, isoProj_var] at hiso
      simpa [unSetVal_valSet] using hiso
    rw [evalTransport_sort _ hph1 hnot hiso1]
    exact appVal_mem_of_mem_semPiSet (mem_semBijSet.mp hf).1 hz'
  · rw [appVal_mkFunVal hz']
    dsimp only
    rw [hinv_id z' hz', appVal_idBij hz']
    have hiso1 : isoProj (IsoEnv.cons (.fixed z' z') θ) (applyProjPath p (.var (k + 1))) =
        .sort SA SA' f := by
      rw [isoProj_applyProjPath, isoProj_var, IsoEnv.cons_succ]
      rw [isoProj_applyProjPath, isoProj_var] at hiso
      simpa [unSetVal_valSet] using hiso
    exact evalTransport_sort _ hph1 hnot hiso1 z'

/-- **Core Transport Identity (`main.tex:1028`)**:
Under any `IsoEnv` `θ` whose tail `j ↦ θ (d + j)` is an `idIso` `θ_id` for `ρ` and whose
projection expression `e` reduces via `projHead` to `.var k` with `isoProj θ e = ofSetPow n A A' f`,
transporting `Refl(Set^n, A)` along `idSetPowExpr n (shift d 0 A) e` returns `f` identically. -/
theorem evalTransport_idSetPowExpr_refl : ∀ (n : ℕ) {Γ : Ctx} {A : Expr},
    HasType.{u} Γ A (setPow n) → ∀ {d k : ℕ} {θ θ_id : IsoEnv.{u}} {ρ : Env.{u}},
    Sat Γ ρ → CtxIso Γ θ_id → θ_id.env₁ = ρ → θ_id.env₂ = ρ →
    (∀ j, IsIdTree (θ_id j)) → (∀ j, θ (d + j) = θ_id j) →
    ∀ {e : Expr} {p : List Bool} {A' f : ZFSet.{u}},
    bttMem A' (eval ρ (setPow n)) →
    f ∈ idSetPowSem n (evalElem ρ A) A' →
    (∀ q, projHead (applyProjPath q e) = applyProjPath (p ++ q) (.var k)) →
    isoProj θ (applyProjPath p (.var k)) = IsoTree.ofSetPow n (evalElem ρ A) A' f →
    evalTransport θ (idSetPowExpr n (shift d 0 A) e) (evalElem ρ (reflSetPowExpr n A)) = f := by
  intro n
  induction n with
  | zero => exact evalTransport_idSetPowExpr_refl_zero
  | succ n ih =>
    intro Γ A hA d k θ θ_id ρ hρ hθ_id he1 he2 hid htail e p A' f hA' hf hph hiso
    have hS := isClass_setType hA.1
    have hPns : IsClass.{u} (.decl .setType :: Γ) (shift 1 0 (setPow n)) :=
      isClass_weaken_decl (wfCtx_cons_decl (Or.inr hS)) (isClass_setPow hA.1 n)
    have hA_fst : HasType.{u} Γ (.fst A) .setType := hasType_fst (Or.inr hS) (Or.inr hPns) hA
    have hA_snd : HasType.{u} Γ (.snd A) (setPow n) := by
      have hs := hasType_snd (Or.inr hS) (Or.inr hPns) hA
      rw [subst0_shift_one] at hs
      exact hs
    obtain ⟨SA, b, hAb, hb⟩ := (bttMem_eval_setPow (n + 1) ρ (evalElem ρ A)).mp (hA.2.2.2 ρ hρ)
    obtain ⟨SA', b', hA'b', hb'⟩ := (bttMem_eval_setPow (n + 1) ρ A').mp hA'
    rw [hAb, hA'b'] at hf hiso
    simp only [idSetPowSem_succ, fstVal_valPair, sndVal_valPair, unSetVal_valSet,
      mem_semSigmaSet] at hf
    obtain ⟨f1, hf1, f2, hf2, rfl⟩ := hf
    have hfstA : evalElem ρ (.fst A) = valSet SA := by
      rw [evalElem_fst]
      exact (congrArg fstVal hAb).trans (fstVal_valPair _ _)
    have hsndA : evalElem ρ (.snd A) = b := by
      rw [evalElem_snd]
      exact (congrArg sndVal hAb).trans (sndVal_valPair _ _)
    have htr1 : evalTransport θ (idSetPowExpr 0 (shift d 0 (.fst A)) (.fst e))
        (evalElem ρ (reflSetPowExpr 0 (.fst A))) = f1 := by
      refine evalTransport_idSetPowExpr_refl_zero hA_fst hρ hθ_id he1 he2 hid htail
        (p := p ++ [false]) (A' := valSet SA') (f := f1)
        (by rw [setPow_zero, eval_setType, bttMem_semSett]; exact ⟨SA', rfl⟩)
        (by simpa [hfstA, unSetVal_valSet] using hf1)
        (fun q ↦ by
          have := hph (false :: q)
          simpa [List.append_assoc] using this) ?_
      rw [applyProjPath_append]
      simp [hiso, hfstA, fstVal_valPair, unSetVal_valSet]
    have htr2 : evalTransport θ (idSetPowExpr n (shift d 0 (.snd A)) (.snd e))
        (evalElem ρ (reflSetPowExpr n (.snd A))) = f2 := by
      refine ih hA_snd hρ hθ_id he1 he2 hid htail (p := p ++ [true]) (A' := b') (f := f2)
        hb' (by rwa [hsndA])
        (fun q ↦ by
          have := hph (true :: q)
          simpa [List.append_assoc] using this) ?_
      rw [applyProjPath_append]
      simp [hiso, hsndA, sndVal_valPair]
    simp only [idSetPowExpr_succ, reflSetPowExpr_succ]
    rw [evalTransport_sigma θ rfl]
    have hpair_ev : evalElem ρ (.pair (idBijExpr (.fst A)) (reflSetPowExpr n (.snd A))) =
        valPair (evalElem ρ (idBijExpr (.fst A))) (evalElem ρ (reflSetPowExpr n (.snd A))) := by
      simp
    rw [hpair_ev, fstVal_valPair, sndVal_valPair]
    have h1eq : evalTransport θ (bijExpr (.fst (shift d 0 A)) (.fst e))
        (evalElem ρ (idBijExpr (.fst A))) = f1 := by
      simpa using htr1
    rw [h1eq, evalTransport_shift_at_eq 1 0 (idSetPowExpr n (.snd (shift d 0 A)) (.snd e)) _
      (θ₂ := θ) (fun _ ↦ rfl)]
    have h2eq : evalTransport θ (idSetPowExpr n (.snd (shift d 0 A)) (.snd e))
        (evalElem ρ (reflSetPowExpr n (.snd A))) = f2 := by
      simpa using htr2
    rw [h2eq]

end TransportReflIdentity

end

end Papers.arxiv_2104_08958
