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

public import Papers.arxiv_2104_08958.MLTTModelBase

/-!
# Section 4.3 (Syntactic `J` and `J'`): Set-Valued Families in BTT

Formalizes the syntactic BTT expressions `jPrimeExpr` (`main.tex:1007-1017`) and `jOpExpr`
(`main.tex:1001`) for set-valued type families `τ : Set` over a class `σ`, together with
`subst_jEta_refl_eq` (`main.tex:1028`), soundness (`soundness_jPrime_set`, `soundness_jOp_set`,
`main.tex:981-998`), and MLTT β-reduction (`jOpExpr_refl_eq`).

## Main definitions

- `jEtaExpr`, `jGammaExpr`, `jPrimeExpr`, `jOpExpr`: syntactic `J'` and `J` for set families.

## Main results

- `hasType_jEtaExpr_and_transport`, `subst_jEta_refl_eq`: `Subst(f, η)(⟨X, Refl(σ, N)⟩) = ⟨X', f⟩`.
- `isType_jGammaExpr_and_eval`: well-formedness and evaluation of the transported family `γ`.
- `soundness_jPrime_set`, `soundness_jOp_set`, `jOpExpr_refl_eq`: soundness and β-rule for set
  families (`main.tex:981-1017`).

## References

- David McAllester, *Dependent Type Theory as Related to the Bourbaki Notions of Structure and
  Isomorphism*, `arXiv:2104.08958`, Section 4.3.
-/

namespace Papers.arxiv_2104_08958

public section

universe u

section SyntacticJPrimeAndJ

/-- Auxiliary set family `η[α] := Σ_{x : S_{x:s[α]} Φ[α, x]} Id(σ, ⟨A, X⟩, ⟨α, x⟩)` in context
`Γ; α : Set^n` (`main.tex:1015`). -/
@[expose] def jEtaExpr (σ N : Expr) : Expr :=
  let T := saTransformWF σ
  let η₀ := Expr.sub T.sig T.ax
  .sigma η₀ (idSAExpr T.sorts (shift 2 1 T.sig) (shift 2 0 (subst0 N T.toSA))
    (.pair (.var 1) (.var 0)))

/-- Auxiliary type family `γ[α, ⟨x, g⟩] := τ[N, SA_σ⁻¹(⟨α, x⟩), g]` in context
`Γ; α : Set^n; p : η[α]` (`main.tex:1016`). -/
@[expose] def jGammaExpr (σ N τ : Expr) : Expr :=
  let T := saTransformWF σ
  let xσ := psubst (fun | 0 => .pair (.var 1) (.fst (.var 0)) | k + 1 => .var (k + 2)) T.fromSA
  psubst (fun | 0 => .snd (.var 0) | 1 => xσ | 2 => shift 2 0 N | k + 3 => .var (k + 2)) τ

/-- **Syntactic `J'` operator for set families (`main.tex:1007-1017`)**:
`J'(σ, N, N', f, τ) := Trans(Set^n, A, A', f, η, ⟨X, Refl(σ, N)⟩, γ)`. -/
@[expose] def jPrimeExpr (σ N N' f τ : Expr) : Expr :=
  let T := saTransformWF σ
  let A := Expr.fst (subst0 N T.toSA)
  let X := Expr.snd (subst0 N T.toSA)
  let A' := Expr.fst (subst0 N' T.toSA)
  transExpr T.sorts A A' f (jEtaExpr σ N) (.pair X (reflIsoExpr σ N)) (jGammaExpr σ N τ)

/-- **Syntactic `J` operator for set families (`main.tex:1001`)**:
`J(σ, N, N', f, τ, δ) := J'(σ, N, N', f, τ)(δ[N])`. -/
@[expose] def jOpExpr (σ N N' f τ δ : Expr) : Expr :=
  .app (jPrimeExpr σ N N' f τ) (subst0 N δ)

/-- Parallel-substitution characterization of `jGammaExpr`. -/
theorem jGammaExpr_eq_psubst (σ N τ : Expr) :
    jGammaExpr σ N τ =
      let T := saTransformWF σ
      let xσ := psubst (fun | 0 => .pair (.var 1) (.fst (.var 0)) | k + 1 => .var (k + 2)) T.fromSA
      psubst (fun | 0 => .snd (.var 0) | 1 => xσ | 2 => shift 2 0 N | k + 3 => .var (k + 2)) τ :=
  rfl

/-- Characterization of `jOpExpr` as application of `jPrimeExpr`. -/
theorem jOpExpr_eq (σ N N' f τ δ : Expr) :
    jOpExpr σ N N' f τ δ = .app (jPrimeExpr σ N N' f τ) (subst0 N δ) := rfl

theorem hasType_sa_comps {Γ : Ctx} {σ N : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) :
    let T := saTransformWF σ
    HasType.{u} Γ (subst0 N T.toSA) T.saClass ∧
    HasType.{u} Γ (.fst (subst0 N T.toSA)) (setPow T.sorts) ∧
    HasType.{u} Γ (.snd (subst0 N T.toSA)) (subst0 (.fst (subst0 N T.toSA)) (.sub T.sig T.ax)) ∧
    HasType.{u} Γ (.snd (subst0 N T.toSA)) (subst0 (.fst (subst0 N T.toSA)) T.sig) := by
  obtain ⟨hsig, hax, hto, _⟩ := saTransformWF_wf hσ
  set T := saTransformWF σ
  have hPn := isClass_setPow hσ.1 T.sorts
  have hη := hasType_sub_set_uncond hsig hax
  have hNsa : HasType.{u} Γ (subst0 N T.toSA) T.saClass := by
    simpa only [subst0_shift_one] using hasType_subst0 (Or.inr hσ) hN hto
  have hfst := hasType_fst (Or.inr hPn) (Or.inl hη) hNsa
  have hsnd_sub := hasType_snd (Or.inr hPn) (Or.inl hη) hNsa
  have hsN : HasType.{u} Γ (subst0 (.fst (subst0 N T.toSA)) T.sig) .setType := by
    simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr hPn) hfst hsig
  exact ⟨hNsa, hfst, hsnd_sub,
    hasType_sub_elim hsN.2.1 (by simpa [subst0_eq_psubst] using hsnd_sub)⟩

/-- Typing and transport of `jEtaExpr σ N` (`main.tex:1015, 1028`):
`jEtaExpr σ N` is a well-formed set in `Γ; α:Set^n`, `⟨X, Refl(σ, N)⟩ : η[A]`,
`⟨X', f⟩ : η[A']`, and transporting `⟨X, Refl(σ, N)⟩` along `f` yields `⟨X', f⟩`. -/
theorem hasType_jEtaExpr_and_transport {Γ : Ctx} {σ N N' f : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hN' : HasType.{u} Γ N' σ)
    (hf : HasType.{u} Γ f (idExpr σ N N')) :
    let T := saTransformWF σ
    let A := Expr.fst (subst0 N T.toSA)
    let X := Expr.snd (subst0 N T.toSA)
    let A' := Expr.fst (subst0 N' T.toSA)
    let X' := Expr.snd (subst0 N' T.toSA)
    HasType.{u} (.decl (setPow T.sorts) :: Γ) (jEtaExpr σ N) .setType ∧
    HasType.{u} Γ (.pair X (reflIsoExpr σ N)) (subst0 A (jEtaExpr σ N)) ∧
    HasType.{u} Γ (.pair X' f) (subst0 A' (jEtaExpr σ N)) ∧
    ∀ (ρ : Env.{u}), Sat Γ ρ → ∀ (θ_id : IsoEnv.{u}),
      CtxIso Γ θ_id → θ_id.env₁ = ρ → θ_id.env₂ = ρ → (∀ k, IsIdTree (θ_id k)) →
      evalElem ρ (.pair X' f) =
        evalTransport
          (IsoEnv.cons (IsoTree.ofSetPow T.sorts (evalElem ρ A) (evalElem ρ A') (evalElem ρ f))
            θ_id)
          (jEtaExpr σ N) (evalElem ρ (.pair X (reflIsoExpr σ N))) := by
  obtain ⟨hsig, hax, _, _⟩ := saTransformWF_wf hσ
  set T := saTransformWF σ
  set A := Expr.fst (subst0 N T.toSA)
  set X := Expr.snd (subst0 N T.toSA)
  set A' := Expr.fst (subst0 N' T.toSA)
  set X' := Expr.snd (subst0 N' T.toSA)
  set η₀ := Expr.sub T.sig T.ax
  have hPn := isClass_setPow hσ.1 T.sorts
  have hη₀ : HasType.{u} (.decl (setPow T.sorts) :: Γ) η₀ .setType :=
    hasType_sub_set_uncond hsig hax
  obtain ⟨hNsa, hA, hX_sub, hX⟩ := hasType_sa_comps hσ hN
  obtain ⟨hN'sa, hA', hX'_sub, hX'⟩ := hasType_sa_comps hσ hN'
  let Δ₂ : Ctx := [.decl η₀, .decl (setPow T.sorts)]
  have hctx₂ : WfCtx.{u} (Δ₂ ++ Γ) := wfCtx_cons_decl (Or.inl hη₀)
  have hPn2 := isClass_setPow hctx₂ T.sorts
  have hsig2 : HasType.{u} (.decl (setPow T.sorts) :: Δ₂ ++ Γ) (shift 2 1 T.sig) .setType := by
    have h := hasType_weaken_mid_append (Δ₀ := Δ₂) (Δ := [.decl (setPow T.sorts)]) hctx₂ hsig
    simpa [Δ₂, shift_setPow] using h
  have hA2 : HasType.{u} (Δ₂ ++ Γ) (.fst (shift 2 0 (subst0 N T.toSA))) (setPow T.sorts) := by
    simpa [Δ₂, shift_setPow] using hasType_weaken_append hctx₂ hA
  have hX2 : HasType.{u} (Δ₂ ++ Γ) (.snd (shift 2 0 (subst0 N T.toSA)))
      (subst0 (.fst (shift 2 0 (subst0 N T.toSA))) (shift 2 1 T.sig)) := by
    have h := hasType_weaken_append hctx₂ hX
    have hsh : shift 2 0 (subst0 (.fst (subst0 N (saTransformWF σ).toSA)) (saTransformWF σ).sig) =
        subst0 (.fst (shift 2 0 (subst0 N (saTransformWF σ).toSA)))
          (shift 2 1 (saTransformWF σ).sig) := by
      simpa using
        (subst0_shift_one_at 2 (.fst (subst0 N (saTransformWF σ).toSA)) (saTransformWF σ).sig).symm
    simpa [Δ₂, T, hsh] using h
  have hη2 : HasType.{u} (.decl (setPow T.sorts) :: Δ₂ ++ Γ)
      (shift 2 1 η₀) .setType := by
    have h := hasType_weaken_mid_append (Δ₀ := Δ₂) (Δ := [.decl (setPow T.sorts)]) hctx₂ hη₀
    simpa [Δ₂, shift_setPow] using h
  have hv1 : HasType.{u} (Δ₂ ++ Γ) (.var 1) (setPow T.sorts) :=
    hasType_var_of_lookupVar hctx₂ (by simp [Δ₂, shift_setPow])
  have hv0 : HasType.{u} (Δ₂ ++ Γ) (.var 0) (shift 1 0 η₀) := hasType_var_zero (Or.inl hη₀)
  have hpair_ty : HasType.{u} (Δ₂ ++ Γ) (.pair (.var 1) (.var 0))
      (.sigma (setPow T.sorts) (shift 2 1 η₀)) := by
    refine hasType_pair (Or.inr hPn2) (Or.inl hη2) hv1 ?_
    rw [subst0_var1_shift21]; exact hv0
  have hp_fst := hasType_fst (Or.inr hPn2) (Or.inl hη2) hpair_ty
  have hp_snd_sub := hasType_snd (Or.inr hPn2) (Or.inl hη2) hpair_ty
  have hsig_p : HasType.{u} (Δ₂ ++ Γ)
      (subst0 (.fst (.pair (.var 1) (.var 0))) (shift 2 1 T.sig)) .setType := by
    simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr hPn2) hp_fst hsig2
  have hp_snd : HasType.{u} (Δ₂ ++ Γ) (.snd (.pair (.var 1) (.var 0)))
      (subst0 (.fst (.pair (.var 1) (.var 0))) (shift 2 1 T.sig)) :=
    hasType_sub_elim hsig_p.2.1 (by simpa [η₀, subst0_eq_psubst] using hp_snd_sub)
  have hid2 := hasType_idSAExpr_and_mem hA2 hp_fst hsig2 hX2 hp_snd
  have hnc_η₀ : isClassShape η₀ = false := isClassShape_saTransformWF_sig σ
  have hη_ty : HasType.{u} (.decl (setPow T.sorts) :: Γ) (jEtaExpr σ N) .setType :=
    hasType_sigma_set hη₀ hid2.1 hnc_η₀ (isClassShape_idSAExpr _ _ _ _)
  -- Helper: typing of `⟨M_X, g⟩ : subst0 M_A (jEtaExpr σ N)` for any `M : σ` and `g : Id(σ, N, M)`.
  have hpair_mem_eta : ∀ (M g : Expr),
      HasType.{u} Γ M σ → HasType.{u} Γ g (idExpr σ N M) →
      HasType.{u} Γ (.pair (.snd (subst0 M T.toSA)) g)
        (subst0 (.fst (subst0 M T.toSA)) (jEtaExpr σ N)) := fun M g hM hg ↦ by
    obtain ⟨_, hMA, hMX_sub, _⟩ := hasType_sa_comps hσ hM
    have hη_M : HasType.{u} Γ (subst0 (.fst (subst0 M T.toSA)) (jEtaExpr σ N)) .setType := by
      simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr hPn) hMA hη_ty
    have hstep := (wf_iff_wfStep (.expr Γ (subst0 (.fst (subst0 M T.toSA)) (jEtaExpr σ N)))).mp
      hη_M.2.1
    simp only [jEtaExpr, subst0_eq_psubst, psubst_sigma] at hstep ⊢
    have h1_ty : HasType.{u} Γ (.snd (subst0 M T.toSA)) (subst0 (.fst (subst0 M T.toSA)) η₀) :=
      hMX_sub
    have h2_wf : WfExpr.{u} Γ (subst0 (.snd (subst0 M T.toSA))
        (psubst (liftSub (fun | 0 => .fst (subst0 M T.toSA) | k + 1 => .var k))
          (idSAExpr T.sorts (shift 2 1 T.sig) (shift 2 0 (subst0 N T.toSA))
            (.pair (.var 1) (.var 0))))) :=
      wfExpr_subst0 hstep.1 h1_ty (by rcases hstep.2 with h | h <;> exact h.2.1)
    have h2_ty : HasType.{u} Γ g (subst0 (.snd (subst0 M T.toSA))
        (psubst (liftSub (fun | 0 => .fst (subst0 M T.toSA) | k + 1 => .var k))
          (idSAExpr T.sorts (shift 2 1 T.sig) (shift 2 0 (subst0 N T.toSA))
            (.pair (.var 1) (.var 0))))) := by
      refine ⟨hM.1, hg.2.1, h2_wf, fun ρ hρ ↦ ?_⟩
      have hsub_eq : subst0 (.snd (subst0 M T.toSA))
          (psubst (liftSub (fun | 0 => .fst (subst0 M T.toSA) | k + 1 => .var k))
            (idSAExpr T.sorts (shift 2 1 T.sig) (shift 2 0 (subst0 N T.toSA))
              (.pair (.var 1) (.var 0)))) =
          subst2 (idSAExpr T.sorts (shift 2 1 T.sig) (shift 2 0 (subst0 N T.toSA))
            (.pair (.var 1) (.var 0))) (.fst (subst0 M T.toSA)) (.snd (subst0 M T.toSA)) := by
        exact subst2_eq_subst0_lift _ _ _
      rw [hsub_eq, eval_subst2_of_wf (Or.inr hPn) (Or.inl hη₀) hMA hMX_sub hid2.1.2.1 hρ]
      have hρ₂ : Sat (Δ₂ ++ Γ) (Env.cons (evalElem ρ (.snd (subst0 M T.toSA)))
          (Env.cons (evalElem ρ (.fst (subst0 M T.toSA))) ρ)) :=
        sat_cons_decl.mpr ⟨sat_cons_decl.mpr ⟨hρ, hMA.2.2.2 ρ hρ⟩, by
          have hm := hMX_sub.2.2.2 ρ hρ
          rwa [eval_subst0_of_wf (Or.inr hPn) hMA hη₀.2.1 hρ] at hm⟩
      rw [hid2.2.1 _ hρ₂]
      have hgm := (bttMem_eval_idExpr hσ hN hM hρ (evalElem ρ g)).mp (hg.2.2.2 ρ hρ)
      have hshN : evalElem (Env.cons (evalElem ρ (.snd (subst0 M T.toSA)))
          (Env.cons (evalElem ρ (.fst (subst0 M T.toSA))) ρ)) (shift 2 0 (subst0 N T.toSA)) =
          evalElem ρ (subst0 N T.toSA) := by
        apply congrArg SemVal.toElem
        exact eval_shift_add_eq 2 _ ρ _ (fun j ↦ by simp [Nat.add_comm])
      have hfN2 : evalElem (Env.cons (evalElem ρ (.snd (subst0 M T.toSA)))
          (Env.cons (evalElem ρ (.fst (subst0 M T.toSA))) ρ))
          (.fst (shift 2 0 (subst0 N T.toSA))) = evalElem ρ A := by
        dsimp only [A]
        conv_lhs => rw [evalElem_fst]
        conv_rhs => rw [evalElem_fst]
        exact congrArg fstVal hshN
      have hsN2 : evalElem (Env.cons (evalElem ρ (.snd (subst0 M T.toSA)))
          (Env.cons (evalElem ρ (.fst (subst0 M T.toSA))) ρ))
          (.snd (shift 2 0 (subst0 N T.toSA))) = evalElem ρ X := by
        dsimp only [X]
        conv_lhs => rw [evalElem_snd]
        conv_rhs => rw [evalElem_snd]
        exact congrArg sndVal hshN
      have hfM2 : evalElem (Env.cons (evalElem ρ (.snd (subst0 M T.toSA)))
          (Env.cons (evalElem ρ (.fst (subst0 M T.toSA))) ρ))
          (.fst (.pair (.var 1) (.var 0))) = evalElem ρ (.fst (subst0 M T.toSA)) := by
        simp
      have hsM2 : evalElem (Env.cons (evalElem ρ (.snd (subst0 M T.toSA)))
          (Env.cons (evalElem ρ (.fst (subst0 M T.toSA))) ρ))
          (.snd (.pair (.var 1) (.var 0))) = evalElem ρ (.snd (subst0 M T.toSA)) := by
        simp
      rw [hfN2, hsN2, hfM2, hsM2, evalTransport_shift_at_eq 2 1 T.sig _
        (θ₂ := IsoEnv.cons (IsoTree.ofSetPow T.sorts (evalElem ρ A)
          (evalElem ρ (.fst (subst0 M T.toSA))) (evalElem ρ g)) (IsoEnv.ofEnv ρ))
        (fun k ↦ by cases k <;> rfl)]
      exact hgm
    exact hasType_pair hstep.1 hstep.2 h1_ty h2_ty
  refine ⟨hη_ty, hpair_mem_eta N (reflIsoExpr σ N) hN (hasType_reflIsoExpr hσ hN),
    hpair_mem_eta N' f hN' hf, fun ρ hρ θ_id hθ_id he1 he2 hid ↦ ?_⟩
  -- Compute `evalTransport` on `jEtaExpr σ N = .sigma η₀ (idSAExpr ...)`:
  have hfm := (bttMem_eval_idExpr_idIso hσ hN hN' hρ hθ_id he1 he2 hid (evalElem ρ f)).mp
    (hf.2.2.2 ρ hρ)
  set tA := IsoTree.ofSetPow T.sorts (evalElem ρ A) (evalElem ρ A') (evalElem ρ f)
  have htr_X : evalTransport (IsoEnv.cons tA θ_id) η₀ (evalElem ρ X) = evalElem ρ X' := by
    rw [evalTransport_sub]; exact hfm.2
  have htr_f : evalTransport (IsoEnv.cons (.fixed (evalElem ρ X) (evalElem ρ X'))
      (IsoEnv.cons tA θ_id))
      (idSAExpr T.sorts (shift 2 1 T.sig) (shift 2 0 (subst0 N T.toSA)) (.pair (.var 1) (.var 0)))
      (evalElem ρ (reflIsoExpr σ N)) = evalElem ρ f := by
    rw [evalTransport_idSAExpr]
    have hshiftA : Expr.fst (shift 2 0 (subst0 N T.toSA)) = shift 2 0 A := rfl
    rw [hshiftA]
    refine evalTransport_idSetPowExpr_refl T.sorts hA hρ hθ_id he1 he2 hid
      (d := 2) (k := 1) (p := []) (A' := evalElem ρ A') (f := evalElem ρ f)
      (fun j ↦ by simp [Nat.add_comm]) (hA'.2.2.2 ρ hρ) hfm.1
      (fun q ↦ by
        have h := projHead_applyProjPath_eq q (a := .fst (.pair (.var 1) (.var 0))) (b := .var 1)
          (by rw [projHead_fst, projHead_pair])
        rw [h]; exact projHead_applyProjPath_var q 1)
      (by simp [tA, A, T])
  rw [jEtaExpr, evalTransport_sigma _ rfl]
  simp only [evalElem_eq_toElem, eval_pair, SemVal.toElem_elem, fstVal_valPair, sndVal_valPair]
  change valPair (evalElem ρ X') (evalElem ρ f) =
    valPair (evalTransport (IsoEnv.cons tA θ_id) η₀ (evalElem ρ X))
      (evalTransport (IsoEnv.cons (.fixed (evalElem ρ X)
        (evalTransport (IsoEnv.cons tA θ_id) η₀ (evalElem ρ X))) (IsoEnv.cons tA θ_id)) _
        (evalElem ρ (reflIsoExpr σ N)))
  rw [htr_X, htr_f]

/-- **Section 4.3 Transport Identity (`main.tex:1028`)**:
`Subst(Set^n, A, A', f, η)(⟨X, Refl(σ, N)⟩) = ⟨X', f⟩`, and in particular its second projection
recovers `f` (`Subst(f, η)(Refl(σ, N)) = f`). -/
theorem subst_jEta_refl_eq {Γ : Ctx} {σ N N' f : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hN' : HasType.{u} Γ N' σ)
    (hf : HasType.{u} Γ f (idExpr σ N N')) :
    let T := saTransformWF σ
    let A := Expr.fst (subst0 N T.toSA)
    let X := Expr.snd (subst0 N T.toSA)
    let A' := Expr.fst (subst0 N' T.toSA)
    let X' := Expr.snd (subst0 N' T.toSA)
    Valid.{u} Γ (.eq (.app (substExpr T.sorts A A' f (jEtaExpr σ N)) (.pair X (reflIsoExpr σ N)))
      (.pair X' f)) := by
  intro T A X A' X'
  obtain ⟨hη, hp1, hp2, htr⟩ := hasType_jEtaExpr_and_transport hσ hN hN' hf
  obtain ⟨_, hA, _, _⟩ := hasType_sa_comps hσ hN
  obtain ⟨_, hA', _, _⟩ := hasType_sa_comps hσ hN'
  have hf_sp : HasType.{u} Γ f (idSetPowExpr T.sorts A A') :=
    hasType_sub_elim (hasType_idSetPowExpr T.sorts hA hA').2.1 hf
  have hsu := hasType_substExpr_and_eval hA hA' hf_sp hη
  have hPn := isClass_setPow hσ.1 T.sorts
  have hηA : HasType.{u} Γ (subst0 A (jEtaExpr σ N)) .setType := by
    have h := hasType_subst0 (Or.inr hPn) hA hη
    exact h
  have hηA' : HasType.{u} Γ (subst0 A' (jEtaExpr σ N)) .setType := by
    have h := hasType_subst0 (Or.inr hPn) hA' hη
    exact h
  have hηA'1 : HasType.{u} (.decl (subst0 A (jEtaExpr σ N)) :: Γ)
      (shift 1 0 (subst0 A' (jEtaExpr σ N))) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hηA)) hηA'
  have happ : HasType.{u} Γ
      (.app (substExpr T.sorts A A' f (jEtaExpr σ N)) (.pair X (reflIsoExpr σ N)))
      (subst0 A' (jEtaExpr σ N)) := by
    simpa [subst0_shift_one] using
      hasType_app hηA hηA'1 (hasType_of_bijExpr hηA hηA' hsu.1) hp1
  refine ⟨hasType_eq hηA' happ hp2, fun ρ hρ ↦ ?_⟩
  obtain ⟨θ_id, hθ_id, he1, he2, hid⟩ := (wfCtx_ctxParam hN.1).idIso ρ hρ
  rw [eval_eq, SemVal.elem.injEq, valProp_eq_true]
  have happ_ev : evalElem ρ (.app (substExpr T.sorts A A' f (jEtaExpr σ N))
      (.pair X (reflIsoExpr σ N))) =
      appVal (evalElem ρ (substExpr T.sorts A A' f (jEtaExpr σ N)))
        (evalElem ρ (.pair X (reflIsoExpr σ N))) := by simp
  rw [happ_ev, hsu.2.1 ρ hρ θ_id hθ_id he1 he2 hid _ (hp1.2.2.2 ρ hρ),
    ← htr ρ hρ θ_id hθ_id he1 he2 hid]

/-- Core well-formedness and semantic evaluation of `jGammaExpr σ N τ` for ANY well-formed
expression `τ` in `jCtx Γ σ`. -/
private theorem wfExpr_jGammaExpr_and_eval {Γ : Ctx} {σ N τ : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hτ : WfExpr.{u} (jCtx Γ σ) τ) :
    let T := saTransformWF σ
    let Δ_J : Ctx := [.decl (jEtaExpr σ N), .decl (setPow T.sorts)]
    WfExpr.{u} (Δ_J ++ Γ) (jGammaExpr σ N τ) ∧
    (∀ ρ₂ : Env.{u}, Sat (Δ_J ++ Γ) ρ₂ →
      ∃ ρ_j : Env.{u}, Sat (jCtx Γ σ) ρ_j ∧ eval ρ₂ (jGammaExpr σ N τ) = eval ρ_j τ) ∧
    (∀ (M g : Expr), HasType.{u} Γ M σ → HasType.{u} Γ g (idExpr σ N M) →
      ∀ (ρ : Env.{u}), Sat Γ ρ →
      eval (Env.cons (evalElem ρ (.pair (.snd (subst0 M T.toSA)) g))
        (Env.cons (evalElem ρ (.fst (subst0 M T.toSA))) ρ)) (jGammaExpr σ N τ) =
      eval ρ (subst3 τ N M g)) := by
  obtain ⟨hsig, hax, hto, hfrom⟩ := saTransformWF_wf hσ
  set T := saTransformWF σ
  set η₀ := Expr.sub T.sig T.ax
  have hPn := isClass_setPow hσ.1 T.sorts
  have hη₀ : HasType.{u} (.decl (setPow T.sorts) :: Γ) η₀ .setType :=
    hasType_sub_set_uncond hsig hax
  have hTsa : IsClass.{u} Γ T.saClass :=
    isClass_sigma (Or.inr hPn) (Or.inl hη₀) (by simp [isClassShape_setPow])
  have hη := (hasType_jEtaExpr_and_transport hσ hN hN (hasType_reflIsoExpr hσ hN)).1
  let Δ_J : Ctx := [.decl (jEtaExpr σ N), .decl (setPow T.sorts)]
  have hctx₂ : WfCtx.{u} (Δ_J ++ Γ) := wfCtx_cons_decl (Or.inl hη)
  have hN2 : HasType.{u} (Δ_J ++ Γ) (shift 2 0 N) (shift 2 0 σ) :=
    hasType_weaken_append hctx₂ hN
  have hv1 : HasType.{u} (Δ_J ++ Γ) (.var 1) (setPow T.sorts) :=
    hasType_var_of_lookupVar hctx₂ (by simp [Δ_J, shift_setPow])
  have hv0 : HasType.{u} (Δ_J ++ Γ) (.var 0) (shift 1 0 (jEtaExpr σ N)) :=
    hasType_var_zero (Or.inl hη)
  have hη_sh : shift 1 0 (jEtaExpr σ N) =
      .sigma (shift 1 0 η₀) (shift 1 1 (idSAExpr T.sorts (shift 2 1 T.sig)
        (shift 2 0 (subst0 N T.toSA)) (.pair (.var 1) (.var 0)))) := rfl
  have hη_wf := (wf_iff_wfStep (.expr (Δ_J ++ Γ) (shift 1 0 (jEtaExpr σ N)))).mp
    (wfExpr_weaken_decl hctx₂ hη.2.1)
  rw [hη_sh] at hv0 hη_wf
  have hf0 : HasType.{u} (Δ_J ++ Γ) (.fst (.var 0)) (shift 1 0 η₀) :=
    hasType_fst hη_wf.1 hη_wf.2 hv0
  have hs0 := hasType_snd hη_wf.1 hη_wf.2 hv0
  have hTsa2 := isClass_weaken_append hctx₂ hTsa
  have hstepSA := (wf_iff_wfStep (.expr (Δ_J ++ Γ) (shift 2 0 T.saClass))).mp hTsa2.2.1
  have hpair : HasType.{u} (Δ_J ++ Γ) (.pair (.var 1) (.fst (.var 0))) (shift 2 0 T.saClass) := by
    rw [shift_sigma, shift_setPow] at hstepSA ⊢
    refine hasType_pair hstepSA.1 hstepSA.2 hv1 ?_
    rw [Nat.zero_add, subst0_var1_shift21]; exact hf0
  let xσ : Expr := psubst (fun | 0 => .pair (.var 1) (.fst (.var 0)) | k + 1 => .var (k + 2))
    T.fromSA
  have hxσ : HasType.{u} (Δ_J ++ Γ) xσ (shift 2 0 σ) := by
    have h := hasType_psubst1 (Δ := Δ_J) (d := 2) rfl hctx₂ (Or.inr hTsa) hpair hfrom
    rwa [psubst1_shift_one] at h
  have hc_mem : ∀ ρ₂ : Env.{u}, Sat (Δ_J ++ Γ) ρ₂ →
      bttMem (evalElem ρ₂ (.snd (.var 0)))
        (eval (Env.cons (evalElem ρ₂ xσ) (Env.cons (evalElem ρ₂ (shift 2 0 N))
          (fun j ↦ ρ₂ (2 + j)))) (idVar10Expr σ)) := fun ρ₂ hρ₂ ↦ by
    set ρ : Env.{u} := fun j ↦ ρ₂ (2 + j)
    have hρ : Sat Γ ρ := sat_append_right hρ₂
    have hN_ev : evalElem ρ₂ (shift 2 0 N) = evalElem ρ N :=
      congrArg SemVal.toElem (eval_shift_add_eq 2 ρ₂ ρ N (fun _ ↦ rfl))
    have hsat2 : Sat (.decl (shift 1 0 σ) :: .decl σ :: Γ)
        (Env.cons (evalElem ρ₂ xσ) (Env.cons (evalElem ρ₂ (shift 2 0 N)) ρ)) :=
      sat_cons_decl.mpr ⟨sat_cons_decl.mpr ⟨hρ, by rw [hN_ev]; exact hN.2.2.2 ρ hρ⟩, by
        rw [eval_shift_one]
        have hm := hxσ.2.2.2 ρ₂ hρ₂
        rwa [eval_shift_add_eq 2 ρ₂ ρ σ (fun _ ↦ rfl)] at hm⟩
    rw [(hasType_idVar10Expr hσ).2 _ hsat2]
    have hpair_ev : evalElem ρ₂ (.pair (.var 1) (.fst (.var 0))) =
        valPair (ρ₂ 1) (fstVal (ρ₂ 0)) := by simp
    have hto_xσ : evalElem (Env.cons (evalElem ρ₂ xσ) ρ) T.toSA =
        valPair (ρ₂ 1) (fstVal (ρ₂ 0)) := by
      have hfrom_ev : evalElem ρ₂ xσ = evalElem (Env.cons (valPair (ρ₂ 1) (fstVal (ρ₂ 0))) ρ)
          T.fromSA := by
        have h := eval_psubst1_of_wf (Δ := Δ_J) (d := 2) rfl hctx₂ (Or.inr hTsa) hpair hfrom.2.1 hρ₂
        have hrhs := congrArg SemVal.toElem h
        change evalElem ρ₂ xσ = _ at hrhs
        rw [hrhs, ← evalElem_eq_toElem, hpair_ev]
      have hp_sa : bttMem (valPair (ρ₂ 1) (fstVal (ρ₂ 0))) (eval ρ T.saClass) := by
        have hm := hpair.2.2.2 ρ₂ hρ₂
        rwa [hpair_ev, eval_shift_add_eq 2 ρ₂ ρ T.saClass (fun _ ↦ rfl)] at hm
      rw [eval_saTransformWF_saClass_eq] at hp_sa
      have hcore := saTransformWF_eq_core σ
      rw [hfrom_ev, hcore.2.1, hcore.2.2]
      exact ((eval_sa_equiv σ ρ hσ.2.2).2 _ hp_sa).2
    have hto_N : evalElem (Env.cons (evalElem ρ₂ (shift 2 0 N)) ρ) T.toSA =
        evalElem ρ (subst0 N T.toSA) := by
      rw [hN_ev, evalElem_subst0_of_wf (Or.inr hσ) hN hto.2.1 hρ]
    have h0m := hρ₂.2
    rw [jEtaExpr, eval_sigma, bttMem_semSigma] at h0m
    obtain ⟨x_v, g_v, h0eq, hx_v, hg_v⟩ := h0m
    have hfst0 : fstVal (ρ₂ 0) = x_v := by rw [h0eq, fstVal_valPair]
    have hsnd0 : sndVal (ρ₂ 0) = g_v := by rw [h0eq, sndVal_valPair]
    have h_id_ev : eval (Env.cons x_v (Env.cons (ρ₂ 1) ρ))
        (idSAExpr T.sorts (shift 2 1 T.sig) (shift 2 0 (subst0 N T.toSA))
          (.pair (.var 1) (.var 0))) =
        eval (Env.cons x_v ρ₂.tail)
        (idSAExpr T.sorts (shift 2 1 T.sig) (shift 2 0 (subst0 N T.toSA))
          (.pair (.var 1) (.var 0))) := by
      congr 1; funext k; match k with
      | 0 => rfl
      | 1 => rfl
      | k + 2 => simp only [Env.cons_succ, Env.tail_at, ρ]; exact congrArg ρ₂ (by omega)
    rw [← h_id_ev] at hg_v
    have hΔ2_sat : Sat ([.decl η₀, .decl (setPow T.sorts)] ++ Γ)
        (Env.cons x_v (Env.cons (ρ₂ 1) ρ)) := by
      refine sat_cons_decl.mpr ⟨sat_cons_decl.mpr ⟨hρ, ?_⟩, ?_⟩
      · have hm := hρ₂.1.2
        have ht : ρ₂.tail.tail = ρ := funext fun j ↦ by
          simp only [Env.tail_at, ρ]; exact congrArg ρ₂ (by omega)
        rwa [ht] at hm
      · have ht : ρ₂.tail = Env.cons (ρ₂ 1) ρ := funext fun j ↦ by
          cases j with
          | zero => rfl
          | succ j => simp only [Env.cons_succ, Env.tail_at, ρ]; exact congrArg ρ₂ (by omega)
        rwa [ht] at hx_v
    have hA_aux : HasType.{u} ([.decl η₀, .decl (setPow T.sorts)] ++ Γ)
        (.fst (shift 2 0 (subst0 N T.toSA))) (setPow T.sorts) := by
      simpa [shift_setPow] using
        hasType_weaken_append (Δ := [.decl η₀, .decl (setPow T.sorts)])
          (wfCtx_cons_decl (Or.inl hη₀)) (hasType_sa_comps hσ hN).2.1
    have hsig_aux : HasType.{u} (.decl (setPow T.sorts) :: [.decl η₀, .decl (setPow T.sorts)] ++ Γ)
        (shift 2 1 T.sig) .setType := by
      have h := hasType_weaken_mid_append (Δ₀ := [.decl η₀, .decl (setPow T.sorts)])
        (Δ := [.decl (setPow T.sorts)]) (wfCtx_cons_decl (Or.inl hη₀)) hsig
      simpa [shift_setPow] using h
    have hX_aux : HasType.{u} ([.decl η₀, .decl (setPow T.sorts)] ++ Γ)
        (.snd (shift 2 0 (subst0 N T.toSA)))
        (subst0 (.fst (shift 2 0 (subst0 N T.toSA))) (shift 2 1 T.sig)) := by
      have h := hasType_weaken_append (Δ := [.decl η₀, .decl (setPow T.sorts)])
        (wfCtx_cons_decl (Or.inl hη₀)) (hasType_sa_comps hσ hN).2.2.2
      have hsh : shift 2 0 (subst0 (.fst (subst0 N (saTransformWF σ).toSA)) (saTransformWF σ).sig) =
          subst0 (.fst (shift 2 0 (subst0 N (saTransformWF σ).toSA)))
            (shift 2 1 (saTransformWF σ).sig) := by
        simpa using
          (subst0_shift_one_at 2 (.fst (subst0 N (saTransformWF σ).toSA))
            (saTransformWF σ).sig).symm
      simpa [T, hsh] using h
    have hη_aux : HasType.{u} (.decl (setPow T.sorts) :: [.decl η₀, .decl (setPow T.sorts)] ++ Γ)
        (shift 2 1 η₀) .setType := by
      have h := hasType_weaken_mid_append (Δ₀ := [.decl η₀, .decl (setPow T.sorts)])
        (Δ := [.decl (setPow T.sorts)]) (wfCtx_cons_decl (Or.inl hη₀)) hη₀
      simpa [shift_setPow] using h
    have hPn_aux := isClass_setPow (wfCtx_cons_decl (Or.inl hη₀)) T.sorts
    have hp_aux : HasType.{u} ([.decl η₀, .decl (setPow T.sorts)] ++ Γ) (.pair (.var 1) (.var 0))
        (.sigma (setPow T.sorts) (shift 2 1 η₀)) := by
      refine hasType_pair (Or.inr hPn_aux) (Or.inl hη_aux)
        (hasType_var_of_lookupVar (wfCtx_cons_decl (Or.inl hη₀))
          (by simp [shift_setPow])) ?_
      rw [subst0_var1_shift21]; exact hasType_var_zero (Or.inl hη₀)
    have hpf_aux := hasType_fst (Or.inr hPn_aux) (Or.inl hη_aux) hp_aux
    have hps_sub_aux := hasType_snd (Or.inr hPn_aux) (Or.inl hη_aux) hp_aux
    have hsig_p_aux : HasType.{u} ([.decl η₀, .decl (setPow T.sorts)] ++ Γ)
        (subst0 (.fst (.pair (.var 1) (.var 0))) (shift 2 1 T.sig)) .setType := by
      simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr hPn_aux) hpf_aux hsig_aux
    have hps_aux := hasType_sub_elim hsig_p_aux.2.1
      (by simpa [η₀, subst0_eq_psubst] using hps_sub_aux)
    have hmem := (hasType_idSAExpr_and_mem hA_aux hpf_aux hsig_aux hX_aux hps_aux).2.1
      _ hΔ2_sat g_v |>.mp hg_v
    have hshN_aux : evalElem (Env.cons x_v (Env.cons (ρ₂ 1) ρ)) (shift 2 0 (subst0 N T.toSA)) =
        evalElem ρ (subst0 N T.toSA) :=
      congrArg SemVal.toElem (eval_shift_add_eq 2 _ ρ _ (fun j ↦ by simp [Nat.add_comm]))
    have hfN_aux : evalElem (Env.cons x_v (Env.cons (ρ₂ 1) ρ))
        (.fst (shift 2 0 (subst0 N T.toSA))) = fstVal (evalElem ρ (subst0 N T.toSA)) := by
      rw [evalElem_fst]; exact congrArg fstVal hshN_aux
    have hsN_aux : evalElem (Env.cons x_v (Env.cons (ρ₂ 1) ρ))
        (.snd (shift 2 0 (subst0 N T.toSA))) = sndVal (evalElem ρ (subst0 N T.toSA)) := by
      rw [evalElem_snd]; exact congrArg sndVal hshN_aux
    rw [hfN_aux, hsN_aux] at hmem
    simp only [evalElem_eq_toElem, eval_fst, eval_snd, eval_pair, eval_var, SemVal.toElem_elem,
      Env.cons_zero, Env.cons_succ, fstVal_valPair, sndVal_valPair] at hmem
    rw [evalTransport_shift_at_eq 2 1 T.sig _
      (θ₂ := IsoEnv.cons (IsoTree.ofSetPow T.sorts (fstVal (evalElem ρ (subst0 N T.toSA)))
        (ρ₂ 1) g_v) (IsoEnv.ofEnv ρ)) (fun k ↦ by cases k <;> rfl)] at hmem
    have hsnd_ev : evalElem ρ₂ (.snd (.var 0)) = g_v := by
      simp [hsnd0]
    have htail_eq :
        (Env.cons (evalElem ρ₂ xσ) (Env.cons (evalElem ρ₂ (shift 2 0 N)) ρ)).tail.tail = ρ := rfl
    dsimp only [T] at hto_N hto_xσ
    simp only [hsnd_ev, Env.cons_zero, Env.cons_succ, htail_eq, hto_N, hto_xσ, hfst0,
      fstVal_valPair, sndVal_valPair]
    simpa [evalElem_eq_toElem, T] using hmem
  have hwf_res := wfExpr_psubst_jCtx (Δ := Δ_J) hctx₂ hσ hN2 hxσ hs0.2.1 hc_mem hτ
  have hcongr_j : psubst (fun x ↦ match x with
      | 0 => .snd (.var 0) | 1 => xσ | 2 => shift 2 0 N
      | k + 3 => .var (numVars Δ_J + k)) τ = jGammaExpr σ N τ := by
    apply congrArg (fun f ↦ psubst f τ); funext k
    match k with
    | 0 | 1 | 2 => rfl
    | k + 3 => simp [Δ_J, Nat.add_comm]
  have hwf_j : WfExpr.{u} (Δ_J ++ Γ) (jGammaExpr σ N τ) := hcongr_j ▸ hwf_res.1
  have hev_j : ∀ ρ₂ : Env.{u}, Sat (Δ_J ++ Γ) ρ₂ →
      eval ρ₂ (jGammaExpr σ N τ) =
        eval (Env.cons (evalElem ρ₂ (.snd (.var 0))) (Env.cons (evalElem ρ₂ xσ)
          (Env.cons (evalElem ρ₂ (shift 2 0 N)) (fun j ↦ ρ₂ (numVars Δ_J + j))))) τ :=
    fun ρ₂ hρ₂ ↦ (congrArg (eval ρ₂) hcongr_j).symm.trans (hwf_res.2 ρ₂ hρ₂)
  refine ⟨hwf_j, fun ρ₂ hρ₂ ↦ ?_, fun M g hM hg ρ hρ ↦ ?_⟩
  · set ρ : Env.{u} := fun j ↦ ρ₂ (2 + j)
    have hρ : Sat Γ ρ := sat_append_right hρ₂
    have hN_ev : evalElem ρ₂ (shift 2 0 N) = evalElem ρ N :=
      congrArg SemVal.toElem (eval_shift_add_eq 2 ρ₂ ρ N (fun _ ↦ rfl))
    refine ⟨_, sat_cons_decl.mpr ⟨sat_cons_decl.mpr ⟨sat_cons_decl.mpr ⟨hρ, by
        rw [hN_ev]; exact hN.2.2.2 ρ hρ⟩, by
        rw [eval_shift_one]
        have hm := hxσ.2.2.2 ρ₂ hρ₂
        rwa [eval_shift_add_eq 2 ρ₂ ρ σ (fun _ ↦ rfl)] at hm⟩, hc_mem ρ₂ hρ₂⟩,
      hev_j ρ₂ hρ₂⟩
  · obtain ⟨hMsa, hMA, _, _⟩ := hasType_sa_comps hσ hM
    have hpM := (hasType_jEtaExpr_and_transport hσ hN hM hg).2.2.1
    set ρ₂ := Env.cons (evalElem ρ (.pair (.snd (subst0 M T.toSA)) g))
      (Env.cons (evalElem ρ (.fst (subst0 M T.toSA))) ρ)
    have hρ₂ : Sat (Δ_J ++ Γ) ρ₂ :=
      sat_cons_decl.mpr ⟨sat_cons_decl.mpr ⟨hρ, hMA.2.2.2 ρ hρ⟩, by
        have hm := hpM.2.2.2 ρ hρ
        rwa [eval_subst0_of_wf (Or.inr hPn) hMA hη.2.1 hρ] at hm⟩
    rw [hev_j ρ₂ hρ₂, (wfExpr_subst3_and_eval hσ hN hM hg hτ).2 ρ hρ]
    have htail2 : (fun j ↦ ρ₂ (numVars Δ_J + j)) = ρ := by
      funext j; simp [Δ_J, ρ₂, Nat.add_comm]
    have hN_ev : evalElem ρ₂ (shift 2 0 N) = evalElem ρ N :=
      congrArg SemVal.toElem (eval_shift_add_eq 2 ρ₂ ρ N (fun j ↦ by simp [ρ₂, Nat.add_comm]))
    have hg_ev : evalElem ρ₂ (.snd (.var 0)) = evalElem ρ g := by
      simp [ρ₂]
    have hxσ_ev : evalElem ρ₂ xσ = evalElem ρ M := by
      have hcore := saTransformWF_eq_core σ
      have hMsa_ev := evalElem_subst0_of_wf (Or.inr hσ) hM hto.2.1 hρ
      have hp_val : valPair (evalElem ρ (.fst (subst0 M T.toSA)))
          (evalElem ρ (.snd (subst0 M T.toSA))) =
          evalElem (Env.cons (evalElem ρ M) ρ) (saTransform σ).toSA := by
        have hm := hMsa.2.2.2 ρ hρ
        rw [eval_sigma, bttMem_semSigma] at hm
        obtain ⟨a, b, hab, _, _⟩ := hm
        have hf : evalElem ρ (.fst (subst0 M T.toSA)) = a := by
          rw [evalElem_fst]
          exact (congrArg fstVal hab).trans (fstVal_valPair a b)
        have hs : evalElem ρ (.snd (subst0 M T.toSA)) = b := by
          rw [evalElem_snd]
          exact (congrArg sndVal hab).trans (sndVal_valPair a b)
        rw [hf, hs, ← hab, hMsa_ev, hcore.2.1]
      have hfrom_ev : evalElem ρ₂ xσ = evalElem (Env.cons (valPair
          (evalElem ρ (.fst (subst0 M T.toSA))) (evalElem ρ (.snd (subst0 M T.toSA)))) ρ)
          T.fromSA := by
        have h := eval_psubst1_of_wf (Δ := Δ_J) (d := 2) rfl hctx₂ (Or.inr hTsa) hpair hfrom.2.1 hρ₂
        have hrhs := congrArg SemVal.toElem h
        change evalElem ρ₂ xσ = _ at hrhs
        have htail : (fun j ↦ ρ₂ (2 + j)) = ρ := by funext j; rw [Nat.add_comm]; rfl
        have hpe : evalElem ρ₂ (.pair (.var 1) (.fst (.var 0))) =
            valPair (evalElem ρ (.fst (subst0 M T.toSA)))
              (evalElem ρ (.snd (subst0 M T.toSA))) := by
          simp [ρ₂]
        rw [hrhs, htail, ← evalElem_eq_toElem, hpe]
      rw [hfrom_ev, hp_val, hcore.2.2]
      exact ((eval_sa_equiv σ ρ hσ.2.2).1 (evalElem ρ M) (hM.2.2.2 ρ hρ)).2
    rw [htail2, hN_ev, hg_ev, hxσ_ev]

theorem hasType_jGammaExpr_set {Γ : Ctx} {σ N τ : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hτ : HasType.{u} (jCtx Γ σ) τ .setType) :
    HasType.{u} (.decl (jEtaExpr σ N) :: .decl (setPow (saTransformWF σ).sorts) :: Γ)
      (jGammaExpr σ N τ) .setType := by
  have hη := (hasType_jEtaExpr_and_transport hσ hN hN (hasType_reflIsoExpr hσ hN)).1
  have hctx₂ := wfCtx_cons_decl (Or.inl hη)
  obtain ⟨hwf, hev_sat, _⟩ := wfExpr_jGammaExpr_and_eval hσ hN hτ.2.1
  refine ⟨hctx₂, hwf, wfExpr_setType hctx₂, fun ρ₂ hρ₂ ↦ ?_⟩
  obtain ⟨ρ_j, hρ_j, heq⟩ := hev_sat ρ₂ hρ₂
  rw [evalElem_eq_toElem, heq]; simpa [evalElem_eq_toElem, eval_setType] using hτ.2.2.2 ρ_j hρ_j

/-- Well-formedness and semantic evaluation of `jGammaExpr σ N τ` for ANY type family
`Γ; n:σ; n':σ; g:Id(σ, n, n') ⊨ τ : U_i` (set OR class). -/
theorem isType_jGammaExpr_and_eval {Γ : Ctx} {σ N τ : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hτ : IsType.{u} (jCtx Γ σ) τ) :
    let T := saTransformWF σ
    IsType.{u} (.decl (jEtaExpr σ N) :: .decl (setPow T.sorts) :: Γ) (jGammaExpr σ N τ) ∧
    (∀ (M g : Expr), HasType.{u} Γ M σ → HasType.{u} Γ g (idExpr σ N M) →
      ∀ (ρ : Env.{u}), Sat Γ ρ →
      eval (Env.cons (evalElem ρ (.pair (.snd (subst0 M T.toSA)) g))
        (Env.cons (evalElem ρ (.fst (subst0 M T.toSA))) ρ)) (jGammaExpr σ N τ) =
      eval ρ (subst3 τ N M g)) := by
  have hη := (hasType_jEtaExpr_and_transport hσ hN hN (hasType_reflIsoExpr hσ hN)).1
  have hctx₂ := wfCtx_cons_decl (Or.inl hη)
  obtain ⟨hwf, _, hev⟩ := wfExpr_jGammaExpr_and_eval hσ hN (by rcases hτ with h | h <;> exact h.2.1)
  refine ⟨?_, hev⟩
  rcases hτ with hs | hcl
  · exact Or.inl (hasType_jGammaExpr_set hσ hN hs)
  · exact Or.inr ⟨hctx₂, hwf, isClassShape_psubst_of_true _ hcl.2.2⟩

/-- **Soundness of Syntactic `J'` for Set Families (`main.tex:992-998`)**:
`Γ ⊨ J'(σ, N, N', f, τ) : Bi[τ[N, N, Refl(σ, N)], τ[N, N', f]]` (and hence
`τ[N, N, Refl(σ, N)] → τ[N, N', f]`), with exact pointwise transport agreement. -/
theorem soundness_jPrime_set {Γ : Ctx} {σ N N' f τ : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hN' : HasType.{u} Γ N' σ)
    (hf : HasType.{u} Γ f (idExpr σ N N')) (hτ : HasType.{u} (jCtx Γ σ) τ .setType) :
    HasType.{u} Γ (jPrimeExpr σ N N' f τ)
      (bijExpr (subst3 τ N N (reflIsoExpr σ N)) (subst3 τ N N' f)) ∧
    HasType.{u} Γ (jPrimeExpr σ N N' f τ)
      (.pi (subst3 τ N N (reflIsoExpr σ N)) (shift 1 0 (subst3 τ N N' f))) ∧
    ∀ (ρ : Env.{u}), Sat Γ ρ → ∀ (θ_id : IsoEnv.{u}),
      CtxIso Γ θ_id → θ_id.env₁ = ρ → θ_id.env₂ = ρ → (∀ k, IsIdTree (θ_id k)) →
      ∀ y, bttMem y (eval ρ (subst3 τ N N (reflIsoExpr σ N))) →
        appVal (evalElem ρ (jPrimeExpr σ N N' f τ)) y =
          evalTransport
            (IsoEnv.cons
              (.fixed (evalElem ρ (.pair (.snd (subst0 N (saTransformWF σ).toSA))
                (reflIsoExpr σ N)))
                (evalElem ρ (.pair (.snd (subst0 N' (saTransformWF σ).toSA)) f)))
              (IsoEnv.cons (IsoTree.ofSetPow (saTransformWF σ).sorts
                (evalElem ρ (.fst (subst0 N (saTransformWF σ).toSA)))
                (evalElem ρ (.fst (subst0 N' (saTransformWF σ).toSA))) (evalElem ρ f)) θ_id))
            (jGammaExpr σ N τ) y := by
  set T := saTransformWF σ
  set A := Expr.fst (subst0 N T.toSA)
  set X := Expr.snd (subst0 N T.toSA)
  set A' := Expr.fst (subst0 N' T.toSA)
  set X' := Expr.snd (subst0 N' T.toSA)
  obtain ⟨_, hA, _, _⟩ := hasType_sa_comps hσ hN
  obtain ⟨_, hA', _, _⟩ := hasType_sa_comps hσ hN'
  have hf_sp : HasType.{u} Γ f (idSetPowExpr T.sorts A A') :=
    hasType_sub_elim (hasType_idSetPowExpr T.sorts hA hA').2.1 hf
  obtain ⟨hη, hp1, hp2, htr⟩ := hasType_jEtaExpr_and_transport hσ hN hN' hf
  have hγ := hasType_jGammaExpr_set hσ hN hτ
  have hγ_ev := (isType_jGammaExpr_and_eval hσ hN (Or.inl hτ)).2
  have htr_gen := hasType_transExpr_gen _ rfl hA hA' hf_sp hη hp1 hp2 htr hγ
  have hτ1 := hasType_subst3_set hσ hN hN (hasType_reflIsoExpr hσ hN) hτ
  have hτ2 := hasType_subst3_set hσ hN hN' hf hτ
  have hbij_ty := hasType_bijExpr hτ1 hτ2
  have hPn := isClass_setPow hσ.1 T.sorts
  have hγ1_ev : ∀ ρ, Sat Γ ρ → eval ρ (subst2 (jGammaExpr σ N τ) A (.pair X (reflIsoExpr σ N))) =
      eval ρ (subst3 τ N N (reflIsoExpr σ N)) := fun ρ hρ ↦ by
    rw [eval_subst2_of_wf (Or.inr hPn) (Or.inl hη) hA hp1 hγ.2.1 hρ]
    exact hγ_ev N (reflIsoExpr σ N) hN (hasType_reflIsoExpr hσ hN) ρ hρ
  have hγ2_ev : ∀ ρ, Sat Γ ρ → eval ρ (subst2 (jGammaExpr σ N τ) A' (.pair X' f)) =
      eval ρ (subst3 τ N N' f) := fun ρ hρ ↦ by
    rw [eval_subst2_of_wf (Or.inr hPn) (Or.inl hη) hA' hp2 hγ.2.1 hρ]
    exact hγ_ev N' f hN' hf ρ hρ
  have hJ_bij : HasType.{u} Γ (jPrimeExpr σ N N' f τ)
      (bijExpr (subst3 τ N N (reflIsoExpr σ N)) (subst3 τ N N' f)) := by
    refine ⟨hN.1, htr_gen.1.2.1, hbij_ty.2.1, fun ρ hρ ↦ ?_⟩
    have hm := htr_gen.1.2.2.2 ρ hρ
    have hS1 := eval_eq_valSet_of_bttMem_semSett (by simpa [eval_setType] using hτ1.2.2.2 ρ hρ)
    have hS2 := eval_eq_valSet_of_bttMem_semSett (by simpa [eval_setType] using hτ2.2.2.2 ρ hρ)
    rw [eval_bijExpr (by rw [hγ1_ev ρ hρ]; exact hS1) (by rw [hγ2_ev ρ hρ]; exact hS2)] at hm
    rwa [eval_bijExpr hS1 hS2]
  refine ⟨hJ_bij, hasType_of_bijExpr hτ1 hτ2 hJ_bij, fun ρ hρ θ_id hθ_id he1 he2 hid y hy ↦ ?_⟩
  exact htr_gen.2 ρ hρ θ_id hθ_id he1 he2 hid y (by rw [hγ1_ev ρ hρ]; exact hy)

/-- **Soundness of Syntactic `J` for Set Families (`main.tex:981-988, 1001`)**:
If `Γ; n:σ ⊨ δ[n] : τ[n, n, Refl(σ, n)]`, then `Γ ⊨ J(σ, N, N', f, τ, δ) : τ[N, N', f]`. -/
theorem soundness_jOp_set {Γ : Ctx} {σ N N' f τ δ : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ) (hN' : HasType.{u} Γ N' σ)
    (hf : HasType.{u} Γ f (idExpr σ N N')) (hτ : HasType.{u} (jCtx Γ σ) τ .setType)
    (hδ : HasType.{u} (.decl σ :: Γ) δ (jReflTau σ τ)) :
    HasType.{u} Γ (jOpExpr σ N N' f τ δ) (subst3 τ N N' f) := by
  have hJp := soundness_jPrime_set hσ hN hN' hf hτ
  have hτ1 := hasType_subst3_set hσ hN hN (hasType_reflIsoExpr hσ hN) hτ
  have hτ2 := hasType_subst3_set hσ hN hN' hf hτ
  have hτ2' : HasType.{u} (.decl (subst3 τ N N (reflIsoExpr σ N)) :: Γ)
      (shift 1 0 (subst3 τ N N' f)) .setType := by
    simpa using hasType_weaken_decl (wfCtx_cons_decl (Or.inl hτ1)) hτ2
  have hδN : HasType.{u} Γ (subst0 N δ) (subst3 τ N N (reflIsoExpr σ N)) := by
    simpa [subst0_jReflTau] using hasType_subst0 (Or.inr hσ) hN hδ
  simpa [jOpExpr, subst0_shift_one] using hasType_app hτ1 hτ2' hJp.2.1 hδN

/-- **MLTT Computation (β) Rule for Syntactic `J` on Set Families**:
`Γ ⊨ J(σ, N, N, Refl(σ, N), τ, δ) = δ[N]`. -/
theorem jOpExpr_refl_eq {Γ : Ctx} {σ N τ δ : Expr}
    (hσ : IsClass.{u} Γ σ) (hN : HasType.{u} Γ N σ)
    (hτ : HasType.{u} (jCtx Γ σ) τ .setType)
    (hδ : HasType.{u} (.decl σ :: Γ) δ (jReflTau σ τ)) :
    Valid.{u} Γ (.eq (jOpExpr σ N N (reflIsoExpr σ N) τ δ) (subst0 N δ)) := by
  have hrefl := hasType_reflIsoExpr hσ hN
  have hJp := soundness_jPrime_set hσ hN hN hrefl hτ
  have hJ := soundness_jOp_set hσ hN hN hrefl hτ hδ
  have hτ1 := hasType_subst3_set hσ hN hN hrefl hτ
  have hδN : HasType.{u} Γ (subst0 N δ) (subst3 τ N N (reflIsoExpr σ N)) := by
    simpa [subst0_jReflTau] using hasType_subst0 (Or.inr hσ) hN hδ
  refine ⟨hasType_eq hτ1 hJ hδN, fun ρ hρ ↦ ?_⟩
  obtain ⟨θ_id, hθ_id, he1, he2, hid⟩ := (wfCtx_ctxParam hN.1).idIso ρ hρ
  rw [eval_eq, SemVal.elem.injEq, valProp_eq_true]
  have happ_ev : evalElem ρ (jOpExpr σ N N (reflIsoExpr σ N) τ δ) =
      appVal (evalElem ρ (jPrimeExpr σ N N (reflIsoExpr σ N) τ)) (evalElem ρ (subst0 N δ)) := by
    simp [jOpExpr]
  rw [happ_ev, hJp.2.2 ρ hρ θ_id hθ_id he1 he2 hid _ (hδN.2.2.2 ρ hρ)]
  set T := saTransformWF σ
  set A := Expr.fst (subst0 N T.toSA)
  set X := Expr.snd (subst0 N T.toSA)
  obtain ⟨_, hA, _, _⟩ := hasType_sa_comps hσ hN
  have hη_all := hasType_jEtaExpr_and_transport hσ hN hN hrefl
  have hγ := hasType_jGammaExpr_set hσ hN hτ
  have hfm := (bttMem_eval_idExpr hσ hN hN hρ (evalElem ρ (reflIsoExpr σ N))).mp
    (hrefl.2.2.2 ρ hρ)
  obtain ⟨htA, htv1, htv2⟩ := typeIso_ofSetPow_setPow T.sorts θ_id (evalElem ρ A) (evalElem ρ A)
    (evalElem ρ (reflIsoExpr σ N)) (he1.symm ▸ hA.2.2.2 ρ hρ) (he2.symm ▸ hA.2.2.2 ρ hρ) hfm.1
  have hη := hη_all.1
  have hnη := isClassShape_false_of_bttMem_setType (hη.2.2.2 (Env.cons (evalElem ρ A) ρ)
    (sat_cons_decl.mpr ⟨hρ, hA.2.2.2 ρ hρ⟩))
  have hθJ : CtxIso (.decl (jEtaExpr σ N) :: .decl (setPow T.sorts) :: Γ)
      (IsoEnv.cons (.fixed (evalElem ρ (.pair X (reflIsoExpr σ N)))
        (evalElem ρ (.pair X (reflIsoExpr σ N))))
        (IsoEnv.cons (IsoTree.ofSetPow T.sorts (evalElem ρ A) (evalElem ρ A)
          (evalElem ρ (reflIsoExpr σ N))) θ_id)) := by
    refine ctxIso_cons (ctxIso_cons hθ_id htA) ((typeIso_of_not_isClassShape hnη).mpr
      ⟨_, _, rfl, ?_, ?_, hη_all.2.2.2 ρ hρ θ_id hθ_id he1 he2 hid⟩)
    · have hm := hη_all.2.1.2.2.2 ρ hρ
      rw [eval_subst0_of_wf (Or.inr (isClass_setPow hσ.1 T.sorts)) hA hη.2.1 hρ] at hm
      simpa only [IsoEnv.env₁_cons, htv1, he1] using hm
    · have hm := hη_all.2.1.2.2.2 ρ hρ
      rw [eval_subst0_of_wf (Or.inr (isClass_setPow hσ.1 T.sorts)) hA hη.2.1 hρ] at hm
      simpa only [IsoEnv.env₂_cons, htv2, he2] using hm
  have hidJ : ∀ k, IsIdTree (IsoEnv.cons (.fixed (evalElem ρ (.pair X (reflIsoExpr σ N)))
      (evalElem ρ (.pair X (reflIsoExpr σ N))))
      (IsoEnv.cons (IsoTree.ofSetPow T.sorts (evalElem ρ A) (evalElem ρ A)
        (evalElem ρ (reflIsoExpr σ N))) θ_id) k) := fun k ↦ by
    match k with
    | 0 => exact .fixed _
    | 1 => exact isIdTree_ofSetPow_reflSetPowExpr T.sorts (hA.2.2.2 ρ hρ)
    | k + 2 => exact hid k
  have hyd : bttMem (evalElem ρ (subst0 N δ))
      (eval (IsoEnv.cons (.fixed (evalElem ρ (.pair X (reflIsoExpr σ N)))
        (evalElem ρ (.pair X (reflIsoExpr σ N))))
        (IsoEnv.cons (IsoTree.ofSetPow T.sorts (evalElem ρ A) (evalElem ρ A)
          (evalElem ρ (reflIsoExpr σ N))) θ_id)).env₁ (jGammaExpr σ N τ)) := by
    have hev := (isType_jGammaExpr_and_eval hσ hN (Or.inl hτ)).2 N (reflIsoExpr σ N) hN hrefl ρ hρ
    rw [IsoEnv.env₁_cons, isoTree_val₁_fixed, IsoEnv.env₁_cons, htv1, he1]
    change bttMem (evalElem ρ (subst0 N δ))
      (eval (Env.cons (evalElem ρ (.pair (.snd (subst0 N T.toSA)) (reflIsoExpr σ N)))
        (Env.cons (evalElem ρ (.fst (subst0 N T.toSA))) ρ)) (jGammaExpr σ N τ))
    rw [hev]; exact hδN.2.2.2 ρ hρ
  exact (hasType_setType_goodSet hγ).idEq _ hθJ hidJ _ hyd

end SyntacticJPrimeAndJ

end

end Papers.arxiv_2104_08958
