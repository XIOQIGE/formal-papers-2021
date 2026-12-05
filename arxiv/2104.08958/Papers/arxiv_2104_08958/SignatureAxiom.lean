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

public import Papers.arxiv_2104_08958.SignatureAxiomSigma

/-!
# Lemma 1: Every Class Is Cryptomorphic to a Signature-Axiom Class

Proves Lemma 1 of McAllester (2021) (`main.tex:602-686`): for every well-formed class expression
`σ` in context `Γ`, the guarded signature-axiom transformation `saTransformWF σ` produces a
well-formed signature-axiom class `Σ_{α : Set^n} S_{x : s[α]} Φ[α, x]` cryptomorphic to `σ`.
Also proves `not_wfExpr_naive_saClass_sub`, exhibiting a concrete well-formed subclass `S_{α:τ} φ`
for which the unguarded conjunction formula at `main.tex:647` is not well-formed under BTT non-
short-circuiting conjunction, while `saTransformWF` succeeds unconditionally.
-/

namespace Papers.arxiv_2104_08958

public section

universe u

section Lemma1Proof

private theorem hasType_psubst_congr' {Γ : Ctx} {f g : ℕ → Expr} {e τ : Expr}
    (hfg : ∀ k, f k = g k) (h : HasType.{u} Γ (psubst f e) τ) :
    HasType.{u} Γ (psubst g e) τ := by
  have : f = g := funext hfg; rwa [← this]

/-- Full well-formedness of `saTransformWF σ` (`sig`, `ax`, `toSA`, `fromSA`) for every well-formed
class `σ` (`main.tex:602-686`). -/
theorem saTransformWF_wf : ∀ {σ : Expr} {Γ : Ctx}, IsClass.{u} Γ σ →
    let T := saTransformWF σ
    HasType.{u} (.decl (setPow T.sorts) :: Γ) T.sig .setType ∧
    HasType.{u} (.decl T.sig :: .decl (setPow T.sorts) :: Γ) T.ax .boolType ∧
    HasType.{u} (.decl σ :: Γ) T.toSA (shift 1 0 T.saClass) ∧
    HasType.{u} (.decl T.saClass :: Γ) T.fromSA (shift 1 0 σ)
  | .setType, Γ, hσ => by
    have hΓ := hσ.1
    have hS0 := isClass_setType hΓ
    have hctxS := wfCtx_cons_decl (Or.inr hS0)
    have hB1 := hasType_boolType hctxS
    have hax : HasType.{u} (.decl .boolType :: .decl .setType :: Γ) (.var 0) .boolType := by
      simpa using hasType_var_zero (Or.inl hB1)
    have hsub : HasType.{u} (.decl .setType :: Γ) (.sub .boolType (.var 0)) .setType :=
      hasType_sub_set_uncond hB1 hax
    have hsa : IsClass.{u} Γ (saTransformWF .setType).saClass :=
      isClass_sigma (Or.inr hS0) (Or.inl hsub) rfl
    have hctxSA := wfCtx_cons_decl (Or.inr hsa)
    have hv0S : HasType.{u} (.decl .setType :: Γ) (.var 0) .setType := by
      simpa using hasType_var_zero (Or.inr hS0)
    have htrue : HasType.{u} (.decl .setType :: Γ) (.boolLit true) (.sub .boolType (.var 0)) :=
      hasType_sub_intro (Or.inl hB1) hax (hasType_boolLit hctxS true)
        (fun _ _ ↦ by simp)
    have hto : HasType.{u} (.decl .setType :: Γ) (.pair (.var 0) (.boolLit true))
        (shift 1 0 (saTransformWF .setType).saClass) := by
      have hB2 := hasType_boolType (wfCtx_cons_decl (Or.inr (isClass_setType hctxS)))
      have hp := hasType_pair (Or.inr (isClass_setType hctxS))
        (Or.inl (hasType_sub_set_uncond hB2
          (by simpa using hasType_var_zero (Or.inl hB2))))
        hv0S (by simpa [subst0_eq_psubst] using htrue)
      simpa using hp
    have hfrom : HasType.{u} (.decl (saTransformWF .setType).saClass :: Γ) (.fst (.var 0))
        (shift 1 0 .setType) := by
      have hv := hasType_var_zero (Or.inr hsa)
      have hS1 := isClass_setType hctxSA
      have hB1' := hasType_boolType (wfCtx_cons_decl (Or.inr hS1))
      have hsub1 := hasType_sub_set_uncond hB1'
        (by simpa using hasType_var_zero (Or.inl hB1'))
      simpa using hasType_fst (Or.inr hS1) (Or.inl hsub1)
        (by simpa using hv)
    exact ⟨hB1, hax, hto, hfrom⟩
  | .sub τ φ, Γ, hσ => by
    have hstep := (wf_iff_wfStep (.expr Γ (.sub τ φ))).mp hσ.2.1
    have hτ : IsClass.{u} Γ τ := isClass_of_isType_shape hstep.1 hσ.2.2
    have hφ : HasType.{u} (.decl τ :: Γ) φ .boolType := hstep.2
    obtain ⟨ht1, ht2, ht3, ht4⟩ := saTransformWF_wf hτ
    set T := saTransformWF τ
    have hPn := isClass_setPow hσ.1 T.sorts
    have hsig' : HasType.{u} (.decl (setPow T.sorts) :: Γ) (.sub T.sig T.ax) .setType :=
      hasType_sub_set_uncond ht1 ht2
    have hTsa : IsClass.{u} Γ T.saClass :=
      isClass_sigma (Or.inr hPn) (Or.inl hsig') (by simp [isClassShape_setPow])
    let Δ₂ : Ctx := [.decl (.sub T.sig T.ax), .decl (setPow T.sorts)]
    have hctx₂ : WfCtx.{u} (Δ₂ ++ Γ) := wfCtx_cons_decl (Or.inl hsig')
    have hv1 : HasType.{u} (Δ₂ ++ Γ) (.var 1) (setPow T.sorts) :=
      hasType_var_of_lookupVar hctx₂ (by simp [Δ₂, shift_setPow])
    have hv0 : HasType.{u} (Δ₂ ++ Γ) (.var 0) (shift 1 0 (.sub T.sig T.ax)) :=
      hasType_var_zero (Or.inl hsig')
    have hTsa2 := isClass_weaken_append hctx₂ hTsa
    have hstepSA := (wf_iff_wfStep (.expr (Δ₂ ++ Γ) (shift 2 0 T.saClass))).mp hTsa2.2.1
    have hpair : HasType.{u} (Δ₂ ++ Γ) (.pair (.var 1) (.var 0)) (shift 2 0 T.saClass) := by
      rw [shift_sigma, shift_setPow] at hstepSA ⊢
      refine hasType_pair hstepSA.1 hstepSA.2 hv1 ?_
      rw [Nat.zero_add, subst0_var1_shift21]; exact hv0
    have hxτ : HasType.{u} (Δ₂ ++ Γ)
        (psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2)) T.fromSA)
        (shift 2 0 τ) := by
      have h := hasType_psubst1 (Δ := Δ₂) (d := 2) rfl hctx₂ (Or.inr hTsa) hpair ht4
      rw [psubst1_shift_one] at h
      exact hasType_psubst_congr' (fun k ↦ by cases k <;> rfl) h
    have hax' : HasType.{u} (Δ₂ ++ Γ)
        (psubst (fun
          | 0 => psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2)) T.fromSA
          | k + 1 => .var (k + 2)) φ) .boolType := by
      have h := hasType_psubst1 (Δ := Δ₂) (d := 2) rfl hctx₂ (Or.inr hτ) hxτ hφ
      change HasType _ _ .boolType at h
      exact hasType_psubst_congr' (fun k ↦ by cases k <;> rfl) h
    have hT'sa : IsClass.{u} Γ (saTransformWF (.sub τ φ)).saClass :=
      isClass_sigma (Or.inr hPn) (Or.inl (hasType_sub_set_uncond hsig' hax'))
        (by simp [isClassShape_setPow])
    have hctxσ := wfCtx_cons_decl (Or.inr hσ)
    have hto_old : HasType.{u} (.decl (.sub τ φ) :: Γ) T.toSA (shift 1 0 T.saClass) :=
      hasType_narrow_sub (Or.inr hτ) hφ ht3
    have hto : HasType.{u} (.decl (.sub τ φ) :: Γ) T.toSA
        (shift 1 0 (saTransformWF (.sub τ φ)).saClass) := by
      refine ⟨hctxσ, hto_old.2.1, wfExpr_weaken_decl hctxσ hT'sa.2.1, fun ρ hρ ↦ ?_⟩
      have hTsa_eq : eval ρ (shift 1 0 (saTransformWF (.sub τ φ)).saClass) =
          eval ρ.tail (saTransformWF (.sub τ φ)).saClass := by
        rw [eval_shift_one_eq_dropAt]; rfl
      rw [hTsa_eq, eval_saTransformWF_saClass_eq]
      have hcore := saTransformWF_eq_core τ
      have hEq := (eval_sa_equiv (.sub τ φ) ρ.tail hσ.2.2).1 (ρ 0) hρ.2
      simpa [T, ← hcore.2.1, evalElem_eq_toElem, Env.cons_self_tail] using hEq.1
    have hctxSA' := wfCtx_cons_decl (Or.inr hT'sa)
    have hv0SA' : HasType.{u} (.decl (saTransformWF (.sub τ φ)).saClass :: Γ) (.var 0)
        (shift 1 0 T.saClass) := by
      refine ⟨hctxSA', wfExpr_var hctxSA' rfl, wfExpr_weaken_decl hctxSA' hTsa.2.1, fun ρ hρ ↦ ?_⟩
      have hm := hρ.2
      rw [eval_saTransformWF_saClass_eq] at hm
      have hEq := (eval_sa_equiv (.sub τ φ) ρ.tail hσ.2.2).2 (ρ 0) hm
      have hmemτ : bttMem (evalElem ρ T.fromSA) (eval ρ.tail τ) := by
        have h1 := hEq.1; rw [eval_sub, bttMem_semSub] at h1
        have hcore := saTransformWF_eq_core τ
        simpa [T, ← hcore.2.2, Env.cons_self_tail] using h1.1
      have hrt : evalElem (Env.cons (evalElem ρ T.fromSA) ρ.tail) (saTransform τ).toSA = ρ 0 := by
        have hcore := saTransformWF_eq_core τ
        simpa [T, ← hcore.2.2, Env.cons_self_tail] using hEq.2
      have hsh : eval ρ (shift 1 0 T.saClass) = eval ρ.tail T.saClass := by
        rw [eval_shift_one_eq_dropAt]; rfl
      rw [hsh, eval_saTransformWF_saClass_eq, evalElem_var, ← hrt]
      exact ((eval_sa_equiv τ ρ.tail hτ.2.2).1 _ hmemτ).1
    have hfrom_old : HasType.{u} (.decl (saTransformWF (.sub τ φ)).saClass :: Γ)
        T.fromSA (shift 1 0 τ) := by
      have h := hasType_psubst1 (Δ := [.decl (saTransformWF (.sub τ φ)).saClass]) (d := 1) rfl
        hctxSA' (Or.inr hTsa) hv0SA' ht4
      rw [List.cons_append, List.nil_append, psubst1_shift_one] at h
      have h' := hasType_psubst_congr' (g := Expr.var) (fun k ↦ by cases k <;> rfl) h
      rwa [psubst_var] at h'
    have hfrom : HasType.{u} (.decl (saTransformWF (.sub τ φ)).saClass :: Γ)
        T.fromSA (shift 1 0 (.sub τ φ)) := by
      refine ⟨hctxSA', hfrom_old.2.1, wfExpr_weaken_decl hctxSA' hσ.2.1, fun ρ hρ ↦ ?_⟩
      have hsh : eval ρ (shift 1 0 (.sub τ φ)) = eval ρ.tail (.sub τ φ) := by
        rw [eval_shift_one_eq_dropAt]; rfl
      rw [hsh]
      have hm := hρ.2; rw [eval_saTransformWF_saClass_eq] at hm
      have hEq := (eval_sa_equiv (.sub τ φ) ρ.tail hσ.2.2).2 (ρ 0) hm
      have hcore := saTransformWF_eq_core τ
      simpa [T, ← hcore.2.2, Env.cons_self_tail] using hEq.1
    refine ⟨hsig', ?_, hto, hfrom⟩
    simp only [Δ₂, List.cons_append, List.nil_append] at hax'
    rw [saTransformWF_sub]
    exact hasType_psubst_congr' (fun k ↦ by cases k <;> rfl) hax'
  | .sigma τ γ, Γ, hσ => by
    have hstep := (wf_iff_wfStep (.expr Γ (.sigma τ γ))).mp hσ.2.1
    have hsh : isClassShape τ = true ∨ isClassShape γ = true := by
      simpa [Bool.or_eq_true] using hσ.2.2
    cases hcτ : isClassShape τ with
    | false =>
      cases hcγ : isClassShape γ with
      | false => simp [hcτ, hcγ] at hsh
      | true =>
        have hτ := hasType_setType_of_isType_shape hstep.1 hcτ
        have hγ := isClass_of_isType_shape hstep.2 hcγ
        exact saTransformWF_wf_sigma_set_cls hσ hcτ hcγ hτ hγ (saTransformWF_wf hγ)
    | true =>
      have hτ := isClass_of_isType_shape hstep.1 hcτ
      cases hcγ : isClassShape γ with
      | false =>
        have hγ := hasType_setType_of_isType_shape hstep.2 hcγ
        exact saTransformWF_wf_sigma_cls_set hσ hcτ hcγ hτ hγ (saTransformWF_wf hτ)
      | true =>
        have hγ := isClass_of_isType_shape hstep.2 hcγ
        exact saTransformWF_wf_sigma_cls_cls hσ hcτ hcγ hτ hγ
          (saTransformWF_wf hτ) (saTransformWF_wf hγ)
  | .var _, _, hσ | .boolType, _, hσ | .boolLit _, _, hσ | .pair _ _, _, hσ | .fst _, _, hσ
  | .snd _, _, hσ | .pi _ _, _, hσ | .lam _ _, _, hσ | .app _ _, _, hσ | .eq _ _, _, hσ
  | .isoEq _ _ _, _, hσ | .forallE _ _, _, hσ | .existsE _ _, _, hσ | .notE _, _, hσ
  | .orE _ _, _, hσ | .andE _ _, _, hσ | .impE _ _, _, hσ | .iffE _ _, _, hσ
  | .theE _ _, _, hσ => by cases hσ.2.2

/-- **Lemma 1 (`main.tex:602-686`)**: Every well-formed class expression `σ` in context `Γ` is
cryptomorphic to the signature-axiom class `(saTransformWF σ).saClass`. -/
theorem lemma1_cryptomorphic_sa {Γ : Ctx} {σ : Expr} (hσ : IsClass.{u} Γ σ) :
    Cryptomorphic.{u} Γ σ (saTransformWF σ).saClass := by
  obtain ⟨hsig, hax, hto, hfrom⟩ := saTransformWF_wf hσ
  have hsa : IsClass.{u} Γ (saTransformWF σ).saClass :=
    isClass_sigma (Or.inr (isClass_setPow hσ.1 _)) (Or.inl (hasType_sub_set_uncond hsig hax))
      (by simp [isClassShape_setPow])
  have hcore := saTransformWF_eq_core σ
  refine ⟨hσ, hsa, (saTransformWF σ).toSA, (saTransformWF σ).fromSA, hto, hfrom,
    fun ρ hρ ↦ ?_, fun ρ hρ ↦ ?_⟩
  · have hEq := (eval_sa_equiv σ ρ.tail hσ.2.2).1 (ρ 0) hρ.2
    have hev := eval_psubst1_of_wf (Δ := [.decl σ]) (d := 1) rfl (wfCtx_cons_decl (Or.inr hσ))
      (Or.inr hsa) hto hfrom.2.1 hρ
    have hρ' : (fun j ↦ ρ (1 + j)) = ρ.tail := by funext j; simp [Env.tail_at, Nat.add_comm]
    refine (congrArg SemVal.toElem (hev.trans (by rw [hρ']))).trans ?_
    simpa only [hcore.2.1, hcore.2.2, evalElem_eq_toElem, Env.cons_self_tail] using hEq.2
  · have hm := hρ.2; rw [eval_saTransformWF_saClass_eq] at hm
    have hEq := (eval_sa_equiv σ ρ.tail hσ.2.2).2 (ρ 0) hm
    have hev := eval_psubst1_of_wf (Δ := [.decl (saTransformWF σ).saClass]) (d := 1) rfl
      (wfCtx_cons_decl (Or.inr hsa)) (Or.inr hσ) hfrom hto.2.1 hρ
    have hρ' : (fun j ↦ ρ (1 + j)) = ρ.tail := by funext j; simp [Env.tail_at, Nat.add_comm]
    refine (congrArg SemVal.toElem (hev.trans (by rw [hρ']))).trans ?_
    simpa only [hcore.2.1, hcore.2.2, evalElem_eq_toElem, Env.cons_self_tail] using hEq.2

/-- Counterexample witnessing why the unguarded subclass SA formula at `main.tex:647`
(`Ψ[α, x] ∧ Φ[SA_τ⁻¹[pair(α, x)]]`) is not well-formed under BTT's non-short-circuiting
conjunction rule (`main.tex:440-443`): for singleton sets `τ = S_{α:Set} (∃! y:α, true)` and
`φ = (The_{y:α} true = The_{y:α} true)`, the class `σ = S_{α:τ} φ` is well-formed, yet
`(saTransform σ).saClass` is NOT well-formed in the empty context, whereas
`(saTransformWF σ).saClass` IS well-formed by Lemma 1. -/
theorem not_wfExpr_naive_saClass_sub :
    let uniqEx := Expr.andE (.existsE (.var 0) (.boolLit true))
      (.forallE (.var 0) (.forallE (.var 1) (.eq (.var 1) (.var 0))))
    let τ := Expr.sub .setType uniqEx
    let φ := Expr.eq (.theE (.var 0) (.boolLit true)) (.theE (.var 0) (.boolLit true))
    IsClass.{u} [] (.sub τ φ) ∧
    ¬ WfExpr.{u} [] (saTransform (.sub τ φ)).saClass ∧
    IsClass.{u} [] (saTransformWF (.sub τ φ)).saClass := by
  intro uniqEx τ φ
  have hS0 := isClass_setType wfCtx_nil.{u}
  have hctx1 := wfCtx_cons_decl (Or.inr hS0)
  have hα1 : HasType.{u} [.decl .setType] (.var 0) .setType := by
    simpa using hasType_var_zero (Or.inr hS0)
  have hctx2 := wfCtx_cons_decl (Or.inl hα1)
  have hα2 : HasType.{u} [.decl (.var 0), .decl .setType] (.var 1) .setType := by
    simpa using hasType_weaken_decl hctx2 hα1
  have hctx3 := wfCtx_cons_decl (Or.inl hα2)
  have hα3 : HasType.{u} [.decl (.var 1), .decl (.var 0), .decl .setType] (.var 2) .setType := by
    simpa using hasType_weaken_decl hctx3 hα2
  have hv1_3 : HasType.{u} [.decl (.var 1), .decl (.var 0), .decl .setType] (.var 1) (.var 2) :=
    hasType_var_of_lookupVar hctx3 (by simp)
  have hv0_3 : HasType.{u} [.decl (.var 1), .decl (.var 0), .decl .setType] (.var 0) (.var 2) :=
    hasType_var_of_lookupVar hctx3 (by simp)
  have huniq : HasType.{u} [.decl .setType] uniqEx .boolType :=
    hasType_andE (hasType_existsE (Or.inl hα1) (hasType_boolLit hctx2 true))
      (hasType_forallE (Or.inl hα1) (hasType_forallE (Or.inl hα2) (hasType_eq hα3 hv1_3 hv0_3)))
  have hτ : IsClass.{u} [] τ := isClass_sub hS0 huniq
  have hctxτ := wfCtx_cons_decl (Or.inr hτ)
  have hατ : HasType.{u} [.decl τ] (.var 0) .setType := by
    have hv := hasType_var_zero (Or.inr hτ)
    refine ⟨hctxτ, hv.2.1, wfExpr_setType hctxτ, fun ρ hρ ↦ ?_⟩
    have hm := hρ.2; rw [eval_sub, bttMem_semSub] at hm
    simpa [evalElem_eq_toElem, eval_var, eval_setType] using hm.1
  have hthe : HasType.{u} [.decl τ] (.theE (.var 0) (.boolLit true)) (.var 0) := by
    refine hasType_theE hατ (hasType_boolLit (wfCtx_cons_decl (Or.inl hατ)) true) fun ρ hρ ↦ ?_
    have hm := hρ.2
    simp only [τ, uniqEx, eval_sub, bttMem_semSub, eval_andE, eval_existsE, eval_forallE,
      eval_eq, eval_boolLit, eval_var, SemVal.elem.injEq, valProp_eq_true] at hm
    obtain ⟨⟨x, hx, _⟩, hfa⟩ := hm.2
    refine ⟨x, ⟨by simpa [eval_var] using hx, eval_boolLit _ true⟩, fun y ⟨hy, _⟩ ↦ ?_⟩
    simpa only [evalElem_eq_toElem, eval_var, SemVal.toElem_elem, Env.cons_zero,
      Env.cons_succ] using
      (hfa x hx y (by simpa [eval_var] using hy)).symm
  have hφ : HasType.{u} [.decl τ] φ .boolType := hasType_eq hατ hthe hthe
  have hσ : IsClass.{u} [] (.sub τ φ) := isClass_sub hτ hφ
  obtain ⟨hsig, hax, _, _⟩ := saTransformWF_wf hσ
  have hwf_good : IsClass.{u} [] (saTransformWF (.sub τ φ)).saClass :=
    isClass_sigma (Or.inr (isClass_setPow wfCtx_nil _)) (Or.inl (hasType_sub_set_uncond hsig hax))
      (by simp [isClassShape_setPow])
  refine ⟨hσ, ?_, hwf_good⟩
  intro hbad
  have hstep1 := (wf_iff_wfStep (.expr [] (saTransform (.sub τ φ)).saClass)).mp hbad
  have hsubWf : WfExpr.{u} [.decl .setType]
      (.sub (saTransform (.sub τ φ)).sig (saTransform (.sub τ φ)).ax) := by
    rcases hstep1.2 with h | h <;> exact h.2.1
  have hstep2 := (wf_iff_wfStep (.expr [.decl .setType] _)).mp hsubWf
  have hstep3 := (wf_iff_wfStep (.expr [.decl .boolType, .decl .setType]
      (saTransform (.sub τ φ)).ax)).mp hstep2.2.2.1
  have hstep4 := (wf_iff_wfStep (.expr [.decl .boolType, .decl .setType] _)).mp hstep3.2.2.1
  obtain ⟨s, _, hl, _⟩ := hstep4
  have hstep5 := (wf_iff_wfStep (.expr [.decl .boolType, .decl .setType]
      (.theE (.fst (.pair (.var 1) (.var 0))) (.boolLit true)))).mp hl.2.1
  let ρ0 : Env.{u} := Env.cons (valBool true) (Env.cons (valSet ∅) (fun _ ↦ ∅))
  have hsat0 : Sat [.decl .boolType, .decl .setType] ρ0 := by
    refine sat_cons_decl.mpr ⟨sat_cons_decl.mpr ⟨trivial, ?_⟩, ?_⟩
    · rw [eval_setType, bttMem_semSett]; exact ⟨∅, rfl⟩
    · rw [eval_boolType, bttMem_semBool]; exact ⟨true, rfl⟩
  obtain ⟨x, ⟨hx, _⟩, _⟩ := hstep5.2.2 ρ0 hsat0
  simp only [eval_fst, evalElem_eq_toElem, eval_pair, eval_var, SemVal.toElem_elem, ρ0,
    Env.cons_zero, Env.cons_succ, fstVal_valPair, bttMem_valSet] at hx
  exact ZFSet.notMem_empty x hx

end Lemma1Proof

end

end Papers.arxiv_2104_08958
