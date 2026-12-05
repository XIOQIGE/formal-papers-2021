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

public import Papers.arxiv_2104_08958.SATransformSem

/-!
# Lemma 1 Sigma-Class Well-Formedness Steps

Proves the three inductive `Σ`-class steps of `saTransformWF_wf` (`main.tex:651-686`):
set-class (`Σ_{x:s} γ`), class-set (`Σ_{x:τ} s`), and class-class (`Σ_{x:τ} γ`).
-/

namespace Papers.arxiv_2104_08958

public section

universe u

section SigmaSteps

private theorem hasType_sub_elim_wf {Γ : Ctx} {e σ φ : Expr}
    (he : HasType.{u} Γ e (.sub σ φ)) : HasType.{u} Γ e σ :=
  hasType_sub_elim (((wf_iff_wfStep (.expr _ _)).mp he.2.2.1).1.elim (·.2.1) (·.2.1)) he

private theorem hasType_psubst_congr {Γ : Ctx} {f g : ℕ → Expr} {e τ : Expr}
    (hfg : ∀ k, f k = g k) (h : HasType.{u} Γ (psubst f e) τ) :
    HasType.{u} Γ (psubst g e) τ := by
  have : f = g := funext hfg; rwa [← this]

private theorem hasType_psubst_ty_congr {Γ : Ctx} {e τ : Expr} {f g : ℕ → Expr}
    (hfg : ∀ k, f k = g k) (h : HasType.{u} Γ e (psubst f τ)) :
    HasType.{u} Γ e (psubst g τ) := by
  have : f = g := funext hfg; rwa [← this]

/-- Well-formedness bundle for the SA transform of class `σ` in context `Γ`. -/
abbrev SATransformWFProp (Γ : Ctx) (σ : Expr) : Prop :=
  let T := saTransformWF σ
  HasType.{u} (.decl (setPow T.sorts) :: Γ) T.sig .setType ∧
  HasType.{u} (.decl T.sig :: .decl (setPow T.sorts) :: Γ) T.ax .boolType ∧
  HasType.{u} (.decl σ :: Γ) T.toSA (shift 1 0 T.saClass) ∧
  HasType.{u} (.decl T.saClass :: Γ) T.fromSA (shift 1 0 σ)

private lemma wfCtx_and_var0_sigma {Γ : Ctx} {τ γ : Expr}
    (hσ : IsClass.{u} Γ (.sigma τ γ)) :
    WfCtx.{u} (.decl (.sigma τ γ) :: Γ) ∧
      HasType.{u} (.decl (.sigma τ γ) :: Γ) (.var 0) (.sigma (shift 1 0 τ) (shift 1 1 γ)) :=
  ⟨wfCtx_cons_decl (Or.inr hσ), by simpa using hasType_var_zero (Or.inr hσ)⟩

/-- Set-class `Σ` step of Lemma 1 (`main.tex:659-666`). -/
theorem saTransformWF_wf_sigma_set_cls {Γ : Ctx} {τ γ : Expr}
    (hσ : IsClass.{u} Γ (.sigma τ γ))
    (hcτ : isClassShape τ = false) (hcγ : isClassShape γ = true)
    (hτ : HasType.{u} Γ τ .setType) (hγ : IsClass.{u} (.decl τ :: Γ) γ)
    (ihγ : SATransformWFProp.{u} (.decl τ :: Γ) γ) :
    SATransformWFProp.{u} Γ (.sigma τ γ) := by
  obtain ⟨hg1, hg2, hg3, hg4⟩ := ihγ
  set G := saTransformWF γ
  have hPn := isClass_setPow hσ.1 G.sorts
  have hctxPn := wfCtx_cons_decl (Or.inr hPn)
  have hτ1 : HasType.{u} (.decl (setPow G.sorts) :: Γ) (shift 1 0 τ) .setType := by
    simpa using hasType_weaken_decl hctxPn hτ
  let Δ₂ : Ctx := [.decl (shift 1 0 τ), .decl (setPow G.sorts)]
  have hctx₂ : WfCtx.{u} (Δ₂ ++ Γ) := wfCtx_cons_decl (Or.inl hτ1)
  have hGsig_sw : HasType.{u} (Δ₂ ++ Γ) (swap01 G.sig) .setType := by
    have hv0 : HasType.{u} (Δ₂ ++ Γ) (.var 0) (shift 2 0 τ) := by
      simpa [Δ₂, shift_add_zero] using hasType_var_zero (Or.inl hτ1)
    have hv1 : HasType.{u} (Δ₂ ++ Γ) (.var 1) (setPow G.sorts) :=
      hasType_var_of_lookupVar hctx₂ (by simp [Δ₂, shift_setPow])
    have h := hasType_psubst2 (Δ := Δ₂) (d := 2) rfl hctx₂ (Or.inl hτ)
      (Or.inr (isClass_setPow (wfCtx_cons_decl (Or.inl hτ)) G.sorts))
      (by simpa using hv0)
      (by simpa [psubst_setPow] using hv1) hg1
    change HasType _ _ .setType at h
    exact hasType_psubst_congr (fun k ↦ by match k with | 0 | 1 | _ + 2 => rfl) h
  have hsig' : HasType.{u} (.decl (setPow G.sorts) :: Γ)
      (.sigma (shift 1 0 τ) (swap01 G.sig)) .setType := by
    refine hasType_sigma_set hτ1 hGsig_sw (by rw [isClassShape_shift]; exact hcτ) ?_
    rw [isClassShape_psubst (by rintro (_ | _ | _) <;> rfl)]
    exact isClassShape_saTransformWF_sig γ
  let Δax : Ctx := [.decl (.sigma (shift 1 0 τ) (swap01 G.sig)), .decl (setPow G.sorts)]
  have hctxax : WfCtx.{u} (Δax ++ Γ) := wfCtx_cons_decl (Or.inl hsig')
  have hv0ax : HasType.{u} (Δax ++ Γ) (.var 0)
      (.sigma (shift 2 0 τ) (shift 1 1 (swap01 G.sig))) := by
    simpa [Δax, shift_add_zero] using hasType_var_zero (Or.inl hsig')
  have hτ2 : HasType.{u} (Δax ++ Γ) (shift 2 0 τ) .setType := by
    simpa [Δax, shift_add_zero] using hasType_weaken_decl hctxax hτ1
  have hGsig_sw1 : HasType.{u} (.decl (shift 2 0 τ) :: Δax ++ Γ)
      (shift 1 1 (swap01 G.sig)) .setType := by
    have h := hasType_weaken_mid_decl (Δ := [.decl (shift 1 0 τ)])
      (Γ := .decl (setPow G.sorts) :: Γ) hctxax hGsig_sw
    simpa [Δax, shift_add_zero] using h
  have hfstax : HasType.{u} (Δax ++ Γ) (.fst (.var 0)) (shift 2 0 τ) :=
    hasType_fst (Or.inl hτ2) (Or.inl hGsig_sw1) hv0ax
  have hsndax : HasType.{u} (Δax ++ Γ) (.snd (.var 0))
      (psubst (fun | 0 => .var 1 | 1 => .fst (.var 0) | k + 2 => .var (k + 2)) G.sig) := by
    have hs := hasType_snd (Or.inl hτ2) (Or.inl hGsig_sw1) hv0ax
    have hsub : subst0 (.fst (.var 0)) (shift 1 1 (swap01 G.sig)) =
        psubst (fun | 0 => .var 1 | 1 => .fst (.var 0) | k + 2 => .var (k + 2)) G.sig := by
      rw [subst0_shift_at_one, psubst_comp]
      congr 1; funext k; match k with | 0 | 1 | _ + 2 => simp
    rwa [hsub] at hs
  have hv1ax : HasType.{u} (Δax ++ Γ) (.var 1) (setPow G.sorts) :=
    hasType_var_of_lookupVar hctxax (by simp [Δax, shift_setPow])
  have hax' : HasType.{u} (Δax ++ Γ)
      (psubst (fun
        | 0 => .snd (.var 0) | 1 => .var 1 | 2 => .fst (.var 0)
        | k + 3 => .var (k + 2)) G.ax) .boolType := by
    have h := hasType_psubst3 (Δ := Δax) (d := 2) rfl hctxax (Or.inl hτ)
      (Or.inr (isClass_setPow (wfCtx_cons_decl (Or.inl hτ)) G.sorts)) (Or.inl hg1)
      (by simpa using hfstax)
      (by simpa [psubst_setPow] using hv1ax)
      (hasType_psubst_ty_congr (fun k ↦ by match k with | 0 | 1 | _ + 2 => rfl) hsndax) hg2
    change HasType _ _ .boolType at h
    exact hasType_psubst_congr (fun k ↦ by match k with | 0 | 1 | 2 | _ + 3 => rfl) h
  have hTsa : IsClass.{u} Γ (saTransformWF (.sigma τ γ)).saClass := by
    rw [saTransformWF_sigma_false_true hcτ hcγ]
    exact isClass_sigma (Or.inr hPn) (Or.inl (hasType_sub_set_uncond hsig' hax'))
      (by simp [isClassShape_setPow])
  -- toSA
  obtain ⟨hctxσ, hv0σ⟩ := wfCtx_and_var0_sigma hσ
  have hτw : HasType.{u} (.decl (.sigma τ γ) :: Γ) (shift 1 0 τ) .setType := by
    simpa using hasType_weaken_decl hctxσ hτ
  have hγw : IsClass.{u} (.decl (shift 1 0 τ) :: .decl (.sigma τ γ) :: Γ) (shift 1 1 γ) := by
    have h := isClass_weaken_mid_decl (Δ := [.decl τ]) hctxσ hγ
    simpa using h
  have hfstσ : HasType.{u} (.decl (.sigma τ γ) :: Γ) (.fst (.var 0)) (shift 1 0 τ) :=
    hasType_fst (Or.inl hτw) (Or.inr hγw) hv0σ
  have hsndσ : HasType.{u} (.decl (.sigma τ γ) :: Γ) (.snd (.var 0))
      (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) γ) := by
    have h := hasType_snd (Or.inl hτw) (Or.inr hγw) hv0σ
    rwa [subst0_shift_at_one] at h
  let w := psubst (fun | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1)) G.toSA
  have hW : HasType.{u} (.decl (.sigma τ γ) :: Γ) w
      (psubst (fun | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))
        (shift 1 0 G.saClass)) := by
    have h := hasType_psubst2 (Δ := [.decl (.sigma τ γ)]) (d := 1) rfl hctxσ (Or.inl hτ) (Or.inr hγ)
      hfstσ (hasType_psubst_ty_congr (fun k ↦ by cases k <;> rfl) hsndσ) hg3
    rw [List.cons_append, List.nil_append] at h
    exact hasType_psubst_congr (fun k ↦ by match k with | 0 | 1 | _ + 2 => rfl)
      (hasType_psubst_ty_congr (fun k ↦ by match k with | 0 | 1 | _ + 2 => rfl) h)
  have hW_ty : psubst (fun | 0 => .snd (.var 0) | 1 => .fst (.var 0) | k + 2 => .var (k + 1))
      (shift 1 0 G.saClass) =
      .sigma (setPow G.sorts) (.sub
        (psubst (fun | 0 => .var 0 | 1 => .fst (.var 1) | k + 2 => .var (k + 2)) G.sig)
        (psubst (fun | 0 => .var 0 | 1 => .var 1 | 2 => .fst (.var 2) | k + 3 => .var (k + 3))
          G.ax)) := by
    rw [psubst_shift_one, psubst_sigma, psubst_setPow, psubst_sub]
    congr 1; congr 1
    · congr 1; funext k; match k with
      | 0 => rfl | 1 => simp | _ + 2 => simp
    · congr 1; funext k; match k with
      | 0 | 1 => rfl | 2 => simp | _ + 3 => simp
  rw [hW_ty] at hW
  have hWstep := (wf_iff_wfStep (.expr (.decl (.sigma τ γ) :: Γ) _)).mp hW.2.2.1
  have hfstW := hasType_fst hWstep.1 hWstep.2 hW
  have hsndW := hasType_snd hWstep.1 hWstep.2 hW
  have hto : HasType.{u} (.decl (.sigma τ γ) :: Γ)
      (.pair (.fst w) (.pair (.fst (.var 0)) (.snd w)))
      (shift 1 0 (saTransformWF (.sigma τ γ)).saClass) := by
    have hpairIn : WfExpr.{u} (.decl (.sigma τ γ) :: Γ) (.pair (.fst (.var 0)) (.snd w)) := by
      have hsndW_sig : HasType.{u} (.decl (.sigma τ γ) :: Γ) (.snd w)
          (psubst (fun | 0 => .fst w | 1 => .fst (.var 0) | k + 2 => .var (k + 1)) G.sig) := by
        have hsub := hasType_sub_elim_wf hsndW
        have heq : subst0 (.fst w)
            (psubst (fun | 0 => .var 0 | 1 => .fst (.var 1) | k + 2 => .var (k + 2)) G.sig) =
            psubst (fun | 0 => .fst w | 1 => .fst (.var 0) | k + 2 => .var (k + 1)) G.sig := by
          rw [subst0_eq_psubst]; rw [psubst_comp]; congr 1; funext k; match k with
          | 0 | 1 | _ + 2 => simp
        change HasType _ _ (subst0 (.fst w) _) at hsub
        rwa [heq] at hsub
      have hGsig_ctx : HasType.{u} (.decl (shift 1 0 τ) :: .decl (.sigma τ γ) :: Γ)
          (psubst (fun | 0 => shift 1 0 (.fst w) | 1 => .var 0 | k + 2 => .var (k + 2)) G.sig)
          .setType := by
        have hctx2' := wfCtx_cons_decl (Or.inl hτw)
        have hfw1 : HasType.{u} (.decl (shift 1 0 τ) :: .decl (.sigma τ γ) :: Γ)
            (shift 1 0 (.fst w)) (setPow G.sorts) := by
          simpa [shift_setPow] using hasType_weaken_decl hctx2' hfstW
        have hv0' : HasType.{u} (.decl (shift 1 0 τ) :: .decl (.sigma τ γ) :: Γ)
            (.var 0) (shift 2 0 τ) := by
          simpa [shift_add_zero] using hasType_var_zero (Or.inl hτw)
        have h := hasType_psubst2 (Δ := [.decl (shift 1 0 τ), .decl (.sigma τ γ)]) (d := 2) rfl
          hctx2'
          (Or.inl hτ) (Or.inr (isClass_setPow (wfCtx_cons_decl (Or.inl hτ)) G.sorts))
          (by simpa using hv0') (by simpa [psubst_setPow] using hfw1) hg1
        rw [List.cons_append, List.cons_append, List.nil_append] at h
        change HasType _ _ .setType at h
        exact hasType_psubst_congr (fun k ↦ by match k with | 0 | 1 | _ + 2 => rfl) h
      have hp := hasType_pair (Or.inl hτw) (Or.inl hGsig_ctx) hfstσ
        (by
          have heq : subst0 (.fst (.var 0)) (psubst (fun
              | 0 => shift 1 0 (.fst w) | 1 => .var 0 | k + 2 => .var (k + 2)) G.sig) =
              psubst (fun | 0 => .fst w | 1 => .fst (.var 0) | k + 2 => .var (k + 1)) G.sig := by
            rw [subst0_eq_psubst]; rw [psubst_comp]; congr 1; funext k; match k with
            | 0 => simp [psubst_shift_one, psubst_var]
            | 1 | _ + 2 => simp
          rwa [heq])
      exact hp.2.1
    have hTsa1 := isClass_weaken_decl hctxσ hTsa
    have hstepTsa1 := (wf_iff_wfStep (.expr _ (shift 1 0 (saTransformWF (.sigma τ γ)).saClass))).mp
      hTsa1.2.1
    have hmem : ∀ ρ : Env.{u}, Sat (.decl (.sigma τ γ) :: Γ) ρ →
        bttMem (evalElem ρ (.pair (.fst w) (.pair (.fst (.var 0)) (.snd w))))
          (eval ρ (shift 1 0 (saTransformWF (.sigma τ γ)).saClass)) := fun ρ hρ ↦ by
      have hsh : eval ρ (shift 1 0 (saTransformWF (.sigma τ γ)).saClass) =
          eval ρ.tail (saTransformWF (.sigma τ γ)).saClass := by
        rw [eval_shift_one_eq_dropAt]; rfl
      rw [hsh, eval_saTransformWF_saClass_eq]
      have hEq := (eval_sa_equiv (.sigma τ γ) ρ.tail hσ.2.2).1 (ρ 0) hρ.2
      have hcore := saTransformWF_eq_core γ
      have hm1 := hEq.1
      simp only [saTransform_sigma_false_true hcτ hcγ, ← hcore.2.1, Env.cons_self_tail,
        evalElem_pair, evalElem_fst, evalElem_var, evalElem_snd] at hm1 ⊢
      simp only [w, G]
      convert hm1; all_goals (rename_i k; rcases k with _ | _ | _ | _ <;> rfl)
    simp only [saTransformWF_sigma_false_true hcτ hcγ, shift_saClass] at hstepTsa1 ⊢
    have hpair2 : HasType.{u} (.decl (.sigma τ γ) :: Γ)
        (.pair (.fst (.var 0)) (.snd w))
        (subst0 (.fst w)
          (shift 1 1 (.sub (.sigma (shift 1 0 τ) (swap01 G.sig))
            (psubst (fun
              | 0 => .snd (.var 0) | 1 => .var 1 | 2 => .fst (.var 0)
              | k + 3 => .var (k + 2)) G.ax)))) := by
      have htypeW : WfExpr.{u} (.decl (.sigma τ γ) :: Γ) _ :=
        wfExpr_subst0 hstepTsa1.1 hfstW (by rcases hstepTsa1.2 with h | h <;> exact h.2.1)
      refine ⟨hctxσ, hpairIn, htypeW, fun ρ hρ ↦ ?_⟩
      have hm := hmem ρ hρ
      simp only [saTransformWF_sigma_false_true hcτ hcγ, shift_saClass, eval_sigma,
        bttMem_semSigma] at hm
      obtain ⟨a, b, hab, _, hb⟩ := hm
      have ha : a = evalElem ρ (.fst w) := by
        have := congrArg fstVal hab
        simpa [fstVal_valPair] using this.symm
      have hb_eq : b = evalElem ρ (.pair (.fst (.var 0)) (.snd w)) := by
        have := congrArg sndVal hab
        simpa [sndVal_valPair] using this.symm
      rw [eval_subst0_of_wf hstepTsa1.1 hfstW (by rcases hstepTsa1.2 with h | h <;> exact h.2.1) hρ]
      rwa [← ha, ← hb_eq]
    exact hasType_pair hstepTsa1.1 hstepTsa1.2 hfstW hpair2
  -- fromSA
  have hctxSA := wfCtx_cons_decl (Or.inr hTsa)
  have hv0SA := hasType_var_zero (Or.inr hTsa)
  have hTsa1 := isClass_weaken_decl hctxSA hTsa
  have hstepSA := (wf_iff_wfStep (.expr _ (shift 1 0 (saTransformWF (.sigma τ γ)).saClass))).mp
    hTsa1.2.1
  have hfstSA : HasType.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ)
      (.fst (.var 0)) (setPow G.sorts) := by
    simpa [hcτ, hcγ, shift_setPow] using
      hasType_fst hstepSA.1 hstepSA.2 hv0SA
  have hsndSA_sub := hasType_snd hstepSA.1 hstepSA.2 hv0SA
  have hsndSA : HasType.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ)
      (.snd (.var 0))
      (.sigma (shift 1 0 τ)
        (psubst (liftSub (fun | 0 => .fst (.var 0) | k + 1 => .var k))
          (shift 1 2 (swap01 G.sig)))) := by
    convert hasType_sub_elim_wf hsndSA_sub using 1
    simp only [saTransformWF_sigma_false_true hcτ hcγ, shift_sigma, psubst_sigma]
    congr 1
    rw [shift_one_comm, ← subst0_eq_psubst, subst0_shift_one]
  have hsndStep := (wf_iff_wfStep (.expr _ _)).mp hsndSA.2.2.1
  have hfstSndSA : HasType.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ)
      (.fst (.snd (.var 0))) (shift 1 0 τ) := hasType_fst hsndStep.1 hsndStep.2 hsndSA
  have hsndSndSA := hasType_snd hsndStep.1 hsndStep.2 hsndSA
  have hGsa_in : HasType.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ)
      (.pair (.fst (.var 0)) (.snd (.snd (.var 0))))
      (psubst (fun | 0 => .fst (.snd (.var 0)) | k + 1 => .var (k + 1)) G.saClass) := by
    have hGsa : IsClass.{u} (.decl τ :: Γ) G.saClass :=
      isClass_sigma (Or.inr (isClass_setPow (wfCtx_cons_decl (Or.inl hτ)) G.sorts))
        (Or.inl (hasType_sub_set_uncond hg1 hg2)) (by simp [isClassShape_setPow])
    have hτwSA : HasType.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ)
        (shift 1 0 τ) .setType := by simpa using hasType_weaken_decl hctxSA hτ
    have hGsa_sub : IsClass.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ)
        (psubst (fun | 0 => .fst (.snd (.var 0)) | k + 1 => .var (k + 1)) G.saClass) := by
      have h := isClass_weaken_mid_append (Δ₀ := [.decl (saTransformWF (.sigma τ γ)).saClass])
        (Δ := [.decl τ]) hctxSA hGsa
      simp only [numVars_cons_decl, numVars_nil, Nat.zero_add] at h
      have hs := isClass_subst0 (Or.inl hτwSA) hfstSndSA h
      rw [subst0_shift_at_one] at hs
      convert hs using 2; funext k; cases k <;> rfl
    have hstG := (wf_iff_wfStep (.expr _ _)).mp hGsa_sub.2.1
    have hp2 : HasType.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ)
        (.snd (.snd (.var 0)))
        (subst0 (.fst (.var 0)) (psubst (liftSub (fun
          | 0 => .fst (.snd (.var 0))
          | k + 1 => .var (k + 1))) (.sub G.sig G.ax))) := by
      have htw := wfExpr_subst0 hstG.1
        (by simpa [psubst_setPow] using hfstSA)
        (by rcases hstG.2 with h | h <;> exact h.2.1)
      refine ⟨hctxSA, hsndSndSA.2.1, htw, fun ρ hρ ↦ ?_⟩
      rw [eval_subst0_of_wf hstG.1
        (by simpa [psubst_setPow] using hfstSA)
        (by rcases hstG.2 with h | h <;> exact h.2.1) hρ]
      have hm := hρ.2; rw [eval_saTransformWF_saClass_eq] at hm
      have hEq := (eval_sa_equiv (.sigma τ γ) ρ.tail hσ.2.2).2 (ρ 0) hm
      have hm_sig := hsndSA_sub.2.2.2 ρ hρ
      simp [hcτ, hcγ, subst0_eq_psubst, eval_sub, bttMem_semSub] at hm_sig
      rw [psubst_sub, eval_sub, bttMem_semSub]
      have hss : eval (Env.cons (evalElem ρ (.fst (.var 0))) ρ)
          (psubst (liftSub (fun | 0 => .fst (.snd (.var 0)) | k + 1 => .var (k + 1))) G.sig) =
          eval (Env.cons (evalElem ρ (.fst (.var 0)))
            (Env.cons (evalElem ρ (.fst (.snd (.var 0)))) ρ.tail)) G.sig := by
        rw [eval_psubst_of_isTuple (by rintro (_ | _ | _) <;> simp)]
        congr 1; funext k; match k with
        | 0 => simp
        | 1 => simp
        | k + 2 => simp [Env.tail_at]
      have hsa_eq : eval (Env.cons (evalElem ρ (.snd (.snd (.var 0))))
          (Env.cons (evalElem ρ (.fst (.var 0))) ρ))
          (psubst (liftSub (liftSub (fun | 0 => .fst (.snd (.var 0)) | k + 1 => .var (k + 1))))
            G.ax) =
          eval (Env.cons (evalElem ρ (.snd (.snd (.var 0))))
            (Env.cons (evalElem ρ (.fst (.var 0)))
              (Env.cons (evalElem ρ (.fst (.snd (.var 0)))) ρ.tail))) G.ax := by
        rw [eval_psubst_of_isTuple (by rintro (_ | _ | _ | _) <;> simp)]
        congr 1; funext k; match k with
        | 0 | 1 => simp
        | 2 => simp
        | k + 3 => simp [Env.tail_at]
      have hmem_ss := hsndSndSA.2.2.2 ρ hρ
      have hss_eq : eval ρ (subst0 (.fst (.snd (.var 0)))
          (psubst (liftSub (fun | 0 => .fst (.var 0) | k + 1 => .var k))
            (shift 1 2 (swap01 G.sig)))) =
          eval (Env.cons (evalElem ρ (.fst (.var 0)))
            (Env.cons (evalElem ρ (.fst (.snd (.var 0)))) ρ.tail)) G.sig := by
        have hcmp : subst0 (.fst (.snd (.var 0)))
            (psubst (liftSub (fun | 0 => .fst (.var 0) | k + 1 => .var k))
              (shift 1 2 (swap01 G.sig))) =
            psubst (fun
              | 0 => .fst (.var 0) | 1 => .fst (.snd (.var 0))
              | k + 2 => .var (k + 1)) G.sig := by
          change psubst _ (psubst _ (shift 1 2 (psubst _ G.sig))) = _
          rw [shift_eq_psubst, psubst_comp, psubst_comp, psubst_comp]
          congr 1; funext k; match k with
          | 0 => rfl
          | 1 => rfl
          | k + 2 => simp
        rw [hcmp, eval_psubst_of_isTuple (by rintro (_ | _ | _) <;> simp)]
        congr 1; funext k; match k with
        | 0 => simp
        | 1 => simp
        | k + 2 => simp [Env.tail_at]
      rw [hss_eq] at hmem_ss
      refine ⟨by rw [hss]; exact hmem_ss, ?_⟩
      rw [hsa_eq]
      have heq_env : (fun k ↦ evalElem (Env.cons (evalElem ρ (.snd (.var 0)))
          (Env.cons (evalElem ρ (.fst (.var 0))) ρ.tail))
          (match k with
            | 0 => .snd (.var 0) | 1 => .var 1 | 2 => .fst (.var 0)
            | k + 3 => .var (k + 2))) =
          Env.cons (evalElem ρ (.snd (.snd (.var 0))))
            (Env.cons (evalElem ρ (.fst (.var 0)))
              (Env.cons (evalElem ρ (.fst (.snd (.var 0)))) ρ.tail)) := by
        funext k; match k with
        | 0 => simp
        | 1 => simp
        | 2 => simp
        | k + 3 => simp [Env.tail_at]
      have hax_ev' : eval (Env.cons (evalElem ρ (.snd (.var 0)))
          (Env.cons (evalElem ρ (.fst (.var 0))) ρ.tail))
          (psubst (fun
            | 0 => .snd (.var 0) | 1 => .var 1 | 2 => .fst (.var 0)
            | k + 3 => .var (k + 2)) G.ax) = .elem (valBool true) := by
        have h0 := hρ.2
        simp only [saTransformWF_sigma_false_true hcτ hcγ, eval_saClass, eval_sub,
          bttMem_semSigma, bttMem_semSub] at h0
        obtain ⟨a, b, hab, _, _, hax0⟩ := h0
        have ha : evalElem ρ (.fst (.var 0)) = a := by
          simp [hab]
        have hb : evalElem ρ (.snd (.var 0)) = b := by
          simp [hab]
        rwa [ha, hb]
      rw [eval_psubst_of_isTuple (by rintro (_ | _ | _ | _) <;> simp)] at hax_ev'
      rwa [heq_env] at hax_ev'
    exact hasType_pair hstG.1 hstG.2
      (by simpa [psubst_setPow] using hfstSA) hp2
  have hM := hasType_psubst2 (Δ := [.decl (saTransformWF (.sigma τ γ)).saClass]) (d := 1) rfl hctxSA
    (Or.inl hτ) (Or.inr (isClass_sigma
      (Or.inr (isClass_setPow (wfCtx_cons_decl (Or.inl hτ)) G.sorts))
      (Or.inl (hasType_sub_set_uncond hg1 hg2)) (by simp [isClassShape_setPow])))
    hfstSndSA (hasType_psubst_ty_congr (fun k ↦ by cases k <;> rfl) hGsa_in) hg4
  rw [List.cons_append, List.nil_append] at hM
  have hM := hasType_psubst_ty_congr
    (g := fun
      | 0 => .pair (.fst (.var 0)) (.snd (.snd (.var 0)))
      | 1 => .fst (.snd (.var 0)) | k + 2 => .var (k + 1))
    (fun k ↦ by match k with | 0 | 1 | _ + 2 => rfl) hM
  have hM_ty : psubst (fun
      | 0 => .pair (.fst (.var 0)) (.snd (.snd (.var 0)))
      | 1 => .fst (.snd (.var 0)) | k + 2 => .var (k + 1)) (shift 1 0 γ) =
      subst0 (.fst (.snd (.var 0))) (shift 1 1 γ) := by
    rw [psubst_shift_one, subst0_shift_at_one]; congr 1; funext k; cases k <;> rfl
  rw [hM_ty] at hM
  have hfrom : HasType.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ)
      (.pair (.fst (.snd (.var 0)))
        (psubst (fun
          | 0 => .pair (.fst (.var 0)) (.snd (.snd (.var 0)))
          | 1 => .fst (.snd (.var 0)) | k + 2 => .var (k + 1)) G.fromSA))
      (shift 1 0 (.sigma τ γ)) := by
    have hτ1' : HasType.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ)
        (shift 1 0 τ) .setType := by simpa using hasType_weaken_decl hctxSA hτ
    have hγ1' : IsClass.{u} (.decl (shift 1 0 τ) ::
        .decl (saTransformWF (.sigma τ γ)).saClass :: Γ) (shift 1 1 γ) := by
      simpa using isClass_weaken_mid_decl (Δ := [.decl τ]) hctxSA hγ
    have hM' : HasType.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ)
        (psubst (fun
          | 0 => .pair (.fst (.var 0)) (.snd (.snd (.var 0)))
          | 1 => .fst (.snd (.var 0)) | k + 2 => .var (k + 1)) G.fromSA)
        (subst0 (.fst (.snd (.var 0))) (shift 1 1 γ)) :=
      hasType_psubst_congr (fun k ↦ by match k with | 0 | 1 | _ + 2 => rfl) hM
    simpa using hasType_pair (Or.inl hτ1') (Or.inr hγ1') hfstSndSA hM'
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hcτ, hcγ] using hsig'
  · rw [saTransformWF_sigma_false_true hcτ hcγ]
    exact hasType_psubst_congr (fun k ↦ by match k with | 0 | 1 | 2 | _ + 3 => rfl) hax'
  · rw [saTransformWF_sigma_false_true hcτ hcγ] at hto ⊢
    convert hto; all_goals (rename_i k; rcases k with _ | _ | _ | _ <;> rfl)
  · rw [saTransformWF_sigma_false_true hcτ hcγ] at hfrom ⊢
    convert hfrom; rename_i k; rcases k with _ | _ | _ | _ <;> rfl

/-- Class-set `Σ` step of Lemma 1 (`main.tex:651-658`). -/
theorem saTransformWF_wf_sigma_cls_set {Γ : Ctx} {τ γ : Expr}
    (hσ : IsClass.{u} Γ (.sigma τ γ))
    (hcτ : isClassShape τ = true) (hcγ : isClassShape γ = false)
    (hτ : IsClass.{u} Γ τ) (hγ : HasType.{u} (.decl τ :: Γ) γ .setType)
    (ihτ : SATransformWFProp.{u} Γ τ) :
    SATransformWFProp.{u} Γ (.sigma τ γ) := by
  obtain ⟨ht1, ht2, ht3, ht4⟩ := ihτ
  set T := saTransformWF τ
  have hPn := isClass_setPow hσ.1 T.sorts
  have hsigT : HasType.{u} (.decl (setPow T.sorts) :: Γ) (.sub T.sig T.ax) .setType :=
    hasType_sub_set_uncond ht1 ht2
  have hTsa : IsClass.{u} Γ T.saClass :=
    isClass_sigma (Or.inr hPn) (Or.inl hsigT) (by simp [isClassShape_setPow])
  let Δ₂ : Ctx := [.decl (.sub T.sig T.ax), .decl (setPow T.sorts)]
  have hctx₂ : WfCtx.{u} (Δ₂ ++ Γ) := wfCtx_cons_decl (Or.inl hsigT)
  have hv1 : HasType.{u} (Δ₂ ++ Γ) (.var 1) (setPow T.sorts) :=
    hasType_var_of_lookupVar hctx₂ (by simp [Δ₂, shift_setPow])
  have hv0 : HasType.{u} (Δ₂ ++ Γ) (.var 0) (shift 1 0 (.sub T.sig T.ax)) :=
    hasType_var_zero (Or.inl hsigT)
  have hTsa2 := isClass_weaken_append hctx₂ hTsa
  have hstepSA2 := (wf_iff_wfStep (.expr (Δ₂ ++ Γ) (shift 2 0 T.saClass))).mp hTsa2.2.1
  have hpair : HasType.{u} (Δ₂ ++ Γ) (.pair (.var 1) (.var 0)) (shift 2 0 T.saClass) := by
    rw [shift_sigma, shift_setPow] at hstepSA2 ⊢
    refine hasType_pair hstepSA2.1 hstepSA2.2 hv1 ?_
    rw [Nat.zero_add, subst0_var1_shift21]; exact hv0
  have hxτ : HasType.{u} (Δ₂ ++ Γ)
      (psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2)) T.fromSA)
      (shift 2 0 τ) := by
    have h := hasType_psubst1 (Δ := Δ₂) (d := 2) rfl hctx₂ (Or.inr hTsa) hpair ht4
    rw [psubst1_shift_one] at h
    exact hasType_psubst_congr (fun k ↦ by cases k <;> rfl) h
  have hγ' : HasType.{u} (Δ₂ ++ Γ)
      (psubst (fun
        | 0 => psubst (fun
        | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2)) T.fromSA
        | k + 1 => .var (k + 2)) γ) .setType := by
    have h := hasType_psubst1 (Δ := Δ₂) (d := 2) rfl hctx₂ (Or.inr hτ) hxτ hγ
    change HasType _ _ .setType at h
    exact hasType_psubst_congr (fun k ↦ by cases k <;> rfl) h
  have hsig' : HasType.{u} (.decl (setPow T.sorts) :: Γ)
      (.sigma (.sub T.sig T.ax)
        (psubst (fun
          | 0 => psubst (fun
          | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2)) T.fromSA
          | k + 1 => .var (k + 2)) γ)) .setType := by
    refine hasType_sigma_set hsigT hγ' (isClassShape_saTransformWF_sig τ) ?_
    have hxf : isClassShape (psubst (fun
        | 0 => .pair (.var 1) (.var 0)
        | k + 1 => .var (k + 2)) T.fromSA) = false := by
      rw [isClassShape_psubst (by rintro (_ | _) <;> rfl)]
      exact isClassShape_saTransformWF_fromSA τ
    rw [isClassShape_psubst (fun k ↦ by cases k with | zero => exact hxf | succ _ => rfl), hcγ]
  let Δax : Ctx := [.decl (.sigma (.sub T.sig T.ax)
    (psubst (fun
      | 0 => psubst (fun
      | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2)) T.fromSA
      | k + 1 => .var (k + 2)) γ)), .decl (setPow T.sorts)]
  have hctxax : WfCtx.{u} (Δax ++ Γ) := wfCtx_cons_decl (Or.inl hsig')
  have hv0ax := hasType_var_zero (Or.inl hsig')
  have hsig'1 := hasType_weaken_decl hctxax hsig'
  have hstSig := (wf_iff_wfStep (.expr _ _)).mp hsig'1.2.1
  have hfstax_sub : HasType.{u} (Δax ++ Γ) (.fst (.var 0)) (shift 1 0 (.sub T.sig T.ax)) :=
    hasType_fst hstSig.1 hstSig.2 (by simpa [Δax] using hv0ax)
  have hfstax : HasType.{u} (Δax ++ Γ) (.fst (.var 0))
      (psubst (fun | 0 => .var 1 | k + 1 => .var (k + 2)) T.sig) := by
    have hsub := hasType_sub_elim_wf hfstax_sub
    have heq : shift 1 0 T.sig = psubst (fun | 0 => .var 1 | k + 1 => .var (k + 2)) T.sig := by
      rw [shift_eq_psubst]; congr 1; funext k; cases k <;> simp
    simpa [← heq] using hsub
  have hv1ax : HasType.{u} (Δax ++ Γ) (.var 1) (setPow T.sorts) :=
    hasType_var_of_lookupVar hctxax (by simp [Δax, shift_setPow])
  have hax' : HasType.{u} (Δax ++ Γ)
      (psubst (fun | 0 => .fst (.var 0) | 1 => .var 1 | k + 2 => .var (k + 2)) T.ax)
      .boolType := by
    have h := hasType_psubst2 (Δ := Δax) (d := 2) rfl hctxax (Or.inr hPn) (Or.inl ht1)
      (by simpa [shift_setPow] using hv1ax)
      (hasType_psubst_ty_congr (fun k ↦ by cases k <;> rfl) hfstax) ht2
    change HasType _ _ .boolType at h
    exact hasType_psubst_congr (fun k ↦ by match k with | 0 | 1 | _ + 2 => rfl) h
  have hT'sa : IsClass.{u} Γ (saTransformWF (.sigma τ γ)).saClass := by
    rw [saTransformWF_sigma_true_false hcτ hcγ]
    exact isClass_sigma (Or.inr hPn) (Or.inl (hasType_sub_set_uncond hsig' hax'))
      (by simp [isClassShape_setPow])
  -- toSA
  obtain ⟨hctxσ, hv0σ⟩ := wfCtx_and_var0_sigma hσ
  have hτ1 := isClass_weaken_decl hctxσ hτ
  have hγ1 : HasType.{u} (.decl (shift 1 0 τ) :: .decl (.sigma τ γ) :: Γ)
      (shift 1 1 γ) .setType := by
    simpa using hasType_weaken_mid_decl (Δ := [.decl τ]) hctxσ hγ
  have hfstσ : HasType.{u} (.decl (.sigma τ γ) :: Γ) (.fst (.var 0)) (shift 1 0 τ) :=
    hasType_fst (Or.inr hτ1) (Or.inl hγ1) hv0σ
  have hsndσ : HasType.{u} (.decl (.sigma τ γ) :: Γ) (.snd (.var 0))
      (subst0 (.fst (.var 0)) (shift 1 1 γ)) :=
    hasType_snd (Or.inr hτ1) (Or.inl hγ1) hv0σ
  have hW : HasType.{u} (.decl (.sigma τ γ) :: Γ)
      (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) T.toSA)
      (shift 1 0 T.saClass) := by
    have h := hasType_psubst1 (Δ := [.decl (.sigma τ γ)]) (d := 1) rfl hctxσ (Or.inr hτ) hfstσ ht3
    rw [List.cons_append, List.nil_append, psubst1_shift_one] at h
    exact hasType_psubst_congr (fun k ↦ by cases k <;> rfl) h
  have hTsa1 := isClass_weaken_decl hctxσ hTsa
  have hstW := (wf_iff_wfStep (.expr _ _)).mp hTsa1.2.1
  have hfstW : HasType.{u} (.decl (.sigma τ γ) :: Γ)
      (.fst (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) T.toSA))
      (setPow T.sorts) := by
    simpa [shift_setPow] using hasType_fst hstW.1 hstW.2 hW
  have hsndW := hasType_snd hstW.1 hstW.2 hW
  have hT'sa1 := isClass_weaken_decl hctxσ hT'sa
  have hstT' := (wf_iff_wfStep (.expr _ _)).mp hT'sa1.2.1
  have hto : HasType.{u} (.decl (.sigma τ γ) :: Γ)
      (.pair (.fst (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) T.toSA))
        (.pair (.snd (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) T.toSA))
          (.snd (.var 0))))
      (shift 1 0 (saTransformWF (.sigma τ γ)).saClass) := by
    have hpairWf : WfExpr.{u} (.decl (.sigma τ γ) :: Γ)
        (.pair (.snd (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) T.toSA))
          (.snd (.var 0))) := by
      have hsndW_ty : HasType.{u} (.decl (.sigma τ γ) :: Γ)
          (.snd (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) T.toSA))
          (subst0 (.fst (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) T.toSA))
            (shift 1 1 (.sub T.sig T.ax))) := hsndW
      have hdom : HasType.{u} (.decl (.sigma τ γ) :: Γ)
          (subst0 (.fst (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) T.toSA))
            (shift 1 1 (.sub T.sig T.ax))) .setType := by
        have h := hasType_subst0 hstW.1
          (by simpa [shift_setPow] using hfstW)
          (by
            rcases hstW.2 with h | h
            · exact h
            · exfalso; have hc := h.2.2
              simp [T, isClassShape_shift, isClassShape_saTransformWF_sig] at hc)
        simpa [subst0_eq_psubst] using h
      have hcod : HasType.{u} (.decl (subst0 (.fst (psubst (fun
          | 0 => .fst (.var 0)
          | k + 1 => .var (k + 1)) T.toSA)) (shift 1 1 (.sub T.sig T.ax))) ::
          .decl (.sigma τ γ) :: Γ)
          (shift 1 0 (subst0 (.fst (.var 0)) (shift 1 1 γ))) .setType := by
        have hctx2' := wfCtx_cons_decl (Or.inl hdom)
        have hγsub : HasType.{u} (.decl (.sigma τ γ) :: Γ)
            (subst0 (.fst (.var 0)) (shift 1 1 γ)) .setType := by
          simpa [subst0_eq_psubst] using hasType_subst0 (Or.inr hτ1) hfstσ hγ1
        simpa using hasType_weaken_decl hctx2' hγsub
      exact (hasType_pair (Or.inl hdom) (Or.inl hcod) hsndW_ty
        (by simpa [subst0_eq_psubst, psubst_shift_one, psubst_var] using hsndσ)).2.1
    simp only [saTransformWF_sigma_true_false hcτ hcγ, shift_saClass] at hstT' ⊢
    have htw := wfExpr_subst0 hstT'.1 hfstW (by rcases hstT'.2 with h | h <;> exact h.2.1)
    have hp2 : HasType.{u} (.decl (.sigma τ γ) :: Γ)
        (.pair (.snd (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) T.toSA))
          (.snd (.var 0)))
        (subst0 (.fst (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) T.toSA))
          (shift 1 1 (.sub (.sigma (.sub T.sig T.ax) (psubst (fun
            | 0 => psubst (fun
            | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2)) T.fromSA
            | k + 1 => .var (k + 2)) γ))
            (psubst (fun | 0 => .fst (.var 0) | 1 => .var 1 | k + 2 => .var (k + 2))
              T.ax)))) := by
      refine ⟨hctxσ, hpairWf, htw, fun ρ hρ ↦ ?_⟩
      rw [eval_subst0_of_wf hstT'.1 hfstW (by rcases hstT'.2 with h | h <;> exact h.2.1) hρ]
      have hEq := (eval_sa_equiv (.sigma τ γ) ρ.tail hσ.2.2).1 (ρ 0) hρ.2
      have hm := hEq.1
      rw [← eval_saTransformWF_saClass_eq] at hm
      have hcore := saTransformWF_eq_core τ
      simp only [saTransform_sigma_true_false hcτ hcγ, saTransformWF_sigma_true_false hcτ hcγ,
        eval_saClass, ← hcore.2.1, Env.cons_self_tail, bttMem_semSigma] at hm
      obtain ⟨a, b, hab, _, hb⟩ := hm
      have ha : a = evalElem ρ (.fst (psubst (fun
          | 0 => .fst (.var 0)
          | k + 1 => .var (k + 1)) T.toSA)) := by
        have := congrArg fstVal hab
        simp only [fstVal_valPair] at this
        refine this.symm.trans ?_
        simp only [T, evalElem_eq_toElem, eval_fst, eval_pair, SemVal.toElem_elem, fstVal_valPair]
        exact congrArg (fun f ↦ fstVal (eval ρ (psubst f (saTransformWF τ).toSA)).toElem)
          (funext fun k ↦ by cases k <;> rfl)
      have hb_eq : b = evalElem ρ (.pair (.snd (psubst (fun
          | 0 => .fst (.var 0)
          | k + 1 => .var (k + 1)) T.toSA)) (.snd (.var 0))) := by
        have := congrArg sndVal hab
        simp only [sndVal_valPair] at this
        refine this.symm.trans ?_
        simp only [T, evalElem_eq_toElem, eval_snd, eval_pair, SemVal.toElem_elem, sndVal_valPair]
        exact congrArg (fun f ↦ valPair (sndVal (eval ρ (psubst f (saTransformWF τ).toSA)).toElem)
          (sndVal (eval ρ (.var 0)).toElem)) (funext fun k ↦ by cases k <;> rfl)
      rw [← ha, ← hb_eq]
      have hev_sh : eval (Env.cons a ρ) (shift 1 1 (.sub (.sigma (.sub T.sig T.ax)
            (psubst (fun
              | 0 => psubst (fun
                | 0 => .pair (.var 1) (.var 0)
                | k + 1 => .var (k + 2)) T.fromSA
              | k + 1 => .var (k + 2)) γ))
            (psubst (fun | 0 => .fst (.var 0) | 1 => .var 1 | k + 2 => .var (k + 2)) T.ax))) =
          eval (Env.cons a ρ.tail) (.sub (.sigma (.sub T.sig T.ax)
            (psubst (fun
              | 0 => psubst (fun
                | 0 => .pair (.var 1) (.var 0)
                | k + 1 => .var (k + 2)) T.fromSA
              | k + 1 => .var (k + 2)) γ))
            (psubst (fun | 0 => .fst (.var 0) | 1 => .var 1 | k + 2 => .var (k + 2)) T.ax)) := by
        rw [eval_shift_one_eq_dropAt]; congr 1; funext i; cases i <;> simp [Env.dropAt_at,
          Env.tail_at]
      rwa [hev_sh]
    exact hasType_pair hstT'.1 hstT'.2 hfstW hp2
  -- fromSA
  have hctxSA := wfCtx_cons_decl (Or.inr hT'sa)
  have hv0SA := hasType_var_zero (Or.inr hT'sa)
  have hT'sa1' := isClass_weaken_decl hctxSA hT'sa
  have hstSA' := (wf_iff_wfStep (.expr _ _)).mp hT'sa1'.2.1
  have hfstSA : HasType.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ)
      (.fst (.var 0)) (setPow T.sorts) := by
    simpa [hcτ, hcγ, shift_setPow] using
      hasType_fst hstSA'.1 hstSA'.2 hv0SA
  have hsndSA_sub := hasType_snd hstSA'.1 hstSA'.2 hv0SA
  have hsndSA : HasType.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ) (.snd (.var 0))
      (.sigma (subst0 (.fst (.var 0)) (shift 1 1 (.sub T.sig T.ax)))
        (psubst (liftSub (fun | 0 => .fst (.var 0) | k + 1 => .var k))
          (shift 1 2 (psubst (fun
            | 0 => psubst (fun | 0 => .pair (.var 1) (.var 0) | k + 1 => .var (k + 2)) T.fromSA
            | k + 1 => .var (k + 2)) γ)))) := by
    convert hasType_sub_elim_wf hsndSA_sub using 1
    simp only [saTransformWF_sigma_true_false hcτ hcγ, shift_sigma, shift_sub]; rfl
  have hsndStep := (wf_iff_wfStep (.expr _ _)).mp hsndSA.2.2.1
  have hfstSndSA := hasType_fst hsndStep.1 hsndStep.2 hsndSA
  have hsndSndSA := hasType_snd hsndStep.1 hsndStep.2 hsndSA
  have hTsa_SA := isClass_weaken_decl hctxSA hTsa
  have hstTsa_SA := (wf_iff_wfStep (.expr _ _)).mp hTsa_SA.2.1
  have hpairSA : HasType.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ)
      (.pair (.fst (.var 0)) (.fst (.snd (.var 0)))) (shift 1 0 T.saClass) :=
    hasType_pair hstTsa_SA.1 hstTsa_SA.2
      (by simpa [shift_setPow] using hfstSA)
      (by simpa using hfstSndSA)
  have hN₁ : HasType.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ)
      (psubst (fun
        | 0 => .pair (.fst (.var 0)) (.fst (.snd (.var 0)))
        | k + 1 => .var (k + 1)) T.fromSA) (shift 1 0 τ) := by
    have h := hasType_psubst1 (Δ := [.decl (saTransformWF (.sigma τ γ)).saClass]) (d := 1) rfl
      hctxSA (Or.inr hTsa) hpairSA ht4
    rw [List.cons_append, List.nil_append, psubst1_shift_one] at h
    exact hasType_psubst_congr (fun k ↦ by cases k <;> rfl) h
  have hτ1' := isClass_weaken_decl hctxSA hτ
  have hγ1' : HasType.{u} (.decl (shift 1 0 τ) ::
      .decl (saTransformWF (.sigma τ γ)).saClass :: Γ) (shift 1 1 γ) .setType := by
    simpa using hasType_weaken_mid_decl (Δ := [.decl τ]) hctxSA hγ
  have hfrom : HasType.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ)
      (.pair (psubst (fun
        | 0 => .pair (.fst (.var 0)) (.fst (.snd (.var 0)))
        | k + 1 => .var (k + 1)) T.fromSA) (.snd (.snd (.var 0))))
      (shift 1 0 (.sigma τ γ)) := by
    have hsndSndSA' : HasType.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ)
        (.snd (.snd (.var 0)))
        (subst0 (psubst (fun
          | 0 => .pair (.fst (.var 0)) (.fst (.snd (.var 0)))
          | k + 1 => .var (k + 1)) T.fromSA) (shift 1 1 γ)) := by
      refine ⟨hctxSA, hsndSndSA.2.1,
        wfExpr_subst0 (Or.inr hτ1') hN₁ hγ1'.2.1, fun ρ hρ ↦ ?_⟩
      rw [eval_subst0_of_wf (Or.inr hτ1') hN₁ hγ1'.2.1 hρ]
      have hEq := (eval_sa_equiv (.sigma τ γ) ρ.tail hσ.2.2).2 (ρ 0)
        (eval_saTransformWF_saClass_eq (.sigma τ γ) ρ.tail ▸ hρ.2)
      have hm := hEq.1
      rw [eval_sigma, bttMem_semSigma] at hm
      obtain ⟨a, b, hab, _, hb⟩ := hm
      have hcore := saTransformWF_eq_core τ
      simp only [saTransform_sigma_true_false hcτ hcγ, ← hcore.2.2, Env.cons_self_tail,
        evalElem_pair, evalElem_snd, evalElem_var] at hab
      have ha : a = evalElem ρ (psubst (fun
          | 0 => .pair (.fst (.var 0)) (.fst (.snd (.var 0)))
          | k + 1 => .var (k + 1)) T.fromSA) := by
        have hfst := congrArg fstVal hab
        simp only [fstVal_valPair] at hfst
        refine hfst.symm.trans ?_
        simp only [T, evalElem_eq_toElem]
        exact congrArg (fun f ↦ (eval ρ (psubst f (saTransformWF τ).fromSA)).toElem)
          (funext fun k ↦ by cases k <;> rfl)
      have hbeq : b = evalElem ρ (.snd (.snd (.var 0))) := by
        have hsnd := congrArg sndVal hab
        simpa [sndVal_valPair] using hsnd.symm
      have hev_sh : eval (Env.cons a ρ) (shift 1 1 γ) = eval (Env.cons a ρ.tail) γ := by
        rw [eval_shift_one_eq_dropAt]; congr 1; funext i; cases i <;> simp [Env.dropAt_at,
          Env.tail_at]
      rwa [← ha, hev_sh, ← hbeq]
    simpa using hasType_pair (Or.inr hτ1') (Or.inl hγ1') hN₁ hsndSndSA'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [saTransformWF_sigma_true_false hcτ hcγ]
    convert hsig'; rename_i k; rcases k with _ | _ | _ | _ <;> rfl
  · rw [saTransformWF_sigma_true_false hcτ hcγ]
    convert hax'
    all_goals
      first
      | (rename_i k; rcases k with _ | _ | _ | _ <;> rfl)
      | rfl
  · rw [saTransformWF_sigma_true_false hcτ hcγ] at hto ⊢
    convert hto; all_goals (rename_i k; rcases k with _ | _ | _ | _ <;> rfl)
  · rw [saTransformWF_sigma_true_false hcτ hcγ] at hfrom ⊢
    convert hfrom; rename_i k; rcases k with _ | _ | _ | _ <;> rfl

/-- Class-class `Σ` step of Lemma 1 (`main.tex:668-685`). -/
theorem saTransformWF_wf_sigma_cls_cls {Γ : Ctx} {τ γ : Expr}
    (hσ : IsClass.{u} Γ (.sigma τ γ))
    (hcτ : isClassShape τ = true) (hcγ : isClassShape γ = true)
    (hτ : IsClass.{u} Γ τ) (hγ : IsClass.{u} (.decl τ :: Γ) γ)
    (ihτ : SATransformWFProp.{u} Γ τ)
    (ihγ : SATransformWFProp.{u} (.decl τ :: Γ) γ) :
    SATransformWFProp.{u} Γ (.sigma τ γ) := by
  obtain ⟨ht1, ht2, ht3, ht4⟩ := ihτ
  obtain ⟨hg1, hg2, hg3, hg4⟩ := ihγ
  set T := saTransformWF τ
  set G := saTransformWF γ
  let n := T.sorts
  let m := G.sorts
  have hPn := isClass_setPow hσ.1 n
  have hPm := isClass_setPow hσ.1 m
  have hPnm := isClass_setPow hσ.1 (n + m + 1)
  have hctxPnm := wfCtx_cons_decl (Or.inr hPnm)
  have hTsa : IsClass.{u} Γ T.saClass :=
    isClass_sigma (Or.inr hPn) (Or.inl (hasType_sub_set_uncond ht1 ht2))
      (by simp [isClassShape_setPow])
  have hGsa : IsClass.{u} (.decl τ :: Γ) G.saClass :=
    isClass_sigma (Or.inr (isClass_setPow (wfCtx_cons_decl (Or.inr hτ)) m))
      (Or.inl (hasType_sub_set_uncond hg1 hg2)) (by simp [isClassShape_setPow])
  -- s₁' : Set in .decl (setPow (n+m+1)) :: Γ
  have hv0nm : HasType.{u} (.decl (setPow (n + m + 1)) :: Γ) (.var 0) (setPow (n + m + 1)) := by
    simpa only [shift_setPow] using hasType_var_zero (Or.inr hPnm)
  have hα₀ : HasType.{u} (.decl (setPow (n + m + 1)) :: Γ)
      (splitSortsLeft n (.var 0)) (setPow n) := hasType_splitSortsLeft n m hv0nm
  let s₁' := psubst (fun | 0 => splitSortsLeft n (.var 0) | k + 1 => .var (k + 1)) T.sig
  have hs₁' : HasType.{u} (.decl (setPow (n + m + 1)) :: Γ) s₁' .setType := by
    have h := hasType_psubst1 (Δ := [.decl (setPow (n + m + 1))]) (d := 1) rfl hctxPnm (Or.inr hPn)
      (by simpa [shift_setPow] using hα₀) ht1
    rw [List.cons_append, List.nil_append] at h
    change HasType _ _ .setType at h
    exact hasType_psubst_congr (fun k ↦ by cases k <;> rfl) h
  -- Φ₁' : Bool in .decl s₁' :: .decl (setPow (n+m+1)) :: Γ
  let Δs1 : Ctx := [.decl s₁', .decl (setPow (n + m + 1))]
  have hctxs1 : WfCtx.{u} (Δs1 ++ Γ) := wfCtx_cons_decl (Or.inl hs₁')
  have hv1s1 : HasType.{u} (Δs1 ++ Γ) (.var 1) (setPow (n + m + 1)) :=
    hasType_var_of_lookupVar hctxs1 (by simp [Δs1, shift_setPow])
  have hα₁_s1 : HasType.{u} (Δs1 ++ Γ) (splitSortsLeft n (.var 1)) (setPow n) :=
    hasType_splitSortsLeft n m hv1s1
  have hv0s1 : HasType.{u} (Δs1 ++ Γ) (.var 0)
      (psubst (fun | 0 => splitSortsLeft n (.var 1) | k + 1 => .var (k + 2)) T.sig) := by
    have h := hasType_var_zero (Or.inl hs₁')
    have heq : shift 1 0 s₁' =
        psubst (fun | 0 => splitSortsLeft n (.var 1) | k + 1 => .var (k + 2)) T.sig := by
      simp only [s₁', shift_one_psubst]
      congr 1; funext k; cases k with
      | zero => simp [shift_splitSortsLeft]
      | succ k => simp
    rwa [heq] at h
  let Φ₁' := psubst (fun
    | 0 => .var 0 | 1 => splitSortsLeft n (.var 1)
    | k + 2 => .var (k + 2)) T.ax
  have hΦ₁' : HasType.{u} (Δs1 ++ Γ) Φ₁' .boolType := by
    have h := hasType_psubst2 (Δ := Δs1) (d := 2) rfl hctxs1 (Or.inr hPn) (Or.inl ht1)
      (by simpa [shift_setPow] using hα₁_s1)
      (hasType_psubst_ty_congr (fun k ↦ by cases k <;> rfl) hv0s1) ht2
    change HasType _ _ .boolType at h
    exact hasType_psubst_congr (fun k ↦ by match k with | 0 | 1 | _ + 2 => rfl) h
  have hsub1 : HasType.{u} (.decl (setPow (n + m + 1)) :: Γ) (.sub s₁' Φ₁') .setType :=
    hasType_sub_set_uncond hs₁' hΦ₁'
  -- s₂' : Set in .decl (.sub s₁' Φ₁') :: .decl (setPow (n+m+1)) :: Γ
  let Δsub : Ctx := [.decl (.sub s₁' Φ₁'), .decl (setPow (n + m + 1))]
  have hctxsub : WfCtx.{u} (Δsub ++ Γ) := wfCtx_cons_decl (Or.inl hsub1)
  have hv1sub : HasType.{u} (Δsub ++ Γ) (.var 1) (setPow (n + m + 1)) :=
    hasType_var_of_lookupVar hctxsub (by simp [Δsub, shift_setPow])
  have hα₁_sub : HasType.{u} (Δsub ++ Γ) (splitSortsLeft n (.var 1)) (setPow n) :=
    hasType_splitSortsLeft n m hv1sub
  have hβ₁_sub : HasType.{u} (Δsub ++ Γ) (splitSortsRight n (.var 1)) (setPow m) :=
    hasType_splitSortsRight n m hv1sub
  have hv0sub : HasType.{u} (Δsub ++ Γ) (.var 0) (shift 1 0 (.sub s₁' Φ₁')) :=
    hasType_var_zero (Or.inl hsub1)
  have hTsa_sub := isClass_weaken_append hctxsub hTsa
  have hstTsa_sub := (wf_iff_wfStep (.expr _ _)).mp hTsa_sub.2.1
  have hpair_sub : HasType.{u} (Δsub ++ Γ)
      (.pair (splitSortsLeft n (.var 1)) (.var 0)) (shift 2 0 T.saClass) := by
    have heq : subst0 (splitSortsLeft n (.var 1)) (shift 2 1 (.sub T.sig T.ax)) =
        shift 1 0 (.sub s₁' Φ₁') := by
      rw [subst0_shift_at_one, shift_sub, psubst_sub]
      simp only [s₁', Φ₁', shift_one_psubst]
      congr 1
      · congr 1; funext k; cases k with
        | zero => simp [shift_splitSortsLeft]
        | succ k => simp
      · congr 1; funext k; match k with
        | 0 => simp
        | 1 => simp [shift_splitSortsLeft]
        | k + 2 => simp
    rw [show numVars Δsub = 2 from rfl, shift_sigma, shift_setPow] at hstTsa_sub
    rw [shift_sigma, shift_setPow]
    refine hasType_pair hstTsa_sub.1 hstTsa_sub.2 hα₁_sub ?_
    rwa [heq]
  let xw := psubst (fun
    | 0 => .pair (splitSortsLeft n (.var 1)) (.var 0)
    | k + 1 => .var (k + 2)) T.fromSA
  have hxw : HasType.{u} (Δsub ++ Γ) xw (shift 2 0 τ) := by
    have h := hasType_psubst1 (Δ := Δsub) (d := 2) rfl hctxsub (Or.inr hTsa) hpair_sub ht4
    rw [psubst1_shift_one] at h
    exact hasType_psubst_congr (fun k ↦ by cases k <;> rfl) h
  let s₂' := psubst (fun
    | 0 => splitSortsRight n (.var 1) | 1 => xw
    | k + 2 => .var (k + 2)) G.sig
  have hs₂' : HasType.{u} (Δsub ++ Γ) s₂' .setType := by
    have h := hasType_psubst2 (Δ := Δsub) (d := 2) rfl hctxsub (Or.inr hτ)
      (Or.inr (isClass_setPow (wfCtx_cons_decl (Or.inr hτ)) m))
      (by simpa using hxw) (by simpa [psubst_setPow] using hβ₁_sub) hg1
    change HasType _ _ .setType at h
    exact hasType_psubst_congr (fun k ↦ by match k with | 0 | 1 | _ + 2 => rfl) h
  have hsig' : HasType.{u} (.decl (setPow (n + m + 1)) :: Γ)
      (.sigma (.sub s₁' Φ₁') s₂') .setType := by
    refine hasType_sigma_set hsub1 hs₂' ?_ ?_
    · have hα0nc : isClassShape (splitSortsLeft n (.var 0)) = false := by cases n <;> rfl
      rw [isClassShape_sub,
        isClassShape_psubst (fun k ↦ by cases k with | zero => exact hα0nc | succ _ => rfl)]
      exact isClassShape_saTransformWF_sig τ
    · have hβ1nc : isClassShape (splitSortsRight n (.var 1)) = false := by
        have aux : ∀ k e, isClassShape e = false → isClassShape (splitSortsRight k e) = false := by
          intro k; induction k with
          | zero => intro _ _; rfl
          | succ k ih => intro e _; exact ih (.snd e) rfl
        exact aux _ _ rfl
      have hxwnc : isClassShape xw = false := by
        rw [isClassShape_psubst (by rintro (_ | _) <;> rfl)]
        exact isClassShape_saTransformWF_fromSA τ
      rw [isClassShape_psubst (fun k ↦ by
        match k with | 0 => exact hβ1nc | 1 => exact hxwnc | _ + 2 => rfl)]
      exact isClassShape_saTransformWF_sig γ
  -- ax' : Bool in .decl (.sigma (.sub s₁' Φ₁') s₂') :: .decl (setPow (n+m+1)) :: Γ
  let Δax : Ctx := [.decl (.sigma (.sub s₁' Φ₁') s₂'), .decl (setPow (n + m + 1))]
  have hctxax : WfCtx.{u} (Δax ++ Γ) := wfCtx_cons_decl (Or.inl hsig')
  have hv1ax : HasType.{u} (Δax ++ Γ) (.var 1) (setPow (n + m + 1)) :=
    hasType_var_of_lookupVar hctxax (by simp [Δax, shift_setPow])
  have hα₁_ax := hasType_splitSortsLeft n m hv1ax
  have hβ₁_ax := hasType_splitSortsRight n m hv1ax
  have hv0ax := hasType_var_zero (Or.inl hsig')
  have hsig'1 := hasType_weaken_decl hctxax hsig'
  have hstSig := (wf_iff_wfStep (.expr _ _)).mp hsig'1.2.1
  have hfstax_sub : HasType.{u} (Δax ++ Γ) (.fst (.var 0)) (shift 1 0 (.sub s₁' Φ₁')) :=
    hasType_fst hstSig.1 hstSig.2 (by simpa [Δax] using hv0ax)
  have hfstax : HasType.{u} (Δax ++ Γ) (.fst (.var 0))
      (psubst (fun | 0 => splitSortsLeft n (.var 1) | k + 1 => .var (k + 2)) T.sig) := by
    have hsub := hasType_sub_elim_wf hfstax_sub
    have heq : shift 1 0 s₁' =
        psubst (fun | 0 => splitSortsLeft n (.var 1) | k + 1 => .var (k + 2)) T.sig := by
      simp only [s₁', shift_one_psubst]
      congr 1; funext k; cases k with
      | zero => simp [shift_splitSortsLeft]
      | succ k => simp
    simpa [← heq] using hsub
  have hsndax := hasType_snd hstSig.1 hstSig.2 (by simpa [Δax] using hv0ax)
  have hΦ₁z : HasType.{u} (Δax ++ Γ)
      (psubst (fun
        | 0 => .fst (.var 0) | 1 => splitSortsLeft n (.var 1)
        | k + 2 => .var (k + 2)) T.ax) .boolType := by
    have h := hasType_psubst2 (Δ := Δax) (d := 2) rfl hctxax (Or.inr hPn) (Or.inl ht1)
      (by simpa [shift_setPow] using hα₁_ax)
      (hasType_psubst_ty_congr (fun k ↦ by cases k <;> rfl) hfstax) ht2
    change HasType _ _ .boolType at h
    exact hasType_psubst_congr (fun k ↦ by match k with | 0 | 1 | _ + 2 => rfl) h
  have hTsa_ax := isClass_weaken_append hctxax hTsa
  have hstTsa_ax := (wf_iff_wfStep (.expr _ _)).mp hTsa_ax.2.1
  have hpair_ax : HasType.{u} (Δax ++ Γ)
      (.pair (splitSortsLeft n (.var 1)) (.fst (.var 0))) (shift 2 0 T.saClass) := by
    have heq : subst0 (splitSortsLeft n (.var 1)) (shift 2 1 (.sub T.sig T.ax)) =
        shift 1 0 (.sub s₁' Φ₁') := by
      rw [subst0_shift_at_one, shift_sub, psubst_sub]
      simp only [s₁', Φ₁', shift_one_psubst]
      congr 1
      · congr 1; funext k; cases k with
        | zero => simp [shift_splitSortsLeft]
        | succ k => simp
      · congr 1; funext k; match k with
        | 0 => simp
        | 1 => simp [shift_splitSortsLeft]
        | k + 2 => simp
    rw [show numVars Δax = 2 from rfl, shift_sigma, shift_setPow] at hstTsa_ax
    rw [shift_sigma, shift_setPow]
    refine hasType_pair hstTsa_ax.1 hstTsa_ax.2 hα₁_ax ?_
    rwa [heq]
  let xz := psubst (fun
    | 0 => .pair (splitSortsLeft n (.var 1)) (.fst (.var 0))
    | k + 1 => .var (k + 2)) T.fromSA
  have hxz : HasType.{u} (Δax ++ Γ) xz (shift 2 0 τ) := by
    have h := hasType_psubst1 (Δ := Δax) (d := 2) rfl hctxax (Or.inr hTsa) hpair_ax ht4
    rw [psubst1_shift_one] at h
    exact hasType_psubst_congr (fun k ↦ by cases k <;> rfl) h
  have hsndax' : HasType.{u} (Δax ++ Γ) (.snd (.var 0))
      (psubst (fun
        | 0 => splitSortsRight n (.var 1) | 1 => xz
        | k + 2 => .var (k + 2)) G.sig) := by
    have heq : subst0 (.fst (.var 0)) (shift 1 1 s₂') =
        psubst (fun
          | 0 => splitSortsRight n (.var 1) | 1 => xz
          | k + 2 => .var (k + 2)) G.sig := by
      rw [subst0_shift_at_one]
      simp only [s₂', xw, xz, psubst_comp]
      congr 1; funext k; match k with
      | 0 => simp [psubst_splitSortsRight]
      | 1 =>
        simp only [psubst_comp]
        congr 1; funext j; cases j with
        | zero => simp [psubst_splitSortsLeft]
        | succ j => simp
      | k + 2 => simp
    rw [Nat.zero_add, heq] at hsndax
    exact hsndax
  have hΨ₂z : HasType.{u} (Δax ++ Γ)
      (psubst (fun
        | 0 => .snd (.var 0) | 1 => splitSortsRight n (.var 1) | 2 => xz
        | k + 3 => .var (k + 2)) G.ax) .boolType := by
    have h := hasType_psubst3 (Δ := Δax) (d := 2) rfl hctxax (Or.inr hτ)
      (Or.inr (isClass_setPow (wfCtx_cons_decl (Or.inr hτ)) m)) (Or.inl hg1)
      (by simpa using hxz) (by simpa [psubst_setPow] using hβ₁_ax)
      (hasType_psubst_ty_congr (fun k ↦ by match k with | 0 | 1 | _ + 2 => rfl) hsndax') hg2
    change HasType _ _ .boolType at h
    exact hasType_psubst_congr (fun k ↦ by match k with | 0 | 1 | 2 | _ + 3 => rfl) h
  have hax' := hasType_andE hΦ₁z hΨ₂z
  have hT'sa : IsClass.{u} Γ (saTransformWF (.sigma τ γ)).saClass := by
    rw [saTransformWF_sigma_true_true hcτ hcγ]
    exact isClass_sigma (Or.inr hPnm) (Or.inl (hasType_sub_set_uncond hsig' hax'))
      (by simp [isClassShape_setPow])
  -- toSA
  obtain ⟨hctxσ, hv0σ⟩ := wfCtx_and_var0_sigma hσ
  have hτ1 := isClass_weaken_decl hctxσ hτ
  have hγ1 : IsClass.{u} (.decl (shift 1 0 τ) :: .decl (.sigma τ γ) :: Γ) (shift 1 1 γ) := by
    simpa using isClass_weaken_mid_decl (Δ := [.decl τ]) hctxσ hγ
  have hfstσ := hasType_fst (Or.inr hτ1) (Or.inr hγ1) hv0σ
  have hsndσ : HasType.{u} (.decl (.sigma τ γ) :: Γ) (.snd (.var 0))
      (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) γ) := by
    have h := hasType_snd (Or.inr hτ1) (Or.inr hγ1) hv0σ
    rw [subst0_shift_at_one] at h
    exact hasType_psubst_ty_congr (fun k ↦ by cases k <;> rfl) h
  have hW₁ : HasType.{u} (.decl (.sigma τ γ) :: Γ)
      (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) T.toSA)
      (shift 1 0 T.saClass) := by
    have h := hasType_psubst1 (Δ := [.decl (.sigma τ γ)]) (d := 1) rfl hctxσ (Or.inr hτ) hfstσ ht3
    rw [List.cons_append, List.nil_append, psubst1_shift_one] at h
    exact hasType_psubst_congr (fun k ↦ by cases k <;> rfl) h
  have hW₂ := hasType_psubst2 (Δ := [.decl (.sigma τ γ)]) (d := 1) rfl hctxσ (Or.inr hτ) (Or.inr hγ)
    hfstσ (hasType_psubst_ty_congr (fun k ↦ by cases k <;> rfl) hsndσ) hg3
  rw [List.cons_append, List.nil_append] at hW₂
  have hTsa1 := isClass_weaken_decl hctxσ hTsa
  have hstW1 := (wf_iff_wfStep (.expr _ _)).mp hTsa1.2.1
  have hfstW₁ : HasType.{u} (.decl (.sigma τ γ) :: Γ)
      (.fst (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) T.toSA))
      (setPow n) := by
    simpa [shift_setPow] using hasType_fst hstW1.1 hstW1.2 hW₁
  have hsndW₁ := hasType_snd hstW1.1 hstW1.2 hW₁
  have hstW2 := (wf_iff_wfStep (.expr _ _)).mp hW₂.2.2.1
  have hfstW₂ : HasType.{u} (.decl (.sigma τ γ) :: Γ)
      (.fst (psubst (fun
        | 0 => .snd (.var 0) | 1 => .fst (.var 0)
        | k + 2 => .var (k + 1)) G.toSA)) (setPow m) := by
    have h := hasType_fst hstW2.1 hstW2.2 hW₂
    rw [shift_setPow, psubst_setPow] at h
    convert h using 3; funext k; match k with | 0 | 1 | _ + 2 => rfl
  have hsndW₂ := hasType_snd hstW2.1 hstW2.2 hW₂
  have hcat := hasType_concatSorts n m hfstW₁ hfstW₂
  have hT'sa1 := isClass_weaken_decl hctxσ hT'sa
  have hstT' := (wf_iff_wfStep (.expr _ _)).mp hT'sa1.2.1
  have hto : HasType.{u} (.decl (.sigma τ γ) :: Γ)
      (saTransformWF (.sigma τ γ)).toSA
      (shift 1 0 (saTransformWF (.sigma τ γ)).saClass) := by
    simp only [saTransformWF_sigma_true_true hcτ hcγ, shift_saClass]
    have hpairWf : WfExpr.{u} (.decl (.sigma τ γ) :: Γ)
        (.pair (.snd (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) T.toSA))
          (.snd (psubst (fun
            | 0 => .snd (.var 0) | 1 => .fst (.var 0)
            | k + 2 => .var (k + 1)) G.toSA))) := by
      have hsnd1_ty : HasType.{u} (.decl (.sigma τ γ) :: Γ)
          (subst0 (.fst (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) T.toSA))
            (shift 1 1 (.sub T.sig T.ax))) .setType := by
        have h := hasType_subst0 hstW1.1
          (by simpa [shift_setPow] using hfstW₁)
          (by
            rcases hstW1.2 with h | h
            · exact h
            · exfalso; have hc := h.2.2
              simp [T, isClassShape_shift, isClassShape_saTransformWF_sig] at hc)
        simpa [subst0_eq_psubst] using h
      have hsnd2_ty := hasType_subst0 hstW2.1
        (by simpa [shift_setPow, psubst_setPow] using hfstW₂)
        (by
          rcases hstW2.2 with h | h
          · exact h
          · exfalso; have hc := h.2.2
            simp only [G, shift_sub, psubst_sub, isClassShape_sub] at hc
            rw [isClassShape_psubst (fun k ↦ by
                match k with
                | 0 | 1 | 2 => simp
                | _ + 3 => simp),
              isClassShape_shift, isClassShape_saTransformWF_sig] at hc
            exact Bool.false_ne_true hc)
      have hctx2' := wfCtx_cons_decl (Or.inl hsnd1_ty)
      have hsnd2_ty_w : HasType.{u} (.decl (subst0 (.fst (psubst (fun
            | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) T.toSA))
          (shift 1 1 (.sub T.sig T.ax))) :: .decl (.sigma τ γ) :: Γ) _ .setType :=
        hasType_weaken_decl hctx2' hsnd2_ty
      exact (hasType_pair (Or.inl hsnd1_ty) (Or.inl hsnd2_ty_w) hsndW₁ (by
        rw [subst0_shift_one]
        convert hsndW₂; all_goals (rename_i k; rcases k with _ | _ | _ | _ <;> rfl))).2.1
    simp only [saTransformWF_sigma_true_true hcτ hcγ, shift_saClass] at hstT' ⊢
    have htw := wfExpr_subst0 hstT'.1 hcat (by rcases hstT'.2 with h | h <;> exact h.2.1)
    have hres := hasType_pair hstT'.1 hstT'.2 hcat (⟨hctxσ, hpairWf, htw, fun ρ hρ ↦ by
      rw [eval_subst0_of_wf hstT'.1 hcat (by rcases hstT'.2 with h | h <;> exact h.2.1) hρ]
      have hEq := (eval_sa_equiv (.sigma τ γ) ρ.tail hσ.2.2).1 (ρ 0) hρ.2
      have hm := hEq.1
      rw [← eval_saTransformWF_saClass_eq] at hm
      have hcT := saTransformWF_eq_core τ
      have hcG := saTransformWF_eq_core γ
      simp only [saTransform_sigma_true_true hcτ hcγ, saTransformWF_sigma_true_true hcτ hcγ,
        eval_saClass, ← hcT.1, ← hcT.2.1, ← hcG.2.1, Env.cons_self_tail, bttMem_semSigma] at hm
      obtain ⟨a, b, hab, _, hb⟩ := hm
      have ha : a = evalElem ρ (concatSorts n
          (.fst (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) T.toSA))
          (.fst (psubst (fun
            | 0 => .snd (.var 0) | 1 => .fst (.var 0)
            | k + 2 => .var (k + 1)) G.toSA))) := by
        have := congrArg fstVal hab
        simp only [evalElem_eq_toElem, eval_pair, SemVal.toElem_elem, fstVal_valPair] at this
        refine this.symm.trans ?_
        simp only [T, G, n, evalElem_eq_toElem]
        congr 2
      have hb_eq : b = evalElem ρ (.pair
          (.snd (psubst (fun | 0 => .fst (.var 0) | k + 1 => .var (k + 1)) T.toSA))
          (.snd (psubst (fun
            | 0 => .snd (.var 0) | 1 => .fst (.var 0)
            | k + 2 => .var (k + 1)) G.toSA))) := by
        have := congrArg sndVal hab
        simp only [evalElem_eq_toElem, eval_pair, SemVal.toElem_elem, sndVal_valPair] at this
        refine this.symm.trans ?_
        simp only [T, G, evalElem_eq_toElem, eval_pair, SemVal.toElem_elem]
        congr 1
      rw [← ha, ← hb_eq, eval_shift_one_eq_dropAt]
      have hdrop : Env.dropAt 1 (Env.cons a ρ) = Env.cons a ρ.tail := by
        funext i; cases i <;> simp [Env.dropAt_at, Env.tail_at]
      rw [hdrop]
      convert hb⟩)
    convert hres; all_goals (rename_i k; rcases k with _ | _ | _ | _ <;> rfl)
  -- fromSA
  have hctxSA := wfCtx_cons_decl (Or.inr hT'sa)
  have hv0SA := hasType_var_zero (Or.inr hT'sa)
  have hT'sa1' := isClass_weaken_decl hctxSA hT'sa
  have hstSA' := (wf_iff_wfStep (.expr _ _)).mp hT'sa1'.2.1
  have hfstSA : HasType.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ)
      (.fst (.var 0)) (setPow (n + m + 1)) := by
    simpa only [saTransformWF_sigma_true_true hcτ hcγ, shift_setPow] using
      hasType_fst hstSA'.1 hstSA'.2 hv0SA
  have hαS := hasType_splitSortsLeft n m hfstSA
  have hβS := hasType_splitSortsRight n m hfstSA
  have hsndSA_sub := hasType_snd hstSA'.1 hstSA'.2 hv0SA
  have hsndSA : HasType.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ) (.snd (.var 0))
      (.sigma (subst0 (.fst (.var 0)) (shift 1 1 (.sub s₁' Φ₁')))
        (psubst (liftSub (fun | 0 => .fst (.var 0) | k + 1 => .var k)) (shift 1 2 s₂'))) := by
    convert hasType_sub_elim_wf hsndSA_sub using 1
    simp only [saTransformWF_sigma_true_true hcτ hcγ, shift_sigma, shift_sub]; rfl
  have hsndStep := (wf_iff_wfStep (.expr _ _)).mp hsndSA.2.2.1
  have hfstSndSA := hasType_fst hsndStep.1 hsndStep.2 hsndSA
  have hsndSndSA := hasType_snd hsndStep.1 hsndStep.2 hsndSA
  have hTsa_SA := isClass_weaken_decl hctxSA hTsa
  have hstTsa_SA := (wf_iff_wfStep (.expr _ _)).mp hTsa_SA.2.1
  have hpair1 : HasType.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ)
      (.pair (splitSortsLeft n (.fst (.var 0))) (.fst (.snd (.var 0))))
      (shift 1 0 T.saClass) := by
    have heq : subst0 (splitSortsLeft n (.fst (.var 0))) (shift 1 1 (.sub T.sig T.ax)) =
        subst0 (.fst (.var 0)) (shift 1 1 (.sub s₁' Φ₁')) := by
      rw [subst0_shift_at_one, subst0_shift_at_one, psubst_sub, psubst_sub]
      simp only [s₁', Φ₁', psubst_comp]
      congr 1
      · congr 1; funext k; cases k with
        | zero => simp [psubst_splitSortsLeft]
        | succ k => simp
      · congr 1; funext k; match k with
        | 0 => simp
        | 1 => simp [psubst_splitSortsLeft, shift_splitSortsLeft]
        | k + 2 => simp
    have hsh : shift 1 0 T.saClass = .sigma (setPow n) (shift 1 1 (.sub T.sig T.ax)) := by
      rw [shift_sigma, shift_setPow]
    rw [hsh] at hstTsa_SA ⊢
    refine hasType_pair hstTsa_SA.1 hstTsa_SA.2 hαS ?_
    rw [heq]; exact hfstSndSA
  let N₁ := psubst (fun
    | 0 => .pair (splitSortsLeft n (.fst (.var 0))) (.fst (.snd (.var 0)))
    | k + 1 => .var (k + 1)) T.fromSA
  have hN₁ : HasType.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ) N₁ (shift 1 0 τ) := by
    have h := hasType_psubst1 (Δ := [.decl (saTransformWF (.sigma τ γ)).saClass]) (d := 1) rfl
      hctxSA (Or.inr hTsa) hpair1 ht4
    rw [List.cons_append, List.nil_append, psubst1_shift_one] at h
    exact hasType_psubst_congr (fun k ↦ by cases k <;> rfl) h
  have hGsa_SA : IsClass.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ)
      (psubst (fun | 0 => N₁ | k + 1 => .var (k + 1)) G.saClass) := by
    have h := isClass_weaken_mid_append (Δ₀ := [.decl (saTransformWF (.sigma τ γ)).saClass])
      (Δ := [.decl τ]) hctxSA hGsa
    simp only [numVars_cons_decl, numVars_nil, Nat.zero_add] at h
    have hs := isClass_subst0 (Or.inr (isClass_weaken_decl hctxSA hτ)) hN₁ h
    rw [subst0_shift_at_one] at hs
    convert hs using 2; funext k; cases k <;> rfl
  have hstGsa := (wf_iff_wfStep (.expr _ _)).mp hGsa_SA.2.1
  have hpair2 : HasType.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ)
      (.pair (splitSortsRight n (.fst (.var 0))) (.snd (.snd (.var 0))))
      (psubst (fun | 0 => N₁ | k + 1 => .var (k + 1)) G.saClass) := by
    have htw := wfExpr_subst0 hstGsa.1
      (by simpa [psubst_setPow] using hβS)
      (by rcases hstGsa.2 with h | h <;> exact h.2.1)
    have hp2 : HasType.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ)
        (.snd (.snd (.var 0)))
        (subst0 (splitSortsRight n (.fst (.var 0)))
          (psubst (liftSub (fun | 0 => N₁ | k + 1 => .var (k + 1))) (.sub G.sig G.ax))) := by
      refine ⟨hctxSA, hsndSndSA.2.1, htw, fun ρ hρ ↦ ?_⟩
      rw [eval_subst0_of_wf hstGsa.1
        (by simpa [psubst_setPow] using hβS)
        (by rcases hstGsa.2 with h | h <;> exact h.2.1) hρ]
      have hm0 := hρ.2; rw [eval_saTransformWF_saClass_eq] at hm0
      have hcT := saTransformWF_eq_core τ
      have hcG := saTransformWF_eq_core γ
      have hmem_ss := hsndSndSA.2.2.2 ρ hρ
      have h0 := hρ.2
      simp only [saTransformWF_sigma_true_true hcτ hcγ, eval_sigma, eval_sub,
        bttMem_semSigma, bttMem_semSub, eval_andE, SemVal.elem.injEq, valProp_eq_true] at h0
      obtain ⟨γs, z, hρ0, hγs, hz, _, hΨ⟩ := h0
      obtain ⟨a, b, rfl, ha, hb⟩ := hz
      have hN1_val : evalElem ρ N₁ =
          evalElem (Env.cons (valPair (splitSortsLeftVal n γs) a) ρ.tail) T.fromSA := by
        simp only [N₁, evalElem_eq_toElem]
        have hT : ∀ k, IsTupleExpr (match k with
            | 0 => .pair (splitSortsLeft n (.fst (.var 0))) (.fst (.snd (.var 0)))
            | k + 1 => .var (k + 1)) := fun k ↦ by
          cases k with
          | zero => exact ⟨isTupleExpr_splitSortsLeft _ trivial, trivial⟩
          | succ _ => trivial
        rw [hcT.2.2, eval_psubst_of_isTuple hT]
        congr 2; funext k; cases k with
        | zero =>
          simp only [evalElem_eq_toElem, eval_pair, SemVal.toElem_elem, Env.cons_zero]
          change valPair (evalElem _ (splitSortsLeft n (.fst (.var 0)))) _ = _
          rw [evalElem_splitSortsLeft]; simp [hρ0]
        | succ k => simp [Env.tail_at]
      have hβ_val : evalElem ρ (splitSortsRight n (.fst (.var 0))) =
          splitSortsRightVal n γs := by
        rw [evalElem_splitSortsRight]; simp [hρ0]
      have hb_val : evalElem ρ (.snd (.snd (.var 0))) = b := by
        simp [hρ0]
      rw [psubst_sub, eval_sub, bttMem_semSub]
      have hft := isTupleExpr_saTransform τ
      have hN1T : IsTupleExpr N₁ := by
        simp only [N₁, T, hcT.2.2]
        exact isTupleExpr_psubst (fun k ↦ by
          cases k with
          | zero => exact ⟨isTupleExpr_splitSortsLeft _ trivial, trivial⟩
          | succ _ => trivial) hft.2
      have hsig_ev : eval (Env.cons (splitSortsRightVal n γs) ρ)
          (psubst (liftSub (fun | 0 => N₁ | k + 1 => .var (k + 1))) G.sig) =
          eval (Env.cons (splitSortsRightVal n γs)
            (Env.cons (evalElem ρ N₁) ρ.tail)) G.sig := by
        have hT : ∀ k, IsTupleExpr (liftSub (fun | 0 => N₁ | k + 1 => .var (k + 1)) k) :=
          fun k ↦ by
            match k with
            | 0 => trivial
            | 1 => exact isTupleExpr_shift _ _ hN1T
            | _ + 2 => trivial
        rw [eval_psubst_of_isTuple hT]
        congr 1; funext k; match k with
        | 0 => simp
        | 1 => simp [evalElem_eq_toElem, eval_shift_one]
        | k + 2 => simp [Env.tail_at]
      have hax_ev : eval (Env.cons b (Env.cons (splitSortsRightVal n γs) ρ))
          (psubst (liftSub (liftSub (fun | 0 => N₁ | k + 1 => .var (k + 1)))) G.ax) =
          eval (Env.cons b (Env.cons (splitSortsRightVal n γs)
            (Env.cons (evalElem ρ N₁) ρ.tail))) G.ax := by
        have hT : ∀ k, IsTupleExpr
            (liftSub (liftSub (fun | 0 => N₁ | k + 1 => .var (k + 1))) k) := fun k ↦ by
          match k with
          | 0 | 1 => trivial
          | 2 => exact isTupleExpr_shift _ _ (isTupleExpr_shift _ _ hN1T)
          | _ + 3 => trivial
        rw [eval_psubst_of_isTuple hT]
        congr 1; funext k; match k with
        | 0 | 1 => simp
        | 2 => simp [evalElem_eq_toElem, eval_shift_one]
        | k + 3 => simp [Env.tail_at]
      rw [hβ_val, hb_val, hsig_ev, hax_ev, hN1_val]
      have hPairW : ∀ k, IsTupleExpr (match k with
          | 0 => .pair (splitSortsLeft n (.var 1)) (.var 0) | k + 1 => .var (k + 2)) :=
        fun k ↦ by
          cases k with
          | zero => exact ⟨isTupleExpr_splitSortsLeft _ trivial, trivial⟩
          | succ _ => trivial
      have hPairZ : ∀ k, IsTupleExpr (match k with
          | 0 => .pair (splitSortsLeft n (.var 1)) (.fst (.var 0))
          | k + 1 => .var (k + 2)) := fun k ↦ by
        cases k with
        | zero => exact ⟨isTupleExpr_splitSortsLeft _ trivial, trivial⟩
        | succ _ => trivial
      have hxwT : IsTupleExpr xw := by
        simp only [xw, T, hcT.2.2]
        exact isTupleExpr_psubst hPairW hft.2
      have hxzT : IsTupleExpr xz := by
        simp only [xz, T, hcT.2.2]
        exact isTupleExpr_psubst hPairZ hft.2
      constructor
      · rw [eval_psubst_of_isTuple (fun k ↦ by
            match k with
            | 0 => exact isTupleExpr_splitSortsRight _ trivial
            | 1 => exact hxwT
            | _ + 2 => trivial)] at hb
        have he1 : (fun k ↦ evalElem (Env.cons a (Env.cons γs ρ.tail))
            (match k with
              | 0 => splitSortsRight n (.var 1) | 1 => xw | k + 2 => .var (k + 2))) =
            Env.cons (splitSortsRightVal n γs)
              (Env.cons (evalElem (Env.cons (valPair (splitSortsLeftVal n γs) a) ρ.tail)
                T.fromSA) ρ.tail) := by
          funext k; match k with
          | 0 => rw [evalElem_splitSortsRight]; simp
          | 1 =>
            simp only [xw, evalElem_eq_toElem]
            rw [hcT.2.2, eval_psubst_of_isTuple (fun j ↦ by
              cases j with
              | zero => exact ⟨isTupleExpr_splitSortsLeft _ trivial, trivial⟩
              | succ _ => trivial)]
            congr 2; funext j; cases j with
            | zero =>
              simp only [evalElem_eq_toElem, eval_pair, SemVal.toElem_elem, Env.cons_zero]
              change valPair (evalElem _ (splitSortsLeft n (.var 1))) _ = _
              rw [evalElem_splitSortsLeft]; simp
            | succ j => simp
          | k + 2 => simp
        refine Eq.mp ?_ hb
        congr 2
      · rw [eval_psubst_of_isTuple (fun k ↦ by
            match k with
            | 0 => trivial
            | 1 => exact isTupleExpr_splitSortsRight _ trivial
            | 2 => exact hxzT
            | _ + 3 => trivial)] at hΨ
        have he2 : (fun k ↦ evalElem (Env.cons (valPair a b) (Env.cons γs ρ.tail))
            (match k with
              | 0 => .snd (.var 0) | 1 => splitSortsRight n (.var 1) | 2 => xz
              | k + 3 => .var (k + 2))) =
            Env.cons b (Env.cons (splitSortsRightVal n γs)
              (Env.cons (evalElem (Env.cons (valPair (splitSortsLeftVal n γs) a) ρ.tail)
                T.fromSA) ρ.tail)) := by
          funext k; match k with
          | 0 => simp
          | 1 => rw [evalElem_splitSortsRight]; simp
          | 2 =>
            simp only [xz, evalElem_eq_toElem]
            rw [hcT.2.2, eval_psubst_of_isTuple (fun j ↦ by
              cases j with
              | zero => exact ⟨isTupleExpr_splitSortsLeft _ trivial, trivial⟩
              | succ _ => trivial)]
            congr 2; funext j; cases j with
            | zero =>
              simp only [evalElem_eq_toElem, eval_pair, SemVal.toElem_elem, Env.cons_zero]
              change valPair (evalElem _ (splitSortsLeft n (.var 1))) _ = _
              rw [evalElem_splitSortsLeft]; simp
            | succ j => simp
          | k + 3 => simp
        refine Eq.mp ?_ hΨ
        congr 2
    exact hasType_pair hstGsa.1 hstGsa.2
      (by simpa [psubst_setPow] using hβS) hp2
  have hN₂ := hasType_psubst2 (Δ := [.decl (saTransformWF (.sigma τ γ)).saClass]) (d := 1) rfl
    hctxSA
    (Or.inr hτ) (Or.inr hGsa) hN₁ (hasType_psubst_ty_congr (fun k ↦ by cases k <;> rfl) hpair2) hg4
  rw [List.cons_append, List.nil_append] at hN₂
  have hN₂ := hasType_psubst_ty_congr
    (g := fun
      | 0 => .pair (splitSortsRight n (.fst (.var 0))) (.snd (.snd (.var 0)))
      | 1 => N₁ | k + 2 => .var (k + 1))
    (fun k ↦ by match k with | 0 | 1 | _ + 2 => rfl) hN₂
  have hN₂_ty : psubst (fun
      | 0 => .pair (splitSortsRight n (.fst (.var 0))) (.snd (.snd (.var 0)))
      | 1 => N₁ | k + 2 => .var (k + 1)) (shift 1 0 γ) =
      subst0 N₁ (shift 1 1 γ) := by
    rw [psubst_shift_one, subst0_shift_at_one]
    congr 1; funext k; cases k <;> rfl
  rw [hN₂_ty] at hN₂
  have hτ1' := isClass_weaken_decl hctxSA hτ
  have hγ1' : IsClass.{u} (.decl (shift 1 0 τ) ::
      .decl (saTransformWF (.sigma τ γ)).saClass :: Γ) (shift 1 1 γ) := by
    simpa using isClass_weaken_mid_decl (Δ := [.decl τ]) hctxSA hγ
  have hfrom : HasType.{u} (.decl (saTransformWF (.sigma τ γ)).saClass :: Γ)
      (saTransformWF (.sigma τ γ)).fromSA (shift 1 0 (.sigma τ γ)) := by
    have hp := hasType_pair (Or.inr hτ1') (Or.inr hγ1') hN₁ hN₂
    simp only [saTransformWF_sigma_true_true hcτ hcγ, shift_sigma] at hp ⊢
    convert hp; all_goals (rename_i k; rcases k with _ | _ | _ | _ <;> rfl)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [saTransformWF_sigma_true_true hcτ hcγ]
    convert hsig'; all_goals (rename_i k; rcases k with _ | _ | _ | _ <;> rfl)
  · rw [saTransformWF_sigma_true_true hcτ hcγ]
    convert hax'; all_goals (rename_i k; rcases k with _ | _ | _ | _ <;> rfl)
  · exact hto
  · exact hfrom

end SigmaSteps

end

end Papers.arxiv_2104_08958
