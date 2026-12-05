module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, Neil Thapen, Iddo Tzameret,
   "First-Order Reasoning and Efficient Semi-Algebraic Proofs", arXiv:2105.07531,
   https://arxiv.org/abs/2105.07531, DOI: https://doi.org/10.1016/j.apal.2024.103496. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07531.PolynomialEvaluation

/-!
# Polynomial Evaluation Homomorphism Lemmas (`lm:eval`, §7.2 of `arXiv:2105.07531`)

This module formalizes **Lemma `lm:eval`** (items 1--3, `BA-SoS-full-version.tex:2808-2850`) of
*First-Order Reasoning and Efficient Semi-Algebraic Proofs* (`arXiv:2105.07531`) by Fedor Part, Neil
Thapen, and Iddo Tzameret inside `TPCCtx R` over an arbitrary commutative ring `R`:
* `lm_eval_same_coeffs_ctx`, `lm_eval_same_coeffs`, `lm_eval_deg_eq`: **Lemma `lm:eval`, Item 1**
  (coefficientwise equality implies $P[X]_d = Q[X]_e$);
* `lm_eval_add`: **Lemma `lm:eval`, Item 2** ($(P + Q)[X]_{\max(d, e)} = P[X]_d + Q[X]_e$);
* `lm_eval_mul`: **Lemma `lm:eval`, Item 3** ($(P \cdot Q)[X]_{d + e} = P[X]_d \cdot Q[X]_e$).

All results are proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2105_07531.lm_eval_same_coeffs`: Lemma `lm:eval`, Item 1.
* `Papers.arxiv_2105_07531.lm_eval_add`: Lemma `lm:eval`, Item 2.
* `Papers.arxiv_2105_07531.lm_eval_mul`: Lemma `lm:eval`, Item 3.
-/

public section

namespace Papers.arxiv_2105_07531

open MvPolynomial

section PolyEvalLemmas

private theorem evalIndTermAt_of_isLC (α_ind : ℕ → ℕ) (bi : List ℕ) {s : IndTerm}
    (hs : s.IsLC) : evalIndTermAt α_ind bi s = evalIndTermAt α_ind [] s := by
  induction s with
  | fvar _ => rfl
  | bvar k => exact False.elim (Nat.not_lt_zero k hs)
  | app _ _ _ ih => simp [evalIndTermAt_app, fun r ↦ ih r (hs r)]

variable {R : Type*} [CommRing R]

omit [CommRing R] in
private theorem swapBVar01_isLCAt_ge {t : RingTerm R} {di : ℕ} (h2 : 2 ≤ di)
    (ht : t.IsLCAt di 0) : t.swapBVar01.IsLCAt di 0 := by
  have hs : ∀ (c d : ℕ) (s : IndTerm), c + 2 ≤ d → s.IsLCAt d → (s.swapBVar c).IsLCAt d := by
    intro c d s hcd hs₀
    induction s with
    | fvar _ => trivial
    | bvar q =>
      dsimp only [IndTerm.isLCAt_fvar, IndTerm.isLCAt_bvar, IndTerm.isLCAt_app] at hs₀
      dsimp only [IndTerm.swapBVar_fvar, IndTerm.swapBVar_bvar, IndTerm.swapBVar_app]
      split_ifs <;> dsimp only [IndTerm.isLCAt_fvar, IndTerm.isLCAt_bvar,
        IndTerm.isLCAt_app] <;> omega
    | app _ _ _ ih => exact fun r ↦ ih r (hs₀ r)
  have hrt : ∀ (w : RingTerm R) (c d : ℕ), c + 2 ≤ d → w.IsLCAt d 0 →
      (RingTerm.swapBVar01.go c w).IsLCAt d 0 := by
    intro w
    induction w with
    | fvar _ => intro _ _ _ _; trivial
    | bvar _ => intro _ _ _ hw; exact hw
    | oracle s => intro c d hcd hw; exact hs c d s hcd hw
    | app _ _ _ => intro c d hcd hw r; exact hs c d _ hcd (hw r)
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      intro c d hcd hw; exact ⟨ih₁ c d hcd hw.1, ih₂ c d hcd hw.2⟩
    | neg _ ih => intro c d hcd hw; exact ih c d hcd hw
    | bigSum _ _ _ ih =>
      intro c d hcd hw; exact ⟨hs c d _ hcd hw.1, ih (c + 1) (d + 1) (by omega) hw.2⟩
  exact hrt t 0 di (by omega) ht

/-- Context-conditional form of **Lemma `lm:eval`, Item 1** (`BA-SoS-full-version.tex:2812-2814`):
if under hypotheses `Γ`, `(MP, aP)` (degree `≤ d`) and `(MQ, aQ)` (degree `≤ e`) have provably equal
coefficients at `args` and vanish above their index and degree bounds, then
$P[X]_d = Q[X]_e$ in `TPCCtx R Γ`. -/
theorem lm_eval_same_coeffs_ctx {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {k : ℕ} (d e : ℕ) (MP MQ : (Fin k → ℕ) → ℕ) (aP aQ : (Fin k → ℕ) → ℕ → R)
    {args : Fin k → IndTerm} (hargs : ∀ r, (args r).IsLC)
    (hMP_zero : ∀ j : ℕ,
      TPCCtx R
        (((Formula.ltInd (.fvar j) (.app k MP args)).not) ::
          (Formula.ltInd (.fvar j) (.app k (fun v ↦ max (MP v) (MQ v)) args)) :: Γ)
        (.eqRing
          (.app (k + 1) (fun w ↦ aP (fun r ↦ w r.castSucc) (w (Fin.last k)))
            (Fin.snoc args (.fvar j))) (.zero R)))
    (hMQ_zero : ∀ j : ℕ,
      TPCCtx R
        (((Formula.ltInd (.fvar j) (.app k MQ args)).not) ::
          (Formula.ltInd (.fvar j) (.app k (fun v ↦ max (MP v) (MQ v)) args)) :: Γ)
        (.eqRing
          (.app (k + 1) (fun w ↦ aQ (fun r ↦ w r.castSucc) (w (Fin.last k)))
            (Fin.snoc args (.fvar j))) (.zero R)))
    (hd_zero : ∀ j : ℕ,
      TPCCtx R
        (((Formula.leInd R (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ .fvar j))
            (.const d)).not) ::
          (Formula.ltInd (.fvar j) (.app k (fun v ↦ max (MP v) (MQ v)) args)) :: Γ)
        (.eqRing
          (.app (k + 1) (fun w ↦ aP (fun r ↦ w r.castSucc) (w (Fin.last k)))
            (Fin.snoc args (.fvar j))) (.zero R)))
    (he_zero : ∀ j : ℕ,
      TPCCtx R
        (((Formula.leInd R (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ .fvar j))
            (.const e)).not) ::
          (Formula.ltInd (.fvar j) (.app k (fun v ↦ max (MP v) (MQ v)) args)) :: Γ)
        (.eqRing
          (.app (k + 1) (fun w ↦ aQ (fun r ↦ w r.castSucc) (w (Fin.last k)))
            (Fin.snoc args (.fvar j))) (.zero R)))
    (hcoeff_eq : ∀ j : ℕ,
      TPCCtx R ((Formula.ltInd (.fvar j) (.app k (fun v ↦ max (MP v) (MQ v)) args)) :: Γ)
        (.eqRing
          (.app (k + 1) (fun w ↦ aP (fun r ↦ w r.castSucc) (w (Fin.last k)))
            (Fin.snoc args (.fvar j)))
          (.app (k + 1) (fun w ↦ aQ (fun r ↦ w r.castSucc) (w (Fin.last k)))
            (Fin.snoc args (.fvar j))))) :
    TPCCtx R Γ (.eqRing (polyEvalTerm d MP aP args) (polyEvalTerm e MQ aQ args)) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  let MBig : (Fin k → ℕ) → ℕ := fun v ↦ max (MP v) (MQ v)
  have hMP_lc : (IndTerm.app k MP args).IsLC := hargs
  have hMQ_lc : (IndTerm.app k MQ args).IsLC := hargs
  have hMBig_lc : (IndTerm.app k MBig args).IsLC := hargs
  have hle_P : TPCCtx R Γ (.leInd R (.app k MP args) (.app k MBig args)) := by
    refine tpcCtx_of_pureIndex_valid hΓ (Formula.leInd_isLC (R := R) hMP_lc hMBig_lc)
      rfl rfl fun _ α ↦ ?_
    simp only [Formula.leInd_eq_ltInd_succ, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
      IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp, IndTerm.binApp_eq_app,
      IndTerm.one_eq_const, IndTerm.const_eq_app, MBig, satisfiesStd_eq_satisfiesAlg,
      satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, evalIndTermAt_app, Fin.val_zero,
      Fin.val_one, one_ne_zero, ↓reduceIte]
    have hlt : MP (fun j ↦ evalIndTermAt α.ind [] (args j)) <
        max (MP (fun j ↦ evalIndTermAt α.ind [] (args j)))
          (MQ (fun j ↦ evalIndTermAt α.ind [] (args j))) + 1 :=
      Nat.lt_succ_of_le (le_max_left _ _)
    exact ite_eq_left hlt
  have hle_Q : TPCCtx R Γ (.leInd R (.app k MQ args) (.app k MBig args)) := by
    refine tpcCtx_of_pureIndex_valid hΓ (Formula.leInd_isLC (R := R) hMQ_lc hMBig_lc)
      rfl rfl fun _ α ↦ ?_
    simp only [Formula.leInd_eq_ltInd_succ, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
      IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp, IndTerm.binApp_eq_app,
      IndTerm.one_eq_const, IndTerm.const_eq_app, MBig, satisfiesStd_eq_satisfiesAlg,
      satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, evalIndTermAt_app, Fin.val_zero,
      Fin.val_one, one_ne_zero, ↓reduceIte]
    have hlt : MQ (fun j ↦ evalIndTermAt α.ind [] (args j)) <
        max (MP (fun j ↦ evalIndTermAt α.ind [] (args j)))
          (MQ (fun j ↦ evalIndTermAt α.ind [] (args j))) + 1 :=
      Nat.lt_succ_of_le (le_max_right _ _)
    exact ite_eq_left hlt
  have hpadP := polyEvalTerm_pad_bound d MP MBig aP hargs hle_P hMP_zero
  have hpadQ := polyEvalTerm_pad_bound e MQ MBig aQ hargs hle_Q hMQ_zero
  have hbLift_eq : (fun r ↦ (args r).bvarLift 0) = args :=
    funext fun r ↦ IndTerm.bvarLift_of_isLC (hargs r) 0
  have hmid : TPCCtx R Γ (.eqRing (polyEvalTerm d MBig aP args) (polyEvalTerm e MBig aQ args)) := by
    refine bigSum_congr_of_fresh 0 0 hΓ hMBig_lc
      ⟨snoc_isLCAt (fun r ↦ IndTerm.bvarLift_isLCAt (hargs r)) Nat.zero_lt_one,
        monomialEvalTerm_isLCAt d Nat.zero_lt_one⟩
      ⟨snoc_isLCAt (fun r ↦ IndTerm.bvarLift_isLCAt (hargs r)) Nat.zero_lt_one,
        monomialEvalTerm_isLCAt e Nat.zero_lt_one⟩
      ∅ fun j _ ↦ ?_
    let Γj := (Formula.ltInd (.fvar j) (.app k MBig args)) :: Γ
    have hΓj : ∀ ψ ∈ Γj, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hMBig_lc, hΓ⟩
    let aPj : RingTerm R :=
      .app (k + 1) (fun w ↦ aP (fun r ↦ w r.castSucc) (w (Fin.last k))) (Fin.snoc args (.fvar j))
    let aQj : RingTerm R :=
      .app (k + 1) (fun w ↦ aQ (fun r ↦ w r.castSucc) (w (Fin.last k))) (Fin.snoc args (.fvar j))
    have hopL : (RingTerm.mul
        (.app (k + 1) (fun w ↦ aP (fun r ↦ w r.castSucc) (w (Fin.last k)))
          (Fin.snoc (fun r ↦ (args r).bvarLift 0) (.bvar 0)))
        (monomialEvalTerm R d (.bvar 0))).openInd 0 (.fvar j) =
        .mul aPj (monomialEvalTerm R d (.fvar j)) := by
      dsimp only [RingTerm.openInd_fvar, RingTerm.openInd_bvar, RingTerm.openInd_oracle,
        RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg, RingTerm.openInd_mul,
        RingTerm.openInd_bigSum, aPj]
      rw [monomialEvalTerm_openInd]
      simp only [IndTerm.openInd_bvar, ↓reduceIte]
      congr 1; congr 1; funext q
      refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
      · simp [IndTerm.openInd_bvar]
      · simp [hbLift_eq, IndTerm.openInd_of_isLC (hargs r₀)]
    have hopR : (RingTerm.mul
        (.app (k + 1) (fun w ↦ aQ (fun r ↦ w r.castSucc) (w (Fin.last k)))
          (Fin.snoc (fun r ↦ (args r).bvarLift 0) (.bvar 0)))
        (monomialEvalTerm R e (.bvar 0))).openInd 0 (.fvar j) =
        .mul aQj (monomialEvalTerm R e (.fvar j)) := by
      dsimp only [RingTerm.openInd_fvar, RingTerm.openInd_bvar, RingTerm.openInd_oracle,
        RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg, RingTerm.openInd_mul,
        RingTerm.openInd_bigSum, aQj]
      rw [monomialEvalTerm_openInd]
      simp only [IndTerm.openInd_bvar, ↓reduceIte]
      congr 1; congr 1; funext q
      refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
      · simp [IndTerm.openInd_bvar]
      · simp [hbLift_eq, IndTerm.openInd_of_isLC (hargs r₀)]
    rw [hopL, hopR]
    let degTerm : IndTerm := .app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ .fvar j)
    have hdeg_lc : degTerm.IsLC := fun _ ↦ trivial
    have hlem_d : TPCCtx R Γj
        (((Formula.leInd R degTerm (.const d)).not).or (.leInd R degTerm (.const d))) :=
      CtxNoRingQ.ofFOL hAx hΓj (.lem (Formula.leInd_isLC (R := R) hdeg_lc (IndTerm.const_isLC d)))
    refine CtxNoRingQ.or_elim hAx hlem_d ?_ ?_
    · let ndF := (Formula.leInd R degTerm (.const d)).not
      have hΓd : ∀ ψ ∈ ndF :: Γj, ψ.IsLC := List.forall_mem_cons.mpr
        ⟨Formula.leInd_isLC (R := R) hdeg_lc (IndTerm.const_isLC d), hΓj⟩
      have hm_d_lc : (monomialEvalTerm R d (.fvar j)).IsLC :=
        monomialEvalTerm_isLCAt d (s_i := .fvar j) trivial
      have hm_e_lc : (monomialEvalTerm R e (.fvar j)).IsLC :=
        monomialEvalTerm_isLCAt e (s_i := .fvar j) trivial
      have haP0 := hd_zero j
      have haQ0 : TPCCtx R (ndF :: Γj) (.eqRing aQj (.zero R)) :=
        tpc_eqRing_trans
          (tpc_eqRing_symm (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ)
            hΓd (hcoeff_eq j)))
          haP0
      exact tpc_eqRing_trans
        (tpc_eqRing_trans
          (tpc_congr_mul haP0 (tpc_eqRing_refl hΓd hm_d_lc))
          (tpc_zero_mul hΓd hm_d_lc))
        (tpc_eqRing_symm
          (tpc_eqRing_trans
            (tpc_congr_mul haQ0 (tpc_eqRing_refl hΓd hm_e_lc))
            (tpc_zero_mul hΓd hm_e_lc)))
    · let ldF := Formula.leInd R degTerm (.const d)
      have hΓld := List.forall_mem_cons.mpr
        ⟨Formula.leInd_isLC (R := R) hdeg_lc (IndTerm.const_isLC d), hΓj⟩
      have hlem_e : TPCCtx R (ldF :: Γj)
          (((Formula.leInd R degTerm (.const e)).not).or (.leInd R degTerm (.const e))) :=
        CtxNoRingQ.ofFOL hAx hΓld
          (.lem (Formula.leInd_isLC (R := R) hdeg_lc (IndTerm.const_isLC e)))
      refine CtxNoRingQ.or_elim hAx hlem_e ?_ ?_
      · let neF := (Formula.leInd R degTerm (.const e)).not
        have hΓne : ∀ ψ ∈ neF :: ldF :: Γj, ψ.IsLC := List.forall_mem_cons.mpr
          ⟨Formula.leInd_isLC (R := R) hdeg_lc (IndTerm.const_isLC e), hΓld⟩
        have hm_d_lc : (monomialEvalTerm R d (.fvar j)).IsLC :=
          monomialEvalTerm_isLCAt d (s_i := .fvar j) trivial
        have hm_e_lc : (monomialEvalTerm R e (.fvar j)).IsLC :=
          monomialEvalTerm_isLCAt e (s_i := .fvar j) trivial
        have haQ0 : TPCCtx R (neF :: ldF :: Γj) (.eqRing aQj (.zero R)) :=
          CtxNoRingQ.weaken hAx
            (fun χ hχ ↦ by
              rcases List.mem_cons.mp hχ with rfl | hχ'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ'))
            hΓne (he_zero j)
        have haP0 : TPCCtx R (neF :: ldF :: Γj) (.eqRing aPj (.zero R)) :=
          tpc_eqRing_trans
            (CtxNoRingQ.weaken hAx
              (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ)) hΓne (hcoeff_eq j))
            haQ0
        exact tpc_eqRing_trans
          (tpc_eqRing_trans
            (tpc_congr_mul haP0 (tpc_eqRing_refl hΓne hm_d_lc))
            (tpc_zero_mul hΓne hm_d_lc))
          (tpc_eqRing_symm
            (tpc_eqRing_trans
              (tpc_congr_mul haQ0 (tpc_eqRing_refl hΓne hm_e_lc))
              (tpc_zero_mul hΓne hm_e_lc)))
      · let leF := Formula.leInd R degTerm (.const e)
        have hΓle := List.forall_mem_cons.mpr
          ⟨Formula.leInd_isLC (R := R) hdeg_lc (IndTerm.const_isLC e), hΓld⟩
        have hd_hyp : TPCCtx R (leF :: ldF :: Γj) ldF :=
          CtxNoRingQ.hyp hΓle (List.mem_cons_of_mem _ List.mem_cons_self)
        have he_hyp : TPCCtx R (leF :: ldF :: Γj) leF :=
          CtxNoRingQ.hyp hΓle List.mem_cons_self
        have hm_d := monomialEval_pad_ctx (s_i := .fvar j) trivial (le_max_left d e) hd_hyp
        have hm_e := monomialEval_pad_ctx (s_i := .fvar j) trivial (le_max_right d e) he_hyp
        have hc_w := CtxNoRingQ.weaken hAx
          (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ)) hΓle (hcoeff_eq j)
        exact tpc_congr_mul hc_w (tpc_eqRing_trans hm_d (tpc_eqRing_symm hm_e))
  exact tpc_eqRing_trans hpadP (tpc_eqRing_trans hmid (tpc_eqRing_symm hpadQ))

/-- Above `polyIdxBound (F v)`, the `j`-th monomial coefficient of `F v` vanishes in `TPCCtx R`. -/
theorem tpcCtx_coeff_eq_zero_of_not_lt_bound {Γ : List (Formula R)}
    (hΓ : ∀ ψ ∈ Γ, ψ.IsLC) {k : ℕ} (F : (Fin k → ℕ) → MvPolynomial ℕ R)
    (MBnd : (Fin k → ℕ) → ℕ) {args : Fin k → IndTerm} (hargs : ∀ r, (args r).IsLC) (j : ℕ) :
    TPCCtx R
      (((Formula.ltInd (R := R) (.fvar j) (.app k (fun v ↦ polyIdxBound (F v)) args)).not) ::
        (Formula.ltInd (.fvar j) (.app k MBnd args)) :: Γ)
      (.eqRing
        (.app (k + 1) (fun w ↦ (F (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
          (Fin.snoc args (.fvar j))) (.zero R)) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hF_lc : (IndTerm.app k (fun v ↦ polyIdxBound (F v)) args).IsLC := hargs
  have hM_lc : (IndTerm.app k MBnd args).IsLC := hargs
  let Δ := ((Formula.ltInd (R := R) (.fvar j) (.app k (fun v ↦ polyIdxBound (F v)) args)).not) ::
    (Formula.ltInd (.fvar j) (.app k MBnd args)) :: Γ
  have hΔ : ∀ ψ ∈ Δ, ψ.IsLC :=
    List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hF_lc,
    List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hM_lc, hΓ⟩⟩
  have himp : TPCCtx R Δ
      (((Formula.ltInd (.fvar j) (.app k (fun v ↦ polyIdxBound (F v)) args)).not).imp
        (.eqRing
          (.app (k + 1) (fun w ↦ (F (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
            (Fin.snoc args (.fvar j))) (.zero R))) := by
    refine tpcCtx_of_pureIndex_valid hΔ
      ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hF_lc,
        ⟨snoc_isLCAt hargs trivial, RingTerm.zero_isLC R⟩⟩
      rfl rfl fun _ α ↦ ?_
    simp only [Formula.imp_eq_not_or, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
      IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
      RingTerm.zero_eq_const, RingTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg,
      satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing, satisfiesAlgAt_not,
      satisfiesAlgAt_or, evalAlgRingAt_app, evalIndTermAt_fvar, evalIndTermAt_app,
      Fin.snoc_castSucc, Fin.snoc_last, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
    by_cases hlt : α.ind j < polyIdxBound (F fun r ↦ evalIndTermAt α.ind [] (args r))
    · left; simp [hlt]
    · right; exact coeff_monomialAt_eq_zero_of_ge_bound _ (Nat.le_of_not_lt hlt)
  exact CtxNoRingQ.mp hAx himp (CtxNoRingQ.hyp hΔ List.mem_cons_self)

/-- **Lemma `lm:eval`, Item 1** (`BA-SoS-full-version.tex:2812-2814`): if two polynomial families
`P` (degree `≤ d`) and `Q` (degree `≤ e`) have the same coefficients under hypotheses `Γ`, then
$\mathsf{TPC}_{\mathcal{R}}$ proves $P[X]_d = Q[X]_e$. -/
theorem lm_eval_same_coeffs {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {k : ℕ} (d e : ℕ) (P Q : (Fin k → ℕ) → MvPolynomial ℕ R)
    (hP : ∀ v, (P v).totalDegree ≤ d) (hQ : ∀ v, (Q v).totalDegree ≤ e)
    {args : Fin k → IndTerm} (hargs : ∀ r, (args r).IsLC)
    (hcoeff : ∀ j : ℕ,
      TPCCtx R
        ((Formula.ltInd (.fvar j)
            (.app k (fun v ↦ max (polyIdxBound (P v)) (polyIdxBound (Q v))) args)) :: Γ)
        (.eqRing
          (.app (k + 1) (fun w ↦ (P (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
            (Fin.snoc args (.fvar j)))
          (.app (k + 1) (fun w ↦ (Q (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
            (Fin.snoc args (.fvar j))))) :
    TPCCtx R Γ (.eqRing (polyFamilyEvalTerm d P args) (polyFamilyEvalTerm e Q args)) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hMax_lc :
      (IndTerm.app k (fun v ↦ max (polyIdxBound (P v)) (polyIdxBound (Q v))) args).IsLC := hargs
  refine lm_eval_same_coeffs_ctx hΓ d e _ _ _ _ hargs
    (fun j ↦ tpcCtx_coeff_eq_zero_of_not_lt_bound hΓ P _ hargs j)
    (fun j ↦ tpcCtx_coeff_eq_zero_of_not_lt_bound hΓ Q _ hargs j)
    (fun j ↦ ?_) (fun j ↦ ?_) hcoeff
  · let Δ := ((Formula.leInd R (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ .fvar j))
        (.const d)).not) ::
      (Formula.ltInd (.fvar j)
        (.app k (fun v ↦ max (polyIdxBound (P v)) (polyIdxBound (Q v))) args)) :: Γ
    have hΔ : ∀ ψ ∈ Δ, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨Formula.leInd_isLC (R := R) (fun _ ↦ trivial)
        (IndTerm.const_isLC d),
      List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hMax_lc, hΓ⟩⟩
    have himp : TPCCtx R Δ
        (((Formula.leInd R (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ .fvar j))
            (.const d)).not).imp
          (.eqRing
            (.app (k + 1) (fun w ↦ (P (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
              (Fin.snoc args (.fvar j))) (.zero R))) := by
      refine tpcCtx_of_pureIndex_valid hΔ
        ⟨Formula.leInd_isLC (R := R) (fun _ ↦ trivial) (IndTerm.const_isLC d),
          ⟨snoc_isLCAt hargs trivial, RingTerm.zero_isLC R⟩⟩
        rfl rfl fun A α ↦ ?_
      simp only [Formula.imp_eq_not_or, Formula.leInd_eq_ltInd_succ, Formula.ltInd_eq_eqInd,
        IndTerm.ltChar_eq_binApp, IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp,
        IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
        RingTerm.zero_eq_const, RingTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg,
        satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing,
        satisfiesAlgAt_not, satisfiesAlgAt_or, evalAlgRingAt_app, evalIndTermAt_fvar,
        evalIndTermAt_app, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_zero, Fin.val_one,
        one_ne_zero, ↓reduceIte]
      by_cases hle : monomialDeg (α.ind j) < d + 1
      · left; simp [hle]
      · right
        have hgt : d < monomialDeg (α.ind j) := by omega
        exact coeff_monomialAt_eq_zero_of_gt_deg (hP _) hgt
    exact CtxNoRingQ.mp hAx himp (CtxNoRingQ.hyp hΔ List.mem_cons_self)
  · let Δ := ((Formula.leInd R (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ .fvar j))
        (.const e)).not) ::
      (Formula.ltInd (.fvar j)
        (.app k (fun v ↦ max (polyIdxBound (P v)) (polyIdxBound (Q v))) args)) :: Γ
    have hΔ : ∀ ψ ∈ Δ, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨Formula.leInd_isLC (R := R) (fun _ ↦ trivial)
        (IndTerm.const_isLC e),
      List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hMax_lc, hΓ⟩⟩
    have himp : TPCCtx R Δ
        (((Formula.leInd R (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ .fvar j))
            (.const e)).not).imp
          (.eqRing
            (.app (k + 1) (fun w ↦ (Q (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
              (Fin.snoc args (.fvar j))) (.zero R))) := by
      refine tpcCtx_of_pureIndex_valid hΔ
        ⟨Formula.leInd_isLC (R := R) (fun _ ↦ trivial) (IndTerm.const_isLC e),
          ⟨snoc_isLCAt hargs trivial, RingTerm.zero_isLC R⟩⟩
        rfl rfl fun A α ↦ ?_
      simp only [Formula.imp_eq_not_or, Formula.leInd_eq_ltInd_succ, Formula.ltInd_eq_eqInd,
        IndTerm.ltChar_eq_binApp, IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp,
        IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
        RingTerm.zero_eq_const, RingTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg,
        satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing,
        satisfiesAlgAt_not, satisfiesAlgAt_or, evalAlgRingAt_app, evalIndTermAt_fvar,
        evalIndTermAt_app, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_zero, Fin.val_one,
        one_ne_zero, ↓reduceIte]
      by_cases hle : monomialDeg (α.ind j) < e + 1
      · left; simp [hle]
      · right
        have hgt : e < monomialDeg (α.ind j) := by omega
        exact coeff_monomialAt_eq_zero_of_gt_deg (hQ _) hgt
    exact CtxNoRingQ.mp hAx himp (CtxNoRingQ.hyp hΔ List.mem_cons_self)

/-- Unconditional equality specialization of `lm_eval_same_coeffs`: if `P = Q` has degree `≤ d` and
`≤ e`, then $P[X]_d = P[X]_e$ in `TPCCtx R`. -/
theorem lm_eval_deg_eq {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {k : ℕ} (d e : ℕ) (P : (Fin k → ℕ) → MvPolynomial ℕ R)
    (hd : ∀ v, (P v).totalDegree ≤ d) (he : ∀ v, (P v).totalDegree ≤ e)
    {args : Fin k → IndTerm} (hargs : ∀ r, (args r).IsLC) :
    TPCCtx R Γ (.eqRing (polyFamilyEvalTerm d P args) (polyFamilyEvalTerm e P args)) := by
  have hMax_lc :
      (IndTerm.app k (fun v ↦ max (polyIdxBound (P v)) (polyIdxBound (P v))) args).IsLC := hargs
  exact lm_eval_same_coeffs hΓ d e P P hd he hargs fun j ↦
    tpc_eqRing_refl
      (List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hMax_lc, hΓ⟩)
      (snoc_isLCAt hargs trivial)

/-- **Lemma `lm:eval`, Item 2** (`BA-SoS-full-version.tex:2815-2816`):
$\mathsf{TPC}_{\mathcal{R}}$ proves $(P + Q)[X]_{\max(d, e)} = P[X]_d + Q[X]_e$. -/
theorem lm_eval_add {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {k : ℕ} (d e : ℕ) (P Q : (Fin k → ℕ) → MvPolynomial ℕ R)
    (hP : ∀ v, (P v).totalDegree ≤ d) (hQ : ∀ v, (Q v).totalDegree ≤ e)
    {args : Fin k → IndTerm} (hargs : ∀ r, (args r).IsLC) :
    TPCCtx R Γ
      (.eqRing (polyFamilyEvalTerm (max d e) (fun v ↦ P v + Q v) args)
        (.add (polyFamilyEvalTerm d P args) (polyFamilyEvalTerm e Q args))) := by
  let D := max d e
  let MAll : (Fin k → ℕ) → ℕ := fun v ↦
    max (polyIdxBound (P v + Q v)) (max (polyIdxBound (P v)) (polyIdxBound (Q v)))
  have hMAll_lc : (IndTerm.app k MAll args).IsLC := hargs
  have hP_D : TPCCtx R Γ (.eqRing (polyFamilyEvalTerm d P args) (polyFamilyEvalTerm D P args)) :=
    lm_eval_deg_eq hΓ d D P hP (fun v ↦ (hP v).trans (le_max_left d e)) hargs
  have hQ_D : TPCCtx R Γ (.eqRing (polyFamilyEvalTerm e Q args) (polyFamilyEvalTerm D Q args)) :=
    lm_eval_deg_eq hΓ e D Q hQ (fun v ↦ (hQ v).trans (le_max_right d e)) hargs
  have hpad : ∀ (F : (Fin k → ℕ) → MvPolynomial ℕ R) (hM : ∀ v, polyIdxBound (F v) ≤ MAll v),
      TPCCtx R Γ
        (.eqRing (polyFamilyEvalTerm D F args)
          (polyEvalTerm D MAll (fun v i ↦ (F v).coeff (monomialAt i)) args)) := by
    intro F hM
    have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
    have hF_lc : (IndTerm.app k (fun v ↦ polyIdxBound (F v)) args).IsLC := hargs
    have hle : TPCCtx R Γ (.leInd R (.app k (fun v ↦ polyIdxBound (F v)) args)
        (.app k MAll args)) := by
      refine tpcCtx_of_pureIndex_valid hΓ (Formula.leInd_isLC (R := R) hF_lc hMAll_lc)
        rfl rfl fun _ α ↦ ?_
      simp only [Formula.leInd_eq_ltInd_succ, Formula.ltInd_eq_eqInd,
        IndTerm.ltChar_eq_binApp, IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp,
        IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
        satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
        evalIndTermAt_app, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
      exact ite_eq_left (Nat.lt_succ_of_le (hM _))
    exact polyEvalTerm_pad_bound D _ MAll _ hargs hle fun j ↦
      tpcCtx_coeff_eq_zero_of_not_lt_bound hΓ F MAll hargs j
  have hpPQ := hpad (fun v ↦ P v + Q v) (fun _ ↦ le_max_left _ _)
  have hpP := hpad P (fun _ ↦ (le_max_left _ _).trans (le_max_right _ _))
  have hpQ := hpad Q (fun _ ↦ (le_max_right _ _).trans (le_max_right _ _))
  have hbLift_eq : (fun r ↦ (args r).bvarLift 0) = args :=
    funext fun r ↦ IndTerm.bvarLift_of_isLC (hargs r) 0
  let tF (F : (Fin k → ℕ) → MvPolynomial ℕ R) : RingTerm R :=
    .mul (.app (k + 1) (fun w ↦ (F (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
        (Fin.snoc (fun r ↦ (args r).bvarLift 0) (.bvar 0)))
      (monomialEvalTerm R D (.bvar 0))
  have htF_lc : ∀ F, (tF F).IsLCAt 1 0 := fun _ ↦
    ⟨snoc_isLCAt (fun r ↦ IndTerm.bvarLift_isLCAt (hargs r)) Nat.zero_lt_one,
      monomialEvalTerm_isLCAt D Nat.zero_lt_one⟩
  have hsum_congr : TPCCtx R Γ
      (.eqRing (.bigSum 0 (.app k MAll args) (tF (fun v ↦ P v + Q v)))
        (.bigSum 0 (.app k MAll args) (.add (tF P) (tF Q)))) := by
    refine bigSum_congr_of_fresh 0 0 hΓ hMAll_lc (htF_lc fun v ↦ P v + Q v)
      ⟨htF_lc P, htF_lc Q⟩ ∅ fun j _ ↦ ?_
    let Γj := (Formula.ltInd (.fvar j) (.app k MAll args)) :: Γ
    have hΓj : ∀ ψ ∈ Γj, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hMAll_lc, hΓ⟩
    have hop : ∀ F, (tF F).openInd 0 (.fvar j) =
        .mul (.app (k + 1) (fun w ↦ (F (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
            (Fin.snoc args (.fvar j)))
          (monomialEvalTerm R D (.fvar j)) := fun F ↦ by
      dsimp only [tF, RingTerm.openInd_fvar, RingTerm.openInd_bvar, RingTerm.openInd_oracle,
        RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg, RingTerm.openInd_mul,
        RingTerm.openInd_bigSum]
      rw [monomialEvalTerm_openInd]
      simp only [IndTerm.openInd_bvar, ↓reduceIte]
      congr 1; congr 1; funext q
      refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
      · simp [IndTerm.openInd_bvar]
      · simp [hbLift_eq, IndTerm.openInd_of_isLC (hargs r₀)]
    change TPCCtx R Γj
      (.eqRing ((tF fun v ↦ P v + Q v).openInd 0 (.fvar j))
        (.add ((tF P).openInd 0 (.fvar j)) ((tF Q).openInd 0 (.fvar j))))
    rw [hop (fun v ↦ P v + Q v), hop P, hop Q]
    let cPQ : RingTerm R := .app (k + 1)
      (fun w ↦ (P (fun r ↦ w r.castSucc) + Q (fun r ↦ w r.castSucc)).coeff
        (monomialAt (w (Fin.last k)))) (Fin.snoc args (.fvar j))
    let cP : RingTerm R := .app (k + 1)
      (fun w ↦ (P (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
      (Fin.snoc args (.fvar j))
    let cQ : RingTerm R := .app (k + 1)
      (fun w ↦ (Q (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
      (Fin.snoc args (.fvar j))
    have hcPQ : cPQ.IsLC := snoc_isLCAt hargs trivial
    have hcP : cP.IsLC := snoc_isLCAt hargs trivial
    have hcQ : cQ.IsLC := snoc_isLCAt hargs trivial
    have hm : (monomialEvalTerm R D (.fvar j)).IsLC := monomialEvalTerm_isLCAt D (hs := trivial)
    have hce : TPCCtx R Γj (.eqRing cPQ (.add cP cQ)) := by
      refine tpcCtx_of_pureIndex_valid hΓj ⟨hcPQ, ⟨hcP, hcQ⟩⟩ rfl rfl fun A α ↦ ?_
      simp [cPQ, cP, cQ, satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil,
        satisfiesAlgAt_eqRing, evalAlgRingAt_app, evalAlgRingAt_add]
    exact tpc_eqRing_trans (tpc_congr_mul hce (tpc_eqRing_refl hΓj hm))
      (tpc_right_distrib hΓj hcP hcQ hm)
  exact tpc_eqRing_trans hpPQ
    (tpc_eqRing_trans hsum_congr
      (tpc_eqRing_trans (bigSum_add_provable 0 hΓ hMAll_lc (htF_lc P) (htF_lc Q))
        (tpc_congr_add
          (tpc_eqRing_trans (tpc_eqRing_symm hpP) (tpc_eqRing_symm hP_D))
          (tpc_eqRing_trans (tpc_eqRing_symm hpQ) (tpc_eqRing_symm hQ_D)))))

private theorem coeff_mul_monomialAt_double_sum (p q : MvPolynomial ℕ R) (r : ℕ) :
    (∑ i ∈ Finset.range (polyIdxBound p),
      ∑ j ∈ Finset.range (polyIdxBound q),
        p.coeff (monomialAt i) * q.coeff (monomialAt j) *
          (if monomialMulIdx i j = r then (1 : R) else 0)) =
      (p * q).coeff (monomialAt r) := by
  classical
  let MP := polyIdxBound p
  let MQ := polyIdxBound q
  let S₁ : Finset (ℕ × ℕ) :=
    ((Finset.range MP) ×ˢ (Finset.range MQ)).filter fun ij ↦ monomialMulIdx ij.1 ij.2 = r
  let emb : ((ℕ →₀ ℕ) × (ℕ →₀ ℕ)) ↪ (ℕ × ℕ) :=
    ⟨fun mm ↦ (monomialIdx mm.1, monomialIdx mm.2), fun a b h ↦ by
      injection h with h₁ h₂
      exact Prod.ext (by simpa using congrArg monomialAt h₁)
        (by simpa using congrArg monomialAt h₂)⟩
  let S₂ : Finset (ℕ × ℕ) := (Finset.antidiagonal (monomialAt r)).map emb
  have hlhs : (∑ i ∈ Finset.range MP, ∑ j ∈ Finset.range MQ,
      p.coeff (monomialAt i) * q.coeff (monomialAt j) *
        (if monomialMulIdx i j = r then (1 : R) else 0)) =
      ∑ ij ∈ S₁, p.coeff (monomialAt ij.1) * q.coeff (monomialAt ij.2) := by
    rw [← Finset.sum_product', Finset.sum_filter]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    by_cases h : monomialMulIdx ij.1 ij.2 = r <;> simp [h]
  have hsub : S₁ ⊆ S₂ := by
    intro ij hij
    obtain ⟨_, hmul⟩ := Finset.mem_filter.mp hij
    refine Finset.mem_map.mpr ⟨(monomialAt ij.1, monomialAt ij.2), ?_, ?_⟩
    · rw [Finset.mem_antidiagonal, ← monomialAt_mulIdx, hmul]
    · exact Prod.ext (monomialIdx_monomialAt ij.1) (monomialIdx_monomialAt ij.2)
  have hzero_diff : ∀ ij ∈ S₂, ij ∉ S₁ →
      p.coeff (monomialAt ij.1) * q.coeff (monomialAt ij.2) = 0 := by
    intro ij hij₂ hij₁
    obtain ⟨mm, hmm, rfl⟩ := Finset.mem_map.mp hij₂
    have hmul : monomialMulIdx (monomialIdx mm.1) (monomialIdx mm.2) = r := by
      have hAt : monomialAt (monomialMulIdx (monomialIdx mm.1) (monomialIdx mm.2)) =
          monomialAt r := by
        rw [monomialAt_mulIdx, monomialAt_monomialIdx, monomialAt_monomialIdx,
          Finset.mem_antidiagonal.mp hmm]
      exact (monomialIdx_monomialAt _).symm.trans
        ((congrArg monomialIdx hAt).trans (monomialIdx_monomialAt r))
    by_cases h1 : monomialIdx mm.1 < MP
    · have h2 : ¬ (monomialIdx mm.2 < MQ) := fun h2 ↦
        hij₁ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1,
          Finset.mem_range.mpr h2⟩, hmul⟩)
      change p.coeff (monomialAt (monomialIdx mm.1)) *
        q.coeff (monomialAt (monomialIdx mm.2)) = 0
      rw [coeff_monomialAt_eq_zero_of_ge_bound q (Nat.le_of_not_lt h2), mul_zero]
    · change p.coeff (monomialAt (monomialIdx mm.1)) *
        q.coeff (monomialAt (monomialIdx mm.2)) = 0
      rw [coeff_monomialAt_eq_zero_of_ge_bound p (Nat.le_of_not_lt h1), zero_mul]
  rw [hlhs, Finset.sum_subset hsub hzero_diff, Finset.sum_map, coeff_mul]
  refine Finset.sum_congr rfl fun mm _ ↦ ?_
  change p.coeff (monomialAt (monomialIdx mm.1)) *
    q.coeff (monomialAt (monomialIdx mm.2)) = _
  simp

/-- **Lemma `lm:eval`, Item 3** (`BA-SoS-full-version.tex:2817-2850`):
$\mathsf{TPC}_{\mathcal{R}}$ proves $(P \cdot Q)[X]_{d + e} = P[X]_d \cdot Q[X]_e$. -/
theorem lm_eval_mul {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {k : ℕ} (d e : ℕ) (P Q : (Fin k → ℕ) → MvPolynomial ℕ R)
    (hP : ∀ v, (P v).totalDegree ≤ d) (hQ : ∀ v, (Q v).totalDegree ≤ e)
    {args : Fin k → IndTerm} (hargs : ∀ r, (args r).IsLC) :
    TPCCtx R Γ
      (.eqRing (polyFamilyEvalTerm (d + e) (fun v ↦ P v * Q v) args)
        (.mul (polyFamilyEvalTerm d P args) (polyFamilyEvalTerm e Q args))) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  let MP : (Fin k → ℕ) → ℕ := fun v ↦ polyIdxBound (P v)
  let MQ : (Fin k → ℕ) → ℕ := fun v ↦ polyIdxBound (Q v)
  let MProd : (Fin k → ℕ) → ℕ := fun v ↦
    max (polyIdxBound (P v * Q v))
      (((Finset.range (MP v)).biUnion fun i ↦
          (Finset.range (MQ v)).image fun j ↦ monomialMulIdx i j + 1).sup id)
  have hMP_lc : (IndTerm.app k MP args).IsLC := hargs
  have hMQ_lc : (IndTerm.app k MQ args).IsLC := hargs
  have hMProd_lc : (IndTerm.app k MProd args).IsLC := hargs
  have hmul_lt_MProd : ∀ v i j, i < MP v → j < MQ v → monomialMulIdx i j < MProd v := by
    intro v i j hi hj
    have hmem : monomialMulIdx i j + 1 ∈
        (Finset.range (MP v)).biUnion fun i' ↦
          (Finset.range (MQ v)).image fun j' ↦ monomialMulIdx i' j' + 1 :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
        Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩⟩
    have hle : monomialMulIdx i j + 1 ≤ MProd v :=
      (Finset.le_sup (f := id) hmem).trans (le_max_right _ _)
    omega
  have hbLift_eq : (fun r ↦ (args r).bvarLift 0) = args :=
    funext fun r ↦ IndTerm.bvarLift_of_isLC (hargs r) 0
  let sP : RingTerm R :=
    .mul (.app (k + 1) (fun w ↦ (P (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
        (Fin.snoc (fun r ↦ (args r).bvarLift 0) (.bvar 0)))
      (monomialEvalTerm R d (.bvar 0))
  let sQ : RingTerm R :=
    .mul (.app (k + 1) (fun w ↦ (Q (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
        (Fin.snoc (fun r ↦ (args r).bvarLift 0) (.bvar 0)))
      (monomialEvalTerm R e (.bvar 0))
  have hsP_lc : sP.IsLCAt 1 0 :=
    ⟨snoc_isLCAt (fun r ↦ IndTerm.bvarLift_isLCAt (hargs r)) Nat.zero_lt_one,
      monomialEvalTerm_isLCAt d Nat.zero_lt_one⟩
  have hsQ_lc : sQ.IsLCAt 1 0 :=
    ⟨snoc_isLCAt (fun r ↦ IndTerm.bvarLift_isLCAt (hargs r)) Nat.zero_lt_one,
      monomialEvalTerm_isLCAt e Nat.zero_lt_one⟩
  let qSum : RingTerm R := polyFamilyEvalTerm e Q args
  have hqSum_lc : qSum.IsLC := polyEvalTerm_isLCAt e _ _ hargs
  let prodBody : RingTerm R :=
    .mul (.mul
        (.app (k + 1) (fun w ↦ (P (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
          (Fin.snoc args (.bvar 1)))
        (.app (k + 1) (fun w ↦ (Q (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
          (Fin.snoc args (.bvar 0))))
      (monomialEvalTerm R (d + e) (.binApp monomialMulIdx (.bvar 1) (.bvar 0)))
  have hprodBody_lc : prodBody.IsLCAt 2 0 :=
    ⟨⟨snoc_isLCAt (fun r ↦ IndTerm.isLCAt_of_isLC (hargs r) 2) (show (1 : ℕ) < 2 by omega),
      snoc_isLCAt (fun r ↦ IndTerm.isLCAt_of_isLC (hargs r) 2) (show (0 : ℕ) < 2 by omega)⟩,
      monomialEvalTerm_isLCAt (d + e)
        (IndTerm.binApp_isLCAt _ (show (1 : ℕ) < 2 by omega) (show (0 : ℕ) < 2 by omega))⟩
  have hdist1 := bigSum_mul_right_provable 0 hΓ (n := .app k MP args) hMP_lc hsP_lc hqSum_lc
  have hdist2 : TPCCtx R Γ
      (.eqRing (.bigSum 0 (.app k MP args) (.mul sP qSum))
        (.bigSum 0 (.app k MP args) (.bigSum 0 (.app k MQ args) prodBody))) := by
    refine bigSum_congr_of_fresh 0 0 hΓ hMP_lc
      ⟨hsP_lc, RingTerm.isLCAt_mono_ind hqSum_lc (Nat.zero_le 1)⟩
      ⟨IndTerm.isLCAt_of_isLC hMQ_lc 1, hprodBody_lc⟩ ∅ fun i _ ↦ ?_
    let Γi := (Formula.ltInd (.fvar i) (.app k MP args)) :: Γ
    have hΓi : ∀ ψ ∈ Γi, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar i) trivial hMP_lc, hΓ⟩
    have hop_sP : sP.openInd 0 (.fvar i) =
        .mul (.app (k + 1) (fun w ↦ (P (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
            (Fin.snoc args (.fvar i)))
          (monomialEvalTerm R d (.fvar i)) := by
      dsimp only [sP, RingTerm.openInd_fvar, RingTerm.openInd_bvar, RingTerm.openInd_oracle,
        RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg, RingTerm.openInd_mul,
        RingTerm.openInd_bigSum]
      rw [monomialEvalTerm_openInd]
      simp only [IndTerm.openInd_bvar, ↓reduceIte]
      congr 1; congr 1; funext q
      refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
      · simp [IndTerm.openInd_bvar]
      · simp [hbLift_eq, IndTerm.openInd_of_isLC (hargs r₀)]
    let sPi := sP.openInd 0 (.fvar i)
    have hsPi_lc : sPi.IsLC := RingTerm.openInd_isLCAt hsP_lc (u := .fvar i) trivial
    have hop_L : (RingTerm.mul sP qSum).openInd 0 (.fvar i) = .mul sPi qSum := by
      simp [RingTerm.openInd_mul, RingTerm.openInd_of_isLCAt hqSum_lc le_rfl (.fvar i), sPi]
    have hop_R : (RingTerm.bigSum 0 (.app k MQ args) prodBody).openInd 0 (.fvar i) =
        .bigSum 0 (.app k MQ args) (prodBody.openInd 1 (.fvar i)) := by
      simp [RingTerm.openInd_bigSum, IndTerm.openInd_of_isLC hMQ_lc 0 (.fvar i)]
    rw [hop_L, hop_R]
    refine tpc_eqRing_trans (bigSum_mul_left_provable 0 hΓi hMQ_lc hsPi_lc hsQ_lc) ?_
    refine bigSum_congr_of_fresh 0 0 hΓi hMQ_lc
      ⟨RingTerm.isLCAt_mono_ind hsPi_lc (Nat.zero_le 1), hsQ_lc⟩
      (RingTerm.openInd_succ_isLCAt (s := .fvar i) trivial 0 hprodBody_lc) ∅ fun j _ ↦ ?_
    let Γij := (Formula.ltInd (.fvar j) (.app k MQ args)) :: Γi
    have hΓij : ∀ ψ ∈ Γij, ψ.IsLC :=
      List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hMQ_lc, hΓi⟩
    have hop_sQ : sQ.openInd 0 (.fvar j) =
        .mul (.app (k + 1) (fun w ↦ (Q (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
            (Fin.snoc args (.fvar j)))
          (monomialEvalTerm R e (.fvar j)) := by
      dsimp only [sQ, RingTerm.openInd_fvar, RingTerm.openInd_bvar, RingTerm.openInd_oracle,
        RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg, RingTerm.openInd_mul,
        RingTerm.openInd_bigSum]
      rw [monomialEvalTerm_openInd]
      simp only [IndTerm.openInd_bvar, ↓reduceIte]
      congr 1; congr 1; funext q
      refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
      · simp [IndTerm.openInd_bvar]
      · simp [hbLift_eq, IndTerm.openInd_of_isLC (hargs r₀)]
    let aPi : RingTerm R :=
      .app (k + 1) (fun w ↦ (P (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
        (Fin.snoc args (.fvar i))
    let aQj : RingTerm R :=
      .app (k + 1) (fun w ↦ (Q (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
        (Fin.snoc args (.fvar j))
    let mPi : RingTerm R := monomialEvalTerm R d (.fvar i)
    let mQj : RingTerm R := monomialEvalTerm R e (.fvar j)
    let mK : RingTerm R := monomialEvalTerm R (d + e) (.binApp monomialMulIdx (.fvar i) (.fvar j))
    have haPi : aPi.IsLC := snoc_isLCAt hargs trivial
    have haQj : aQj.IsLC := snoc_isLCAt hargs trivial
    have hmPi : mPi.IsLC := monomialEvalTerm_isLCAt d (hs := trivial)
    have hmQj : mQj.IsLC := monomialEvalTerm_isLCAt e (hs := trivial)
    have hmK : mK.IsLC := monomialEvalTerm_isLCAt (d + e)
      (IndTerm.binApp_isLC _ (by trivial) (by trivial))
    have hop_pb : (prodBody.openInd 1 (.fvar i)).openInd 0 (.fvar j) =
        .mul (.mul aPi aQj) mK := by
      dsimp only [prodBody, RingTerm.openInd_fvar, RingTerm.openInd_bvar,
        RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add,
        RingTerm.openInd_neg, RingTerm.openInd_mul, RingTerm.openInd_bigSum, aPi, aQj, mK]
      rw [monomialEvalTerm_openInd, monomialEvalTerm_openInd]
      congr 1
      · congr 1
        · congr 1; funext q
          refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
          · simp [IndTerm.openInd_fvar, IndTerm.openInd_bvar]
          · simp [IndTerm.openInd_of_isLC (hargs r₀)]
        · congr 1; funext q
          refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
          · simp [IndTerm.openInd_bvar]
          · simp [IndTerm.openInd_of_isLC (hargs r₀)]
      · congr 1
        dsimp only [IndTerm.binApp_eq_app, IndTerm.openInd_fvar, IndTerm.openInd_bvar,
          IndTerm.openInd_app]
        congr 1; funext q
        by_cases hq0 : q.val =
          0 <;> simp [hq0, IndTerm.openInd_fvar, IndTerm.openInd_bvar]
    change TPCCtx R Γij
      (.eqRing (.mul (sPi.openInd 0 (.fvar j)) (sQ.openInd 0 (.fvar j)))
        ((prodBody.openInd 1 (.fvar i)).openInd 0 (.fvar j)))
    rw [RingTerm.openInd_of_isLCAt hsPi_lc le_rfl (.fvar j), hop_pb,
      show sPi = .mul aPi mPi from hop_sP, hop_sQ]
    have hreassoc : TPCCtx R Γij
        (.eqRing (.mul (.mul aPi mPi) (.mul aQj mQj)) (.mul (.mul aPi aQj) (.mul mPi mQj))) :=
      tpc_eqRing_trans (tpc_mul_assoc hΓij haPi hmPi ⟨haQj, hmQj⟩)
        (tpc_eqRing_trans
          (tpc_congr_mul (tpc_eqRing_refl hΓij haPi)
            (tpc_eqRing_trans (tpc_eqRing_symm (tpc_mul_assoc hΓij hmPi haQj hmQj))
              (tpc_eqRing_trans
                (tpc_congr_mul (tpc_mul_comm hΓij hmPi haQj) (tpc_eqRing_refl hΓij hmQj))
                (tpc_mul_assoc hΓij haQj hmPi hmQj))))
          (tpc_eqRing_symm (tpc_mul_assoc hΓij haPi haQj ⟨hmPi, hmQj⟩)))
    let degBoth : Formula R :=
      (Formula.leInd R (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ .fvar i)) (.const d)).and
      (.leInd R (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ .fvar j)) (.const e))
    have hdegBoth_lc : degBoth.IsLC :=
      ⟨Formula.leInd_isLC (R := R) (fun _ ↦ trivial) (IndTerm.const_isLC d),
        Formula.leInd_isLC (R := R) (fun _ ↦ trivial) (IndTerm.const_isLC e)⟩
    have hlem : TPCCtx R Γij ((degBoth.not).or degBoth) :=
      CtxNoRingQ.ofFOL hAx hΓij (.lem hdegBoth_lc)
    refine tpc_eqRing_trans hreassoc (CtxNoRingQ.or_elim hAx hlem ?_ ?_)
    · have hΔ0 : ∀ ψ ∈ (degBoth.not) :: Γij, ψ.IsLC :=
        List.forall_mem_cons.mpr ⟨hdegBoth_lc, hΓij⟩
      have hab0_imp : TPCCtx R ((degBoth.not) :: Γij)
          ((degBoth.not).imp (.eqRing (.mul aPi aQj) (.zero R))) := by
        refine tpcCtx_of_pureIndex_valid hΔ0
          (show ((degBoth.not).imp (.eqRing (.mul aPi aQj) (.zero R))).IsLC from
            ⟨hdegBoth_lc, ⟨⟨haPi, haQj⟩, RingTerm.zero_isLC R⟩⟩) rfl rfl fun A α ↦ ?_
        change (¬ ¬ SatisfiesAlgAt A α [] [] degBoth) ∨
          evalAlgRingAt A α [] [] (.mul aPi aQj) = evalAlgRingAt A α [] [] (.zero R)
        by_cases hb : monomialDeg (α.ind i) ≤ d ∧ monomialDeg (α.ind j) ≤ e
        · left
          intro hnot; apply hnot
          refine ⟨?_, ?_⟩
          · simp only [Formula.leInd_eq_ltInd_succ, Formula.ltInd_eq_eqInd,
            IndTerm.ltChar_eq_binApp, IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp,
            IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
            satisfiesAlgAt_eqInd, evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero,
            Fin.val_one, one_ne_zero, ↓reduceIte]
            exact ite_eq_left (Nat.lt_succ_of_le hb.1)
          · simp only [Formula.leInd_eq_ltInd_succ, Formula.ltInd_eq_eqInd,
            IndTerm.ltChar_eq_binApp, IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp,
            IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
            satisfiesAlgAt_eqInd, evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero,
            Fin.val_one, one_ne_zero, ↓reduceIte]
            exact ite_eq_left (Nat.lt_succ_of_le hb.2)
        · right
          simp only [aPi, aQj, RingTerm.zero_eq_const, RingTerm.const_eq_app,
            evalAlgRingAt_app, evalAlgRingAt_mul, evalIndTermAt_fvar, Fin.snoc_castSucc,
            Fin.snoc_last, Algebra.algebraMap_self, RingHom.id_apply]
          by_cases h1 : monomialDeg (α.ind i) ≤ d
          · have h2 : e < monomialDeg (α.ind j) := by omega
            rw [coeff_monomialAt_eq_zero_of_gt_deg (hQ _) h2, mul_zero]
          · have h1' : d < monomialDeg (α.ind i) := by omega
            rw [coeff_monomialAt_eq_zero_of_gt_deg (hP _) h1', zero_mul]
      have hab0 := CtxNoRingQ.mp hAx hab0_imp (CtxNoRingQ.hyp hΔ0 List.mem_cons_self)
      exact tpc_eqRing_trans
        (tpc_eqRing_trans
          (tpc_congr_mul hab0 (tpc_eqRing_refl hΔ0 (t := .mul mPi mQj) ⟨hmPi, hmQj⟩))
          (tpc_zero_mul hΔ0 (a := .mul mPi mQj) ⟨hmPi, hmQj⟩))
        (tpc_eqRing_symm
          (tpc_eqRing_trans (tpc_congr_mul hab0 (tpc_eqRing_refl hΔ0 hmK))
            (tpc_zero_mul hΔ0 hmK)))
    · have hΔ1 := List.forall_mem_cons.mpr ⟨hdegBoth_lc, hΓij⟩
      have hbhyp : TPCCtx R (degBoth :: Γij) degBoth := CtxNoRingQ.hyp hΔ1 List.mem_cons_self
      have hmm := monomialEval_mul_provable d e (s_i := .fvar i) (s_j := .fvar j) trivial trivial
        (CtxNoRingQ.and_left hAx hbhyp) (CtxNoRingQ.and_right hAx hbhyp)
      exact tpc_congr_mul (tpc_eqRing_refl hΔ1 (t := .mul aPi aQj) ⟨haPi, haQj⟩) hmm
  let deltaMulEq (s_i s_j s_r : IndTerm) : RingTerm R :=
    .app 3 (fun u ↦ if monomialMulIdx (u 0) (u 1) = u 2 then (1 : R) else 0)
      (fun q ↦ if q.val = 0 then s_i else if q.val = 1 then s_j else s_r)
  let tripleTerm : RingTerm R :=
    .mul (.mul
        (.app (k + 1) (fun w ↦ (P (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
          (Fin.snoc args (.bvar 2)))
        (.app (k + 1) (fun w ↦ (Q (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
          (Fin.snoc args (.bvar 1))))
      (.mul (deltaMulEq (.bvar 2) (.bvar 1) (.bvar 0)) (monomialEvalTerm R (d + e) (.bvar 0)))
  have htriple_lc : tripleTerm.IsLCAt 3 0 :=
    ⟨⟨snoc_isLCAt (fun r ↦ IndTerm.isLCAt_of_isLC (hargs r) 3) (show (2 : ℕ) < 3 by omega),
      snoc_isLCAt (fun r ↦ IndTerm.isLCAt_of_isLC (hargs r) 3) (show (1 : ℕ) < 3 by omega)⟩,
      ⟨fun q ↦ by
          dsimp only
          by_cases h0 : q.val = 0
          · rw [ite_eq_left h0]; exact (show (2 : ℕ) < 3 by omega)
          · rw [ite_eq_right h0]
            by_cases h1 : q.val = 1
            · rw [ite_eq_left h1]; exact (show (1 : ℕ) < 3 by omega)
            · rw [ite_eq_right h1]; exact (show (0 : ℕ) < 3 by omega),
        monomialEvalTerm_isLCAt (d + e) (show (0 : ℕ) < 3 by omega)⟩⟩
  have hexpand_r : TPCCtx R Γ
      (.eqRing (.bigSum 0 (.app k MP args) (.bigSum 0 (.app k MQ args) prodBody))
        (.bigSum 0 (.app k MP args)
          (.bigSum 0 (.app k MQ args) (.bigSum 0 (.app k MProd args) tripleTerm)))) := by
    refine bigSum_congr_of_fresh 0 0 hΓ hMP_lc
      ⟨IndTerm.isLCAt_of_isLC hMQ_lc 1, hprodBody_lc⟩
      ⟨IndTerm.isLCAt_of_isLC hMQ_lc 1, ⟨IndTerm.isLCAt_of_isLC hMProd_lc 2, htriple_lc⟩⟩ ∅
      fun i _ ↦ ?_
    let Γi := (Formula.ltInd (.fvar i) (.app k MP args)) :: Γ
    have hΓi := List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := R) (s₁ :=
      .fvar i) trivial hMP_lc, hΓ⟩
    simp only [RingTerm.openInd_bigSum, IndTerm.openInd_of_isLC hMQ_lc 0 (.fvar i),
      IndTerm.openInd_of_isLC hMProd_lc 1 (.fvar i)]
    refine bigSum_congr_of_fresh 0 0 hΓi hMQ_lc
      (RingTerm.openInd_succ_isLCAt (s := .fvar i) trivial 0 hprodBody_lc)
      ⟨IndTerm.isLCAt_of_isLC hMProd_lc 1,
        RingTerm.openInd_succ_isLCAt (s := .fvar i) trivial 1 htriple_lc⟩ ∅ fun j _ ↦ ?_
    let Γij := (Formula.ltInd (.fvar j) (.app k MQ args)) :: Γi
    have hΓij := List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := R) (s₁ :=
      .fvar j) trivial hMQ_lc, hΓi⟩
    let aPi : RingTerm R :=
      .app (k + 1) (fun w ↦ (P (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
        (Fin.snoc args (.fvar i))
    let aQj : RingTerm R :=
      .app (k + 1) (fun w ↦ (Q (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
        (Fin.snoc args (.fvar j))
    let s_ij : IndTerm := .binApp monomialMulIdx (.fvar i) (.fvar j)
    have hs_ij : s_ij.IsLC := IndTerm.binApp_isLC _ (by trivial) (by trivial)
    have haPi : aPi.IsLC := snoc_isLCAt hargs trivial
    have haQj : aQj.IsLC := snoc_isLCAt hargs trivial
    have hop_L : (prodBody.openInd 1 (.fvar i)).openInd 0 (.fvar j) =
        .mul (.mul aPi aQj) (monomialEvalTerm R (d + e) s_ij) := by
      dsimp only [prodBody, RingTerm.openInd_fvar, RingTerm.openInd_bvar,
        RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add,
        RingTerm.openInd_neg, RingTerm.openInd_mul, RingTerm.openInd_bigSum, aPi, aQj, s_ij]
      rw [monomialEvalTerm_openInd, monomialEvalTerm_openInd]
      congr 1
      · congr 1
        · congr 1; funext q; refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
          · simp [IndTerm.openInd_fvar, IndTerm.openInd_bvar]
          · simp [IndTerm.openInd_of_isLC (hargs r₀)]
        · congr 1; funext q; refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
          · simp [IndTerm.openInd_bvar]
          · simp [IndTerm.openInd_of_isLC (hargs r₀)]
      · congr 1; dsimp only [IndTerm.binApp_eq_app, IndTerm.openInd_fvar, IndTerm.openInd_bvar,
        IndTerm.openInd_app]
        congr 1; funext q; by_cases hq0 : q.val =
          0 <;> simp [hq0, IndTerm.openInd_fvar, IndTerm.openInd_bvar]
    let innerDelta : RingTerm R :=
      .mul (deltaMulEq (.fvar i) (.fvar j) (.bvar 0)) (monomialEvalTerm R (d + e) (.bvar 0))
    have hinner_lc : innerDelta.IsLCAt 1 0 :=
      ⟨fun q ↦ by
          dsimp only
          by_cases h0 : q.val = 0
          · rw [ite_eq_left h0]; trivial
          · rw [ite_eq_right h0]
            by_cases h1 : q.val = 1
            · rw [ite_eq_left h1]; trivial
            · rw [ite_eq_right h1]; exact Nat.zero_lt_one,
        monomialEvalTerm_isLCAt (d + e) Nat.zero_lt_one⟩
    have hop_R : ((RingTerm.bigSum 0 (.app k MProd args)
        (tripleTerm.openInd 2 (.fvar i))).openInd 0 (.fvar j)) =
        .bigSum 0 (.app k MProd args) (.mul (.mul aPi aQj) innerDelta) := by
      dsimp only [tripleTerm, RingTerm.openInd_fvar, RingTerm.openInd_bvar,
        RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add,
        RingTerm.openInd_neg, RingTerm.openInd_mul, RingTerm.openInd_bigSum, aPi, aQj,
        innerDelta, deltaMulEq]
      rw [IndTerm.openInd_of_isLC hMProd_lc 0 (.fvar j), monomialEvalTerm_openInd,
        monomialEvalTerm_openInd]
      congr 1; congr 1
      · congr 1
        · congr 1; funext q; refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
          · simp [IndTerm.openInd_fvar, IndTerm.openInd_bvar]
          · simp [IndTerm.openInd_of_isLC (hargs r₀)]
        · congr 1; funext q; refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
          · simp [IndTerm.openInd_bvar]
          · simp [IndTerm.openInd_of_isLC (hargs r₀)]
      · congr 1; congr 1; funext q
        by_cases h0 : q.val = 0
        · simp [h0, IndTerm.openInd_fvar, IndTerm.openInd_bvar]
        · by_cases h1 : q.val =
          1 <;> simp [h0, h1, IndTerm.openInd_bvar]
    change TPCCtx R Γij
      (.eqRing ((prodBody.openInd 1 (.fvar i)).openInd 0 (.fvar j))
        ((RingTerm.bigSum 0 (.app k MProd args)
          (tripleTerm.openInd 2 (.fvar i))).openInd 0 (.fvar j)))
    rw [hop_L, hop_R]
    have hlt_ij_imp : TPCCtx R Γij
        (((Formula.ltInd (.fvar i) (.app k MP args)).and
          (.ltInd (.fvar j) (.app k MQ args))).imp
          (.ltInd s_ij (.app k MProd args))) := by
      refine tpcCtx_of_pureIndex_valid hΓij
        ⟨⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar i) trivial hMP_lc,
          Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hMQ_lc⟩,
          Formula.ltInd_isLC (R := R) hs_ij hMProd_lc⟩ rfl rfl fun A α ↦ ?_
      simp only [s_ij, Formula.imp_eq_not_or, Formula.ltInd_eq_eqInd,
        IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
        IndTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil,
        satisfiesAlgAt_eqInd, satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and,
        evalIndTermAt_fvar, evalIndTermAt_app, Fin.val_zero, Fin.val_one, one_ne_zero,
        ↓reduceIte]
      by_cases hb : α.ind i < MP (fun r ↦ evalIndTermAt α.ind [] (args r)) ∧
          α.ind j < MQ (fun r ↦ evalIndTermAt α.ind [] (args r))
      · right; exact ite_eq_left (hmul_lt_MProd _ _ _ hb.1 hb.2)
      · left; intro ⟨h1, h2⟩; apply hb
        refine ⟨?_, ?_⟩
        · by_contra hge; rw [ite_eq_right hge] at h1; exact Nat.zero_ne_one h1
        · by_contra hge; rw [ite_eq_right hge] at h2; exact Nat.zero_ne_one h2
    have hlt_ij := CtxNoRingQ.mp hAx hlt_ij_imp
      (CtxNoRingQ.and_intro hAx (CtxNoRingQ.hyp hΓij (List.mem_cons_of_mem _ List.mem_cons_self))
        (CtxNoRingQ.hyp hΓij List.mem_cons_self))
    have hsingle : TPCCtx R Γij
        (.eqRing (.bigSum 0 (.app k MProd args) innerDelta) (monomialEvalTerm R (d + e) s_ij)) := by
      have hs0 := bigSum_single_eq_ctx 0 (m := s_ij) (n := .app k MProd args) (t := innerDelta)
        hs_ij hMProd_lc hinner_lc hlt_ij fun r _ ↦ by
          let Γr := (Formula.not (.eqInd (.fvar r) s_ij)) ::
            (Formula.ltInd (.fvar r) (.app k MProd args)) :: Γij
          have hΓr : ∀ ψ ∈ Γr, ψ.IsLC := List.forall_mem_cons.mpr
            ⟨(show (Formula.eqInd (R := R) (.fvar r) s_ij).IsLC from ⟨trivial, hs_ij⟩),
            List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar r) trivial hMProd_lc,
              hΓij⟩⟩
          have hop_in : innerDelta.openInd 0 (.fvar r) =
              .mul (deltaMulEq (.fvar i) (.fvar j) (.fvar r))
                (monomialEvalTerm R (d + e) (.fvar r)) := by
            dsimp only [innerDelta, deltaMulEq, RingTerm.openInd_fvar, RingTerm.openInd_bvar,
              RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add,
              RingTerm.openInd_neg, RingTerm.openInd_mul, RingTerm.openInd_bigSum]
            rw [monomialEvalTerm_openInd]
            simp only [IndTerm.openInd_bvar, ↓reduceIte]
            congr 1; congr 1; funext q
            by_cases h0 : q.val = 0
            · simp [h0, IndTerm.openInd_fvar]
            · by_cases h1 : q.val =
              1 <;> simp [h0, h1, IndTerm.openInd_fvar, IndTerm.openInd_bvar]
          change TPCCtx R Γr (.eqRing (innerDelta.openInd 0 (.fvar r)) (.zero R))
          rw [hop_in]
          have hd0_imp : TPCCtx R Γr
              (((Formula.eqInd (.fvar r) s_ij).not).imp
                (.eqRing (deltaMulEq (.fvar i) (.fvar j) (.fvar r)) (.zero R))) := by
            refine tpcCtx_of_pureIndex_valid hΓr
              ⟨(show (Formula.eqInd (R := R) (.fvar r) s_ij).IsLC from ⟨trivial, hs_ij⟩),
                ⟨fun q ↦ by
                  dsimp only
                  by_cases h0 : q.val = 0
                  · rw [ite_eq_left h0]; trivial
                  · rw [ite_eq_right h0]
                    by_cases h1 : q.val = 1
                    · rw [ite_eq_left h1]; trivial
                    · rw [ite_eq_right h1]; trivial, RingTerm.zero_isLC R⟩⟩
              rfl rfl fun A α ↦ ?_
            change (¬ ¬ SatisfiesAlgAt A α [] [] (.eqInd (.fvar r) s_ij)) ∨
              evalAlgRingAt A α [] [] (deltaMulEq (.fvar i) (.fvar j) (.fvar r)) =
                evalAlgRingAt A α [] [] (.zero R)
            have h0q : (if (0 : Fin 3).val = 0 then IndTerm.fvar i else
                if (0 : Fin 3).val = 1 then .fvar j else .fvar r) = .fvar i := rfl
            have h1q : (if (1 : Fin 3).val = 0 then IndTerm.fvar i else
                if (1 : Fin 3).val = 1 then .fvar j else .fvar r) = .fvar j := rfl
            have h2q : (if (2 : Fin 3).val = 0 then IndTerm.fvar i else
                if (2 : Fin 3).val = 1 then .fvar j else .fvar r) = .fvar r := rfl
            by_cases heq_r : α.ind r = monomialMulIdx (α.ind i) (α.ind j)
            · left
              intro hne; apply hne
              simpa [s_ij, IndTerm.binApp_eq_app, satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing,
                satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and,
                satisfiesAlgAt_forallInd, satisfiesAlgAt_existsInd, satisfiesAlgAt_forallRing,
                satisfiesAlgAt_existsRing, evalIndTermAt_fvar, evalIndTermAt_bvar,
                evalIndTermAt_app, one_ne_zero] using heq_r
            · right
              dsimp only [deltaMulEq, RingTerm.zero_eq_const, RingTerm.const_eq_app,
                evalAlgRingAt_fvar, evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app,
                evalAlgRingAt_add, evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum]
              have hne' : monomialMulIdx
                  (evalIndTermAt α.ind []
                    (if (0 : Fin 3).val = 0 then IndTerm.fvar i else
                      if (0 : Fin 3).val = 1 then .fvar j else .fvar r))
                  (evalIndTermAt α.ind []
                    (if (1 : Fin 3).val = 0 then IndTerm.fvar i else
                      if (1 : Fin 3).val = 1 then .fvar j else .fvar r)) ≠
                  evalIndTermAt α.ind []
                    (if (2 : Fin 3).val = 0 then IndTerm.fvar i else
                      if (2 : Fin 3).val = 1 then .fvar j else .fvar r) := by
                rw [h0q, h1q, h2q]; exact Ne.symm heq_r
              rw [ite_eq_right hne']
          have hd0 := CtxNoRingQ.mp hAx hd0_imp (CtxNoRingQ.hyp hΓr List.mem_cons_self)
          exact tpc_eqRing_trans
            (tpc_congr_mul hd0
              (tpc_eqRing_refl hΓr (monomialEvalTerm_isLCAt (d + e) (hs := trivial))))
            (tpc_zero_mul hΓr (monomialEvalTerm_isLCAt (d + e) (hs := trivial)))
      have hop_m : innerDelta.openInd 0 s_ij =
          .mul (deltaMulEq (.fvar i) (.fvar j) s_ij) (monomialEvalTerm R (d + e) s_ij) := by
        dsimp only [innerDelta, deltaMulEq, RingTerm.openInd_fvar, RingTerm.openInd_bvar,
          RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add,
          RingTerm.openInd_neg, RingTerm.openInd_mul, RingTerm.openInd_bigSum]
        rw [monomialEvalTerm_openInd]
        simp only [IndTerm.openInd_bvar, ↓reduceIte]
        congr 1; congr 1; funext q
        by_cases h0 : q.val = 0
        · simp [h0, IndTerm.openInd_fvar]
        · by_cases h1 : q.val =
          1 <;> simp [h0, h1, IndTerm.openInd_fvar, IndTerm.openInd_bvar]
      rw [hop_m] at hs0
      have hd1 : TPCCtx R Γij (.eqRing (deltaMulEq (.fvar i) (.fvar j) s_ij) (.one R)) := by
        refine tpcCtx_of_pureIndex_valid hΓij
          ⟨fun q ↦ by
            dsimp only
            by_cases h0 : q.val = 0
            · rw [ite_eq_left h0]; trivial
            · rw [ite_eq_right h0]
              by_cases h1 : q.val = 1
              · rw [ite_eq_left h1]; trivial
              · rw [ite_eq_right h1]; exact hs_ij, RingTerm.one_isLC R⟩
          rfl rfl fun A α ↦ ?_
        have h0q : (if (0 : Fin 3).val = 0 then IndTerm.fvar i else
            if (0 : Fin 3).val = 1 then .fvar j else s_ij) = .fvar i := rfl
        have h1q : (if (1 : Fin 3).val = 0 then IndTerm.fvar i else
            if (1 : Fin 3).val = 1 then .fvar j else s_ij) = .fvar j := rfl
        have h2q : (if (2 : Fin 3).val = 0 then IndTerm.fvar i else
            if (2 : Fin 3).val = 1 then .fvar j else s_ij) = s_ij := rfl
        change evalAlgRingAt A α [] [] (deltaMulEq (.fvar i) (.fvar j) s_ij) =
          evalAlgRingAt A α [] [] (.one R)
        dsimp only [deltaMulEq, RingTerm.one_eq_const, RingTerm.const_eq_app, evalAlgRingAt_fvar,
          evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add,
          evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum]
        have heq_m : monomialMulIdx
            (evalIndTermAt α.ind []
              (if (0 : Fin 3).val = 0 then IndTerm.fvar i else
                if (0 : Fin 3).val = 1 then .fvar j else s_ij))
            (evalIndTermAt α.ind []
              (if (1 : Fin 3).val = 0 then IndTerm.fvar i else
                if (1 : Fin 3).val = 1 then .fvar j else s_ij)) =
            evalIndTermAt α.ind []
              (if (2 : Fin 3).val = 0 then IndTerm.fvar i else
                if (2 : Fin 3).val = 1 then .fvar j else s_ij) := by
          rw [h0q, h1q, h2q]
          simp [s_ij, IndTerm.binApp_eq_app, evalIndTermAt_fvar, evalIndTermAt_app,
            one_ne_zero]
        rw [ite_eq_left heq_m]
      exact tpc_eqRing_trans hs0
        (tpc_eqRing_trans
          (tpc_congr_mul hd1 (tpc_eqRing_refl hΓij (monomialEvalTerm_isLCAt (d + e) hs_ij)))
          (tpc_one_mul hΓij (monomialEvalTerm_isLCAt (d + e) hs_ij)))
    exact tpc_eqRing_symm
      (tpc_eqRing_trans
        (tpc_eqRing_symm
          (bigSum_mul_left_provable 0 hΓij hMProd_lc (t := .mul aPi aQj) ⟨haPi, haQj⟩ hinner_lc))
        (tpc_congr_mul (tpc_eqRing_refl hΓij (t := .mul aPi aQj) ⟨haPi, haQj⟩) hsingle))
  have hsw_open : ∀ u : IndTerm, u.IsLC →
      (tripleTerm.openInd 2 u).swapBVar01 = tripleTerm.swapBVar01.openInd 2 u := by
    intro u hu
    have hs : ∀ (w : IndTerm) (c : ℕ),
        (w.openInd (c + 2) u).swapBVar c = (w.swapBVar c).openInd (c + 2) u := by
      intro w; induction w with
      | fvar _ => intro _; rfl
      | bvar q =>
        intro c
        by_cases h2 : q = c + 2
        · subst h2
          have hn0 : ¬ (c + 2 = c) := by omega
          have hn1 : ¬ (c + 2 = c + 1) := by omega
          simp only [IndTerm.openInd_bvar, ↓reduceIte, IndTerm.swapBVar_bvar, hn0, hn1]
          have hswap_lc : ∀ x : IndTerm, x.IsLC → x.swapBVar c = x := by
            intro x hx; induction x with
            | fvar _ => rfl
            | bvar z => exact False.elim (Nat.not_lt_zero z hx)
            | app _ _ _ ihx => simp [IndTerm.swapBVar_app, fun r ↦ ihx r (hx r)]
          exact hswap_lc u hu
        · by_cases h0 : q = c
          · subst h0
            have hn2 : ¬ (q = q + 2) := by omega
            have hn1 : ¬ (q + 1 = q + 2) := by omega
            simp only [IndTerm.openInd_bvar, hn2, hn1, ↓reduceIte, IndTerm.swapBVar_bvar]
          · by_cases h1 : q = c + 1
            · subst h1
              have hn2 : ¬ (c + 1 = c + 2) := by omega
              have hn0 : ¬ (c = c + 2) := by omega
              have hn' : ¬ (c + 1 = c) := by omega
              simp only [IndTerm.openInd_bvar, hn2, hn0, hn', ↓reduceIte,
                IndTerm.swapBVar_bvar]
            · simp only [IndTerm.openInd_bvar, h2, h0, h1, ↓reduceIte, IndTerm.swapBVar_bvar]
      | app _ _ _ ihw => intro c; simp [IndTerm.openInd_app, IndTerm.swapBVar_app,
        fun r ↦ ihw r c]
    have hrt : ∀ (w : RingTerm R) (c : ℕ),
        RingTerm.swapBVar01.go c (w.openInd (c + 2) u) =
          (RingTerm.swapBVar01.go c w).openInd (c + 2) u := by
      intro w; induction w with
      | fvar _ | bvar _ => intro _; rfl
      | oracle s => intro c; simp [RingTerm.openInd_oracle, RingTerm.swapBVar01_go_oracle,
        hs s c]
      | app _ _ sub =>
        intro c; simp [RingTerm.openInd_app, RingTerm.swapBVar01_go_app, fun r ↦ hs (sub r) c]
      | add _ _ ih₁ ih₂ => intro c; simp [RingTerm.openInd_add, RingTerm.swapBVar01_go_add,
        ih₁ c, ih₂ c]
      | neg _ ih => intro c; simp [RingTerm.openInd_neg, RingTerm.swapBVar01_go_neg, ih c]
      | mul _ _ ih₁ ih₂ => intro c; simp [RingTerm.openInd_mul, RingTerm.swapBVar01_go_mul,
        ih₁ c, ih₂ c]
      | bigSum _ bd _ ih =>
        intro c
        simp [RingTerm.openInd_bigSum, RingTerm.swapBVar01_go_bigSum, hs bd c,
          show c + 2 + 1 = (c + 1) + 2 by omega, ih (c + 1)]
    exact hrt tripleTerm 0
  have hswap1 : TPCCtx R Γ
      (.eqRing
        (.bigSum 0 (.app k MP args)
          (.bigSum 0 (.app k MQ args) (.bigSum 0 (.app k MProd args) tripleTerm)))
        (.bigSum 0 (.app k MP args)
          (.bigSum 0 (.app k MProd args) (.bigSum 0 (.app k MQ args) tripleTerm.swapBVar01)))) := by
    refine bigSum_congr_of_fresh 0 0 hΓ hMP_lc
      ⟨IndTerm.isLCAt_of_isLC hMQ_lc 1, ⟨IndTerm.isLCAt_of_isLC hMProd_lc 2, htriple_lc⟩⟩
      ⟨IndTerm.isLCAt_of_isLC hMProd_lc 1, ⟨IndTerm.isLCAt_of_isLC hMQ_lc 2,
        swapBVar01_isLCAt_ge (by omega) htriple_lc⟩⟩ ∅ fun i _ ↦ ?_
    let Γi := (Formula.ltInd (.fvar i) (.app k MP args)) :: Γ
    have hΓi := List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := R) (s₁ :=
      .fvar i) trivial hMP_lc, hΓ⟩
    simp only [RingTerm.openInd_bigSum, IndTerm.openInd_of_isLC hMQ_lc 0 (.fvar i),
      IndTerm.openInd_of_isLC hMQ_lc 1 (.fvar i),
      IndTerm.openInd_of_isLC hMProd_lc 0 (.fvar i),
      IndTerm.openInd_of_isLC hMProd_lc 1 (.fvar i)]
    rw [← hsw_open (.fvar i) trivial]
    exact bigSum_comm_provable 0 0 hΓi hMQ_lc hMProd_lc
      (RingTerm.openInd_succ_isLCAt (s := .fvar i) trivial 1 htriple_lc)
  let midSum : RingTerm R := .bigSum 0 (.app k MQ args) tripleTerm.swapBVar01
  have hmidSum_lc : midSum.IsLCAt 2 0 :=
    ⟨IndTerm.isLCAt_of_isLC hMQ_lc 2, swapBVar01_isLCAt_ge (by omega) htriple_lc⟩
  have hswap2 := bigSum_comm_provable 0 0 hΓ (m := .app k MP args) (n := .app k MProd args)
    (t := midSum) hMP_lc hMProd_lc hmidSum_lc
  have hPQ_lc : (IndTerm.app k (fun v ↦ polyIdxBound (P v * Q v)) args).IsLC := hargs
  have hpadPQ : TPCCtx R Γ
      (.eqRing (polyFamilyEvalTerm (d + e) (fun v ↦ P v * Q v) args)
        (polyEvalTerm (d + e) MProd (fun v r ↦ (P v * Q v).coeff (monomialAt r)) args)) := by
    have hle : TPCCtx R Γ
        (.leInd R (.app k (fun v ↦ polyIdxBound (P v * Q v)) args) (.app k MProd args)) := by
      refine tpcCtx_of_pureIndex_valid hΓ (Formula.leInd_isLC (R := R) hPQ_lc hMProd_lc)
        rfl rfl fun _ α ↦ ?_
      simp only [Formula.leInd_eq_ltInd_succ, Formula.ltInd_eq_eqInd,
        IndTerm.ltChar_eq_binApp, IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp,
        IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app, MProd,
        satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
        evalIndTermAt_app, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
      exact ite_eq_left (Nat.lt_succ_of_le (le_max_left _ _))
    refine polyEvalTerm_pad_bound (d + e) _ MProd _ hargs hle fun j ↦ ?_
    let Δ := ((Formula.ltInd (R := R) (.fvar j)
        (.app k (fun v ↦ polyIdxBound (P v * Q v)) args)).not) ::
      (Formula.ltInd (.fvar j) (.app k MProd args)) :: Γ
    have hΔ : ∀ ψ ∈ Δ, ψ.IsLC := List.forall_mem_cons.mpr
      ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hPQ_lc,
      List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hMProd_lc, hΓ⟩⟩
    have himp : TPCCtx R Δ
        (((Formula.ltInd (.fvar j) (.app k (fun v ↦ polyIdxBound (P v * Q v)) args)).not).imp
          (.eqRing
            (.app (k + 1)
              (fun w ↦ (P (fun r ↦ w r.castSucc) * Q (fun r ↦ w r.castSucc)).coeff
                (monomialAt (w (Fin.last k))))
              (Fin.snoc args (.fvar j))) (.zero R))) := by
      refine tpcCtx_of_pureIndex_valid hΔ
        ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hPQ_lc,
          ⟨snoc_isLCAt hargs trivial, RingTerm.zero_isLC R⟩⟩
        rfl rfl fun A α ↦ ?_
      simp only [Formula.imp_eq_not_or, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
        IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
        RingTerm.zero_eq_const, RingTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg,
        satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing,
        satisfiesAlgAt_not, satisfiesAlgAt_or, evalAlgRingAt_app, evalIndTermAt_fvar,
        evalIndTermAt_app, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_zero, Fin.val_one,
        one_ne_zero, ↓reduceIte]
      by_cases hlt : α.ind j <
          polyIdxBound (P (fun r ↦ evalIndTermAt α.ind [] (args r)) *
            Q (fun r ↦ evalIndTermAt α.ind [] (args r)))
      · left; simp [hlt]
      · right; exact coeff_monomialAt_eq_zero_of_ge_bound _ (Nat.le_of_not_lt hlt)
    exact CtxNoRingQ.mp hAx himp (CtxNoRingQ.hyp hΔ List.mem_cons_self)
  have hmatch_r : TPCCtx R Γ
      (.eqRing (.bigSum 0 (.app k MProd args) (.bigSum 0 (.app k MP args) midSum.swapBVar01))
        (polyEvalTerm (d + e) MProd (fun v r ↦ (P v * Q v).coeff (monomialAt r)) args)) := by
    refine bigSum_congr_of_fresh 0 0 hΓ hMProd_lc
      ⟨IndTerm.isLCAt_of_isLC hMP_lc 1, RingTerm.swapBVar01_isLCAt hmidSum_lc⟩
      ⟨snoc_isLCAt (fun r ↦ IndTerm.bvarLift_isLCAt (hargs r)) Nat.zero_lt_one,
        monomialEvalTerm_isLCAt (d + e) Nat.zero_lt_one⟩ ∅ fun r _ ↦ ?_
    let Γr := (Formula.ltInd (.fvar r) (.app k MProd args)) :: Γ
    have hΓr := List.forall_mem_cons.mpr
      ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar r) trivial hMProd_lc, hΓ⟩
    let coeffProdBody : RingTerm R :=
      .mul (.mul
          (.app (k + 1) (fun w ↦ (P (fun q ↦ w q.castSucc)).coeff (monomialAt (w (Fin.last k))))
            (Fin.snoc args (.bvar 1)))
          (.app (k + 1) (fun w ↦ (Q (fun q ↦ w q.castSucc)).coeff (monomialAt (w (Fin.last k))))
            (Fin.snoc args (.bvar 0))))
        (deltaMulEq (.bvar 1) (.bvar 0) (.fvar r))
    have hcpb_lc : coeffProdBody.IsLCAt 2 0 :=
      ⟨⟨snoc_isLCAt (fun r₀ ↦ IndTerm.isLCAt_of_isLC (hargs r₀) 2) (show (1 : ℕ) < 2 by omega),
        snoc_isLCAt (fun r₀ ↦ IndTerm.isLCAt_of_isLC (hargs r₀) 2) (show (0 : ℕ) < 2 by omega)⟩,
        fun q ↦ by
          dsimp only
          by_cases h0 : q.val = 0
          · rw [ite_eq_left h0]; exact (show (1 : ℕ) < 2 by omega)
          · rw [ite_eq_right h0]
            by_cases h1 : q.val = 1
            · rw [ite_eq_left h1]; exact (show (0 : ℕ) < 2 by omega)
            · rw [ite_eq_right h1]; trivial⟩
    let mrTerm : RingTerm R := monomialEvalTerm R (d + e) (.fvar r)
    have hmr_lc : mrTerm.IsLC := monomialEvalTerm_isLCAt (d + e) (hs := trivial)
    have hop_L_r : (RingTerm.bigSum 0 (.app k MP args) midSum.swapBVar01).openInd 0 (.fvar r) =
        .bigSum 0 (.app k MP args) (midSum.swapBVar01.openInd 1 (.fvar r)) := by
      simp [RingTerm.openInd_bigSum, IndTerm.openInd_of_isLC hMP_lc 0 (.fvar r)]
    have hop_R_r : (RingTerm.mul
        (.app (k + 1)
          (fun w ↦ (P (fun q ↦ w q.castSucc) * Q (fun q ↦ w q.castSucc)).coeff
            (monomialAt (w (Fin.last k))))
          (Fin.snoc (fun q ↦ (args q).bvarLift 0) (.bvar 0)))
        (monomialEvalTerm R (d + e) (.bvar 0))).openInd 0 (.fvar r) =
        .mul
          (.app (k + 1)
            (fun w ↦ (P (fun q ↦ w q.castSucc) * Q (fun q ↦ w q.castSucc)).coeff
              (monomialAt (w (Fin.last k))))
            (Fin.snoc args (.fvar r)))
          mrTerm := by
      dsimp only [RingTerm.openInd_fvar, RingTerm.openInd_bvar, RingTerm.openInd_oracle,
        RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg, RingTerm.openInd_mul,
        RingTerm.openInd_bigSum, mrTerm]
      rw [monomialEvalTerm_openInd]
      simp only [IndTerm.openInd_bvar, ↓reduceIte]
      congr 1; congr 1; funext q
      refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
      · simp [IndTerm.openInd_bvar]
      · simp [hbLift_eq, IndTerm.openInd_of_isLC (hargs r₀)]
    rw [hop_L_r, hop_R_r]
    have hfactor : TPCCtx R Γr
        (.eqRing (.bigSum 0 (.app k MP args) (midSum.swapBVar01.openInd 1 (.fvar r)))
          (.mul (.bigSum 0 (.app k MP args) (.bigSum 0 (.app k MQ args) coeffProdBody))
            mrTerm)) := by
      refine tpc_eqRing_trans ?_
        (tpc_eqRing_symm
          (bigSum_mul_right_provable 0 hΓr hMP_lc
            ⟨IndTerm.isLCAt_of_isLC hMQ_lc 1, hcpb_lc⟩ hmr_lc))
      refine bigSum_congr_of_fresh 0 0 hΓr hMP_lc
        (RingTerm.openInd_succ_isLCAt (s := .fvar r) trivial 0
          (RingTerm.swapBVar01_isLCAt hmidSum_lc))
        ⟨⟨IndTerm.isLCAt_of_isLC hMQ_lc 1, hcpb_lc⟩,
          RingTerm.isLCAt_mono_ind hmr_lc (Nat.zero_le 1)⟩ ∅ fun i _ ↦ ?_
      let Γri := (Formula.ltInd (.fvar i) (.app k MP args)) :: Γr
      have hΓri := List.forall_mem_cons.mpr
        ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar i) trivial hMP_lc, hΓr⟩
      rw [swapBVar01_openInd_comm (t := midSum) (u₁ := .fvar i) (u₂ := .fvar r) trivial trivial]
      have hop_mid : (midSum.openInd 1 (.fvar i)).openInd 0 (.fvar r) =
          .bigSum 0 (.app k MQ args)
            (((tripleTerm.openInd 2 (.fvar i)).swapBVar01).openInd 1 (.fvar r)) := by
        simp [midSum, RingTerm.openInd_bigSum, IndTerm.openInd_of_isLC hMQ_lc 1 (.fvar i),
          IndTerm.openInd_of_isLC hMQ_lc 0 (.fvar r), ← hsw_open (.fvar i) trivial]
      have hop_cpb_i : (RingTerm.mul (.bigSum 0 (.app k MQ args) coeffProdBody) mrTerm).openInd 0
          (.fvar i) =
          .mul (.bigSum 0 (.app k MQ args) (coeffProdBody.openInd 1 (.fvar i))) mrTerm := by
        simp [RingTerm.openInd_mul, RingTerm.openInd_bigSum,
          IndTerm.openInd_of_isLC hMQ_lc 0 (.fvar i),
          RingTerm.openInd_of_isLCAt hmr_lc le_rfl (.fvar i)]
      rw [hop_mid, hop_cpb_i]
      refine tpc_eqRing_trans ?_
        (tpc_eqRing_symm
          (bigSum_mul_right_provable 0 hΓri hMQ_lc
            (RingTerm.openInd_succ_isLCAt (s := .fvar i) trivial 0 hcpb_lc) hmr_lc))
      refine bigSum_congr_of_fresh 0 0 hΓri hMQ_lc
        (RingTerm.openInd_succ_isLCAt (s := .fvar r) trivial 0
          (RingTerm.swapBVar01_isLCAt
            (RingTerm.openInd_succ_isLCAt (s := .fvar i) trivial 1 htriple_lc)))
        ⟨RingTerm.openInd_succ_isLCAt (s := .fvar i) trivial 0 hcpb_lc,
          RingTerm.isLCAt_mono_ind hmr_lc (Nat.zero_le 1)⟩ ∅ fun j _ ↦ ?_
      let Γrij := (Formula.ltInd (.fvar j) (.app k MQ args)) :: Γri
      have hΓrij := List.forall_mem_cons.mpr
        ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hMQ_lc, hΓri⟩
      rw [swapBVar01_openInd_comm (t := tripleTerm.openInd 2 (.fvar i))
        (u₁ := .fvar j) (u₂ := .fvar r) trivial trivial]
      let aPi : RingTerm R :=
        .app (k + 1) (fun w ↦ (P (fun q ↦ w q.castSucc)).coeff (monomialAt (w (Fin.last k))))
          (Fin.snoc args (.fvar i))
      let aQj : RingTerm R :=
        .app (k + 1) (fun w ↦ (Q (fun q ↦ w q.castSucc)).coeff (monomialAt (w (Fin.last k))))
          (Fin.snoc args (.fvar j))
      let del_ijr : RingTerm R := deltaMulEq (.fvar i) (.fvar j) (.fvar r)
      have haPi : aPi.IsLC := snoc_isLCAt hargs trivial
      have haQj : aQj.IsLC := snoc_isLCAt hargs trivial
      have hdel_lc : del_ijr.IsLC := fun q ↦ by
        dsimp only
        by_cases h0 : q.val = 0
        · rw [ite_eq_left h0]; trivial
        · rw [ite_eq_right h0]
          by_cases h1 : q.val = 1
          · rw [ite_eq_left h1]; trivial
          · rw [ite_eq_right h1]; trivial
      have hop_t3 : ((tripleTerm.openInd 2 (.fvar i)).openInd 1 (.fvar j)).openInd 0 (.fvar r) =
          .mul (.mul aPi aQj) (.mul del_ijr mrTerm) := by
        dsimp only [tripleTerm, RingTerm.openInd_fvar, RingTerm.openInd_bvar,
          RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add,
          RingTerm.openInd_neg, RingTerm.openInd_mul, RingTerm.openInd_bigSum, aPi, aQj, del_ijr,
          mrTerm, deltaMulEq]
        rw [monomialEvalTerm_openInd, monomialEvalTerm_openInd, monomialEvalTerm_openInd]
        simp only [IndTerm.openInd_bvar]
        congr 1
        · congr 1
          · congr 1; funext q; refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
            · simp [IndTerm.openInd_fvar, IndTerm.openInd_bvar]
            · simp [IndTerm.openInd_of_isLC (hargs r₀)]
          · congr 1; funext q; refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
            · simp [IndTerm.openInd_fvar, IndTerm.openInd_bvar]
            · simp [IndTerm.openInd_of_isLC (hargs r₀)]
        · congr 1; congr 1; funext q
          by_cases h0 : q.val = 0
          · simp [h0, IndTerm.openInd_fvar, IndTerm.openInd_bvar]
          · by_cases h1 : q.val =
            1 <;> simp [h0, h1, IndTerm.openInd_fvar, IndTerm.openInd_bvar]
      have hop_cpb3 : (RingTerm.mul (coeffProdBody.openInd 1 (.fvar i)) mrTerm).openInd 0
          (.fvar j) =
          .mul (.mul (.mul aPi aQj) del_ijr) mrTerm := by
        dsimp only [coeffProdBody, RingTerm.openInd_fvar, RingTerm.openInd_bvar,
          RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add,
          RingTerm.openInd_neg, RingTerm.openInd_mul, RingTerm.openInd_bigSum, aPi, aQj, del_ijr,
          deltaMulEq]
        rw [RingTerm.openInd_of_isLCAt hmr_lc le_rfl (.fvar j)]
        congr 1; congr 1
        · congr 1
          · congr 1; funext q; refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
            · simp [IndTerm.openInd_fvar, IndTerm.openInd_bvar]
            · simp [IndTerm.openInd_of_isLC (hargs r₀)]
          · congr 1; funext q; refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
            · simp [IndTerm.openInd_bvar]
            · simp [IndTerm.openInd_of_isLC (hargs r₀)]
        · congr 1; funext q
          by_cases h0 : q.val = 0
          · simp [h0, IndTerm.openInd_fvar, IndTerm.openInd_bvar]
          · by_cases h1 : q.val =
            1 <;> simp [h0, h1, IndTerm.openInd_fvar, IndTerm.openInd_bvar]
      rw [hop_t3, hop_cpb3]
      exact tpc_eqRing_symm (tpc_mul_assoc hΓrij ⟨haPi, haQj⟩ hdel_lc hmr_lc)
    have hcoeff_prod : TPCCtx R Γr
        (.eqRing (.bigSum 0 (.app k MP args) (.bigSum 0 (.app k MQ args) coeffProdBody))
          (.app (k + 1)
            (fun w ↦ (P (fun q ↦ w q.castSucc) * Q (fun q ↦ w q.castSucc)).coeff
              (monomialAt (w (Fin.last k))))
            (Fin.snoc args (.fvar r)))) := by
      refine tpcCtx_of_pureIndex_valid hΓr
        ⟨⟨hMP_lc, ⟨IndTerm.isLCAt_of_isLC hMQ_lc 1, hcpb_lc⟩⟩, snoc_isLCAt hargs trivial⟩
        rfl
        (by
          dsimp only [coeffProdBody, deltaMulEq, Formula.freeRingVars_eqInd,
            Formula.freeRingVars_eqRing, Formula.freeRingVars_not, Formula.freeRingVars_or,
            Formula.freeRingVars_and, Formula.freeRingVars_forallInd,
            Formula.freeRingVars_existsInd, Formula.freeRingVars_forallRing,
            Formula.freeRingVars_existsRing, RingTerm.freeRingVars_fvar,
            RingTerm.freeRingVars_bvar, RingTerm.freeRingVars_oracle, RingTerm.freeRingVars_app,
            RingTerm.freeRingVars_add, RingTerm.freeRingVars_neg, RingTerm.freeRingVars_mul,
            RingTerm.freeRingVars_bigSum]
          simp)
        fun A α ↦ ?_
      change evalAlgRingAt A α [] []
          (.bigSum 0 (.app k MP args) (.bigSum 0 (.app k MQ args) coeffProdBody)) =
        evalAlgRingAt A α [] [] _
      let vVec := fun q ↦ evalIndTermAt α.ind [] (args q)
      have hv_bi : ∀ (bi : List ℕ) (q : Fin k),
          evalIndTermAt α.ind bi (args q) = vVec q :=
        fun bi q ↦ evalIndTermAt_of_isLC α.ind bi (hargs q)
      have h0q : ∀ i j, evalIndTermAt α.ind [j, i]
          (if (0 : Fin 3).val = 0 then .bvar 1 else if (0 : Fin 3).val =
            1 then .bvar 0 else .fvar r) =
          i := fun _ _ ↦ rfl
      have h1q : ∀ i j, evalIndTermAt α.ind [j, i]
          (if (1 : Fin 3).val = 0 then .bvar 1 else if (1 : Fin 3).val =
            1 then .bvar 0 else .fvar r) =
          j := fun _ _ ↦ rfl
      have h2q : ∀ i j, evalIndTermAt α.ind [j, i]
          (if (2 : Fin 3).val = 0 then .bvar 1 else if (2 : Fin 3).val =
            1 then .bvar 0 else .fvar r) =
          α.ind r := fun _ _ ↦ rfl
      simp only [coeffProdBody, deltaMulEq, MP, MQ, evalAlgRingAt_app, evalAlgRingAt_mul,
        evalAlgRingAt_bigSum, evalIndTermAt_fvar, evalIndTermAt_bvar, evalIndTermAt_app,
        Fin.snoc_castSucc, Fin.snoc_last, hv_bi, Algebra.algebraMap_self, RingHom.id_apply,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, h0q, h1q, h2q]
      exact coeff_mul_monomialAt_double_sum (P vVec) (Q vVec) (α.ind r)
    exact tpc_eqRing_trans hfactor (tpc_congr_mul hcoeff_prod (tpc_eqRing_refl hΓr hmr_lc))
  exact tpc_eqRing_trans hpadPQ
    (tpc_eqRing_trans (tpc_eqRing_symm hmatch_r)
      (tpc_eqRing_trans (tpc_eqRing_symm hswap2)
        (tpc_eqRing_trans (tpc_eqRing_symm hswap1)
          (tpc_eqRing_trans (tpc_eqRing_symm hexpand_r)
            (tpc_eqRing_trans (tpc_eqRing_symm hdist2) (tpc_eqRing_symm hdist1))))))

end PolyEvalLemmas

end Papers.arxiv_2105_07531
