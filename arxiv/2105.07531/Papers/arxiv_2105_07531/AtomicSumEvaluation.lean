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

public import Papers.arxiv_2105_07531.PolynomialEvaluationLemmas

/-!
# Atomic, Composite, and Bounded-Sum Polynomial Evaluation Identities (§7 of `arXiv:2105.07531`)

This module establishes the first-order evaluation identities inside `TPCCtx R` for constant
polynomials (`constPoly_eval_eq`), variable polynomials (`varPoly_eval_eq`), index-argument
reparameterizations (`polyFamilyEvalTerm_comp_args`), and bounded first-order sums
(`polyFamilySum_eval_eq_bigSum`, `BA-SoS-full-version.tex:2981-2986`).

All results are proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2105_07531.constPoly_eval_eq`: $(C(c(\bar{s})))[X]_d = c(\bar{s})$.
* `Papers.arxiv_2105_07531.varPoly_eval_eq`: $(X_{s(\bar{u})})[X]_d = X(s(\bar{u}))$ for
  $1 \le d$.
* `Papers.arxiv_2105_07531.polyFamilyEvalTerm_comp_args`: index-parameter composition invariance.
* `Papers.arxiv_2105_07531.polyFamilySum_eval_eq_bigSum`: bounded sum evaluation identity.
-/

public section

namespace Papers.arxiv_2105_07531

open MvPolynomial

section AtomicAndSumEval

private theorem evalIndTermAt_of_isLC (α_ind : ℕ → ℕ) (bi : List ℕ) {s : IndTerm}
    (hs : s.IsLC) : evalIndTermAt α_ind bi s = evalIndTermAt α_ind [] s := by
  induction s with
  | fvar _ => rfl
  | bvar k => exact False.elim (Nat.not_lt_zero k hs)
  | app _ _ _ ih => simp [evalIndTermAt_app, fun r ↦ ih r (hs r)]

variable {R : Type*} [CommRing R]

private theorem coeffMonomialBody_openInd {k : ℕ} (d : ℕ)
    (F : (Fin (k + 1) → ℕ) → R) {args : Fin k → IndTerm}
    (hargs : ∀ r, (args r).IsLC) (u : IndTerm) :
    (RingTerm.mul (.app (k + 1) F (Fin.snoc (fun r ↦ (args r).bvarLift 0) (.bvar 0)))
        (monomialEvalTerm R d (.bvar 0))).openInd 0 u =
      .mul (.app (k + 1) F (Fin.snoc args u)) (monomialEvalTerm R d u) := by
  dsimp only [RingTerm.openInd_mul, RingTerm.openInd_app]
  rw [monomialEvalTerm_openInd]
  simp only [IndTerm.openInd_bvar, ↓reduceIte]
  congr 1; congr 1; funext r
  refine Fin.lastCases ?_ (fun r₀ ↦ ?_) r
  · simp [IndTerm.openInd_bvar]
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, IndTerm.bvarLift_of_isLC (hargs r₀) 0,
      IndTerm.openInd_of_isLC (hargs r₀)]

private theorem tpcCtx_app_le_app_of_le {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {k : ℕ} {f g : (Fin k → ℕ) → ℕ} {args : Fin k → IndTerm}
    (hargs : ∀ r, (args r).IsLC) (hle_fn : ∀ v, f v ≤ g v) :
    TPCCtx R Γ (.leInd R (.app k f args) (.app k g args)) := by
  refine tpcCtx_of_pureIndex_valid hΓ (Formula.leInd_isLC (R := R) hargs hargs)
    rfl rfl fun _ α ↦ ?_
  simp only [Formula.leInd_eq_ltInd_succ, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
    IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp, IndTerm.binApp_eq_app,
    IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg,
    satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, evalIndTermAt_app, Fin.val_zero,
    Fin.val_one, one_ne_zero, ↓reduceIte]
  exact ite_eq_left (Nat.lt_succ_of_le (hle_fn _))

/-- First-order evaluation of a constant polynomial family:
$\mathsf{TPC}_{\mathcal{R}} \vdash (C(c(\bar{s})))[X]_d = c(\bar{s})$ for every `d : ℕ`. -/
theorem constPoly_eval_eq {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {k : ℕ} (d : ℕ) (c : (Fin k → ℕ) → R) {args : Fin k → IndTerm}
    (hargs : ∀ r, (args r).IsLC) :
    TPCCtx R Γ
      (.eqRing (polyFamilyEvalTerm d (fun v ↦ MvPolynomial.C (c v)) args)
        (.app k c args)) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  let i₀ : ℕ := monomialIdx 0
  let P : (Fin k → ℕ) → MvPolynomial ℕ R := fun v ↦ MvPolynomial.C (c v)
  let MBig : (Fin k → ℕ) → ℕ := fun v ↦ max (polyIdxBound (P v)) (i₀ + 1)
  have hP_lc : (IndTerm.app k (fun v ↦ polyIdxBound (P v)) args).IsLC := hargs
  have hMBig_lc : (IndTerm.app k MBig args).IsLC := hargs
  have hle : TPCCtx R Γ
      (.leInd R (.app k (fun v ↦ polyIdxBound (P v)) args) (.app k MBig args)) :=
    tpcCtx_app_le_app_of_le hΓ hargs fun _ ↦ le_max_left _ _
  have hpad : TPCCtx R Γ
      (.eqRing (polyFamilyEvalTerm d P args)
        (polyEvalTerm d MBig (fun v i ↦ (P v).coeff (monomialAt i)) args)) :=
    polyEvalTerm_pad_bound d _ MBig _ hargs hle fun j ↦
      tpcCtx_coeff_eq_zero_of_not_lt_bound hΓ P MBig hargs j
  have hlt_i₀ : TPCCtx R Γ (.ltInd (.const i₀) (.app k MBig args)) := by
    refine tpcCtx_of_pureIndex_valid hΓ
      (Formula.ltInd_isLC (R := R) (IndTerm.const_isLC i₀) hMBig_lc) rfl rfl fun _ α ↦ ?_
    simp only [Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app,
      IndTerm.one_eq_const, IndTerm.const_eq_app, MBig, satisfiesStd_eq_satisfiesAlg,
      satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, evalIndTermAt_app, Fin.val_zero,
      Fin.val_one, one_ne_zero, ↓reduceIte]
    exact ite_eq_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self i₀) (le_max_right _ _))
  let body : RingTerm R :=
    .mul (.app (k + 1) (fun w ↦ (P (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
        (Fin.snoc (fun r ↦ (args r).bvarLift 0) (.bvar 0)))
      (monomialEvalTerm R d (.bvar 0))
  have hb_lc : body.IsLCAt 1 0 :=
    ⟨snoc_isLCAt (fun r ↦ IndTerm.bvarLift_isLCAt (hargs r)) Nat.zero_lt_one,
      monomialEvalTerm_isLCAt d Nat.zero_lt_one⟩
  have hop_body : ∀ u : IndTerm, u.IsLC → body.openInd 0 u =
      .mul (.app (k + 1) (fun w ↦ (P (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
          (Fin.snoc args u))
        (monomialEvalTerm R d u) :=
    fun u _ ↦ coeffMonomialBody_openInd d _ hargs u
  have hsingle := bigSum_single_eq_ctx 0 (m := .const i₀) (n := .app k MBig args) (t := body)
    (IndTerm.const_isLC i₀) hMBig_lc hb_lc hlt_i₀ fun j _ ↦ by
      let Γj := (Formula.not (.eqInd (.fvar j) (.const i₀))) ::
        (Formula.ltInd (.fvar j) (.app k MBig args)) :: Γ
      have hΓj : ∀ ψ ∈ Γj, ψ.IsLC := List.forall_mem_cons.mpr
        ⟨(show (Formula.eqInd (R := R) (.fvar j) (.const i₀)).IsLC from
          ⟨trivial, IndTerm.const_isLC i₀⟩),
        List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hMBig_lc,
          hΓ⟩⟩
      change TPCCtx R Γj (.eqRing (body.openInd 0 (.fvar j)) (.zero R))
      rw [hop_body (.fvar j) trivial]
      have hc0_imp : TPCCtx R Γj
          (((Formula.eqInd (.fvar j) (.const i₀)).not).imp
            (.eqRing
              (.app (k + 1)
                (fun w ↦ (P (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
                (Fin.snoc args (.fvar j))) (.zero R))) := by
        refine tpcCtx_of_pureIndex_valid hΓj
          ⟨(show (Formula.eqInd (R := R) (.fvar j) (.const i₀)).IsLC from
            ⟨trivial, IndTerm.const_isLC i₀⟩),
            ⟨snoc_isLCAt hargs trivial, RingTerm.zero_isLC R⟩⟩
          rfl rfl fun A α ↦ ?_
        change (¬ ¬ SatisfiesAlgAt A α [] [] (.eqInd (.fvar j) (.const i₀))) ∨
          evalAlgRingAt A α [] [] _ = evalAlgRingAt A α [] [] (.zero R)
        by_cases hji : α.ind j = i₀
        · left; intro hne; exact hne (by simpa [IndTerm.const_eq_app, satisfiesAlgAt_eqInd,
          satisfiesAlgAt_eqRing, satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and,
          satisfiesAlgAt_forallInd, satisfiesAlgAt_existsInd, satisfiesAlgAt_forallRing,
          satisfiesAlgAt_existsRing, evalIndTermAt_fvar, evalIndTermAt_bvar, evalIndTermAt_app]
            using hji)
        · right
          have hm_ne : monomialAt (α.ind j) ≠ 0 := fun hm ↦
            hji (by rw [← monomialIdx_monomialAt (α.ind j), hm])
          simp [P, RingTerm.zero_eq_const, RingTerm.const_eq_app, evalAlgRingAt_app,
            evalIndTermAt_fvar, Fin.snoc_last, hm_ne.symm]
      have hc0 := CtxNoRingQ.mp hAx hc0_imp (CtxNoRingQ.hyp hΓj List.mem_cons_self)
      exact tpc_eqRing_trans
        (tpc_congr_mul hc0 (tpc_eqRing_refl hΓj (monomialEvalTerm_isLCAt d (hs := trivial))))
        (tpc_zero_mul hΓj (monomialEvalTerm_isLCAt d (hs := trivial)))
  rw [hop_body (.const i₀) (IndTerm.const_isLC i₀)] at hsingle
  have hc_i₀ : TPCCtx R Γ
      (.eqRing
        (.app (k + 1) (fun w ↦ (P (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
          (Fin.snoc args (.const i₀)))
        (.app k c args)) := by
    refine tpcCtx_of_pureIndex_valid hΓ
      ⟨snoc_isLCAt hargs (IndTerm.const_isLC i₀), hargs⟩
      rfl rfl fun A α ↦ ?_
    change evalAlgRingAt A α [] [] _ = evalAlgRingAt A α [] [] _
    simp [P, i₀, IndTerm.const_eq_app, evalAlgRingAt_app, evalIndTermAt_app,
      Fin.snoc_castSucc, Fin.snoc_last]
  have hdeg0 : TPCCtx R Γ
      (.leInd R (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ .const i₀)) (.const 0)) := by
    refine tpcCtx_of_pureIndex_valid hΓ
      (Formula.leInd_isLC (R := R) (fun _ ↦ IndTerm.const_isLC i₀) (IndTerm.const_isLC 0))
      rfl rfl fun _ _ ↦ ?_
    simp [i₀, Formula.leInd_eq_ltInd_succ, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
      IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp, IndTerm.binApp_eq_app,
      IndTerm.one_eq_const, IndTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg,
      satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, evalIndTermAt_app, one_ne_zero]
  have hm_one : TPCCtx R Γ (.eqRing (monomialEvalTerm R d (.const i₀)) (.one R)) :=
    tpc_eqRing_symm (monomialEval_pad_ctx (IndTerm.const_isLC i₀) (Nat.zero_le d) hdeg0)
  exact tpc_eqRing_trans hpad
    (tpc_eqRing_trans hsingle
      (tpc_eqRing_trans (tpc_congr_mul hc_i₀ hm_one) (tpc_mul_one hΓ hargs)))

/-- First-order evaluation of a variable polynomial family: when `1 ≤ d`,
$\mathsf{TPC}_{\mathcal{R}} \vdash (X_{s(\bar{u})})[X]_d = X(s(\bar{u}))$. -/
theorem varPoly_eval_eq {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {k : ℕ} {d : ℕ} (hd : 1 ≤ d) (s : (Fin k → ℕ) → ℕ) {args : Fin k → IndTerm}
    (hargs : ∀ r, (args r).IsLC) :
    TPCCtx R Γ
      (.eqRing (polyFamilyEvalTerm d (fun v ↦ MvPolynomial.X (s v)) args)
        (.oracle (.app k s args))) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  let i_s : (Fin k → ℕ) → ℕ := fun v ↦ monomialIdx (Finsupp.single (s v) 1)
  let mTerm : IndTerm := .app k i_s args
  let P : (Fin k → ℕ) → MvPolynomial ℕ R := fun v ↦ MvPolynomial.X (s v)
  let MBig : (Fin k → ℕ) → ℕ := fun v ↦ max (polyIdxBound (P v)) (i_s v + 1)
  have hm_lc : mTerm.IsLC := hargs
  have hs_lc : (IndTerm.app k s args).IsLC := hargs
  have hP_lc : (IndTerm.app k (fun v ↦ polyIdxBound (P v)) args).IsLC := hargs
  have hMBig_lc : (IndTerm.app k MBig args).IsLC := hargs
  have hle : TPCCtx R Γ
      (.leInd R (.app k (fun v ↦ polyIdxBound (P v)) args) (.app k MBig args)) :=
    tpcCtx_app_le_app_of_le hΓ hargs fun _ ↦ le_max_left _ _
  have hpad : TPCCtx R Γ
      (.eqRing (polyFamilyEvalTerm d P args)
        (polyEvalTerm d MBig (fun v i ↦ (P v).coeff (monomialAt i)) args)) :=
    polyEvalTerm_pad_bound d _ MBig _ hargs hle fun j ↦
      tpcCtx_coeff_eq_zero_of_not_lt_bound hΓ P MBig hargs j
  have hlt_m : TPCCtx R Γ (.ltInd mTerm (.app k MBig args)) := by
    refine tpcCtx_of_pureIndex_valid hΓ
      (Formula.ltInd_isLC (R := R) hm_lc hMBig_lc) rfl rfl fun _ α ↦ ?_
    simp only [mTerm, MBig, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
      IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
      satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
      evalIndTermAt_app, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
    exact ite_eq_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  let body : RingTerm R :=
    .mul (.app (k + 1) (fun w ↦ (P (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
        (Fin.snoc (fun r ↦ (args r).bvarLift 0) (.bvar 0)))
      (monomialEvalTerm R d (.bvar 0))
  have hb_lc : body.IsLCAt 1 0 :=
    ⟨snoc_isLCAt (fun r ↦ IndTerm.bvarLift_isLCAt (hargs r)) Nat.zero_lt_one,
      monomialEvalTerm_isLCAt d Nat.zero_lt_one⟩
  have hop_body : ∀ u : IndTerm, u.IsLC → body.openInd 0 u =
      .mul (.app (k + 1) (fun w ↦ (P (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
          (Fin.snoc args u))
        (monomialEvalTerm R d u) :=
    fun u _ ↦ coeffMonomialBody_openInd d _ hargs u
  have hsingle := bigSum_single_eq_ctx 0 (m := mTerm) (n := .app k MBig args) (t := body)
    hm_lc hMBig_lc hb_lc hlt_m fun j _ ↦ by
      let Γj := (Formula.not (.eqInd (.fvar j) mTerm)) ::
        (Formula.ltInd (.fvar j) (.app k MBig args)) :: Γ
      have hΓj : ∀ ψ ∈ Γj, ψ.IsLC := List.forall_mem_cons.mpr
        ⟨(show (Formula.eqInd (R := R) (.fvar j) mTerm).IsLC from ⟨trivial, hm_lc⟩),
        List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hMBig_lc,
          hΓ⟩⟩
      change TPCCtx R Γj (.eqRing (body.openInd 0 (.fvar j)) (.zero R))
      rw [hop_body (.fvar j) trivial]
      have hc0_imp : TPCCtx R Γj
          (((Formula.eqInd (.fvar j) mTerm).not).imp
            (.eqRing
              (.app (k + 1)
                (fun w ↦ (P (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
                (Fin.snoc args (.fvar j))) (.zero R))) := by
        refine tpcCtx_of_pureIndex_valid hΓj
          ⟨(show (Formula.eqInd (R := R) (.fvar j) mTerm).IsLC from ⟨trivial, hm_lc⟩),
            ⟨snoc_isLCAt hargs trivial, RingTerm.zero_isLC R⟩⟩
          rfl rfl fun A α ↦ ?_
        change (¬ ¬ SatisfiesAlgAt A α [] [] (.eqInd (.fvar j) mTerm)) ∨
          evalAlgRingAt A α [] [] _ = evalAlgRingAt A α [] [] (.zero R)
        let vVec := fun r ↦ evalIndTermAt α.ind [] (args r)
        by_cases hjm : α.ind j = i_s vVec
        · left; intro hne; exact hne (by simpa [mTerm, satisfiesAlgAt_eqInd,
          satisfiesAlgAt_eqRing, satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and,
          satisfiesAlgAt_forallInd, satisfiesAlgAt_existsInd, satisfiesAlgAt_forallRing,
          satisfiesAlgAt_existsRing, evalIndTermAt_fvar, evalIndTermAt_bvar, evalIndTermAt_app,
          vVec]
            using hjm)
        · right
          have hm_ne : Finsupp.single (s vVec) 1 ≠ monomialAt (α.ind j) := fun hm ↦
            hjm (by rw [← monomialIdx_monomialAt (α.ind j), ← hm])
          simp [P, RingTerm.zero_eq_const, RingTerm.const_eq_app, evalAlgRingAt_app,
            evalIndTermAt_fvar, Fin.snoc_castSucc, Fin.snoc_last, vVec, coeff_X, hm_ne]
      have hc0 := CtxNoRingQ.mp hAx hc0_imp (CtxNoRingQ.hyp hΓj List.mem_cons_self)
      exact tpc_eqRing_trans
        (tpc_congr_mul hc0 (tpc_eqRing_refl hΓj (monomialEvalTerm_isLCAt d (hs := trivial))))
        (tpc_zero_mul hΓj (monomialEvalTerm_isLCAt d (hs := trivial)))
  rw [hop_body mTerm hm_lc] at hsingle
  have hc_m : TPCCtx R Γ
      (.eqRing
        (.app (k + 1) (fun w ↦ (P (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
          (Fin.snoc args mTerm))
        (.one R)) := by
    refine tpcCtx_of_pureIndex_valid hΓ
      ⟨snoc_isLCAt hargs hm_lc, RingTerm.one_isLC R⟩
      rfl rfl fun A α ↦ ?_
    change evalAlgRingAt A α [] [] _ = evalAlgRingAt A α [] [] (.one R)
    simp [P, mTerm, i_s, RingTerm.one_eq_const, RingTerm.const_eq_app, evalAlgRingAt_app,
      evalIndTermAt_app, Fin.snoc_castSucc, Fin.snoc_last]
  have hdeg1 : TPCCtx R Γ
      (.leInd R (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ mTerm)) (.const 1)) := by
    refine tpcCtx_of_pureIndex_valid hΓ
      (Formula.leInd_isLC (R := R) (fun _ ↦ hm_lc) (IndTerm.const_isLC 1))
      rfl rfl fun _ _ ↦ ?_
    simp [mTerm, i_s, Finsupp.degree_single, Formula.leInd_eq_ltInd_succ,
      Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp, IndTerm.succ_eq_add_one,
      IndTerm.add_eq_binApp, IndTerm.binApp_eq_app, IndTerm.one_eq_const,
      IndTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil,
      satisfiesAlgAt_eqInd, evalIndTermAt_app, one_ne_zero]
  have hlt0 : TPCCtx R Γ
      (.ltInd (.const 0) (.app 1 (fun v ↦ monomialDeg (v 0)) (fun _ ↦ mTerm))) := by
    refine tpcCtx_of_pureIndex_valid hΓ
      (Formula.ltInd_isLC (R := R) (IndTerm.const_isLC 0) (fun _ ↦ hm_lc))
      rfl rfl fun _ _ ↦ ?_
    simp [mTerm, i_s, Finsupp.degree_single, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
      IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
      satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
      evalIndTermAt_app, one_ne_zero]
  have hm_pad : TPCCtx R Γ (.eqRing (monomialEvalTerm R d mTerm) (monomialEvalTerm R 1 mTerm)) :=
    tpc_eqRing_symm (monomialEval_pad_ctx hm_lc hd hdeg1)
  have hvar_eq : TPCCtx R Γ
      (.eqInd (.app 1 (fun v ↦ monomialVar (v 0) 0) (fun _ ↦ mTerm)) (.app k s args)) := by
    refine tpcCtx_of_pureIndex_valid hΓ ⟨fun _ ↦ hm_lc, hs_lc⟩ rfl rfl fun _ _ ↦ ?_
    simp [mTerm, i_s, satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil,
      satisfiesAlgAt_eqInd, evalIndTermAt_app]
  have hm_1 : TPCCtx R Γ
      (.eqRing (monomialEvalTerm R 1 mTerm) (.oracle (.app k s args))) := by
    change TPCCtx R Γ (.eqRing (.mul (monomialSlotFactor R 0 mTerm) (.one R))
      (.oracle (.app k s args)))
    exact tpc_eqRing_trans (tpc_mul_one hΓ (monomialSlotFactor_isLCAt 0 hm_lc))
      (tpc_eqRing_trans (monomialSlotFactor_eq_oracle_of_lt hm_lc hlt0)
        (CtxNoRingQ.mp hAx (CtxNoRingQ.ofFOL hAx hΓ (.congr_oracle (fun _ ↦ hm_lc) hs_lc)) hvar_eq))
  exact tpc_eqRing_trans hpad
    (tpc_eqRing_trans hsingle
      (tpc_eqRing_trans
        (tpc_congr_mul hc_m (tpc_eqRing_trans hm_pad hm_1))
        (tpc_one_mul hΓ (a := .oracle (.app k s args)) hs_lc)))

/-- Index-argument composition invariance for `polyFamilyEvalTerm` inside `TPCCtx R` (requiring no
degree bound on `P`). -/
theorem polyFamilyEvalTerm_comp_args {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {k l : ℕ} (d : ℕ) (P : (Fin l → ℕ) → MvPolynomial ℕ R)
    (g : Fin l → (Fin k → ℕ) → ℕ)
    {args₁ : Fin k → IndTerm} {args₂ : Fin l → IndTerm}
    (hargs₁ : ∀ r, (args₁ r).IsLC) (hargs₂ : ∀ q, (args₂ q).IsLC)
    (heval : ∀ (α_ind : ℕ → ℕ) (q : Fin l),
      evalIndTermAt α_ind [] (args₂ q) = g q (fun r ↦ evalIndTermAt α_ind [] (args₁ r))) :
    TPCCtx R Γ
      (.eqRing
        (polyFamilyEvalTerm d (fun v ↦ P (fun q ↦ g q v)) args₁)
        (polyFamilyEvalTerm d P args₂)) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  let bd₁ : IndTerm := .app k (fun v ↦ polyIdxBound (P (fun q ↦ g q v))) args₁
  let bd₂ : IndTerm := .app l (fun u ↦ polyIdxBound (P u)) args₂
  have hbd₁ : bd₁.IsLC := hargs₁
  have hbd₂ : bd₂.IsLC := hargs₂
  let body₁ : RingTerm R :=
    .mul
      (.app (k + 1)
        (fun w ↦ (P (fun q ↦ g q (fun r ↦ w r.castSucc))).coeff (monomialAt (w (Fin.last k))))
        (Fin.snoc (fun r ↦ (args₁ r).bvarLift 0) (.bvar 0)))
      (monomialEvalTerm R d (.bvar 0))
  let body₂ : RingTerm R :=
    .mul
      (.app (l + 1)
        (fun u ↦ (P (fun q ↦ u q.castSucc)).coeff (monomialAt (u (Fin.last l))))
        (Fin.snoc (fun q ↦ (args₂ q).bvarLift 0) (.bvar 0)))
      (monomialEvalTerm R d (.bvar 0))
  have hb₁_lc : body₁.IsLCAt 1 0 :=
    ⟨snoc_isLCAt (fun r ↦ IndTerm.bvarLift_isLCAt (hargs₁ r)) Nat.zero_lt_one,
      monomialEvalTerm_isLCAt d Nat.zero_lt_one⟩
  have hb₂_lc : body₂.IsLCAt 1 0 :=
    ⟨snoc_isLCAt (fun q ↦ IndTerm.bvarLift_isLCAt (hargs₂ q)) Nat.zero_lt_one,
      monomialEvalTerm_isLCAt d Nat.zero_lt_one⟩
  have hbd_eq : TPCCtx R Γ (.eqInd bd₁ bd₂) := by
    refine tpcCtx_of_pureIndex_valid hΓ ⟨hbd₁, hbd₂⟩ rfl rfl fun _ α ↦ ?_
    simp only [bd₁, bd₂, satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil,
      satisfiesAlgAt_eqInd, evalIndTermAt_app]
    congr 2; funext q; exact (heval α.ind q).symm
  have hstep1 : TPCCtx R Γ (.eqRing (.bigSum 0 bd₁ body₁) (.bigSum 0 bd₂ body₁)) :=
    CtxNoRingQ.mp hAx (CtxNoRingQ.ofFOL hAx hΓ (.congr_bigSum_bound 0 hbd₁ hbd₂ hb₁_lc)) hbd_eq
  have hstep2 : TPCCtx R Γ (.eqRing (.bigSum 0 bd₂ body₁) (.bigSum 0 bd₂ body₂)) := by
    refine bigSum_congr_of_fresh 0 0 hΓ hbd₂ hb₁_lc hb₂_lc ∅ fun j _ ↦ ?_
    let Γj := (Formula.ltInd (.fvar j) bd₂) :: Γ
    have hΓj := List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hbd₂,
      hΓ⟩
    rw [coeffMonomialBody_openInd d _ hargs₁ (.fvar j),
      coeffMonomialBody_openInd d _ hargs₂ (.fvar j)]
    have hce : TPCCtx R Γj
        (.eqRing
          (.app (k + 1)
            (fun w ↦ (P (fun q ↦ g q (fun r ↦ w r.castSucc))).coeff (monomialAt (w (Fin.last k))))
            (Fin.snoc args₁ (.fvar j)))
          (.app (l + 1)
            (fun u ↦ (P (fun q ↦ u q.castSucc)).coeff (monomialAt (u (Fin.last l))))
            (Fin.snoc args₂ (.fvar j)))) := by
      refine tpcCtx_of_pureIndex_valid hΓj
        ⟨snoc_isLCAt hargs₁ trivial, snoc_isLCAt hargs₂ trivial⟩ rfl rfl fun A α ↦ ?_
      change evalAlgRingAt A α [] [] _ = evalAlgRingAt A α [] [] _
      simp only [evalAlgRingAt_app, evalIndTermAt_fvar, Fin.snoc_castSucc, Fin.snoc_last]
      have hg : (fun q ↦ g q fun r ↦ evalIndTermAt α.ind [] (args₁ r)) =
          fun q ↦ evalIndTermAt α.ind [] (args₂ q) :=
        funext fun q ↦ (heval α.ind q).symm
      rw [hg]
    exact tpc_congr_mul hce (tpc_eqRing_refl hΓj (monomialEvalTerm_isLCAt d (hs := trivial)))
  exact tpc_eqRing_trans hstep1 hstep2

/-- Bounded first-order sum evaluation identity (`BA-SoS-full-version.tex:2981-2986`):
$\mathsf{TPC}_{\mathcal{R}} \vdash \big(\sum_{j < N(\bar{s})} F(\bar{s}, j)\big)[X]_d =
\sum_{j < N(\bar{s})} (F(\bar{s}, j))[X]_d$. -/
theorem polyFamilySum_eval_eq_bigSum {Γ : List (Formula R)} (hΓ : ∀ ψ ∈ Γ, ψ.IsLC)
    {k : ℕ} (v_idx d : ℕ) (N : (Fin k → ℕ) → ℕ)
    (F : (Fin (k + 1) → ℕ) → MvPolynomial ℕ R)
    {args : Fin k → IndTerm} (hargs : ∀ r, (args r).IsLC) :
    TPCCtx R Γ
      (.eqRing
        (polyFamilyEvalTerm d (fun v ↦ ∑ j ∈ Finset.range (N v), F (Fin.snoc v j)) args)
        (.bigSum v_idx (.app k N args)
          (polyFamilyEvalTerm d F (Fin.snoc args (.bvar 0))))) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  let Psum : (Fin k → ℕ) → MvPolynomial ℕ R :=
    fun v ↦ ∑ j ∈ Finset.range (N v), F (Fin.snoc v j)
  let MBig : (Fin k → ℕ) → ℕ := fun v ↦
    max (polyIdxBound (Psum v))
      ((Finset.range (N v)).sup fun j ↦ polyIdxBound (F (Fin.snoc v j)))
  have hPsum_lc : (IndTerm.app k (fun v ↦ polyIdxBound (Psum v)) args).IsLC := hargs
  have hN_lc : (IndTerm.app k N args).IsLC := hargs
  have hMBig_lc : (IndTerm.app k MBig args).IsLC := hargs
  have hle_sum : TPCCtx R Γ
      (.leInd R (.app k (fun v ↦ polyIdxBound (Psum v)) args) (.app k MBig args)) :=
    tpcCtx_app_le_app_of_le hΓ hargs fun _ ↦ le_max_left _ _
  have hpadL : TPCCtx R Γ
      (.eqRing (polyFamilyEvalTerm d Psum args)
        (polyEvalTerm d MBig (fun v i ↦ (Psum v).coeff (monomialAt i)) args)) :=
    polyEvalTerm_pad_bound d _ MBig _ hargs hle_sum fun j ↦
      tpcCtx_coeff_eq_zero_of_not_lt_bound hΓ Psum MBig hargs j
  let twoBody : RingTerm R :=
    .mul
      (.app (k + 2)
        (fun u ↦ (F (fun q ↦ u q.castSucc)).coeff (monomialAt (u (Fin.last (k + 1)))))
        (Fin.snoc (Fin.snoc args (.bvar 1)) (.bvar 0)))
      (monomialEvalTerm R d (.bvar 0))
  have htwo_lc : twoBody.IsLCAt 2 0 :=
    ⟨snoc_isLCAt (snoc_isLCAt (fun r₀ ↦ IndTerm.isLCAt_of_isLC (hargs r₀) 2)
          (show (1 : ℕ) < 2 by omega))
        (show (0 : ℕ) < 2 by omega),
      monomialEvalTerm_isLCAt d (show (0 : ℕ) < 2 by omega)⟩
  have hargs_snoc_lc : ∀ q : Fin (k + 1),
      (Fin.snoc (α := fun _ ↦ IndTerm) args (.bvar 0) q).IsLCAt 1 :=
    snoc_isLCAt (fun r₀ ↦ IndTerm.isLCAt_of_isLC (hargs r₀) 1) Nat.zero_lt_one
  have hpadR : TPCCtx R Γ
      (.eqRing (.bigSum v_idx (.app k N args) (polyFamilyEvalTerm d F (Fin.snoc args (.bvar 0))))
        (.bigSum 0 (.app k N args) (.bigSum 0 (.app k MBig args) twoBody))) := by
    refine bigSum_congr_of_fresh v_idx 0 hΓ hN_lc
      (polyEvalTerm_isLCAt d _ _ hargs_snoc_lc)
      ⟨IndTerm.isLCAt_of_isLC hMBig_lc 1, htwo_lc⟩ ∅ fun j _ ↦ ?_
    let Γj := (Formula.ltInd (.fvar j) (.app k N args)) :: Γ
    have hΓj := List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := R) (s₁ :=
      .fvar j) trivial hN_lc, hΓ⟩
    have hargs_j : ∀ q : Fin (k + 1), (Fin.snoc (α := fun _ ↦ IndTerm) args (.fvar j) q).IsLC :=
      snoc_isLCAt hargs trivial
    have hFj_lc :
        (IndTerm.app (k + 1) (fun w ↦ polyIdxBound (F w)) (Fin.snoc args (.fvar j))).IsLC := hargs_j
    have hMBigj_lc :
        (IndTerm.app (k + 1) (fun w ↦ MBig (fun r ↦ w r.castSucc))
          (Fin.snoc args (.fvar j))).IsLC := hargs_j
    have hopL : (polyFamilyEvalTerm d F (Fin.snoc args (.bvar 0))).openInd 0 (.fvar j) =
        polyFamilyEvalTerm d F (Fin.snoc args (.fvar j)) := by
      rw [polyFamilyEvalTerm_openInd d 0 _ _ (u := .fvar j) trivial]
      congr 1; funext q; refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
      · simp [IndTerm.openInd_bvar]
      · simp [IndTerm.openInd_of_isLC (hargs r₀)]
    let bodyPad : RingTerm R :=
      .mul
        (.app (k + 2)
          (fun u ↦ (F (fun q ↦ u q.castSucc)).coeff (monomialAt (u (Fin.last (k + 1)))))
          (Fin.snoc (fun q ↦ (Fin.snoc (α := fun _ ↦ IndTerm) args (.fvar j) q).bvarLift 0)
            (.bvar 0)))
        (monomialEvalTerm R d (.bvar 0))
    have hbodyPad_lc : bodyPad.IsLCAt 1 0 :=
      ⟨snoc_isLCAt (fun q ↦ IndTerm.bvarLift_isLCAt (hargs_j q)) Nat.zero_lt_one,
        monomialEvalTerm_isLCAt d Nat.zero_lt_one⟩
    have hopR : (RingTerm.bigSum 0 (.app k MBig args) twoBody).openInd 0 (.fvar j) =
        .bigSum 0 (.app k MBig args) bodyPad := by
      dsimp only [twoBody, bodyPad, RingTerm.openInd_fvar, RingTerm.openInd_bvar,
        RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add,
        RingTerm.openInd_neg, RingTerm.openInd_mul, RingTerm.openInd_bigSum]
      rw [IndTerm.openInd_of_isLC hMBig_lc 0 (.fvar j), monomialEvalTerm_openInd]
      simp only [IndTerm.openInd_bvar, Nat.zero_ne_add_one, ↓reduceIte]
      congr 1; congr 1; congr 1; funext u
      refine Fin.lastCases ?_ (fun q ↦ ?_) u
      · simp [IndTerm.openInd_bvar]
      · refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
        · simp [IndTerm.openInd_bvar, IndTerm.bvarLift_fvar]
        · simp [IndTerm.openInd_of_isLC (hargs r₀), IndTerm.bvarLift_of_isLC (hargs r₀)]
    rw [hopL, hopR]
    have hbd_j_eq : TPCCtx R Γj
        (.eqInd (.app (k + 1) (fun w ↦ MBig (fun r ↦ w r.castSucc)) (Fin.snoc args (.fvar j)))
          (.app k MBig args)) := by
      refine tpcCtx_of_pureIndex_valid hΓj ⟨hMBigj_lc, hMBig_lc⟩ rfl rfl fun _ α ↦ ?_
      simp [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
        evalIndTermAt_app, Fin.snoc_castSucc]
    have hbd_j_sum : TPCCtx R Γj
        (.eqRing
          (polyEvalTerm d (fun w ↦ MBig (fun r ↦ w r.castSucc))
            (fun w i ↦ (F w).coeff (monomialAt i)) (Fin.snoc args (.fvar j)))
          (.bigSum 0 (.app k MBig args) bodyPad)) :=
      CtxNoRingQ.mp hAx (CtxNoRingQ.ofFOL hAx hΓj (.congr_bigSum_bound 0 hMBigj_lc hMBig_lc
        hbodyPad_lc)) hbd_j_eq
    refine tpc_eqRing_trans ?_ hbd_j_sum
    have hle_j_imp : TPCCtx R Γj
        ((Formula.ltInd (.fvar j) (.app k N args)).imp
          (.leInd R (.app (k + 1) (fun w ↦ polyIdxBound (F w)) (Fin.snoc args (.fvar j)))
            (.app (k + 1) (fun w ↦ MBig (fun r ↦ w r.castSucc)) (Fin.snoc args (.fvar j))))) := by
      refine tpcCtx_of_pureIndex_valid hΓj
        ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hN_lc,
          Formula.leInd_isLC (R := R) hFj_lc hMBigj_lc⟩ rfl rfl fun A α ↦ ?_
      let vVec := fun r ↦ evalIndTermAt α.ind [] (args r)
      simp only [Formula.imp_eq_not_or, Formula.leInd_eq_ltInd_succ, Formula.ltInd_eq_eqInd,
        IndTerm.ltChar_eq_binApp, IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp,
        IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app, MBig,
        satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
        satisfiesAlgAt_not, satisfiesAlgAt_or, evalIndTermAt_fvar, evalIndTermAt_app,
        snoc_eval_eq, Fin.snoc_castSucc, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte]
      by_cases hlt : α.ind j < N vVec
      · right
        have hsup : polyIdxBound (F (Fin.snoc vVec (α.ind j))) ≤
            (Finset.range (N vVec)).sup fun z ↦ polyIdxBound (F (Fin.snoc vVec z)) :=
          Finset.le_sup (f := fun z ↦ polyIdxBound (F (Fin.snoc vVec z)))
            (Finset.mem_range.mpr hlt)
        exact ite_eq_left (Nat.lt_succ_of_le (hsup.trans (le_max_right _ _)))
      · left; rw [ite_eq_right hlt]; exact Nat.zero_ne_one
    have hle_j := CtxNoRingQ.mp hAx hle_j_imp (CtxNoRingQ.hyp hΓj List.mem_cons_self)
    refine polyEvalTerm_pad_bound d _ (fun w ↦ MBig (fun r ↦ w r.castSucc)) _ hargs_j hle_j
      fun i ↦ ?_
    let Δ := ((Formula.ltInd (R := R) (.fvar i)
        (.app (k + 1) (fun w ↦ polyIdxBound (F w)) (Fin.snoc args (.fvar j)))).not) ::
      (Formula.ltInd (.fvar i)
        (.app (k + 1) (fun w ↦ MBig (fun r ↦ w r.castSucc)) (Fin.snoc args (.fvar j)))) :: Γj
    have hΔ : ∀ ψ ∈ Δ, ψ.IsLC := List.forall_mem_cons.mpr
      ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar i) trivial hFj_lc,
      List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar i) trivial hMBigj_lc, hΓj⟩⟩
    have himp : TPCCtx R Δ
        (((Formula.ltInd (.fvar i)
            (.app (k + 1) (fun w ↦ polyIdxBound (F w)) (Fin.snoc args (.fvar j)))).not).imp
          (.eqRing
            (.app (k + 2)
              (fun u ↦ (F (fun q ↦ u q.castSucc)).coeff (monomialAt (u (Fin.last (k + 1)))))
              (Fin.snoc (Fin.snoc args (.fvar j)) (.fvar i))) (.zero R))) := by
      refine tpcCtx_of_pureIndex_valid hΔ
        ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar i) trivial hFj_lc,
          ⟨snoc_isLCAt hargs_j trivial, RingTerm.zero_isLC R⟩⟩
        rfl rfl fun A α ↦ ?_
      simp only [Formula.imp_eq_not_or, Formula.ltInd_eq_eqInd, IndTerm.ltChar_eq_binApp,
        IndTerm.binApp_eq_app, IndTerm.one_eq_const, IndTerm.const_eq_app,
        RingTerm.zero_eq_const, RingTerm.const_eq_app, satisfiesStd_eq_satisfiesAlg,
        satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd, satisfiesAlgAt_eqRing,
        satisfiesAlgAt_not, satisfiesAlgAt_or, evalAlgRingAt_app, evalIndTermAt_fvar,
        evalIndTermAt_app, snoc_eval_eq, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_zero,
        Fin.val_one, one_ne_zero, ↓reduceIte]
      by_cases hlt : α.ind i <
          polyIdxBound (F (Fin.snoc (fun r ↦ evalIndTermAt α.ind [] (args r)) (α.ind j)))
      · left; simp [hlt]
      · right; exact coeff_monomialAt_eq_zero_of_ge_bound _ (Nat.le_of_not_lt hlt)
    exact CtxNoRingQ.mp hAx himp (CtxNoRingQ.hyp hΔ List.mem_cons_self)
  have hcomm := bigSum_comm_provable 0 0 hΓ (m := .app k N args) (n := .app k MBig args)
    (t := twoBody) hN_lc hMBig_lc htwo_lc
  have hmatch_i : TPCCtx R Γ
      (.eqRing (.bigSum 0 (.app k MBig args) (.bigSum 0 (.app k N args) twoBody.swapBVar01))
        (polyEvalTerm d MBig (fun v i ↦ (Psum v).coeff (monomialAt i)) args)) := by
    refine bigSum_congr_of_fresh 0 0 hΓ hMBig_lc
      ⟨IndTerm.isLCAt_of_isLC hN_lc 1, RingTerm.swapBVar01_isLCAt htwo_lc⟩
      ⟨snoc_isLCAt (fun r ↦ IndTerm.bvarLift_isLCAt (hargs r)) Nat.zero_lt_one,
        monomialEvalTerm_isLCAt d Nat.zero_lt_one⟩ ∅ fun i _ ↦ ?_
    let Γi := (Formula.ltInd (.fvar i) (.app k MBig args)) :: Γ
    have hΓi := List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (R := R) (s₁ :=
      .fvar i) trivial hMBig_lc, hΓ⟩
    let coeffJBody : RingTerm R :=
      .app (k + 2)
        (fun u ↦ (F (fun q ↦ u q.castSucc)).coeff (monomialAt (u (Fin.last (k + 1)))))
        (Fin.snoc (Fin.snoc args (.bvar 0)) (.fvar i))
    have hcjb_lc : coeffJBody.IsLCAt 1 0 :=
      snoc_isLCAt (snoc_isLCAt (fun r₀ ↦ IndTerm.isLCAt_of_isLC (hargs r₀) 1) Nat.zero_lt_one)
        (by trivial)
    let miTerm : RingTerm R := monomialEvalTerm R d (.fvar i)
    have hmi_lc : miTerm.IsLC := monomialEvalTerm_isLCAt d (hs := trivial)
    have hopL : (RingTerm.bigSum 0 (.app k N args) twoBody.swapBVar01).openInd 0 (.fvar i) =
        .bigSum 0 (.app k N args) (twoBody.swapBVar01.openInd 1 (.fvar i)) := by
      simp [RingTerm.openInd_bigSum, IndTerm.openInd_of_isLC hN_lc 0 (.fvar i)]
    have hopR : (RingTerm.mul
        (.app (k + 1)
          (fun w ↦ (Psum (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
          (Fin.snoc (fun r ↦ (args r).bvarLift 0) (.bvar 0)))
        (monomialEvalTerm R d (.bvar 0))).openInd 0 (.fvar i) =
        .mul
          (.app (k + 1)
            (fun w ↦ (Psum (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
            (Fin.snoc args (.fvar i)))
          miTerm :=
      coeffMonomialBody_openInd d _ hargs (.fvar i)
    rw [hopL, hopR]
    have hfac : TPCCtx R Γi
        (.eqRing (.bigSum 0 (.app k N args) (twoBody.swapBVar01.openInd 1 (.fvar i)))
          (.mul (.bigSum 0 (.app k N args) coeffJBody) miTerm)) := by
      refine tpc_eqRing_trans ?_
        (tpc_eqRing_symm (bigSum_mul_right_provable 0 hΓi hN_lc hcjb_lc hmi_lc))
      refine bigSum_congr_of_fresh 0 0 hΓi hN_lc
        (RingTerm.openInd_succ_isLCAt (s := .fvar i) trivial 0 (RingTerm.swapBVar01_isLCAt htwo_lc))
        ⟨hcjb_lc, RingTerm.isLCAt_mono_ind hmi_lc (Nat.zero_le 1)⟩ ∅ fun j _ ↦ ?_
      let Γij := (Formula.ltInd (.fvar j) (.app k N args)) :: Γi
      have hΓij := List.forall_mem_cons.mpr
        ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hN_lc, hΓi⟩
      rw [swapBVar01_openInd_comm (t := twoBody) (u₁ := .fvar j) (u₂ := .fvar i) trivial trivial]
      have heq_open : (twoBody.openInd 1 (.fvar j)).openInd 0 (.fvar i) =
          .mul (coeffJBody.openInd 0 (.fvar j)) miTerm := by
        dsimp only [twoBody, coeffJBody, miTerm, RingTerm.openInd_fvar, RingTerm.openInd_bvar,
          RingTerm.openInd_oracle, RingTerm.openInd_app, RingTerm.openInd_add,
          RingTerm.openInd_neg, RingTerm.openInd_mul, RingTerm.openInd_bigSum]
        rw [monomialEvalTerm_openInd, monomialEvalTerm_openInd]
        simp only [IndTerm.openInd_bvar]
        congr 1; congr 1; funext u
        refine Fin.lastCases ?_ (fun q ↦ ?_) u
        · simp [IndTerm.openInd_fvar, IndTerm.openInd_bvar]
        · refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
          · simp [IndTerm.openInd_fvar, IndTerm.openInd_bvar]
          · simp [IndTerm.openInd_of_isLC (hargs r₀)]
      have heq_open_R : (RingTerm.mul coeffJBody miTerm).openInd 0 (.fvar j) =
          .mul (coeffJBody.openInd 0 (.fvar j)) miTerm := by
        dsimp only [RingTerm.openInd_fvar, RingTerm.openInd_bvar, RingTerm.openInd_oracle,
          RingTerm.openInd_app, RingTerm.openInd_add, RingTerm.openInd_neg, RingTerm.openInd_mul,
          RingTerm.openInd_bigSum]
        rw [RingTerm.openInd_of_isLCAt hmi_lc le_rfl (.fvar j)]
      rw [heq_open, heq_open_R]
      exact tpc_eqRing_refl hΓij ⟨RingTerm.openInd_isLCAt hcjb_lc (u := .fvar j) trivial, hmi_lc⟩
    have hcoeff_sum : TPCCtx R Γi
        (.eqRing (.bigSum 0 (.app k N args) coeffJBody)
          (.app (k + 1)
            (fun w ↦ (Psum (fun r ↦ w r.castSucc)).coeff (monomialAt (w (Fin.last k))))
            (Fin.snoc args (.fvar i)))) := by
      refine tpcCtx_of_pureIndex_valid hΓi
        ⟨⟨hN_lc, hcjb_lc⟩, snoc_isLCAt hargs trivial⟩
        rfl
        (by dsimp only [coeffJBody, Formula.freeRingVars_eqInd, Formula.freeRingVars_eqRing,
          Formula.freeRingVars_not, Formula.freeRingVars_or, Formula.freeRingVars_and,
          Formula.freeRingVars_forallInd, Formula.freeRingVars_existsInd,
          Formula.freeRingVars_forallRing, Formula.freeRingVars_existsRing,
          RingTerm.freeRingVars_fvar, RingTerm.freeRingVars_bvar, RingTerm.freeRingVars_oracle,
          RingTerm.freeRingVars_app, RingTerm.freeRingVars_add, RingTerm.freeRingVars_neg,
          RingTerm.freeRingVars_mul, RingTerm.freeRingVars_bigSum]; simp)
        fun A α ↦ ?_
      change evalAlgRingAt A α [] [] (.bigSum 0 (.app k N args) coeffJBody) =
        evalAlgRingAt A α [] [] _
      let vVec := fun r ↦ evalIndTermAt α.ind [] (args r)
      have hsnoc_j : ∀ j,
          (fun q : Fin (k + 1) ↦
            evalIndTermAt α.ind [j] (Fin.snoc (α := fun _ ↦ IndTerm) args (.bvar 0) q)) =
            Fin.snoc vVec j := fun j ↦ by
        funext q; refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q
        · simp [evalIndTermAt_bvar]
        · simp [vVec, evalIndTermAt_of_isLC α.ind [j] (hargs r₀)]
      simp only [coeffJBody, Psum, evalAlgRingAt_app, evalAlgRingAt_bigSum,
        evalIndTermAt_fvar, evalIndTermAt_app, Fin.snoc_castSucc, Fin.snoc_last, hsnoc_j,
        Algebra.algebraMap_self, RingHom.id_apply, coeff_sum]
      rfl
    exact tpc_eqRing_trans hfac (tpc_congr_mul hcoeff_sum (tpc_eqRing_refl hΓi hmi_lc))
  exact tpc_eqRing_trans hpadL
    (tpc_eqRing_trans (tpc_eqRing_symm hmatch_i)
      (tpc_eqRing_trans (tpc_eqRing_symm hcomm) (tpc_eqRing_symm hpadR)))

end AtomicAndSumEval

end Papers.arxiv_2105_07531
