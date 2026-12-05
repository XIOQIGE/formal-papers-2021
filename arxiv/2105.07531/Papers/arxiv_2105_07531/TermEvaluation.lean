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

public import Papers.arxiv_2105_07531.AtomicSumEvaluation
public import Papers.arxiv_2105_07531.SequentTranslation

/-!
# First-Order Evaluation of Translated Ring Terms (§7.4 of `arXiv:2105.07531`)

This module defines finite-tuple variable assignments (`assignOfVars`) and proves the Section
7.4 term evaluation identity (`term_eval_eq_polyEval`, `BA-SoS-full-version.tex:2942-2986`).
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_07531


open MvPolynomial

/-! ### 1. Finite-Tuple Variable Assignments & Term Evaluation (`term_eval_eq_polyEval`) -/

/-- Variable assignment sending `vars r ↦ v r` on the range of `vars : Fin k → ℕ` and `0`
elsewhere. -/
@[expose] noncomputable def assignOfVars (R : Type*) [Zero R] {k : ℕ} (vars : Fin k → ℕ)
    (v : Fin k → ℕ) : Assignment R :=
  ⟨fun x ↦ by classical exact if h : ∃ r : Fin k, vars r = x then v (Classical.choose h) else 0,
    fun _ ↦ 0⟩

theorem assignOfVars_ind_apply (R : Type*) [Zero R] {k : ℕ} {vars : Fin k → ℕ}
    (hvars : Function.Injective vars) (v : Fin k → ℕ) (r : Fin k) :
    (assignOfVars R vars v).ind (vars r) = v r := by
  classical
  have hex : ∃ q : Fin k, vars q = vars r := ⟨r, rfl⟩
  dsimp only [assignOfVars]
  rw [dite_eq_left hex]
  exact congrArg v (hvars (Classical.choose_spec hex))

theorem injective_snoc_of_forall_ne {k : ℕ} {vars : Fin k → ℕ}
    (hvars : Function.Injective vars) {j : ℕ} (hj : ∀ r : Fin k, vars r ≠ j) :
    Function.Injective (Fin.snoc vars j) := by
  intro a
  refine Fin.lastCases ?_ (fun a₀ ↦ ?_) a
  · intro b
    refine Fin.lastCases ?_ (fun b₀ ↦ ?_) b
    · intro _; rfl
    · intro hab
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact False.elim (hj b₀ hab.symm)
  · intro b
    refine Fin.lastCases ?_ (fun b₀ ↦ ?_) b
    · intro hab
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
      exact False.elim (hj a₀ hab)
    · intro hab
      simp only [Fin.snoc_castSucc] at hab
      exact congrArg Fin.castSucc (hvars hab)

private theorem evalIndTermAt_congr_free {α₁ α₂ : ℕ → ℕ} (bi : List ℕ) {s : IndTerm}
    (h : ∀ x ∈ s.freeIndVars, α₁ x = α₂ x) :
    evalIndTermAt α₁ bi s = evalIndTermAt α₂ bi s := by
  induction s with
  | fvar x => exact h x (Finset.mem_singleton_self x)
  | bvar _ => rfl
  | app _ f sub ih =>
    dsimp only [evalIndTermAt_fvar, evalIndTermAt_bvar, evalIndTermAt_app]
    congr 1; funext q
    exact ih q fun x hx ↦ h x (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, hx⟩)

private def ringAstDepth {R : Type*} : RingTerm R → ℕ
  | .fvar _ | .bvar _ | .oracle _ | .app _ _ _ => 0
  | .add t₁ t₂ | .mul t₁ t₂ => max (ringAstDepth t₁) (ringAstDepth t₂) + 1
  | .neg t => ringAstDepth t + 1
  | .bigSum _ _ body => ringAstDepth body + 1

private theorem ringAstDepth_openInd {R : Type*} (k : ℕ) (u : IndTerm) (t : RingTerm R) :
    ringAstDepth (t.openInd k u) = ringAstDepth t := by
  induction t generalizing k with
  | fvar _ | bvar _ | oracle _ | app _ _ _ => rfl
  | add _ _ i₁ i₂ | mul _ _ i₁ i₂ => simp [RingTerm.openInd_add, RingTerm.openInd_mul,
    ringAstDepth, i₁ k, i₂ k]
  | neg _ it => simp [RingTerm.openInd_neg, ringAstDepth, it k]
  | bigSum _ _ _ it => simp [RingTerm.openInd_bigSum, ringAstDepth, it (k + 1)]

private theorem freeRingVars_openInd_ringTerm {R : Type*} (k : ℕ) (u : IndTerm) (t : RingTerm R) :
    (t.openInd k u).freeRingVars = t.freeRingVars := by
  induction t generalizing k with
  | fvar _ | bvar _ | oracle _ | app _ _ _ => rfl
  | add _ _ i₁ i₂ | mul _ _ i₁ i₂ => simp [RingTerm.openInd_add, RingTerm.openInd_mul,
    RingTerm.freeRingVars_add, RingTerm.freeRingVars_mul, i₁ k, i₂ k]
  | neg _ it => exact it k
  | bigSum _ _ _ it => exact it (k + 1)

theorem freeRingVars_openInd_formula {R : Type*} (k : ℕ) (u : IndTerm) (φ : Formula R) :
    (φ.openInd k u).freeRingVars = φ.freeRingVars := by
  induction φ generalizing k with
  | eqInd _ _ => rfl
  | eqRing t₁ t₂ =>
    simp [Formula.openInd_eqRing, Formula.freeRingVars_eqRing, freeRingVars_openInd_ringTerm]
  | not _ ih | forallRing _ _ ih | existsRing _ _ ih => exact ih k
  | forallInd _ _ ih | existsInd _ _ ih => exact ih (k + 1)
  | or _ _ i₁ i₂ | and _ _ i₁ i₂ =>
    simp [Formula.openInd_or, Formula.openInd_and, Formula.freeRingVars_or,
      Formula.freeRingVars_and, i₁ k, i₂ k]

/-- **§7 Term Evaluation Theorem** (`BA-SoS-full-version.tex:2942-2986`): for every locally closed
`t : RingTerm R` with no free ring variables whose free index variables lie in an injective tuple
`vars : Fin k → ℕ`, $\mathsf{TPC}_{\mathcal{R}}$ proves
$t = \langle t \rangle[X]_{t.\mathrm{mulDeg}}$. -/
theorem term_eval_eq_polyEval {R : Type*} [CommRing R] {Γ : List (Formula R)}
    (hΓ : ∀ ψ ∈ Γ, ψ.IsLC) {k : ℕ} {vars : Fin k → ℕ} (hvars : Function.Injective vars)
    {t : RingTerm R} (ht_lc : t.IsLC) (ht_fr : t.freeRingVars = ∅)
    (ht_fi : ∀ x ∈ t.freeIndVars, ∃ r : Fin k, vars r = x) :
    TPCCtx R Γ
      (.eqRing t
        (polyFamilyEvalTerm t.mulDeg
          (fun v ↦ transRingTerm (assignOfVars R vars v) t)
          (fun r ↦ .fvar (vars r)))) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hrec : ∀ (n : ℕ) {l : ℕ} (vs : Fin l → ℕ), Function.Injective vs →
      ∀ {Δ : List (Formula R)}, (∀ ψ ∈ Δ, ψ.IsLC) →
      ∀ (w : RingTerm R), ringAstDepth w = n → w.IsLC → w.freeRingVars = ∅ →
      (∀ x ∈ w.freeIndVars, ∃ r : Fin l, vs r = x) →
      TPCCtx R Δ
        (.eqRing w
          (polyFamilyEvalTerm w.mulDeg
            (fun v ↦ transRingTerm (assignOfVars R vs v) w)
            (fun r ↦ .fvar (vs r)))) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro l vs hvs Δ hΔ w hsz hw_lc hw_fr hw_fi
      let fvs : Fin l → IndTerm := fun r ↦ .fvar (vs r)
      have hfvs_lc : ∀ r : Fin l, (fvs r).IsLC := fun _ ↦ trivial
      cases w with
      | fvar y =>
        simp [RingTerm.freeRingVars_fvar] at hw_fr
      | bvar m =>
        exact False.elim (Nat.not_lt_zero m hw_lc)
      | oracle s =>
        let s_fn : (Fin l → ℕ) → ℕ := fun v ↦ evalIndTerm (assignOfVars R vs v).ind s
        have hvar := varPoly_eval_eq hΔ (le_rfl : 1 ≤ 1) s_fn hfvs_lc
        have hs_eq : TPCCtx R Δ (.eqInd s (.app l s_fn fvs)) := by
          refine tpcCtx_of_pureIndex_valid hΔ ⟨hw_lc, hfvs_lc⟩ rfl rfl fun _ α ↦ ?_
          dsimp only [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
            satisfiesAlgAt_eqRing, satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and,
            satisfiesAlgAt_forallInd, satisfiesAlgAt_existsInd, satisfiesAlgAt_forallRing,
            satisfiesAlgAt_existsRing, evalIndTermAt_fvar, evalIndTermAt_bvar, evalIndTermAt_app,
            s_fn, fvs, evalIndTerm_eq_at_nil]
          refine evalIndTermAt_congr_free [] fun x hx ↦ ?_
          obtain ⟨r, rfl⟩ := hw_fi x hx
          exact (assignOfVars_ind_apply R hvs (fun q ↦ α.ind (vs q)) r).symm
        have horc : TPCCtx R Δ (.eqRing (.oracle s) (.oracle (.app l s_fn fvs))) :=
          CtxNoRingQ.mp hAx (CtxNoRingQ.ofFOL hAx hΔ (.congr_oracle hw_lc hfvs_lc)) hs_eq
        exact tpc_eqRing_trans horc (tpc_eqRing_symm hvar)
      | app a f sub =>
        let c_fn : (Fin l → ℕ) → R := fun v ↦
          f fun q ↦ evalIndTerm (assignOfVars R vs v).ind (sub q)
        have hc := constPoly_eval_eq hΔ 0 c_fn hfvs_lc
        have happ_eq : TPCCtx R Δ (.eqRing (.app a f sub) (.app l c_fn fvs)) := by
          refine tpcCtx_of_pureIndex_valid hΔ ⟨hw_lc, hfvs_lc⟩ rfl rfl fun _ α ↦ ?_
          dsimp only [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
            satisfiesAlgAt_eqRing, satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and,
            satisfiesAlgAt_forallInd, satisfiesAlgAt_existsInd, satisfiesAlgAt_forallRing,
            satisfiesAlgAt_existsRing, evalAlgRingAt_fvar, evalAlgRingAt_bvar,
            evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add, evalAlgRingAt_neg,
            evalAlgRingAt_mul, evalAlgRingAt_bigSum, evalIndTermAt_fvar, evalIndTermAt_bvar,
            evalIndTermAt_app, c_fn, fvs, evalIndTerm_eq_at_nil]
          congr 2; funext q
          refine evalIndTermAt_congr_free [] fun x hx ↦ ?_
          obtain ⟨r, rfl⟩ := hw_fi x (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, hx⟩)
          exact (assignOfVars_ind_apply R hvs (fun r₀ ↦ α.ind (vs r₀)) r).symm
        exact tpc_eqRing_trans happ_eq (tpc_eqRing_symm hc)
      | add t₁ t₂ =>
        have hfr₁ : t₁.freeRingVars = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦
            Finset.eq_empty_iff_forall_notMem.mp hw_fr y (Finset.mem_union_left _ hy)
        have hfr₂ : t₂.freeRingVars = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦
            Finset.eq_empty_iff_forall_notMem.mp hw_fr y (Finset.mem_union_right _ hy)
        have ih₁ := ih (ringAstDepth t₁) (by rw [← hsz]; simp [ringAstDepth]) vs hvs hΔ
          t₁ rfl hw_lc.1 hfr₁ fun x hx ↦ hw_fi x (Finset.mem_union_left _ hx)
        have ih₂ := ih (ringAstDepth t₂) (by rw [← hsz]; simp [ringAstDepth]) vs hvs hΔ
          t₂ rfl hw_lc.2 hfr₂ fun x hx ↦ hw_fi x (Finset.mem_union_right _ hx)
        have hadd := lm_eval_add hΔ t₁.mulDeg t₂.mulDeg
          (fun v ↦ transRingTerm (assignOfVars R vs v) t₁)
          (fun v ↦ transRingTerm (assignOfVars R vs v) t₂)
          (fun v ↦ totalDegree_transRingTerm_le _ t₁)
          (fun v ↦ totalDegree_transRingTerm_le _ t₂) hfvs_lc
        exact tpc_eqRing_trans (tpc_congr_add ih₁ ih₂) (tpc_eqRing_symm hadd)
      | neg t₁ =>
        have ih₁ := ih (ringAstDepth t₁) (by rw [← hsz]; simp [ringAstDepth]) vs hvs hΔ
          t₁ rfl hw_lc hw_fr hw_fi
        let P₁ : (Fin l → ℕ) → MvPolynomial ℕ R :=
          fun v ↦ transRingTerm (assignOfVars R vs v) t₁
        have hfun : (fun v ↦ transRingTerm (assignOfVars R vs v) (.neg t₁)) =
            fun v ↦ MvPolynomial.C (-1 : R) * P₁ v := by
          funext v
          change -P₁ v = MvPolynomial.C (-1 : R) * P₁ v
          simp
        have hmul := lm_eval_mul hΔ 0 t₁.mulDeg (fun _ ↦ MvPolynomial.C (-1 : R)) P₁
          (by simp) (fun _ ↦ totalDegree_transRingTerm_le _ t₁) hfvs_lc
        have hc_m1 : TPCCtx R Δ
            (.eqRing (polyFamilyEvalTerm 0 (fun _ : Fin l → ℕ ↦ MvPolynomial.C (-1 : R)) fvs)
              (.const (-1 : R))) :=
          tpc_eqRing_trans (constPoly_eval_eq hΔ 0 (fun _ ↦ (-1 : R)) hfvs_lc)
            (tpcCtx_of_pureIndex_valid hΔ ⟨hfvs_lc, RingTerm.const_isLC (-1)⟩ rfl rfl
              fun _ _ ↦ rfl)
        have hneg_t1 : TPCCtx R Δ (.eqRing (.neg t₁) (.mul (.const (-1 : R)) t₁)) := by
          have hm1_eq : TPCCtx R Δ (.eqRing (.neg (.one R)) (.const (-1 : R))) :=
            tpc_basic hΔ (.const_neg 1)
          have h1 : TPCCtx R Δ (.eqRing (.mul (.neg (.one R)) t₁) (.neg t₁)) :=
            tpc_eqRing_trans (tpc_neg_mul hΔ (RingTerm.one_isLC R) hw_lc)
              (tpc_congr_neg (tpc_one_mul hΔ hw_lc))
          exact tpc_eqRing_trans (tpc_eqRing_symm h1)
            (tpc_congr_mul hm1_eq (tpc_eqRing_refl hΔ hw_lc))
        dsimp only [RingTerm.mulDeg_fvar, RingTerm.mulDeg_bvar, RingTerm.mulDeg_oracle,
          RingTerm.mulDeg_app, RingTerm.mulDeg_add, RingTerm.mulDeg_neg, RingTerm.mulDeg_mul,
          RingTerm.mulDeg_bigSum]
        rw [hfun, ← Nat.zero_add t₁.mulDeg]
        exact tpc_eqRing_trans hneg_t1
          (tpc_eqRing_trans (tpc_congr_mul (tpc_eqRing_symm hc_m1) ih₁)
            (tpc_eqRing_symm hmul))
      | mul t₁ t₂ =>
        have hfr₁ : t₁.freeRingVars = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦
            Finset.eq_empty_iff_forall_notMem.mp hw_fr y (Finset.mem_union_left _ hy)
        have hfr₂ : t₂.freeRingVars = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦
            Finset.eq_empty_iff_forall_notMem.mp hw_fr y (Finset.mem_union_right _ hy)
        have ih₁ := ih (ringAstDepth t₁) (by rw [← hsz]; simp [ringAstDepth]) vs hvs hΔ
          t₁ rfl hw_lc.1 hfr₁ fun x hx ↦ hw_fi x (Finset.mem_union_left _ hx)
        have ih₂ := ih (ringAstDepth t₂) (by rw [← hsz]; simp [ringAstDepth]) vs hvs hΔ
          t₂ rfl hw_lc.2 hfr₂ fun x hx ↦ hw_fi x (Finset.mem_union_right _ hx)
        have hmul := lm_eval_mul hΔ t₁.mulDeg t₂.mulDeg
          (fun v ↦ transRingTerm (assignOfVars R vs v) t₁)
          (fun v ↦ transRingTerm (assignOfVars R vs v) t₂)
          (fun v ↦ totalDegree_transRingTerm_le _ t₁)
          (fun v ↦ totalDegree_transRingTerm_le _ t₂) hfvs_lc
        exact tpc_eqRing_trans (tpc_congr_mul ih₁ ih₂) (tpc_eqRing_symm hmul)
      | bigSum v_idx bd body =>
        let N_fn : (Fin l → ℕ) → ℕ := fun v ↦ evalIndTerm (assignOfVars R vs v).ind bd
        let F : (Fin (l + 1) → ℕ) → MvPolynomial ℕ R := fun u ↦
          evalAlgRingAt MvPolynomial.X
            (assignOfVars R vs (fun r ↦ u r.castSucc)).toMvPoly [u (Fin.last l)] [] body
        have htrans_sum : (fun v ↦ transRingTerm (assignOfVars R vs v) (.bigSum v_idx bd body)) =
            fun v ↦ ∑ m ∈ Finset.range (N_fn v), F (Fin.snoc v m) := by
          funext v
          dsimp only [transRingTerm_eq_evalAlgRing, evalAlgRing_eq_at_nil, evalAlgRingAt_fvar,
            evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add,
            evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum, N_fn, F,
            evalIndTerm_eq_at_nil]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hsum_eval := polyFamilySum_eval_eq_bigSum hΔ v_idx body.mulDeg N_fn F hfvs_lc
        have hbd_eq : TPCCtx R Δ (.eqInd bd (.app l N_fn fvs)) := by
          refine tpcCtx_of_pureIndex_valid hΔ ⟨hw_lc.1, hfvs_lc⟩ rfl rfl fun _ α ↦ ?_
          dsimp only [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
            satisfiesAlgAt_eqRing, satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and,
            satisfiesAlgAt_forallInd, satisfiesAlgAt_existsInd, satisfiesAlgAt_forallRing,
            satisfiesAlgAt_existsRing, evalIndTermAt_fvar, evalIndTermAt_bvar, evalIndTermAt_app,
            N_fn, fvs, evalIndTerm_eq_at_nil]
          refine evalIndTermAt_congr_free [] fun x hx ↦ ?_
          obtain ⟨r, rfl⟩ := hw_fi x (Finset.mem_union_left _ hx)
          exact (assignOfVars_ind_apply R hvs (fun r₀ ↦ α.ind (vs r₀)) r).symm
        have hsnoc_b0_lc : ∀ q : Fin (l + 1),
            (Fin.snoc (α := fun _ ↦ IndTerm) fvs (.bvar 0) q).IsLCAt 1 :=
          snoc_isLCAt (fun r ↦ IndTerm.isLCAt_of_isLC (hfvs_lc r) 1) Nat.zero_lt_one
        have hbd_sum : TPCCtx R Δ
            (.eqRing (.bigSum v_idx bd (polyFamilyEvalTerm body.mulDeg F (Fin.snoc fvs (.bvar 0))))
              (.bigSum v_idx (.app l N_fn fvs)
                (polyFamilyEvalTerm body.mulDeg F (Fin.snoc fvs (.bvar 0))))) :=
          CtxNoRingQ.mp hAx
            (CtxNoRingQ.ofFOL hAx hΔ
              (.congr_bigSum_bound v_idx hw_lc.1 hfvs_lc
                (polyEvalTerm_isLCAt body.mulDeg _ _ hsnoc_b0_lc)))
            hbd_eq
        let avoidSet : Finset ℕ := body.freeIndVars ∪ Finset.univ.image vs
        have hbody_congr : TPCCtx R Δ
            (.eqRing (.bigSum v_idx bd body)
              (.bigSum v_idx bd (polyFamilyEvalTerm body.mulDeg F (Fin.snoc fvs (.bvar 0))))) := by
          refine bigSum_congr_of_fresh v_idx v_idx hΔ hw_lc.1 hw_lc.2
            (polyEvalTerm_isLCAt body.mulDeg _ _ hsnoc_b0_lc) avoidSet fun j hj_not ↦ ?_
          have hj_vs : ∀ r : Fin l, vs r ≠ j := fun r hr ↦
            hj_not (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩))
          have hvs_j : Function.Injective (Fin.snoc vs j) :=
            injective_snoc_of_forall_ne hvs hj_vs
          let Δj := (Formula.ltInd (.fvar j) bd) :: Δ
          have hΔj : ∀ ψ ∈ Δj, ψ.IsLC :=
            List.forall_mem_cons.mpr
              ⟨Formula.ltInd_isLC (R := R) (s₁ := .fvar j) trivial hw_lc.1, hΔ⟩
          have hop_fr : (body.openInd 0 (.fvar j)).freeRingVars = ∅ := by
            have hsub_fr : ∀ (z : RingTerm R) (c : ℕ),
                (z.openInd c (.fvar j)).freeRingVars = z.freeRingVars := by
              intro z; induction z with
              | fvar _ | bvar _ | oracle _ | app _ _ _ => intro _; rfl
              | add _ _ i₁ i₂ | mul _ _ i₁ i₂ =>
                intro c; simp [RingTerm.openInd_add, RingTerm.openInd_mul,
                  RingTerm.freeRingVars_add, RingTerm.freeRingVars_mul, i₁ c, i₂ c]
              | neg _ iz => intro c; exact iz c
              | bigSum _ _ _ iz => intro c; exact iz (c + 1)
            rw [hsub_fr body 0]; exact hw_fr
          have hop_fi : ∀ x ∈ (body.openInd 0 (.fvar j)).freeIndVars,
              ∃ q : Fin (l + 1), Fin.snoc (α := fun _ ↦ ℕ) vs j q = x := by
            have hsub_fi : ∀ (z : RingTerm R) (c : ℕ),
                (z.openInd c (.fvar j)).freeIndVars ⊆ z.freeIndVars ∪ {j} := by
              have hs_fi : ∀ (s : IndTerm) (c : ℕ),
                  (s.openInd c (.fvar j)).freeIndVars ⊆ s.freeIndVars ∪ {j} := by
                intro s; induction s with
                | fvar _ => intro _; exact Finset.subset_union_left
                | bvar m =>
                  intro c; by_cases hm : m =
                    c <;> simp [IndTerm.openInd_bvar, hm, IndTerm.freeIndVars_fvar,
                      IndTerm.freeIndVars_bvar]
                | app _ _ _ is =>
                  intro c x hx
                  obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hx
                  rcases Finset.mem_union.mp (is q c hq) with h1 | h2
                  · exact Finset.mem_union_left _
                      (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, h1⟩)
                  · exact Finset.mem_union_right _ h2
              intro z; induction z with
              | fvar _ | bvar _ => intro _; simp [RingTerm.openInd_fvar,
                RingTerm.openInd_bvar, RingTerm.freeIndVars_fvar, RingTerm.freeIndVars_bvar]
              | oracle s => intro c; exact hs_fi s c
              | app _ _ sub =>
                intro c x hx
                obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hx
                rcases Finset.mem_union.mp (hs_fi (sub q) c hq) with h1 | h2
                · exact Finset.mem_union_left _
                    (Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, h1⟩)
                · exact Finset.mem_union_right _ h2
              | add _ _ i₁ i₂ | mul _ _ i₁ i₂ =>
                intro c x hx
                rcases Finset.mem_union.mp hx with h1 | h2
                · rcases Finset.mem_union.mp (i₁ c h1) with a | b
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ a)
                  · exact Finset.mem_union_right _ b
                · rcases Finset.mem_union.mp (i₂ c h2) with a | b
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _ a)
                  · exact Finset.mem_union_right _ b
              | neg _ iz => intro c; exact iz c
              | bigSum _ bd' _ iz =>
                intro c x hx
                rcases Finset.mem_union.mp hx with h1 | h2
                · rcases Finset.mem_union.mp (hs_fi bd' c h1) with a | b
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ a)
                  · exact Finset.mem_union_right _ b
                · rcases Finset.mem_union.mp (iz (c + 1) h2) with a | b
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _ a)
                  · exact Finset.mem_union_right _ b
            intro x hx
            rcases Finset.mem_union.mp (hsub_fi body 0 hx) with h1 | h2
            · obtain ⟨r, rfl⟩ := hw_fi x (Finset.mem_union_right _ h1)
              exact ⟨r.castSucc, Fin.snoc_castSucc _ _ _⟩
            · rw [Finset.mem_singleton.mp h2]
              exact ⟨Fin.last l, Fin.snoc_last _ _⟩
          have hop_mulDeg : (body.openInd 0 (.fvar j)).mulDeg = body.mulDeg := by
            have hgen : ∀ (c : ℕ) (z : RingTerm R), (z.openInd c (.fvar j)).mulDeg = z.mulDeg := by
              intro c z; induction z generalizing c with
              | fvar _ | bvar _ | oracle _ | app _ _ _ => rfl
              | add _ _ i₁ i₂ => simp [RingTerm.openInd_add, RingTerm.mulDeg_add, i₁ c, i₂ c]
              | neg _ iz => exact iz c
              | mul _ _ i₁ i₂ => simp [RingTerm.openInd_mul, RingTerm.mulDeg_mul, i₁ c, i₂ c]
              | bigSum _ _ _ iz => exact iz (c + 1)
            exact hgen 0 body
          have ih_j := ih (ringAstDepth (body.openInd 0 (.fvar j)))
            (by rw [ringAstDepth_openInd, ← hsz]; simp [ringAstDepth])
            (Fin.snoc vs j) hvs_j hΔj (body.openInd 0 (.fvar j)) rfl
            (RingTerm.openInd_isLCAt hw_lc.2 (u := .fvar j) trivial) hop_fr hop_fi
          have hF_eq : (fun u : Fin (l + 1) → ℕ ↦
              transRingTerm (assignOfVars R (Fin.snoc vs j) u) (body.openInd 0 (.fvar j))) = F := by
            funext u
            dsimp only [transRingTerm_eq_evalAlgRing, evalAlgRing_eq_at_nil, F]
            have hop_ev := evalAlgRingAt_openInd MvPolynomial.X
              (assignOfVars R (Fin.snoc vs j) u).toMvPoly [] [] (u := .fvar j) trivial hw_lc.2
            dsimp only [List.length_nil, List.nil_append, evalIndTerm_eq_at_nil,
              evalIndTermAt_fvar, evalIndTermAt_bvar, evalIndTermAt_app] at hop_ev
            have hj_val : (assignOfVars R (Fin.snoc vs j) u).toMvPoly.ind j = u (Fin.last l) := by
              simpa [Fin.snoc_last, Assignment.toMvPoly_eq_mk] using
                assignOfVars_ind_apply R hvs_j u (Fin.last l)
            rw [hop_ev, hj_val]
            refine evalAlgRingAt_congr MvPolynomial.X [u (Fin.last l)] [] (t := body)
              (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
            obtain ⟨r, rfl⟩ := hw_fi x (Finset.mem_union_right _ hx)
            have hL := assignOfVars_ind_apply R hvs_j u r.castSucc
            have hR := assignOfVars_ind_apply R hvs (fun q ↦ u q.castSucc) r
            simpa [Fin.snoc_castSucc, Assignment.toMvPoly_eq_mk] using hL.trans hR.symm
          have hfvs_snoc : (fun q : Fin (l + 1) ↦ IndTerm.fvar (Fin.snoc (α := fun _ ↦ ℕ) vs j q)) =
              Fin.snoc fvs (.fvar j) := by
            funext q; refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q <;> simp [fvs]
          have hop_rhs : (polyFamilyEvalTerm body.mulDeg F
              (Fin.snoc fvs (.bvar 0))).openInd 0 (.fvar j) =
              polyFamilyEvalTerm body.mulDeg F (Fin.snoc fvs (.fvar j)) := by
            rw [polyFamilyEvalTerm_openInd body.mulDeg 0 _ _ (u := .fvar j) trivial]
            congr 1; funext q; refine Fin.lastCases ?_ (fun r₀ ↦ ?_) q <;> simp [fvs,
              IndTerm.openInd_fvar, IndTerm.openInd_bvar]
          rw [hop_rhs]
          rwa [hop_mulDeg, hF_eq, hfvs_snoc] at ih_j
        dsimp only [RingTerm.mulDeg_fvar, RingTerm.mulDeg_bvar, RingTerm.mulDeg_oracle,
          RingTerm.mulDeg_app, RingTerm.mulDeg_add, RingTerm.mulDeg_neg, RingTerm.mulDeg_mul,
          RingTerm.mulDeg_bigSum]
        rw [htrans_sum]
        exact tpc_eqRing_trans hbody_congr
          (tpc_eqRing_trans hbd_sum (tpc_eqRing_symm hsum_eval))
  exact hrec (ringAstDepth t) vars hvars hΓ t rfl ht_lc ht_fr ht_fi

end Papers.arxiv_2105_07531
