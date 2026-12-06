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

public import Papers.arxiv_2105_07531.GraphPigeonholePigeons
public import Papers.arxiv_2105_07531.GraphBijectivePigeonholePC

/-!
# Bounded-Degree Graph Bijective PHP Reductions & Propositional Corollaries (§4.1)

This module completes Subsection 4.1 (`sec:bphp_proof`, `BA-SoS-full-version.tex:1596-1628`) of
*First-Order Reasoning and Efficient Semi-Algebraic Proofs* (`arXiv:2105.07531`), proving the
first-order reduction from $\mathrm{bPHP}_G(n)$ to $\mathrm{bPHP}(\theta_G, m(n), n)$ in
$\mathsf{TPC}_{\mathcal{R}}$ (**Proposition `pro:graph_bPHP_TPCR`**) and deducing its universal
first-order and constant-degree propositional refutation corollaries (**Corollary**, `1618-1628`).

All results are proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2105_07531.graph_bPHP_refute_tpcNoRingQ`,
  `Papers.arxiv_2105_07531.graph_bPHP_refute_tpc`: Proposition `pro:graph_bPHP_TPCR`.
* `Papers.arxiv_2105_07531.cor_graph_bPHP_forall_tpc`,
  `Papers.arxiv_2105_07531.cor_graph_bPHP_pcr_of_isUnit`,
  `Papers.arxiv_2105_07531.cor_graph_bPHP_pcr`,
  `Papers.arxiv_2105_07531.cor_graph_bPHP_pcrad`,
  `Papers.arxiv_2105_07531.cor_graph_bPHP_pcr_of_ringChar_pos`: Corollary (`1618-1628`).
-/

public section

namespace Papers.arxiv_2105_07531

section GraphReduction

variable {R : Type*} [CommRing R]

/-- Derive `bPHPItem4` for `graphTheta` from `bPHPGraphItem3`. -/
theorem bPHPItem4_of_graphItem3 {d : ℕ} {Γ : List (Formula R)}
    (G : BoundedBipartiteGraphFamily d) {s_n : IndTerm} (hn : s_n.IsLC)
    (hne10 : TPCCtx R Γ ((Formula.eqRing (.one R) (.zero R)).not))
    (hg3 : TPCCtx R Γ (bPHPGraphItem3 R G s_n)) :
    TPCCtx R Γ (bPHPItem4 (graphTheta R G s_n) (mIndTerm G s_n) s_n) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hΓ := hg3.1
  let θ := graphTheta R G s_n
  let m := mIndTerm G s_n
  have hθ : θ.IsLCAt 2 0 := graphTheta_isLCAt G hn
  have hθ_sw : θ.swapBVar01.IsLCAt 2 0 := RingTerm.swapBVar01_isLCAt hθ
  have hm : m.IsLC := mIndTerm_isLCAt G hn
  let vj := freshVarOfFinset (s_n.freeIndVars ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
  obtain ⟨hvj_n, hvj_Γ⟩ := notMem_ctx_of_fresh (Γ := Γ) (extra := s_n.freeIndVars)
  let Δ := (Formula.ltInd (.fvar vj) s_n) :: Γ
  have hΔ : ∀ ψ ∈ Δ, ψ.IsLC :=
    List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar vj) trivial hn, hΓ⟩
  have hlt_j : TPCCtx R Δ (.ltInd (.fvar vj) s_n) := CtxNoRingQ.hyp hΔ List.mem_cons_self
  have hdisj := open_graphItem3 G hn (s_j := .fvar vj) trivial
    (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΔ hg3) hlt_j
  let ex_vj : Formula R :=
    (Formula.ltInd (.bvar 0) m).and (.eqRing (θ.swapBVar01.openInd 1 (.fvar vj)) (.one R))
  have hex_vj_lc : ex_vj.IsLCAt 1 0 :=
    ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one (IndTerm.isLCAt_of_isLC hm 1),
        IndTerm.const_isLCAt 1 1⟩,
      ⟨RingTerm.openInd_succ_isLCAt (s := .fvar vj) trivial 0 hθ_sw, RingTerm.const_isLCAt 1 1 0⟩⟩
  have hex_goal : TPCCtx R Δ (.existsInd 0 ex_vj) := by
    refine CtxNoRingQ.disjList_elim hAx hex_vj_lc hdisj fun φ hφ ↦ ?_
    obtain ⟨k₀, _, rfl⟩ := List.mem_map.mp hφ
    let pi_t := pigeonNbrTerm G k₀ s_n (.fvar vj)
    have hpi : pi_t.IsLC := IndTerm.binApp_isLCAt _ hn (by trivial)
    let kF : Formula R :=
      (Formula.eqRing (graphEdgeTerm R G s_n pi_t (.fvar vj)) (.one R)).and
      (.eqRing (.oracle (pairIndTerm pi_t (.fvar vj))) (.one R))
    have hΔk : ∀ ψ ∈ kF :: Δ, ψ.IsLC :=
      List.forall_mem_cons.mpr
        ⟨⟨⟨graphEdgeTerm_isLCAt G hn hpi trivial, RingTerm.one_isLC R⟩,
          ⟨IndTerm.binApp_isLCAt _ hpi trivial, RingTerm.one_isLC R⟩⟩, hΔ⟩
    have hk_hyp : TPCCtx R (kF :: Δ) kF := CtxNoRingQ.hyp hΔk List.mem_cons_self
    have hk_e := CtxNoRingQ.and_left hAx hk_hyp
    have hk_x := CtxNoRingQ.and_right hAx hk_hyp
    have hlt_p := CtxNoRingQ.and_left hAx (graphEdge_bounds_ctx G hn hpi (by trivial)
      (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ))
        hΔk hne10) hk_e)
    have hθ1 : TPCCtx R (kF :: Δ) (.eqRing (θ.swapBVar01.inst2 (.fvar vj) pi_t) (.one R)) := by
      rw [show θ.swapBVar01.inst2 (.fvar vj) pi_t = θ.inst2 pi_t (.fvar vj) from
        swapBVar01_openInd_comm hpi trivial, graphTheta_inst2 G hn hpi]
      exact tpc_eqRing_trans (tpc_congr_mul hk_x hk_e) (tpc_one_mul hΔk (RingTerm.one_isLC R))
    have hop_ex : ex_vj.openInd 0 pi_t =
        (Formula.ltInd pi_t m).and (.eqRing (θ.swapBVar01.inst2 (.fvar vj) pi_t) (.one R)) := by
      change Formula.and ((Formula.ltInd (.bvar 0) m).openInd 0 pi_t) _ = _
      rw [openInd_ltInd_at 0 hm]
      simp [IndTerm.openInd_bvar, Formula.openInd_eqRing, RingTerm.inst2_eq_openInd,
        RingTerm.openInd_of_isLCAt (RingTerm.one_isLC R) le_rfl pi_t]
    exact CtxNoRingQ.existsInd_intro hAx 0 hpi hex_vj_lc
      (hop_ex.symm ▸ CtxNoRingQ.and_intro hAx hlt_p hθ1)
  have hop_vj : (((Formula.ltInd (.bvar 0) s_n).imp (.existsInd 0
      ((Formula.ltInd (.bvar 0) m).and (.eqRing θ.swapBVar01 (.one R))))).openInd 0 (.fvar vj)) =
      (Formula.ltInd (.fvar vj) s_n).imp (.existsInd 0 ex_vj) := by
    change ((Formula.ltInd (.bvar 0) s_n).openInd 0 (.fvar vj)).imp
      (Formula.existsInd 0 (((Formula.ltInd (.bvar 0) m).openInd 1 (.fvar vj)).and _)) = _
    rw [openInd_ltInd_at 0 hn, openInd_ltInd_at 1 hm]
    simp [IndTerm.openInd_bvar, Formula.openInd_eqRing, ex_vj,
      RingTerm.openInd_of_isLCAt (RingTerm.one_isLC R) (Nat.zero_le 1) (.fvar vj)]
  have hvj_b0 : vj ∉ (bPHPItem4 θ m s_n).freeIndVars := by
    intro hm'
    simp only [bPHPItem4_eq_bPHPItem2, bPHPItem2_eq_forallInd, Formula.imp_eq_not_or,
      freeIndVars_ltInd, m, mIndTerm_eq_app, IndTerm.freeIndVars_bvar,
      IndTerm.freeIndVars_app, Formula.freeIndVars_eqRing, Formula.freeIndVars_not,
      Formula.freeIndVars_or, Formula.freeIndVars_and, Formula.freeIndVars_forallInd,
      Formula.freeIndVars_existsInd, freeIndVars_ringOne, Finset.empty_union,
      Finset.union_empty, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hm'
    rcases hm' with h | (⟨_, h⟩ | h)
    · exact hvj_n h
    · exact hvj_n h
    · have hsub : θ.swapBVar01.freeIndVars ⊆ θ.freeIndVars := by
        dsimp only [θ, graphTheta_eq_mul, RingTerm.swapBVar01_eq_go_zero,
          RingTerm.swapBVar01_go_fvar, RingTerm.swapBVar01_go_bvar,
          RingTerm.swapBVar01_go_oracle, RingTerm.swapBVar01_go_app, RingTerm.swapBVar01_go_add,
          RingTerm.swapBVar01_go_neg, RingTerm.swapBVar01_go_mul, RingTerm.swapBVar01_go_bigSum,
          pairIndTerm_eq_binApp, graphEdgeTerm_eq_app, IndTerm.binApp_eq_app,
          IndTerm.swapBVar_fvar, IndTerm.swapBVar_bvar, IndTerm.swapBVar_app,
          RingTerm.freeIndVars_fvar, RingTerm.freeIndVars_bvar, RingTerm.freeIndVars_oracle,
          RingTerm.freeIndVars_app, RingTerm.freeIndVars_add, RingTerm.freeIndVars_neg,
          RingTerm.freeIndVars_mul, RingTerm.freeIndVars_bigSum, IndTerm.freeIndVars_fvar,
          IndTerm.freeIndVars_bvar, IndTerm.freeIndVars_app]
        intro v hv
        rcases Finset.mem_union.mp hv with h1 | h2
        · obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp h1
          by_cases hr0 : r.val =
            0 <;> simp [hr0, IndTerm.swapBVar_bvar, IndTerm.freeIndVars_bvar] at hr
        · obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp h2
          by_cases hr0 : r.val = 0
          · simp only [hr0, ↓reduceIte] at hr
            have hswap_sn : ∀ w : IndTerm, (w.swapBVar 0).freeIndVars ⊆ w.freeIndVars := by
              intro w; induction w with
              | fvar _ => exact fun _ h ↦ h
              | bvar j => dsimp only [IndTerm.swapBVar_fvar, IndTerm.swapBVar_bvar,
                IndTerm.swapBVar_app]; split_ifs <;> simp [IndTerm.freeIndVars_bvar]
              | app _ _ _ ih =>
                intro u hu; obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hu
                exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q, ih q hq⟩
            exact Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, hswap_sn s_n hr⟩)
          · by_cases hr1 : r.val =
            1 <;> simp [hr0, hr1, IndTerm.swapBVar_bvar, IndTerm.freeIndVars_bvar] at hr
      exact hvj_n (graphTheta_freeIndVars_subset G s_n (hsub h))
  exact CtxNoRingQ.forallInd_intro hAx 0 vj (bPHPItem4_isLC hθ hm hn) hvj_Γ hvj_b0
    (hop_vj ▸ CtxNoRingQ.imp_intro hex_goal)

/-- Derive `bPHPItem5` for `graphTheta` from `bPHPGraphItem4` alone (used in both `bPHPGraph` and
`fPHPGraph`). -/
theorem bPHPItem5_of_graphItem4 {d : ℕ} {Γ : List (Formula R)}
    (G : BoundedBipartiteGraphFamily d) {s_n : IndTerm} (hn : s_n.IsLC)
    (hne10 : TPCCtx R Γ ((Formula.eqRing (.one R) (.zero R)).not))
    (hg4 : TPCCtx R Γ (bPHPGraphItem4 R G s_n)) :
    TPCCtx R Γ (bPHPItem5 (graphTheta R G s_n) (mIndTerm G s_n) s_n) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  let m := mIndTerm G s_n
  let θ := graphTheta R G s_n
  have hm : m.IsLC := mIndTerm_isLCAt G hn
  have hθ : θ.IsLCAt 2 0 := graphTheta_isLCAt G hn
  have hΓ := hg4.1
  let v0 := freshCtxBaseVar Γ s_n
  have hv_Γ := fun c ↦ (freshOffset_notMem (Γ := Γ) s_n c).1
  have hv_n := fun c ↦ (freshOffset_notMem (Γ := Γ) s_n c).2
  let vj := v0; let vi1 := v0 + 1; let vi2 := v0 + 2
  let Δ := (Formula.not (.eqInd (.fvar vi1) (.fvar vi2))) ::
    (Formula.ltInd (.fvar vi2) m) :: (Formula.ltInd (.fvar vi1) m) ::
    (Formula.ltInd (.fvar vj) s_n) :: Γ
  have hΔ : ∀ ψ ∈ Δ, ψ.IsLC :=
    List.forall_mem_cons.mpr
      ⟨(show (Formula.eqInd (R := R) (.fvar vi1) (.fvar vi2)).IsLC from ⟨trivial, trivial⟩),
      List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar vi2) trivial hm,
      List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar vi1) trivial hm,
      List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar vj) trivial hn, hΓ⟩⟩⟩⟩
  have hθ1 := θ.inst2_isLC hθ (s_i := .fvar vi1) (s_j := .fvar vj) trivial trivial
  have hθ2 := θ.inst2_isLC hθ (s_i := .fvar vi2) (s_j := .fvar vj) trivial trivial
  have hgoal_lc : ((Formula.eqRing (θ.inst2 (.fvar vi1) (.fvar vj)) (.zero R)).or
      (.eqRing (θ.inst2 (.fvar vi2) (.fvar vj)) (.zero R))).IsLC :=
    ⟨⟨hθ1, RingTerm.zero_isLC R⟩, ⟨hθ2, RingTerm.zero_isLC R⟩⟩
  have hcore : TPCCtx R Δ ((Formula.eqRing (θ.inst2 (.fvar vi1) (.fvar vj)) (.zero R)).or
      (.eqRing (θ.inst2 (.fvar vi2) (.fvar vj)) (.zero R))) := by
    have he1 := graphEdge_zero_or_one hΔ G hn (s_i := .fvar vi1) (s_j := .fvar vj) trivial trivial
    refine CtxNoRingQ.or_elim hAx he1 ?_ ?_
    · let g0F := Formula.eqRing (graphEdgeTerm R G s_n (.fvar vi1) (.fvar vj)) (.zero R)
      have hΔ0 := List.forall_mem_cons.mpr ⟨he1.2.1.1, hΔ⟩
      have h0 : TPCCtx R (g0F :: Δ) (.eqRing (θ.inst2 (.fvar vi1) (.fvar vj)) (.zero R)) := by
        rw [graphTheta_inst2 G hn (s_i := .fvar vi1) trivial]
        exact tpc_eqRing_trans
          (tpc_congr_mul (tpc_eqRing_refl hΔ0 (IndTerm.binApp_isLCAt _ trivial trivial))
            (CtxNoRingQ.hyp hΔ0 List.mem_cons_self))
          (tpc_mul_zero hΔ0 (IndTerm.binApp_isLCAt _ trivial trivial))
      exact CtxNoRingQ.or_inl hAx h0 ⟨hθ2, RingTerm.zero_isLC R⟩
    · let g1F := Formula.eqRing (graphEdgeTerm R G s_n (.fvar vi1) (.fvar vj)) (.one R)
      have hΔ1 := List.forall_mem_cons.mpr ⟨he1.2.1.2, hΔ⟩
      have he2 := graphEdge_zero_or_one hΔ1 G hn (s_i := .fvar vi2) (s_j := .fvar vj)
        trivial trivial
      refine CtxNoRingQ.or_elim hAx he2 ?_ ?_
      · let g20F := Formula.eqRing (graphEdgeTerm R G s_n (.fvar vi2) (.fvar vj)) (.zero R)
        have hΔ20 := List.forall_mem_cons.mpr ⟨he2.2.1.1, hΔ1⟩
        have h0 : TPCCtx R (g20F :: g1F :: Δ)
            (.eqRing (θ.inst2 (.fvar vi2) (.fvar vj)) (.zero R)) := by
          rw [graphTheta_inst2 G hn (s_i := .fvar vi2) trivial]
          exact tpc_eqRing_trans
            (tpc_congr_mul (tpc_eqRing_refl hΔ20 (IndTerm.binApp_isLCAt _ trivial trivial))
              (CtxNoRingQ.hyp hΔ20 List.mem_cons_self))
            (tpc_mul_zero hΔ20 (IndTerm.binApp_isLCAt _ trivial trivial))
        exact CtxNoRingQ.or_inr hAx ⟨hθ1, RingTerm.zero_isLC R⟩ h0
      · let g21F := Formula.eqRing (graphEdgeTerm R G s_n (.fvar vi2) (.fvar vj)) (.one R)
        have hΔ21 := List.forall_mem_cons.mpr ⟨he2.2.1.2, hΔ1⟩
        have hne10_21 := CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ)))))) hΔ21 hne10
        have hd1 := graphEdge_pigeonNbr_disj G hn (by trivial) (by trivial) hne10_21
          (CtxNoRingQ.hyp hΔ21 (List.mem_cons_of_mem _ List.mem_cons_self))
        refine CtxNoRingQ.disjList_elim hAx hgoal_lc hd1 fun φ₁ hφ₁ ↦ ?_
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hφ₁
        let eq1F : Formula R := .eqInd (pigeonNbrTerm G k s_n (.fvar vj)) (.fvar vi1)
        have hΔk := List.forall_mem_cons.mpr
          ⟨(show eq1F.IsLC from ⟨IndTerm.binApp_isLCAt _ hn (by trivial), trivial⟩), hΔ21⟩
        have hd2 := graphEdge_pigeonNbr_disj G hn (by trivial) (by trivial)
          (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΔk hne10_21)
          (CtxNoRingQ.hyp hΔk (List.mem_cons_of_mem _ List.mem_cons_self))
        refine CtxNoRingQ.disjList_elim hAx hgoal_lc hd2 fun φ₂ hφ₂ ↦ ?_
        obtain ⟨k', _, rfl⟩ := List.mem_map.mp hφ₂
        let eq2F : Formula R := .eqInd (pigeonNbrTerm G k' s_n (.fvar vj)) (.fvar vi2)
        let Δkk := eq2F :: eq1F :: g21F :: g1F :: Δ
        have hΔkk := List.forall_mem_cons.mpr
          ⟨(show eq2F.IsLC from ⟨IndTerm.binApp_isLCAt _ hn (by trivial), trivial⟩), hΔk⟩
        have hg4_kk := open_graphItem4 G hn (s_j := .fvar vj) trivial
          (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ hχ)))))))) hΔkk hg4)
          (CtxNoRingQ.hyp hΔkk (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))) k k'
        refine CtxNoRingQ.or_elim hAx hg4_kk ?_ ?_
        · let b12 := hg4_kk.2.1.1
          let f12 := ((Formula.eqInd (pigeonNbrTerm G k s_n (.fvar vj))
            (pigeonNbrTerm G k' s_n (.fvar vj))).or
            (.eqRing (.oracle (pairIndTerm (pigeonNbrTerm G k s_n (.fvar vj)) (.fvar vj)))
              (.zero R)))
          have hΔ12 := List.forall_mem_cons.mpr ⟨b12, hΔkk⟩
          refine CtxNoRingQ.or_elim hAx (CtxNoRingQ.hyp hΔ12 List.mem_cons_self) ?_ ?_
          · let eqkk : Formula R :=
              .eqInd (pigeonNbrTerm G k s_n (.fvar vj)) (pigeonNbrTerm G k' s_n (.fvar vj))
            have hΔa := List.forall_mem_cons.mpr ⟨b12.1, hΔ12⟩
            have heq1_w : TPCCtx R (eqkk :: f12 :: Δkk) eq1F :=
              CtxNoRingQ.hyp hΔa (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self)))
            have heq2_w : TPCCtx R (eqkk :: f12 :: Δkk) eq2F :=
              CtxNoRingQ.hyp hΔa (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                List.mem_cons_self))
            have hsym1 := CtxNoRingQ.mp hAx
              (CtxNoRingQ.ofFOL hAx hΔa
                (.eqInd_symm (IndTerm.binApp_isLCAt _ hn (by trivial)) (by trivial))) heq1_w
            have h_1_k' := CtxNoRingQ.mp hAx
              (CtxNoRingQ.ofFOL hAx hΔa
                (.eqInd_trans (by trivial) (IndTerm.binApp_isLCAt _ hn (by trivial))
                  (IndTerm.binApp_isLCAt _ hn (by trivial))))
              (CtxNoRingQ.and_intro hAx hsym1 (CtxNoRingQ.hyp hΔa List.mem_cons_self))
            have h_12 := CtxNoRingQ.mp hAx
              (CtxNoRingQ.ofFOL hAx hΔa
                (.eqInd_trans (by trivial) (IndTerm.binApp_isLCAt _ hn (by trivial)) (by trivial)))
              (CtxNoRingQ.and_intro hAx h_1_k' heq2_w)
            have hne_w : TPCCtx R (eqkk :: f12 :: Δkk)
                (Formula.not (.eqInd (.fvar vi1) (.fvar vi2))) :=
              CtxNoRingQ.hyp hΔa (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self))))))
            exact CtxNoRingQ.exfalso hAx h_12 hne_w hgoal_lc
          · let x0F : Formula R :=
              .eqRing (.oracle (pairIndTerm (pigeonNbrTerm G k s_n (.fvar vj)) (.fvar vj)))
                (.zero R)
            have hΔb := List.forall_mem_cons.mpr ⟨b12.2, hΔ12⟩
            have heq1_w : TPCCtx R (x0F :: f12 :: Δkk) eq1F :=
              CtxNoRingQ.hyp hΔb (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self)))
            have hxi1_0 := tpc_eqRing_trans
              (tpc_eqRing_symm (tpc_congr_oracle_pair_left (s_j := .fvar vj) trivial heq1_w))
              (CtxNoRingQ.hyp hΔb List.mem_cons_self)
            have hθ1_0 : TPCCtx R (x0F :: f12 :: Δkk)
                (.eqRing (θ.inst2 (.fvar vi1) (.fvar vj)) (.zero R)) := by
              rw [graphTheta_inst2 G hn (s_i := .fvar vi1) trivial]
              exact tpc_eqRing_trans
                (tpc_congr_mul hxi1_0
                  (tpc_eqRing_refl hΔb (graphEdgeTerm_isLCAt G hn (by trivial) (by trivial))))
                (tpc_zero_mul hΔb (graphEdgeTerm_isLCAt G hn (by trivial) (by trivial)))
            exact CtxNoRingQ.or_inl hAx hθ1_0 ⟨hθ2, RingTerm.zero_isLC R⟩
        · let xk'F : Formula R :=
            .eqRing (.oracle (pairIndTerm (pigeonNbrTerm G k' s_n (.fvar vj)) (.fvar vj))) (.zero R)
          have hΔc := List.forall_mem_cons.mpr ⟨hg4_kk.2.1.2, hΔkk⟩
          have heq2_w : TPCCtx R (xk'F :: Δkk) eq2F :=
            CtxNoRingQ.hyp hΔc (List.mem_cons_of_mem _ List.mem_cons_self)
          have hxi2_0 := tpc_eqRing_trans
            (tpc_eqRing_symm (tpc_congr_oracle_pair_left (s_j := .fvar vj) trivial heq2_w))
            (CtxNoRingQ.hyp hΔc List.mem_cons_self)
          have hθ2_0 : TPCCtx R (xk'F :: Δkk)
              (.eqRing (θ.inst2 (.fvar vi2) (.fvar vj)) (.zero R)) := by
            rw [graphTheta_inst2 G hn (s_i := .fvar vi2) trivial]
            exact tpc_eqRing_trans
              (tpc_congr_mul hxi2_0
                (tpc_eqRing_refl hΔc (graphEdgeTerm_isLCAt G hn (by trivial) (by trivial))))
              (tpc_zero_mul hΔc (graphEdgeTerm_isLCAt G hn (by trivial) (by trivial)))
          exact CtxNoRingQ.or_inr hAx ⟨hθ1, RingTerm.zero_isLC R⟩ hθ2_0
  -- Generalize `vi2`, `vi1`, `vj` into `bPHPItem5 θ m s_n`:
  have himp3 := CtxNoRingQ.imp_intro (CtxNoRingQ.imp_intro hcore)
  let body2 : Formula R :=
    (Formula.ltInd (.bvar 0) m).imp
      (((Formula.eqInd (.fvar vi1) (.bvar 0)).not).imp
        ((Formula.eqRing (((θ.remap2 0 1 2).openInd 2 (.fvar vj)).openInd 1 (.fvar vi1))
            (.zero R)).or
          (.eqRing (((θ.remap2 0 0 2).openInd 2 (.fvar vj)).openInd 1 (.fvar vi1)) (.zero R))))
  have hb2_lc : body2.IsLCAt 1 0 := by
    have hr1 := θ.remap2_isLCAt3 hθ (a_i := 1) (a_j := 2) (by decide) (by decide)
    have hr0 := θ.remap2_isLCAt3 hθ (a_i := 0) (a_j := 2) (by decide) (by decide)
    exact ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one (IndTerm.isLCAt_of_isLC hm 1),
        IndTerm.const_isLCAt 1 1⟩,
      ⟨⟨trivial, Nat.zero_lt_one⟩,
        ⟨⟨RingTerm.openInd_isLCAt (RingTerm.openInd_isLCAt hr1 trivial) trivial,
            RingTerm.const_isLCAt 0 1 0⟩,
          ⟨RingTerm.openInd_isLCAt (RingTerm.openInd_isLCAt hr0 trivial) trivial,
            RingTerm.const_isLCAt 0 1 0⟩⟩⟩⟩
  have hop_vi2 : body2.openInd 0 (.fvar vi2) =
      (Formula.ltInd (.fvar vi2) m).imp
        (((Formula.eqInd (.fvar vi1) (.fvar vi2)).not).imp
          ((Formula.eqRing (θ.inst2 (.fvar vi1) (.fvar vj)) (.zero R)).or
            (.eqRing (θ.inst2 (.fvar vi2) (.fvar vj)) (.zero R)))) := by
    change ((Formula.ltInd (.bvar 0) m).openInd 0 (.fvar vi2)).imp _ = _
    rw [openInd_ltInd_at 0 hm]
    simp only [IndTerm.openInd_fvar, IndTerm.openInd_bvar, ↓reduceIte, Formula.openInd_eqInd,
      Formula.openInd_eqRing, Formula.openInd_not, Formula.openInd_or, Formula.imp_eq_not_or,
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) le_rfl (.fvar vi2),
      θ.remap2_openInd3 hθ (a_i := 1) (a_j := 2) (by decide) (by decide) (u₀ := .fvar vi2)
        (u₁ := .fvar vi1) (u₂ := .fvar vj) trivial trivial trivial,
      θ.remap2_openInd3 hθ (a_i := 0) (a_j := 2) (by decide) (by decide) (u₀ := .fvar vi2)
        (u₁ := .fvar vi1) (u₂ := .fvar vj) trivial trivial trivial]
    rfl
  have hvi2_ctx : ∀ χ ∈ (Formula.ltInd (R := R) (.fvar vi1) m) ::
      (Formula.ltInd (.fvar vj) s_n) :: Γ, vi2 ∉ χ.freeIndVars := by
    intro χ hχ hm'
    rcases List.mem_cons.mp hχ with rfl | hχ'
    · simp only [freeIndVars_ltInd, m, mIndTerm_eq_app, IndTerm.freeIndVars_fvar,
      IndTerm.freeIndVars_app, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hm'
      rcases hm' with h | ⟨_, h⟩; · omega
      · exact hv_n 2 h
    · rcases List.mem_cons.mp hχ' with rfl | hχ''
      · simp only [freeIndVars_ltInd, IndTerm.freeIndVars_fvar, Finset.mem_union,
        Finset.mem_singleton] at hm'
        rcases hm' with h | h; · omega
        · exact hv_n 2 h
      · exact hv_Γ 2 χ hχ'' hm'
  have hvi2_b2 : vi2 ∉ body2.freeIndVars := by
    intro hm'
    simp only [body2, Formula.imp_eq_not_or, freeIndVars_ltInd, m, mIndTerm_eq_app,
      IndTerm.freeIndVars_fvar, IndTerm.freeIndVars_bvar, IndTerm.freeIndVars_app,
      Formula.freeIndVars_eqInd, Formula.freeIndVars_eqRing, Formula.freeIndVars_not,
      Formula.freeIndVars_or, freeIndVars_ringZero, Finset.empty_union, Finset.union_empty,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hm'
    rcases hm' with ⟨_, h⟩ | (h12 | (hr1 | hr0))
    · exact hv_n 2 h
    · omega
    · rcases Finset.mem_union.mp (freeIndVars_openInd_subset _ _ 1 hr1) with hr1' | h1
      · rcases Finset.mem_union.mp (freeIndVars_openInd_subset _ _ 2 hr1') with hr1'' | h0
        · rw [RingTerm.remap2_freeIndVars] at hr1''
          exact hv_n 2 (graphTheta_freeIndVars_subset G s_n hr1'')
        · simp [IndTerm.freeIndVars_fvar] at h0; omega
      · simp [IndTerm.freeIndVars_fvar] at h1; omega
    · rcases Finset.mem_union.mp (freeIndVars_openInd_subset _ _ 1 hr0) with hr0' | h1
      · rcases Finset.mem_union.mp (freeIndVars_openInd_subset _ _ 2 hr0') with hr0'' | h0
        · rw [RingTerm.remap2_freeIndVars] at hr0''
          exact hv_n 2 (graphTheta_freeIndVars_subset G s_n hr0'')
        · simp [IndTerm.freeIndVars_fvar] at h0; omega
      · simp [IndTerm.freeIndVars_fvar] at h1; omega
  have hg_vi2 := CtxNoRingQ.imp_intro (CtxNoRingQ.forallInd_intro hAx 0 vi2 hb2_lc
    hvi2_ctx hvi2_b2 (hop_vi2 ▸ himp3))
  let body1 : Formula R :=
    (Formula.ltInd (.bvar 0) m).imp
      (.forallInd 0 ((Formula.ltInd (.bvar 0) m).imp
        (((Formula.eqInd (.bvar 1) (.bvar 0)).not).imp
          ((Formula.eqRing ((θ.remap2 0 1 2).openInd 2 (.fvar vj)) (.zero R)).or
            (.eqRing ((θ.remap2 0 0 2).openInd 2 (.fvar vj)) (.zero R))))))
  have hb1_lc : body1.IsLCAt 1 0 := by
    have hr1 := θ.remap2_isLCAt3 hθ (a_i := 1) (a_j := 2) (by decide) (by decide)
    have hr0 := θ.remap2_isLCAt3 hθ (a_i := 0) (a_j := 2) (by decide) (by decide)
    exact ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one (IndTerm.isLCAt_of_isLC hm 1),
        IndTerm.const_isLCAt 1 1⟩,
      ⟨⟨IndTerm.binApp_isLCAt _ (bvar_isLCAt (by decide)) (IndTerm.isLCAt_of_isLC hm 2),
          IndTerm.const_isLCAt 1 2⟩,
        ⟨⟨(bvar_isLCAt (by decide)), (bvar_isLCAt (by decide))⟩,
          ⟨⟨RingTerm.openInd_isLCAt hr1 trivial, RingTerm.const_isLCAt 0 2 0⟩,
            ⟨RingTerm.openInd_isLCAt hr0 trivial, RingTerm.const_isLCAt 0 2 0⟩⟩⟩⟩⟩
  have hop_vi1 : body1.openInd 0 (.fvar vi1) =
      (Formula.ltInd (.fvar vi1) m).imp (.forallInd 0 body2) := by
    change ((Formula.ltInd (.bvar 0) m).openInd 0 (.fvar vi1)).imp
      (Formula.forallInd 0 (((Formula.ltInd (.bvar 0) m).openInd 1 (.fvar vi1)).imp _)) = _
    rw [openInd_ltInd_at 0 hm, openInd_ltInd_at 1 hm]
    simp [IndTerm.openInd_bvar, Formula.openInd_eqInd, Formula.openInd_eqRing,
      Formula.openInd_not, Formula.openInd_or, Formula.imp_eq_not_or, body2,
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) (Nat.zero_le 1) (.fvar vi1)]
  have hvi1_ctx : ∀ χ ∈ (Formula.ltInd (R := R) (.fvar vj) s_n) :: Γ, vi1 ∉ χ.freeIndVars := by
    intro χ hχ hm'
    rcases List.mem_cons.mp hχ with rfl | hχ'
    · simp only [freeIndVars_ltInd, IndTerm.freeIndVars_fvar, Finset.mem_union,
      Finset.mem_singleton] at hm'
      rcases hm' with h | h; · omega
      · exact hv_n 1 h
    · exact hv_Γ 1 χ hχ' hm'
  have hvi1_b1 : vi1 ∉ body1.freeIndVars := by
    intro hm'
    simp only [body1, Formula.imp_eq_not_or, freeIndVars_ltInd, m, mIndTerm_eq_app,
      IndTerm.freeIndVars_bvar, IndTerm.freeIndVars_app, Formula.freeIndVars_eqInd,
      Formula.freeIndVars_eqRing, Formula.freeIndVars_not, Formula.freeIndVars_or,
      Formula.freeIndVars_forallInd, freeIndVars_ringZero, Finset.empty_union,
      Finset.union_empty, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hm'
    rcases hm' with ⟨_, h⟩ | (⟨_, h⟩ | (hr1 | hr0))
    · exact hv_n 1 h
    · exact hv_n 1 h
    · rcases Finset.mem_union.mp (freeIndVars_openInd_subset _ _ 2 hr1) with hr1' | h0
      · rw [RingTerm.remap2_freeIndVars] at hr1'
        exact hv_n 1 (graphTheta_freeIndVars_subset G s_n hr1')
      · simp [IndTerm.freeIndVars_fvar] at h0; omega
    · rcases Finset.mem_union.mp (freeIndVars_openInd_subset _ _ 2 hr0) with hr0' | h0
      · rw [RingTerm.remap2_freeIndVars] at hr0'
        exact hv_n 1 (graphTheta_freeIndVars_subset G s_n hr0')
      · simp [IndTerm.freeIndVars_fvar] at h0; omega
  have hg_vi1 := CtxNoRingQ.imp_intro (CtxNoRingQ.forallInd_intro hAx 0 vi1 hb1_lc
    hvi1_ctx hvi1_b1 (hop_vi1 ▸ hg_vi2))
  have hop_vj : (((Formula.ltInd (.bvar 0) s_n).imp
      (.forallInd 0 ((Formula.ltInd (.bvar 0) m).imp
        (.forallInd 0 ((Formula.ltInd (.bvar 0) m).imp
          (((Formula.eqInd (.bvar 1) (.bvar 0)).not).imp
            ((Formula.eqRing (θ.remap2 0 1 2) (.zero R)).or
              (.eqRing (θ.remap2 0 0 2) (.zero R))))))))).openInd 0 (.fvar vj)) =
      (Formula.ltInd (.fvar vj) s_n).imp (.forallInd 0 body1) := by
    change ((Formula.ltInd (.bvar 0) s_n).openInd 0 (.fvar vj)).imp
      (Formula.forallInd 0 (((Formula.ltInd (.bvar 0) m).openInd 1 (.fvar vj)).imp
        (Formula.forallInd 0 (((Formula.ltInd (.bvar 0) m).openInd 2 (.fvar vj)).imp _)))) = _
    rw [openInd_ltInd_at 0 hn, openInd_ltInd_at 1 hm, openInd_ltInd_at 2 hm]
    simp [IndTerm.openInd_bvar, Formula.openInd_eqInd, Formula.openInd_eqRing,
      Formula.openInd_not, Formula.openInd_or, Formula.imp_eq_not_or, body1,
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) (Nat.zero_le 2) (.fvar vj)]
  have hvj_b0 : vj ∉ (bPHPItem5 θ m s_n).freeIndVars := by
    intro hm'
    simp only [bPHPItem5_eq_forallInd, Formula.imp_eq_not_or, freeIndVars_ltInd, m,
      mIndTerm_eq_app, IndTerm.freeIndVars_bvar, IndTerm.freeIndVars_app,
      Formula.freeIndVars_eqInd, Formula.freeIndVars_eqRing, Formula.freeIndVars_not,
      Formula.freeIndVars_or, Formula.freeIndVars_forallInd, freeIndVars_ringZero,
      Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and, RingTerm.remap2_freeIndVars] at hm'
    rcases hm' with h | (⟨_, h⟩ | (⟨_, h⟩ | (h | h))) <;>
      first | exact hv_n 0 h | exact hv_n 0 (graphTheta_freeIndVars_subset G s_n h)
  exact CtxNoRingQ.forallInd_intro hAx 0 vj (bPHPItem5_isLC hθ hm hn) (hv_Γ 0) hvj_b0
    (hop_vj ▸ hg_vi1)

/-- **Proposition `pro:graph_bPHP_TPCR`** (`BA-SoS-full-version.tex:1596-1610`, in
`TPCNoRingQProvable`): $\mathsf{TPC}_{\mathcal{R}}$ proves
$(\rho(m(n)) \neq \rho(n)) \to \neg \mathrm{bPHP}_G(n)$. -/
theorem graph_bPHP_refute_tpcNoRingQ {d : ℕ} (G : BoundedBipartiteGraphFamily d)
    {s_n : IndTerm} (hn : s_n.IsLC) :
    TPCNoRingQProvable R
      (((Formula.eqRing (rhoTerm R (mIndTerm G s_n)) (rhoTerm R s_n)).not).imp
        ((bPHPGraph R G s_n).not)) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  let m := mIndTerm G s_n
  have hm : m.IsLC := mIndTerm_isLCAt G hn
  have hneq_lc : (Formula.not (.eqRing (rhoTerm R m) (rhoTerm R s_n))).IsLC :=
    ⟨rhoTerm_isLC R hm, rhoTerm_isLC R hn⟩
  have hg_lc : (bPHPGraph R G s_n).IsLC := bPHPGraph_isLC G hn
  refine CtxNoRingQ.toFOL (CtxNoRingQ.imp_intro (CtxNoRingQ.not_intro hAx ?_))
  let Γ : List (Formula R) :=
    [bPHPGraph R G s_n, (Formula.eqRing (rhoTerm R m) (rhoTerm R s_n)).not]
  have hΓ : ∀ ψ ∈ Γ, ψ.IsLC :=
    List.forall_mem_cons.mpr ⟨hg_lc, List.forall_mem_singleton.mpr hneq_lc⟩
  have hg : TPCCtx R Γ (bPHPGraph R G s_n) := CtxNoRingQ.hyp hΓ List.mem_cons_self
  have hneq : TPCCtx R Γ ((Formula.eqRing (rhoTerm R m) (rhoTerm R s_n)).not) :=
    CtxNoRingQ.hyp hΓ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hne10 : TPCCtx R Γ ((Formula.eqRing (.one R) (.zero R)).not) := by
    refine CtxNoRingQ.not_intro hAx ?_
    have h10_lc : (Formula.eqRing (.one R) (.zero R)).IsLC :=
      ⟨RingTerm.one_isLC R, RingTerm.zero_isLC R⟩
    have hΓ1 := List.forall_mem_cons.mpr ⟨h10_lc, hΓ⟩
    exact CtxNoRingQ.exfalso hAx
      (tpc_eq_of_one_eq_zero (rhoTerm_isLC R hm) (rhoTerm_isLC R hn)
        (CtxNoRingQ.hyp hΓ1 List.mem_cons_self))
      (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΓ1 hneq)
      (Formula.falsum_isLC R)
  have hg123 := CtxNoRingQ.and_left hAx hg
  have hg12 := CtxNoRingQ.and_left hAx hg123
  have hg1 := CtxNoRingQ.and_left hAx hg12
  have hg2 := CtxNoRingQ.and_right hAx hg12
  have hg3 := CtxNoRingQ.and_right hAx hg123
  have hg4 := CtxNoRingQ.and_right hAx hg
  have hbphp : TPCCtx R Γ (bPHP (graphTheta R G s_n) m s_n) :=
    CtxNoRingQ.and_intro hAx
      (CtxNoRingQ.and_intro hAx
        (CtxNoRingQ.and_intro hAx
          (CtxNoRingQ.and_intro hAx
            (bPHPItem1_of_graphItems12 G hn hne10 hg1 hg2)
            (bPHPItem2_of_graphItem1 G hn hne10 hg1))
          (bPHPItem3_of_graphItem2 G hn hne10 hg2))
        (bPHPItem4_of_graphItem3 G hn hne10 hg3))
      (bPHPItem5_of_graphItem4 G hn hne10 hg4)
  have href := CtxNoRingQ.mp hAx
    (CtxNoRingQ.ofFOL hAx hΓ (bPHP_refute_tpcNoRingQ (graphTheta_isLCAt G hn) hm hn)) hneq
  exact CtxNoRingQ.exfalso hAx hbphp href (Formula.falsum_isLC R)

/-- **Proposition `pro:graph_bPHP_TPCR`** (`BA-SoS-full-version.tex:1596-1610`):
$\mathsf{TPC}_{\mathcal{R}}$ proves
$(\rho(m(n)) \neq \rho(n)) \to \neg \mathrm{bPHP}_G(n)$. -/
theorem graph_bPHP_refute_tpc {d : ℕ} (G : BoundedBipartiteGraphFamily d)
    {s_n : IndTerm} (hn : s_n.IsLC) :
    TPCProvable R
      (((Formula.eqRing (rhoTerm R (mIndTerm G s_n)) (rhoTerm R s_n)).not).imp
        ((bPHPGraph R G s_n).not)) :=
  (graph_bPHP_refute_tpcNoRingQ G hn).toTPCProvable

/-- Free-variable refutation when $\rho(m(n)) \neq \rho(n)$ for all $n \in \mathbb{N}$
(`BA-SoS-full-version.tex:1618-1628`). -/
theorem graph_bPHP_not_of_card_ne {d : ℕ} (G : BoundedBipartiteGraphFamily d)
    (hcard : ∀ n : ℕ, (G.numPigeons n : R) ≠ (n : R)) (i : ℕ) :
    TPCNoRingQProvable R ((bPHPGraph R G (.fvar i)).not) := by
  have hneq : TPCNoRingQProvable R
      ((Formula.eqRing (rhoTerm R (mIndTerm G (.fvar i))) (rhoTerm R (.fvar i))).not) := by
    refine tpcNoRingQ_of_pureIndex_valid
      ⟨rhoTerm_isLC R (mIndTerm_isLCAt G (s_n := .fvar i) trivial),
        rhoTerm_isLC R (n := .fvar i) trivial⟩
      rfl rfl fun A α ↦ ?_
    change evalStdRing A α (rhoTerm R (mIndTerm G (.fvar i))) ≠
      evalStdRing A α (rhoTerm R (.fvar i))
    rw [evalStdRing_rhoTerm, evalStdRing_rhoTerm]
    exact hcard (α.ind i)
  exact .mp (graph_bPHP_refute_tpcNoRingQ G (s_n := .fvar i) trivial) hneq


/-- **Corollary (First-Order Refutation in `TPCNoRingQProvable`,
`BA-SoS-full-version.tex:1618-1621`)**:
if $\rho(m(n)) \neq \rho(n)$ for all $n \in \mathbb{N}$, then $\mathsf{TPC}_{\mathcal{R}}$ proves
$\forall n,\, \neg \mathrm{bPHP}_G(n)$ without ring quantifiers. -/
theorem cor_graph_bPHP_forall_tpcNoRingQ {d : ℕ} (G : BoundedBipartiteGraphFamily d)
    (hcard : ∀ n : ℕ, (G.numPigeons n : R) ≠ (n : R)) :
    TPCNoRingQProvable R (.mkForallInd 0 ((bPHPGraph R G (.fvar 0)).not)) :=
  FOLProvableNoRingQ.mkForallInd_intro 0 (bPHPGraph_isLC G (s_n := .fvar 0) trivial)
    (graph_bPHP_not_of_card_ne G hcard 0)

/-- **Corollary (First-Order Refutation in `TPCProvable`,
`BA-SoS-full-version.tex:1618-1621`)**:
if $\rho(m(n)) \neq \rho(n)$ for all $n \in \mathbb{N}$, then $\mathsf{TPC}_{\mathcal{R}}$ proves
$\forall n,\, \neg \mathrm{bPHP}_G(n)$. -/
theorem cor_graph_bPHP_forall_tpc {d : ℕ} (G : BoundedBipartiteGraphFamily d)
    (hcard : ∀ n : ℕ, (G.numPigeons n : R) ≠ (n : R)) :
    TPCProvable R (.mkForallInd 0 ((bPHPGraph R G (.fvar 0)).not)) :=
  (cor_graph_bPHP_forall_tpcNoRingQ G hcard).toTPCProvable

end GraphReduction

/-- **Corollary (Constant-Degree $\mathsf{PC}^{\mathrm{rad}}_{\mathcal{R}}$ Refutations,
`BA-SoS-full-version.tex:1618-1623`)**: over any field `R`, if $(m(n) : R) \neq (n : R)$ for all
$n \in \mathbb{N}$, then the propositional family $\langle \mathrm{bPHP}_G \rangle_{[n]}$ has
refutations in $\mathsf{PC}^{\mathrm{rad}}_{\mathcal{R}}$ within a
uniform constant degree `d_ref`. -/
theorem cor_graph_bPHP_pcrad {R : Type*} [Field R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d)
    (hcard : ∀ n : ℕ, (G.numPigeons n : R) ≠ (n : R)) :
    ∃ d_ref : ℕ, ∀ (α : Assignment R) (n : ℕ),
      PCRadRefutable (transFormula (α.updateInd 0 n) (bPHPGraph R G (.fvar 0))) d_ref := by
  obtain ⟨d_ref, hd⟩ := transTPC_noRingQ (bPHPGraph_isIndPC R G (.fvar 0))
    (graph_bPHP_not_of_card_ne G hcard 0)
  exact ⟨d_ref, fun α n ↦ hd (α.updateInd 0 n)⟩

/-- **Corollary (Constant-Degree $\mathsf{PC}_{\mathcal{R}} + \mathsf{Bool}$ Refutations in
Positive Characteristic, `BA-SoS-full-version.tex:1618-1623` & Proposition 9)**: over any field `R`
of positive characteristic, if $(m(n) : R) \neq (n : R)$ for all $n \in \mathbb{N}$, then the
propositional family $\langle \mathrm{bPHP}_G \rangle_{[n]} \cup \mathsf{Bool}$ has
refutations in
$\mathsf{PC}_{\mathcal{R}}$ within a
uniform constant degree `d_ref`. -/
theorem cor_graph_bPHP_pcr_of_ringChar_pos {R : Type*} [Field R] (hchar : 0 < ringChar R) {d : ℕ}
    (G : BoundedBipartiteGraphFamily d)
    (hcard : ∀ n : ℕ, (G.numPigeons n : R) ≠ (n : R)) :
    ∃ d_ref : ℕ, ∀ (α : Assignment R) (n : ℕ),
      PCRRefutable
        (transFormula (α.updateInd 0 n) (bPHPGraph R G (.fvar 0)) ∪ boolAxiomSet ℕ R) d_ref := by
  obtain ⟨d₀, hd₀⟩ := cor_graph_bPHP_pcrad G hcard
  obtain ⟨f, hf⟩ := (pcr_bool_simEquiv_pcrad_bool_of_ringChar_pos (σ := ℕ) hchar).1
  refine ⟨f d₀, fun α n ↦ hf d₀ _ ?_⟩
  obtain ⟨ls, hls, h1, hdeg⟩ := hd₀ α n
  exact ⟨ls, hls.mono Set.subset_union_left, h1, hdeg⟩

/-- **Corollary (Constant-Degree $\mathsf{PC}_{\mathcal{R}, d}$ Refutations when $m(n) - n$ is a
Unit, `BA-SoS-full-version.tex:1618-1623`)**: over any commutative ring `R`, if
$(m(n) : R) - (n : R)$ is a unit for every $n \in \mathbb{N}$, then the propositional family
$\langle \mathrm{bPHP}_G \rangle_{[n]}$ has radical-free $\mathsf{PC}_{\mathcal{R}}$ refutations
within uniform constant degree `max 2 (d + 1)`. -/
theorem cor_graph_bPHP_pcr_of_isUnit {R : Type*} [CommRing R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d)
    (hunit : ∀ n : ℕ, IsUnit ((G.numPigeons n : R) - (n : R))) :
    ∃ d_ref : ℕ, ∀ (α : Assignment R) (n : ℕ),
      PCRRefutable (transFormula (α.updateInd 0 n) (bPHPGraph R G (.fvar 0))) d_ref := by
  refine ⟨max 2 (d + 1), fun α n ↦ ?_⟩
  by_cases h10 : (1 : R) = 0
  · have h_eq : (1 : MvPolynomial ℕ R) = 0 := by
      rw [← map_one (MvPolynomial.C (σ := ℕ) (R := R)), h10, map_zero]
    refine ⟨[0], .zero .nil, ?_, by simp⟩
    rw [h_eq]
    exact List.mem_cons_self
  · by_cases hd0 : d = 0
    · subst hd0
      have h1_mem := graph_bPHP_pcr_d0_one_mem G α n (hunit n) h10
      exact ⟨[1], .ax .nil h1_mem, List.mem_cons_self, by simp⟩
    · have hd : 0 < d := Nat.pos_of_ne_zero hd0
      have hdiff := graph_bPHP_pcr_diff_const G α n hd
      obtain ⟨u, hu⟩ := hunit n
      have hsmul := pcrDerivable_smul (↑u⁻¹ : R) hdiff
      have heq1 : MvPolynomial.C (σ := ℕ) (↑u⁻¹ : R) *
          MvPolynomial.C ((G.numPigeons n : R) - (n : R)) = 1 := by
        rw [← map_mul, ← hu, Units.inv_mul, map_one]
      rwa [heq1] at hsmul

/-- **Corollary (Constant-Degree $\mathsf{PC}_{\mathcal{R}, d}$ Refutations over Fields,
`BA-SoS-full-version.tex:1618-1623`)**: over any field `R`, if $(m(n) : R) \neq (n : R)$ for all
$n \in \mathbb{N}$, then the propositional family $\langle \mathrm{bPHP}_G \rangle_{[n]}$ has
radical-free $\mathsf{PC}_{\mathcal{R}}$ refutations within uniform constant degree `max 2 (d + 1)`.
-/
theorem cor_graph_bPHP_pcr {R : Type*} [Field R] {d : ℕ}
    (G : BoundedBipartiteGraphFamily d)
    (hcard : ∀ n : ℕ, (G.numPigeons n : R) ≠ (n : R)) :
    ∃ d_ref : ℕ, ∀ (α : Assignment R) (n : ℕ),
      PCRRefutable (transFormula (α.updateInd 0 n) (bPHPGraph R G (.fvar 0))) d_ref :=
  cor_graph_bPHP_pcr_of_isUnit G fun n ↦ isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hcard n))

end Papers.arxiv_2105_07531
