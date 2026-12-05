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

public import Papers.arxiv_2105_07531.GraphPigeonholeDefs

/-!
# Bounded-Degree Graph PHP Pigeon-Row Reductions (§4.1 of `arXiv:2105.07531`)

This module proves the pigeon-totality, Booleanity, and pigeon-injectivity row derivations
(`bPHPItem1_of_graphItems12`, `bPHPItem2_of_graphItem1`, `bPHPItem3_of_graphItem2`) reducing
bounded-degree graph PHP axioms to `bPHP` axioms on `graphTheta`.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_07531


section GraphReduction

variable {R : Type*} [CommRing R]

theorem graphEdge_pigeonNbr_disj {d : ℕ} {Γ : List (Formula R)}
    (G : BoundedBipartiteGraphFamily d) {s_n s_i s_j : IndTerm}
    (hn : s_n.IsLC) (hi : s_i.IsLC) (hj : s_j.IsLC)
    (hne10 : TPCCtx R Γ ((Formula.eqRing (.one R) (.zero R)).not))
    (hedge : TPCCtx R Γ (.eqRing (graphEdgeTerm R G s_n s_i s_j) (.one R))) :
    TPCCtx R Γ (disjList R ((List.finRange d).map fun k ↦
      .eqInd (pigeonNbrTerm G k s_n s_j) s_i)) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hΓ := hedge.1
  have hg := graphEdgeTerm_isLCAt (R := R) G hn hi hj
  have hdisj_lc : (disjList R ((List.finRange d).map fun k ↦
      Formula.eqInd (pigeonNbrTerm G k s_n s_j) s_i)).IsLC := by
    refine disjList_isLCAt fun φ hφ ↦ ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hφ
    exact ⟨IndTerm.binApp_isLCAt _ hn hj, hi⟩
  have hpure : (disjList R ((List.finRange d).map fun k ↦
      Formula.eqInd (pigeonNbrTerm G k s_n s_j) s_i)).isPureIndex = true := by
    have hgen : ∀ l : List (Fin d),
        (disjList R (l.map fun k ↦ Formula.eqInd (pigeonNbrTerm G k s_n s_j) s_i)).isPureIndex =
          true := fun l ↦ by induction l with
      | nil => rfl
      | cons _ l ihl => simp [disjList_cons, Formula.isPureIndex_eqInd,
        Formula.isPureIndex_or, ihl]
    exact hgen (List.finRange d)
  have hfr : (disjList R ((List.finRange d).map fun k ↦
      Formula.eqInd (pigeonNbrTerm G k s_n s_j) s_i)).freeRingVars = ∅ := by
    have hgen : ∀ l : List (Fin d),
        (disjList R (l.map fun k ↦ Formula.eqInd (pigeonNbrTerm G k s_n s_j) s_i)).freeRingVars =
          ∅ := fun l ↦ by induction l with
      | nil => rfl
      | cons _ l ihl => simp [disjList_cons, Formula.freeRingVars_eqInd,
        Formula.freeRingVars_or, ihl]
    exact hgen (List.finRange d)
  have himp : TPCCtx R Γ
      ((Formula.eqRing (graphEdgeTerm R G s_n s_i s_j) (.one R)).imp
        ((Formula.eqRing (.one R) (.zero R)).or
          (disjList R ((List.finRange d).map fun k ↦ .eqInd (pigeonNbrTerm G k s_n s_j) s_i))))
            := by
    refine tpcCtx_of_pureIndex_valid hΓ
      ⟨⟨hg, RingTerm.one_isLC R⟩, ⟨⟨RingTerm.one_isLC R, RingTerm.zero_isLC R⟩, hdisj_lc⟩⟩
      (by simp [Formula.imp_eq_not_or, Formula.isPureIndex_eqRing, Formula.isPureIndex_not,
        Formula.isPureIndex_or, graphEdgeTerm_eq_app, RingTerm.one_eq_const,
        RingTerm.zero_eq_const, RingTerm.const_eq_app, RingTerm.isPureIndex_app, hpure])
      (by simp [Formula.imp_eq_not_or, Formula.freeRingVars_eqRing, Formula.freeRingVars_not,
        Formula.freeRingVars_or, graphEdgeTerm_eq_app, RingTerm.one_eq_const,
        RingTerm.zero_eq_const, RingTerm.const_eq_app, RingTerm.freeRingVars_app, hfr])
      fun A α ↦ ?_
    change ¬ SatisfiesStd A α (.eqRing (graphEdgeTerm R G s_n s_i s_j) (.one R)) ∨
      (SatisfiesStd A α (.eqRing (.one R) (.zero R)) ∨
        SatisfiesStd A α (disjList R ((List.finRange d).map fun k ↦
          .eqInd (pigeonNbrTerm G k s_n s_j) s_i)))
    let vn := evalIndTermAt α.ind [] s_n
    let vi := evalIndTermAt α.ind [] s_i
    let vj := evalIndTermAt α.ind [] s_j
    by_cases hadj : G.adj vn vi vj = true
    · right; right
      obtain ⟨k₀, hk₀⟩ := G.mem_pigeonNbr_of_adj vn vi vj hadj
      have hsat : ∀ l : List (Fin d), k₀ ∈ l →
          SatisfiesStd A α (disjList R (l.map fun k ↦ .eqInd (pigeonNbrTerm G k s_n s_j) s_i)) := by
        intro l hl; induction l with
        | nil => simp at hl
        | cons k l ihl =>
          rcases List.mem_cons.mp hl with rfl | hl'
          · left
            change evalIndTermAt α.ind [] (pigeonNbrTerm G k₀ s_n s_j) = evalIndTermAt α.ind [] s_i
            simp [pigeonNbrTerm_eq_binApp, IndTerm.binApp_eq_app, evalIndTermAt_app,
              one_ne_zero, vn, vi, vj, hk₀]
          · exact Or.inr (ihl hl')
      exact hsat (List.finRange d) (List.mem_finRange k₀)
    · by_cases h10 : (1 : R) = 0
      · right; left
        simpa [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
          satisfiesAlgAt_eqRing, satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and,
          satisfiesAlgAt_forallInd, satisfiesAlgAt_existsInd, satisfiesAlgAt_forallRing,
          satisfiesAlgAt_existsRing, evalAlgRingAt_fvar, evalAlgRingAt_bvar,
          evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add, evalAlgRingAt_neg,
          evalAlgRingAt_mul, evalAlgRingAt_bigSum, RingTerm.one_eq_const, RingTerm.zero_eq_const,
          RingTerm.const_eq_app] using h10
      · left
        change evalAlgRingAt A α [] [] (graphEdgeTerm R G s_n s_i s_j) ≠
          evalAlgRingAt A α [] [] (.one R)
        rw [evalAlgRingAt_graphEdgeTerm, ite_eq_right hadj]
        simpa [RingTerm.one_eq_const, RingTerm.const_eq_app, evalAlgRingAt_fvar,
          evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add,
          evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum] using Ne.symm h10
  have hor := CtxNoRingQ.mp hAx himp hedge
  have h10_lc : (Formula.eqRing (.one R) (.zero R)).IsLC :=
    ⟨RingTerm.one_isLC R, RingTerm.zero_isLC R⟩
  have hΓ1 := List.forall_mem_cons.mpr ⟨h10_lc, hΓ⟩
  exact CtxNoRingQ.or_elim hAx hor
    (CtxNoRingQ.exfalso hAx (CtxNoRingQ.hyp hΓ1 List.mem_cons_self)
      (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΓ1 hne10) hdisj_lc)
    (CtxNoRingQ.hyp (List.forall_mem_cons.mpr ⟨hdisj_lc, hΓ⟩) List.mem_cons_self)

theorem graphEdge_bounds_ctx {d : ℕ} {Γ : List (Formula R)}
    (G : BoundedBipartiteGraphFamily d) {s_n s_i s_j : IndTerm}
    (hn : s_n.IsLC) (hi : s_i.IsLC) (hj : s_j.IsLC)
    (hne10 : TPCCtx R Γ ((Formula.eqRing (.one R) (.zero R)).not))
    (hedge : TPCCtx R Γ (.eqRing (graphEdgeTerm R G s_n s_i s_j) (.one R))) :
    TPCCtx R Γ ((Formula.ltInd s_i (mIndTerm G s_n)).and (.ltInd s_j s_n)) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hΓ := hedge.1
  have hg := graphEdgeTerm_isLCAt (R := R) G hn hi hj
  have hbd_lc : ((Formula.ltInd (R := R) s_i (mIndTerm G s_n)).and (.ltInd s_j s_n)).IsLC :=
    ⟨Formula.ltInd_isLC (R := R) hi (mIndTerm_isLCAt G hn), Formula.ltInd_isLC (R := R) hj hn⟩
  have himp : TPCCtx R Γ
      ((Formula.eqRing (graphEdgeTerm R G s_n s_i s_j) (.one R)).imp
        ((Formula.eqRing (.one R) (.zero R)).or
          ((Formula.ltInd s_i (mIndTerm G s_n)).and (.ltInd s_j s_n)))) := by
    refine tpcCtx_of_pureIndex_valid hΓ
      ⟨⟨hg, RingTerm.one_isLC R⟩, ⟨⟨RingTerm.one_isLC R, RingTerm.zero_isLC R⟩, hbd_lc⟩⟩
      rfl rfl fun A α ↦ ?_
    change ¬ SatisfiesStd A α (.eqRing (graphEdgeTerm R G s_n s_i s_j) (.one R)) ∨
      (SatisfiesStd A α (.eqRing (.one R) (.zero R)) ∨
        (SatisfiesStd A α (.ltInd s_i (mIndTerm G s_n)) ∧ SatisfiesStd A α (.ltInd s_j s_n)))
    let vn := evalIndTermAt α.ind [] s_n
    let vi := evalIndTermAt α.ind [] s_i
    let vj := evalIndTermAt α.ind [] s_j
    by_cases hadj : G.adj vn vi vj = true
    · right; right
      obtain ⟨him, hjn⟩ := G.adj_bounds vn vi vj hadj
      refine ⟨?_, ?_⟩
      · change evalIndTermAt α.ind [] (IndTerm.ltChar s_i (mIndTerm G s_n)) = 1
        simp [IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app, mIndTerm_eq_app,
          evalIndTermAt_app, one_ne_zero, vn, vi, him]
      · change evalIndTermAt α.ind [] (IndTerm.ltChar s_j s_n) = 1
        simp [IndTerm.ltChar_eq_binApp, IndTerm.binApp_eq_app, evalIndTermAt_app, one_ne_zero,
          vn, vj, hjn]
    · by_cases h10 : (1 : R) = 0
      · right; left
        simpa [satisfiesStd_eq_satisfiesAlg, satisfiesAlg_eq_at_nil, satisfiesAlgAt_eqInd,
          satisfiesAlgAt_eqRing, satisfiesAlgAt_not, satisfiesAlgAt_or, satisfiesAlgAt_and,
          satisfiesAlgAt_forallInd, satisfiesAlgAt_existsInd, satisfiesAlgAt_forallRing,
          satisfiesAlgAt_existsRing, evalAlgRingAt_fvar, evalAlgRingAt_bvar,
          evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add, evalAlgRingAt_neg,
          evalAlgRingAt_mul, evalAlgRingAt_bigSum, RingTerm.one_eq_const, RingTerm.zero_eq_const,
          RingTerm.const_eq_app] using h10
      · left
        change evalAlgRingAt A α [] [] (graphEdgeTerm R G s_n s_i s_j) ≠
          evalAlgRingAt A α [] [] (.one R)
        rw [evalAlgRingAt_graphEdgeTerm, ite_eq_right hadj]
        simpa [RingTerm.one_eq_const, RingTerm.const_eq_app, evalAlgRingAt_fvar,
          evalAlgRingAt_bvar, evalAlgRingAt_oracle, evalAlgRingAt_app, evalAlgRingAt_add,
          evalAlgRingAt_neg, evalAlgRingAt_mul, evalAlgRingAt_bigSum] using Ne.symm h10
  have hor := CtxNoRingQ.mp hAx himp hedge
  have h10_lc : (Formula.eqRing (.one R) (.zero R)).IsLC :=
    ⟨RingTerm.one_isLC R, RingTerm.zero_isLC R⟩
  have hΓ1 := List.forall_mem_cons.mpr ⟨h10_lc, hΓ⟩
  exact CtxNoRingQ.or_elim hAx hor
    (CtxNoRingQ.exfalso hAx (CtxNoRingQ.hyp hΓ1 List.mem_cons_self)
      (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΓ1 hne10) hbd_lc)
    (CtxNoRingQ.hyp (List.forall_mem_cons.mpr ⟨hbd_lc, hΓ⟩) List.mem_cons_self)

private theorem tpc_congr_oracle_pair_right {Γ : List (Formula R)} {s_i s₁ s₂ : IndTerm}
    (hi : s_i.IsLC) (heq : TPCCtx R Γ (.eqInd s₁ s₂)) :
    TPCCtx R Γ (.eqRing (.oracle (pairIndTerm s_i s₁)) (.oracle (pairIndTerm s_i s₂))) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have h1 : s₁.IsLC := heq.2.1.1; have h2 : s₂.IsLC := heq.2.1.2
  have hsub : ∀ l : List (Fin 2),
      TPCCtx R Γ (l.foldr (fun r acc ↦
        (Formula.eqInd (if r.val = 0 then s_i else s₁)
          (if r.val = 0 then s_i else s₂)).and acc) (.verum R)) := by
    intro l; induction l with
    | nil => exact CtxNoRingQ.ofFOL hAx heq.1 (.eqInd_refl IndTerm.zero_isLC)
    | cons r l ihl =>
      refine CtxNoRingQ.and_intro hAx ?_ ihl
      by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceIte]; exact CtxNoRingQ.ofFOL hAx heq.1 (.eqInd_refl hi)
      · simp only [hr0, ↓reduceIte]; exact heq
  have hp := CtxNoRingQ.mp hAx
    (CtxNoRingQ.ofFOL hAx heq.1
      (.congr_indApp 2 (fun v ↦ Nat.pair (v 0) (v 1)) (IndTerm.binApp_isLCAt Nat.pair hi h1)
        (IndTerm.binApp_isLCAt Nat.pair hi h2)))
    (hsub (List.finRange 2))
  exact CtxNoRingQ.mp hAx
    (CtxNoRingQ.ofFOL hAx heq.1
      (.congr_oracle (IndTerm.binApp_isLCAt Nat.pair hi h1)
        (IndTerm.binApp_isLCAt Nat.pair hi h2))) hp

theorem tpc_congr_oracle_pair_left {Γ : List (Formula R)} {s₁ s₂ s_j : IndTerm}
    (hj : s_j.IsLC) (heq : TPCCtx R Γ (.eqInd s₁ s₂)) :
    TPCCtx R Γ (.eqRing (.oracle (pairIndTerm s₁ s_j)) (.oracle (pairIndTerm s₂ s_j))) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have h1 : s₁.IsLC := heq.2.1.1; have h2 : s₂.IsLC := heq.2.1.2
  have hsub : ∀ l : List (Fin 2),
      TPCCtx R Γ (l.foldr (fun r acc ↦
        (Formula.eqInd (if r.val = 0 then s₁ else s_j)
          (if r.val = 0 then s₂ else s_j)).and acc) (.verum R)) := by
    intro l; induction l with
    | nil => exact CtxNoRingQ.ofFOL hAx heq.1 (.eqInd_refl IndTerm.zero_isLC)
    | cons r l ihl =>
      refine CtxNoRingQ.and_intro hAx ?_ ihl
      by_cases hr0 : r.val = 0
      · simp only [hr0, ↓reduceIte]; exact heq
      · simp only [hr0, ↓reduceIte]; exact CtxNoRingQ.ofFOL hAx heq.1 (.eqInd_refl hj)
  have hp := CtxNoRingQ.mp hAx
    (CtxNoRingQ.ofFOL hAx heq.1
      (.congr_indApp 2 (fun v ↦ Nat.pair (v 0) (v 1)) (IndTerm.binApp_isLCAt Nat.pair h1 hj)
        (IndTerm.binApp_isLCAt Nat.pair h2 hj)))
    (hsub (List.finRange 2))
  exact CtxNoRingQ.mp hAx
    (CtxNoRingQ.ofFOL hAx heq.1
      (.congr_oracle (IndTerm.binApp_isLCAt Nat.pair h1 hj)
        (IndTerm.binApp_isLCAt Nat.pair h2 hj))) hp

private theorem open_graphItem1 {d : ℕ} {Γ : List (Formula R)}
    (G : BoundedBipartiteGraphFamily d) {s_n s_i : IndTerm} (hn : s_n.IsLC) (hi : s_i.IsLC)
    (hg1 : TPCCtx R Γ (bPHPGraphItem1 R G s_n))
    (hlt : TPCCtx R Γ (.ltInd s_i (mIndTerm G s_n))) :
    TPCCtx R Γ (disjList R ((List.finRange d).map fun k ↦
      (Formula.eqRing (graphEdgeTerm R G s_n s_i (holeNbrTerm G k s_n s_i)) (.one R)).and
      (.eqRing (.oracle (pairIndTerm s_i (holeNbrTerm G k s_n s_i))) (.one R)))) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hel0 := CtxNoRingQ.forallInd_elim hAx 0 hi (bPHPGraph_isLC (R := R) G hn).1.1.1 hg1
  have hel : TPCCtx R Γ
      ((Formula.ltInd s_i (mIndTerm G s_n)).imp
        (disjList R ((List.finRange d).map fun k ↦
          (Formula.eqRing (graphEdgeTerm R G s_n s_i (holeNbrTerm G k s_n s_i)) (.one R)).and
          (.eqRing (.oracle (pairIndTerm s_i (holeNbrTerm G k s_n s_i))) (.one R))))) :=
    hel0.cast_concl (by
      change ((Formula.ltInd (.bvar 0) (mIndTerm G s_n)).openInd 0 s_i).imp
        ((disjList R _).openInd 0 s_i) = _
      rw [openInd_ltInd_bvar0 (mIndTerm_isLCAt G hn), openInd_disjList, List.map_map]
      congr 1; congr 1; congr 1; funext k
      change Formula.and
        (Formula.eqRing ((graphEdgeTerm R G s_n (.bvar 0)
          (holeNbrTerm G k s_n (.bvar 0))).openInd 0 s_i) ((RingTerm.one R).openInd 0 s_i))
        (Formula.eqRing (.oracle ((pairIndTerm (.bvar 0)
          (holeNbrTerm G k s_n (.bvar 0))).openInd 0 s_i)) ((RingTerm.one R).openInd 0 s_i)) = _
      rw [openInd_graphEdge_left G hn, openInd_pair_left, openInd_holeNbrTerm G k hn,
        RingTerm.openInd_of_isLCAt (RingTerm.one_isLC R) le_rfl s_i])
  exact CtxNoRingQ.mp hAx hel hlt

private theorem open_graphItem2 {d : ℕ} {Γ : List (Formula R)}
    (G : BoundedBipartiteGraphFamily d) {s_n s_i : IndTerm} (hn : s_n.IsLC) (hi : s_i.IsLC)
    (hg2 : TPCCtx R Γ (bPHPGraphItem2 R G s_n))
    (hlt : TPCCtx R Γ (.ltInd s_i (mIndTerm G s_n))) (k k' : Fin d) :
    TPCCtx R Γ
      (((Formula.eqInd (holeNbrTerm G k s_n s_i) (holeNbrTerm G k' s_n s_i)).or
        (.eqRing (.oracle (pairIndTerm s_i (holeNbrTerm G k s_n s_i))) (.zero R))).or
        (.eqRing (.oracle (pairIndTerm s_i (holeNbrTerm G k' s_n s_i))) (.zero R))) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hel0 := CtxNoRingQ.forallInd_elim hAx 0 hi (bPHPGraph_isLC (R := R) G hn).1.1.2 hg2
  have hel : TPCCtx R Γ
      ((Formula.ltInd s_i (mIndTerm G s_n)).imp
        (conjList R ((List.finRange d).flatMap fun r ↦ (List.finRange d).map fun r' ↦
          ((Formula.eqInd (holeNbrTerm G r s_n s_i) (holeNbrTerm G r' s_n s_i)).or
            (.eqRing (.oracle (pairIndTerm s_i (holeNbrTerm G r s_n s_i))) (.zero R))).or
            (.eqRing (.oracle (pairIndTerm s_i (holeNbrTerm G r' s_n s_i))) (.zero R))))) :=
    hel0.cast_concl (by
      change ((Formula.ltInd (.bvar 0) (mIndTerm G s_n)).openInd 0 s_i).imp
        ((conjList R _).openInd 0 s_i) = _
      rw [openInd_ltInd_bvar0 (mIndTerm_isLCAt G hn), openInd_conjList, List.map_flatMap]
      congr 1; congr 1; congr 1; funext r; rw [List.map_map]; congr 1; funext r'
      change Formula.or (Formula.or
        (Formula.eqInd ((holeNbrTerm G r s_n (.bvar 0)).openInd 0 s_i)
          ((holeNbrTerm G r' s_n (.bvar 0)).openInd 0 s_i))
        (Formula.eqRing (.oracle ((pairIndTerm (.bvar 0)
          (holeNbrTerm G r s_n (.bvar 0))).openInd 0 s_i)) ((RingTerm.zero R).openInd 0 s_i)))
        (Formula.eqRing (.oracle ((pairIndTerm (.bvar 0)
          (holeNbrTerm G r' s_n (.bvar 0))).openInd 0 s_i)) ((RingTerm.zero R).openInd 0 s_i)) = _
      rw [openInd_holeNbrTerm G r hn, openInd_holeNbrTerm G r' hn, openInd_pair_left,
        openInd_holeNbrTerm G r hn, openInd_pair_left, openInd_holeNbrTerm G r' hn,
        RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) le_rfl s_i])
  exact CtxNoRingQ.conjList_elim hAx
    (List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
      List.mem_map.mpr ⟨k', List.mem_finRange k', rfl⟩⟩)
    (CtxNoRingQ.mp hAx hel hlt)

theorem open_graphItem3 {d : ℕ} {Γ : List (Formula R)}
    (G : BoundedBipartiteGraphFamily d) {s_n s_j : IndTerm} (hn : s_n.IsLC) (hj : s_j.IsLC)
    (hg3 : TPCCtx R Γ (bPHPGraphItem3 R G s_n))
    (hlt : TPCCtx R Γ (.ltInd s_j s_n)) :
    TPCCtx R Γ (disjList R ((List.finRange d).map fun k ↦
      (Formula.eqRing (graphEdgeTerm R G s_n (pigeonNbrTerm G k s_n s_j) s_j) (.one R)).and
      (.eqRing (.oracle (pairIndTerm (pigeonNbrTerm G k s_n s_j) s_j)) (.one R)))) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hel0 := CtxNoRingQ.forallInd_elim hAx 0 hj (bPHPGraph_isLC (R := R) G hn).1.2 hg3
  have hel : TPCCtx R Γ
      ((Formula.ltInd s_j s_n).imp
        (disjList R ((List.finRange d).map fun k ↦
          (Formula.eqRing (graphEdgeTerm R G s_n (pigeonNbrTerm G k s_n s_j) s_j) (.one R)).and
          (.eqRing (.oracle (pairIndTerm (pigeonNbrTerm G k s_n s_j) s_j)) (.one R))))) :=
    hel0.cast_concl (by
      change ((Formula.ltInd (.bvar 0) s_n).openInd 0 s_j).imp
        ((disjList R _).openInd 0 s_j) = _
      rw [openInd_ltInd_bvar0 hn, openInd_disjList, List.map_map]
      congr 1; congr 1; congr 1; funext k
      change Formula.and
        (Formula.eqRing ((graphEdgeTerm R G s_n
          (pigeonNbrTerm G k s_n (.bvar 0)) (.bvar 0)).openInd 0 s_j)
          ((RingTerm.one R).openInd 0 s_j))
        (Formula.eqRing (.oracle ((pairIndTerm
          (pigeonNbrTerm G k s_n (.bvar 0)) (.bvar 0)).openInd 0 s_j))
          ((RingTerm.one R).openInd 0 s_j)) = _
      rw [openInd_graphEdge_right G hn, openInd_pair_right, openInd_pigeonNbrTerm G k hn,
        RingTerm.openInd_of_isLCAt (RingTerm.one_isLC R) le_rfl s_j])
  exact CtxNoRingQ.mp hAx hel hlt

theorem open_graphItem4 {d : ℕ} {Γ : List (Formula R)}
    (G : BoundedBipartiteGraphFamily d) {s_n s_j : IndTerm} (hn : s_n.IsLC) (hj : s_j.IsLC)
    (hg4 : TPCCtx R Γ (bPHPGraphItem4 R G s_n))
    (hlt : TPCCtx R Γ (.ltInd s_j s_n)) (k k' : Fin d) :
    TPCCtx R Γ
      (((Formula.eqInd (pigeonNbrTerm G k s_n s_j) (pigeonNbrTerm G k' s_n s_j)).or
        (.eqRing (.oracle (pairIndTerm (pigeonNbrTerm G k s_n s_j) s_j)) (.zero R))).or
        (.eqRing (.oracle (pairIndTerm (pigeonNbrTerm G k' s_n s_j) s_j)) (.zero R))) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hel0 := CtxNoRingQ.forallInd_elim hAx 0 hj (bPHPGraph_isLC (R := R) G hn).2 hg4
  have hel : TPCCtx R Γ
      ((Formula.ltInd s_j s_n).imp
        (conjList R ((List.finRange d).flatMap fun r ↦ (List.finRange d).map fun r' ↦
          ((Formula.eqInd (pigeonNbrTerm G r s_n s_j) (pigeonNbrTerm G r' s_n s_j)).or
            (.eqRing (.oracle (pairIndTerm (pigeonNbrTerm G r s_n s_j) s_j)) (.zero R))).or
            (.eqRing (.oracle (pairIndTerm (pigeonNbrTerm G r' s_n s_j) s_j)) (.zero R))))) :=
    hel0.cast_concl (by
      change ((Formula.ltInd (.bvar 0) s_n).openInd 0 s_j).imp
        ((conjList R _).openInd 0 s_j) = _
      rw [openInd_ltInd_bvar0 hn, openInd_conjList, List.map_flatMap]
      congr 1; congr 1; congr 1; funext r; rw [List.map_map]; congr 1; funext r'
      change Formula.or (Formula.or
        (Formula.eqInd ((pigeonNbrTerm G r s_n (.bvar 0)).openInd 0 s_j)
          ((pigeonNbrTerm G r' s_n (.bvar 0)).openInd 0 s_j))
        (Formula.eqRing (.oracle ((pairIndTerm
          (pigeonNbrTerm G r s_n (.bvar 0)) (.bvar 0)).openInd 0 s_j))
          ((RingTerm.zero R).openInd 0 s_j)))
        (Formula.eqRing (.oracle ((pairIndTerm
          (pigeonNbrTerm G r' s_n (.bvar 0)) (.bvar 0)).openInd 0 s_j))
          ((RingTerm.zero R).openInd 0 s_j)) = _
      rw [openInd_pigeonNbrTerm G r hn, openInd_pigeonNbrTerm G r' hn, openInd_pair_right,
        openInd_pigeonNbrTerm G r hn, openInd_pair_right, openInd_pigeonNbrTerm G r' hn,
        RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) le_rfl s_j])
  exact CtxNoRingQ.conjList_elim hAx
    (List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
      List.mem_map.mpr ⟨k', List.mem_finRange k', rfl⟩⟩)
    (CtxNoRingQ.mp hAx hel hlt)

omit [CommRing R] in
/-- Canonical fresh base index variable strictly above all free index variables of `s_n` and `Γ`. -/
@[expose] def freshCtxBaseVar (Γ : List (Formula R)) (s_n : IndTerm) : ℕ :=
  freshVarOfFinset (s_n.freeIndVars ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)

omit [CommRing R] in
/-- Freshness of `freshCtxBaseVar Γ s_n + c` with respect to both `Γ` and `s_n`. -/
theorem freshOffset_notMem {Γ : List (Formula R)} (s_n : IndTerm) (c : ℕ) :
    (∀ χ ∈ Γ, (freshCtxBaseVar Γ s_n + c) ∉ χ.freeIndVars) ∧
      (freshCtxBaseVar Γ s_n + c) ∉ s_n.freeIndVars := by
  let v0 := freshVarOfFinset (s_n.freeIndVars ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
  have hv_lt : ∀ w ∈ s_n.freeIndVars ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅,
      w < v0 + c := by
    intro w hw; have := Finset.le_sup (f :=
      (· + 1)) hw; dsimp only [v0, freshVarOfFinset_eq_sup]; omega
  exact ⟨fun χ hχ hm' ↦ Nat.lt_irrefl _
      (hv_lt _ (Finset.mem_union_right _ (mem_iff_foldr_freeIndVars.mpr ⟨χ, hχ, hm'⟩))),
    fun hm' ↦ Nat.lt_irrefl _ (hv_lt _ (Finset.mem_union_left _ hm'))⟩

/-- Derive `bPHPItem1` for `graphTheta` from `bPHPGraphItem1` and `bPHPGraphItem2`. -/
theorem bPHPItem1_of_graphItems12 {d : ℕ} {Γ : List (Formula R)}
    (G : BoundedBipartiteGraphFamily d) {s_n : IndTerm} (hn : s_n.IsLC)
    (hne10 : TPCCtx R Γ ((Formula.eqRing (.one R) (.zero R)).not))
    (hg1 : TPCCtx R Γ (bPHPGraphItem1 R G s_n))
    (hg2 : TPCCtx R Γ (bPHPGraphItem2 R G s_n)) :
    TPCCtx R Γ (bPHPItem1 (graphTheta R G s_n) (mIndTerm G s_n) s_n) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hΓ := hg1.1
  let θ := graphTheta R G s_n
  let m := mIndTerm G s_n
  have hθ : θ.IsLCAt 2 0 := graphTheta_isLCAt G hn
  have hm : m.IsLC := mIndTerm_isLCAt G hn
  let v0 := freshCtxBaseVar Γ s_n
  have hv_Γ := fun c ↦ (freshOffset_notMem (Γ := Γ) s_n c).1
  have hv_n := fun c ↦ (freshOffset_notMem (Γ := Γ) s_n c).2
  let vi := v0; let vj := v0 + 1
  let Δ := (Formula.ltInd (.fvar vj) s_n) :: (Formula.ltInd (.fvar vi) m) :: Γ
  have hΔ : ∀ ψ ∈ Δ, ψ.IsLC :=
    List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar vj) trivial hn,
      List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar vi) trivial hm, hΓ⟩⟩
  have hθ_ij := θ.inst2_isLC hθ (s_i := .fvar vi) (s_j := .fvar vj) trivial trivial
  have hgoal_lc : ((Formula.eqRing (θ.inst2 (.fvar vi) (.fvar vj)) (.zero R)).or
      (.eqRing (θ.inst2 (.fvar vi) (.fvar vj)) (.one R))).IsLC :=
    ⟨⟨hθ_ij, RingTerm.zero_isLC R⟩, ⟨hθ_ij, RingTerm.one_isLC R⟩⟩
  have hcore : TPCCtx R Δ ((Formula.eqRing (θ.inst2 (.fvar vi) (.fvar vj)) (.zero R)).or
      (.eqRing (θ.inst2 (.fvar vi) (.fvar vj)) (.one R))) := by
    have he01 := graphEdge_zero_or_one hΔ G hn (s_i := .fvar vi) (s_j := .fvar vj) trivial trivial
    refine CtxNoRingQ.or_elim hAx he01 ?_ ?_
    · let g0F : Formula R := .eqRing (graphEdgeTerm R G s_n (.fvar vi) (.fvar vj)) (.zero R)
      have hΔ0 := List.forall_mem_cons.mpr ⟨he01.2.1.1, hΔ⟩
      have hθ0 : TPCCtx R (g0F :: Δ) (.eqRing (θ.inst2 (.fvar vi) (.fvar vj)) (.zero R)) := by
        rw [graphTheta_inst2 G hn (s_i := .fvar vi) trivial]
        exact tpc_eqRing_trans
          (tpc_congr_mul (tpc_eqRing_refl hΔ0 (IndTerm.binApp_isLCAt _ trivial trivial))
            (CtxNoRingQ.hyp hΔ0 List.mem_cons_self))
          (tpc_mul_zero hΔ0 (IndTerm.binApp_isLCAt _ trivial trivial))
      exact CtxNoRingQ.or_inl hAx hθ0 ⟨hθ_ij, RingTerm.one_isLC R⟩
    · let g1F : Formula R := .eqRing (graphEdgeTerm R G s_n (.fvar vi) (.fvar vj)) (.one R)
      have hΔ1 := List.forall_mem_cons.mpr ⟨he01.2.1.2, hΔ⟩
      have hg_one : TPCCtx R (g1F :: Δ) g1F := CtxNoRingQ.hyp hΔ1 List.mem_cons_self
      have hlt_i1 : TPCCtx R (g1F :: Δ) (.ltInd (.fvar vi) m) :=
        CtxNoRingQ.hyp hΔ1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have hnbr_j := graphEdge_holeNbr_disj G hn (by trivial) (by trivial)
        (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ))) hΔ1 hne10) hg_one
      refine CtxNoRingQ.disjList_elim hAx hgoal_lc hnbr_j fun φ₁ hφ₁ ↦ ?_
      obtain ⟨k', _, rfl⟩ := List.mem_map.mp hφ₁
      let eqF : Formula R := .eqInd (holeNbrTerm G k' s_n (.fvar vi)) (.fvar vj)
      have hΔk' := List.forall_mem_cons.mpr
        ⟨(show eqF.IsLC from ⟨IndTerm.binApp_isLCAt _ hn (by trivial), trivial⟩), hΔ1⟩
      have heq_k' : TPCCtx R (eqF :: g1F :: Δ) eqF := CtxNoRingQ.hyp hΔk' List.mem_cons_self
      have hg1_vi := open_graphItem1 G hn (s_i := .fvar vi) trivial
        (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ)))) hΔk' hg1)
        (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΔk' hlt_i1)
      refine CtxNoRingQ.disjList_elim hAx hgoal_lc hg1_vi fun φ₂ hφ₂ ↦ ?_
      obtain ⟨k₀, _, rfl⟩ := List.mem_map.mp hφ₂
      let kF : Formula R :=
        (Formula.eqRing (graphEdgeTerm R G s_n (.fvar vi) (holeNbrTerm G k₀ s_n (.fvar vi)))
          (.one R)).and
        (.eqRing (.oracle (pairIndTerm (.fvar vi) (holeNbrTerm G k₀ s_n (.fvar vi)))) (.one R))
      have hkF_lc : kF.IsLC :=
        ⟨⟨graphEdgeTerm_isLCAt G hn trivial (IndTerm.binApp_isLCAt _ hn (by trivial)),
            RingTerm.one_isLC R⟩,
          ⟨IndTerm.binApp_isLCAt _ trivial (IndTerm.binApp_isLCAt _ hn (by trivial)),
            RingTerm.one_isLC R⟩⟩
      let Δall := kF :: eqF :: g1F :: Δ
      have hΔall := List.forall_mem_cons.mpr ⟨hkF_lc, hΔk'⟩
      have hk_x := CtxNoRingQ.and_right hAx (CtxNoRingQ.hyp (Ax := TPCAxiomNoRingQ R)
        hΔall List.mem_cons_self)
      have hg2_pair := open_graphItem2 G hn (s_i := .fvar vi) trivial
        (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ)))))
          hΔall hg2)
        (CtxNoRingQ.weaken hAx
          (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ)) hΔall hlt_i1) k₀ k'
      refine CtxNoRingQ.or_elim hAx hg2_pair ?_ ?_
      · let b12 := hg2_pair.2.1.1
        let f12 := ((Formula.eqInd (holeNbrTerm G k₀ s_n (.fvar vi))
          (holeNbrTerm G k' s_n (.fvar vi))).or
          (.eqRing (.oracle (pairIndTerm (.fvar vi) (holeNbrTerm G k₀ s_n (.fvar vi)))) (.zero R)))
        have hΔ12 := List.forall_mem_cons.mpr ⟨b12, hΔall⟩
        refine CtxNoRingQ.or_elim hAx (CtxNoRingQ.hyp hΔ12 List.mem_cons_self) ?_ ?_
        · let eq0' : Formula R :=
            .eqInd (holeNbrTerm G k₀ s_n (.fvar vi)) (holeNbrTerm G k' s_n (.fvar vi))
          have hΔa := List.forall_mem_cons.mpr ⟨b12.1, hΔ12⟩
          have h_0_j : TPCCtx R (eq0' :: f12 :: Δall)
              (.eqInd (holeNbrTerm G k₀ s_n (.fvar vi)) (.fvar vj)) :=
            CtxNoRingQ.mp hAx
              (CtxNoRingQ.ofFOL hAx hΔa
                (.eqInd_trans (IndTerm.binApp_isLCAt _ hn (by trivial))
                  (IndTerm.binApp_isLCAt _ hn (by trivial)) (by trivial)))
              (CtxNoRingQ.and_intro hAx (CtxNoRingQ.hyp hΔa List.mem_cons_self)
                (CtxNoRingQ.weaken hAx
                  (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ hχ))) hΔa heq_k'))
          have hxj1 := tpc_eqRing_trans
            (tpc_eqRing_symm (tpc_congr_oracle_pair_right (s_i := .fvar vi) trivial h_0_j))
            (CtxNoRingQ.weaken hAx
              (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ)) hΔa hk_x)
          have hθ1 : TPCCtx R (eq0' :: f12 :: Δall)
                (.eqRing (θ.inst2 (.fvar vi) (.fvar vj)) (.one R)) := by
            rw [graphTheta_inst2 G hn (s_i := .fvar vi) trivial]
            exact tpc_eqRing_trans
              (tpc_congr_mul hxj1 (CtxNoRingQ.weaken hAx
                (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ)))) hΔa hg_one))
              (tpc_one_mul hΔa (RingTerm.one_isLC R))
          exact CtxNoRingQ.or_inr hAx ⟨hθ_ij, RingTerm.zero_isLC R⟩ hθ1
        · let x0F : Formula R :=
            .eqRing (.oracle (pairIndTerm (.fvar vi) (holeNbrTerm G k₀ s_n (.fvar vi)))) (.zero R)
          have hΔb := List.forall_mem_cons.mpr ⟨b12.2, hΔ12⟩
          have h10 := tpc_eqRing_trans
            (tpc_eqRing_symm (CtxNoRingQ.weaken hAx
              (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ)) hΔb hk_x))
            (CtxNoRingQ.hyp hΔb List.mem_cons_self)
          exact CtxNoRingQ.or_inl hAx
            (tpc_eq_of_one_eq_zero hθ_ij (RingTerm.zero_isLC R) h10) ⟨hθ_ij, RingTerm.one_isLC R⟩
      · let xk'F : Formula R :=
          .eqRing (.oracle (pairIndTerm (.fvar vi) (holeNbrTerm G k' s_n (.fvar vi)))) (.zero R)
        have hΔc := List.forall_mem_cons.mpr ⟨hg2_pair.2.1.2, hΔall⟩
        have hxj0 := tpc_eqRing_trans
          (tpc_eqRing_symm (tpc_congr_oracle_pair_right (s_i := .fvar vi) trivial
            (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ))
              hΔc heq_k')))
          (CtxNoRingQ.hyp hΔc List.mem_cons_self)
        have hθ0 : TPCCtx R (xk'F :: Δall)
            (.eqRing (θ.inst2 (.fvar vi) (.fvar vj)) (.zero R)) := by
          rw [graphTheta_inst2 G hn (s_i := .fvar vi) trivial]
          exact tpc_eqRing_trans
            (tpc_congr_mul hxj0
              (tpc_eqRing_refl hΔc (graphEdgeTerm_isLCAt G hn (by trivial) (by trivial))))
            (tpc_zero_mul hΔc (graphEdgeTerm_isLCAt G hn (by trivial) (by trivial)))
        exact CtxNoRingQ.or_inl hAx hθ0 ⟨hθ_ij, RingTerm.one_isLC R⟩
  -- Generalize `vj` and `vi`:
  let b1_vi : Formula R :=
    (Formula.ltInd (.bvar 0) s_n).imp
      ((Formula.eqRing (θ.openInd 1 (.fvar vi)) (.zero R)).or
        (.eqRing (θ.openInd 1 (.fvar vi)) (.one R)))
  have hb1_vi_lc : b1_vi.IsLCAt 1 0 :=
    ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one (IndTerm.isLCAt_of_isLC hn 1),
        IndTerm.const_isLCAt 1 1⟩,
      ⟨⟨RingTerm.openInd_succ_isLCAt (s := .fvar vi) trivial 0 hθ, RingTerm.const_isLCAt 0 1 0⟩,
        ⟨RingTerm.openInd_succ_isLCAt (s := .fvar vi) trivial 0 hθ, RingTerm.const_isLCAt 1 1 0⟩⟩⟩
  have hop_vj : b1_vi.openInd 0 (.fvar vj) =
      (Formula.ltInd (.fvar vj) s_n).imp
        ((Formula.eqRing (θ.inst2 (.fvar vi) (.fvar vj)) (.zero R)).or
          (.eqRing (θ.inst2 (.fvar vi) (.fvar vj)) (.one R))) := by
    change ((Formula.ltInd (.bvar 0) s_n).openInd 0 (.fvar vj)).imp _ = _
    rw [openInd_ltInd_at 0 hn]
    simp [IndTerm.openInd_bvar, Formula.openInd_eqRing, Formula.openInd_or,
      RingTerm.inst2_eq_openInd,
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) le_rfl (.fvar vj),
      RingTerm.openInd_of_isLCAt (RingTerm.one_isLC R) le_rfl (.fvar vj)]
  have hvj_ctx : ∀ χ ∈ (Formula.ltInd (R := R) (.fvar vi) m) :: Γ, vj ∉ χ.freeIndVars := by
    intro χ hχ hm'
    rcases List.mem_cons.mp hχ with rfl | hχ'
    · simp only [freeIndVars_ltInd, m, mIndTerm_eq_app, IndTerm.freeIndVars_fvar,
      IndTerm.freeIndVars_app, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hm'
      rcases hm' with h | ⟨_, h⟩; · omega
      · exact hv_n 1 h
    · exact hv_Γ 1 χ hχ' hm'
  have hvj_b1 : vj ∉ b1_vi.freeIndVars := by
    intro hm'
    simp only [b1_vi, Formula.imp_eq_not_or, freeIndVars_ltInd, IndTerm.freeIndVars_bvar,
      Formula.freeIndVars_eqRing, Formula.freeIndVars_not, Formula.freeIndVars_or,
      freeIndVars_ringZero, freeIndVars_ringOne, Finset.empty_union, Finset.union_empty,
      Finset.mem_union] at hm'
    rcases hm' with hn' | (hr | hr)
    · exact hv_n 1 hn'
    · rcases Finset.mem_union.mp (freeIndVars_openInd_subset _ _ 1 hr) with hθ' | hvi
      · exact hv_n 1 (graphTheta_freeIndVars_subset G s_n hθ')
      · simp [IndTerm.freeIndVars_fvar] at hvi; omega
    · rcases Finset.mem_union.mp (freeIndVars_openInd_subset _ _ 1 hr) with hθ' | hvi
      · exact hv_n 1 (graphTheta_freeIndVars_subset G s_n hθ')
      · simp [IndTerm.freeIndVars_fvar] at hvi; omega
  have hg_vj := CtxNoRingQ.imp_intro (CtxNoRingQ.forallInd_intro hAx 0 vj hb1_vi_lc
    hvj_ctx hvj_b1 (hop_vj ▸ CtxNoRingQ.imp_intro hcore))
  have hop_vi : (((Formula.ltInd (.bvar 0) m).imp
      (.forallInd 0 ((Formula.ltInd (.bvar 0) s_n).imp
        ((Formula.eqRing θ (.zero R)).or (.eqRing θ (.one R)))))).openInd 0 (.fvar vi)) =
      (Formula.ltInd (.fvar vi) m).imp (.forallInd 0 b1_vi) := by
    change ((Formula.ltInd (.bvar 0) m).openInd 0 (.fvar vi)).imp
      (Formula.forallInd 0 (((Formula.ltInd (.bvar 0) s_n).openInd 1 (.fvar vi)).imp _)) = _
    rw [openInd_ltInd_at 0 hm, openInd_ltInd_at 1 hn]
    simp [IndTerm.openInd_bvar, Formula.openInd_eqRing, Formula.openInd_or, b1_vi,
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) (Nat.zero_le 1) (.fvar vi),
      RingTerm.openInd_of_isLCAt (RingTerm.one_isLC R) (Nat.zero_le 1) (.fvar vi)]
  have hvi_b0 : vi ∉ (bPHPItem1 θ m s_n).freeIndVars := by
    intro hm'
    simp only [bPHPItem1_eq_forallInd, Formula.imp_eq_not_or, freeIndVars_ltInd, m,
      mIndTerm_eq_app, IndTerm.freeIndVars_bvar, IndTerm.freeIndVars_app,
      Formula.freeIndVars_eqRing, Formula.freeIndVars_not, Formula.freeIndVars_or,
      Formula.freeIndVars_forallInd, freeIndVars_ringZero, freeIndVars_ringOne,
      Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hm'
    rcases hm' with ⟨_, h⟩ | (h | (h | h))
    · exact hv_n 0 h
    · exact hv_n 0 h
    · exact hv_n 0 (graphTheta_freeIndVars_subset G s_n h)
    · exact hv_n 0 (graphTheta_freeIndVars_subset G s_n h)
  exact CtxNoRingQ.forallInd_intro hAx 0 vi (bPHPItem1_isLC hθ hm hn) (hv_Γ 0) hvi_b0
    (hop_vi ▸ hg_vj)

/-- Derive `bPHPItem2` for `graphTheta` from `bPHPGraphItem1`. -/
theorem bPHPItem2_of_graphItem1 {d : ℕ} {Γ : List (Formula R)}
    (G : BoundedBipartiteGraphFamily d) {s_n : IndTerm} (hn : s_n.IsLC)
    (hne10 : TPCCtx R Γ ((Formula.eqRing (.one R) (.zero R)).not))
    (hg1 : TPCCtx R Γ (bPHPGraphItem1 R G s_n)) :
    TPCCtx R Γ (bPHPItem2 (graphTheta R G s_n) (mIndTerm G s_n) s_n) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hΓ := hg1.1
  let θ := graphTheta R G s_n
  let m := mIndTerm G s_n
  have hθ : θ.IsLCAt 2 0 := graphTheta_isLCAt G hn
  have hm : m.IsLC := mIndTerm_isLCAt G hn
  let vi := freshVarOfFinset (s_n.freeIndVars ∪ Γ.foldr (fun χ acc ↦ χ.freeIndVars ∪ acc) ∅)
  obtain ⟨hvi_n, hvi_Γ⟩ := notMem_ctx_of_fresh (Γ := Γ) (extra := s_n.freeIndVars)
  let Δ := (Formula.ltInd (.fvar vi) m) :: Γ
  have hΔ : ∀ ψ ∈ Δ, ψ.IsLC :=
    List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar vi) trivial hm, hΓ⟩
  have hlt_i : TPCCtx R Δ (.ltInd (.fvar vi) m) := CtxNoRingQ.hyp hΔ List.mem_cons_self
  have hdisj := open_graphItem1 G hn (s_i := .fvar vi) trivial
    (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΔ hg1) hlt_i
  let ex_vi : Formula R :=
    (Formula.ltInd (.bvar 0) s_n).and (.eqRing (θ.openInd 1 (.fvar vi)) (.one R))
  have hex_vi_lc : ex_vi.IsLCAt 1 0 :=
    ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one (IndTerm.isLCAt_of_isLC hn 1),
        IndTerm.const_isLCAt 1 1⟩,
      ⟨RingTerm.openInd_succ_isLCAt (s := .fvar vi) trivial 0 hθ, RingTerm.const_isLCAt 1 1 0⟩⟩
  have hex_goal : TPCCtx R Δ (.existsInd 0 ex_vi) := by
    refine CtxNoRingQ.disjList_elim hAx hex_vi_lc hdisj fun φ hφ ↦ ?_
    obtain ⟨k₀, _, rfl⟩ := List.mem_map.mp hφ
    let hj_t := holeNbrTerm G k₀ s_n (.fvar vi)
    have hhj : hj_t.IsLC := IndTerm.binApp_isLCAt _ hn (by trivial)
    let kF : Formula R :=
      (Formula.eqRing (graphEdgeTerm R G s_n (.fvar vi) hj_t) (.one R)).and
      (.eqRing (.oracle (pairIndTerm (.fvar vi) hj_t)) (.one R))
    have hΔk : ∀ ψ ∈ kF :: Δ, ψ.IsLC :=
      List.forall_mem_cons.mpr
        ⟨⟨⟨graphEdgeTerm_isLCAt G hn (by trivial) hhj, RingTerm.one_isLC R⟩,
          ⟨IndTerm.binApp_isLCAt _ (by trivial) hhj, RingTerm.one_isLC R⟩⟩, hΔ⟩
    have hk_hyp : TPCCtx R (kF :: Δ) kF := CtxNoRingQ.hyp hΔk List.mem_cons_self
    have hk_e := CtxNoRingQ.and_left hAx hk_hyp
    have hk_x := CtxNoRingQ.and_right hAx hk_hyp
    have hlt_j := CtxNoRingQ.and_right hAx (graphEdge_bounds_ctx G hn (by trivial) hhj
      (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ))
        hΔk hne10) hk_e)
    have hθ1 : TPCCtx R (kF :: Δ) (.eqRing (θ.inst2 (.fvar vi) hj_t) (.one R)) := by
      rw [graphTheta_inst2 G hn (s_i := .fvar vi) trivial]
      exact tpc_eqRing_trans (tpc_congr_mul hk_x hk_e) (tpc_one_mul hΔk (RingTerm.one_isLC R))
    have hop_ex : ex_vi.openInd 0 hj_t =
        (Formula.ltInd hj_t s_n).and (.eqRing (θ.inst2 (.fvar vi) hj_t) (.one R)) := by
      change Formula.and ((Formula.ltInd (.bvar 0) s_n).openInd 0 hj_t) _ = _
      rw [openInd_ltInd_at 0 hn]
      simp [IndTerm.openInd_bvar, Formula.openInd_eqRing, RingTerm.inst2_eq_openInd,
        RingTerm.openInd_of_isLCAt (RingTerm.one_isLC R) le_rfl hj_t]
    exact CtxNoRingQ.existsInd_intro hAx 0 hhj hex_vi_lc
      (hop_ex.symm ▸ CtxNoRingQ.and_intro hAx hlt_j hθ1)
  have hop_vi : (((Formula.ltInd (.bvar 0) m).imp (.existsInd 0
      ((Formula.ltInd (.bvar 0) s_n).and (.eqRing θ (.one R))))).openInd 0 (.fvar vi)) =
      (Formula.ltInd (.fvar vi) m).imp (.existsInd 0 ex_vi) := by
    change ((Formula.ltInd (.bvar 0) m).openInd 0 (.fvar vi)).imp
      (Formula.existsInd 0 (((Formula.ltInd (.bvar 0) s_n).openInd 1 (.fvar vi)).and _)) = _
    rw [openInd_ltInd_at 0 hm, openInd_ltInd_at 1 hn]
    simp [IndTerm.openInd_bvar, Formula.openInd_eqRing, ex_vi,
      RingTerm.openInd_of_isLCAt (RingTerm.one_isLC R) (Nat.zero_le 1) (.fvar vi)]
  have hvi_b0 : vi ∉ (bPHPItem2 θ m s_n).freeIndVars := by
    intro hm'
    simp only [bPHPItem2_eq_forallInd, Formula.imp_eq_not_or, freeIndVars_ltInd, m,
      mIndTerm_eq_app, IndTerm.freeIndVars_bvar, IndTerm.freeIndVars_app,
      Formula.freeIndVars_eqRing, Formula.freeIndVars_not, Formula.freeIndVars_or,
      Formula.freeIndVars_and, Formula.freeIndVars_forallInd, Formula.freeIndVars_existsInd,
      freeIndVars_ringOne, Finset.empty_union, Finset.union_empty, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at hm'
    rcases hm' with ⟨_, h⟩ | (h | h) <;>
      first | exact hvi_n h | exact hvi_n (graphTheta_freeIndVars_subset G s_n h)
  exact CtxNoRingQ.forallInd_intro hAx 0 vi (bPHPItem2_isLC hθ hm hn) hvi_Γ hvi_b0
    (hop_vi ▸ CtxNoRingQ.imp_intro hex_goal)

/-- Derive `bPHPItem3` for `graphTheta` from `bPHPGraphItem2`. -/
theorem bPHPItem3_of_graphItem2 {d : ℕ} {Γ : List (Formula R)}
    (G : BoundedBipartiteGraphFamily d) {s_n : IndTerm} (hn : s_n.IsLC)
    (hne10 : TPCCtx R Γ ((Formula.eqRing (.one R) (.zero R)).not))
    (hg2 : TPCCtx R Γ (bPHPGraphItem2 R G s_n)) :
    TPCCtx R Γ (bPHPItem3 (graphTheta R G s_n) (mIndTerm G s_n) s_n) := by
  have hAx : ∀ χ : Formula R, TPCAxiomNoRingQ R χ → χ.IsLC := fun _ ha ↦ ha.isLC
  have hΓ := hg2.1
  let θ := graphTheta R G s_n
  let m := mIndTerm G s_n
  have hθ : θ.IsLCAt 2 0 := graphTheta_isLCAt G hn
  have hm : m.IsLC := mIndTerm_isLCAt G hn
  let v0 := freshCtxBaseVar Γ s_n
  have hv_Γ := fun c ↦ (freshOffset_notMem (Γ := Γ) s_n c).1
  have hv_n := fun c ↦ (freshOffset_notMem (Γ := Γ) s_n c).2
  let vi := v0; let vj1 := v0 + 1; let vj2 := v0 + 2
  let Δ := (Formula.not (.eqInd (.fvar vj1) (.fvar vj2))) ::
    (Formula.ltInd (.fvar vj2) s_n) :: (Formula.ltInd (.fvar vj1) s_n) ::
    (Formula.ltInd (.fvar vi) m) :: Γ
  have hΔ : ∀ ψ ∈ Δ, ψ.IsLC :=
    List.forall_mem_cons.mpr
      ⟨(show (Formula.eqInd (R := R) (.fvar vj1) (.fvar vj2)).IsLC from ⟨trivial, trivial⟩),
      List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar vj2) trivial hn,
      List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar vj1) trivial hn,
      List.forall_mem_cons.mpr ⟨Formula.ltInd_isLC (s₁ := .fvar vi) trivial hm, hΓ⟩⟩⟩⟩
  have hθ1 := θ.inst2_isLC hθ (s_i := .fvar vi) (s_j := .fvar vj1) trivial trivial
  have hθ2 := θ.inst2_isLC hθ (s_i := .fvar vi) (s_j := .fvar vj2) trivial trivial
  have hgoal_lc : ((Formula.eqRing (θ.inst2 (.fvar vi) (.fvar vj1)) (.zero R)).or
      (.eqRing (θ.inst2 (.fvar vi) (.fvar vj2)) (.zero R))).IsLC :=
    ⟨⟨hθ1, RingTerm.zero_isLC R⟩, ⟨hθ2, RingTerm.zero_isLC R⟩⟩
  have hcore : TPCCtx R Δ ((Formula.eqRing (θ.inst2 (.fvar vi) (.fvar vj1)) (.zero R)).or
      (.eqRing (θ.inst2 (.fvar vi) (.fvar vj2)) (.zero R))) := by
    have he1 := graphEdge_zero_or_one hΔ G hn (s_i := .fvar vi) (s_j := .fvar vj1) trivial trivial
    refine CtxNoRingQ.or_elim hAx he1 ?_ ?_
    · let g0F := Formula.eqRing (graphEdgeTerm R G s_n (.fvar vi) (.fvar vj1)) (.zero R)
      have hΔ0 := List.forall_mem_cons.mpr ⟨he1.2.1.1, hΔ⟩
      have h0 : TPCCtx R (g0F :: Δ) (.eqRing (θ.inst2 (.fvar vi) (.fvar vj1)) (.zero R)) := by
        rw [graphTheta_inst2 G hn (s_i := .fvar vi) trivial]
        exact tpc_eqRing_trans
          (tpc_congr_mul (tpc_eqRing_refl hΔ0 (IndTerm.binApp_isLCAt _ trivial trivial))
            (CtxNoRingQ.hyp hΔ0 List.mem_cons_self))
          (tpc_mul_zero hΔ0 (IndTerm.binApp_isLCAt _ trivial trivial))
      exact CtxNoRingQ.or_inl hAx h0 ⟨hθ2, RingTerm.zero_isLC R⟩
    · let g1F := Formula.eqRing (graphEdgeTerm R G s_n (.fvar vi) (.fvar vj1)) (.one R)
      have hΔ1 := List.forall_mem_cons.mpr ⟨he1.2.1.2, hΔ⟩
      have he2 := graphEdge_zero_or_one hΔ1 G hn (s_i := .fvar vi) (s_j := .fvar vj2)
        trivial trivial
      refine CtxNoRingQ.or_elim hAx he2 ?_ ?_
      · let g20F := Formula.eqRing (graphEdgeTerm R G s_n (.fvar vi) (.fvar vj2)) (.zero R)
        have hΔ20 := List.forall_mem_cons.mpr ⟨he2.2.1.1, hΔ1⟩
        have h0 : TPCCtx R (g20F :: g1F :: Δ)
            (.eqRing (θ.inst2 (.fvar vi) (.fvar vj2)) (.zero R)) := by
          rw [graphTheta_inst2 G hn (s_i := .fvar vi) trivial]
          exact tpc_eqRing_trans
            (tpc_congr_mul (tpc_eqRing_refl hΔ20 (IndTerm.binApp_isLCAt _ trivial trivial))
              (CtxNoRingQ.hyp hΔ20 List.mem_cons_self))
            (tpc_mul_zero hΔ20 (IndTerm.binApp_isLCAt _ trivial trivial))
        exact CtxNoRingQ.or_inr hAx ⟨hθ1, RingTerm.zero_isLC R⟩ h0
      · let g21F := Formula.eqRing (graphEdgeTerm R G s_n (.fvar vi) (.fvar vj2)) (.one R)
        have hΔ21 := List.forall_mem_cons.mpr ⟨he2.2.1.2, hΔ1⟩
        have hne10_21 := CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hχ)))))) hΔ21 hne10
        have hd1 := graphEdge_holeNbr_disj G hn (by trivial) (by trivial) hne10_21
          (CtxNoRingQ.hyp hΔ21 (List.mem_cons_of_mem _ List.mem_cons_self))
        refine CtxNoRingQ.disjList_elim hAx hgoal_lc hd1 fun φ₁ hφ₁ ↦ ?_
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hφ₁
        let eq1F : Formula R := .eqInd (holeNbrTerm G k s_n (.fvar vi)) (.fvar vj1)
        have hΔk := List.forall_mem_cons.mpr
          ⟨(show eq1F.IsLC from ⟨IndTerm.binApp_isLCAt _ hn (by trivial), trivial⟩), hΔ21⟩
        have hd2 := graphEdge_holeNbr_disj G hn (by trivial) (by trivial)
          (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ hχ) hΔk hne10_21)
          (CtxNoRingQ.hyp hΔk (List.mem_cons_of_mem _ List.mem_cons_self))
        refine CtxNoRingQ.disjList_elim hAx hgoal_lc hd2 fun φ₂ hφ₂ ↦ ?_
        obtain ⟨k', _, rfl⟩ := List.mem_map.mp hφ₂
        let eq2F : Formula R := .eqInd (holeNbrTerm G k' s_n (.fvar vi)) (.fvar vj2)
        let Δkk := eq2F :: eq1F :: g21F :: g1F :: Δ
        have hΔkk := List.forall_mem_cons.mpr
          ⟨(show eq2F.IsLC from ⟨IndTerm.binApp_isLCAt _ hn (by trivial), trivial⟩), hΔk⟩
        have hg2_kk := open_graphItem2 G hn (s_i := .fvar vi) trivial
          (CtxNoRingQ.weaken hAx (fun χ hχ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ hχ)))))))) hΔkk hg2)
          (CtxNoRingQ.hyp hΔkk (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))) k k'
        refine CtxNoRingQ.or_elim hAx hg2_kk ?_ ?_
        · let b12 := hg2_kk.2.1.1
          let f12 := ((Formula.eqInd (holeNbrTerm G k s_n (.fvar vi))
            (holeNbrTerm G k' s_n (.fvar vi))).or
            (.eqRing (.oracle (pairIndTerm (.fvar vi) (holeNbrTerm G k s_n (.fvar vi)))) (.zero R)))
          have hΔ12 := List.forall_mem_cons.mpr ⟨b12, hΔkk⟩
          refine CtxNoRingQ.or_elim hAx (CtxNoRingQ.hyp hΔ12 List.mem_cons_self) ?_ ?_
          · -- `h_k = h_{k'}` + `h_k = vj1` + `h_{k'} = vj2` => `vj1 = vj2`, contradiction!
            let eqkk : Formula R :=
              .eqInd (holeNbrTerm G k s_n (.fvar vi)) (holeNbrTerm G k' s_n (.fvar vi))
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
                (Formula.not (.eqInd (.fvar vj1) (.fvar vj2))) :=
              CtxNoRingQ.hyp hΔa (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self))))))
            exact CtxNoRingQ.exfalso hAx h_12 hne_w hgoal_lc
          · let x0F : Formula R :=
              .eqRing (.oracle (pairIndTerm (.fvar vi) (holeNbrTerm G k s_n (.fvar vi)))) (.zero R)
            have hΔb := List.forall_mem_cons.mpr ⟨b12.2, hΔ12⟩
            have heq1_w : TPCCtx R (x0F :: f12 :: Δkk) eq1F :=
              CtxNoRingQ.hyp hΔb (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self)))
            have hxj1_0 := tpc_eqRing_trans
              (tpc_eqRing_symm (tpc_congr_oracle_pair_right (s_i := .fvar vi) trivial heq1_w))
              (CtxNoRingQ.hyp hΔb List.mem_cons_self)
            have hθ1_0 : TPCCtx R (x0F :: f12 :: Δkk)
                (.eqRing (θ.inst2 (.fvar vi) (.fvar vj1)) (.zero R)) := by
              rw [graphTheta_inst2 G hn (s_i := .fvar vi) trivial]
              exact tpc_eqRing_trans
                (tpc_congr_mul hxj1_0
                  (tpc_eqRing_refl hΔb (graphEdgeTerm_isLCAt G hn (by trivial) (by trivial))))
                (tpc_zero_mul hΔb (graphEdgeTerm_isLCAt G hn (by trivial) (by trivial)))
            exact CtxNoRingQ.or_inl hAx hθ1_0 ⟨hθ2, RingTerm.zero_isLC R⟩
        · let xk'F : Formula R :=
            .eqRing (.oracle (pairIndTerm (.fvar vi) (holeNbrTerm G k' s_n (.fvar vi)))) (.zero R)
          have hΔc := List.forall_mem_cons.mpr ⟨hg2_kk.2.1.2, hΔkk⟩
          have heq2_w : TPCCtx R (xk'F :: Δkk) eq2F :=
            CtxNoRingQ.hyp hΔc (List.mem_cons_of_mem _ List.mem_cons_self)
          have hxj2_0 := tpc_eqRing_trans
            (tpc_eqRing_symm (tpc_congr_oracle_pair_right (s_i := .fvar vi) trivial heq2_w))
            (CtxNoRingQ.hyp hΔc List.mem_cons_self)
          have hθ2_0 : TPCCtx R (xk'F :: Δkk)
              (.eqRing (θ.inst2 (.fvar vi) (.fvar vj2)) (.zero R)) := by
            rw [graphTheta_inst2 G hn (s_i := .fvar vi) trivial]
            exact tpc_eqRing_trans
              (tpc_congr_mul hxj2_0
                (tpc_eqRing_refl hΔc (graphEdgeTerm_isLCAt G hn (by trivial) (by trivial))))
              (tpc_zero_mul hΔc (graphEdgeTerm_isLCAt G hn (by trivial) (by trivial)))
          exact CtxNoRingQ.or_inr hAx ⟨hθ1, RingTerm.zero_isLC R⟩ hθ2_0
  -- Generalize `vj2`, `vj1`, `vi` into `bPHPItem3 θ m s_n`:
  have himp3 := CtxNoRingQ.imp_intro (CtxNoRingQ.imp_intro hcore)
  let body2 : Formula R :=
    (Formula.ltInd (.bvar 0) s_n).imp
      (((Formula.eqInd (.fvar vj1) (.bvar 0)).not).imp
        ((Formula.eqRing (((θ.remap2 0 2 1).openInd 2 (.fvar vi)).openInd 1 (.fvar vj1))
            (.zero R)).or
          (.eqRing (((θ.remap2 0 2 0).openInd 2 (.fvar vi)).openInd 1 (.fvar vj1)) (.zero R))))
  have hb2_lc : body2.IsLCAt 1 0 := by
    have hr1 := θ.remap2_isLCAt3 hθ (a_i := 2) (a_j := 1) (by decide) (by decide)
    have hr0 := θ.remap2_isLCAt3 hθ (a_i := 2) (a_j := 0) (by decide) (by decide)
    exact ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one (IndTerm.isLCAt_of_isLC hn 1),
        IndTerm.const_isLCAt 1 1⟩,
      ⟨⟨trivial, Nat.zero_lt_one⟩,
        ⟨⟨RingTerm.openInd_isLCAt (RingTerm.openInd_isLCAt hr1 trivial) trivial,
            RingTerm.const_isLCAt 0 1 0⟩,
          ⟨RingTerm.openInd_isLCAt (RingTerm.openInd_isLCAt hr0 trivial) trivial,
            RingTerm.const_isLCAt 0 1 0⟩⟩⟩⟩
  have hop_vj2 : body2.openInd 0 (.fvar vj2) =
      (Formula.ltInd (.fvar vj2) s_n).imp
        (((Formula.eqInd (.fvar vj1) (.fvar vj2)).not).imp
          ((Formula.eqRing (θ.inst2 (.fvar vi) (.fvar vj1)) (.zero R)).or
            (.eqRing (θ.inst2 (.fvar vi) (.fvar vj2)) (.zero R)))) := by
    change ((Formula.ltInd (.bvar 0) s_n).openInd 0 (.fvar vj2)).imp _ = _
    rw [openInd_ltInd_at 0 hn]
    simp only [IndTerm.openInd_fvar, IndTerm.openInd_bvar, ↓reduceIte, Formula.openInd_eqInd,
      Formula.openInd_eqRing, Formula.openInd_not, Formula.openInd_or, Formula.imp_eq_not_or,
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) le_rfl (.fvar vj2),
      θ.remap2_openInd3 hθ (a_i := 2) (a_j := 1) (by decide) (by decide) (u₀ := .fvar vj2)
        (u₁ := .fvar vj1) (u₂ := .fvar vi) trivial trivial trivial,
      θ.remap2_openInd3 hθ (a_i := 2) (a_j := 0) (by decide) (by decide) (u₀ := .fvar vj2)
        (u₁ := .fvar vj1) (u₂ := .fvar vi) trivial trivial trivial]
    rfl
  have hvj2_ctx : ∀ χ ∈ (Formula.ltInd (R := R) (.fvar vj1) s_n) ::
      (Formula.ltInd (.fvar vi) m) :: Γ, vj2 ∉ χ.freeIndVars := by
    intro χ hχ hm'
    rcases List.mem_cons.mp hχ with rfl | hχ'
    · simp only [freeIndVars_ltInd, IndTerm.freeIndVars_fvar, Finset.mem_union,
      Finset.mem_singleton] at hm'
      rcases hm' with h | h; · omega
      · exact hv_n 2 h
    · rcases List.mem_cons.mp hχ' with rfl | hχ''
      · simp only [freeIndVars_ltInd, m, mIndTerm_eq_app, IndTerm.freeIndVars_fvar,
        IndTerm.freeIndVars_app, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
        Finset.mem_univ, true_and] at hm'
        rcases hm' with h | ⟨_, h⟩; · omega
        · exact hv_n 2 h
      · exact hv_Γ 2 χ hχ'' hm'
  have hvj2_b2 : vj2 ∉ body2.freeIndVars := by
    intro hm'
    simp only [body2, Formula.imp_eq_not_or, freeIndVars_ltInd, IndTerm.freeIndVars_fvar,
      IndTerm.freeIndVars_bvar, Formula.freeIndVars_eqInd, Formula.freeIndVars_eqRing,
      Formula.freeIndVars_not, Formula.freeIndVars_or, freeIndVars_ringZero,
      Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_singleton] at hm'
    rcases hm' with hn_v | (h12 | (hr1 | hr0))
    · exact hv_n 2 hn_v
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
  have hg_vj2 := CtxNoRingQ.imp_intro (CtxNoRingQ.forallInd_intro hAx 0 vj2 hb2_lc
    hvj2_ctx hvj2_b2 (hop_vj2 ▸ himp3))
  let body1 : Formula R :=
    (Formula.ltInd (.bvar 0) s_n).imp
      (.forallInd 0 ((Formula.ltInd (.bvar 0) s_n).imp
        (((Formula.eqInd (.bvar 1) (.bvar 0)).not).imp
          ((Formula.eqRing ((θ.remap2 0 2 1).openInd 2 (.fvar vi)) (.zero R)).or
            (.eqRing ((θ.remap2 0 2 0).openInd 2 (.fvar vi)) (.zero R))))))
  have hb1_lc : body1.IsLCAt 1 0 := by
    have hr1 := θ.remap2_isLCAt3 hθ (a_i := 2) (a_j := 1) (by decide) (by decide)
    have hr0 := θ.remap2_isLCAt3 hθ (a_i := 2) (a_j := 0) (by decide) (by decide)
    exact ⟨⟨IndTerm.binApp_isLCAt _ Nat.zero_lt_one (IndTerm.isLCAt_of_isLC hn 1),
        IndTerm.const_isLCAt 1 1⟩,
      ⟨⟨IndTerm.binApp_isLCAt _ (bvar_isLCAt (by decide)) (IndTerm.isLCAt_of_isLC hn 2),
          IndTerm.const_isLCAt 1 2⟩,
        ⟨⟨(bvar_isLCAt (by decide)), (bvar_isLCAt (by decide))⟩,
          ⟨⟨RingTerm.openInd_isLCAt hr1 trivial, RingTerm.const_isLCAt 0 2 0⟩,
            ⟨RingTerm.openInd_isLCAt hr0 trivial, RingTerm.const_isLCAt 0 2 0⟩⟩⟩⟩⟩
  have hop_vj1 : body1.openInd 0 (.fvar vj1) =
      (Formula.ltInd (.fvar vj1) s_n).imp (.forallInd 0 body2) := by
    change ((Formula.ltInd (.bvar 0) s_n).openInd 0 (.fvar vj1)).imp
      (Formula.forallInd 0 (((Formula.ltInd (.bvar 0) s_n).openInd 1 (.fvar vj1)).imp _)) = _
    rw [openInd_ltInd_at 0 hn, openInd_ltInd_at 1 hn]
    simp [IndTerm.openInd_bvar, Formula.openInd_eqInd, Formula.openInd_eqRing,
      Formula.openInd_not, Formula.openInd_or, Formula.imp_eq_not_or, body2,
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) (Nat.zero_le 1) (.fvar vj1)]
  have hvj1_ctx : ∀ χ ∈ (Formula.ltInd (R := R) (.fvar vi) m) :: Γ, vj1 ∉ χ.freeIndVars := by
    intro χ hχ hm'
    rcases List.mem_cons.mp hχ with rfl | hχ'
    · simp only [freeIndVars_ltInd, m, mIndTerm_eq_app, IndTerm.freeIndVars_fvar,
      IndTerm.freeIndVars_app, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
      Finset.mem_univ, true_and] at hm'
      rcases hm' with h | ⟨_, h⟩; · omega
      · exact hv_n 1 h
    · exact hv_Γ 1 χ hχ' hm'
  have hvj1_b1 : vj1 ∉ body1.freeIndVars := by
    intro hm'
    simp only [body1, Formula.imp_eq_not_or, freeIndVars_ltInd, IndTerm.freeIndVars_bvar,
      Formula.freeIndVars_eqInd, Formula.freeIndVars_eqRing, Formula.freeIndVars_not,
      Formula.freeIndVars_or, Formula.freeIndVars_forallInd, freeIndVars_ringZero,
      Finset.empty_union, Finset.union_empty, Finset.mem_union] at hm'
    rcases hm' with hn_v | (hn_v | (hr1 | hr0))
    · exact hv_n 1 hn_v
    · exact hv_n 1 hn_v
    · rcases Finset.mem_union.mp (freeIndVars_openInd_subset _ _ 2 hr1) with hr1' | h0
      · rw [RingTerm.remap2_freeIndVars] at hr1'
        exact hv_n 1 (graphTheta_freeIndVars_subset G s_n hr1')
      · simp [IndTerm.freeIndVars_fvar] at h0; omega
    · rcases Finset.mem_union.mp (freeIndVars_openInd_subset _ _ 2 hr0) with hr0' | h0
      · rw [RingTerm.remap2_freeIndVars] at hr0'
        exact hv_n 1 (graphTheta_freeIndVars_subset G s_n hr0')
      · simp [IndTerm.freeIndVars_fvar] at h0; omega
  have hg_vj1 := CtxNoRingQ.imp_intro (CtxNoRingQ.forallInd_intro hAx 0 vj1 hb1_lc
    hvj1_ctx hvj1_b1 (hop_vj1 ▸ hg_vj2))
  have hop_vi : (((Formula.ltInd (.bvar 0) m).imp
      (.forallInd 0 ((Formula.ltInd (.bvar 0) s_n).imp
        (.forallInd 0 ((Formula.ltInd (.bvar 0) s_n).imp
          (((Formula.eqInd (.bvar 1) (.bvar 0)).not).imp
            ((Formula.eqRing (θ.remap2 0 2 1) (.zero R)).or
              (.eqRing (θ.remap2 0 2 0) (.zero R))))))))).openInd 0 (.fvar vi)) =
      (Formula.ltInd (.fvar vi) m).imp (.forallInd 0 body1) := by
    change ((Formula.ltInd (.bvar 0) m).openInd 0 (.fvar vi)).imp
      (Formula.forallInd 0 (((Formula.ltInd (.bvar 0) s_n).openInd 1 (.fvar vi)).imp
        (Formula.forallInd 0 (((Formula.ltInd (.bvar 0) s_n).openInd 2 (.fvar vi)).imp _)))) = _
    rw [openInd_ltInd_at 0 hm, openInd_ltInd_at 1 hn, openInd_ltInd_at 2 hn]
    simp [IndTerm.openInd_bvar, Formula.openInd_eqInd, Formula.openInd_eqRing,
      Formula.openInd_not, Formula.openInd_or, Formula.imp_eq_not_or, body1,
      RingTerm.openInd_of_isLCAt (RingTerm.zero_isLC R) (Nat.zero_le 2) (.fvar vi)]
  have hvi_b0 : vi ∉ (bPHPItem3 θ m s_n).freeIndVars := by
    intro hm'
    simp only [bPHPItem3_eq_forallInd, Formula.imp_eq_not_or, freeIndVars_ltInd, m,
      mIndTerm_eq_app, IndTerm.freeIndVars_bvar, IndTerm.freeIndVars_app,
      Formula.freeIndVars_eqInd, Formula.freeIndVars_eqRing, Formula.freeIndVars_not,
      Formula.freeIndVars_or, Formula.freeIndVars_forallInd, freeIndVars_ringZero,
      Finset.empty_union, Finset.union_empty, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and, RingTerm.remap2_freeIndVars] at hm'
    rcases hm' with ⟨_, h⟩ | (h | (h | (h | h))) <;>
      first | exact hv_n 0 h | exact hv_n 0 (graphTheta_freeIndVars_subset G s_n h)
  exact CtxNoRingQ.forallInd_intro hAx 0 vi (bPHPItem3_isLC hθ hm hn) (hv_Γ 0) hvi_b0
    (hop_vi ▸ hg_vj1)

end GraphReduction

end Papers.arxiv_2105_07531
