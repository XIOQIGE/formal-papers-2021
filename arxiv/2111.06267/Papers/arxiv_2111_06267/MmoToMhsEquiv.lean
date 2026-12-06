module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Soumen Maity, "The
   Harmless Set Problem", arXiv:2111.06267, https://arxiv.org/abs/2111.06267. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_06267.MmoToMhsCorrect

/-!
# Forward and Backward Correctness of `MinMaxOutdegree → MajorityHarmlessSet`

This module completes the equivalence `mmoToMHS_mem_iff`:
`x ∈ MinMaxOutdegree ↔ mmoToMHS x ∈ MajorityHarmlessSet` (`main.tex:702–1223`).
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators

section ForwardAndBackward

private lemma mhs_not_mem_S_of_offTri {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights)
    {dir : {v // v ∈ x.graph.vertices} → {v // v ∈ x.graph.vertices} → Bool}
    {w : MhsVert x} (hge : mhsOffTri x ≤ w.val) :
    w ∉ mhsSetOrig x ∪ mhsSetPend x ∪ mhsSetT2 x ∪ mhsForwardT1 x hx dir := by
  have ht1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
  have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
  have htp : mhsOffPend x ≤ mhsOffTri x := Nat.le_add_right _ _
  intro hw
  simp only [Finset.mem_union] at hw
  rcases hw with ((hw | hw) | hw) | hw
  · have := mhsSetOrig_lt hw; omega
  · have := mhsSetPend_range hw; omega
  · have := mhsSetT2_range hx hw; omega
  · have := mhsForwardT1_range hw; omega

lemma mmoToMHSMain_of_mem {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights)
    (hmem : x ∈ MinMaxOutdegree) : mmoToMHSMain x ∈ MajorityHarmlessSet := by
  classical
  obtain ⟨_, dir, hdir, hdeg⟩ := hmem
  let S : Finset (MhsVert x) :=
    mhsSetOrig x ∪ mhsSetPend x ∪ mhsSetT2 x ∪ mhsForwardT1 x hx dir
  have ht1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
  have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
  have htp : mhsOffPend x ≤ mhsOffTri x := Nat.le_add_right _ _
  have hd_op : Disjoint (mhsSetOrig x) (mhsSetPend x) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := mhsSetOrig_lt h1; have := mhsSetPend_range h2; omega
  have hd_opt2 : Disjoint (mhsSetOrig x ∪ mhsSetPend x) (mhsSetT2 x) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have hrg2 := mhsSetT2_range hx h2
    simp only [Finset.mem_union] at h1
    rcases h1 with h1 | h1
    · have := mhsSetOrig_lt h1; omega
    · have := mhsSetPend_range h1; omega
  have hd_all : Disjoint (mhsSetOrig x ∪ mhsSetPend x ∪ mhsSetT2 x) (mhsForwardT1 x hx dir) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have hrg1 := mhsForwardT1_range h2
    simp only [Finset.mem_union] at h1
    rcases h1 with (h1 | h1) | h1
    · have := mhsSetOrig_lt h1; omega
    · have := mhsSetPend_range h1; omega
    · have := mhsSetT2_range hx h1; omega
  have hcard : mhsMainTarget x ≤ S.card := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint hd_all, Finset.card_union_of_disjoint hd_opt2,
      Finset.card_union_of_disjoint hd_op, mhsSetOrig_card, mhsSetPend_card,
      mhsSetT2_card hx, mhsForwardT1_card hx]
    simp only [mhsMainTarget_def]
    omega
  refine ⟨S, fun v => ?_, hcard⟩
  rw [degIn_eq_card_filter]
  rcases mhsVert_cases hx v with
    ⟨u, hu, rfl⟩ | ⟨u, hu, h4, j, hj, rfl⟩ | ⟨eIdx, he, side, hs, i, hi, rfl⟩ |
    ⟨eIdx, he, i, hi, rfl⟩ | ⟨eIdx, he, i, hi, rfl⟩ | ⟨eIdx, he, i, hi, rfl⟩ |
    ⟨z, tc, hzc, tIdx, ht, rfl | rfl | rfl⟩
  · -- Orig vertex `u`
    obtain ⟨hnbr, _, hth⟩ := mhs_orig_nbrs hx hu
    rw [hth]
    have hfilt : S.filter ((mmoToMHSMain x).toSimpleGraph.Adj (mhsMkOrig hu)) =
        (S ∩ mhsOrigT1Nbrs x u) ∪ (S ∩ mhsOrigPendNbrs hu) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter, ← mem_neighborFinset,
        hnbr, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hwS, (hw1 | hw2) | ⟨t, rfl⟩⟩
        · exact Or.inl ⟨hwS, hw1⟩
        · exact Or.inr ⟨hwS, hw2⟩
        · exfalso
          have htc := (mhsCoreWithTris_props hx (mhsCore_mem_orig hu)).2.1
          have hrgT := mhsVTri_range (z := mhsVOrig u) (t.isLt.trans htc)
          exact mhs_not_mem_S_of_offTri hx (by simp only [mhsMkTriA_def]; omega) hwS
      · rintro (⟨hwS, hw1⟩ | ⟨hwS, hw2⟩)
        · exact ⟨hwS, Or.inl (Or.inl hw1)⟩
        · exact ⟨hwS, Or.inl (Or.inr hw2)⟩
    have hpend_le : (S ∩ mhsOrigPendNbrs hu).card ≤
        if 2 * (x.r + 1) < mhsDw x u then mhsDw x u - x.r else 0 := by
      rw [← mhsOrigPendNbrs_card hu]
      exact Finset.card_le_card Finset.inter_subset_right
    have ht1_le : (S ∩ mhsOrigT1Nbrs x u).card ≤ x.r := by
      let uFin : Fin x.graph.distinctVertices.length := ⟨u, hu⟩
      have hout := hdeg (x.finGraphIso uFin)
      let outSet : Finset (Fin x.graph.distinctVertices.length) :=
        Finset.univ.filter fun vFin =>
          x.finGraph.Adj uFin vFin ∧ dir (x.finGraphIso uFin) (x.finGraphIso vFin) = true
      have hout_eq : ∑ vFin ∈ outSet, x.finWeight uFin vFin =
          ∑ v ∈ Finset.univ.filter (fun v : {v // v ∈ x.graph.vertices} =>
              x.toSimpleGraph.Adj (x.finGraphIso uFin) v ∧ dir (x.finGraphIso uFin) v = true),
            x.edgeWeight (x.finGraphIso uFin).val v.val := by
        refine Finset.sum_bij (fun vFin _ => x.finGraphIso vFin)
          (fun vFin hv => by
            simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
            exact ⟨x.finGraphIso.map_adj_iff.mpr hv.1, hv.2⟩)
          (fun a _ b _ h => x.finGraphIso.injective h)
          (fun v hv => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            refine ⟨x.finGraphIso.symm v, ?_, x.finGraphIso.apply_symm_apply v⟩
            simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and,
              x.finGraphIso.apply_symm_apply]
            refine ⟨?_, hv.2⟩
            rw [← x.finGraphIso.symm_apply_apply uFin, x.finGraphIso.symm.map_adj_iff]
            exact hv.1)
          (fun _ _ => rfl)
      let toPair : MhsVert x → ℕ × ℕ := fun w =>
        let q := (w.val - mhsOffT1 x) / mhsWMax x
        let p := (mhsEdges x).getD (q / 2) ((0, 0), 0)
        (if q % 2 = 0 then p.1.2 else p.1.1, (w.val - mhsOffT1 x) % mhsWMax x)
      have htoPair_eval : ∀ {eIdx side i : ℕ} (he : eIdx < (mhsEdges x).length) (hs : side < 2)
          (hi : i < ((mhsEdges x)[eIdx]'he).2),
          toPair (mhsMkT1 he hs hi) =
            (if side = 0 then ((mhsEdges x)[eIdx]'he).1.2 else ((mhsEdges x)[eIdx]'he).1.1, i) := by
        intro eIdx side i he hs hi
        have hwm := (mhsEdges_props hx he).2.2.2.2.2.1
        have hiw : i < mhsWMax x := hi.trans hwm
        have hwpos : 0 < mhsWMax x := Nat.zero_lt_of_lt hiw
        have hsub : (mhsMkT1 he hs hi).val - mhsOffT1 x =
            (eIdx * 2 + side) * mhsWMax x + i := by
          simp only [mhsMkT1_def, mhsVT1_def]; omega
        have hq : ((mhsMkT1 he hs hi).val - mhsOffT1 x) / mhsWMax x = eIdx * 2 + side := by
          rw [hsub, mul_comm (eIdx * 2 + side) (mhsWMax x), Nat.mul_add_div hwpos,
            Nat.div_eq_of_lt hiw, Nat.add_zero]
        have hr : ((mhsMkT1 he hs hi).val - mhsOffT1 x) % mhsWMax x = i := by
          rw [hsub, mul_comm (eIdx * 2 + side) (mhsWMax x), Nat.mul_add_mod, Nat.mod_eq_of_lt hiw]
        dsimp only [toPair]
        rw [hq, hr, show (eIdx * 2 + side) / 2 = eIdx by omega,
          show (eIdx * 2 + side) % 2 = side by omega, mhsEdges_getD_eq he]
      have hinj : Set.InjOn toPair (S ∩ mhsOrigT1Nbrs x u : Finset (MhsVert x)) := by
        intro w1 hw1 w2 hw2 heq
        simp only [Finset.mem_coe, Finset.mem_inter, mem_mhsOrigT1Nbrs_iff hx] at hw1 hw2
        obtain ⟨e1, he1, i1, hi1, ⟨h11, rfl⟩ | ⟨h12, rfl⟩⟩ := hw1.2 <;>
            obtain ⟨e2, he2, i2, hi2, ⟨h21, rfl⟩ | ⟨h22, rfl⟩⟩ := hw2.2
        · rw [htoPair_eval he1 (by omega) hi1, htoPair_eval he2 (by omega) hi2] at heq
          simp only [↓reduceIte, Prod.mk.injEq] at heq
          have he_eq := mhsEdges_find_iff hx he1 he2 (Prod.ext (h11.trans h21.symm) heq.1)
          subst he_eq
          exact Subtype.ext (by simp only [mhsMkT1_def, mhsVT1_def]; rw [heq.2])
        · rw [htoPair_eval he1 (by omega) hi1, htoPair_eval he2 (by omega) hi2] at heq
          simp only [↓reduceIte, Nat.one_ne_zero] at heq
          have hlt1 := (mhsEdges_props hx he1).2.2.1
          have hlt2 := (mhsEdges_props hx he2).2.2.1
          simp only [Prod.mk.injEq] at heq
          omega
        · rw [htoPair_eval he1 (by omega) hi1, htoPair_eval he2 (by omega) hi2] at heq
          simp only [↓reduceIte, Nat.one_ne_zero] at heq
          have hlt1 := (mhsEdges_props hx he1).2.2.1
          have hlt2 := (mhsEdges_props hx he2).2.2.1
          simp only [Prod.mk.injEq] at heq
          omega
        · rw [htoPair_eval he1 (by omega) hi1, htoPair_eval he2 (by omega) hi2] at heq
          simp only [Nat.one_ne_zero, ↓reduceIte, Prod.mk.injEq] at heq
          have he_eq := mhsEdges_find_iff hx he1 he2 (Prod.ext heq.1 (h12.trans h22.symm))
          subst he_eq
          exact Subtype.ext (by simp only [mhsMkT1_def, mhsVT1_def]; rw [heq.2])
      have hsub : (S ∩ mhsOrigT1Nbrs x u).image toPair ⊆
          outSet.biUnion fun vFin =>
            (Finset.univ : Finset (Fin (x.finWeight uFin vFin))).image fun i =>
              (vFin.val, i.val) := by
        intro p hp_im
        simp only [Finset.mem_image, Finset.mem_inter] at hp_im
        obtain ⟨w, ⟨hwS, hwN⟩, rfl⟩ := hp_im
        have hwm_t1 : mhsOffT1 x ≤ w.val ∧ w.val < mhsOffT2 x := by
          rw [mem_mhsOrigT1Nbrs_iff hx] at hwN
          obtain ⟨eIdx, he, i, hi, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := hwN
          · exact mhsVT1_range he (by omega) (hi.trans (mhsEdges_props hx he).2.2.2.2.2.1)
          · exact mhsVT1_range he (by omega) (hi.trans (mhsEdges_props hx he).2.2.2.2.2.1)
        have hwF : w ∈ mhsForwardT1 x hx dir := by
          simp only [S, Finset.mem_union] at hwS
          rcases hwS with ((hw | hw) | hw) | hw
          · have := mhsSetOrig_lt hw; omega
          · have := mhsSetPend_range hw; omega
          · have := mhsSetT2_range hx hw; omega
          · exact hw
        rw [mem_mhsOrigT1Nbrs_iff hx] at hwN
        obtain ⟨eIdx, he, i, hi, ⟨hu1, rfl⟩ | ⟨hu2, rfl⟩⟩ := hwN
        · obtain ⟨_, _, _, ⟨hu1', hv1', hadj, hw_eq⟩, _⟩ := mhsEdges_props hx he
          have hmemF := (mhsForwardT1_mem_iff hx dir he (by omega : 0 < 2) hi).mp hwF
          rcases hmemF with ⟨_, hdirT⟩ | ⟨h1, _⟩
          · let vFin : Fin x.graph.distinctVertices.length := ⟨((mhsEdges x)[eIdx]'he).1.2, hv1'⟩
            have hu_fin : uFin = ⟨((mhsEdges x)[eIdx]'he).1.1, hu1'⟩ := Fin.ext hu1.symm
            have hadj' : x.finGraph.Adj uFin vFin := by rw [hu_fin]; exact hadj
            have hdir' : dir (x.finGraphIso uFin) (x.finGraphIso vFin) = true := by
              rw [hu_fin]; exact hdirT
            have hw' : ((mhsEdges x)[eIdx]'he).2 = x.finWeight uFin vFin := by
              rw [hu_fin]; exact hw_eq
            rw [htoPair_eval he (by omega) hi]
            simp only [↓reduceIte, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
              true_and, outSet, Finset.mem_filter, Prod.mk.injEq]
            exact ⟨vFin, ⟨hadj', hdir'⟩, ⟨i, hw' ▸ hi⟩, rfl, rfl⟩
          · omega
        · obtain ⟨_, _, _, ⟨hu1', hv1', hadj, hw_eq⟩, _⟩ := mhsEdges_props hx he
          have hmemF := (mhsForwardT1_mem_iff hx dir he (by omega : 1 < 2) hi).mp hwF
          rcases hmemF with ⟨h0, _⟩ | ⟨_, hdirF⟩
          · omega
          · let vFin : Fin x.graph.distinctVertices.length := ⟨((mhsEdges x)[eIdx]'he).1.1, hu1'⟩
            have hu_fin : uFin = ⟨((mhsEdges x)[eIdx]'he).1.2, hv1'⟩ := Fin.ext hu2.symm
            have hadj' : x.finGraph.Adj uFin vFin := by rw [hu_fin]; exact hadj.symm
            have hdir' : dir (x.finGraphIso uFin) (x.finGraphIso vFin) = true := by
              have hcomm := hdir _ _ (x.finGraphIso.map_adj_iff.mpr hadj)
              rw [hu_fin]
              rw [hdirF] at hcomm
              simpa using hcomm.symm
            have hw' : ((mhsEdges x)[eIdx]'he).2 = x.finWeight uFin vFin := by
              rw [hu_fin, hw_eq]
              exact x.edgeWeight_comm _ _
            rw [htoPair_eval he (by omega) hi]
            simp only [Nat.one_ne_zero, ↓reduceIte, Finset.mem_biUnion, Finset.mem_image,
              Finset.mem_univ, true_and, outSet, Finset.mem_filter, Prod.mk.injEq]
            exact ⟨vFin, ⟨hadj', hdir'⟩, ⟨i, hw' ▸ hi⟩, rfl, rfl⟩
      calc (S ∩ mhsOrigT1Nbrs x u).card
          = ((S ∩ mhsOrigT1Nbrs x u).image toPair).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (outSet.biUnion fun vFin =>
              (Finset.univ : Finset (Fin (x.finWeight uFin vFin))).image fun i =>
                (vFin.val, i.val)).card := Finset.card_le_card hsub
        _ ≤ ∑ vFin ∈ outSet,
              ((Finset.univ : Finset (Fin (x.finWeight uFin vFin))).image fun i =>
                (vFin.val, i.val)).card := Finset.card_biUnion_le
        _ = ∑ vFin ∈ outSet, x.finWeight uFin vFin := by
              refine Finset.sum_congr rfl fun vFin _ => ?_
              rw [Finset.card_image_of_injective _ fun a b hab => by
                simp only [Prod.mk.injEq] at hab; exact Fin.ext hab.2]
              exact Fintype.card_fin _
        _ ≤ x.r := hout_eq ▸ hout
    have hcard_le : (S.filter ((mmoToMHSMain x).toSimpleGraph.Adj (mhsMkOrig hu))).card ≤
        (S ∩ mhsOrigT1Nbrs x u).card + (S ∩ mhsOrigPendNbrs hu).card := by
      rw [hfilt]; exact Finset.card_union_le _ _
    by_cases h4 : 2 * (x.r + 1) < mhsDw x u
    · simp only [h4, ↓reduceIte] at hpend_le ⊢; omega
    · simp only [h4, ↓reduceIte] at hpend_le ⊢; omega
  · -- Pend vertex
    obtain ⟨hnbr, _, hth⟩ := mhs_pend_nbrs hx hu h4 hj
    rw [hth]
    have hsub : S.filter ((mmoToMHSMain x).toSimpleGraph.Adj (mhsMkPend hu h4 hj)) ⊆
        {mhsMkOrig hu} := by
      intro w hw
      simp only [Finset.mem_filter, ← mem_neighborFinset, hnbr, Finset.mem_insert,
        Finset.mem_singleton] at hw
      rcases hw.2 with rfl | rfl | rfl
      · exact Finset.mem_singleton_self _
      · exfalso
        have hzc := mhsCore_mem_pend hu h4 hj
        have htc := (mhsCoreWithTris_props hx hzc).2.1
        have hrgT := mhsVTri_range (z :=
          mhsVPend x u j) (by rw [mhsTriCap_def]; omega : 0 < mhsTriCap x)
        exact mhs_not_mem_S_of_offTri hx (by simp only [mhsMkTriA_def]; omega) hw.1
      · exfalso
        have hzc := mhsCore_mem_pend hu h4 hj
        have htc := (mhsCoreWithTris_props hx hzc).2.1
        have hrgT := mhsVTri_range (z :=
          mhsVPend x u j) (by rw [mhsTriCap_def]; omega : 1 < mhsTriCap x)
        exact mhs_not_mem_S_of_offTri hx (by simp only [mhsMkTriA_def]; omega) hw.1
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _) |>.trans_lt (by omega)
  · -- T1 vertex
    obtain ⟨hnbr, _, hth⟩ := mhs_t1_nbrs hx he hs hi
    rw [hth]
    have hsub : S.filter ((mmoToMHSMain x).toSimpleGraph.Adj (mhsMkT1 he hs hi)) ⊆
        mhsT1NonTriNbrs hx he hs hi := by
      intro w hw
      simp only [Finset.mem_filter, ← mem_neighborFinset, hnbr, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and] at hw
      rcases hw.2 with hwN | ⟨t, rfl⟩
      · exact hwN
      · exfalso
        have hzc := mhsCore_mem_t1 he hs hi
        have htc := (mhsCoreWithTris_props hx hzc).2.1
        have hrgT := mhsVTri_range (z := mhsVT1 x eIdx side i) (t.isLt.trans htc)
        exact mhs_not_mem_S_of_offTri hx (by simp only [mhsMkTriA_def]; omega) hw.1
    exact (Finset.card_le_card hsub).trans_eq (mhsT1NonTriNbrs_card hx he hs hi) |>.trans_lt
      (by omega)
  · -- T2_0 vertex
    obtain ⟨hnbr, _, hth⟩ := mhs_t2_0_nbrs hx he hi
    rw [hth]
    have hnotin_tri : mhsMkTriA (mhsCore_mem_t2_0 he hi) (by omega : 0 < 1) ∉ S := by
      have hrgT := mhsVTri_range (z := mhsVT2 x eIdx 0 i)
        (by rw [mhsTriCap_def]; omega : 0 < mhsTriCap x)
      exact mhs_not_mem_S_of_offTri hx (by simp only [mhsMkTriA_def]; omega)
    have hnot_t1_tri : ∀ {s : ℕ} (hs : s < 2),
        mhsMkT1 he hs hi ∈ S → mhsMkT1 he hs hi ∈ mhsForwardT1 x hx dir := by
      intro s hs hwS
      have hrg1 := mhsVT1_range he hs (hi.trans (mhsEdges_props hx he).2.2.2.2.2.1)
      simp only [S, Finset.mem_union] at hwS
      rcases hwS with ((hw1 | hw1) | hw1) | hw1
      · have hlt := mhsSetOrig_lt hw1; simp only [mhsMkT1_def] at hlt; omega
      · have hlt := mhsSetPend_range hw1; simp only [mhsMkT1_def] at hlt; omega
      · have hlt := mhsSetT2_range hx hw1; simp only [mhsMkT1_def] at hlt; omega
      · exact hw1
    by_cases hdir_true :
        dir (x.finGraphIso ⟨((mhsEdges x)[eIdx]'he).1.1, (mhsEdges_props hx he).1⟩)
          (x.finGraphIso ⟨((mhsEdges x)[eIdx]'he).1.2, (mhsEdges_props hx he).2.1⟩) = true
    · have hsub : S.filter ((mmoToMHSMain x).toSimpleGraph.Adj (mhsMkT2_0 he hi)) ⊆
          {mhsMkT1 he (by omega : 0 < 2) hi} := by
        intro w hw
        simp only [Finset.mem_filter, ← mem_neighborFinset, hnbr, Finset.mem_insert,
          Finset.mem_singleton] at hw
        rcases hw.2 with rfl | rfl | rfl
        · exact Finset.mem_singleton_self _
        · exfalso
          have hmemF := (mhsForwardT1_mem_iff hx dir he (by omega : 1 < 2) hi).mp
            (hnot_t1_tri (by omega) hw.1)
          rcases hmemF with ⟨h0, _⟩ | ⟨_, hF⟩
          · omega
          · exact Bool.noConfusion (hdir_true.symm.trans hF)
        · exact absurd hw.1 hnotin_tri
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _) |>.trans_lt (by omega)
    · have hsub : S.filter ((mmoToMHSMain x).toSimpleGraph.Adj (mhsMkT2_0 he hi)) ⊆
          {mhsMkT1 he (by omega : 1 < 2) hi} := by
        intro w hw
        simp only [Finset.mem_filter, ← mem_neighborFinset, hnbr, Finset.mem_insert,
          Finset.mem_singleton] at hw
        rcases hw.2 with rfl | rfl | rfl
        · exfalso
          have hmemF := (mhsForwardT1_mem_iff hx dir he (by omega : 0 < 2) hi).mp
            (hnot_t1_tri (by omega) hw.1)
          rcases hmemF with ⟨_, hT⟩ | ⟨h1, _⟩
          · exact hdir_true hT
          · omega
        · exact Finset.mem_singleton_self _
        · exact absurd hw.1 hnotin_tri
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _) |>.trans_lt (by omega)
  · -- T2_1 vertex
    obtain ⟨hnbr, _, hth⟩ := mhs_t2_1_nbrs hx he hi
    rw [hth]
    have hnotin_tri : mhsMkTriA (mhsCore_mem_t2_1 he hi) (by omega : 0 < 1) ∉ S := by
      have hrgT := mhsVTri_range (z := mhsVT2 x eIdx 1 i)
        (by rw [mhsTriCap_def]; omega : 0 < mhsTriCap x)
      exact mhs_not_mem_S_of_offTri hx (by simp only [mhsMkTriA_def]; omega)
    have hnot_t1_tri : ∀ {s i' : ℕ} (hs : s < 2) (hi' : i' < ((mhsEdges x)[eIdx]'he).2),
        mhsMkT1 he hs hi' ∈ S → mhsMkT1 he hs hi' ∈ mhsForwardT1 x hx dir := by
      intro s i' hs hi' hwS
      have hrg1 := mhsVT1_range he hs (hi'.trans (mhsEdges_props hx he).2.2.2.2.2.1)
      simp only [S, Finset.mem_union] at hwS
      rcases hwS with ((hw1 | hw1) | hw1) | hw1
      · have hlt := mhsSetOrig_lt hw1; simp only [mhsMkT1_def] at hlt; omega
      · have hlt := mhsSetPend_range hw1; simp only [mhsMkT1_def] at hlt; omega
      · have hlt := mhsSetT2_range hx hw1; simp only [mhsMkT1_def] at hlt; omega
      · exact hw1
    by_cases hdir_true :
        dir (x.finGraphIso ⟨((mhsEdges x)[eIdx]'he).1.1, (mhsEdges_props hx he).1⟩)
          (x.finGraphIso ⟨((mhsEdges x)[eIdx]'he).1.2, (mhsEdges_props hx he).2.1⟩) = true
    · have hsub : S.filter ((mmoToMHSMain x).toSimpleGraph.Adj (mhsMkT2_1 he hi)) ⊆
          {mhsMkT1 he (by omega : 0 < 2) (i := i) (by omega)} := by
        intro w hw
        simp only [Finset.mem_filter, ← mem_neighborFinset, hnbr, Finset.mem_insert,
          Finset.mem_singleton] at hw
        rcases hw.2 with rfl | rfl | rfl
        · exact Finset.mem_singleton_self _
        · exfalso
          have hmemF := (mhsForwardT1_mem_iff hx dir he (by omega : 1 < 2) (i := i + 1)
            (by omega)).mp (hnot_t1_tri (by omega) (by omega) hw.1)
          rcases hmemF with ⟨h0, _⟩ | ⟨_, hF⟩
          · omega
          · exact Bool.noConfusion (hdir_true.symm.trans hF)
        · exact absurd hw.1 hnotin_tri
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _) |>.trans_lt (by omega)
    · have hsub : S.filter ((mmoToMHSMain x).toSimpleGraph.Adj (mhsMkT2_1 he hi)) ⊆
          {mhsMkT1 he (by omega : 1 < 2) (i := i + 1) (by omega)} := by
        intro w hw
        simp only [Finset.mem_filter, ← mem_neighborFinset, hnbr, Finset.mem_insert,
          Finset.mem_singleton] at hw
        rcases hw.2 with rfl | rfl | rfl
        · exfalso
          have hmemF := (mhsForwardT1_mem_iff hx dir he (by omega : 0 < 2) (i := i)
            (by omega)).mp (hnot_t1_tri (by omega) (by omega) hw.1)
          rcases hmemF with ⟨_, hT⟩ | ⟨h1, _⟩
          · exact hdir_true hT
          · omega
        · exact Finset.mem_singleton_self _
        · exact absurd hw.1 hnotin_tri
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _) |>.trans_lt (by omega)
  · -- T2_2 vertex
    obtain ⟨hnbr, _, hth⟩ := mhs_t2_2_nbrs hx he hi
    rw [hth]
    have hnotin_tri : mhsMkTriA (mhsCore_mem_t2_2 he hi) (by omega : 0 < 1) ∉ S := by
      have hrgT := mhsVTri_range (z := mhsVT2 x eIdx 2 i)
        (by rw [mhsTriCap_def]; omega : 0 < mhsTriCap x)
      exact mhs_not_mem_S_of_offTri hx (by simp only [mhsMkTriA_def]; omega)
    have hnot_t1_tri : ∀ {s i' : ℕ} (hs : s < 2) (hi' : i' < ((mhsEdges x)[eIdx]'he).2),
        mhsMkT1 he hs hi' ∈ S → mhsMkT1 he hs hi' ∈ mhsForwardT1 x hx dir := by
      intro s i' hs hi' hwS
      have hrg1 := mhsVT1_range he hs (hi'.trans (mhsEdges_props hx he).2.2.2.2.2.1)
      simp only [S, Finset.mem_union] at hwS
      rcases hwS with ((hw1 | hw1) | hw1) | hw1
      · have hlt := mhsSetOrig_lt hw1; simp only [mhsMkT1_def] at hlt; omega
      · have hlt := mhsSetPend_range hw1; simp only [mhsMkT1_def] at hlt; omega
      · have hlt := mhsSetT2_range hx hw1; simp only [mhsMkT1_def] at hlt; omega
      · exact hw1
    by_cases hdir_true :
        dir (x.finGraphIso ⟨((mhsEdges x)[eIdx]'he).1.1, (mhsEdges_props hx he).1⟩)
          (x.finGraphIso ⟨((mhsEdges x)[eIdx]'he).1.2, (mhsEdges_props hx he).2.1⟩) = true
    · have hsub : S.filter ((mmoToMHSMain x).toSimpleGraph.Adj (mhsMkT2_2 he hi)) ⊆
          {mhsMkT1 he (by omega : 0 < 2) (i := i + 1) (by omega)} := by
        intro w hw
        simp only [Finset.mem_filter, ← mem_neighborFinset, hnbr, Finset.mem_insert,
          Finset.mem_singleton] at hw
        rcases hw.2 with rfl | rfl | rfl
        · exact Finset.mem_singleton_self _
        · exfalso
          have hmemF := (mhsForwardT1_mem_iff hx dir he (by omega : 1 < 2) (i := i)
            (by omega)).mp (hnot_t1_tri (by omega) (by omega) hw.1)
          rcases hmemF with ⟨h0, _⟩ | ⟨_, hF⟩
          · omega
          · exact Bool.noConfusion (hdir_true.symm.trans hF)
        · exact absurd hw.1 hnotin_tri
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _) |>.trans_lt (by omega)
    · have hsub : S.filter ((mmoToMHSMain x).toSimpleGraph.Adj (mhsMkT2_2 he hi)) ⊆
          {mhsMkT1 he (by omega : 1 < 2) (i := i) (by omega)} := by
        intro w hw
        simp only [Finset.mem_filter, ← mem_neighborFinset, hnbr, Finset.mem_insert,
          Finset.mem_singleton] at hw
        rcases hw.2 with rfl | rfl | rfl
        · exfalso
          have hmemF := (mhsForwardT1_mem_iff hx dir he (by omega : 0 < 2) (i := i + 1)
            (by omega)).mp (hnot_t1_tri (by omega) (by omega) hw.1)
          rcases hmemF with ⟨_, hT⟩ | ⟨h1, _⟩
          · exact hdir_true hT
          · omega
        · exact Finset.mem_singleton_self _
        · exact absurd hw.1 hnotin_tri
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _) |>.trans_lt (by omega)
  · -- TriA / TriB / TriC
    obtain ⟨hnbr, _, hth⟩ := mhs_triA_nbrs hx hzc ht
    rw [hth]
    have hnotin_bc : ∀ (v : MhsVert x), (v = mhsMkTriB hzc ht ∨ v = mhsMkTriC hzc ht) → v ∉ S := by
      intro w hw
      have htc := (mhsCoreWithTris_props hx hzc).2.1
      have hrgT := mhsVTri_range (z := z) (ht.trans htc)
      have hge : mhsOffTri x ≤ w.val := by
        rcases hw with rfl | rfl <;> [dsimp only [mhsMkTriB]; simp only [mhsMkTriC_def]] <;> omega
      exact mhs_not_mem_S_of_offTri hx hge
    have hsub : S.filter ((mmoToMHSMain x).toSimpleGraph.Adj (mhsMkTriA hzc ht)) ⊆
        {⟨z, mhsCore_vert_mem hzc⟩} := by
      intro w hw
      simp only [Finset.mem_filter, ← mem_neighborFinset, hnbr, Finset.mem_insert,
        Finset.mem_singleton] at hw
      rcases hw.2 with rfl | rfl | rfl
      · exact Finset.mem_singleton_self _
      · exact absurd hw.1 (hnotin_bc _ (Or.inl rfl))
      · exact absurd hw.1 (hnotin_bc _ (Or.inr rfl))
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _) |>.trans_lt (by omega)
  · obtain ⟨hnbr, _, hth⟩ := mhs_triB_nbrs hx hzc ht
    rw [hth]
    have hsub : S.filter ((mmoToMHSMain x).toSimpleGraph.Adj (mhsMkTriB hzc ht)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      simp only [Finset.mem_filter, ← mem_neighborFinset, hnbr, Finset.mem_insert,
        Finset.mem_singleton] at hw
      have htc := (mhsCoreWithTris_props hx hzc).2.1
      have hrgT := mhsVTri_range (z := z) (ht.trans htc)
      have hge : mhsOffTri x ≤ w.val := by
        rcases hw.2 with rfl | rfl <;> [dsimp only [mhsMkTriA]; simp only [mhsMkTriC_def]] <;> omega
      exact mhs_not_mem_S_of_offTri hx hge hw.1
    rw [hsub, Finset.card_empty]; omega
  · obtain ⟨hnbr, _, hth⟩ := mhs_triC_nbrs hx hzc ht
    rw [hth]
    have hsub : S.filter ((mmoToMHSMain x).toSimpleGraph.Adj (mhsMkTriC hzc ht)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      simp only [Finset.mem_filter, ← mem_neighborFinset, hnbr, Finset.mem_insert,
        Finset.mem_singleton] at hw
      have htc := (mhsCoreWithTris_props hx hzc).2.1
      have hrgT := mhsVTri_range (z := z) (ht.trans htc)
      have hge : mhsOffTri x ≤ w.val := by
        rcases hw.2 with rfl | rfl <;> [dsimp only [mhsMkTriA]; simp only [mhsMkTriB_def]] <;> omega
      exact mhs_not_mem_S_of_offTri hx hge hw.1
    rw [hsub, Finset.card_empty]; omega

lemma mhs_no_tri_in_harmless {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights)
    {S : Finset (MhsVert x)}
    (hS : IsHarmlessSet (mmoToMHSMain x).toSimpleGraph
      (majorityThreshold (mmoToMHSMain x).toSimpleGraph) S)
    {z tc tIdx : ℕ} (hzc : (z, tc) ∈ mhsCoreWithTris x) (ht : tIdx < tc) :
    mhsMkTriA hzc ht ∉ S ∧ mhsMkTriB hzc ht ∉ S ∧ mhsMkTriC hzc ht ∉ S := by
  classical
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨hnbr, _, hth⟩ := mhs_triB_nbrs hx hzc ht
    have hlt := hS (mhsMkTriB hzc ht)
    rw [hth, degIn_eq_card_filter] at hlt
    have hpos : 0 < (S.filter ((mmoToMHSMain x).toSimpleGraph.Adj (mhsMkTriB hzc ht))).card :=
      Finset.card_pos.mpr ⟨mhsMkTriA hzc ht, Finset.mem_filter.mpr
        ⟨h, (mem_neighborFinset _ _ _).mp (hnbr ▸ by simp)⟩⟩
    omega
  · obtain ⟨hnbr, _, hth⟩ := mhs_triC_nbrs hx hzc ht
    have hlt := hS (mhsMkTriC hzc ht)
    rw [hth, degIn_eq_card_filter] at hlt
    have hpos : 0 < (S.filter ((mmoToMHSMain x).toSimpleGraph.Adj (mhsMkTriC hzc ht))).card :=
      Finset.card_pos.mpr ⟨mhsMkTriB hzc ht, Finset.mem_filter.mpr
        ⟨h, (mem_neighborFinset _ _ _).mp (hnbr ▸ by simp)⟩⟩
    omega
  · obtain ⟨hnbr, _, hth⟩ := mhs_triB_nbrs hx hzc ht
    have hlt := hS (mhsMkTriB hzc ht)
    rw [hth, degIn_eq_card_filter] at hlt
    have hpos : 0 < (S.filter ((mmoToMHSMain x).toSimpleGraph.Adj (mhsMkTriB hzc ht))).card :=
      Finset.card_pos.mpr ⟨mhsMkTriC hzc ht, Finset.mem_filter.mpr
        ⟨h, (mem_neighborFinset _ _ _).mp (hnbr ▸ by simp)⟩⟩
    omega

lemma mem_of_mmoToMHSMain {x : MinMaxOutdegreeInstance} (hx : x.ValidWeights)
    (hmem : mmoToMHSMain x ∈ MajorityHarmlessSet) : x ∈ MinMaxOutdegree := by
  classical
  obtain ⟨S, hS, hk⟩ := hmem
  have ht1 : mhsOffT1 x ≤ mhsOffT2 x := Nat.le_add_right _ _
  have ht2 : mhsOffT2 x ≤ mhsOffPend x := Nat.le_add_right _ _
  have htp : mhsOffPend x ≤ mhsOffTri x := Nat.le_add_right _ _
  have hlt_tri : ∀ v ∈ S, v.val < mhsOffTri x := by
    intro v hvS
    rcases mhsVert_cases hx v with
      ⟨u, hu, rfl⟩ | ⟨u, hu, h4, j, hj, rfl⟩ | ⟨eIdx, he, side, hs, i, hi, rfl⟩ |
      ⟨eIdx, he, i, hi, rfl⟩ | ⟨eIdx, he, i, hi, rfl⟩ | ⟨eIdx, he, i, hi, rfl⟩ |
      ⟨z, tc, hzc, tIdx, ht, rfl | rfl | rfl⟩
    · have := mhsVOrig_lt hu; simp only [mhsMkOrig_def]; omega
    · have hjm : j < mhsDMax x := by have := mhsDw_lt_dMax x u; omega
      exact (mhsVPend_range hu hjm).2
    · exact (mhsVT1_range he hs (hi.trans (mhsEdges_props hx he).2.2.2.2.2.1)).2.trans_le
        (ht2.trans htp)
    · exact (mhsVT2_range he (by omega)
        (hi.trans (mhsEdges_props hx he).2.2.2.2.2.1)).2.trans_le htp
    · exact (mhsVT2_range he (by omega)
        ((by omega : i < (mhsEdges x)[eIdx].2).trans
          (mhsEdges_props hx he).2.2.2.2.2.1)).2.trans_le htp
    · exact (mhsVT2_range he (by omega)
        ((by omega : i < (mhsEdges x)[eIdx].2).trans
          (mhsEdges_props hx he).2.2.2.2.2.1)).2.trans_le htp
    · exact absurd hvS (mhs_no_tri_in_harmless hx hS hzc ht).1
    · exact absurd hvS (mhs_no_tri_in_harmless hx hS hzc ht).2.1
    · exact absurd hvS (mhs_no_tri_in_harmless hx hS hzc ht).2.2
  let SOrig := S.filter fun v => decide (v.val < mhsOffT1 x)
  let ST1 := S.filter fun v => decide (mhsOffT1 x ≤ v.val ∧ v.val < mhsOffT2 x)
  let ST2 := S.filter fun v => decide (mhsOffT2 x ≤ v.val ∧ v.val < mhsOffPend x)
  let SPend := S.filter fun v => decide (mhsOffPend x ≤ v.val ∧ v.val < mhsOffTri x)
  have hS_union : S = SOrig ∪ ST1 ∪ ST2 ∪ SPend := by
    ext v
    simp only [SOrig, ST1, ST2, SPend, Finset.mem_union, Finset.mem_filter, decide_eq_true_eq]
    constructor
    · intro hv
      have hlt := hlt_tri v hv
      by_cases h1 : v.val < mhsOffT1 x
      · exact Or.inl (Or.inl (Or.inl ⟨hv, h1⟩))
      · by_cases h2 : v.val < mhsOffT2 x
        · exact Or.inl (Or.inl (Or.inr ⟨hv, by omega⟩))
        · by_cases h3 : v.val < mhsOffPend x
          · exact Or.inl (Or.inr ⟨hv, by omega⟩)
          · exact Or.inr ⟨hv, by omega⟩
    · rintro (((h | h) | h) | h) <;> exact h.1
  have hd1 : Disjoint SOrig ST1 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [SOrig, ST1, Finset.mem_filter, decide_eq_true_eq] at h1 h2; omega
  have hd2 : Disjoint (SOrig ∪ ST1) ST2 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [SOrig, ST1, ST2, Finset.mem_union, Finset.mem_filter, decide_eq_true_eq] at h1 h2
    rcases h1 with h1 | h1 <;> omega
  have hd3 : Disjoint (SOrig ∪ ST1 ∪ ST2) SPend := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [SOrig, ST1, ST2, SPend, Finset.mem_union, Finset.mem_filter,
      decide_eq_true_eq] at h1 h2
    rcases h1 with (h1 | h1) | h1 <;> omega
  have hS_card : S.card = SOrig.card + ST1.card + ST2.card + SPend.card := by
    rw [hS_union, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
      Finset.card_union_of_disjoint hd1]
  have hOrig_sub : SOrig ⊆ mhsSetOrig x := by
    intro v hv
    simp only [SOrig, Finset.mem_filter, decide_eq_true_eq] at hv
    rcases mhsVert_cases hx v with
      ⟨u, hu, rfl⟩ | ⟨u, hu, h4, j, hj, rfl⟩ | ⟨eIdx, he, side, hs, i, hi, rfl⟩ |
      ⟨eIdx, he, i, hi, rfl⟩ | ⟨eIdx, he, i, hi, rfl⟩ | ⟨eIdx, he, i, hi, rfl⟩ |
      ⟨z, tc, hzc, tIdx, ht, rfl | rfl | rfl⟩
    · rw [mhsSetOrig_def]; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨u, hu⟩, rfl⟩
    · have := mhsVPend_range (j := j) hu (by have := mhsDw_lt_dMax x u; omega)
      simp only [mhsMkPend_def] at hv; omega
    · have := mhsVT1_range he hs (hi.trans (mhsEdges_props hx he).2.2.2.2.2.1)
      simp only [mhsMkT1_def] at hv; omega
    · have := mhsVT2_range (kind := 0) he (by omega)
        (hi.trans (mhsEdges_props hx he).2.2.2.2.2.1)
      simp only [mhsMkT2_0_def] at hv; omega
    · have := mhsVT2_range (kind := 1) he (by omega)
        ((by omega : i < (mhsEdges x)[eIdx].2).trans (mhsEdges_props hx he).2.2.2.2.2.1)
      simp only [mhsMkT2_1_def] at hv; omega
    · have := mhsVT2_range (kind := 2) he (by omega)
        ((by omega : i < (mhsEdges x)[eIdx].2).trans (mhsEdges_props hx he).2.2.2.2.2.1)
      simp only [mhsMkT2_2_def] at hv; omega
    · exact absurd hv.1 (mhs_no_tri_in_harmless hx hS hzc ht).1
    · exact absurd hv.1 (mhs_no_tri_in_harmless hx hS hzc ht).2.1
    · exact absurd hv.1 (mhs_no_tri_in_harmless hx hS hzc ht).2.2
  have hPend_sub : SPend ⊆ mhsSetPend x := by
    intro v hv
    simp only [SPend, Finset.mem_filter, decide_eq_true_eq] at hv
    rcases mhsVert_cases hx v with
      ⟨u, hu, rfl⟩ | ⟨u, hu, h4, j, hj, rfl⟩ | ⟨eIdx, he, side, hs, i, hi, rfl⟩ |
      ⟨eIdx, he, i, hi, rfl⟩ | ⟨eIdx, he, i, hi, rfl⟩ | ⟨eIdx, he, i, hi, rfl⟩ |
      ⟨z, tc, hzc, tIdx, ht, rfl | rfl | rfl⟩
    · have := mhsVOrig_lt hu; simp only [mhsMkOrig_def] at hv; omega
    · rw [mhsSetPend_def]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨⟨u, hu⟩, ?_⟩
      rw [mhsOrigPendNbrs_def]
      simp only [h4, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨j, hj⟩, rfl⟩
    · have := mhsVT1_range he hs (hi.trans (mhsEdges_props hx he).2.2.2.2.2.1)
      simp only [mhsMkT1_def] at hv; omega
    · have := mhsVT2_range (kind := 0) he (by omega)
        (hi.trans (mhsEdges_props hx he).2.2.2.2.2.1)
      simp only [mhsMkT2_0_def] at hv; omega
    · have := mhsVT2_range (kind := 1) he (by omega)
        ((by omega : i < (mhsEdges x)[eIdx].2).trans (mhsEdges_props hx he).2.2.2.2.2.1)
      simp only [mhsMkT2_1_def] at hv; omega
    · have := mhsVT2_range (kind := 2) he (by omega)
        ((by omega : i < (mhsEdges x)[eIdx].2).trans (mhsEdges_props hx he).2.2.2.2.2.1)
      simp only [mhsMkT2_2_def] at hv; omega
    · exact absurd hv.1 (mhs_no_tri_in_harmless hx hS hzc ht).1
    · exact absurd hv.1 (mhs_no_tri_in_harmless hx hS hzc ht).2.1
    · exact absurd hv.1 (mhs_no_tri_in_harmless hx hS hzc ht).2.2
  have hT2_sub : ST2 ⊆ mhsSetT2 x := by
    intro v hv
    simp only [ST2, Finset.mem_filter, decide_eq_true_eq] at hv
    rcases mhsVert_cases hx v with
      ⟨u, hu, rfl⟩ | ⟨u, hu, h4, j, hj, rfl⟩ | ⟨eIdx, he, side, hs, i, hi, rfl⟩ |
      ⟨eIdx, he, i, hi, rfl⟩ | ⟨eIdx, he, i, hi, rfl⟩ | ⟨eIdx, he, i, hi, rfl⟩ |
      ⟨z, tc, hzc, tIdx, ht, rfl | rfl | rfl⟩
    · have := mhsVOrig_lt hu; simp only [mhsMkOrig_def] at hv; omega
    · have := mhsVPend_range (j := j) hu (by have := mhsDw_lt_dMax x u; omega)
      simp only [mhsMkPend_def] at hv; omega
    · have := mhsVT1_range he hs (hi.trans (mhsEdges_props hx he).2.2.2.2.2.1)
      simp only [mhsMkT1_def] at hv; omega
    · simp only [mhsSetT2_def, Finset.mem_biUnion, Finset.mem_univ, true_and,
        mhsSetT2Edge_def, Finset.mem_union, Finset.mem_image]
      exact ⟨⟨eIdx, he⟩, Or.inl (Or.inl ⟨⟨i, hi⟩, rfl⟩)⟩
    · simp only [mhsSetT2_def, Finset.mem_biUnion, Finset.mem_univ, true_and,
        mhsSetT2Edge_def, Finset.mem_union, Finset.mem_image]
      exact ⟨⟨eIdx, he⟩, Or.inl (Or.inr ⟨⟨i, by dsimp only; omega⟩, rfl⟩)⟩
    · simp only [mhsSetT2_def, Finset.mem_biUnion, Finset.mem_univ, true_and,
        mhsSetT2Edge_def, Finset.mem_union, Finset.mem_image]
      exact ⟨⟨eIdx, he⟩, Or.inr ⟨⟨i, by dsimp only; omega⟩, rfl⟩⟩
    · exact absurd hv.1 (mhs_no_tri_in_harmless hx hS hzc ht).1
    · exact absurd hv.1 (mhs_no_tri_in_harmless hx hS hzc ht).2.1
    · exact absurd hv.1 (mhs_no_tri_in_harmless hx hS hzc ht).2.2
  have hT1_not_both : ∀ {eIdx i : ℕ} (he : eIdx < (mhsEdges x).length)
      (hi : i < ((mhsEdges x)[eIdx]'he).2),
      ¬ (mhsMkT1 he (by omega : 0 < 2) hi ∈ S ∧ mhsMkT1 he (by omega : 1 < 2) hi ∈ S) := by
    intro eIdx i he hi ⟨h0, h1⟩
    obtain ⟨hnbr, _, hth⟩ := mhs_t2_0_nbrs hx he hi
    have hlt := hS (mhsMkT2_0 he hi)
    rw [hth, degIn_eq_card_filter] at hlt
    have hsub : {mhsMkT1 he (by omega : 0 < 2) hi, mhsMkT1 he (by omega : 1 < 2) hi} ⊆
        S.filter ((mmoToMHSMain x).toSimpleGraph.Adj (mhsMkT2_0 he hi)) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨h0, (mem_neighborFinset _ _ _).mp (hnbr ▸ by simp)⟩
      · exact Finset.mem_filter.mpr ⟨h1, (mem_neighborFinset _ _ _).mp (hnbr ▸ by simp)⟩
    have hne : mhsMkT1 he (by omega : 0 < 2) hi ≠ mhsMkT1 he (by omega : 1 < 2) hi := by
      intro heq
      have hveq := congrArg Subtype.val heq
      have hw := (mhsEdges_props hx he).2.2.2.2.2.1
      simp only [mhsMkT1_def] at hveq
      have hs := (mhsVT1_inj (by omega) (by omega) (hi.trans hw) (hi.trans hw) hveq).2.1
      omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hc
    omega
  let key : MhsVert x → ℕ × ℕ := fun v =>
    let q := (v.val - mhsOffT1 x) / mhsWMax x
    (q / 2, (v.val - mhsOffT1 x) % mhsWMax x)
  have hkey_eval : ∀ {eIdx side i : ℕ} (he : eIdx < (mhsEdges x).length) (hs : side < 2)
      (hi : i < ((mhsEdges x)[eIdx]'he).2), key (mhsMkT1 he hs hi) = (eIdx, i) := by
    intro eIdx side i he hs hi
    have hw := (mhsEdges_props hx he).2.2.2.2.2.1
    have hiw : i < mhsWMax x := hi.trans hw
    have hwpos : 0 < mhsWMax x := Nat.zero_lt_of_lt hiw
    have hsub : (mhsMkT1 he hs hi).val - mhsOffT1 x = (eIdx * 2 + side) * mhsWMax x + i := by
      simp only [mhsMkT1_def, mhsVT1_def]; omega
    have hq : ((mhsMkT1 he hs hi).val - mhsOffT1 x) / mhsWMax x = eIdx * 2 + side := by
      rw [hsub, mul_comm (eIdx * 2 + side) (mhsWMax x), Nat.mul_add_div hwpos,
        Nat.div_eq_of_lt hiw, Nat.add_zero]
    have hr : ((mhsMkT1 he hs hi).val - mhsOffT1 x) % mhsWMax x = i := by
      rw [hsub, mul_comm (eIdx * 2 + side) (mhsWMax x), Nat.mul_add_mod, Nat.mod_eq_of_lt hiw]
    dsimp only [key]
    rw [hq, hr, show (eIdx * 2 + side) / 2 = eIdx by omega]
  have hST1_unpack : ∀ v ∈ ST1,
      ∃ (eIdx : ℕ) (he : eIdx < (mhsEdges x).length) (side : ℕ) (hs : side < 2)
        (i : ℕ) (hi : i < ((mhsEdges x)[eIdx]'he).2), v = mhsMkT1 he hs hi := by
    intro v hv
    simp only [ST1, Finset.mem_filter, decide_eq_true_eq] at hv
    rcases mhsVert_cases hx v with
      ⟨u, hu, rfl⟩ | ⟨u, hu, h4, j, hj, rfl⟩ | ⟨eIdx, he, side, hs, i, hi, rfl⟩ |
      ⟨eIdx, he, i, hi, rfl⟩ | ⟨eIdx, he, i, hi, rfl⟩ | ⟨eIdx, he, i, hi, rfl⟩ |
      ⟨z, tc, hzc, tIdx, ht, rfl | rfl | rfl⟩
    · have := mhsVOrig_lt hu; simp only [mhsMkOrig_def] at hv; omega
    · have := mhsVPend_range (j := j) hu (by have := mhsDw_lt_dMax x u; omega)
      simp only [mhsMkPend_def] at hv; omega
    · exact ⟨eIdx, he, side, hs, i, hi, rfl⟩
    · have := mhsVT2_range (kind := 0) he (by omega)
        (hi.trans (mhsEdges_props hx he).2.2.2.2.2.1)
      simp only [mhsMkT2_0_def] at hv; omega
    · have := mhsVT2_range (kind := 1) he (by omega)
        ((by omega : i < (mhsEdges x)[eIdx].2).trans (mhsEdges_props hx he).2.2.2.2.2.1)
      simp only [mhsMkT2_1_def] at hv; omega
    · have := mhsVT2_range (kind := 2) he (by omega)
        ((by omega : i < (mhsEdges x)[eIdx].2).trans (mhsEdges_props hx he).2.2.2.2.2.1)
      simp only [mhsMkT2_2_def] at hv; omega
    · exact absurd hv.1 (mhs_no_tri_in_harmless hx hS hzc ht).1
    · exact absurd hv.1 (mhs_no_tri_in_harmless hx hS hzc ht).2.1
    · exact absurd hv.1 (mhs_no_tri_in_harmless hx hS hzc ht).2.2
  have hkey_inj : Set.InjOn key (ST1 : Finset (MhsVert x)) := by
    intro v1 hv1 v2 hv2 heq
    rw [Finset.mem_coe] at hv1 hv2
    obtain ⟨e1, he1, s1, hs1, i1, hi1, rfl⟩ := hST1_unpack v1 hv1
    obtain ⟨e2, he2, s2, hs2, i2, hi2, rfl⟩ := hST1_unpack v2 hv2
    rw [hkey_eval he1 hs1 hi1, hkey_eval he2 hs2 hi2] at heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have hv1S : mhsMkT1 he1 hs1 hi1 ∈ S := (Finset.mem_filter.mp hv1).1
    have hv2S : mhsMkT1 he1 hs2 hi1 ∈ S := (Finset.mem_filter.mp hv2).1
    rcases (by omega : s1 = 0 ∨ s1 = 1) with rfl | rfl <;>
        rcases (by omega : s2 = 0 ∨ s2 = 1) with rfl | rfl
    · rfl
    · exact False.elim (hT1_not_both he1 hi1 ⟨hv1S, hv2S⟩)
    · exact False.elim (hT1_not_both he1 hi1 ⟨hv2S, hv1S⟩)
    · rfl
  have hkey_sub : ST1.image key ⊆ mhsT1IdxSet x := by
    intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨v, hv, rfl⟩ := hp
    obtain ⟨eIdx, he, side, hs, i, hi, rfl⟩ := hST1_unpack v hv
    rw [hkey_eval he hs hi]
    rw [mhsT1IdxSet_def]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨⟨eIdx, he⟩, ⟨i, hi⟩, rfl⟩
  have hOrig_le : SOrig.card ≤ x.graph.distinctVertices.length :=
    (Finset.card_le_card hOrig_sub).trans_eq (mhsSetOrig_card x)
  have hPend_le : SPend.card ≤ (List.range x.graph.distinctVertices.length).foldl (fun acc u =>
      let dw := mhsDw x u
      acc + if decide (2 * (x.r + 1) < dw) then dw - x.r else 0) 0 :=
    (Finset.card_le_card hPend_sub).trans_eq (mhsSetPend_card x)
  have hT2_le : ST2.card ≤ (mhsEdges x).foldl (fun acc p => acc + (3 * p.2 - 2)) 0 :=
    (Finset.card_le_card hT2_sub).trans_eq (mhsSetT2_card hx)
  have hT1_le : ST1.card ≤ (mhsEdges x).foldl (fun acc p => acc + p.2) 0 := by
    calc ST1.card = (ST1.image key).card := (Finset.card_image_of_injOn hkey_inj).symm
      _ ≤ (mhsT1IdxSet x).card := Finset.card_le_card hkey_sub
      _ = (mhsEdges x).foldl (fun acc p => acc + p.2) 0 := mhsT1IdxSet_card x
  have hTarget_le : SOrig.card + ST1.card + ST2.card + SPend.card ≤ mhsMainTarget x := by
    rw [mhsMainTarget_def]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hOrig_le hT1_le) hT2_le) hPend_le
  have hTarget_eq : mhsMainTarget x = SOrig.card + ST1.card + ST2.card + SPend.card := by
    rw [hS_card] at hk
    exact le_antisymm hk hTarget_le
  have hmhs_eq : mhsMainTarget x =
      x.graph.distinctVertices.length + (mhsEdges x).foldl (fun acc p => acc + p.2) 0 +
      (mhsEdges x).foldl (fun acc p => acc + (3 * p.2 - 2)) 0 +
      (List.range x.graph.distinctVertices.length).foldl (fun acc u =>
        let dw := mhsDw x u
        acc + if decide (2 * (x.r + 1) < dw) then dw - x.r else 0) 0 := rfl
  have hPend_eq : SPend = mhsSetPend x := by
    refine Finset.eq_of_subset_of_card_le hPend_sub ?_
    rw [mhsSetPend_card x]
    rw [hmhs_eq] at hTarget_eq
    omega
  have hKey_eq : ST1.image key = mhsT1IdxSet x := by
    refine Finset.eq_of_subset_of_card_le hkey_sub ?_
    rw [mhsT1IdxSet_card x, Finset.card_image_of_injOn hkey_inj]
    rw [hmhs_eq] at hTarget_eq
    omega
  have hT1_exists : ∀ {eIdx i : ℕ} (he : eIdx < (mhsEdges x).length)
      (hi : i < ((mhsEdges x)[eIdx]'he).2),
      mhsMkT1 he (by omega : 0 < 2) hi ∈ S ∨ mhsMkT1 he (by omega : 1 < 2) hi ∈ S := by
    intro eIdx i he hi
    have him : (eIdx, i) ∈ ST1.image key := by
      rw [hKey_eq]
      rw [mhsT1IdxSet_def]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨⟨eIdx, he⟩, ⟨i, hi⟩, rfl⟩
    simp only [Finset.mem_image] at him
    obtain ⟨v, hv, hkv⟩ := him
    obtain ⟨e', he', s', hs', i', hi', rfl⟩ := hST1_unpack v hv
    rw [hkey_eval he' hs' hi'] at hkv
    simp only [Prod.mk.injEq] at hkv
    obtain ⟨rfl, rfl⟩ := hkv
    have hvS : mhsMkT1 he' hs' hi' ∈ S := (Finset.mem_filter.mp hv).1
    rcases (by omega : s' = 0 ∨ s' = 1) with rfl | rfl
    · exact Or.inl hvS
    · exact Or.inr hvS
  have hT1_uniform : ∀ {eIdx : ℕ} (he : eIdx < (mhsEdges x).length)
      {i : ℕ} (hi : i < ((mhsEdges x)[eIdx]'he).2),
      let hw0 : 0 < ((mhsEdges x)[eIdx]'he).2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
      mhsMkT1 he (by omega : 0 < 2) hi ∈ S ↔ mhsMkT1 he (by omega : 0 < 2) hw0 ∈ S := by
    intro eIdx he i
    induction i with
    | zero => intro hi; rfl
    | succ i ih =>
      intro hi
      have hw0 : 0 < ((mhsEdges x)[eIdx]'he).2 := by omega
      have hprev : i < ((mhsEdges x)[eIdx]'he).2 := by omega
      have hiff := ih hprev
      have hstep : mhsMkT1 he (by omega : 0 < 2) hi ∈ S ↔
          mhsMkT1 he (by omega : 0 < 2) hprev ∈ S := by
        constructor
        · intro hsucc0
          rcases hT1_exists he hprev with h0 | h1
          · exact h0
          · exfalso
            obtain ⟨hnbr, _, hth⟩ := mhs_t2_2_nbrs hx he hi
            have hlt := hS (mhsMkT2_2 he hi)
            rw [hth, degIn_eq_card_filter] at hlt
            have hsub : {mhsMkT1 he (by omega : 0 < 2) (i := i + 1) hi,
                mhsMkT1 he (by omega : 1 < 2) (i := i) hprev} ⊆
                S.filter ((mmoToMHSMain x).toSimpleGraph.Adj (mhsMkT2_2 he hi)) := by
              intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hsucc0, (mem_neighborFinset _ _ _).mp (hnbr ▸ by simp)⟩
              · exact Finset.mem_filter.mpr ⟨h1, (mem_neighborFinset _ _ _).mp (hnbr ▸ by simp)⟩
            have hne : mhsMkT1 he (by omega : 0 < 2) (i := i + 1) hi ≠
                mhsMkT1 he (by omega : 1 < 2) (i := i) hprev := by
              intro heq
              have hveq := congrArg Subtype.val heq
              have hwm := (mhsEdges_props hx he).2.2.2.2.2.1
              simp only [mhsMkT1_def] at hveq
              have hs := (mhsVT1_inj (by omega) (by omega) (hi.trans hwm)
                (hprev.trans hwm) hveq).2.1
              omega
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair hne] at hc
            omega
        · intro hi0
          rcases hT1_exists he hi with h0 | h1
          · exact h0
          · exfalso
            obtain ⟨hnbr, _, hth⟩ := mhs_t2_1_nbrs hx he hi
            have hlt := hS (mhsMkT2_1 he hi)
            rw [hth, degIn_eq_card_filter] at hlt
            have hsub : {mhsMkT1 he (by omega : 0 < 2) (i := i) hprev,
                mhsMkT1 he (by omega : 1 < 2) (i := i + 1) hi} ⊆
                S.filter ((mmoToMHSMain x).toSimpleGraph.Adj (mhsMkT2_1 he hi)) := by
              intro w hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hi0, (mem_neighborFinset _ _ _).mp (hnbr ▸ by simp)⟩
              · exact Finset.mem_filter.mpr ⟨h1, (mem_neighborFinset _ _ _).mp (hnbr ▸ by simp)⟩
            have hne : mhsMkT1 he (by omega : 0 < 2) (i := i) hprev ≠
                mhsMkT1 he (by omega : 1 < 2) (i := i + 1) hi := by
              intro heq
              have hveq := congrArg Subtype.val heq
              have hwm := (mhsEdges_props hx he).2.2.2.2.2.1
              simp only [mhsMkT1_def] at hveq
              have hs := (mhsVT1_inj (by omega) (by omega) (hprev.trans hwm)
                (hi.trans hwm) hveq).2.1
              omega
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair hne] at hc
            omega
      exact hstep.trans hiff
  let fdir : Fin x.graph.distinctVertices.length → Fin x.graph.distinctVertices.length → Bool :=
    fun u v =>
      if h : x.finGraph.Adj u v then
        if huv : u.val < v.val then
          let eIdx := Classical.choose (mhsEdges_exists_idx h huv)
          let hspec := Classical.choose_spec (mhsEdges_exists_idx h huv)
          let he : eIdx < (mhsEdges x).length := hspec.1
          let hw0 : 0 < ((mhsEdges x)[eIdx]'he).2 := (mhsEdges_props hx he).2.2.2.2.1
          decide (mhsMkT1 he (by omega : 0 < 2) hw0 ∈ S)
        else
          let hvu : v.val < u.val :=
            Nat.lt_of_le_of_ne (Nat.le_of_not_lt huv) (fun heq => h.ne (Fin.ext heq.symm))
          let eIdx := Classical.choose (mhsEdges_exists_idx h.symm hvu)
          let hspec := Classical.choose_spec (mhsEdges_exists_idx h.symm hvu)
          let he : eIdx < (mhsEdges x).length := hspec.1
          let hw0 : 0 < ((mhsEdges x)[eIdx]'he).2 := (mhsEdges_props hx he).2.2.2.2.1
          !decide (mhsMkT1 he (by omega : 0 < 2) hw0 ∈ S)
      else false
  have hfdir_comm : ∀ u v : Fin x.graph.distinctVertices.length,
      x.finGraph.Adj u v → fdir u v = !fdir v u := by
    intro u v hadj
    dsimp only [fdir]
    simp only [hadj, hadj.symm, ↓reduceDIte]
    by_cases huv : u.val < v.val
    · have hvu : ¬ v.val < u.val := by omega
      simp only [huv, hvu, ↓reduceDIte, Bool.not_not]
    · have hvu : v.val < u.val :=
        Nat.lt_of_le_of_ne (Nat.le_of_not_lt huv) (fun heq => hadj.ne (Fin.ext heq.symm))
      simp only [huv, hvu, ↓reduceDIte]
  have hfdir_edge : ∀ {eIdx : ℕ} (he : eIdx < (mhsEdges x).length),
      let p := (mhsEdges x)[eIdx]'he
      let hp := mhsEdges_props hx he
      let uFin : Fin x.graph.distinctVertices.length := ⟨p.1.1, hp.1⟩
      let vFin : Fin x.graph.distinctVertices.length := ⟨p.1.2, hp.2.1⟩
      fdir uFin vFin = decide (mhsMkT1 he (by omega : 0 < 2) hp.2.2.2.2.1 ∈ S) := by
    intro eIdx he p hp uFin vFin
    obtain ⟨hu', hv', hadj, _⟩ := hp.2.2.2.1
    have hadj' : x.finGraph.Adj uFin vFin := hadj
    have huv : uFin.val < vFin.val := hp.2.2.1
    dsimp only [fdir]
    simp only [hadj', huv, ↓reduceDIte]
    have hidx : Classical.choose (mhsEdges_exists_idx hadj' huv) = eIdx := by
      have hsp := (Classical.choose_spec (mhsEdges_exists_idx hadj' huv)).2
      exact mhsEdges_find_iff hx (Classical.choose_spec (mhsEdges_exists_idx hadj' huv)).1 he
        (by rw [hsp])
    simp only [hidx]
  let dir : {v // v ∈ x.graph.vertices} → {v // v ∈ x.graph.vertices} → Bool :=
    fun u v => fdir (x.finGraphIso.symm u) (x.finGraphIso.symm v)
  refine ⟨hx, dir, ?_, ?_⟩
  · intro u v hadj
    exact hfdir_comm _ _ (x.finGraphIso.symm.map_adj_iff.mpr hadj)
  · intro uV
    let uFin := x.finGraphIso.symm uV
    have hu : uFin.val < x.graph.distinctVertices.length := uFin.isLt
    obtain ⟨hnbr, _, hth⟩ := mhs_orig_nbrs hx hu
    have hltS := hS (mhsMkOrig hu)
    rw [hth, degIn_eq_card_filter] at hltS
    have hpend_eq_nbrs : mhsOrigPendNbrs hu ⊆ S := by
      intro w hw
      have hwP : w ∈ mhsSetPend x := by
        rw [mhsSetPend_def]
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨⟨uFin.val, hu⟩, hw⟩
      rw [← hPend_eq] at hwP
      exact (Finset.mem_filter.mp hwP).1
    have hpend_in_filt : mhsOrigPendNbrs hu ⊆
        S.filter ((mmoToMHSMain x).toSimpleGraph.Adj (mhsMkOrig hu)) := by
      intro w hw
      exact Finset.mem_filter.mpr ⟨hpend_eq_nbrs hw, (mem_neighborFinset _ _ _).mp
        (hnbr ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hw))⟩
    have ht1_in_filt : S ∩ mhsOrigT1Nbrs x uFin.val ⊆
        S.filter ((mmoToMHSMain x).toSimpleGraph.Adj (mhsMkOrig hu)) := by
      intro w hw
      obtain ⟨hwS, hwN⟩ := Finset.mem_inter.mp hw
      exact Finset.mem_filter.mpr ⟨hwS, (mem_neighborFinset _ _ _).mp
        (hnbr ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hwN))⟩
    have hdisj_pt : Disjoint (S ∩ mhsOrigT1Nbrs x uFin.val) (mhsOrigPendNbrs hu) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      have h1' := (Finset.mem_inter.mp h1).2
      rw [mem_mhsOrigT1Nbrs_iff hx] at h1'
      rw [mhsOrigPendNbrs_def] at h2
      by_cases h4 : 2 * (x.r + 1) < mhsDw x uFin.val
      · simp only [h4, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and] at h2
        obtain ⟨j, rfl⟩ := h2
        have hrgp := mhsVPend_range (j := j.val) hu (by have := mhsDw_lt_dMax x uFin.val; omega)
        obtain ⟨eIdx, he, i, hi, ⟨_, hwe⟩ | ⟨_, hwe⟩⟩ := h1'
        · have := mhsVT1_range (side := 0) he (by omega)
            (hi.trans (mhsEdges_props hx he).2.2.2.2.2.1)
          have hveq := congrArg Subtype.val hwe
          simp only [mhsMkPend_def, mhsMkT1_def] at hveq; omega
        · have := mhsVT1_range (side := 1) he (by omega)
            (hi.trans (mhsEdges_props hx he).2.2.2.2.2.1)
          have hveq := congrArg Subtype.val hwe
          simp only [mhsMkPend_def, mhsMkT1_def] at hveq; omega
      · simp only [h4, ↓reduceDIte, Finset.notMem_empty] at h2
    have hsum_le : (S ∩ mhsOrigT1Nbrs x uFin.val).card + (mhsOrigPendNbrs hu).card ≤
        (S.filter ((mmoToMHSMain x).toSimpleGraph.Adj (mhsMkOrig hu))).card := by
      rw [← Finset.card_union_of_disjoint hdisj_pt]
      exact Finset.card_le_card (Finset.union_subset ht1_in_filt hpend_in_filt)
    have ht1_le_r : (S ∩ mhsOrigT1Nbrs x uFin.val).card ≤ x.r := by
      rw [mhsOrigPendNbrs_card hu] at hsum_le
      by_cases h4 : 2 * (x.r + 1) < mhsDw x uFin.val
      · simp only [h4, ↓reduceIte] at hsum_le hltS; omega
      · simp only [h4, ↓reduceIte] at hsum_le hltS; omega
    let outSet : Finset (Fin x.graph.distinctVertices.length) :=
      Finset.univ.filter fun vFin =>
        x.finGraph.Adj uFin vFin ∧ fdir uFin vFin = true
    have hout_eq :
        (∑ v ∈ Finset.univ.filter (fun v : {v // v ∈ x.graph.vertices} =>
            x.toSimpleGraph.Adj uV v ∧ dir uV v = true), x.edgeWeight uV.val v.val) =
          ∑ vFin ∈ outSet, x.finWeight uFin vFin := by
      refine Finset.sum_bij (fun v _ => x.finGraphIso.symm v)
        (fun v hv => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨x.finGraphIso.symm.map_adj_iff.mpr hv.1, hv.2⟩)
        (fun a _ b _ h => x.finGraphIso.symm.injective h)
        (fun vFin hv => by
          simp only [outSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          refine ⟨x.finGraphIso vFin, ?_, x.finGraphIso.symm_apply_apply vFin⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, dir]
          exact ⟨(x.finGraphIso.apply_symm_apply uV ▸ x.finGraphIso.map_adj_iff.mpr hv.1),
            by simpa using hv.2⟩)
        (fun v _ => by
          have h1 : (x.finGraphIso uFin).val = uV.val := by
            dsimp only [uFin]; rw [x.finGraphIso.apply_symm_apply]
          have h2 : (x.finGraphIso (x.finGraphIso.symm v)).val = v.val := by
            rw [x.finGraphIso.apply_symm_apply]
          change x.edgeWeight uV.val v.val =
            x.edgeWeight (x.finGraphIso uFin).val (x.finGraphIso (x.finGraphIso.symm v)).val
          rw [h1, h2])
    let fromPair : ℕ × ℕ → MhsVert x := fun p =>
      if hp_ex : ∃ (eIdx : ℕ) (he : eIdx < (mhsEdges x).length),
          ((mhsEdges x)[eIdx]'he).1.1 = uFin.val ∧
          ((mhsEdges x)[eIdx]'he).1.2 = p.1 ∧
          p.2 < ((mhsEdges x)[eIdx]'he).2 then
        let eIdx := Classical.choose hp_ex
        let hsp := Classical.choose_spec hp_ex
        mhsMkT1 hsp.1 (by omega : 0 < 2) hsp.2.2.2
      else if hq_ex : ∃ (eIdx : ℕ) (he : eIdx < (mhsEdges x).length),
          ((mhsEdges x)[eIdx]'he).1.1 = p.1 ∧
          ((mhsEdges x)[eIdx]'he).1.2 = uFin.val ∧
          p.2 < ((mhsEdges x)[eIdx]'he).2 then
        let eIdx := Classical.choose hq_ex
        let hsp := Classical.choose_spec hq_ex
        mhsMkT1 hsp.1 (by omega : 1 < 2) hsp.2.2.2
      else mhsMkOrig hu
    have hout_card_le : (∑ vFin ∈ outSet, x.finWeight uFin vFin) ≤
        (S ∩ mhsOrigT1Nbrs x uFin.val).card := by
      let pairs := outSet.biUnion fun vFin =>
        (Finset.univ : Finset (Fin (x.finWeight uFin vFin))).image fun i => (vFin.val, i.val)
      have hpairs_card : pairs.card = ∑ vFin ∈ outSet, x.finWeight uFin vFin := by
        dsimp only [pairs]
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun vFin _ => ?_
          rw [Finset.card_image_of_injective _ fun a b hab => by
            simp only [Prod.mk.injEq] at hab; exact Fin.ext hab.2]
          exact Fintype.card_fin _
        · intro v1 _ v2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro q h1 h2
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
          obtain ⟨i1, rfl⟩ := h1; obtain ⟨i2, hi2⟩ := h2
          simp only [Prod.mk.injEq] at hi2
          exact hne (Fin.ext hi2.1.symm)
      have hinj_fp : Set.InjOn fromPair (pairs : Set (ℕ × ℕ)) := by
        intro q1 hq1 q2 hq2 heq
        simp only [Finset.mem_coe, pairs, Finset.mem_biUnion, outSet, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_image] at hq1 hq2
        obtain ⟨v1, ⟨hadj1, _⟩, i1, rfl⟩ := hq1
        obtain ⟨v2, ⟨hadj2, _⟩, i2, rfl⟩ := hq2
        have hlt1 : uFin.val < v1.val ∨ v1.val < uFin.val :=
          Nat.lt_or_gt.mp (fun h => hadj1.ne (Fin.ext h))
        have hlt2 : uFin.val < v2.val ∨ v2.val < uFin.val :=
          Nat.lt_or_gt.mp (fun h => hadj2.ne (Fin.ext h))
        rcases hlt1 with huv1 | hvu1 <;> rcases hlt2 with huv2 | hvu2
        · obtain ⟨e1, he1, heq1⟩ := mhsEdges_exists_idx hadj1 huv1
          obtain ⟨e2, he2, heq2⟩ := mhsEdges_exists_idx hadj2 huv2
          have hp1 : ∃ eIdx, ∃ he : eIdx < (mhsEdges x).length,
              ((mhsEdges x)[eIdx]'he).1.1 = uFin.val ∧
              ((mhsEdges x)[eIdx]'he).1.2 = v1.val ∧
              i1.val < ((mhsEdges x)[eIdx]'he).2 :=
            ⟨e1, he1, by simp [heq1], by simp [heq1], by simp [heq1]⟩
          have hp2 : ∃ eIdx, ∃ he : eIdx < (mhsEdges x).length,
              ((mhsEdges x)[eIdx]'he).1.1 = uFin.val ∧
              ((mhsEdges x)[eIdx]'he).1.2 = v2.val ∧
              i2.val < ((mhsEdges x)[eIdx]'he).2 :=
            ⟨e2, he2, by simp [heq2], by simp [heq2], by simp [heq2]⟩
          dsimp only [fromPair] at heq
          simp only [hp1, hp2, ↓reduceDIte] at heq
          have hveq := congrArg Subtype.val heq
          simp only [mhsMkT1_def] at hveq
          have hsp1 := Classical.choose_spec hp1
          have hsp2 := Classical.choose_spec hp2
          obtain ⟨he_eq, _, hi_eq⟩ := mhsVT1_inj (by omega) (by omega)
            (hsp1.2.2.2.trans (mhsEdges_props hx hsp1.1).2.2.2.2.2.1)
            (hsp2.2.2.2.trans (mhsEdges_props hx hsp2.1).2.2.2.2.2.1) hveq
          have h22 : v1.val = v2.val := by
            rw [← hsp1.2.2.1, ← hsp2.2.2.1]; simp [he_eq]
          exact Prod.ext h22 hi_eq
        · obtain ⟨e1, he1, heq1⟩ := mhsEdges_exists_idx hadj1 huv1
          obtain ⟨e2, he2, heq2⟩ := mhsEdges_exists_idx hadj2.symm hvu2
          have hp1 : ∃ eIdx, ∃ he : eIdx < (mhsEdges x).length,
              ((mhsEdges x)[eIdx]'he).1.1 = uFin.val ∧
              ((mhsEdges x)[eIdx]'he).1.2 = v1.val ∧
              i1.val < ((mhsEdges x)[eIdx]'he).2 :=
            ⟨e1, he1, by simp [heq1], by simp [heq1], by simp [heq1]⟩
          have hn2 : ¬ ∃ eIdx, ∃ he : eIdx < (mhsEdges x).length,
              ((mhsEdges x)[eIdx]'he).1.1 = uFin.val ∧
              ((mhsEdges x)[eIdx]'he).1.2 = v2.val ∧
              i2.val < ((mhsEdges x)[eIdx]'he).2 := by
            rintro ⟨e', he', h1', h2', _⟩
            have hlt' := (mhsEdges_props hx he').2.2.1; omega
          have hq2' : ∃ eIdx, ∃ he : eIdx < (mhsEdges x).length,
              ((mhsEdges x)[eIdx]'he).1.1 = v2.val ∧
              ((mhsEdges x)[eIdx]'he).1.2 = uFin.val ∧
              i2.val < ((mhsEdges x)[eIdx]'he).2 :=
            ⟨e2, he2, by simp [heq2], by simp [heq2], by
              simpa [heq2, x.edgeWeight_comm, MinMaxOutdegreeInstance.finWeight_def] using i2.isLt⟩
          dsimp only [fromPair] at heq
          simp only [hp1, hn2, hq2', ↓reduceDIte] at heq
          have hveq := congrArg Subtype.val heq
          simp only [mhsMkT1_def] at hveq
          have hsp1 := Classical.choose_spec hp1
          have hsp2 := Classical.choose_spec hq2'
          have hs := (mhsVT1_inj (by omega) (by omega)
            (hsp1.2.2.2.trans (mhsEdges_props hx hsp1.1).2.2.2.2.2.1)
            (hsp2.2.2.2.trans (mhsEdges_props hx hsp2.1).2.2.2.2.2.1) hveq).2.1
          omega
        · obtain ⟨e1, he1, heq1⟩ := mhsEdges_exists_idx hadj1.symm hvu1
          obtain ⟨e2, he2, heq2⟩ := mhsEdges_exists_idx hadj2 huv2
          have hn1 : ¬ ∃ eIdx, ∃ he : eIdx < (mhsEdges x).length,
              ((mhsEdges x)[eIdx]'he).1.1 = uFin.val ∧
              ((mhsEdges x)[eIdx]'he).1.2 = v1.val ∧
              i1.val < ((mhsEdges x)[eIdx]'he).2 := by
            rintro ⟨e', he', h1', h2', _⟩
            have hlt' := (mhsEdges_props hx he').2.2.1; omega
          have hq1' : ∃ eIdx, ∃ he : eIdx < (mhsEdges x).length,
              ((mhsEdges x)[eIdx]'he).1.1 = v1.val ∧
              ((mhsEdges x)[eIdx]'he).1.2 = uFin.val ∧
              i1.val < ((mhsEdges x)[eIdx]'he).2 :=
            ⟨e1, he1, by simp [heq1], by simp [heq1], by
              simpa [heq1, x.edgeWeight_comm, MinMaxOutdegreeInstance.finWeight_def] using i1.isLt⟩
          have hp2 : ∃ eIdx, ∃ he : eIdx < (mhsEdges x).length,
              ((mhsEdges x)[eIdx]'he).1.1 = uFin.val ∧
              ((mhsEdges x)[eIdx]'he).1.2 = v2.val ∧
              i2.val < ((mhsEdges x)[eIdx]'he).2 :=
            ⟨e2, he2, by simp [heq2], by simp [heq2], by simp [heq2]⟩
          dsimp only [fromPair] at heq
          simp only [hn1, hq1', hp2, ↓reduceDIte] at heq
          have hveq := congrArg Subtype.val heq
          simp only [mhsMkT1_def] at hveq
          have hsp1 := Classical.choose_spec hq1'
          have hsp2 := Classical.choose_spec hp2
          have hs := (mhsVT1_inj (by omega) (by omega)
            (hsp1.2.2.2.trans (mhsEdges_props hx hsp1.1).2.2.2.2.2.1)
            (hsp2.2.2.2.trans (mhsEdges_props hx hsp2.1).2.2.2.2.2.1) hveq).2.1
          omega
        · obtain ⟨e1, he1, heq1⟩ := mhsEdges_exists_idx hadj1.symm hvu1
          obtain ⟨e2, he2, heq2⟩ := mhsEdges_exists_idx hadj2.symm hvu2
          have hn1 : ¬ ∃ eIdx, ∃ he : eIdx < (mhsEdges x).length,
              ((mhsEdges x)[eIdx]'he).1.1 = uFin.val ∧
              ((mhsEdges x)[eIdx]'he).1.2 = v1.val ∧
              i1.val < ((mhsEdges x)[eIdx]'he).2 := by
            rintro ⟨e', he', h1', h2', _⟩
            have hlt' := (mhsEdges_props hx he').2.2.1; omega
          have hq1' : ∃ eIdx, ∃ he : eIdx < (mhsEdges x).length,
              ((mhsEdges x)[eIdx]'he).1.1 = v1.val ∧
              ((mhsEdges x)[eIdx]'he).1.2 = uFin.val ∧
              i1.val < ((mhsEdges x)[eIdx]'he).2 :=
            ⟨e1, he1, by simp [heq1], by simp [heq1], by
              simpa [heq1, x.edgeWeight_comm, MinMaxOutdegreeInstance.finWeight_def] using i1.isLt⟩
          have hn2 : ¬ ∃ eIdx, ∃ he : eIdx < (mhsEdges x).length,
              ((mhsEdges x)[eIdx]'he).1.1 = uFin.val ∧
              ((mhsEdges x)[eIdx]'he).1.2 = v2.val ∧
              i2.val < ((mhsEdges x)[eIdx]'he).2 := by
            rintro ⟨e', he', h1', h2', _⟩
            have hlt' := (mhsEdges_props hx he').2.2.1; omega
          have hq2' : ∃ eIdx, ∃ he : eIdx < (mhsEdges x).length,
              ((mhsEdges x)[eIdx]'he).1.1 = v2.val ∧
              ((mhsEdges x)[eIdx]'he).1.2 = uFin.val ∧
              i2.val < ((mhsEdges x)[eIdx]'he).2 :=
            ⟨e2, he2, by simp [heq2], by simp [heq2], by
              simpa [heq2, x.edgeWeight_comm, MinMaxOutdegreeInstance.finWeight_def] using i2.isLt⟩
          dsimp only [fromPair] at heq
          simp only [hn1, hq1', hn2, hq2', ↓reduceDIte] at heq
          have hveq := congrArg Subtype.val heq
          simp only [mhsMkT1_def] at hveq
          have hsp1 := Classical.choose_spec hq1'
          have hsp2 := Classical.choose_spec hq2'
          obtain ⟨he_eq, _, hi_eq⟩ := mhsVT1_inj (by omega) (by omega)
            (hsp1.2.2.2.trans (mhsEdges_props hx hsp1.1).2.2.2.2.2.1)
            (hsp2.2.2.2.trans (mhsEdges_props hx hsp2.1).2.2.2.2.2.1) hveq
          have h22 : v1.val = v2.val := by
            rw [← hsp1.2.1, ← hsp2.2.1]; simp [he_eq]
          exact Prod.ext h22 hi_eq
      have hsub_fp : pairs.image fromPair ⊆ S ∩ mhsOrigT1Nbrs x uFin.val := by
        intro w hw
        simp only [Finset.mem_image, pairs, Finset.mem_biUnion, outSet, Finset.mem_filter,
          Finset.mem_univ, true_and] at hw
        obtain ⟨q, ⟨vFin, ⟨hadj, hf⟩, i, rfl⟩, rfl⟩ := hw
        rcases Nat.lt_or_gt.mp (fun h => hadj.ne (Fin.ext h)) with huv | hvu
        · obtain ⟨e0, he0, heq0⟩ := mhsEdges_exists_idx hadj huv
          have hp_ex : ∃ eIdx, ∃ he : eIdx < (mhsEdges x).length,
              ((mhsEdges x)[eIdx]'he).1.1 = uFin.val ∧
              ((mhsEdges x)[eIdx]'he).1.2 = vFin.val ∧
              i.val < ((mhsEdges x)[eIdx]'he).2 :=
            ⟨e0, he0, by simp [heq0], by simp [heq0], by simp [heq0]⟩
          dsimp only [fromPair]
          simp only [hp_ex, ↓reduceDIte]
          set eIdx := Classical.choose hp_ex
          have hsp := Classical.choose_spec hp_ex
          have he := hsp.1
          have hpu : ((mhsEdges x)[eIdx]'he).1.1 = uFin.val := hsp.2.1
          have hpv : ((mhsEdges x)[eIdx]'he).1.2 = vFin.val := hsp.2.2.1
          have hi : i.val < ((mhsEdges x)[eIdx]'he).2 := hsp.2.2.2
          have hmemN : mhsMkT1 he (by omega : 0 < 2) hi ∈ mhsOrigT1Nbrs x uFin.val := by
            rw [mem_mhsOrigT1Nbrs_iff hx]
            exact ⟨eIdx, he, i.val, hi, Or.inl ⟨hpu, rfl⟩⟩
          have hf_e := hfdir_edge he
          dsimp only at hf_e
          have hp := mhsEdges_props hx he
          have hu_eq : (⟨((mhsEdges x)[eIdx]'he).1.1, hp.1⟩ :
              Fin x.graph.distinctVertices.length) = uFin := Fin.ext hpu
          have hv_eq : (⟨((mhsEdges x)[eIdx]'he).1.2, hp.2.1⟩ :
              Fin x.graph.distinctVertices.length) = vFin := Fin.ext hpv
          rw [hu_eq, hv_eq, hf] at hf_e
          have h0S : mhsMkT1 he (by omega : 0 < 2) hp.2.2.2.2.1 ∈ S :=
            decide_eq_true_eq.mp hf_e.symm
          have hiS : mhsMkT1 he (by omega : 0 < 2) hi ∈ S :=
            (hT1_uniform he hi).mpr h0S
          exact Finset.mem_inter.mpr ⟨hiS, hmemN⟩
        · obtain ⟨e0, he0, heq0⟩ := mhsEdges_exists_idx hadj.symm hvu
          have hn_ex : ¬ ∃ eIdx, ∃ he : eIdx < (mhsEdges x).length,
              ((mhsEdges x)[eIdx]'he).1.1 = uFin.val ∧
              ((mhsEdges x)[eIdx]'he).1.2 = vFin.val ∧
              i.val < ((mhsEdges x)[eIdx]'he).2 := by
            rintro ⟨e', he', h1', h2', _⟩
            have hlt' := (mhsEdges_props hx he').2.2.1; omega
          have hq_ex : ∃ eIdx, ∃ he : eIdx < (mhsEdges x).length,
              ((mhsEdges x)[eIdx]'he).1.1 = vFin.val ∧
              ((mhsEdges x)[eIdx]'he).1.2 = uFin.val ∧
              i.val < ((mhsEdges x)[eIdx]'he).2 :=
            ⟨e0, he0, by simp [heq0], by simp [heq0], by
              simpa [heq0, x.edgeWeight_comm, MinMaxOutdegreeInstance.finWeight_def] using i.isLt⟩
          dsimp only [fromPair]
          simp only [hn_ex, hq_ex, ↓reduceDIte]
          set eIdx := Classical.choose hq_ex
          have hsp := Classical.choose_spec hq_ex
          have he := hsp.1
          have hpv : ((mhsEdges x)[eIdx]'he).1.1 = vFin.val := hsp.2.1
          have hpu : ((mhsEdges x)[eIdx]'he).1.2 = uFin.val := hsp.2.2.1
          have hi : i.val < ((mhsEdges x)[eIdx]'he).2 := hsp.2.2.2
          have hmemN : mhsMkT1 he (by omega : 1 < 2) hi ∈ mhsOrigT1Nbrs x uFin.val := by
            rw [mem_mhsOrigT1Nbrs_iff hx]
            exact ⟨eIdx, he, i.val, hi, Or.inr ⟨hpu, rfl⟩⟩
          have hf_e := hfdir_edge he
          dsimp only at hf_e
          have hp := mhsEdges_props hx he
          have hv_eq : (⟨((mhsEdges x)[eIdx]'he).1.1, hp.1⟩ :
              Fin x.graph.distinctVertices.length) = vFin := Fin.ext hpv
          have hu_eq : (⟨((mhsEdges x)[eIdx]'he).1.2, hp.2.1⟩ :
              Fin x.graph.distinctVertices.length) = uFin := Fin.ext hpu
          have hvu_f : fdir vFin uFin = false := by
            have := hfdir_comm uFin vFin hadj
            rw [hf] at this
            exact Bool.eq_false_of_not_eq_true (fun h => by rw [h] at this; simp at this)
          rw [hv_eq, hu_eq, hvu_f] at hf_e
          have h0nS : mhsMkT1 he (by omega : 0 < 2) hp.2.2.2.2.1 ∉ S :=
            decide_eq_false_iff_not.mp hf_e.symm
          have hinS : mhsMkT1 he (by omega : 0 < 2) hi ∉ S := fun h =>
            h0nS ((hT1_uniform he hi).mp h)
          have hiS : mhsMkT1 he (by omega : 1 < 2) hi ∈ S := by
            rcases hT1_exists he hi with h0 | h1
            · exact absurd h0 hinS
            · exact h1
          exact Finset.mem_inter.mpr ⟨hiS, hmemN⟩
      calc ∑ vFin ∈ outSet, x.finWeight uFin vFin
          = pairs.card := hpairs_card.symm
        _ = (pairs.image fromPair).card := (Finset.card_image_of_injOn hinj_fp).symm
        _ ≤ (S ∩ mhsOrigT1Nbrs x uFin.val).card := Finset.card_le_card hsub_fp
    rw [hout_eq]
    exact hout_card_le.trans ht1_le_r

/-- Exact combinatorial equivalence of `MinMaxOutdegree → MajorityHarmlessSet`. -/
theorem mmoToMHS_mem_iff (x : MinMaxOutdegreeInstance) :
    x ∈ MinMaxOutdegree ↔ mmoToMHS x ∈ MajorityHarmlessSet := by
  rw [mmoToMHS_def]
  by_cases hv : validMMOBool x = true
  · simp only [hv, ↓reduceIte]
    have hx : x.ValidWeights := (validMMOBool_eq_true_iff x).mp hv
    exact ⟨mmoToMHSMain_of_mem hx, mem_of_mmoToMHSMain hx⟩
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    have hx : ¬ x.ValidWeights := fun h => hv ((validMMOBool_eq_true_iff x).mpr h)
    constructor
    · rintro ⟨hval, _⟩; exact absurd hval hx
    · intro hmem; exact absurd hmem mhsNoInstance_not_mem

end ForwardAndBackward

end Papers.arxiv_2111_06267
