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

public import Papers.arxiv_2111_06267.MinMaxOutdegreeForwardAux

/-!
# Forward Correctness of the `Clique → MinMaxOutdegree` Reduction

This module proves `clique_to_mmoMain_mem`: any `m`-clique in `H₀` induces a valid weighted
orientation of `cliqueToMMOMain H₀ m` with maximum weighted outdegree at most `r`.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators Cslib.Complexity

section ForwardCorrectness

private lemma forward_outdeg_VG {H₀ : Cslib.Complexity.Graph} {m i v : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length)
    (hi : i < m) (hv : v < 2 * H₀.distinctVertices.length)
    (kFn : ℕ → ℕ) (idxFn : ℕ → ℕ → ℕ) :
    mmoFwdBaseOutdeg H₀ m kFn idxFn
        (mmoVG m (2 * H₀.distinctVertices.length) i v)
        (mem_verts_of_base (mem_mmoBaseWithCap_VG hi hv)) =
      (mmoParams H₀ m).1 := by
  rw [mmoFwdBaseOutdeg_def]
  classical
  dsimp only
  let x := cliqueToMMOMain H₀ m
  let N_base := mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
  let n := 2 * H₀.distinctVertices.length
  let _ := Classical.decRel x.toSimpleGraph.Adj
  have hm_pos : 0 < m := by omega
  let u : {v // v ∈ x.graph.vertices} :=
    ⟨mmoVG m n i v, mem_verts_of_base (mem_mmoBaseWithCap_VG hi hv)⟩
  let F := Finset.univ.filter (fun w : {v // v ∈ x.graph.vertices} =>
    w.val < N_base ∧ x.toSimpleGraph.Adj u w ∧ mmoFwdDir H₀ m kFn idxFn u w = true)
  by_cases hvk : v = kFn i
  · let J : Finset (Fin m) := Finset.univ.filter (fun j => j.val ≠ i)
    let mkB : Fin m → {w // w ∈ x.graph.vertices} := fun j =>
      if hji : j.val ≠ i then
        ⟨mmoVB m i j.val, mem_verts_of_base (mem_mmoBaseWithCap_VB hi j.isLt hji.symm)⟩
      else u
    let mkBbar : Fin m → {w // w ∈ x.graph.vertices} := fun j =>
      if hji : j.val ≠ i then
        ⟨mmoVBbar m i j.val, mem_verts_of_base (mem_mmoBaseWithCap_VBbar hi j.isLt hji.symm)⟩
      else u
    have hmkB : ∀ j ∈ J, (mkB j).val = mmoVB m i j.val := fun j hj => by
      have hji : j.val ≠ i := (Finset.mem_filter.mp hj).2
      exact congrArg Subtype.val (by dsimp only [mkB]; split_ifs; rfl :
        mkB j = ⟨mmoVB m i j.val, mem_verts_of_base (mem_mmoBaseWithCap_VB hi j.isLt hji.symm)⟩)
    have hmkBbar : ∀ j ∈ J, (mkBbar j).val = mmoVBbar m i j.val := fun j hj => by
      have hji : j.val ≠ i := (Finset.mem_filter.mp hj).2
      exact congrArg Subtype.val (by dsimp only [mkBbar]; split_ifs; rfl :
        mkBbar j = ⟨mmoVBbar m i j.val,
          mem_verts_of_base (mem_mmoBaseWithCap_VBbar hi j.isLt hji.symm)⟩)
    have hcore1 : m + m * m ≤ mmoCoreEnd m := by
      have : mmoCoreEnd m = m + 3 * (m * m) := by rw [mmoCoreEnd_def]; ring
      linarith [Nat.zero_le (m * m)]
    have hcore2 : m + 2 * m * m ≤ mmoCoreEnd m := by
      have : mmoCoreEnd m = m + 2 * m * m + m * m := by rw [mmoCoreEnd_def]; ring
      linarith [Nat.zero_le (m * m)]
    have hF_eq : F = J.image mkB ∪ J.image mkBbar := by
      ext w
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image]
      constructor
      · intro hwf
        rcases base_edge_VG_only hm hE hi hv hwf.1 hwf.2.1 with
          h_s | ⟨j, hj, hij, h_b | h_bb⟩
        · exfalso
          have hlt_s : mmoVS i < u.val := by
            have := mmoVS_lt hi; have := (mmoVG_range (n := n) hi hv).1
            have : m ≤ mmoCoreEnd m := by rw [mmoCoreEnd_def]; omega
            dsimp only [u]; omega
          have hnlt : ¬ u.val < w.val := by omega
          have hd := hwf.2.2
          rw [mmoFwdDir_def, if_f hnlt, h_s, mmoOrientForward_VS hi hv, hvk] at hd
          simp at hd
        · have hmJ : (⟨j, hj⟩ : Fin m) ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm⟩
          exact Or.inl ⟨⟨j, hj⟩, hmJ, Subtype.ext ((hmkB _ hmJ).trans h_b.symm)⟩
        · have hmJ : (⟨j, hj⟩ : Fin m) ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.symm⟩
          exact Or.inr ⟨⟨j, hj⟩, hmJ, Subtype.ext ((hmkBbar _ hmJ).trans h_bb.symm)⟩
      · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · have hji : j.val ≠ i := (Finset.mem_filter.mp hj).2
          have he2 := mem_eBase_edgeWeight_fwd hm hE (mem_eBase_e2B hi j.isLt hji.symm hv)
            (mem_verts_of_base (mem_mmoBaseWithCap_VB hi j.isLt hji.symm)) u.2
          have hlt_b : (mkB j).val < u.val := by
            rw [hmkB j hj]; have := (mmoVB_range hi j.isLt).2
            have := (mmoVG_range (n := n) hi hv).1
            dsimp only [u]; omega
          have hlt_bn : (mkB j).val < N_base := lt_trans hlt_b
            (lt_of_lt_of_le (mmoVG_range hi hv).2 (Nat.le_add_right _ _))
          have hadj : x.toSimpleGraph.Adj u (mkB j) := by
            have : mkB j = ⟨mmoVB m i j.val,
                mem_verts_of_base (mem_mmoBaseWithCap_VB hi j.isLt hji.symm)⟩ :=
              Subtype.ext (hmkB j hj)
            rw [this]; exact he2.1.symm
          have hd : mmoFwdDir H₀ m kFn idxFn u (mkB j) = true := by
            have hnlt : ¬ u.val < (mkB j).val := by omega
            rw [mmoFwdDir_def, if_f hnlt, hmkB j hj, mmoOrientForward_VB_VG hm_pos hi j.isLt hv,
              hvk]
            simp
          exact ⟨hlt_bn, hadj, hd⟩
        · have hji : j.val ≠ i := (Finset.mem_filter.mp hj).2
          have he2 := mem_eBase_edgeWeight_fwd hm hE (mem_eBase_e2Bbar hi j.isLt hji.symm hv)
            (mem_verts_of_base (mem_mmoBaseWithCap_VBbar hi j.isLt hji.symm)) u.2
          have hlt_b : (mkBbar j).val < u.val := by
            rw [hmkBbar j hj]; have := (mmoVBbar_range hi j.isLt).2
            have := (mmoVG_range (n := n) hi hv).1
            dsimp only [u]; omega
          have hlt_bn : (mkBbar j).val < N_base := lt_trans hlt_b
            (lt_of_lt_of_le (mmoVG_range hi hv).2 (Nat.le_add_right _ _))
          have hadj : x.toSimpleGraph.Adj u (mkBbar j) := by
            have : mkBbar j = ⟨mmoVBbar m i j.val,
                mem_verts_of_base (mem_mmoBaseWithCap_VBbar hi j.isLt hji.symm)⟩ :=
              Subtype.ext (hmkBbar j hj)
            rw [this]; exact he2.1.symm
          have hd : mmoFwdDir H₀ m kFn idxFn u (mkBbar j) = true := by
            have hnlt : ¬ u.val < (mkBbar j).val := by omega
            rw [mmoFwdDir_def, if_f hnlt, hmkBbar j hj,
              mmoOrientForward_VBbar_VG hm_pos hi j.isLt hv, hvk]
            simp
          exact ⟨hlt_bn, hadj, hd⟩
    have hdisj : Disjoint (J.image mkB) (J.image mkBbar) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j2, hj2, heq⟩ := Finset.mem_image.mp h2
      have h1' := (mmoVB_range hi j1.isLt).2
      have h2' := (mmoVBbar_range hi j2.isLt).1
      have hv1 := hmkB j1 hj1; have hv2 := hmkBbar j2 hj2
      have := congrArg Subtype.val heq; omega
    have hinjB : Set.InjOn mkB J := fun j1 hj1 j2 hj2 heq => by
      have hv := congrArg Subtype.val heq
      rw [hmkB j1 hj1, hmkB j2 hj2] at hv
      simp only [mmoVB_def] at hv
      exact Fin.ext (by omega)
    have hinjBbar : Set.InjOn mkBbar J := fun j1 hj1 j2 hj2 heq => by
      have hv := congrArg Subtype.val heq
      rw [hmkBbar j1 hj1, hmkBbar j2 hj2] at hv
      simp only [mmoVBbar_def] at hv
      exact Fin.ext (by omega)
    change ∑ w ∈ F, x.edgeWeight (mmoVG m n i v) w.val = (mmoParams H₀ m).1
    rw [hF_eq, Finset.sum_union hdisj, Finset.sum_image hinjB, Finset.sum_image hinjBbar,
      ← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ J, x.edgeWeight (mmoVG m n i v) (mkB j).val +
        x.edgeWeight (mmoVG m n i v) (mkBbar j).val = n + 1 := by
      intro j hj
      have hji : j.val ≠ i := (Finset.mem_filter.mp hj).2
      have hb := mem_eBase_edgeWeight_fwd hm hE (mem_eBase_e2B hi j.isLt hji.symm hv)
        (mem_verts_of_base (mem_mmoBaseWithCap_VB hi j.isLt hji.symm)) u.2
      have hbb := mem_eBase_edgeWeight_fwd hm hE (mem_eBase_e2Bbar hi j.isLt hji.symm hv)
        (mem_verts_of_base (mem_mmoBaseWithCap_VBbar hi j.isLt hji.symm)) u.2
      rw [hmkB j hj, hmkBbar j hj, hb.2.2.1, hbb.2.2.1]
      dsimp only [n] at hv ⊢; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hcard : J.card = m - 1 := by
      let iFin : Fin m := ⟨i, hi⟩
      have : J = Finset.univ.erase iFin := by
        ext k; simp [J, iFin, Fin.ext_iff]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    rw [hcard]; rfl
  · let sV : {w // w ∈ x.graph.vertices} := ⟨mmoVS i, mem_verts_of_base (mem_mmoBaseWithCap_VS hi)⟩
    have hlt_s : sV.val < u.val := by
      have := mmoVS_lt hi; have := (mmoVG_range (n := n) hi hv).1
      have : m ≤ mmoCoreEnd m := by rw [mmoCoreEnd_def]; omega
      dsimp only [sV, u]; omega
    have hF_eq : F = {sV} := by
      ext w
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hlt_w, hadj, hd⟩
        rcases base_edge_VG_only hm hE hi hv hlt_w hadj with h_s | ⟨j, hj, hij, h_b | h_bb⟩
        · exact Subtype.ext h_s
        · exfalso
          have hlt_b : w.val < u.val := by
            rw [h_b]; have := (mmoVB_range hi hj).2; have := (mmoVG_range (n := n) hi hv).1
            have : m + m * m ≤ mmoCoreEnd m := by
              have : mmoCoreEnd m = m + 3 * (m * m) := by rw [mmoCoreEnd_def]; ring
              linarith [Nat.zero_le (m * m)]
            dsimp only [u]; omega
          have hnlt : ¬ u.val < w.val := by omega
          rw [mmoFwdDir_def, if_f hnlt, h_b, mmoOrientForward_VB_VG hm_pos hi hj hv] at hd
          simp [hvk] at hd
        · exfalso
          have hlt_b : w.val < u.val := by
            rw [h_bb]; have := (mmoVBbar_range hi hj).2; have := (mmoVG_range (n := n) hi hv).1
            have : m + 2 * m * m ≤ mmoCoreEnd m := by
              have : mmoCoreEnd m = m + 2 * m * m + m * m := by rw [mmoCoreEnd_def]; ring
              linarith [Nat.zero_le (m * m)]
            dsimp only [u]; omega
          have hnlt : ¬ u.val < w.val := by omega
          rw [mmoFwdDir_def, if_f hnlt, h_bb, mmoOrientForward_VBbar_VG hm_pos hi hj hv] at hd
          simp [hvk] at hd
      · rintro rfl
        have he1 := mem_eBase_edgeWeight_fwd hm hE (mem_eBase_e1 hi hv) sV.2 u.2
        have hlt_sn : sV.val < N_base := lt_trans hlt_s
          (lt_of_lt_of_le (mmoVG_range hi hv).2 (Nat.le_add_right _ _))
        have hd : mmoFwdDir H₀ m kFn idxFn u sV = true := by
          have hnlt : ¬ u.val < sV.val := by omega
          rw [mmoFwdDir_def, if_f hnlt]; dsimp only [sV, u]
          rw [mmoOrientForward_VS hi hv]; simp [hvk]
        exact ⟨hlt_sn, he1.1.symm, hd⟩
    have he1 := mem_eBase_edgeWeight_fwd hm hE (mem_eBase_e1 hi hv) sV.2 u.2
    change ∑ w ∈ F, x.edgeWeight (mmoVG m n i v) w.val = (mmoParams H₀ m).1
    rw [hF_eq, Finset.sum_singleton]
    exact he1.2.2.1

private lemma forward_outdeg_VH {H₀ : Cslib.Complexity.Graph} {m i j idx : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length)
    (hi : i < m) (hj : j < m) (hij : i < j) (hidx : idx < (mmoOrdEdges H₀).length)
    (kFn : ℕ → ℕ) (idxFn : ℕ → ℕ → ℕ) :
    mmoFwdBaseOutdeg H₀ m kFn idxFn
        (mmoVH m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length i j idx)
        (mem_verts_of_base (mem_mmoBaseWithCap_VH hi hj hij hidx)) =
      (mmoParams H₀ m).2.1 := by
  rw [mmoFwdBaseOutdeg_def]
  classical
  dsimp only
  let x := cliqueToMMOMain H₀ m
  let N_base := mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
  let n := 2 * H₀.distinctVertices.length
  let E₂ := (mmoOrdEdges H₀).length
  let _ := Classical.decRel x.toSimpleGraph.Adj
  let u : {v // v ∈ x.graph.vertices} :=
    ⟨mmoVH m n E₂ i j idx, mem_verts_of_base (mem_mmoBaseWithCap_VH hi hj hij hidx)⟩
  have hm_pos : 0 < m := by omega
  let F := Finset.univ.filter (fun w : {v // v ∈ x.graph.vertices} =>
    w.val < N_base ∧ x.toSimpleGraph.Adj u w ∧ mmoFwdDir H₀ m kFn idxFn u w = true)
  have hcore1 : m + m * m ≤ mmoCoreEnd m := by
    have : mmoCoreEnd m = m + 3 * (m * m) := by rw [mmoCoreEnd_def]; ring
    linarith [Nat.zero_le (m * m)]
  have hcore2 : m + 2 * m * m ≤ mmoCoreEnd m := by
    have : mmoCoreEnd m = m + 2 * m * m + m * m := by rw [mmoCoreEnd_def]; ring
    linarith [Nat.zero_le (m * m)]
  have huh := (mmoVH_range (n := n) (E₂ := E₂) hi hj hidx).1
  have hlt_t : mmoVT m i j < u.val := by
    have := (mmoVT_range hi hj).2; dsimp only [u]; omega
  have hlt_bij : mmoVB m i j < u.val := by
    have := (mmoVB_range hi hj).2; dsimp only [u]; omega
  have hlt_bbij : mmoVBbar m i j < u.val := by
    have := (mmoVBbar_range hi hj).2; dsimp only [u]; omega
  have hlt_bji : mmoVB m j i < u.val := by
    have := (mmoVB_range hj hi).2; dsimp only [u]; omega
  have hlt_bbji : mmoVBbar m j i < u.val := by
    have := (mmoVBbar_range hj hi).2; dsimp only [u]; omega
  have hmin : min i j = i := min_eq_left hij.le
  have hmax : max i j = j := max_eq_right hij.le
  have hmin' : min j i = i := min_eq_right hij.le
  have hmax' : max j i = j := max_eq_left hij.le
  by_cases hidx_eq : idx = idxFn i j
  · let b1 : {w // w ∈ x.graph.vertices} :=
      ⟨mmoVB m i j, mem_verts_of_base (mem_mmoBaseWithCap_VB hi hj hij.ne)⟩
    let b2 : {w // w ∈ x.graph.vertices} :=
      ⟨mmoVBbar m i j, mem_verts_of_base (mem_mmoBaseWithCap_VBbar hi hj hij.ne)⟩
    let b3 : {w // w ∈ x.graph.vertices} :=
      ⟨mmoVB m j i, mem_verts_of_base (mem_mmoBaseWithCap_VB hj hi hij.ne.symm)⟩
    let b4 : {w // w ∈ x.graph.vertices} :=
      ⟨mmoVBbar m j i, mem_verts_of_base (mem_mmoBaseWithCap_VBbar hj hi hij.ne.symm)⟩
    have hF_eq : F = {b1, b2, b3, b4} := by
      ext w
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hlt_w, hadj, hd⟩
        rcases base_edge_VH_only hm hE hi hj hij hidx hadj hlt_w with
          ht | hb1 | hb2 | hb3 | hb4
        · exfalso
          have hnlt : ¬ u.val < w.val := by omega
          rw [mmoFwdDir_def, if_f hnlt, ht, mmoOrientForward_VT_VH hm_pos hi hj hidx, hidx_eq] at hd
          simp at hd
        · exact Or.inl (Subtype.ext hb1)
        · exact Or.inr (Or.inl (Subtype.ext hb2))
        · exact Or.inr (Or.inr (Or.inl (Subtype.ext hb3)))
        · exact Or.inr (Or.inr (Or.inr (Subtype.ext hb4)))
      · have he4 := mem_eBase_e4 hi hj hij hidx
        rintro (rfl | rfl | rfl | rfl)
        · have he := mem_eBase_edgeWeight_fwd hm hE he4.1 b1.2 u.2
          have hd : mmoFwdDir H₀ m kFn idxFn u b1 = true := by
            have hnlt : ¬ u.val < b1.val := by dsimp only [b1]; omega
            rw [mmoFwdDir_def, if_f hnlt]
            have ho := mmoOrientForward_VB_VH (n := n) (kFn := kFn) (idxFn := idxFn)
              hm_pos hi hj hidx
            dsimp only at ho; rw [hmin, hmax] at ho
            dsimp only [b1, u]; rw [ho, hidx_eq]; simp
          exact ⟨lt_trans hlt_bij (mmoVH_range (n := n) hi hj hidx).2, he.1.symm, hd⟩
        · have he := mem_eBase_edgeWeight_fwd hm hE he4.2.1 b2.2 u.2
          have hd : mmoFwdDir H₀ m kFn idxFn u b2 = true := by
            have hnlt : ¬ u.val < b2.val := by dsimp only [b2]; omega
            rw [mmoFwdDir_def, if_f hnlt]
            have ho := mmoOrientForward_VBbar_VH (n := n) (kFn := kFn) (idxFn := idxFn)
              hm_pos hi hj hidx
            dsimp only at ho; rw [hmin, hmax] at ho
            dsimp only [b2, u]; rw [ho, hidx_eq]; simp
          exact ⟨lt_trans hlt_bbij (mmoVH_range (n := n) hi hj hidx).2, he.1.symm, hd⟩
        · have he := mem_eBase_edgeWeight_fwd hm hE he4.2.2.1 b3.2 u.2
          have hd : mmoFwdDir H₀ m kFn idxFn u b3 = true := by
            have hnlt : ¬ u.val < b3.val := by dsimp only [b3]; omega
            rw [mmoFwdDir_def, if_f hnlt]
            have ho := mmoOrientForward_VB_VH (n := n) (kFn := kFn) (idxFn := idxFn)
              hm_pos hj hi hidx
            dsimp only at ho; rw [hmin', hmax'] at ho
            dsimp only [b3, u]; rw [ho, hidx_eq]; simp
          exact ⟨lt_trans hlt_bji (mmoVH_range (n := n) hi hj hidx).2, he.1.symm, hd⟩
        · have he := mem_eBase_edgeWeight_fwd hm hE he4.2.2.2 b4.2 u.2
          have hd : mmoFwdDir H₀ m kFn idxFn u b4 = true := by
            have hnlt : ¬ u.val < b4.val := by dsimp only [b4]; omega
            rw [mmoFwdDir_def, if_f hnlt]
            have ho := mmoOrientForward_VBbar_VH (n := n) (kFn := kFn) (idxFn := idxFn)
              hm_pos hj hi hidx
            dsimp only at ho; rw [hmin', hmax'] at ho
            dsimp only [b4, u]; rw [ho, hidx_eq]; simp
          exact ⟨lt_trans hlt_bbji (mmoVH_range (n := n) hi hj hidx).2, he.1.symm, hd⟩
    have h12 : b1 ≠ b2 := fun h => by
      have h' := congrArg Subtype.val h; dsimp only [b1, b2] at h'
      have := (mmoVB_range hi hj).2; have := (mmoVBbar_range hi hj).1; omega
    have h13 : b1 ≠ b3 := fun h => by
      have h' := congrArg Subtype.val h; simp only [b1, b3, mmoVB_def] at h'
      have heq : i * m + j = j * m + i := by omega
      have := pairCode_inj hj hi heq; omega
    have h14 : b1 ≠ b4 := fun h => by
      have h' := congrArg Subtype.val h; dsimp only [b1, b4] at h'
      have := (mmoVB_range hi hj).2; have := (mmoVBbar_range hj hi).1; omega
    have h23 : b2 ≠ b3 := fun h => by
      have h' := congrArg Subtype.val h; dsimp only [b2, b3] at h'
      have := (mmoVBbar_range hi hj).1; have := (mmoVB_range hj hi).2; omega
    have h24 : b2 ≠ b4 := fun h => by
      have h' := congrArg Subtype.val h; simp only [b2, b4, mmoVBbar_def] at h'
      have heq : i * m + j = j * m + i := by omega
      have := pairCode_inj hj hi heq; omega
    have h34 : b3 ≠ b4 := fun h => by
      have h' := congrArg Subtype.val h; dsimp only [b3, b4] at h'
      have := (mmoVB_range hj hi).2; have := (mmoVBbar_range hj hi).1; omega
    have he4 := mem_eBase_e4 hi hj hij hidx
    have hw1 := (mem_eBase_edgeWeight_fwd hm hE he4.1 b1.2 u.2).2.2.1
    have hw2 := (mem_eBase_edgeWeight_fwd hm hE he4.2.1 b2.2 u.2).2.2.1
    have hw3 := (mem_eBase_edgeWeight_fwd hm hE he4.2.2.1 b3.2 u.2).2.2.1
    have hw4 := (mem_eBase_edgeWeight_fwd hm hE he4.2.2.2 b4.2 u.2).2.2.1
    have hmem_idx : (mmoOrdEdges H₀).getD idx (0, 0) ∈ mmoOrdEdges H₀ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      exact List.getElem_mem hidx
    have huv := mirrorAdjBool_props H₀ (mem_mmoOrdEdges_iff.mp hmem_idx)
    have h1le : ((mmoOrdEdges H₀).getD idx (0, 0)).1 < n := huv.1
    have h2le : ((mmoOrdEdges H₀).getD idx (0, 0)).2 < n := huv.2.1
    change ∑ w ∈ F, x.edgeWeight (mmoVH m n E₂ i j idx) w.val = (mmoParams H₀ m).2.1
    rw [hF_eq, Finset.sum_insert (by simp [h12, h13, h14]),
      Finset.sum_insert (by simp [h23, h24]), Finset.sum_insert (by simp [h34]),
      Finset.sum_singleton]
    dsimp only [b1, b2, b3, b4]
    rw [hw1, hw2, hw3, hw4]
    have hWh_def : (mmoParams H₀ m).2.1 = 2 * (n + 1) := rfl
    rw [hWh_def]
    omega
  · let tV : {w // w ∈ x.graph.vertices} :=
      ⟨mmoVT m i j, mem_verts_of_base (mem_mmoBaseWithCap_VT hi hj hij)⟩
    have hF_eq : F = {tV} := by
      ext w
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hlt_w, hadj, hd⟩
        rcases base_edge_VH_only hm hE hi hj hij hidx hadj hlt_w with
          ht | hb1 | hb2 | hb3 | hb4
        · exact Subtype.ext ht
        · exfalso; have hnlt : ¬ u.val < w.val := by omega
          rw [mmoFwdDir_def, if_f hnlt, hb1] at hd
          have ho := mmoOrientForward_VB_VH (n := n) (kFn := kFn) (idxFn := idxFn) hm_pos hi hj hidx
          dsimp only at ho; rw [hmin, hmax] at ho; rw [ho] at hd; simp [hidx_eq] at hd
        · exfalso; have hnlt : ¬ u.val < w.val := by omega
          rw [mmoFwdDir_def, if_f hnlt, hb2] at hd
          have ho := mmoOrientForward_VBbar_VH (n := n) (kFn := kFn) (idxFn := idxFn)
            hm_pos hi hj hidx
          dsimp only at ho; rw [hmin, hmax] at ho; rw [ho] at hd; simp [hidx_eq] at hd
        · exfalso; have hnlt : ¬ u.val < w.val := by omega
          rw [mmoFwdDir_def, if_f hnlt, hb3] at hd
          have ho := mmoOrientForward_VB_VH (n := n) (kFn := kFn) (idxFn := idxFn)
            hm_pos hj hi hidx
          dsimp only at ho; rw [hmin', hmax'] at ho; rw [ho] at hd; simp [hidx_eq] at hd
        · exfalso; have hnlt : ¬ u.val < w.val := by omega
          rw [mmoFwdDir_def, if_f hnlt, hb4] at hd
          have ho := mmoOrientForward_VBbar_VH (n := n) (kFn := kFn) (idxFn := idxFn)
            hm_pos hj hi hidx
          dsimp only at ho; rw [hmin', hmax'] at ho; rw [ho] at hd; simp [hidx_eq] at hd
      · rintro rfl
        have he3 := mem_eBase_edgeWeight_fwd hm hE (mem_eBase_e3 hi hj hij hidx) tV.2 u.2
        have hd : mmoFwdDir H₀ m kFn idxFn u tV = true := by
          have hnlt : ¬ u.val < tV.val := by dsimp only [tV]; omega
          rw [mmoFwdDir_def, if_f hnlt]; dsimp only [tV, u]
          rw [mmoOrientForward_VT_VH hm_pos hi hj hidx]; simp [hidx_eq]
        exact ⟨lt_trans hlt_t (mmoVH_range (n := n) hi hj hidx).2, he3.1.symm, hd⟩
    have he3 := mem_eBase_edgeWeight_fwd hm hE (mem_eBase_e3 hi hj hij hidx) tV.2 u.2
    change ∑ w ∈ F, x.edgeWeight (mmoVH m n E₂ i j idx) w.val = (mmoParams H₀ m).2.1
    rw [hF_eq, Finset.sum_singleton]
    exact he3.2.2.1

private lemma forward_outdeg_base {H₀ : Cslib.Complexity.Graph} {m z cz : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length)
    (hzc : (z, cz) ∈ mmoBaseWithCap H₀ m)
    (kFn : ℕ → ℕ) (hk : ∀ i < m, kFn i < 2 * H₀.distinctVertices.length)
    (idxFn : ℕ → ℕ → ℕ)
    (hidx_lt : ∀ i j, i < j → j < m → idxFn i j < (mmoOrdEdges H₀).length)
    (hidx_match : ∀ i j, i < j → j < m →
      (mmoOrdEdges H₀).getD (idxFn i j) (0, 0) = (kFn i, kFn j)) :
    mmoFwdBaseOutdeg H₀ m kFn idxFn z (mem_verts_of_base hzc) = cz := by
  classical
  rw [mmoBaseWithCap_def] at hzc
  dsimp only at hzc
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filter,
    List.mem_range, decide_eq_true_eq, Prod.mk.injEq] at hzc
  rcases hzc with (((⟨i, hi, rfl, rfl⟩ | ⟨p, hp, q, ⟨hq, hpq⟩, rfl, rfl⟩) |
      ⟨p, hp, q, ⟨hq, hpq⟩, rfl, rfl⟩) | ⟨i, hi, j, ⟨hj, hij⟩, rfl, rfl⟩) |
      (⟨i, hi, v, hv, rfl, rfl⟩ | ⟨i, hi, j, ⟨hj, hij⟩, idx, hidx, rfl, rfl⟩)
  · exact forward_outdeg_VS hm hE hi kFn (hk i hi) idxFn
  · exact forward_outdeg_VB hm hE hp hq hpq kFn hk idxFn hidx_lt hidx_match
  · exact forward_outdeg_VBbar hm hE hp hq hpq kFn hk idxFn hidx_lt hidx_match
  · exact forward_outdeg_VT hm hE hi hj hij kFn idxFn (hidx_lt i j hij hj)
  · exact forward_outdeg_VG hm hE hi hv kFn idxFn
  · exact forward_outdeg_VH hm hE hi hj hij hidx kFn idxFn

private lemma tail_adj_exact {H₀ : Cslib.Complexity.Graph} {m z cz : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length)
    (hzc : (z, cz) ∈ mmoBaseWithCap H₀ m)
    {u w : {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices}}
    (hadj : (cliqueToMMOMain H₀ m).toSimpleGraph.Adj u w) :
    let N_base := mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
    (u.val = mmoVY N_base z → w.val = z ∨ w.val = mmoVU1 N_base z) ∧
    (u.val = mmoVU1 N_base z →
      w.val = mmoVY N_base z ∨ w.val = mmoVU2 N_base z ∨ w.val = mmoVU3 N_base z) ∧
    (u.val = mmoVU2 N_base z → w.val = mmoVU1 N_base z ∨ w.val = mmoVU3 N_base z) ∧
    (u.val = mmoVU3 N_base z → w.val = mmoVU1 N_base z ∨ w.val = mmoVU2 N_base z) := by
  intro N_base
  have hz_lt := (mem_mmoBaseWithCap_lt H₀ m hzc).1
  have hor := (main_adj_iff_mem hm hE u w).mp hadj
  have hmem_e5' : ∀ a b w, ((a, b), w) ∈ mmoWeightedEdges H₀ m →
      a = mmoVY N_base z ∨ a = mmoVU1 N_base z ∨ a = mmoVU2 N_base z ∨ a = mmoVU3 N_base z ∨
      b = mmoVY N_base z ∨ b = mmoVU1 N_base z ∨ b = mmoVU2 N_base z ∨ b = mmoVU3 N_base z →
      ∃ zc' ∈ mmoBaseWithCap H₀ m, ((a, b), w) ∈
        (let z' := zc'.1; let cz' := zc'.2; let r := (mmoParams H₀ m).2.2.2
         [((z', mmoVY N_base z'), r - cz'), ((mmoVY N_base z', mmoVU1 N_base z'), r),
          ((mmoVU1 N_base z', mmoVU2 N_base z'), r), ((mmoVU1 N_base z', mmoVU3 N_base z'), r),
          ((mmoVU2 N_base z', mmoVU3 N_base z'), r)]) := by
    intro a b w hw hcases
    rw [mmoWeightedEdges_eq, List.mem_append] at hw
    rcases hw with heb | he5
    · exfalso
      have h1 := (eBase_left_lt_right_ge heb).1
      have h2 := (eBase_left_lt_right_ge heb).2.2
      have hnb : mmoCoreEnd m ≤ N_base := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [mmoVY_def, mmoVU1_def, mmoVU2_def, mmoVU3_def] at h1 h2; omega
    · rw [mmoETailList_def] at he5
      simp only [List.mem_flatMap] at he5
      exact he5
  refine ⟨fun hu => ?_, fun hu => ?_, fun hu => ?_, fun hu => ?_⟩
  · rcases hor with ⟨w', hw'⟩ | ⟨w', hw'⟩
    · obtain ⟨zc', hzc', hp⟩ := hmem_e5' _ _ _ hw' (Or.inl hu)
      have hz'_lt := (mem_mmoBaseWithCap_lt H₀ m hzc').1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | hp | hp | hp | hp
      · have h1 := congrArg (·.1.1) hp; dsimp only at h1; rw [hu] at h1
        simp only [mmoVY_def] at h1; omega
      · have h1 := congrArg (·.1.1) hp; have h2 := congrArg (·.1.2) hp
        dsimp only at h1 h2; rw [hu] at h1; simp only [mmoVY_def] at h1
        have : zc'.1 = z := by omega
        exact Or.inr (by rw [h2, this])
      · have h1 := congrArg (·.1.1) hp; dsimp only at h1; rw [hu] at h1
        simp only [mmoVY_def, mmoVU1_def] at h1; omega
      · have h1 := congrArg (·.1.1) hp; dsimp only at h1; rw [hu] at h1
        simp only [mmoVY_def, mmoVU1_def] at h1; omega
      · have h1 := congrArg (·.1.1) hp; dsimp only at h1; rw [hu] at h1
        simp only [mmoVY_def, mmoVU2_def] at h1; omega
    · obtain ⟨zc', hzc', hp⟩ := hmem_e5' _ _ _ hw' (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu)))))
      have hz'_lt := (mem_mmoBaseWithCap_lt H₀ m hzc').1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | hp | hp | hp | hp
      · have h1 := congrArg (·.1.1) hp; have h2 := congrArg (·.1.2) hp
        dsimp only at h1 h2; rw [hu] at h2; simp only [mmoVY_def] at h2
        have : zc'.1 = z := by omega
        exact Or.inl (by rw [h1, this])
      · have h2 := congrArg (·.1.2) hp; dsimp only at h2; rw [hu] at h2
        simp only [mmoVY_def, mmoVU1_def] at h2; omega
      · have h2 := congrArg (·.1.2) hp; dsimp only at h2; rw [hu] at h2
        simp only [mmoVY_def, mmoVU2_def] at h2; omega
      · have h2 := congrArg (·.1.2) hp; dsimp only at h2; rw [hu] at h2
        simp only [mmoVY_def, mmoVU3_def] at h2; omega
      · have h2 := congrArg (·.1.2) hp; dsimp only at h2; rw [hu] at h2
        simp only [mmoVY_def, mmoVU3_def] at h2; omega
  · rcases hor with ⟨w', hw'⟩ | ⟨w', hw'⟩
    · obtain ⟨zc', hzc', hp⟩ := hmem_e5' _ _ _ hw' (Or.inr (Or.inl hu))
      have hz'_lt := (mem_mmoBaseWithCap_lt H₀ m hzc').1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | hp | hp | hp | hp
      · have h1 := congrArg (·.1.1) hp; dsimp only at h1; rw [hu] at h1
        simp only [mmoVU1_def] at h1; omega
      · have h1 := congrArg (·.1.1) hp; dsimp only at h1; rw [hu] at h1
        simp only [mmoVY_def, mmoVU1_def] at h1; omega
      · have h1 := congrArg (·.1.1) hp; have h2 := congrArg (·.1.2) hp
        dsimp only at h1 h2; rw [hu] at h1; simp only [mmoVU1_def] at h1
        have : zc'.1 = z := by omega
        exact Or.inr (Or.inl (by rw [h2, this]))
      · have h1 := congrArg (·.1.1) hp; have h2 := congrArg (·.1.2) hp
        dsimp only at h1 h2; rw [hu] at h1; simp only [mmoVU1_def] at h1
        have : zc'.1 = z := by omega
        exact Or.inr (Or.inr (by rw [h2, this]))
      · have h1 := congrArg (·.1.1) hp; dsimp only at h1; rw [hu] at h1
        simp only [mmoVU1_def, mmoVU2_def] at h1; omega
    · obtain ⟨zc', hzc', hp⟩ := hmem_e5' _ _ _ hw'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu))))))
      have hz'_lt := (mem_mmoBaseWithCap_lt H₀ m hzc').1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | hp | hp | hp | hp
      · have h2 := congrArg (·.1.2) hp; dsimp only at h2; rw [hu] at h2
        simp only [mmoVY_def, mmoVU1_def] at h2; omega
      · have h1 := congrArg (·.1.1) hp; have h2 := congrArg (·.1.2) hp
        dsimp only at h1 h2; rw [hu] at h2; simp only [mmoVU1_def] at h2
        have : zc'.1 = z := by omega
        exact Or.inl (by rw [h1, this])
      · have h2 := congrArg (·.1.2) hp; dsimp only at h2; rw [hu] at h2
        simp only [mmoVU1_def, mmoVU2_def] at h2; omega
      · have h2 := congrArg (·.1.2) hp; dsimp only at h2; rw [hu] at h2
        simp only [mmoVU1_def, mmoVU3_def] at h2; omega
      · have h2 := congrArg (·.1.2) hp; dsimp only at h2; rw [hu] at h2
        simp only [mmoVU1_def, mmoVU3_def] at h2; omega
  · rcases hor with ⟨w', hw'⟩ | ⟨w', hw'⟩
    · obtain ⟨zc', hzc', hp⟩ := hmem_e5' _ _ _ hw' (Or.inr (Or.inr (Or.inl hu)))
      have hz'_lt := (mem_mmoBaseWithCap_lt H₀ m hzc').1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | hp | hp | hp | hp
      · have h1 := congrArg (·.1.1) hp; dsimp only at h1; rw [hu] at h1
        simp only [mmoVU2_def] at h1; omega
      · have h1 := congrArg (·.1.1) hp; dsimp only at h1; rw [hu] at h1
        simp only [mmoVY_def, mmoVU2_def] at h1; omega
      · have h1 := congrArg (·.1.1) hp; dsimp only at h1; rw [hu] at h1
        simp only [mmoVU1_def, mmoVU2_def] at h1; omega
      · have h1 := congrArg (·.1.1) hp; dsimp only at h1; rw [hu] at h1
        simp only [mmoVU1_def, mmoVU2_def] at h1; omega
      · have h1 := congrArg (·.1.1) hp; have h2 := congrArg (·.1.2) hp
        dsimp only at h1 h2; rw [hu] at h1; simp only [mmoVU2_def] at h1
        have : zc'.1 = z := by omega
        exact Or.inr (by rw [h2, this])
    · obtain ⟨zc', hzc', hp⟩ := hmem_e5' _ _ _ hw'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hu)))))))
      have hz'_lt := (mem_mmoBaseWithCap_lt H₀ m hzc').1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | hp | hp | hp | hp
      · have h2 := congrArg (·.1.2) hp; dsimp only at h2; rw [hu] at h2
        simp only [mmoVY_def, mmoVU2_def] at h2; omega
      · have h2 := congrArg (·.1.2) hp; dsimp only at h2; rw [hu] at h2
        simp only [mmoVU1_def, mmoVU2_def] at h2; omega
      · have h1 := congrArg (·.1.1) hp; have h2 := congrArg (·.1.2) hp
        dsimp only at h1 h2; rw [hu] at h2; simp only [mmoVU2_def] at h2
        have : zc'.1 = z := by omega
        exact Or.inl (by rw [h1, this])
      · have h2 := congrArg (·.1.2) hp; dsimp only at h2; rw [hu] at h2
        simp only [mmoVU2_def, mmoVU3_def] at h2; omega
      · have h2 := congrArg (·.1.2) hp; dsimp only at h2; rw [hu] at h2
        simp only [mmoVU2_def, mmoVU3_def] at h2; omega
  · rcases hor with ⟨w', hw'⟩ | ⟨w', hw'⟩
    · exfalso
      obtain ⟨zc', hzc', hp⟩ := hmem_e5' _ _ _ hw' (Or.inr (Or.inr (Or.inr (Or.inl hu))))
      have hz'_lt := (mem_mmoBaseWithCap_lt H₀ m hzc').1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | hp | hp | hp | hp <;>
      · have h1 := congrArg (·.1.1) hp; dsimp only at h1; rw [hu] at h1
        simp only [mmoVY_def, mmoVU1_def, mmoVU2_def, mmoVU3_def] at h1; omega
    · obtain ⟨zc', hzc', hp⟩ := hmem_e5' _ _ _ hw'
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hu)))))))
      have hz'_lt := (mem_mmoBaseWithCap_lt H₀ m hzc').1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with hp | hp | hp | hp | hp
      · have h2 := congrArg (·.1.2) hp; dsimp only at h2; rw [hu] at h2
        simp only [mmoVY_def, mmoVU3_def] at h2; omega
      · have h2 := congrArg (·.1.2) hp; dsimp only at h2; rw [hu] at h2
        simp only [mmoVU1_def, mmoVU3_def] at h2; omega
      · have h2 := congrArg (·.1.2) hp; dsimp only at h2; rw [hu] at h2
        simp only [mmoVU2_def, mmoVU3_def] at h2; omega
      · have h1 := congrArg (·.1.1) hp; have h2 := congrArg (·.1.2) hp
        dsimp only at h1 h2; rw [hu] at h2; simp only [mmoVU3_def] at h2
        have : zc'.1 = z := by omega
        exact Or.inl (by rw [h1, this])
      · have h1 := congrArg (·.1.1) hp; have h2 := congrArg (·.1.2) hp
        dsimp only at h1 h2; rw [hu] at h2; simp only [mmoVU3_def] at h2
        have : zc'.1 = z := by omega
        exact Or.inr (by rw [h1, this])

/-- Any `m`-clique in `H₀` induces a valid weighted orientation of `cliqueToMMOMain H₀ m`. -/
theorem clique_to_mmoMain_mem {H₀ : Cslib.Complexity.Graph} {m : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length)
    (hmem : (⟨H₀, m⟩ : CliqueInstance) ∈ Clique) :
    cliqueToMMOMain H₀ m ∈ MinMaxOutdegree := by
  classical
  let x := cliqueToMMOMain H₀ m
  let N₀ := H₀.distinctVertices.length
  let n := 2 * N₀
  let E₂ := (mmoOrdEdges H₀).length
  let N_base := mmoNBase m n E₂
  let r := (mmoParams H₀ m).2.2.2
  have hbn := mmoParams_bounds H₀ hm hE
  have hp := mmoWeightedEdges_props H₀ hm hE
  have hvalid : x.ValidWeights := by
    refine ⟨by change 1 ≤ r; dsimp only [r]; omega, fun u v huv => ?_⟩
    rcases (main_adj_iff_mem hm hE u v).mp huv with ⟨w, hw⟩ | ⟨w, hw⟩
    · rw [main_edgeWeight_of_mem hm hE hw]; exact (hp.1 _ hw).2.1
    · rw [x.edgeWeight_comm u.val v.val, main_edgeWeight_of_mem hm hE hw]; exact (hp.1 _ hw).2.1
  obtain ⟨S, hS_sub, hS_cl⟩ := mem_Clique_iff.mp hmem
  have hS_cliq := hS_cl.1
  have hS_card := hS_cl.2
  have hS_nodup := Finset.nodup_toList S
  let sl := S.toList
  have hsl_len : sl.length = m := by simpa [sl] using hS_card
  have hk_exists : ∀ i : ℕ, ∃ v : ℕ,
      (hi : i < m) → v < n ∧ v < N₀ ∧
        H₀.distinctVertices.getD v 0 = sl.getD i 0 := fun i => by
    by_cases hi : i < m
    · have hi_lt : i < sl.length := by omega
      have hmem_s : sl[i] ∈ S := Finset.mem_toList.mp (List.getElem_mem hi_lt)
      have hmem_v : sl[i] ∈ H₀.vertices := hS_sub _ hmem_s
      have hmem_d : sl[i] ∈ H₀.distinctVertices := Graph.mem_distinctVertices.mpr hmem_v
      obtain ⟨v, hv, hveq⟩ := List.mem_iff_getElem.mp hmem_d
      refine ⟨v, fun _ => ⟨by omega, hv, ?_⟩⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some, hveq]
    · exact ⟨0, fun hi' => absurd hi' hi⟩
  choose kFn hk_spec using hk_exists
  have hk_lt : ∀ i < m, kFn i < n := fun i hi => (hk_spec i hi).1
  have hidx_exists : ∀ i j : ℕ, ∃ idx : ℕ,
      (hij : i < j) → (hj : j < m) →
        idx < E₂ ∧ (mmoOrdEdges H₀).getD idx (0, 0) = (kFn i, kFn j) := fun i j => by
    by_cases hcond : i < j ∧ j < m
    · obtain ⟨hij, hj⟩ := hcond
      have hi : i < m := lt_trans hij hj
      have hi_lt : i < sl.length := by omega
      have hj_lt : j < sl.length := by omega
      have hne_idx : sl[i] ≠ sl[j] := fun heq => by
        have := hS_nodup.getElem_inj_iff.mp heq
        omega
      have hiS : sl[i] ∈ S := Finset.mem_toList.mp (List.getElem_mem hi_lt)
      have hjS : sl[j] ∈ S := Finset.mem_toList.mp (List.getElem_mem hj_lt)
      have hadjH : H₀.toSimpleGraph.Adj sl[i] sl[j] := hS_cliq hiS hjS hne_idx
      have hadjB : H₀.adjBool (H₀.distinctVertices.getD (kFn i) 0)
          (H₀.distinctVertices.getD (kFn j) 0) = true := by
        rw [(hk_spec i hi).2.2, (hk_spec j hj).2.2]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
        exact (Graph.adjBool_eq_true_iff _ _ _).mpr hadjH
      have hne_k : kFn i ≠ kFn j := fun h => hne_idx (by
        have h1 := (hk_spec i hi).2.2; have h2 := (hk_spec j hj).2.2
        rw [h] at h1
        have hs1 : sl.getD i 0 = sl[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
        have hs2 : sl.getD j 0 = sl[j] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some]
        rw [← hs1, ← hs2, ← h1, ← h2])
      have hmir : mirrorAdjBool H₀ N₀ (kFn i) (kFn j) = true := by
        rw [mirrorAdjBool_def]
        have hc : decide (kFn i < N₀ ∧ kFn j < N₀) = true :=
          decide_eq_true ⟨(hk_spec i hi).2.1, (hk_spec j hj).2.1⟩
        simp only [hc, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hne_k, hadjB⟩
      have hmem_e : (kFn i, kFn j) ∈ mmoOrdEdges H₀ := mem_mmoOrdEdges_iff.mpr hmir
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hmem_e
      refine ⟨idx, fun _ _ => ⟨hidx_lt, ?_⟩⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some, hidx_eq]
    · exact ⟨0, fun hij hj => absurd ⟨hij, hj⟩ hcond⟩
  choose idxFn hidx_spec using hidx_exists
  have hidx_lt : ∀ i j, i < j → j < m → idxFn i j < E₂ := fun i j hij hj =>
    (hidx_spec i j hij hj).1
  have hidx_match : ∀ i j, i < j → j < m →
      (mmoOrdEdges H₀).getD (idxFn i j) (0, 0) = (kFn i, kFn j) := fun i j hij hj =>
    (hidx_spec i j hij hj).2
  refine ⟨hvalid, mmoFwdDir H₀ m kFn idxFn, ?_, ?_⟩
  · intro u v huv
    have hne : u.val ≠ v.val := fun h => huv.ne (Subtype.ext h)
    rcases lt_or_gt_of_ne hne with h | h
    · have hn : ¬ v.val < u.val := by omega
      rw [mmoFwdDir_def, mmoFwdDir_def, if_t h, if_f hn, Bool.not_not]
    · have hn : ¬ u.val < v.val := by omega
      rw [mmoFwdDir_def, mmoFwdDir_def, if_f hn, if_t h]
  · intro u
    by_cases hu_base : u.val < N_base
    · obtain ⟨cz, hzc⟩ := mem_mmoBaseWithCap_of_lt_nBase u.2 hu_base
      have hu_eq : u = ⟨u.val, mem_verts_of_base hzc⟩ := rfl
      let F := Finset.univ.filter (fun w : {v // v ∈ x.graph.vertices} =>
        x.toSimpleGraph.Adj u w ∧ mmoFwdDir H₀ m kFn idxFn u w = true)
      let F_lt := F.filter (fun w => w.val < N_base)
      let F_ge := F.filter (fun w => N_base ≤ w.val)
      have hpart : F = F_lt ∪ F_ge := by
        ext w; simp only [F_lt, F_ge, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hw; rcases lt_or_ge w.val N_base with h | h
          · exact Or.inl ⟨hw, h⟩
          · exact Or.inr ⟨hw, h⟩
        · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
      have hdisj : Disjoint F_lt F_ge := by
        rw [Finset.disjoint_left]; intro w h1 h2
        have a := (Finset.mem_filter.mp h1).2
        have b := (Finset.mem_filter.mp h2).2
        omega
      have hlt_eq : F_lt = Finset.univ.filter (fun w : {v // v ∈ x.graph.vertices} =>
          w.val < N_base ∧ x.toSimpleGraph.Adj ⟨u.val, mem_verts_of_base hzc⟩ w ∧
            mmoFwdDir H₀ m kFn idxFn ⟨u.val, mem_verts_of_base hzc⟩ w = true) := by
        ext w; simp only [F_lt, F, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hsum_base := forward_outdeg_base hm hE hzc kFn hk_lt idxFn hidx_lt hidx_match
      rw [mmoFwdBaseOutdeg_def] at hsum_base
      have hF_lt_sum : ∑ w ∈ F_lt, x.edgeWeight u.val w.val = cz := by
        rw [hlt_eq]; exact hsum_base
      have hF_ge_sub : F_ge ⊆
          {⟨mmoVY N_base u.val, (mem_verts_tail hzc).1⟩} := by
        intro w hw
        have hwf := Finset.mem_filter.mp hw
        have hwf1 := Finset.mem_filter.mp hwf.1
        have hw_eq := base_to_tail_only hm hE hzc hwf.2 hwf1.2.1
        exact Finset.mem_singleton.mpr (Subtype.ext hw_eq)
      have he5 := mem_e5_of_tail hzc
      have hw_tail : x.edgeWeight u.val (mmoVY N_base u.val) = r - cz := by
        exact main_edgeWeight_of_mem hm hE he5.1
      have hF_ge_le : ∑ w ∈ F_ge, x.edgeWeight u.val w.val ≤ r - cz := by
        calc ∑ w ∈ F_ge, x.edgeWeight u.val w.val
            ≤ ∑ w ∈ ({⟨mmoVY N_base u.val, (mem_verts_tail hzc).1⟩} :
                Finset {v // v ∈ x.graph.vertices}), x.edgeWeight u.val w.val :=
              Finset.sum_le_sum_of_subset hF_ge_sub
          _ = r - cz := by rw [Finset.sum_singleton]; exact hw_tail
      have hcz_lt_r : cz < r := by
        have h1 := ((hp.1 _ he5.1).2.1)
        dsimp only [r] at h1 ⊢; omega
      change ∑ w ∈ F, x.edgeWeight u.val w.val ≤ r
      rw [hpart, Finset.sum_union hdisj, hF_lt_sum]
      omega
    · have hu_mem := u.2
      simp only [cliqueToMMOMain_def] at hu_mem
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
        List.not_mem_nil, or_false, Prod.exists] at hu_mem
      rcases hu_mem with ⟨a, ca, hca, haeq⟩ | ⟨z, ⟨z0, cz0, hzc0, hz0_eq⟩, htail⟩
      · exfalso; have hlt := (mem_mmoBaseWithCap_lt H₀ m hca).1
        rw [haeq] at hlt; exact hu_base hlt
      · subst hz0_eq
        let zc : ℕ × ℕ := (z0, cz0)
        have hzc : zc ∈ mmoBaseWithCap H₀ m := hzc0
        have hz_lt := (mem_mmoBaseWithCap_lt H₀ m hzc).1
        have htv := mem_verts_tail hzc
        have he5 := mem_e5_of_tail hzc
        let F := Finset.univ.filter (fun w : {v // v ∈ x.graph.vertices} =>
          x.toSimpleGraph.Adj u w ∧ mmoFwdDir H₀ m kFn idxFn u w = true)
        rcases htail with hu_eq | hu_eq | hu_eq | hu_eq
        · have hsub : F ⊆ {⟨mmoVU1 N_base zc.1, htv.2.1⟩} := by
            intro w hw
            have hwf := Finset.mem_filter.mp hw
            rcases (tail_adj_exact hm hE hzc hwf.2.1).1 hu_eq with hw_z | hw_1
            · exfalso
              have hlt_zw : w.val < u.val := by
                rw [hw_z, hu_eq]; simp only [mmoVY_def]; omega
              have hnlt : ¬ u.val < w.val := by omega
              have hd := hwf.2.2
              rw [mmoFwdDir_def, if_f hnlt, hw_z, hu_eq,
                mmoOrientForward_base_tail hz_lt (by simp [mmoVY_def])] at hd
              simp at hd
            · exact Finset.mem_singleton.mpr (Subtype.ext hw_1)
          have hw_r : x.edgeWeight u.val (mmoVU1 N_base zc.1) = r := by
            rw [hu_eq]; exact main_edgeWeight_of_mem hm hE he5.2.1
          change ∑ w ∈ F, x.edgeWeight u.val w.val ≤ r
          calc ∑ w ∈ F, x.edgeWeight u.val w.val
              ≤ ∑ w ∈ ({⟨mmoVU1 N_base zc.1, htv.2.1⟩} :
                  Finset {v // v ∈ x.graph.vertices}), x.edgeWeight u.val w.val :=
                Finset.sum_le_sum_of_subset hsub
            _ = r := by rw [Finset.sum_singleton]; exact hw_r
        · have hsub : F ⊆ {⟨mmoVU2 N_base zc.1, htv.2.2.1⟩} := by
            intro w hw
            have hwf := Finset.mem_filter.mp hw
            rcases (tail_adj_exact hm hE hzc hwf.2.1).2.1 hu_eq with hw_y | hw_2 | hw_3
            · exfalso
              have hlt_yw : w.val < u.val := by
                rw [hw_y, hu_eq]; simp only [mmoVY_def, mmoVU1_def]; omega
              have hnlt : ¬ u.val < w.val := by omega
              have hd := hwf.2.2
              rw [mmoFwdDir_def, if_f hnlt, hw_y, hu_eq, mmoOrientForward_tail_01] at hd
              simp at hd
            · exact Finset.mem_singleton.mpr (Subtype.ext hw_2)
            · exfalso
              have hlt_u3 : u.val < w.val := by
                rw [hu_eq, hw_3]; simp only [mmoVU1_def, mmoVU3_def]; omega
              have hd := hwf.2.2
              rw [mmoFwdDir_def, if_t hlt_u3, hu_eq, hw_3, mmoOrientForward_tail_13] at hd
              simp at hd
          have hw_r : x.edgeWeight u.val (mmoVU2 N_base zc.1) = r := by
            rw [hu_eq]; exact main_edgeWeight_of_mem hm hE he5.2.2.1
          change ∑ w ∈ F, x.edgeWeight u.val w.val ≤ r
          calc ∑ w ∈ F, x.edgeWeight u.val w.val
              ≤ ∑ w ∈ ({⟨mmoVU2 N_base zc.1, htv.2.2.1⟩} :
                  Finset {v // v ∈ x.graph.vertices}), x.edgeWeight u.val w.val :=
                Finset.sum_le_sum_of_subset hsub
            _ = r := by rw [Finset.sum_singleton]; exact hw_r
        · have hsub : F ⊆ {⟨mmoVU3 N_base zc.1, htv.2.2.2⟩} := by
            intro w hw
            have hwf := Finset.mem_filter.mp hw
            rcases (tail_adj_exact hm hE hzc hwf.2.1).2.2.1 hu_eq with hw_1 | hw_3
            · exfalso
              have hlt_12 : w.val < u.val := by
                rw [hw_1, hu_eq]; simp only [mmoVU1_def, mmoVU2_def]; omega
              have hnlt : ¬ u.val < w.val := by omega
              have hd := hwf.2.2
              rw [mmoFwdDir_def, if_f hnlt, hw_1, hu_eq, mmoOrientForward_tail_12] at hd
              simp at hd
            · exact Finset.mem_singleton.mpr (Subtype.ext hw_3)
          have hw_r : x.edgeWeight u.val (mmoVU3 N_base zc.1) = r := by
            rw [hu_eq]; exact main_edgeWeight_of_mem hm hE he5.2.2.2.2
          change ∑ w ∈ F, x.edgeWeight u.val w.val ≤ r
          calc ∑ w ∈ F, x.edgeWeight u.val w.val
              ≤ ∑ w ∈ ({⟨mmoVU3 N_base zc.1, htv.2.2.2⟩} :
                  Finset {v // v ∈ x.graph.vertices}), x.edgeWeight u.val w.val :=
                Finset.sum_le_sum_of_subset hsub
            _ = r := by rw [Finset.sum_singleton]; exact hw_r
        · have hsub : F ⊆ {⟨mmoVU1 N_base zc.1, htv.2.1⟩} := by
            intro w hw
            have hwf := Finset.mem_filter.mp hw
            rcases (tail_adj_exact hm hE hzc hwf.2.1).2.2.2 hu_eq with hw_1 | hw_2
            · exact Finset.mem_singleton.mpr (Subtype.ext hw_1)
            · exfalso
              have hlt_23 : w.val < u.val := by
                rw [hw_2, hu_eq]; simp only [mmoVU2_def, mmoVU3_def]; omega
              have hnlt : ¬ u.val < w.val := by omega
              have hd := hwf.2.2
              rw [mmoFwdDir_def, if_f hnlt, hw_2, hu_eq, mmoOrientForward_tail_23] at hd
              simp at hd
          have hw_r : x.edgeWeight u.val (mmoVU1 N_base zc.1) = r := by
            rw [hu_eq, x.edgeWeight_comm]
            exact main_edgeWeight_of_mem hm hE he5.2.2.2.1
          change ∑ w ∈ F, x.edgeWeight u.val w.val ≤ r
          calc ∑ w ∈ F, x.edgeWeight u.val w.val
              ≤ ∑ w ∈ ({⟨mmoVU1 N_base zc.1, htv.2.1⟩} :
                  Finset {v // v ∈ x.graph.vertices}), x.edgeWeight u.val w.val :=
                Finset.sum_le_sum_of_subset hsub
            _ = r := by rw [Finset.sum_singleton]; exact hw_r

end ForwardCorrectness

end Papers.arxiv_2111_06267
