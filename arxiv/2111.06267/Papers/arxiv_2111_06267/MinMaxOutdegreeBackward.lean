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

public import Papers.arxiv_2111_06267.CliqueToMMO

/-!
# Backward Correctness of the `Clique → MinMaxOutdegree` Reduction

This module proves `clique_of_cliqueToMMOMain_mem`: any valid weighted orientation of
`cliqueToMMOMain H₀ m` with maximum outdegree at most `r` yields an `m`-clique in `H₀`.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators Cslib.Complexity

section BackwardCorrectness

private lemma eq_of_sub_eq {S a b : ℕ} (ha : a ≤ S) (hb : b ≤ S) (h : S - a = S - b) :
    a = b := by
  omega

private lemma finset_sum_mem_of_eq_pos {α : Type*}
    {F S : Finset α} {w : α → ℕ} (hsub : F ⊆ S) (hsum : ∑ x ∈ F, w x = ∑ x ∈ S, w x)
    (hpos : ∀ x ∈ S, 1 ≤ w x) : S ⊆ F := by
  classical
  intro x hx
  by_contra hnot
  have hins : insert x F ⊆ S := Finset.insert_subset_iff.mpr ⟨hx, hsub⟩
  have hle : ∑ y ∈ insert x F, w y ≤ ∑ y ∈ S, w y := Finset.sum_le_sum_of_subset hins
  rw [Finset.sum_insert hnot] at hle
  have hwx := hpos x hx
  omega

private lemma bool_not_true_eq_false {a b : Bool} (h1 : a = !b) (h2 : b = true) : a = false := by
  subst h2; exact h1

private lemma outBaseNat_eq_sum {H₀ : Cslib.Complexity.Graph} {m z : ℕ}
    (dir : {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices} →
      {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices} → Bool)
    (hz : z ∈ (cliqueToMMOMain H₀ m).graph.vertices)
    (hdec : DecidableRel (cliqueToMMOMain H₀ m).toSimpleGraph.Adj) :
    outBaseNat H₀ m dir z =
      @Finset.sum {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices} ℕ _
        (@Finset.univ.filter {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices}
          (fun v => v.val < mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length ∧
            (cliqueToMMOMain H₀ m).toSimpleGraph.Adj ⟨z, hz⟩ v ∧ dir ⟨z, hz⟩ v = true)
          (fun v => @instDecidableAnd _ _ (Nat.decLt _ _)
            (@instDecidableAnd _ _ (hdec ⟨z, hz⟩ v) (Bool.decEq _ _))))
        (fun v => (cliqueToMMOMain H₀ m).edgeWeight z v.val) := by
  rw [outBaseNat_def]
  dsimp only
  split_ifs
  convert rfl

private lemma mem_eBase_edgeWeight {H₀ : Cslib.Complexity.Graph} {m a b w : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length)
    (heb : ((a, b), w) ∈ mmoEBaseList H₀ m)
    (ha : a ∈ (cliqueToMMOMain H₀ m).graph.vertices)
    (hb : b ∈ (cliqueToMMOMain H₀ m).graph.vertices) :
    (cliqueToMMOMain H₀ m).toSimpleGraph.Adj ⟨a, ha⟩ ⟨b, hb⟩ ∧
      (cliqueToMMOMain H₀ m).edgeWeight a b = w ∧
      (cliqueToMMOMain H₀ m).edgeWeight b a = w ∧
      b < mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length := by
  have hw := eBase_mem_iff_weighted.mp heb
  have hadj := main_adj_of_mem hm hE hw.1 ha hb
  have hw1 := main_edgeWeight_of_mem hm hE hw.1
  have hw2 := ((cliqueToMMOMain H₀ m).edgeWeight_comm b a).trans hw1
  exact ⟨hadj, hw1, hw2, hw.2⟩

private lemma vs_lt_nBase {H₀ : Cslib.Complexity.Graph} {m i : ℕ} (hi : i < m) :
    mmoVS i < mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length := by
  have h1 := mmoVS_lt hi
  have h2 : m ≤ mmoCoreEnd m := by rw [mmoCoreEnd_def]; omega
  have h3 : mmoCoreEnd m ≤ mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  omega

private lemma vb_lt_nBase {H₀ : Cslib.Complexity.Graph} {m i j : ℕ} (hi : i < m) (hj : j < m) :
    mmoVB m i j < mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length := by
  have h1 := (mmoVB_range hi hj).2
  have h2 : m + m * m ≤ mmoCoreEnd m := by
    have : mmoCoreEnd m = m + 3 * (m * m) := by rw [mmoCoreEnd_def]; ring
    linarith [Nat.zero_le (m * m)]
  have h3 : mmoCoreEnd m ≤ mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  omega

private lemma vt_lt_nBase {H₀ : Cslib.Complexity.Graph} {m i j : ℕ} (hi : i < m) (hj : j < m) :
    mmoVT m i j < mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length := by
  have h1 := (mmoVT_range hi hj).2
  have h3 : mmoCoreEnd m ≤ mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  omega

/-- Any valid orientation of `cliqueToMMOMain H₀ m` yields an `m`-clique in `H₀`. -/
theorem clique_of_cliqueToMMOMain_mem {H₀ : Cslib.Complexity.Graph} {m : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length)
    (hmem : cliqueToMMOMain H₀ m ∈ MinMaxOutdegree) :
    (⟨H₀, m⟩ : CliqueInstance) ∈ Clique := by
  classical
  let x := cliqueToMMOMain H₀ m
  let N₀ := H₀.distinctVertices.length
  let n := 2 * N₀
  let E₂ := (mmoOrdEdges H₀).length
  let N_base := mmoNBase m n E₂
  let Wg := (mmoParams H₀ m).1
  let Wh := (mmoParams H₀ m).2.1
  let KB := (mmoParams H₀ m).2.2.1
  let SB := mmoSB H₀
  have hbn := mmoParams_bounds H₀ hm hE
  have hWg_pos : 0 < Wg := hbn.2.2.2.2.1
  have hWh_pos : 0 < Wh := hbn.2.2.2.2.2.2.1
  have hSB_ge : n + 1 ≤ SB := hbn.2.2.2.1
  obtain ⟨_, dir, hdir⟩ := hmem
  have hout := outBase_eq_cap_of_mem hm hE dir hdir
  have hVS_mem : ∀ i : Fin m, mmoVS i.val ∈ x.graph.vertices := fun i =>
    mem_verts_of_base (mem_mmoBaseWithCap_VS i.isLt)
  have hVG_mem : ∀ (i : Fin m) (v : Fin n), mmoVG m n i.val v.val ∈ x.graph.vertices :=
    fun i v => mem_verts_of_base (mem_mmoBaseWithCap_VG i.isLt v.isLt)
  have hVB_mem : ∀ (p q : Fin m) (hpq : p ≠ q), mmoVB m p.val q.val ∈ x.graph.vertices :=
    fun p q hpq => mem_verts_of_base (mem_mmoBaseWithCap_VB p.isLt q.isLt (Fin.val_ne_of_ne hpq))
  have hVBbar_mem : ∀ (p q : Fin m) (hpq : p ≠ q), mmoVBbar m p.val q.val ∈ x.graph.vertices :=
    fun p q hpq => mem_verts_of_base
      (mem_mmoBaseWithCap_VBbar p.isLt q.isLt (Fin.val_ne_of_ne hpq))
  have hVT_mem : ∀ (i j : Fin m) (hij : i < j), mmoVT m i.val j.val ∈ x.graph.vertices :=
    fun i j hij => mem_verts_of_base (mem_mmoBaseWithCap_VT i.isLt j.isLt hij)
  have hVH_mem : ∀ (i j : Fin m) (hij : i < j) (idx : Fin E₂),
      mmoVH m n E₂ i.val j.val idx.val ∈ x.graph.vertices :=
    fun i j hij idx => mem_verts_of_base (mem_mmoBaseWithCap_VH i.isLt j.isLt hij idx.isLt)
  have hv_exists : ∀ i : Fin m, ∃ v : Fin n,
      dir ⟨mmoVS i.val, hVS_mem i⟩ ⟨mmoVG m n i.val v.val, hVG_mem i v⟩ = true := by
    intro i
    let sV : {v // v ∈ x.graph.vertices} := ⟨mmoVS i.val, hVS_mem i⟩
    let F := Finset.univ.filter fun u : {v // v ∈ x.graph.vertices} =>
      u.val < N_base ∧ x.toSimpleGraph.Adj sV u ∧ dir sV u = true
    have hsum : ∑ u ∈ F, x.edgeWeight sV.val u.val = Wg := by
      have hout_i := hout _ (mem_mmoBaseWithCap_VS i.isLt)
      rwa [outBaseNat_eq_sum dir (hVS_mem i)] at hout_i
    have hne : F.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
      omega
    obtain ⟨u, hu⟩ := hne
    have huf := Finset.mem_filter.mp hu
    obtain ⟨v, hv, huv⟩ := base_edge_VS_only hm hE i.isLt huf.2.1 huf.2.2.1
    have hu_eq : u = ⟨mmoVG m n i.val v, hVG_mem i ⟨v, hv⟩⟩ := Subtype.ext huv
    exact ⟨⟨v, hv⟩, hu_eq ▸ huf.2.2.2⟩
  choose vChoice hvChoice using hv_exists
  have hv_unique : ∀ (i : Fin m) (v : Fin n), v ≠ vChoice i →
      dir ⟨mmoVS i.val, hVS_mem i⟩ ⟨mmoVG m n i.val v.val, hVG_mem i v⟩ = false := by
    intro i v hvne
    let sV : {v // v ∈ x.graph.vertices} := ⟨mmoVS i.val, hVS_mem i⟩
    let g0 : {v // v ∈ x.graph.vertices} :=
      ⟨mmoVG m n i.val (vChoice i).val, hVG_mem i (vChoice i)⟩
    let gv : {v // v ∈ x.graph.vertices} := ⟨mmoVG m n i.val v.val, hVG_mem i v⟩
    let F := Finset.univ.filter fun u : {v // v ∈ x.graph.vertices} =>
      u.val < N_base ∧ x.toSimpleGraph.Adj sV u ∧ dir sV u = true
    have hsum : ∑ u ∈ F, x.edgeWeight sV.val u.val = Wg := by
      have hout_i := hout _ (mem_mmoBaseWithCap_VS i.isLt)
      rwa [outBaseNat_eq_sum dir (hVS_mem i)] at hout_i
    have hg0 := mem_eBase_edgeWeight hm hE (mem_eBase_e1 i.isLt (vChoice i).isLt) sV.2 g0.2
    have hgv := mem_eBase_edgeWeight hm hE (mem_eBase_e1 i.isLt v.isLt) sV.2 gv.2
    have hg0_mem : g0 ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hg0.2.2.2, hg0.1, hvChoice i⟩
    have hne : g0 ≠ gv := fun h => by
      have h1 : mmoVG m n i.val (vChoice i).val = mmoVG m n i.val v.val := congrArg Subtype.val h
      simp only [mmoVG_def] at h1
      exact hvne (Fin.ext (by omega))
    by_contra hnot
    have hbt : dir sV gv = true := Bool.eq_true_of_not_eq_false hnot
    have hgv_mem : gv ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hgv.2.2.2, hgv.1, hbt⟩
    have hsub : ({g0, gv} : Finset _) ⊆ F :=
      Finset.insert_subset_iff.mpr ⟨hg0_mem, Finset.singleton_subset_iff.mpr hgv_mem⟩
    have hle := (Finset.sum_le_sum_of_subset hsub).trans_eq hsum
    rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton, hg0.2.1, hgv.2.1] at hle
    change (mmoParams H₀ m).1 + (mmoParams H₀ m).1 ≤ Wg at hle
    change 0 < (mmoParams H₀ m).1 at hWg_pos
    dsimp only [Wg] at hle
    omega
  have hB_gChoice : ∀ (i j : Fin m) (hij : i ≠ j),
      dir ⟨mmoVB m i.val j.val, hVB_mem i j hij⟩
        ⟨mmoVG m n i.val (vChoice i).val, hVG_mem i (vChoice i)⟩ = false := by
    intro i j hij
    let sV : {v // v ∈ x.graph.vertices} := ⟨mmoVS i.val, hVS_mem i⟩
    let g0 : {v // v ∈ x.graph.vertices} :=
      ⟨mmoVG m n i.val (vChoice i).val, hVG_mem i (vChoice i)⟩
    let F := Finset.univ.filter fun u : {v // v ∈ x.graph.vertices} =>
      u.val < N_base ∧ x.toSimpleGraph.Adj g0 u ∧ dir g0 u = true
    have hsum : ∑ u ∈ F, x.edgeWeight g0.val u.val = Wg := by
      have hout_g := hout _ (mem_mmoBaseWithCap_VG i.isLt (vChoice i).isLt)
      rwa [outBaseNat_eq_sum dir (hVG_mem i (vChoice i))] at hout_g
    have he1 := mem_eBase_edgeWeight hm hE (mem_eBase_e1 i.isLt (vChoice i).isLt) sV.2 g0.2
    have hg0_sV : dir g0 sV = false :=
      bool_not_true_eq_false (hdir.1 g0 sV he1.1.symm) (hvChoice i)
    let J : Finset (Fin m) := Finset.univ.filter (fun k => k ≠ i)
    let mkB : Fin m → {v // v ∈ x.graph.vertices} := fun k =>
      if hk : k ≠ i then ⟨mmoVB m i.val k.val, hVB_mem i k (Ne.symm hk)⟩ else g0
    let mkBbar : Fin m → {v // v ∈ x.graph.vertices} := fun k =>
      if hk : k ≠ i then ⟨mmoVBbar m i.val k.val, hVBbar_mem i k (Ne.symm hk)⟩ else g0
    let S : Finset {v // v ∈ x.graph.vertices} := J.image mkB ∪ J.image mkBbar
    have hmkB_val : ∀ k, k ∈ J → (mkB k).val = mmoVB m i.val k.val := fun k hk => by
      have hne : k ≠ i := (Finset.mem_filter.mp hk).2
      exact congrArg Subtype.val (by dsimp only [mkB]; split_ifs; rfl :
        mkB k = ⟨mmoVB m i.val k.val, hVB_mem i k (Ne.symm hne)⟩)
    have hmkBbar_val : ∀ k, k ∈ J → (mkBbar k).val = mmoVBbar m i.val k.val := fun k hk => by
      have hne : k ≠ i := (Finset.mem_filter.mp hk).2
      exact congrArg Subtype.val (by dsimp only [mkBbar]; split_ifs; rfl :
        mkBbar k = ⟨mmoVBbar m i.val k.val, hVBbar_mem i k (Ne.symm hne)⟩)
    have hF_sub : F ⊆ S := by
      intro u hu
      have huf := Finset.mem_filter.mp hu
      rcases base_edge_VG_only hm hE i.isLt (vChoice i).isLt huf.2.1 huf.2.2.1 with
        h_s | ⟨k, hk, hik, h_b | h_bb⟩
      · exfalso
        have hus : u = sV := Subtype.ext h_s
        rw [hus, hg0_sV] at huf
        exact Bool.false_ne_true huf.2.2.2
      · have hmemJ : (⟨k, hk⟩ : Fin m) ∈ J :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hik (congrArg Fin.val h).symm⟩
        refine Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨⟨k, hk⟩, hmemJ, ?_⟩))
        exact Subtype.ext ((hmkB_val ⟨k, hk⟩ hmemJ).trans h_b.symm)
      · have hmemJ : (⟨k, hk⟩ : Fin m) ∈ J :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hik (congrArg Fin.val h).symm⟩
        refine Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨⟨k, hk⟩, hmemJ, ?_⟩))
        exact Subtype.ext ((hmkBbar_val ⟨k, hk⟩ hmemJ).trans h_bb.symm)
    have hdisj : Disjoint (J.image mkB) (J.image mkBbar) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      obtain ⟨k1, hk1, rfl⟩ := Finset.mem_image.mp hu1
      obtain ⟨k2, hk2, heq⟩ := Finset.mem_image.mp hu2
      have hv1 := hmkB_val k1 hk1
      have hv2 := hmkBbar_val k2 hk2
      have hvb1 := mmoVB_range i.isLt k1.isLt
      have hvb2 := mmoVBbar_range i.isLt k2.isLt
      have hveq : (mkB k1).val = (mkBbar k2).val := congrArg Subtype.val heq.symm
      rw [hv1, hv2] at hveq
      omega
    have hinjB : Set.InjOn mkB J := fun k1 hk1 k2 hk2 heq => by
      have hveq : (mkB k1).val = (mkB k2).val := congrArg Subtype.val heq
      rw [hmkB_val k1 hk1, hmkB_val k2 hk2] at hveq
      simp only [mmoVB_def] at hveq
      exact Fin.ext (by omega)
    have hinjBbar : Set.InjOn mkBbar J := fun k1 hk1 k2 hk2 heq => by
      have hveq : (mkBbar k1).val = (mkBbar k2).val := congrArg Subtype.val heq
      rw [hmkBbar_val k1 hk1, hmkBbar_val k2 hk2] at hveq
      simp only [mmoVBbar_def] at hveq
      exact Fin.ext (by omega)
    have hS_sum : ∑ u ∈ S, x.edgeWeight g0.val u.val = Wg := by
      rw [Finset.sum_union hdisj, Finset.sum_image hinjB, Finset.sum_image hinjBbar,
        ← Finset.sum_add_distrib]
      have hterm : ∀ k ∈ J, x.edgeWeight g0.val (mkB k).val +
          x.edgeWeight g0.val (mkBbar k).val = n + 1 := by
        intro k hk
        have hki : k ≠ i := (Finset.mem_filter.mp hk).2
        have hb := mem_eBase_edgeWeight hm hE
          (mem_eBase_e2B i.isLt k.isLt (Ne.symm (Fin.val_ne_of_ne hki)) (vChoice i).isLt)
          (hVB_mem i k (Ne.symm hki)) g0.2
        have hbb := mem_eBase_edgeWeight hm hE
          (mem_eBase_e2Bbar i.isLt k.isLt (Ne.symm (Fin.val_ne_of_ne hki)) (vChoice i).isLt)
          (hVBbar_mem i k (Ne.symm hki)) g0.2
        rw [hmkB_val k hk, hmkBbar_val k hk, hb.2.2.1, hbb.2.2.1]
        have hlt := (vChoice i).isLt
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      have hcardJ : J.card = m - 1 := by
        have : J = Finset.univ.erase i := by ext k; simp [J]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      rw [hcardJ]
      rfl
    have hS_pos : ∀ u ∈ S, 1 ≤ x.edgeWeight g0.val u.val := by
      intro u hu
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
        have hki : k ≠ i := (Finset.mem_filter.mp hk).2
        have hb := mem_eBase_edgeWeight hm hE
          (mem_eBase_e2B i.isLt k.isLt (Ne.symm (Fin.val_ne_of_ne hki)) (vChoice i).isLt)
          (hVB_mem i k (Ne.symm hki)) g0.2
        rw [hmkB_val k hk, hb.2.2.1]; omega
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
        have hki : k ≠ i := (Finset.mem_filter.mp hk).2
        have hbb := mem_eBase_edgeWeight hm hE
          (mem_eBase_e2Bbar i.isLt k.isLt (Ne.symm (Fin.val_ne_of_ne hki)) (vChoice i).isLt)
          (hVBbar_mem i k (Ne.symm hki)) g0.2
        rw [hmkBbar_val k hk, hbb.2.2.1]
        have := (vChoice i).isLt; omega
    have hsub2 := finset_sum_mem_of_eq_pos hF_sub (hsum.trans hS_sum.symm) hS_pos
    have hj_mem : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hij⟩
    have hj_F : mkB j ∈ F := hsub2 (Finset.mem_union.mpr
      (Or.inl (Finset.mem_image.mpr ⟨j, hj_mem, rfl⟩)))
    have hdir_gB : dir g0 (mkB j) = true := (Finset.mem_filter.mp hj_F).2.2.2
    have hmkB_eq : mkB j = ⟨mmoVB m i.val j.val, hVB_mem i j hij⟩ :=
      Subtype.ext (hmkB_val j hj_mem)
    have hbg := mem_eBase_edgeWeight hm hE
      (mem_eBase_e2B i.isLt j.isLt (Fin.val_ne_of_ne hij) (vChoice i).isLt)
      (hVB_mem i j hij) g0.2
    rw [hmkB_eq] at hdir_gB
    exact bool_not_true_eq_false (hdir.1 _ g0 hbg.1) hdir_gB
  have hB_gOther : ∀ (i j : Fin m) (hij : i ≠ j) (v : Fin n), v ≠ vChoice i →
      dir ⟨mmoVB m i.val j.val, hVB_mem i j hij⟩ ⟨mmoVG m n i.val v.val, hVG_mem i v⟩ =
        true := by
    intro i j hij v hvne
    let sV : {v // v ∈ x.graph.vertices} := ⟨mmoVS i.val, hVS_mem i⟩
    let gv : {v // v ∈ x.graph.vertices} := ⟨mmoVG m n i.val v.val, hVG_mem i v⟩
    let bV : {v // v ∈ x.graph.vertices} := ⟨mmoVB m i.val j.val, hVB_mem i j hij⟩
    let F := Finset.univ.filter fun u : {v // v ∈ x.graph.vertices} =>
      u.val < N_base ∧ x.toSimpleGraph.Adj gv u ∧ dir gv u = true
    have hsum : ∑ u ∈ F, x.edgeWeight gv.val u.val = Wg := by
      have hout_g := hout _ (mem_mmoBaseWithCap_VG i.isLt v.isLt)
      rwa [outBaseNat_eq_sum dir (hVG_mem i v)] at hout_g
    have he1 := mem_eBase_edgeWeight hm hE (mem_eBase_e1 i.isLt v.isLt) sV.2 gv.2
    have hgv_sV : dir gv sV = true := by
      have hd := hdir.1 sV gv he1.1
      rw [hv_unique i v hvne] at hd
      simpa using hd
    have hs_mem : sV ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, vs_lt_nBase i.isLt, he1.1.symm, hgv_sV⟩
    have hbg := mem_eBase_edgeWeight hm hE
      (mem_eBase_e2B i.isLt j.isLt (Fin.val_ne_of_ne hij) v.isLt) bV.2 gv.2
    have hgv_bV : dir gv bV = false := by
      by_contra hnot
      have hbt : dir gv bV = true := Bool.eq_true_of_not_eq_false hnot
      have hne : sV ≠ bV := fun h => by
        have h1 := congrArg Subtype.val h
        dsimp only [sV, bV] at h1
        have := mmoVS_lt i.isLt; have := (mmoVB_range i.isLt j.isLt).1; omega
      have hb_mem : bV ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, vb_lt_nBase i.isLt j.isLt, hbg.1.symm, hbt⟩
      have hsub : ({sV, bV} : Finset _) ⊆ F :=
        Finset.insert_subset_iff.mpr ⟨hs_mem, Finset.singleton_subset_iff.mpr hb_mem⟩
      have hle := (Finset.sum_le_sum_of_subset hsub).trans_eq hsum
      rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton, he1.2.2.1, hbg.2.2.1] at hle
      dsimp only [Wg] at hle hWg_pos
      omega
    have hd := hdir.1 gv bV hbg.1.symm
    rw [hgv_bV] at hd
    simpa using hd.symm
  have hT_unique : ∀ (i j : Fin m) (hij : i < j), ∃ idxStar : Fin E₂,
      (∀ idx : Fin E₂, idx ≠ idxStar →
        dir ⟨mmoVH m n E₂ i.val j.val idx.val, hVH_mem i j hij idx⟩
          ⟨mmoVT m i.val j.val, hVT_mem i j hij⟩ = true) := by
    intro i j hij
    let tV : {v // v ∈ x.graph.vertices} := ⟨mmoVT m i.val j.val, hVT_mem i j hij⟩
    let F := Finset.univ.filter fun u : {v // v ∈ x.graph.vertices} =>
      u.val < N_base ∧ x.toSimpleGraph.Adj tV u ∧ dir tV u = true
    have hsum : ∑ u ∈ F, x.edgeWeight tV.val u.val = Wh := by
      have hout_t := hout _ (mem_mmoBaseWithCap_VT i.isLt j.isLt hij)
      rwa [outBaseNat_eq_sum dir (hVT_mem i j hij)] at hout_t
    have hne : F.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
      omega
    obtain ⟨u0, hu0⟩ := hne
    have hu0f := Finset.mem_filter.mp hu0
    obtain ⟨idx0, hidx0, hu0_eq⟩ := base_edge_VT_only hm hE i.isLt j.isLt hij hu0f.2.1 hu0f.2.2.1
    let idxStar : Fin E₂ := ⟨idx0, hidx0⟩
    have hu0_sub : u0 = ⟨mmoVH m n E₂ i.val j.val idx0, hVH_mem i j hij idxStar⟩ :=
      Subtype.ext hu0_eq
    refine ⟨idxStar, fun idx hidx => ?_⟩
    let hV : {v // v ∈ x.graph.vertices} :=
      ⟨mmoVH m n E₂ i.val j.val idx.val, hVH_mem i j hij idx⟩
    have he3 := mem_eBase_edgeWeight hm hE (mem_eBase_e3 i.isLt j.isLt hij idx.isLt) tV.2 hV.2
    have hth : dir tV hV = false := by
      by_contra hnot
      have hbt : dir tV hV = true := Bool.eq_true_of_not_eq_false hnot
      have hh_mem : hV ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, he3.2.2.2, he3.1, hbt⟩
      have hne0 : u0 ≠ hV := fun h => by
        have h1 := congrArg Subtype.val (hu0_sub.symm.trans h)
        dsimp only [hV] at h1
        simp only [mmoVH_def] at h1
        exact hidx (Fin.ext (by dsimp only [idxStar]; omega))
      have hsub : ({u0, hV} : Finset _) ⊆ F :=
        Finset.insert_subset_iff.mpr ⟨hu0, Finset.singleton_subset_iff.mpr hh_mem⟩
      have hle := (Finset.sum_le_sum_of_subset hsub).trans_eq hsum
      have hw_u0 : x.edgeWeight tV.val u0.val = Wh := by
        rw [hu0_sub]
        exact (mem_eBase_edgeWeight hm hE (mem_eBase_e3 i.isLt j.isLt hij hidx0) tV.2
          (hVH_mem i j hij idxStar)).2.1
      rw [Finset.sum_insert (by simp [hne0]), Finset.sum_singleton, hw_u0, he3.2.1] at hle
      dsimp only [Wh] at hle hWh_pos
      omega
    have hd := hdir.1 tV hV he3.1
    rw [hth] at hd
    simpa using hd.symm
  have hVB_sum_H : ∀ (p q : Fin m) (hpq : p ≠ q),
      let i := min p q
      let j := max p q
      ∑ idx ∈ Finset.univ.filter (fun idx : Fin E₂ =>
          dir ⟨mmoVB m p.val q.val, hVB_mem p q hpq⟩
            ⟨mmoVH m n E₂ i.val j.val idx.val,
              hVH_mem i j (lt_of_le_of_ne min_le_max (by
                dsimp only [i, j]
                rcases lt_or_gt_of_ne hpq with h | h
                · rw [min_eq_left h.le, max_eq_right h.le]; exact h.ne
                · rw [min_eq_right h.le, max_eq_left h.le]; exact h.ne)) idx⟩ = true),
          (if p < q then n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).1
           else n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).2) =
        SB - (n - (vChoice p).val) := by
    intro p q hpq i j
    have hij : i < j := by
      rcases lt_or_gt_of_ne hpq with h | h
      · rw [show i = p from min_eq_left h.le, show j = q from max_eq_right h.le]; exact h
      · rw [show i = q from min_eq_right h.le, show j = p from max_eq_left h.le]; exact h
    let bV : {v // v ∈ x.graph.vertices} := ⟨mmoVB m p.val q.val, hVB_mem p q hpq⟩
    let F := Finset.univ.filter fun u : {v // v ∈ x.graph.vertices} =>
      u.val < N_base ∧ x.toSimpleGraph.Adj bV u ∧ dir bV u = true
    have hsum : ∑ u ∈ F, x.edgeWeight bV.val u.val = KB := by
      have hout_b := hout _ (mem_mmoBaseWithCap_VB p.isLt q.isLt (Fin.val_ne_of_ne hpq))
      rwa [outBaseNat_eq_sum dir (hVB_mem p q hpq)] at hout_b
    let FG := F.filter (fun u => u.val < mmoCoreEnd m + m * n)
    let FH := F.filter (fun u => mmoCoreEnd m + m * n ≤ u.val)
    have hpart : F = FG ∪ FH := by
      ext u
      simp only [FG, FH, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hu
        rcases lt_or_ge u.val (mmoCoreEnd m + m * n) with h | h
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr ⟨hu, h⟩
      · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    have hdisj_GH : Disjoint FG FH := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have := (Finset.mem_filter.mp hu1).2
      have := (Finset.mem_filter.mp hu2).2
      omega
    have hsum_split : ∑ u ∈ F, x.edgeWeight bV.val u.val =
        (∑ u ∈ FG, x.edgeWeight bV.val u.val) + (∑ u ∈ FH, x.edgeWeight bV.val u.val) := by
      rw [hpart, Finset.sum_union hdisj_GH]
    have hFG_eq : ∑ u ∈ FG, x.edgeWeight bV.val u.val =
        n * (n + 1) / 2 - ((vChoice p).val + 1) := by
      have hbij : ∑ u ∈ FG, x.edgeWeight bV.val u.val =
          ∑ v ∈ Finset.univ.erase (vChoice p), (v.val + 1) := by
        refine (Finset.sum_bij (fun v _ => ⟨mmoVG m n p.val v.val, hVG_mem p v⟩)
          ?_ ?_ ?_ ?_).symm
        · intro v hv
          have hvne := (Finset.mem_erase.mp hv).1
          have he2 := mem_eBase_edgeWeight hm hE
            (mem_eBase_e2B p.isLt q.isLt (Fin.val_ne_of_ne hpq) v.isLt) bV.2 (hVG_mem p v)
          have hdir_bv := hB_gOther p q hpq v hvne
          have hlt_gn := (mmoVG_range p.isLt v.isLt).2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2.2.2.2, he2.1, hdir_bv⟩, hlt_gn⟩
        · intro a _ b _ heq
          have h1 := congrArg Subtype.val heq
          simp only [mmoVG_def] at h1
          exact Fin.ext (by omega)
        · intro u hu
          have huf := Finset.mem_filter.mp hu
          have huf1 := Finset.mem_filter.mp huf.1
          rcases base_edge_VB_only hm hE p.isLt q.isLt (Fin.val_ne_of_ne hpq)
              huf1.2.1 huf1.2.2.1 with ⟨v, hv, huv⟩ | ⟨idx, hidx, huv⟩
          · have hvne : (⟨v, hv⟩ : Fin n) ≠ vChoice p := by
              intro hveq
              have hueq : u = ⟨mmoVG m n p.val (vChoice p).val, hVG_mem p (vChoice p)⟩ :=
                Subtype.ext (huv.trans (congrArg (fun q : Fin n => mmoVG m n p.val q.val) hveq))
              have hd := hB_gChoice p q hpq
              rw [← hueq] at hd
              have htrue := huf1.2.2.2
              dsimp only [bV] at htrue
              rw [hd] at htrue
              exact Bool.false_ne_true htrue
            exact ⟨⟨v, hv⟩, Finset.mem_erase.mpr ⟨hvne, Finset.mem_univ _⟩, Subtype.ext huv.symm⟩
          · exfalso
            have hh := (mmoVH_range (n := 2 * H₀.distinctVertices.length) i.isLt j.isLt hidx).1
            have h1 := huf.2
            change u.val < mmoCoreEnd m + m * n at h1
            rw [huv] at h1
            have hi_eq : min p.val q.val = i.val := by
              rcases le_total p q with h | h <;> simp [i, h]
            have hj_eq : max p.val q.val = j.val := by
              rcases le_total p q with h | h <;> simp [j, h]
            dsimp only [n, E₂, N₀] at h1 hh
            rw [hi_eq, hj_eq] at h1
            omega
        · intro v _
          have he2 := mem_eBase_edgeWeight hm hE
            (mem_eBase_e2B p.isLt q.isLt (Fin.val_ne_of_ne hpq) v.isLt) bV.2 (hVG_mem p v)
          exact he2.2.1.symm
      rw [hbij]
      have hadd := Finset.add_sum_erase Finset.univ (fun v : Fin n => v.val + 1)
        (Finset.mem_univ (vChoice p))
      rw [sum_fin_succ] at hadd
      omega
    have hFH_eq : ∑ u ∈ FH, x.edgeWeight bV.val u.val =
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin E₂ =>
            dir bV ⟨mmoVH m n E₂ i.val j.val idx.val, hVH_mem i j hij idx⟩ = true),
          (if p < q then n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).1
           else n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).2) := by
      refine (Finset.sum_bij (fun idx _ =>
          ⟨mmoVH m n E₂ i.val j.val idx.val, hVH_mem i j hij idx⟩) ?_ ?_ ?_ ?_).symm
      · intro idx hidx
        have hd := (Finset.mem_filter.mp hidx).2
        have hlt_h := (mmoVH_range (n := n) i.isLt j.isLt idx.isLt).2
        have hge_h : mmoCoreEnd m + m * n ≤ mmoVH m n E₂ i.val j.val idx.val :=
          (mmoVH_range (n := n) i.isLt j.isLt idx.isLt).1
        have he4 := mem_eBase_e4 i.isLt j.isLt hij idx.isLt
        have hadj : x.toSimpleGraph.Adj bV
            ⟨mmoVH m n E₂ i.val j.val idx.val, hVH_mem i j hij idx⟩ := by
          rcases lt_or_gt_of_ne hpq with hpq' | hqp'
          · have hip : i = p := min_eq_left hpq'.le
            have hjq : j = q := max_eq_right hpq'.le
            have hb_mem' : mmoVB m i.val j.val ∈ x.graph.vertices := hVB_mem i j hij.ne
            have he' := (mem_eBase_edgeWeight hm hE he4.1 hb_mem' (hVH_mem i j hij idx)).1
            convert he' using 1; exact Subtype.ext (by simp [bV, hip, hjq])
          · have hiq : i = q := min_eq_right hqp'.le
            have hjp : j = p := max_eq_left hqp'.le
            have hb_mem' : mmoVB m j.val i.val ∈ x.graph.vertices := hVB_mem j i hij.ne.symm
            have he' := (mem_eBase_edgeWeight hm hE he4.2.2.1 hb_mem' (hVH_mem i j hij idx)).1
            convert he' using 1; exact Subtype.ext (by simp [bV, hiq, hjp])
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_h, hadj, hd⟩, hge_h⟩
      · intro a _ b _ heq
        have h1 := congrArg Subtype.val heq
        dsimp only at h1
        simp only [mmoVH_def] at h1
        exact Fin.ext (by omega)
      · intro u hu
        have huf := Finset.mem_filter.mp hu
        have huf1 := Finset.mem_filter.mp huf.1
        rcases base_edge_VB_only hm hE p.isLt q.isLt (Fin.val_ne_of_ne hpq)
            huf1.2.1 huf1.2.2.1 with ⟨v, hv, huv⟩ | ⟨idx, hidx, huv⟩
        · exfalso
          have h1 := huf.2
          rw [huv] at h1
          have h2 := (mmoVG_range p.isLt hv).2
          dsimp only [n, N₀] at h1 h2
          omega
        · refine ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext huv.symm⟩
          have hueq : u = ⟨mmoVH m n E₂ i.val j.val idx, hVH_mem i j hij ⟨idx, hidx⟩⟩ :=
            Subtype.ext huv
          rw [← hueq]
          exact huf1.2.2.2
      · intro idx _
        have he4 := mem_eBase_e4 i.isLt j.isLt hij idx.isLt
        rcases lt_or_gt_of_ne hpq with hpq' | hqp'
        · simp only [hpq', ↓reduceIte]
          have hip : i = p := min_eq_left hpq'.le
          have hjq : j = q := max_eq_right hpq'.le
          have hb_mem' : mmoVB m i.val j.val ∈ x.graph.vertices := hVB_mem i j hij.ne
          have he' := (mem_eBase_edgeWeight hm hE he4.1 hb_mem' (hVH_mem i j hij idx)).2.1
          have hb_eq : (⟨mmoVB m p.val q.val, hVB_mem p q hpq⟩ :
              {v // v ∈ x.graph.vertices}) = ⟨mmoVB m i.val j.val, hb_mem'⟩ :=
            Subtype.ext (by simp [hip, hjq])
          convert he'.symm using 2; exact congrArg Subtype.val hb_eq
        · have hnot : ¬ p < q := not_lt.mpr hqp'.le
          simp only [hnot, ↓reduceIte]
          have hiq : i = q := min_eq_right hqp'.le
          have hjp : j = p := max_eq_left hqp'.le
          have hb_mem' : mmoVB m j.val i.val ∈ x.graph.vertices := hVB_mem j i hij.ne.symm
          have he' := (mem_eBase_edgeWeight hm hE he4.2.2.1 hb_mem' (hVH_mem i j hij idx)).2.1
          have hb_eq : (⟨mmoVB m p.val q.val, hVB_mem p q hpq⟩ :
              {v // v ∈ x.graph.vertices}) = ⟨mmoVB m j.val i.val, hb_mem'⟩ :=
            Subtype.ext (by simp [hiq, hjp])
          convert he'.symm using 2; exact congrArg Subtype.val hb_eq
    rw [hFG_eq, hFH_eq, hsum] at hsum_split
    have hKB_eq : KB = n * (n + 1) / 2 + SB - (n + 1) := rfl
    rw [hKB_eq] at hsum_split
    dsimp only [bV] at hsum_split
    have hvp_le : (vChoice p).val + 1 ≤ n * (n + 1) / 2 := by
      have h1 : (vChoice p).val + 1 ≤ n := (vChoice p).isLt
      have hn4 : 4 ≤ n := hbn.2.2.1
      have : 2 * n ≤ n * (n + 1) := by nlinarith
      omega
    have h1 : SB ≥ n + 1 := hSB_ge
    have h2 : (vChoice p).val < n := (vChoice p).isLt
    omega
  have hPairAdj : ∀ i j : Fin m, i < j →
      mirrorAdjBool H₀ N₀ (vChoice i).val (vChoice j).val = true := by
    intro i j hij
    obtain ⟨idxStar, hidxStar⟩ := hT_unique i j hij
    have hother_ij : ∀ idx : Fin E₂, idx ≠ idxStar →
        dir ⟨mmoVB m i.val j.val, hVB_mem i j hij.ne⟩
          ⟨mmoVH m n E₂ i.val j.val idx.val, hVH_mem i j hij idx⟩ = true := by
      intro idx hidx
      let hV : {v // v ∈ x.graph.vertices} :=
        ⟨mmoVH m n E₂ i.val j.val idx.val, hVH_mem i j hij idx⟩
      let tV : {v // v ∈ x.graph.vertices} := ⟨mmoVT m i.val j.val, hVT_mem i j hij⟩
      let bV : {v // v ∈ x.graph.vertices} := ⟨mmoVB m i.val j.val, hVB_mem i j hij.ne⟩
      let F := Finset.univ.filter fun u : {v // v ∈ x.graph.vertices} =>
        u.val < N_base ∧ x.toSimpleGraph.Adj hV u ∧ dir hV u = true
      have hsum : ∑ u ∈ F, x.edgeWeight hV.val u.val = Wh := by
        have hout_h := hout _ (mem_mmoBaseWithCap_VH i.isLt j.isLt hij idx.isLt)
        rwa [outBaseNat_eq_sum dir (hVH_mem i j hij idx)] at hout_h
      have he3 := mem_eBase_edgeWeight hm hE (mem_eBase_e3 i.isLt j.isLt hij idx.isLt) tV.2 hV.2
      have ht_mem : tV ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, vt_lt_nBase i.isLt j.isLt, he3.1.symm, hidxStar idx hidx⟩
      have he4 := mem_eBase_edgeWeight hm hE
        (mem_eBase_e4 i.isLt j.isLt hij idx.isLt).1 bV.2 hV.2
      have hhb_false : dir hV bV = false := by
        by_contra hnot
        have hbt : dir hV bV = true := Bool.eq_true_of_not_eq_false hnot
        have hb_mem : bV ∈ F := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, vb_lt_nBase i.isLt j.isLt, he4.1.symm, hbt⟩
        have hne_tb : tV ≠ bV := fun h => by
          have h1 := congrArg Subtype.val h
          dsimp only [tV, bV] at h1
          have := (mmoVT_range i.isLt j.isLt).1
          have := (mmoVB_range i.isLt j.isLt).2
          have : 2 * m * m = m * m + m * m := by ring
          omega
        have hsub : ({tV, bV} : Finset _) ⊆ F :=
          Finset.insert_subset_iff.mpr ⟨ht_mem, Finset.singleton_subset_iff.mpr hb_mem⟩
        have hle := (Finset.sum_le_sum_of_subset hsub).trans_eq hsum
        rw [Finset.sum_insert (by simp [hne_tb]), Finset.sum_singleton] at hle
        have hmem_idx : (mmoOrdEdges H₀).getD idx.val (0, 0) ∈ mmoOrdEdges H₀ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx.isLt, Option.getD_some]
          exact List.getElem_mem idx.isLt
        have hlt_n := (mirrorAdjBool_props H₀ (mem_mmoOrdEdges_iff.mp hmem_idx)).1
        have hpos : 0 < 2 * H₀.distinctVertices.length -
            ((mmoOrdEdges H₀).getD idx.val (0, 0)).1 := Nat.sub_pos_of_lt hlt_n
        have hw1 : (cliqueToMMOMain H₀ m).edgeWeight
            (mmoVH m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
              i.val j.val idx.val) (mmoVT m i.val j.val) = (mmoParams H₀ m).2.1 := he3.2.2.1
        have hw2 : (cliqueToMMOMain H₀ m).edgeWeight
            (mmoVH m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
              i.val j.val idx.val) (mmoVB m i.val j.val) =
            2 * H₀.distinctVertices.length - ((mmoOrdEdges H₀).getD idx.val (0, 0)).1 :=
          he4.2.2.1
        dsimp only [x, hV, tV, bV, n, E₂, N₀, Wh] at hle
        rw [hw1, hw2] at hle
        omega
      have hd := hdir.1 hV bV he4.1.symm
      rw [hhb_false] at hd
      simpa using hd.symm
    have hother_ji : ∀ idx : Fin E₂, idx ≠ idxStar →
        dir ⟨mmoVB m j.val i.val, hVB_mem j i hij.ne.symm⟩
          ⟨mmoVH m n E₂ i.val j.val idx.val, hVH_mem i j hij idx⟩ = true := by
      intro idx hidx
      let hV : {v // v ∈ x.graph.vertices} :=
        ⟨mmoVH m n E₂ i.val j.val idx.val, hVH_mem i j hij idx⟩
      let tV : {v // v ∈ x.graph.vertices} := ⟨mmoVT m i.val j.val, hVT_mem i j hij⟩
      let bV : {v // v ∈ x.graph.vertices} := ⟨mmoVB m j.val i.val, hVB_mem j i hij.ne.symm⟩
      let F := Finset.univ.filter fun u : {v // v ∈ x.graph.vertices} =>
        u.val < N_base ∧ x.toSimpleGraph.Adj hV u ∧ dir hV u = true
      have hsum : ∑ u ∈ F, x.edgeWeight hV.val u.val = Wh := by
        have hout_h := hout _ (mem_mmoBaseWithCap_VH i.isLt j.isLt hij idx.isLt)
        rwa [outBaseNat_eq_sum dir (hVH_mem i j hij idx)] at hout_h
      have he3 := mem_eBase_edgeWeight hm hE (mem_eBase_e3 i.isLt j.isLt hij idx.isLt) tV.2 hV.2
      have ht_mem : tV ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, vt_lt_nBase i.isLt j.isLt, he3.1.symm, hidxStar idx hidx⟩
      have he4 := mem_eBase_edgeWeight hm hE
        (mem_eBase_e4 i.isLt j.isLt hij idx.isLt).2.2.1 bV.2 hV.2
      have hhb_false : dir hV bV = false := by
        by_contra hnot
        have hbt : dir hV bV = true := Bool.eq_true_of_not_eq_false hnot
        have hb_mem : bV ∈ F := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, vb_lt_nBase j.isLt i.isLt, he4.1.symm, hbt⟩
        have hne_tb : tV ≠ bV := fun h => by
          have h1 := congrArg Subtype.val h
          dsimp only [tV, bV] at h1
          have := (mmoVT_range i.isLt j.isLt).1
          have := (mmoVB_range j.isLt i.isLt).2
          have : 2 * m * m = m * m + m * m := by ring
          omega
        have hsub : ({tV, bV} : Finset _) ⊆ F :=
          Finset.insert_subset_iff.mpr ⟨ht_mem, Finset.singleton_subset_iff.mpr hb_mem⟩
        have hle := (Finset.sum_le_sum_of_subset hsub).trans_eq hsum
        rw [Finset.sum_insert (by simp [hne_tb]), Finset.sum_singleton] at hle
        have hmem_idx : (mmoOrdEdges H₀).getD idx.val (0, 0) ∈ mmoOrdEdges H₀ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx.isLt, Option.getD_some]
          exact List.getElem_mem idx.isLt
        have hlt_n := (mirrorAdjBool_props H₀ (mem_mmoOrdEdges_iff.mp hmem_idx)).2.1
        have hpos : 0 < 2 * H₀.distinctVertices.length -
            ((mmoOrdEdges H₀).getD idx.val (0, 0)).2 := Nat.sub_pos_of_lt hlt_n
        have hw1 : (cliqueToMMOMain H₀ m).edgeWeight
            (mmoVH m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
              i.val j.val idx.val) (mmoVT m i.val j.val) = (mmoParams H₀ m).2.1 := he3.2.2.1
        have hw2 : (cliqueToMMOMain H₀ m).edgeWeight
            (mmoVH m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
              i.val j.val idx.val) (mmoVB m j.val i.val) =
            2 * H₀.distinctVertices.length - ((mmoOrdEdges H₀).getD idx.val (0, 0)).2 :=
          he4.2.2.1
        dsimp only [x, hV, tV, bV, n, E₂, N₀, Wh] at hle
        rw [hw1, hw2] at hle
        omega
      have hd := hdir.1 hV bV he4.1.symm
      rw [hhb_false] at hd
      simpa using hd.symm
    have hsum1 := hVB_sum_H i j hij.ne
    simp only [min_eq_left hij.le, max_eq_right hij.le, hij, ↓reduceIte] at hsum1
    have huv_mem : (mmoOrdEdges H₀).getD idxStar.val (0, 0) ∈ mmoOrdEdges H₀ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idxStar.isLt, Option.getD_some]
      exact List.getElem_mem idxStar.isLt
    have huv_p := mirrorAdjBool_props H₀ (mem_mmoOrdEdges_iff.mp huv_mem)
    have hfst : ((mmoOrdEdges H₀).getD idxStar.val (0, 0)).1 = (vChoice i).val := by
      let A := Finset.univ.filter fun idx : Fin E₂ =>
        dir ⟨mmoVB m i.val j.val, hVB_mem i j hij.ne⟩
          ⟨mmoVH m n E₂ i.val j.val idx.val, hVH_mem i j hij idx⟩ = true
      by_cases hs_mem : idxStar ∈ A
      · have hA : A = Finset.univ := by
          ext idx
          simp only [Finset.mem_univ, iff_true]
          by_cases h : idx = idxStar
          · exact h ▸ hs_mem
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hother_ij idx h⟩
        change ∑ idx ∈ A, (n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).1) =
            SB - (n - (vChoice i).val) at hsum1
        rw [hA, sum_ordEdges_fst] at hsum1
        have h1 := (vChoice i).isLt
        omega
      · have hA : A = Finset.univ.erase idxStar := by
          ext idx
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · intro h h_eq; exact hs_mem (h_eq ▸ h)
          · intro h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hother_ij idx h⟩
        change ∑ idx ∈ A, (n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).1) =
            SB - (n - (vChoice i).val) at hsum1
        have hadd := Finset.add_sum_erase Finset.univ
          (fun idx : Fin E₂ => n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).1)
          (Finset.mem_univ idxStar)
        rw [sum_ordEdges_fst] at hadd
        rw [hA] at hsum1
        have hsub1 : n - ((mmoOrdEdges H₀).getD idxStar.val (0, 0)).1 ≤ SB := by
          have := huv_p.1; omega
        have hsub2 : n - (vChoice i).val ≤ SB := by
          have := (vChoice i).isLt; omega
        have heq_sub := eq_of_sub_eq hsub1 hsub2 (by omega)
        have h1 := huv_p.1; have h2 := (vChoice i).isLt
        omega
    have hsnd : ((mmoOrdEdges H₀).getD idxStar.val (0, 0)).2 = (vChoice j).val := by
      let A := Finset.univ.filter fun idx : Fin E₂ =>
        dir ⟨mmoVB m j.val i.val, hVB_mem j i hij.ne.symm⟩
          ⟨mmoVH m n E₂ i.val j.val idx.val, hVH_mem i j hij idx⟩ = true
      have hsum2 := hVB_sum_H j i hij.ne.symm
      have hnot_ji : ¬ j < i := not_lt.mpr hij.le
      simp only [min_eq_right hij.le, max_eq_left hij.le, hnot_ji, ↓reduceIte] at hsum2
      by_cases hs_mem : idxStar ∈ A
      · have hA : A = Finset.univ := by
          ext idx
          simp only [Finset.mem_univ, iff_true]
          by_cases h : idx = idxStar
          · exact h ▸ hs_mem
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hother_ji idx h⟩
        change ∑ idx ∈ A, (n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).2) =
            SB - (n - (vChoice j).val) at hsum2
        rw [hA, sum_ordEdges_snd] at hsum2
        have h1 := (vChoice j).isLt
        omega
      · have hA : A = Finset.univ.erase idxStar := by
          ext idx
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          constructor
          · intro h h_eq; exact hs_mem (h_eq ▸ h)
          · intro h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hother_ji idx h⟩
        change ∑ idx ∈ A, (n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).2) =
            SB - (n - (vChoice j).val) at hsum2
        have hadd := Finset.add_sum_erase Finset.univ
          (fun idx : Fin E₂ => n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).2)
          (Finset.mem_univ idxStar)
        rw [sum_ordEdges_snd] at hadd
        rw [hA] at hsum2
        have hsub1 : n - ((mmoOrdEdges H₀).getD idxStar.val (0, 0)).2 ≤ SB := by
          have := huv_p.2.1; omega
        have hsub2 : n - (vChoice j).val ≤ SB := by
          have := (vChoice j).isLt; omega
        have heq_sub := eq_of_sub_eq hsub1 hsub2 (by omega)
        have h1 := huv_p.2.1; have h2 := (vChoice j).isLt
        omega
    rw [← hfst, ← hsnd]
    exact mem_mmoOrdEdges_iff.mp huv_mem
  have h0_lt : (0 : ℕ) < m := by omega
  let i0 : Fin m := ⟨0, h0_lt⟩
  let f : Fin m → ℕ := fun i =>
    if (vChoice i0).val < N₀ then H₀.distinctVertices.getD (vChoice i).val 0
    else H₀.distinctVertices.getD (2 * N₀ - 1 - (vChoice i).val) 0
  have hlt_i0 : ∀ i : Fin m, i ≠ i0 → i0 < i := fun i hi =>
    lt_of_le_of_ne (Nat.zero_le i.val) (Ne.symm hi)
  have hf_mem : ∀ i : Fin m, f i ∈ H₀.vertices := by
    intro i
    have hi_idx : (if (vChoice i0).val < N₀ then (vChoice i).val
        else 2 * N₀ - 1 - (vChoice i).val) < N₀ := by
      by_cases h0 : (vChoice i0).val < N₀
      · simp only [h0, ↓reduceIte]
        by_cases hi0 : i = i0
        · rw [hi0]; exact h0
        · have hp := mirrorAdjBool_props H₀ (hPairAdj i0 i (hlt_i0 i hi0))
          rcases hp.2.2.2 with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · omega
      · simp only [h0, ↓reduceIte]
        by_cases hi0 : i = i0
        · have := (vChoice i0).isLt; rw [hi0]; omega
        · have hp := mirrorAdjBool_props H₀ (hPairAdj i0 i (hlt_i0 i hi0))
          have h2 := (vChoice i).isLt
          rcases hp.2.2.2 with ⟨h1, _⟩ | ⟨_, hge⟩
          · omega
          · omega
    dsimp [f]
    split_ifs with h0
    · simp only [h0, ↓reduceIte] at hi_idx
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_idx, Option.getD_some]
      exact Graph.mem_distinctVertices.mp (List.getElem_mem hi_idx)
    · simp only [h0, ↓reduceIte] at hi_idx
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_idx, Option.getD_some]
      exact Graph.mem_distinctVertices.mp (List.getElem_mem hi_idx)
  have hf_adj : ∀ i j : Fin m, i < j → H₀.toSimpleGraph.Adj (f i) (f j) := by
    intro i j hij
    have hadj_m := hPairAdj i j hij
    have hi_same : ((vChoice i0).val < N₀ → (vChoice i).val < N₀) ∧
        (¬ (vChoice i0).val < N₀ → N₀ ≤ (vChoice i).val) := by
      constructor <;> intro h0
      · by_cases hi0 : i = i0
        · exact hi0 ▸ h0
        · have hp := mirrorAdjBool_props H₀ (hPairAdj i0 i (hlt_i0 i hi0))
          rcases hp.2.2.2 with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact h2
          · omega
      · by_cases hi0 : i = i0
        · subst hi0; omega
        · have hp := mirrorAdjBool_props H₀ (hPairAdj i0 i (hlt_i0 i hi0))
          rcases hp.2.2.2 with ⟨h1, _⟩ | ⟨_, h2⟩
          · omega
          · exact h2
    have hj_same : ((vChoice i0).val < N₀ → (vChoice j).val < N₀) ∧
        (¬ (vChoice i0).val < N₀ → N₀ ≤ (vChoice j).val) := by
      constructor <;> intro h0
      · have hp := mirrorAdjBool_props H₀ (hPairAdj i0 j (lt_of_le_of_lt (Nat.zero_le _) hij))
        rcases hp.2.2.2 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2
        · omega
      · have hp := mirrorAdjBool_props H₀ (hPairAdj i0 j (lt_of_le_of_lt (Nat.zero_le _) hij))
        rcases hp.2.2.2 with ⟨h1, _⟩ | ⟨_, h2⟩
        · omega
        · exact h2
    dsimp [f]
    by_cases h0 : (vChoice i0).val < N₀
    · simp only [h0, ↓reduceIte]
      have h1 := hi_same.1 h0
      have h2 := hj_same.1 h0
      rw [mirrorAdjBool_def] at hadj_m
      have hcond : decide ((vChoice i).val < N₀ ∧ (vChoice j).val < N₀) = true :=
        decide_eq_true ⟨h1, h2⟩
      simp only [hcond, ↓reduceIte, Bool.and_eq_true] at hadj_m
      exact (Graph.adjBool_eq_true_iff _ _ _).mp hadj_m.2
    · simp only [h0, ↓reduceIte]
      have h1 := hi_same.2 h0
      have h2 := hj_same.2 h0
      have h1' := (vChoice i).isLt
      have h2' := (vChoice j).isLt
      rw [mirrorAdjBool_def] at hadj_m
      have hc1 : decide ((vChoice i).val < N₀ ∧ (vChoice j).val < N₀) = false :=
        decide_eq_false (by omega)
      have hc2 : decide (N₀ ≤ (vChoice i).val ∧ (vChoice i).val < 2 * N₀ ∧
          N₀ ≤ (vChoice j).val ∧ (vChoice j).val < 2 * N₀) = true :=
        decide_eq_true ⟨h1, h1', h2, h2'⟩
      rw [hc1, hc2] at hadj_m
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hadj_m
      exact (Graph.adjBool_eq_true_iff _ _ _).mp hadj_m.2
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hf_adj a b h).ne hab
    · exact (hf_adj b a h).ne hab.symm
  refine mem_Clique_iff_mk.mpr ⟨Finset.univ.image f, fun v hv => ?_, ?_, ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hf_mem i
  · intro u hu v hv huv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    have hij : i ≠ j := fun h => huv (congrArg f h)
    rcases lt_or_gt_of_ne hij with h | h
    · exact hf_adj i j h
    · exact (hf_adj j i h).symm
  · rw [Finset.card_image_of_injective Finset.univ hf_inj, Finset.card_fin]

end BackwardCorrectness

end Papers.arxiv_2111_06267
