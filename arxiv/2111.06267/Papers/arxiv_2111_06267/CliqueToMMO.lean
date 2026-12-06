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

public import Papers.arxiv_2111_06267.MinMaxOutdegreeHardness

/-!
# Tail Forcing, Sum Balance, and Structural Helpers for `Clique → MinMaxOutdegree`

This module develops the tail-forcing lemmas (`outBaseNat_le_cap`), exact base-outdegree balance
(`outBase_eq_cap_of_mem`), summation identities (`sum_fin_succ`, `sum_ordEdges_fst`, etc.), and
base neighborhood characterizations (`base_edge_VS_only`, `base_edge_VT_only`, `base_edge_VG_only`,
`base_edge_VH_only`, `base_edge_VB_only`, `base_edge_VBbar_only`) used to prove correctness of
`cliqueToMMOMain` in Section 4 of Gaikwad & Maity, *The Harmless Set Problem*, `arXiv:2111.06267`.
-/

public section

namespace Papers.arxiv_2111_06267

open SimpleGraph BigOperators Cslib.Complexity

/-! ### Part 4: Tail forcing, double counting, and `cliqueToMMOMain` correctness -/

section MainCorrectness

lemma mem_verts_of_base {H₀ : Cslib.Complexity.Graph} {m z cz : ℕ}
    (hzc : (z, cz) ∈ mmoBaseWithCap H₀ m) :
    z ∈ (cliqueToMMOMain H₀ m).graph.vertices := by
  rw [cliqueToMMOMain_def]
  simp only [List.mem_append, List.mem_map, Prod.exists]
  exact Or.inl ⟨z, cz, hzc, rfl⟩

lemma mem_verts_tail {H₀ : Cslib.Complexity.Graph} {m z cz : ℕ}
    (hzc : (z, cz) ∈ mmoBaseWithCap H₀ m) :
    let N_base := mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
    mmoVY N_base z ∈ (cliqueToMMOMain H₀ m).graph.vertices ∧
    mmoVU1 N_base z ∈ (cliqueToMMOMain H₀ m).graph.vertices ∧
    mmoVU2 N_base z ∈ (cliqueToMMOMain H₀ m).graph.vertices ∧
    mmoVU3 N_base z ∈ (cliqueToMMOMain H₀ m).graph.vertices := by
  intro N_base
  have hbase : z ∈ (mmoBaseWithCap H₀ m).map (·.1) :=
    List.mem_map.mpr ⟨(z, cz), hzc, rfl⟩
  rw [cliqueToMMOMain_def]
  dsimp only
  simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨Or.inr ⟨z, hbase, Or.inl rfl⟩,
    Or.inr ⟨z, hbase, Or.inr (Or.inl rfl)⟩,
    Or.inr ⟨z, hbase, Or.inr (Or.inr (Or.inl rfl))⟩,
    Or.inr ⟨z, hbase, Or.inr (Or.inr (Or.inr rfl))⟩⟩

lemma mem_mmoBaseWithCap_of_lt_nBase {H₀ : Cslib.Complexity.Graph} {m z : ℕ}
    (hz : z ∈ (cliqueToMMOMain H₀ m).graph.vertices)
    (hlt : z < mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length) :
    ∃ cz, (z, cz) ∈ mmoBaseWithCap H₀ m := by
  rw [cliqueToMMOMain_def] at hz
  dsimp only at hz
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, Prod.exists] at hz
  rcases hz with ⟨a, ca, hca, rfl⟩ | ⟨z', _, hz'⟩
  · exact ⟨ca, hca⟩
  · exfalso
    rcases hz' with rfl | rfl | rfl | rfl <;>
    · simp only [mmoVY_def, mmoVU1_def, mmoVU2_def, mmoVU3_def] at hlt; omega

lemma main_edgeWeight_of_mem {H₀ : Cslib.Complexity.Graph} {m a b w : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length)
    (hmem : ((a, b), w) ∈ mmoWeightedEdges H₀ m) :
    (cliqueToMMOMain H₀ m).edgeWeight a b = w := by
  have hp := mmoWeightedEdges_props H₀ hm hE
  rw [cliqueToMMOMain_def]
  exact edgeWeight_eq_of_nodup _ (mmoWeightedEdges H₀ m) (mmoParams H₀ m).2.2.2
    (fun q hq => (hp.1 q hq).1) hp.2 hmem

lemma main_adj_of_mem {H₀ : Cslib.Complexity.Graph} {m a b w : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length)
    (hmem : ((a, b), w) ∈ mmoWeightedEdges H₀ m)
    (ha : a ∈ (cliqueToMMOMain H₀ m).graph.vertices)
    (hb : b ∈ (cliqueToMMOMain H₀ m).graph.vertices) :
    (cliqueToMMOMain H₀ m).toSimpleGraph.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  have hp := mmoWeightedEdges_props H₀ hm hE
  have hlt := (hp.1 _ hmem).1
  rw [MinMaxOutdegreeInstance.toSimpleGraph_def, Graph.induced_adj, Graph.toSimpleGraph_adj]
  refine ⟨by dsimp only at hlt ⊢; omega, Or.inl ?_⟩
  simp only [cliqueToMMOMain_def]
  exact List.mem_map.mpr ⟨((a, b), w), hmem, rfl⟩

lemma main_adj_iff_mem {H₀ : Cslib.Complexity.Graph} {m : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length)
    (u v : {v : ℕ // v ∈ (cliqueToMMOMain H₀ m).graph.vertices}) :
    (cliqueToMMOMain H₀ m).toSimpleGraph.Adj u v ↔
      (∃ w, ((u.val, v.val), w) ∈ mmoWeightedEdges H₀ m) ∨
      (∃ w, ((v.val, u.val), w) ∈ mmoWeightedEdges H₀ m) := by
  rw [MinMaxOutdegreeInstance.toSimpleGraph_def, Graph.induced_adj, Graph.toSimpleGraph_adj]
  constructor
  · rintro ⟨_, hed | hed⟩
    · simp only [cliqueToMMOMain_def, List.mem_map] at hed
      obtain ⟨e, he, heq⟩ := hed
      exact Or.inl ⟨e.2, by rw [← heq]; exact he⟩
    · simp only [cliqueToMMOMain_def, List.mem_map] at hed
      obtain ⟨e, he, heq⟩ := hed
      exact Or.inr ⟨e.2, by rw [← heq]; exact he⟩
  · rintro (⟨w, hw⟩ | ⟨w, hw⟩)
    · have hlt := (mmoWeightedEdges_props H₀ hm hE).1 _ hw
      refine ⟨by dsimp only at hlt ⊢; omega, Or.inl ?_⟩
      exact List.mem_map.mpr ⟨((u.val, v.val), w), hw, rfl⟩
    · have hlt := (mmoWeightedEdges_props H₀ hm hE).1 _ hw
      refine ⟨by dsimp only at hlt ⊢; omega, Or.inr ?_⟩
      exact List.mem_map.mpr ⟨((v.val, u.val), w), hw, rfl⟩

lemma mem_e5_of_tail {H₀ : Cslib.Complexity.Graph} {m z cz : ℕ}
    (hzc : (z, cz) ∈ mmoBaseWithCap H₀ m) :
    let N_base := mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
    let r := (mmoParams H₀ m).2.2.2
    ((z, mmoVY N_base z), r - cz) ∈ mmoWeightedEdges H₀ m ∧
    ((mmoVY N_base z, mmoVU1 N_base z), r) ∈ mmoWeightedEdges H₀ m ∧
    ((mmoVU1 N_base z, mmoVU2 N_base z), r) ∈ mmoWeightedEdges H₀ m ∧
    ((mmoVU1 N_base z, mmoVU3 N_base z), r) ∈ mmoWeightedEdges H₀ m ∧
    ((mmoVU2 N_base z, mmoVU3 N_base z), r) ∈ mmoWeightedEdges H₀ m := by
  intro N_base r
  have hmem : ∀ e ∈ [((z, mmoVY N_base z), r - cz),
      ((mmoVY N_base z, mmoVU1 N_base z), r),
      ((mmoVU1 N_base z, mmoVU2 N_base z), r),
      ((mmoVU1 N_base z, mmoVU3 N_base z), r),
      ((mmoVU2 N_base z, mmoVU3 N_base z), r)], e ∈ mmoWeightedEdges H₀ m := by
    intro e he
    rw [mmoWeightedEdges_def]
    simp only [List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨(z, cz), hzc, he⟩
  refine ⟨hmem _ (by simp), hmem _ (by simp), hmem _ (by simp),
    hmem _ (by simp), hmem _ (by simp)⟩

/-- Weighted outdegree of base vertex `z` to neighbors with index `< N_base`. -/
@[expose] noncomputable def outBaseNat (H₀ : Cslib.Complexity.Graph) (m : ℕ)
    (dir : {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices} →
      {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices} → Bool) (z : ℕ) : ℕ :=
  let _instAdj := Classical.decRel (cliqueToMMOMain H₀ m).toSimpleGraph.Adj
  let N_base := mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
  if hz : z ∈ (cliqueToMMOMain H₀ m).graph.vertices then
    ∑ v ∈ Finset.univ.filter (fun v => v.val < N_base ∧
        (cliqueToMMOMain H₀ m).toSimpleGraph.Adj ⟨z, hz⟩ v ∧ dir ⟨z, hz⟩ v = true),
      (cliqueToMMOMain H₀ m).edgeWeight z v.val
  else 0

lemma outBaseNat_le_cap {H₀ : Cslib.Complexity.Graph} {m z cz : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length)
    (dir : {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices} →
      {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices} → Bool)
    (hdir : IsWeightedOrientation (cliqueToMMOMain H₀ m).toSimpleGraph
      (fun u v => (cliqueToMMOMain H₀ m).edgeWeight u.val v.val) (mmoParams H₀ m).2.2.2 dir)
    (hzc : (z, cz) ∈ mmoBaseWithCap H₀ m) :
    outBaseNat H₀ m dir z ≤ cz := by
  classical
  let x := cliqueToMMOMain H₀ m
  let N_base := mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
  let r := (mmoParams H₀ m).2.2.2
  have hlt_z : z < N_base := (mem_mmoBaseWithCap_lt H₀ m hzc).1
  have hz_mem : z ∈ x.graph.vertices := mem_verts_of_base hzc
  have htv := mem_verts_tail hzc
  have he := mem_e5_of_tail hzc
  have hcz_lt_r : cz < r := by
    have h1 : r - cz ≥ 1 := ((mmoWeightedEdges_props H₀ hm hE).1 _ he.1).2.1
    omega
  let zV : {v // v ∈ x.graph.vertices} := ⟨z, hz_mem⟩
  let yV : {v // v ∈ x.graph.vertices} := ⟨mmoVY N_base z, htv.1⟩
  let u1V : {v // v ∈ x.graph.vertices} := ⟨mmoVU1 N_base z, htv.2.1⟩
  let u2V : {v // v ∈ x.graph.vertices} := ⟨mmoVU2 N_base z, htv.2.2.1⟩
  let u3V : {v // v ∈ x.graph.vertices} := ⟨mmoVU3 N_base z, htv.2.2.2⟩
  have a_zy := main_adj_of_mem hm hE he.1 hz_mem htv.1
  have a_y1 := main_adj_of_mem hm hE he.2.1 htv.1 htv.2.1
  have a_12 := main_adj_of_mem hm hE he.2.2.1 htv.2.1 htv.2.2.1
  have a_13 := main_adj_of_mem hm hE he.2.2.2.1 htv.2.1 htv.2.2.2
  have a_23 := main_adj_of_mem hm hE he.2.2.2.2 htv.2.2.1 htv.2.2.2
  have w_zy : x.edgeWeight zV.val yV.val = r - cz := main_edgeWeight_of_mem hm hE he.1
  have w_y1 : x.edgeWeight yV.val u1V.val = r := main_edgeWeight_of_mem hm hE he.2.1
  have w_12 : x.edgeWeight u1V.val u2V.val = r := main_edgeWeight_of_mem hm hE he.2.2.1
  have w_13 : x.edgeWeight u1V.val u3V.val = r := main_edgeWeight_of_mem hm hE he.2.2.2.1
  have w_23 : x.edgeWeight u2V.val u3V.val = r := main_edgeWeight_of_mem hm hE he.2.2.2.2
  have hne_zu1 : zV ≠ u1V := fun h => by
    have := congrArg Subtype.val h; simp [zV, u1V, mmoVU1_def] at this; omega
  have hne_yu2 : yV ≠ u2V := fun h => by
    have := congrArg Subtype.val h; simp [yV, u2V, mmoVY_def, mmoVU2_def] at this
  have hne_yu3 : yV ≠ u3V := fun h => by
    have := congrArg Subtype.val h; simp [yV, u3V, mmoVY_def, mmoVU3_def] at this
  have hne_23 : u2V ≠ u3V := a_23.ne
  have hne_12 : u1V ≠ u2V := a_12.ne
  have hne_13 : u1V ≠ u3V := a_13.ne
  have htri_u1 : (if dir u1V yV then r else 0) + (if dir u1V u2V then r else 0) +
      (if dir u1V u3V then r else 0) ≤ r := by
    let F1 := Finset.univ.filter (fun v => x.toSimpleGraph.Adj u1V v ∧ dir u1V v = true)
    have hsum1 : ∑ v ∈ F1, x.edgeWeight u1V.val v.val ≤ r := hdir.2 u1V
    let S1 : Finset {v // v ∈ x.graph.vertices} :=
      (({yV, u2V, u3V} : Finset _).filter fun v => dir u1V v = true)
    have hsub : S1 ⊆ F1 := by
      intro v hv
      simp only [S1, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hv.2⟩
      rcases hv.1 with rfl | rfl | rfl
      · exact a_y1.symm
      · exact a_12
      · exact a_13
    have hle := (Finset.sum_le_sum_of_subset hsub).trans hsum1
    have hsumS : ∑ v ∈ S1, x.edgeWeight u1V.val v.val =
        (if dir u1V yV then r else 0) + (if dir u1V u2V then r else 0) +
        (if dir u1V u3V then r else 0) := by
      rw [Finset.sum_filter]
      rw [Finset.sum_insert (by simp [hne_yu2, hne_yu3]),
        Finset.sum_insert (by simp [hne_23]), Finset.sum_singleton]
      rw [x.edgeWeight_comm u1V.val yV.val, w_y1, w_12, w_13]
      omega
    linarith
  have htri_u2 : (if dir u2V u1V then r else 0) + (if dir u2V u3V then r else 0) ≤ r := by
    let F2 := Finset.univ.filter (fun v => x.toSimpleGraph.Adj u2V v ∧ dir u2V v = true)
    have hsum2 : ∑ v ∈ F2, x.edgeWeight u2V.val v.val ≤ r := hdir.2 u2V
    let S2 : Finset {v // v ∈ x.graph.vertices} :=
      (({u1V, u3V} : Finset _).filter fun v => dir u2V v = true)
    have hsub : S2 ⊆ F2 := by
      intro v hv
      simp only [S2, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hv.2⟩
      rcases hv.1 with rfl | rfl
      · exact a_12.symm
      · exact a_23
    have hle := (Finset.sum_le_sum_of_subset hsub).trans hsum2
    have hsumS : ∑ v ∈ S2, x.edgeWeight u2V.val v.val =
        (if dir u2V u1V then r else 0) + (if dir u2V u3V then r else 0) := by
      rw [Finset.sum_filter, Finset.sum_insert (by simp [hne_13]), Finset.sum_singleton]
      rw [x.edgeWeight_comm u2V.val u1V.val, w_12, w_23]
    linarith
  have htri_u3 : (if dir u3V u1V then r else 0) + (if dir u3V u2V then r else 0) ≤ r := by
    let F3 := Finset.univ.filter (fun v => x.toSimpleGraph.Adj u3V v ∧ dir u3V v = true)
    have hsum3 : ∑ v ∈ F3, x.edgeWeight u3V.val v.val ≤ r := hdir.2 u3V
    let S3 : Finset {v // v ∈ x.graph.vertices} :=
      (({u1V, u2V} : Finset _).filter fun v => dir u3V v = true)
    have hsub : S3 ⊆ F3 := by
      intro v hv
      simp only [S3, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hv.2⟩
      rcases hv.1 with rfl | rfl
      · exact a_13.symm
      · exact a_23.symm
    have hle := (Finset.sum_le_sum_of_subset hsub).trans hsum3
    have hsumS : ∑ v ∈ S3, x.edgeWeight u3V.val v.val =
        (if dir u3V u1V then r else 0) + (if dir u3V u2V then r else 0) := by
      rw [Finset.sum_filter, Finset.sum_insert (by simp [hne_12]), Finset.sum_singleton]
      rw [x.edgeWeight_comm u3V.val u1V.val, x.edgeWeight_comm u3V.val u2V.val, w_13, w_23]
    linarith
  have hd12 : dir u1V u2V = !dir u2V u1V := hdir.1 u1V u2V a_12
  have hd13 : dir u1V u3V = !dir u3V u1V := hdir.1 u1V u3V a_13
  have hd23 : dir u2V u3V = !dir u3V u2V := hdir.1 u2V u3V a_23
  have hpair : ∀ b₁ b₂ : Bool, b₁ = !b₂ →
      (if b₁ then r else 0) + (if b₂ then r else 0) = r := by
    intro b₁ b₂ hb; cases b₂ <;> simp [hb]
  have hp12 := hpair _ _ hd12
  have hp13 := hpair _ _ hd13
  have hp23 := hpair _ _ hd23
  have hy1_true : dir yV u1V = true := by
    have hdir_y1 : dir yV u1V = !dir u1V yV := hdir.1 yV u1V a_y1
    have h1y_false : dir u1V yV = false := by
      by_contra hc
      have hbt : dir u1V yV = true := by cases h : dir u1V yV <;> simp_all
      have : (if dir u1V yV then r else 0) = r := by simp [hbt]
      linarith
    simp [hdir_y1, h1y_false]
  have hyz_false : dir yV zV = false := by
    let Fy := Finset.univ.filter (fun v => x.toSimpleGraph.Adj yV v ∧ dir yV v = true)
    have hsumy : ∑ v ∈ Fy, x.edgeWeight yV.val v.val ≤ r := hdir.2 yV
    by_contra hc
    have hbt : dir yV zV = true := by cases h : dir yV zV <;> simp_all
    have hsub : ({u1V, zV} : Finset _) ⊆ Fy := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hv with rfl | rfl
      · exact ⟨a_y1, hy1_true⟩
      · exact ⟨a_zy.symm, hbt⟩
    have hle := (Finset.sum_le_sum_of_subset hsub).trans hsumy
    rw [Finset.sum_insert (by simp [hne_zu1.symm]), Finset.sum_singleton,
      w_y1, x.edgeWeight_comm yV.val zV.val, w_zy] at hle
    omega
  have hzy_true : dir zV yV = true := by
    have := hdir.1 zV yV a_zy
    simp [this, hyz_false]
  let Fz := Finset.univ.filter (fun v => x.toSimpleGraph.Adj zV v ∧ dir zV v = true)
  let Bz := Finset.univ.filter (fun v => v.val < N_base ∧
    x.toSimpleGraph.Adj zV v ∧ dir zV v = true)
  have hsub : insert yV Bz ⊆ Fz := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a_zy, hzy_true⟩
    · obtain ⟨_, _, h1, h2⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
  have hnot : yV ∉ Bz := by
    intro h
    have hy_lt : yV.val < N_base := (Finset.mem_filter.mp h).2.1
    simp only [yV, mmoVY_def] at hy_lt
    omega
  have hsum_ins := (Finset.sum_le_sum_of_subset hsub).trans (hdir.2 zV)
  dsimp only at hsum_ins
  rw [Finset.sum_insert hnot, w_zy] at hsum_ins
  have hout_eq : outBaseNat H₀ m dir z = ∑ v ∈ Bz, x.edgeWeight z v.val := by
    unfold outBaseNat
    dsimp only
    split_ifs with h
    · convert rfl
    · exact absurd hz_mem h
  rw [hout_eq]
  have hle_sum : r - cz + ∑ v ∈ Bz, x.edgeWeight z v.val ≤ r := by
    simpa [x] using hsum_ins
  omega

/-- Base weighted edge list `(e1 ++ e2 ++ e3 ++ e4)` of `cliqueToMMOMain H₀ m`. -/
@[expose] def mmoEBaseList (H₀ : Cslib.Complexity.Graph) (m : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  let N₀ := H₀.distinctVertices.length
  let n := 2 * N₀
  let ordEdges := mmoOrdEdges H₀
  let E₂ := ordEdges.length
  let ps := mmoParams H₀ m
  let Wg := ps.1
  let Wh := ps.2.1
  let e1 := (List.range m).flatMap fun i =>
    (List.range n).map fun v => ((mmoVS i, mmoVG m n i v), Wg)
  let e2 := (List.range m).flatMap fun i =>
    ((List.range m).filter fun j => decide (i ≠ j)).flatMap fun j =>
      (List.range n).flatMap fun v =>
        [((mmoVB m i j, mmoVG m n i v), v + 1),
         ((mmoVBbar m i j, mmoVG m n i v), n - v)]
  let e3 := (List.range m).flatMap fun i =>
    ((List.range m).filter fun j => decide (i < j)).flatMap fun j =>
      (List.range E₂).map fun idx => ((mmoVT m i j, mmoVH m n E₂ i j idx), Wh)
  let e4 := (List.range m).flatMap fun i =>
    ((List.range m).filter fun j => decide (i < j)).flatMap fun j =>
      (List.range E₂).flatMap fun idx =>
        let uv := ordEdges.getD idx (0, 0)
        [((mmoVB m i j, mmoVH m n E₂ i j idx), n - uv.1),
         ((mmoVBbar m i j, mmoVH m n E₂ i j idx), uv.1 + 1),
         ((mmoVB m j i, mmoVH m n E₂ i j idx), n - uv.2),
         ((mmoVBbar m j i, mmoVH m n E₂ i j idx), uv.2 + 1)]
  ((e1 ++ e2) ++ e3) ++ e4

/-- Tail gadget weighted edge list `e5` attached to base vertices in `cliqueToMMOMain H₀ m`. -/
@[expose] def mmoETailList (H₀ : Cslib.Complexity.Graph) (m : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  let N₀ := H₀.distinctVertices.length
  let n := 2 * N₀
  let E₂ := (mmoOrdEdges H₀).length
  let N_base := mmoNBase m n E₂
  let r := (mmoParams H₀ m).2.2.2
  (mmoBaseWithCap H₀ m).flatMap fun zc =>
    let z := zc.1
    let cz := zc.2
    [((z, mmoVY N_base z), r - cz),
     ((mmoVY N_base z, mmoVU1 N_base z), r),
     ((mmoVU1 N_base z, mmoVU2 N_base z), r),
     ((mmoVU1 N_base z, mmoVU3 N_base z), r),
     ((mmoVU2 N_base z, mmoVU3 N_base z), r)]

lemma mmoWeightedEdges_eq (H₀ : Cslib.Complexity.Graph) (m : ℕ) :
    mmoWeightedEdges H₀ m = mmoEBaseList H₀ m ++ mmoETailList H₀ m := by
  rw [mmoWeightedEdges_def]; unfold mmoEBaseList mmoETailList
  rfl

lemma eBase_mem_iff_weighted {H₀ : Cslib.Complexity.Graph} {m a b w : ℕ} :
    ((a, b), w) ∈ mmoEBaseList H₀ m ↔
      ((a, b), w) ∈ mmoWeightedEdges H₀ m ∧
      b < mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length := by
  let N_base := mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
  constructor
  · intro h
    have hw : ((a, b), w) ∈ mmoWeightedEdges H₀ m := by
      rw [mmoWeightedEdges_eq, List.mem_append]
      exact Or.inl h
    refine ⟨hw, ?_⟩
    unfold mmoEBaseList at h
    dsimp only at h
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((⟨i, hi, v, hv, hp⟩ | ⟨i, hi, j, _, v, hv, hp⟩) |
        ⟨i, hi, j, ⟨hj, _⟩, idx, hidx, hp⟩) | ⟨i, hi, j, ⟨hj, _⟩, idx, hidx, hp⟩
    · have hb := (congrArg (·.1.2) hp).symm
      dsimp only at hb
      rw [hb]
      exact lt_of_lt_of_le (mmoVG_range hi hv).2 (Nat.le_add_right _ _)
    · rcases hp with hp | hp <;>
      · have hb := congrArg (·.1.2) hp
        dsimp only at hb
        rw [hb]
        exact lt_of_lt_of_le (mmoVG_range hi hv).2 (Nat.le_add_right _ _)
    · have hb := (congrArg (·.1.2) hp).symm
      dsimp only at hb
      rw [hb]; exact (mmoVH_range hi hj hidx).2
    · rcases hp with hp | hp | hp | hp <;>
      · have hb := congrArg (·.1.2) hp
        dsimp only at hb
        rw [hb]; exact (mmoVH_range hi hj hidx).2
  · rintro ⟨hw, hb⟩
    rw [mmoWeightedEdges_eq, List.mem_append] at hw
    rcases hw with hw | he5
    · exact hw
    · exfalso
      unfold mmoETailList at he5
      dsimp only at he5
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he5
      obtain ⟨zc, _, hpeq⟩ := he5
      rcases hpeq with hpeq | hpeq | hpeq | hpeq | hpeq <;>
      · have h2 := congrArg (·.1.2) hpeq
        dsimp only at h2
        rw [h2] at hb
        simp only [mmoVY_def, mmoVU1_def, mmoVU2_def, mmoVU3_def] at hb
        omega

lemma eBase_endpoints_base {H₀ : Cslib.Complexity.Graph} {m a b w : ℕ}
    (h : ((a, b), w) ∈ mmoEBaseList H₀ m) :
    (∃ ca, (a, ca) ∈ mmoBaseWithCap H₀ m) ∧ (∃ cb, (b, cb) ∈ mmoBaseWithCap H₀ m) := by
  let N₀ := H₀.distinctVertices.length
  let n := 2 * N₀
  let E₂ := (mmoOrdEdges H₀).length
  let ps := mmoParams H₀ m
  let Wg := ps.1
  let Wh := ps.2.1
  let KB := ps.2.2.1
  unfold mmoEBaseList at h
  dsimp only at h
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  have hS : ∀ i < m, ∃ c, (mmoVS i, c) ∈ mmoBaseWithCap H₀ m := fun i hi =>
    ⟨Wg, by rw [mmoBaseWithCap_def]; simp only [List.mem_append, List.mem_map, List.mem_range]
            exact Or.inl (Or.inl (Or.inl (Or.inl ⟨i, hi, rfl⟩)))⟩
  have hB : ∀ i < m, ∀ j < m, i ≠ j → ∃ c, (mmoVB m i j, c) ∈ mmoBaseWithCap H₀ m :=
    fun i hi j hj hij => ⟨KB, by
      rw [mmoBaseWithCap_def]
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_range, decide_eq_true_eq]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩)))⟩
  have hBbar : ∀ i < m, ∀ j < m, i ≠ j → ∃ c, (mmoVBbar m i j, c) ∈ mmoBaseWithCap H₀ m :=
    fun i hi j hj hij => ⟨KB, by
      rw [mmoBaseWithCap_def]
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_range, decide_eq_true_eq]
      exact Or.inl (Or.inl (Or.inr ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩))⟩
  have hT : ∀ i < m, ∀ j < m, i < j → ∃ c, (mmoVT m i j, c) ∈ mmoBaseWithCap H₀ m :=
    fun i hi j hj hij => ⟨Wh, by
      rw [mmoBaseWithCap_def]
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_range, decide_eq_true_eq]
      exact Or.inl (Or.inr ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩)⟩
  have hG : ∀ i < m, ∀ v < n, ∃ c, (mmoVG m n i v, c) ∈ mmoBaseWithCap H₀ m :=
    fun i hi v hv => ⟨Wg, by
      rw [mmoBaseWithCap_def]
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inr (Or.inl ⟨i, hi, v, hv, rfl⟩)⟩
  have hH : ∀ i < m, ∀ j < m, i < j → ∀ idx < E₂,
      ∃ c, (mmoVH m n E₂ i j idx, c) ∈ mmoBaseWithCap H₀ m :=
    fun i hi j hj hij idx hidx => ⟨Wh, by
      rw [mmoBaseWithCap_def]
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_range, decide_eq_true_eq]
      exact Or.inr (Or.inr ⟨i, hi, j, ⟨hj, hij⟩, idx, hidx, rfl⟩)⟩
  rcases h with ((⟨i, hi, v, hv, hp⟩ | ⟨i, hi, j, ⟨hj, hij⟩, v, hv, hp⟩) |
      ⟨i, hi, j, ⟨hj, hij⟩, idx, hidx, hp⟩) | ⟨i, hi, j, ⟨hj, hij⟩, idx, hidx, hp⟩
  · have ha := (congrArg (·.1.1) hp).symm; have hb := (congrArg (·.1.2) hp).symm
    dsimp only at ha hb; rw [ha, hb]; exact ⟨hS i hi, hG i hi v hv⟩
  · rcases hp with hp | hp
    · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
      dsimp only at ha hb; rw [ha, hb]; exact ⟨hB i hi j hj hij, hG i hi v hv⟩
    · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
      dsimp only at ha hb; rw [ha, hb]; exact ⟨hBbar i hi j hj hij, hG i hi v hv⟩
  · have ha := (congrArg (·.1.1) hp).symm; have hb := (congrArg (·.1.2) hp).symm
    dsimp only at ha hb; rw [ha, hb]; exact ⟨hT i hi j hj hij, hH i hi j hj hij idx hidx⟩
  · rcases hp with hp | hp | hp | hp
    · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
      dsimp only at ha hb; rw [ha, hb]
      exact ⟨hB i hi j hj (Nat.ne_of_lt hij), hH i hi j hj hij idx hidx⟩
    · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
      dsimp only at ha hb; rw [ha, hb]
      exact ⟨hBbar i hi j hj (Nat.ne_of_lt hij), hH i hi j hj hij idx hidx⟩
    · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
      dsimp only at ha hb; rw [ha, hb]
      exact ⟨hB j hj i hi (Nat.ne_of_gt hij), hH i hi j hj hij idx hidx⟩
    · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
      dsimp only at ha hb; rw [ha, hb]
      exact ⟨hBbar j hj i hi (Nat.ne_of_gt hij), hH i hi j hj hij idx hidx⟩

lemma outBase_eq_cap_of_mem {H₀ : Cslib.Complexity.Graph} {m : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length)
    (dir : {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices} →
      {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices} → Bool)
    (hdir : IsWeightedOrientation (cliqueToMMOMain H₀ m).toSimpleGraph
      (fun u v => (cliqueToMMOMain H₀ m).edgeWeight u.val v.val) (mmoParams H₀ m).2.2.2 dir) :
    ∀ zc ∈ mmoBaseWithCap H₀ m, outBaseNat H₀ m dir zc.1 = zc.2 := by
  classical
  let x := cliqueToMMOMain H₀ m
  let N_base := mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
  have hp := mmoWeightedEdges_props H₀ hm hE
  have heBase_nodup : (mmoEBaseList H₀ m).Nodup := by
    let e5 := (mmoBaseWithCap H₀ m).flatMap fun zc =>
      let z := zc.1
      let cz := zc.2
      let r := (mmoParams H₀ m).2.2.2
      [((z, mmoVY N_base z), r - cz),
       ((mmoVY N_base z, mmoVU1 N_base z), r),
       ((mmoVU1 N_base z, mmoVU2 N_base z), r),
       ((mmoVU1 N_base z, mmoVU3 N_base z), r),
       ((mmoVU2 N_base z, mmoVU3 N_base z), r)]
    have hsub : (mmoWeightedEdges H₀ m).map (·.1) =
        (mmoEBaseList H₀ m).map (·.1) ++ e5.map (·.1) := by
      rw [mmoWeightedEdges_def]; unfold mmoEBaseList
      dsimp only
      simp only [List.map_append, e5, N_base]
    exact List.Nodup.of_map _ (List.Nodup.of_append_left (hsub ▸ hp.2))
  have hbase_nodup : (mmoBaseWithCap H₀ m).Nodup :=
    List.Nodup.of_map _ (mmoBaseWithCap_nodup H₀ m)
  have hsum_cap : ∑ zc ∈ (mmoBaseWithCap H₀ m).toFinset, zc.2 =
      ((mmoBaseWithCap H₀ m).map (·.2)).sum :=
    List.sum_toFinset (fun zc : ℕ × ℕ => zc.2) hbase_nodup
  have hsum_eb : ∑ e ∈ (mmoEBaseList H₀ m).toFinset, e.2 =
      ((mmoEBaseList H₀ m).map (·.2)).sum :=
    List.sum_toFinset (fun e : (ℕ × ℕ) × ℕ => e.2) heBase_nodup
  let termBase : {v // v ∈ x.graph.vertices} → {v // v ∈ x.graph.vertices} → ℕ :=
    fun u v => if u.val < N_base ∧ v.val < N_base ∧ x.toSimpleGraph.Adj u v ∧ dir u v = true then
      x.edgeWeight u.val v.val else 0
  let pairTerm : {v // v ∈ x.graph.vertices} → {v // v ∈ x.graph.vertices} → ℕ :=
    fun u v => if u.val < v.val ∧ v.val < N_base ∧ x.toSimpleGraph.Adj u v then
      x.edgeWeight u.val v.val else 0
  have hsum_out : ∑ zc ∈ (mmoBaseWithCap H₀ m).toFinset, outBaseNat H₀ m dir zc.1 =
      ∑ u : {v // v ∈ x.graph.vertices}, ∑ v : {v // v ∈ x.graph.vertices}, termBase u v := by
    have hrow : ∀ u : {v // v ∈ x.graph.vertices},
        (if u.val < N_base then outBaseNat H₀ m dir u.val else 0) =
        ∑ v : {v // v ∈ x.graph.vertices}, termBase u v := by
      intro u
      by_cases hu : u.val < N_base
      · simp only [hu, ↓reduceIte]
        unfold outBaseNat
        dsimp only
        split_ifs with h
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          dsimp [termBase]
          simp only [hu, true_and, x]
          split_ifs <;> rfl
        · exact absurd u.2 h
      · simp only [hu, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun v _ => ?_
        simp [termBase, hu]
    have hbij : ∑ zc ∈ (mmoBaseWithCap H₀ m).toFinset, outBaseNat H₀ m dir zc.1 =
        ∑ u : {v // v ∈ x.graph.vertices},
          (if u.val < N_base then outBaseNat H₀ m dir u.val else 0) := by
      rw [← Finset.sum_filter (s := Finset.univ)
        (f := fun u : {v // v ∈ x.graph.vertices} => outBaseNat H₀ m dir u.val)
        (p := fun u => u.val < N_base)]
      refine Finset.sum_bij (fun zc _ => ⟨zc.1, mem_verts_of_base (List.mem_toFinset.mp ‹_›)⟩)
        ?_ ?_ ?_ ?_
      · intro zc hzc
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (mem_mmoBaseWithCap_lt H₀ m (List.mem_toFinset.mp hzc)).1⟩
      · intro a ha b hb heq
        have h1 : a.1 = b.1 := congrArg Subtype.val heq
        have hnd := mmoBaseWithCap_nodup H₀ m
        rw [List.mem_toFinset] at ha hb
        obtain ⟨k₁, hk₁, rfl⟩ := List.mem_iff_getElem.mp ha
        obtain ⟨k₂, hk₂, hbk⟩ := List.mem_iff_getElem.mp hb
        have hmap : ((mmoBaseWithCap H₀ m).map (·.1))[k₁]'(by simp [hk₁]) =
            ((mmoBaseWithCap H₀ m).map (·.1))[k₂]'(by simp [hk₂]) := by
          simp only [List.getElem_map]; exact h1.trans (congrArg Prod.fst hbk).symm
        have hk := hnd.getElem_inj_iff.mp hmap
        subst hk; exact hbk
      · intro u hu
        have hult := (Finset.mem_filter.mp hu).2
        obtain ⟨cu, hcu⟩ := mem_mmoBaseWithCap_of_lt_nBase u.2 hult
        exact ⟨(u.val, cu), List.mem_toFinset.mpr hcu, Subtype.ext rfl⟩
      · intro _ _; rfl
    rw [hbij]
    exact Finset.sum_congr rfl fun u _ => hrow u
  have hsum_pair : (∑ u : {v // v ∈ x.graph.vertices},
      ∑ v : {v // v ∈ x.graph.vertices}, termBase u v) =
      ∑ u : {v // v ∈ x.graph.vertices},
        ∑ v : {v // v ∈ x.graph.vertices}, pairTerm u v := by
    have hsplit : ∀ u v : {v // v ∈ x.graph.vertices},
        termBase u v + termBase v u = pairTerm u v + pairTerm v u := by
      intro u v
      dsimp [termBase, pairTerm]
      by_cases hadj : x.toSimpleGraph.Adj u v
      · have hne : u.val ≠ v.val := fun h => hadj.ne (Subtype.ext h)
        have hd := hdir.1 u v hadj
        rw [x.edgeWeight_comm v.val u.val]
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hu_lt : ¬ v.val < u.val := Nat.not_lt.mpr hlt.le
          by_cases hb1 : u.val < N_base <;> by_cases hb2 : v.val < N_base
          · cases hdu : dir u v <;> cases hdv : dir v u <;>
              simp [hadj, hadj.symm, hlt, hu_lt, hb1, hb2, hdu, hdv] at hd ⊢
          · simp [hadj, hadj.symm, hlt, hu_lt, hb1, hb2]
          · exfalso; exact hb1 (lt_trans hlt hb2)
          · simp [hadj, hadj.symm, hlt, hu_lt, hb1, hb2]
        · have hu_lt : ¬ u.val < v.val := Nat.not_lt.mpr hlt.le
          by_cases hb1 : u.val < N_base <;> by_cases hb2 : v.val < N_base
          · cases hdu : dir u v <;> cases hdv : dir v u <;>
              simp [hadj, hadj.symm, hlt, hu_lt, hb1, hb2, hdu, hdv] at hd ⊢
          · exfalso; exact hb2 (lt_trans hlt hb1)
          · simp [hadj, hadj.symm, hlt, hu_lt, hb1, hb2]
          · simp [hadj, hadj.symm, hlt, hu_lt, hb1, hb2]
      · have hadj' : ¬ x.toSimpleGraph.Adj v u := fun h => hadj h.symm
        simp [hadj, hadj']
    have h2 : 2 * (∑ u, ∑ v, termBase u v) = 2 * (∑ u, ∑ v, pairTerm u v) := by
      have hcomm1 : (∑ u, ∑ v, termBase u v) = ∑ u, ∑ v, termBase v u := Finset.sum_comm
      have hcomm2 : (∑ u, ∑ v, pairTerm u v) = ∑ u, ∑ v, pairTerm v u := Finset.sum_comm
      rw [two_mul]
      conv_lhs => rhs; rw [hcomm1]
      rw [two_mul]
      conv_rhs => rhs; rw [hcomm2]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => hsplit u v
    omega
  have hsum_eb_pair : ∑ u : {v // v ∈ x.graph.vertices},
      ∑ v : {v // v ∈ x.graph.vertices}, pairTerm u v =
      ∑ e ∈ (mmoEBaseList H₀ m).toFinset, e.2 := by
    rw [← Fintype.sum_prod_type']
    have hfilt : (∑ p : {v // v ∈ x.graph.vertices} × {v // v ∈ x.graph.vertices},
        pairTerm p.1 p.2) =
        ∑ p ∈ Finset.univ.filter (fun p : {v // v ∈ x.graph.vertices} ×
            {v // v ∈ x.graph.vertices} =>
            p.1.val < p.2.val ∧ p.2.val < N_base ∧ x.toSimpleGraph.Adj p.1 p.2),
          x.edgeWeight p.1.val p.2.val := by
      rw [Finset.sum_filter]
    rw [hfilt]
    refine Finset.sum_bij (fun p _ =>
        ((p.1.val, p.2.val), x.edgeWeight p.1.val p.2.val)) ?_ ?_ ?_ ?_
    · intro p hp'
      obtain ⟨_, _, hb2, hadj⟩ := Finset.mem_filter.mp hp'
      rcases (main_adj_iff_mem hm hE p.1 p.2).mp hadj with ⟨w, hw⟩ | ⟨w, hw⟩
      · have hw_eq : x.edgeWeight p.1.val p.2.val = w := main_edgeWeight_of_mem hm hE hw
        rw [hw_eq]
        exact List.mem_toFinset.mpr (eBase_mem_iff_weighted.mpr ⟨hw, hb2⟩)
      · exfalso; have := (hp.1 _ hw).1; dsimp only at this; omega
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext (Subtype.ext hab.1.1) (Subtype.ext hab.1.2)
    · rintro ⟨⟨a, b⟩, w⟩ he
      rw [List.mem_toFinset] at he
      obtain ⟨hw, hb⟩ := eBase_mem_iff_weighted.mp he
      have hlt_ab : a < b := (hp.1 _ hw).1
      obtain ⟨⟨ca, hca⟩, ⟨cb, hcb⟩⟩ := eBase_endpoints_base he
      have ha_v := mem_verts_of_base hca
      have hb_v := mem_verts_of_base hcb
      have hadj := main_adj_of_mem hm hE hw ha_v hb_v
      have hw_eq := main_edgeWeight_of_mem hm hE hw
      refine ⟨(⟨a, ha_v⟩, ⟨b, hb_v⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_ab, hb, hadj⟩,
        ?_⟩
      dsimp only [x]
      rw [hw_eq]
    · intro _ _; rfl
  have hcap_eq := mmo_cap_sum_eq_edge_sum H₀ hm hE
  have hsum_eq : ∑ zc ∈ (mmoBaseWithCap H₀ m).toFinset, outBaseNat H₀ m dir zc.1 =
      ∑ zc ∈ (mmoBaseWithCap H₀ m).toFinset, zc.2 := by
    rw [hsum_out, hsum_pair, hsum_eb_pair, hsum_eb, hsum_cap]
    exact hcap_eq.symm
  have hle_each : ∀ zc ∈ (mmoBaseWithCap H₀ m).toFinset, outBaseNat H₀ m dir zc.1 ≤ zc.2 :=
    fun zc hzc => outBaseNat_le_cap hm hE dir hdir (List.mem_toFinset.mp hzc)
  intro zc hzc
  exact (Finset.sum_eq_sum_iff_of_le hle_each).mp hsum_eq zc (List.mem_toFinset.mpr hzc)

/-! #### Base-list membership, sum identities, and `cliqueToMMOMain_mem_iff` -/

lemma mem_mmoBaseWithCap_VS {H₀ : Cslib.Complexity.Graph} {m i : ℕ} (hi : i < m) :
    (mmoVS i, (mmoParams H₀ m).1) ∈ mmoBaseWithCap H₀ m := by
  rw [mmoBaseWithCap_def]
  simp only [List.mem_append, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨i, hi, rfl⟩)))

lemma mem_mmoBaseWithCap_VB {H₀ : Cslib.Complexity.Graph} {m i j : ℕ}
    (hi : i < m) (hj : j < m) (hij : i ≠ j) :
    (mmoVB m i j, (mmoParams H₀ m).2.2.1) ∈ mmoBaseWithCap H₀ m := by
  rw [mmoBaseWithCap_def]
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩)))

lemma mem_mmoBaseWithCap_VBbar {H₀ : Cslib.Complexity.Graph} {m i j : ℕ}
    (hi : i < m) (hj : j < m) (hij : i ≠ j) :
    (mmoVBbar m i j, (mmoParams H₀ m).2.2.1) ∈ mmoBaseWithCap H₀ m := by
  rw [mmoBaseWithCap_def]
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  exact Or.inl (Or.inl (Or.inr ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩))

lemma mem_mmoBaseWithCap_VT {H₀ : Cslib.Complexity.Graph} {m i j : ℕ}
    (hi : i < m) (hj : j < m) (hij : i < j) :
    (mmoVT m i j, (mmoParams H₀ m).2.1) ∈ mmoBaseWithCap H₀ m := by
  rw [mmoBaseWithCap_def]
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  exact Or.inl (Or.inr ⟨i, hi, j, ⟨hj, hij⟩, rfl⟩)

lemma mem_mmoBaseWithCap_VG {H₀ : Cslib.Complexity.Graph} {m i v : ℕ}
    (hi : i < m) (hv : v < 2 * H₀.distinctVertices.length) :
    (mmoVG m (2 * H₀.distinctVertices.length) i v, (mmoParams H₀ m).1) ∈
      mmoBaseWithCap H₀ m := by
  rw [mmoBaseWithCap_def]
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inr (Or.inl ⟨i, hi, v, hv, rfl⟩)

lemma mem_mmoBaseWithCap_VH {H₀ : Cslib.Complexity.Graph} {m i j idx : ℕ}
    (hi : i < m) (hj : j < m) (hij : i < j) (hidx : idx < (mmoOrdEdges H₀).length) :
    (mmoVH m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length i j idx,
      (mmoParams H₀ m).2.1) ∈ mmoBaseWithCap H₀ m := by
  rw [mmoBaseWithCap_def]
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  exact Or.inr (Or.inr ⟨i, hi, j, ⟨hj, hij⟩, idx, hidx, rfl⟩)

lemma mem_eBase_e1 {H₀ : Cslib.Complexity.Graph} {m i v : ℕ}
    (hi : i < m) (hv : v < 2 * H₀.distinctVertices.length) :
    ((mmoVS i, mmoVG m (2 * H₀.distinctVertices.length) i v), (mmoParams H₀ m).1) ∈
      mmoEBaseList H₀ m := by
  unfold mmoEBaseList
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  exact Or.inl (Or.inl (Or.inl ⟨i, hi, v, hv, rfl⟩))

lemma mem_eBase_e2B {H₀ : Cslib.Complexity.Graph} {m i j v : ℕ}
    (hi : i < m) (hj : j < m) (hij : i ≠ j) (hv : v < 2 * H₀.distinctVertices.length) :
    ((mmoVB m i j, mmoVG m (2 * H₀.distinctVertices.length) i v), v + 1) ∈
      mmoEBaseList H₀ m := by
  unfold mmoEBaseList
  simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_range,
    decide_eq_true_eq, List.mem_cons]
  exact Or.inl (Or.inl (Or.inr ⟨i, hi, j, ⟨hj, hij⟩, v, hv, Or.inl rfl⟩))

lemma mem_eBase_e2Bbar {H₀ : Cslib.Complexity.Graph} {m i j v : ℕ}
    (hi : i < m) (hj : j < m) (hij : i ≠ j) (hv : v < 2 * H₀.distinctVertices.length) :
    ((mmoVBbar m i j, mmoVG m (2 * H₀.distinctVertices.length) i v),
      2 * H₀.distinctVertices.length - v) ∈ mmoEBaseList H₀ m := by
  unfold mmoEBaseList
  simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_range,
    decide_eq_true_eq, List.mem_cons]
  exact Or.inl (Or.inl (Or.inr ⟨i, hi, j, ⟨hj, hij⟩, v, hv, Or.inr (Or.inl rfl)⟩))

lemma mem_eBase_e3 {H₀ : Cslib.Complexity.Graph} {m i j idx : ℕ}
    (hi : i < m) (hj : j < m) (hij : i < j) (hidx : idx < (mmoOrdEdges H₀).length) :
    ((mmoVT m i j, mmoVH m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length i j idx),
      (mmoParams H₀ m).2.1) ∈ mmoEBaseList H₀ m := by
  unfold mmoEBaseList
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq]
  exact Or.inl (Or.inr ⟨i, hi, j, ⟨hj, hij⟩, idx, hidx, rfl⟩)

lemma mem_eBase_e4 {H₀ : Cslib.Complexity.Graph} {m i j idx : ℕ}
    (hi : i < m) (hj : j < m) (hij : i < j) (hidx : idx < (mmoOrdEdges H₀).length) :
    let n := 2 * H₀.distinctVertices.length
    let E₂ := (mmoOrdEdges H₀).length
    let uv := (mmoOrdEdges H₀).getD idx (0, 0)
    ((mmoVB m i j, mmoVH m n E₂ i j idx), n - uv.1) ∈ mmoEBaseList H₀ m ∧
    ((mmoVBbar m i j, mmoVH m n E₂ i j idx), uv.1 + 1) ∈ mmoEBaseList H₀ m ∧
    ((mmoVB m j i, mmoVH m n E₂ i j idx), n - uv.2) ∈ mmoEBaseList H₀ m ∧
    ((mmoVBbar m j i, mmoVH m n E₂ i j idx), uv.2 + 1) ∈ mmoEBaseList H₀ m := by
  intro n E₂ uv
  have hm : ∀ e ∈ [((mmoVB m i j, mmoVH m n E₂ i j idx), n - uv.1),
      ((mmoVBbar m i j, mmoVH m n E₂ i j idx), uv.1 + 1),
      ((mmoVB m j i, mmoVH m n E₂ i j idx), n - uv.2),
      ((mmoVBbar m j i, mmoVH m n E₂ i j idx), uv.2 + 1)], e ∈ mmoEBaseList H₀ m := by
    intro e he
    unfold mmoEBaseList
    simp only [List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    exact Or.inr ⟨i, hi, j, ⟨hj, hij⟩, idx, hidx, he⟩
  exact ⟨hm _ (by simp), hm _ (by simp), hm _ (by simp), hm _ (by simp)⟩

lemma eBase_left_lt_right_ge {H₀ : Cslib.Complexity.Graph} {m a b w : ℕ}
    (h : ((a, b), w) ∈ mmoEBaseList H₀ m) :
    a < mmoCoreEnd m ∧ mmoCoreEnd m ≤ b ∧
      b < mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length := by
  set n := 2 * H₀.distinctVertices.length
  set E₂ := (mmoOrdEdges H₀).length
  have hcore1 : m ≤ mmoCoreEnd m := by rw [mmoCoreEnd_def]; omega
  have hcore2 : m + m * m ≤ mmoCoreEnd m := by
    have : mmoCoreEnd m = m + 3 * (m * m) := by rw [mmoCoreEnd_def]; ring
    linarith [Nat.zero_le (m * m)]
  have hcore3 : m + 2 * m * m ≤ mmoCoreEnd m := by
    have : mmoCoreEnd m = m + 2 * m * m + m * m := by rw [mmoCoreEnd_def]; ring
    linarith [Nat.zero_le (m * m)]
  have hvg_le : mmoCoreEnd m + m * n ≤ mmoNBase m n E₂ := Nat.le_add_right _ _
  unfold mmoEBaseList at h
  dsimp only at h
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_range, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ((⟨i, hi, v, hv, hp⟩ | ⟨i, hi, j, ⟨hj, _⟩, v, hv, hp⟩) |
      ⟨i, hi, j, ⟨hj, _⟩, idx, hidx, hp⟩) | ⟨i, hi, j, ⟨hj, _⟩, idx, hidx, hp⟩
  · have ha := (congrArg (·.1.1) hp).symm; have hb := (congrArg (·.1.2) hp).symm
    dsimp only at ha hb; rw [ha, hb]
    have hg := mmoVG_range hi hv
    exact ⟨lt_of_lt_of_le (mmoVS_lt hi) hcore1, hg.1, lt_of_lt_of_le hg.2 hvg_le⟩
  · rcases hp with hp | hp
    · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
      dsimp only at ha hb; rw [ha, hb]
      have hg := mmoVG_range hi hv
      exact ⟨lt_of_lt_of_le (mmoVB_range hi hj).2 hcore2, hg.1, lt_of_lt_of_le hg.2 hvg_le⟩
    · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
      dsimp only at ha hb; rw [ha, hb]
      have hg := mmoVG_range hi hv
      exact ⟨lt_of_lt_of_le (mmoVBbar_range hi hj).2 hcore3, hg.1, lt_of_lt_of_le hg.2 hvg_le⟩
  · have ha := (congrArg (·.1.1) hp).symm; have hb := (congrArg (·.1.2) hp).symm
    dsimp only at ha hb; rw [ha, hb]
    have hh := mmoVH_range (n := n) hi hj hidx
    exact ⟨(mmoVT_range hi hj).2, le_trans (Nat.le_add_right _ _) hh.1, hh.2⟩
  · rcases hp with hp | hp | hp | hp
    · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
      dsimp only at ha hb; rw [ha, hb]
      have hh := mmoVH_range (n := n) hi hj hidx
      exact ⟨lt_of_lt_of_le (mmoVB_range hi hj).2 hcore2,
        le_trans (Nat.le_add_right _ _) hh.1, hh.2⟩
    · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
      dsimp only at ha hb; rw [ha, hb]
      have hh := mmoVH_range (n := n) hi hj hidx
      exact ⟨lt_of_lt_of_le (mmoVBbar_range hi hj).2 hcore3,
        le_trans (Nat.le_add_right _ _) hh.1, hh.2⟩
    · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
      dsimp only at ha hb; rw [ha, hb]
      have hh := mmoVH_range (n := n) hi hj hidx
      exact ⟨lt_of_lt_of_le (mmoVB_range hj hi).2 hcore2,
        le_trans (Nat.le_add_right _ _) hh.1, hh.2⟩
    · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
      dsimp only at ha hb; rw [ha, hb]
      have hh := mmoVH_range (n := n) hi hj hidx
      exact ⟨lt_of_lt_of_le (mmoVBbar_range hj hi).2 hcore3,
        le_trans (Nat.le_add_right _ _) hh.1, hh.2⟩

lemma sum_fin_succ (n : ℕ) :
    (∑ v : Fin n, (v.val + 1)) = n * (n + 1) / 2 := by
  have heven : ∀ k : ℕ, 2 * (k * (k + 1) / 2) = k * (k + 1) := fun k => by
    rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
    · subst ht; have : (t + t) * (t + t + 1) = 2 * (t * (t + t + 1)) := by ring
      omega
    · subst ht; have : (2 * t + 1) * (2 * t + 1 + 1) = 2 * ((2 * t + 1) * (t + 1)) := by ring
      omega
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have h1 := heven n
    have h2 := heven (n + 1)
    have h3 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    omega

lemma sum_fin_mirror (n : ℕ) :
    (∑ v : Fin n, (n - v.val)) = n * (n + 1) / 2 := by
  have hbij : ∑ v : Fin n, (n - v.val) = ∑ v : Fin n, (v.val + 1) := by
    refine Finset.sum_bij (fun v _ => Fin.rev v) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.rev_injective h)
      (fun v _ => ⟨Fin.rev v, Finset.mem_univ _, Fin.rev_rev v⟩) ?_
    intro v _
    simp only [Fin.val_rev]
    omega
  rw [hbij, sum_fin_succ]

lemma sum_list_getD {α : Type*} (l : List α) (d : α) (f : α → ℕ) :
    (∑ idx : Fin l.length, f (l.getD idx.val d)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.length_cons, Fin.sum_univ_succ, List.map_cons, List.sum_cons]
    have h0 : (hd :: tl).getD (0 : Fin (tl.length + 1)).val d = hd := by simp
    have hs : ∀ i : Fin tl.length,
        (hd :: tl).getD i.succ.val d = tl.getD i.val d := fun i => by simp
    rw [h0]
    simp_rw [hs]
    rw [ih]

lemma sum_ordEdges_fst (H₀ : Cslib.Complexity.Graph) :
    ∑ idx : Fin (mmoOrdEdges H₀).length,
      (2 * H₀.distinctVertices.length - ((mmoOrdEdges H₀).getD idx.val (0, 0)).1) = mmoSB H₀ := by
  rw [mmoSB_def]
  rw [foldl_add_eq_sum, Nat.zero_add]
  exact sum_list_getD (mmoOrdEdges H₀) (0, 0) (fun uv => 2 * H₀.distinctVertices.length - uv.1)

lemma sum_ordEdges_snd (H₀ : Cslib.Complexity.Graph) :
    ∑ idx : Fin (mmoOrdEdges H₀).length,
      (2 * H₀.distinctVertices.length - ((mmoOrdEdges H₀).getD idx.val (0, 0)).2) = mmoSB H₀ := by
  set n := 2 * H₀.distinctVertices.length
  rw [sum_list_getD (mmoOrdEdges H₀) (0, 0) (fun uv => n - uv.2),
    list_map_sum_eq_finset_sum (mmoOrdEdges_nodup H₀)]
  have hbij : ∑ uv ∈ (mmoOrdEdges H₀).toFinset, (n - uv.2) =
      ∑ uv ∈ (mmoOrdEdges H₀).toFinset, (n - uv.1) := by
    refine Finset.sum_bij (fun uv _ => (uv.2, uv.1)) ?_ ?_ ?_ ?_
    · intro uv huv
      rw [List.mem_toFinset] at huv ⊢
      exact mmoOrdEdges_symm.mp huv
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro uv huv
      rw [List.mem_toFinset] at huv
      exact ⟨(uv.2, uv.1), List.mem_toFinset.mpr (mmoOrdEdges_symm.mp huv), rfl⟩
    · intro _ _; rfl
  rw [hbij, ← list_map_sum_eq_finset_sum (mmoOrdEdges_nodup H₀)]
  rw [mmoSB_def]
  rw [foldl_add_eq_sum, Nat.zero_add]

lemma sum_ordEdges_fst_succ (H₀ : Cslib.Complexity.Graph) :
    ∑ idx : Fin (mmoOrdEdges H₀).length,
      (((mmoOrdEdges H₀).getD idx.val (0, 0)).1 + 1) = mmoSB H₀ := by
  set n := 2 * H₀.distinctVertices.length
  have hadd : ∑ idx : Fin (mmoOrdEdges H₀).length,
      ((n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).1) +
        (((mmoOrdEdges H₀).getD idx.val (0, 0)).1 + 1)) =
      (mmoOrdEdges H₀).length * (n + 1) := by
    have hterm : ∀ idx : Fin (mmoOrdEdges H₀).length,
        (n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).1) +
          (((mmoOrdEdges H₀).getD idx.val (0, 0)).1 + 1) = n + 1 := by
      intro idx
      have h1 : ((mmoOrdEdges H₀).getD idx.val (0, 0)).1 < n := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx.isLt, Option.getD_some]
        exact (mirrorAdjBool_props H₀ (mem_mmoOrdEdges_iff.mp (List.getElem_mem idx.isLt))).1
      omega
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [Finset.sum_add_distrib, sum_ordEdges_fst] at hadd
  have h2 := mmoSB_twice_eq H₀
  change 2 * mmoSB H₀ = (mmoOrdEdges H₀).length * (n + 1) at h2
  omega

lemma sum_ordEdges_snd_succ (H₀ : Cslib.Complexity.Graph) :
    ∑ idx : Fin (mmoOrdEdges H₀).length,
      (((mmoOrdEdges H₀).getD idx.val (0, 0)).2 + 1) = mmoSB H₀ := by
  set n := 2 * H₀.distinctVertices.length
  have hadd : ∑ idx : Fin (mmoOrdEdges H₀).length,
      ((n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).2) +
        (((mmoOrdEdges H₀).getD idx.val (0, 0)).2 + 1)) =
      (mmoOrdEdges H₀).length * (n + 1) := by
    have hterm : ∀ idx : Fin (mmoOrdEdges H₀).length,
        (n - ((mmoOrdEdges H₀).getD idx.val (0, 0)).2) +
          (((mmoOrdEdges H₀).getD idx.val (0, 0)).2 + 1) = n + 1 := by
      intro idx
      have h2 : ((mmoOrdEdges H₀).getD idx.val (0, 0)).2 < n := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx.isLt, Option.getD_some]
        exact (mirrorAdjBool_props H₀ (mem_mmoOrdEdges_iff.mp (List.getElem_mem idx.isLt))).2.1
      omega
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  rw [Finset.sum_add_distrib, sum_ordEdges_snd] at hadd
  have h2 := mmoSB_twice_eq H₀
  change 2 * mmoSB H₀ = (mmoOrdEdges H₀).length * (n + 1) at h2
  omega

private lemma eBase_left_mem {H₀ : Cslib.Complexity.Graph} {m z : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length)
    (hz : z < mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length)
    {u : {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices}}
    (hu_lt : u.val < mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length)
    (hz_m : z ∈ (cliqueToMMOMain H₀ m).graph.vertices)
    (hadj : (cliqueToMMOMain H₀ m).toSimpleGraph.Adj ⟨z, hz_m⟩ u)
    (h_not_right : ¬ ∃ w, ((u.val, z), w) ∈ mmoEBaseList H₀ m) :
    ∃ w, ((z, u.val), w) ∈ mmoEBaseList H₀ m := by
  rcases (main_adj_iff_mem hm hE _ _).mp hadj with ⟨w, hw⟩ | ⟨w, hw⟩
  · exact ⟨w, eBase_mem_iff_weighted.mpr ⟨hw, hu_lt⟩⟩
  · exact absurd ⟨w, eBase_mem_iff_weighted.mpr ⟨hw, hz⟩⟩ h_not_right

lemma base_edge_VS_only {H₀ : Cslib.Complexity.Graph} {m i : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length) (hi : i < m)
    {u : {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices}}
    (hu_lt : u.val < mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length)
    (hadj : (cliqueToMMOMain H₀ m).toSimpleGraph.Adj
      ⟨mmoVS i, mem_verts_of_base (mem_mmoBaseWithCap_VS hi)⟩ u) :
    ∃ v < 2 * H₀.distinctVertices.length,
      u.val = mmoVG m (2 * H₀.distinctVertices.length) i v := by
  let n := 2 * H₀.distinctVertices.length
  have h2 : m ≤ mmoCoreEnd m := by change m ≤ m + 3 * m * m; exact Nat.le_add_right _ _
  have hz_lt : mmoVS i < mmoNBase m n (mmoOrdEdges H₀).length := by
    have h1 := mmoVS_lt hi
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2)
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  obtain ⟨w, heb⟩ := eBase_left_mem hm hE hz_lt hu_lt
      (mem_verts_of_base (mem_mmoBaseWithCap_VS hi)) hadj
      (fun ⟨w, heb⟩ => by
        have hr := (eBase_left_lt_right_ge heb).2.1
        have := mmoVS_lt hi
        omega)
  · unfold mmoEBaseList at heb
    dsimp only at heb
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at heb
    rcases heb with ((⟨i', hi', v, hv, hp⟩ | ⟨i', hi', j', ⟨hj', _⟩, v, hv, hp⟩) |
        ⟨i', hi', j', ⟨hj', _⟩, idx, _, hp⟩) | ⟨i', hi', j', ⟨hj', _⟩, idx, _, hp⟩
    · have ha := (congrArg (·.1.1) hp).symm
      have hb := (congrArg (·.1.2) hp).symm
      dsimp only at ha hb
      have hi_eq : i' = i := by simp only [mmoVS_def] at ha; omega
      subst hi_eq
      exact ⟨v, hv, hb⟩
    · exfalso
      rcases hp with hp | hp
      · have ha := congrArg (·.1.1) hp; dsimp only at ha
        have h1 := mmoVS_lt hi; have h2 := mmoVB_range hi' hj'; omega
      · have ha := congrArg (·.1.1) hp; dsimp only at ha
        have h1 := mmoVS_lt hi; have h2 := mmoVBbar_range hi' hj'; omega
    · exfalso
      have ha := (congrArg (·.1.1) hp).symm; dsimp only at ha
      have h1 := mmoVS_lt hi; have h2 := mmoVT_range hi' hj'; omega
    · exfalso
      rcases hp with hp | hp | hp | hp <;>
      · have ha := congrArg (·.1.1) hp; dsimp only at ha
        have h1 := mmoVS_lt hi
        first | (have h2 := mmoVB_range hi' hj'; omega)
              | (have h2 := mmoVBbar_range hi' hj'; omega)
              | (have h2 := mmoVB_range hj' hi'; omega)
              | (have h2 := mmoVBbar_range hj' hi'; omega)

lemma base_edge_VT_only {H₀ : Cslib.Complexity.Graph} {m i j : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length) (hi : i < m) (hj : j < m) (hij : i < j)
    {u : {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices}}
    (hu_lt : u.val < mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length)
    (hadj : (cliqueToMMOMain H₀ m).toSimpleGraph.Adj
      ⟨mmoVT m i j, mem_verts_of_base (mem_mmoBaseWithCap_VT hi hj hij)⟩ u) :
    ∃ idx < (mmoOrdEdges H₀).length,
      u.val = mmoVH m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length i j idx := by
  let n := 2 * H₀.distinctVertices.length
  let E₂ := (mmoOrdEdges H₀).length
  have ht := mmoVT_range hi hj
  have h2mm : ∀ a b : ℕ, m + m * m ≤ m + 2 * m * m := fun _ _ => by
    have : 2 * m * m = 2 * (m * m) := by ring
    linarith [Nat.zero_le (m * m)]
  have hz_lt : mmoVT m i j < mmoNBase m n E₂ := by
    have hcore : mmoCoreEnd m ≤ mmoNBase m n E₂ :=
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    have hcore2 : m + 2 * m * m ≤ mmoCoreEnd m := by
      have : mmoCoreEnd m = m + 2 * m * m + m * m := by
        change m + 3 * m * m = m + 2 * m * m + m * m; ring
      linarith [Nat.zero_le (m * m)]
    omega
  obtain ⟨w, heb⟩ := eBase_left_mem hm hE hz_lt hu_lt
      (mem_verts_of_base (mem_mmoBaseWithCap_VT hi hj hij)) hadj
      (fun ⟨w, heb⟩ => by
        have hr := (eBase_left_lt_right_ge heb).2.1
        omega)
  · unfold mmoEBaseList at heb
    dsimp only at heb
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at heb
    rcases heb with ((⟨i', hi', v, hv, hp⟩ | ⟨i', hi', j', ⟨hj', _⟩, v, hv, hp⟩) |
        ⟨i', hi', j', ⟨hj', _⟩, idx, hidx, hp⟩) | ⟨i', hi', j', ⟨hj', _⟩, idx, _, hp⟩
    · exfalso
      have ha := (congrArg (·.1.1) hp).symm; dsimp only at ha
      have h1 := mmoVS_lt hi'; have : m ≤ m + 2 * m * m := Nat.le_add_right _ _; linarith
    · exfalso
      rcases hp with hp | hp
      · have ha := congrArg (·.1.1) hp; dsimp only at ha
        have h1 := mmoVB_range hi' hj'; have := h2mm 0 0; linarith
      · have ha := congrArg (·.1.1) hp; dsimp only at ha
        have h1 := mmoVBbar_range hi' hj'; omega
    · have ha := (congrArg (·.1.1) hp).symm
      have hb := (congrArg (·.1.2) hp).symm
      dsimp only at ha hb
      simp only [mmoVT_def] at ha
      have heq : i' * m + j' = i * m + j := by omega
      obtain ⟨rfl, rfl⟩ := pairCode_inj hj' hj heq
      exact ⟨idx, hidx, hb⟩
    · exfalso
      rcases hp with hp | hp | hp | hp <;>
      · have ha := congrArg (·.1.1) hp; dsimp only at ha
        have := h2mm 0 0
        first | (have h1 := mmoVB_range hi' hj'; linarith)
              | (have h1 := mmoVBbar_range hi' hj'; omega)
              | (have h1 := mmoVB_range hj' hi'; linarith)
              | (have h1 := mmoVBbar_range hj' hi'; omega)

lemma base_edge_VG_only {H₀ : Cslib.Complexity.Graph} {m i v : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length)
    (hi : i < m) (hv : v < 2 * H₀.distinctVertices.length)
    {u : {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices}}
    (hu_lt : u.val < mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length)
    (hadj : (cliqueToMMOMain H₀ m).toSimpleGraph.Adj
      ⟨mmoVG m (2 * H₀.distinctVertices.length) i v,
        mem_verts_of_base (mem_mmoBaseWithCap_VG hi hv)⟩ u) :
    u.val = mmoVS i ∨ (∃ j < m, i ≠ j ∧ (u.val = mmoVB m i j ∨ u.val = mmoVBbar m i j)) := by
  let n := 2 * H₀.distinctVertices.length
  have hg := mmoVG_range hi hv
  rcases (main_adj_iff_mem hm hE _ _).mp hadj with ⟨w, hw⟩ | ⟨w, hw⟩
  · exfalso
    have heb := eBase_mem_iff_weighted.mpr ⟨hw, hu_lt⟩
    have hl := (eBase_left_lt_right_ge heb).1
    dsimp only at hl
    omega
  · have heb := eBase_mem_iff_weighted.mpr ⟨hw,
      lt_of_lt_of_le hg.2 (Nat.le_add_right _ _)⟩
    unfold mmoEBaseList at heb
    dsimp only at heb
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at heb
    rcases heb with ((⟨i', hi', v', hv', hp⟩ | ⟨i', hi', j', ⟨hj', hij'⟩, v', hv', hp⟩) |
        ⟨i', hi', j', ⟨hj', _⟩, idx, hidx, hp⟩) | ⟨i', hi', j', ⟨hj', _⟩, idx, hidx, hp⟩
    · have ha := (congrArg (·.1.1) hp).symm
      have hb := (congrArg (·.1.2) hp).symm
      dsimp only at ha hb
      simp only [mmoVG_def] at hb
      have heq : i' * n + v' = i * n + v := by dsimp only [n] at hb ⊢; omega
      obtain ⟨rfl, _⟩ := pairCode_inj hv' hv heq
      exact Or.inl ha
    · rcases hp with hp | hp
      · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
        dsimp only at ha hb
        simp only [mmoVG_def] at hb
        have heq : i' * n + v' = i * n + v := by dsimp only [n] at hb ⊢; omega
        obtain ⟨rfl, _⟩ := pairCode_inj hv' hv heq
        exact Or.inr ⟨j', hj', hij', Or.inl ha⟩
      · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
        dsimp only at ha hb
        simp only [mmoVG_def] at hb
        have heq : i' * n + v' = i * n + v := by dsimp only [n] at hb ⊢; omega
        obtain ⟨rfl, _⟩ := pairCode_inj hv' hv heq
        exact Or.inr ⟨j', hj', hij', Or.inr ha⟩
    · exfalso
      have hb := (congrArg (·.1.2) hp).symm; dsimp only at hb
      have hh := mmoVH_range (n := n) hi' hj' hidx; dsimp only [n] at hh hg; omega
    · exfalso
      rcases hp with hp | hp | hp | hp <;>
      · have hb := congrArg (·.1.2) hp; dsimp only at hb
        have hh := mmoVH_range (n := n) hi' hj' hidx; dsimp only [n] at hh hg; omega

lemma base_edge_VH_only {H₀ : Cslib.Complexity.Graph} {m i j idx : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length)
    (hi : i < m) (hj : j < m) (hij : i < j) (hidx : idx < (mmoOrdEdges H₀).length)
    {u : {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices}}
    (hadj : (cliqueToMMOMain H₀ m).toSimpleGraph.Adj
      ⟨mmoVH m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length i j idx,
        mem_verts_of_base (mem_mmoBaseWithCap_VH hi hj hij hidx)⟩ u)
    (hu_lt : u.val < mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length) :
    u.val = mmoVT m i j ∨ u.val = mmoVB m i j ∨ u.val = mmoVBbar m i j ∨
      u.val = mmoVB m j i ∨ u.val = mmoVBbar m j i := by
  let n := 2 * H₀.distinctVertices.length
  let E₂ := (mmoOrdEdges H₀).length
  have hh := mmoVH_range (n := n) hi hj hidx
  rcases (main_adj_iff_mem hm hE _ _).mp hadj with ⟨w, hw⟩ | ⟨w, hw⟩
  · exfalso
    have heb := eBase_mem_iff_weighted.mpr ⟨hw, hu_lt⟩
    have hl := (eBase_left_lt_right_ge heb).1
    dsimp only at hl
    have hle : mmoCoreEnd m ≤ mmoCoreEnd m + m * n := Nat.le_add_right _ _
    dsimp only [n, E₂] at hh hle
    omega
  · have heb := eBase_mem_iff_weighted.mpr ⟨hw, hh.2⟩
    unfold mmoEBaseList at heb
    dsimp only at heb
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at heb
    rcases heb with ((⟨i', hi', v, hv, hp⟩ | ⟨i', hi', j', ⟨hj', _⟩, v, hv, hp⟩) |
        ⟨i', hi', j', ⟨hj', _⟩, idx', hidx', hp⟩) | ⟨i', hi', j', ⟨hj', _⟩, idx', hidx', hp⟩
    · exfalso
      have hb := (congrArg (·.1.2) hp).symm; dsimp only at hb
      have hg := mmoVG_range hi' hv; dsimp only [n] at hh; omega
    · exfalso
      rcases hp with hp | hp <;>
      · have hb := congrArg (·.1.2) hp; dsimp only at hb
        have hg := mmoVG_range hi' hv; dsimp only [n] at hh; omega
    · have ha := (congrArg (·.1.1) hp).symm
      have hb := (congrArg (·.1.2) hp).symm
      dsimp only at ha hb
      simp only [mmoVH_def] at hb
      have heq : (i' * m + j') * E₂ + idx' = (i * m + j) * E₂ + idx := by
        dsimp only [n, E₂] at hb ⊢; omega
      obtain ⟨rfl, rfl, _⟩ := tripleCode_inj hj' hj hidx' hidx heq
      exact Or.inl ha
    · rcases hp with hp | hp | hp | hp
      · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
        dsimp only at ha hb; simp only [mmoVH_def] at hb
        have heq : (i' * m + j') * E₂ + idx' = (i * m + j) * E₂ + idx := by
          dsimp only [n, E₂] at hb ⊢; omega
        obtain ⟨rfl, rfl, _⟩ := tripleCode_inj hj' hj hidx' hidx heq
        exact Or.inr (Or.inl ha)
      · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
        dsimp only at ha hb; simp only [mmoVH_def] at hb
        have heq : (i' * m + j') * E₂ + idx' = (i * m + j) * E₂ + idx := by
          dsimp only [n, E₂] at hb ⊢; omega
        obtain ⟨rfl, rfl, _⟩ := tripleCode_inj hj' hj hidx' hidx heq
        exact Or.inr (Or.inr (Or.inl ha))
      · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
        dsimp only at ha hb; simp only [mmoVH_def] at hb
        have heq : (i' * m + j') * E₂ + idx' = (i * m + j) * E₂ + idx := by
          dsimp only [n, E₂] at hb ⊢; omega
        obtain ⟨rfl, rfl, _⟩ := tripleCode_inj hj' hj hidx' hidx heq
        exact Or.inr (Or.inr (Or.inr (Or.inl ha)))
      · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
        dsimp only at ha hb; simp only [mmoVH_def] at hb
        have heq : (i' * m + j') * E₂ + idx' = (i * m + j) * E₂ + idx := by
          dsimp only [n, E₂] at hb ⊢; omega
        obtain ⟨rfl, rfl, _⟩ := tripleCode_inj hj' hj hidx' hidx heq
        exact Or.inr (Or.inr (Or.inr (Or.inr ha)))

lemma base_edge_VB_only {H₀ : Cslib.Complexity.Graph} {m p q : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length) (hp_lt : p < m) (hq_lt : q < m) (hpq : p ≠ q)
    {u : {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices}}
    (hu_lt : u.val < mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length)
    (hadj : (cliqueToMMOMain H₀ m).toSimpleGraph.Adj
      ⟨mmoVB m p q, mem_verts_of_base (mem_mmoBaseWithCap_VB hp_lt hq_lt hpq)⟩ u) :
    (∃ v < 2 * H₀.distinctVertices.length,
      u.val = mmoVG m (2 * H₀.distinctVertices.length) p v) ∨
    (∃ idx < (mmoOrdEdges H₀).length,
      u.val = mmoVH m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
        (min p q) (max p q) idx) := by
  set n := 2 * H₀.distinctVertices.length
  set E₂ := (mmoOrdEdges H₀).length
  have hrb := mmoVB_range hp_lt hq_lt
  have hcore1 : m + m * m ≤ mmoCoreEnd m := by
    have : mmoCoreEnd m = m + 3 * (m * m) := by rw [mmoCoreEnd_def]; ring
    linarith [Nat.zero_le (m * m)]
  have h2mm : m + m * m ≤ m + 2 * m * m := by
    have : 2 * m * m = 2 * (m * m) := by ring
    linarith [Nat.zero_le (m * m)]
  rcases (main_adj_iff_mem hm hE _ _).mp hadj with ⟨w, hw⟩ | ⟨w, hw⟩
  · have heb := eBase_mem_iff_weighted.mpr ⟨hw, hu_lt⟩
    unfold mmoEBaseList at heb
    dsimp only at heb
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at heb
    rcases heb with ((⟨i, hi, v, hv, hp⟩ | ⟨i, hi, j, ⟨hj, _⟩, v, hv, hp⟩) |
        ⟨i, hi, j, ⟨hj, _⟩, idx, _, hp⟩) | ⟨i, hi, j, ⟨hj, hij⟩, idx, hidx, hp⟩
    · exfalso; have ha := (congrArg (·.1.1) hp).symm; dsimp only at ha
      have := mmoVS_lt hi; omega
    · rcases hp with hp | hp
      · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
        dsimp only at ha hb; simp only [mmoVB_def] at ha
        have heq : i * m + j = p * m + q := by omega
        obtain ⟨rfl, rfl⟩ := pairCode_inj hj hq_lt heq
        exact Or.inl ⟨v, hv, hb⟩
      · exfalso; have ha := congrArg (·.1.1) hp; dsimp only at ha
        have := mmoVBbar_range hi hj; omega
    · exfalso; have ha := (congrArg (·.1.1) hp).symm; dsimp only at ha
      have := mmoVT_range hi hj; linarith
    · rcases hp with hp | hp | hp | hp
      · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
        dsimp only at ha hb; simp only [mmoVB_def] at ha
        have heq : i * m + j = p * m + q := by omega
        obtain ⟨rfl, rfl⟩ := pairCode_inj hj hq_lt heq
        rw [min_eq_left hij.le, max_eq_right hij.le]
        exact Or.inr ⟨idx, hidx, hb⟩
      · exfalso; have ha := congrArg (·.1.1) hp; dsimp only at ha
        have := mmoVBbar_range hi hj; omega
      · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
        dsimp only at ha hb; simp only [mmoVB_def] at ha
        have heq : j * m + i = p * m + q := by omega
        obtain ⟨rfl, rfl⟩ := pairCode_inj hi hq_lt heq
        rw [min_eq_right hij.le, max_eq_left hij.le]
        exact Or.inr ⟨idx, hidx, hb⟩
      · exfalso; have ha := congrArg (·.1.1) hp; dsimp only at ha
        have := mmoVBbar_range hj hi; omega
  · exfalso
    have hlt_b : mmoVB m p q < mmoNBase m n E₂ := by
      have : mmoNBase m n E₂ = mmoCoreEnd m + m * n + m * m * E₂ := rfl
      linarith [Nat.zero_le (m * n), Nat.zero_le (m * m * E₂)]
    have heb := eBase_mem_iff_weighted.mpr ⟨hw, hlt_b⟩
    have hr := (eBase_left_lt_right_ge heb).2.1
    dsimp only at hr
    linarith

lemma base_edge_VBbar_only {H₀ : Cslib.Complexity.Graph} {m p q : ℕ}
    (hm : 2 ≤ m) (hE : 0 < (mmoOrdEdges H₀).length) (hp_lt : p < m) (hq_lt : q < m) (hpq : p ≠ q)
    {u : {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices}}
    (hu_lt : u.val < mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length)
    (hadj : (cliqueToMMOMain H₀ m).toSimpleGraph.Adj
      ⟨mmoVBbar m p q, mem_verts_of_base (mem_mmoBaseWithCap_VBbar hp_lt hq_lt hpq)⟩ u) :
    (∃ v < 2 * H₀.distinctVertices.length,
      u.val = mmoVG m (2 * H₀.distinctVertices.length) p v) ∨
    (∃ idx < (mmoOrdEdges H₀).length,
      u.val = mmoVH m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
        (min p q) (max p q) idx) := by
  set n := 2 * H₀.distinctVertices.length
  set E₂ := (mmoOrdEdges H₀).length
  have hrb := mmoVBbar_range hp_lt hq_lt
  have hcore2 : m + 2 * m * m ≤ mmoCoreEnd m := by
    have : mmoCoreEnd m = m + 2 * m * m + m * m := by rw [mmoCoreEnd_def]; ring
    linarith [Nat.zero_le (m * m)]
  rcases (main_adj_iff_mem hm hE _ _).mp hadj with ⟨w, hw⟩ | ⟨w, hw⟩
  · have heb := eBase_mem_iff_weighted.mpr ⟨hw, hu_lt⟩
    unfold mmoEBaseList at heb
    dsimp only at heb
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_range, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at heb
    rcases heb with ((⟨i, hi, v, hv, hp⟩ | ⟨i, hi, j, ⟨hj, _⟩, v, hv, hp⟩) |
        ⟨i, hi, j, ⟨hj, _⟩, idx, _, hp⟩) | ⟨i, hi, j, ⟨hj, hij⟩, idx, hidx, hp⟩
    · exfalso; have ha := (congrArg (·.1.1) hp).symm; dsimp only at ha
      have := mmoVS_lt hi; omega
    · rcases hp with hp | hp
      · exfalso; have ha := congrArg (·.1.1) hp; dsimp only at ha
        have := mmoVB_range hi hj; omega
      · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
        dsimp only at ha hb; simp only [mmoVBbar_def] at ha
        have heq : i * m + j = p * m + q := by omega
        obtain ⟨rfl, rfl⟩ := pairCode_inj hj hq_lt heq
        exact Or.inl ⟨v, hv, hb⟩
    · exfalso; have ha := (congrArg (·.1.1) hp).symm; dsimp only at ha
      have := mmoVT_range hi hj; omega
    · rcases hp with hp | hp | hp | hp
      · exfalso; have ha := congrArg (·.1.1) hp; dsimp only at ha
        have := mmoVB_range hi hj; omega
      · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
        dsimp only at ha hb; simp only [mmoVBbar_def] at ha
        have heq : i * m + j = p * m + q := by omega
        obtain ⟨rfl, rfl⟩ := pairCode_inj hj hq_lt heq
        rw [min_eq_left hij.le, max_eq_right hij.le]
        exact Or.inr ⟨idx, hidx, hb⟩
      · exfalso; have ha := congrArg (·.1.1) hp; dsimp only at ha
        have := mmoVB_range hj hi; omega
      · have ha := congrArg (·.1.1) hp; have hb := congrArg (·.1.2) hp
        dsimp only at ha hb; simp only [mmoVBbar_def] at ha
        have heq : j * m + i = p * m + q := by omega
        obtain ⟨rfl, rfl⟩ := pairCode_inj hi hq_lt heq
        rw [min_eq_right hij.le, max_eq_left hij.le]
        exact Or.inr ⟨idx, hidx, hb⟩
  · exfalso
    have hlt_b : mmoVBbar m p q < mmoNBase m n E₂ := by
      have : mmoNBase m n E₂ = mmoCoreEnd m + m * n + m * m * E₂ := rfl
      linarith [Nat.zero_le (m * n), Nat.zero_le (m * m * E₂)]
    have heb := eBase_mem_iff_weighted.mpr ⟨hw, hlt_b⟩
    have hr := (eBase_left_lt_right_ge heb).2.1
    dsimp only at hr
    linarith

end MainCorrectness

/-- Equation lemma for `outBaseNat`. -/
theorem outBaseNat_def (H₀ : Cslib.Complexity.Graph) (m : ℕ)
    (dir : {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices} →
      {v // v ∈ (cliqueToMMOMain H₀ m).graph.vertices} → Bool) (z : ℕ) :
    outBaseNat H₀ m dir z =
      let _instAdj := Classical.decRel (cliqueToMMOMain H₀ m).toSimpleGraph.Adj
      let N_base := mmoNBase m (2 * H₀.distinctVertices.length) (mmoOrdEdges H₀).length
      if hz : z ∈ (cliqueToMMOMain H₀ m).graph.vertices then
        ∑ v ∈ Finset.univ.filter (fun v => v.val < N_base ∧
            (cliqueToMMOMain H₀ m).toSimpleGraph.Adj ⟨z, hz⟩ v ∧ dir ⟨z, hz⟩ v = true),
          (cliqueToMMOMain H₀ m).edgeWeight z v.val
      else 0 := rfl

/-- Equation lemma for `mmoETailList`. -/
theorem mmoETailList_def (H₀ : Cslib.Complexity.Graph) (m : ℕ) :
    mmoETailList H₀ m =
      let N₀ := H₀.distinctVertices.length
      let n := 2 * N₀
      let E₂ := (mmoOrdEdges H₀).length
      let N_base := mmoNBase m n E₂
      let r := (mmoParams H₀ m).2.2.2
      (mmoBaseWithCap H₀ m).flatMap fun zc =>
        let z := zc.1
        let cz := zc.2
        [((z, mmoVY N_base z), r - cz),
         ((mmoVY N_base z, mmoVU1 N_base z), r),
         ((mmoVU1 N_base z, mmoVU2 N_base z), r),
         ((mmoVU1 N_base z, mmoVU3 N_base z), r),
         ((mmoVU2 N_base z, mmoVU3 N_base z), r)] := rfl

end Papers.arxiv_2111_06267
