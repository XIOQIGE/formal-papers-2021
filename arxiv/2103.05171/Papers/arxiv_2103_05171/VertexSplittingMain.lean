module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yan Cao, Guantao Chen, and Songling Shan,
"An improvement to the vertex-splitting conjecture", arXiv:2103.05171 (v1),
https://arxiv.org/abs/2103.05171. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2103_05171.Defs

import Papers.arxiv_2103_05171.FullDeficiency
import Papers.arxiv_2103_05171.ShortKiteAdjacency

/-!
# Uniqueness of $(\Delta - 1)$-Vertices and the Three-Quarters Vertex-Splitting Theorem

Main results for Yan Cao, Guantao Chen, and Songling Shan, *An improvement to the vertex-splitting
conjecture* (`arXiv:2103.05171v1`):

1. In an $n$-vertex Class 2 simple graph $G$ possessing a full-deficiency pair $(a, b)$ whose edge
   $ab$ is index-critical, if $\Delta(G) \ge \frac{3(n - 1)}{4}$, then at most one vertex outside
   $\{a, b\}$ has degree $\Delta(G) - 1$.
2. Every simple graph obtained from an $(n - 1)$-vertex $\Delta$-regular Class 1 simple graph with
   $\Delta \ge \frac{3(n - 1)}{4}$ by vertex splitting is $\Delta$-critical, confirming the
   Hilton--Zhao vertex-splitting conjecture whenever $\Delta \ge \frac{3}{4} n$.

## Main declarations

- **At most one $(\Delta - 1)$-vertex outside a critical full-deficiency pair**:
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.subsingleton_degree_eq_maxDegree_sub_one_of_nat`,
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.ncard_degree_eq_maxDegree_sub_one_le_one_of_nat`,
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.subsingleton_degree_eq_maxDegree_sub_one`,
  `Papers.arxiv_2103_05171.IsFullDeficiencyPair.ncard_degree_eq_maxDegree_sub_one_le_one`.
- **Main vertex-splitting criticality theorem and Hilton--Zhao $0.75n$ confirmation**:
  `Papers.arxiv_2103_05171.isDeltaCritical_of_isVertexSplit_of_nat`,
  `Papers.arxiv_2103_05171.isDeltaCritical_of_isVertexSplit`,
  `Papers.arxiv_2103_05171.hiltonZhao_three_quarters`.
- **Non-degenerate intended-domain witnesses**:
  `Papers.arxiv_2103_05171.isDeltaCritical_vertexSplitGraph_top_fin_four`,
  `Papers.arxiv_2103_05171.isDeltaCritical_vertexSplitGraph_top_fin_six`,
  `Papers.arxiv_2103_05171.witness_vertex_splitting_cocktailPartyFour`,
  `Papers.arxiv_2103_05171.witness_cor_no2D_1_cocktailPartyFour`.

## Source correspondence

Corresponds to `SplitVertex_030821.tex` (`arXiv:2103.05171v1`):
- Section 3 (``, lines 556--579): uniqueness of a $(\Delta - 1)$-vertex outside
  a critical full-deficiency pair when $\Delta \ge \frac{3(n - 1)}{4}$
  (`IsFullDeficiencyPair.subsingleton_degree_eq_maxDegree_sub_one_of_nat`,
  `IsFullDeficiencyPair.ncard_degree_eq_maxDegree_sub_one_le_one_of_nat`,
  `IsFullDeficiencyPair.subsingleton_degree_eq_maxDegree_sub_one`,
  `IsFullDeficiencyPair.ncard_degree_eq_maxDegree_sub_one_le_one`).
- Section 1 (``, lines 274--278) and Section 3 (lines 581--595):
  $\Delta$-criticality of graphs obtained by vertex splitting from an $(n - 1)$-vertex
  $\Delta$-regular Class 1 graph with $\Delta \ge \frac{3(n - 1)}{4}$, confirming the Hilton--Zhao
  conjecture for $\Delta \ge 0.75n$ (`isDeltaCritical_of_isVertexSplit_of_nat`,
  `isDeltaCritical_of_isVertexSplit`, `hiltonZhao_three_quarters`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_05171

/-! ### Private counting and degree helpers -/

section PrivateHelpers

private lemma ncard_neighborSet_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : (G.neighborSet v).ncard = G.degree v := by
  rw [← G.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]; rfl

private lemma ncard_of_list_nodup {V : Type*} {S : Set V} {l : List V} (hl : l.Nodup)
    (heq : ∀ z, z ∈ S ↔ z ∈ l) : S.ncard = l.length := by
  classical
  have hcoe : (l.toFinset : Set V) = S := by ext z; simp [heq]
  rw [← hcoe, Set.ncard_coe_finset, List.toFinset_card_of_nodup hl]

private lemma degree_add_ncard_add_ncard_sdiff_le_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S T : Set V} (v : V)
    (hTS : T ⊆ S) (hdisj : Disjoint (G.neighborSet v) T) :
    G.degree v + T.ncard + (Sᶜ \ G.neighborSet v).ncard ≤ Fintype.card V := by
  have hd1 : Disjoint (G.neighborSet v ∪ T) (Sᶜ \ G.neighborSet v) :=
    Set.disjoint_left.mpr fun z hz1 hz2 ↦
      hz1.elim (fun hzv ↦ hz2.2 hzv) (fun hzT ↦ hz2.1 (hTS hzT))
  have hcard : ((G.neighborSet v ∪ T) ∪ (Sᶜ \ G.neighborSet v)).ncard =
      G.degree v + T.ncard + (Sᶜ \ G.neighborSet v).ncard := by
    rw [Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      ncard_neighborSet_eq_degree]
  have hle : ((G.neighborSet v ∪ T) ∪ (Sᶜ \ G.neighborSet v)).ncard ≤ Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using
      Set.ncard_le_ncard
        (Set.subset_univ ((G.neighborSet v ∪ T) ∪ (Sᶜ \ G.neighborSet v))) Set.finite_univ
  omega

private lemma adj_deleteEdges_of_ne_pair {V : Type*} {G : SimpleGraph V} {a b p q : V}
    (hpq : G.Adj p q) (hpa : p ≠ a) (hpb : p ≠ b) :
    (G.deleteEdges {s(a, b)}).Adj p q :=
  SimpleGraph.deleteEdges_adj.mpr ⟨hpq, fun heq ↦
    (Sym2.mem_iff.mp ((Set.mem_singleton_iff.mp heq) ▸ Sym2.mem_mk_left p q)).elim hpa hpb⟩

private lemma not_exists_pair_degree_eq_maxDegree_sub_one_of_right
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b x y : V} (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    (hcrit : G.IsIndexCriticalEdge s(a, b))
    (hbound : 3 * (Fintype.card V - 1) ≤ 4 * G.maxDegree)
    (hb : G.degree b = G.maxDegree)
    (hx : x ∈ (Set.univ \ {a, b} : Set V)) (hy : y ∈ (Set.univ \ {a, b} : Set V))
    (hxy : x ≠ y) (hdx : G.degree x = G.maxDegree - 1) (hdy : G.degree y = G.maxDegree - 1) :
    False := by
  have hΔ2 : 2 ≤ G.maxDegree := hc2.two_le_maxDegree
  have hxa : x ≠ a := fun h ↦ hx.2 (by simp [h])
  have hxb : x ≠ b := fun h ↦ hx.2 (by simp [h])
  have hya : y ≠ a := fun h ↦ hy.2 (by simp [h])
  have hyb : y ≠ b := fun h ↦ hy.2 (by simp [h])
  have hx_not_ab : x ∉ G.neighborSet a ∪ G.neighborSet b := fun hmem ↦ by
    have := hfull.degree_eq_maxDegree_of_mem_neighborSet_union hc2 hcrit x ⟨hmem, hx.2⟩
    omega
  have hy_not_ab : y ∉ G.neighborSet a ∪ G.neighborSet b := fun hmem ↦ by
    have := hfull.degree_eq_maxDegree_of_mem_neighborSet_union hc2 hcrit y ⟨hmem, hy.2⟩
    omega
  have hnadj_ax : ¬ G.Adj a x := fun h ↦ hx_not_ab (Or.inl h)
  have hnadj_bx : ¬ G.Adj b x := fun h ↦ hx_not_ab (Or.inr h)
  have hnadj_ay : ¬ G.Adj a y := fun h ↦ hy_not_ab (Or.inl h)
  have hnadj_by : ¬ G.Adj b y := fun h ↦ hy_not_ab (Or.inr h)
  obtain ⟨hda, c, hac, hcb, _, hfull_ac, hcrit_ac⟩ :=
    hfull.exists_other_neighbor_of_degree_eq_maxDegree hc2 hcrit hb
  have hdc : G.degree c = G.maxDegree := by
    have := hfull_ac.degree_add_degree; omega
  have hab : a ≠ b := hfull.ne
  have hac_ne : a ≠ c := hfull_ac.ne
  have hcx : c ≠ x := fun h ↦ by subst h; omega
  have hcy : c ≠ y := fun h ↦ by subst h; omega
  have hnadj_cx : ¬ G.Adj c x := fun h ↦ by
    have hx_not_ac : x ∉ ({a, c} : Set V) := by simp [hxa, hcx.symm]
    have := hfull_ac.degree_eq_maxDegree_of_mem_neighborSet_union hc2 hcrit_ac x
      ⟨Or.inr h, hx_not_ac⟩
    omega
  have hnadj_cy : ¬ G.Adj c y := fun h ↦ by
    have hy_not_ac : y ∉ ({a, c} : Set V) := by simp [hya, hcy.symm]
    have := hfull_ac.degree_eq_maxDegree_of_mem_neighborSet_union hc2 hcrit_ac y
      ⟨Or.inr h, hy_not_ac⟩
    omega
  let S₅ : Set V := {a, b, c, x, y}
  have hnodup5 : [a, b, c, x, y].Nodup := by
    simp [hab, hac_ne, hxa.symm, hya.symm, hcb.symm, hxb.symm, hyb.symm, hcx, hcy, hxy]
  have hS5_ncard : S₅.ncard = 5 :=
    ncard_of_list_nodup hnodup5 fun z ↦ by simp [S₅]
  have hU_compl : S₅.ncard + S₅ᶜ.ncard = Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl S₅
  have hTb : G.degree b + ({b, x, y} : Set V).ncard + (S₅ᶜ \ G.neighborSet b).ncard ≤
      Fintype.card V := by
    refine degree_add_ncard_add_ncard_sdiff_le_card G b (fun z hz ↦ ?_)
      (Set.disjoint_left.mpr fun z hzb hz ↦ ?_)
    · rcases hz with h | h | h <;> subst z <;> simp [S₅]
    · rcases hz with h | h | h <;> subst z
      exacts [G.loopless.irrefl b hzb, hnadj_bx hzb, hnadj_by hzb]
  have hTc : G.degree c + ({c, x, y} : Set V).ncard + (S₅ᶜ \ G.neighborSet c).ncard ≤
      Fintype.card V := by
    refine degree_add_ncard_add_ncard_sdiff_le_card G c (fun z hz ↦ ?_)
      (Set.disjoint_left.mpr fun z hzc hz ↦ ?_)
    · rcases hz with h | h | h <;> subst z <;> simp [S₅]
    · rcases hz with h | h | h <;> subst z
      exacts [G.loopless.irrefl c hzc, hnadj_cx hzc, hnadj_cy hzc]
  have hTx : G.degree x + ({a, b, c, x} : Set V).ncard + (S₅ᶜ \ G.neighborSet x).ncard ≤
      Fintype.card V := by
    refine degree_add_ncard_add_ncard_sdiff_le_card G x (fun z hz ↦ ?_)
      (Set.disjoint_left.mpr fun z hzx hz ↦ ?_)
    · rcases hz with h | h | h | h <;> subst z <;> simp [S₅]
    · rcases hz with h | h | h | h <;> subst z
      exacts [hnadj_ax hzx.symm, hnadj_bx hzx.symm, hnadj_cx hzx.symm, G.loopless.irrefl x hzx]
  have hTy : G.degree y + ({a, b, c, y} : Set V).ncard + (S₅ᶜ \ G.neighborSet y).ncard ≤
      Fintype.card V := by
    refine degree_add_ncard_add_ncard_sdiff_le_card G y (fun z hz ↦ ?_)
      (Set.disjoint_left.mpr fun z hzy hz ↦ ?_)
    · rcases hz with h | h | h | h <;> subst z <;> simp [S₅]
    · rcases hz with h | h | h | h <;> subst z
      exacts [hnadj_ay hzy.symm, hnadj_by hzy.symm, hnadj_cy hzy.symm, G.loopless.irrefl y hzy]
  have hcard_bxy : ({b, x, y} : Set V).ncard = 3 :=
    ncard_of_list_nodup (by simp [hxb.symm, hyb.symm, hxy] : [b, x, y].Nodup) fun z ↦ by simp
  have hcard_cxy : ({c, x, y} : Set V).ncard = 3 :=
    ncard_of_list_nodup (by simp [hcx, hcy, hxy] : [c, x, y].Nodup) fun z ↦ by simp
  have hcard_abcx : ({a, b, c, x} : Set V).ncard = 4 :=
    ncard_of_list_nodup (by simp [hab, hac_ne, hxa.symm, hcb.symm, hxb.symm, hcx] :
      [a, b, c, x].Nodup) fun z ↦ by simp
  have hcard_abcy : ({a, b, c, y} : Set V).ncard = 4 :=
    ncard_of_list_nodup (by simp [hab, hac_ne, hya.symm, hcb.symm, hyb.symm, hcy] :
      [a, b, c, y].Nodup) fun z ↦ by simp
  let W : Set V :=
    ((S₅ᶜ \ G.neighborSet b) ∪ (S₅ᶜ \ G.neighborSet c)) ∪
      ((S₅ᶜ \ G.neighborSet x) ∪ (S₅ᶜ \ G.neighborSet y))
  have hW_le : W.ncard ≤
      (S₅ᶜ \ G.neighborSet b).ncard + (S₅ᶜ \ G.neighborSet c).ncard +
        ((S₅ᶜ \ G.neighborSet x).ncard + (S₅ᶜ \ G.neighborSet y).ncard) :=
    (Set.ncard_union_le _ _).trans
      (Nat.add_le_add (Set.ncard_union_le _ _) (Set.ncard_union_le _ _))
  have hW_lt : W.ncard < S₅ᶜ.ncard := by omega
  have hnot_sub : ¬ S₅ᶜ ⊆ W := fun hsub ↦
    (not_le_of_gt hW_lt) (Set.ncard_le_ncard hsub (Set.toFinite _))
  obtain ⟨u, huS, huW⟩ := Set.not_subset.mp hnot_sub
  have hua : u ≠ a := fun h ↦ huS (by simp [S₅, h])
  have hub : u ≠ b := fun h ↦ huS (by simp [S₅, h])
  have huc : u ≠ c := fun h ↦ huS (by simp [S₅, h])
  have hux_ne : u ≠ x := fun h ↦ huS (by simp [S₅, h])
  have huy_ne : u ≠ y := fun h ↦ huS (by simp [S₅, h])
  have hbu : G.Adj b u := by
    by_contra h; exact huW (Or.inl (Or.inl ⟨huS, h⟩))
  have hcu : G.Adj c u := by
    by_contra h; exact huW (Or.inl (Or.inr ⟨huS, h⟩))
  have hux : G.Adj u x := by
    by_contra h; exact huW (Or.inr (Or.inl ⟨huS, fun hxu ↦ h hxu.symm⟩))
  have huy : G.Adj u y := by
    by_contra h; exact huW (Or.inr (Or.inr ⟨huS, fun hyu ↦ h hyu.symm⟩))
  have hH : IsShortKiteIn G a b c u x y := by
    rw [isShortKiteIn_iff]
    refine ⟨?_, hfull.adj, hbu, hcu.symm, hac.symm, hux, huy⟩
    simp [hab, hac_ne, hua.symm, hxa.symm, hya.symm, hcb.symm, hub.symm, hxb.symm, hyb.symm,
      huc.symm, hcx, hcy, hux_ne, huy_ne, hxy]
  obtain ⟨φ, hφ⟩ := SimpleGraph.colorable_lineGraph_iff_exists_isProperEdgeColoring.mp
    (hc2.isIndexCriticalEdge_iff_colorable.mp hcrit).2
  have hbu_del : (G.deleteEdges {s(a, b)}).Adj b u :=
    SimpleGraph.adj_deleteEdges_singleton_of_ne hbu hua.symm
  have hux_del : (G.deleteEdges {s(a, b)}).Adj u x := adj_deleteEdges_of_ne_pair hux hua hub
  have hac_del : (G.deleteEdges {s(a, b)}).Adj a c :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hac, fun heq ↦
      (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq)).elim
        (fun h ↦ hcb h.2) (fun h ↦ hab h.1)⟩
  have hcu_del : (G.deleteEdges {s(a, b)}).Adj c u :=
    adj_deleteEdges_of_ne_pair hcu hac_ne.symm hcb
  have huy_del : (G.deleteEdges {s(a, b)}).Adj u y := adj_deleteEdges_of_ne_pair huy hua hub
  have huniv := hfull.missingColorSet_union_eq_univ hc2 hφ
  have huniv_ba : φ.missingColorSet b ∪ φ.missingColorSet a = Set.univ := by
    rw [Set.union_comm, huniv]
  have hK : φ.IsKiersteadPath G s(a, b) [a, b, u, x] :=
    SimpleGraph.EdgeLabeling.isKiersteadPath_quad_iff.mpr
      ⟨rfl, by simp [hab, hua.symm, hxa.symm, hub.symm, hxb.symm, hux_ne],
       hfull.adj, hbu, hux,
       ⟨hbu_del, by
         rw [← hfull.incidentColorSet_right_eq hc2 hφ]
         exact φ.mem_incidentColorSet_of_adj hbu_del⟩,
       ⟨hux_del, by rw [huniv]; exact Set.mem_univ _⟩⟩
  have hKstar : φ.IsKiersteadPath G s(a, b) [b, a, c, u, y] :=
    SimpleGraph.EdgeLabeling.isKiersteadPath_quint_iff.mpr
      ⟨Sym2.eq_swap,
       by simp [hab.symm, hcb.symm, hub.symm, hyb.symm, hac_ne, hua.symm, hya.symm,
         huc.symm, hcy, huy_ne],
       hfull.adj.symm, hac, hcu, huy,
       ⟨hac_del, by
         rw [← hfull.incidentColorSet_left_eq hc2 hφ]
         exact φ.mem_incidentColorSet_of_adj hac_del⟩,
       ⟨hcu_del, by rw [huniv_ba]; exact Set.mem_univ _⟩,
       ⟨huy_del, Or.inl (by rw [huniv_ba]; exact Set.mem_univ _)⟩⟩
  have hsub : φ.missingColorSet x ∪ φ.missingColorSet y ⊆
      φ.missingColorSet a ∪ φ.missingColorSet b := by
    rw [huniv]; exact Set.subset_univ _
  have hmax_xy := max_degree_eq_of_shortKite_kierstead hc2 hH hφ hK hKstar hsub
  omega

end PrivateHelpers

/-! ### Uniqueness of $(\Delta - 1)$-vertices outside a critical full-deficiency pair -/

section AtMostOneSubMaxVertex

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In a finite Class 2 simple graph `G` with a full-deficiency pair `(a, b)` such that `s(a, b)`
is index-critical and `3 * (Fintype.card V - 1) ≤ 4 * G.maxDegree`, the set of vertices outside
`{a, b}` of degree `G.maxDegree - 1` is a subsingleton. -/
theorem IsFullDeficiencyPair.subsingleton_degree_eq_maxDegree_sub_one_of_nat
    {a b : V} (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    (hcrit : G.IsIndexCriticalEdge s(a, b))
    (hbound : 3 * (Fintype.card V - 1) ≤ 4 * G.maxDegree) :
    {x ∈ (Set.univ \ {a, b} : Set V) | G.degree x = G.maxDegree - 1}.Subsingleton := by
  intro x hx y hy
  by_contra hxy
  obtain ⟨hx_ab, hdx⟩ := hx
  obtain ⟨hy_ab, hdy⟩ := hy
  have hΔ2 : 2 ≤ G.maxDegree := hc2.two_le_maxDegree
  have hcard3 : 3 ≤ Fintype.card V := hc2.three_le_card
  have hab_max : G.degree a = G.maxDegree ∨ G.degree b = G.maxDegree := by
    by_contra hnot
    push Not at hnot
    have ha_lt : G.degree a < G.maxDegree := lt_of_le_of_ne (G.degree_le_maxDegree a) hnot.1
    have hb_lt : G.degree b < G.maxDegree := lt_of_le_of_ne (G.degree_le_maxDegree b) hnot.2
    have hsub_b : insert b (G.neighborSet b) ⊆ G.neighborSet b ∪ G.neighborSet a := by
      rintro z (rfl | hz)
      exacts [Or.inr hfull.adj, Or.inl hz]
    have hsub_a : insert a (G.neighborSet a) ⊆ G.neighborSet b ∪ G.neighborSet a := by
      rintro z (rfl | hz)
      exacts [Or.inl hfull.adj.symm, Or.inr hz]
    have hle_b : G.degree b + 1 ≤ (G.neighborSet b ∪ G.neighborSet a).ncard := by
      have hins : (insert b (G.neighborSet b)).ncard = G.degree b + 1 := by
        rw [Set.ncard_insert_of_notMem (fun h ↦ G.loopless.irrefl b h) (Set.toFinite _),
          ncard_neighborSet_eq_degree]
      exact hins ▸ Set.ncard_le_ncard hsub_b (Set.toFinite _)
    have hle_a : G.degree a + 1 ≤ (G.neighborSet b ∪ G.neighborSet a).ncard := by
      have hins : (insert a (G.neighborSet a)).ncard = G.degree a + 1 := by
        rw [Set.ncard_insert_of_notMem (fun h ↦ G.loopless.irrefl a h) (Set.toFinite _),
          ncard_neighborSet_eq_degree]
      exact hins ▸ Set.ncard_le_ncard hsub_a (Set.toFinite _)
    have hsum := hfull.degree_add_degree
    have hdeg_x : Fintype.card V - (G.neighborSet b ∪ G.neighborSet a).ncard ≤ G.degree x := by
      omega
    have hx_max :=
      hfull.degree_eq_maxDegree_of_card_sub_le_degree hc2 hcrit hx_ab hdeg_x ha_lt hb_lt
    omega
  rcases hab_max with ha | hb
  · have hpair : ({b, a} : Set V) = {a, b} := Set.pair_comm b a
    exact not_exists_pair_degree_eq_maxDegree_sub_one_of_right hfull.symm hc2
      (Sym2.eq_swap ▸ hcrit) hbound ha (hpair ▸ hx_ab) (hpair ▸ hy_ab) hxy hdx hdy
  · exact not_exists_pair_degree_eq_maxDegree_sub_one_of_right hfull hc2 hcrit hbound hb
      hx_ab hy_ab hxy hdx hdy

/-- In a finite Class 2 simple graph `G` with a full-deficiency pair `(a, b)` such that `s(a, b)`
is index-critical and `3 * (Fintype.card V - 1) ≤ 4 * G.maxDegree`, at most one vertex outside
`{a, b}` has degree `G.maxDegree - 1`. -/
theorem IsFullDeficiencyPair.ncard_degree_eq_maxDegree_sub_one_le_one_of_nat
    {a b : V} (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    (hcrit : G.IsIndexCriticalEdge s(a, b))
    (hbound : 3 * (Fintype.card V - 1) ≤ 4 * G.maxDegree) :
    {x ∈ (Set.univ \ {a, b} : Set V) | G.degree x = G.maxDegree - 1}.ncard ≤ 1 :=
  (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun hx hy ↦
    (hfull.subsingleton_degree_eq_maxDegree_sub_one_of_nat hc2 hcrit hbound) hx hy

/-- In a finite Class 2 simple graph `G` with a full-deficiency pair `(a, b)` such that `s(a, b)`
is index-critical and `(3 * ((Fintype.card V : ℝ) - 1)) / 4 ≤ (G.maxDegree : ℝ)`, the set of
vertices outside `{a, b}` of degree `G.maxDegree - 1` is a subsingleton. -/
theorem IsFullDeficiencyPair.subsingleton_degree_eq_maxDegree_sub_one
    {a b : V} (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    (hcrit : G.IsIndexCriticalEdge s(a, b))
    (hbound : (3 * ((Fintype.card V : ℝ) - 1)) / 4 ≤ (G.maxDegree : ℝ)) :
    {x ∈ (Set.univ \ {a, b} : Set V) | G.degree x = G.maxDegree - 1}.Subsingleton := by
  have h1 : 1 ≤ Fintype.card V := by have := hc2.three_le_card; omega
  have hcast : ((3 * (Fintype.card V - 1) : ℕ) : ℝ) ≤ ((4 * G.maxDegree : ℕ) : ℝ) := by
    push_cast [h1]
    linarith
  exact hfull.subsingleton_degree_eq_maxDegree_sub_one_of_nat hc2 hcrit (Nat.cast_le.mp hcast)

/-- In a finite Class 2 simple graph `G` with a full-deficiency pair `(a, b)` such that `s(a, b)`
is index-critical and `(3 * ((Fintype.card V : ℝ) - 1)) / 4 ≤ (G.maxDegree : ℝ)`, at most one
vertex outside `{a, b}` has degree `G.maxDegree - 1`. -/
theorem IsFullDeficiencyPair.ncard_degree_eq_maxDegree_sub_one_le_one
    {a b : V} (hfull : IsFullDeficiencyPair G a b) (hc2 : G.IsClassTwo)
    (hcrit : G.IsIndexCriticalEdge s(a, b))
    (hbound : (3 * ((Fintype.card V : ℝ) - 1)) / 4 ≤ (G.maxDegree : ℝ)) :
    {x ∈ (Set.univ \ {a, b} : Set V) | G.degree x = G.maxDegree - 1}.ncard ≤ 1 :=
  (Set.ncard_le_one_iff (Set.toFinite _)).mpr fun hx hy ↦
    (hfull.subsingleton_degree_eq_maxDegree_sub_one hc2 hcrit hbound) hx hy

end AtMostOneSubMaxVertex

/-! ### Three-quarters vertex-splitting criticality theorem -/

section MainTheorem

/-- **Vertex-splitting criticality theorem (`ℕ` form).** If `G₀` is a finite `Δ`-regular Class 1
simple graph satisfying `3 * Fintype.card V₀ ≤ 4 * Δ` and `G` is obtained from `G₀` by vertex
splitting, then `G` is `Δ`-critical. -/
theorem isDeltaCritical_of_isVertexSplit_of_nat
    {V₀ V : Type*} [Fintype V₀] [Fintype V]
    {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hbound : 3 * Fintype.card V₀ ≤ 4 * Δ)
    (hreg : G₀.IsRegularOfDegree Δ) (hc1 : G₀.IsClassOne)
    (hsplit : G₀.IsVertexSplit G) :
    G.IsDeltaCritical := by
  classical
  have hne₀ : Nonempty V₀ := by
    obtain ⟨v₀, _, _, _, _⟩ := SimpleGraph.isVertexSplit_iff.mp hsplit
    exact ⟨v₀⟩
  have hΔ2 : 2 ≤ Δ := hsplit.two_le_of_isRegularOfDegree hreg
  have hconn₀ : G₀.Connected :=
    SimpleGraph.connected_of_isRegularOfDegree_of_two_mul_ge hreg (by omega)
  have hconn : G.Connected := hsplit.connected hconn₀
  have hc2 : G.IsClassTwo := hsplit.isClassTwo_of_isRegularOfDegree_of_isClassOne hreg hc1
  have hmax : G.maxDegree = Δ := hsplit.maxDegree_eq_of_isRegularOfDegree hreg
  have hcard : Fintype.card V = Fintype.card V₀ + 1 := hsplit.card_eq
  refine (hconn.isDeltaCritical_iff_forall_isIndexCriticalEdge hc2).mpr fun e he ↦ ?_
  induction e using Sym2.ind with | _ x y =>
  have hxy : G.Adj x y := G.mem_edgeSet.mp he
  have hx_ne_y : x ≠ y := G.ne_of_adj hxy
  by_contra hnot_crit
  let Gstar : SimpleGraph V := G.deleteEdges {s(x, y)}
  have hnot_col : ¬ Gstar.lineGraph.Colorable Δ := fun hcol ↦
    hnot_crit (hc2.isIndexCriticalEdge_iff_colorable.mpr ⟨he, hmax ▸ hcol⟩)
  have hdeg_le : ∀ v : V, Gstar.degree v ≤ G.degree v := fun v ↦ by
    rw [← ncard_neighborSet_eq_degree, ← ncard_neighborSet_eq_degree]
    exact Set.ncard_le_ncard
      (SimpleGraph.neighborSet_mono (G.deleteEdges_le {s(x, y)}) v) (Set.toFinite _)
  have hmax_le : Gstar.maxDegree ≤ Δ :=
    Gstar.maxDegree_le_of_forall_degree_le Δ fun v ↦
      (hdeg_le v).trans ((G.degree_le_maxDegree v).trans_eq hmax)
  have hcol_succ : Gstar.lineGraph.Colorable (Gstar.maxDegree + 1) := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable, ← SimpleGraph.chromaticIndex_def]
    simpa using Gstar.chromaticIndex_le_maxDegree_add_one
  have hmax_star : Gstar.maxDegree = Δ := by
    by_contra hne_max
    exact hnot_col (hcol_succ.mono (by omega))
  have hc2_star : Gstar.IsClassTwo :=
    SimpleGraph.isClassTwo_iff_not_colorable_lineGraph.mpr (hmax_star ▸ hnot_col)
  obtain ⟨a, b, hab, hab_sum, hdeg_other, hcrit_ab⟩ :=
    hsplit.exists_isIndexCriticalEdge_of_isRegularOfDegree_of_isClassOne hreg hc1
  have hne_edge : s(x, y) ≠ s(a, b) := fun h ↦ hnot_crit (h ▸ hcrit_ab)
  have hab_star : Gstar.Adj a b :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hab, fun h ↦ hne_edge (Set.mem_singleton_iff.mp h).symm⟩
  have hcrit_ab_star : Gstar.IsIndexCriticalEdge s(a, b) := by
    refine hc2_star.isIndexCriticalEdge_iff_colorable.mpr ⟨Gstar.mem_edgeSet.mpr hab_star, ?_⟩
    have hcol_ab : (G.deleteEdges {s(a, b)}).lineGraph.Colorable Δ :=
      hmax ▸ (hc2.isIndexCriticalEdge_iff_colorable.mp hcrit_ab).2
    have hle_sub : Gstar.deleteEdges {s(a, b)} ≤ G.deleteEdges {s(a, b)} := fun u v huv ↦ by
      obtain ⟨huv_star, hne_uv⟩ := SimpleGraph.deleteEdges_adj.mp huv
      exact SimpleGraph.deleteEdges_adj.mpr ⟨(SimpleGraph.deleteEdges_adj.mp huv_star).1, hne_uv⟩
    rw [hmax_star, ← SimpleGraph.chromaticNumber_le_iff_colorable, ← SimpleGraph.chromaticIndex_def]
    exact (SimpleGraph.chromaticIndex_le_of_le hle_sub).trans
      (SimpleGraph.chromaticNumber_le_iff_colorable.mpr hcol_ab)
  have hval_star := hc2_star.maxDegree_add_two_le_degree_add_degree hcrit_ab_star
  have hda_le : Gstar.degree a ≤ G.degree a := hdeg_le a
  have hdb_le : Gstar.degree b ≤ G.degree b := hdeg_le b
  have hda_eq : Gstar.degree a = G.degree a := by omega
  have hdb_eq : Gstar.degree b = G.degree b := by omega
  have hfull_star : IsFullDeficiencyPair Gstar a b :=
    isFullDeficiencyPair_iff.mpr ⟨hab_star, by omega⟩
  have hdx_pos : 1 ≤ G.degree x :=
    Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset x y).mpr hxy⟩
  have hdy_pos : 1 ≤ G.degree y :=
    Finset.card_pos.mpr ⟨x, (G.mem_neighborFinset y x).mpr hxy.symm⟩
  have hdx_star : Gstar.degree x = G.degree x - 1 :=
    SimpleGraph.degree_deleteEdges_singleton_left hxy
  have hdy_star : Gstar.degree y = G.degree y - 1 :=
    SimpleGraph.degree_deleteEdges_singleton_right hxy
  have hxa : x ≠ a := fun h ↦ by subst h; omega
  have hxb : x ≠ b := fun h ↦ by subst h; omega
  have hya : y ≠ a := fun h ↦ by subst h; omega
  have hyb : y ≠ b := fun h ↦ by subst h; omega
  have hdx_G : G.degree x = Δ := hdeg_other x hxa hxb
  have hdy_G : G.degree y = Δ := hdeg_other y hya hyb
  have hsub_star := hfull_star.subsingleton_degree_eq_maxDegree_sub_one_of_nat hc2_star
    hcrit_ab_star (by omega)
  exact hx_ne_y (hsub_star
    ⟨⟨trivial, by simp [hxa, hxb]⟩, by omega⟩
    ⟨⟨trivial, by simp [hya, hyb]⟩, by omega⟩)

/-- **Vertex-splitting criticality theorem.** Let `n` and `Δ` be natural numbers satisfying
`(3 * ((n : ℝ) - 1)) / 4 ≤ (Δ : ℝ)`. If `G` is obtained by vertex splitting from an `(n - 1)`-vertex
`Δ`-regular Class 1 simple graph `G₀`, then `G` is `Δ`-critical. -/
theorem isDeltaCritical_of_isVertexSplit
    {V₀ V : Type*} [Fintype V₀] [Fintype V]
    {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {n Δ : ℕ} (hbound : (3 * ((n : ℝ) - 1)) / 4 ≤ (Δ : ℝ))
    (hcard₀ : Fintype.card V₀ = n - 1)
    (hreg : G₀.IsRegularOfDegree Δ) (hc1 : G₀.IsClassOne)
    (hsplit : G₀.IsVertexSplit G) :
    G.IsDeltaCritical := by
  have hne₀ : Nonempty V₀ := by
    obtain ⟨v₀, _, _, _, _⟩ := SimpleGraph.isVertexSplit_iff.mp hsplit
    exact ⟨v₀⟩
  have hpos₀ : 1 ≤ Fintype.card V₀ := Fintype.card_pos
  have hn1 : 1 ≤ n := by omega
  have hcast : ((3 * Fintype.card V₀ : ℕ) : ℝ) ≤ ((4 * Δ : ℕ) : ℝ) := by
    rw [hcard₀]
    push_cast [hn1]
    linarith
  exact isDeltaCritical_of_isVertexSplit_of_nat (Nat.cast_le.mp hcast) hreg hc1 hsplit

/-- **Confirmation of the Hilton--Zhao vertex-splitting conjecture for `Δ ≥ (3 / 4) * |V|`.**
Every simple graph `G'` obtained by vertex splitting from a finite `Δ`-regular Class 1 simple
graph `G` on `V` satisfying `(3 : ℝ) / 4 * (Fintype.card V : ℝ) ≤ (Δ : ℝ)` is `Δ`-critical. -/
theorem hiltonZhao_three_quarters
    {V W : Type*} [Fintype V] [Fintype W] {Δ : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {G' : SimpleGraph W} [DecidableRel G'.Adj]
    (hreg : G.IsRegularOfDegree Δ) (hc1 : G.IsClassOne)
    (hbound : (3 : ℝ) / 4 * (Fintype.card V : ℝ) ≤ (Δ : ℝ))
    (hsplit : G.IsVertexSplit G') :
    G'.IsDeltaCritical := by
  have hcast : ((3 * Fintype.card V : ℕ) : ℝ) ≤ ((4 * Δ : ℕ) : ℝ) := by
    push_cast
    linarith
  exact isDeltaCritical_of_isVertexSplit_of_nat (Nat.cast_le.mp hcast) hreg hc1 hsplit

end MainTheorem

/-! ### Non-degenerate intended-domain witnesses -/

section Witnesses

/-- Splitting vertex `0` of `K_4` along `{1}` and `{2, 3}` produces a `Δ`-critical `5`-vertex
graph (`n = 5`, `Δ = 3`). -/
theorem isDeltaCritical_vertexSplitGraph_top_fin_four :
    ((⊤ : SimpleGraph (Fin 4)).vertexSplitGraph 0 {1} {2, 3}).IsDeltaCritical :=
  isDeltaCritical_of_isVertexSplit_of_nat (Δ := 3) (by simp)
    SimpleGraph.IsRegularOfDegree.top SimpleGraph.isClassOne_top_fin_four
    SimpleGraph.isVertexSplitAt_top_fin_four.isVertexSplit_vertexSplitGraph

/-- Splitting vertex `0` of `K_6` along `{1}` and `{2, 3, 4, 5}` produces a `Δ`-critical
`7`-vertex graph (`n = 7`, `Δ = 5`). -/
theorem isDeltaCritical_vertexSplitGraph_top_fin_six :
    ((⊤ : SimpleGraph (Fin 6)).vertexSplitGraph 0 {1} {2, 3, 4, 5}).IsDeltaCritical :=
  isDeltaCritical_of_isVertexSplit_of_nat (Δ := 5) (by simp)
    SimpleGraph.IsRegularOfDegree.top isClassOne_top_fin_six
    isVertexSplitAt_top_fin_six.isVertexSplit_vertexSplitGraph

/-- Joint intended-domain non-vacuity witness for `isDeltaCritical_of_isVertexSplit` on the
strictly non-complete `8`-vertex `6`-regular Class 1 cocktail party graph `cocktailPartyFour`
(`n = 9`, `Δ = 6`, achieving equality in `Δ ≥ 3 * (n - 1) / 4`). -/
theorem witness_vertex_splitting_cocktailPartyFour :
    cocktailPartyFour ≠ ⊤ ∧
    cocktailPartyFour.IsRegularOfDegree 6 ∧
    cocktailPartyFour.IsClassOne ∧
    (3 * ((9 : ℝ) - 1)) / 4 ≤ (6 : ℝ) ∧
    Fintype.card (Fin 8) = 9 - 1 ∧
    cocktailPartyFour.IsVertexSplit
      (cocktailPartyFour.vertexSplitGraph 0 {1} {2, 3, 4, 5, 6}) ∧
    (cocktailPartyFour.vertexSplitGraph 0 {1} {2, 3, 4, 5, 6}).IsDeltaCritical := by
  have hsplit := isVertexSplitAt_cocktailPartyFour.isVertexSplit_vertexSplitGraph
  refine ⟨cocktailPartyFour_ne_top, isRegularOfDegree_cocktailPartyFour,
    isClassOne_cocktailPartyFour, by norm_num, by simp, hsplit, ?_⟩
  exact isDeltaCritical_of_isVertexSplit (n := 9) (Δ := 6) (by norm_num) (by simp)
    isRegularOfDegree_cocktailPartyFour isClassOne_cocktailPartyFour hsplit

/-- Joint intended-domain non-vacuity witness for
`IsFullDeficiencyPair.ncard_degree_eq_maxDegree_sub_one_le_one` on the `9`-vertex `Δ`-critical
graph obtained by splitting vertex `0` of `cocktailPartyFour` along `{1}` and
`{2, 3, 4, 5, 6}` at the full-deficiency pair `(none, some 0)`. -/
theorem witness_cor_no2D_1_cocktailPartyFour :
    let Gs := cocktailPartyFour.vertexSplitGraph 0 {1} {2, 3, 4, 5, 6}
    IsFullDeficiencyPair Gs none (some 0) ∧
    Gs.IsClassTwo ∧
    Gs.IsIndexCriticalEdge s(none, some 0) ∧
    (3 * ((Fintype.card (Option (Fin 8)) : ℝ) - 1)) / 4 ≤ (Gs.maxDegree : ℝ) ∧
    {x ∈ (Set.univ \ {none, some 0} : Set (Option (Fin 8))) |
      Gs.degree x = Gs.maxDegree - 1}.ncard ≤ 1 := by
  let Gs := cocktailPartyFour.vertexSplitGraph 0 {1} {2, 3, 4, 5, 6}
  have hsplit := isVertexSplitAt_cocktailPartyFour.isVertexSplit_vertexSplitGraph
  have hcrit_Gs : Gs.IsDeltaCritical := witness_vertex_splitting_cocktailPartyFour.2.2.2.2.2.2
  have hc2 : Gs.IsClassTwo := hcrit_Gs.isClassTwo
  have hmax : Gs.maxDegree = 6 :=
    hsplit.maxDegree_eq_of_isRegularOfDegree isRegularOfDegree_cocktailPartyFour
  have hadj : Gs.Adj none (some 0) :=
    (SimpleGraph.vertexSplitGraph_adj _ _ _ _ _ _).mpr (Or.inl rfl)
  have hcrit_edge : Gs.IsIndexCriticalEdge s(none, some 0) :=
    hcrit_Gs.isIndexCriticalEdge (Gs.mem_edgeSet.mpr hadj)
  have hdeg_sum : Gs.degree none + Gs.degree (some 0) = 8 := by decide
  have hfull : IsFullDeficiencyPair Gs none (some 0) :=
    isFullDeficiencyPair_iff.mpr ⟨hadj, by omega⟩
  have hbound : (3 * ((Fintype.card (Option (Fin 8)) : ℝ) - 1)) / 4 ≤ (Gs.maxDegree : ℝ) := by
    rw [Fintype.card_option, Fintype.card_fin, hmax]
    norm_num
  exact ⟨hfull, hc2, hcrit_edge, hbound,
    hfull.ncard_degree_eq_maxDegree_sub_one_le_one hc2 hcrit_edge hbound⟩

end Witnesses

end Papers.arxiv_2103_05171
