module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebekah Herrman, Stephen G. Z. Smith, "On
   the length of L-Grundy sequences", arXiv:2108.12264, https://arxiv.org/abs/2108.12264.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GrundyDomination.LGrundy

/-!
# Small L-Grundy Numbers and Clique Obstructions

Formalization of the first half of Section 3.1 (``) of
Rebekah Herrman and Stephen G. Z. Smith, *On the length of L-Grundy sequences*
(`arXiv:2108.12264v1`, `main.tex`), covering small-value examples,
the characterization of connected finite graphs with $\gamma_{\mathrm{gr}}^L(G) = 2$, and the
closed-neighborhood and clique-degree obstructions to $\gamma_{\mathrm{gr}}^L(G) = |V(G)|$.

## Main declarations

- **Small-value examples and empty two-vertex graph**:
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_pathGraph_three`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_k4_deleteEdge`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_bot_fin_two`.
- **Characterization of $\gamma_{\mathrm{gr}}^L(G) = 2$**:
  `Papers.arxiv_2108_12264.adj_of_isLGrundySeq_pair_of_lGrundyDominationNumber_eq_two`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_eq_two_iff_eq_top`.
- **Closed-neighborhood and clique degree obstructions**:
  `Papers.arxiv_2108_12264.not_adj_and_neighborSet_eq`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_ne_natCard_of_three_closedNeighborSet_eq`,
  `Papers.arxiv_2108_12264.lGrundyDominationNumber_ne_card_of_isClique_three_deg`.

## Source correspondence

`main.tex` (`arXiv:2108.12264v1`, Section 3.1
``):
- $P_3$ and $K_4 - e$ small-value examples (`lGrundyDominationNumber_pathGraph_three`,
  `lGrundyDominationNumber_k4_deleteEdge`);
- `` (`adj_of_isLGrundySeq_pair_of_lGrundyDominationNumber_eq_two`);
- `` (`lGrundyDominationNumber_eq_two_iff_eq_top`);
- Empty 2-vertex graph remark (`lGrundyDominationNumber_bot_fin_two`);
- Unlabeled proposition on three vertices with identical neighborhoods
  (`not_adj_and_neighborSet_eq`,
  `lGrundyDominationNumber_ne_natCard_of_three_closedNeighborSet_eq`,
  `lGrundyDominationNumber_ne_card_of_isClique_three_deg`).

## Formalization Notes

The unlabeled proposition for three pairwise adjacent vertices states equal open neighborhoods
$N(v_1) = N(v_2) = N(v_3)$; however, adjacent vertices in a loopless simple graph cannot have
equal open neighborhoods (`not_adj_and_neighborSet_eq`). The intended hypothesis is equal closed
neighborhoods (`G.closedNeighborSet`), formalized in
`lGrundyDominationNumber_ne_natCard_of_three_closedNeighborSet_eq` together with the clique-degree
consequence `lGrundyDominationNumber_ne_card_of_isClique_three_deg`.
-/

public section

namespace Papers.arxiv_2108_12264

open SimpleGraph

/-! ### 1. Small-Value Examples and Characterization of $\gamma_{\mathrm{gr}}^L = 2$ -/

section SmallValues

/-- The three-vertex path graph has L-Grundy domination number `3`. -/
theorem lGrundyDominationNumber_pathGraph_three :
    (pathGraph 3).lGrundyDominationNumber = 3 :=
  lGrundyDominationNumber_pathGraph 3

/-- Deleting a single edge from $K_4$ produces a 4-vertex graph with L-Grundy domination number
`3`. -/
theorem lGrundyDominationNumber_k4_deleteEdge :
    ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}).lGrundyDominationNumber = 3 := by
  let G : SimpleGraph (Fin 4) := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}
  have hdeg : ∀ v : Fin 4, 2 ≤ G.degree v := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    fin_cases v
    · refine le_trans (by decide : 2 ≤ ({2, 3} : Finset (Fin 4)).card) (Finset.card_le_card ?_)
      intro w hw
      rw [mem_neighborFinset]
      fin_cases w <;> simp_all [G, deleteEdges_adj]
    · refine le_trans (by decide : 2 ≤ ({2, 3} : Finset (Fin 4)).card) (Finset.card_le_card ?_)
      intro w hw
      rw [mem_neighborFinset]
      fin_cases w <;> simp_all [G, deleteEdges_adj]
    · refine le_trans (by decide : 2 ≤ ({0, 1} : Finset (Fin 4)).card) (Finset.card_le_card ?_)
      intro w hw
      rw [mem_neighborFinset]
      fin_cases w <;> simp_all [G, deleteEdges_adj]
    · refine le_trans (by decide : 2 ≤ ({0, 1} : Finset (Fin 4)).card) (Finset.card_le_card ?_)
      intro w hw
      rw [mem_neighborFinset]
      fin_cases w <;> simp_all [G, deleteEdges_adj]
  have hle : G.lGrundyDominationNumber ≤ 3 := by
    simpa [Fintype.card_fin] using
      (lGrundyDominationNumber_le_card_sub_one_of_two_le_degree (G := G) hdeg)
  have hseq : G.IsLGrundySeq ([0, 1, 2] : List (Fin 4)) := by
    refine ⟨by decide, fun i ↦ ?_⟩
    fin_cases i
    · exact ⟨0, (mem_lGrundyFootprint_iff G [0, 1, 2] 0 0).mpr
        ⟨Or.inl rfl, fun j hj ↦ by cases hj⟩⟩
    · refine ⟨1, (mem_lGrundyFootprint_iff G [0, 1, 2] 1 1).mpr ⟨Or.inl rfl, fun j hj ↦ ?_⟩⟩
      fin_cases j
      · simp [G, mem_neighborSet]
      all_goals (exfalso; simp at hj)
    · refine ⟨0, (mem_lGrundyFootprint_iff G [0, 1, 2] 2 0).mpr ⟨Or.inr ?_, fun j hj ↦ ?_⟩⟩
      · simp [G]
      · fin_cases j
        · simp [G, mem_neighborSet]
        · simp [G, mem_neighborSet]
        · exfalso; simp at hj
  have hge : 3 ≤ G.lGrundyDominationNumber := by
    simpa using hseq.length_le_lGrundyDominationNumber
  exact le_antisymm hle hge

/-- In a finite connected graph with $\gamma_{\mathrm{gr}}^L(G) = 2$, the two vertices of any
L-Grundy sequence of length `2` are adjacent. -/
theorem adj_of_isLGrundySeq_pair_of_lGrundyDominationNumber_eq_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hgamma : G.lGrundyDominationNumber = 2)
    {x y : V} (hseq : G.IsLGrundySeq [x, y]) : G.Adj x y := by
  classical
  have hxy : x ≠ y := by
    have hnod := hseq.nodup
    simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at hnod
    exact hnod.1
  by_contra hnot
  by_cases hv : ∃ v : V, v ≠ x ∧ v ≠ y
  · obtain ⟨v, hvx, hvy⟩ := hv
    have hseq3 : G.IsLGrundySeq ([x, y] ++ [v]) := by
      rw [isLGrundySeq_concat_iff]
      refine ⟨hseq, by simp [hvx, hvy], ?_⟩
      by_cases hxv : G.Adj x v
      · refine ⟨x, Or.inr hxv.symm, fun hm ↦ ?_⟩
        rw [mem_setNeighborSet] at hm
        obtain ⟨u, hu, hux⟩ := hm
        simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · exact G.ne_of_adj hux rfl
        · exact hnot hux.symm
      · by_cases hyv : G.Adj y v
        · refine ⟨y, Or.inr hyv.symm, fun hm ↦ ?_⟩
          rw [mem_setNeighborSet] at hm
          obtain ⟨u, hu, huy⟩ := hm
          simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hnot huy
          · exact G.ne_of_adj huy rfl
        · refine ⟨v, Or.inl rfl, fun hm ↦ ?_⟩
          rw [mem_setNeighborSet] at hm
          obtain ⟨u, hu, huv⟩ := hm
          simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hxv huv
          · exact hyv huv
    have hle := hseq3.length_le_lGrundyDominationNumber
    simp only [List.length_append, List.length_cons, List.length_nil] at hle
    omega
  · push Not at hv
    obtain ⟨p⟩ := hconn x y
    cases p with
    | nil => exact hxy rfl
    | @cons _ w _ hxw _ =>
      by_cases hwx : w = x
      · exact G.ne_of_adj hxw hwx.symm
      · exact hnot ((hv w hwx).symm ▸ hxw)

/-- A finite connected graph on at least `3` vertices satisfies $\gamma_{\mathrm{gr}}^L(G) = 2$ if
and only if $G$ is complete. -/
theorem lGrundyDominationNumber_eq_two_iff_eq_top {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn : 3 ≤ Nat.card V) :
    G.lGrundyDominationNumber = 2 ↔ G = ⊤ := by
  constructor
  · intro hgamma
    obtain ⟨S, hS, hSlen⟩ := G.exists_isLGrundySeq_length_eq
    rw [hgamma] at hSlen
    match S with
    | [x, y] =>
      have hadj_xy : G.Adj x y :=
        adj_of_isLGrundySeq_pair_of_lGrundyDominationNumber_eq_two hconn hgamma hS
      have hne_xy : x ≠ y := G.ne_of_adj hadj_xy
      have hadj_pair : ∀ v : V, v ≠ x → v ≠ y → G.Adj v x ∧ G.Adj v y := by
        intro v hvx hvy
        constructor
        · by_contra hnvx
          have hseq3 : G.IsLGrundySeq [v, x, y] := by
            refine ⟨by simp [hvx, hvy, hne_xy], fun i ↦ ?_⟩
            fin_cases i
            · exact ⟨v, (mem_lGrundyFootprint_iff G [v, x, y] 0 v).mpr
                ⟨Or.inl rfl, fun j hj ↦ by cases hj⟩⟩
            · refine ⟨x, (mem_lGrundyFootprint_iff G [v, x, y] 1 x).mpr
                ⟨Or.inl rfl, fun j hj ↦ ?_⟩⟩
              fin_cases j
              · exact fun h ↦ hnvx (by simpa [mem_neighborSet] using h)
              all_goals (exfalso; simp at hj)
            · refine ⟨x, (mem_lGrundyFootprint_iff G [v, x, y] 2 x).mpr
                ⟨Or.inr hadj_xy.symm, fun j hj ↦ ?_⟩⟩
              fin_cases j
              · exact fun h ↦ hnvx (by simpa [mem_neighborSet] using h)
              · simp [mem_neighborSet]
              · exfalso; simp at hj
          have hle := hseq3.length_le_lGrundyDominationNumber
          simp only [List.length_cons, List.length_nil] at hle
          omega
        · by_contra hnvy
          have hseq3 : G.IsLGrundySeq [v, y, x] := by
            refine ⟨by simp [hvx, hvy, hne_xy.symm], fun i ↦ ?_⟩
            fin_cases i
            · exact ⟨v, (mem_lGrundyFootprint_iff G [v, y, x] 0 v).mpr
                ⟨Or.inl rfl, fun j hj ↦ by cases hj⟩⟩
            · refine ⟨y, (mem_lGrundyFootprint_iff G [v, y, x] 1 y).mpr
                ⟨Or.inl rfl, fun j hj ↦ ?_⟩⟩
              fin_cases j
              · exact fun h ↦ hnvy (by simpa [mem_neighborSet] using h)
              all_goals (exfalso; simp at hj)
            · refine ⟨y, (mem_lGrundyFootprint_iff G [v, y, x] 2 y).mpr
                ⟨Or.inr hadj_xy, fun j hj ↦ ?_⟩⟩
              fin_cases j
              · exact fun h ↦ hnvy (by simpa [mem_neighborSet] using h)
              · simp [mem_neighborSet]
              · exfalso; simp at hj
          have hle := hseq3.length_le_lGrundyDominationNumber
          simp only [List.length_cons, List.length_nil] at hle
          omega
      have hadj_other : ∀ v₁ v₂ : V, v₁ ≠ x → v₁ ≠ y → v₂ ≠ x → v₂ ≠ y → v₁ ≠ v₂ →
          G.Adj v₁ v₂ := by
        intro v₁ v₂ h1x h1y h2x h2y h12
        by_contra hn12
        have hv1x : G.Adj v₁ x := (hadj_pair v₁ h1x h1y).1
        have hseq3 : G.IsLGrundySeq [v₁, v₂, x] := by
          refine ⟨by simp [h12, h1x, h2x], fun i ↦ ?_⟩
          fin_cases i
          · exact ⟨v₁, (mem_lGrundyFootprint_iff G [v₁, v₂, x] 0 v₁).mpr
              ⟨Or.inl rfl, fun j hj ↦ by cases hj⟩⟩
          · refine ⟨v₂, (mem_lGrundyFootprint_iff G [v₁, v₂, x] 1 v₂).mpr
              ⟨Or.inl rfl, fun j hj ↦ ?_⟩⟩
            fin_cases j
            · exact fun h ↦ hn12 (by simpa [mem_neighborSet] using h)
            all_goals (exfalso; simp at hj)
          · refine ⟨v₁, (mem_lGrundyFootprint_iff G [v₁, v₂, x] 2 v₁).mpr
              ⟨Or.inr hv1x.symm, fun j hj ↦ ?_⟩⟩
            fin_cases j
            · simp [mem_neighborSet]
            · exact fun h ↦ hn12 (by simpa [mem_neighborSet] using h.symm)
            · exfalso; simp at hj
        have hle := hseq3.length_le_lGrundyDominationNumber
        simp only [List.length_cons, List.length_nil] at hle
        omega
      ext a b
      simp only [top_adj]
      refine ⟨G.ne_of_adj, fun hab ↦ ?_⟩
      by_cases hax : a = x
      · subst hax
        by_cases hby : b = y
        · exact hby ▸ hadj_xy
        · exact (hadj_pair b hab.symm hby).1.symm
      · by_cases hay : a = y
        · subst hay
          by_cases hbx : b = x
          · exact hbx ▸ hadj_xy.symm
          · exact (hadj_pair b hbx hab.symm).2.symm
        · by_cases hbx : b = x
          · exact hbx ▸ (hadj_pair a hax hay).1
          · by_cases hby : b = y
            · exact hby ▸ (hadj_pair a hax hay).2
            · exact hadj_other a b hax hay hbx hby hab
  · rintro rfl
    have hfin : Fintype V := Fintype.ofFinite V
    have hnt : Nontrivial V := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have hcard := Fintype.card_le_one_iff_subsingleton.mpr hsub
      rw [Nat.card_eq_fintype_card] at hn
      omega
    exact lGrundyDominationNumber_top

/-- The edgeless graph on two vertices has L-Grundy domination number `2`. -/
theorem lGrundyDominationNumber_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).lGrundyDominationNumber = 2 := by
  simpa using lGrundyDominationNumber_bot (V := Fin 2)

end SmallValues

/-! ### 2. Closed-Neighborhood Obstruction and Clique Degree Criterion -/

section Cliques

/-- No two adjacent vertices in a loopless simple graph can share the same open neighborhood,
clarifying why the unlabeled proposition on three pairwise adjacent vertices refers to equal closed
neighborhoods rather than equal open neighborhoods. -/
theorem not_adj_and_neighborSet_eq {V : Type*} (G : SimpleGraph V) (v₁ v₂ : V) :
    ¬ (G.Adj v₁ v₂ ∧ G.neighborSet v₁ = G.neighborSet v₂) := by
  rintro ⟨hadj, heq⟩
  have hv₂ : v₂ ∈ G.neighborSet v₁ := (mem_neighborSet G v₁ v₂).mpr hadj
  rw [heq] at hv₂
  exact G.notMem_neighborSet_self hv₂

private lemma lGrundyFootprint_eq_empty_of_closedNeighborSet_eq {V : Type*} {G : SimpleGraph V}
    {S : List V} {a b c : V} (hab : a ≠ b) (hca : G.closedNeighborSet c = G.closedNeighborSet a)
    (hcb : G.closedNeighborSet c = G.closedNeighborSet b) {i j k : Fin S.length}
    (hik : i < k) (hjk : j < k) (hi : S[i] = a) (hj : S[j] = b) (hk : S[k] = c) :
    G.lGrundyFootprint S k = ∅ := by
  ext w
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hw
  rw [mem_lGrundyFootprint_iff] at hw
  have hwc : w ∈ G.closedNeighborSet c := hk ▸ hw.1
  have hna : w ∉ G.neighborSet a := hi ▸ hw.2 i hik
  have hnb : w ∉ G.neighborSet b := hj ▸ hw.2 j hjk
  by_cases hwa : w = a
  · have hab_mem : a ∈ G.closedNeighborSet b := hcb ▸ hwa ▸ hwc
    rw [mem_closedNeighborSet] at hab_mem
    exact hab_mem.elim hab fun hadj ↦ hnb (hwa ▸ (mem_neighborSet G b a).mpr hadj)
  · have hwa_mem : w ∈ G.closedNeighborSet a := hca ▸ hwc
    rw [mem_closedNeighborSet] at hwa_mem
    exact hwa_mem.elim hwa fun hadj ↦ hna ((mem_neighborSet G a w).mpr hadj)

/-- If a finite graph has three distinct vertices with identical closed neighborhoods, then its
L-Grundy domination number cannot equal `Nat.card V`. -/
theorem lGrundyDominationNumber_ne_natCard_of_three_closedNeighborSet_eq {V : Type*} [Finite V]
    {G : SimpleGraph V} {v₁ v₂ v₃ : V} (h₁₂ : v₁ ≠ v₂) (h₁₃ : v₁ ≠ v₃) (h₂₃ : v₂ ≠ v₃)
    (hc₁₂ : G.closedNeighborSet v₁ = G.closedNeighborSet v₂)
    (hc₁₃ : G.closedNeighborSet v₁ = G.closedNeighborSet v₃) :
    G.lGrundyDominationNumber ≠ Nat.card V := by
  classical
  have hfin : Fintype V := Fintype.ofFinite V
  intro hgamma
  obtain ⟨S, hS, hSlen⟩ := G.exists_isLGrundySeq_length_eq
  have hcard : S.length = Fintype.card V := by
    rw [hSlen, hgamma, Nat.card_eq_fintype_card]
  have hmem_all : ∀ x : V, x ∈ S := fun x ↦ by
    rw [← List.mem_toFinset, Finset.eq_univ_of_card S.toFinset
      (by rw [List.toFinset_card_of_nodup hS.nodup, hcard])]
    exact Finset.mem_univ x
  obtain ⟨i₁, hi₁, hget₁⟩ := List.getElem_of_mem (hmem_all v₁)
  obtain ⟨i₂, hi₂, hget₂⟩ := List.getElem_of_mem (hmem_all v₂)
  obtain ⟨i₃, hi₃, hget₃⟩ := List.getElem_of_mem (hmem_all v₃)
  have hne12 : i₁ ≠ i₂ := by rintro rfl; exact h₁₂ (hget₁.symm.trans hget₂)
  have hne13 : i₁ ≠ i₃ := by rintro rfl; exact h₁₃ (hget₁.symm.trans hget₃)
  have hne23 : i₂ ≠ i₃ := by rintro rfl; exact h₂₃ (hget₂.symm.trans hget₃)
  have hc₂₃ : G.closedNeighborSet v₂ = G.closedNeighborSet v₃ := hc₁₂.symm.trans hc₁₃
  rcases lt_or_gt_of_ne hne12 with h12lt | h21lt
  · rcases lt_or_gt_of_ne hne23 with h23lt | h32lt
    · have hemp := lGrundyFootprint_eq_empty_of_closedNeighborSet_eq h₁₂ hc₁₃.symm hc₂₃.symm
        (i := ⟨i₁, hi₁⟩) (j := ⟨i₂, hi₂⟩) (k := ⟨i₃, hi₃⟩) (Nat.lt_trans h12lt h23lt) h23lt
        hget₁ hget₂ hget₃
      exact (Set.nonempty_iff_ne_empty.mp (hS.2 ⟨i₃, hi₃⟩)) hemp
    · have hemp := lGrundyFootprint_eq_empty_of_closedNeighborSet_eq h₁₃ hc₁₂.symm hc₂₃
        (i := ⟨i₁, hi₁⟩) (j := ⟨i₃, hi₃⟩) (k := ⟨i₂, hi₂⟩) h12lt h32lt hget₁ hget₃ hget₂
      exact (Set.nonempty_iff_ne_empty.mp (hS.2 ⟨i₂, hi₂⟩)) hemp
  · rcases lt_or_gt_of_ne hne13 with h13lt | h31lt
    · have hemp := lGrundyFootprint_eq_empty_of_closedNeighborSet_eq h₁₂ hc₁₃.symm hc₂₃.symm
        (i := ⟨i₁, hi₁⟩) (j := ⟨i₂, hi₂⟩) (k := ⟨i₃, hi₃⟩) h13lt (Nat.lt_trans h21lt h13lt)
        hget₁ hget₂ hget₃
      exact (Set.nonempty_iff_ne_empty.mp (hS.2 ⟨i₃, hi₃⟩)) hemp
    · have hemp := lGrundyFootprint_eq_empty_of_closedNeighborSet_eq h₂₃ hc₁₂ hc₁₃
        (i := ⟨i₂, hi₂⟩) (j := ⟨i₃, hi₃⟩) (k := ⟨i₁, hi₁⟩) h21lt h31lt hget₂ hget₃ hget₁
      exact (Set.nonempty_iff_ne_empty.mp (hS.2 ⟨i₁, hi₁⟩)) hemp

private lemma closedNeighborSet_eq_coe_of_isClique_of_degree_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {K : Finset V} (hK : G.IsClique (K : Set V))
    {v : V} (hvK : v ∈ K) (hdeg : G.degree v = K.card - 1) :
    G.closedNeighborSet v = (K : Set V) := by
  classical
  have hsub : K.erase v ⊆ G.neighborFinset v := by
    intro w hw
    rw [Finset.mem_erase] at hw
    rw [mem_neighborFinset]
    exact hK hvK hw.2 hw.1.symm
  have hcard : (G.neighborFinset v).card ≤ (K.erase v).card := by
    rw [Finset.card_erase_of_mem hvK, card_neighborFinset_eq_degree, hdeg]
  have heq : K.erase v = G.neighborFinset v := Finset.eq_of_subset_of_card_le hsub hcard
  ext u
  rw [mem_closedNeighborSet, Finset.mem_coe, ← mem_neighborFinset, ← heq, Finset.mem_erase]
  exact ⟨by rintro (rfl | ⟨_, huK⟩); exacts [hvK, huK],
    fun huK ↦ by by_cases huv : u = v <;> [exact Or.inl huv; exact Or.inr ⟨huv, huK⟩]⟩

/-- If a finite graph contains a clique `K` in which at least three vertices have degree
`K.card - 1`, then its L-Grundy domination number cannot equal `Fintype.card V`. -/
theorem lGrundyDominationNumber_ne_card_of_isClique_three_deg {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {K S₃ : Finset V} (hK : G.IsClique (K : Set V))
    (hsub : S₃ ⊆ K) (hcard : 3 ≤ S₃.card) (hdeg : ∀ v ∈ S₃, G.degree v = K.card - 1) :
    G.lGrundyDominationNumber ≠ Fintype.card V := by
  obtain ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, h₁₂, h₁₃, h₂₃⟩ :=
    Finset.two_lt_card.mp (Nat.lt_of_lt_of_le (by omega) hcard)
  have hc1 := closedNeighborSet_eq_coe_of_isClique_of_degree_eq hK (hsub hv₁) (hdeg v₁ hv₁)
  have hc2 := closedNeighborSet_eq_coe_of_isClique_of_degree_eq hK (hsub hv₂) (hdeg v₂ hv₂)
  have hc3 := closedNeighborSet_eq_coe_of_isClique_of_degree_eq hK (hsub hv₃) (hdeg v₃ hv₃)
  rw [← Nat.card_eq_fintype_card]
  exact lGrundyDominationNumber_ne_natCard_of_three_closedNeighborSet_eq h₁₂ h₁₃ h₂₃
    (hc1.trans hc2.symm) (hc1.trans hc3.symm)

end Cliques

end Papers.arxiv_2108_12264
