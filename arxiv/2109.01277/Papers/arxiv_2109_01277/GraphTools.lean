module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao and Songling Shan,
   "Erdős–Gyárfás Conjecture for P_8-free graphs", arXiv:2109.01277,
   https://arxiv.org/abs/2109.01277. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle

/-!
# Graph Tools for Induced Paths, Small Cycles, and Minimum-Degree Extraction

This module collects reusable simple-graph lemmas supporting the proof of the Erdős–Gyárfás
conjecture for $P_5$-free and $P_8$-free graphs:

1. **Minimum degree and outside-set neighbor extraction**: nonemptiness from `1 ≤ G.minDegree`,
   vertex degree bounds from `3 ≤ G.minDegree`, and extraction of one or two neighbors outside a
   specified vertex finset `S` via an upper-bounding set `T` for `N_G(v) ∩ S`.
2. **Cycle containment and chord-splitting bridges**: constructing copies of `cycleGraph` from
   duplicate-free cyclic chains, explicit $4$-, $5$-, $6$-, and $8$-cycle tuples, $4$-cliques,
   and `HasInducedCycle`, together with chord-splitting reductions for $C_5$ and $C_6$.
3. **Induced path embeddings, shortest paths, and induced $P_3$ helpers**: embedding `pathGraph n`
   from `Fin n` maps, chordless paths, monotonicity `pathGraph m ↪g G` from `pathGraph n ↪g G`,
   explicit $P_5$ and $P_8$ witnesses, upper-bounding induced cycles of length at least $5$ in
   $\{P_8, C_8\}$-free graphs to length at most $7$, shortest chordless paths into a nonempty
   target set, and induced $P_3$ triples in connected non-complete graphs.
4. **Connected-component reductions**: transferring `3 ≤ G.minDegree`, `IsInducedSubgraphFree`, and
   `IsContained` between `G` and `C.toSimpleGraph`.

## Main declarations

* `Papers.arxiv_2109_01277.nonempty_of_one_le_minDegree`,
  `Papers.arxiv_2109_01277.three_le_degree_of_three_le_minDegree`,
  `Papers.arxiv_2109_01277.exists_adj_notMem_of_filter_le`,
  `Papers.arxiv_2109_01277.exists_two_adj_notMem_of_filter_le`.
* `Papers.arxiv_2109_01277.isContained_cycleGraph_of_list`,
  `Papers.arxiv_2109_01277.isContained_cycleGraph_four_of_adj`,
  `Papers.arxiv_2109_01277.isContained_cycleGraph_five_of_adj`,
  `Papers.arxiv_2109_01277.isContained_cycleGraph_six_of_adj`,
  `Papers.arxiv_2109_01277.isContained_cycleGraph_eight_of_adj`,
  `Papers.arxiv_2109_01277.isContained_cycleGraph_four_of_isNClique`,
  `Papers.arxiv_2109_01277.cycleGraph_isContained_of_hasInducedCycle`,
  `Papers.arxiv_2109_01277.not_isContained_cycleGraph_five_of_not_four_of_not_hasInducedCycle`,
  `not_isContained_cycleGraph_six_of_not_four_of_not_five_of_not_hasInducedCycle`.
* `Papers.arxiv_2109_01277.pathGraphEmbeddingOfFin`,
  `Papers.arxiv_2109_01277.not_isInducedSubgraphFree_pathGraph_five_of_adj`,
  `Papers.arxiv_2109_01277.not_isInducedSubgraphFree_pathGraph_eight_of_adj`,
  `Papers.arxiv_2109_01277.pathGraphEmbeddingOfChordless`,
  `Papers.arxiv_2109_01277.pathGraphEmbeddingMono`,
  `Papers.arxiv_2109_01277.hasInducedCycle_le_seven_of_isInducedSubgraphFree_pathGraph_eight`,
  `Papers.arxiv_2109_01277.exists_shortest_path_to_set`,
  `Papers.arxiv_2109_01277.exists_induced_p3_of_connected_ne_top`.
* `Papers.arxiv_2109_01277.ConnectedComponent.three_le_minDegree_toSimpleGraph`,
  `Papers.arxiv_2109_01277.ConnectedComponent.isInducedSubgraphFree_toSimpleGraph`,
  `Papers.arxiv_2109_01277.ConnectedComponent.isContained_of_toSimpleGraph`.

## Source correspondence

* `cycle.tex`:
  * Section 1 (`\delta(G)`, $P_k$, $C_k$): `Papers.arxiv_2109_01277.nonempty_of_one_le_minDegree`,
    `Papers.arxiv_2109_01277.three_le_degree_of_three_le_minDegree`,
    `Papers.arxiv_2109_01277.isContained_cycleGraph_of_list`,
    `Papers.arxiv_2109_01277.pathGraphEmbeddingOfFin`,
    `Papers.arxiv_2109_01277.pathGraphEmbeddingOfChordless`.
  * Section 2 (connected-component reduction, $C_4$ extraction, shortest paths, and induced $P_3$):
    `Papers.arxiv_2109_01277.ConnectedComponent.three_le_minDegree_toSimpleGraph`,
    `Papers.arxiv_2109_01277.ConnectedComponent.isInducedSubgraphFree_toSimpleGraph`,
    `Papers.arxiv_2109_01277.ConnectedComponent.isContained_of_toSimpleGraph`,
    `Papers.arxiv_2109_01277.isContained_cycleGraph_four_of_adj`,
    `Papers.arxiv_2109_01277.isContained_cycleGraph_four_of_isNClique`,
    `Papers.arxiv_2109_01277.not_isInducedSubgraphFree_pathGraph_five_of_adj`,
    `Papers.arxiv_2109_01277.exists_shortest_path_to_set`,
    `Papers.arxiv_2109_01277.exists_induced_p3_of_connected_ne_top`.
  * Section 3 (degree extraction, $5 \le k \le 7$ bound, chord-splitting, and $C_8$/$P_8$
    extraction):
    `Papers.arxiv_2109_01277.exists_adj_notMem_of_filter_le`,
    `Papers.arxiv_2109_01277.exists_two_adj_notMem_of_filter_le`,
    `Papers.arxiv_2109_01277.isContained_cycleGraph_five_of_adj`,
    `Papers.arxiv_2109_01277.isContained_cycleGraph_six_of_adj`,
    `Papers.arxiv_2109_01277.isContained_cycleGraph_eight_of_adj`,
    `Papers.arxiv_2109_01277.cycleGraph_isContained_of_hasInducedCycle`,
    `Papers.arxiv_2109_01277.not_isContained_cycleGraph_five_of_not_four_of_not_hasInducedCycle`,
    `not_isContained_cycleGraph_six_of_not_four_of_not_five_of_not_hasInducedCycle`,
    `Papers.arxiv_2109_01277.not_isInducedSubgraphFree_pathGraph_eight_of_adj`,
    `Papers.arxiv_2109_01277.hasInducedCycle_le_seven_of_isInducedSubgraphFree_pathGraph_eight`.
-/

@[expose] public section

namespace Papers.arxiv_2109_01277

open SimpleGraph

/-! ### 1. Min-Degree and Outside-Set Neighbor Extraction -/

/-- A finite graph with minimum degree at least `1` has a nonempty vertex type. -/
theorem nonempty_of_one_le_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : 1 ≤ G.minDegree) : Nonempty V := by
  by_contra hne
  have : IsEmpty V := not_nonempty_iff.mp hne
  have h0 : G.minDegree = 0 := G.minDegree_of_subsingleton
  omega

/-- Every vertex in a finite graph of minimum degree at least `3` has degree at least `3`. -/
theorem three_le_degree_of_three_le_minDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : 3 ≤ G.minDegree) (v : V) : 3 ≤ G.degree v :=
  h.trans (G.minDegree_le_degree v)

private lemma degree_le_card_sdiff_add_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {S T : Finset V}
    (hsub : ∀ x ∈ S, G.Adj v x → x ∈ T) :
    G.degree v ≤ (G.neighborFinset v \ S).card + T.card := by
  have hcov : G.neighborFinset v ⊆ (G.neighborFinset v \ S) ∪ T := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_sdiff]
    by_cases hxS : x ∈ S
    · exact Or.inr (hsub x hxS ((G.mem_neighborFinset v x).mp hx))
    · exact Or.inl ⟨hx, hxS⟩
  calc G.degree v = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree v).symm
    _ ≤ ((G.neighborFinset v \ S) ∪ T).card := Finset.card_le_card hcov
    _ ≤ (G.neighborFinset v \ S).card + T.card := Finset.card_union_le _ _

/-- If the neighbors of `v` inside `S` all lie in `T` and `T.card < G.degree v`, then `v` has a
neighbor outside `S`. -/
theorem exists_adj_notMem_of_filter_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {S T : Finset V}
    (hsub : ∀ x ∈ S, G.Adj v x → x ∈ T) (hdeg : T.card < G.degree v) :
    ∃ w : V, G.Adj v w ∧ w ∉ S := by
  classical
  have hpos : 0 < (G.neighborFinset v \ S).card := by
    have := degree_le_card_sdiff_add_card hsub
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_sdiff, G.mem_neighborFinset] at hw
  exact ⟨w, hw.1, hw.2⟩

/-- If the neighbors of `v` inside `S` all lie in `T` and `T.card + 1 < G.degree v`, then `v` has
two distinct neighbors outside `S`. -/
theorem exists_two_adj_notMem_of_filter_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {S T : Finset V}
    (hsub : ∀ x ∈ S, G.Adj v x → x ∈ T) (hdeg : T.card + 1 < G.degree v) :
    ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ a ∉ S ∧ b ∉ S := by
  classical
  have hlt : 1 < (G.neighborFinset v \ S).card := by
    have := degree_le_card_sdiff_add_card hsub
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
  rw [Finset.mem_sdiff, G.mem_neighborFinset] at ha hb
  exact ⟨a, b, ha.1, hb.1, hab, ha.2, hb.2⟩

/-! ### 2. Cycle Containment and Chord-Splitting Bridges -/

/-- A duplicate-free list of length at least `3` forming a closed adjacency chain in `G` witnesses
`cycleGraph L.length ⊑ G`. -/
theorem isContained_cycleGraph_of_list {V : Type*} {G : SimpleGraph V} (L : List V)
    (hlen : 3 ≤ L.length) (hnd : L.Nodup) (hch : L.IsChain G.Adj)
    (hlast : ∀ hne : L ≠ [], G.Adj (L.getLast hne) (L.head hne)) :
    cycleGraph L.length ⊑ G := by
  have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  have step : ∀ i j : Fin L.length, (j - i).val = 1 → G.Adj L[i.val] L[j.val] := by
    intro i j hij
    rcases Nat.lt_or_ge j.val i.val with hlt | hge
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)] at hij
      have hi : i.val = L.length - 1 := by omega
      have hj : j.val = 0 := by omega
      have hget_last : L[i.val] = L.getLast hne := by
        simp [List.getLast_eq_getElem, hi]
      have hget_head : L[j.val] = L.head hne := by
        simp [List.head_eq_getElem, hj]
      rw [hget_last, hget_head]
      exact hlast hne
    · rw [Fin.sub_val_of_le (Fin.le_def.mpr hge)] at hij
      have hj : j.val = i.val + 1 := by omega
      have hchain := (List.isChain_iff_getElem.mp hch) i.val (by omega)
      simpa [hj] using hchain
  exact ⟨⟨⟨fun i ↦ L[i.val], fun {i j} hij ↦
    (cycleGraph_adj'.mp hij).elim (fun h ↦ (step j i h).symm) (step i j)⟩,
    fun i j hij ↦ Fin.ext (hnd.getElem_inj_iff.mp hij)⟩⟩

/-- Four cyclically adjacent vertices with distinct opposite pairs witness `cycleGraph 4 ⊑ G`. -/
theorem isContained_cycleGraph_four_of_adj {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : cycleGraph 4 ⊑ G := by
  have hnd : [a, b, c, d].Nodup := by
    simp [hab.ne, hac, hda.symm.ne, hbc.ne, hbd, hcd.ne]
  exact isContained_cycleGraph_of_list [a, b, c, d] (by simp) hnd
    (.cons_cons hab (.cons_cons hbc (.cons_cons hcd (.singleton d)))) (fun _ ↦ hda)

/-- Five distinct cyclically adjacent vertices witness `cycleGraph 5 ⊑ G`. -/
theorem isContained_cycleGraph_five_of_adj {V : Type*} {G : SimpleGraph V} {a b c d e : V}
    (hnd : [a, b, c, d, e].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hea : G.Adj e a) : cycleGraph 5 ⊑ G :=
  isContained_cycleGraph_of_list [a, b, c, d, e] (by simp) hnd
    (.cons_cons hab (.cons_cons hbc (.cons_cons hcd (.cons_cons hde (.singleton e)))))
    (fun _ ↦ hea)

/-- Six distinct cyclically adjacent vertices witness `cycleGraph 6 ⊑ G`. -/
theorem isContained_cycleGraph_six_of_adj {V : Type*} {G : SimpleGraph V} {a b c d e f : V}
    (hnd : [a, b, c, d, e, f].Nodup) (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f) (hfa : G.Adj f a) : cycleGraph 6 ⊑ G :=
  isContained_cycleGraph_of_list [a, b, c, d, e, f] (by simp) hnd
    (.cons_cons hab (.cons_cons hbc (.cons_cons hcd (.cons_cons hde (.cons_cons hef
      (.singleton f))))))
    (fun _ ↦ hfa)

/-- Eight distinct cyclically adjacent vertices witness `cycleGraph 8 ⊑ G`. -/
theorem isContained_cycleGraph_eight_of_adj {V : Type*} {G : SimpleGraph V}
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V} (hnd : [v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇].Nodup)
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (h45 : G.Adj v₄ v₅) (h56 : G.Adj v₅ v₆) (h67 : G.Adj v₆ v₇) (h70 : G.Adj v₇ v₀) :
    cycleGraph 8 ⊑ G :=
  isContained_cycleGraph_of_list [v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇] (by simp) hnd
    (.cons_cons h01 (.cons_cons h12 (.cons_cons h23 (.cons_cons h34 (.cons_cons h45
      (.cons_cons h56 (.cons_cons h67 (.singleton v₇))))))))
    (fun _ ↦ h70)

/-- Any clique of cardinality at least `4` in `G` yields `cycleGraph 4 ⊑ G`. -/
theorem isContained_cycleGraph_four_of_isNClique {V : Type*} {G : SimpleGraph V} {s : Finset V}
    (hcl : G.IsClique (s : Set V)) (hcard : 4 ≤ s.card) : cycleGraph 4 ⊑ G := by
  classical
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hcard
  let e : t ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp [ht])
  have ha : (e.symm 0).1 ∈ s := hts (e.symm 0).2
  have hb : (e.symm 1).1 ∈ s := hts (e.symm 1).2
  have hc : (e.symm 2).1 ∈ s := hts (e.symm 2).2
  have hd : (e.symm 3).1 ∈ s := hts (e.symm 3).2
  have hne : ∀ i j : Fin 4, i ≠ j → (e.symm i).1 ≠ (e.symm j).1 :=
    fun i j hij heq ↦ hij (e.symm.injective (Subtype.ext heq))
  exact isContained_cycleGraph_four_of_adj
    (hcl ha hb (hne 0 1 (by decide))) (hcl hb hc (hne 1 2 (by decide)))
    (hcl hc hd (hne 2 3 (by decide))) (hcl hd ha (hne 3 0 (by decide)))
    (hne 0 2 (by decide)) (hne 1 3 (by decide))

/-- An induced `k`-cycle in `G` gives non-induced containment `cycleGraph k ⊑ G`. -/
theorem cycleGraph_isContained_of_hasInducedCycle {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : G.HasInducedCycle k) : cycleGraph k ⊑ G :=
  ((hasInducedCycle_iff_isIndContained G k).mp h).isContained

/-- If `G` contains no `C_4` and no induced `C_5`, then `G` contains no (not necessarily induced)
`C_5`. -/
theorem not_isContained_cycleGraph_five_of_not_four_of_not_hasInducedCycle {V : Type*}
    {G : SimpleGraph V} (h4 : ¬ cycleGraph 4 ⊑ G) (h5 : ¬ G.HasInducedCycle 5) :
    ¬ cycleGraph 5 ⊑ G := by
  rintro ⟨f⟩
  by_cases hind : ∀ i j : Fin 5, G.Adj (f i) (f j) → (cycleGraph 5).Adj i j
  · exact h5 ((hasInducedCycle_iff G 5).mpr
      ⟨⟨f.toEmbedding, fun {i j} ↦ ⟨fun h ↦ hind i j h, f.toHom.map_adj⟩⟩⟩)
  · push Not at hind
    obtain ⟨i, j, hadj, hnadj⟩ := hind
    have hne : i ≠ j := fun h ↦ G.ne_of_adj hadj (congrArg f h)
    have hchord : ∀ a b : Fin 5, a ≠ b → ¬ (cycleGraph 5).Adj a b →
        b = a + 2 ∨ a = b + 2 := by decide
    have hcycle5 : ∀ x : Fin 5,
        (cycleGraph 5).Adj (x + 2) (x + 3) ∧ (cycleGraph 5).Adj (x + 3) (x + 4) ∧
        (cycleGraph 5).Adj (x + 4) x ∧ x ≠ x + 3 ∧ x + 2 ≠ x + 4 := by decide
    have step : ∀ k : Fin 5, G.Adj (f k) (f (k + 2)) → False := fun k hk2 ↦ by
      obtain ⟨h23, h34, h40, h03, h24⟩ := hcycle5 k
      exact h4 (isContained_cycleGraph_four_of_adj hk2 (f.toHom.map_adj h23)
        (f.toHom.map_adj h34) (f.toHom.map_adj h40)
        (f.injective.ne h03) (f.injective.ne h24))
    rcases hchord i j hne hnadj with rfl | rfl
    · exact step i hadj
    · exact step j hadj.symm

/-- If `G` contains no `C_4`, no `C_5`, and no induced `C_6`, then `G` contains no (not necessarily
induced) `C_6`. -/
theorem not_isContained_cycleGraph_six_of_not_four_of_not_five_of_not_hasInducedCycle {V : Type*}
    {G : SimpleGraph V} (h4 : ¬ cycleGraph 4 ⊑ G) (h5 : ¬ cycleGraph 5 ⊑ G)
    (h6 : ¬ G.HasInducedCycle 6) : ¬ cycleGraph 6 ⊑ G := by
  rintro ⟨f⟩
  by_cases hind : ∀ i j : Fin 6, G.Adj (f i) (f j) → (cycleGraph 6).Adj i j
  · exact h6 ((hasInducedCycle_iff G 6).mpr
      ⟨⟨f.toEmbedding, fun {i j} ↦ ⟨fun h ↦ hind i j h, f.toHom.map_adj⟩⟩⟩)
  · push Not at hind
    obtain ⟨i, j, hadj, hnadj⟩ := hind
    have hne : i ≠ j := fun h ↦ G.ne_of_adj hadj (congrArg f h)
    have hchord : ∀ a b : Fin 6, a ≠ b → ¬ (cycleGraph 6).Adj a b →
        b = a + 2 ∨ a = b + 2 ∨ b = a + 3 := by decide
    have hcycle6_2 : ∀ x : Fin 6,
        (cycleGraph 6).Adj (x + 2) (x + 3) ∧ (cycleGraph 6).Adj (x + 3) (x + 4) ∧
        (cycleGraph 6).Adj (x + 4) (x + 5) ∧ (cycleGraph 6).Adj (x + 5) x ∧
        [x, x + 2, x + 3, x + 4, x + 5].Nodup := by decide
    have hcycle6_3 : ∀ x : Fin 6,
        (cycleGraph 6).Adj x (x + 1) ∧ (cycleGraph 6).Adj (x + 1) (x + 2) ∧
        (cycleGraph 6).Adj (x + 2) (x + 3) ∧ x ≠ x + 2 ∧ x + 1 ≠ x + 3 := by decide
    have step2 : ∀ k : Fin 6, G.Adj (f k) (f (k + 2)) → False := fun k hk2 ↦ by
      obtain ⟨h23, h34, h45, h50, hnd_idx⟩ := hcycle6_2 k
      have hnd : [f k, f (k + 2), f (k + 3), f (k + 4), f (k + 5)].Nodup := by
        simpa using hnd_idx.map f.injective
      exact h5 (isContained_cycleGraph_five_of_adj hnd hk2 (f.toHom.map_adj h23)
        (f.toHom.map_adj h34) (f.toHom.map_adj h45) (f.toHom.map_adj h50))
    have step3 : ∀ k : Fin 6, G.Adj (f k) (f (k + 3)) → False := fun k hk3 ↦ by
      obtain ⟨h01, h12, h23, h02, h13⟩ := hcycle6_3 k
      exact h4 (isContained_cycleGraph_four_of_adj (f.toHom.map_adj h01) (f.toHom.map_adj h12)
        (f.toHom.map_adj h23) hk3.symm (f.injective.ne h02) (f.injective.ne h13))
    rcases hchord i j hne hnadj with rfl | rfl | rfl
    · exact step2 i hadj
    · exact step2 j hadj.symm
    · exact step3 i hadj

/-! ### 3. Induced Path Embeddings, Shortest Paths, and $P_3$ Helpers -/

/-- Construct an induced path embedding `pathGraph n ↪g G` from an injective map `f : Fin n → V`
satisfying consecutive adjacencies and non-adjacencies at index gap at least `2`. -/
def pathGraphEmbeddingOfFin {V : Type*} {G : SimpleGraph V} {n : ℕ} (f : Fin n → V)
    (hinj : Function.Injective f)
    (hadj : ∀ i : Fin n, ∀ hi : i.val + 1 < n, G.Adj (f i) (f ⟨i.val + 1, hi⟩))
    (hnadj : ∀ i j : Fin n, i.val + 1 < j.val → ¬ G.Adj (f i) (f j)) :
    pathGraph n ↪g G where
  toFun := f
  inj' := hinj
  map_rel_iff' {i j} := by
    constructor
    · intro h
      rw [pathGraph_adj]
      rcases Nat.lt_trichotomy i.val j.val with hij | hij | hij
      · by_cases hsucc : i.val + 1 = j.val
        · exact Or.inl hsucc
        · exact False.elim (hnadj i j (by omega) h)
      · exact False.elim (G.ne_of_adj h (congrArg f (Fin.ext hij)))
      · by_cases hsucc : j.val + 1 = i.val
        · exact Or.inr hsucc
        · exact False.elim (hnadj j i (by omega) h.symm)
    · intro h
      rw [pathGraph_adj] at h
      rcases h with h | h
      · have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext h.symm
        simpa [hj] using hadj i (by omega)
      · have hi : i = ⟨j.val + 1, by omega⟩ := Fin.ext h.symm
        simpa [hi] using (hadj j (by omega)).symm

/-- Evaluation of `Papers.arxiv_2109_01277.pathGraphEmbeddingOfFin` at a vertex index. -/
@[simp]
theorem pathGraphEmbeddingOfFin_apply {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (f : Fin n → V) (hinj : Function.Injective f)
    (hadj : ∀ i : Fin n, ∀ hi : i.val + 1 < n, G.Adj (f i) (f ⟨i.val + 1, hi⟩))
    (hnadj : ∀ i j : Fin n, i.val + 1 < j.val → ¬ G.Adj (f i) (f j)) (i : Fin n) :
    pathGraphEmbeddingOfFin f hinj hadj hnadj i = f i := rfl

/-- Five distinct vertices forming an induced $P_5$ witness
`¬ G.IsInducedSubgraphFree (pathGraph 5)`. -/
theorem not_isInducedSubgraphFree_pathGraph_five_of_adj {V : Type*} {G : SimpleGraph V}
    {v₀ v₁ v₂ v₃ v₄ : V} (hnd : [v₀, v₁, v₂, v₃, v₄].Nodup)
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃) (hn04 : ¬ G.Adj v₀ v₄)
    (hn13 : ¬ G.Adj v₁ v₃) (hn14 : ¬ G.Adj v₁ v₄) (hn24 : ¬ G.Adj v₂ v₄) :
    ¬ G.IsInducedSubgraphFree (pathGraph 5) := by
  let L : List V := [v₀, v₁, v₂, v₃, v₄]
  let f : Fin 5 → V := fun i ↦ L[i.val]
  have hinj : Function.Injective f := fun i j hij ↦ Fin.ext (hnd.getElem_inj_iff.mp hij)
  have hadj : ∀ i : Fin 5, ∀ hi : i.val + 1 < 5, G.Adj (f i) (f ⟨i.val + 1, hi⟩) := by
    rintro ⟨i, hi'⟩ hi
    dsimp only at hi
    match i with
    | 0 => exact h01
    | 1 => exact h12
    | 2 => exact h23
    | 3 => exact h34
    | _ + 4 => omega
  have hnadj : ∀ i j : Fin 5, i.val + 1 < j.val → ¬ G.Adj (f i) (f j) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp only at hij
    match i with
    | 0 =>
      match j with
      | 0 | 1 => omega | 2 => exact hn02 | 3 => exact hn03 | 4 => exact hn04 | _ + 5 => omega
    | 1 =>
      match j with
      | 0 | 1 | 2 => omega | 3 => exact hn13 | 4 => exact hn14 | _ + 5 => omega
    | 2 =>
      match j with
      | 0 | 1 | 2 | 3 => omega | 4 => exact hn24 | _ + 5 => omega
    | 3 | 4 => omega
    | _ + 5 => omega
  rw [isInducedSubgraphFree_iff, not_isEmpty_iff]
  exact ⟨pathGraphEmbeddingOfFin f hinj hadj hnadj⟩

/-- Eight distinct vertices forming an induced $P_8$ witness
`¬ G.IsInducedSubgraphFree (pathGraph 8)`. -/
theorem not_isInducedSubgraphFree_pathGraph_eight_of_adj {V : Type*} {G : SimpleGraph V}
    {v₀ v₁ v₂ v₃ v₄ v₅ v₆ v₇ : V} (hnd : [v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇].Nodup)
    (h01 : G.Adj v₀ v₁) (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄)
    (h45 : G.Adj v₄ v₅) (h56 : G.Adj v₅ v₆) (h67 : G.Adj v₆ v₇)
    (hn02 : ¬ G.Adj v₀ v₂) (hn03 : ¬ G.Adj v₀ v₃) (hn04 : ¬ G.Adj v₀ v₄)
    (hn05 : ¬ G.Adj v₀ v₅) (hn06 : ¬ G.Adj v₀ v₆) (hn07 : ¬ G.Adj v₀ v₇)
    (hn13 : ¬ G.Adj v₁ v₃) (hn14 : ¬ G.Adj v₁ v₄) (hn15 : ¬ G.Adj v₁ v₅)
    (hn16 : ¬ G.Adj v₁ v₆) (hn17 : ¬ G.Adj v₁ v₇) (hn24 : ¬ G.Adj v₂ v₄)
    (hn25 : ¬ G.Adj v₂ v₅) (hn26 : ¬ G.Adj v₂ v₆) (hn27 : ¬ G.Adj v₂ v₇)
    (hn35 : ¬ G.Adj v₃ v₅) (hn36 : ¬ G.Adj v₃ v₆) (hn37 : ¬ G.Adj v₃ v₇)
    (hn46 : ¬ G.Adj v₄ v₆) (hn47 : ¬ G.Adj v₄ v₇) (hn57 : ¬ G.Adj v₅ v₇) :
    ¬ G.IsInducedSubgraphFree (pathGraph 8) := by
  let L : List V := [v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇]
  let f : Fin 8 → V := fun i ↦ L[i.val]
  have hinj : Function.Injective f := fun i j hij ↦ Fin.ext (hnd.getElem_inj_iff.mp hij)
  have hadj : ∀ i : Fin 8, ∀ hi : i.val + 1 < 8, G.Adj (f i) (f ⟨i.val + 1, hi⟩) := by
    rintro ⟨i, hi'⟩ hi
    dsimp only at hi
    match i with
    | 0 => exact h01
    | 1 => exact h12
    | 2 => exact h23
    | 3 => exact h34
    | 4 => exact h45
    | 5 => exact h56
    | 6 => exact h67
    | _ + 7 => omega
  have hnadj : ∀ i j : Fin 8, i.val + 1 < j.val → ¬ G.Adj (f i) (f j) := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp only at hij
    match i with
    | 0 =>
      match j with
      | 0 | 1 => omega | 2 => exact hn02 | 3 => exact hn03 | 4 => exact hn04
      | 5 => exact hn05 | 6 => exact hn06 | 7 => exact hn07 | _ + 8 => omega
    | 1 =>
      match j with
      | 0 | 1 | 2 => omega | 3 => exact hn13 | 4 => exact hn14
      | 5 => exact hn15 | 6 => exact hn16 | 7 => exact hn17 | _ + 8 => omega
    | 2 =>
      match j with
      | 0 | 1 | 2 | 3 => omega | 4 => exact hn24 | 5 => exact hn25
      | 6 => exact hn26 | 7 => exact hn27 | _ + 8 => omega
    | 3 =>
      match j with
      | 0 | 1 | 2 | 3 | 4 => omega | 5 => exact hn35 | 6 => exact hn36
      | 7 => exact hn37 | _ + 8 => omega
    | 4 =>
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 => omega | 6 => exact hn46 | 7 => exact hn47 | _ + 8 => omega
    | 5 =>
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega | 7 => exact hn57 | _ + 8 => omega
    | 6 | 7 => omega
    | _ + 8 => omega
  rw [isInducedSubgraphFree_iff, not_isEmpty_iff]
  exact ⟨pathGraphEmbeddingOfFin f hinj hadj hnadj⟩

/-- A chordless path `p` in `G` induces a graph embedding `pathGraph (p.length + 1) ↪g G`. -/
def pathGraphEmbeddingOfChordless {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hcl : p.IsChordless) :
    pathGraph (p.length + 1) ↪g G where
  toFun i := p.getVert i.val
  inj' _ _ hij := Fin.ext (hp.getVert_injOn (by simp; omega) (by simp; omega) hij)
  map_rel_iff' {i j} := by
    refine ⟨fun hadj ↦ ?_, fun hpg ↦ ?_⟩
    · obtain ⟨k, hk, heq⟩ := p.mk_mem_edges_iff_exists.mp
        (hcl.mem_edges (p.getVert_mem_support i.val) (p.getVert_mem_support j.val) hadj)
      rw [pathGraph_adj]
      rcases Sym2.eq_iff.mp heq with ⟨hi, hj⟩ | ⟨hj, hi⟩
      · have hki : k = i.val := hp.getVert_injOn (by simp; omega) (by simp; omega) hi
        have hkj : k + 1 = j.val := hp.getVert_injOn (by simp; omega) (by simp; omega) hj
        exact Or.inl (by omega)
      · have hkj : k = j.val := hp.getVert_injOn (by simp; omega) (by simp; omega) hj
        have hki : k + 1 = i.val := hp.getVert_injOn (by simp; omega) (by simp; omega) hi
        exact Or.inr (by omega)
    · change G.Adj (p.getVert i.val) (p.getVert j.val)
      rw [pathGraph_adj] at hpg
      rcases hpg with h | h
      · rw [show p.getVert j.val = p.getVert (i.val + 1) from congrArg p.getVert h.symm]
        exact p.adj_getVert_succ (by omega)
      · rw [show p.getVert i.val = p.getVert (j.val + 1) from congrArg p.getVert h.symm]
        exact (p.adj_getVert_succ (by omega)).symm

/-- Evaluation of `Papers.arxiv_2109_01277.pathGraphEmbeddingOfChordless` at a vertex index. -/
@[simp]
theorem pathGraphEmbeddingOfChordless_apply {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hcl : p.IsChordless) (i : Fin (p.length + 1)) :
    pathGraphEmbeddingOfChordless hp hcl i = p.getVert i.val := rfl

/-- Restricting an induced `pathGraph n` embedding to a prefix `m ≤ n` gives an induced
`pathGraph m` embedding. -/
def pathGraphEmbeddingMono {V : Type*} {G : SimpleGraph V} {m n : ℕ} (hmn : m ≤ n)
    (f : pathGraph n ↪g G) : pathGraph m ↪g G :=
  f.comp ⟨⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩, by simp [pathGraph_adj]⟩

/-- Evaluation of `Papers.arxiv_2109_01277.pathGraphEmbeddingMono` at a vertex index. -/
@[simp]
theorem pathGraphEmbeddingMono_apply {V : Type*} {G : SimpleGraph V} {m n : ℕ} (hmn : m ≤ n)
    (f : pathGraph n ↪g G) (i : Fin m) :
    pathGraphEmbeddingMono hmn f i = f (Fin.castLE hmn i) := rfl

/-- In a $P_8$-free and $C_8$-free graph, any induced cycle of length at least `5` has length at
most `7`. -/
theorem hasInducedCycle_le_seven_of_isInducedSubgraphFree_pathGraph_eight {V : Type*}
    {G : SimpleGraph V} (hfree : G.IsInducedSubgraphFree (pathGraph 8))
    (hnoC8 : ¬ cycleGraph 8 ⊑ G) {k : ℕ} (hk5 : 5 ≤ k) (hk : G.HasInducedCycle k) :
    k ≤ 7 := by
  obtain ⟨f⟩ := (hasInducedCycle_iff G k).mp hk
  have hk_ne8 : k ≠ 8 := by
    rintro rfl
    exact hnoC8 f.isContained
  have hk_le8 : k ≤ 8 := by
    by_contra! hk9
    let emb : pathGraph 8 ↪g cycleGraph k :=
      ⟨⟨Fin.castLE (by omega : 8 ≤ k), Fin.castLE_injective _⟩, fun {i j} ↦ by
        refine ⟨fun hadj ↦ ?_, fun hadj ↦ pathGraph_le_cycleGraph ?_⟩
        · change (cycleGraph k).Adj (i.castLE (by omega : 8 ≤ k))
            (j.castLE (by omega : 8 ≤ k)) at hadj
          rw [pathGraph_adj]
          rcases cycleGraph_adj'.mp hadj with h | h
          · rcases le_or_gt (j.castLE (by omega : 8 ≤ k)) (i.castLE (by omega : 8 ≤ k)) with
              hle | hlt
            · rw [Fin.sub_val_of_le hle, Fin.val_castLE, Fin.val_castLE] at h
              have hle' : j.val ≤ i.val := by simpa using Fin.le_def.mp hle
              exact Or.inr (by omega)
            · rw [Fin.coe_sub_iff_lt.mpr hlt, Fin.val_castLE, Fin.val_castLE] at h
              have hi : i.val < 8 := i.isLt
              have hj : j.val < 8 := j.isLt
              omega
          · rcases le_or_gt (i.castLE (by omega : 8 ≤ k)) (j.castLE (by omega : 8 ≤ k)) with
              hle | hlt
            · rw [Fin.sub_val_of_le hle, Fin.val_castLE, Fin.val_castLE] at h
              have hle' : i.val ≤ j.val := by simpa using Fin.le_def.mp hle
              exact Or.inl (by omega)
            · rw [Fin.coe_sub_iff_lt.mpr hlt, Fin.val_castLE, Fin.val_castLE] at h
              have hi : i.val < 8 := i.isLt
              have hj : j.val < 8 := j.isLt
              omega
        · rw [pathGraph_adj] at hadj ⊢
          simpa using hadj⟩
    exact (isInducedSubgraphFree_iff G (pathGraph 8)).mp hfree |>.false (f.comp emb)
  have h567 : k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases h567 with rfl | rfl | rfl <;> omega

/-- In a connected graph, from any vertex `u ∉ T` to any nonempty set `T`, there exists a
shortest walk to `T`, which is a chordless path of length at least `1` meeting `T` only at its
endpoint. -/
theorem exists_shortest_path_to_set {W : Type*} {H : SimpleGraph W} (hconn : H.Connected)
    {u : W} {T : Set W} (hu : u ∉ T) (hT : T.Nonempty) :
    ∃ (x : W) (p : H.Walk u x), x ∈ T ∧ p.IsPath ∧ p.IsChordless ∧ 1 ≤ p.length ∧
      ∀ y ∈ p.support, y ∈ T → y = x := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ (x : W) (q : H.Walk u x), x ∈ T ∧ q.length = n
  have hex : ∃ n, P n := by
    obtain ⟨x₀, hx₀⟩ := hT
    obtain ⟨q₀⟩ := hconn u x₀
    exact ⟨q₀.length, x₀, q₀, hx₀, rfl⟩
  obtain ⟨x, p, hxT, hplen⟩ := Nat.find_spec hex
  have hmin : ∀ {y : W}, y ∈ T → ∀ (q : H.Walk u y), p.length ≤ q.length :=
    fun {y} hyT q ↦ hplen ▸ Nat.find_min' hex ⟨y, q, hyT, rfl⟩
  have hp_path : p.IsPath :=
    p.bypass_eq_self_iff_isPath.mp (p.length_le_bypass_length_iff.mp (hmin hxT p.bypass))
  have hp_len : 1 ≤ p.length := by
    rcases Nat.eq_zero_or_pos p.length with h0 | hpos
    · exact False.elim (hu ((Walk.eq_of_length_eq_zero h0) ▸ hxT))
    · exact hpos
  have hp_only : ∀ y ∈ p.support, y ∈ T → y = x := by
    intro y hy hyT
    by_contra hyx
    have hlt := Walk.length_takeUntil_lt_length hy hyx
    exact absurd (hmin hyT (p.takeUntil y hy)) (by omega)
  have hp_cl : p.IsChordless := by
    rw [Walk.isChordless_iff_forall_mem_edges]
    intro a b ha hb hadj
    by_contra hnotMem
    obtain ⟨ia, hia_eq, hia_le⟩ := Walk.mem_support_iff_exists_getVert.mp ha
    obtain ⟨ib, hib_eq, hib_le⟩ := Walk.mem_support_iff_exists_getVert.mp hb
    wlog hle : ia ≤ ib generalizing a b ia ib
    · rw [Sym2.eq_swap] at hnotMem
      exact this hb ha hadj.symm hnotMem ib hib_eq hib_le ia hia_eq hia_le (by omega)
    have hlt : ia + 1 < ib := by
      rcases eq_or_lt_of_le hle with rfl | hlt'
      · exact (hadj.ne (hia_eq.symm.trans hib_eq)).elim
      · by_cases heq : ia + 1 = ib
        · exact (hnotMem (hia_eq ▸ hib_eq ▸ heq ▸
            p.mk_mem_edges_iff_exists.mpr ⟨ia, by omega, rfl⟩)).elim
        · omega
    let q : H.Walk u x :=
      ((p.take ia).copy rfl hia_eq).append (Walk.cons hadj ((p.drop ib).copy hib_eq rfl))
    have hq_len : q.length < p.length := by
      simp only [q, Walk.length_append, Walk.length_cons, Walk.length_copy, Walk.take_length,
        Walk.drop_length]
      omega
    exact absurd (hmin hxT q) (by omega)
  exact ⟨x, p, hxT, hp_path, hp_cl, hp_len, hp_only⟩

/-- Every connected non-complete graph contains an induced $P_3$. -/
theorem exists_induced_p3_of_connected_ne_top {W : Type*} {H : SimpleGraph W}
    (hconn : H.Connected) (hne : H ≠ ⊤) :
    ∃ a b c : W, H.Adj a b ∧ H.Adj b c ∧ a ≠ c ∧ ¬ H.Adj a c := by
  obtain ⟨u, v, huv, hnadj⟩ := ne_top_iff_exists_not_adj.mp hne
  have hl : 1 < H.dist u v := hconn.one_lt_dist_of_ne_of_not_adj huv hnadj
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
  obtain ⟨a, b, c, hab, hbc, hnac, hne_ac⟩ := p.exists_adj_adj_not_adj_ne hp hl
  exact ⟨a, b, c, hab, hbc, hne_ac, hnac⟩

/-! ### 4. Connected-Component Reductions -/

/-- If `3 ≤ G.minDegree`, then every connected component `C.toSimpleGraph` also has minimum degree
at least `3`. -/
theorem ConnectedComponent.three_le_minDegree_toSimpleGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : 3 ≤ G.minDegree)
    (C : G.ConnectedComponent) [Fintype C] [DecidableRel C.toSimpleGraph.Adj] :
    3 ≤ C.toSimpleGraph.minDegree := by
  have : Nonempty C := C.connected_toSimpleGraph.nonempty
  refine C.toSimpleGraph.le_minDegree_of_forall_le_degree 3 fun x ↦ ?_
  have hdeg_eq : C.toSimpleGraph.degree x = G.degree x.1 := by
    rw [← ncard_neighborSet, ← ncard_neighborSet,
      ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext y
    simp only [Set.mem_image, mem_neighborSet, Subtype.exists]
    refine ⟨fun ⟨w, hw, hadj, hy⟩ ↦ hy ▸ (C.toSimpleGraph_adj x.2 hw).mp hadj, fun hadj ↦ ?_⟩
    have hy : y ∈ C := C.mem_supp_of_adj_mem_supp x.2 hadj
    exact ⟨y, hy, (C.toSimpleGraph_adj x.2 hy).mpr hadj, rfl⟩
  rw [hdeg_eq]
  exact hdeg.trans (G.minDegree_le_degree x.1)

/-- Induced-subgraph freeness passes from `G` to every connected component `C.toSimpleGraph`. -/
theorem ConnectedComponent.isInducedSubgraphFree_toSimpleGraph {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (hfree : G.IsInducedSubgraphFree H) (C : G.ConnectedComponent) :
    C.toSimpleGraph.IsInducedSubgraphFree H :=
  hfree.of_embedding
    ⟨⟨Subtype.val, Subtype.val_injective⟩, fun {a b} ↦ C.toSimpleGraph_adj a.2 b.2⟩

/-- Containment of a graph `H` in a connected component `C.toSimpleGraph` implies containment in
`G`. -/
theorem ConnectedComponent.isContained_of_toSimpleGraph {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (C : G.ConnectedComponent) (h : H ⊑ C.toSimpleGraph) : H ⊑ G :=
  h.trans (Embedding.isContained
    (⟨⟨Subtype.val, Subtype.val_injective⟩, fun {a b} ↦ C.toSimpleGraph_adj a.2 b.2⟩ :
      C.toSimpleGraph ↪g G))

end Papers.arxiv_2109_01277
