module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng-Li Zhang, Lihua Feng, Weijun Liu,
   Xiao-Dong Zhang, "The Q-index and connectivity of graphs", arXiv:2109.07656 (v1),
   https://arxiv.org/abs/2109.07656. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_07656.Defs

/-!
# Degree Partitions and Connectivity of Edge-Deleted Extremal Graphs

This module studies the edge-deleted extremal graphs $A(n, k, \delta) - E'$ for
$E' \subseteq E(Y \cup Z)$ from Zhang, Feng, Liu, and Zhang ("The $Q$-index and connectivity of
graphs", `arXiv:2109.07656v1`).

We define the full-degree and non-full-degree vertex partitions $Y = Y_1 \sqcup Y_2$ and
$Z = Z_1 \sqcup Z_2$, establish neighbor-set and degree-drop formulas under edge deletion, prove
that $Z_1$ is nonempty whenever $|E'| \le \lfloor (\delta - k + 2)(k - 1) / 4 \rfloor + 1$ and
$n \ge F(k, \delta)$, and deduce connectedness, minimum degree $\delta$, and failure of
$k$-vertex-connectedness for all graphs in $\mathcal{A}_1(n, k, \delta)$ and
$\mathcal{A}_2(n, k, \delta)$. All results hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2109_07656

open SimpleGraph

/-! ### Degree partitions `Y₁, Y₂, Z₁, Z₂` of `A(n, k, δ) - E'` -/

section Partitions

/-- Canonical decidability of adjacency in `(extGraphA n k δ).deleteEdges (E' : Set _)`. -/
instance instDecidableRelDeleteEdgesExtGraphAAdj (n k δ : ℕ)
    (E' : Finset (Sym2 (ExtVert n k δ))) :
    DecidableRel ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).Adj :=
  fun u v ↦ decidable_of_iff ((extGraphA n k δ).Adj u v ∧ s(u, v) ∉ E')
    (by simp [deleteEdges_adj])

/-- Full-degree vertices in `Y` of `(extGraphA n k δ).deleteEdges (E' : Set _)`. -/
def partY1 (n k δ : ℕ) (E' : Finset (Sym2 (ExtVert n k δ))) : Finset (ExtVert n k δ) :=
  (vertY n k δ).filter fun i ↦
    ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).degree i = n - 1

/-- Non-full-degree vertices in `Y` of `(extGraphA n k δ).deleteEdges (E' : Set _)`. -/
def partY2 (n k δ : ℕ) (E' : Finset (Sym2 (ExtVert n k δ))) : Finset (ExtVert n k δ) :=
  (vertY n k δ).filter fun i ↦
    ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).degree i ≤ n - 2

/-- Full-degree vertices in `Z` of `(extGraphA n k δ).deleteEdges (E' : Set _)`. -/
def partZ1 (n k δ : ℕ) (E' : Finset (Sym2 (ExtVert n k δ))) : Finset (ExtVert n k δ) :=
  (vertZ n k δ).filter fun i ↦
    ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).degree i = n - δ + k - 3

/-- Non-full-degree vertices in `Z` of `(extGraphA n k δ).deleteEdges (E' : Set _)`. -/
def partZ2 (n k δ : ℕ) (E' : Finset (Sym2 (ExtVert n k δ))) : Finset (ExtVert n k δ) :=
  (vertZ n k δ).filter fun i ↦
    ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).degree i ≤ n - δ + k - 4

theorem partY1_def (n k δ : ℕ) (E' : Finset (Sym2 (ExtVert n k δ))) :
    partY1 n k δ E' = (vertY n k δ).filter fun i ↦
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).degree i = n - 1 :=
  (rfl)

theorem partY2_def (n k δ : ℕ) (E' : Finset (Sym2 (ExtVert n k δ))) :
    partY2 n k δ E' = (vertY n k δ).filter fun i ↦
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).degree i ≤ n - 2 :=
  (rfl)

theorem partZ1_def (n k δ : ℕ) (E' : Finset (Sym2 (ExtVert n k δ))) :
    partZ1 n k δ E' = (vertZ n k δ).filter fun i ↦
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).degree i =
        n - δ + k - 3 := (rfl)

theorem partZ2_def (n k δ : ℕ) (E' : Finset (Sym2 (ExtVert n k δ))) :
    partZ2 n k δ E' = (vertZ n k δ).filter fun i ↦
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).degree i ≤
        n - δ + k - 4 := (rfl)

@[simp]
theorem mem_partY1_iff {n k δ : ℕ} {E' : Finset (Sym2 (ExtVert n k δ))} {i : ExtVert n k δ} :
    i ∈ partY1 n k δ E' ↔ i ∈ vertY n k δ ∧
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).degree i = n - 1 := by
  simp [partY1_def]

@[simp]
theorem mem_partY2_iff {n k δ : ℕ} {E' : Finset (Sym2 (ExtVert n k δ))} {i : ExtVert n k δ} :
    i ∈ partY2 n k δ E' ↔ i ∈ vertY n k δ ∧
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).degree i ≤ n - 2 := by
  simp [partY2_def]

@[simp]
theorem mem_partZ1_iff {n k δ : ℕ} {E' : Finset (Sym2 (ExtVert n k δ))} {i : ExtVert n k δ} :
    i ∈ partZ1 n k δ E' ↔ i ∈ vertZ n k δ ∧
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).degree i =
        n - δ + k - 3 := by
  simp [partZ1_def]

@[simp]
theorem mem_partZ2_iff {n k δ : ℕ} {E' : Finset (Sym2 (ExtVert n k δ))} {i : ExtVert n k δ} :
    i ∈ partZ2 n k δ E' ↔ i ∈ vertZ n k δ ∧
      ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).degree i ≤
        n - δ + k - 4 := by
  simp [partZ2_def]

theorem partY1_subset_vertY (n k δ : ℕ) (E' : Finset (Sym2 (ExtVert n k δ))) :
    partY1 n k δ E' ⊆ vertY n k δ := Finset.filter_subset _ _

theorem partY2_subset_vertY (n k δ : ℕ) (E' : Finset (Sym2 (ExtVert n k δ))) :
    partY2 n k δ E' ⊆ vertY n k δ := Finset.filter_subset _ _

theorem partZ1_subset_vertZ (n k δ : ℕ) (E' : Finset (Sym2 (ExtVert n k δ))) :
    partZ1 n k δ E' ⊆ vertZ n k δ := Finset.filter_subset _ _

theorem partZ2_subset_vertZ (n k δ : ℕ) (E' : Finset (Sym2 (ExtVert n k δ))) :
    partZ2 n k δ E' ⊆ vertZ n k δ := Finset.filter_subset _ _

theorem disjoint_partY1_partY2 {n k δ : ℕ} (hn : 2 ≤ n)
    (E' : Finset (Sym2 (ExtVert n k δ))) :
    Disjoint (partY1 n k δ E') (partY2 n k δ E') := by
  rw [Finset.disjoint_left]; intro i h1 h2
  rw [mem_partY1_iff] at h1; rw [mem_partY2_iff] at h2; omega

theorem partY1_union_partY2 {n k δ : ℕ} (hkδ : k ≤ δ) (hδn : δ + 1 ≤ n) (hn : 2 ≤ n)
    (E' : Finset (Sym2 (ExtVert n k δ))) :
    partY1 n k δ E' ∪ partY2 n k δ E' = vertY n k δ := by
  ext i; simp only [Finset.mem_union, mem_partY1_iff, mem_partY2_iff]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hi ↦ ?_⟩
  have hle : ((extGraphA n k δ).deleteEdges (E' : Set _)).degree i ≤ (extGraphA n k δ).degree i :=
    SimpleGraph.degree_le_of_le (SimpleGraph.deleteEdges_le _)
  rw [degree_extGraphA_vertY hkδ hδn hi] at hle
  rcases Nat.eq_or_lt_of_le hle with h | h
  · exact Or.inl ⟨hi, h⟩
  · exact Or.inr ⟨hi, by omega⟩

theorem card_partY1_add_card_partY2 {n k δ : ℕ} (hkδ : k ≤ δ) (hδn : δ + 1 ≤ n) (hn : 2 ≤ n)
    (E' : Finset (Sym2 (ExtVert n k δ))) :
    (partY1 n k δ E').card + (partY2 n k δ E').card = k - 1 := by
  rw [← Finset.card_union_of_disjoint (disjoint_partY1_partY2 hn E'),
    partY1_union_partY2 hkδ hδn hn E', card_vertY]

theorem disjoint_partZ1_partZ2 {n k δ : ℕ} (hk : 2 ≤ k) (hδn : δ + 2 ≤ n)
    (E' : Finset (Sym2 (ExtVert n k δ))) :
    Disjoint (partZ1 n k δ E') (partZ2 n k δ E') := by
  rw [Finset.disjoint_left]; intro i h1 h2
  rw [mem_partZ1_iff] at h1; rw [mem_partZ2_iff] at h2; omega

theorem partZ1_union_partZ2 {n k δ : ℕ} (hk : 2 ≤ k) (hδn : δ + 2 ≤ n)
    (E' : Finset (Sym2 (ExtVert n k δ))) :
    partZ1 n k δ E' ∪ partZ2 n k δ E' = vertZ n k δ := by
  ext i; simp only [Finset.mem_union, mem_partZ1_iff, mem_partZ2_iff]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hi ↦ ?_⟩
  have hle : ((extGraphA n k δ).deleteEdges (E' : Set _)).degree i ≤ (extGraphA n k δ).degree i :=
    SimpleGraph.degree_le_of_le (SimpleGraph.deleteEdges_le _)
  rw [degree_extGraphA_vertZ (by omega) hi] at hle
  rcases Nat.eq_or_lt_of_le hle with h | h
  · exact Or.inl ⟨hi, h⟩
  · exact Or.inr ⟨hi, by omega⟩

theorem card_partZ1_add_card_partZ2 {n k δ : ℕ} (hk : 2 ≤ k) (hδn : δ + 2 ≤ n)
    (E' : Finset (Sym2 (ExtVert n k δ))) :
    (partZ1 n k δ E').card + (partZ2 n k δ E').card = n - δ - 1 := by
  rw [← Finset.card_union_of_disjoint (disjoint_partZ1_partZ2 hk hδn E'),
    partZ1_union_partZ2 hk hδn E', card_vertZ]

end Partitions

/-! ### Neighbor sets, degree drops, and connectivity of `A(n, k, δ) - E'` -/

section DeleteEdgesProperties

/-- Deleting a finite set `E'` of edges decreases a vertex's degree by at most `E'.card`. -/
theorem degree_le_degree_deleteEdges_add_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E' : Finset (Sym2 V)) (v : V)
    [Fintype ((G.deleteEdges (E' : Set (Sym2 V))).neighborSet v)] :
    G.degree v ≤ (G.deleteEdges (E' : Set (Sym2 V))).degree v + E'.card := by
  classical
  have hsub : (G.deleteEdges (E' : Set (Sym2 V))).neighborFinset v ⊆ G.neighborFinset v := by
    intro w hw; rw [mem_neighborFinset] at hw ⊢; exact (deleteEdges_adj.mp hw).1
  have hcard : (G.neighborFinset v \
      (G.deleteEdges (E' : Set (Sym2 V))).neighborFinset v).card ≤ E'.card := by
    refine Finset.card_le_card_of_injOn (fun w ↦ s(v, w)) ?_ ?_
    · intro w hw
      rw [Finset.mem_coe, Finset.mem_sdiff, mem_neighborFinset, mem_neighborFinset,
        deleteEdges_adj] at hw
      by_contra hmem; exact hw.2 ⟨hw.1, hmem⟩
    · intro w₁ _ w₂ _ h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, rfl⟩ | ⟨hvw, rfl⟩ <;> [rfl; exact hvw]
  have hsplit := Finset.card_sdiff_add_card_eq_card hsub
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  omega

/-- Every neighbor of `v` in `(extGraphA n k δ).deleteEdges (E' : Set _)` is also a neighbor
of `v` in `extGraphA n k δ`. -/
theorem neighborFinset_deleteEdges_subset {n k δ : ℕ}
    (E' : Finset (Sym2 (ExtVert n k δ))) (v : ExtVert n k δ) :
    ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).neighborFinset v ⊆
      (extGraphA n k δ).neighborFinset v := by
  intro w hw
  rw [mem_neighborFinset] at hw ⊢
  exact (deleteEdges_adj.mp hw).1

/-- The number of `extGraphA n k δ`-neighbors lost by `v` when deleting `E'` equals the
degree drop `(extGraphA n k δ).degree v - G.degree v`. -/
theorem card_sdiff_neighborFinset_deleteEdges_eq {n k δ : ℕ}
    (E' : Finset (Sym2 (ExtVert n k δ))) (v : ExtVert n k δ) :
    ((extGraphA n k δ).neighborFinset v \
        ((extGraphA n k δ).deleteEdges
          (E' : Set (Sym2 (ExtVert n k δ)))).neighborFinset v).card =
      (extGraphA n k δ).degree v -
        ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).degree v := by
  have hsplit := Finset.card_sdiff_add_card_eq_card (neighborFinset_deleteEdges_subset E' v)
  rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hsplit
  omega

/-- Deleting `E'` removes at most `E'.card` neighbors from any vertex `v` of `extGraphA n k δ`. -/
theorem card_sdiff_neighborFinset_deleteEdges_le {n k δ : ℕ}
    (E' : Finset (Sym2 (ExtVert n k δ))) (v : ExtVert n k δ) :
    ((extGraphA n k δ).neighborFinset v \
        ((extGraphA n k δ).deleteEdges
          (E' : Set (Sym2 (ExtVert n k δ)))).neighborFinset v).card ≤
      E'.card := by
  refine Finset.card_le_card_of_injOn (fun w ↦ s(v, w)) ?_ ?_
  · intro w hw
    rw [Finset.mem_coe, Finset.mem_sdiff, mem_neighborFinset, mem_neighborFinset,
      deleteEdges_adj] at hw
    by_contra hmem
    exact hw.2 ⟨hw.1, hmem⟩
  · intro w₁ _ w₂ _ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨_, rfl⟩ | ⟨hvw, rfl⟩ <;> [rfl; exact hvw]

/-- Every vertex in `partY1 n k δ E'` preserves all its `extGraphA` neighbors in
`(extGraphA n k δ).deleteEdges (E' : Set _)`. -/
theorem neighborFinset_deleteEdges_of_mem_partY1 {n k δ : ℕ} (hkδ : k ≤ δ) (hδn : δ + 1 ≤ n)
    {E' : Finset (Sym2 (ExtVert n k δ))} {i : ExtVert n k δ} (hi : i ∈ partY1 n k δ E') :
    ((extGraphA n k δ).deleteEdges (E' : Set _)).neighborFinset i =
      (extGraphA n k δ).neighborFinset i := by
  rw [mem_partY1_iff] at hi
  apply Finset.eq_of_subset_of_card_le (neighborFinset_deleteEdges_subset E' i)
  rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hi.2,
    degree_extGraphA_vertY hkδ hδn hi.1]

/-- Every vertex in `partY1 n k δ E'` is adjacent to every other vertex of `ExtVert n k δ` in
`(extGraphA n k δ).deleteEdges (E' : Set _)`. -/
theorem adj_deleteEdges_of_mem_partY1 {n k δ : ℕ} (hkδ : k ≤ δ) (hδn : δ + 1 ≤ n)
    {E' : Finset (Sym2 (ExtVert n k δ))} {i j : ExtVert n k δ}
    (hi : i ∈ partY1 n k δ E') (hij : i ≠ j) :
    ((extGraphA n k δ).deleteEdges (E' : Set _)).Adj i j := by
  rw [← mem_neighborFinset, neighborFinset_deleteEdges_of_mem_partY1 hkδ hδn hi,
    mem_neighborFinset]
  obtain ⟨u, rfl⟩ := mem_vertY_iff.mp (partY1_subset_vertY n k δ E' hi)
  rcases j with v | v
  · exact extGraphA_adj_inl.mpr (fun h ↦ hij (congrArg Sum.inl h))
  · exact extGraphA_adj_inl_inr u v

/-- Every vertex in `partZ1 n k δ E'` preserves all its `extGraphA` neighbors in
`(extGraphA n k δ).deleteEdges (E' : Set _)`. -/
theorem neighborFinset_deleteEdges_of_mem_partZ1 {n k δ : ℕ} (hk : 1 ≤ k)
    {E' : Finset (Sym2 (ExtVert n k δ))} {i : ExtVert n k δ} (hi : i ∈ partZ1 n k δ E') :
    ((extGraphA n k δ).deleteEdges (E' : Set _)).neighborFinset i =
      (extGraphA n k δ).neighborFinset i := by
  rw [mem_partZ1_iff] at hi
  apply Finset.eq_of_subset_of_card_le (neighborFinset_deleteEdges_subset E' i)
  rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hi.2,
    degree_extGraphA_vertZ hk hi.1]

/-- Every vertex in `partZ1 n k δ E'` is adjacent in `(extGraphA n k δ).deleteEdges (E' : Set _)`
to every other vertex of `vertYZ n k δ`. -/
theorem adj_deleteEdges_of_mem_partZ1 {n k δ : ℕ} (hk : 1 ≤ k)
    {E' : Finset (Sym2 (ExtVert n k δ))} {i j : ExtVert n k δ}
    (hi : i ∈ partZ1 n k δ E') (hj : j ∈ vertYZ n k δ) (hij : i ≠ j) :
    ((extGraphA n k δ).deleteEdges (E' : Set _)).Adj i j := by
  rw [← mem_neighborFinset, neighborFinset_deleteEdges_of_mem_partZ1 hk hi, mem_neighborFinset]
  obtain ⟨u, rfl⟩ := mem_vertZ_iff.mp (partZ1_subset_vertZ n k δ E' hi)
  rcases mem_vertYZ_iff.mp hj with hjY | hjZ
  · obtain ⟨v, rfl⟩ := mem_vertY_iff.mp hjY
    exact extGraphA_adj_inr_inl (.inr u) v
  · obtain ⟨v, rfl⟩ := mem_vertZ_iff.mp hjZ
    exact extGraphA_adj_inr_inr_inr_inr.mpr
      (fun h ↦ hij (congrArg (fun x : Fin (n - δ - 1) ↦ (Sum.inr (Sum.inr x) : ExtVert n k δ)) h))

/-- For `j ∈ vertZ n k δ`, every neighbor of `j` in
`(extGraphA n k δ).deleteEdges (E' : Set _)` belongs to `vertYZ n k δ`. -/
theorem neighborFinset_deleteEdges_subset_vertYZ_of_mem_vertZ {n k δ : ℕ}
    {E' : Finset (Sym2 (ExtVert n k δ))} {j : ExtVert n k δ} (hj : j ∈ vertZ n k δ) :
    ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).neighborFinset j ⊆
      vertYZ n k δ := by
  intro w hw
  have hwA : w ∈ (extGraphA n k δ).neighborFinset j :=
    neighborFinset_deleteEdges_subset E' j hw
  rw [neighborFinset_extGraphA_vertZ hj, Finset.mem_union, Finset.mem_erase] at hwA
  rcases hwA with ⟨_, hwZ⟩ | hwY
  · exact mem_vertYZ_iff.mpr (Or.inr hwZ)
  · exact mem_vertYZ_iff.mpr (Or.inl hwY)

/-- When `3 ≤ k ≤ δ`, `thresholdOrder k δ ≤ n`, and `E'.card ≤ delThreshold k δ + 1`, the
full-degree part `partZ1 n k δ E'` is nonempty (because `|Z \ Z₁| ≤ 2 * |E'| < |Z|`). -/
theorem partZ1_nonempty {n k δ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ)
    (hn : thresholdOrder k δ ≤ (n : ℤ))
    {E' : Finset (Sym2 (ExtVert n k δ))} (hE' : E'.card ≤ delThreshold k δ + 1) :
    (partZ1 n k δ E').Nonempty := by
  let G := (extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))
  have hsub : vertZ n k δ \ partZ1 n k δ E' ⊆ E'.biUnion Sym2.toFinset := by
    intro z hz
    rw [Finset.mem_sdiff, mem_partZ1_iff] at hz
    have hzZ : z ∈ vertZ n k δ := hz.1
    have hdeg_lt : G.degree z < (extGraphA n k δ).degree z := by
      have hle : G.degree z ≤ (extGraphA n k δ).degree z :=
        SimpleGraph.degree_le_of_le (SimpleGraph.deleteEdges_le _)
      rw [degree_extGraphA_vertZ (by omega) hzZ] at hle ⊢
      have hne : G.degree z ≠ n - δ + k - 3 := fun h ↦ hz.2 ⟨hzZ, h⟩
      omega
    have hns : ¬ (extGraphA n k δ).neighborFinset z ⊆ G.neighborFinset z := by
      intro hs; have := Finset.card_le_card hs
      rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at this; omega
    obtain ⟨w, hwA, hwG⟩ := Finset.not_subset.mp hns
    rw [mem_neighborFinset] at hwA hwG
    have hmemE : s(z, w) ∈ E' := by
      by_contra hnot; exact hwG (deleteEdges_adj.mpr ⟨hwA, hnot⟩)
    exact Finset.mem_biUnion.mpr ⟨s(z, w), hmemE, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left z w)⟩
  have hcard_diff : (vertZ n k δ \ partZ1 n k δ E').card ≤ 2 * E'.card := by
    calc (vertZ n k δ \ partZ1 n k δ E').card
        ≤ (E'.biUnion Sym2.toFinset).card := Finset.card_le_card hsub
      _ ≤ ∑ e ∈ E', e.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ E', 2 := Finset.sum_le_sum fun e _ ↦ by
            induction e using Sym2.ind with | _ a b =>
            rw [Sym2.toFinset_mk_eq]; exact Finset.card_le_two
      _ = 2 * E'.card := by simp [mul_comm]
  have hlt : 2 * E'.card < (vertZ n k δ).card := by
    rw [card_vertZ]
    have hZ := two_mul_floor_add_one_lt_Z hk hkδ hn
    rw [← delThreshold_def] at hZ; omega
  have hs := Finset.card_sdiff_add_card_eq_card (partZ1_subset_vertZ n k δ E')
  exact Finset.card_pos.mp (by omega)

/-- For `E' ⊆ yzEdges n k δ`, every vertex `i ∈ vertX n k δ` preserves all its `extGraphA`
neighbors in `(extGraphA n k δ).deleteEdges (E' : Set _)`. -/
theorem neighborFinset_deleteEdges_of_mem_vertX {n k δ : ℕ}
    {E' : Finset (Sym2 (ExtVert n k δ))} (hsub : E' ⊆ yzEdges n k δ)
    {i : ExtVert n k δ} (hi : i ∈ vertX n k δ) :
    ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).neighborFinset i =
      (extGraphA n k δ).neighborFinset i := by
  ext w
  simp only [mem_neighborFinset, deleteEdges_adj, Finset.mem_coe, and_iff_left_iff_imp]
  intro _ hmem
  exact notMem_vertX_of_mem_yzEdges (hsub hmem) (Sym2.mem_mk_left i w) hi

/-- For `E' ⊆ yzEdges n k δ` and `i ∈ vertX n k δ`, the neighbor set of `i` in
`(extGraphA n k δ).deleteEdges (E' : Set _)` is `(vertX n k δ).erase i ∪ vertY n k δ`. -/
theorem neighborFinset_deleteEdges_vertX {n k δ : ℕ}
    {E' : Finset (Sym2 (ExtVert n k δ))} (hsub : E' ⊆ yzEdges n k δ)
    {i : ExtVert n k δ} (hi : i ∈ vertX n k δ) :
    ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).neighborFinset i =
      (vertX n k δ).erase i ∪ vertY n k δ := by
  rw [neighborFinset_deleteEdges_of_mem_vertX hsub hi, neighborFinset_extGraphA_vertX hi]

/-- For `E' ⊆ yzEdges n k δ`, every vertex in `vertX n k δ` keeps degree `δ` in
`(extGraphA n k δ).deleteEdges (E' : Set _)`. -/
theorem degree_deleteEdges_extGraphA_vertX {n k δ : ℕ} (hk : 1 ≤ k) (hkδ : k ≤ δ)
    {E' : Finset (Sym2 (ExtVert n k δ))} (hsub : E' ⊆ yzEdges n k δ)
    {x : ExtVert n k δ} (hx : x ∈ vertX n k δ) :
    ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).degree x = δ := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_deleteEdges_of_mem_vertX hsub hx,
    card_neighborFinset_eq_degree, degree_extGraphA_vertX hk hkδ hx]

/-- For `3 ≤ k ≤ δ`, `thresholdOrder k δ ≤ n`, `E' ⊆ yzEdges n k δ`, and
`E'.card ≤ delThreshold k δ + 1`, `(extGraphA n k δ).deleteEdges (E' : Set _)` is connected. -/
theorem connected_deleteEdges_extGraphA {n k δ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ)
    (hn : thresholdOrder k δ ≤ (n : ℤ))
    {E' : Finset (Sym2 (ExtVert n k δ))} (hsub : E' ⊆ yzEdges n k δ)
    (hcard : E'.card ≤ delThreshold k δ + 1) :
    ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).Connected := by
  let G := (extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))
  obtain ⟨z₁, hz₁⟩ := partZ1_nonempty hk hkδ hn hcard
  obtain ⟨u₁, hu₁⟩ := mem_vertZ_iff.mp (partZ1_subset_vertZ n k δ E' hz₁)
  have : Nonempty (ExtVert n k δ) := ⟨z₁⟩
  refine (connected_iff G).2 ⟨fun u v ↦ ?_, inferInstance⟩
  have hreach_z₁ : ∀ w : ExtVert n k δ, G.Reachable w z₁ := by
    intro w
    rcases w with w | w | w
    · exact (adj_deleteEdges_of_mem_partZ1 (by omega) hz₁ (by simp) (by simp [hu₁])).symm.reachable
    · have hwy : G.Adj (.inr (.inl w)) (.inl ⟨0, by omega⟩) := by
        rw [deleteEdges_adj]
        refine ⟨extGraphA_adj_inr_inl (.inl w) _, fun hmem ↦ ?_⟩
        exact notMem_vertX_of_mem_yzEdges (hsub hmem) (Sym2.mem_mk_left _ _) (by simp)
      have hyz : G.Adj (.inl ⟨0, by omega⟩) z₁ :=
        (adj_deleteEdges_of_mem_partZ1 (by omega) hz₁ (by simp) (by simp [hu₁])).symm
      exact hwy.reachable.trans hyz.reachable
    · by_cases hEq : (Sum.inr (Sum.inr w) : ExtVert n k δ) = z₁
      · rw [hEq]
      · exact (adj_deleteEdges_of_mem_partZ1 (by omega) hz₁ (by simp)
          (Ne.symm hEq)).symm.reachable
  exact (hreach_z₁ u).trans (hreach_z₁ v).symm

/-- For `3 ≤ k ≤ δ`, `thresholdOrder k δ ≤ n`, `E' ⊆ yzEdges n k δ`, and
`E'.card ≤ delThreshold k δ + 1`, the minimum degree of
`(extGraphA n k δ).deleteEdges (E' : Set _)` is `δ`. -/
theorem minDegree_deleteEdges_extGraphA {n k δ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ)
    (hn : thresholdOrder k δ ≤ (n : ℤ))
    {E' : Finset (Sym2 (ExtVert n k δ))} (hsub : E' ⊆ yzEdges n k δ)
    (hcard : E'.card ≤ delThreshold k δ + 1) :
    ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).minDegree = δ := by
  let G := (extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))
  have hx0 : (Sum.inr (Sum.inl ⟨0, by omega⟩) : ExtVert n k δ) ∈ vertX n k δ := by simp
  have hle : G.minDegree ≤ δ :=
    (G.minDegree_le_degree _).trans_eq (degree_deleteEdges_extGraphA_vertX (by omega) hkδ hsub hx0)
  have : Nonempty (ExtVert n k δ) := ⟨.inr (.inl ⟨0, by omega⟩)⟩
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have hδn : δ + 2 ≤ n := add_two_le_of_thresholdOrder_le hk hkδ hn
  have hZ := two_mul_floor_add_one_lt_Z hk hkδ hn
  rw [← delThreshold_def] at hZ
  have hmul := add_two_add_mul_lt hk hkδ hn
  have h2d : 2 * δ + 2 < n - δ - 2 := by
    have : 2 * (δ + 1) ≤ (δ - k + 2) * (δ + 1) :=
      Nat.mul_le_mul_right (δ + 1) (by omega : 2 ≤ δ - k + 2)
    omega
  have hge : δ ≤ G.degree v := by
    rcases v with u | u | u
    · have hdeg : (extGraphA n k δ).degree (.inl u) ≤ G.degree (.inl u) + E'.card :=
        degree_le_degree_deleteEdges_add_card (extGraphA n k δ) E' (.inl u)
      rw [degree_extGraphA_vertY (by omega) (by omega) (mem_vertY_iff.mpr ⟨u, rfl⟩)] at hdeg
      omega
    · rw [degree_deleteEdges_extGraphA_vertX (by omega) hkδ hsub (mem_vertX_iff.mpr ⟨u, rfl⟩)]
    · have hdeg : (extGraphA n k δ).degree (.inr (.inr u)) ≤
          G.degree (.inr (.inr u)) + E'.card :=
        degree_le_degree_deleteEdges_add_card (extGraphA n k δ) E' (.inr (.inr u))
      rw [degree_extGraphA_vertZ (by omega) (mem_vertZ_iff.mpr ⟨u, rfl⟩)] at hdeg
      omega
  exact le_antisymm hle (hv.symm ▸ hge)

/-- Every edge-deleted subgraph of `extGraphA n k δ` fails to be `k`-vertex-connected whenever
`1 ≤ k` and `δ + 2 ≤ n`. -/
theorem not_isVertexConnected_deleteEdges_extGraphA {n k δ : ℕ} (hk : 1 ≤ k) (hδn : δ + 2 ≤ n)
    (E' : Finset (Sym2 (ExtVert n k δ))) :
    ¬ ((extGraphA n k δ).deleteEdges (E' : Set (Sym2 (ExtVert n k δ)))).IsVertexConnected k :=
  fun hconn ↦ not_isVertexConnected_extGraphA hk hδn (hconn.mono (SimpleGraph.deleteEdges_le _))

/-- Every graph in `InFamilyA1 n k δ` is connected (when `3 ≤ k ≤ δ` and
`thresholdOrder k δ ≤ n`). -/
theorem InFamilyA1.connected {n k δ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ)
    (hn : thresholdOrder k δ ≤ (n : ℤ)) {V : Type*} {G : SimpleGraph V}
    (hG : InFamilyA1 n k δ G) : G.Connected := by
  obtain ⟨E', hsub, hcard, ⟨e⟩⟩ := (inFamilyA1_iff n k δ G).mp hG
  exact e.connected_iff.mpr (connected_deleteEdges_extGraphA hk hkδ hn hsub (by omega))

/-- Every graph in `InFamilyA1 n k δ` has minimum degree `δ`
(for `3 ≤ k ≤ δ` and `thresholdOrder k δ ≤ n`). -/
theorem InFamilyA1.minDegree_eq {n k δ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ)
    (hn : thresholdOrder k δ ≤ (n : ℤ)) {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : InFamilyA1 n k δ G) : G.minDegree = δ := by
  obtain ⟨E', hsub, hcard, ⟨e⟩⟩ := (inFamilyA1_iff n k δ G).mp hG
  rw [e.minDegree_eq]
  exact minDegree_deleteEdges_extGraphA hk hkδ hn hsub (by omega)

/-- Every graph in `InFamilyA1 n k δ` fails to be `k`-vertex-connected
(for `1 ≤ k` and `δ + 2 ≤ n`). -/
theorem InFamilyA1.not_isVertexConnected {n k δ : ℕ} (hk : 1 ≤ k) (hδn : δ + 2 ≤ n)
    {V : Type*} {G : SimpleGraph V} (hG : InFamilyA1 n k δ G) : ¬ G.IsVertexConnected k := by
  obtain ⟨E', _, _, ⟨e⟩⟩ := (inFamilyA1_iff n k δ G).mp hG
  rw [← e.isVertexConnected_iff]
  exact not_isVertexConnected_deleteEdges_extGraphA hk hδn E'

/-- Every graph in `InFamilyA2 n k δ` is connected (when `3 ≤ k ≤ δ` and
`thresholdOrder k δ ≤ n`). -/
theorem InFamilyA2.connected {n k δ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ)
    (hn : thresholdOrder k δ ≤ (n : ℤ)) {V : Type*} {G : SimpleGraph V}
    (hG : InFamilyA2 n k δ G) : G.Connected := by
  obtain ⟨E', hsub, hcard, ⟨e⟩⟩ := (inFamilyA2_iff n k δ G).mp hG
  exact e.connected_iff.mpr (connected_deleteEdges_extGraphA hk hkδ hn hsub (by omega))

/-- Every graph in `InFamilyA2 n k δ` has minimum degree `δ`
(for `3 ≤ k ≤ δ` and `thresholdOrder k δ ≤ n`). -/
theorem InFamilyA2.minDegree_eq {n k δ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ)
    (hn : thresholdOrder k δ ≤ (n : ℤ)) {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : InFamilyA2 n k δ G) : G.minDegree = δ := by
  obtain ⟨E', hsub, hcard, ⟨e⟩⟩ := (inFamilyA2_iff n k δ G).mp hG
  rw [e.minDegree_eq]
  exact minDegree_deleteEdges_extGraphA hk hkδ hn hsub (by omega)

/-- Every graph in `InFamilyA2 n k δ` fails to be `k`-vertex-connected
(for `1 ≤ k` and `δ + 2 ≤ n`). -/
theorem InFamilyA2.not_isVertexConnected {n k δ : ℕ} (hk : 1 ≤ k) (hδn : δ + 2 ≤ n)
    {V : Type*} {G : SimpleGraph V} (hG : InFamilyA2 n k δ G) : ¬ G.IsVertexConnected k := by
  obtain ⟨E', _, _, ⟨e⟩⟩ := (inFamilyA2_iff n k δ G).mp hG
  rw [← e.isVertexConnected_iff]
  exact not_isVertexConnected_deleteEdges_extGraphA hk hδn E'

end DeleteEdgesProperties

end Papers.arxiv_2109_07656
