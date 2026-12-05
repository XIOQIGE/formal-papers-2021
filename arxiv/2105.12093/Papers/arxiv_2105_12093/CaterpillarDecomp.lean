module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svein Høgemo, Benjamin Bergougnoux, Ulrik
   Brandes, Christophe Paul, Jan Arne Telle, "On Dasgupta's hierarchical clustering objective
   and its relation to other graph parameters", arXiv:2105.12093,
   https://arxiv.org/abs/2105.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12093.Defs
public import Papers.arxiv_2105_12093.PartitionTreeDefs
public import Papers.arxiv_2105_12093.PartitionTrees
public import Papers.arxiv_2105_12093.TreeStructure
public import Papers.arxiv_2105_12093.TreeVPT
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Caterpillar Star-Chain Decomposition and DP Recurrences

This module establishes the star-chain decomposition of caterpillars (`main.tex:559-569`, `594`)
and proves the exact dynamic programming recurrences for both `DC-value` (`thm:caterpillar`) and
`VPT-sum` (`main.tex:594`) on all sub-caterpillars.

## Main definitions

* `spineVertexAt`: the `i`-th spine vertex of a caterpillar under a spine-path isomorphism `φ`.
* `starCluster`: the `i`-th star cluster `X_i` consisting of spine vertex `x_i` and all leaves of
  `G` adjacent to `x_i`.
* `subCat`: vertex set of the sub-caterpillar `(X_a, …, X_b)`.
* `starSizeList`: list `[|X_0|, …, |X_{p-1}|]` of spine star sizes.

## Main results

* `dcValue_caterpillar_recurrence`: exact interval DP recurrence `DC[a, b]` (`main.tex:563-565`)
  for sub-caterpillars of any caterpillar `G`.
* `vptSum_caterpillar_recurrence`: exact interval DP recurrence for `VPT-sum` on sub-caterpillars
  (`main.tex:594`).
-/

public section

namespace Papers.arxiv_2105_12093

open SimpleGraph

universe u

/-! ### Auxiliary Helpers -/

private lemma card_coe_set_finset {V : Type u} (S : Finset V) :
    Fintype.card (S : Set V) = S.card := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_coe), Fintype.card_coe]

private lemma inf'_add_right {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℕ) (c : ℕ) :
    s.inf' hs f + c = s.inf' hs (fun x => f x + c) := by
  apply le_antisymm
  · refine Finset.le_inf' hs _ fun x hx => Nat.add_le_add_right (Finset.inf'_le f hx) c
  · obtain ⟨x, hx, hmin⟩ := Finset.exists_mem_eq_inf' hs f
    rw [hmin]
    exact Finset.inf'_le (fun y => f y + c) hx

/-- In a star graph, deleting any edge achieves the exact `dcValue` recursion step. -/
private theorem dcValue_eq_add_components_of_isStar {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hstar : IsStar G) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    have : Fintype (G.deleteEdges {e}).ConnectedComponent := fintypeConnectedComponent _
    dcValue G = Fintype.card V + ∑ C : (G.deleteEdges {e}).ConnectedComponent,
      (have : Fintype C := by classical exact Fintype.ofFinite _
       dcValue C.toSimpleGraph) := by
  classical
  rcases isStar_iff.mp hstar with ⟨c, rfl⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab := SimpleGraph.starGraph_adj.mp he
    have hex : ∃ v : V, v ≠ c ∧ s(a, b) = s(c, v) := by
      rcases hab.2 with rfl | rfl
      · exact ⟨b, hab.1.symm, rfl⟩
      · exact ⟨a, hab.1, Sym2.eq_swap⟩
    rcases hex with ⟨v, hvc, hse⟩
    rw [hse]
    set H := (SimpleGraph.starGraph c).deleteEdges {s(c, v)}
    let _ : Fintype H.ConnectedComponent := fintypeConnectedComponent _
    let C_v := H.connectedComponentMk v
    let C_c := H.connectedComponentMk c
    have hCv_only : ∀ w : V, H.connectedComponentMk w = C_v ↔ w = v := by
      intro w
      refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
      obtain ⟨p⟩ := ConnectedComponent.exact h
      have hno : ∀ x : V, ¬ H.Adj v x := fun x hx => by
        rw [deleteEdges_adj, SimpleGraph.starGraph_adj, Set.mem_singleton_iff] at hx
        rcases hx.1.2 with h1 | rfl
        · exact hvc h1
        · exact hx.2 Sym2.eq_swap
      cases p.reverse with
      | nil => rfl
      | @cons _ z _ hvz _ => exact absurd hvz (hno z)
    have hCc_supp : ∀ w : V, w ≠ v → H.connectedComponentMk w = C_c := by
      intro w hwv
      by_cases hwc : w = c
      · subst hwc; rfl
      · apply ConnectedComponent.sound
        refine (?_ : H.Adj w c).reachable
        rw [deleteEdges_adj, SimpleGraph.starGraph_adj, Set.mem_singleton_iff]
        refine ⟨⟨hwc, Or.inr rfl⟩, fun heq => ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hwc h1
        · exact hwv h1
    have hne_comp : C_v ≠ C_c := fun h => hvc ((hCv_only c).mp h.symm).symm
    have huniv : (Finset.univ : Finset H.ConnectedComponent) = {C_v, C_c} := by
      ext C
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      refine C.ind fun w => ?_
      by_cases hwv : w = v
      · exact Or.inl (hwv ▸ rfl)
      · exact Or.inr (hCc_supp w hwv)
    change dcValue (SimpleGraph.starGraph c) =
      Fintype.card V + ∑ C : H.ConnectedComponent,
        (have : Fintype C := Fintype.ofFinite _; dcValue C.toSimpleGraph)
    rw [huniv, Finset.sum_pair hne_comp]
    let _ : Fintype C_v := Fintype.ofFinite _
    let _ : Fintype C_c := Fintype.ofFinite _
    have hCv_star : IsStar C_v.toSimpleGraph := by
      refine isStar_iff.mpr ⟨⟨v, rfl⟩, ?_⟩
      ext x y
      have hx : x.1 = v := (hCv_only x.1).mp x.2
      have hy : y.1 = v := (hCv_only y.1).mp y.2
      have hxy : x = y := Subtype.ext (hx.trans hy.symm)
      subst hxy
      simp
    have hCc_star : IsStar C_c.toSimpleGraph := by
      refine isStar_iff.mpr ⟨⟨c, rfl⟩, ?_⟩
      ext x y
      change H.Adj x.1 y.1 ↔ _
      rw [deleteEdges_adj, SimpleGraph.starGraph_adj, SimpleGraph.starGraph_adj,
        Set.mem_singleton_iff]
      have hx_ne : x.1 ≠ v := fun h => by
        have hx : H.connectedComponentMk x.1 = C_c := x.2
        rw [h] at hx; exact hne_comp hx
      have hy_ne : y.1 ≠ v := fun h => by
        have hy : H.connectedComponentMk y.1 = C_c := y.2
        rw [h] at hy; exact hne_comp hy
      constructor
      · rintro ⟨⟨hne, h1 | h1⟩, _⟩
        · exact ⟨fun h => hne (congrArg Subtype.val h), Or.inl (Subtype.ext h1)⟩
        · exact ⟨fun h => hne (congrArg Subtype.val h), Or.inr (Subtype.ext h1)⟩
      · rintro ⟨hne, h1 | h1⟩
        · refine ⟨⟨fun h => hne (Subtype.ext h), Or.inl (congrArg Subtype.val h1)⟩, fun heq => ?_⟩
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact hy_ne h
          · exact hx_ne h
        · refine ⟨⟨fun h => hne (Subtype.ext h), Or.inr (congrArg Subtype.val h1)⟩, fun heq => ?_⟩
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
          · exact hy_ne h
          · exact hx_ne h
    have hCv_card : Fintype.card C_v = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨v, rfl⟩, fun x => Subtype.ext ((hCv_only x.1).mp x.2)⟩
    have hCc_card : Fintype.card C_c = Fintype.card V - 1 := by
      have hbij : Fintype.card C_c = (Finset.univ.erase v).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x _
          refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
          have hx : H.connectedComponentMk x.1 = C_c := x.2
          rw [h] at hx; exact hne_comp hx
        · intro a _ b _ h; exact Subtype.ext h
        · intro w hw
          exact ⟨⟨w, hCc_supp w (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have hV2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨v, c, hvc⟩
    change dcValue (SimpleGraph.starGraph c) =
      Fintype.card V + (dcValue C_v.toSimpleGraph + dcValue C_c.toSimpleGraph)
    rw [dcValue_of_isStar (isStar_iff.mpr ⟨c, rfl⟩), dcValue_of_isStar hCv_star,
      dcValue_of_isStar hCc_star, hCv_card, hCc_card]
    set m := Fintype.card V - 1
    have hV_eq : Fintype.card V = m + 1 := by omega
    rw [hV_eq]
    have hdiv1 : 2 ∣ m * (m + 1) := by
      simpa [Nat.mul_comm] using (Nat.even_mul_succ_self m).two_dvd
    have hdiv2 : 2 ∣ (m + 1) * (m + 2) := by
      simpa [Nat.mul_comm] using (Nat.even_mul_succ_self (m + 1)).two_dvd
    have h1 := Nat.mul_div_cancel' hdiv1
    have h2 := Nat.mul_div_cancel' hdiv2
    have hge1 : 1 ≤ m * (m + 1) / 2 := by
      have hm1 : 1 ≤ m := by omega
      have : 2 ≤ m * (m + 1) := by nlinarith
      omega
    have halg : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
    have h2' : 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 1 + 1) := h2
    omega

/-! ### Caterpillar Star-Chain Decomposition -/

section CaterpillarDecomp

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The `i`-th spine vertex of a caterpillar under a spine-path isomorphism `φ`. -/
noncomputable def spineVertexAt {p : ℕ} (φ : spineTree G ≃g pathGraph p) (i : Fin p) : V :=
  (φ.symm i).1

/-- The `i`-th star cluster `X_i` consisting of spine vertex `x_i` together with all leaves of `G`
adjacent to `x_i`. -/
noncomputable def starCluster {p : ℕ} (G : SimpleGraph V) (φ : spineTree G ≃g pathGraph p)
    (i : Fin p) : Finset V := by
  classical
  exact insert (spineVertexAt φ i) ((treeLeaves G).filter fun v => G.Adj v (spineVertexAt φ i))

/-- Vertex set of the sub-caterpillar `(X_a, …, X_b)` for `0 ≤ a ≤ b < p`. -/
noncomputable def subCat {p : ℕ} (G : SimpleGraph V) (φ : spineTree G ≃g pathGraph p)
    (a b : ℕ) : Finset V := by
  classical
  exact (Finset.Icc a b).biUnion fun m =>
    if h : m < p then starCluster G φ ⟨m, h⟩ else ∅

/-- Spine star size list `[|X_0|, …, |X_{p-1}|]` for a spine-path isomorphism `φ`. -/
noncomputable def starSizeList {p : ℕ} (G : SimpleGraph V) (φ : spineTree G ≃g pathGraph p) :
    List ℕ :=
  List.ofFn fun i : Fin p => (starCluster G φ i).card

/-- The star-size list has length equal to the number of spine vertices `p`. -/
@[simp] theorem starSizeList_length {p : ℕ} (φ : spineTree G ≃g pathGraph p) :
    (starSizeList G φ).length = p :=
  List.length_ofFn

/-- For `m < p`, the `m`-th entry of `starSizeList G φ` is the cardinality of `starCluster`. -/
theorem starSizeList_getD {p : ℕ} (φ : spineTree G ≃g pathGraph p) {m : ℕ} (hm : m < p) :
    (starSizeList G φ).getD m 0 = (starCluster G φ ⟨m, hm⟩).card := by
  simp only [starSizeList]
  rw [List.getD_eq_getElem _ _ (by simp [hm]), List.getElem_ofFn]

private lemma spineVertexAt_mem_spineVertices {p : ℕ} (φ : spineTree G ≃g pathGraph p)
    (i : Fin p) : spineVertexAt φ i ∈ spineVertices G :=
  (φ.symm i).2

private lemma spineVertexAt_inj {p : ℕ} (φ : spineTree G ≃g pathGraph p) :
    Function.Injective (spineVertexAt φ) := fun _ _ h =>
  φ.symm.injective (Subtype.ext h)

private lemma spineVertexAt_adj_iff {p : ℕ} (φ : spineTree G ≃g pathGraph p) (i j : Fin p) :
    G.Adj (spineVertexAt φ i) (spineVertexAt φ j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
  unfold spineVertexAt
  rw [← spineTree_adj, φ.symm.map_rel_iff, pathGraph_adj]

private lemma mem_starCluster_iff {p : ℕ} (φ : spineTree G ≃g pathGraph p) (i : Fin p) (v : V) :
    v ∈ starCluster G φ i ↔
      v = spineVertexAt φ i ∨ (v ∈ treeLeaves G ∧ G.Adj v (spineVertexAt φ i)) := by
  classical
  simp [starCluster]

private lemma starCluster_disjoint {p : ℕ} (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V)
    (φ : spineTree G ≃g pathGraph p) {i j : Fin p} (hij : i ≠ j) :
    Disjoint (starCluster G φ i) (starCluster G φ j) := by
  classical
  rw [Finset.disjoint_left]
  intro v hvi hvj
  rw [mem_starCluster_iff] at hvi hvj
  rcases hvi with rfl | ⟨hvL, hvi⟩ <;> rcases hvj with hvj | ⟨hvjL, hvj⟩
  · exact hij (spineVertexAt_inj φ hvj)
  · exact (mem_spineVertices_iff.mp (spineVertexAt_mem_spineVertices φ i)) hvjL
  · exact (mem_spineVertices_iff.mp (spineVertexAt_mem_spineVertices φ j)) (hvj ▸ hvL)
  · obtain ⟨u, _, hv_only, _, _⟩ := exists_unique_spine_neighbor_of_mem_treeLeaves hTree hcard hvL
    exact hij (spineVertexAt_inj φ ((hv_only _ hvi).trans (hv_only _ hvj).symm))

private lemma exists_unique_starCluster {p : ℕ} (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V)
    (φ : spineTree G ≃g pathGraph p) (v : V) :
    ∃! i : Fin p, v ∈ starCluster G φ i := by
  classical
  by_cases hv : v ∈ treeLeaves G
  · obtain ⟨u, huv, _, _, hu_sp⟩ := exists_unique_spine_neighbor_of_mem_treeLeaves hTree hcard hv
    let i := φ ⟨u, hu_sp⟩
    have hi : spineVertexAt φ i = u := congrArg Subtype.val (φ.symm_apply_apply ⟨u, hu_sp⟩)
    refine ⟨i, (mem_starCluster_iff φ i v).mpr (Or.inr ⟨hv, hi ▸ huv.symm⟩), fun j hj => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (starCluster_disjoint hTree hcard φ hne) hj
      ((mem_starCluster_iff φ i v).mpr (Or.inr ⟨hv, hi ▸ huv.symm⟩))
  · have hv_sp : v ∈ spineVertices G := mem_spineVertices_iff.mpr hv
    let i := φ ⟨v, hv_sp⟩
    have hi : spineVertexAt φ i = v := congrArg Subtype.val (φ.symm_apply_apply ⟨v, hv_sp⟩)
    refine ⟨i, (mem_starCluster_iff φ i v).mpr (Or.inl hi.symm), fun j hj => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (starCluster_disjoint hTree hcard φ hne) hj
      ((mem_starCluster_iff φ i v).mpr (Or.inl hi.symm))

private lemma adj_between_starClusters {p : ℕ} (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V)
    (φ : spineTree G ≃g pathGraph p) {i j : Fin p} (hij : i ≠ j)
    {u v : V} (hu : u ∈ starCluster G φ i) (hv : v ∈ starCluster G φ j) (huv : G.Adj u v) :
    u = spineVertexAt φ i ∧ v = spineVertexAt φ j ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by
  classical
  rw [mem_starCluster_iff] at hu hv
  rcases hu with rfl | ⟨huL, hu_adj⟩
  · rcases hv with rfl | ⟨hvL, hv_adj⟩
    · exact ⟨rfl, rfl, (spineVertexAt_adj_iff φ i j).mp huv⟩
    · obtain ⟨w, _, hw_only, _, _⟩ := exists_unique_spine_neighbor_of_mem_treeLeaves hTree hcard hvL
      exact absurd (spineVertexAt_inj φ ((hw_only _ huv.symm).trans (hw_only _ hv_adj).symm)) hij
  · obtain ⟨w, _, hw_only, _, _⟩ := exists_unique_spine_neighbor_of_mem_treeLeaves hTree hcard huL
    have hv_eq : v = spineVertexAt φ i := (hw_only _ huv).trans (hw_only _ hu_adj).symm
    rcases hv with hv_sp | ⟨hvL, _⟩
    · exact absurd (spineVertexAt_inj φ (hv_eq.symm.trans hv_sp)) hij
    · exact absurd (hv_eq ▸ hvL) (mem_spineVertices_iff.mp (spineVertexAt_mem_spineVertices φ i))

/-- Each star cluster `X_i` induces a star graph centered at `x_i`. -/
theorem starCluster_isStar {p : ℕ} (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V)
    (φ : spineTree G ≃g pathGraph p) (i : Fin p) :
    IsStar (G.induce (starCluster G φ i : Set V)) := by
  classical
  let c : {v : V // v ∈ (starCluster G φ i : Set V)} :=
    ⟨spineVertexAt φ i, (mem_starCluster_iff φ i _).mpr (Or.inl rfl)⟩
  refine isStar_iff.mpr ⟨c, ?_⟩
  ext x y
  change G.Adj x.1 y.1 ↔ (SimpleGraph.starGraph c).Adj x y
  rw [SimpleGraph.starGraph_adj]
  have hx := (mem_starCluster_iff φ i x.1).mp x.2
  have hy := (mem_starCluster_iff φ i y.1).mp y.2
  constructor
  · intro hxy
    refine ⟨fun h => hxy.ne (congrArg Subtype.val h), ?_⟩
    rcases hx with hx0 | ⟨hxL, _⟩
    · exact Or.inl (Subtype.ext hx0)
    · rcases hy with hy0 | ⟨hyL, _⟩
      · exact Or.inr (Subtype.ext hy0)
      · obtain ⟨w, _, hw_only, _, hw_sp⟩ :=
          exists_unique_spine_neighbor_of_mem_treeLeaves hTree hcard hxL
        have : y.1 = w := hw_only y.1 hxy
        exact absurd (this ▸ hyL) (mem_spineVertices_iff.mp hw_sp)
  · rintro ⟨hne, rfl | rfl⟩
    · rcases hy with hy0 | ⟨_, hy_adj⟩
      · exact absurd (Subtype.ext hy0.symm) hne
      · exact hy_adj.symm
    · rcases hx with hx0 | ⟨_, hx_adj⟩
      · exact absurd (Subtype.ext hx0) hne
      · exact hx_adj

/-- The cardinality of `subCat G φ a b` equals the interval sum of star cluster sizes. -/
theorem subCat_card {p : ℕ} (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V)
    (φ : spineTree G ≃g pathGraph p) {a b : ℕ} (hb : b < p) :
    (subCat G φ a b).card =
      ∑ m ∈ Finset.Icc a b, (starSizeList G φ).getD m 0 := by
  classical
  unfold subCat
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hmp : m < p := lt_of_le_of_lt (Finset.mem_Icc.mp hm).2 hb
    simp only [hmp, ↓reduceDIte, starSizeList]
    rw [List.getD_eq_getElem _ _ (by simp [hmp]), List.getElem_ofFn]
  · intro m₁ hm₁ m₂ hm₂ hne
    have h1 : m₁ < p := lt_of_le_of_lt (Finset.mem_Icc.mp hm₁).2 hb
    have h2 : m₂ < p := lt_of_le_of_lt (Finset.mem_Icc.mp hm₂).2 hb
    change Disjoint (if h : m₁ < p then starCluster G φ ⟨m₁, h⟩ else ∅)
      (if h : m₂ < p then starCluster G φ ⟨m₂, h⟩ else ∅)
    split_ifs
    exact starCluster_disjoint hTree hcard φ (fun h => hne (congrArg Fin.val h))

/-- The full sub-caterpillar `subCat G φ 0 (p - 1)` covers every vertex of `G`. -/
theorem subCat_eq_univ {p : ℕ} (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V)
    (φ : spineTree G ≃g pathGraph p) (hp : 0 < p) :
    subCat G φ 0 (p - 1) = Finset.univ := by
  classical
  ext v
  simp only [subCat, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_univ, iff_true]
  obtain ⟨i, hi, _⟩ := exists_unique_starCluster hTree hcard φ v
  exact ⟨i.1, ⟨Nat.zero_le _, by omega⟩, by simp [i.2, hi]⟩

/-- Diagonal sub-caterpillars equal single star clusters. -/
theorem subCat_diag {p : ℕ} (φ : spineTree G ≃g pathGraph p) (i : Fin p) :
    subCat G φ i.1 i.1 = starCluster G φ i := by
  classical
  ext v
  simp [subCat, i.2]

/-- Every non-empty sub-caterpillar `subCat G φ a b` (`a ≤ b < p`) induces a connected subgraph. -/
theorem subCat_connected {p : ℕ} (φ : spineTree G ≃g pathGraph p) {a b : ℕ}
    (hab : a ≤ b) (hb : b < p) :
    (G.induce (subCat G φ a b : Set V)).Connected := by
  classical
  have hmem_sp : ∀ m (hm : m ∈ Finset.Icc a b),
      spineVertexAt φ ⟨m, lt_of_le_of_lt (Finset.mem_Icc.mp hm).2 hb⟩ ∈ subCat G φ a b := by
    intro m hm
    have hmp : m < p := lt_of_le_of_lt (Finset.mem_Icc.mp hm).2 hb
    refine Finset.mem_biUnion.mpr ⟨m, hm, ?_⟩
    simp [hmp, mem_starCluster_iff]
  have ha_sp : spineVertexAt φ ⟨a, lt_of_le_of_lt hab hb⟩ ∈ subCat G φ a b :=
    hmem_sp a (Finset.left_mem_Icc.mpr hab)
  have hreach_sp : ∀ m (hm : m ∈ Finset.Icc a b),
      (G.induce (subCat G φ a b : Set V)).Reachable
        ⟨spineVertexAt φ ⟨a, lt_of_le_of_lt hab hb⟩, ha_sp⟩
        ⟨spineVertexAt φ ⟨m, lt_of_le_of_lt (Finset.mem_Icc.mp hm).2 hb⟩, hmem_sp m hm⟩ := by
    intro m hm
    have ham := (Finset.mem_Icc.mp hm).1
    have hmb := (Finset.mem_Icc.mp hm).2
    induction m with
    | zero =>
      have : a = 0 := by omega
      subst this; exact Reachable.refl _
    | succ k ih =>
      by_cases hak : a ≤ k
      · have hk_mem : k ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hak, by omega⟩
        have hstep : (G.induce (subCat G φ a b : Set V)).Adj
            ⟨spineVertexAt φ ⟨k, by omega⟩, hmem_sp k hk_mem⟩
            ⟨spineVertexAt φ ⟨k + 1, by omega⟩, hmem_sp (k + 1) hm⟩ :=
          (spineVertexAt_adj_iff φ ⟨k, by omega⟩ ⟨k + 1, by omega⟩).mpr (Or.inl rfl)
        exact (ih hk_mem hak (by omega)).trans hstep.reachable
      · have : a = k + 1 := by omega
        subst this; exact Reachable.refl _
  refine
    { preconnected := fun x y => ?_
      nonempty := ⟨⟨spineVertexAt φ ⟨a, lt_of_le_of_lt hab hb⟩, ha_sp⟩⟩ }
  have hto_a : ∀ z : {v : V // v ∈ (subCat G φ a b : Set V)},
      (G.induce (subCat G φ a b : Set V)).Reachable
        ⟨spineVertexAt φ ⟨a, lt_of_le_of_lt hab hb⟩, ha_sp⟩ z := by
    intro z
    have hz := z.2
    simp only [Finset.mem_coe, subCat, Finset.mem_biUnion] at hz
    rcases hz with ⟨m, hm, hzm⟩
    have hmp : m < p := lt_of_le_of_lt (Finset.mem_Icc.mp hm).2 hb
    simp only [hmp, ↓reduceDIte, mem_starCluster_iff] at hzm
    rcases hzm with hzm | ⟨_, hadj⟩
    · have : z = ⟨spineVertexAt φ ⟨m, hmp⟩, hmem_sp m hm⟩ := Subtype.ext hzm
      exact this ▸ hreach_sp m hm
    · have hstep : (G.induce (subCat G φ a b : Set V)).Adj
          ⟨spineVertexAt φ ⟨m, hmp⟩, hmem_sp m hm⟩ z := hadj.symm
      exact (hreach_sp m hm).trans hstep.reachable
  exact (hto_a x).symm.trans (hto_a y)

/-- Splitting `subCat G φ a b` by deleting spine edge `s(x_k, x_{k+1})` (`a ≤ k < b`) yields
precisely two connected components isomorphic to `subCat G φ a k` and `subCat G φ (k + 1) b`. -/
private theorem subCat_delete_spineEdge_sum {p : ℕ} (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V)
    (φ : spineTree G ≃g pathGraph p) {a b k : ℕ} (hak : a ≤ k) (hkb : k < b) (hb : b < p) :
    let H := G.induce (subCat G φ a b : Set V)
    let xk : {v : V // v ∈ (subCat G φ a b : Set V)} :=
      ⟨spineVertexAt φ ⟨k, by omega⟩, by
        classical
        refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_Icc.mpr ⟨hak, by omega⟩, ?_⟩)
        simp [show k < p by omega, mem_starCluster_iff]⟩
    let xk1 : {v : V // v ∈ (subCat G φ a b : Set V)} :=
      ⟨spineVertexAt φ ⟨k + 1, by omega⟩, by
        classical
        refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, hkb⟩, ?_⟩)
        simp [show k + 1 < p by omega, mem_starCluster_iff]⟩
    have : Fintype (H.deleteEdges {s(xk, xk1)}).ConnectedComponent := fintypeConnectedComponent _
    (∑ C : (H.deleteEdges {s(xk, xk1)}).ConnectedComponent,
      (have : Fintype C := by classical exact Fintype.ofFinite _
       dcValue C.toSimpleGraph)) =
      dcValue (G.induce (subCat G φ a k : Set V)) +
        dcValue (G.induce (subCat G φ (k + 1) b : Set V)) := by
  classical
  intro H xk xk1
  let _ : Fintype (H.deleteEdges {s(xk, xk1)}).ConnectedComponent := fintypeConnectedComponent _
  let H' := H.deleteEdges {s(xk, xk1)}
  let L := subCat G φ a k
  let R := subCat G φ (k + 1) b
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro v hvL hvR
    simp only [L, R, subCat, Finset.mem_biUnion] at hvL hvR
    rcases hvL with ⟨m₁, hm₁, hv₁⟩
    rcases hvR with ⟨m₂, hm₂, hv₂⟩
    have h1 : m₁ < p := lt_of_le_of_lt (Finset.mem_Icc.mp hm₁).2 (by omega)
    have h2 : m₂ < p := lt_of_le_of_lt (Finset.mem_Icc.mp hm₂).2 hb
    simp only [h1, ↓reduceDIte] at hv₁
    simp only [h2, ↓reduceDIte] at hv₂
    have hne : (⟨m₁, h1⟩ : Fin p) ≠ ⟨m₂, h2⟩ := fun h => by
      have hv := congrArg Fin.val h
      dsimp only at hv
      have := (Finset.mem_Icc.mp hm₁).2
      have := (Finset.mem_Icc.mp hm₂).1
      omega
    exact Finset.disjoint_left.mp (starCluster_disjoint hTree hcard φ hne) hv₁ hv₂
  have hcov : L ∪ R = subCat G φ a b := by
    ext v
    simp only [L, R, Finset.mem_union, subCat, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro (⟨m, ⟨h1, h2⟩, hv⟩ | ⟨m, ⟨h1, h2⟩, hv⟩)
      · exact ⟨m, ⟨h1, by omega⟩, hv⟩
      · exact ⟨m, ⟨by omega, h2⟩, hv⟩
    · rintro ⟨m, ⟨h1, h2⟩, hv⟩
      by_cases hmk : m ≤ k
      · exact Or.inl ⟨m, ⟨h1, hmk⟩, hv⟩
      · exact Or.inr ⟨m, ⟨by omega, h2⟩, hv⟩
  have hmem_LR : ∀ v : V, v ∈ (subCat G φ a b : Set V) ↔ v ∈ L ∨ v ∈ R := fun v => by
    rw [Finset.mem_coe, ← hcov, Finset.mem_union]
  have hno_cross : ∀ (x y : {v : V // v ∈ (subCat G φ a b : Set V)}),
      x.1 ∈ L → y.1 ∈ R → ¬ H'.Adj x y := by
    intro x y hxL hyR hadj
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj
    simp only [L, R, subCat, Finset.mem_biUnion] at hxL hyR
    rcases hxL with ⟨m₁, hm₁, hx₁⟩
    rcases hyR with ⟨m₂, hm₂, hy₂⟩
    have h1 : m₁ < p := lt_of_le_of_lt (Finset.mem_Icc.mp hm₁).2 (by omega)
    have h2 : m₂ < p := lt_of_le_of_lt (Finset.mem_Icc.mp hm₂).2 hb
    simp only [h1, ↓reduceDIte] at hx₁
    simp only [h2, ↓reduceDIte] at hy₂
    have hne : (⟨m₁, h1⟩ : Fin p) ≠ ⟨m₂, h2⟩ := fun h => by
      have hv := congrArg Fin.val h
      dsimp only at hv
      have := (Finset.mem_Icc.mp hm₁).2
      have := (Finset.mem_Icc.mp hm₂).1
      omega
    obtain ⟨hxe, hye, hstep⟩ := adj_between_starClusters hTree hcard φ hne hx₁ hy₂ hadj.1
    dsimp only at hstep
    have h1le := (Finset.mem_Icc.mp hm₁).2
    have h2ge := (Finset.mem_Icc.mp hm₂).1
    have hm1 : m₁ = k := by omega
    have hm2 : m₂ = k + 1 := by omega
    have hx_eq : x = xk := Subtype.ext (by subst hm1; exact hxe)
    have hy_eq : y = xk1 := Subtype.ext (by subst hm2; exact hye)
    exact hadj.2 (by rw [hx_eq, hy_eq])
  let C_L := H'.connectedComponentMk xk
  let C_R := H'.connectedComponentMk xk1
  have hxk_L : xk.1 ∈ L := by
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hak, le_rfl⟩, ?_⟩
    simp [show k < p by omega, mem_starCluster_iff, xk]
  have hxk1_R : xk1.1 ∈ R := by
    refine Finset.mem_biUnion.mpr ⟨k + 1, Finset.mem_Icc.mpr ⟨le_rfl, hkb⟩, ?_⟩
    simp [show k + 1 < p by omega, mem_starCluster_iff, xk1]
  have hL_comp : ∀ x : {v : V // v ∈ (subCat G φ a b : Set V)},
      x.1 ∈ L → H'.connectedComponentMk x = C_L := fun x hxL => by
    obtain ⟨q⟩ := (subCat_connected φ hak (by omega)).preconnected
      ⟨x.1, hxL⟩ ⟨xk.1, hxk_L⟩
    let emb : G.induce (L : Set V) →g H' :=
      { toFun := fun z => ⟨z.1, (hmem_LR z.1).mpr (Or.inl z.2)⟩
        map_rel' := fun {u w} huw => by
          rw [deleteEdges_adj, Set.mem_singleton_iff]
          refine ⟨huw, fun heq => ?_⟩
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Finset.disjoint_left.mp hdisj w.2 (congrArg Subtype.val h2 ▸ hxk1_R)
          · exact Finset.disjoint_left.mp hdisj u.2 (congrArg Subtype.val h1 ▸ hxk1_R) }
    exact ConnectedComponent.sound ⟨(q.map emb).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
  have hR_comp : ∀ x : {v : V // v ∈ (subCat G φ a b : Set V)},
      x.1 ∈ R → H'.connectedComponentMk x = C_R := fun x hxR => by
    obtain ⟨q⟩ := (subCat_connected φ (by omega) hb).preconnected
      ⟨x.1, hxR⟩ ⟨xk1.1, hxk1_R⟩
    let emb : G.induce (R : Set V) →g H' :=
      { toFun := fun z => ⟨z.1, (hmem_LR z.1).mpr (Or.inr z.2)⟩
        map_rel' := fun {u w} huw => by
          rw [deleteEdges_adj, Set.mem_singleton_iff]
          refine ⟨huw, fun heq => ?_⟩
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact Finset.disjoint_left.mp hdisj hxk_L (congrArg Subtype.val h1 ▸ u.2)
          · exact Finset.disjoint_left.mp hdisj hxk_L (congrArg Subtype.val h2 ▸ w.2) }
    exact ConnectedComponent.sound ⟨(q.map emb).copy (Subtype.ext rfl) (Subtype.ext rfl)⟩
  have hne_LR : C_L ≠ C_R := by
    intro heq
    obtain ⟨q⟩ := ConnectedComponent.exact heq
    suffices ∀ {u w : {v : V // v ∈ (subCat G φ a b : Set V)}} (q : H'.Walk u w),
        u.1 ∈ L → w.1 ∈ R → False from this q hxk_L hxk1_R
    intro u w q hu hw
    induction q with
    | nil => exact Finset.disjoint_left.mp hdisj hu hw
    | @cons u z w huz q' ihq =>
      rcases (hmem_LR z.1).mp z.2 with hzL | hzR
      · exact ihq hzL hw
      · exact hno_cross u z hu hzR huz
  have huniv : (Finset.univ : Finset H'.ConnectedComponent) = {C_L, C_R} := by
    ext C
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    refine C.ind fun x => ?_
    rcases (hmem_LR x.1).mp x.2 with hxL | hxR
    · exact Or.inl (hL_comp x hxL)
    · exact Or.inr (hR_comp x hxR)
  let φL : C_L.toSimpleGraph ≃g G.induce (L : Set V) :=
    { toFun := fun z => ⟨z.1.1, by
        rcases (hmem_LR z.1.1).mp z.1.2 with h | h
        · exact h
        · exact absurd (z.2.symm.trans (hR_comp z.1 h)) hne_LR⟩
      invFun := fun z => ⟨⟨z.1, (hmem_LR z.1).mpr (Or.inl z.2)⟩, hL_comp _ z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {u w} => by
        change G.Adj u.1.1 w.1.1 ↔ H'.Adj u.1 w.1
        rw [deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨fun h => ⟨h, fun heq => ?_⟩, fun h => h.1⟩
        have huL : u.1.1 ∈ L := by
          rcases (hmem_LR u.1.1).mp u.1.2 with h' | h'
          · exact h'
          · exact absurd (u.2.symm.trans (hR_comp u.1 h')) hne_LR
        have hwL : w.1.1 ∈ L := by
          rcases (hmem_LR w.1.1).mp w.1.2 with h' | h'
          · exact h'
          · exact absurd (w.2.symm.trans (hR_comp w.1 h')) hne_LR
        rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Finset.disjoint_left.mp hdisj hwL (congrArg Subtype.val h2 ▸ hxk1_R)
        · exact Finset.disjoint_left.mp hdisj huL (congrArg Subtype.val h1 ▸ hxk1_R) }
  let φR : C_R.toSimpleGraph ≃g G.induce (R : Set V) :=
    { toFun := fun z => ⟨z.1.1, by
        rcases (hmem_LR z.1.1).mp z.1.2 with h | h
        · exact absurd ((hL_comp z.1 h).symm.trans z.2) hne_LR
        · exact h⟩
      invFun := fun z => ⟨⟨z.1, (hmem_LR z.1).mpr (Or.inr z.2)⟩, hR_comp _ z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {u w} => by
        change G.Adj u.1.1 w.1.1 ↔ H'.Adj u.1 w.1
        rw [deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨fun h => ⟨h, fun heq => ?_⟩, fun h => h.1⟩
        have huR : u.1.1 ∈ R := by
          rcases (hmem_LR u.1.1).mp u.1.2 with h' | h'
          · exact absurd ((hL_comp u.1 h').symm.trans u.2) hne_LR
          · exact h'
        have hwR : w.1.1 ∈ R := by
          rcases (hmem_LR w.1.1).mp w.1.2 with h' | h'
          · exact absurd ((hL_comp w.1 h').symm.trans w.2) hne_LR
          · exact h'
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact Finset.disjoint_left.mp hdisj hxk_L (congrArg Subtype.val h1 ▸ huR)
        · exact Finset.disjoint_left.mp hdisj hxk_L (congrArg Subtype.val h2 ▸ hwR) }
  change (∑ C : H'.ConnectedComponent,
      (have : Fintype C := Fintype.ofFinite _; dcValue C.toSimpleGraph)) = _
  rw [huniv, Finset.sum_pair hne_LR]
  let _ : Fintype C_L := Fintype.ofFinite _
  let _ : Fintype C_R := Fintype.ofFinite _
  change dcValue C_L.toSimpleGraph + dcValue C_R.toSimpleGraph = _
  rw [dcValue_iso φL, dcValue_iso φR]

/-- **Caterpillar `DC-value` DP recurrence** (`thm:caterpillar`, `main.tex:563-565`):
for any caterpillar `G` on `≥ 3` vertices with spine isomorphism `φ : spineTree G ≃g pathGraph p`
and any sub-caterpillar `a < b < p`,
`DC[a, b] = ∑_{m ∈ [a, b]} |X_m| + min_{k ∈ [a, b)} (DC[a, k] + DC[k + 1, b])`. -/
theorem dcValue_caterpillar_recurrence {p : ℕ} (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V)
    (φ : spineTree G ≃g pathGraph p) {a b : ℕ} (hab : a < b) (hb : b < p) :
    dcValue (G.induce (subCat G φ a b : Set V)) =
      (∑ m ∈ Finset.Icc a b, (starSizeList G φ).getD m 0) +
        (Finset.Ico a b).inf' (Finset.nonempty_Ico.mpr hab) (fun k =>
          dcValue (G.induce (subCat G φ a k : Set V)) +
            dcValue (G.induce (subCat G φ (k + 1) b : Set V))) := by
  classical
  set H := G.induce (subCat G φ a b : Set V)
  have hH_conn : H.Connected := subCat_connected φ hab.le hb
  have hH_tree : H.IsTree := isTree_induce_of_connected hTree hH_conn
  have hH_card : Fintype.card (subCat G φ a b : Set V) =
      ∑ m ∈ Finset.Icc a b, (starSizeList G φ).getD m 0 := by
    rw [card_coe_set_finset, subCat_card hTree hcard φ hb]
  have hspine_edge : ∀ k (_ : a ≤ k) (_ : k < b),
      ∃ xk xk1 : {v : V // v ∈ (subCat G φ a b : Set V)},
        xk.1 = spineVertexAt φ ⟨k, by omega⟩ ∧ xk1.1 = spineVertexAt φ ⟨k + 1, by omega⟩ ∧
        H.Adj xk xk1 ∧
        (have : Fintype (H.deleteEdges {s(xk, xk1)}).ConnectedComponent :=
          fintypeConnectedComponent _
         (∑ C : (H.deleteEdges {s(xk, xk1)}).ConnectedComponent,
           (have : Fintype C := Fintype.ofFinite _; dcValue C.toSimpleGraph)) =
           dcValue (G.induce (subCat G φ a k : Set V)) +
             dcValue (G.induce (subCat G φ (k + 1) b : Set V))) := by
    intro k hak hkb
    let xk : {v : V // v ∈ (subCat G φ a b : Set V)} :=
      ⟨spineVertexAt φ ⟨k, by omega⟩, by
        refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_Icc.mpr ⟨hak, by omega⟩, ?_⟩)
        simp [show k < p by omega, mem_starCluster_iff]⟩
    let xk1 : {v : V // v ∈ (subCat G φ a b : Set V)} :=
      ⟨spineVertexAt φ ⟨k + 1, by omega⟩, by
        refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, hkb⟩, ?_⟩)
        simp [show k + 1 < p by omega, mem_starCluster_iff]⟩
    exact ⟨xk, xk1, rfl, rfl,
      (spineVertexAt_adj_iff φ ⟨k, by omega⟩ ⟨k + 1, by omega⟩).mpr (Or.inl rfl),
      subCat_delete_spineEdge_sum hTree hcard φ hak hkb hb⟩
  obtain ⟨xa, xa1, _, _, hadj_a, hsum_a⟩ := hspine_edge a le_rfl hab
  have hne_e : H.edgeFinset.Nonempty := ⟨s(xa, xa1), H.mem_edgeFinset.mpr hadj_a⟩
  apply le_antisymm
  · rw [← hH_card, Nat.add_comm, inf'_add_right]
    refine Finset.le_inf' _ _ fun k hk => ?_
    rcases Finset.mem_Ico.mp hk with ⟨hak, hkb⟩
    obtain ⟨xk, xk1, _, _, hadj_k, hsum_k⟩ := hspine_edge k hak hkb
    rw [← eptSum_eq_dcValue hH_conn, eptSum_eq_rec hH_conn hne_e]
    refine (Finset.inf'_le _ (H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr hadj_k))).trans_eq ?_
    dsimp only at hsum_k ⊢
    let _ : Fintype (H.deleteEdges {s(xk, xk1)}).ConnectedComponent := fintypeConnectedComponent _
    have hconv : (∑ C : (H.deleteEdges {s(xk, xk1)}).ConnectedComponent,
        (have : Fintype C := Fintype.ofFinite _; eptSum C.toSimpleGraph)) =
        (∑ C : (H.deleteEdges {s(xk, xk1)}).ConnectedComponent,
        (have : Fintype C := Fintype.ofFinite _; dcValue C.toSimpleGraph)) :=
      Finset.sum_congr rfl fun C _ => by
        let _ : Fintype C := Fintype.ofFinite _
        exact eptSum_eq_dcValue C.connected_toSimpleGraph
    change Fintype.card _ + ∑ C : (H.deleteEdges {s(xk, xk1)}).ConnectedComponent,
        (have : Fintype C := Fintype.ofFinite _; eptSum C.toSimpleGraph) = _
    rw [hconv, hsum_k, Nat.add_comm]
  · by_cases hstar : IsStar H
    · have heq := dcValue_eq_add_components_of_isStar hstar (H.mem_edgeSet.mpr hadj_a)
      dsimp only at heq hsum_a
      rw [hsum_a, hH_card] at heq
      rw [heq]
      exact Nat.add_le_add_left (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨le_rfl, hab⟩)) _
    · rw [dcValue_eq_inf_internalEdges hH_tree hstar]
      refine Finset.le_inf' _ _ fun e he => ?_
      rcases Finset.mem_filter.mp he with ⟨_, hint⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases isInternalEdge_iff.mp hint with ⟨huv, u₀, v₀, heq_uv, hu₀_deg, hv₀_deg⟩
        have huv_deg : 2 ≤ H.degree u ∧ 2 ≤ H.degree v := by
          rcases Sym2.eq_iff.mp heq_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hu₀_deg, hv₀_deg⟩
          · exact ⟨hv₀_deg, hu₀_deg⟩
        have hdeg_le : ∀ w : {z : V // z ∈ (subCat G φ a b : Set V)},
            H.degree w ≤ G.degree w.1 := by
          intro w
          have hsub : (H.neighborFinset w).image Subtype.val ⊆ G.neighborFinset w.1 := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
            exact (G.mem_neighborFinset w.1 y.1).mpr ((H.mem_neighborFinset w y).mp hy)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
          exact hle
        have hu_sp : u.1 ∈ spineVertices G := by
          rw [mem_spineVertices_iff, mem_treeLeaves_iff]
          have := hdeg_le u; omega
        have hv_sp : v.1 ∈ spineVertices G := by
          rw [mem_spineVertices_iff, mem_treeLeaves_iff]
          have := hdeg_le v; omega
        let iu := φ ⟨u.1, hu_sp⟩
        let iv := φ ⟨v.1, hv_sp⟩
        have hu_eq : spineVertexAt φ iu = u.1 := congrArg Subtype.val (φ.symm_apply_apply _)
        have hv_eq : spineVertexAt φ iv = v.1 := congrArg Subtype.val (φ.symm_apply_apply _)
        have hadj_i : iu.1 + 1 = iv.1 ∨ iv.1 + 1 = iu.1 :=
          (spineVertexAt_adj_iff φ iu iv).mp (by rw [hu_eq, hv_eq]; exact huv)
        have hiu_mem : iu.1 ∈ Finset.Icc a b := by
          have hu2 := u.2
          simp only [Finset.mem_coe, subCat, Finset.mem_biUnion] at hu2
          rcases hu2 with ⟨m, hm, hum⟩
          have hmp : m < p := lt_of_le_of_lt (Finset.mem_Icc.mp hm).2 hb
          simp only [hmp, ↓reduceDIte] at hum
          have huniq := (exists_unique_starCluster hTree hcard φ u.1).unique
            hum ((mem_starCluster_iff φ iu u.1).mpr (Or.inl hu_eq.symm))
          have : m = iu.1 := congrArg Fin.val huniq
          exact this ▸ hm
        have hiv_mem : iv.1 ∈ Finset.Icc a b := by
          have hv2 := v.2
          simp only [Finset.mem_coe, subCat, Finset.mem_biUnion] at hv2
          rcases hv2 with ⟨m, hm, hvm⟩
          have hmp : m < p := lt_of_le_of_lt (Finset.mem_Icc.mp hm).2 hb
          simp only [hmp, ↓reduceDIte] at hvm
          have huniq := (exists_unique_starCluster hTree hcard φ v.1).unique
            hvm ((mem_starCluster_iff φ iv v.1).mpr (Or.inl hv_eq.symm))
          have : m = iv.1 := congrArg Fin.val huniq
          exact this ▸ hm
        rcases hadj_i with hinc | hdec
        · have hak : a ≤ iu.1 := (Finset.mem_Icc.mp hiu_mem).1
          have hkb : iu.1 < b := by have := (Finset.mem_Icc.mp hiv_mem).2; omega
          obtain ⟨xk, xk1, hxk, hxk1, _, hsum_k⟩ := hspine_edge iu.1 hak hkb
          have he_eq : s(u, v) = s(xk, xk1) := by
            have hu' : u = xk := Subtype.ext (hu_eq.symm.trans hxk.symm)
            have hv' : v = xk1 := Subtype.ext (by
              have hi' : iv = ⟨iu.1 + 1, by omega⟩ := Fin.ext hinc.symm
              rw [← hv_eq, hi', hxk1])
            rw [hu', hv']
          dsimp only at hsum_k ⊢
          rw [he_eq, hH_card, hsum_k]
          exact Nat.add_le_add_left (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hak, hkb⟩)) _
        · have hak : a ≤ iv.1 := (Finset.mem_Icc.mp hiv_mem).1
          have hkb : iv.1 < b := by have := (Finset.mem_Icc.mp hiu_mem).2; omega
          obtain ⟨xk, xk1, hxk, hxk1, _, hsum_k⟩ := hspine_edge iv.1 hak hkb
          have he_eq : s(u, v) = s(xk, xk1) := by
            have hv' : v = xk := Subtype.ext (hv_eq.symm.trans hxk.symm)
            have hu' : u = xk1 := Subtype.ext (by
              have hi' : iu = ⟨iv.1 + 1, by omega⟩ := Fin.ext hdec.symm
              rw [← hu_eq, hi', hxk1])
            rw [hu', hv', Sym2.eq_swap]
          dsimp only at hsum_k ⊢
          rw [he_eq, hH_card, hsum_k]
          exact Nat.add_le_add_left (Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hak, hkb⟩)) _

end CaterpillarDecomp

/-- Helper: a connected subset `S ⊆ A` avoiding deleted vertex `xk` and closed under adjacency in
`(G[A])[xkᶜ]` forms a single connected component isomorphic to `G[S]`. -/
private lemma side_component_vptSum {V : Type u} {G : SimpleGraph V} {A S Lk : Finset V}
    {xk : {v : V // v ∈ (A : Set V)}}
    (hS_ne : S.Nonempty) (hS_sub : S ⊆ A) (hS_nk : ∀ v ∈ S, v ≠ xk.1)
    (hS_disj_Lk : Disjoint S Lk) (hS_conn : (G.induce (S : Set V)).Connected)
    (hS_closed : ∀ x y : {x : {v : V // v ∈ (A : Set V)} // x ∈ ({xk}ᶜ : Set _)},
      x.1.1 ∈ S → ((G.induce (A : Set V)).induce ({xk}ᶜ : Set _)).Adj x y → y.1.1 ∈ S) :
    let H' := (G.induce (A : Set V)).induce ({xk}ᶜ : Set _)
    ∃ C_S : H'.ConnectedComponent,
      (¬ ∃ z : C_S, z.1.1.1 ∈ Lk) ∧
      (∀ x : {x : {v : V // v ∈ (A : Set V)} // x ∈ ({xk}ᶜ : Set _)},
        H'.connectedComponentMk x = C_S ↔ x.1.1 ∈ S) ∧
      (∀ _ : Fintype C_S, vptSum C_S.toSimpleGraph = vptSum (G.induce (S : Set V))) := by
  classical
  intro H'
  obtain ⟨v₀, hv₀⟩ := hS_ne
  let x₀ : {x : {v : V // v ∈ (A : Set V)} // x ∈ ({xk}ᶜ : Set _)} :=
    ⟨⟨v₀, hS_sub hv₀⟩, fun h => hS_nk v₀ hv₀ (congrArg Subtype.val h)⟩
  let C_S := H'.connectedComponentMk x₀
  have hiff : ∀ x : {x : {v : V // v ∈ (A : Set V)} // x ∈ ({xk}ᶜ : Set _)},
      H'.connectedComponentMk x = C_S ↔ x.1.1 ∈ S := by
    intro x
    constructor
    · intro hx
      obtain ⟨q⟩ := ConnectedComponent.exact hx.symm
      suffices ∀ {u w} (q : H'.Walk u w), u.1.1 ∈ S → w.1.1 ∈ S from this q hv₀
      intro u w q hu
      induction q with
      | nil => exact hu
      | @cons u z w huz q' ihq => exact ihq (hS_closed u z hu huz)
    · intro hx
      obtain ⟨q⟩ := hS_conn.preconnected ⟨x.1.1, hx⟩ ⟨v₀, hv₀⟩
      let emb : G.induce (S : Set V) →g H' :=
        { toFun := fun z => ⟨⟨z.1, hS_sub z.2⟩, fun h => hS_nk z.1 z.2 (congrArg Subtype.val h)⟩
          map_rel' := fun hadj => hadj }
      exact ConnectedComponent.sound
        ⟨(q.map emb).copy (Subtype.ext (Subtype.ext rfl)) (Subtype.ext (Subtype.ext rfl))⟩
  have hnotLk : ¬ ∃ z : C_S, z.1.1.1 ∈ Lk := by
    rintro ⟨z, hzLk⟩
    exact Finset.disjoint_left.mp hS_disj_Lk ((hiff z.1).mp z.2) hzLk
  let φS : C_S.toSimpleGraph ≃g G.induce (S : Set V) :=
    { toFun := fun z => ⟨z.1.1.1, (hiff z.1).mp z.2⟩
      invFun := fun z =>
        ⟨⟨⟨z.1, hS_sub z.2⟩, fun h => hS_nk z.1 z.2 (congrArg Subtype.val h)⟩,
         (hiff _).mpr z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact ⟨C_S, hnotLk, hiff, fun _ => vptSum_iso φS⟩

/-- Helper: isolated vertices `Lk ⊆ A \ {xk}` contribute `Lk.card` singleton components of
`VPT-sum = 1` each. -/
private lemma isolated_leafComps_vptSum {V : Type u} {G : SimpleGraph V} {A Lk : Finset V}
    {xk : {v : V // v ∈ (A : Set V)}}
    (hLk_sub : Lk ⊆ A) (hLk_nk : ∀ v ∈ Lk, v ≠ xk.1)
    (hLk_iso : ∀ z : {x : {v : V // v ∈ (A : Set V)} // x ∈ ({xk}ᶜ : Set _)},
      z.1.1 ∈ Lk → ∀ y, ¬ ((G.induce (A : Set V)).induce ({xk}ᶜ : Set _)).Adj z y)
    (leafComps : Finset ((G.induce (A : Set V)).induce ({xk}ᶜ : Set _)).ConnectedComponent)
    (hleaf_mem : ∀ C, C ∈ leafComps ↔ ∃ z : C, z.1.1.1 ∈ Lk)
    (fC : ∀ C : ((G.induce (A : Set V)).induce ({xk}ᶜ : Set _)).ConnectedComponent, Fintype C) :
    (∑ C ∈ leafComps, @vptSum _ (fC C) C.toSimpleGraph) = Lk.card := by
  classical
  let H' := (G.induce (A : Set V)).induce ({xk}ᶜ : Set _)
  have hLk_walk_eq : ∀ {u w} (q : H'.Walk u w), u.1.1 ∈ Lk → w = u := by
    intro u w q hu
    cases q with
    | nil => rfl
    | @cons _ z _ huz _ => exact absurd huz (hLk_iso u hu z)
  have hLk_comp_sub : ∀ C : H'.ConnectedComponent,
      (∃ z : C, z.1.1.1 ∈ Lk) → Subsingleton C := fun C ⟨z₀, hz₀⟩ => ⟨fun x y => by
    obtain ⟨q₁⟩ := ConnectedComponent.exact (z₀.2.trans x.2.symm)
    obtain ⟨q₂⟩ := ConnectedComponent.exact (z₀.2.trans y.2.symm)
    exact Subtype.ext ((hLk_walk_eq q₁ hz₀).trans (hLk_walk_eq q₂ hz₀).symm)⟩
  have h1 : ∀ C ∈ leafComps, @vptSum _ (fC C) C.toSimpleGraph = 1 := by
    intro C hC
    let _ : Fintype C := fC C
    have hsub : Subsingleton C := hLk_comp_sub C ((hleaf_mem C).mp hC)
    obtain ⟨c₀⟩ := C.connected_toSimpleGraph.nonempty
    have hst : IsStar C.toSimpleGraph := isStar_iff.mpr ⟨c₀, by
      ext x y
      simp only [SimpleGraph.starGraph_adj, Subsingleton.elim x y, ne_eq, not_true_eq_false,
        false_and, iff_false]
      exact C.toSimpleGraph.loopless.irrefl y⟩
    have hcard1 : Fintype.card C = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨c₀, fun x => Subsingleton.elim x c₀⟩
    change vptSum C.toSimpleGraph = 1
    rw [vptSum_of_isStar hst, hcard1]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  refine Finset.card_bij (fun C hC => ((hleaf_mem C).mp hC).choose.1.1.1) ?_ ?_ ?_
  · intro C hC; exact ((hleaf_mem C).mp hC).choose_spec
  · intro C₁ hC₁ C₂ hC₂ heq
    set z₁ := ((hleaf_mem C₁).mp hC₁).choose
    set z₂ := ((hleaf_mem C₂).mp hC₂).choose
    have hz_eq : z₁.1 = z₂.1 := Subtype.ext (Subtype.ext heq)
    exact z₁.2.symm.trans (hz_eq ▸ z₂.2)
  · intro v hv
    have hv_in : v ∈ A := hLk_sub hv
    have hv_ne : (⟨v, hv_in⟩ : {w : V // w ∈ (A : Set V)}) ≠ xk :=
      fun h => hLk_nk v hv (congrArg Subtype.val h)
    let C := H'.connectedComponentMk ⟨⟨v, hv_in⟩, hv_ne⟩
    have hC : C ∈ leafComps := (hleaf_mem C).mpr ⟨⟨⟨⟨v, hv_in⟩, hv_ne⟩, rfl⟩, hv⟩
    refine ⟨C, hC, ?_⟩
    have hsub := hLk_comp_sub C ((hleaf_mem C).mp hC)
    exact congrArg (fun z : C => z.1.1.1)
      (Subsingleton.elim ((hleaf_mem C).mp hC).choose ⟨⟨⟨v, hv_in⟩, hv_ne⟩, rfl⟩)

section CaterpillarDecompVPT

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- Deleting spine vertex `x_k` (`a ≤ k ≤ b`) from `G[subCat a b]` splits it into `|X_k| - 1`
isolated leaves (each with `VPT-sum = 1`), plus `G[subCat a (k - 1)]` (if `a < k`), plus
`G[subCat (k + 1) b]` (if `k < b`). -/
private theorem subCat_delete_spineVertex_sum {p : ℕ} (hTree : G.IsTree)
    (hcard : 3 ≤ Fintype.card V) (φ : spineTree G ≃g pathGraph p) {a b k : ℕ}
    (hak : a ≤ k) (hkb : k ≤ b) (hb : b < p)
    (xk : {v : V // v ∈ (subCat G φ a b : Set V)})
    (hxk : xk.1 = spineVertexAt φ ⟨k, by omega⟩) :
    have : Fintype
        ((G.induce (subCat G φ a b : Set V)).induce ({xk}ᶜ : Set _)).ConnectedComponent :=
      fintypeConnectedComponent _
    (∑ C : ((G.induce (subCat G φ a b : Set V)).induce ({xk}ᶜ : Set _)).ConnectedComponent,
      (have : Fintype C := Fintype.ofFinite _
       vptSum C.toSimpleGraph)) =
      ((starSizeList G φ).getD k 0 - 1) +
        (if a < k then vptSum (G.induce (subCat G φ a (k - 1) : Set V)) else 0) +
        (if k < b then vptSum (G.induce (subCat G φ (k + 1) b : Set V)) else 0) := by
  classical
  set H := G.induce (subCat G φ a b : Set V)
  set H' := H.induce ({xk}ᶜ : Set _)
  let _ : Fintype H'.ConnectedComponent := fintypeConnectedComponent _
  set L := subCat G φ a (k - 1)
  set R := subCat G φ (k + 1) b
  set Lk : Finset V := (starCluster G φ ⟨k, by omega⟩).erase (spineVertexAt φ ⟨k, by omega⟩)
  have hLk_card : Lk.card = (starSizeList G φ).getD k 0 - 1 := by
    have hmem : spineVertexAt φ ⟨k, by omega⟩ ∈ starCluster G φ ⟨k, by omega⟩ :=
      (mem_starCluster_iff φ ⟨k, by omega⟩ _).mpr (Or.inl rfl)
    rw [Finset.card_erase_of_mem hmem]
    simp only [starSizeList]
    rw [List.getD_eq_getElem _ _ (by simp [show k < p by omega]), List.getElem_ofFn]
  have hLk_iso : ∀ z : {x : {v : V // v ∈ (subCat G φ a b : Set V)} // x ∈ ({xk}ᶜ : Set _)},
      z.1.1 ∈ Lk → ∀ y, ¬ H'.Adj z y := by
    intro z hz y hy
    have hz_cl := (mem_starCluster_iff φ ⟨k, by omega⟩ z.1.1).mp (Finset.mem_erase.mp hz).2
    rcases hz_cl with hz0 | ⟨hzL, hz_adj⟩
    · exact (Finset.mem_erase.mp hz).1 hz0
    · obtain ⟨w, _, hw_only, _, _⟩ :=
        exists_unique_spine_neighbor_of_mem_treeLeaves hTree hcard hzL
      have hy_eq : y.1.1 = spineVertexAt φ ⟨k, by omega⟩ :=
        (hw_only _ hy).trans (hw_only _ hz_adj).symm
      exact y.2 (Subtype.ext (hy_eq.trans hxk.symm))
  have hLk_sub : Lk ⊆ subCat G φ a b := fun v hv => by
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hak, hkb⟩, ?_⟩
    simp [show k < p by omega, (Finset.mem_erase.mp hv).2]
  have hLk_nk : ∀ v ∈ Lk, v ≠ xk.1 := fun v hv => hxk.symm ▸ (Finset.mem_erase.mp hv).1
  have hdisj_LR : a < k → k < b → Disjoint L R := fun hak' hkb' => by
    rw [Finset.disjoint_left]
    intro v hvL hvR
    simp only [L, R, subCat, Finset.mem_biUnion] at hvL hvR
    rcases hvL with ⟨m₁, hm₁, hv₁⟩
    rcases hvR with ⟨m₂, hm₂, hv₂⟩
    have h1 : m₁ < p := lt_of_le_of_lt (Finset.mem_Icc.mp hm₁).2 (by omega)
    have h2 : m₂ < p := lt_of_le_of_lt (Finset.mem_Icc.mp hm₂).2 hb
    simp only [h1, ↓reduceDIte] at hv₁
    simp only [h2, ↓reduceDIte] at hv₂
    have hne : (⟨m₁, h1⟩ : Fin p) ≠ ⟨m₂, h2⟩ := fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      have := (Finset.mem_Icc.mp hm₁).2; have := (Finset.mem_Icc.mp hm₂).1; omega
    exact Finset.disjoint_left.mp (starCluster_disjoint hTree hcard φ hne) hv₁ hv₂
  have hno_LR : ∀ x y : {x : {v : V // v ∈ (subCat G φ a b : Set V)} // x ∈ ({xk}ᶜ : Set _)},
      (a < k ∧ x.1.1 ∈ L) → (k < b ∧ y.1.1 ∈ R) → ¬ H'.Adj x y := by
    intro x y ⟨hak', hxL⟩ ⟨hkb', hyR⟩ hadj
    simp only [L, R, subCat, Finset.mem_biUnion] at hxL hyR
    rcases hxL with ⟨m₁, hm₁, hx₁⟩
    rcases hyR with ⟨m₂, hm₂, hy₂⟩
    have h1 : m₁ < p := lt_of_le_of_lt (Finset.mem_Icc.mp hm₁).2 (by omega)
    have h2 : m₂ < p := lt_of_le_of_lt (Finset.mem_Icc.mp hm₂).2 hb
    simp only [h1, ↓reduceDIte] at hx₁
    simp only [h2, ↓reduceDIte] at hy₂
    have hne : (⟨m₁, h1⟩ : Fin p) ≠ ⟨m₂, h2⟩ := fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      have := (Finset.mem_Icc.mp hm₁).2; have := (Finset.mem_Icc.mp hm₂).1; omega
    obtain ⟨_, _, hstep⟩ := adj_between_starClusters hTree hcard φ hne hx₁ hy₂ hadj
    dsimp only at hstep
    have := (Finset.mem_Icc.mp hm₁).2; have := (Finset.mem_Icc.mp hm₂).1; omega
  set leafComps : Finset H'.ConnectedComponent :=
    Finset.univ.filter fun C => ∃ z : C, z.1.1.1 ∈ Lk
  set restComps : Finset H'.ConnectedComponent :=
    Finset.univ.filter fun C => ¬ ∃ z : C, z.1.1.1 ∈ Lk
  have hpart : (Finset.univ : Finset H'.ConnectedComponent) = leafComps ∪ restComps := by
    ext C
    simp only [leafComps, restComps, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff]
    exact em _
  have hdisj_comp : Disjoint leafComps restComps := by
    rw [Finset.disjoint_left]; intro C h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  dsimp only
  rw [hpart, Finset.sum_union hdisj_comp]
  have hleaf_sum : (∑ C ∈ leafComps,
      (have : Fintype C := Fintype.ofFinite _
       vptSum C.toSimpleGraph)) = Lk.card :=
    isolated_leafComps_vptSum hLk_sub hLk_nk hLk_iso leafComps
      (fun C => by simp only [leafComps, Finset.mem_filter, Finset.mem_univ, true_and])
      (fun C => Fintype.ofFinite C)
  rw [hleaf_sum, hLk_card, Nat.add_assoc]
  refine congrArg (((starSizeList G φ).getD k 0 - 1) + ·) ?_
  have hmem_LR : ∀ x : {x : {v : V // v ∈ (subCat G φ a b : Set V)} // x ∈ ({xk}ᶜ : Set _)},
      x.1.1 ∉ Lk → (a < k ∧ x.1.1 ∈ L) ∨ (k < b ∧ x.1.1 ∈ R) := by
    intro x hxLk
    have hx := x.1.2
    simp only [Finset.mem_coe, subCat, Finset.mem_biUnion] at hx
    rcases hx with ⟨m, hm, hxm⟩
    have hmp : m < p := lt_of_le_of_lt (Finset.mem_Icc.mp hm).2 hb
    simp only [hmp, ↓reduceDIte] at hxm
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hm2 := (Finset.mem_Icc.mp hm).2
    by_cases hmk : m = k
    · subst hmk
      have hne_sp : x.1.1 ≠ spineVertexAt φ ⟨m, hmp⟩ := fun h =>
        x.2 (Subtype.ext (h.trans hxk.symm))
      exact absurd (Finset.mem_erase.mpr ⟨hne_sp, hxm⟩) hxLk
    · by_cases hlt : m < k
      · refine Or.inl ⟨by omega, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm1, by omega⟩, ?_⟩
        simp [hmp, hxm]
      · refine Or.inr ⟨by omega, ?_⟩
        refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_Icc.mpr ⟨by omega, hm2⟩, ?_⟩
        simp [hmp, hxm]
  have hL_not_k : ∀ v ∈ L, a < k → v ≠ xk.1 := fun v hv hak' heq => by
    rw [hxk] at heq
    simp only [L, subCat, Finset.mem_biUnion] at hv
    rcases hv with ⟨m, hm, hvm⟩
    have hmp : m < p := lt_of_le_of_lt (Finset.mem_Icc.mp hm).2 (by omega)
    simp only [hmp, ↓reduceDIte] at hvm
    have hne : (⟨m, hmp⟩ : Fin p) ≠ ⟨k, by omega⟩ := fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      have := (Finset.mem_Icc.mp hm).2; omega
    exact Finset.disjoint_left.mp (starCluster_disjoint hTree hcard φ hne) hvm
      (heq ▸ (mem_starCluster_iff φ ⟨k, by omega⟩ _).mpr (Or.inl rfl))
  have hR_not_k : ∀ v ∈ R, k < b → v ≠ xk.1 := fun v hv hkb' heq => by
    rw [hxk] at heq
    simp only [R, subCat, Finset.mem_biUnion] at hv
    rcases hv with ⟨m, hm, hvm⟩
    have hmp : m < p := lt_of_le_of_lt (Finset.mem_Icc.mp hm).2 hb
    simp only [hmp, ↓reduceDIte] at hvm
    have hne : (⟨m, hmp⟩ : Fin p) ≠ ⟨k, by omega⟩ := fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      have := (Finset.mem_Icc.mp hm).1; omega
    exact Finset.disjoint_left.mp (starCluster_disjoint hTree hcard φ hne) hvm
      (heq ▸ (mem_starCluster_iff φ ⟨k, by omega⟩ _).mpr (Or.inl rfl))
  have hL_sub : a < k → L ⊆ subCat G φ a b := fun _ v hv => by
    simp only [L, subCat, Finset.mem_biUnion, Finset.mem_Icc] at hv ⊢
    rcases hv with ⟨m, ⟨h1, h2⟩, hvm⟩
    exact ⟨m, ⟨h1, by omega⟩, hvm⟩
  have hR_sub : k < b → R ⊆ subCat G φ a b := fun _ v hv => by
    simp only [R, subCat, Finset.mem_biUnion, Finset.mem_Icc] at hv ⊢
    rcases hv with ⟨m, ⟨h1, h2⟩, hvm⟩
    exact ⟨m, ⟨by omega, h2⟩, hvm⟩
  have hL_not_Lk : a < k → Disjoint L Lk := fun hak' => by
    rw [Finset.disjoint_left]
    intro v hvL hvLk
    simp only [L, subCat, Finset.mem_biUnion] at hvL
    rcases hvL with ⟨m, hm, hvm⟩
    have hmp : m < p := lt_of_le_of_lt (Finset.mem_Icc.mp hm).2 (by omega)
    simp only [hmp, ↓reduceDIte] at hvm
    have hne : (⟨m, hmp⟩ : Fin p) ≠ ⟨k, by omega⟩ := fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      have := (Finset.mem_Icc.mp hm).2; omega
    exact Finset.disjoint_left.mp (starCluster_disjoint hTree hcard φ hne) hvm
      (Finset.mem_erase.mp hvLk).2
  have hR_not_Lk : k < b → Disjoint R Lk := fun hkb' => by
    rw [Finset.disjoint_left]
    intro v hvR hvLk
    simp only [R, subCat, Finset.mem_biUnion] at hvR
    rcases hvR with ⟨m, hm, hvm⟩
    have hmp : m < p := lt_of_le_of_lt (Finset.mem_Icc.mp hm).2 hb
    simp only [hmp, ↓reduceDIte] at hvm
    have hne : (⟨m, hmp⟩ : Fin p) ≠ ⟨k, by omega⟩ := fun h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      have := (Finset.mem_Icc.mp hm).1; omega
    exact Finset.disjoint_left.mp (starCluster_disjoint hTree hcard φ hne) hvm
      (Finset.mem_erase.mp hvLk).2
  have hside_comp : ∀ (S : Finset V) (_ : S.Nonempty) (_ : S ⊆ subCat G φ a b)
      (_ : ∀ v ∈ S, v ≠ xk.1) (_ : Disjoint S Lk)
      (_ : (G.induce (S : Set V)).Connected)
      (_ : ∀ x y : {x : {v : V // v ∈ (subCat G φ a b : Set V)} // x ∈ ({xk}ᶜ : Set _)},
        x.1.1 ∈ S → H'.Adj x y → y.1.1 ∈ S),
      ∃ C_S : H'.ConnectedComponent, C_S ∈ restComps ∧
        (∀ x : {x : {v : V // v ∈ (subCat G φ a b : Set V)} // x ∈ ({xk}ᶜ : Set _)},
          H'.connectedComponentMk x = C_S ↔ x.1.1 ∈ S) ∧
        (∀ _ : Fintype C_S, vptSum C_S.toSimpleGraph = vptSum (G.induce (S : Set V))) := by
    intro S hS_ne hS_sub hS_nk hS_disj_Lk hS_conn hS_closed
    obtain ⟨C_S, hnotLk, hiff, hval⟩ :=
      side_component_vptSum hS_ne hS_sub hS_nk hS_disj_Lk hS_conn hS_closed
    exact ⟨C_S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotLk⟩, hiff, hval⟩
  have hL_closed : a < k →
      ∀ x y : {x : {v : V // v ∈ (subCat G φ a b : Set V)} // x ∈ ({xk}ᶜ : Set _)},
        x.1.1 ∈ L → H'.Adj x y → y.1.1 ∈ L := by
    intro hak' x y hxL hadj
    have hy_notLk : y.1.1 ∉ Lk := fun hyLk => hLk_iso y hyLk x hadj.symm
    rcases hmem_LR y hy_notLk with ⟨_, hyL⟩ | ⟨hkb', hyR⟩
    · exact hyL
    · exact absurd hadj (hno_LR x y ⟨hak', hxL⟩ ⟨hkb', hyR⟩)
  have hR_closed : k < b →
      ∀ x y : {x : {v : V // v ∈ (subCat G φ a b : Set V)} // x ∈ ({xk}ᶜ : Set _)},
        x.1.1 ∈ R → H'.Adj x y → y.1.1 ∈ R := by
    intro hkb' x y hxR hadj
    have hy_notLk : y.1.1 ∉ Lk := fun hyLk => hLk_iso y hyLk x hadj.symm
    rcases hmem_LR y hy_notLk with ⟨hak', hyL⟩ | ⟨_, hyR⟩
    · exact absurd hadj.symm (hno_LR y x ⟨hak', hyL⟩ ⟨hkb', hxR⟩)
    · exact hyR
  by_cases hak' : a < k <;> by_cases hkb' : k < b
  · simp only [hak', hkb', ↓reduceIte]
    have hL_ne : L.Nonempty :=
      (subCat_connected φ (by omega) (by omega)).nonempty.elim fun z => ⟨z.1, z.2⟩
    have hR_ne : R.Nonempty :=
      (subCat_connected φ (by omega) hb).nonempty.elim fun z => ⟨z.1, z.2⟩
    obtain ⟨C_L, hCL_rest, hCL_iff, hCL_val⟩ := hside_comp L hL_ne (hL_sub hak')
      (fun v hv => hL_not_k v hv hak') (hL_not_Lk hak')
      (subCat_connected φ (by omega) (by omega)) (hL_closed hak')
    obtain ⟨C_R, hCR_rest, hCR_iff, hCR_val⟩ := hside_comp R hR_ne (hR_sub hkb')
      (fun v hv => hR_not_k v hv hkb') (hR_not_Lk hkb')
      (subCat_connected φ (by omega) hb) (hR_closed hkb')
    have hne_LR : C_L ≠ C_R := by
      intro heq
      obtain ⟨z⟩ := C_L.connected_toSimpleGraph.nonempty
      exact Finset.disjoint_left.mp (hdisj_LR hak' hkb') ((hCL_iff z.1).mp z.2)
        ((hCR_iff z.1).mp (z.2.trans heq))
    have hrest_eq : restComps = {C_L, C_R} := by
      ext C
      simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hC => ?_, fun h => by rcases h with rfl | rfl <;> assumption⟩
      obtain ⟨z⟩ := C.connected_toSimpleGraph.nonempty
      have hz_notLk : z.1.1.1 ∉ Lk := fun hz => (Finset.mem_filter.mp hC).2 ⟨z, hz⟩
      rcases hmem_LR z.1 hz_notLk with ⟨_, hzL⟩ | ⟨_, hzR⟩
      · exact Or.inl (z.2.symm.trans ((hCL_iff z.1).mpr hzL))
      · exact Or.inr (z.2.symm.trans ((hCR_iff z.1).mpr hzR))
    rw [hrest_eq, Finset.sum_pair hne_LR, hCL_val _, hCR_val _]
  · simp only [hak', hkb', ↓reduceIte, add_zero]
    have hL_ne : L.Nonempty :=
      (subCat_connected φ (by omega) (by omega)).nonempty.elim fun z => ⟨z.1, z.2⟩
    obtain ⟨C_L, hCL_rest, hCL_iff, hCL_val⟩ := hside_comp L hL_ne (hL_sub hak')
      (fun v hv => hL_not_k v hv hak') (hL_not_Lk hak')
      (subCat_connected φ (by omega) (by omega)) (hL_closed hak')
    have hrest_eq : restComps = {C_L} := by
      ext C
      simp only [Finset.mem_singleton]
      refine ⟨fun hC => ?_, fun h => h ▸ hCL_rest⟩
      obtain ⟨z⟩ := C.connected_toSimpleGraph.nonempty
      have hz_notLk : z.1.1.1 ∉ Lk := fun hz => (Finset.mem_filter.mp hC).2 ⟨z, hz⟩
      rcases hmem_LR z.1 hz_notLk with ⟨_, hzL⟩ | ⟨hkb'', _⟩
      · exact z.2.symm.trans ((hCL_iff z.1).mpr hzL)
      · exact absurd hkb'' hkb'
    rw [hrest_eq, Finset.sum_singleton, hCL_val _]
  · simp only [hak', hkb', ↓reduceIte, zero_add]
    have hR_ne : R.Nonempty :=
      (subCat_connected φ (by omega) hb).nonempty.elim fun z => ⟨z.1, z.2⟩
    obtain ⟨C_R, hCR_rest, hCR_iff, hCR_val⟩ := hside_comp R hR_ne (hR_sub hkb')
      (fun v hv => hR_not_k v hv hkb') (hR_not_Lk hkb')
      (subCat_connected φ (by omega) hb) (hR_closed hkb')
    have hrest_eq : restComps = {C_R} := by
      ext C
      simp only [Finset.mem_singleton]
      refine ⟨fun hC => ?_, fun h => h ▸ hCR_rest⟩
      obtain ⟨z⟩ := C.connected_toSimpleGraph.nonempty
      have hz_notLk : z.1.1.1 ∉ Lk := fun hz => (Finset.mem_filter.mp hC).2 ⟨z, hz⟩
      rcases hmem_LR z.1 hz_notLk with ⟨hak'', _⟩ | ⟨_, hzR⟩
      · exact absurd hak'' hak'
      · exact z.2.symm.trans ((hCR_iff z.1).mpr hzR)
    rw [hrest_eq, Finset.sum_singleton, hCR_val _]
  · simp only [hak', hkb', ↓reduceIte, add_zero]
    have hrest_eq : restComps = ∅ := by
      ext C
      simp only [Finset.notMem_empty, iff_false]
      intro hC
      obtain ⟨z⟩ := C.connected_toSimpleGraph.nonempty
      have hz_notLk : z.1.1.1 ∉ Lk := fun hz => (Finset.mem_filter.mp hC).2 ⟨z, hz⟩
      rcases hmem_LR z.1 hz_notLk with ⟨hak'', _⟩ | ⟨hkb'', _⟩
      · exact hak' hak''
      · exact hkb' hkb''
    rw [hrest_eq, Finset.sum_empty]

/-- **Caterpillar `VPT-sum` DP recurrence** (`main.tex:594`):
for any caterpillar `G` on `≥ 3` vertices with spine isomorphism `φ : spineTree G ≃g pathGraph p`
and any sub-caterpillar `a ≤ b < p`,
`VPT[a, b] = ∑_{m ∈ [a, b]} |X_m| + min_{k ∈ [a, b]} ((|X_k| - 1) + VPT[a, k - 1] + VPT[k + 1, b])`.
-/
theorem vptSum_caterpillar_recurrence {p : ℕ} (hTree : G.IsTree) (hcard : 3 ≤ Fintype.card V)
    (φ : spineTree G ≃g pathGraph p) {a b : ℕ} (hab : a ≤ b) (hb : b < p) :
    vptSum (G.induce (subCat G φ a b : Set V)) =
      (∑ m ∈ Finset.Icc a b, (starSizeList G φ).getD m 0) +
        (Finset.Icc a b).inf' (Finset.nonempty_Icc.mpr hab) (fun k =>
          ((starSizeList G φ).getD k 0 - 1) +
            (if a < k then vptSum (G.induce (subCat G φ a (k - 1) : Set V)) else 0) +
            (if k < b then vptSum (G.induce (subCat G φ (k + 1) b : Set V)) else 0)) := by
  classical
  set H := G.induce (subCat G φ a b : Set V)
  have hH_conn : H.Connected := subCat_connected φ hab hb
  have hH_tree : H.IsTree := isTree_induce_of_connected hTree hH_conn
  have hH_card : Fintype.card (subCat G φ a b : Set V) =
      ∑ m ∈ Finset.Icc a b, (starSizeList G φ).getD m 0 := by
    rw [card_coe_set_finset, subCat_card hTree hcard φ hb]
  have hterm_eq : ∀ k (hak : a ≤ k) (hkb : k ≤ b),
      ∃ xk : {v : V // v ∈ (subCat G φ a b : Set V)},
        xk.1 = spineVertexAt φ ⟨k, by omega⟩ ∧
        (have : Fintype (H.induce ({xk}ᶜ : Set _)).ConnectedComponent := fintypeConnectedComponent _
         ∑ C : (H.induce ({xk}ᶜ : Set _)).ConnectedComponent,
           (have : Fintype C := Fintype.ofFinite _; vptSum C.toSimpleGraph)) =
          ((starSizeList G φ).getD k 0 - 1) +
            (if a < k then vptSum (G.induce (subCat G φ a (k - 1) : Set V)) else 0) +
            (if k < b then vptSum (G.induce (subCat G φ (k + 1) b : Set V)) else 0) := by
    intro k hak hkb
    let xk : {v : V // v ∈ (subCat G φ a b : Set V)} :=
      ⟨spineVertexAt φ ⟨k, by omega⟩, by
        refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_Icc.mpr ⟨hak, hkb⟩, ?_⟩)
        simp [show k < p by omega, mem_starCluster_iff]⟩
    exact ⟨xk, rfl, subCat_delete_spineVertex_sum hTree hcard φ hak hkb hb xk rfl⟩
  apply le_antisymm
  · rw [← hH_card, Nat.add_comm, inf'_add_right]
    refine Finset.le_inf' _ _ fun k hk => ?_
    rcases Finset.mem_Icc.mp hk with ⟨hak, hkb⟩
    obtain ⟨xk, _, hsum_k⟩ := hterm_eq k hak hkb
    rw [vptSum_eq_rec hH_conn]
    refine (Finset.inf'_le _ (Finset.mem_univ xk)).trans_eq ?_
    let _ : Fintype (H.induce ({xk}ᶜ : Set _)).ConnectedComponent := fintypeConnectedComponent _
    change Fintype.card _ + ∑ C : (H.induce ({xk}ᶜ : Set _)).ConnectedComponent,
        (have : Fintype C := Fintype.ofFinite _; vptSum C.toSimpleGraph) = _
    rw [hsum_k, Nat.add_comm]
  · by_cases hH3 : 3 ≤ Fintype.card (subCat G φ a b : Set V)
    · rw [vptSum_eq_inf_spine hH_tree hH3]
      refine Finset.le_inf' _ _ fun w hw => ?_
      have hw_deg : 2 ≤ H.degree w := by
        have hpos := degree_pos_of_isTree hH_tree (by omega) w
        have hne1 : H.degree w ≠ 1 :=
          fun h => (mem_spineVertices_iff.mp hw) (mem_treeLeaves_iff.mpr h)
        omega
      have hdeg_le : H.degree w ≤ G.degree w.1 := by
        have hsub : (H.neighborFinset w).image Subtype.val ⊆ G.neighborFinset w.1 := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          exact (G.mem_neighborFinset w.1 y.1).mpr ((H.mem_neighborFinset w y).mp hy)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ Subtype.val_injective] at hle
        exact hle
      have hw_sp : w.1 ∈ spineVertices G := by
        rw [mem_spineVertices_iff, mem_treeLeaves_iff]; omega
      let iw := φ ⟨w.1, hw_sp⟩
      have hw_eq : spineVertexAt φ iw = w.1 := congrArg Subtype.val (φ.symm_apply_apply _)
      have hiw_mem : iw.1 ∈ Finset.Icc a b := by
        have hw2 := w.2
        simp only [Finset.mem_coe, subCat, Finset.mem_biUnion] at hw2
        rcases hw2 with ⟨m, hm, hwm⟩
        have hmp : m < p := lt_of_le_of_lt (Finset.mem_Icc.mp hm).2 hb
        simp only [hmp, ↓reduceDIte] at hwm
        have huniq := (exists_unique_starCluster hTree hcard φ w.1).unique
          hwm ((mem_starCluster_iff φ iw w.1).mpr (Or.inl hw_eq.symm))
        exact (congrArg Fin.val huniq) ▸ hm
      rcases Finset.mem_Icc.mp hiw_mem with ⟨hak, hkb⟩
      obtain ⟨xk, hxk, hsum_k⟩ := hterm_eq iw.1 hak hkb
      have hwx : w = xk := Subtype.ext (hw_eq.symm.trans hxk.symm)
      subst hwx
      let _ : Fintype (H.induce ({w}ᶜ : Set _)).ConnectedComponent := fintypeConnectedComponent _
      change (∑ m ∈ Finset.Icc a b, (starSizeList G φ).getD m 0) + _ ≤
        Fintype.card _ + ∑ C : (H.induce ({w}ᶜ : Set _)).ConnectedComponent,
          (have : Fintype C := Fintype.ofFinite _; vptSum C.toSimpleGraph)
      rw [hH_card, hsum_k]
      exact Nat.add_le_add_left (Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hak, hkb⟩)) _
    · have hH_le2 : Fintype.card (subCat G φ a b : Set V) ≤ 2 := by omega
      have hH_star : IsStar H := by
        by_contra hns
        obtain ⟨e, he⟩ := (not_isStar_iff_exists_internalEdge hH_tree).mp hns
        rcases isInternalEdge_iff.mp he with ⟨_, u, _, rfl, hu, _⟩
        have hdeg_lt : H.degree u < Fintype.card (subCat G φ a b : Set V) := by
          have hsub : H.neighborFinset u ⊆ Finset.univ.erase u := by
            intro z hz
            exact Finset.mem_erase.mpr
              ⟨((H.mem_neighborFinset u z).mp hz).ne.symm, Finset.mem_univ _⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hle
          have := Fintype.card_pos_iff.mpr ⟨u⟩
          rw [SimpleGraph.degree]; omega
        omega
      rw [vptSum_of_isStar hH_star]
      have hinf_le := Finset.inf'_le (f := fun k =>
        ((starSizeList G φ).getD k 0 - 1) +
          (if a < k then vptSum (G.induce (subCat G φ a (k - 1) : Set V)) else 0) +
          (if k < b then vptSum (G.induce (subCat G φ (k + 1) b : Set V)) else 0))
        (Finset.left_mem_Icc.mpr hab)
      have ha_pos : 1 ≤ (starSizeList G φ).getD a 0 := by
        simp only [starSizeList]
        rw [List.getD_eq_getElem _ _ (by simp [show a < p by omega]), List.getElem_ofFn]
        exact Finset.card_pos.mpr ⟨spineVertexAt φ ⟨a, by omega⟩,
          (mem_starCluster_iff φ ⟨a, by omega⟩ _).mpr (Or.inl rfl)⟩
      by_cases hab_eq : a = b
      · subst hab_eq
        simp only [Finset.Icc_self, Finset.sum_singleton, lt_irrefl, ↓reduceIte, add_zero]
          at hH_card hinf_le ⊢
        rw [hH_card]
        omega
      · have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
        have hb_pos : 1 ≤ (starSizeList G φ).getD b 0 := by
          simp only [starSizeList]
          rw [List.getD_eq_getElem _ _ (by simp [hb]), List.getElem_ofFn]
          exact Finset.card_pos.mpr ⟨spineVertexAt φ ⟨b, hb⟩,
            (mem_starCluster_iff φ ⟨b, hb⟩ _).mpr (Or.inl rfl)⟩
        have hsum_ge2 : 2 ≤ ∑ m ∈ Finset.Icc a b, (starSizeList G φ).getD m 0 := by
          have hpair : ({a, b} : Finset ℕ) ⊆ Finset.Icc a b := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hle := Finset.sum_le_sum_of_subset (f := fun m => (starSizeList G φ).getD m 0) hpair
          rw [Finset.sum_pair (ne_of_lt hab_lt)] at hle
          omega
        have hH_eq2 : Fintype.card (subCat G φ a b : Set V) = 2 := by omega
        have hb_eq_succ : b = a + 1 := by
          by_contra hne
          have ha1_pos : 1 ≤ (starSizeList G φ).getD (a + 1) 0 := by
            simp only [starSizeList]
            rw [List.getD_eq_getElem _ _ (by simp [show a + 1 < p by omega]), List.getElem_ofFn]
            exact Finset.card_pos.mpr ⟨spineVertexAt φ ⟨a + 1, by omega⟩,
              (mem_starCluster_iff φ ⟨a + 1, by omega⟩ _).mpr (Or.inl rfl)⟩
          have htr : ({a, a + 1, b} : Finset ℕ) ⊆ Finset.Icc a b := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hle := Finset.sum_le_sum_of_subset (f := fun m => (starSizeList G φ).getD m 0) htr
          rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)] at hle
          omega
        subst hb_eq_succ
        have hIcc2 : Finset.Icc a (a + 1) = {a, a + 1} := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
        rw [hIcc2, Finset.sum_pair (by omega)] at hH_card
        have ha1 : (starSizeList G φ).getD a 0 = 1 := by omega
        have hb1 : (starSizeList G φ).getD (a + 1) 0 = 1 := by omega
        have hR_card : Fintype.card (subCat G φ (a + 1) (a + 1) : Set V) = 1 := by
          rw [card_coe_set_finset, subCat_card hTree hcard φ hb, Finset.Icc_self,
            Finset.sum_singleton, hb1]
        have hR_star : IsStar (G.induce (subCat G φ (a + 1) (a + 1) : Set V)) := by
          rw [subCat_diag φ ⟨a + 1, hb⟩]; exact starCluster_isStar hTree hcard φ ⟨a + 1, hb⟩
        have hR_vpt : vptSum (G.induce (subCat G φ (a + 1) (a + 1) : Set V)) = 1 := by
          rw [vptSum_of_isStar hR_star, hR_card]
        have hsum_eq : ∑ m ∈ Finset.Icc a (a + 1), (starSizeList G φ).getD m 0 = 2 := by
          rw [hIcc2, Finset.sum_pair (by omega), ha1, hb1]
        simp only [lt_irrefl, ↓reduceIte, hab_lt, ha1, hR_vpt, Nat.sub_self, zero_add] at hinf_le
        rw [hH_eq2, hsum_eq]
        omega

end CaterpillarDecompVPT

end Papers.arxiv_2105_12093
