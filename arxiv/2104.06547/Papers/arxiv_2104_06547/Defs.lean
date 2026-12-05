module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Crawford, Sogol Jahanbekam,
   "3-colorability of graphs with minimum degree at least 6", arXiv:2104.06547,
   https://arxiv.org/abs/2104.06547. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GallaiTree

/-!
# List-Coloring Invariants and Induced-Subproblem Calculus

This module develops the foundational definitions and structural invariants for list coloring with
color palette `Fin 3` on finite simple graphs, strictly inside `Papers.arxiv_2104_06547`.

All public definitions and theorem signatures avoid `[DecidableEq V]` and `[DecidableRel G.Adj]`
typeclass binders, expressing whole-graph vertex degrees via `Nat.card (G.neighborSet v)` and
induced subproblems on `(S : Finset V, L : V → Finset (Fin 3))`.

## Main declarations

- **Degree bridge and `Fin 3` list weights**: `natCard_neighborSet_eq_degree`,
  `listVertexWeight`, `listSizeFinset`, `listSizeCount`, `scaledListMeasure`, `listExponent`,
  `listExponent_eq_half_scaledListMeasure`, `scaledListMeasure_eq_sum`,
  `card_le_scaledListMeasure_of_two_le_card`.
- **Whole-graph list-size neighborhoods and low-degree conditions**: `listSizeNeighbors`,
  `listLeTwoNeighbors`, `HasLowDegreeListTwoCondition`, `HasRelaxedLowDegreeCondition`,
  `HasLowDegreeListTwoCondition.toRelaxed`,
  `hasRelaxedLowDegreeCondition_iff_of_two_le_card`,
  `hasLowDegreeListTwoCondition_of_minDegree_ge_six`.
- **Induced-subproblem calculus on `(S, L)`**: `HasSubgraphListColoring`,
  `hasSubgraphListColoring_univ_iff`, `hasSubgraphListColoring_empty`,
  `not_hasSubgraphListColoring_of_empty_mem`, `subNeighbors`, `subListSizeNeighbors`,
  `subListLeTwoNeighbors`, `subListSizeFinset`, `subListSizeCount`, `subScaledMeasure`,
  `subListExponent`, `subScaledMeasure_eq_sum`, `subListExponent_eq_half_subScaledMeasure`,
  `card_subNeighbors_eq_add`, `HasSubgraphRelaxedCondition`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2104.06547v1`):
- Section 1, Theorem 1: `hasLowDegreeListTwoCondition_of_minDegree_ge_six` and
  `listExponent`.
- Section 1, Theorem 3: `HasLowDegreeListTwoCondition` and relaxed inductive
  invariant `HasRelaxedLowDegreeCondition` / `HasSubgraphRelaxedCondition`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_06547

open SimpleGraph
open scoped Finset

/-! ### 1. Whole-Graph List-Size Invariants and Structural Conditions -/

section WholeGraph

variable {V : Type*}

/-- Bridge identifying `Nat.card (G.neighborSet v)` with `G.degree v` whenever `G.neighborSet v`
carries a `Fintype` instance. -/
@[grind =]
theorem natCard_neighborSet_eq_degree {G : SimpleGraph V} (v : V) [Fintype (G.neighborSet v)] :
    Nat.card (G.neighborSet v) = G.degree v := by
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

private lemma card_finset_fin_three_le (s : Finset (Fin 3)) : s.card ≤ 3 := by
  simpa using s.card_le_univ

/-- Integer weight assigned to a color list `s ⊆ Fin 3`: `2` when `s.card = 3`, `1` when
`s.card = 2`, and `0` otherwise. -/
def listVertexWeight (s : Finset (Fin 3)) : ℕ :=
  if s.card = 3 then 2 else if s.card = 2 then 1 else 0

lemma listVertexWeight_def (s : Finset (Fin 3)) :
    listVertexWeight s = if s.card = 3 then 2 else if s.card = 2 then 1 else 0 := by rfl

@[simp, grind =] theorem listVertexWeight_of_card_eq_three {s : Finset (Fin 3)} (h : s.card = 3) :
    listVertexWeight s = 2 := by simp [listVertexWeight, h]

@[simp, grind =] theorem listVertexWeight_of_card_eq_two {s : Finset (Fin 3)} (h : s.card = 2) :
    listVertexWeight s = 1 := by simp [listVertexWeight, h]

@[simp, grind =] theorem listVertexWeight_of_card_le_one {s : Finset (Fin 3)} (h : s.card ≤ 1) :
    listVertexWeight s = 0 := by
  simp [listVertexWeight, show s.card ≠ 3 by omega, show s.card ≠ 2 by omega]

@[simp] theorem listVertexWeight_empty : listVertexWeight ∅ = 0 := by
  simp [listVertexWeight]

theorem listVertexWeight_singleton (c : Fin 3) : listVertexWeight {c} = 0 := by
  simp [listVertexWeight]

theorem listVertexWeight_univ : listVertexWeight Finset.univ = 2 := by
  simp [listVertexWeight]

/-- Every `Fin 3` list has integer weight at most `2`. -/
theorem listVertexWeight_le_two (s : Finset (Fin 3)) : listVertexWeight s ≤ 2 := by
  rw [listVertexWeight_def]; split_ifs <;> omega

/-- Inclusion of `Fin 3` lists preserves `listVertexWeight`. -/
theorem listVertexWeight_mono {s t : Finset (Fin 3)} (hst : s ⊆ t) :
    listVertexWeight s ≤ listVertexWeight t := by
  have := Finset.card_le_card hst; have := card_finset_fin_three_le t
  rw [listVertexWeight_def, listVertexWeight_def]; split_ifs <;> omega

/-- Any `Fin 3` list of cardinality at least `2` has weight at least `1`. -/
theorem one_le_listVertexWeight_of_two_le_card {s : Finset (Fin 3)} (hs : 2 ≤ s.card) :
    1 ≤ listVertexWeight s := by
  have := card_finset_fin_three_le s; rw [listVertexWeight_def]; split_ifs <;> omega

private lemma sum_listVertexWeight_eq (S : Finset V) (L : V → Finset (Fin 3)) :
    ∑ v ∈ S, listVertexWeight (L v) =
      2 * (S.filter fun v ↦ (L v).card = 3).card +
        (S.filter fun v ↦ (L v).card = 2).card := by
  have hpt : ∀ v : V, listVertexWeight (L v) =
      2 * (if (L v).card = 3 then 1 else 0) + (if (L v).card = 2 then 1 else 0) := fun v ↦ by
    rw [listVertexWeight_def]; split_ifs <;> omega
  rw [Finset.sum_congr rfl fun v _ ↦ hpt v, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_boole, Nat.cast_id]

/-- Set of vertices in a finite type `V` whose list under `L` has cardinality `k`. -/
noncomputable def listSizeFinset [Fintype V] (L : V → Finset (Fin 3)) (k : ℕ) : Finset V := by
  classical exact Finset.univ.filter fun v ↦ (L v).card = k

lemma listSizeFinset_def [Fintype V] (L : V → Finset (Fin 3)) (k : ℕ) :
    listSizeFinset L k = (by classical exact Finset.univ.filter fun v ↦ (L v).card = k) := by rfl

@[simp, grind =] theorem mem_listSizeFinset [Fintype V] {L : V → Finset (Fin 3)} {k : ℕ} {v : V} :
    v ∈ listSizeFinset L k ↔ (L v).card = k := by classical simp [listSizeFinset]

/-- Number of vertices `n_k` in `V` whose list under `L` has cardinality `k`. -/
noncomputable def listSizeCount [Fintype V] (L : V → Finset (Fin 3)) (k : ℕ) : ℕ :=
  (listSizeFinset L k).card

lemma listSizeCount_def [Fintype V] (L : V → Finset (Fin 3)) (k : ℕ) :
    listSizeCount L k = (listSizeFinset L k).card := by rfl

@[simp, grind =] theorem card_listSizeFinset [Fintype V] (L : V → Finset (Fin 3)) (k : ℕ) :
    (listSizeFinset L k).card = listSizeCount L k := by rfl

/-- Scaled integer measure `2 * n_3 + n_2` of a list assignment `L : V → Finset (Fin 3)`. -/
noncomputable def scaledListMeasure [Fintype V] (L : V → Finset (Fin 3)) : ℕ :=
  2 * listSizeCount L 3 + listSizeCount L 2

lemma scaledListMeasure_def [Fintype V] (L : V → Finset (Fin 3)) :
    scaledListMeasure L = 2 * listSizeCount L 3 + listSizeCount L 2 := by rfl

/-- Real branching exponent `n_3 + 0.5 * n_2` governing the complexity bound
`1.3196^{n_3 + 0.5 n_2}` for `Fin 3` list coloring. -/
noncomputable def listExponent [Fintype V] (L : V → Finset (Fin 3)) : ℝ :=
  (listSizeCount L 3 : ℝ) + 0.5 * (listSizeCount L 2 : ℝ)

lemma listExponent_def [Fintype V] (L : V → Finset (Fin 3)) :
    listExponent L = (listSizeCount L 3 : ℝ) + 0.5 * (listSizeCount L 2 : ℝ) := by rfl

/-- The real list exponent `n_3 + 0.5 * n_2` equals half the integer measure `2 * n_3 + n_2`. -/
theorem listExponent_eq_half_scaledListMeasure [Fintype V] (L : V → Finset (Fin 3)) :
    listExponent L = (scaledListMeasure L : ℝ) / 2 := by
  rw [listExponent_def, scaledListMeasure_def]; push_cast; ring

/-- The real list exponent `listExponent L` is always nonnegative. -/
theorem listExponent_nonneg [Fintype V] (L : V → Finset (Fin 3)) : 0 ≤ listExponent L := by
  rw [listExponent_eq_half_scaledListMeasure]; positivity

/-- The scaled list measure `2 * n_3 + n_2` equals the sum of `listVertexWeight (L v)` over `V`. -/
theorem scaledListMeasure_eq_sum [Fintype V] (L : V → Finset (Fin 3)) :
    scaledListMeasure L = ∑ v : V, listVertexWeight (L v) := by
  rw [sum_listVertexWeight_eq Finset.univ L]
  simp [scaledListMeasure_def, listSizeCount_def, listSizeFinset_def]

/-- When every vertex has list size at least `2`, `Fintype.card V ≤ scaledListMeasure L`. -/
theorem card_le_scaledListMeasure_of_two_le_card [Fintype V] {L : V → Finset (Fin 3)}
    (hL : ∀ v : V, 2 ≤ (L v).card) : Fintype.card V ≤ scaledListMeasure L := by
  rw [scaledListMeasure_eq_sum, ← Finset.card_univ, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun v _ ↦ one_le_listVertexWeight_of_two_le_card (hL v)

/-- Finset of neighbors of `v` in `G` whose list under `L` has cardinality `k`. -/
noncomputable def listSizeNeighbors [Fintype V] (G : SimpleGraph V) (L : V → Finset (Fin 3))
    (k : ℕ) (v : V) : Finset V := by
  classical exact (G.neighborFinset v).filter fun w ↦ (L w).card = k

lemma listSizeNeighbors_def [Fintype V] (G : SimpleGraph V) (L : V → Finset (Fin 3))
    (k : ℕ) (v : V) : listSizeNeighbors G L k v =
      (by classical exact (G.neighborFinset v).filter fun w ↦ (L w).card = k) := by rfl

@[simp, grind =] theorem mem_listSizeNeighbors [Fintype V] {G : SimpleGraph V}
    {L : V → Finset (Fin 3)} {k : ℕ} {v w : V} :
    w ∈ listSizeNeighbors G L k v ↔ G.Adj v w ∧ (L w).card = k := by
  classical simp [listSizeNeighbors]

/-- Finset of neighbors of `v` in `G` whose list under `L` has cardinality at most `2`. -/
noncomputable def listLeTwoNeighbors [Fintype V] (G : SimpleGraph V) (L : V → Finset (Fin 3))
    (v : V) : Finset V := by
  classical exact (G.neighborFinset v).filter fun w ↦ (L w).card ≤ 2

lemma listLeTwoNeighbors_def [Fintype V] (G : SimpleGraph V) (L : V → Finset (Fin 3)) (v : V) :
    listLeTwoNeighbors G L v =
      (by classical exact (G.neighborFinset v).filter fun w ↦ (L w).card ≤ 2) := by rfl

@[simp, grind =] theorem mem_listLeTwoNeighbors [Fintype V] {G : SimpleGraph V}
    {L : V → Finset (Fin 3)} {v w : V} :
    w ∈ listLeTwoNeighbors G L v ↔ G.Adj v w ∧ (L w).card ≤ 2 := by
  classical simp [listLeTwoNeighbors]

/-- Every list-size-`2` neighbor of `v` is a list-size-at-most-`2` neighbor of `v`. -/
theorem listSizeNeighbors_two_subset_listLeTwoNeighbors [Fintype V] (G : SimpleGraph V)
    (L : V → Finset (Fin 3)) (v : V) :
    listSizeNeighbors G L 2 v ⊆ listLeTwoNeighbors G L v := fun _ hw ↦
  let ⟨hadj, hcard⟩ := mem_listSizeNeighbors.mp hw; mem_listLeTwoNeighbors.mpr ⟨hadj, hcard.le⟩

/-- Structural condition requiring every vertex of degree at most `5` with a list of size `3`
to have at least `3` neighbors with lists of size `2`. -/
def HasLowDegreeListTwoCondition [Fintype V] (G : SimpleGraph V) (L : V → Finset (Fin 3)) :
    Prop :=
  ∀ v : V, Nat.card (G.neighborSet v) ≤ 5 → (L v).card = 3 → 3 ≤ (listSizeNeighbors G L 2 v).card

lemma hasLowDegreeListTwoCondition_def [Fintype V] (G : SimpleGraph V) (L : V → Finset (Fin 3)) :
    HasLowDegreeListTwoCondition G L = ∀ v : V, Nat.card (G.neighborSet v) ≤ 5 →
      (L v).card = 3 → 3 ≤ (listSizeNeighbors G L 2 v).card := by rfl

@[grind =] theorem hasLowDegreeListTwoCondition_iff [Fintype V] {G : SimpleGraph V}
    {L : V → Finset (Fin 3)} : HasLowDegreeListTwoCondition G L ↔
      ∀ v : V, Nat.card (G.neighborSet v) ≤ 5 → (L v).card = 3 →
        3 ≤ (listSizeNeighbors G L 2 v).card := by rfl

/-- Relaxed inductive condition requiring every vertex of degree at most `5` with a list of size
`3` to have at least `3` neighbors with lists of size at most `2`. -/
def HasRelaxedLowDegreeCondition [Fintype V] (G : SimpleGraph V) (L : V → Finset (Fin 3)) :
    Prop :=
  ∀ v : V, Nat.card (G.neighborSet v) ≤ 5 → (L v).card = 3 → 3 ≤ (listLeTwoNeighbors G L v).card

lemma hasRelaxedLowDegreeCondition_def [Fintype V] (G : SimpleGraph V) (L : V → Finset (Fin 3)) :
    HasRelaxedLowDegreeCondition G L = ∀ v : V, Nat.card (G.neighborSet v) ≤ 5 →
      (L v).card = 3 → 3 ≤ (listLeTwoNeighbors G L v).card := by rfl

@[grind =] theorem hasRelaxedLowDegreeCondition_iff [Fintype V] {G : SimpleGraph V}
    {L : V → Finset (Fin 3)} : HasRelaxedLowDegreeCondition G L ↔
      ∀ v : V, Nat.card (G.neighborSet v) ≤ 5 → (L v).card = 3 →
        3 ≤ (listLeTwoNeighbors G L v).card := by rfl

/-- `HasLowDegreeListTwoCondition` implies the relaxed invariant `HasRelaxedLowDegreeCondition`. -/
theorem HasLowDegreeListTwoCondition.toRelaxed [Fintype V] {G : SimpleGraph V}
    {L : V → Finset (Fin 3)} (h : HasLowDegreeListTwoCondition G L) :
    HasRelaxedLowDegreeCondition G L := fun v hdeg hLv ↦
  (h v hdeg hLv).trans (Finset.card_le_card (listSizeNeighbors_two_subset_listLeTwoNeighbors G L v))

/-- When all vertices have list size at least `2`, `HasRelaxedLowDegreeCondition` and
`HasLowDegreeListTwoCondition` are equivalent. -/
theorem hasRelaxedLowDegreeCondition_iff_of_two_le_card [Fintype V] {G : SimpleGraph V}
    {L : V → Finset (Fin 3)} (hL : ∀ v : V, 2 ≤ (L v).card) :
    HasRelaxedLowDegreeCondition G L ↔ HasLowDegreeListTwoCondition G L := by
  have heq : ∀ v : V, listLeTwoNeighbors G L v = listSizeNeighbors G L 2 v := fun v ↦ by
    ext w; simp only [mem_listLeTwoNeighbors, mem_listSizeNeighbors]
    exact and_congr_right fun _ ↦ ⟨fun hle ↦ le_antisymm hle (hL w), le_of_eq⟩
  simp only [hasRelaxedLowDegreeCondition_iff, hasLowDegreeListTwoCondition_iff, heq]

/-- Any graph of minimum degree at least `6` satisfies `HasLowDegreeListTwoCondition` for every
list assignment `L`. -/
theorem hasLowDegreeListTwoCondition_of_minDegree_ge_six [Fintype V] {G : SimpleGraph V}
    (L : V → Finset (Fin 3)) (hdeg : ∀ v : V, 6 ≤ Nat.card (G.neighborSet v)) :
    HasLowDegreeListTwoCondition G L := fun v hv _ ↦
  absurd hv (not_le_of_gt (lt_of_lt_of_le (by decide : 5 < 6) (hdeg v)))

end WholeGraph

/-! ### 2. Induced-Subproblem Calculus on `(S : Finset V, L : V → Finset (Fin 3))` -/

section SubproblemCalculus

variable {V : Type*}

/-- List-colorability of the induced subgraph `G[S]` with respect to `L : V → Finset (Fin 3)`. -/
def HasSubgraphListColoring (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3)) : Prop :=
  (G.induce (S : Set V)).HasListColoring (fun x : S ↦ L x.1)

lemma hasSubgraphListColoring_def (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3)) :
    HasSubgraphListColoring G S L =
      (G.induce (S : Set V)).HasListColoring (fun x : S ↦ L x.1) := by rfl

@[grind =] theorem hasSubgraphListColoring_iff {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} : HasSubgraphListColoring G S L ↔
      ∃ c : (G.induce (S : Set V)).Coloring (Fin 3), ∀ x : S, c x ∈ L x.1 := by rfl

/-- Characterization of `HasSubgraphListColoring` via total functions `f : V → Fin 3` proper and
list-valid on `S`. -/
theorem hasSubgraphListColoring_iff_exists_fn {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} :
    HasSubgraphListColoring G S L ↔
      ∃ f : V → Fin 3, (∀ v ∈ S, f v ∈ L v) ∧ (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → f u ≠ f v) := by
  classical
  rw [hasSubgraphListColoring_iff]
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨fun v ↦ if hv : v ∈ S then C ⟨v, hv⟩ else 0, fun v hv ↦ ?_,
    fun u hu v hv huv ↦ ?_⟩, fun ⟨f, hfL, hfAdj⟩ ↦
      ⟨Coloring.mk (fun x ↦ f x.1) fun {x y} hxy ↦ hfAdj _ x.2 _ y.2 hxy, fun x ↦ hfL x.1 x.2⟩⟩
  · simp only [hv, ↓reduceDIte]; exact hC ⟨v, hv⟩
  · simp only [hu, hv, ↓reduceDIte]; exact C.valid huv

@[simp] theorem hasSubgraphListColoring_univ_iff [Fintype V] {G : SimpleGraph V}
    {L : V → Finset (Fin 3)} : HasSubgraphListColoring G Finset.univ L ↔ G.HasListColoring L := by
  rw [hasSubgraphListColoring_iff_exists_fn, hasListColoring_iff]
  exact ⟨fun ⟨f, hfL, hfAdj⟩ ↦
      ⟨Coloring.mk f fun huv ↦ hfAdj _ (Finset.mem_univ _) _ (Finset.mem_univ _) huv,
        fun v ↦ hfL v (Finset.mem_univ v)⟩,
    fun ⟨C, hC⟩ ↦ ⟨C, fun v _ ↦ hC v, fun _ _ _ _ huv ↦ C.valid huv⟩⟩

@[simp] theorem hasSubgraphListColoring_empty (G : SimpleGraph V) (L : V → Finset (Fin 3)) :
    HasSubgraphListColoring G ∅ L :=
  hasSubgraphListColoring_iff_exists_fn.mpr ⟨fun _ ↦ 0, by simp, by simp⟩

/-- If some vertex `v ∈ S` has an empty color list `L v = ∅`, then `(S, L)` is not list-colorable
in `G`. -/
theorem not_hasSubgraphListColoring_of_empty_mem {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v : V} (hv : v ∈ S) (hLv : L v = ∅) :
    ¬ HasSubgraphListColoring G S L := by
  rw [hasSubgraphListColoring_iff_exists_fn]
  rintro ⟨f, hfL, _⟩; exact Finset.notMem_empty _ (hLv ▸ hfL v hv)

/-- Restricting the vertex set from `S` to `S' ⊆ S` preserves `HasSubgraphListColoring`. -/
theorem HasSubgraphListColoring.mono_finset {G : SimpleGraph V} {S' S : Finset V}
    {L : V → Finset (Fin 3)} (h : HasSubgraphListColoring G S L) (hsub : S' ⊆ S) :
    HasSubgraphListColoring G S' L := by
  rcases hasSubgraphListColoring_iff_exists_fn.mp h with ⟨f, hfL, hfAdj⟩
  exact hasSubgraphListColoring_iff_exists_fn.mpr
    ⟨f, fun v hv ↦ hfL v (hsub hv), fun u hu v hv ↦ hfAdj u (hsub hu) v (hsub hv)⟩

/-- Enlarging color lists pointwise on `S` preserves `HasSubgraphListColoring`. -/
theorem HasSubgraphListColoring.mono_list {G : SimpleGraph V} {S : Finset V}
    {L L' : V → Finset (Fin 3)} (h : HasSubgraphListColoring G S L)
    (hL : ∀ v ∈ S, L v ⊆ L' v) : HasSubgraphListColoring G S L' := by
  rcases hasSubgraphListColoring_iff_exists_fn.mp h with ⟨f, hfL, hfAdj⟩
  exact hasSubgraphListColoring_iff_exists_fn.mpr ⟨f, fun v hv ↦ hL v hv (hfL v hv), hfAdj⟩

/-- List assignments that agree on `S` yield equivalent `HasSubgraphListColoring` predicates. -/
theorem hasSubgraphListColoring_congr_list {G : SimpleGraph V} {S : Finset V}
    {L L' : V → Finset (Fin 3)} (hL : ∀ v ∈ S, L v = L' v) :
    HasSubgraphListColoring G S L ↔ HasSubgraphListColoring G S L' :=
  ⟨fun h ↦ h.mono_list fun v hv ↦ (hL v hv).le, fun h ↦ h.mono_list fun v hv ↦ (hL v hv).ge⟩

/-- Finset of neighbors of `v` in `G` belonging to `S`. -/
noncomputable def subNeighbors (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V := by
  classical exact S.filter (G.Adj v)

lemma subNeighbors_def (G : SimpleGraph V) (S : Finset V) (v : V) :
    subNeighbors G S v = (by classical exact S.filter (G.Adj v)) := by rfl

@[simp, grind =] theorem mem_subNeighbors {G : SimpleGraph V} {S : Finset V} {v w : V} :
    w ∈ subNeighbors G S v ↔ w ∈ S ∧ G.Adj v w := by classical simp [subNeighbors]

/-- Every induced neighbor of `v` in `S` belongs to `S`. -/
theorem subNeighbors_subset (G : SimpleGraph V) (S : Finset V) (v : V) :
    subNeighbors G S v ⊆ S := fun _ hw ↦ (mem_subNeighbors.mp hw).1

/-- No vertex belongs to its own induced neighborhood in `S`. -/
theorem notMem_subNeighbors_self (G : SimpleGraph V) (S : Finset V) (v : V) :
    v ∉ subNeighbors G S v := fun h ↦ G.loopless.irrefl v (mem_subNeighbors.mp h).2

/-- Induced neighborhoods are monotone in the ambient vertex set `S`. -/
theorem subNeighbors_mono {G : SimpleGraph V} {S' S : Finset V} (h : S' ⊆ S) (v : V) :
    subNeighbors G S' v ⊆ subNeighbors G S v := fun _ hw ↦
  mem_subNeighbors.mpr ⟨h (mem_subNeighbors.mp hw).1, (mem_subNeighbors.mp hw).2⟩

@[simp] theorem subNeighbors_empty (G : SimpleGraph V) (v : V) : subNeighbors G ∅ v = ∅ := by
  ext w; simp

@[simp] theorem card_subNeighbors_univ [Fintype V] (G : SimpleGraph V) (v : V) :
    (subNeighbors G Finset.univ v).card = Nat.card (G.neighborSet v) := by
  classical
  have heq : subNeighbors G Finset.univ v = G.neighborFinset v := by
    ext w; simp [mem_neighborFinset]
  rw [heq, card_neighborFinset_eq_degree, natCard_neighborSet_eq_degree]

/-- Induced neighborhood of `v` after erasing `u` from `S`. -/
theorem subNeighbors_erase (G : SimpleGraph V) (S : Finset V) (u v : V) :
    subNeighbors G (by classical exact S.erase u) v =
      (by classical exact (subNeighbors G S v).erase u) := by
  classical ext w; simp [and_assoc]

/-- Finset of neighbors of `v` inside `S` whose list under `L` has cardinality `k`. -/
noncomputable def subListSizeNeighbors (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (k : ℕ) (v : V) : Finset V := by
  classical exact (subNeighbors G S v).filter fun w ↦ (L w).card = k

lemma subListSizeNeighbors_def (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3))
    (k : ℕ) (v : V) : subListSizeNeighbors G S L k v =
      (by classical exact (subNeighbors G S v).filter fun w ↦ (L w).card = k) := by rfl

@[simp, grind =] theorem mem_subListSizeNeighbors {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {k : ℕ} {v w : V} :
    w ∈ subListSizeNeighbors G S L k v ↔ (w ∈ S ∧ G.Adj v w) ∧ (L w).card = k := by
  classical simp [subListSizeNeighbors]

/-- Every list-size-`k` neighbor of `v` in `S` is an induced neighbor of `v` in `S`. -/
theorem subListSizeNeighbors_subset_subNeighbors (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (k : ℕ) (v : V) :
    subListSizeNeighbors G S L k v ⊆ subNeighbors G S v := fun _ hw ↦
  mem_subNeighbors.mpr (mem_subListSizeNeighbors.mp hw).1

@[simp] theorem subListSizeNeighbors_empty (G : SimpleGraph V) (L : V → Finset (Fin 3)) (k : ℕ)
    (v : V) : subListSizeNeighbors G ∅ L k v = ∅ := by ext w; simp

@[simp] theorem subListSizeNeighbors_univ [Fintype V] (G : SimpleGraph V)
    (L : V → Finset (Fin 3)) (k : ℕ) (v : V) :
    subListSizeNeighbors G Finset.univ L k v = listSizeNeighbors G L k v := by ext w; simp

/-- Finset of neighbors of `v` inside `S` whose list under `L` has cardinality at most `2`. -/
noncomputable def subListLeTwoNeighbors (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (v : V) : Finset V := by
  classical exact (subNeighbors G S v).filter fun w ↦ (L w).card ≤ 2

lemma subListLeTwoNeighbors_def (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3))
    (v : V) : subListLeTwoNeighbors G S L v =
      (by classical exact (subNeighbors G S v).filter fun w ↦ (L w).card ≤ 2) := by rfl

@[simp, grind =] theorem mem_subListLeTwoNeighbors {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} {v w : V} :
    w ∈ subListLeTwoNeighbors G S L v ↔ (w ∈ S ∧ G.Adj v w) ∧ (L w).card ≤ 2 := by
  classical simp [subListLeTwoNeighbors]

/-- Every list-size-`≤ 2` neighbor of `v` in `S` belongs to `subNeighbors G S v`. -/
theorem subListLeTwoNeighbors_subset_subNeighbors (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (v : V) :
    subListLeTwoNeighbors G S L v ⊆ subNeighbors G S v := fun _ hw ↦
  mem_subNeighbors.mpr (mem_subListLeTwoNeighbors.mp hw).1

/-- Every list-size-`2` neighbor of `v` in `S` is a list-size-`≤ 2` neighbor of `v` in `S`. -/
theorem subListSizeNeighbors_two_subset_subListLeTwoNeighbors (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (v : V) :
    subListSizeNeighbors G S L 2 v ⊆ subListLeTwoNeighbors G S L v := fun _ hw ↦
  let ⟨hnb, hcard⟩ := mem_subListSizeNeighbors.mp hw; mem_subListLeTwoNeighbors.mpr ⟨hnb, hcard.le⟩

/-- When all vertices in `S` have list size at least `2`, `subListLeTwoNeighbors` coincides with
`subListSizeNeighbors ... 2`. -/
theorem subListLeTwoNeighbors_eq_of_two_le_card {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} (hL : ∀ w ∈ S, 2 ≤ (L w).card) (v : V) :
    subListLeTwoNeighbors G S L v = subListSizeNeighbors G S L 2 v := by
  ext w; simp only [mem_subListLeTwoNeighbors, mem_subListSizeNeighbors]
  exact ⟨fun ⟨hnb, hle⟩ ↦ ⟨hnb, le_antisymm hle (hL w hnb.1)⟩, fun ⟨hnb, heq⟩ ↦ ⟨hnb, heq.le⟩⟩

@[simp] theorem subListLeTwoNeighbors_empty (G : SimpleGraph V) (L : V → Finset (Fin 3)) (v : V) :
    subListLeTwoNeighbors G ∅ L v = ∅ := by ext w; simp

@[simp] theorem subListLeTwoNeighbors_univ [Fintype V] (G : SimpleGraph V)
    (L : V → Finset (Fin 3)) (v : V) :
    subListLeTwoNeighbors G Finset.univ L v = listLeTwoNeighbors G L v := by ext w; simp

/-- Induced list-size-`≤ 2` neighborhood of `v` after erasing `u` from `S`. -/
theorem subListLeTwoNeighbors_erase (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3))
    (u v : V) : subListLeTwoNeighbors G (by classical exact S.erase u) L v =
      (by classical exact (subListLeTwoNeighbors G S L v).erase u) := by
  classical ext w; simp [and_assoc]

/-- Partition of the induced degree `(subNeighbors G S v).card` into neighbors of list size `3`
and neighbors of list size at most `2`. -/
theorem card_subNeighbors_eq_add (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3))
    (v : V) : (subNeighbors G S v).card =
      (subListSizeNeighbors G S L 3 v).card + (subListLeTwoNeighbors G S L v).card := by
  classical
  have hunion : subNeighbors G S v =
      subListSizeNeighbors G S L 3 v ∪ subListLeTwoNeighbors G S L v := by
    ext w; simp only [mem_subNeighbors, Finset.mem_union, mem_subListSizeNeighbors,
      mem_subListLeTwoNeighbors]
    have := card_finset_fin_three_le (L w)
    exact ⟨fun h ↦ if h3 : (L w).card = 3 then Or.inl ⟨h, h3⟩ else Or.inr ⟨h, by omega⟩,
      fun h ↦ h.elim (·.1) (·.1)⟩
  have hdisj : Disjoint (subListSizeNeighbors G S L 3 v) (subListLeTwoNeighbors G S L v) := by
    rw [Finset.disjoint_left]; intro w hw3 hw2
    have := (mem_subListSizeNeighbors.mp hw3).2; have := (mem_subListLeTwoNeighbors.mp hw2).2; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]

/-- Finset of vertices in `S` whose list under `L` has cardinality `k`. -/
noncomputable def subListSizeFinset (S : Finset V) (L : V → Finset (Fin 3)) (k : ℕ) : Finset V := by
  classical exact S.filter fun v ↦ (L v).card = k

lemma subListSizeFinset_def (S : Finset V) (L : V → Finset (Fin 3)) (k : ℕ) :
    subListSizeFinset S L k = (by classical exact S.filter fun v ↦ (L v).card = k) := by rfl

@[simp, grind =] theorem mem_subListSizeFinset {S : Finset V} {L : V → Finset (Fin 3)} {k : ℕ}
    {v : V} : v ∈ subListSizeFinset S L k ↔ v ∈ S ∧ (L v).card = k := by
  classical simp [subListSizeFinset]

/-- Every vertex in `subListSizeFinset S L k` belongs to `S`. -/
theorem subListSizeFinset_subset (S : Finset V) (L : V → Finset (Fin 3)) (k : ℕ) :
    subListSizeFinset S L k ⊆ S := fun _ hv ↦ (mem_subListSizeFinset.mp hv).1

/-- Every list-size-`k` neighbor of `v` in `S` belongs to `subListSizeFinset S L k`. -/
theorem subListSizeNeighbors_subset_subListSizeFinset (G : SimpleGraph V) (S : Finset V)
    (L : V → Finset (Fin 3)) (k : ℕ) (v : V) :
    subListSizeNeighbors G S L k v ⊆ subListSizeFinset S L k := fun _ hw ↦
  let ⟨⟨hwS, _⟩, hcard⟩ := mem_subListSizeNeighbors.mp hw; mem_subListSizeFinset.mpr ⟨hwS, hcard⟩

/-- Distinct list-cardinality classes in `S` are disjoint. -/
theorem disjoint_subListSizeFinset {S : Finset V} {L : V → Finset (Fin 3)} {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (subListSizeFinset S L j) (subListSizeFinset S L k) := by
  classical rw [Finset.disjoint_left]; intro v hvj hvk
  exact hjk ((mem_subListSizeFinset.mp hvj).2.symm.trans (mem_subListSizeFinset.mp hvk).2)

@[simp] theorem subListSizeFinset_empty (L : V → Finset (Fin 3)) (k : ℕ) :
    subListSizeFinset ∅ L k = ∅ := by ext v; simp

@[simp] theorem subListSizeFinset_univ [Fintype V] (L : V → Finset (Fin 3)) (k : ℕ) :
    subListSizeFinset Finset.univ L k = listSizeFinset L k := by ext v; simp

/-- Number of vertices in `S` whose list under `L` has cardinality `k`. -/
noncomputable def subListSizeCount (S : Finset V) (L : V → Finset (Fin 3)) (k : ℕ) : ℕ :=
  (subListSizeFinset S L k).card

lemma subListSizeCount_def (S : Finset V) (L : V → Finset (Fin 3)) (k : ℕ) :
    subListSizeCount S L k = (subListSizeFinset S L k).card := by rfl

@[simp, grind =] theorem card_subListSizeFinset (S : Finset V) (L : V → Finset (Fin 3)) (k : ℕ) :
    (subListSizeFinset S L k).card = subListSizeCount S L k := by rfl

@[simp] theorem subListSizeCount_empty (L : V → Finset (Fin 3)) (k : ℕ) :
    subListSizeCount ∅ L k = 0 := by rw [← card_subListSizeFinset, subListSizeFinset_empty]; rfl

@[simp] theorem subListSizeCount_univ [Fintype V] (L : V → Finset (Fin 3)) (k : ℕ) :
    subListSizeCount Finset.univ L k = listSizeCount L k := by
  rw [← card_subListSizeFinset, subListSizeFinset_univ, card_listSizeFinset]

/-- When all vertices in `S` have list size at least `2`, `S` partitions into `subListSizeFinset`
at `k = 3` and `k = 2`. -/
theorem card_eq_subListSizeCount_three_add_two_of_two_le_card {S : Finset V}
    {L : V → Finset (Fin 3)} (hL : ∀ v ∈ S, 2 ≤ (L v).card) :
    S.card = subListSizeCount S L 3 + subListSizeCount S L 2 := by
  classical
  have hunion : subListSizeFinset S L 3 ∪ subListSizeFinset S L 2 = S := by
    ext v; simp only [Finset.mem_union, mem_subListSizeFinset]
    refine ⟨fun h ↦ h.elim (·.1) (·.1), fun hv ↦ ?_⟩
    have := hL v hv; have := card_finset_fin_three_le (L v)
    exact if h3 : (L v).card = 3 then Or.inl ⟨hv, h3⟩ else Or.inr ⟨hv, by omega⟩
  calc S.card
      = (subListSizeFinset S L 3 ∪ subListSizeFinset S L 2).card := by rw [hunion]
    _ = subListSizeCount S L 3 + subListSizeCount S L 2 :=
        Finset.card_union_of_disjoint (disjoint_subListSizeFinset (by decide))

/-- Scaled integer measure `2 * n_3(S) + n_2(S)` on an induced subproblem `(S, L)`. -/
noncomputable def subScaledMeasure (S : Finset V) (L : V → Finset (Fin 3)) : ℕ :=
  2 * subListSizeCount S L 3 + subListSizeCount S L 2

lemma subScaledMeasure_def (S : Finset V) (L : V → Finset (Fin 3)) :
    subScaledMeasure S L = 2 * subListSizeCount S L 3 + subListSizeCount S L 2 := by rfl

@[simp] theorem subScaledMeasure_empty (L : V → Finset (Fin 3)) : subScaledMeasure ∅ L = 0 := by
  rw [subScaledMeasure_def, subListSizeCount_empty, subListSizeCount_empty]

@[simp] theorem subScaledMeasure_univ [Fintype V] (L : V → Finset (Fin 3)) :
    subScaledMeasure Finset.univ L = scaledListMeasure L := by
  rw [subScaledMeasure_def, subListSizeCount_univ, subListSizeCount_univ, scaledListMeasure_def]

/-- The induced scaled measure equals `∑ v ∈ S, listVertexWeight (L v)`. -/
theorem subScaledMeasure_eq_sum (S : Finset V) (L : V → Finset (Fin 3)) :
    subScaledMeasure S L = ∑ v ∈ S, listVertexWeight (L v) := by
  rw [sum_listVertexWeight_eq S L]
  simp [subScaledMeasure_def, subListSizeCount_def, subListSizeFinset_def]

/-- When all vertices in `S` have list size at least `2`, `S.card ≤ subScaledMeasure S L`. -/
theorem card_le_subScaledMeasure_of_two_le_card {S : Finset V} {L : V → Finset (Fin 3)}
    (hL : ∀ v ∈ S, 2 ≤ (L v).card) : S.card ≤ subScaledMeasure S L := by
  rw [subScaledMeasure_eq_sum, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun v hv ↦ one_le_listVertexWeight_of_two_le_card (hL v hv)

/-- Real branching exponent `n_3(S) + 0.5 * n_2(S)` on an induced subproblem `(S, L)`. -/
noncomputable def subListExponent (S : Finset V) (L : V → Finset (Fin 3)) : ℝ :=
  (subListSizeCount S L 3 : ℝ) + 0.5 * (subListSizeCount S L 2 : ℝ)

lemma subListExponent_def (S : Finset V) (L : V → Finset (Fin 3)) :
    subListExponent S L = (subListSizeCount S L 3 : ℝ) + 0.5 * (subListSizeCount S L 2 : ℝ) :=
  by rfl

@[simp] theorem subListExponent_empty (L : V → Finset (Fin 3)) : subListExponent ∅ L = 0 := by
  rw [subListExponent_def, subListSizeCount_empty, subListSizeCount_empty]; norm_num

@[simp] theorem subListExponent_univ [Fintype V] (L : V → Finset (Fin 3)) :
    subListExponent Finset.univ L = listExponent L := by
  rw [subListExponent_def, subListSizeCount_univ, subListSizeCount_univ, listExponent_def]

/-- The real induced exponent `subListExponent S L` equals half of `subScaledMeasure S L`. -/
theorem subListExponent_eq_half_subScaledMeasure (S : Finset V) (L : V → Finset (Fin 3)) :
    subListExponent S L = (subScaledMeasure S L : ℝ) / 2 := by
  rw [subListExponent_def, subScaledMeasure_def]; push_cast; ring

/-- The real induced exponent `subListExponent S L` is always nonnegative. -/
theorem subListExponent_nonneg (S : Finset V) (L : V → Finset (Fin 3)) :
    0 ≤ subListExponent S L := by rw [subListExponent_eq_half_subScaledMeasure]; positivity

/-- Relaxed inductive structural invariant on an induced subproblem `(S, L)`: every vertex `v ∈ S`
of induced degree at most `5` and list size `3` has at least `3` neighbors in `S` with list size at
most `2`. -/
def HasSubgraphRelaxedCondition (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3)) :
    Prop :=
  ∀ v ∈ S, (subNeighbors G S v).card ≤ 5 → (L v).card = 3 →
    3 ≤ (subListLeTwoNeighbors G S L v).card

lemma hasSubgraphRelaxedCondition_def (G : SimpleGraph V) (S : Finset V) (L : V → Finset (Fin 3)) :
    HasSubgraphRelaxedCondition G S L = ∀ v ∈ S, (subNeighbors G S v).card ≤ 5 →
      (L v).card = 3 → 3 ≤ (subListLeTwoNeighbors G S L v).card := by rfl

@[grind =] theorem hasSubgraphRelaxedCondition_iff {G : SimpleGraph V} {S : Finset V}
    {L : V → Finset (Fin 3)} : HasSubgraphRelaxedCondition G S L ↔
      ∀ v ∈ S, (subNeighbors G S v).card ≤ 5 → (L v).card = 3 →
        3 ≤ (subListLeTwoNeighbors G S L v).card := by rfl

@[simp] theorem hasSubgraphRelaxedCondition_empty (G : SimpleGraph V) (L : V → Finset (Fin 3)) :
    HasSubgraphRelaxedCondition G ∅ L := by simp [hasSubgraphRelaxedCondition_iff]

@[simp] theorem hasSubgraphRelaxedCondition_univ_iff [Fintype V] {G : SimpleGraph V}
    {L : V → Finset (Fin 3)} :
    HasSubgraphRelaxedCondition G Finset.univ L ↔ HasRelaxedLowDegreeCondition G L := by
  simp [hasSubgraphRelaxedCondition_iff, hasRelaxedLowDegreeCondition_iff]

/-- Under `HasSubgraphRelaxedCondition G S L`, any vertex `v ∈ S` with `(L v).card = 3` and
exactly `5` list-size-`3` neighbors in `S` has at least `1` neighbor in `S` of list size at most
`2`. -/
theorem HasSubgraphRelaxedCondition.one_le_subListLeTwoNeighbors_of_eq_five {G : SimpleGraph V}
    {S : Finset V} {L : V → Finset (Fin 3)} (hInv : HasSubgraphRelaxedCondition G S L)
    {v : V} (hv : v ∈ S) (hLv : (L v).card = 3)
    (h5 : (subListSizeNeighbors G S L 3 v).card = 5) :
    1 ≤ (subListLeTwoNeighbors G S L v).card := by
  have := card_subNeighbors_eq_add G S L v; by_contra hlt
  have := hInv v hv (by omega) hLv; omega

/-- Under `HasSubgraphRelaxedCondition G S L`, any vertex `v ∈ S` with `(L v).card = 3` and
exactly `4` list-size-`3` neighbors in `S` has at least `2` neighbors in `S` of list size at most
`2`. -/
theorem HasSubgraphRelaxedCondition.two_le_subListLeTwoNeighbors_of_eq_four {G : SimpleGraph V}
    {S : Finset V} {L : V → Finset (Fin 3)} (hInv : HasSubgraphRelaxedCondition G S L)
    {v : V} (hv : v ∈ S) (hLv : (L v).card = 3)
    (h4 : (subListSizeNeighbors G S L 3 v).card = 4) :
    2 ≤ (subListLeTwoNeighbors G S L v).card := by
  have := card_subNeighbors_eq_add G S L v; by_contra hlt
  have := hInv v hv (by omega) hLv; omega

/-- Under `HasSubgraphRelaxedCondition G S L`, any vertex `v ∈ S` with `(L v).card = 3` and at most
`3` list-size-`3` neighbors in `S` has at least `3` neighbors in `S` of list size at most `2`. -/
theorem HasSubgraphRelaxedCondition.three_le_subListLeTwoNeighbors_of_le_three {G : SimpleGraph V}
    {S : Finset V} {L : V → Finset (Fin 3)} (hInv : HasSubgraphRelaxedCondition G S L)
    {v : V} (hv : v ∈ S) (hLv : (L v).card = 3)
    (hle3 : (subListSizeNeighbors G S L 3 v).card ≤ 3) :
    3 ≤ (subListLeTwoNeighbors G S L v).card := by
  have := card_subNeighbors_eq_add G S L v; by_contra hlt
  exact hlt (hInv v hv (by omega) hLv)

end SubproblemCalculus

end Papers.arxiv_2104_06547
