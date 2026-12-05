module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Miller, Branden Stone, "Classifying
   Nearly Complete Intersection Ideals Generated in Degree Two", arXiv:2101.07901 (v1),
   https://arxiv.org/abs/2101.07901. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2101_07901.GraphInversion

/-!
# Five-Vertex Obstruction Trees and Combinatorial NCI Graph Classification

This module formalizes the five-vertex fork obstruction tree $T$, the main combinatorial
classification theorem for NCI graphs on at least five vertices, and the concrete family
evaluations (paths, cycles, stars, and the seven-vertex non-NCI example) from Section 3 of
Miller and Stone (`arXiv:2101.07901v1`):

- **Five-vertex fork tree $T$**: `nciForkTree` on `Fin 5` with tail leaf `0`, degree-two stem `1`,
  degree-three center `2`, and fork leaves `3, 4`, proved to be a tree (`isTree_nciForkTree`)
  non-isomorphic to `pathGraph 5` (`isEmpty_nciForkTree_iso_pathGraph_five`).
- **Combinatorial classification theorem**: `not_isInversionNCI_iff` proves that a connected
  finite graph `G` with `5 ≤ Fintype.card V` fails `IsInversionNCI` if and only if there exist
  vertices `v₁, v₂, v₃, v₄, v₅ : V` such that `v₁` is a leaf in `G.induce {v₁, v₂, v₃, v₄, v₅}`
  and `G.induce {v₁, v₂, v₃, v₄, v₅}` admits a spanning tree isomorphic to `pathGraph 5` or
  `nciForkTree` in which every neighbor of `v₁` has neighborhood cardinality `2` in the spanning
  tree.
- **Concrete graph families and examples**: `isInversionNCI_pathGraph_iff` (`n = 3 ∨ n = 4`),
  `isInversionNCI_cycleGraph_iff` (`n = 3 ∨ n = 4 ∨ n = 5`), `isInversionNCI_starGraph`
  (`2 < Fintype.card V`), and `not_isInversionNCI_sevenVertexExample` (Example 3.4).

## Main declarations

- `Papers.arxiv_2101_07901.nciForkTree`,
  `Papers.arxiv_2101_07901.isTree_nciForkTree`,
  `Papers.arxiv_2101_07901.isLeaf_nciForkTree_iff`,
  `Papers.arxiv_2101_07901.isLeaf_nciForkTree_and_forall_adj_ncard_neighborSet_eq_two_iff`,
  `Papers.arxiv_2101_07901.isEmpty_nciForkTree_iso_pathGraph_five`
- `Papers.arxiv_2101_07901.HasObstructionTuple`,
  `Papers.arxiv_2101_07901.not_isInversionNCI_iff`
- `Papers.arxiv_2101_07901.not_isInversionNCI_pathGraph_of_four_lt`,
  `Papers.arxiv_2101_07901.isInversionNCI_pathGraph_iff`,
  `Papers.arxiv_2101_07901.not_isInversionNCI_cycleGraph_of_five_lt`,
  `Papers.arxiv_2101_07901.isInversionNCI_cycleGraph_iff`,
  `Papers.arxiv_2101_07901.isInversionNCI_starGraph`,
  `Papers.arxiv_2101_07901.sevenVertexExampleGraph`,
  `Papers.arxiv_2101_07901.not_isInversionNCI_sevenVertexExampleGraph`

## Source correspondence

Corresponds to `arXiv:2101.07901v1`:
- Section 3, Example 3.4: `sevenVertexExampleGraph`,
  `not_isInversionNCI_sevenVertexExampleGraph`, `isInversionNCI_pathGraph_iff`,
  `isInversionNCI_cycleGraph_iff`, `isInversionNCI_starGraph`.
- Section 3, obstruction tree $T$ and Theorem 3.7 (``, combinatorial core):
  `nciForkTree`, `isTree_nciForkTree`, `isEmpty_nciForkTree_iso_pathGraph_five`,
  `HasObstructionTuple`, `not_isInversionNCI_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_07901

open SimpleGraph

/-! ### 1. The Five-Vertex Fork Tree and Main Combinatorial Classification -/

section ForkTreeAndClassification

/-- The **five-vertex NCI fork tree** `nciForkTree` ($T$) on `Fin 5`: tail leaf `0`, degree-two
stem `1`, degree-three center `2`, and fork leaves `3` and `4`, with undirected edges
`{0, 1}`, `{1, 2}`, `{2, 3}`, and `{2, 4}`. -/
def nciForkTree : SimpleGraph (Fin 5) where
  Adj i j := s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(2, 4)
  symm.symm _ _ h := by rwa [Sym2.eq_swap]
  loopless.irrefl i := by fin_cases i <;> decide

/-- Definitional unfolding of adjacency in `nciForkTree`. -/
theorem nciForkTree_def :
    nciForkTree.Adj = fun i j ↦
      s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(2, 4) := rfl

/-- Characterization of adjacency in `nciForkTree`. -/
@[simp, grind =] theorem nciForkTree_adj (i j : Fin 5) :
    nciForkTree.Adj i j ↔
      s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(2, 4) := Iff.rfl

/-- Decidable adjacency instance for `nciForkTree`. -/
instance instDecidableRelNciForkTreeAdj : DecidableRel nciForkTree.Adj :=
  fun i j ↦ inferInstanceAs (Decidable
    (s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(2, 3) ∨ s(i, j) = s(2, 4)))

/-- The five-vertex fork graph `nciForkTree` is a tree. -/
theorem isTree_nciForkTree : nciForkTree.IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨?_, ?_⟩
  · have hr : ∀ v : Fin 5, nciForkTree.Reachable v 2 := fun v ↦ by
      fin_cases v
      · exact (Adj.reachable (by decide : nciForkTree.Adj 0 1)).trans (Adj.reachable (by decide))
      · exact Adj.reachable (by decide)
      · exact .refl _
      · exact Adj.reachable (by decide)
      · exact Adj.reachable (by decide)
    exact ⟨fun u v ↦ (hr u).trans (hr v).symm⟩
  · have hcard : nciForkTree.edgeFinset.card = 4 := by decide
    rw [Nat.card_coe_set_eq, ← coe_edgeFinset, Set.ncard_coe_finset, hcard,
      Nat.card_eq_fintype_card]
    decide

/-- Vertex `0` has degree `1` in `nciForkTree`. -/
@[simp] theorem degree_nciForkTree_zero : nciForkTree.degree 0 = 1 := by decide

/-- Vertex `1` has degree `2` in `nciForkTree`. -/
@[simp] theorem degree_nciForkTree_one : nciForkTree.degree 1 = 2 := by decide

/-- Vertex `2` has degree `3` in `nciForkTree`. -/
@[simp] theorem degree_nciForkTree_two : nciForkTree.degree 2 = 3 := by decide

/-- Vertex `3` has degree `1` in `nciForkTree`. -/
@[simp] theorem degree_nciForkTree_three : nciForkTree.degree 3 = 1 := by decide

/-- Vertex `4` has degree `1` in `nciForkTree`. -/
@[simp] theorem degree_nciForkTree_four : nciForkTree.degree 4 = 1 := by decide

/-- `(nciForkTree.neighborSet 0).ncard = 1`. -/
theorem ncard_neighborSet_nciForkTree_zero : (nciForkTree.neighborSet 0).ncard = 1 := by
  rw [ncard_neighborSet, degree_nciForkTree_zero]

/-- `(nciForkTree.neighborSet 1).ncard = 2`. -/
theorem ncard_neighborSet_nciForkTree_one : (nciForkTree.neighborSet 1).ncard = 2 := by
  rw [ncard_neighborSet, degree_nciForkTree_one]

/-- `(nciForkTree.neighborSet 2).ncard = 3`. -/
theorem ncard_neighborSet_nciForkTree_two : (nciForkTree.neighborSet 2).ncard = 3 := by
  rw [ncard_neighborSet, degree_nciForkTree_two]

/-- `(nciForkTree.neighborSet 3).ncard = 1`. -/
theorem ncard_neighborSet_nciForkTree_three : (nciForkTree.neighborSet 3).ncard = 1 := by
  rw [ncard_neighborSet, degree_nciForkTree_three]

/-- `(nciForkTree.neighborSet 4).ncard = 1`. -/
theorem ncard_neighborSet_nciForkTree_four : (nciForkTree.neighborSet 4).ncard = 1 := by
  rw [ncard_neighborSet, degree_nciForkTree_four]

/-- The leaves of `nciForkTree` are `0`, `3`, and `4`. -/
theorem isLeaf_nciForkTree_iff (i : Fin 5) :
    nciForkTree.IsLeaf i ↔ i = 0 ∨ i = 3 ∨ i = 4 := by
  rw [isLeaf_iff_degree_eq_one]; fin_cases i <;> decide

/-- Vertex `0` is the unique leaf of `nciForkTree` whose neighbor in `nciForkTree` has two
neighbors. -/
theorem isLeaf_nciForkTree_and_forall_adj_ncard_neighborSet_eq_two_iff (i : Fin 5) :
    (nciForkTree.IsLeaf i ∧
        ∀ j : Fin 5, nciForkTree.Adj i j → (nciForkTree.neighborSet j).ncard = 2) ↔ i = 0 := by
  simp only [isLeaf_nciForkTree_iff, ncard_neighborSet]; fin_cases i <;> decide

/-- Degree form of `isLeaf_nciForkTree_and_forall_adj_ncard_neighborSet_eq_two_iff`. -/
theorem isLeaf_nciForkTree_and_forall_adj_degree_eq_two_iff (i : Fin 5) :
    (nciForkTree.IsLeaf i ∧ ∀ j : Fin 5, nciForkTree.Adj i j → nciForkTree.degree j = 2) ↔
      i = 0 := by
  simpa only [ncard_neighborSet] using
    isLeaf_nciForkTree_and_forall_adj_ncard_neighborSet_eq_two_iff i

/-- The fork tree `nciForkTree` is not isomorphic to `pathGraph 5`. -/
theorem isEmpty_nciForkTree_iso_pathGraph_five : IsEmpty (nciForkTree ≃g pathGraph 5) := by
  refine ⟨fun e ↦ ?_⟩
  have hdeg : (pathGraph 5).degree (e 2) = 3 := (e.degree_eq 2).trans degree_nciForkTree_two
  generalize e 2 = k at hdeg
  fin_cases k <;> revert hdeg <;> decide

private lemma exists_walk_getVert_end {V : Type*} {G : SimpleGraph V} {u w : V}
    (r : G.Walk u w) : ∀ k ≤ r.length, ∃ s : G.Walk (r.getVert k) w, s.length = r.length - k := by
  induction r with
  | nil => intro k hk; obtain rfl : k = 0 := Nat.le_zero.mp hk; exact ⟨Walk.nil, rfl⟩
  | @cons _ _ _ hab r' ih =>
    intro k hk
    cases k with
    | zero => exact ⟨Walk.cons hab r', rfl⟩
    | succ k' =>
      rw [Walk.length_cons] at hk
      obtain ⟨s, hs⟩ := ih k' (Nat.le_of_succ_le_succ hk)
      rw [Walk.getVert_cons_succ, Walk.length_cons, Nat.succ_sub_succ_eq_sub]
      exact ⟨s, hs⟩

private lemma iso_ncard_neighborSet_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) : (G.neighborSet v).ncard = (H.neighborSet (e v)).ncard := by
  have himg : e '' G.neighborSet v = H.neighborSet (e v) := Set.ext fun w ↦
    ⟨by rintro ⟨u, hu, rfl⟩; exact e.map_adj_iff.mpr hu,
      fun hw ↦ ⟨e.symm w, by simpa using e.symm.map_adj_iff.mpr hw, e.apply_symm_apply w⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

private def fiveTupleFun {V : Type*} (v₁ v₂ v₃ v₄ v₅ : V) :
    Fin 5 → ↥({v₁, v₂, v₃, v₄, v₅} : Set V)
  | 0 => ⟨v₁, by simp⟩
  | 1 => ⟨v₂, by simp⟩
  | 2 => ⟨v₃, by simp⟩
  | 3 => ⟨v₄, by simp⟩
  | 4 => ⟨v₅, by simp⟩

private noncomputable def fiveTupleEquiv {V : Type*} {v₁ v₂ v₃ v₄ v₅ : V}
    (hnodup : ([v₁, v₂, v₃, v₄, v₅] : List V).Nodup) :
    Fin 5 ≃ ↥({v₁, v₂, v₃, v₄, v₅} : Set V) := by
  classical
  refine Equiv.ofBijective (fiveTupleFun v₁ v₂ v₃ v₄ v₅) ⟨fun i j hij ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnodup
    obtain ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩ := hnodup
    have hval := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> simp_all [fiveTupleFun]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨3, rfl⟩; exact ⟨4, rfl⟩]

/-- Five-vertex NCI obstruction condition on `(v₁, v₂, v₃, v₄, v₅)` in `G`: `v₁` is a leaf of
the induced subgraph `H = G.induce {v₁, v₂, v₃, v₄, v₅}` and `H` admits a spanning tree `S`
isomorphic to `pathGraph 5` or `nciForkTree` in which every neighbor of `v₁` in `H` has
neighborhood cardinality `2` in `S`. -/
def HasObstructionTuple {V : Type*} (G : SimpleGraph V) (v₁ v₂ v₃ v₄ v₅ : V) : Prop :=
  let U : Set V := {v₁, v₂, v₃, v₄, v₅}
  let H : SimpleGraph ↥U := G.induce U
  H.IsLeaf ⟨v₁, by simp [U]⟩ ∧
    ∃ S : SimpleGraph ↥U,
      H.IsSpanningTree S.edgeSet ∧
        (Nonempty (S ≃g pathGraph 5) ∨ Nonempty (S ≃g nciForkTree)) ∧
        ∀ u : ↥U, H.Adj ⟨v₁, by simp [U]⟩ u → (S.neighborSet u).ncard = 2

private lemma fiveTuple_obstruction {V : Type*} {G : SimpleGraph V}
    {v₁ v₂ v₃ v₄ v₅ : V} (hnodup : ([v₁, v₂, v₃, v₄, v₅] : List V).Nodup)
    (h12 : G.Adj v₁ v₂) (hn13 : ¬ G.Adj v₁ v₃) (hn14 : ¬ G.Adj v₁ v₄) (hn15 : ¬ G.Adj v₁ v₅)
    (K : SimpleGraph (Fin 5)) (hK_tree : K.IsTree) (hK_deg1 : (K.neighborSet 1).ncard = 2)
    (hK_kind : Nonempty (K ≃g pathGraph 5) ∨ Nonempty (K ≃g nciForkTree))
    (hK_edges : ∀ i j : Fin 5, K.Adj i j →
      G.Adj (fiveTupleFun v₁ v₂ v₃ v₄ v₅ i).1 (fiveTupleFun v₁ v₂ v₃ v₄ v₅ j).1) :
    HasObstructionTuple G v₁ v₂ v₃ v₄ v₅ := by
  let U : Set V := {v₁, v₂, v₃, v₄, v₅}
  let H : SimpleGraph ↥U := G.induce U
  let φ : Fin 5 ≃ ↥U := fiveTupleEquiv hnodup
  have hφ_apply : ∀ i : Fin 5, φ i = fiveTupleFun v₁ v₂ v₃ v₄ v₅ i := fun _ ↦ rfl
  have hleaf : H.IsLeaf ⟨v₁, by simp [U]⟩ := by
    refine ⟨φ 1, by rw [hφ_apply 1]; exact h12, fun u hu ↦ ?_⟩
    obtain ⟨i, rfl⟩ := φ.surjective u
    rw [hφ_apply] at hu
    fin_cases i <;> [exact absurd hu (G.loopless.irrefl v₁); rfl; exact absurd hu hn13;
      exact absurd hu hn14; exact absurd hu hn15]
  let S : SimpleGraph ↥U := K.comap φ.symm
  let eSK : S ≃g K := Iso.comap φ.symm K
  have hSH : S ≤ H := by
    intro x y hxy
    obtain ⟨i, rfl⟩ := φ.surjective x
    obtain ⟨j, rfl⟩ := φ.surjective y
    have hij : K.Adj i j := by simpa [S, φ.symm_apply_apply] using hxy
    change G.Adj (φ i).1 (φ j).1
    rw [hφ_apply i, hφ_apply j]
    exact hK_edges i j hij
  have hkind : Nonempty (S ≃g pathGraph 5) ∨ Nonempty (S ≃g nciForkTree) :=
    hK_kind.elim (fun ⟨f⟩ ↦ Or.inl ⟨eSK.trans f⟩) (fun ⟨f⟩ ↦ Or.inr ⟨eSK.trans f⟩)
  refine ⟨hleaf, S, isSpanningTree_edgeSet_iff.mpr ⟨hSH, eSK.isTree_iff.mpr hK_tree⟩, hkind,
    fun u hu ↦ ?_⟩
  obtain rfl : u = φ 1 := hleaf.eq_of_adj hu (by rw [hφ_apply 1]; exact h12)
  rw [iso_ncard_neighborSet_eq eSK (φ 1), show eSK (φ 1) = 1 from φ.symm_apply_apply 1, hK_deg1]

private lemma fork_obstruction_of_nodup {V : Type*} {G : SimpleGraph V}
    {v₁ v₂ v₃ v₄ v₅ : V} (hnodup : ([v₁, v₂, v₃, v₄, v₅] : List V).Nodup)
    (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄) (h35 : G.Adj v₃ v₅)
    (hn13 : ¬ G.Adj v₁ v₃) (hn14 : ¬ G.Adj v₁ v₄) (hn15 : ¬ G.Adj v₁ v₅) :
    ∃ a₁ a₂ a₃ a₄ a₅ : V, HasObstructionTuple G a₁ a₂ a₃ a₄ a₅ := by
  refine ⟨v₁, v₂, v₃, v₄, v₅, fiveTuple_obstruction hnodup h12 hn13 hn14 hn15
    nciForkTree isTree_nciForkTree ncard_neighborSet_nciForkTree_one (Or.inr ⟨Iso.refl⟩) ?_⟩
  have h_pairs : ∀ i j : Fin 5, nciForkTree.Adj i j →
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) := by decide
  intro i j hij
  rcases h_pairs i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    [exact h12; exact h12.symm; exact h23; exact h23.symm;
      exact h34; exact h34.symm; exact h35; exact h35.symm]

private lemma path_obstruction_of_nodup {V : Type*} {G : SimpleGraph V}
    {v₁ v₂ v₃ v₄ v₅ : V} (hnodup : ([v₁, v₂, v₃, v₄, v₅] : List V).Nodup)
    (h12 : G.Adj v₁ v₂) (h23 : G.Adj v₂ v₃) (h34 : G.Adj v₃ v₄) (h45 : G.Adj v₄ v₅)
    (hn13 : ¬ G.Adj v₁ v₃) (hn14 : ¬ G.Adj v₁ v₄) (hn15 : ¬ G.Adj v₁ v₅) :
    ∃ a₁ a₂ a₃ a₄ a₅ : V, HasObstructionTuple G a₁ a₂ a₃ a₄ a₅ := by
  have hP5_deg1 : ((pathGraph 5).neighborSet 1).ncard = 2 := by rw [ncard_neighborSet]; decide
  refine ⟨v₁, v₂, v₃, v₄, v₅, fiveTuple_obstruction hnodup h12 hn13 hn14 hn15
    (pathGraph 5) (isTree_pathGraph_add_one 4) hP5_deg1 (Or.inl ⟨Iso.refl⟩) ?_⟩
  have h_pairs : ∀ i j : Fin 5, (pathGraph 5).Adj i j →
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) := by decide
  intro i j hij
  rcases h_pairs i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    [exact h12; exact h12.symm; exact h23; exact h23.symm;
      exact h34; exact h34.symm; exact h45; exact h45.symm]

private lemma exists_degree_two_off_leaf_pathGraph_five {i j : Fin 5}
    (hi : (pathGraph 5).IsLeaf i) (hij : (pathGraph 5).Adj i j) :
    ∃ a b c : Fin 5, a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧ c ≠ i ∧ c ≠ j ∧ b ≠ c ∧
      (pathGraph 5).Adj a b ∧ (pathGraph 5).Adj a c := by
  rw [isLeaf_iff_degree_eq_one] at hi
  have hcases : (i = 0 ∧ j = 1) ∨ (i = 4 ∧ j = 3) := by revert i j; decide
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨3, 2, 4, by decide⟩
  · exact ⟨1, 0, 2, by decide⟩

private lemma exists_degree_two_off_leaf_nciForkTree {i j : Fin 5}
    (hi : nciForkTree.IsLeaf i) (hij : nciForkTree.Adj i j)
    (hj : (nciForkTree.neighborSet j).ncard = 2) :
    ∃ a b c : Fin 5, a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧ c ≠ i ∧ c ≠ j ∧ b ≠ c ∧
      nciForkTree.Adj a b ∧ nciForkTree.Adj a c := by
  rw [isLeaf_nciForkTree_iff] at hi
  rw [ncard_neighborSet] at hj
  have hcases : i = 0 ∧ j = 1 := by revert i j; decide
  rcases hcases with ⟨rfl, rfl⟩
  exact ⟨2, 3, 4, by decide⟩

private lemma exists_obstruction_of_not_isInversionNCI {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 5 ≤ Fintype.card V) (hnci : ¬ IsInversionNCI G) :
    ∃ v₁ v₂ v₃ v₄ v₅ : V, HasObstructionTuple G v₁ v₂ v₃ v₄ v₅ := by
  classical
  have hnotCI : ¬ IsEdgeSingletonUnion G :=
    not_isEdgeSingletonUnion_of_three_le_card hG (by omega)
  have hnotall : ¬ ∀ v : V, IsEdgeSingletonUnion (vertexInversion G v) :=
    fun hall ↦ hnci ⟨hnotCI, hall⟩
  push Not at hnotall
  obtain ⟨v, hv⟩ := hnotall
  rw [isEdgeSingletonUnion_vertexInversion_iff] at hv
  push Not at hv
  obtain ⟨w, w', w'', hwv, hw'v, hw''v, hw'w'', hnvw, hnvw', hnvw'', hww', hww''⟩ := hv
  have hex : ∃ n : ℕ, ∃ p : G.Walk v w, p.length = n :=
    let ⟨p₀⟩ := hG.preconnected v w; ⟨p₀.length, p₀, rfl⟩
  obtain ⟨p₀, hp₀_len⟩ := Nat.find_spec hex
  have hp₀_min : ∀ r : G.Walk v w, Nat.find hex ≤ r.length := fun r ↦ Nat.find_min' hex ⟨r, rfl⟩
  let q : G.Walk v w := p₀.bypass
  have hq_path : q.IsPath := p₀.bypass_isPath
  have hq_len : q.length = Nat.find hex :=
    le_antisymm (p₀.length_bypass_le_length.trans_eq hp₀_len) (hp₀_min q)
  have hq_min : ∀ r : G.Walk v w, q.length ≤ r.length := fun r ↦ hq_len ▸ hp₀_min r
  have hq_ge_two : 2 ≤ q.length := by
    by_contra hlt
    rcases (by omega : q.length = 0 ∨ q.length = 1) with h0 | h1
    · exact hwv (Walk.eq_of_length_eq_zero h0).symm
    · have hadj : G.Adj (q.getVert 0) (q.getVert 1) := q.adj_getVert_succ (by omega)
      rw [Walk.getVert_zero, ← h1, Walk.getVert_length] at hadj
      exact hnvw hadj
  have hshort : ∀ k : ℕ, 2 ≤ k → k ≤ q.length → ¬ G.Adj v (q.getVert k) := by
    intro k hk2 hkle hadj
    obtain ⟨s, hs⟩ := exists_walk_getVert_end q k hkle
    have hmin_s := hq_min (Walk.cons hadj s)
    rw [Walk.length_cons, hs] at hmin_s; omega
  have hadj01 : G.Adj v (q.getVert 1) := by
    simpa only [Walk.getVert_zero] using q.adj_getVert_succ (by omega : 0 < q.length)
  rcases (by omega : q.length = 2 ∨ q.length = 3 ∨ 4 ≤ q.length) with hlen2 | hlen3 | hlen4
  · have hadj1w : G.Adj (q.getVert 1) w := by
      have h : G.Adj (q.getVert 1) (q.getVert 2) := q.adj_getVert_succ (by omega : 1 < q.length)
      rwa [← hlen2, Walk.getVert_length] at h
    have hnodup : ([v, q.getVert 1, w, w', w''] : List V).Nodup := by
      simp [G.ne_of_adj hadj01, hwv.symm, hw'v.symm, hw''v.symm, G.ne_of_adj hadj1w,
        show q.getVert 1 ≠ w' from fun h ↦ hnvw' (h ▸ hadj01),
        show q.getVert 1 ≠ w'' from fun h ↦ hnvw'' (h ▸ hadj01),
        G.ne_of_adj hww', G.ne_of_adj hww'', hw'w'']
    exact fork_obstruction_of_nodup hnodup hadj01 hadj1w hww' hww'' hnvw hnvw' hnvw''
  · let z : V := if w' = q.getVert 2 then w'' else w'
    have hz_ne_q2 : z ≠ q.getVert 2 := by
      dsimp only [z]; split_ifs with heq
      · exact fun h ↦ hw'w'' (heq.trans h.symm)
      · exact heq
    have hwz : G.Adj w z := by dsimp only [z]; split_ifs <;> assumption
    have hnvz : ¬ G.Adj v z := by dsimp only [z]; split_ifs <;> assumption
    have hzv : z ≠ v := by dsimp only [z]; split_ifs <;> assumption
    have hadj12 : G.Adj (q.getVert 1) (q.getVert 2) := q.adj_getVert_succ (by omega)
    have hadj2w : G.Adj (q.getVert 2) w := by
      have h : G.Adj (q.getVert 2) (q.getVert 3) := q.adj_getVert_succ (by omega : 2 < q.length)
      rwa [← hlen3, Walk.getVert_length] at h
    have hinj : ∀ {a b : ℕ}, a ≤ 3 → b ≤ 3 → q.getVert a = q.getVert b → a = b :=
      fun ha hb heq ↦ hq_path.getVert_injOn (by simp [hlen3, ha]) (by simp [hlen3, hb]) heq
    have h02 : v ≠ q.getVert 2 := fun h ↦
      absurd (hinj (a := 0) (b := 2) (by omega) (by omega) (by simpa using h)) (by omega)
    have h13 : q.getVert 1 ≠ w := fun h ↦
      absurd (hinj (a := 1) (b := 3) (by omega) (by omega)
        (by simpa [← hlen3] using h)) (by omega)
    have hnodup : ([v, q.getVert 1, q.getVert 2, w, z] : List V).Nodup := by
      simp [G.ne_of_adj hadj01, h02, hwv.symm, hzv.symm, G.ne_of_adj hadj12, h13,
        show q.getVert 1 ≠ z from fun h ↦ hnvz (h ▸ hadj01),
        G.ne_of_adj hadj2w, hz_ne_q2.symm, G.ne_of_adj hwz]
    exact path_obstruction_of_nodup hnodup hadj01 hadj12 hadj2w hwz
      (hshort 2 (by omega) (by omega)) hnvw hnvz
  · have hinj : ∀ {a b : ℕ}, a ≤ 4 → b ≤ 4 → q.getVert a = q.getVert b → a = b :=
      fun ha hb heq ↦ hq_path.getVert_injOn
        (Set.mem_ofPred_eq.mpr (ha.trans hlen4)) (Set.mem_ofPred_eq.mpr (hb.trans hlen4)) heq
    have hne_get : ∀ {a b : ℕ}, a ≤ 4 → b ≤ 4 → a ≠ b → q.getVert a ≠ q.getVert b :=
      fun ha hb hab heq ↦ hab (hinj ha hb heq)
    have hv_ne : ∀ b : ℕ, 1 ≤ b → b ≤ 4 → v ≠ q.getVert b :=
      fun b _ hb4 heq ↦ hne_get (a := 0) (b := b) (by omega) hb4 (by omega)
        ((Walk.getVert_zero q).trans heq)
    have hnodup : ([v, q.getVert 1, q.getVert 2, q.getVert 3, q.getVert 4] : List V).Nodup := by
      simp [hv_ne 1 (by omega) (by omega), hv_ne 2 (by omega) (by omega),
        hv_ne 3 (by omega) (by omega), hv_ne 4 (by omega) (by omega),
        hne_get (a := 1) (b := 2) (by omega) (by omega) (by omega),
        hne_get (a := 1) (b := 3) (by omega) (by omega) (by omega),
        hne_get (a := 1) (b := 4) (by omega) (by omega) (by omega),
        hne_get (a := 2) (b := 3) (by omega) (by omega) (by omega),
        hne_get (a := 2) (b := 4) (by omega) (by omega) (by omega),
        hne_get (a := 3) (b := 4) (by omega) (by omega) (by omega)]
    exact path_obstruction_of_nodup hnodup hadj01 (q.adj_getVert_succ (by omega))
      (q.adj_getVert_succ (by omega)) (q.adj_getVert_succ (by omega))
      (hshort 2 (by omega) (by omega)) (hshort 3 (by omega) (by omega))
      (hshort 4 (by omega) (by omega))

private lemma not_isInversionNCI_of_obstruction {V : Type*} {G : SimpleGraph V}
    {v₁ v₂ v₃ v₄ v₅ : V} (hobs : HasObstructionTuple G v₁ v₂ v₃ v₄ v₅) :
    ¬ IsInversionNCI G := by
  obtain ⟨hleaf, S, hspan, hkind, hdeg2⟩ := hobs
  intro hnci
  let U : Set V := {v₁, v₂, v₃, v₄, v₅}
  let H : SimpleGraph ↥U := G.induce U
  let v₁' : ↥U := ⟨v₁, by simp [U]⟩
  obtain ⟨hSH, _⟩ := isSpanningTree_edgeSet_iff.mp hspan
  have extract : ∀ {K : SimpleGraph (Fin 5)}, (S ≃g K) →
      (∀ k : Fin 5, ∃ l : Fin 5, K.Adj k l) →
      (∀ i j : Fin 5, K.IsLeaf i → K.Adj i j → (K.neighborSet j).ncard = 2 →
        ∃ a b c : Fin 5, a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧ c ≠ i ∧ c ≠ j ∧ b ≠ c ∧
          K.Adj a b ∧ K.Adj a c) → False := by
    intro K e hall hfind
    obtain ⟨l, hl⟩ := hall (e v₁')
    let u₀ : ↥U := e.symm l
    have hSu₀ : S.Adj v₁' u₀ := by simpa [u₀] using e.symm.map_adj_iff.mpr hl
    have hHu₀ : H.Adj v₁' u₀ := hSH hSu₀
    have hSleaf : S.IsLeaf v₁' := ⟨u₀, hSu₀, fun w hw ↦ hleaf.eq_of_adj (hSH hw) hHu₀⟩
    have hKncard : (K.neighborSet (e u₀)).ncard = 2 := by
      rw [← iso_ncard_neighborSet_eq e u₀, hdeg2 u₀ hHu₀]
    obtain ⟨a, b, c, hai, haj, hbi, hbj, hci, hcj, hbc, hab, hac⟩ :=
      hfind (e v₁') (e u₀) ((e.isLeaf_iff v₁').mp hSleaf) (e.map_adj_iff.mpr hSu₀) hKncard
    let x : ↥U := e.symm a
    let y : ↥U := e.symm b
    let z : ↥U := e.symm c
    exact isEdgeSingletonUnion_vertexInversion_iff.mp (hnci.2 v₁)
      ⟨x.1, y.1, z.1,
        fun h ↦ hai (by simpa [x] using congrArg e (Subtype.ext h : x = v₁')),
        fun h ↦ hbi (by simpa [y] using congrArg e (Subtype.ext h : y = v₁')),
        fun h ↦ hci (by simpa [z] using congrArg e (Subtype.ext h : z = v₁')),
        fun h ↦ hbc (by simpa [y, z] using congrArg e (Subtype.ext h)),
        fun h ↦ haj (by simpa [x] using congrArg e (hleaf.eq_of_adj h hHu₀)),
        fun h ↦ hbj (by simpa [y] using congrArg e (hleaf.eq_of_adj h hHu₀)),
        fun h ↦ hcj (by simpa [z] using congrArg e (hleaf.eq_of_adj h hHu₀)),
        hSH (by simpa [x, y] using e.symm.map_adj_iff.mpr hab),
        hSH (by simpa [x, z] using e.symm.map_adj_iff.mpr hac)⟩
  rcases hkind with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact extract e
      (fun k ↦ by fin_cases k <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩;
        exact ⟨1, by decide⟩; exact ⟨2, by decide⟩; exact ⟨3, by decide⟩])
      (fun i j hi hij _ ↦ exists_degree_two_off_leaf_pathGraph_five hi hij)
  · exact extract e
      (fun k ↦ by fin_cases k <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩;
        exact ⟨1, by decide⟩; exact ⟨2, by decide⟩; exact ⟨2, by decide⟩])
      (fun i j hi hij hj ↦ exists_degree_two_off_leaf_nciForkTree hi hij hj)

/-- **Main Combinatorial Classification of NCI Graphs**: for a connected finite simple graph `G`
on at least `5` vertices, `G` fails `IsInversionNCI` if and only if there exist vertices
`v₁, v₂, v₃, v₄, v₅` such that `HasObstructionTuple G v₁ v₂ v₃ v₄ v₅` holds. -/
theorem not_isInversionNCI_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 5 ≤ Fintype.card V) :
    ¬ IsInversionNCI G ↔ ∃ v₁ v₂ v₃ v₄ v₅ : V, HasObstructionTuple G v₁ v₂ v₃ v₄ v₅ :=
  ⟨exists_obstruction_of_not_isInversionNCI hG hcard,
    fun ⟨_, _, _, _, _, hobs⟩ ↦ not_isInversionNCI_of_obstruction hobs⟩

end ForkTreeAndClassification

/-! ### 2. Concrete Graph Families and Examples -/

section ConcreteFamilies

/-- For `n > 4`, the path graph `pathGraph n` fails `IsInversionNCI`. -/
theorem not_isInversionNCI_pathGraph_of_four_lt {n : ℕ} (hn : 4 < n) :
    ¬ IsInversionNCI (pathGraph n) := by
  intro hG
  apply isEdgeSingletonUnion_vertexInversion_iff.mp (hG.2 ⟨0, by omega⟩)
  exact ⟨⟨3, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩,
    by simp [Fin.ext_iff], by simp [Fin.ext_iff], by simp [Fin.ext_iff], by simp [Fin.ext_iff],
    by simp [pathGraph_adj], by simp [pathGraph_adj], by simp [pathGraph_adj],
    by simp [pathGraph_adj], by simp [pathGraph_adj]⟩

/-- The path graph `pathGraph n` satisfies `IsInversionNCI` if and only if `n = 3` or `n = 4`. -/
theorem isInversionNCI_pathGraph_iff {n : ℕ} :
    IsInversionNCI (pathGraph n) ↔ n = 3 ∨ n = 4 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    rcases (by omega : n ≤ 2 ∨ 4 < n) with hle | hgt
    · exact not_isInversionNCI_of_card_le_two (by simpa using hle) h
    · exact not_isInversionNCI_pathGraph_of_four_lt hgt h
  · exact isInversionNCI_of_card_eq_three_or_four (connected_pathGraph.mpr (by omega))
      (by simpa using h)

/-- For `n > 5`, the cycle graph `cycleGraph n` fails `IsInversionNCI`. -/
theorem not_isInversionNCI_cycleGraph_of_five_lt {n : ℕ} (hn : 5 < n) :
    ¬ IsInversionNCI (cycleGraph n) := by
  intro hG
  apply isEdgeSingletonUnion_vertexInversion_iff.mp (hG.2 ⟨0, by omega⟩)
  have hadj32 : (cycleGraph n).Adj ⟨3, by omega⟩ ⟨2, by omega⟩ :=
    pathGraph_le_cycleGraph (by simp [pathGraph_adj])
  have hadj34 : (cycleGraph n).Adj ⟨3, by omega⟩ ⟨4, by omega⟩ :=
    pathGraph_le_cycleGraph (by simp [pathGraph_adj])
  have hn0 : ∀ k (hk : k < n), 2 ≤ k → k ≤ 4 → ¬ (cycleGraph n).Adj ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k hk hk2 hk4 hadj
    rw [cycleGraph_adj'] at hadj
    have hsub1 : ((⟨0, by omega⟩ : Fin n) - ⟨k, hk⟩).val = n - k := by
      rw [Fin.coe_sub_iff_lt.mpr (by simp [Fin.lt_def]; omega)]; simp
    have hsub2 : ((⟨k, hk⟩ : Fin n) - ⟨0, by omega⟩).val = k := by
      rw [Fin.sub_val_of_le (by simp [Fin.le_def])]; simp
    rw [hsub1, hsub2] at hadj; omega
  exact ⟨⟨3, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩,
    by simp [Fin.ext_iff], by simp [Fin.ext_iff], by simp [Fin.ext_iff], by simp [Fin.ext_iff],
    hn0 3 (by omega) (by omega) (by omega), hn0 2 (by omega) (by omega) (by omega),
    hn0 4 (by omega) (by omega) (by omega), hadj32, hadj34⟩

/-- The cycle graph `cycleGraph n` satisfies `IsInversionNCI` if and only if `n = 3`, `n = 4`, or
`n = 5`. -/
theorem isInversionNCI_cycleGraph_iff {n : ℕ} :
    IsInversionNCI (cycleGraph n) ↔ n = 3 ∨ n = 4 ∨ n = 5 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    rcases (by omega : n ≤ 2 ∨ 5 < n) with hle | hgt
    · exact not_isInversionNCI_of_card_le_two (by simpa using hle) h
    · exact not_isInversionNCI_cycleGraph_of_five_lt hgt h
  · rcases h with rfl | rfl | rfl
    · exact isInversionNCI_of_card_eq_three_or_four connected_cycleGraph_add_one (Or.inl rfl)
    · exact isInversionNCI_of_card_eq_three_or_four connected_cycleGraph_add_one (Or.inr rfl)
    · refine ⟨not_isEdgeSingletonUnion_of_three_le_card connected_cycleGraph_add_one (by decide),
        fun v ↦ isEdgeSingletonUnion_iff_forall_degree_le_one.mpr ?_⟩
      revert v; decide

/-- Every star graph `starGraph r` on a finite vertex type with more than two vertices satisfies
`IsInversionNCI`. -/
theorem isInversionNCI_starGraph {V : Type*} [Fintype V] (r : V) (hcard : 2 < Fintype.card V) :
    IsInversionNCI (starGraph r) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hconn : (starGraph r).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have hr : ∀ x : V, (starGraph r).Reachable x r := fun x ↦ by
      by_cases hxr : x = r
      · rw [hxr]
      · exact (starGraph_center_adj' (Ne.symm hxr)).reachable
    exact (hr u).trans (hr v).symm
  refine ⟨not_isEdgeSingletonUnion_of_three_le_card hconn (by omega), fun v ↦ ?_⟩
  have hbot : vertexInversion (starGraph r) v = ⊥ := by
    ext x y
    simp only [vertexInversion_adj, bot_adj, iff_false, not_and]
    intro hxy hnvx hnvy
    rcases (starGraph_adj.mp hxy).2 with rfl | rfl
    · exact hnvx (starGraph_center_adj' x.2)
    · exact hnvy (starGraph_center_adj' y.2)
  rw [hbot]
  exact isEdgeSingletonUnion_bot

/-- The seven-vertex non-NCI graph `G` of Example 3.4 on `Fin 7` (`0=a, 1=b, 2=c, 3=d, 4=e,
5=f, 6=g`), with edges `{0,1}, {1,2}, {1,3}, {3,4}, {3,5}, {3,6}, {5,6}`. -/
def sevenVertexExampleGraph : SimpleGraph (Fin 7) where
  Adj i j :=
    s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(1, 3) ∨
    s(i, j) = s(3, 4) ∨ s(i, j) = s(3, 5) ∨ s(i, j) = s(3, 6) ∨ s(i, j) = s(5, 6)
  symm.symm _ _ h := by rwa [Sym2.eq_swap]
  loopless.irrefl i := by fin_cases i <;> decide

/-- Decidable adjacency instance for `sevenVertexExampleGraph`. -/
instance instDecidableRelSevenVertexExampleGraphAdj : DecidableRel sevenVertexExampleGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable
    (s(i, j) = s(0, 1) ∨ s(i, j) = s(1, 2) ∨ s(i, j) = s(1, 3) ∨
      s(i, j) = s(3, 4) ∨ s(i, j) = s(3, 5) ∨ s(i, j) = s(3, 6) ∨ s(i, j) = s(5, 6)))

/-- Inverting vertex `2` (`c`) in `sevenVertexExampleGraph` leaves vertex `3` (`d`) adjacent to
both `4` (`e`) and `5` (`f`), so `vertexInversion sevenVertexExampleGraph 2` is not a complete
intersection and `sevenVertexExampleGraph` is not NCI. -/
theorem not_isInversionNCI_sevenVertexExampleGraph : ¬ IsInversionNCI sevenVertexExampleGraph := by
  intro hG
  apply isEdgeSingletonUnion_vertexInversion_iff.mp (hG.2 2)
  exact ⟨3, 4, 5, by decide⟩

end ConcreteFamilies

end Papers.arxiv_2101_07901

end
