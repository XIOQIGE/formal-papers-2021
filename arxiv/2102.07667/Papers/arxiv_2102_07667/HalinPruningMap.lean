module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Paul Zerafa, "Ban–Linial's Conjecture
   and treelike snarks", arXiv:2102.07667, https://arxiv.org/abs/2102.07667, DOI:
   https://doi.org/10.1002/jgt.22837. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2102_07667.HalinGraph
import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Pruned Combinatorial Map for Near-Leaf Contraction in Cubic Halin Graphs

This module constructs the pruned vertex set, pruned spanning tree, and pruned planar combinatorial
map obtained by removing a clockwise pair of near leaves from a cubic Halin graph, supporting the
inductive reduction in Jean Paul Zerafa, *"Ban–Linial's Conjecture and treelike snarks"*,
`arXiv:2102.07667` (`Manuscript.tex`, Section 2, lines 131–140, Figure 6 `biggersmaller.pdf`).

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_07667

open SimpleGraph

universe u v

namespace CubicHalinGraph

variable {V : Type u} {D : Type v}
  [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]

/-- Pruned vertex subtype removing a clockwise near-leaf pair `x` and `H.succLeaf x`. -/
abbrev PrunedVert (H : CubicHalinGraph V D) (x : H.Leaf) : Type u :=
  {w : V // w ≠ x.1 ∧ w ≠ (H.succLeaf x).1}

@[simp]
theorem card_prunedVert (H : CubicHalinGraph V D) (x : H.Leaf) :
    Fintype.card (H.PrunedVert x) + 2 = Fintype.card V := by
  rw [Fintype.card_subtype]
  have heq : (Finset.univ.filter fun w : V ↦ w ≠ x.1 ∧ w ≠ (H.succLeaf x).1) =
      (Finset.univ.erase x.1).erase (H.succLeaf x).1 := by ext w; simp [and_comm]
  have hy_mem : (H.succLeaf x).1 ∈ (Finset.univ : Finset V).erase x.1 :=
    Finset.mem_erase.mpr ⟨fun h ↦ H.succLeaf_ne_self x (Subtype.ext h), Finset.mem_univ _⟩
  rw [heq]; have := Finset.card_erase_add_one hy_mem
  have := Finset.card_erase_add_one (Finset.mem_univ x.1); rw [Finset.card_univ] at *; omega

theorem degree_near_parent (H : CubicHalinGraph V D) {x : H.Leaf} {u : V}
    (hux : H.tree.Adj u x.1) : H.tree.degree u = 3 := by
  rw [(H.tree_adj_leaf_iff x u).mp hux.symm]; exact H.degree_leafNeighbor x

private lemma card_sdiff_near_parent (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    (H.tree.neighborFinset u \ {x.1, (H.succLeaf x).1}).card = 1 := by
  have hsub : ({x.1, (H.succLeaf x).1} : Finset V) ⊆ H.tree.neighborFinset u := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact (H.tree.mem_neighborFinset u x.1).mpr hux
    · rw [Finset.mem_singleton.mp hw]; exact (H.tree.mem_neighborFinset u _).mpr huy
  have hne : x.1 ≠ (H.succLeaf x).1 := fun h ↦ H.succLeaf_ne_self x (Subtype.ext h.symm)
  have := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_pair hne, card_neighborFinset_eq_degree, H.degree_near_parent hux] at this
  omega

/-- Unique third neighbor `v` of the common parent `u` of `x` and `H.succLeaf x` in `H.tree`. -/
noncomputable def pruneThirdNeighbor (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) : V :=
  (Finset.card_eq_one.mp (H.card_sdiff_near_parent x hux huy)).choose

lemma mem_sdiff_pruneThirdNeighbor (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    H.tree.neighborFinset u \ {x.1, (H.succLeaf x).1} = {H.pruneThirdNeighbor x hux huy} :=
  (Finset.card_eq_one.mp (H.card_sdiff_near_parent x hux huy)).choose_spec

theorem tree_adj_pruneThirdNeighbor (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    H.tree.Adj u (H.pruneThirdNeighbor x hux huy) := by
  have h : H.pruneThirdNeighbor x hux huy ∈ H.tree.neighborFinset u \ {x.1, (H.succLeaf x).1} := by
    rw [H.mem_sdiff_pruneThirdNeighbor x hux huy]; simp
  exact (H.tree.mem_neighborFinset u _).mp (Finset.sdiff_subset h)

theorem pruneThirdNeighbor_ne_leaf (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    H.pruneThirdNeighbor x hux huy ≠ x.1 := by
  have h : H.pruneThirdNeighbor x hux huy ∈ H.tree.neighborFinset u \ {x.1, (H.succLeaf x).1} := by
    rw [H.mem_sdiff_pruneThirdNeighbor x hux huy]; simp
  exact fun hx ↦ (Finset.mem_sdiff.mp h).2 (hx ▸ Finset.mem_insert_self _ _)

theorem pruneThirdNeighbor_ne_succLeaf (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    H.pruneThirdNeighbor x hux huy ≠ (H.succLeaf x).1 := by
  have h : H.pruneThirdNeighbor x hux huy ∈ H.tree.neighborFinset u \ {x.1, (H.succLeaf x).1} := by
    rw [H.mem_sdiff_pruneThirdNeighbor x hux huy]; simp
  exact fun hy ↦ (Finset.mem_sdiff.mp h).2
    (hy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

theorem degree_pruneThirdNeighbor (H : CubicHalinGraph V D)
    (hInt : 2 ≤ Fintype.card H.InternalVert) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    H.tree.degree (H.pruneThirdNeighbor x hux huy) = 3 := by
  let v := H.pruneThirdNeighbor x hux huy
  refine (H.degree_tree_eq_one_or_three v).resolve_left fun hv1 ↦ ?_
  let z : H.Leaf := ⟨v, hv1⟩
  have hzu : H.leafNeighbor z = u :=
    ((H.tree_adj_leaf_iff z u).mp (H.tree_adj_pruneThirdNeighbor x hux huy).symm).symm
  let A : Finset V := {u, v, x.1, (H.succLeaf x).1}
  have hclosed : ∀ {a b : V}, H.tree.Walk a b → a ∈ A → b ∈ A := by
    intro a b p; induction p with
    | nil => exact id
    | @cons a m b ham _ ih =>
      intro ha; apply ih
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl | rfl | rfl
      · by_cases hmx : m = x.1; · exact Or.inr (Or.inr (Or.inl hmx))
        by_cases hmy : m = (H.succLeaf x).1; · exact Or.inr (Or.inr (Or.inr hmy))
        have hm : m ∈ H.tree.neighborFinset a \ {x.1, (H.succLeaf x).1} :=
          Finset.mem_sdiff.mpr ⟨(H.tree.mem_neighborFinset a m).mpr ham,
            fun hm' ↦ (Finset.mem_insert.mp hm').elim hmx (hmy ∘ Finset.mem_singleton.mp)⟩
        rw [H.mem_sdiff_pruneThirdNeighbor x hux huy, Finset.mem_singleton] at hm
        exact Or.inr (Or.inl hm)
      · exact Or.inl (((H.tree_adj_leaf_iff z m).mp ham).trans hzu)
      · exact Or.inl (((H.tree_adj_leaf_iff x m).mp ham).trans
          ((H.tree_adj_leaf_iff x u).mp hux.symm).symm)
      · exact Or.inl (((H.tree_adj_leaf_iff (H.succLeaf x) m).mp ham).trans
          ((H.tree_adj_leaf_iff (H.succLeaf x) u).mp huy.symm).symm)
  have hsub : (Finset.univ : Finset V) ⊆ A := fun w _ ↦
    let ⟨p⟩ := H.isTree.connected u w; hclosed p (by simp [A])
  have hle : Fintype.card V ≤ 4 := (Finset.card_univ (α := V)).symm ▸
    (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right Finset.card_le_three 1))
  have := H.card_vert_eq; omega

/-- The six darts incident to a clockwise near-leaf pair removed during pruning. -/
@[expose] noncomputable def removedFinset (H : CubicHalinGraph V D) (x : H.Leaf) : Finset D :=
  {H.outerDart x, H.inDart (H.succLeaf x), H.planeMap.α (H.treeDart x), H.treeDart x,
    H.planeMap.α (H.treeDart (H.succLeaf x)), H.treeDart (H.succLeaf x)}

/-- Predicate identifying the six darts removed during planar near-leaf pruning. -/
@[expose] def IsRemovedDart (H : CubicHalinGraph V D) (x : H.Leaf) (d : D) : Prop :=
  d ∈ removedFinset H x

theorem isRemovedDart_iff (H : CubicHalinGraph V D) (x : H.Leaf) (d : D) :
    H.IsRemovedDart x d ↔
      d = H.outerDart x ∨ d = H.inDart (H.succLeaf x) ∨
        d = H.planeMap.α (H.treeDart x) ∨ d = H.treeDart x ∨
        d = H.planeMap.α (H.treeDart (H.succLeaf x)) ∨ d = H.treeDart (H.succLeaf x) := by
  simp [IsRemovedDart, removedFinset]

noncomputable instance instDecidablePredIsRemovedDart (H : CubicHalinGraph V D) (x : H.Leaf) :
    DecidablePred (H.IsRemovedDart x) := Classical.decPred _

/-- Pruned dart subtype removing the six darts on edges `xy`, `ux`, and `uy`. -/
abbrev PrunedDart (H : CubicHalinGraph V D) (x : H.Leaf) : Type v :=
  {d : D // ¬ H.IsRemovedDart x d}

/-- The tree dart from the near-leaf parent `u` to its third neighbor `pruneThirdNeighbor`. -/
@[expose] noncomputable def prunedParentDart (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) : D :=
  H.dartOfAdj (H.tree_le_graph (H.tree_adj_pruneThirdNeighbor x hux huy))

lemma prunedParentDart_def (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    H.prunedParentDart x hux huy =
      H.dartOfAdj (H.tree_le_graph (H.tree_adj_pruneThirdNeighbor x hux huy)) := by rfl

lemma sigma_near_at_parent (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    H.planeMap.σ (H.prunedParentDart x hux huy) = H.planeMap.α (H.treeDart x) ∧
      H.planeMap.σ (H.planeMap.α (H.treeDart x)) = H.planeMap.α (H.treeDart (H.succLeaf x)) ∧
      H.planeMap.σ (H.planeMap.α (H.treeDart (H.succLeaf x))) = H.prunedParentDart x hux huy := by
  let d_uv := H.prunedParentDart x hux huy
  let d_ux := H.planeMap.α (H.treeDart x)
  let d_uy := H.planeMap.α (H.treeDart (H.succLeaf x))
  have hs_uv : H.planeMap.src d_uv = u := H.src_dartOfAdj _
  have hs_ux : H.planeMap.src d_ux = u := by
    rw [CombMap.src_α, H.tgt_treeDart, ← (H.tree_adj_leaf_iff x u).mp hux.symm]
  have hs_uy : H.planeMap.src d_uy = u := by
    rw [CombMap.src_α, H.tgt_treeDart, ← (H.tree_adj_leaf_iff (H.succLeaf x) u).mp huy.symm]
  have ht_uv : H.planeMap.tgt d_uv = H.pruneThirdNeighbor x hux huy := H.tgt_dartOfAdj _
  have ht_ux : H.planeMap.tgt d_ux = x.1 := by rw [CombMap.tgt_α, H.src_treeDart]
  have ht_uy : H.planeMap.tgt d_uy = (H.succLeaf x).1 := by rw [CombMap.tgt_α, H.src_treeDart]
  have hxy : x.1 ≠ (H.succLeaf x).1 := fun h ↦ H.succLeaf_ne_self x (Subtype.ext h.symm)
  rcases H.sigma_cycle_of_three hs_uv hs_ux hs_uy
      (fun h ↦ H.pruneThirdNeighbor_ne_leaf x hux huy
        ((ht_uv.symm.trans (congrArg _ h)).trans ht_ux))
      (fun h ↦ H.pruneThirdNeighbor_ne_succLeaf x hux huy
        ((ht_uv.symm.trans (congrArg _ h)).trans ht_uy))
      (fun h ↦ hxy ((ht_ux.symm.trans (congrArg _ h)).trans ht_uy)) with
    h | ⟨_, h2, _⟩
  · exact h
  · have heq := H.succLeaf_eq_of_sigma_eq h2
    exact absurd (by simpa using congrArg H.succLeaf.symm heq : H.succLeaf x = H.succLeaf.symm x)
      (H.succLeaf_ne_succLeaf_symm x)

lemma isRemovedDart_α_iff (H : CubicHalinGraph V D) (x : H.Leaf) (d : D) :
    H.IsRemovedDart x (H.planeMap.α d) ↔ H.IsRemovedDart x d := by
  have h1 : H.planeMap.α (H.outerDart x) = H.inDart (H.succLeaf x) := by simp [inDart_eq]
  have h2 : H.planeMap.α (H.inDart (H.succLeaf x)) = H.outerDart x := by
    simp [inDart_eq, H.planeMap.α_invol]
  have hmap : ∀ a, H.IsRemovedDart x a → H.IsRemovedDart x (H.planeMap.α a) := by
    intro a ha
    simp only [IsRemovedDart, removedFinset, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h1, h2, H.planeMap.α_invol]
  exact ⟨fun h ↦ H.planeMap.α_invol d ▸ hmap _ h, hmap d⟩

lemma isRemovedDart_endpoints (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) {d : D}
    (hd : H.IsRemovedDart x d) :
    (H.planeMap.src d = u ∨ H.planeMap.src d = x.1 ∨ H.planeMap.src d = (H.succLeaf x).1) ∧
      (H.planeMap.tgt d = u ∨ H.planeMap.tgt d = x.1 ∨ H.planeMap.tgt d = (H.succLeaf x).1) := by
  have hlnx : H.leafNeighbor x = u := ((H.tree_adj_leaf_iff x u).mp hux.symm).symm
  have hlny : H.leafNeighbor (H.succLeaf x) = u :=
    ((H.tree_adj_leaf_iff (H.succLeaf x) u).mp huy.symm).symm
  simp only [IsRemovedDart, removedFinset, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Or.inr (Or.inl (H.src_outerDart x)), Or.inr (Or.inr (H.coe_succLeaf x).symm)⟩
  · exact ⟨Or.inr (Or.inr (H.src_inDart _)), Or.inr (Or.inl (by simp [H.tgt_inDart]))⟩
  · exact ⟨Or.inl (by rw [CombMap.src_α, H.tgt_treeDart, hlnx]),
      Or.inr (Or.inl (by rw [CombMap.tgt_α, H.src_treeDart]))⟩
  · exact ⟨Or.inr (Or.inl (H.src_treeDart x)), Or.inl ((H.tgt_treeDart x).trans hlnx)⟩
  · exact ⟨Or.inl (by rw [CombMap.src_α, H.tgt_treeDart, hlny]),
      Or.inr (Or.inr (by rw [CombMap.tgt_α, H.src_treeDart]))⟩
  · exact ⟨Or.inr (Or.inr (H.src_treeDart _)), Or.inl ((H.tgt_treeDart _).trans hlny)⟩

private lemma not_isRemovedDart_of_tgt_ne (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) {d : D}
    (h1 : H.planeMap.tgt d ≠ u) (h2 : H.planeMap.tgt d ≠ x.1)
    (h3 : H.planeMap.tgt d ≠ (H.succLeaf x).1) : ¬ H.IsRemovedDart x d := fun hd ↦ by
  rcases (H.isRemovedDart_endpoints x hux huy hd).2 with h | h | h <;> contradiction

lemma not_isRemovedDart_inDart_x (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    ¬ H.IsRemovedDart x (H.inDart x) := by
  have hu3 := H.degree_near_parent hux
  refine H.not_isRemovedDart_of_tgt_ne x hux huy ?_ ?_ ?_ <;> rw [H.tgt_inDart]
  · exact fun h ↦ by have := (H.succLeaf.symm x).2; rw [h] at this; omega
  · exact fun h ↦ H.succLeaf_symm_ne_self x (Subtype.ext h)
  · exact fun h ↦ H.succLeaf_ne_succLeaf_symm x (Subtype.ext h.symm)

lemma not_isRemovedDart_outerDart_y (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    ¬ H.IsRemovedDart x (H.outerDart (H.succLeaf x)) := by
  have hu3 := H.degree_near_parent hux
  refine H.not_isRemovedDart_of_tgt_ne x hux huy ?_ ?_ ?_ <;> rw [← H.coe_succLeaf]
  · exact fun h ↦ by have := (H.succLeaf (H.succLeaf x)).2; rw [h] at this; omega
  · exact fun h ↦ H.succLeaf_ne_succLeaf_symm x (by
      simpa using congrArg H.succLeaf.symm (Subtype.ext h))
  · exact fun h ↦ H.succLeaf_ne_self (H.succLeaf x) (Subtype.ext h)

lemma not_isRemovedDart_parentDart (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    ¬ H.IsRemovedDart x (H.prunedParentDart x hux huy) := by
  refine H.not_isRemovedDart_of_tgt_ne x hux huy ?_ ?_ ?_ <;>
    rw [prunedParentDart, H.tgt_dartOfAdj]
  · exact (H.tree_adj_pruneThirdNeighbor x hux huy).ne.symm
  · exact H.pruneThirdNeighbor_ne_leaf x hux huy
  · exact H.pruneThirdNeighbor_ne_succLeaf x hux huy

private noncomputable def prunedSwap (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) : Equiv.Perm D :=
  Equiv.swap (H.inDart x) (H.inDart (H.succLeaf x)) *
    Equiv.swap (H.outerDart (H.succLeaf x)) (H.planeMap.α (H.treeDart (H.succLeaf x))) *
    Equiv.swap (H.prunedParentDart x hux huy) (H.treeDart x)

/-- Raw dart rotation permutation on `D` before restricting to `H.PrunedDart x`. -/
noncomputable def prunedSigmaRaw (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) : Equiv.Perm D :=
  H.planeMap.σ * H.prunedSwap x hux huy

private lemma prunedSigmaRaw_special (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    let y := H.succLeaf x
    let d_uv := H.prunedParentDart x hux huy
    let d_ux := H.planeMap.α (H.treeDart x)
    let d_uy := H.planeMap.α (H.treeDart y)
    let τ := H.prunedSigmaRaw x hux huy
    τ (H.inDart x) = H.outerDart y ∧ τ (H.outerDart y) = d_uv ∧ τ d_uv = H.inDart x ∧
      τ (H.inDart y) = H.outerDart x ∧ τ (H.outerDart x) = H.treeDart x ∧
      τ (H.treeDart x) = d_ux ∧ τ d_ux = d_uy ∧ τ d_uy = H.treeDart y ∧
      τ (H.treeDart y) = H.inDart y := by
  intro y d_uv d_ux d_uy τ
  have hnr1 := H.not_isRemovedDart_inDart_x x hux huy
  have hnr2 := H.not_isRemovedDart_outerDart_y x hux huy
  have hnr3 := H.not_isRemovedDart_parentDart x hux huy
  have hr_ox : H.IsRemovedDart x (H.outerDart x) := by simp [IsRemovedDart, removedFinset]
  have hr_iy : H.IsRemovedDart x (H.inDart y) := by simp [IsRemovedDart, removedFinset, y]
  have hr_ux : H.IsRemovedDart x d_ux := by simp [IsRemovedDart, removedFinset, d_ux]
  have hr_tx : H.IsRemovedDart x (H.treeDart x) := by simp [IsRemovedDart, removedFinset]
  have hr_uy : H.IsRemovedDart x d_uy := by simp [IsRemovedDart, removedFinset, y, d_uy]
  have hr_ty : H.IsRemovedDart x (H.treeDart y) := by simp [IsRemovedDart, removedFinset, y]
  have ne_p_r : ∀ {a b : D}, ¬ H.IsRemovedDart x a → H.IsRemovedDart x b → a ≠ b :=
    fun ha hb h ↦ ha (h ▸ hb)
  have hs_ix := H.src_inDart x; have hs_oy := H.src_outerDart y
  have hs_uv : H.planeMap.src d_uv = u := H.src_dartOfAdj _
  have hs_iy := H.src_inDart y; have hs_tx := H.src_treeDart x
  have hs_uy : H.planeMap.src d_uy = u := by
    rw [CombMap.src_α, H.tgt_treeDart, ← (H.tree_adj_leaf_iff y u).mp huy.symm]
  have hs_ux : H.planeMap.src d_ux = u := by
    rw [CombMap.src_α, H.tgt_treeDart, ← (H.tree_adj_leaf_iff x u).mp hux.symm]
  have hxy : x.1 ≠ y.1 := fun h ↦ H.succLeaf_ne_self x (Subtype.ext h.symm)
  have ne_src : ∀ {a b : D}, H.planeMap.src a ≠ H.planeMap.src b → a ≠ b :=
    fun h heq ↦ h (congrArg H.planeMap.src heq)
  have h12 : H.inDart x ≠ H.outerDart y := ne_src (hs_ix.trans_ne (hxy.trans_eq hs_oy.symm))
  have h13 : H.inDart x ≠ d_uv := ne_src (hs_ix.trans_ne (hux.ne.symm.trans_eq hs_uv.symm))
  have h23 : H.outerDart y ≠ d_uv := ne_src (hs_oy.trans_ne (huy.ne.symm.trans_eq hs_uv.symm))
  have hr12 : H.inDart y ≠ d_uy := ne_src (hs_iy.trans_ne (huy.ne.symm.trans_eq hs_uy.symm))
  have hr13 : H.inDart y ≠ H.treeDart x := ne_src (hs_iy.trans_ne (hxy.symm.trans_eq hs_tx.symm))
  have hr23 : d_uy ≠ H.treeDart x := ne_src (hs_uy.trans_ne (hux.ne.trans_eq hs_tx.symm))
  have hox_ne_tx := H.outerDart_ne_treeDart x
  have hux_ne_uy : d_ux ≠ d_uy := fun h ↦ hxy (by
    have ht := congrArg H.planeMap.tgt h; rwa [CombMap.tgt_α, CombMap.tgt_α, hs_tx,
      H.src_treeDart] at ht)
  have hty_ne_iy := (H.inDart_ne_treeDart y).symm
  obtain ⟨hσ_uv, hσ_ux, hσ_uy⟩ := H.sigma_near_at_parent x hux huy
  obtain ⟨hσ_ox, hσ_tx⟩ := H.sigma_outerDart_and_treeDart x
  obtain ⟨hσ_oy, hσ_ty⟩ := H.sigma_outerDart_and_treeDart y
  have eval_S : ∀ z, H.prunedSwap x hux huy z =
      Equiv.swap (H.inDart x) (H.inDart y)
        (Equiv.swap (H.outerDart y) d_uy (Equiv.swap d_uv (H.treeDart x) z)) :=
    fun _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [τ, prunedSigmaRaw, Equiv.Perm.mul_apply, eval_S]
  · rw [Equiv.swap_apply_of_ne_of_ne h13 (ne_p_r hnr1 hr_tx),
      Equiv.swap_apply_of_ne_of_ne h12 (ne_p_r hnr1 hr_uy), Equiv.swap_apply_left, H.sigma_inDart]
  · rw [Equiv.swap_apply_of_ne_of_ne h23 (ne_p_r hnr2 hr_tx), Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (ne_p_r hnr1 hr_uy).symm hr12.symm, hσ_uy]
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_p_r hnr2 hr_tx).symm hr23.symm,
      Equiv.swap_apply_of_ne_of_ne (ne_p_r hnr1 hr_tx).symm hr13.symm, hσ_tx]
  · rw [Equiv.swap_apply_of_ne_of_ne (ne_p_r hnr3 hr_iy).symm hr13,
      Equiv.swap_apply_of_ne_of_ne (ne_p_r hnr2 hr_iy).symm hr12,
      Equiv.swap_apply_right, H.sigma_inDart]
  · rw [Equiv.swap_apply_of_ne_of_ne (ne_p_r hnr3 hr_ox).symm hox_ne_tx,
      Equiv.swap_apply_of_ne_of_ne (ne_p_r hnr2 hr_ox).symm
        (ne_src ((H.src_outerDart x).trans_ne (hux.ne.symm.trans_eq hs_uy.symm))),
      Equiv.swap_apply_of_ne_of_ne (H.inDart_ne_outerDart x).symm
        (ne_src ((H.src_outerDart x).trans_ne (hxy.trans_eq hs_iy.symm))), hσ_ox]
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h23.symm (ne_p_r hnr3 hr_uy),
      Equiv.swap_apply_of_ne_of_ne h13.symm (ne_p_r hnr3 hr_iy), hσ_uv]
  · rw [Equiv.swap_apply_of_ne_of_ne (ne_p_r hnr3 hr_ux).symm
        (ne_src (hs_ux.trans_ne (hux.ne.trans_eq hs_tx.symm))),
      Equiv.swap_apply_of_ne_of_ne (ne_p_r hnr2 hr_ux).symm hux_ne_uy,
      Equiv.swap_apply_of_ne_of_ne (ne_p_r hnr1 hr_ux).symm
        (ne_src (hs_ux.trans_ne (huy.ne.trans_eq hs_iy.symm))), hσ_ux]
  · rw [Equiv.swap_apply_of_ne_of_ne (ne_p_r hnr3 hr_uy).symm hr23,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h12.symm (ne_p_r hnr2 hr_iy), hσ_oy]
  · rw [Equiv.swap_apply_of_ne_of_ne (ne_p_r hnr3 hr_ty).symm
        (ne_src ((H.src_treeDart y).trans_ne (hxy.symm.trans_eq hs_tx.symm))),
      Equiv.swap_apply_of_ne_of_ne (H.outerDart_ne_treeDart y).symm
        (ne_src ((H.src_treeDart y).trans_ne (huy.ne.symm.trans_eq hs_uy.symm))),
      Equiv.swap_apply_of_ne_of_ne (ne_p_r hnr1 hr_ty).symm hty_ne_iy, hσ_ty]

lemma isRemovedDart_prunedSigmaRaw_iff (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) (d : D) :
    H.IsRemovedDart x (H.prunedSigmaRaw x hux huy d) ↔ H.IsRemovedDart x d := by
  let τ := H.prunedSigmaRaw x hux huy
  obtain ⟨_, _, _, h4, h5, h6, h7, h8, h9⟩ := H.prunedSigmaRaw_special x hux huy
  have hmap : (removedFinset H x).map τ.toEmbedding ⊆ removedFinset H x := by
    intro b hb
    rcases Finset.mem_map.mp hb with ⟨a, ha, rfl⟩
    simp only [removedFinset, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [τ, Equiv.toEmbedding_apply, h4, h5, h6, h7, h8, h9]
  have heq : (removedFinset H x).map τ.toEmbedding = removedFinset H x :=
    Finset.eq_of_subset_of_card_le hmap (by rw [Finset.card_map])
  change τ d ∈ removedFinset H x ↔ d ∈ removedFinset H x
  conv_lhs => rw [← heq]
  rw [Finset.mem_map_equiv]; simp

private lemma prunedSigmaRaw_of_src_not_uxy (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) {d : D}
    (h1 : H.planeMap.src d ≠ u) (h2 : H.planeMap.src d ≠ x.1)
    (h3 : H.planeMap.src d ≠ (H.succLeaf x).1) :
    H.prunedSigmaRaw x hux huy d = H.planeMap.σ d := by
  have ne_s : ∀ {b : D}, (H.planeMap.src b = u ∨ H.planeMap.src b = x.1 ∨
      H.planeMap.src b = (H.succLeaf x).1) → d ≠ b := by
    rintro b (hb | hb | hb) rfl <;> contradiction
  have hs_uv : H.planeMap.src (H.prunedParentDart x hux huy) = u := H.src_dartOfAdj _
  simp only [prunedSigmaRaw, prunedSwap, Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (ne_s (Or.inl hs_uv))
      (ne_s (Or.inr (Or.inl (H.src_treeDart x)))),
    Equiv.swap_apply_of_ne_of_ne (ne_s (Or.inr (Or.inr (H.src_outerDart _))))
      (ne_s (Or.inl (by
        rw [CombMap.src_α, H.tgt_treeDart, ← (H.tree_adj_leaf_iff _ u).mp huy.symm]))),
    Equiv.swap_apply_of_ne_of_ne (ne_s (Or.inr (Or.inl (H.src_inDart x))))
      (ne_s (Or.inr (Or.inr (H.src_inDart _))))]

lemma pruned_darts_at_uxy (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) (e : H.PrunedDart x) :
    (H.planeMap.src e.1 = u ∨ H.planeMap.src e.1 = x.1 ∨
      H.planeMap.src e.1 = (H.succLeaf x).1) ↔
      (e.1 = H.inDart x ∨ e.1 = H.outerDart (H.succLeaf x) ∨
        e.1 = H.prunedParentDart x hux huy) := by
  let y := H.succLeaf x
  constructor
  · rintro (hu | hx | hy)
    · have hs_ux : H.planeMap.src (H.planeMap.α (H.treeDart x)) = u := by
        rw [CombMap.src_α, H.tgt_treeDart, ← (H.tree_adj_leaf_iff x u).mp hux.symm]
      have hs_uy : H.planeMap.src (H.planeMap.α (H.treeDart y)) = u := by
        rw [CombMap.src_α, H.tgt_treeDart, ← (H.tree_adj_leaf_iff y u).mp huy.symm]
      have ht_uv : H.planeMap.tgt (H.prunedParentDart x hux huy) =
          H.pruneThirdNeighbor x hux huy := H.tgt_dartOfAdj _
      have ht_ux : H.planeMap.tgt (H.planeMap.α (H.treeDart x)) = x.1 := by
        rw [CombMap.tgt_α, H.src_treeDart]
      have ht_uy : H.planeMap.tgt (H.planeMap.α (H.treeDart y)) = y.1 := by
        rw [CombMap.tgt_α, H.src_treeDart]
      rcases H.darts_at_src_of_three (H.src_dartOfAdj _) hs_ux hs_uy
          (fun h ↦ H.pruneThirdNeighbor_ne_leaf x hux huy
            ((ht_uv.symm.trans (congrArg _ h)).trans ht_ux))
          (fun h ↦ H.pruneThirdNeighbor_ne_succLeaf x hux huy
            ((ht_uv.symm.trans (congrArg _ h)).trans ht_uy))
          (fun h ↦ H.succLeaf_ne_self x (Subtype.ext
            ((ht_ux.symm.trans (congrArg _ h)).trans ht_uy).symm)) hu with h | h | h
      · exact Or.inr (Or.inr h)
      · exact absurd (by simp [IsRemovedDart, removedFinset, h]) e.2
      · exact absurd (by simp [IsRemovedDart, removedFinset, y, h]) e.2
    · rcases H.darts_at_src_of_three (H.src_inDart x) (H.src_outerDart x) (H.src_treeDart x)
          (H.inDart_ne_outerDart x) (H.inDart_ne_treeDart x) (H.outerDart_ne_treeDart x) hx with
        h | h | h
      · exact Or.inl h
      · exact absurd (by simp [IsRemovedDart, removedFinset, h]) e.2
      · exact absurd (by simp [IsRemovedDart, removedFinset, h]) e.2
    · rcases H.darts_at_src_of_three (H.src_inDart y) (H.src_outerDart y) (H.src_treeDart y)
          (H.inDart_ne_outerDart y) (H.inDart_ne_treeDart y) (H.outerDart_ne_treeDart y) hy with
        h | h | h
      · exact absurd (by simp [IsRemovedDart, removedFinset, y, h]) e.2
      · exact Or.inr (Or.inl h)
      · exact absurd (by simp [IsRemovedDart, removedFinset, y, h]) e.2
  · rintro (h | h | h)
    · exact Or.inr (Or.inl (h ▸ H.src_inDart x))
    · exact Or.inr (Or.inr (h ▸ H.src_outerDart y))
    · exact Or.inl (h ▸ H.src_dartOfAdj _)

/-- Projection collapsing the near leaves `x` and `H.succLeaf x` onto their parent `u`. -/
@[expose] noncomputable def prunedVertProj (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) (w : V) : H.PrunedVert x :=
  if hw : w = x.1 ∨ w = (H.succLeaf x).1 then ⟨u, hux.ne, huy.ne⟩ else ⟨w, not_or.mp hw⟩

lemma prunedVertProj_eq_u_iff (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) (w : V) :
    H.prunedVertProj x hux huy w = ⟨u, hux.ne, huy.ne⟩ ↔
      (w = u ∨ w = x.1 ∨ w = (H.succLeaf x).1) := by
  dsimp only [prunedVertProj]; split_ifs with hw
  · exact ⟨fun _ ↦ Or.inr hw, fun _ ↦ rfl⟩
  · simp only [Subtype.mk.injEq]; tauto

lemma prunedVertProj_of_not_xy (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) {w : V}
    (hx : w ≠ x.1) (hy : w ≠ (H.succLeaf x).1) :
    H.prunedVertProj x hux huy w = ⟨w, hx, hy⟩ := by
  dsimp only [prunedVertProj]; split_ifs with hw
  · exact hw.elim (False.elim ∘ hx) (False.elim ∘ hy)
  · rfl

/-- Induced spanning tree on `H.PrunedVert x` obtained by deleting a clockwise near-leaf pair. -/
@[expose] def prunedTree (H : CubicHalinGraph V D) (x : H.Leaf) : SimpleGraph (H.PrunedVert x) :=
  H.tree.induce {w : V | w ≠ x.1 ∧ w ≠ (H.succLeaf x).1}

/-- Decidable adjacency for `CubicHalinGraph.prunedTree`. -/
scoped instance instDecPrunedTree (H : CubicHalinGraph V D) (x : H.Leaf) :
    DecidableRel (H.prunedTree x).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (H.tree.Adj a.1 b.1))

lemma isTree_prunedTree (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    (H.prunedTree x).IsTree := by
  let _ : Nonempty (H.PrunedVert x) := ⟨⟨u, hux.ne, huy.ne⟩⟩
  refine ⟨Connected.mk ?_, H.isTree.isAcyclic.induce _⟩
  suffices hwalk : ∀ {a b : V} (p : H.tree.Walk a b), p.IsPath →
      (ha : a ≠ x.1 ∧ a ≠ (H.succLeaf x).1) → (hb : b ≠ x.1 ∧ b ≠ (H.succLeaf x).1) →
      (H.prunedTree x).Reachable ⟨a, ha⟩ ⟨b, hb⟩ from fun a b ↦
    hwalk (H.isTree.uniquePath a.1 b.1) (H.isTree.uniquePath_isPath a.1 b.1) a.2 b.2
  intro a b p; induction p with
  | nil => intro _ _ _; exact Reachable.refl _
  | @cons a m b ham q ih =>
    intro hp ha hb
    cases q with
    | nil => exact Adj.reachable ham
    | @cons _ r _ hmr _ =>
      have hsr : a ≠ r := fun h ↦ by have hnd := hp.support_nodup; simp [h] at hnd
      have hm_deg : 2 ≤ H.tree.degree m := by
        have hsub : ({a, r} : Finset V) ⊆ H.tree.neighborFinset m := fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact (H.tree.mem_neighborFinset m _).mpr ham.symm
          · rw [Finset.mem_singleton.mp hz]; exact (H.tree.mem_neighborFinset m _).mpr hmr
        exact (Finset.card_pair hsr).symm ▸ Finset.card_le_card hsub
      have hm : m ≠ x.1 ∧ m ≠ (H.succLeaf x).1 :=
        ⟨fun h ↦ by have := x.2; rw [← h] at this; omega,
         fun h ↦ by have := (H.succLeaf x).2; rw [← h] at this; omega⟩
      exact (Adj.reachable (G := H.prunedTree x) (u := ⟨a, ha⟩) (v := ⟨m, hm⟩) ham).trans
        (ih (Walk.IsPath.of_cons hp) hm hb)

lemma degree_prunedTree_parent (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    (H.prunedTree x).degree ⟨u, hux.ne, huy.ne⟩ = 1 := by
  let v' : H.PrunedVert x := ⟨H.pruneThirdNeighbor x hux huy,
    H.pruneThirdNeighbor_ne_leaf x hux huy, H.pruneThirdNeighbor_ne_succLeaf x hux huy⟩
  have hnf : (H.prunedTree x).neighborFinset ⟨u, hux.ne, huy.ne⟩ = {v'} := by
    ext w; simp only [mem_neighborFinset, Finset.mem_singleton]
    refine ⟨fun huw ↦ Subtype.ext ?_, fun h ↦ h ▸ H.tree_adj_pruneThirdNeighbor x hux huy⟩
    have hm : w.1 ∈ H.tree.neighborFinset u \ {x.1, (H.succLeaf x).1} :=
      Finset.mem_sdiff.mpr ⟨(H.tree.mem_neighborFinset u w.1).mpr huw,
        fun hw ↦ (Finset.mem_insert.mp hw).elim w.2.1 (w.2.2 ∘ Finset.mem_singleton.mp)⟩
    rwa [H.mem_sdiff_pruneThirdNeighbor x hux huy, Finset.mem_singleton] at hm
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_singleton]

lemma degree_prunedTree_of_ne (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    {w : H.PrunedVert x} (hwu : w.1 ≠ u) :
    (H.prunedTree x).degree w = H.tree.degree w.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun a _ ↦ a.1)
    (fun a ha ↦ (H.tree.mem_neighborFinset w.1 a.1).mpr
      (((H.prunedTree x).mem_neighborFinset w a).mp ha))
    (fun _ _ _ _ h ↦ Subtype.ext h) fun z hz ↦ ?_
  have hwz : H.tree.Adj w.1 z := (H.tree.mem_neighborFinset w.1 z).mp hz
  have hzx : z ≠ x.1 := fun h ↦ hwu (((H.tree_adj_leaf_iff x w.1).mp (h ▸ hwz.symm)).trans
    ((H.tree_adj_leaf_iff x u).mp hux.symm).symm)
  have hzy : z ≠ (H.succLeaf x).1 := fun h ↦ hwu
    (((H.tree_adj_leaf_iff (H.succLeaf x) w.1).mp (h ▸ hwz.symm)).trans
      ((H.tree_adj_leaf_iff (H.succLeaf x) u).mp huy.symm).symm)
  exact ⟨⟨z, hzx, hzy⟩, ((H.prunedTree x).mem_neighborFinset w ⟨z, hzx, hzy⟩).mpr hwz, rfl⟩

/-- Pruned combinatorial map obtained by removing the six near-leaf darts and re-routing `σ`. -/
@[expose] noncomputable def prunedCombMap (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    CombMap (H.PrunedVert x) (H.PrunedDart x) where
  α := H.planeMap.α.subtypePerm fun d ↦ not_congr (H.isRemovedDart_α_iff x d)
  α_invol := fun d ↦ Subtype.ext (H.planeMap.α_invol d.1)
  α_ne := fun d h ↦ H.planeMap.α_ne d.1 (congrArg Subtype.val h)
  σ := (H.prunedSigmaRaw x hux huy).subtypePerm fun d ↦
    not_congr (H.isRemovedDart_prunedSigmaRaw_iff x hux huy d)
  src := fun e ↦ H.prunedVertProj x hux huy (H.planeMap.src e.1)
  src_σ := fun e ↦ by
    obtain ⟨h1, h2, h3, _, _, _, _, _, _⟩ := H.prunedSigmaRaw_special x hux huy
    by_cases h : H.planeMap.src e.1 = u ∨ H.planeMap.src e.1 = x.1 ∨
        H.planeMap.src e.1 = (H.succLeaf x).1
    · have hu1 := (H.prunedVertProj_eq_u_iff x hux huy _).mpr h
      have hmem : (H.prunedSigmaRaw x hux huy e.1) = H.inDart x ∨
          (H.prunedSigmaRaw x hux huy e.1) = H.outerDart (H.succLeaf x) ∨
          (H.prunedSigmaRaw x hux huy e.1) = H.prunedParentDart x hux huy := by
        rcases (H.pruned_darts_at_uxy x hux huy e).mp h with he | he | he
        · exact Or.inr (Or.inl (by rw [he, h1]))
        · exact Or.inr (Or.inr (by rw [he, h2]))
        · exact Or.inl (by rw [he, h3])
      let e' : H.PrunedDart x := ⟨H.prunedSigmaRaw x hux huy e.1,
        mt (H.isRemovedDart_prunedSigmaRaw_iff x hux huy e.1).mp e.2⟩
      exact ((H.prunedVertProj_eq_u_iff x hux huy _).mpr
        ((H.pruned_darts_at_uxy x hux huy e').mpr hmem)).trans hu1.symm
    · rcases not_or.mp h with ⟨hn1, hn23⟩; rcases not_or.mp hn23 with ⟨hn2, hn3⟩
      change H.prunedVertProj x hux huy (H.planeMap.src (H.prunedSigmaRaw x hux huy e.1)) = _
      rw [H.prunedSigmaRaw_of_src_not_uxy x hux huy hn1 hn2 hn3, H.planeMap.src_σ]
  σ_trans := fun e₁ e₂ hs ↦ by
    obtain ⟨h1, h2, h3, _, _, _, _, _, _⟩ := H.prunedSigmaRaw_special x hux huy
    let σ' : Equiv.Perm (H.PrunedDart x) := (H.prunedSigmaRaw x hux huy).subtypePerm fun d ↦
      not_congr (H.isRemovedDart_prunedSigmaRaw_iff x hux huy d)
    by_cases hu1 : H.prunedVertProj x hux huy (H.planeMap.src e₁.1) = ⟨u, hux.ne, huy.ne⟩
    · have hm1 := (H.pruned_darts_at_uxy x hux huy e₁).mp
        ((H.prunedVertProj_eq_u_iff x hux huy _).mp hu1)
      have hm2 := (H.pruned_darts_at_uxy x hux huy e₂).mp
        ((H.prunedVertProj_eq_u_iff x hux huy _).mp (hs.symm.trans hu1))
      rcases hm1 with he1 | he1 | he1 <;> rcases hm2 with he2 | he2 | he2
      · exact ⟨0, Subtype.ext (he1.trans he2.symm)⟩
      · exact ⟨1, Subtype.ext (by change H.prunedSigmaRaw x hux huy e₁.1 = e₂.1; rw [he1, h1, he2])⟩
      · exact ⟨2, Subtype.ext (by
          change H.prunedSigmaRaw x hux huy (H.prunedSigmaRaw x hux huy e₁.1) = e₂.1
          rw [he1, h1, h2, he2])⟩
      · exact ⟨2, Subtype.ext (by
          change H.prunedSigmaRaw x hux huy (H.prunedSigmaRaw x hux huy e₁.1) = e₂.1
          rw [he1, h2, h3, he2])⟩
      · exact ⟨0, Subtype.ext (he1.trans he2.symm)⟩
      · exact ⟨1, Subtype.ext (by change H.prunedSigmaRaw x hux huy e₁.1 = e₂.1; rw [he1, h2, he2])⟩
      · exact ⟨1, Subtype.ext (by change H.prunedSigmaRaw x hux huy e₁.1 = e₂.1; rw [he1, h3, he2])⟩
      · exact ⟨2, Subtype.ext (by
          change H.prunedSigmaRaw x hux huy (H.prunedSigmaRaw x hux huy e₁.1) = e₂.1
          rw [he1, h3, h1, he2])⟩
      · exact ⟨0, Subtype.ext (he1.trans he2.symm)⟩
    · have hn1 := mt (H.prunedVertProj_eq_u_iff x hux huy _).mpr hu1
      have hn2 := mt (H.prunedVertProj_eq_u_iff x hux huy _).mpr (fun h ↦ hu1 (hs.trans h))
      rcases not_or.mp hn1 with ⟨h1u, h1xy⟩; rcases not_or.mp h1xy with ⟨h1x, h1y⟩
      rcases not_or.mp hn2 with ⟨_, h2xy⟩; rcases not_or.mp h2xy with ⟨h2x, h2y⟩
      have hsrc : H.planeMap.src e₁.1 = H.planeMap.src e₂.1 := by
        rw [H.prunedVertProj_of_not_xy x hux huy h1x h1y,
          H.prunedVertProj_of_not_xy x hux huy h2x h2y] at hs
        exact congrArg Subtype.val hs
      obtain ⟨n, hn⟩ := H.planeMap.σ_trans e₁.1 e₂.1 hsrc
      have hpow : ∀ k : ℕ, ((σ' ^ k) e₁).1 = (H.planeMap.σ ^ k) e₁.1 := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
          change H.prunedSigmaRaw x hux huy ((σ' ^ k) e₁).1 = _
          rw [ih, H.prunedSigmaRaw_of_src_not_uxy x hux huy
            (by rw [H.planeMap.src_σ_pow]; exact h1u)
            (by rw [H.planeMap.src_σ_pow]; exact h1x)
            (by rw [H.planeMap.src_σ_pow]; exact h1y)]
      exact ⟨n, Subtype.ext ((hpow n).trans hn)⟩

lemma coe_φ_prunedCombMap (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) (e : H.PrunedDart x) :
    ((H.prunedCombMap x hux huy).φ e).1 =
      if H.IsRemovedDart x (H.planeMap.φ e.1) then (H.planeMap.φ ^ 2) e.1
      else H.planeMap.φ e.1 := by
  let M' := H.prunedCombMap x hux huy
  have hval : (M'.φ e).1 = H.prunedSigmaRaw x hux huy (H.planeMap.α e.1) := by
    rw [CombMap.φ_apply]; rfl
  obtain ⟨h1, h2, h3, _, _, _, _, _, _⟩ := H.prunedSigmaRaw_special x hux huy
  obtain ⟨hσ_uv, _, hσ_uy⟩ := H.sigma_near_at_parent x hux huy
  obtain ⟨_, hσ_tx⟩ := H.sigma_outerDart_and_treeDart x
  obtain ⟨hσ_oy, _⟩ := H.sigma_outerDart_and_treeDart (H.succLeaf x)
  by_cases hs : H.planeMap.src (H.planeMap.α e.1) = u ∨
      H.planeMap.src (H.planeMap.α e.1) = x.1 ∨
      H.planeMap.src (H.planeMap.α e.1) = (H.succLeaf x).1
  · rcases (H.pruned_darts_at_uxy x hux huy (M'.α e)).mp hs with ha | ha | ha
    · change H.planeMap.α e.1 = H.inDart x at ha
      have he : e.1 = H.outerDart (H.succLeaf.symm x) := by
        simpa [inDart_eq, H.planeMap.α_invol] using congrArg H.planeMap.α ha
      have hφ1 : H.planeMap.φ e.1 = H.outerDart x := by
        rw [he, ← H.outerDart_succLeaf, Equiv.apply_symm_apply]
      have hr : H.IsRemovedDart x (H.planeMap.φ e.1) := by
        rw [hφ1]; simp [IsRemovedDart, removedFinset]
      rw [hval, ha, h1, ite_eq_left_iff.mpr (fun h ↦ absurd hr h), pow_two,
        Equiv.Perm.mul_apply, hφ1, ← H.outerDart_succLeaf]
    · change H.planeMap.α e.1 = H.outerDart (H.succLeaf x) at ha
      have hφ1 : H.planeMap.φ e.1 = H.treeDart (H.succLeaf x) := by
        rw [CombMap.φ_apply, ha, hσ_oy]
      have hr : H.IsRemovedDart x (H.planeMap.φ e.1) := by
        rw [hφ1]; simp [IsRemovedDart, removedFinset]
      rw [hval, ha, h2, ite_eq_left_iff.mpr (fun h ↦ absurd hr h), pow_two,
        Equiv.Perm.mul_apply, hφ1, CombMap.φ_apply, hσ_uy]
    · change H.planeMap.α e.1 = H.prunedParentDart x hux huy at ha
      have hφ1 : H.planeMap.φ e.1 = H.planeMap.α (H.treeDart x) := by
        rw [CombMap.φ_apply, ha, hσ_uv]
      have hr : H.IsRemovedDart x (H.planeMap.φ e.1) := by
        rw [hφ1]; simp [IsRemovedDart, removedFinset]
      rw [hval, ha, h3, ite_eq_left_iff.mpr (fun h ↦ absurd hr h), pow_two,
        Equiv.Perm.mul_apply, hφ1, CombMap.φ_α, hσ_tx]
  · rcases not_or.mp hs with ⟨hn1, hn23⟩; rcases not_or.mp hn23 with ⟨hn2, hn3⟩
    have hstep : (M'.φ e).1 = H.planeMap.φ e.1 := by
      rw [hval, H.prunedSigmaRaw_of_src_not_uxy x hux huy hn1 hn2 hn3, ← CombMap.φ_apply]
    have hnr : ¬ H.IsRemovedDart x (H.planeMap.φ e.1) := hstep ▸ (M'.φ e).2
    rw [hstep, ite_eq_right_iff.mpr (fun h ↦ absurd h hnr)]

lemma sameCycle_φ_prunedCombMap_iff (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1)
    (e₁ e₂ : H.PrunedDart x) :
    (H.prunedCombMap x hux huy).φ.SameCycle e₁ e₂ ↔ H.planeMap.φ.SameCycle e₁.1 e₂.1 := by
  let M' := H.prunedCombMap x hux huy
  have h1step : ∀ e : H.PrunedDart x, H.planeMap.φ.SameCycle e.1 (M'.φ e).1 := fun e ↦ by
    rw [H.coe_φ_prunedCombMap x hux huy e]; split_ifs
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
  have hpow_sc : ∀ n : ℕ, H.planeMap.φ.SameCycle e₁.1 ((M'.φ ^ n) e₁).1 := fun n ↦ by
    induction n with
    | zero => exact Equiv.Perm.SameCycle.rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih.trans (h1step _)
  refine ⟨fun hsc ↦ let ⟨n, hn⟩ := hsc.exists_nat_pow_eq; hn ▸ hpow_sc n, fun hsc ↦ ?_⟩
  obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
  suffices h : ∀ k : ℕ, ∀ a : H.PrunedDart x, (H.planeMap.φ ^ k) a.1 = e₂.1 →
      M'.φ.SameCycle a e₂ from h n e₁ hn
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a hk
    match k with
    | 0 => exact Subtype.ext hk ▸ Equiv.Perm.SameCycle.rfl
    | 1 =>
      have hnr : ¬ H.IsRemovedDart x (H.planeMap.φ a.1) := by
        simpa [pow_one] using hk ▸ e₂.2
      have hstep : M'.φ a = e₂ := Subtype.ext <| by
        rw [H.coe_φ_prunedCombMap x hux huy a, ite_eq_right_iff.mpr (fun h ↦ absurd h hnr)]
        simpa using hk
      exact ⟨1, hstep⟩
    | m + 2 =>
      by_cases hr : H.IsRemovedDart x (H.planeMap.φ a.1)
      · have hstep : (M'.φ a).1 = (H.planeMap.φ ^ 2) a.1 := by
          rw [H.coe_φ_prunedCombMap x hux huy a, ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
        have hm : (H.planeMap.φ ^ m) (M'.φ a).1 = e₂.1 := by
          rw [hstep, ← Equiv.Perm.mul_apply, ← pow_add]; exact hk
        exact Equiv.Perm.SameCycle.rfl.apply_right.trans (ih m (by omega) (M'.φ a) hm)
      · have hstep : (M'.φ a).1 = H.planeMap.φ a.1 := by
          rw [H.coe_φ_prunedCombMap x hux huy a, ite_eq_right_iff.mpr (fun h ↦ absurd h hr)]
        have hm : (H.planeMap.φ ^ (m + 1)) (M'.φ a).1 = e₂.1 := by
          rw [hstep, ← Equiv.Perm.mul_apply, ← pow_succ]; exact hk
        exact Equiv.Perm.SameCycle.rfl.apply_right.trans (ih (m + 1) (by omega) (M'.φ a) hm)

lemma card_prunedDart (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    Fintype.card (H.PrunedDart x) + 6 = Fintype.card D := by
  let y := H.succLeaf x
  let d_ux := H.planeMap.α (H.treeDart x); let d_uy := H.planeMap.α (H.treeDart y)
  have hs_ux : H.planeMap.src d_ux = u := by
    rw [CombMap.src_α, H.tgt_treeDart, ← (H.tree_adj_leaf_iff x u).mp hux.symm]
  have hs_uy : H.planeMap.src d_uy = u := by
    rw [CombMap.src_α, H.tgt_treeDart, ← (H.tree_adj_leaf_iff y u).mp huy.symm]
  have hxy : x.1 ≠ y.1 := fun h ↦ H.succLeaf_ne_self x (Subtype.ext h.symm)
  have hux_ne_uy : d_ux ≠ d_uy := fun h ↦ hxy (by
    have ht := congrArg H.planeMap.tgt h
    rwa [CombMap.tgt_α, CombMap.tgt_α, H.src_treeDart, H.src_treeDart] at ht)
  let P₁ : Finset D := {H.outerDart x, H.treeDart x}
  let P₂ : Finset D := {H.inDart y, H.treeDart y}
  let P₃ : Finset D := {d_ux, d_uy}
  have hs₁ : ∀ a ∈ P₁, H.planeMap.src a = x.1 := by
    rintro a ha; rcases Finset.mem_insert.mp ha with rfl | ha
    · exact H.src_outerDart x
    · rw [Finset.mem_singleton.mp ha]; exact H.src_treeDart x
  have hs₂ : ∀ a ∈ P₂, H.planeMap.src a = y.1 := by
    rintro a ha; rcases Finset.mem_insert.mp ha with rfl | ha
    · exact H.src_inDart y
    · rw [Finset.mem_singleton.mp ha]; exact H.src_treeDart y
  have hs₃ : ∀ a ∈ P₃, H.planeMap.src a = u := by
    rintro a ha; rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hs_ux
    · rw [Finset.mem_singleton.mp ha]; exact hs_uy
  have hd12 : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun a h1 h2 ↦
    hxy ((hs₁ a h1).symm.trans (hs₂ a h2))
  have hd123 : Disjoint (P₁ ∪ P₂) P₃ := Finset.disjoint_left.mpr fun a h12 h3 ↦
    (Finset.mem_union.mp h12).elim (fun h1 ↦ hux.ne ((hs₃ a h3).symm.trans (hs₁ a h1)))
      (fun h2 ↦ huy.ne ((hs₃ a h3).symm.trans (hs₂ a h2)))
  have hunion : removedFinset H x = (P₁ ∪ P₂) ∪ P₃ := by
    ext a; simp [removedFinset, P₁, P₂, P₃, y, d_ux, d_uy]; tauto
  have hc6 : (removedFinset H x).card = 6 := by
    rw [hunion, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
      Finset.card_pair (H.outerDart_ne_treeDart x), Finset.card_pair (H.inDart_ne_treeDart y),
      Finset.card_pair hux_ne_uy]
  have hsdiff : (Finset.univ.filter fun d : D ↦ ¬ H.IsRemovedDart x d) =
      Finset.univ \ removedFinset H x := by
    ext d; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]; rfl
  rw [Fintype.card_subtype, hsdiff]
  have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (removedFinset H x))
  rw [hc6, Finset.card_univ] at this; exact this

lemma prunedTree_le_prunedCombMap (H : CubicHalinGraph V D) (x : H.Leaf) {u : V}
    (hux : H.tree.Adj u x.1) (huy : H.tree.Adj u (H.succLeaf x).1) :
    H.prunedTree x ≤ (H.prunedCombMap x hux huy).toSimpleGraph := by
  intro a b hab
  have d_adj := H.tree_le_graph hab
  let d := H.dartOfAdj d_adj
  have hsd : H.planeMap.src d = a.1 := H.src_dartOfAdj d_adj
  have htd : H.planeMap.tgt d = b.1 := H.tgt_dartOfAdj d_adj
  have hnr : ¬ H.IsRemovedDart x d := by
    simp only [IsRemovedDart, removedFinset, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h | h | h)
    · exact a.2.1 (hsd.symm.trans (h ▸ H.src_outerDart x))
    · exact a.2.2 (hsd.symm.trans (h ▸ H.src_inDart _))
    · exact b.2.1 (htd.symm.trans (h ▸ by rw [CombMap.tgt_α, H.src_treeDart]))
    · exact a.2.1 (hsd.symm.trans (h ▸ H.src_treeDart x))
    · exact b.2.2 (htd.symm.trans (h ▸ by rw [CombMap.tgt_α, H.src_treeDart]))
    · exact a.2.2 (hsd.symm.trans (h ▸ H.src_treeDart _))
  refine ⟨hab.ne, ⟨d, hnr⟩, ?_, ?_⟩
  · change H.prunedVertProj x hux huy (H.planeMap.src d) = a
    rw [hsd, H.prunedVertProj_of_not_xy x hux huy a.2.1 a.2.2]
  · change H.prunedVertProj x hux huy (H.planeMap.tgt d) = b
    rw [htd, H.prunedVertProj_of_not_xy x hux huy b.2.1 b.2.2]


end CubicHalinGraph

end Papers.arxiv_2102_07667
