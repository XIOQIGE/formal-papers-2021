module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Guan-Ru Yu,
"A Short Note on the Exact Counting of Tree-Child Networks", arXiv:2110.03842 (v1),
https://arxiv.org/abs/2110.03842. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2110_03842.PhylogeneticTreeZero
public import Papers.arxiv_2110_03842.Words
public import Papers.arxiv_2110_03842.WordEnumeration
public import Papers.arxiv_2110_03842.MainTheorem

/-!
# Phylogenetic Tree Identification, Equation (1), and Pons--Batle Conjecture

This module connects `TreeChildNetwork` and `OneComponentTreeChildNetwork` at `k = 0` with
canonical phylogenetic trees (`PhylogeneticTree`), proves equation (1) of `arXiv:2110.03842v1`,
constructs an explicit non-OTC tree-child network witness at $n = 3, k = 1$, and states the open
Pons--Batle conjecture as a named `Prop` definition:

1. **Remark 1 (`treeChildNetworkZeroEquivPhylogeneticTree`)**:
   For every $m \in \mathbb{N}$, `TreeChildNetwork (m + 1) 0` ($\mathcal{TC}_{m+1, 0}$) is
   canonically equivalent to `PhylogeneticTree m` (nonplanar binary trees on $m + 1$ labeled leaves
   $1, \dots, m + 1$), and likewise for `OneComponentTreeChildNetwork (m + 1) 0`.
2. **Equation (1) (`treeChildNetworkZeroEquivCWordZero`,
   `card_treeChildNetwork_zero_eq_card_cWord_zero`)**:
   For every $n \ge 1$, $|\mathcal{TC}_{n, 0}| = |\mathcal{C}_{n - 1, 0}| = (2n - 3)!!$, deducing
   also the Semple--Steel formula `card_phylogeneticTree`
   ($|\mathrm{PhylogeneticTree}\ m| = (2m - 1)!!$).
3. **Strict inclusion $\mathcal{OTC}_{3,1} \subsetneq \mathcal{TC}_{3,1}$**:
   An explicit 8-vertex tree-child DAG with $n = 3$ leaves and $k = 1$ reticulation node whose
   unique reticulation child is a tree node (`exists_treeChildNetwork_not_oneComponent`).
4. **Pons--Batle conjecture (`PonsBatleConjecture`)**:
   The open formula $|\mathcal{TC}_{n, k}| = \frac{n!}{(n - k)!} |\mathcal{C}_{n - 1, k}|$ for all
   $1 \le n$ and $k < n$, together with its unconditional verification at $k = 0$
   (`ponsBatleConjecture_at_zero`).

## Source correspondence

- `bij-OTCs.tex`:
  - Remark 1 (lines 61--63): `treeChildNetworkZeroEquivPhylogeneticTree`,
    `oneComponentTreeChildNetworkZeroEquivPhylogeneticTree`.
  - Equation (1) (``, lines 77--80) and Lemma 2 Semple--Steel remark (line 208):
    `treeChildNetworkZeroEquivCWordZero`, `card_treeChildNetwork_zero_eq_card_cWord_zero`,
    `card_treeChildNetwork_zero`, `card_phylogeneticTree`.
  - Pons--Batle conjecture (lines 82--85): `PonsBatleConjecture`, `ponsBatleConjecture_at_zero`.
  - Definition 3 & Section 3 separation (lines 90--92, 239):
    `exists_isTreeChildDAG_not_isOneComponentTreeChildDAG`,
    `exists_treeChildNetwork_not_oneComponent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_03842

open Finset Function Relation Digraph
open scoped Nat KTuple

/-! ### Section 1: Remark 1 and Equation (1) -/

/-- **Remark 1 of `arXiv:2110.03842v1` (lines 61--63)**: for every `m : ℕ`,
`TreeChildNetwork (m + 1) 0` ($\mathcal{TC}_{m+1, 0}$) is canonically equivalent to
`PhylogeneticTree m` (nonplanar binary trees on `m + 1` leaves labeled `1, ..., m + 1`). -/
noncomputable def treeChildNetworkZeroEquivPhylogeneticTree (m : ℕ) :
    TreeChildNetwork (m + 1) 0 ≃ PhylogeneticTree m where
  toFun := Quotient.lift
    (fun A : LabeledTreeChildDAG (m + 1) 0 ↦ dagToPhylogeneticTree A.2)
    (fun A B ⟨iso, hiso⟩ ↦ dagToPhylogeneticTree_eq_of_iso A.2 B.2 iso hiso)
  invFun T := TreeChildNetwork.ofDAG (treeDAG T.val) (treeDAGLeaf T) (isTreeChildDAG_treeDAG T)
  left_inv := Quotient.ind fun A ↦ by
    change TreeChildNetwork.ofDAG (treeDAG (dagToPhylogeneticTree A.2).val)
        (treeDAGLeaf (dagToPhylogeneticTree A.2))
        (isTreeChildDAG_treeDAG (dagToPhylogeneticTree A.2)) =
      Quotient.mk (LabeledTreeChildDAG.instSetoid (m + 1) 0) A
    have hmk : Quotient.mk (LabeledTreeChildDAG.instSetoid (m + 1) 0) A =
        TreeChildNetwork.ofDAG A.1.1 A.1.2 A.2 := by
      symm
      change Quotient.mk (LabeledTreeChildDAG.instSetoid (m + 1) 0) _ =
        Quotient.mk (LabeledTreeChildDAG.instSetoid (m + 1) 0) A
      rw [Quotient.eq]
      exact ⟨(A.1.1.isoMapEquiv _).symm, fun x ↦ Equiv.symm_apply_apply _ (A.1.2 x)⟩
    rw [hmk, TreeChildNetwork.ofDAG_eq_iff]
    exact treeDAG_dagToPhylogeneticTree_iso A.2
  right_inv T := by
    let hT := isTreeChildDAG_treeDAG T
    let e := Fintype.equivFinOfCardEq hT.card_verts
    have hmap :
        dagToPhylogeneticTree
          (hT.of_iso (leaf₂ := (treeDAGLeaf T).trans e.toEmbedding)
            ((treeDAG T.val).isoMapEquiv e) (fun _ ↦ rfl)) =
          dagToPhylogeneticTree hT :=
      (dagToPhylogeneticTree_eq_of_iso hT _ ((treeDAG T.val).isoMapEquiv e)
        (fun _ ↦ rfl)).symm
    exact hmap.trans (dagToPhylogeneticTree_treeDAG_eq T)

/-- **Remark 1 for OTCs**: for every `m : ℕ`, `OneComponentTreeChildNetwork (m + 1) 0`
($\mathcal{OTC}_{m+1, 0}$) is canonically equivalent to `PhylogeneticTree m`. -/
noncomputable def oneComponentTreeChildNetworkZeroEquivPhylogeneticTree (m : ℕ) :
    OneComponentTreeChildNetwork (m + 1) 0 ≃ PhylogeneticTree m :=
  (oneComponentTreeChildNetworkZeroEquiv (m + 1)).trans
    (treeChildNetworkZeroEquivPhylogeneticTree m)

/-- When `n ≤ k` (in particular for `n = 0`), `TreeChildNetwork n k` is empty. -/
theorem isEmpty_treeChildNetwork_of_le {n k : ℕ} (hk : n ≤ k) :
    IsEmpty (TreeChildNetwork n k) :=
  ⟨fun N ↦ by have := N.bounds.2; omega⟩

/-- **Equation (1) (``, lines 77--80)**, bijection form: for `1 ≤ n`,
$\mathcal{TC}_{n, 0} \simeq \mathcal{C}_{n - 1, 0}$, coinciding with the `k = 0` specialization of
Theorem 1 (Section 3, line 237). -/
noncomputable def treeChildNetworkZeroEquivCWordZero {n : ℕ} (hn : 1 ≤ n) :
    TreeChildNetwork n 0 ≃ CWord (n - 1) 0 :=
  (oneComponentTreeChildNetworkZeroEquiv n).symm.trans
    ((oneComponentTreeChildNetworkEquiv hn).trans
      ((Equiv.prodUnique _ _).trans (hWordZeroEquivCWordZero (n - 1))))

/-- Evaluation of `treeChildNetworkZeroEquivCWordZero` via `oneComponentTreeChildNetworkEquiv`. -/
@[simp]
theorem treeChildNetworkZeroEquivCWordZero_apply {n : ℕ} (hn : 1 ≤ n)
    (T : TreeChildNetwork n 0) :
    treeChildNetworkZeroEquivCWordZero hn T =
      hWordZeroEquivCWordZero (n - 1)
        ((oneComponentTreeChildNetworkEquiv hn
          ((oneComponentTreeChildNetworkZeroEquiv n).symm T)).1) := by
  unfold treeChildNetworkZeroEquivCWordZero
  rfl

/-- **Equation (1) (``, lines 77--80)**, cardinality form:
$|\mathcal{TC}_{n, 0}| = |\mathcal{C}_{n - 1, 0}|$ for all `1 ≤ n`. -/
theorem card_treeChildNetwork_zero_eq_card_cWord_zero {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (TreeChildNetwork n 0) = Fintype.card (CWord (n - 1) 0) :=
  Fintype.card_congr (treeChildNetworkZeroEquivCWordZero hn)

/-- Exact count of $k = 0$ tree-child networks for `1 ≤ n`:
$|\mathcal{TC}_{n, 0}| = (2n - 3)!!$. -/
theorem card_treeChildNetwork_zero {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (TreeChildNetwork n 0) = (2 * n - 3)‼ := by
  rw [card_treeChildNetwork_zero_eq_card_cWord_zero hn, card_cWord_zero,
    show 2 * (n - 1) - 1 = 2 * n - 3 by omega]

/-- Classic Semple--Steel counting formula (cited in Lemma 2, line 208): for every `m : ℕ`,
`Fintype.card (PhylogeneticTree m) = (2 * m - 1)‼`. -/
theorem card_phylogeneticTree (m : ℕ) :
    Fintype.card (PhylogeneticTree m) = (2 * m - 1)‼ := by
  rw [← Fintype.card_congr (treeChildNetworkZeroEquivPhylogeneticTree m),
    card_treeChildNetwork_zero (Nat.succ_le_succ m.zero_le),
    show 2 * (m + 1) - 3 = 2 * m - 1 by omega]

/-! ### Section 2: Strict Inclusion $\mathcal{OTC}_{3,1} \subsetneq \mathcal{TC}_{3,1}$ -/

section NonOTC31

/-- Concrete 8-vertex tree-child DAG with `n = 3` leaves and `k = 1` reticulation node (`3`)
whose unique child (`4`) is a tree node, witnessing
$\mathcal{OTC}_{3,1} \subsetneq \mathcal{TC}_{3,1}$. -/
@[expose] def nonOTCDAG31 : Digraph (Fin 8) where
  Adj u v :=
    (match u, v with
      | 0, 1 | 1, 2 | 1, 3 | 2, 3 | 2, 5 | 3, 4 | 4, 6 | 4, 7 => true
      | _, _ => false) = true

/-- Leaf-labeling embedding `1 ↦ 5, 2 ↦ 6, 3 ↦ 7` for `nonOTCDAG31`. -/
@[expose] def nonOTCLeaf31 : Finset.Icc 1 3 ↪ Fin 8 where
  toFun x := if x.1 = 1 then 5 else if x.1 = 2 then 6 else 7
  inj' := by decide

private local instance instDecidableRelNonOTCDAG31Adj : DecidableRel nonOTCDAG31.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((match u, v with
    | 0, 1 | 1, 2 | 1, 3 | 2, 3 | 2, 5 | 3, 4 | 4, 6 | 4, 7 => true
    | _, _ => false) = true))

private theorem nonOTCDAG31_isRootNode_iff (v : Fin 8) :
    IsRootNode nonOTCDAG31 v ↔
      #{u : Fin 8 | nonOTCDAG31.Adj u v} = 0 ∧ #{w : Fin 8 | nonOTCDAG31.Adj v w} = 1 := by
  rw [isRootNode_iff, inDegree_eq_card_filter, outDegree_eq_card_filter]

private theorem nonOTCDAG31_isLeafNode_iff (v : Fin 8) :
    IsLeafNode nonOTCDAG31 v ↔
      #{u : Fin 8 | nonOTCDAG31.Adj u v} = 1 ∧ #{w : Fin 8 | nonOTCDAG31.Adj v w} = 0 := by
  rw [isLeafNode_iff, inDegree_eq_card_filter, outDegree_eq_card_filter]

private theorem nonOTCDAG31_isTreeNode_iff (v : Fin 8) :
    IsTreeNode nonOTCDAG31 v ↔
      #{u : Fin 8 | nonOTCDAG31.Adj u v} = 1 ∧ #{w : Fin 8 | nonOTCDAG31.Adj v w} = 2 := by
  rw [isTreeNode_iff, inDegree_eq_card_filter, outDegree_eq_card_filter]

private theorem nonOTCDAG31_isReticulationNode_iff (v : Fin 8) :
    IsReticulationNode nonOTCDAG31 v ↔
      #{u : Fin 8 | nonOTCDAG31.Adj u v} = 2 ∧ #{w : Fin 8 | nonOTCDAG31.Adj v w} = 1 := by
  rw [isReticulationNode_iff, inDegree_eq_card_filter, outDegree_eq_card_filter]

private local instance instDecidablePredIsRootNodeNonOTC31 :
    DecidablePred (IsRootNode nonOTCDAG31) :=
  fun v ↦ decidable_of_iff' _ (nonOTCDAG31_isRootNode_iff v)

private local instance instDecidablePredIsLeafNodeNonOTC31 :
    DecidablePred (IsLeafNode nonOTCDAG31) :=
  fun v ↦ decidable_of_iff' _ (nonOTCDAG31_isLeafNode_iff v)

private local instance instDecidablePredIsTreeNodeNonOTC31 :
    DecidablePred (IsTreeNode nonOTCDAG31) :=
  fun v ↦ decidable_of_iff' _ (nonOTCDAG31_isTreeNode_iff v)

private local instance instDecidablePredIsReticulationNodeNonOTC31 :
    DecidablePred (IsReticulationNode nonOTCDAG31) :=
  fun v ↦ decidable_of_iff' _ (nonOTCDAG31_isReticulationNode_iff v)

private theorem isAcyclic_nonOTCDAG31 : nonOTCDAG31.IsAcyclic := by
  have hadj_lt : ∀ u v : Fin 8, nonOTCDAG31.Adj u v → u < v := by decide
  have hlt : ∀ {u v : Fin 8}, TransGen nonOTCDAG31.Adj u v → u < v := by
    intro u v htr
    induction htr with
    | single hadj => exact hadj_lt _ _ hadj
    | tail _ hadj ih => exact lt_trans ih (hadj_lt _ _ hadj)
  exact fun v hv ↦ lt_irrefl v (hlt hv)

/-- `(nonOTCDAG31, nonOTCLeaf31)` is a valid tree-child DAG with `n = 3` leaves and `k = 1`
reticulation node. -/
theorem isTreeChildDAG_nonOTCDAG31 : IsTreeChildDAG nonOTCDAG31 3 1 nonOTCLeaf31 := by
  refine ⟨isAcyclic_nonOTCDAG31, by decide, ⟨0, by decide, by decide⟩, ?_, by decide, ?_⟩
  · ext v; simp only [Set.mem_range, Set.mem_ofPred_eq]; revert v; decide
  · have hset : {v : Fin 8 | IsReticulationNode nonOTCDAG31 v} =
        ((Finset.univ.filter (IsReticulationNode nonOTCDAG31) : Finset (Fin 8)) : Set (Fin 8)) := by
      ext v; simp
    rw [hset, Set.ncard_coe_finset]; decide

/-- `(nonOTCDAG31, nonOTCLeaf31)` is a tree-child DAG that fails the one-component condition. -/
theorem exists_isTreeChildDAG_not_isOneComponentTreeChildDAG :
    ∃ (D : Digraph (Fin 8)) (leaf : Finset.Icc 1 3 ↪ Fin 8),
      IsTreeChildDAG D 3 1 leaf ∧ ¬ IsOneComponentTreeChildDAG D 3 1 leaf :=
  ⟨nonOTCDAG31, nonOTCLeaf31, isTreeChildDAG_nonOTCDAG31, fun h ↦
    absurd (h.2 3 4 (by decide) (by decide)) (by decide)⟩

/-- **Strict inclusion $\mathcal{OTC}_{3,1} \subsetneq \mathcal{TC}_{3,1}$**: there exists a
tree-child network in `TreeChildNetwork 3 1` that does not belong to the image of
`OneComponentTreeChildNetwork.toTreeChildNetwork`. -/
theorem exists_treeChildNetwork_not_oneComponent :
    ∃ N : TreeChildNetwork 3 1,
      N ∉ Set.range (@OneComponentTreeChildNetwork.toTreeChildNetwork 3 1) := by
  refine ⟨TreeChildNetwork.ofDAG nonOTCDAG31 nonOTCLeaf31 isTreeChildDAG_nonOTCDAG31, ?_⟩
  rintro ⟨M, hM⟩
  refine Quotient.inductionOn M (fun A hA ↦ ?_) hM
  have hmk : Quotient.mk (LabeledOneComponentTreeChildDAG.instSetoid 3 1) A =
      OneComponentTreeChildNetwork.ofDAG A.1.1 A.1.2 A.2 := by
    symm
    change Quotient.mk (LabeledOneComponentTreeChildDAG.instSetoid 3 1) _ =
      Quotient.mk (LabeledOneComponentTreeChildDAG.instSetoid 3 1) A
    rw [Quotient.eq]
    exact ⟨(A.1.1.isoMapEquiv _).symm, fun x ↦ Equiv.symm_apply_apply _ (A.1.2 x)⟩
  have htc : TreeChildNetwork.ofDAG nonOTCDAG31 nonOTCLeaf31 isTreeChildDAG_nonOTCDAG31 =
      TreeChildNetwork.ofDAG A.1.1 A.1.2 A.2.1 := by
    rw [← hA, hmk]
    rfl
  obtain ⟨iso, _⟩ := (TreeChildNetwork.ofDAG_eq_iff isTreeChildDAG_nonOTCDAG31 A.2.1).mp htc
  have hret : IsReticulationNode A.1.1 (iso 3) := (Iso.isReticulationNode_iff iso).mpr (by decide)
  have hadj : A.1.1.Adj (iso 3) (iso 4) := iso.map_rel_iff.mpr (by decide)
  have hleaf : IsLeafNode nonOTCDAG31 4 := (Iso.isLeafNode_iff iso).mp (A.2.2 _ _ hret hadj)
  exact absurd hleaf (by decide)

end NonOTC31

/-! ### Section 3: The Open Pons--Batle Conjecture (`PonsBatleConjecture`) -/

/-- **Pons--Batle conjecture** (Section 1, lines 82--85 of `arXiv:2110.03842v1`, attributed to
Pons and Batle 2021): for all $n \ge 1$ and $0 \le k \le n - 1$ (i.e. $k < n$),
$$|\mathcal{TC}_{n, k}| = \frac{n!}{(n - k)!} |\mathcal{C}_{n - 1, k}|.$$ -/
def PonsBatleConjecture : Prop :=
  ∀ n k : ℕ, k < n →
    Fintype.card (TreeChildNetwork n k) = n.descFactorial k * Fintype.card (CWord (n - 1) k)

/-- Definitional unfolding of `PonsBatleConjecture`. -/
@[simp]
theorem ponsBatleConjecture_def :
    PonsBatleConjecture ↔
      ∀ n k : ℕ, k < n →
        Fintype.card (TreeChildNetwork n k) =
          n.descFactorial k * Fintype.card (CWord (n - 1) k) := Iff.rfl

/-- Unconditional verification of the $k = 0$ base case of `PonsBatleConjecture` via
equation (1). -/
theorem ponsBatleConjecture_at_zero {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (TreeChildNetwork n 0) = n.descFactorial 0 * Fintype.card (CWord (n - 1) 0) := by
  rw [Nat.descFactorial_zero, one_mul]
  exact card_treeChildNetwork_zero_eq_card_cWord_zero hn

end Papers.arxiv_2110_03842
