module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas M. Lewis, Fabian Salinas, "Optimal
   pebbling of complete binary trees and a meta-Fibonacci sequence", arXiv:2109.07328,
   https://arxiv.org/abs/2109.07328. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphPebbling.Defs
public import PaperLib.Combinatorics.GraphPebbling.Tree
public import PaperLib.Combinatorics.VertexSpan.PerfectBinaryTree
public import Papers.arxiv_2109_07328.Reduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Pebbling Configurations, Tree Reduction, and the Upper Bound on `π*(T^h)`

This module formalizes Section 3 ("The upper bound of $\pi^*(T^h)$") of Lewis and Salinas
(`arXiv:2109.07328v1`), proving `(SimpleGraph.perfectBinaryTree h).optimalPebblingNumber ≤
2 ^ h - kMax h` for all `h : ℕ` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_07328.IsSymmetric`, `Papers.arxiv_2109_07328.IsEven`,
  `Papers.arxiv_2109_07328.ofLevelWeights`, `Papers.arxiv_2109_07328.ofLevelList`,
  `Papers.arxiv_2109_07328.levelWeight`, `Papers.arxiv_2109_07328.configShift`,
  `Papers.arxiv_2109_07328.configRight`, `Papers.arxiv_2109_07328.configCapacity`,
  `Papers.arxiv_2109_07328.configReduceLeft`, `Papers.arxiv_2109_07328.configReduceRight`,
  `Papers.arxiv_2109_07328.configReduce`
* `Papers.arxiv_2109_07328.isPebblingSolvable_perfectBinaryTree_succ_iff`,
  `Papers.arxiv_2109_07328.isPebblingSolvable_perfectBinaryTree_succ_iff_configReduce`
* `Papers.arxiv_2109_07328.symmConfig`, `Papers.arxiv_2109_07328.pebblingSize_symmConfig`,
  `Papers.arxiv_2109_07328.partialSumS_natReduce_le_two_pow`,
  `Papers.arxiv_2109_07328.configReduce_symmConfig`,
  `Papers.arxiv_2109_07328.isPebblingSolvable_symmConfig`,
  `Papers.arxiv_2109_07328.optimalPebblingNumber_perfectBinaryTree_le`

## Source correspondence

* §3 (``, ``, ``, `Paper.tex`, lines 485–535):
  `IsSymmetric`, `IsEven`, `ofLevelWeights`, `ofLevelList`, `levelWeight`, `configShift`,
  `configCapacity`, `configCapacity_ofLevelWeights`, `configReduce`,
  `isPebblingSolvable_perfectBinaryTree_succ_iff`,
  `isPebblingSolvable_perfectBinaryTree_succ_iff_configReduce`.
* §3 (``, ``, ``, `Paper.tex`, lines 537–666):
  `symmConfigList`, `symmConfig`, `symmConfigFamily`, `pebblingSize_symmConfig`,
  `partialSumS_natReduce_le_two_pow`, `configReduce_symmConfig`, `isPebblingSolvable_symmConfig`,
  `optimalPebblingNumber_perfectBinaryTree_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_07328

open SimpleGraph

/-! ### Symmetric and even configurations and level weights -/

/-- A pebbling configuration `f` on `perfectBinaryTree h` is *symmetric* if vertices at the same
depth carry equal numbers of pebbles. -/
def IsSymmetric {h : ℕ} (f : PerfectBinaryTreeVertex h → ℕ) : Prop :=
  ∀ u v : PerfectBinaryTreeVertex h, u.depth = v.depth → f u = f v
theorem isSymmetric_def {h : ℕ} (f : PerfectBinaryTreeVertex h → ℕ) :
    IsSymmetric f ↔ ∀ u v : PerfectBinaryTreeVertex h, u.depth = v.depth → f u = f v := by rfl
@[simp] theorem isSymmetric_zero (f : PerfectBinaryTreeVertex 0 → ℕ) : IsSymmetric f := by
  intro u v _; cases u; cases v; rfl

/-- A pebbling configuration `f` on `perfectBinaryTree h` is *even* if `f v` is even at every
non-root vertex `v ≠ .root`. -/
def IsEven {h : ℕ} (f : PerfectBinaryTreeVertex h → ℕ) : Prop :=
  ∀ v : PerfectBinaryTreeVertex h, v ≠ .root → Even (f v)
theorem isEven_def {h : ℕ} (f : PerfectBinaryTreeVertex h → ℕ) :
    IsEven f ↔ ∀ v : PerfectBinaryTreeVertex h, v ≠ .root → Even (f v) := by rfl
@[simp] theorem isEven_zero (f : PerfectBinaryTreeVertex 0 → ℕ) : IsEven f := by
  intro v hv; cases v; exact (hv rfl).elim

/-- Symmetric configuration on `perfectBinaryTree h` assigning `w v.depth` pebbles to each `v`. -/
def ofLevelWeights (h : ℕ) (w : ℕ → ℕ) : PerfectBinaryTreeVertex h → ℕ := fun v ↦ w v.depth
theorem ofLevelWeights_def (h : ℕ) (w : ℕ → ℕ) :
    ofLevelWeights h w = fun v ↦ w v.depth := by rfl
@[simp] theorem ofLevelWeights_apply (h : ℕ) (w : ℕ → ℕ) (v : PerfectBinaryTreeVertex h) :
    ofLevelWeights h w v = w v.depth := by rfl
@[simp] theorem isSymmetric_ofLevelWeights (h : ℕ) (w : ℕ → ℕ) :
    IsSymmetric (ofLevelWeights h w) := fun _ _ huv ↦ congrArg w huv

/-- Symmetric configuration on `perfectBinaryTree h` built from a list `L` of level weights. -/
def ofLevelList (h : ℕ) (L : List ℕ) : PerfectBinaryTreeVertex h → ℕ :=
  ofLevelWeights h (fun i ↦ L.getD i 0)
theorem ofLevelList_def (h : ℕ) (L : List ℕ) :
    ofLevelList h L = ofLevelWeights h (fun i ↦ L.getD i 0) := by rfl
@[simp] theorem ofLevelList_apply (h : ℕ) (L : List ℕ) (v : PerfectBinaryTreeVertex h) :
    ofLevelList h L v = L.getD v.depth 0 := by rfl
@[simp] theorem isSymmetric_ofLevelList (h : ℕ) (L : List ℕ) : IsSymmetric (ofLevelList h L) :=
  isSymmetric_ofLevelWeights h _

/-- Canonical leftmost representative vertex at depth `i` (clamped at `h` when `i > h`). -/
def vertexAtDepth : (h i : ℕ) → PerfectBinaryTreeVertex h
  | _, 0 => .root
  | 0, _ + 1 => .root
  | h + 1, i + 1 => .left (vertexAtDepth h i)
@[simp] theorem vertexAtDepth_zero (h : ℕ) : vertexAtDepth h 0 = .root := by cases h <;> rfl
@[simp] theorem vertexAtDepth_succ_succ (h i : ℕ) :
    vertexAtDepth (h + 1) (i + 1) = .left (vertexAtDepth h i) := by rfl
@[simp] theorem depth_vertexAtDepth {h i : ℕ} (hi : i ≤ h) : (vertexAtDepth h i).depth = i := by
  induction h generalizing i with
  | zero => simp [Nat.le_zero.mp hi]
  | succ h ih => cases i with | zero => rfl | succ i => simp [ih (by omega : i ≤ h)]
theorem vertexAtDepth_ne_root {h i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ h) :
    vertexAtDepth h i ≠ .root := by
  intro heq; have hd := congrArg PerfectBinaryTreeVertex.depth heq
  rw [depth_vertexAtDepth hi2, PerfectBinaryTreeVertex.depth_root] at hd; omega

/-- Level-weight sequence `f_i` of `f` on `perfectBinaryTree h` (`0` for `i > h`). -/
def levelWeight {h : ℕ} (f : PerfectBinaryTreeVertex h → ℕ) (i : ℕ) : ℕ :=
  if i ≤ h then f (vertexAtDepth h i) else 0
theorem levelWeight_def {h : ℕ} (f : PerfectBinaryTreeVertex h → ℕ) (i : ℕ) :
    levelWeight f i = if i ≤ h then f (vertexAtDepth h i) else 0 := by rfl
@[simp] theorem levelWeight_zero {h : ℕ} (f : PerfectBinaryTreeVertex h → ℕ) :
    levelWeight f 0 = f .root := by simp [levelWeight]
theorem levelWeight_of_le {h i : ℕ} (f : PerfectBinaryTreeVertex h → ℕ) (hi : i ≤ h) :
    levelWeight f i = f (vertexAtDepth h i) := by simp [levelWeight, hi]
theorem levelWeight_of_gt {h i : ℕ} (f : PerfectBinaryTreeVertex h → ℕ) (hi : h < i) :
    levelWeight f i = 0 := by simp [levelWeight, Nat.not_le.mpr hi]
@[simp] theorem levelWeight_ofLevelWeights {h i : ℕ} (w : ℕ → ℕ) (hi : i ≤ h) :
    levelWeight (ofLevelWeights h w) i = w i := by
  rw [levelWeight_of_le _ hi, ofLevelWeights_apply, depth_vertexAtDepth hi]

theorem IsSymmetric.apply_eq_levelWeight {h : ℕ} {f : PerfectBinaryTreeVertex h → ℕ}
    (hf : IsSymmetric f) (v : PerfectBinaryTreeVertex h) : f v = levelWeight f v.depth := by
  rw [levelWeight_of_le f v.depth_le]
  exact hf v (vertexAtDepth h v.depth) (depth_vertexAtDepth v.depth_le).symm
theorem IsSymmetric.ofLevelWeights_levelWeight {h : ℕ} {f : PerfectBinaryTreeVertex h → ℕ}
    (hf : IsSymmetric f) : ofLevelWeights h (levelWeight f) = f :=
  funext fun v ↦ (hf.apply_eq_levelWeight v).symm

theorem isEven_ofLevelWeights_iff {h : ℕ} {w : ℕ → ℕ} :
    IsEven (ofLevelWeights h w) ↔ ∀ i, 1 ≤ i → i ≤ h → Even (w i) := by
  refine ⟨fun heven i hi1 hi2 ↦ ?_, fun hall v hv ↦
    hall v.depth (PerfectBinaryTreeVertex.depth_pos_of_ne_root hv) v.depth_le⟩
  have hv := heven (vertexAtDepth h i) (vertexAtDepth_ne_root hi1 hi2)
  rwa [ofLevelWeights_apply, depth_vertexAtDepth hi2] at hv

/-! ### Subtree restrictions, total pebbles, capacity `c(f)`, and reduction `r(f)` -/

/-- Left-shift `S(f)` of `f` on `perfectBinaryTree (h + 1)`, induced onto the left subtree. -/
def configShift {h : ℕ} (f : PerfectBinaryTreeVertex (h + 1) → ℕ) :
    PerfectBinaryTreeVertex h → ℕ := fun u ↦ f (.left u)
theorem configShift_def {h : ℕ} (f : PerfectBinaryTreeVertex (h + 1) → ℕ) :
    configShift f = fun u ↦ f (.left u) := by rfl
@[simp] theorem configShift_apply {h : ℕ} (f : PerfectBinaryTreeVertex (h + 1) → ℕ)
    (u : PerfectBinaryTreeVertex h) : configShift f u = f (.left u) := by rfl

/-- Restriction of `f` on `perfectBinaryTree (h + 1)` onto the right subtree. -/
def configRight {h : ℕ} (f : PerfectBinaryTreeVertex (h + 1) → ℕ) :
    PerfectBinaryTreeVertex h → ℕ := fun u ↦ f (.right u)
theorem configRight_def {h : ℕ} (f : PerfectBinaryTreeVertex (h + 1) → ℕ) :
    configRight f = fun u ↦ f (.right u) := by rfl
@[simp] theorem configRight_apply {h : ℕ} (f : PerfectBinaryTreeVertex (h + 1) → ℕ)
    (u : PerfectBinaryTreeVertex h) : configRight f u = f (.right u) := by rfl

@[simp] theorem configShift_ofLevelWeights (h : ℕ) (w : ℕ → ℕ) :
    configShift (ofLevelWeights (h + 1) w) = ofLevelWeights h (fun i ↦ w (i + 1)) := by ext; simp
@[simp] theorem configRight_ofLevelWeights (h : ℕ) (w : ℕ → ℕ) :
    configRight (ofLevelWeights (h + 1) w) = ofLevelWeights h (fun i ↦ w (i + 1)) := by ext; simp

theorem isSymmetric_configShift {h : ℕ} {f : PerfectBinaryTreeVertex (h + 1) → ℕ}
    (hf : IsSymmetric f) : IsSymmetric (configShift f) :=
  fun u v huv ↦ hf (.left u) (.left v) (by simp [huv])
theorem IsSymmetric.configRight_eq_configShift {h : ℕ}
    {f : PerfectBinaryTreeVertex (h + 1) → ℕ} (hf : IsSymmetric f) :
    configRight f = configShift f := funext fun u ↦ hf (.right u) (.left u) rfl
theorem IsEven.even_configShift_apply {h : ℕ} {f : PerfectBinaryTreeVertex (h + 1) → ℕ}
    (hf : IsEven f) (u : PerfectBinaryTreeVertex h) : Even (configShift f u) :=
  hf (.left u) (by simp)
theorem isEven_configShift {h : ℕ} {f : PerfectBinaryTreeVertex (h + 1) → ℕ}
    (hf : IsEven f) : IsEven (configShift f) := fun u _ ↦ hf.even_configShift_apply u

@[simp] theorem pebblingSize_perfectBinaryTree_zero (f : PerfectBinaryTreeVertex 0 → ℕ) :
    pebblingSize f = f .root := by
  rw [pebblingSize_def, Fintype.sum_equiv perfectBinaryTreeVertexZeroEquiv f (fun _ ↦ f .root)
    (fun v ↦ by cases v; rfl)]; simp

theorem pebblingSize_perfectBinaryTree_succ {h : ℕ}
    (f : PerfectBinaryTreeVertex (h + 1) → ℕ) :
    pebblingSize f =
      f .root + pebblingSize (configShift f) + pebblingSize (configRight f) := by
  rw [pebblingSize_def, Fintype.sum_equiv (perfectBinaryTreeVertexSuccEquiv h) f
    (Sum.elim (fun _ ↦ f .root) (Sum.elim (configShift f) (configRight f)))
    (fun v ↦ by cases v <;> rfl)]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr]
  rw [← pebblingSize_def, ← pebblingSize_def, add_assoc]

/-- Total pebble count `n(f) = ∑_{i=0}^h 2^i w_i` for `ofLevelWeights h w`. -/
theorem pebblingSize_ofLevelWeights (h : ℕ) (w : ℕ → ℕ) :
    pebblingSize (ofLevelWeights h w) = ∑ i ∈ Finset.range (h + 1), 2 ^ i * w i := by
  induction h generalizing w with
  | zero => simp
  | succ h ih =>
    rw [pebblingSize_perfectBinaryTree_succ, configShift_ofLevelWeights,
      configRight_ofLevelWeights, ofLevelWeights_apply, PerfectBinaryTreeVertex.depth_root,
      ih (fun i ↦ w (i + 1))]
    conv_rhs => rw [Finset.sum_range_succ']
    have htwo : ∑ i ∈ Finset.range (h + 1), 2 ^ (i + 1) * w (i + 1) =
        (∑ i ∈ Finset.range (h + 1), 2 ^ i * w (i + 1)) +
          ∑ i ∈ Finset.range (h + 1), 2 ^ i * w (i + 1) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [htwo]; ring

/-- Total pebble count `n(f) = ∑_{i=0}^h 2^i f_i` for any symmetric configuration `f`. -/
theorem IsSymmetric.pebblingSize_eq_sum {h : ℕ} {f : PerfectBinaryTreeVertex h → ℕ}
    (hf : IsSymmetric f) :
    pebblingSize f = ∑ i ∈ Finset.range (h + 1), 2 ^ i * levelWeight f i := by
  conv_lhs => rw [← hf.ofLevelWeights_levelWeight]
  rw [pebblingSize_ofLevelWeights]

/-- Root accumulation capacity `c(f)` of `f` on `perfectBinaryTree h`: the maximum number of
pebbles deliverable to `.root`. -/
noncomputable def configCapacity {h : ℕ} (f : PerfectBinaryTreeVertex h → ℕ) : ℕ :=
  (isTree_perfectBinaryTree h).treeMaxPebbles .root f .root
theorem configCapacity_def {h : ℕ} (f : PerfectBinaryTreeVertex h → ℕ) :
    configCapacity f = (isTree_perfectBinaryTree h).treeMaxPebbles .root f .root := by rfl
@[simp] theorem configCapacity_zero (f : PerfectBinaryTreeVertex 0 → ℕ) :
    configCapacity f = f .root := by
  refine (isTree_perfectBinaryTree 0).treeMaxPebbles_of_children_empty ?_ f
  ext v; simp [IsTree.isChild_iff_adj_and_dist_eq]

private def leftVertexEmb (h : ℕ) :
    PerfectBinaryTreeVertex h ↪ PerfectBinaryTreeVertex (h + 1) :=
  ⟨.left, fun _ _ ↦ PerfectBinaryTreeVertex.left.inj⟩
@[simp] private lemma leftVertexEmb_apply (h : ℕ) (u : PerfectBinaryTreeVertex h) :
    leftVertexEmb h u = .left u := rfl
private def rightVertexEmb (h : ℕ) :
    PerfectBinaryTreeVertex h ↪ PerfectBinaryTreeVertex (h + 1) :=
  ⟨.right, fun _ _ ↦ PerfectBinaryTreeVertex.right.inj⟩
@[simp] private lemma rightVertexEmb_apply (h : ℕ) (u : PerfectBinaryTreeVertex h) :
    rightVertexEmb h u = .right u := rfl

private lemma isChild_iff {h : ℕ} (o x v : PerfectBinaryTreeVertex h) :
    (isTree_perfectBinaryTree h).IsChild o x v ↔
      (perfectBinaryTree h).Adj x v ∧
        (perfectBinaryTree h).dist o v = (perfectBinaryTree h).dist o x + 1 :=
  (isTree_perfectBinaryTree h).isChild_iff_adj_and_dist_eq

private lemma treeMaxPebbles_of_children_map {h : ℕ} (o : PerfectBinaryTreeVertex (h + 1))
    (emb : PerfectBinaryTreeVertex h ↪ PerfectBinaryTreeVertex (h + 1))
    (hch : ∀ u, (Set.toFinite ((isTree_perfectBinaryTree (h + 1)).children o (emb u))).toFinset =
      ((Set.toFinite ((isTree_perfectBinaryTree h).children .root u)).toFinset).map emb)
    (f : PerfectBinaryTreeVertex (h + 1) → ℕ) (u : PerfectBinaryTreeVertex h) :
    (isTree_perfectBinaryTree (h + 1)).treeMaxPebbles o f (emb u) =
      (isTree_perfectBinaryTree h).treeMaxPebbles .root (f ∘ emb) u := by
  suffices haux : ∀ k : ℕ, ∀ v : PerfectBinaryTreeVertex h, h - v.depth = k →
      (isTree_perfectBinaryTree (h + 1)).treeMaxPebbles o f (emb v) =
        (isTree_perfectBinaryTree h).treeMaxPebbles .root (f ∘ emb) v from haux _ u rfl
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro v hkv
    rw [(isTree_perfectBinaryTree (h + 1)).treeMaxPebbles_eq_toFinset,
      (isTree_perfectBinaryTree h).treeMaxPebbles_eq_toFinset, hch v, Finset.sum_map]
    congr 1; refine Finset.sum_congr rfl fun c hc ↦ ?_
    have ⟨_, hdist⟩ : (perfectBinaryTree h).Adj v c ∧ c.depth = v.depth + 1 := by
      simpa [isChild_iff] using hc
    have hc_le : c.depth ≤ h := c.depth_le
    rw [ih (h - c.depth) (by omega) c rfl]

private lemma children_root_root_toFinset (h : ℕ) :
    (Set.toFinite ((isTree_perfectBinaryTree (h + 1)).children .root .root)).toFinset =
      {.left .root, .right .root} := by ext v; cases v <;> simp +contextual [isChild_iff]
private lemma children_root_left_toFinset (h : ℕ) (u : PerfectBinaryTreeVertex h) :
    (Set.toFinite ((isTree_perfectBinaryTree (h + 1)).children .root (.left u))).toFinset =
      ((Set.toFinite ((isTree_perfectBinaryTree h).children .root u)).toFinset).map
        (leftVertexEmb h) := by ext v; cases v <;> simp +contextual [isChild_iff]

theorem treeMaxPebbles_perfectBinaryTree_root_left {h : ℕ}
    (f : PerfectBinaryTreeVertex (h + 1) → ℕ) (u : PerfectBinaryTreeVertex h) :
    (isTree_perfectBinaryTree (h + 1)).treeMaxPebbles .root f (.left u) =
      (isTree_perfectBinaryTree h).treeMaxPebbles .root (configShift f) u :=
  treeMaxPebbles_of_children_map .root (leftVertexEmb h) (children_root_left_toFinset h) f u

theorem treeMaxPebbles_perfectBinaryTree_root_right {h : ℕ}
    (f : PerfectBinaryTreeVertex (h + 1) → ℕ) (u : PerfectBinaryTreeVertex h) :
    (isTree_perfectBinaryTree (h + 1)).treeMaxPebbles .root f (.right u) =
      (isTree_perfectBinaryTree h).treeMaxPebbles .root (configRight f) u := by
  have hiso := (swapBranchesIso h).treeMaxPebbles_eq (isTree_perfectBinaryTree (h + 1))
    .root (f ∘ swapBranchesIso h) (.left u)
  have hcomp : (f ∘ swapBranchesIso h) ∘ (swapBranchesIso h).symm = f := by ext v; cases v <;> rfl
  simp only [swapBranchesIso_root, swapBranchesIso_left, hcomp] at hiso
  rw [hiso, treeMaxPebbles_perfectBinaryTree_root_left]; rfl

/-- Recursive formula for `configCapacity` on `perfectBinaryTree (h + 1)` via subtrees. -/
theorem configCapacity_succ {h : ℕ} (f : PerfectBinaryTreeVertex (h + 1) → ℕ) :
    configCapacity f =
      f .root + configCapacity (configShift f) / 2 + configCapacity (configRight f) / 2 := by
  rw [configCapacity_def, (isTree_perfectBinaryTree (h + 1)).treeMaxPebbles_eq_toFinset,
    children_root_root_toFinset, Finset.sum_pair (by simp),
    treeMaxPebbles_perfectBinaryTree_root_left, treeMaxPebbles_perfectBinaryTree_root_right,
    ← configCapacity_def, ← configCapacity_def, add_assoc]

private lemma even_sum_range {n : ℕ} {g : ℕ → ℕ} (hg : ∀ i ∈ Finset.range n, Even (g i)) :
    Even (∑ i ∈ Finset.range n, g i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (ih fun i hi ↦ hg i (Finset.mem_range.mpr (by simp at hi; omega))).add
      (hg n (Finset.mem_range.mpr (by omega)))

/-- For an even symmetric configuration `ofLevelWeights h w`, `configCapacity` equals
`∑_{i=0}^h w_i`. -/
theorem configCapacity_ofLevelWeights {h : ℕ} {w : ℕ → ℕ}
    (heven : IsEven (ofLevelWeights h w)) :
    configCapacity (ofLevelWeights h w) = ∑ i ∈ Finset.range (h + 1), w i := by
  induction h generalizing w with
  | zero => simp
  | succ h ih =>
    have hw := isEven_ofLevelWeights_iff.mp heven
    have hsh := ih (w := fun i ↦ w (i + 1))
      (isEven_ofLevelWeights_iff.mpr fun i hi1 hi2 ↦ hw (i + 1) (by omega) (by omega))
    obtain ⟨m, hm⟩ : Even (∑ i ∈ Finset.range (h + 1), w (i + 1)) :=
      even_sum_range fun i hi ↦ hw (i + 1) (by omega) (by simp at hi; omega)
    rw [configCapacity_succ, configShift_ofLevelWeights, configRight_ofLevelWeights,
      ofLevelWeights_apply, PerfectBinaryTreeVertex.depth_root, hsh]
    conv_rhs => rw [Finset.sum_range_succ']
    rw [hm]; omega

/-- For any symmetric and even configuration `f` on `perfectBinaryTree h`,
`configCapacity f = ∑_{i=0}^h f_i`. -/
theorem configCapacity_eq_sum_levelWeight {h : ℕ} {f : PerfectBinaryTreeVertex h → ℕ}
    (hf_symm : IsSymmetric f) (hf_even : IsEven f) :
    configCapacity f = ∑ i ∈ Finset.range (h + 1), levelWeight f i := by
  conv_lhs => rw [← hf_symm.ofLevelWeights_levelWeight]
  rw [configCapacity_ofLevelWeights (by rwa [hf_symm.ofLevelWeights_levelWeight])]

theorem even_configCapacity_configShift {h : ℕ} {f : PerfectBinaryTreeVertex (h + 1) → ℕ}
    (hf_symm : IsSymmetric f) (hf_even : IsEven f) :
    Even (configCapacity (configShift f)) := by
  rw [configCapacity_eq_sum_levelWeight (isSymmetric_configShift hf_symm)
    (isEven_configShift hf_even)]
  refine even_sum_range fun i hi ↦ ?_
  rw [levelWeight_of_le _ (by simp at hi; omega)]; exact hf_even.even_configShift_apply _

/-- Left-subtree reduction of an arbitrary configuration `f` on `perfectBinaryTree (h + 1)`. -/
noncomputable def configReduceLeft {h : ℕ} (f : PerfectBinaryTreeVertex (h + 1) → ℕ) :
    PerfectBinaryTreeVertex h → ℕ :=
  fun u ↦ if u = .root then f (.left .root) + (f .root + configCapacity (configRight f) / 2) / 2
    else f (.left u)
theorem configReduceLeft_def {h : ℕ} (f : PerfectBinaryTreeVertex (h + 1) → ℕ) :
    configReduceLeft f = fun u ↦ if u = .root then
      f (.left .root) + (f .root + configCapacity (configRight f) / 2) / 2 else f (.left u) := by
  rfl
@[simp] theorem configReduceLeft_root {h : ℕ} (f : PerfectBinaryTreeVertex (h + 1) → ℕ) :
    configReduceLeft f .root =
      f (.left .root) + (f .root + configCapacity (configRight f) / 2) / 2 := by
  simp [configReduceLeft]
theorem configReduceLeft_of_ne_root {h : ℕ} (f : PerfectBinaryTreeVertex (h + 1) → ℕ)
    {u : PerfectBinaryTreeVertex h} (hu : u ≠ .root) :
    configReduceLeft f u = f (.left u) := by simp [configReduceLeft, hu]

/-- Right-subtree reduction of an arbitrary configuration `f` on `perfectBinaryTree (h + 1)`. -/
noncomputable def configReduceRight {h : ℕ} (f : PerfectBinaryTreeVertex (h + 1) → ℕ) :
    PerfectBinaryTreeVertex h → ℕ :=
  fun u ↦ if u = .root then f (.right .root) + (f .root + configCapacity (configShift f) / 2) / 2
    else f (.right u)
theorem configReduceRight_def {h : ℕ} (f : PerfectBinaryTreeVertex (h + 1) → ℕ) :
    configReduceRight f = fun u ↦ if u = .root then
      f (.right .root) + (f .root + configCapacity (configShift f) / 2) / 2 else f (.right u) := by
  rfl
@[simp] theorem configReduceRight_root {h : ℕ} (f : PerfectBinaryTreeVertex (h + 1) → ℕ) :
    configReduceRight f .root =
      f (.right .root) + (f .root + configCapacity (configShift f) / 2) / 2 := by
  simp [configReduceRight]
theorem configReduceRight_of_ne_root {h : ℕ} (f : PerfectBinaryTreeVertex (h + 1) → ℕ)
    {u : PerfectBinaryTreeVertex h} (hu : u ≠ .root) :
    configReduceRight f u = f (.right u) := by simp [configReduceRight, hu]
theorem configReduceRight_eq_configReduceLeft_swap {h : ℕ}
    (f : PerfectBinaryTreeVertex (h + 1) → ℕ) :
    configReduceRight f = configReduceLeft (f ∘ swapBranchesIso h) := by rfl

/-- Reduction `r(f)` of `f` on `perfectBinaryTree (h + 1)` onto `perfectBinaryTree h`. -/
noncomputable def configReduce {h : ℕ} (f : PerfectBinaryTreeVertex (h + 1) → ℕ) :
    PerfectBinaryTreeVertex h → ℕ :=
  fun u ↦ if u = .root then f (.left .root) + (f .root + configCapacity (configShift f) / 2) / 2
    else f (.left u)
theorem configReduce_def {h : ℕ} (f : PerfectBinaryTreeVertex (h + 1) → ℕ) :
    configReduce f = fun u ↦ if u = .root then
      f (.left .root) + (f .root + configCapacity (configShift f) / 2) / 2 else f (.left u) := by
  rfl
@[simp] theorem configReduce_root {h : ℕ} (f : PerfectBinaryTreeVertex (h + 1) → ℕ) :
    configReduce f .root =
      f (.left .root) + (f .root + configCapacity (configShift f) / 2) / 2 := by
  simp [configReduce]
theorem configReduce_of_ne_root {h : ℕ} (f : PerfectBinaryTreeVertex (h + 1) → ℕ)
    {u : PerfectBinaryTreeVertex h} (hu : u ≠ .root) :
    configReduce f u = f (.left u) := by simp [configReduce, hu]

theorem configReduce_ofLevelWeights (h : ℕ) (w : ℕ → ℕ) :
    configReduce (ofLevelWeights (h + 1) w) = ofLevelWeights h (fun i ↦ match i with
      | 0 => w 1 + (w 0 + configCapacity (ofLevelWeights h (fun j ↦ w (j + 1))) / 2) / 2
      | j + 1 => w (j + 2)) := by
  ext u; by_cases hu : u = .root
  · subst hu; simp [configShift_ofLevelWeights]
  · rw [configReduce_of_ne_root _ hu, ofLevelWeights_apply, ofLevelWeights_apply,
      PerfectBinaryTreeVertex.depth_left]
    obtain ⟨i, hi⟩ :=
      Nat.exists_eq_succ_of_ne_zero (mt PerfectBinaryTreeVertex.depth_eq_zero_iff.mp hu)
    rw [hi]

theorem IsSymmetric.configReduceLeft_eq {h : ℕ} {f : PerfectBinaryTreeVertex (h + 1) → ℕ}
    (hf : IsSymmetric f) : configReduceLeft f = configReduce f := by
  ext u; by_cases hu : u = .root
  · subst hu; rw [configReduceLeft_root, configReduce_root, hf.configRight_eq_configShift]
  · simp [configReduceLeft_of_ne_root _ hu, configReduce_of_ne_root _ hu]
theorem IsSymmetric.configReduceRight_eq {h : ℕ} {f : PerfectBinaryTreeVertex (h + 1) → ℕ}
    (hf : IsSymmetric f) : configReduceRight f = configReduce f := by
  have hswap : f ∘ swapBranchesIso h = f := funext fun v ↦ hf _ _ (by cases v <;> rfl)
  rw [configReduceRight_eq_configReduceLeft_swap, hswap, hf.configReduceLeft_eq]
theorem isSymmetric_configReduce {h : ℕ} {f : PerfectBinaryTreeVertex (h + 1) → ℕ}
    (hf : IsSymmetric f) : IsSymmetric (configReduce f) := by
  intro u v huv; by_cases hu : u = .root
  · subst hu; exact congrArg _ (PerfectBinaryTreeVertex.depth_eq_zero_iff.mp huv.symm).symm
  · have hv : v ≠ .root := fun hv0 ↦ hu (PerfectBinaryTreeVertex.depth_eq_zero_iff.mp
      (huv.trans (hv0 ▸ PerfectBinaryTreeVertex.depth_root)))
    rw [configReduce_of_ne_root _ hu, configReduce_of_ne_root _ hv]
    exact hf (.left u) (.left v) (by simp [huv])
theorem isEven_configReduce {h : ℕ} {f : PerfectBinaryTreeVertex (h + 1) → ℕ}
    (hf : IsEven f) : IsEven (configReduce f) := by
  intro u hu; rw [configReduce_of_ne_root _ hu]; exact hf (.left u) (by simp)

/-! ### Recursive solvability on `perfectBinaryTree (h + 1)` and Lemma `Reduction` -/

private lemma children_left_right_toFinset (h : ℕ) (w u : PerfectBinaryTreeVertex h) :
    (Set.toFinite ((isTree_perfectBinaryTree (h + 1)).children (.left w) (.right u))).toFinset =
      ((Set.toFinite ((isTree_perfectBinaryTree h).children .root u)).toFinset).map
        (rightVertexEmb h) := by
  ext v; cases v with
  | root => simp [isChild_iff]; omega
  | left _ => simp [isChild_iff]
  | right _ => simp [isChild_iff]; omega
private lemma treeMaxPebbles_left_right {h : ℕ}
    (f : PerfectBinaryTreeVertex (h + 1) → ℕ) (w u : PerfectBinaryTreeVertex h) :
    (isTree_perfectBinaryTree (h + 1)).treeMaxPebbles (.left w) f (.right u) =
      (isTree_perfectBinaryTree h).treeMaxPebbles .root (configRight f) u :=
  treeMaxPebbles_of_children_map (.left w) (rightVertexEmb h) (children_left_right_toFinset h w) f u
private lemma children_left_root_toFinset (h : ℕ) (w : PerfectBinaryTreeVertex h) :
    (Set.toFinite ((isTree_perfectBinaryTree (h + 1)).children (.left w) .root)).toFinset =
      {.right .root} := by
  ext v; cases v with
  | left c => simp +contextual [isChild_iff]; omega
  | _ => simp +contextual [isChild_iff]
private lemma treeMaxPebbles_left_topRoot {h : ℕ}
    (f : PerfectBinaryTreeVertex (h + 1) → ℕ) (w : PerfectBinaryTreeVertex h) :
    (isTree_perfectBinaryTree (h + 1)).treeMaxPebbles (.left w) f .root =
      f .root + configCapacity (configRight f) / 2 := by
  rw [(isTree_perfectBinaryTree (h + 1)).treeMaxPebbles_eq_toFinset, children_left_root_toFinset,
    Finset.sum_singleton, treeMaxPebbles_left_right, ← configCapacity_def]
private lemma children_left_left_ne_root_toFinset {h : ℕ} (w : PerfectBinaryTreeVertex h)
    {x : PerfectBinaryTreeVertex h} (hx : x ≠ .root) :
    (Set.toFinite ((isTree_perfectBinaryTree (h + 1)).children (.left w) (.left x))).toFinset =
      ((Set.toFinite ((isTree_perfectBinaryTree h).children w x)).toFinset).map
        (leftVertexEmb h) := by ext v; cases v <;> simp +contextual [isChild_iff, hx]
private lemma children_left_left_root_toFinset (h : ℕ) (w : PerfectBinaryTreeVertex h) :
    (Set.toFinite ((isTree_perfectBinaryTree (h + 1)).children (.left w) (.left .root))).toFinset =
      insert .root (((Set.toFinite ((isTree_perfectBinaryTree h).children w .root)).toFinset).map
        (leftVertexEmb h)) := by ext v; cases v <;> simp [isChild_iff]

/-- Exact subtree reduction identity for `treeMaxPebbles` on the left branch of
`perfectBinaryTree (h + 1)`. -/
theorem treeMaxPebbles_perfectBinaryTree_left {h : ℕ}
    (f : PerfectBinaryTreeVertex (h + 1) → ℕ) (w x : PerfectBinaryTreeVertex h) :
    (isTree_perfectBinaryTree (h + 1)).treeMaxPebbles (.left w) f (.left x) =
      (isTree_perfectBinaryTree h).treeMaxPebbles w (configReduceLeft f) x := by
  let hT := isTree_perfectBinaryTree h
  suffices haux : ∀ k : ℕ, ∀ u : PerfectBinaryTreeVertex h,
      Fintype.card (PerfectBinaryTreeVertex h) - (perfectBinaryTree h).dist w u = k →
      (isTree_perfectBinaryTree (h + 1)).treeMaxPebbles (.left w) f (.left u) =
        hT.treeMaxPebbles w (configReduceLeft f) u from haux _ x rfl
  intro k; induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u hku
    have hstep_child : ∀ c ∈ (Set.toFinite (hT.children w u)).toFinset,
        (isTree_perfectBinaryTree (h + 1)).treeMaxPebbles (.left w) f (.left c) / 2 =
          hT.treeMaxPebbles w (configReduceLeft f) c / 2 := by
      intro c hc
      have hdist : (perfectBinaryTree h).dist w c = (perfectBinaryTree h).dist w u + 1 :=
        (isChild_iff w u c).mp ((Set.Finite.mem_toFinset _).mp hc) |>.2
      have hlt_card :
          (perfectBinaryTree h).dist w c < Fintype.card (PerfectBinaryTreeVertex h) := by
        rw [← hT.uniquePath_length_eq_dist w c]; exact (hT.uniquePath_isPath w c).length_lt
      rw [ih (Fintype.card (PerfectBinaryTreeVertex h) - (perfectBinaryTree h).dist w c)
        (by omega) c rfl]
    by_cases hu : u = .root
    · subst hu
      have hnotMem : (.root : PerfectBinaryTreeVertex (h + 1)) ∉
          ((Set.toFinite (hT.children w .root)).toFinset).map (leftVertexEmb h) := by simp
      rw [(isTree_perfectBinaryTree (h + 1)).treeMaxPebbles_eq_toFinset,
        hT.treeMaxPebbles_eq_toFinset, children_left_left_root_toFinset,
        Finset.sum_insert hnotMem, Finset.sum_map, treeMaxPebbles_left_topRoot,
        configReduceLeft_root, ← add_assoc]
      exact congrArg _ (Finset.sum_congr rfl hstep_child)
    · rw [(isTree_perfectBinaryTree (h + 1)).treeMaxPebbles_eq_toFinset,
        hT.treeMaxPebbles_eq_toFinset, children_left_left_ne_root_toFinset w hu, Finset.sum_map,
        configReduceLeft_of_ne_root f hu]
      exact congrArg _ (Finset.sum_congr rfl hstep_child)

/-- Root target solvability on `perfectBinaryTree h` via `configCapacity`. -/
theorem pebblingReachable_perfectBinaryTree_root_iff {h : ℕ} (f : PerfectBinaryTreeVertex h → ℕ) :
    (perfectBinaryTree h).PebblingReachable f .root ↔ 1 ≤ configCapacity f :=
  (isTree_perfectBinaryTree h).pebblingReachable_iff_one_le_treeMaxPebbles .root f

/-- Left-subtree target solvability on `perfectBinaryTree (h + 1)` reduces to `configReduceLeft f`
on `perfectBinaryTree h`. -/
theorem pebblingReachable_perfectBinaryTree_left_iff {h : ℕ}
    (f : PerfectBinaryTreeVertex (h + 1) → ℕ) (w : PerfectBinaryTreeVertex h) :
    (perfectBinaryTree (h + 1)).PebblingReachable f (.left w) ↔
      (perfectBinaryTree h).PebblingReachable (configReduceLeft f) w := by
  rw [(isTree_perfectBinaryTree (h + 1)).pebblingReachable_iff_one_le_treeMaxPebbles (.left w) f,
    (isTree_perfectBinaryTree h).pebblingReachable_iff_one_le_treeMaxPebbles w
      (configReduceLeft f),
    treeMaxPebbles_perfectBinaryTree_left]

/-- Right-subtree target solvability on `perfectBinaryTree (h + 1)` reduces to
`configReduceRight f` on `perfectBinaryTree h`. -/
theorem pebblingReachable_perfectBinaryTree_right_iff {h : ℕ}
    (f : PerfectBinaryTreeVertex (h + 1) → ℕ) (w : PerfectBinaryTreeVertex h) :
    (perfectBinaryTree (h + 1)).PebblingReachable f (.right w) ↔
      (perfectBinaryTree h).PebblingReachable (configReduceRight f) w := by
  have hiso := (swapBranchesIso h).pebblingReachable_iff
    (D := f ∘ swapBranchesIso h) (v := .left w)
  have hcomp : (f ∘ swapBranchesIso h) ∘ (swapBranchesIso h).symm = f := by ext v; cases v <;> rfl
  simp only [swapBranchesIso_left, hcomp] at hiso
  rw [hiso, pebblingReachable_perfectBinaryTree_left_iff,
    ← configReduceRight_eq_configReduceLeft_swap]

/-- General recursive characterization of global pebbling solvability on
`perfectBinaryTree (h + 1)` for an arbitrary configuration `f`. -/
theorem isPebblingSolvable_perfectBinaryTree_succ_iff {h : ℕ}
    (f : PerfectBinaryTreeVertex (h + 1) → ℕ) :
    (perfectBinaryTree (h + 1)).IsPebblingSolvable f ↔
      1 ≤ f .root + configCapacity (configShift f) / 2 + configCapacity (configRight f) / 2 ∧
        (perfectBinaryTree h).IsPebblingSolvable (configReduceLeft f) ∧
        (perfectBinaryTree h).IsPebblingSolvable (configReduceRight f) := by
  rw [isPebblingSolvable_iff_forall, isPebblingSolvable_iff_forall,
    isPebblingSolvable_iff_forall]
  refine ⟨fun hf ↦ ⟨?_,
      fun w ↦ (pebblingReachable_perfectBinaryTree_left_iff f w).mp (hf (.left w)),
      fun w ↦ (pebblingReachable_perfectBinaryTree_right_iff f w).mp (hf (.right w))⟩, ?_⟩
  · rw [← configCapacity_succ]
    exact (pebblingReachable_perfectBinaryTree_root_iff f).mp (hf .root)
  · rintro ⟨hroot, hleft, hright⟩ (_ | w | w)
    · rwa [pebblingReachable_perfectBinaryTree_root_iff, configCapacity_succ]
    · exact (pebblingReachable_perfectBinaryTree_left_iff f w).mpr (hleft w)
    · exact (pebblingReachable_perfectBinaryTree_right_iff f w).mpr (hright w)

/-- Recursive characterization of global solvability on `perfectBinaryTree (h + 1)` for any
symmetric configuration `f`. -/
theorem isPebblingSolvable_perfectBinaryTree_succ_iff_of_isSymmetric {h : ℕ}
    {f : PerfectBinaryTreeVertex (h + 1) → ℕ} (hf : IsSymmetric f) :
    (perfectBinaryTree (h + 1)).IsPebblingSolvable f ↔
      1 ≤ f .root + 2 * (configCapacity (configShift f) / 2) ∧
        (perfectBinaryTree h).IsPebblingSolvable (configReduce f) := by
  rw [isPebblingSolvable_perfectBinaryTree_succ_iff, hf.configRight_eq_configShift,
    hf.configReduceLeft_eq, hf.configReduceRight_eq, and_self]
  have htwo : f .root + configCapacity (configShift f) / 2 + configCapacity (configShift f) / 2 =
      f .root + 2 * (configCapacity (configShift f) / 2) := by ring
  rw [htwo]

/-- An even symmetric configuration `f` pebbles `perfectBinaryTree (h + 1)` if and only if at least
one pebble can be brought to the root (`1 ≤ f .root + configCapacity (configShift f)`) and
`configReduce f` pebbles `perfectBinaryTree h`. -/
theorem isPebblingSolvable_perfectBinaryTree_succ_iff_configReduce {h : ℕ}
    {f : PerfectBinaryTreeVertex (h + 1) → ℕ} (hf_symm : IsSymmetric f) (hf_even : IsEven f) :
    (perfectBinaryTree (h + 1)).IsPebblingSolvable f ↔
      1 ≤ f .root + configCapacity (configShift f) ∧
        (perfectBinaryTree h).IsPebblingSolvable (configReduce f) := by
  rw [isPebblingSolvable_perfectBinaryTree_succ_iff_of_isSymmetric hf_symm]
  obtain ⟨m, hm⟩ := even_configCapacity_configShift hf_symm hf_even
  have h2 : 2 * ((m + m) / 2) = m + m := by omega
  rw [hm, h2]

/-! ### The canonical family `symmConfig`, Lemmas `NumF` and `BigReduce`, and `MainUpperResult` -/

/-- Level-weight list `Join[[2^h - s_k], 2 Pad_h(⟨k⟩_M)]` of `symmConfig h k`. -/
def symmConfigList (h k : ℕ) : List ℕ :=
  join [[2 ^ h - partialSumS k], (padRight h (mDigits k)).map (2 * ·)]
theorem symmConfigList_def (h k : ℕ) :
    symmConfigList h k =
      join [[2 ^ h - partialSumS k], (padRight h (mDigits k)).map (2 * ·)] := by rfl
theorem symmConfigList_eq_cons (h k : ℕ) :
    symmConfigList h k = (2 ^ h - partialSumS k) :: (padRight h (mDigits k)).map (2 * ·) := by
  simp [symmConfigList]

/-- Canonical symmetric even pebbling configuration `f_{h,k}` on `perfectBinaryTree h`. -/
def symmConfig (h k : ℕ) : PerfectBinaryTreeVertex h → ℕ := ofLevelList h (symmConfigList h k)
theorem symmConfig_def (h k : ℕ) : symmConfig h k = ofLevelList h (symmConfigList h k) := by rfl

/-- The family `F_h = {f_{h,k} : s_k ≤ 2^h}` of configurations on `perfectBinaryTree h`. -/
def symmConfigFamily (h : ℕ) : Set (PerfectBinaryTreeVertex h → ℕ) :=
  {f | ∃ k : ℕ, partialSumS k ≤ 2 ^ h ∧ f = symmConfig h k}
theorem mem_symmConfigFamily_iff {h : ℕ} {f : PerfectBinaryTreeVertex h → ℕ} :
    f ∈ symmConfigFamily h ↔ ∃ k : ℕ, partialSumS k ≤ 2 ^ h ∧ f = symmConfig h k := by rfl
theorem symmConfig_mem_symmConfigFamily {h k : ℕ} (hs : partialSumS k ≤ 2 ^ h) :
    symmConfig h k ∈ symmConfigFamily h := ⟨k, hs, rfl⟩

private lemma getD_map_mul_zero (c : ℕ) (L : List ℕ) (i : ℕ) :
    (L.map (c * ·)).getD i 0 = c * L.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases lt_or_ge i L.length with hi | hi
  · simp [List.getElem?_eq_getElem hi]
  · simp [List.getElem?_eq_none hi]
private lemma getD_symmConfigList_zero (h k : ℕ) :
    (symmConfigList h k).getD 0 0 = 2 ^ h - partialSumS k := by
  rw [symmConfigList_eq_cons, List.getD_cons_zero]
private lemma getD_symmConfigList_succ (h k i : ℕ) :
    (symmConfigList h k).getD (i + 1) 0 = 2 * (mDigits k).getD i 0 := by
  rw [symmConfigList_eq_cons, List.getD_cons_succ, getD_map_mul_zero, getD_padRight]

@[simp] theorem symmConfig_root (h k : ℕ) : symmConfig h k .root = 2 ^ h - partialSumS k :=
  getD_symmConfigList_zero h k
@[simp] theorem symmConfig_left (h k : ℕ) (u : PerfectBinaryTreeVertex h) :
    symmConfig (h + 1) k (.left u) = 2 * (mDigits k).getD u.depth 0 := by
  rw [symmConfig, ofLevelList_apply, PerfectBinaryTreeVertex.depth_left, getD_symmConfigList_succ]
@[simp] theorem symmConfig_right (h k : ℕ) (u : PerfectBinaryTreeVertex h) :
    symmConfig (h + 1) k (.right u) = 2 * (mDigits k).getD u.depth 0 := by
  rw [symmConfig, ofLevelList_apply, PerfectBinaryTreeVertex.depth_right, getD_symmConfigList_succ]
theorem symmConfig_of_ne_root {h k : ℕ} {v : PerfectBinaryTreeVertex h} (hv : v ≠ .root) :
    symmConfig h k v = 2 * (mDigits k).getD (v.depth - 1) 0 := by
  have hpos : 0 < v.depth := PerfectBinaryTreeVertex.depth_pos_of_ne_root hv
  have hdep : v.depth = (v.depth - 1) + 1 := by omega
  conv_lhs => rw [symmConfig, ofLevelList_apply, hdep, getD_symmConfigList_succ]

theorem isSymmetric_symmConfig (h k : ℕ) : IsSymmetric (symmConfig h k) :=
  isSymmetric_ofLevelList h (symmConfigList h k)
theorem isEven_symmConfig (h k : ℕ) : IsEven (symmConfig h k) := by
  intro v hv; rw [symmConfig_of_ne_root hv]; exact ⟨(mDigits k).getD (v.depth - 1) 0, by ring⟩
theorem length_symmConfigList {h k : ℕ} (hs : partialSumS k ≤ 2 ^ h) :
    (symmConfigList h k).length = h + 1 := by
  have hlen := (length_mDigits_le_of_partialSumS_le_two_pow hs).trans (Nat.sub_le h 2)
  rw [symmConfigList_eq_cons, List.length_cons, List.length_map, length_padRight_of_le hlen]

private lemma sum_range_getD_eq {L : List ℕ} {n : ℕ} (hL : L.length ≤ n)
    (g : ℕ → ℕ → ℕ) (hg : ∀ i, g 0 i = 0) :
    ∑ i ∈ Finset.range n, g (L.getD i 0) i = ∑ i ∈ Finset.range L.length, g (L.getD i 0) i := by
  symm; refine Finset.sum_subset (Finset.range_mono hL) fun i _ hni ↦ ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp at hni; omega), Option.getD_none,
    hg]

/-- Whenever `partialSumS k ≤ 2 ^ h`, the total number of pebbles in `symmConfig h k` equals
`2 ^ h - k`. -/
theorem pebblingSize_symmConfig {h k : ℕ} (hs : partialSumS k ≤ 2 ^ h) :
    pebblingSize (symmConfig h k) = 2 ^ h - k := by
  have hlen := (length_mDigits_le_of_partialSumS_le_two_pow hs).trans (Nat.sub_le h 2)
  rw [symmConfig, ofLevelList, pebblingSize_ofLevelWeights, Finset.sum_range_succ', pow_zero,
    one_mul, getD_symmConfigList_zero]
  have hsum : ∑ i ∈ Finset.range h, 2 ^ (i + 1) * (symmConfigList h k).getD (i + 1) 0 =
      2 * (k + listSum (mDigits k)) := by
    calc ∑ i ∈ Finset.range h, 2 ^ (i + 1) * (symmConfigList h k).getD (i + 1) 0
        = 2 * ∑ i ∈ Finset.range h, (mDigits k).getD i 0 * 2 ^ (i + 1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [getD_symmConfigList_succ]; ring
      _ = 2 * (k + listSum (mDigits k)) := by
          rw [sum_range_getD_eq hlen (fun d i ↦ d * 2 ^ (i + 1)) (by simp),
            sum_getD_mul_two_pow_succ, evalM_mDigits]
  have := partialSumS_eq_three_mul_add_two_mul_listSum k
  rw [hsum]; omega

/-- If `partialSumS k ≤ 2 ^ (h + 1)`, then `partialSumS (natReduce k) ≤ 2 ^ h`. -/
theorem partialSumS_natReduce_le_two_pow {h k : ℕ} (hs : partialSumS k ≤ 2 ^ (h + 1)) :
    partialSumS (natReduce k) ≤ 2 ^ h := by
  have := two_mul_partialSumS_natReduce_le k; rw [pow_succ'] at hs; omega
theorem symmConfig_natReduce_mem_symmConfigFamily {h k : ℕ} (hs : partialSumS k ≤ 2 ^ (h + 1)) :
    symmConfig h (natReduce k) ∈ symmConfigFamily h :=
  symmConfig_mem_symmConfigFamily (partialSumS_natReduce_le_two_pow hs)

private lemma configCapacity_configShift_symmConfig {h k : ℕ}
    (hs : partialSumS k ≤ 2 ^ (h + 1)) :
    configCapacity (configShift (symmConfig (h + 1) k)) = 2 * listSum (mDigits k) := by
  have hlen := (length_mDigits_le_of_partialSumS_le_two_pow hs).trans (Nat.sub_le (h + 1) 2)
  have hsh : configShift (symmConfig (h + 1) k) =
      ofLevelWeights h (fun i ↦ 2 * (mDigits k).getD i 0) := by ext; simp
  have hev : IsEven (ofLevelWeights h (fun i ↦ 2 * (mDigits k).getD i 0)) :=
    hsh ▸ isEven_configShift (isEven_symmConfig (h + 1) k)
  rw [hsh, configCapacity_ofLevelWeights hev,
    sum_range_getD_eq hlen (fun d _ ↦ 2 * d) (by simp), ← Finset.mul_sum, ← listSum_eq_sum_range]

/-- Whenever `partialSumS k ≤ 2 ^ (h + 1)`, reducing `symmConfig (h + 1) k` yields
`symmConfig h (natReduce k)`. -/
theorem configReduce_symmConfig {h k : ℕ} (hs : partialSumS k ≤ 2 ^ (h + 1)) :
    configReduce (symmConfig (h + 1) k) = symmConfig h (natReduce k) := by
  ext u; by_cases hu : u = .root
  · subst hu
    rw [configReduce_root, symmConfig_left, PerfectBinaryTreeVertex.depth_root, symmConfig_root,
      symmConfig_root, configCapacity_configShift_symmConfig hs]
    have hproj : (mDigits k).getD 0 0 = listProj 1 (mDigits k) := by simp [listProj_def]
    have := partialSumS_eq_listSum_add_two_mul_natReduce k
    rw [pow_succ'] at hs ⊢; rw [hproj]; omega
  · rw [configReduce_of_ne_root _ hu, symmConfig_left, symmConfig_of_ne_root hu, mDigits_natReduce]
    obtain ⟨d, hd⟩ :=
      Nat.exists_eq_succ_of_ne_zero (mt PerfectBinaryTreeVertex.depth_eq_zero_iff.mp hu)
    rw [hd]; cases mDigits k <;> simp

/-- Every configuration `symmConfig h k` with `partialSumS k ≤ 2 ^ h` pebbles
`perfectBinaryTree h`. -/
theorem isPebblingSolvable_symmConfig {h k : ℕ} (hs : partialSumS k ≤ 2 ^ h) :
    (perfectBinaryTree h).IsPebblingSolvable (symmConfig h k) := by
  induction h generalizing k with
  | zero =>
    obtain rfl : k = 0 := by
      by_contra hne
      have : 5 ≤ partialSumS k := by simpa using partialSumS_mono (by omega : 1 ≤ k)
      omega
    intro w; cases w; exact canReachTarget_of_le (by simp)
  | succ h ih =>
    rw [isPebblingSolvable_perfectBinaryTree_succ_iff_configReduce
      (isSymmetric_symmConfig (h + 1) k) (isEven_symmConfig (h + 1) k), symmConfig_root,
      configCapacity_configShift_symmConfig hs, configReduce_symmConfig hs]
    refine ⟨?_, ih (partialSumS_natReduce_le_two_pow hs)⟩
    have hk0 : listSum (mDigits k) = 0 → k = 0 := fun h0 ↦ by
      rw [← evalM_mDigits k, evalM_eq_zero_iff]
      intro d hd; have := List.le_sum_of_mem hd; rw [← listSum_def] at this; omega
    by_cases h0 : listSum (mDigits k) = 0 <;> [simp [hk0 h0, Nat.one_le_two_pow]; omega]
theorem isPebblingSolvable_of_mem_symmConfigFamily {h : ℕ}
    {f : PerfectBinaryTreeVertex h → ℕ} (hf : f ∈ symmConfigFamily h) :
    (perfectBinaryTree h).IsPebblingSolvable f := by
  obtain ⟨k, hs, rfl⟩ := hf; exact isPebblingSolvable_symmConfig hs

/-- Upper bound on the optimal pebbling number of a complete binary tree: for every nonnegative
integer `h`, `(perfectBinaryTree h).optimalPebblingNumber ≤ 2 ^ h - kMax h`. -/
theorem optimalPebblingNumber_perfectBinaryTree_le (h : ℕ) :
    (perfectBinaryTree h).optimalPebblingNumber ≤ 2 ^ h - kMax h :=
  (optimalPebblingNumber_le_of_isPebblingSolvable
    (isPebblingSolvable_symmConfig (partialSumS_kMax_le h))).trans_eq
    (pebblingSize_symmConfig (partialSumS_kMax_le h))

/-- Concrete verification: `f_{5,8} = [4,2,0,2,0,0]`, `f_{4,3} = [5,0,2,0,0]`, and
`configReduce (symmConfig 5 8) = symmConfig 4 3`. -/
theorem symmConfig_five_eight_reduction :
    symmConfigList 5 8 = [4, 2, 0, 2, 0, 0] ∧ symmConfigList 4 3 = [5, 0, 2, 0, 0] ∧
      configReduce (symmConfig 5 8) = symmConfig 4 3 := by
  have hm : mersenne 1 = 1 ∧ mersenne 2 = 3 ∧ mersenne 3 = 7 := by
    simp [mersenne_succ, mersenne_zero]
  have hd1 : mDigits 1 = [1] := by rw [← hm.1, mDigits_of_eq_mersenne le_rfl]; rfl
  have hd3 : mDigits 3 = [0, 1] := by rw [← hm.2.1, mDigits_of_eq_mersenne (by omega)]; rfl
  have hd8 : mDigits 8 = [1, 0, 1] := by
    rw [mDigits_of_lt_two_mul (ℓ := 3) (by omega) (by omega) (by omega)]
    simp [hm.2.2, hd1, padRight_def]
  have hr8 : natReduce 8 = 3 := by rw [natReduce_def, hd8, listShift_cons, ← evalM_mDigits 3, hd3]
  have hs3 : partialSumS 3 = 11 := by rw [partialSumS_eq_three_mul_add_two_mul_listSum, hd3]; simp
  refine ⟨by rw [symmConfigList_eq_cons, partialSumS_eight, hd8, padRight_def]; simp,
    by rw [symmConfigList_eq_cons, hs3, hd3, padRight_def]; simp,
    by rw [configReduce_symmConfig (by rw [partialSumS_eight]; norm_num), hr8]⟩

end Papers.arxiv_2109_07328
