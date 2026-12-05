module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Paul Ryan, Sebastian Ament, Carla P.
   Gomes, Anil Damle, "The Fast Kernel Transform", arXiv:2106.04487 (v1),
   https://arxiv.org/abs/2106.04487. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04487.MultipoleExpansion
public import Mathlib.Data.Matrix.Mul

/-!
# Spatial Tree Decomposition and Exact Block Matrix-Vector Splitting

Formalizes the N-body kernel matrix-vector product Eq. (1) (`\label{eq:nbody}`), the far-field
acceptance criterion Eq. (2) (`\label{eq:accparam}`) and its bridge to the analytic convergence
ball, the spatial binary partitioning tree `SpatialTree`, constructive hyperrectangle midpoint
bisection (`bisectUpperLeft`, `bisectLowerRight`, `twoLeafSplit_validBoxes`,
`midpointBisectTree_valid`), the descendant-disjointness and completeness partition invariants
(`ValidPartition`), exact pair-coverage uniqueness (`nearHitCount_add_farHitCount_eq_one`), and
the exact block matrix-vector decomposition (Section 3.2) of Ryan, Ament, Gomes, and Damle,
*The Fast Kernel Transform* (`arXiv:2106.04487v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2106.04487».kernelMatrix`, `Papers.«arxiv-2106.04487».exactKernelMVM`:
  isotropic kernel matrix and exact matrix-vector product Eq. (1).
* `Papers.«arxiv-2106.04487».farCriterion`, `Papers.«arxiv-2106.04487».farCriterion_iff_sup'`,
  `Papers.«arxiv-2106.04487».farCriterion_eps_bound_lt`: far-field criterion Eq. (2) and its
  bridge to the analytic convergence ball `(r'/r)(r'/r + 2) < R`.
* `Papers.«arxiv-2106.04487».SpatialTree`, `Papers.«arxiv-2106.04487».SpatialTree.ValidBoxes`,
  `Papers.«arxiv-2106.04487».SpatialTree.ValidPartition`,
  `Papers.«arxiv-2106.04487».SpatialTree.twoLeafSplit_validBoxes`,
  `Papers.«arxiv-2106.04487».SpatialTree.midpointBisectTree_valid`: spatial binary tree,
  constructive hyperrectangle bisection, and partition invariants.
* `Papers.«arxiv-2106.04487».exactKernelMVM_eq_nearMVM_add_farMVM`: exact block MVM
  decomposition into leaf near-field and node far-field interactions.
-/

public section

open Finset
open scoped Matrix

namespace Papers.arxiv_2106_04487

section KernelMatrixVectorProduct

/-- Isotropic kernel matrix `K_{ij} = K(‖r_i - r_j‖)` (Section 3, Eq. (1) `\label{eq:nbody}`). -/
noncomputable def kernelMatrix (K : ℝ → ℝ) {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ K ‖pts i - pts j‖

@[simp]
theorem kernelMatrix_apply (K : ℝ → ℝ) {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    kernelMatrix K pts i j = K ‖pts i - pts j‖ := by
  simp [kernelMatrix]

/-- Symmetry of the isotropic kernel matrix `K_{ij} = K_{ji}`. -/
theorem kernelMatrix_symm (K : ℝ → ℝ) {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    kernelMatrix K pts i j = kernelMatrix K pts j i := by
  simp [norm_sub_rev]

/-- Transpose invariance `(kernelMatrix K pts)ᵀ = kernelMatrix K pts`. -/
theorem kernelMatrix_transpose (K : ℝ → ℝ) {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) :
    (kernelMatrix K pts)ᵀ = kernelMatrix K pts := by
  ext i j
  exact kernelMatrix_symm K pts j i

/-- Exact kernel matrix-vector product `z = K y` (Eq. (1) `\label{eq:nbody}`). -/
noncomputable def exactKernelMVM (K : ℝ → ℝ) {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) : Fin N → ℝ :=
  (kernelMatrix K pts).mulVec y

@[simp]
theorem exactKernelMVM_apply (K : ℝ → ℝ) {d N : ℕ}
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (i : Fin N) :
    exactKernelMVM K pts y i = ∑ j : Fin N, K ‖pts i - pts j‖ * y j := by
  simp [exactKernelMVM, Matrix.mulVec, dotProduct]

end KernelMatrixVectorProduct

section SpatialTreeAndPartition

/-- Center `(1 / 2) • (lower + upper)` of an axis-aligned hyperrectangle `[lower, upper]` in
`ℝ^d`. -/
noncomputable def boxCenter {d : ℕ} (lower upper : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ (lower k + upper k) / 2

@[simp]
theorem boxCenter_apply {d : ℕ} (lower upper : Fin d → ℝ) (k : Fin d) :
    boxCenter lower upper k = (lower k + upper k) / 2 := by rfl

/-- Membership of a point `x ∈ ℝ^d` in the closed axis-aligned hyperrectangle `[lower, upper]`. -/
def inBox {d : ℕ} (lower upper : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ k : Fin d, lower k ≤ x k ∧ x k ≤ upper k

/-- Unfolding equation for `inBox`. -/
theorem inBox_iff {d : ℕ} (lower upper : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    inBox lower upper x ↔ ∀ k : Fin d, lower k ≤ x k ∧ x k ≤ upper k := by rfl

/-- Upper corner of the left sub-hyperrectangle obtained by bisecting `[lo, hi]` along axis `c` at
the midpoint `(lo c + hi c) / 2`. -/
noncomputable def bisectUpperLeft {d : ℕ} (lo hi : Fin d → ℝ) (c : Fin d) : Fin d → ℝ :=
  fun k ↦ if k = c then (lo c + hi c) / 2 else hi k

@[simp]
theorem bisectUpperLeft_apply {d : ℕ} (lo hi : Fin d → ℝ) (c k : Fin d) :
    bisectUpperLeft lo hi c k = if k = c then (lo c + hi c) / 2 else hi k := by rfl

/-- Lower corner of the right sub-hyperrectangle obtained by bisecting `[lo, hi]` along axis `c` at
the midpoint `(lo c + hi c) / 2`. -/
noncomputable def bisectLowerRight {d : ℕ} (lo hi : Fin d → ℝ) (c : Fin d) : Fin d → ℝ :=
  fun k ↦ if k = c then (lo c + hi c) / 2 else lo k

@[simp]
theorem bisectLowerRight_apply {d : ℕ} (lo hi : Fin d → ℝ) (c k : Fin d) :
    bisectLowerRight lo hi c k = if k = c then (lo c + hi c) / 2 else lo k := by rfl

/-- Far-field acceptance criterion (Eq. (2) `\label{eq:accparam}`): every point `r'` in `nodePts`
satisfies `‖r' - center‖ < θ * ‖x - center‖`. -/
def farCriterion {d : ℕ} (nodePts : Finset (EuclideanSpace ℝ (Fin d)))
    (center : EuclideanSpace ℝ (Fin d)) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ r' ∈ nodePts, ‖r' - center‖ < θ * ‖x - center‖

/-- Unfolding equation for `farCriterion`. -/
theorem farCriterion_def {d : ℕ} (nodePts : Finset (EuclideanSpace ℝ (Fin d)))
    (center : EuclideanSpace ℝ (Fin d)) (θ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    farCriterion nodePts center θ x ↔ ∀ r' ∈ nodePts, ‖r' - center‖ < θ * ‖x - center‖ := by rfl

/-- If `nodePts` is nonempty, `0 < θ`, and `farCriterion nodePts center θ x` holds, then
`x ≠ center`. -/
theorem farCriterion_ne_center {d : ℕ} {nodePts : Finset (EuclideanSpace ℝ (Fin d))}
    {center x : EuclideanSpace ℝ (Fin d)} {θ : ℝ}
    (hne : nodePts.Nonempty) (hθ : 0 < θ) (hfar : farCriterion nodePts center θ x) :
    x ≠ center := by
  obtain ⟨r', hr'⟩ := hne
  have hlt := hfar r' hr'
  have hpos : 0 < θ * ‖x - center‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  have hnorm : 0 < ‖x - center‖ := pos_of_mul_pos_right hpos hθ.le
  exact sub_ne_zero.mp (norm_pos_iff.mp hnorm)

/-- Ratio form of the far-field criterion Eq. (2) when `x ≠ center`. -/
theorem farCriterion_iff_div {d : ℕ} {nodePts : Finset (EuclideanSpace ℝ (Fin d))}
    {center x : EuclideanSpace ℝ (Fin d)} {θ : ℝ} (hx : x ≠ center) :
    farCriterion nodePts center θ x ↔ ∀ r' ∈ nodePts, ‖r' - center‖ / ‖x - center‖ < θ := by
  have hpos : 0 < ‖x - center‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  simp only [farCriterion_def, div_lt_iff₀ hpos]

/-- Exact maximum form `\max_{r' ∈ node} ‖r' - r_c‖ / ‖r - r_c‖ < θ` of Eq. (2)
(`\label{eq:accparam}`) for a nonempty node with `x ≠ center`. -/
theorem farCriterion_iff_sup' {d : ℕ} {nodePts : Finset (EuclideanSpace ℝ (Fin d))}
    {center x : EuclideanSpace ℝ (Fin d)} {θ : ℝ}
    (hne : nodePts.Nonempty) (hx : x ≠ center) :
    farCriterion nodePts center θ x ↔
      nodePts.sup' hne (fun r' ↦ ‖r' - center‖ / ‖x - center‖) < θ := by
  rw [farCriterion_iff_div hx, Finset.sup'_lt_iff]

/-- Radius-ratio bound connecting Eq. (2) directly to the analytic convergence ball condition
`(‖u‖ / ‖v‖) * (‖u‖ / ‖v‖ + 2) < R` of `multipoleExpansion_of_analytic_ball`. -/
theorem farCriterion_eps_bound_lt {d : ℕ} {nodePts : Finset (EuclideanSpace ℝ (Fin d))}
    {center x r' : EuclideanSpace ℝ (Fin d)} {θ : ℝ}
    (hx : x ≠ center) (hfar : farCriterion nodePts center θ x) (hr' : r' ∈ nodePts) :
    (‖r' - center‖ / ‖x - center‖) * (‖r' - center‖ / ‖x - center‖ + 2) < θ * (θ + 2) := by
  have hq_nonneg : 0 ≤ ‖r' - center‖ / ‖x - center‖ :=
    div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hq_lt : ‖r' - center‖ / ‖x - center‖ < θ := (farCriterion_iff_div hx).mp hfar r' hr'
  nlinarith

/-- `ENNReal` analytic-ball membership implied by Eq. (2) whenever `ENNReal.ofReal (θ * (θ + 2))
≤ R`. -/
theorem farCriterion_ofReal_lt_of_le {d : ℕ} {nodePts : Finset (EuclideanSpace ℝ (Fin d))}
    {center x r' : EuclideanSpace ℝ (Fin d)} {θ : ℝ} {R : ENNReal}
    (hx : x ≠ center) (hfar : farCriterion nodePts center θ x) (hr' : r' ∈ nodePts)
    (hR : ENNReal.ofReal (θ * (θ + 2)) ≤ R) :
    ENNReal.ofReal ((‖r' - center‖ / ‖x - center‖) * (‖r' - center‖ / ‖x - center‖ + 2)) < R := by
  have hq_nonneg : 0 ≤ ‖r' - center‖ / ‖x - center‖ :=
    div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hq_lt : ‖r' - center‖ / ‖x - center‖ < θ := (farCriterion_iff_div hx).mp hfar r' hr'
  have hθ_pos : 0 < θ * (θ + 2) := by nlinarith
  have hlt := (ENNReal.ofReal_lt_ofReal_iff hθ_pos).mpr (farCriterion_eps_bound_lt hx hfar hr')
  exact lt_of_lt_of_le hlt hR

/-- Record for an individual tree node `b` with source indices `B_b`, bounding center `c_b`, and
far-field interaction list `F_b` (Section 3.2). -/
structure TreeNode (d N : ℕ) where
  /-- Point indices belonging to node `b`. -/
  indices : Finset (Fin N)
  /-- Geometric center `r_c` of node `b`. -/
  center : EuclideanSpace ℝ (Fin d)
  /-- Far-field interaction list `F_b`. -/
  far : Finset (Fin N)

/-- Record for an individual tree leaf `l` with source indices `B_l` and near-field list `N_l`
(Section 3.2). -/
structure TreeLeaf (N : ℕ) where
  /-- Point indices belonging to leaf `l`. -/
  indices : Finset (Fin N)
  /-- Near-field interaction list `N_l`. -/
  near : Finset (Fin N)

/-- Binary spatial partitioning tree (Section 3.1–3.2) carrying at each node its point indices,
axis-aligned bounding hyperrectangle `[lower, upper]`, far-field list `F_b`, and (at leaves)
near-field list `N_l`. -/
inductive SpatialTree (d N : ℕ) where
  | leaf (indices : Finset (Fin N)) (lower upper : Fin d → ℝ)
      (far near : Finset (Fin N)) : SpatialTree d N
  | branch (indices : Finset (Fin N)) (lower upper : Fin d → ℝ)
      (far : Finset (Fin N)) (left right : SpatialTree d N) : SpatialTree d N

namespace SpatialTree

/-- Source point indices contained in the root node of `t`. -/
def indices {d N : ℕ} : SpatialTree d N → Finset (Fin N)
  | leaf idx _ _ _ _ => idx
  | branch idx _ _ _ _ _ => idx

@[simp]
theorem indices_leaf {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f nr : Finset (Fin N)) : (leaf idx lo hi f nr).indices = idx := by rfl

@[simp]
theorem indices_branch {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f : Finset (Fin N)) (l r : SpatialTree d N) :
    (branch idx lo hi f l r).indices = idx := by rfl

/-- Lower corner of the root bounding hyperrectangle of `t`. -/
def lower {d N : ℕ} : SpatialTree d N → (Fin d → ℝ)
  | leaf _ lo _ _ _ => lo
  | branch _ lo _ _ _ _ => lo

@[simp]
theorem lower_leaf {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f nr : Finset (Fin N)) : (leaf idx lo hi f nr).lower = lo := by rfl

@[simp]
theorem lower_branch {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f : Finset (Fin N)) (l r : SpatialTree d N) :
    (branch idx lo hi f l r).lower = lo := by rfl

/-- Upper corner of the root bounding hyperrectangle of `t`. -/
def upper {d N : ℕ} : SpatialTree d N → (Fin d → ℝ)
  | leaf _ _ hi _ _ => hi
  | branch _ _ hi _ _ _ => hi

@[simp]
theorem upper_leaf {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f nr : Finset (Fin N)) : (leaf idx lo hi f nr).upper = hi := by rfl

@[simp]
theorem upper_branch {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f : Finset (Fin N)) (l r : SpatialTree d N) :
    (branch idx lo hi f l r).upper = hi := by rfl

/-- Geometric center of the root bounding hyperrectangle of `t`. -/
noncomputable def center {d N : ℕ} (t : SpatialTree d N) : EuclideanSpace ℝ (Fin d) :=
  boxCenter t.lower t.upper

/-- Unfolding equation for `SpatialTree.center`. -/
theorem center_def {d N : ℕ} (t : SpatialTree d N) :
    t.center = boxCenter t.lower t.upper := by rfl

/-- Far-field index set `F_b` of the root node of `t`. -/
def far {d N : ℕ} : SpatialTree d N → Finset (Fin N)
  | leaf _ _ _ f _ => f
  | branch _ _ _ f _ _ => f

@[simp]
theorem far_leaf {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f nr : Finset (Fin N)) : (leaf idx lo hi f nr).far = f := by rfl

@[simp]
theorem far_branch {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f : Finset (Fin N)) (l r : SpatialTree d N) :
    (branch idx lo hi f l r).far = f := by rfl

/-- Height (maximum number of nodes along any root-to-leaf path) of `t`. -/
def height {d N : ℕ} : SpatialTree d N → ℕ
  | leaf _ _ _ _ _ => 1
  | branch _ _ _ _ l r => 1 + max l.height r.height

@[simp]
theorem height_leaf {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f nr : Finset (Fin N)) : (leaf idx lo hi f nr).height = 1 := by rfl

@[simp]
theorem height_branch {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f : Finset (Fin N)) (l r : SpatialTree d N) :
    (branch idx lo hi f l r).height = 1 + max l.height r.height := by rfl

/-- Preorder list of all nodes (internal and leaf) in `t`. -/
noncomputable def nodes {d N : ℕ} : SpatialTree d N → List (TreeNode d N)
  | leaf idx lo hi f _ => [⟨idx, boxCenter lo hi, f⟩]
  | branch idx lo hi f l r => ⟨idx, boxCenter lo hi, f⟩ :: (l.nodes ++ r.nodes)

@[simp]
theorem nodes_leaf {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f nr : Finset (Fin N)) :
    (leaf idx lo hi f nr).nodes = [⟨idx, boxCenter lo hi, f⟩] := by rfl

@[simp]
theorem nodes_branch {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f : Finset (Fin N)) (l r : SpatialTree d N) :
    (branch idx lo hi f l r).nodes = ⟨idx, boxCenter lo hi, f⟩ :: (l.nodes ++ r.nodes) := by rfl

/-- Preorder list of all leaf nodes in `t`. -/
def leaves {d N : ℕ} : SpatialTree d N → List (TreeLeaf N)
  | leaf idx _ _ _ nr => [⟨idx, nr⟩]
  | branch _ _ _ _ l r => l.leaves ++ r.leaves

@[simp]
theorem leaves_leaf {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f nr : Finset (Fin N)) : (leaf idx lo hi f nr).leaves = [⟨idx, nr⟩] := by rfl

@[simp]
theorem leaves_branch {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f : Finset (Fin N)) (l r : SpatialTree d N) :
    (branch idx lo hi f l r).leaves = l.leaves ++ r.leaves := by rfl

/-- Bounding-box consistency: every point in a node lies inside its axis-aligned hyperrectangle
and child boxes are contained in their parent box. -/
def ValidBoxes {d N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d)) : SpatialTree d N → Prop
  | leaf idx lo hi _ _ =>
      (∀ k, lo k ≤ hi k) ∧ (∀ j ∈ idx, inBox lo hi (pts j))
  | branch idx lo hi _ l r =>
      (∀ k, lo k ≤ hi k) ∧ (∀ j ∈ idx, inBox lo hi (pts j)) ∧
      (∀ k, lo k ≤ l.lower k ∧ l.upper k ≤ hi k) ∧
      (∀ k, lo k ≤ r.lower k ∧ r.upper k ≤ hi k) ∧
      ValidBoxes pts l ∧ ValidBoxes pts r

@[simp]
theorem validBoxes_leaf_iff {d N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (idx : Finset (Fin N)) (lo hi : Fin d → ℝ) (f nr : Finset (Fin N)) :
    ValidBoxes pts (leaf idx lo hi f nr) ↔
      (∀ k, lo k ≤ hi k) ∧ (∀ j ∈ idx, inBox lo hi (pts j)) := by rfl

@[simp]
theorem validBoxes_branch_iff {d N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (idx : Finset (Fin N)) (lo hi : Fin d → ℝ) (f : Finset (Fin N))
    (l r : SpatialTree d N) :
    ValidBoxes pts (branch idx lo hi f l r) ↔
      (∀ k, lo k ≤ hi k) ∧ (∀ j ∈ idx, inBox lo hi (pts j)) ∧
      (∀ k, lo k ≤ l.lower k ∧ l.upper k ≤ hi k) ∧
      (∀ k, lo k ≤ r.lower k ∧ r.upper k ≤ hi k) ∧
      ValidBoxes pts l ∧ ValidBoxes pts r := by rfl

/-- Recursive descendant-disjointness and completeness invariant (Section 3.1–3.2, lines 208 & 215)
with accumulated strict-ancestor far set `ancFar`:
* Every node's `far` set is disjoint from all strict ancestors' far sets (`F_i ∩ F_j = ∅`).
* Every leaf's `near` set is disjoint from `far ∪ ancFar` (`N_l ∩ F_j = ∅` on the root-to-leaf
  path), and `near ∪ far ∪ ancFar = Finset.univ`.
* Every internal node's children disjointly partition its source indices. -/
def ValidPartitionAux {d N : ℕ} : SpatialTree d N → Finset (Fin N) → Prop
  | leaf _ _ _ f nr, ancFar =>
      Disjoint f ancFar ∧ Disjoint nr (f ∪ ancFar) ∧ nr ∪ f ∪ ancFar = Finset.univ
  | branch idx _ _ f l r, ancFar =>
      Disjoint f ancFar ∧ Disjoint l.indices r.indices ∧ l.indices ∪ r.indices = idx ∧
      ValidPartitionAux l (f ∪ ancFar) ∧ ValidPartitionAux r (f ∪ ancFar)

@[simp]
theorem validPartitionAux_leaf_iff {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f nr ancFar : Finset (Fin N)) :
    ValidPartitionAux (leaf idx lo hi f nr) ancFar ↔
      Disjoint f ancFar ∧ Disjoint nr (f ∪ ancFar) ∧ nr ∪ f ∪ ancFar = Finset.univ := by rfl

@[simp]
theorem validPartitionAux_branch_iff {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f : Finset (Fin N)) (l r : SpatialTree d N) (ancFar : Finset (Fin N)) :
    ValidPartitionAux (branch idx lo hi f l r) ancFar ↔
      Disjoint f ancFar ∧ Disjoint l.indices r.indices ∧ l.indices ∪ r.indices = idx ∧
      ValidPartitionAux l (f ∪ ancFar) ∧ ValidPartitionAux r (f ∪ ancFar) := by rfl

/-- Full FKT tree partition invariant at the root (`ancFar = ∅` and root covers `Finset.univ`). -/
def ValidPartition {d N : ℕ} (t : SpatialTree d N) : Prop :=
  t.indices = Finset.univ ∧ ValidPartitionAux t ∅

/-- Unfolding equation for `ValidPartition`. -/
theorem validPartition_def {d N : ℕ} (t : SpatialTree d N) :
    t.ValidPartition ↔ t.indices = Finset.univ ∧ ValidPartitionAux t ∅ := by rfl

/-- Root index coverage extracted from `t.ValidPartition`. -/
theorem ValidPartition.indices_eq {d N : ℕ} {t : SpatialTree d N} (ht : t.ValidPartition) :
    t.indices = Finset.univ :=
  ((validPartition_def t).mp ht).1

/-- Root `ValidPartitionAux t ∅` extracted from `t.ValidPartition`. -/
theorem ValidPartition.aux {d N : ℕ} {t : SpatialTree d N} (ht : t.ValidPartition) :
    ValidPartitionAux t ∅ :=
  ((validPartition_def t).mp ht).2

/-- Number of leaves `l` covering the interaction pair `(i, j)` via `i ∈ N_l ∧ j ∈ B_l`. -/
def nearHitCount {d N : ℕ} : SpatialTree d N → Fin N → Fin N → ℕ
  | leaf idx _ _ _ nr, i, j => if i ∈ nr ∧ j ∈ idx then 1 else 0
  | branch _ _ _ _ l r, i, j => nearHitCount l i j + nearHitCount r i j

/-- Number of nodes `b` covering the interaction pair `(i, j)` via `i ∈ F_b ∧ j ∈ B_b`. -/
def farHitCount {d N : ℕ} : SpatialTree d N → Fin N → Fin N → ℕ
  | leaf idx _ _ f _, i, j => if i ∈ f ∧ j ∈ idx then 1 else 0
  | branch idx _ _ f l r, i, j =>
      (if i ∈ f ∧ j ∈ idx then 1 else 0) + farHitCount l i j + farHitCount r i j

private lemma nearHitCount_add_farHitCount_aux {d N : ℕ} (t : SpatialTree d N)
    (ancFar : Finset (Fin N)) (h : ValidPartitionAux t ancFar) (i j : Fin N) :
    nearHitCount t i j + farHitCount t i j =
      if i ∉ ancFar ∧ j ∈ t.indices then 1 else 0 := by
  induction t generalizing ancFar with
  | leaf idx lo hi f nr =>
    rcases h with ⟨hf_disj, hnr_disj, huniv⟩
    simp only [nearHitCount, farHitCount, indices]
    by_cases hj : j ∈ idx
    · by_cases ha : i ∈ ancFar
      · have hnf : i ∉ f := Finset.disjoint_right.mp hf_disj ha
        have hnnr : i ∉ nr := Finset.disjoint_right.mp hnr_disj (Finset.mem_union_right _ ha)
        simp [hj, ha, hnf, hnnr]
      · have hmem : i ∈ nr ∪ f ∪ ancFar := by rw [huniv]; exact Finset.mem_univ i
        simp only [Finset.mem_union, ha, or_false] at hmem
        rcases hmem with hnr | hf
        · have hnf : i ∉ f := fun hfi ↦
            Finset.disjoint_left.mp hnr_disj hnr (Finset.mem_union_left _ hfi)
          simp [hj, ha, hnr, hnf]
        · have hnnr : i ∉ nr := fun hnri ↦
            Finset.disjoint_left.mp hnr_disj hnri (Finset.mem_union_left _ hf)
          simp [hj, ha, hf, hnnr]
    · simp [hj]
  | branch idx lo hi f l r ihl ihr =>
    rcases h with ⟨hf_disj, hlr_disj, hlr_union, hl, hr⟩
    simp only [nearHitCount, farHitCount, indices]
    have hsum :
        (nearHitCount l i j + nearHitCount r i j) +
          ((if i ∈ f ∧ j ∈ idx then 1 else 0) + farHitCount l i j + farHitCount r i j) =
        (if i ∈ f ∧ j ∈ idx then 1 else 0) +
          (nearHitCount l i j + farHitCount l i j) + (nearHitCount r i j + farHitCount r i j) := by
      omega
    rw [hsum, ihl (f ∪ ancFar) hl, ihr (f ∪ ancFar) hr]
    by_cases ha : i ∈ ancFar
    · have hnf : i ∉ f := Finset.disjoint_right.mp hf_disj ha
      simp [ha, hnf]
    · by_cases hf : i ∈ f
      · simp [ha, hf]
      · have hnot : i ∉ f ∪ ancFar := by simp [hf, ha]
        simp only [hf, false_and, ↓reduceIte, hnot, not_false_eq_true, true_and, ha, zero_add]
        rw [← hlr_union]
        by_cases hjl : j ∈ l.indices
        · have hjr : j ∉ r.indices := Finset.disjoint_left.mp hlr_disj hjl
          simp [hjl, hjr, Finset.mem_union]
        · by_cases hjr : j ∈ r.indices <;> simp [hjl, hjr, Finset.mem_union]

/-- **Exact pair-coverage uniqueness**: under `ValidPartition`, every target-source pair
`(i, j)` belongs to either a unique leaf near-field interaction `(i ∈ N_l, j ∈ B_l)` or a unique
node far-field interaction `(i ∈ F_b, j ∈ B_b)`, and never both. -/
theorem nearHitCount_add_farHitCount_eq_one {d N : ℕ} {t : SpatialTree d N}
    (ht : t.ValidPartition) (i j : Fin N) :
    nearHitCount t i j + farHitCount t i j = 1 := by
  have h := nearHitCount_add_farHitCount_aux t ∅ ht.aux i j
  rw [ht.indices_eq] at h
  simpa using h

/-- Constructive two-leaf spatial tree witness demonstrating joint satisfiability of
`ValidPartition`. -/
def twoLeafSplit {d N : ℕ} (L R : Finset (Fin N)) (lo hi loL hiL loR hiR : Fin d → ℝ)
    (farRoot farL farR : Finset (Fin N)) : SpatialTree d N :=
  branch Finset.univ lo hi farRoot
    (leaf L loL hiL farL (Finset.univ \ (farL ∪ farRoot)))
    (leaf R loR hiR farR (Finset.univ \ (farR ∪ farRoot)))

/-- Unfolding equation for `SpatialTree.twoLeafSplit`. -/
theorem twoLeafSplit_def {d N : ℕ} (L R : Finset (Fin N)) (lo hi loL hiL loR hiR : Fin d → ℝ)
    (farRoot farL farR : Finset (Fin N)) :
    twoLeafSplit L R lo hi loL hiL loR hiR farRoot farL farR =
      branch Finset.univ lo hi farRoot
        (leaf L loL hiL farL (Finset.univ \ (farL ∪ farRoot)))
        (leaf R loR hiR farR (Finset.univ \ (farR ∪ farRoot))) := by rfl

/-- Joint satisfiability of `ValidPartition` for any binary split `L ⊔ R = univ` with ancestor-
disjoint far lists. -/
theorem twoLeafSplit_validPartition {d N : ℕ} {L R : Finset (Fin N)}
    {lo hi loL hiL loR hiR : Fin d → ℝ} {farRoot farL farR : Finset (Fin N)}
    (hdisj : Disjoint L R) (hunion : L ∪ R = Finset.univ)
    (hL : Disjoint farL farRoot) (hR : Disjoint farR farRoot) :
    (twoLeafSplit L R lo hi loL hiL loR hiR farRoot farL farR).ValidPartition := by
  refine ⟨rfl, Finset.disjoint_empty_right _, hdisj, hunion, ?_, ?_⟩
  · refine ⟨by simpa using hL, ?_, ?_⟩
    · simp only [Finset.union_empty]
      exact Finset.sdiff_disjoint
    · simp only [Finset.union_empty, Finset.union_assoc, Finset.sdiff_union_of_subset
        (Finset.subset_univ _)]
  · refine ⟨by simpa using hR, ?_, ?_⟩
    · simp only [Finset.union_empty]
      exact Finset.sdiff_disjoint
    · simp only [Finset.union_empty, Finset.union_assoc, Finset.sdiff_union_of_subset
        (Finset.subset_univ _)]

/-- Constructive hyperrectangle bisection along axis `c` at midpoint `(lo c + hi c) / 2`
satisfies `ValidBoxes` whenever `L` lies on `x c ≤ (lo c + hi c) / 2` and `R` lies on
`(lo c + hi c) / 2 ≤ x c`. -/
theorem twoLeafSplit_validBoxes {d N : ℕ} {pts : Fin N → EuclideanSpace ℝ (Fin d)}
    {lo hi : Fin d → ℝ} (c : Fin d) {L R farRoot farL farR : Finset (Fin N)}
    (hbound : ∀ k, lo k ≤ hi k) (hpts : ∀ j : Fin N, inBox lo hi (pts j))
    (hL : ∀ j ∈ L, pts j c ≤ (lo c + hi c) / 2)
    (hR : ∀ j ∈ R, (lo c + hi c) / 2 ≤ pts j c) :
    (twoLeafSplit L R lo hi lo (bisectUpperLeft lo hi c)
      (bisectLowerRight lo hi c) hi farRoot farL farR).ValidBoxes pts := by
  have hmid : lo c ≤ (lo c + hi c) / 2 ∧ (lo c + hi c) / 2 ≤ hi c := by
    have hc := hbound c
    constructor <;> linarith
  simp only [twoLeafSplit, ValidBoxes, lower, upper]
  refine ⟨hbound, fun j _ ↦ hpts j, fun k ↦ ⟨le_rfl, ?_⟩, fun k ↦ ⟨?_, le_rfl⟩, ?_, ?_⟩
  · simp only [bisectUpperLeft_apply]
    split_ifs with hk
    · rw [hk]; exact hmid.2
    · exact le_rfl
  · simp only [bisectLowerRight_apply]
    split_ifs with hk
    · rw [hk]; exact hmid.1
    · exact le_rfl
  · refine ⟨fun k ↦ ?_, fun j hj k ↦ ⟨(hpts j k).1, ?_⟩⟩
    · simp only [bisectUpperLeft_apply]
      split_ifs with hk
      · rw [hk]; exact hmid.1
      · exact hbound k
    · simp only [bisectUpperLeft_apply]
      split_ifs with hk
      · rw [hk]; exact hL j hj
      · exact (hpts j k).2
  · refine ⟨fun k ↦ ?_, fun j hj k ↦ ⟨?_, (hpts j k).2⟩⟩
    · simp only [bisectLowerRight_apply]
      split_ifs with hk
      · rw [hk]; exact hmid.2
      · exact hbound k
    · simp only [bisectLowerRight_apply]
      split_ifs with hk
      · rw [hk]; exact hR j hj
      · exact (hpts j k).1

/-- Left point index set obtained by bisecting `[lo, hi]` along axis `c` at its midpoint
`(lo c + hi c) / 2`. -/
noncomputable def bisectLeftIndices {d N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (lo hi : Fin d → ℝ) (c : Fin d) : Finset (Fin N) :=
  Finset.univ.filter fun j ↦ pts j c ≤ (lo c + hi c) / 2

@[simp]
theorem mem_bisectLeftIndices {d N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (lo hi : Fin d → ℝ) (c : Fin d) (j : Fin N) :
    j ∈ bisectLeftIndices pts lo hi c ↔ pts j c ≤ (lo c + hi c) / 2 := by
  simp [bisectLeftIndices]

/-- Right point index set obtained by bisecting `[lo, hi]` along axis `c` at its midpoint
`(lo c + hi c) / 2`. -/
noncomputable def bisectRightIndices {d N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (lo hi : Fin d → ℝ) (c : Fin d) : Finset (Fin N) :=
  Finset.univ.filter fun j ↦ (lo c + hi c) / 2 < pts j c

@[simp]
theorem mem_bisectRightIndices {d N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (lo hi : Fin d → ℝ) (c : Fin d) (j : Fin N) :
    j ∈ bisectRightIndices pts lo hi c ↔ (lo c + hi c) / 2 < pts j c := by
  simp [bisectRightIndices]

/-- Canonical two-leaf midpoint bisection spatial tree along coordinate `c`. -/
noncomputable def midpointBisectTree {d N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (lo hi : Fin d → ℝ) (c : Fin d) : SpatialTree d N :=
  twoLeafSplit (bisectLeftIndices pts lo hi c) (bisectRightIndices pts lo hi c)
    lo hi lo (bisectUpperLeft lo hi c) (bisectLowerRight lo hi c) hi ∅ ∅ ∅

/-- Unfolding equation for `SpatialTree.midpointBisectTree`. -/
theorem midpointBisectTree_def {d N : ℕ} (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (lo hi : Fin d → ℝ) (c : Fin d) :
    midpointBisectTree pts lo hi c =
      twoLeafSplit (bisectLeftIndices pts lo hi c) (bisectRightIndices pts lo hi c)
        lo hi lo (bisectUpperLeft lo hi c) (bisectLowerRight lo hi c) hi ∅ ∅ ∅ := by rfl

/-- Joint constructive satisfiability of `ValidBoxes` and `ValidPartition` via midpoint
hyperrectangle bisection along coordinate `c`. -/
theorem midpointBisectTree_valid {d N : ℕ} {pts : Fin N → EuclideanSpace ℝ (Fin d)}
    {lo hi : Fin d → ℝ} (c : Fin d)
    (hbound : ∀ k, lo k ≤ hi k) (hpts : ∀ j : Fin N, inBox lo hi (pts j)) :
    (midpointBisectTree pts lo hi c).ValidBoxes pts ∧
      (midpointBisectTree pts lo hi c).ValidPartition := by
  refine ⟨?_, ?_⟩
  · exact twoLeafSplit_validBoxes c hbound hpts
      (fun j hj ↦ (mem_bisectLeftIndices pts lo hi c j).mp hj)
      (fun j hj ↦ le_of_lt ((mem_bisectRightIndices pts lo hi c j).mp hj))
  · refine twoLeafSplit_validPartition ?_ ?_ (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_left _)
    · rw [Finset.disjoint_left]
      intro j hjL hjR
      exact not_lt_of_ge ((mem_bisectLeftIndices _ _ _ _ _).mp hjL)
        ((mem_bisectRightIndices _ _ _ _ _).mp hjR)
    · ext j
      simp only [Finset.mem_union, mem_bisectLeftIndices, mem_bisectRightIndices, Finset.mem_univ,
        iff_true]
      exact le_or_gt _ _

end SpatialTree

/-- Near-field dense block contribution `K_{N_l, l} y_l` at target index `i`. -/
noncomputable def nearBlock (K : ℝ → ℝ) {d N : ℕ} (idx nr : Finset (Fin N))
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (i : Fin N) : ℝ :=
  if i ∈ nr then ∑ j ∈ idx, K ‖pts i - pts j‖ * y j else 0

@[simp]
theorem nearBlock_apply (K : ℝ → ℝ) {d N : ℕ} (idx nr : Finset (Fin N))
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (i : Fin N) :
    nearBlock K idx nr pts y i =
      if i ∈ nr then ∑ j ∈ idx, K ‖pts i - pts j‖ * y j else 0 := by rfl

/-- Far-field block contribution `\overline{K}_{F_b, b} y_b` at target index `i` for a centered
interaction kernel `Kbar c i j`. -/
noncomputable def farBlock {d N : ℕ} (Kbar : EuclideanSpace ℝ (Fin d) → Fin N → Fin N → ℝ)
    (idx : Finset (Fin N)) (c : EuclideanSpace ℝ (Fin d)) (f : Finset (Fin N))
    (y : Fin N → ℝ) (i : Fin N) : ℝ :=
  if i ∈ f then ∑ j ∈ idx, Kbar c i j * y j else 0

@[simp]
theorem farBlock_apply {d N : ℕ} (Kbar : EuclideanSpace ℝ (Fin d) → Fin N → Fin N → ℝ)
    (idx : Finset (Fin N)) (c : EuclideanSpace ℝ (Fin d)) (f : Finset (Fin N))
    (y : Fin N → ℝ) (i : Fin N) :
    farBlock Kbar idx c f y i = if i ∈ f then ∑ j ∈ idx, Kbar c i j * y j else 0 := by rfl

/-- Sum of all leaf near-field contributions `\sum_{l ∈ leaves} K_{N_l, l} y_l`. -/
noncomputable def nearMVM (K : ℝ → ℝ) {d N : ℕ} :
    SpatialTree d N → (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin N → ℝ) → Fin N → ℝ
  | .leaf idx _ _ _ nr, pts, y, i => nearBlock K idx nr pts y i
  | .branch _ _ _ _ l r, pts, y, i => nearMVM K l pts y i + nearMVM K r pts y i

@[simp]
theorem nearMVM_leaf (K : ℝ → ℝ) {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f nr : Finset (Fin N)) (pts : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (i : Fin N) :
    nearMVM K (.leaf idx lo hi f nr) pts y i = nearBlock K idx nr pts y i := by rfl

@[simp]
theorem nearMVM_branch (K : ℝ → ℝ) {d N : ℕ} (idx : Finset (Fin N)) (lo hi : Fin d → ℝ)
    (f : Finset (Fin N)) (l r : SpatialTree d N)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (i : Fin N) :
    nearMVM K (.branch idx lo hi f l r) pts y i =
      nearMVM K l pts y i + nearMVM K r pts y i := by rfl

/-- Sum of all node far-field contributions `\sum_{b ∈ nodes} \overline{K}_{F_b, b} y_b`. -/
noncomputable def farMVM {d N : ℕ} (Kbar : EuclideanSpace ℝ (Fin d) → Fin N → Fin N → ℝ) :
    SpatialTree d N → (Fin N → ℝ) → Fin N → ℝ
  | .leaf idx lo hi f _, y, i => farBlock Kbar idx (boxCenter lo hi) f y i
  | .branch idx lo hi f l r, y, i =>
      farBlock Kbar idx (boxCenter lo hi) f y i + farMVM Kbar l y i + farMVM Kbar r y i

@[simp]
theorem farMVM_leaf {d N : ℕ} (Kbar : EuclideanSpace ℝ (Fin d) → Fin N → Fin N → ℝ)
    (idx : Finset (Fin N)) (lo hi : Fin d → ℝ) (f nr : Finset (Fin N))
    (y : Fin N → ℝ) (i : Fin N) :
    farMVM Kbar (.leaf idx lo hi f nr) y i = farBlock Kbar idx (boxCenter lo hi) f y i := by rfl

@[simp]
theorem farMVM_branch {d N : ℕ} (Kbar : EuclideanSpace ℝ (Fin d) → Fin N → Fin N → ℝ)
    (idx : Finset (Fin N)) (lo hi : Fin d → ℝ) (f : Finset (Fin N))
    (l r : SpatialTree d N) (y : Fin N → ℝ) (i : Fin N) :
    farMVM Kbar (.branch idx lo hi f l r) y i =
      farBlock Kbar idx (boxCenter lo hi) f y i + farMVM Kbar l y i + farMVM Kbar r y i := by rfl

/-- Leaf-list representation of `nearMVM` matching Section 3.2 (lines 217 & 252–254). -/
theorem nearMVM_eq_leaves_sum (K : ℝ → ℝ) {d N : ℕ} (t : SpatialTree d N)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (i : Fin N) :
    nearMVM K t pts y i =
      (t.leaves.map fun l ↦ nearBlock K l.indices l.near pts y i).sum := by
  induction t with
  | leaf idx lo hi f nr => simp
  | branch idx lo hi f l r ihl ihr => simp [ihl, ihr]

/-- Node-list representation of `farMVM` matching Algorithm 1 (`\label{alg:fact}`, line 245). -/
theorem farMVM_eq_nodes_sum {d N : ℕ} (Kbar : EuclideanSpace ℝ (Fin d) → Fin N → Fin N → ℝ)
    (t : SpatialTree d N) (y : Fin N → ℝ) (i : Fin N) :
    farMVM Kbar t y i =
      (t.nodes.map fun b ↦ farBlock Kbar b.indices b.center b.far y i).sum := by
  induction t with
  | leaf idx lo hi f nr => simp
  | branch idx lo hi f l r ihl ihr => simp [ihl, ihr, add_assoc]

private lemma exact_nearMVM_add_farMVM_aux (K : ℝ → ℝ) {d N : ℕ} (t : SpatialTree d N)
    (ancFar : Finset (Fin N)) (h : SpatialTree.ValidPartitionAux t ancFar)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (i : Fin N) :
    nearMVM K t pts y i + farMVM (fun _ a b ↦ K ‖pts a - pts b‖) t y i =
      if i ∈ ancFar then 0 else ∑ j ∈ t.indices, K ‖pts i - pts j‖ * y j := by
  induction t generalizing ancFar with
  | leaf idx lo hi f nr =>
    rcases h with ⟨hf_disj, hnr_disj, huniv⟩
    simp only [nearMVM_leaf, farMVM_leaf, nearBlock_apply, farBlock_apply,
      SpatialTree.indices_leaf]
    by_cases ha : i ∈ ancFar
    · have hnf : i ∉ f := Finset.disjoint_right.mp hf_disj ha
      have hnnr : i ∉ nr := Finset.disjoint_right.mp hnr_disj (Finset.mem_union_right _ ha)
      simp [ha, hnf, hnnr]
    · have hmem : i ∈ nr ∪ f ∪ ancFar := by rw [huniv]; exact Finset.mem_univ i
      simp only [Finset.mem_union, ha, or_false] at hmem
      rcases hmem with hnr | hf
      · have hnf : i ∉ f := fun hfi ↦
          Finset.disjoint_left.mp hnr_disj hnr (Finset.mem_union_left _ hfi)
        simp [ha, hnr, hnf]
      · have hnnr : i ∉ nr := fun hnri ↦
          Finset.disjoint_left.mp hnr_disj hnri (Finset.mem_union_left _ hf)
        simp [ha, hf, hnnr]
  | branch idx lo hi f l r ihl ihr =>
    rcases h with ⟨hf_disj, hlr_disj, hlr_union, hl, hr⟩
    simp only [nearMVM_branch, farMVM_branch, farBlock_apply, SpatialTree.indices_branch]
    have hrearr :
        nearMVM K l pts y i + nearMVM K r pts y i +
          ((if i ∈ f then ∑ j ∈ idx, K ‖pts i - pts j‖ * y j else 0) +
            farMVM (fun _ a b ↦ K ‖pts a - pts b‖) l y i +
            farMVM (fun _ a b ↦ K ‖pts a - pts b‖) r y i) =
        (if i ∈ f then ∑ j ∈ idx, K ‖pts i - pts j‖ * y j else 0) +
          (nearMVM K l pts y i + farMVM (fun _ a b ↦ K ‖pts a - pts b‖) l y i) +
          (nearMVM K r pts y i + farMVM (fun _ a b ↦ K ‖pts a - pts b‖) r y i) := by
      ring
    rw [hrearr, ihl (f ∪ ancFar) hl, ihr (f ∪ ancFar) hr]
    by_cases ha : i ∈ ancFar
    · have hnf : i ∉ f := Finset.disjoint_right.mp hf_disj ha
      simp [ha, hnf]
    · by_cases hf : i ∈ f
      · simp [ha, hf]
      · have hnot : i ∉ f ∪ ancFar := by simp [hf, ha]
        simp only [hf, ↓reduceIte, hnot, ha, zero_add]
        rw [← Finset.sum_union hlr_disj, hlr_union]

/-- **Exact Matrix-Vector Decomposition Theorem (Section 3.2, lines 216–221)**:
under `t.ValidPartition`, the exact kernel matrix-vector product equals the sum of leaf near-field
blocks plus node far-field blocks:
`z = ∑_{l ∈ leaves} K_{N_l, l} y_l + ∑_{b ∈ nodes} K_{F_b, b} y_b`. -/
theorem exactKernelMVM_eq_nearMVM_add_farMVM (K : ℝ → ℝ) {d N : ℕ} {t : SpatialTree d N}
    (ht : t.ValidPartition) (pts : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (i : Fin N) :
    exactKernelMVM K pts y i =
      nearMVM K t pts y i + farMVM (fun _ a b ↦ K ‖pts a - pts b‖) t y i := by
  have h := exact_nearMVM_add_farMVM_aux K t ∅ ht.aux pts y i
  rw [ht.indices_eq] at h
  simp only [Finset.notMem_empty, ↓reduceIte] at h
  rw [h, exactKernelMVM_apply]

end SpatialTreeAndPartition

end Papers.arxiv_2106_04487
