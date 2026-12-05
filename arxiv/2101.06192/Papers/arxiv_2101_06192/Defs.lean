module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander van der Grinten, Eugenio
   Angriman, Maria Predari, Henning Meyerhenke, "New Approximation Algorithms for Forest
   Closeness Centrality -- for Individual Vertices and Vertex Groups", arXiv:2101.06192,
   https://arxiv.org/abs/2101.06192. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Laplacian
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions: Weighted Graphs, Forest Closeness, Effective Resistance, and Augmented Graphs

This module defines the standing mathematical objects of van der Grinten, Angriman, Predari, and
Meyerhenke, *New Approximation Algorithms for Forest Closeness Centrality -- for Individual Vertices
and Vertex Groups* (`arXiv:2101.06192`, Sections 2, 4.1, and 5):

## Main definitions

- `WeightedGraph`: finite simple undirected weighted graphs `G = (V, E, w)` with nonnegative
  symmetric zero-diagonal edge weights (`main.tex:342-346`).
- `WeightedGraph.laplacian`, `WeightedGraph.weightedDegree`, `WeightedGraph.volume`: weighted
  combinatorial Laplacian `L = diag(deg) - A_G`, vertex degrees, and graph volume.
- `WeightedGraph.forestMatrix`: parametric forest matrix `Ω_α = (α L + I)⁻¹` (`main.tex:366`).
- `WeightedGraph.forestDist`: Definition 1 (`def:forest-dist-pair`, `main.tex:374-384`),
  `ρ_α(u, v) = (e_u - e_v)ᵀ Ω_α (e_u - e_v)`.
- `WeightedGraph.forestFarness`, `WeightedGraph.forestCloseness`: Definition 2
  (`forest-dist-vertex`, `main.tex:393-399`).
- `WeightedGraph.effRes`, `WeightedGraph.electricalFarness`, `WeightedGraph.electricalCloseness`:
  effective resistance via the canonical Moore–Penrose pseudoinverse `Matrix.pinv`
  (`eq:eff-res`, `main.tex:422-439`).
- `WeightedGraph.augmentedGraph`: augmented graph `G_⋆` on `Option V` with universal pivot vertex
  `none` connected by weight-`1` edges and original weights scaled by `α` (`main.tex:520-528`).
- `WeightedGraph.groupLaplacianSub`, `WeightedGraph.groupForestFarness`,
  `WeightedGraph.groupForestCloseness`: group forest farness `ρ(S) = tr((L_⋆)_{-S}⁻¹)` and group
  forest closeness `f_α(S) = 1 / ρ(S)` (`main.tex:753-765`).

## Main results

- `WeightedGraph.posSemidef_laplacian`, `WeightedGraph.posDef_shiftedLaplacian`,
  `WeightedGraph.posDef_forestMatrix`, `WeightedGraph.forestMatrix_entry_nonneg`,
  `WeightedGraph.forestMatrix_mulVec_one`.
- `WeightedGraph.forestDist_eq`, `WeightedGraph.forestFarness_eq_card_mul_diag_add_trace_sub_two`
  (`eq-fdistu-tr`, `main.tex:571-577`).
- `WeightedGraph.posDef_laplacianSub`, `WeightedGraph.laplacianSub_inv_entry_nonneg`,
  `WeightedGraph.laplacianSub_singleton_inv_diag`, `WeightedGraph.trace_laplacianSub_singleton_inv`.
- `WeightedGraph.augmentedGraph_connected`, `WeightedGraph.augmentedGraph_volume`,
  `WeightedGraph.posDef_groupLaplacianSub`.
-/

public section

open Finset Matrix

namespace Papers.arxiv_2101_06192

/-! ### 1. Weighted Undirected Graphs and Combinatorial Laplacians -/

/-- A loopless, symmetric, nonnegative real-weighted undirected graph on vertex type `V`. -/
@[ext]
structure WeightedGraph (V : Type*) where
  /-- Symmetric nonnegative edge weight `w(u, v) ≥ 0`. -/
  weight : V → V → ℝ
  /-- Edge weights are nonnegative. -/
  weight_nonneg : ∀ u v, 0 ≤ weight u v
  /-- Edge weights are symmetric. -/
  weight_symm : ∀ u v, weight u v = weight v u
  /-- Loops have zero weight. -/
  weight_self : ∀ v, weight v v = 0

namespace WeightedGraph

variable {V : Type*}

/-- Positive weight is equivalent to nonzero weight. -/
theorem weight_pos_iff_ne_zero (G : WeightedGraph V) {u v : V} :
    0 < G.weight u v ↔ G.weight u v ≠ 0 :=
  ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (G.weight_nonneg u v) h.symm⟩

/-- Underlying support simple graph with edges of strictly positive weight. -/
def supportGraph (G : WeightedGraph V) : SimpleGraph V where
  Adj u v := 0 < G.weight u v
  symm := ⟨fun _ _ h ↦ by rwa [G.weight_symm]⟩
  loopless := ⟨fun v h ↦ by linarith [G.weight_self v]⟩

@[simp]
theorem supportGraph_adj (G : WeightedGraph V) (u v : V) :
    G.supportGraph.Adj u v ↔ 0 < G.weight u v := by
  rfl

/-- Edge weight vanishes on non-edges of the support graph. -/
theorem weight_eq_zero_of_not_adj (G : WeightedGraph V) {u v : V}
    (h : ¬ G.supportGraph.Adj u v) : G.weight u v = 0 :=
  le_antisymm (not_lt.mp h) (G.weight_nonneg u v)

/-- Unit-weight embedding of a `SimpleGraph` into `WeightedGraph`. -/
noncomputable def ofSimpleGraph (H : SimpleGraph V) : WeightedGraph V where
  weight u v :=
    let _ := Classical.decRel H.Adj
    if H.Adj u v then 1 else 0
  weight_nonneg u v := by
    dsimp only
    split_ifs <;> norm_num
  weight_symm u v := by
    dsimp only
    by_cases h : H.Adj u v
    · simp [h, h.symm]
    · have h' : ¬ H.Adj v u := fun hvu ↦ h hvu.symm
      simp [h, h']
  weight_self v := by
    dsimp only
    simp

/-- Entrywise formula for `ofSimpleGraph`. -/
theorem ofSimpleGraph_weight (H : SimpleGraph V) [DecidableRel H.Adj] (u v : V) :
    (ofSimpleGraph H).weight u v = if H.Adj u v then 1 else 0 := by
  unfold ofSimpleGraph
  dsimp only
  split_ifs <;> rfl

/-- Unit weight on adjacent vertices. -/
theorem ofSimpleGraph_weight_of_adj {H : SimpleGraph V} {u v : V} (h : H.Adj u v) :
    (ofSimpleGraph H).weight u v = 1 := by
  classical
  rw [ofSimpleGraph_weight]
  simp [h]

/-- Zero weight on non-adjacent vertices. -/
theorem ofSimpleGraph_weight_of_not_adj {H : SimpleGraph V} {u v : V} (h : ¬ H.Adj u v) :
    (ofSimpleGraph H).weight u v = 0 := by
  classical
  rw [ofSimpleGraph_weight]
  simp [h]

/-- Support graph of `ofSimpleGraph H` is `H`. -/
@[simp]
theorem ofSimpleGraph_supportGraph (H : SimpleGraph V) :
    (ofSimpleGraph H).supportGraph = H := by
  classical
  ext u v
  rw [supportGraph_adj, ofSimpleGraph_weight]
  split_ifs with h <;> simp [h]

/-- Nonnegative scaling of all edge weights. -/
def scale (G : WeightedGraph V) (c : ℝ) (hc : 0 ≤ c) : WeightedGraph V where
  weight u v := c * G.weight u v
  weight_nonneg u v := mul_nonneg hc (G.weight_nonneg u v)
  weight_symm u v := by rw [G.weight_symm]
  weight_self v := by rw [G.weight_self, mul_zero]

@[simp]
theorem scale_weight (G : WeightedGraph V) (c : ℝ) (hc : 0 ≤ c) (u v : V) :
    (G.scale c hc).weight u v = c * G.weight u v := by
  rfl

/-- Symmetric weighted adjacency matrix `A_G`. -/
def weightMatrix (G : WeightedGraph V) : Matrix V V ℝ :=
  Matrix.of G.weight

@[simp]
theorem weightMatrix_apply (G : WeightedGraph V) (u v : V) :
    G.weightMatrix u v = G.weight u v := by
  rfl

/-- `weightMatrix` is symmetric. -/
theorem isSymm_weightMatrix (G : WeightedGraph V) : G.weightMatrix.IsSymm := by
  ext u v
  exact G.weight_symm v u

section FiniteGraph

variable [Fintype V]

/-- Weighted degree `deg_G(v) = ∑ u, w(v, u)` of a vertex `v`. -/
def weightedDegree (G : WeightedGraph V) (v : V) : ℝ :=
  ∑ u : V, G.weight v u

/-- Expansion of `weightedDegree`. -/
theorem weightedDegree_eq_sum (G : WeightedGraph V) (v : V) :
    G.weightedDegree v = ∑ u : V, G.weight v u := by rfl

/-- Weighted degrees are nonnegative. -/
theorem weightedDegree_nonneg (G : WeightedGraph V) (v : V) : 0 ≤ G.weightedDegree v :=
  Finset.sum_nonneg fun u _ ↦ G.weight_nonneg v u

/-- Weighted degree on an unweighted simple graph equals the combinatorial degree. -/
theorem weightedDegree_ofSimpleGraph (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    (ofSimpleGraph H).weightedDegree v = (H.degree v : ℝ) := by
  unfold weightedDegree
  simp_rw [ofSimpleGraph_weight]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [SimpleGraph.degree]
  congr 1
  ext u
  simp [SimpleGraph.mem_neighborFinset]

/-- Volume `vol(G) = ∑ v, deg_G(v)` of a weighted graph. -/
def volume (G : WeightedGraph V) : ℝ :=
  ∑ v : V, G.weightedDegree v

/-- Expansion of `volume`. -/
theorem volume_eq_sum_weightedDegree (G : WeightedGraph V) :
    G.volume = ∑ v : V, G.weightedDegree v := by rfl

/-- Graph volume is nonnegative. -/
theorem volume_nonneg (G : WeightedGraph V) : 0 ≤ G.volume :=
  Finset.sum_nonneg fun v _ ↦ G.weightedDegree_nonneg v

/-- Graph volume as the double sum of all edge weights. -/
theorem volume_eq_sum_sum_weight (G : WeightedGraph V) :
    G.volume = ∑ u : V, ∑ v : V, G.weight u v := by
  rfl

/-- Handshaking identity for unweighted graphs: `vol(ofSimpleGraph H) = 2 * |E(H)|`. -/
theorem volume_ofSimpleGraph (H : SimpleGraph V) [DecidableRel H.Adj] :
    (ofSimpleGraph H).volume = 2 * (H.edgeFinset.card : ℝ) := by
  unfold volume
  simp_rw [weightedDegree_ofSimpleGraph]
  rw [← Nat.cast_sum, H.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

/-- Combinatorial weighted Laplacian `L_G = diag(deg_G) - A_G`. -/
noncomputable def laplacian (G : WeightedGraph V) : Matrix V V ℝ :=
  let _ := Classical.decEq V
  Matrix.diagonal G.weightedDegree - G.weightMatrix

/-- Entrywise formula for the combinatorial Laplacian. -/
theorem laplacian_apply [DecidableEq V] (G : WeightedGraph V) (u v : V) :
    G.laplacian u v = (if u = v then G.weightedDegree u else 0) - G.weight u v := by
  unfold laplacian
  simp only [Matrix.sub_apply, Matrix.diagonal_apply, weightMatrix_apply]
  split_ifs <;> rfl

@[simp]
theorem laplacian_apply_self (G : WeightedGraph V) (v : V) :
    G.laplacian v v = G.weightedDegree v := by
  classical
  rw [laplacian_apply]
  simp [G.weight_self]

/-- Off-diagonal entry of the combinatorial Laplacian is `-w(u, v)`. -/
theorem laplacian_apply_of_ne (G : WeightedGraph V) {u v : V} (h : u ≠ v) :
    G.laplacian u v = -G.weight u v := by
  classical
  rw [laplacian_apply]
  simp [h]

/-- `G.laplacian` agrees with `CslibFrontier`'s `Matrix.laplacian G.weightMatrix`. -/
theorem laplacian_eq_matrixLaplacian [DecidableEq V] (G : WeightedGraph V) :
    G.laplacian = Matrix.laplacian G.weightMatrix := by
  ext u v
  rw [laplacian_apply, Matrix.laplacian_apply]
  rfl

/-- `G.laplacian` agrees with Mathlib's `SimpleGraph.lapMatrix ℝ` on unweighted graphs. -/
theorem laplacian_ofSimpleGraph [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    (ofSimpleGraph H).laplacian = H.lapMatrix ℝ := by
  ext u v
  rw [laplacian_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, weightedDegree_ofSimpleGraph,
    ofSimpleGraph_weight]

/-- `G.laplacian` is symmetric. -/
theorem isSymm_laplacian (G : WeightedGraph V) : G.laplacian.IsSymm := by
  classical
  ext u v
  rw [Matrix.transpose_apply, laplacian_apply, laplacian_apply, G.weight_symm v u]
  by_cases h : u = v
  · subst h; simp
  · have h' : v ≠ u := Ne.symm h
    simp [h, h']

/-- `G.laplacian` is Hermitian. -/
theorem isHermitian_laplacian (G : WeightedGraph V) : G.laplacian.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr G.isSymm_laplacian

/-- Action of `G.laplacian` on a vector: `(L x)_u = ∑ v, w(u, v) * (x u - x v)`. -/
theorem laplacian_mulVec_apply (G : WeightedGraph V) (x : V → ℝ) (u : V) :
    (G.laplacian *ᵥ x) u = ∑ v : V, G.weight u v * (x u - x v) := by
  classical
  rw [Matrix.mulVec, dotProduct]
  have h1 : ∀ v : V, G.laplacian u v * x v =
      (if u = v then G.weightedDegree u * x v else 0) - G.weight u v * x v := by
    intro v
    rw [laplacian_apply]
    split_ifs <;> ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold weightedDegree
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ by ring

/-- Constant vectors lie in the kernel of `G.laplacian`. -/
theorem laplacian_mulVec_const (G : WeightedGraph V) (c : ℝ) :
    G.laplacian *ᵥ (fun _ ↦ c) = 0 := by
  ext u
  simp [laplacian_mulVec_apply]

/-- The all-ones vector lies in the kernel of `G.laplacian`. -/
theorem laplacian_mulVec_one (G : WeightedGraph V) :
    G.laplacian *ᵥ (1 : V → ℝ) = 0 :=
  G.laplacian_mulVec_const 1

/-- Row sums of `G.laplacian` vanish. -/
theorem sum_laplacian_row (G : WeightedGraph V) (u : V) :
    ∑ v : V, G.laplacian u v = 0 := by
  have h := congr_fun G.laplacian_mulVec_one u
  simpa [Matrix.mulVec, dotProduct] using h

/-- Column sums of `G.laplacian` vanish. -/
theorem sum_laplacian_col (G : WeightedGraph V) (v : V) :
    ∑ u : V, G.laplacian u v = 0 := by
  simpa only [← G.isSymm_laplacian.apply] using G.sum_laplacian_row v

/-- Dirichlet quadratic form identity:
`xᵀ L x = (1 / 2) * ∑ u, ∑ v, w(u, v) * (x u - x v)^2`. -/
theorem dotProduct_laplacian_mulVec (G : WeightedGraph V) (x : V → ℝ) :
    x ⬝ᵥ (G.laplacian *ᵥ x) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, G.weight u v * (x u - x v) ^ 2 := by
  have hA : x ⬝ᵥ (G.laplacian *ᵥ x) =
      ∑ u : V, ∑ v : V, G.weight u v * x u * (x u - x v) := by
    rw [dotProduct]
    simp_rw [laplacian_mulVec_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  have hB : x ⬝ᵥ (G.laplacian *ᵥ x) =
      ∑ u : V, ∑ v : V, G.weight u v * x v * (x v - x u) := by
    rw [hA, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      rw [G.weight_symm v u]
  have hsum : 2 * (x ⬝ᵥ (G.laplacian *ᵥ x)) =
      ∑ u : V, ∑ v : V, G.weight u v * (x u - x v) ^ 2 := by
    calc
      2 * (x ⬝ᵥ (G.laplacian *ᵥ x))
          = (∑ u : V, ∑ v : V, G.weight u v * x u * (x u - x v)) +
            (∑ u : V, ∑ v : V, G.weight u v * x v * (x v - x u)) := by linarith
      _ = ∑ u : V, ∑ v : V,
            (G.weight u v * x u * (x u - x v) + G.weight u v * x v * (x v - x u)) := by
            simp_rw [← Finset.sum_add_distrib]
      _ = ∑ u : V, ∑ v : V, G.weight u v * (x u - x v) ^ 2 := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  linarith

/-- The combinatorial Laplacian quadratic form is nonnegative. -/
theorem dotProduct_laplacian_mulVec_nonneg (G : WeightedGraph V) (x : V → ℝ) :
    0 ≤ x ⬝ᵥ (G.laplacian *ᵥ x) := by
  rw [dotProduct_laplacian_mulVec]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
      mul_nonneg (G.weight_nonneg u v) (sq_nonneg _))

/-- `G.laplacian` is positive semidefinite. -/
theorem posSemidef_laplacian (G : WeightedGraph V) : G.laplacian.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg G.isHermitian_laplacian fun x ↦ by
    simpa [star_trivial] using G.dotProduct_laplacian_mulVec_nonneg x

/-- Vanishing of the Dirichlet quadratic form forces equality across every support edge. -/
theorem dotProduct_laplacian_mulVec_eq_zero_iff_adj (G : WeightedGraph V) (x : V → ℝ) :
    x ⬝ᵥ (G.laplacian *ᵥ x) = 0 ↔ ∀ u v : V, G.supportGraph.Adj u v → x u = x v := by
  rw [dotProduct_laplacian_mulVec]
  constructor
  · intro h u v huv
    have hsum : ∑ a : V, ∑ b : V, G.weight a b * (x a - x b) ^ 2 = 0 := by linarith
    have hu : ∑ b : V, G.weight u b * (x u - x b) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun b _ ↦ mul_nonneg (G.weight_nonneg a b) (sq_nonneg _)).mp
        hsum u (Finset.mem_univ u)
    have huv0 : G.weight u v * (x u - x v) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        mul_nonneg (G.weight_nonneg u b) (sq_nonneg _)).mp hu v (Finset.mem_univ v)
    rcases mul_eq_zero.mp huv0 with hw | hsq
    · exact absurd hw (ne_of_gt huv)
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro h
    have hzero : ∑ u : V, ∑ v : V, G.weight u v * (x u - x v) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases huv : G.supportGraph.Adj u v
      · rw [h u v huv, sub_self, zero_pow two_ne_zero, mul_zero]
      · rw [G.weight_eq_zero_of_not_adj huv, zero_mul]
    rw [hzero, mul_zero]

/-- On a connected weighted graph, `xᵀ L x = 0` iff `x` is constant. -/
theorem dotProduct_laplacian_mulVec_eq_zero_iff_const {G : WeightedGraph V}
    (hconn : G.supportGraph.Connected) (x : V → ℝ) :
    x ⬝ᵥ (G.laplacian *ᵥ x) = 0 ↔ ∀ u v : V, x u = x v := by
  rw [dotProduct_laplacian_mulVec_eq_zero_iff_adj]
  constructor
  · intro h u v
    obtain ⟨w⟩ := hconn u v
    induction w with
    | nil => rfl
    | @cons a b _ hab _ ih => exact (h a b hab).trans ih
  · intro h u v _
    exact h u v

/-- On a connected weighted graph, `L x = 0` iff `x` is constant. -/
theorem laplacian_mulVec_eq_zero_iff_const {G : WeightedGraph V}
    (hconn : G.supportGraph.Connected) (x : V → ℝ) :
    G.laplacian *ᵥ x = 0 ↔ ∀ u v : V, x u = x v := by
  constructor
  · intro h
    exact (dotProduct_laplacian_mulVec_eq_zero_iff_const hconn x).mp (by rw [h, dotProduct_zero])
  · intro h
    ext u
    rw [laplacian_mulVec_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [h u v, sub_self, mul_zero]

/-! ### 2. Principal Submatrices and M-Matrix Monotonicity -/

/-- Principal submatrix of `G.laplacian` obtained by removing rows and columns in `S`. -/
noncomputable def laplacianSub (G : WeightedGraph V) (S : Finset V) :
    Matrix {v : V // v ∉ S} {v : V // v ∉ S} ℝ :=
  G.laplacian.submatrix Subtype.val Subtype.val

/-- Entrywise formula for `laplacianSub`. -/
@[simp]
theorem laplacianSub_apply (G : WeightedGraph V) (S : Finset V) (x y : {v : V // v ∉ S}) :
    G.laplacianSub S x y = G.laplacian x.1 y.1 := by
  rfl

/-- `laplacianSub G S` is symmetric. -/
theorem isSymm_laplacianSub (G : WeightedGraph V) (S : Finset V) :
    (G.laplacianSub S).IsSymm := by
  ext x y
  rw [Matrix.transpose_apply, laplacianSub_apply, laplacianSub_apply]
  exact G.isSymm_laplacian.apply x.1 y.1

/-- `laplacianSub G S` is Hermitian. -/
theorem isHermitian_laplacianSub (G : WeightedGraph V) (S : Finset V) :
    (G.laplacianSub S).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_laplacianSub S)

/-- `laplacianSub G S` is positive semidefinite for any `S`. -/
theorem posSemidef_laplacianSub (G : WeightedGraph V) (S : Finset V) :
    (G.laplacianSub S).PosSemidef :=
  G.posSemidef_laplacian.submatrix Subtype.val

section DecidableFinite

variable [DecidableEq V]

/-- Sum over the subtype `{v : V // v ∉ S}` equals the filtered sum over `V`. -/
theorem sum_subtype_notMem (S : Finset V) (f : V → ℝ) :
    ∑ x : {v : V // v ∉ S}, f x.1 = ∑ x ∈ Finset.univ.filter (fun v : V ↦ v ∉ S), f x := by
  rw [← Finset.sum_subtype (Finset.univ.filter (fun v : V ↦ v ∉ S))
    (fun v ↦ by simp) f]

/-- Action of `laplacianSub G S` on a vector `u`. -/
theorem laplacianSub_mulVec_apply (G : WeightedGraph V) (S : Finset V)
    (u : {v : V // v ∉ S} → ℝ) (x : {v : V // v ∉ S}) :
    (G.laplacianSub S *ᵥ u) x =
      (∑ y ∈ S, G.weight x.1 y) * u x +
        ∑ y : {v : V // v ∉ S}, G.weight x.1 y.1 * (u x - u y) := by
  let uExt : V → ℝ := fun v ↦ if hv : v ∉ S then u ⟨v, hv⟩ else 0
  have h1 : (G.laplacianSub S *ᵥ u) x = (G.laplacian *ᵥ uExt) x.1 := by
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    have hsplit : ∑ y : V, G.laplacian x.1 y * uExt y =
        ∑ y ∈ Finset.univ.filter (fun v : V ↦ v ∉ S), G.laplacian x.1 y * uExt y := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy ↦ ?_).symm
      have hyS : y ∈ S := by simpa using hy
      simp [uExt, hyS]
    rw [hsplit, ← sum_subtype_notMem S (fun y ↦ G.laplacian x.1 y * uExt y)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [uExt, y.2]
  rw [h1, laplacian_mulVec_apply]
  have hpart : ∑ y : V, G.weight x.1 y * (uExt x.1 - uExt y) =
      (∑ y ∈ S, G.weight x.1 y * (uExt x.1 - uExt y)) +
      (∑ y ∈ Finset.univ.filter (fun v : V ↦ v ∉ S), G.weight x.1 y * (uExt x.1 - uExt y)) := by
    have hdisj : Disjoint S (Finset.univ.filter (fun v : V ↦ v ∉ S)) :=
      Finset.disjoint_left.mpr fun v hv hfv ↦ (Finset.mem_filter.mp hfv).2 hv
    have hunion : S ∪ Finset.univ.filter (fun v : V ↦ v ∉ S) = Finset.univ := by
      ext v
      simp [em]
    rw [← Finset.sum_union hdisj, hunion]
  rw [hpart]
  have hS : ∑ y ∈ S, G.weight x.1 y * (uExt x.1 - uExt y) = (∑ y ∈ S, G.weight x.1 y) * u x := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hy' : ¬ y ∉ S := not_not.mpr hy
    simp [uExt, x.2, hy']
  have hSc : ∑ y ∈ Finset.univ.filter (fun v : V ↦ v ∉ S), G.weight x.1 y * (uExt x.1 - uExt y) =
      ∑ y : {v : V // v ∉ S}, G.weight x.1 y.1 * (u x - u y) := by
    rw [← sum_subtype_notMem S (fun y ↦ G.weight x.1 y * (uExt x.1 - uExt y))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [uExt, x.2, y.2]
  rw [hS, hSc]

/-- Quadratic form of `laplacianSub G S` equals the full Laplacian quadratic form of the
zero-extension. -/
theorem dotProduct_laplacianSub_mulVec_eq_zeroExt (G : WeightedGraph V) (S : Finset V)
    (u : {v : V // v ∉ S} → ℝ) :
    u ⬝ᵥ (G.laplacianSub S *ᵥ u) =
      (fun v ↦ if hv : v ∉ S then u ⟨v, hv⟩ else 0) ⬝ᵥ
        (G.laplacian *ᵥ (fun v ↦ if hv : v ∉ S then u ⟨v, hv⟩ else 0)) := by
  let uExt : V → ℝ := fun v ↦ if hv : v ∉ S then u ⟨v, hv⟩ else 0
  change u ⬝ᵥ (G.laplacianSub S *ᵥ u) = uExt ⬝ᵥ (G.laplacian *ᵥ uExt)
  have hrow : ∀ x : {v : V // v ∉ S}, (G.laplacianSub S *ᵥ u) x = (G.laplacian *ᵥ uExt) x.1 := by
    intro x
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    have hsplit : ∑ y : V, G.laplacian x.1 y * uExt y =
        ∑ y ∈ Finset.univ.filter (fun v : V ↦ v ∉ S), G.laplacian x.1 y * uExt y := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy ↦ ?_).symm
      have hyS : y ∈ S := by simpa using hy
      simp [uExt, hyS]
    rw [hsplit, ← sum_subtype_notMem S (fun y ↦ G.laplacian x.1 y * uExt y)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [uExt, y.2]
  rw [dotProduct, dotProduct]
  have hsplit : ∑ x : V, uExt x * (G.laplacian *ᵥ uExt) x =
      ∑ x ∈ Finset.univ.filter (fun v : V ↦ v ∉ S), uExt x * (G.laplacian *ᵥ uExt) x := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ ?_).symm
    have hxS : x ∈ S := by simpa using hx
    simp [uExt, hxS]
  rw [hsplit, ← sum_subtype_notMem S (fun x ↦ uExt x * (G.laplacian *ᵥ uExt) x)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hrow x]
  simp [uExt, x.2]

omit [DecidableEq V] in
/-- Removing any nonempty set `S` of vertices from a connected weighted graph yields a strictly
positive definite principal submatrix `L_{-S}`. -/
theorem posDef_laplacianSub {G : WeightedGraph V} (hconn : G.supportGraph.Connected)
    {S : Finset V} (hS : S.Nonempty) :
    (G.laplacianSub S).PosDef := by
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (G.isHermitian_laplacianSub S) fun u hu ↦ ?_
  rw [star_trivial, G.dotProduct_laplacianSub_mulVec_eq_zeroExt S u]
  set uExt : V → ℝ := fun v ↦ if hv : v ∉ S then u ⟨v, hv⟩ else 0
  have hnn : 0 ≤ uExt ⬝ᵥ (G.laplacian *ᵥ uExt) := G.dotProduct_laplacian_mulVec_nonneg uExt
  refine lt_of_le_of_ne hnn fun hzero ↦ hu ?_
  have hconst := (dotProduct_laplacian_mulVec_eq_zero_iff_const hconn uExt).mp hzero.symm
  obtain ⟨s, hs⟩ := hS
  ext x
  have hx := hconst x.1 s
  have hs0 : uExt s = 0 := by simp [uExt, hs]
  have hx0 : uExt x.1 = u x := by simp [uExt, x.2]
  rw [← hx0, hx, hs0, Pi.zero_apply]

/-- `laplacianSub G S` is invertible for connected `G` and nonempty `S`. -/
theorem isUnit_laplacianSub {G : WeightedGraph V} (hconn : G.supportGraph.Connected)
    {S : Finset V} (hS : S.Nonempty) :
    IsUnit (G.laplacianSub S) :=
  (G.posDef_laplacianSub hconn hS).isUnit

/-- Discrete minimum principle (M-matrix monotonicity) for `laplacianSub G S`:
on a connected weighted graph with nonempty `S`, `L_{-S} u ≥ 0` implies `u ≥ 0`. -/
theorem laplacianSub_mulVec_nonneg_imp {G : WeightedGraph V} (hconn : G.supportGraph.Connected)
    {S : Finset V} (hS : S.Nonempty) {u : {v : V // v ∉ S} → ℝ}
    (hu : ∀ x, 0 ≤ (G.laplacianSub S *ᵥ u) x) : ∀ x, 0 ≤ u x := by
  intro x0
  by_contra hneg
  push Not at hneg
  have hne : (Finset.univ : Finset {v : V // v ∉ S}).Nonempty := ⟨x0, Finset.mem_univ _⟩
  obtain ⟨xmin, _, hmin⟩ := Finset.exists_min_image Finset.univ u hne
  have hm_neg : u xmin < 0 := lt_of_le_of_lt (hmin x0 (Finset.mem_univ _)) hneg
  obtain ⟨s, hs⟩ := hS
  obtain ⟨p⟩ := hconn xmin.1 s
  suffices ∀ {a b : V} (w : G.supportGraph.Walk a b),
      (ha : a ∉ S) → u ⟨a, ha⟩ = u xmin → b ∉ S by
    exact this p xmin.2 rfl hs
  intro a b w
  induction w with
  | nil => intro ha _; exact ha
  | @cons a c b hac w' ih =>
    intro ha hamin
    have hax : (G.laplacianSub S *ᵥ u) ⟨a, ha⟩ =
        (∑ y ∈ S, G.weight a y) * u ⟨a, ha⟩ +
          ∑ y : {v : V // v ∉ S}, G.weight a y.1 * (u ⟨a, ha⟩ - u y) :=
      G.laplacianSub_mulVec_apply S u ⟨a, ha⟩
    have hterm1 : (∑ y ∈ S, G.weight a y) * u ⟨a, ha⟩ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Finset.sum_nonneg fun y _ ↦ G.weight_nonneg a y)
        (hamin.symm ▸ hm_neg.le)
    have hterm2 : ∑ y : {v : V // v ∉ S}, G.weight a y.1 * (u ⟨a, ha⟩ - u y) ≤ 0 :=
      Finset.sum_nonpos fun y _ ↦
        mul_nonpos_of_nonneg_of_nonpos (G.weight_nonneg a y.1)
          (sub_nonpos.mpr (hamin.symm ▸ hmin y (Finset.mem_univ y)))
    have h0 : 0 ≤ (G.laplacianSub S *ᵥ u) ⟨a, ha⟩ := hu ⟨a, ha⟩
    have hterm1_eq : (∑ y ∈ S, G.weight a y) * u ⟨a, ha⟩ = 0 := by linarith
    have hterm2_eq : ∑ y : {v : V // v ∉ S}, G.weight a y.1 * (u ⟨a, ha⟩ - u y) = 0 := by linarith
    have hc_not_S : c ∉ S := by
      intro hcS
      have hwpos : 0 < ∑ y ∈ S, G.weight a y :=
        lt_of_lt_of_le hac (Finset.single_le_sum (fun y _ ↦ G.weight_nonneg a y) hcS)
      have hlt : (∑ y ∈ S, G.weight a y) * u ⟨a, ha⟩ < 0 :=
        mul_neg_of_pos_of_neg hwpos (hamin.symm ▸ hm_neg)
      linarith
    have hc_term : G.weight a c * (u ⟨a, ha⟩ - u ⟨c, hc_not_S⟩) = 0 := by
      have hge : ∀ y ∈ (Finset.univ : Finset {v : V // v ∉ S}),
          0 ≤ -(G.weight a y.1 * (u ⟨a, ha⟩ - u y)) := fun y _ ↦
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (G.weight_nonneg a y.1)
          (sub_nonpos.mpr (hamin.symm ▸ hmin y (Finset.mem_univ y))))
      have hnegsum : ∑ y ∈ (Finset.univ : Finset {v : V // v ∉ S}),
          -(G.weight a y.1 * (u ⟨a, ha⟩ - u y)) = 0 := by
        rw [Finset.sum_neg_distrib, hterm2_eq, neg_zero]
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg hge).mp hnegsum ⟨c, hc_not_S⟩
        (Finset.mem_univ _)
      linarith
    have hc_min : u ⟨c, hc_not_S⟩ = u xmin := by
      rcases mul_eq_zero.mp hc_term with hw | hdiff
      · exact absurd hw (ne_of_gt hac)
      · linarith
    exact ih hc_not_S hc_min

/-- Every entry of `(L_{-S})⁻¹` is nonnegative for connected `G` and nonempty `S`. -/
theorem laplacianSub_inv_entry_nonneg {G : WeightedGraph V} (hconn : G.supportGraph.Connected)
    {S : Finset V} (hS : S.Nonempty) (x y : {v : V // v ∉ S}) :
    0 ≤ (G.laplacianSub S)⁻¹ x y := by
  have hmul : G.laplacianSub S *ᵥ (fun z ↦ (G.laplacianSub S)⁻¹ z y) = Pi.single y 1 := by
    have hunit := G.isUnit_laplacianSub hconn hS
    ext z
    have h := congr_fun (congr_fun (Matrix.mul_nonsing_inv (G.laplacianSub S)
      (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit)) z) y
    simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using h
  refine G.laplacianSub_mulVec_nonneg_imp hconn hS (u := fun z ↦ (G.laplacianSub S)⁻¹ z y)
    (fun z ↦ ?_) x
  rw [hmul, Pi.single_apply]
  split_ifs <;> norm_num

/-- M-matrix monotonicity for shifted principal submatrices `α L_{-S} + d I` (`α ≥ 0`, `d > 0`):
no connectedness assumption is required. -/
theorem shiftedLaplacianSub_mulVec_nonneg_imp (G : WeightedGraph V) (S : Finset V)
    {α d : ℝ} (hα : 0 ≤ α) (hd : 0 < d) {u : {v : V // v ∉ S} → ℝ}
    (hu : ∀ x, 0 ≤ ((α • G.laplacianSub S + d • (1 : Matrix _ _ ℝ)) *ᵥ u) x) :
    ∀ x, 0 ≤ u x := by
  intro x0
  by_contra hneg
  push Not at hneg
  have hne : (Finset.univ : Finset {v : V // v ∉ S}).Nonempty := ⟨x0, Finset.mem_univ _⟩
  obtain ⟨xmin, _, hmin⟩ := Finset.exists_min_image Finset.univ u hne
  have hm_neg : u xmin < 0 := lt_of_le_of_lt (hmin x0 (Finset.mem_univ _)) hneg
  have heval : ((α • G.laplacianSub S + d • (1 : Matrix _ _ ℝ)) *ᵥ u) xmin =
      α * ((∑ y ∈ S, G.weight xmin.1 y) * u xmin +
        ∑ y : {v : V // v ∉ S}, G.weight xmin.1 y.1 * (u xmin - u y)) + d * u xmin := by
    rw [Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      G.laplacianSub_mulVec_apply]
  have h1 : (∑ y ∈ S, G.weight xmin.1 y) * u xmin ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Finset.sum_nonneg fun y _ ↦ G.weight_nonneg xmin.1 y) hm_neg.le
  have h2 : ∑ y : {v : V // v ∉ S}, G.weight xmin.1 y.1 * (u xmin - u y) ≤ 0 :=
    Finset.sum_nonpos fun y _ ↦
      mul_nonpos_of_nonneg_of_nonpos (G.weight_nonneg xmin.1 y.1)
        (sub_nonpos.mpr (hmin y (Finset.mem_univ y)))
  have h3 : α * ((∑ y ∈ S, G.weight xmin.1 y) * u xmin +
      ∑ y : {v : V // v ∉ S}, G.weight xmin.1 y.1 * (u xmin - u y)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hα (by linarith)
  have h4 : d * u xmin < 0 := mul_neg_of_pos_of_neg hd hm_neg
  linarith [hu xmin]

/-! ### 3. Parametric Forest Matrix, Forest Distance, and Forest Closeness -/

/-- Shifted Laplacian `L' = α L + I` (`main.tex:366, 1282`). -/
noncomputable def shiftedLaplacian (G : WeightedGraph V) (α : ℝ) : Matrix V V ℝ :=
  α • G.laplacian + 1

/-- Expansion of `shiftedLaplacian`. -/
theorem shiftedLaplacian_eq (G : WeightedGraph V) (α : ℝ) :
    G.shiftedLaplacian α = α • G.laplacian + 1 := by rfl

/-- `shiftedLaplacian G α` is symmetric. -/
theorem isSymm_shiftedLaplacian (G : WeightedGraph V) (α : ℝ) :
    (G.shiftedLaplacian α).IsSymm := by
  unfold shiftedLaplacian
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul, G.isSymm_laplacian.eq,
    Matrix.transpose_one]

/-- `shiftedLaplacian G α` is Hermitian. -/
theorem isHermitian_shiftedLaplacian (G : WeightedGraph V) (α : ℝ) :
    (G.shiftedLaplacian α).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_shiftedLaplacian α)

/-- `α L + I` is strictly positive definite for all `α ≥ 0`. -/
theorem posDef_shiftedLaplacian (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) :
    (G.shiftedLaplacian α).PosDef := by
  unfold shiftedLaplacian
  exact Matrix.PosDef.posSemidef_add (G.posSemidef_laplacian.smul hα) Matrix.PosDef.one

/-- `α L + I` is invertible for all `α ≥ 0`. -/
theorem isUnit_shiftedLaplacian (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) :
    IsUnit (G.shiftedLaplacian α) :=
  (G.posDef_shiftedLaplacian hα).isUnit

/-- `(α L + I) *ᵥ 1 = 1`. -/
theorem shiftedLaplacian_mulVec_one (G : WeightedGraph V) (α : ℝ) :
    G.shiftedLaplacian α *ᵥ (1 : V → ℝ) = 1 := by
  unfold shiftedLaplacian
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, G.laplacian_mulVec_one, smul_zero, Matrix.one_mulVec,
    zero_add]

/-- Parametric forest matrix `Ω_α = (α L + I)⁻¹` (`main.tex:366`). -/
noncomputable def forestMatrix (G : WeightedGraph V) (α : ℝ) : Matrix V V ℝ :=
  (G.shiftedLaplacian α)⁻¹

/-- Expansion of `forestMatrix`. -/
theorem forestMatrix_eq (G : WeightedGraph V) (α : ℝ) :
    G.forestMatrix α = (G.shiftedLaplacian α)⁻¹ := by rfl

/-- `shiftedLaplacian * forestMatrix = 1` for `α ≥ 0`. -/
theorem shiftedLaplacian_mul_forestMatrix (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) :
    G.shiftedLaplacian α * G.forestMatrix α = 1 :=
  Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (G.isUnit_shiftedLaplacian hα))

/-- `forestMatrix * shiftedLaplacian = 1` for `α ≥ 0`. -/
theorem forestMatrix_mul_shiftedLaplacian (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) :
    G.forestMatrix α * G.shiftedLaplacian α = 1 :=
  Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp (G.isUnit_shiftedLaplacian hα))

/-- `forestMatrix G α` is symmetric. -/
theorem isSymm_forestMatrix (G : WeightedGraph V) (α : ℝ) :
    (G.forestMatrix α).IsSymm := by
  unfold forestMatrix
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (G.isSymm_shiftedLaplacian α).eq]

/-- `forestMatrix G α` is strictly positive definite for `α ≥ 0`. -/
theorem posDef_forestMatrix (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) :
    (G.forestMatrix α).PosDef :=
  (G.posDef_shiftedLaplacian hα).inv

/-- `Ω_α *ᵥ 1 = 1` (row sums equal `1`). -/
theorem forestMatrix_mulVec_one (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) :
    G.forestMatrix α *ᵥ (1 : V → ℝ) = 1 := by
  calc
    G.forestMatrix α *ᵥ (1 : V → ℝ)
        = G.forestMatrix α *ᵥ (G.shiftedLaplacian α *ᵥ 1) := by
            rw [G.shiftedLaplacian_mulVec_one]
    _ = (G.forestMatrix α * G.shiftedLaplacian α) *ᵥ 1 := by rw [Matrix.mulVec_mulVec]
    _ = 1 := by rw [G.forestMatrix_mul_shiftedLaplacian hα, Matrix.one_mulVec]

/-- Every row of `Ω_α` sums to `1`. -/
theorem sum_forestMatrix_row (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (u : V) :
    ∑ v : V, G.forestMatrix α u v = 1 := by
  have h := congr_fun (G.forestMatrix_mulVec_one hα) u
  simpa [Matrix.mulVec, dotProduct] using h

/-- Every column of `Ω_α` sums to `1`. -/
theorem sum_forestMatrix_col (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (v : V) :
    ∑ u : V, G.forestMatrix α u v = 1 := by
  simpa only [← (G.isSymm_forestMatrix α).apply] using G.sum_forestMatrix_row hα v

/-- Every entry of `Ω_α` is nonnegative (M-matrix inverse positivity). -/
theorem forestMatrix_entry_nonneg (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (u v : V) :
    0 ≤ G.forestMatrix α u v := by
  let e : V ≃ {x : V // x ∉ (∅ : Finset V)} :=
    { toFun := fun x ↦ ⟨x, Finset.notMem_empty x⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let col : {x : V // x ∉ (∅ : Finset V)} → ℝ := fun z ↦ G.forestMatrix α z.1 v
  have hmul : ∀ z : {x : V // x ∉ (∅ : Finset V)},
      0 ≤ ((α • G.laplacianSub ∅ + (1 : ℝ) • (1 : Matrix _ _ ℝ)) *ᵥ col) z := by
    intro z
    have heq : ((α • G.laplacianSub ∅ + (1 : ℝ) • (1 : Matrix _ _ ℝ)) *ᵥ col) z =
        (G.shiftedLaplacian α * G.forestMatrix α) z.1 v := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, one_mul,
        Matrix.mul_apply]
      unfold shiftedLaplacian
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, add_mul,
        Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      congr 1
      congr 1
      rw [Matrix.mulVec, dotProduct]
      refine Fintype.sum_equiv e.symm _ _ fun x ↦ ?_
      simp [e, col]
    rw [heq, G.shiftedLaplacian_mul_forestMatrix hα, Matrix.one_apply]
    split_ifs <;> norm_num
  exact G.shiftedLaplacianSub_mulVec_nonneg_imp ∅ hα zero_lt_one hmul (e u)

/-- Every diagonal entry of `Ω_α` is strictly positive. -/
theorem forestMatrix_diag_pos (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (u : V) :
    0 < G.forestMatrix α u u :=
  (G.posDef_forestMatrix hα).diag_pos

/-- Every diagonal entry of `Ω_α` is at most `1`. -/
theorem forestMatrix_diag_le_one (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (u : V) :
    G.forestMatrix α u u ≤ 1 := by
  calc
    G.forestMatrix α u u ≤ ∑ v : V, G.forestMatrix α u v :=
      Finset.single_le_sum (fun v _ ↦ G.forestMatrix_entry_nonneg hα u v) (Finset.mem_univ u)
    _ = 1 := G.sum_forestMatrix_row hα u

/-- **Definition 1** (`def:forest-dist-pair`, `eq:forest-dist-pair`, `main.tex:374-384`):
the parametric forest distance `ρ_α(u, v) = (e_u - e_v)ᵀ Ω_α (e_u - e_v)`. -/
noncomputable def forestDist (G : WeightedGraph V) (α : ℝ) (u v : V) : ℝ :=
  (Pi.single u (1 : ℝ) - Pi.single v 1) ⬝ᵥ
    (G.forestMatrix α *ᵥ (Pi.single u (1 : ℝ) - Pi.single v 1))

/-- Explicit entrywise expansion of forest distance (`eq:forest-dist-pair`, `main.tex:381`):
`ρ_α(u, v) = Ω_α[u, u] + Ω_α[v, v] - 2 Ω_α[u, v]`. -/
theorem forestDist_eq (G : WeightedGraph V) (α : ℝ) (u v : V) :
    G.forestDist α u v =
      G.forestMatrix α u u + G.forestMatrix α v v - 2 * G.forestMatrix α u v := by
  unfold forestDist
  simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, Matrix.mulVec_single,
    MulOpposite.op_one, one_smul, single_dotProduct, one_mul, Matrix.col_apply]
  have hsym : G.forestMatrix α v u = G.forestMatrix α u v := (G.isSymm_forestMatrix α).apply u v
  linarith

@[simp]
theorem forestDist_self (G : WeightedGraph V) (α : ℝ) (u : V) :
    G.forestDist α u u = 0 := by
  rw [forestDist_eq]; ring

/-- Forest distance is symmetric. -/
theorem forestDist_symm (G : WeightedGraph V) (α : ℝ) (u v : V) :
    G.forestDist α u v = G.forestDist α v u := by
  rw [forestDist_eq, forestDist_eq, (G.isSymm_forestMatrix α).apply u v]
  ring

/-- Forest distance is nonnegative for `α ≥ 0`. -/
theorem forestDist_nonneg (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) (u v : V) :
    0 ≤ G.forestDist α u v := by
  unfold forestDist
  have h := (G.posDef_forestMatrix hα).posSemidef.dotProduct_mulVec_nonneg
    (Pi.single u (1 : ℝ) - Pi.single v 1)
  simpa only [star_trivial] using h

/-- Forest distance between distinct vertices is strictly positive for `α ≥ 0`. -/
theorem forestDist_pos_of_ne (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α) {u v : V} (huv : u ≠ v) :
    0 < G.forestDist α u v := by
  unfold forestDist
  have hne : (Pi.single u (1 : ℝ) - Pi.single v 1 : V → ℝ) ≠ 0 := by
    intro h0
    have := congr_fun h0 u
    simp [huv] at this
  simpa [star_trivial] using (G.posDef_forestMatrix hα).dotProduct_mulVec_pos hne

/-- **Definition 2 (part 1)** (`forest-dist-vertex`, `main.tex:393-396`):
the forest farness `ρ(u) = ∑_{v ∈ V \ {u}} ρ(u, v)`. -/
noncomputable def forestFarness (G : WeightedGraph V) (α : ℝ) (u : V) : ℝ :=
  ∑ v ∈ Finset.univ.erase u, G.forestDist α u v

/-- Expansion of `forestFarness`. -/
theorem forestFarness_eq_sum_erase (G : WeightedGraph V) (α : ℝ) (u : V) :
    G.forestFarness α u = ∑ v ∈ Finset.univ.erase u, G.forestDist α u v := by rfl

/-- **Definition 2 (part 2)** (`forest-dist-vertex`, `main.tex:397-399`):
the forest distance closeness centrality `f_α(u) = n / ρ(u)`. -/
noncomputable def forestCloseness (G : WeightedGraph V) (α : ℝ) (u : V) : ℝ :=
  (Fintype.card V : ℝ) / G.forestFarness α u

/-- Expansion of `forestCloseness`. -/
theorem forestCloseness_eq (G : WeightedGraph V) (α : ℝ) (u : V) :
    G.forestCloseness α u = (Fintype.card V : ℝ) / G.forestFarness α u := by rfl

/-- Forest farness sums over all vertices because `ρ(u, u) = 0`. -/
theorem forestFarness_eq_sum_univ (G : WeightedGraph V) (α : ℝ) (u : V) :
    G.forestFarness α u = ∑ v : V, G.forestDist α u v := by
  unfold forestFarness
  rw [← Finset.add_sum_erase Finset.univ (fun v ↦ G.forestDist α u v) (Finset.mem_univ u),
    G.forestDist_self, zero_add]

/-- **Equation (4.1)** (`eq-fdistu-tr`, `main.tex:571-577`):
`ρ(v) = n * Ω[v, v] + tr(Ω) - 2`. -/
theorem forestFarness_eq_card_mul_diag_add_trace_sub_two (G : WeightedGraph V) {α : ℝ}
    (hα : 0 ≤ α) (u : V) :
    G.forestFarness α u =
      (Fintype.card V : ℝ) * G.forestMatrix α u u + (G.forestMatrix α).trace - 2 := by
  rw [forestFarness_eq_sum_univ]
  simp_rw [forestDist_eq]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, G.sum_forestMatrix_row hα u, mul_one]
  simp only [Matrix.trace, Matrix.diag_apply]

/-- Forest farness is strictly positive whenever `|V| ≥ 2`. -/
theorem forestFarness_pos (G : WeightedGraph V) {α : ℝ} (hα : 0 ≤ α)
    (hcard : 2 ≤ Fintype.card V) (u : V) :
    0 < G.forestFarness α u := by
  have hex : ∃ v : V, v ≠ u := by
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    exact exists_ne u
  obtain ⟨v, hv⟩ := hex
  rw [forestFarness_eq_sum_univ]
  exact lt_of_lt_of_le (G.forestDist_pos_of_ne hα hv.symm)
    (Finset.single_le_sum (fun w _ ↦ G.forestDist_nonneg hα u w) (Finset.mem_univ v))

/-! ### 4. Effective Resistance, Moore–Penrose Pseudoinverse, and Electrical Closeness -/

/-- Effective resistance `r(u, v) = L†[u, u] + L†[v, v] - 2 L†[u, v]` (`eq:eff-res`,
`main.tex:429`) defined via the canonical Moore–Penrose pseudoinverse `Matrix.pinv`. -/
noncomputable def effRes (G : WeightedGraph V) (u v : V) : ℝ :=
  G.laplacian.pinv u u + G.laplacian.pinv v v - 2 * G.laplacian.pinv u v

omit [DecidableEq V] in
/-- Expansion of `effRes`. -/
theorem effRes_eq (G : WeightedGraph V) (u v : V) :
    G.effRes u v = G.laplacian.pinv u u + G.laplacian.pinv v v - 2 * G.laplacian.pinv u v := by
  rfl

/-- Electrical farness `∑_{v ∈ V \ {u}} r(u, v)` (`main.tex:433-436`). -/
noncomputable def electricalFarness (G : WeightedGraph V) (u : V) : ℝ :=
  ∑ v ∈ Finset.univ.erase u, G.effRes u v

/-- Expansion of `electricalFarness`. -/
theorem electricalFarness_eq_sum_erase (G : WeightedGraph V) (u : V) :
    G.electricalFarness u = ∑ v ∈ Finset.univ.erase u, G.effRes u v := by rfl

/-- Electrical closeness `|V| / electricalFarness G u` (`main.tex:433-436`). -/
noncomputable def electricalCloseness (G : WeightedGraph V) (u : V) : ℝ :=
  (Fintype.card V : ℝ) / G.electricalFarness u

/-- Expansion of `electricalCloseness`. -/
theorem electricalCloseness_eq (G : WeightedGraph V) (u : V) :
    G.electricalCloseness u = (Fintype.card V : ℝ) / G.electricalFarness u := by rfl

omit [DecidableEq V] in
/-- `G.laplacian.pinv` is symmetric. -/
theorem isSymm_laplacian_pinv (G : WeightedGraph V) :
    G.laplacian.pinv.IsSymm := by
  have h := Matrix.pinv_conjTranspose G.laplacian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, G.isSymm_laplacian.eq,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h.symm

end DecidableFinite

end FiniteGraph

/-- Centering projection `P = I - (1 / n) J` orthogonal to the all-ones vector. -/
noncomputable def centeringProj (V : Type*) [Fintype V] [DecidableEq V] : Matrix V V ℝ :=
  (1 : Matrix V V ℝ) - ((Fintype.card V : ℝ)⁻¹) • Matrix.of (fun _ _ : V ↦ (1 : ℝ))

section CenteringProj

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Entrywise formula for `centeringProj`. -/
theorem centeringProj_apply (u v : V) :
    centeringProj V u v = (if u = v then 1 else 0) - (Fintype.card V : ℝ)⁻¹ := by
  unfold centeringProj
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, mul_one]

/-- `centeringProj V` is symmetric. -/
theorem isSymm_centeringProj : (centeringProj V).IsSymm := by
  ext u v
  rw [Matrix.transpose_apply, centeringProj_apply, centeringProj_apply]
  by_cases h : u = v <;> simp [h, eq_comm]

/-- `centeringProj V` is Hermitian. -/
theorem isHermitian_centeringProj : (centeringProj V).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr isSymm_centeringProj

/-- `centeringProj V` annihilates the all-ones vector when `V` is nonempty. -/
theorem centeringProj_mulVec_one [Nonempty V] :
    centeringProj V *ᵥ (1 : V → ℝ) = 0 := by
  ext u
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
  simp_rw [centeringProj_apply, Pi.one_apply, mul_one, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hn]
  ring

/-- `centeringProj V` is idempotent when `V` is nonempty. -/
theorem centeringProj_mul_self [Nonempty V] :
    centeringProj V * centeringProj V = centeringProj V := by
  ext u v
  rw [Matrix.mul_apply]
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [centeringProj_apply]
  have h1 : ∀ w : V, ((if u = w then (1 : ℝ) else 0) - (Fintype.card V : ℝ)⁻¹) *
      ((if w = v then 1 else 0) - (Fintype.card V : ℝ)⁻¹) =
      (if u = w then (if w = v then 1 else 0) else 0) -
      (if u = w then (Fintype.card V : ℝ)⁻¹ else 0) -
      (if w = v then (Fintype.card V : ℝ)⁻¹ else 0) +
      (Fintype.card V : ℝ)⁻¹ * (Fintype.card V : ℝ)⁻¹ := by
    intro w; split_ifs <;> ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp [hn]
  ring

/-- `G.laplacian * centeringProj V = G.laplacian`. -/
theorem laplacian_mul_centeringProj (G : WeightedGraph V) :
    G.laplacian * centeringProj V = G.laplacian := by
  ext u v
  rw [Matrix.mul_apply]
  simp_rw [centeringProj_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul, G.sum_laplacian_row u,
    zero_mul, sub_zero]

/-- `centeringProj V * G.laplacian = G.laplacian`. -/
theorem centeringProj_mul_laplacian (G : WeightedGraph V) :
    centeringProj V * G.laplacian = G.laplacian := by
  calc
    centeringProj V * G.laplacian = (G.laplacianᵀ * (centeringProj V)ᵀ)ᵀ := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
    _ = (G.laplacian * centeringProj V)ᵀ := by
      rw [G.isSymm_laplacian.eq, isSymm_centeringProj.eq]
    _ = G.laplacian := by
      rw [G.laplacian_mul_centeringProj, G.isSymm_laplacian.eq]

end CenteringProj

/-! ### 5. Augmented Graph `G_⋆` and Group Forest Closeness -/

/-- The augmented graph `G_⋆ = G_{⋆, α}` (`main.tex:520-528`) on `Option V`, where `none` is the
universal pivot vertex `u⋆` connected to every `some v` with weight `1`, and edges of `G` have
weight multiplied by `α`. -/
def augmentedGraph (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α) : WeightedGraph (Option V) where
  weight x y :=
    match x, y with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some u, some v => α * G.weight u v
  weight_nonneg x y := by
    cases x <;> cases y
    · exact le_rfl
    · exact zero_le_one
    · exact zero_le_one
    · exact mul_nonneg hα (G.weight_nonneg _ _)
  weight_symm x y := by
    cases x <;> cases y <;> simp [G.weight_symm]
  weight_self x := by
    cases x
    · rfl
    · simp [G.weight_self]

@[simp]
theorem augmentedGraph_weight_none_none (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α) :
    (G.augmentedGraph α hα).weight none none = 0 := by rfl

@[simp]
theorem augmentedGraph_weight_none_some (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α) (v : V) :
    (G.augmentedGraph α hα).weight none (some v) = 1 := by rfl

@[simp]
theorem augmentedGraph_weight_some_none (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α) (v : V) :
    (G.augmentedGraph α hα).weight (some v) none = 1 := by rfl

@[simp]
theorem augmentedGraph_weight_some_some (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α) (u v : V) :
    (G.augmentedGraph α hα).weight (some u) (some v) = α * G.weight u v := by rfl

/-- The universal vertex `none` is adjacent to every original vertex `some v` in `G_⋆`. -/
theorem augmentedGraph_adj_pivot (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α) (v : V) :
    (G.augmentedGraph α hα).supportGraph.Adj none (some v) := by
  simp [supportGraph_adj]

/-- `G_⋆` is always connected (even when `G` is disconnected or empty!). -/
theorem augmentedGraph_connected (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α) :
    (G.augmentedGraph α hα).supportGraph.Connected := by
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  have hreach_none : ∀ z : Option V, (G.augmentedGraph α hα).supportGraph.Reachable none z := by
    intro z
    cases z with
    | none => exact SimpleGraph.Reachable.refl none
    | some v => exact (G.augmentedGraph_adj_pivot α hα v).reachable
  exact (hreach_none x).symm.trans (hreach_none y)

/-- Distance in `G_⋆` from the universal pivot `none` to any `some v` is `1` (eccentricity `1`,
`main.tex:591`). -/
theorem augmentedGraph_dist_pivot (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α) (v : V) :
    (G.augmentedGraph α hα).supportGraph.dist none (some v) = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr (G.augmentedGraph_adj_pivot α hα v)

/-- Distance in `G_⋆` between any two vertices is at most `2` (diameter `≤ 2`, `main.tex:662`). -/
theorem augmentedGraph_dist_le_two (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α) (x y : Option V) :
    (G.augmentedGraph α hα).supportGraph.dist x y ≤ 2 := by
  have h1 : (G.augmentedGraph α hα).supportGraph.dist x none ≤ 1 := by
    cases x with
    | none => simp
    | some u => rw [SimpleGraph.dist_comm, G.augmentedGraph_dist_pivot]
  have h2 : (G.augmentedGraph α hα).supportGraph.dist none y ≤ 1 := by
    cases y with
    | none => simp
    | some v => rw [G.augmentedGraph_dist_pivot]
  have htri := SimpleGraph.Connected.dist_triangle (G.augmentedGraph_connected α hα)
    (u := x) (v := none) (w := y)
  omega

section AugmentedFinite

variable [Fintype V]

/-- Weighted degree of the universal pivot `none` in `G_⋆` is `n = |V|`. -/
theorem augmentedGraph_weightedDegree_none (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α) :
    (G.augmentedGraph α hα).weightedDegree none = (Fintype.card V : ℝ) := by
  unfold weightedDegree
  rw [Fintype.sum_option]
  simp

/-- Weighted degree of an original vertex `some v` in `G_⋆` is `α * deg_G(v) + 1`. -/
theorem augmentedGraph_weightedDegree_some (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α) (v : V) :
    (G.augmentedGraph α hα).weightedDegree (some v) = α * G.weightedDegree v + 1 := by
  unfold weightedDegree
  rw [Fintype.sum_option]
  simp [← Finset.mul_sum, add_comm]

/-- Volume of `G_⋆` is `α * vol(G) + 2n` (`main.tex:1274`). -/
theorem augmentedGraph_volume (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α) :
    (G.augmentedGraph α hα).volume = α * G.volume + 2 * (Fintype.card V : ℝ) := by
  unfold volume
  rw [Fintype.sum_option, augmentedGraph_weightedDegree_none]
  simp_rw [augmentedGraph_weightedDegree_some]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  ring

/-- Block entries of `L_⋆`: top-left entry is `n`. -/
theorem augmentedGraph_laplacian_none_none (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α) :
    (G.augmentedGraph α hα).laplacian none none = (Fintype.card V : ℝ) := by
  rw [laplacian_apply_self, augmentedGraph_weightedDegree_none]

/-- Block entries of `L_⋆`: off-diagonal pivot entries are `-1`. -/
theorem augmentedGraph_laplacian_none_some (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α) (v : V) :
    (G.augmentedGraph α hα).laplacian none (some v) = -1 := by
  rw [laplacian_apply_of_ne _ (by simp), augmentedGraph_weight_none_some]

/-- Block entries of `L_⋆`: off-diagonal pivot entries are `-1`. -/
theorem augmentedGraph_laplacian_some_none (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α) (v : V) :
    (G.augmentedGraph α hα).laplacian (some v) none = -1 := by
  rw [laplacian_apply_of_ne _ (by simp), augmentedGraph_weight_some_none]

/-- Block entries of `L_⋆`: the `V × V` block equals `α L + I` (`main.tex:546-548`). -/
theorem augmentedGraph_laplacian_some_some [DecidableEq V] (G : WeightedGraph V) (α : ℝ)
    (hα : 0 ≤ α) (u v : V) :
    (G.augmentedGraph α hα).laplacian (some u) (some v) = G.shiftedLaplacian α u v := by
  rw [laplacian_apply, augmentedGraph_weightedDegree_some, augmentedGraph_weight_some_some]
  unfold shiftedLaplacian
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, laplacian_apply, Matrix.one_apply]
  by_cases h : u = v
  · subst h; simp; ring
  · simp [h]

section GroupForest

variable [DecidableEq V]

/-- Principal submatrix `(L_⋆)_{-S}` obtained by deleting rows and columns in `S ⊆ V`
(`main.tex:762-765`). -/
noncomputable def groupLaplacianSub (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α) (S : Finset V) :
    Matrix {x : Option V // x ∉ S.image some} {x : Option V // x ∉ S.image some} ℝ :=
  (G.augmentedGraph α hα).laplacianSub (S.image some)

/-- Expansion of `groupLaplacianSub`. -/
theorem groupLaplacianSub_eq (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α) (S : Finset V) :
    G.groupLaplacianSub α hα S = (G.augmentedGraph α hα).laplacianSub (S.image some) := by rfl

/-- `(L_⋆)_{-S}` is strictly positive definite for every nonempty `S ⊆ V`. -/
theorem posDef_groupLaplacianSub (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α)
    {S : Finset V} (hS : S.Nonempty) :
    (G.groupLaplacianSub α hα S).PosDef :=
  (G.augmentedGraph α hα).posDef_laplacianSub (G.augmentedGraph_connected α hα) (hS.image some)

/-- `(L_⋆)_{-S}` is invertible for every nonempty `S ⊆ V`. -/
theorem isUnit_groupLaplacianSub (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α)
    {S : Finset V} (hS : S.Nonempty) :
    IsUnit (G.groupLaplacianSub α hα S) :=
  (G.posDef_groupLaplacianSub α hα hS).isUnit

/-- **Group forest farness** (`main.tex:762`): `ρ(S) = tr((L_⋆)_{-S}⁻¹)`. -/
noncomputable def groupForestFarness (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α)
    (S : Finset V) : ℝ :=
  (G.groupLaplacianSub α hα S)⁻¹.trace

/-- Expansion of `groupForestFarness`. -/
theorem groupForestFarness_eq_trace (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α) (S : Finset V) :
    G.groupForestFarness α hα S = (G.groupLaplacianSub α hα S)⁻¹.trace := by rfl

/-- **Group forest closeness** (`main.tex:755`): `f_α(S) = 1 / ρ(S)`. -/
noncomputable def groupForestCloseness (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α)
    (S : Finset V) : ℝ :=
  1 / G.groupForestFarness α hα S

/-- Expansion of `groupForestCloseness`. -/
theorem groupForestCloseness_eq (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α) (S : Finset V) :
    G.groupForestCloseness α hα S = 1 / G.groupForestFarness α hα S := by rfl

/-- Group forest farness is strictly positive for every nonempty `S ⊆ V` (since
`none ∉ S.image some` contributes a strictly positive diagonal entry to the inverse). -/
theorem groupForestFarness_pos (G : WeightedGraph V) (α : ℝ) (hα : 0 ≤ α)
    {S : Finset V} (hS : S.Nonempty) :
    0 < G.groupForestFarness α hα S := by
  have hpd : ((G.groupLaplacianSub α hα S)⁻¹).PosDef := (G.posDef_groupLaplacianSub α hα hS).inv
  have hdiag_pos : ∀ x : {x : Option V // x ∉ S.image some},
      0 < (G.groupLaplacianSub α hα S)⁻¹ x x := fun _ ↦ hpd.diag_pos
  have hnone : (none : Option V) ∉ S.image some := by simp
  unfold groupForestFarness
  simp only [Matrix.trace, Matrix.diag_apply]
  exact lt_of_lt_of_le (hdiag_pos ⟨none, hnone⟩)
    (Finset.single_le_sum (fun x _ ↦ (hdiag_pos x).le)
      (Finset.mem_univ (⟨none, hnone⟩ : {x : Option V // x ∉ S.image some})))

end GroupForest

end AugmentedFinite

end WeightedGraph

end Papers.arxiv_2101_06192
