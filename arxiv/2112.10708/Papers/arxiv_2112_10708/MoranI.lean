module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moon Duchin, James M. Murphy, Thomas
   Weighill, "Measuring Segregation via Analysis on Graphs", arXiv:2112.10708,
   https://arxiv.org/abs/2112.10708, DOI: https://doi.org/10.1137/21m1466773. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.Statistics.LinearModel.SimpleOLS
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Data.Real.Sign

/-!
# Moran's $I$, Achievable Ranges, Scatter-Plot Regression, Permutation Null, and Local LISA

Foundational matrix-algebraic and graph-theoretic definitions and identities for Moran's spatial
autocorrelation index $\mathcal{I}(v; W)$, its achievable range $\mathcal{I}(X; W)$ over the
mean-zero subspace $X = \mathbf{1}^\perp$, Anselin's scatter-plot ordinary least squares identity
for row-stochastic weight matrices, Moran's $-1 / (n - 1)$ permutation null-model expectation, and
Anselin's local Moran's $\mathcal{I}_i$ and local weight-matrix discrepancy $D_i$, formalizing
Section 2 and Section 5.2 of Moon Duchin, James M. Murphy, and Thomas Weighill,
*Measuring Segregation via Analysis on Graphs* (`arXiv:2112.10708`,
`arXiv.tex`) under standard Lean axioms.

## Main declarations

- **Weight-matrix degrees, total weight, average degree, and mean-zero subspace**:
  `moranDegree`, `moranDegree_def`, `moranDegree_apply`, `moranDegree_nonneg`,
  `moranDegree_of_nonneg`, `moranDegree_of_mem_rowStochastic`, `moranDegree_adjMatrix`,
  `moranDegree_lapMatrix`, `moranTotalWeight`, `moranTotalWeight_def`,
  `moranTotalWeight_eq_sum_moranDegree`, `moranTotalWeight_nonneg`, `moranTotalWeight_eq_zero_iff`,
  `moranTotalWeight_pos_iff`, `moranTotalWeight_smul`, `moranTotalWeight_neg`,
  `moranTotalWeight_transpose`, `moranTotalWeight_of_nonneg`,
  `moranTotalWeight_of_mem_rowStochastic`, `moranTotalWeight_of_mem_doublyStochastic`,
  `moranTotalWeight_adjMatrix`, `moranTotalWeight_lapMatrix`, `moranAvgDegree`,
  `moranAvgDegree_def`, `moranAvgDegree_eq_sampleMean_moranDegree`, `moranAvgDegree_pos_iff`,
  `moranAvgDegree_of_mem_rowStochastic`, `moranAvgDegree_adjMatrix`, `moranAvgDegree_lapMatrix`,
  `meanZeroSubspace`, `mem_meanZeroSubspace_iff`, `mem_meanZeroSubspace_iff_dotProduct_one`,
  `mem_meanZeroSubspace_iff_sampleMean_eq_zero`, `centerVec_mem_meanZeroSubspace`,
  `centeringProj_mulVec_eq_centerVec`, `centeringProj_mulVec_mem_meanZeroSubspace`,
  `range_toLin'_centeringProj_eq_meanZeroSubspace`, `finrank_meanZeroSubspace`.
- **Moran's $\mathcal{I}$, achievable range, rescaling, and negative-scalar witness**:
  `moranI`, `moranI_def`, `moranI_eq_sum`, `moranI_eq_centeringProj`,
  `moranI_eq_div_moranAvgDegree_mul_rayleighQuotient`, `moranI_of_mem_meanZeroSubspace`,
  `moranI_transpose`, `dotProduct_symmPart_mulVec`, `moranTotalWeight_symmPart_of_nonneg`,
  `moranI_symmPart_of_nonneg`, `moranI_of_mem_rowStochastic`, `moranRange`, `moranRange_def`,
  `mem_moranRange_iff`, `mem_moranRange_iff_exists_centerVec_ne_zero`, `moranI_mem_moranRange`,
  `moranRange_nonempty`, `moranRange_smul_of_pos`, `moranI_centerVec`, `moranI_centeringProj`,
  `moranI_add_const`, `moranI_smul_right`, `moranI_smul_left`, `moranI_smul_left_of_pos`,
  `moranI_neg_left`, `moranI_smul_left_neg_counterexample`.
- **Pair/edge ratio, OLS scatter-plot, permutation null, local LISA, and witnesses**:
  `moranI_eq_pair_avg_div_sampleVariance`, `moranI_adjMatrix_eq_edge_avg_div_sampleVariance`,
  `moranI_rowStochastic_eq_sum_sub_mean_self`, `moranI_rowStochastic_eq_sum_sub_mean_lag`,
  `moranI_eq_olsSlope_mulVec`, `mean_perm_moranI_eq_neg_inv_card_sub_one`, `localMoranI`,
  `localMoranI_def`, `sum_localMoranI_eq_moranI`, `localMoranI_smul_left_of_pos`,
  `localMoranDiscrepancy`, `localMoranDiscrepancy_def`, `localMoranDiscrepancy_nonneg`,
  `localMoranDiscrepancy_symm`, `localMoranDiscrepancy_self`,
  `localMoranDiscrepancy_smul_pos_eq_zero`, `mem_meanZeroSubspace_fin_two`,
  `one_notMem_meanZeroSubspace_fin_two`, `moranI_top_fin_two`, `moranRange_top_fin_two`,
  `moranI_pathGraph_four_checkerboard`, `moranI_pathGraph_four_clustered`,
  `moranI_cycleGraph_four_checkerboard`, `moranI_cycleGraph_four_clustered`.

## Source correspondence

Corresponds to `arXiv.tex` (`arXiv:2112.10708`):
- Section 2.1 (`\label{sec:Defs}`, `\label{defn:I}`, `\label{rem:proj}`,
  `\label{rmk:pairs-v-single}`, lines 158–223): `moranDegree`, `moranTotalWeight`,
  `moranAvgDegree`, `meanZeroSubspace`, `moranI`, `moranRange`, rescaling laws,
  `moranI_smul_left_neg_counterexample`, and pair/edge ratios.
- Section 2.2 (`\label{sec:scatter}`, lines 227–259): `moranI_rowStochastic_eq_sum_sub_mean_self`,
  `moranI_rowStochastic_eq_sum_sub_mean_lag`, `moranI_eq_olsSlope_mulVec`.
- Section 2.3 (`\label{subsec:LitReview}`, line 275): `mean_perm_moranI_eq_neg_inv_card_sub_one`.
- Section 5.2 (lines 805–812): `localMoranI`, `sum_localMoranI_eq_moranI`, `localMoranDiscrepancy`,
  `localMoranDiscrepancy_smul_pos_eq_zero`.
-/
@[expose] public section

namespace Papers.arxiv_2112_10708

open Matrix SimpleGraph
open scoped Matrix

/-! ### 1. Weight-Matrix Degrees, Total Weight, Average Degree, and Mean-Zero Subspace -/

section MoranWeights
variable {V : Type*} [Fintype V]
/-- The $W$-degree $d_i = \sum_j |W_{ij}|$ of node `i` with respect to a weight matrix `W`. -/
noncomputable def moranDegree (W : Matrix V V ℝ) (i : V) : ℝ := ∑ j : V, |W i j|
lemma moranDegree_def (W : Matrix V V ℝ) : moranDegree W = fun i ↦ ∑ j : V, |W i j| := rfl
@[simp, grind =] lemma moranDegree_apply (W : Matrix V V ℝ) (i : V) :
    moranDegree W i = ∑ j : V, |W i j| := rfl
/-- Every $W$-degree is nonnegative. -/
theorem moranDegree_nonneg (W : Matrix V V ℝ) (i : V) : 0 ≤ moranDegree W i :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
/-- For an entrywise nonnegative matrix `W`, `moranDegree W i` equals the $i$-th row sum. -/
theorem moranDegree_of_nonneg {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j) (i : V) :
    moranDegree W i = ∑ j : V, W i j :=
  Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hW i j)
/-- Every row-stochastic matrix has $W$-degree `1` at every vertex. -/
theorem moranDegree_of_mem_rowStochastic [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W ∈ rowStochastic ℝ V) (i : V) : moranDegree W i = 1 := by
  rw [moranDegree_of_nonneg (fun _ _ ↦ nonneg_of_mem_rowStochastic hW) i,
    sum_row_of_mem_rowStochastic hW i]
/-- Total absolute weight $w = \sum_{i, j} |W_{ij}|$ of a weight matrix `W`. -/
noncomputable def moranTotalWeight (W : Matrix V V ℝ) : ℝ := ∑ i : V, ∑ j : V, |W i j|
lemma moranTotalWeight_def (W : Matrix V V ℝ) :
    moranTotalWeight W = ∑ i : V, ∑ j : V, |W i j| := rfl
/-- Total absolute weight equals the sum of vertex $W$-degrees. -/
theorem moranTotalWeight_eq_sum_moranDegree (W : Matrix V V ℝ) :
    moranTotalWeight W = ∑ i : V, moranDegree W i := rfl
@[simp, grind =] lemma moranTotalWeight_zero : moranTotalWeight (0 : Matrix V V ℝ) = 0 := by
  simp [moranTotalWeight_def]
/-- Total absolute weight is always nonnegative. -/
theorem moranTotalWeight_nonneg (W : Matrix V V ℝ) : 0 ≤ moranTotalWeight W :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
/-- `moranTotalWeight W = 0` holds if and only if `W = 0`. -/
@[simp, grind =]
theorem moranTotalWeight_eq_zero_iff (W : Matrix V V ℝ) : moranTotalWeight W = 0 ↔ W = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hrow : ∀ i : V, ∑ j : V, |W i j| = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).mp h i (Finset.mem_univ i)
  ext i j
  exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp
    (hrow i) j (Finset.mem_univ j))
/-- `0 < moranTotalWeight W` holds if and only if `W ≠ 0`. -/
theorem moranTotalWeight_pos_iff (W : Matrix V V ℝ) : 0 < moranTotalWeight W ↔ W ≠ 0 := by
  rw [(moranTotalWeight_nonneg W).lt_iff_ne', ne_eq, moranTotalWeight_eq_zero_iff]
/-- Absolute-homogeneity of `Matrix.moranTotalWeight` under scalar multiplication. -/
theorem moranTotalWeight_smul (α : ℝ) (W : Matrix V V ℝ) :
    moranTotalWeight (α • W) = |α| * moranTotalWeight W := by
  rw [moranTotalWeight_def, moranTotalWeight_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
@[simp, grind =] theorem moranTotalWeight_neg (W : Matrix V V ℝ) :
    moranTotalWeight (-W) = moranTotalWeight W := by simpa using moranTotalWeight_smul (-1) W
@[simp, grind =] theorem moranTotalWeight_transpose (W : Matrix V V ℝ) :
    moranTotalWeight Wᵀ = moranTotalWeight W := by
  simpa only [moranTotalWeight_def, transpose_apply] using Finset.sum_comm
/-- For an entrywise nonnegative matrix `W`, `moranTotalWeight W` equals the sum of all entries. -/
theorem moranTotalWeight_of_nonneg {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j) :
    moranTotalWeight W = ∑ i : V, ∑ j : V, W i j := by
  simp_rw [moranTotalWeight_eq_sum_moranDegree, moranDegree_of_nonneg hW]
/-- Every row-stochastic matrix on `V` has total weight `Fintype.card V`. -/
theorem moranTotalWeight_of_mem_rowStochastic [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W ∈ rowStochastic ℝ V) : moranTotalWeight W = (Fintype.card V : ℝ) := by
  rw [moranTotalWeight_eq_sum_moranDegree]; simp_rw [moranDegree_of_mem_rowStochastic hW]; simp
/-- Every doubly stochastic matrix on `V` has total weight `Fintype.card V`. -/
theorem moranTotalWeight_of_mem_doublyStochastic [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W ∈ doublyStochastic ℝ V) : moranTotalWeight W = (Fintype.card V : ℝ) :=
  moranTotalWeight_of_mem_rowStochastic
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hW).1
/-- Average $W$-degree $\bar{d} = w / |V|$ of a weight matrix `W`. -/
noncomputable def moranAvgDegree (W : Matrix V V ℝ) : ℝ :=
  moranTotalWeight W / (Fintype.card V : ℝ)
lemma moranAvgDegree_def (W : Matrix V V ℝ) :
    moranAvgDegree W = moranTotalWeight W / (Fintype.card V : ℝ) := rfl
@[simp, grind =] lemma moranAvgDegree_zero : moranAvgDegree (0 : Matrix V V ℝ) = 0 := by
  simp [moranAvgDegree_def]
/-- Nonnegativity of `Matrix.moranAvgDegree`. -/
theorem moranAvgDegree_nonneg (W : Matrix V V ℝ) : 0 ≤ moranAvgDegree W :=
  div_nonneg (moranTotalWeight_nonneg W) (Nat.cast_nonneg _)
/-- The average $W$-degree equals the empirical mean of the vertex $W$-degrees. -/
theorem moranAvgDegree_eq_sampleMean_moranDegree (W : Matrix V V ℝ) :
    moranAvgDegree W = ProbabilityTheory.sampleMean (moranDegree W) := by
  rw [moranAvgDegree_def, moranTotalWeight_eq_sum_moranDegree, ProbabilityTheory.sampleMean_apply]
/-- `0 < moranAvgDegree W` holds if and only if `W ≠ 0`. -/
theorem moranAvgDegree_pos_iff (W : Matrix V V ℝ) : 0 < moranAvgDegree W ↔ W ≠ 0 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Subsingleton.elim W 0]
  · rw [moranAvgDegree_def, div_pos_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos),
      moranTotalWeight_pos_iff]
/-- On any nonempty vertex type, a row-stochastic matrix has average $W$-degree `1`. -/
theorem moranAvgDegree_of_mem_rowStochastic [DecidableEq V] [Nonempty V] {W : Matrix V V ℝ}
    (hW : W ∈ rowStochastic ℝ V) : moranAvgDegree W = 1 := by
  rw [moranAvgDegree_def, moranTotalWeight_of_mem_rowStochastic hW,
    div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
end MoranWeights

section GraphMoranWeights
variable {V : Type*} [Fintype V]
/-- For `G.adjMatrix ℝ`, `moranDegree` recovers `(G.degree i : ℝ)`. -/
theorem moranDegree_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    moranDegree (G.adjMatrix ℝ) i = (G.degree i : ℝ) := by
  have hnn : ∀ u v : V, 0 ≤ G.adjMatrix ℝ u v := fun u v ↦ by
    rw [adjMatrix_apply]; split_ifs <;> norm_num
  rw [moranDegree_of_nonneg hnn i, G.degree_eq_sum_if_adj]
  exact Finset.sum_congr rfl fun j _ ↦ adjMatrix_apply G i j
/-- For the combinatorial Laplacian `G.lapMatrix ℝ`, `moranDegree` equals `2 * G.degree i`. -/
theorem moranDegree_lapMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    moranDegree (G.lapMatrix ℝ) i = 2 * (G.degree i : ℝ) := by
  rw [moranDegree_apply]
  have hentry : ∀ j : V, |G.lapMatrix ℝ i j| =
      (if j = i then (G.degree i : ℝ) else 0) + (if G.Adj i j then (1 : ℝ) else 0) := fun j ↦ by
    simp only [lapMatrix, degMatrix, Matrix.sub_apply, Matrix.diagonal_apply, adjMatrix_apply]
    by_cases hji : j = i
    · subst hji; have hdeg : (0 : ℝ) ≤ (G.degree j : ℝ) := Nat.cast_nonneg _
      simp [abs_of_nonneg hdeg]
    · have hij : i ≠ j := Ne.symm hji
      simp only [hij, hji, ↓reduceIte, zero_sub, zero_add]; split_ifs <;> norm_num
  simp_rw [hentry]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i),
    ← G.degree_eq_sum_if_adj]; ring
/-- The total absolute weight of `G.adjMatrix ℝ` equals `2 * G.edgeFinset.card`. -/
theorem moranTotalWeight_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    moranTotalWeight (G.adjMatrix ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
  simp_rw [moranTotalWeight_eq_sum_moranDegree, moranDegree_adjMatrix G, ← Nat.cast_sum,
    G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
/-- The total absolute weight of `G.lapMatrix ℝ` equals `4 * G.edgeFinset.card`. -/
theorem moranTotalWeight_lapMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    moranTotalWeight (G.lapMatrix ℝ) = 4 * (G.edgeFinset.card : ℝ) := by
  simp_rw [moranTotalWeight_eq_sum_moranDegree, moranDegree_lapMatrix G, ← Finset.mul_sum,
    ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges]; push_cast; ring
/-- The average $A$-degree of `G.adjMatrix ℝ` equals `2 * |E(G)| / |V|`. -/
theorem moranAvgDegree_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    moranAvgDegree (G.adjMatrix ℝ) =
      2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by
  rw [moranAvgDegree_def, moranTotalWeight_adjMatrix G]
/-- The average $L$-degree of `G.lapMatrix ℝ` equals `4 * |E(G)| / |V|`. -/
theorem moranAvgDegree_lapMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    moranAvgDegree (G.lapMatrix ℝ) =
      4 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by
  rw [moranAvgDegree_def, moranTotalWeight_lapMatrix G]
end GraphMoranWeights

/-- The mean-zero subspace $X = \{x \in \mathbb{R}^V : \sum_{i \in V} x_i = 0\} = \mathbf{1}^\perp$.
-/
def meanZeroSubspace (V : Type*) [Fintype V] : Submodule ℝ (V → ℝ) where
  carrier := {x | ∑ i : V, x i = 0}
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    simp_rw [Pi.add_apply]; rw [Finset.sum_add_distrib, hx, hy, add_zero]
  zero_mem' := by simp
  smul_mem' c {x} hx := by
    rw [Set.mem_ofPred_eq] at hx ⊢
    simp_rw [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx, mul_zero]
section MeanZeroSubspace
variable {V : Type*} [Fintype V]
@[simp, grind =] theorem mem_meanZeroSubspace_iff {x : V → ℝ} :
    x ∈ meanZeroSubspace V ↔ ∑ i : V, x i = 0 := Iff.rfl
/-- Orthogonality characterization `x ∈ meanZeroSubspace V ↔ x ⬝ᵥ 1 = 0`. -/
theorem mem_meanZeroSubspace_iff_dotProduct_one {x : V → ℝ} :
    x ∈ meanZeroSubspace V ↔ x ⬝ᵥ 1 = 0 := by simp [dotProduct]
/-- Empirical-mean characterization `x ∈ meanZeroSubspace V ↔ sampleMean x = 0`. -/
theorem mem_meanZeroSubspace_iff_sampleMean_eq_zero {x : V → ℝ} :
    x ∈ meanZeroSubspace V ↔ ProbabilityTheory.sampleMean x = 0 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [ProbabilityTheory.sampleMean_apply, div_eq_zero_iff, hcard]
/-- Centering any vector `v : V → ℝ` lands in `Matrix.meanZeroSubspace V`. -/
theorem centerVec_mem_meanZeroSubspace (v : V → ℝ) :
    ProbabilityTheory.centerVec v ∈ meanZeroSubspace V := ProbabilityTheory.sum_centerVec v
/-- `ProbabilityTheory.centerVec` fixes every vector in `Matrix.meanZeroSubspace V`. -/
theorem centerVec_eq_self_of_mem_meanZeroSubspace {x : V → ℝ} (hx : x ∈ meanZeroSubspace V) :
    ProbabilityTheory.centerVec x = x := by
  ext i
  rw [ProbabilityTheory.centerVec_apply, mem_meanZeroSubspace_iff_sampleMean_eq_zero.mp hx,
    sub_zero]
/-- Applying `Matrix.centeringProj V` agrees identically with `ProbabilityTheory.centerVec`. -/
theorem centeringProj_mulVec_eq_centerVec [DecidableEq V] (v : V → ℝ) :
    centeringProj V *ᵥ v = ProbabilityTheory.centerVec v := by
  ext i
  rw [centeringProj_mulVec_apply, ProbabilityTheory.centerVec_apply,
    ProbabilityTheory.sampleMean_apply, div_eq_inv_mul]
/-- The image of every vector under `Matrix.centeringProj V` lies in `Matrix.meanZeroSubspace V`. -/
theorem centeringProj_mulVec_mem_meanZeroSubspace [DecidableEq V] (v : V → ℝ) :
    centeringProj V *ᵥ v ∈ meanZeroSubspace V := sum_centeringProj_mulVec V v
end MeanZeroSubspace

/-- The linear range of `Matrix.centeringProj V` equals `Matrix.meanZeroSubspace V`. -/
theorem range_toLin'_centeringProj_eq_meanZeroSubspace (V : Type*) [Fintype V] [DecidableEq V] :
    LinearMap.range (toLin' (centeringProj V)) = meanZeroSubspace V := by
  ext y
  simp only [LinearMap.mem_range, toLin'_apply, mem_meanZeroSubspace_iff]
  exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ sum_centeringProj_mulVec V v,
    fun hy ↦ ⟨y, centeringProj_mulVec_eq_self_of_sum_eq_zero V hy⟩⟩
/-- On any nonempty finite vertex set `V`, `Matrix.meanZeroSubspace V` has dimension `|V| - 1`. -/
theorem finrank_meanZeroSubspace (V : Type*) [Fintype V] [Nonempty V] :
    Module.finrank ℝ (meanZeroSubspace V) = Fintype.card V - 1 := by
  classical
  let φ : (V → ℝ) →ₗ[ℝ] ℝ := ∑ i : V, LinearMap.proj i
  have hker : LinearMap.ker φ = meanZeroSubspace V := by ext x; simp [φ]
  have hsurj : LinearMap.range φ = ⊤ := by
    rw [LinearMap.range_eq_top]; intro r; obtain ⟨i₀⟩ := ‹Nonempty V›
    exact ⟨Pi.single i₀ r, by simp [φ, LinearMap.sum_apply]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker, hsurj, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at hrk
  omega

/-! ### 2. Moran's $\mathcal{I}$ and Achievable Range $\mathcal{I}(X; W)$ -/
section MoranIDef
variable {V : Type*} [Fintype V]
/-- Moran's spatial autocorrelation index $\mathcal{I}(v; W) =
\frac{|V| \, (\mathbf{x}^\top W \mathbf{x})}{w \, (\mathbf{x}^\top \mathbf{x})}$, where
$\mathbf{x} = \mathrm{centerVec}(v)$ and $w = \sum_{i,j} |W_{ij}|$ (`0` when `W = 0` or constant
`v`). -/
noncomputable def moranI (W : Matrix V V ℝ) (v : V → ℝ) : ℝ :=
  ((Fintype.card V : ℝ) *
    (ProbabilityTheory.centerVec v ⬝ᵥ (W *ᵥ ProbabilityTheory.centerVec v))) /
    (moranTotalWeight W * (ProbabilityTheory.centerVec v ⬝ᵥ ProbabilityTheory.centerVec v))
lemma moranI_def (W : Matrix V V ℝ) (v : V → ℝ) :
    moranI W v =
      ((Fintype.card V : ℝ) *
        (ProbabilityTheory.centerVec v ⬝ᵥ (W *ᵥ ProbabilityTheory.centerVec v))) /
        (moranTotalWeight W * (ProbabilityTheory.centerVec v ⬝ᵥ ProbabilityTheory.centerVec v)) :=
  rfl
@[simp, grind =] lemma moranI_zero_left (v : V → ℝ) : moranI (0 : Matrix V V ℝ) v = 0 := by
  simp [moranI_def]
@[simp, grind =] lemma moranI_zero_right (W : Matrix V V ℝ) : moranI W 0 = 0 := by
  rw [moranI_def, show (0 : V → ℝ) = fun _ ↦ 0 from rfl, ProbabilityTheory.centerVec_const]; simp
lemma moranI_const (W : Matrix V V ℝ) (c : ℝ) : moranI W (fun _ ↦ c) = 0 := by
  simp [moranI_def, ProbabilityTheory.centerVec_const]
/-- Coordinatewise double-sum formula for `Matrix.moranI`. -/
theorem moranI_eq_sum (W : Matrix V V ℝ) (v : V → ℝ) :
    moranI W v =
      ((Fintype.card V : ℝ) *
        ∑ i : V, ∑ j : V,
          W i j * (v i - ProbabilityTheory.sampleMean v) *
            (v j - ProbabilityTheory.sampleMean v)) /
        (moranTotalWeight W * ∑ i : V, (v i - ProbabilityTheory.sampleMean v) ^ 2) := by
  have hnum : ProbabilityTheory.centerVec v ⬝ᵥ (W *ᵥ ProbabilityTheory.centerVec v) =
      ∑ i : V, ∑ j : V, W i j * (v i - ProbabilityTheory.sampleMean v) *
        (v j - ProbabilityTheory.sampleMean v) := by
    simp only [dotProduct, mulVec, ProbabilityTheory.centerVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hden : ProbabilityTheory.centerVec v ⬝ᵥ ProbabilityTheory.centerVec v =
      ∑ i : V, (v i - ProbabilityTheory.sampleMean v) ^ 2 := by
    simp [dotProduct, ProbabilityTheory.centerVec_apply, sq]
  rw [moranI_def, hnum, hden]
/-- Expression for `Matrix.moranI` via `Matrix.centeringProj V`. -/
theorem moranI_eq_centeringProj [DecidableEq V] (W : Matrix V V ℝ) (v : V → ℝ) :
    moranI W v =
      ((Fintype.card V : ℝ) / moranTotalWeight W) *
        (((centeringProj V *ᵥ v) ⬝ᵥ (W *ᵥ (centeringProj V *ᵥ v))) /
          ((centeringProj V *ᵥ v) ⬝ᵥ (centeringProj V *ᵥ v))) := by
  rw [moranI_def, ← centeringProj_mulVec_eq_centerVec, div_mul_div_comm]
/-- Rayleigh-quotient representation $\mathcal{I}(v; W) = R_W(\mathbf{x}) / \bar{d}$. -/
theorem moranI_eq_div_moranAvgDegree_mul_rayleighQuotient (W : Matrix V V ℝ) (v : V → ℝ) :
    moranI W v = Matrix.rayleighQuotient W (ProbabilityTheory.centerVec v) / moranAvgDegree W := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [moranI_def, moranAvgDegree_def, rayleighQuotient_def]
  · rw [moranI_def, rayleighQuotient_def, moranAvgDegree_def, div_div_div_eq, mul_comm,
      mul_comm (moranTotalWeight W)]
/-- For any mean-zero vector `x ∈ meanZeroSubspace V`, `moranI W x` omits centering. -/
theorem moranI_of_mem_meanZeroSubspace (W : Matrix V V ℝ) {x : V → ℝ}
    (hx : x ∈ meanZeroSubspace V) :
    moranI W x = ((Fintype.card V : ℝ) * (x ⬝ᵥ (W *ᵥ x))) / (moranTotalWeight W * (x ⬝ᵥ x)) := by
  rw [moranI_def, centerVec_eq_self_of_mem_meanZeroSubspace hx]
private lemma dotProduct_transpose_mulVec_self (W : Matrix V V ℝ) (x : V → ℝ) :
    x ⬝ᵥ (Wᵀ *ᵥ x) = x ⬝ᵥ (W *ᵥ x) := by rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
/-- Transposing the weight matrix leaves Moran's $\mathcal{I}$ invariant. -/
theorem moranI_transpose (W : Matrix V V ℝ) (v : V → ℝ) : moranI Wᵀ v = moranI W v := by
  rw [moranI_def, moranI_def, dotProduct_transpose_mulVec_self, moranTotalWeight_transpose]
/-- The quadratic form of `W` agrees with that of its symmetric part `(1 / 2) • (W + Wᵀ)`. -/
theorem dotProduct_symmPart_mulVec (W : Matrix V V ℝ) (x : V → ℝ) :
    x ⬝ᵥ (((1 / 2 : ℝ) • (W + Wᵀ)) *ᵥ x) = x ⬝ᵥ (W *ᵥ x) := by
  rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add,
    dotProduct_transpose_mulVec_self, smul_eq_mul]; ring
/-- Symmetrizing an entrywise nonnegative matrix preserves `Matrix.moranTotalWeight`. -/
theorem moranTotalWeight_symmPart_of_nonneg {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j) :
    moranTotalWeight ((1 / 2 : ℝ) • (W + Wᵀ)) = moranTotalWeight W := by
  have hsymm_nn : ∀ i j : V, 0 ≤ ((1 / 2 : ℝ) • (W + Wᵀ)) i j := fun i j ↦ by
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    linarith [hW i j, hW j i]
  rw [moranTotalWeight_of_nonneg hsymm_nn, moranTotalWeight_of_nonneg hW]
  have hentry : ∀ i j : V,
      ((1 / 2 : ℝ) • (W + Wᵀ)) i j = (1 / 2 : ℝ) * W i j + (1 / 2 : ℝ) * W j i := fun i j ↦ by
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul, mul_add]
  have htr : (∑ i : V, ∑ j : V, W j i) = ∑ i : V, ∑ j : V, W i j := Finset.sum_comm
  simp_rw [hentry, Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
/-- Symmetrizing an entrywise nonnegative weight matrix preserves Moran's $\mathcal{I}$. -/
theorem moranI_symmPart_of_nonneg {W : Matrix V V ℝ} (hW : ∀ i j, 0 ≤ W i j) (v : V → ℝ) :
    moranI ((1 / 2 : ℝ) • (W + Wᵀ)) v = moranI W v := by
  rw [moranI_def, moranI_def, dotProduct_symmPart_mulVec, moranTotalWeight_symmPart_of_nonneg hW]
/-- For a row-stochastic matrix `W`, Moran's $\mathcal{I}$ equals the centered Rayleigh quotient. -/
theorem moranI_of_mem_rowStochastic [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W ∈ rowStochastic ℝ V) (v : V → ℝ) :
    moranI W v =
      (ProbabilityTheory.centerVec v ⬝ᵥ (W *ᵥ ProbabilityTheory.centerVec v)) /
        (ProbabilityTheory.centerVec v ⬝ᵥ ProbabilityTheory.centerVec v) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [moranI_def]
  · have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [moranI_def, moranTotalWeight_of_mem_rowStochastic hW, mul_div_mul_left _ _ hcard]
end MoranIDef

/-! ### 3. Zero-Centering, Rescaling, Achievable Range, and Source Erratum 1 -/
section RescalingAndRange
variable {V : Type*} [Fintype V]
private lemma centerVec_idem (v : V → ℝ) :
    ProbabilityTheory.centerVec (ProbabilityTheory.centerVec v) = ProbabilityTheory.centerVec v :=
  centerVec_eq_self_of_mem_meanZeroSubspace (centerVec_mem_meanZeroSubspace v)
/-- Zero-centering `v` via `ProbabilityTheory.centerVec` leaves Moran's $\mathcal{I}$ invariant. -/
theorem moranI_centerVec (W : Matrix V V ℝ) (v : V → ℝ) :
    moranI W (ProbabilityTheory.centerVec v) = moranI W v := by
  rw [moranI_def, centerVec_idem, ← moranI_def]
/-- Centering projection via `Matrix.centeringProj V` leaves Moran's $\mathcal{I}$ invariant. -/
theorem moranI_centeringProj [DecidableEq V] (W : Matrix V V ℝ) (v : V → ℝ) :
    moranI W (centeringProj V *ᵥ v) = moranI W v := by
  rw [centeringProj_mulVec_eq_centerVec, moranI_centerVec]
/-- Adding a constant shift to `v` leaves Moran's $\mathcal{I}$ invariant. -/
theorem moranI_add_const (W : Matrix V V ℝ) (v : V → ℝ) (c : ℝ) :
    moranI W (fun i ↦ v i + c) = moranI W v := by
  simp only [moranI_def, ProbabilityTheory.centerVec_add_const]
/-- Rescaling `v` by any nonzero scalar `α ≠ 0` leaves Moran's $\mathcal{I}$ invariant. -/
theorem moranI_smul_right (W : Matrix V V ℝ) {α : ℝ} (hα : α ≠ 0) (v : V → ℝ) :
    moranI W (α • v) = moranI W v := by
  have hc : ProbabilityTheory.centerVec (α • v) = α • ProbabilityTheory.centerVec v :=
    ProbabilityTheory.centerVec_const_mul α v
  rw [moranI_def, hc, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  set x := ProbabilityTheory.centerVec v
  rw [show (Fintype.card V : ℝ) * (α * (α * (x ⬝ᵥ (W *ᵥ x)))) =
      α ^ 2 * ((Fintype.card V : ℝ) * (x ⬝ᵥ (W *ᵥ x))) by ring,
    show moranTotalWeight W * (α * (α * (x ⬝ᵥ x))) =
      α ^ 2 * (moranTotalWeight W * (x ⬝ᵥ x)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hα), ← moranI_def]
/-- Rescaling `W` by any real scalar `α` multiplies Moran's $\mathcal{I}$ by `Real.sign α`. -/
theorem moranI_smul_left (α : ℝ) (W : Matrix V V ℝ) (v : V → ℝ) :
    moranI (α • W) v = Real.sign α * moranI W v := by
  have hsign : α / |α| = Real.sign α := by
    rcases lt_trichotomy α 0 with hneg | rfl | hpos
    · rw [abs_of_neg hneg, Real.sign_of_neg hneg, div_neg_self hneg.ne]
    · simp
    · rw [abs_of_pos hpos, Real.sign_of_pos hpos, div_self hpos.ne']
  rw [moranI_def, smul_mulVec, dotProduct_smul, smul_eq_mul, moranTotalWeight_smul]
  set x := ProbabilityTheory.centerVec v
  rw [show (Fintype.card V : ℝ) * (α * (x ⬝ᵥ (W *ᵥ x))) =
      α * ((Fintype.card V : ℝ) * (x ⬝ᵥ (W *ᵥ x))) by ring,
    show |α| * moranTotalWeight W * (x ⬝ᵥ x) =
      |α| * (moranTotalWeight W * (x ⬝ᵥ x)) by ring,
    ← div_mul_div_comm, hsign, ← moranI_def]
/-- Rescaling `W` by a strictly positive scalar `0 < α` leaves Moran's $\mathcal{I}$ invariant. -/
theorem moranI_smul_left_of_pos {α : ℝ} (hα : 0 < α) (W : Matrix V V ℝ) (v : V → ℝ) :
    moranI (α • W) v = moranI W v := by rw [moranI_smul_left, Real.sign_of_pos hα, one_mul]
/-- Negating the weight matrix negates Moran's $\mathcal{I}$. -/
@[simp, grind =] theorem moranI_neg_left (W : Matrix V V ℝ) (v : V → ℝ) :
    moranI (-W) v = -moranI W v := by
  simpa [Real.sign_of_neg neg_one_lt_zero] using moranI_smul_left (-1) W v
/-- Achievable range $\mathcal{I}(X; W) = \{\mathcal{I}(x; W) : x \in X \setminus \{0\}\}$. -/
def moranRange (W : Matrix V V ℝ) : Set ℝ :=
  {r | ∃ x ∈ meanZeroSubspace V, x ≠ 0 ∧ moranI W x = r}
lemma moranRange_def (W : Matrix V V ℝ) :
    moranRange W = {r | ∃ x ∈ meanZeroSubspace V, x ≠ 0 ∧ moranI W x = r} := rfl
@[simp, grind =] theorem mem_moranRange_iff {W : Matrix V V ℝ} {r : ℝ} :
    r ∈ moranRange W ↔ ∃ x ∈ meanZeroSubspace V, x ≠ 0 ∧ moranI W x = r := Iff.rfl
/-- `r ∈ moranRange W` holds iff `r = moranI W v` for some non-constant vector `v : V → ℝ`. -/
theorem mem_moranRange_iff_exists_centerVec_ne_zero (W : Matrix V V ℝ) (r : ℝ) :
    r ∈ moranRange W ↔ ∃ v : V → ℝ, ProbabilityTheory.centerVec v ≠ 0 ∧ moranI W v = r := by
  refine ⟨fun ⟨x, hx_mem, hx_ne, hr⟩ ↦ ⟨x, ?_, hr⟩, fun ⟨v, hv_ne, hr⟩ ↦
    ⟨ProbabilityTheory.centerVec v, centerVec_mem_meanZeroSubspace v, hv_ne, ?_⟩⟩
  · rwa [centerVec_eq_self_of_mem_meanZeroSubspace hx_mem]
  · rw [moranI_centerVec, hr]
/-- For every non-constant vector `v` (`centerVec v ≠ 0`), `moranI W v ∈ moranRange W`. -/
theorem moranI_mem_moranRange (W : Matrix V V ℝ) {v : V → ℝ}
    (hv : ProbabilityTheory.centerVec v ≠ 0) : moranI W v ∈ moranRange W :=
  (mem_moranRange_iff_exists_centerVec_ne_zero W _).mpr ⟨v, hv, rfl⟩
/-- Whenever `2 ≤ Fintype.card V`, the achievable range `moranRange W` is nonempty. -/
theorem moranRange_nonempty (W : Matrix V V ℝ) (hcard : 2 ≤ Fintype.card V) :
    (moranRange W).Nonempty := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, w, huw⟩ := exists_pair_ne V
  let x : V → ℝ := fun i ↦ if i = u then 1 else if i = w then -1 else 0
  have hx_mem : x ∈ meanZeroSubspace V := by
    rw [mem_meanZeroSubspace_iff]
    have hsplit : ∀ i : V,
        x i = (if i = u then (1 : ℝ) else 0) + (if i = w then (-1 : ℝ) else 0) := fun i ↦ by
      dsimp [x]; by_cases hiu : i = u
      · subst hiu; simp [huw]
      · simp [hiu]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ u), ite_eq_left (Finset.mem_univ w)]; ring
  have hx_ne : x ≠ 0 := fun h0 ↦ by have hu := congr_fun h0 u; simp [x] at hu
  exact ⟨moranI W x, x, hx_mem, hx_ne, rfl⟩
/-- Positive scalar multiplication of `W` leaves `Matrix.moranRange` unchanged. -/
theorem moranRange_smul_of_pos {α : ℝ} (hα : 0 < α) (W : Matrix V V ℝ) :
    moranRange (α • W) = moranRange W := by
  ext r; simp only [mem_moranRange_iff, moranI_smul_left_of_pos hα]
end RescalingAndRange

/-! ### 4. Pairs versus Singletons Decomposition -/

/-- Weighted pair-average to sample-variance ratio representation of Moran's $\mathcal{I}$:
$\mathcal{I}(v; W) = \frac{w^{-1} \sum_{i, j} W_{ij} x_i x_j}{\mathrm{Var}_n(v)}$. -/
theorem moranI_eq_pair_avg_div_sampleVariance {V : Type*} [Fintype V]
    (W : Matrix V V ℝ) (v : V → ℝ) :
    moranI W v =
      ((moranTotalWeight W)⁻¹ *
        ∑ i : V, ∑ j : V, W i j * ProbabilityTheory.centerVec v i *
          ProbabilityTheory.centerVec v j) /
        ProbabilityTheory.sampleVariance v := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [moranI_def]
  · rw [moranI_eq_sum, ProbabilityTheory.sampleVariance_def,
      ProbabilityTheory.sampleCentralMoment_eq_sum_centerVec]
    simp_rw [ProbabilityTheory.centerVec_apply]
    set S := ∑ i : V, ∑ j : V,
      W i j * (v i - ProbabilityTheory.sampleMean v) * (v j - ProbabilityTheory.sampleMean v)
    rw [inv_mul_eq_div, div_div_div_eq, mul_comm S]

/-- For `G.adjMatrix ℝ`, Moran's $\mathcal{I}$ equals the ratio of the average centered edge
product over `G.edgeFinset` to the vertex sample variance `ProbabilityTheory.sampleVariance v`. -/
theorem moranI_adjMatrix_eq_edge_avg_div_sampleVariance {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V → ℝ) :
    moranI (G.adjMatrix ℝ) v =
      (((G.edgeFinset.card : ℝ)⁻¹ *
        ∑ e ∈ G.edgeFinset,
          Sym2.lift
            ⟨fun i j ↦ ProbabilityTheory.centerVec v i * ProbabilityTheory.centerVec v j,
              fun _ _ ↦ mul_comm _ _⟩
            e) /
        ProbabilityTheory.sampleVariance v) := by
  classical
  let x := ProbabilityTheory.centerVec v
  let f : Sym2 V → ℝ := Sym2.lift ⟨fun i j ↦ x i * x j, fun _ _ ↦ mul_comm _ _⟩
  have hsum :
      (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * x i * x j) = 2 * ∑ e ∈ G.edgeFinset, f e := by
    have hprod :
        (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * x i * x j) =
          ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2), x p.1 * x p.2 := by
      rw [← Fintype.sum_prod_type', Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [adjMatrix_apply]; split_ifs <;> ring
    have hdart :
        (∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2), x p.1 * x p.2) =
          ∑ d : G.Dart, x d.fst * x d.snd := by
      refine Finset.sum_bij' (fun p hp ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩)
        (fun d _ ↦ d.toProd) ?_ ?_ ?_ ?_ ?_ <;> simp
    have hfiber :
        (∑ d : G.Dart, x d.fst * x d.snd) = ∑ e ∈ G.edgeFinset, 2 * f e := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := Dart.edge) (t := G.edgeFinset) (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem)]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      obtain ⟨u, w⟩ := e
      let d₀ : G.Dart := ⟨(u, w), G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)⟩
      have hfib : ({d : G.Dart | d.edge = s(u, w)} : Finset G.Dart) = {d₀, d₀.symm} :=
        d₀.edge_fiber
      change (∑ d ∈ ({d : G.Dart | d.edge = s(u, w)} : Finset G.Dart), x d.fst * x d.snd) =
        2 * f s(u, w)
      rw [hfib, Finset.sum_pair d₀.symm_ne.symm]; dsimp [d₀, f]; ring
    rw [hprod, hdart, hfiber, ← Finset.mul_sum]
  rw [moranI_eq_pair_avg_div_sampleVariance, moranTotalWeight_adjMatrix G, hsum,
    _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ two_ne_zero]

/-! ### 5. Moran Scatter Plots and Anselin's Linear Regression Identity -/

section MoranScatterOLS
variable {V : Type*} [Fintype V] [DecidableEq V]
private lemma mulVec_centerVec_of_mem_rowStochastic {W : Matrix V V ℝ}
    (hW : W ∈ rowStochastic ℝ V) (v : V → ℝ) (i : V) :
    (W *ᵥ ProbabilityTheory.centerVec v) i = (W *ᵥ v) i - ProbabilityTheory.sampleMean v := by
  simp only [mulVec, dotProduct, ProbabilityTheory.centerVec_apply, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, sum_row_of_mem_rowStochastic hW i, one_mul]
/-- For a row-stochastic matrix `W`, Moran's $\mathcal{I}(v; W)$ equals
$\sum_i (v_i - \bar{v})((W v)_i - \bar{v}) / \sum_i (v_i - \bar{v})^2$. -/
theorem moranI_rowStochastic_eq_sum_sub_mean_self {W : Matrix V V ℝ}
    (hW : W ∈ rowStochastic ℝ V) (v : V → ℝ) :
    moranI W v =
      (∑ i : V, (v i - ProbabilityTheory.sampleMean v) *
        ((W *ᵥ v) i - ProbabilityTheory.sampleMean v)) /
        ∑ i : V, (v i - ProbabilityTheory.sampleMean v) ^ 2 := by
  rw [moranI_of_mem_rowStochastic hW]; congr 1
  · simp [dotProduct, ProbabilityTheory.centerVec_apply, mulVec_centerVec_of_mem_rowStochastic hW]
  · simp [dotProduct, ProbabilityTheory.centerVec_apply, sq]
/-- For a row-stochastic matrix `W`, Moran's $\mathcal{I}(v; W)$ equals the centered cross-product
ratio $\sum_i (v_i - \bar{v})((W v)_i - \overline{Wv}) / \sum_i (v_i - \bar{v})^2$. -/
theorem moranI_rowStochastic_eq_sum_sub_mean_lag {W : Matrix V V ℝ}
    (hW : W ∈ rowStochastic ℝ V) (v : V → ℝ) :
    moranI W v =
      (∑ i : V, (v i - ProbabilityTheory.sampleMean v) *
        ((W *ᵥ v) i - ProbabilityTheory.sampleMean (W *ᵥ v))) /
        ∑ i : V, (v i - ProbabilityTheory.sampleMean v) ^ 2 := by
  rw [moranI_rowStochastic_eq_sum_sub_mean_self hW]; congr 1
  have hdiff :
      (∑ i : V, (v i - ProbabilityTheory.sampleMean v) *
          ((W *ᵥ v) i - ProbabilityTheory.sampleMean v)) -
        (∑ i : V, (v i - ProbabilityTheory.sampleMean v) *
          ((W *ᵥ v) i - ProbabilityTheory.sampleMean (W *ᵥ v))) =
        (∑ i : V, ProbabilityTheory.centerVec v i) *
          (ProbabilityTheory.sampleMean (W *ᵥ v) - ProbabilityTheory.sampleMean v) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [ProbabilityTheory.centerVec_apply]; ring
  rw [ProbabilityTheory.sum_centerVec, zero_mul] at hdiff; linarith
/-- **Anselin's Moran scatter-plot theorem**: for every row-stochastic weight matrix `W`, Moran's
$\mathcal{I}(v; W)$ equals the simple OLS slope `olsSlope v (W *ᵥ v)` of `W *ᵥ v` on `v`. -/
theorem moranI_eq_olsSlope_mulVec {W : Matrix V V ℝ}
    (hW : W ∈ rowStochastic ℝ V) (v : V → ℝ) :
    moranI W v = ProbabilityTheory.olsSlope v (W *ᵥ v) := by
  rw [moranI_rowStochastic_eq_sum_sub_mean_lag hW, ProbabilityTheory.olsSlope_eq_sum_centerVec_div]
  simp only [ProbabilityTheory.centerVec_apply]
end MoranScatterOLS

/-! ### 6. Moran's Permutation Null-Model Expectation -/
section PermutationNull
variable {V : Type*} [Fintype V] [DecidableEq V]
private lemma sum_perm_mul_eq_of_ne (x : V → ℝ) {i j a b : V} (hij : i ≠ j) (hab : a ≠ b) :
    (∑ σ : Equiv.Perm V, x (σ i) * x (σ j)) = ∑ σ : Equiv.Perm V, x (σ a) * x (σ b) := by
  let τ₁ : Equiv.Perm V := Equiv.swap i a
  let τ₂ : Equiv.Perm V := Equiv.swap (τ₁ j) b
  let τ : Equiv.Perm V := τ₂ * τ₁
  have hτ₁_i : τ₁ i = a := Equiv.swap_apply_left i a
  have hτ₁_j_ne_a : τ₁ j ≠ a := by rw [← hτ₁_i]; exact τ₁.injective.ne hij.symm
  have hτ_i : τ i = a := by
    change τ₂ (τ₁ i) = a; rw [hτ₁_i]; exact Equiv.swap_apply_of_ne_of_ne hτ₁_j_ne_a.symm hab
  have hτ_j : τ j = b := Equiv.swap_apply_left (τ₁ j) b
  rw [← Equiv.sum_comp (Equiv.mulRight τ) fun σ : Equiv.Perm V ↦ x (σ i) * x (σ j)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  change x (σ (τ i)) * x (σ (τ j)) = x (σ a) * x (σ b); rw [hτ_i, hτ_j]
private lemma sum_perm_centerVec_mul_of_ne (v : V → ℝ) (hcard : 2 ≤ Fintype.card V)
    {i j : V} (hij : i ≠ j) :
    (∑ σ : Equiv.Perm V,
      ProbabilityTheory.centerVec v (σ i) * ProbabilityTheory.centerVec v (σ j)) =
      -((Fintype.card (Equiv.Perm V) : ℝ) *
        (ProbabilityTheory.centerVec v ⬝ᵥ ProbabilityTheory.centerVec v)) /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  set x := ProbabilityTheory.centerVec v
  set S := ∑ σ : Equiv.Perm V, x (σ i) * x (σ j)
  have hoff_const :
      (∑ p ∈ (Finset.univ : Finset V).offDiag, ∑ σ : Equiv.Perm V, x (σ p.1) * x (σ p.2)) =
        ((Finset.univ : Finset V).offDiag.card : ℝ) * S := by
    rw [Finset.sum_congr rfl fun p hp ↦
      sum_perm_mul_eq_of_ne x (Finset.mem_offDiag.mp hp).2.2 hij]; simp [S]
  have hsingle_perm : ∀ σ : Equiv.Perm V,
      (∑ p ∈ (Finset.univ : Finset V).offDiag, x (σ p.1) * x (σ p.2)) = -(x ⬝ᵥ x) := fun σ ↦ by
    have hsum0 : ∑ a : V, x (σ a) = 0 := by
      rw [Equiv.sum_comp σ x]; exact ProbabilityTheory.sum_centerVec v
    have hsq : ∑ a : V, x (σ a) * x (σ a) = x ⬝ᵥ x := by
      rw [Equiv.sum_comp σ fun a ↦ x a * x a]; rfl
    have hprod :
        (∑ a : V, x (σ a)) * (∑ b : V, x (σ b)) =
          (∑ a : V, x (σ a) * x (σ a)) +
            ∑ p ∈ (Finset.univ : Finset V).offDiag, x (σ p.1) * x (σ p.2) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.diag_union_offDiag,
        Finset.sum_union (Finset.disjoint_diag_offDiag Finset.univ), Finset.sum_diag]
    linarith [show (∑ a : V, x (σ a)) * (∑ b : V, x (σ b)) = 0 by rw [hsum0, mul_zero]]
  have hoff_swap :
      (∑ p ∈ (Finset.univ : Finset V).offDiag, ∑ σ : Equiv.Perm V, x (σ p.1) * x (σ p.2)) =
        -((Fintype.card (Equiv.Perm V) : ℝ) * (x ⬝ᵥ x)) := by
    rw [Finset.sum_comm]; simp [hsingle_perm]
  have hcard_off :
      ((Finset.univ : Finset V).offDiag.card : ℝ) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ,
      Nat.cast_sub (Nat.le_mul_self (Fintype.card V)), Nat.cast_mul]; ring
  have hden_pos : 0 < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    nlinarith
  rw [hcard_off] at hoff_const; rw [eq_div_iff hden_pos.ne']; linarith
/-- **Moran's permutation null-model expectation**: for `2 ≤ Fintype.card V`, any nonzero entrywise
nonnegative hollow matrix `W`, and any non-constant vector `v` (`centerVec v ≠ 0`), the uniform
mean of `moranI W (v ∘ σ)` over `σ : Equiv.Perm V` equals `-1 / (|V| - 1)`. -/
theorem mean_perm_moranI_eq_neg_inv_card_sub_one {W : Matrix V V ℝ} {v : V → ℝ}
    (hcard : 2 ≤ Fintype.card V) (hW0 : W ≠ 0) (hW_nn : ∀ i j, 0 ≤ W i j)
    (hW_diag : ∀ i, W i i = 0) (hv : ProbabilityTheory.centerVec v ≠ 0) :
    (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ * (∑ σ : Equiv.Perm V, moranI W (v ∘ σ)) =
      -1 / ((Fintype.card V : ℝ) - 1) := by
  have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  set x := ProbabilityTheory.centerVec v
  set n : ℝ := (Fintype.card V : ℝ)
  set P : ℝ := (Fintype.card (Equiv.Perm V) : ℝ)
  have hn_ne : n ≠ 0 := by linarith
  have hn1_ne : n - 1 ≠ 0 := by linarith
  have hP_ne : P ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw_ne : moranTotalWeight W ≠ 0 := ((moranTotalWeight_pos_iff W).mpr hW0).ne'
  have hxx_pos : 0 < x ⬝ᵥ x := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    have hsum : 0 < ∑ i : V, x i ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
    simpa [dotProduct, sq] using hsum
  have hperm_term : ∀ σ : Equiv.Perm V,
      moranI W (v ∘ σ) =
        (n * ∑ i : V, ∑ j : V, W i j * x (σ i) * x (σ j)) /
          (moranTotalWeight W * (x ⬝ᵥ x)) := fun σ ↦ by
    have hc : ProbabilityTheory.centerVec (v ∘ σ) = x ∘ σ :=
      ProbabilityTheory.centerVec_comp_equiv σ v
    have hnorm : (x ∘ σ) ⬝ᵥ (x ∘ σ) = x ⬝ᵥ x := by
      simpa only [dotProduct, Function.comp_apply] using Equiv.sum_comp σ fun i ↦ x i * x i
    rw [moranI_def, hc, hnorm]
    have hnum : (x ∘ σ) ⬝ᵥ (W *ᵥ (x ∘ σ)) = ∑ i : V, ∑ j : V, W i j * x (σ i) * x (σ j) := by
      simp only [dotProduct, mulVec, Function.comp_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hnum]
  have hdouble :
      (∑ σ : Equiv.Perm V, ∑ i : V, ∑ j : V, W i j * x (σ i) * x (σ j)) =
        moranTotalWeight W * (-(P * (x ⬝ᵥ x)) / (n * (n - 1))) := by
    have hswap :
        (∑ σ : Equiv.Perm V, ∑ i : V, ∑ j : V, W i j * x (σ i) * x (σ j)) =
          ∑ i : V, ∑ j : V, W i j * ∑ σ : Equiv.Perm V, x (σ i) * x (σ j) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hij_eval : ∀ i j : V,
        W i j * (∑ σ : Equiv.Perm V, x (σ i) * x (σ j)) =
          W i j * (-(P * (x ⬝ᵥ x)) / (n * (n - 1))) := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp [hW_diag]
      · rw [sum_perm_centerVec_mul_of_ne v hcard hij]
    rw [hswap]; simp_rw [hij_eval, ← Finset.sum_mul, ← moranTotalWeight_of_nonneg hW_nn]
  simp_rw [hperm_term, ← Finset.sum_div, ← Finset.mul_sum, hdouble]
  field_simp [hP_ne, hw_ne, hxx_pos.ne', hn_ne, hn1_ne]
end PermutationNull

/-! ### 7. Anselin's Local Moran's $\mathcal{I}_i$ and Local Discrepancy $D_i$ -/
section LocalMoran
variable {V : Type*} [Fintype V]
/-- Anselin's local Moran's $\mathcal{I}_i(v; W) =
\frac{|V| \, x_i \sum_j W_{ij} x_j}{w \, (\mathbf{x}^\top \mathbf{x})}$ at vertex `i`. -/
noncomputable def localMoranI (W : Matrix V V ℝ) (v : V → ℝ) (i : V) : ℝ :=
  ((Fintype.card V : ℝ) *
    (ProbabilityTheory.centerVec v i * ∑ j : V, W i j * ProbabilityTheory.centerVec v j)) /
    (moranTotalWeight W * (ProbabilityTheory.centerVec v ⬝ᵥ ProbabilityTheory.centerVec v))
lemma localMoranI_def (W : Matrix V V ℝ) (v : V → ℝ) (i : V) :
    localMoranI W v i =
      ((Fintype.card V : ℝ) *
        (ProbabilityTheory.centerVec v i * ∑ j : V, W i j * ProbabilityTheory.centerVec v j)) /
        (moranTotalWeight W * (ProbabilityTheory.centerVec v ⬝ᵥ ProbabilityTheory.centerVec v)) :=
  rfl
@[simp, grind =] lemma localMoranI_zero_left (v : V → ℝ) (i : V) :
    localMoranI (0 : Matrix V V ℝ) v i = 0 := by simp [localMoranI_def]
@[simp, grind =] lemma localMoranI_zero_right (W : Matrix V V ℝ) (i : V) :
    localMoranI W 0 i = 0 := by
  rw [localMoranI_def, show (0 : V → ℝ) = fun _ ↦ 0 from rfl, ProbabilityTheory.centerVec_const]
  simp
/-- Summing Anselin's local Moran indices $\mathcal{I}_i(v; W)$ recovers `moranI W v`. -/
theorem sum_localMoranI_eq_moranI (W : Matrix V V ℝ) (v : V → ℝ) :
    ∑ i : V, localMoranI W v i = moranI W v := by
  simp_rw [localMoranI_def, ← Finset.sum_div, ← Finset.mul_sum, moranI_def]; rfl
/-- Positive left scalar multiplication of `W` preserves `Matrix.localMoranI`. -/
theorem localMoranI_smul_left_of_pos {α : ℝ} (hα : 0 < α) (W : Matrix V V ℝ)
    (v : V → ℝ) (i : V) : localMoranI (α • W) v i = localMoranI W v i := by
  rw [localMoranI_def, moranTotalWeight_smul, abs_of_pos hα]
  set x := ProbabilityTheory.centerVec v
  have hsum : (∑ j : V, (α • W) i j * x j) = α * ∑ j : V, W i j * x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [hsum,
    show (Fintype.card V : ℝ) * (x i * (α * ∑ j : V, W i j * x j)) =
      α * ((Fintype.card V : ℝ) * (x i * ∑ j : V, W i j * x j)) by ring,
    show α * moranTotalWeight W * (x ⬝ᵥ x) =
      α * (moranTotalWeight W * (x ⬝ᵥ x)) by ring,
    mul_div_mul_left _ _ hα.ne', ← localMoranI_def]
/-- Local Moran discrepancy $D_i(v; W_1, W_2) = |\mathcal{I}_i(v; W_1) - \mathcal{I}_i(v; W_2)|$. -/
noncomputable def localMoranDiscrepancy (W₁ W₂ : Matrix V V ℝ) (v : V → ℝ) (i : V) : ℝ :=
  |localMoranI W₁ v i - localMoranI W₂ v i|
lemma localMoranDiscrepancy_def (W₁ W₂ : Matrix V V ℝ) (v : V → ℝ) (i : V) :
    localMoranDiscrepancy W₁ W₂ v i = |localMoranI W₁ v i - localMoranI W₂ v i| := rfl
/-- Nonnegativity of `Matrix.localMoranDiscrepancy`. -/
theorem localMoranDiscrepancy_nonneg (W₁ W₂ : Matrix V V ℝ) (v : V → ℝ) (i : V) :
    0 ≤ localMoranDiscrepancy W₁ W₂ v i := abs_nonneg _
/-- Symmetry of `Matrix.localMoranDiscrepancy` in the two weight matrices. -/
theorem localMoranDiscrepancy_symm (W₁ W₂ : Matrix V V ℝ) (v : V → ℝ) (i : V) :
    localMoranDiscrepancy W₁ W₂ v i = localMoranDiscrepancy W₂ W₁ v i := abs_sub_comm _ _
@[simp, grind =] theorem localMoranDiscrepancy_self (W : Matrix V V ℝ) (v : V → ℝ) (i : V) :
    localMoranDiscrepancy W W v i = 0 := by simp [localMoranDiscrepancy_def]
/-- Comparing `W` against a positive multiple `α • W` (`0 < α`) yields zero local discrepancy. -/
theorem localMoranDiscrepancy_smul_pos_eq_zero {α : ℝ} (hα : 0 < α) (W : Matrix V V ℝ)
    (v : V → ℝ) (i : V) : localMoranDiscrepancy W (α • W) v i = 0 := by
  rw [localMoranDiscrepancy_def, localMoranI_smul_left_of_pos hα, sub_self, abs_zero]
end LocalMoran

/-! ### 8. Concrete `[Nontrivial]` Witnesses and Negative-Scalar Counterexample -/

/-- Concrete `[Nontrivial]` positive witness: `![-1, 1]` belongs to `meanZeroSubspace (Fin 2)`. -/
theorem mem_meanZeroSubspace_fin_two :
    (![(-1 : ℝ), 1] : Fin 2 → ℝ) ∈ meanZeroSubspace (Fin 2) := by
  rw [mem_meanZeroSubspace_iff, Fin.sum_univ_two]; norm_num
/-- Concrete `[Nontrivial]` negative witness: `(1 : Fin 2 → ℝ) ∉ meanZeroSubspace (Fin 2)`. -/
theorem one_notMem_meanZeroSubspace_fin_two :
    (1 : Fin 2 → ℝ) ∉ meanZeroSubspace (Fin 2) := by
  rw [mem_meanZeroSubspace_iff, Fin.sum_univ_two]; norm_num

/-- On `K₂` (`(⊤ : SimpleGraph (Fin 2))`), `![-1, 1]` achieves Moran's $\mathcal{I} = -1$. -/
theorem moranI_top_fin_two :
    moranI ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) ![(-1 : ℝ), 1] = -1 := by
  rw [moranI_of_mem_meanZeroSubspace _ mem_meanZeroSubspace_fin_two]
  simp only [moranTotalWeight_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    Fin.isValue, adjMatrix_apply, top_adj, ne_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]; norm_num
/-- For `K₂`, the achievable Moran range over nonzero mean-zero vectors is `{-1}`. -/
theorem moranRange_top_fin_two :
    moranRange ((⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ) = {-1} := by
  ext r; simp only [mem_moranRange_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨x, hx_mem, hx_ne, hr⟩ ↦ ?_, fun hr ↦ ?_⟩
  · have hsum : x 0 + x 1 = 0 := by
      simpa [mem_meanZeroSubspace_iff, Fin.sum_univ_two] using hx_mem
    have hx_eq : x = (-x 0) • ![(-1 : ℝ), 1] := by
      ext i; fin_cases i
      · simp
      · simp; linarith
    have hc_ne : -x 0 ≠ 0 := fun h0 ↦ hx_ne (by rw [hx_eq, h0, zero_smul])
    rw [← hr, hx_eq, moranI_smul_right _ hc_ne, moranI_top_fin_two]
  · subst hr
    refine ⟨![(-1 : ℝ), 1], mem_meanZeroSubspace_fin_two, ?_, moranI_top_fin_two⟩
    intro h0; have h := congr_fun h0 0; norm_num at h
private lemma mem_meanZeroSubspace_checkerboard_fin_four :
    (![(1 : ℝ), -1, 1, -1] : Fin 4 → ℝ) ∈ meanZeroSubspace (Fin 4) := by
  rw [mem_meanZeroSubspace_iff, Fin.sum_univ_four]; norm_num
private lemma mem_meanZeroSubspace_clustered_fin_four :
    (![(1 : ℝ), 1, -1, -1] : Fin 4 → ℝ) ∈ meanZeroSubspace (Fin 4) := by
  rw [mem_meanZeroSubspace_iff, Fin.sum_univ_four]; norm_num
/-- On `pathGraph 4`, the checkerboard vector `![1, -1, 1, -1]` achieves `moranI = -1`. -/
theorem moranI_pathGraph_four_checkerboard :
    moranI ((pathGraph 4).adjMatrix ℝ) ![(1 : ℝ), -1, 1, -1] = -1 := by
  rw [moranI_of_mem_meanZeroSubspace _ mem_meanZeroSubspace_checkerboard_fin_four]
  simp only [moranTotalWeight_def, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
    Fin.isValue, adjMatrix_apply, pathGraph_adj]; norm_num
/-- On `pathGraph 4`, the clustered vector `![1, 1, -1, -1]` achieves `moranI = 1 / 3`. -/
theorem moranI_pathGraph_four_clustered :
    moranI ((pathGraph 4).adjMatrix ℝ) ![(1 : ℝ), 1, -1, -1] = 1 / 3 := by
  rw [moranI_of_mem_meanZeroSubspace _ mem_meanZeroSubspace_clustered_fin_four]
  simp only [moranTotalWeight_def, dotProduct, Matrix.mulVec, Fin.sum_univ_four,
    Fin.isValue, adjMatrix_apply, pathGraph_adj]; norm_num
private lemma cycleGraph_four_adj_iff (i j : Fin 4) :
    (cycleGraph 4).Adj i j ↔
      (i = 0 ∧ (j = 1 ∨ j = 3)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨
        (i = 2 ∧ (j = 1 ∨ j = 3)) ∨ (i = 3 ∧ (j = 2 ∨ j = 0)) := by
  fin_cases i <;> fin_cases j <;> decide
/-- On `cycleGraph 4`, the checkerboard vector `![1, -1, 1, -1]` achieves `moranI = -1`. -/
theorem moranI_cycleGraph_four_checkerboard :
    moranI ((cycleGraph 4).adjMatrix ℝ) ![(1 : ℝ), -1, 1, -1] = -1 := by
  rw [moranI_of_mem_meanZeroSubspace _ mem_meanZeroSubspace_checkerboard_fin_four,
    moranTotalWeight_adjMatrix (cycleGraph 4)]
  have hcard : (cycleGraph 4).edgeFinset.card = 4 := by decide
  rw [hcard]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.isValue, adjMatrix_apply,
    cycleGraph_four_adj_iff]; norm_num
/-- On `cycleGraph 4`, the clustered vector `![1, 1, -1, -1]` achieves `moranI = 0`. -/
theorem moranI_cycleGraph_four_clustered :
    moranI ((cycleGraph 4).adjMatrix ℝ) ![(1 : ℝ), 1, -1, -1] = 0 := by
  rw [moranI_of_mem_meanZeroSubspace _ mem_meanZeroSubspace_clustered_fin_four,
    moranTotalWeight_adjMatrix (cycleGraph 4)]
  have hcard : (cycleGraph 4).edgeFinset.card = 4 := by decide
  rw [hcard]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.isValue, adjMatrix_apply,
    cycleGraph_four_adj_iff]; norm_num

/-- Negative left-rescaling counterexample on `Fin 2`: there exist `W ≠ 0`, `centerVec v ≠ 0`, and
`α ≠ 0` such that `moranI (α • W) v ≠ moranI W v`. -/
theorem moranI_smul_left_neg_counterexample :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (α : ℝ),
      W ≠ 0 ∧ ProbabilityTheory.centerVec v ≠ 0 ∧ α ≠ 0 ∧
        moranI (α • W) v ≠ moranI W v := by
  refine ⟨(⊤ : SimpleGraph (Fin 2)).adjMatrix ℝ, ![(-1 : ℝ), 1], -1, ?_, ?_, by norm_num, ?_⟩
  · intro h0; have h := congr_fun (congr_fun h0 0) 1; simp at h
  · rw [centerVec_eq_self_of_mem_meanZeroSubspace mem_meanZeroSubspace_fin_two]
    intro h0; have h := congr_fun h0 0; norm_num at h
  · rw [neg_one_smul, moranI_neg_left, moranI_top_fin_two]; norm_num

end Papers.arxiv_2112_10708
