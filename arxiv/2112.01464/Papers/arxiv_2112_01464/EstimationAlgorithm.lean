module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İlker Bayram, "Time-Series Estimation from
   Randomly Time-Warped Observations", arXiv:2112.01464 (v1), https://arxiv.org/abs/2112.01464.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2112_01464.DirichletCentrality
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Laplacian Construction, Central-Subset Estimation, and Overlap-Add Windowing

This module formalizes the complete signal estimation pipeline of Sections 3.3, 3.4, and 5 of
İlker Bayram, *Time-Series Estimation from Randomly Time-Warped Observations*
(`arXiv:2112.01464v1`):

- **Algorithm 2 (`algo:Lap`)**: constructing the density-normalized, symmetrized
  $M$-nearest-neighbor graph Laplacian matrix `algoLap` from observed time-series vectors
  $f_0, \dots, f_{N-1}$;
- **Row-sparsity bound (`main.tex:327`)**: bounding the number of non-zero entries in each row of
  `algoLap` by $M + 1$;
- **Algorithm 3 (`algo:complete`)**: ranking observations by increasing Dirichlet temperature
  variance `algoCenter` and averaging the $K$ most central signals (`algoComplete`), with
  convex-hull and $\ell_2$-approximation bounds;
- **Overlap-add chunking (`main.tex:391`)**: partition-of-unity windowing consistency for long
  signals (`overlapAddEstimate`).

## Main declarations

- `Papers.arxiv_2112_01464.pairwiseSqDist`: squared $\ell_2$ distance
  $d_{ij} = \|f_i - f_j\|_2^2$.
- `Papers.arxiv_2112_01464.neighborThreshold`: $M^{\text{th}}$ smallest distance $\tau_i$ among
  $\{d_{ij}\}_{j \ne i}$.
- `Papers.arxiv_2112_01464.medianBandwidth`: bandwidth parameter
  $\varepsilon = \mathrm{median}(\tau_i)/3$.
- `Papers.arxiv_2112_01464.prunedAffinity`: symmetric $M$-neighbor pruned Gaussian affinity.
- `Papers.arxiv_2112_01464.normalizedAffinity`: Lafon–Keller–Coifman density-normalized
  affinity $w_{ij} / (d_i d_j)$.
- `Papers.arxiv_2112_01464.algoLap`: graph Laplacian $L$ output by Algorithm 2 (`algo:Lap`), with
  symmetry (`algoLap_isSymm`), zero row sums (`algoLap_mulVec_one_eq_zero`), positive
  semidefiniteness (`algoLap_posSemidef`), and row sparsity (`algoLap_row_nonzero_card_le`).
- `Papers.arxiv_2112_01464.topKCentralAverage`, `Papers.arxiv_2112_01464.algoComplete`:
  Algorithm 3 (`algo:complete`), returning the average of the $K$ most central observations,
  together with `algoComplete_one_mem_range`, `algoComplete_mem_convexHull`, and
  `algoComplete_norm_sub_le`.
- `Papers.arxiv_2112_01464.overlapAddEstimate`: tapered partition-of-unity overlap-add
  estimator for chunked long signals (`main.tex:391`).

## Source correspondence

- `main.tex`:
  - `algo:Lap` (`main.tex:294-312`): `pairwiseSqDist`, `neighborThreshold`, `medianBandwidth`,
    `prunedAffinity`, `nodeDegree`, `normalizedAffinity`, `algoLap`, `algoLap_isSymm`,
    `algoLap_mulVec_one_eq_zero`, `algoLap_posSemidef`
  - `algo:complete` (`main.tex:316-323`): `topKCentralAverage`, `algoComplete`,
    `algoComplete_one_mem_range`, `algoComplete_mem_convexHull`, `algoComplete_norm_sub_le`
  - Subsection 3.4 (`main.tex:326-327`): `algoLap_row_nonzero_card_le`
  - Section 5 (`sec:outlook`, `main.tex:391`): `overlapAddEstimate`,
    `overlapAddEstimate_eq_of_exact`, `abs_overlapAddEstimate_sub_le`
-/

public section

open Filter Finset Matrix SimpleGraph
open scoped Real

namespace Papers.arxiv_2112_01464

section AlgorithmTwo

variable {N D : ℕ}

/-- Squared Euclidean distance $d_{ij} = \|f_i - f_j\|_2^2$ between two observed time-series
vectors in $\mathbb{R}^D$. -/
noncomputable def pairwiseSqDist (f : Fin N → EuclideanSpace ℝ (Fin D)) (i j : Fin N) : ℝ :=
  ‖f i - f j‖ ^ 2

/-- Distance from a vector to itself is `0`. -/
@[simp]
theorem pairwiseSqDist_self (f : Fin N → EuclideanSpace ℝ (Fin D)) (i : Fin N) :
    pairwiseSqDist f i i = 0 := by
  simp [pairwiseSqDist]

/-- Symmetry of `pairwiseSqDist`. -/
theorem pairwiseSqDist_symm (f : Fin N → EuclideanSpace ℝ (Fin D)) (i j : Fin N) :
    pairwiseSqDist f i j = pairwiseSqDist f j i := by
  simp [pairwiseSqDist, norm_sub_rev]

/-- Non-negativity of `pairwiseSqDist`. -/
theorem pairwiseSqDist_nonneg (f : Fin N → EuclideanSpace ℝ (Fin D)) (i j : Fin N) :
    0 ≤ pairwiseSqDist f i j :=
  sq_nonneg _

/-- Threshold $\tau_i$: the `M`-th smallest member (1-indexed, for `M ≥ 1`) of the multiset of
squared distances $\{d_{ij}\}_{j \ne i}$. -/
noncomputable def neighborThreshold (f : Fin N → EuclideanSpace ℝ (Fin D)) (M : ℕ) (i : Fin N) :
    ℝ :=
  (((Finset.univ.erase i).val.map (pairwiseSqDist f i)).sort (· ≤ ·)).getD (M - 1) 0

/-- Bandwidth parameter $\varepsilon = \mathrm{median}(\tau_i) / 3$ in Algorithm 2 (`algo:Lap`). -/
noncomputable def medianBandwidth (f : Fin N → EuclideanSpace ℝ (Fin D)) (M : ℕ) : ℝ :=
  ((Finset.univ.val.map (neighborThreshold f M)).sort (· ≤ ·)).getD (N / 2) 0 / 3

/-- Symmetrized $M$-neighbor pruned Gaussian affinity weight $W^{(1)}_{ij}$ resulting from lines
4–11 of Algorithm 2 (`algo:Lap`): for distinct `i ≠ j`, equals $\exp(-d_{ij} / \varepsilon)$ when
$d_{ij} \le \tau_{\max(i, j)}$ and `0` otherwise. -/
noncomputable def prunedAffinity (f : Fin N → EuclideanSpace ℝ (Fin D)) (M : ℕ) (i j : Fin N) :
    ℝ :=
  if i = j then 0
  else if pairwiseSqDist f i j ≤ neighborThreshold f M (max i j) then
    Real.exp (-pairwiseSqDist f i j / medianBandwidth f M)
  else 0

/-- Diagonal entries of `prunedAffinity` vanish. -/
@[simp]
theorem prunedAffinity_self (f : Fin N → EuclideanSpace ℝ (Fin D)) (M : ℕ) (i : Fin N) :
    prunedAffinity f M i i = 0 := by
  simp [prunedAffinity]

/-- Symmetry of `prunedAffinity` (`w_{ij} = w_{ji}`). -/
theorem prunedAffinity_symm (f : Fin N → EuclideanSpace ℝ (Fin D)) (M : ℕ) (i j : Fin N) :
    prunedAffinity f M i j = prunedAffinity f M j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [prunedAffinity, hij, Ne.symm hij, ↓reduceIte,
      pairwiseSqDist_symm f i j, max_comm i j]

/-- Non-negativity of `prunedAffinity` (`w_{ij} ≥ 0`). -/
theorem prunedAffinity_nonneg (f : Fin N → EuclideanSpace ℝ (Fin D)) (M : ℕ) (i j : Fin N) :
    0 ≤ prunedAffinity f M i j := by
  simp only [prunedAffinity]
  split_ifs
  · exact le_rfl
  · exact Real.exp_nonneg _
  · exact le_rfl

/-- Row affinity sum $d_i = \sum_{j \ne i} W^{(1)}_{ij}$ used in the density normalization step
(line 12 of Algorithm 2). -/
noncomputable def nodeDegree (f : Fin N → EuclideanSpace ℝ (Fin D)) (M : ℕ) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, prunedAffinity f M i j

/-- Non-negativity of `nodeDegree`. -/
theorem nodeDegree_nonneg (f : Fin N → EuclideanSpace ℝ (Fin D)) (M : ℕ) (i : Fin N) :
    0 ≤ nodeDegree f M i :=
  Finset.sum_nonneg fun j _ ↦ prunedAffinity_nonneg f M i j

/-- Lafon–Keller–Coifman density-normalized affinity $w_{ij} = W^{(1)}_{ij} / (d_i d_j)$ for
$i \ne j$, and `0` on the diagonal (line 13 of Algorithm 2). -/
noncomputable def normalizedAffinity (f : Fin N → EuclideanSpace ℝ (Fin D)) (M : ℕ)
    (i j : Fin N) : ℝ :=
  if i = j then 0
  else prunedAffinity f M i j / (nodeDegree f M i * nodeDegree f M j)

/-- Diagonal entries of `normalizedAffinity` vanish. -/
@[simp]
theorem normalizedAffinity_self (f : Fin N → EuclideanSpace ℝ (Fin D)) (M : ℕ) (i : Fin N) :
    normalizedAffinity f M i i = 0 := by
  simp [normalizedAffinity]

/-- Symmetry of `normalizedAffinity`. -/
theorem normalizedAffinity_symm (f : Fin N → EuclideanSpace ℝ (Fin D)) (M : ℕ) (i j : Fin N) :
    normalizedAffinity f M i j = normalizedAffinity f M j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [normalizedAffinity, hij, Ne.symm hij, ↓reduceIte,
      prunedAffinity_symm f M i j, mul_comm (nodeDegree f M i)]

/-- Non-negativity of `normalizedAffinity`. -/
theorem normalizedAffinity_nonneg (f : Fin N → EuclideanSpace ℝ (Fin D)) (M : ℕ) (i j : Fin N) :
    0 ≤ normalizedAffinity f M i j := by
  simp only [normalizedAffinity]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (prunedAffinity_nonneg f M i j)
      (mul_nonneg (nodeDegree_nonneg f M i) (nodeDegree_nonneg f M j))

/-- When every vertex has positive pruned degree (`0 < nodeDegree f M i`), the support graph of
`normalizedAffinity` coincides with the support graph of `prunedAffinity`. -/
theorem normalizedSupportGraph_eq_prunedSupportGraph
    (f : Fin N → EuclideanSpace ℝ (Fin D)) (M : ℕ)
    (hdeg : ∀ i : Fin N, 0 < nodeDegree f M i) :
    SimpleGraph.weightedSupportGraph (normalizedAffinity_symm f M) =
      SimpleGraph.weightedSupportGraph (prunedAffinity_symm f M) := by
  ext i j
  simp only [SimpleGraph.weightedSupportGraph_adj, normalizedAffinity]
  constructor
  · rintro ⟨hij, hpos⟩
    simp only [hij, ↓reduceIte] at hpos
    refine ⟨hij, ?_⟩
    by_contra hle
    push Not at hle
    have h0 : prunedAffinity f M i j = 0 := le_antisymm hle (prunedAffinity_nonneg f M i j)
    simp [h0] at hpos
  · rintro ⟨hij, hpos⟩
    refine ⟨hij, ?_⟩
    simp only [hij, ↓reduceIte]
    exact div_pos hpos (mul_pos (hdeg i) (hdeg j))

/-- Algorithm 2 (`algo:Lap`) of `arXiv:2112.01464v1`: the combinatorial graph Laplacian matrix
$L = L_{w}$ constructed from observations `f : Fin N → EuclideanSpace ℝ (Fin D)` and neighbor
parameter `M`. -/
noncomputable def algoLap (f : Fin N → EuclideanSpace ℝ (Fin D)) (M : ℕ) :
    Matrix (Fin N) (Fin N) ℝ :=
  SimpleGraph.edgeWeightLapMatrix (normalizedAffinity f M)

/-- The Laplacian matrix constructed by Algorithm 2 is symmetric. -/
theorem algoLap_isSymm (f : Fin N → EuclideanSpace ℝ (Fin D)) (M : ℕ) :
    (algoLap f M).IsSymm :=
  SimpleGraph.isSymm_edgeWeightLapMatrix (normalizedAffinity_symm f M)

/-- The all-ones vector lies in the kernel of the Laplacian matrix constructed by Algorithm 2. -/
theorem algoLap_mulVec_one_eq_zero (f : Fin N → EuclideanSpace ℝ (Fin D)) (M : ℕ) :
    algoLap f M *ᵥ (1 : Fin N → ℝ) = 0 :=
  SimpleGraph.edgeWeightLapMatrix_mulVec_one_eq_zero (normalizedAffinity f M)

/-- The Laplacian matrix constructed by Algorithm 2 is positive semidefinite. -/
theorem algoLap_posSemidef (f : Fin N → EuclideanSpace ℝ (Fin D)) (M : ℕ) :
    (algoLap f M).PosSemidef :=
  SimpleGraph.posSemidef_edgeWeightLapMatrix
    (normalizedAffinity_symm f M) (normalizedAffinity_nonneg f M)

/-- Row-sparsity bound (`main.tex:327`): if vertex `i` has at most `M` non-zero off-diagonal
affinities, then row `i` of `algoLap f M` has at most `M + 1` non-zero entries. -/
theorem algoLap_row_nonzero_card_le (f : Fin N → EuclideanSpace ℝ (Fin D)) (M : ℕ) (i : Fin N)
    (hdeg_card : ((Finset.univ.erase i).filter fun j ↦ normalizedAffinity f M i j ≠ 0).card ≤ M) :
    (Finset.univ.filter fun j ↦ algoLap f M i j ≠ 0).card ≤ M + 1 := by
  have hsub : (Finset.univ.filter fun j ↦ algoLap f M i j ≠ 0) ⊆
      insert i ((Finset.univ.erase i).filter fun j ↦ normalizedAffinity f M i j ≠ 0) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_cases hij : j = i
    · subst hij; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨hij, ?_⟩
      rw [algoLap, SimpleGraph.edgeWeightLapMatrix_apply_of_ne _ (Ne.symm hij), neg_ne_zero] at hj
      exact hj
  calc
    (Finset.univ.filter fun j ↦ algoLap f M i j ≠ 0).card
      ≤ (insert i ((Finset.univ.erase i).filter fun j ↦ normalizedAffinity f M i j ≠ 0)).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.univ.erase i).filter fun j ↦ normalizedAffinity f M i j ≠ 0).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ M + 1 := Nat.add_le_add_right hdeg_card 1

end AlgorithmTwo

section AlgorithmThree

variable {N D : ℕ}

/-- Average of the `K` observations with smallest inverse centrality scores `c : Fin N → ℝ`
(`1 ≤ K ≤ N`), sorted via `Tuple.sort c`. -/
@[expose]
noncomputable def topKCentralAverage (f : Fin N → EuclideanSpace ℝ (Fin D))
    (c : Fin N → ℝ) (K : ℕ) (hK : K ≤ N) : EuclideanSpace ℝ (Fin D) :=
  (K : ℝ)⁻¹ • ∑ r : Fin K, f (Tuple.sort c ⟨r.1, lt_of_lt_of_le r.2 hK⟩)

/-- Unfolded formula for `topKCentralAverage`. -/
theorem topKCentralAverage_def (f : Fin N → EuclideanSpace ℝ (Fin D))
    (c : Fin N → ℝ) (K : ℕ) (hK : K ≤ N) :
    topKCentralAverage f c K hK =
      (K : ℝ)⁻¹ • ∑ r : Fin K, f (Tuple.sort c ⟨r.1, lt_of_lt_of_le r.2 hK⟩) :=
  rfl

/-- For `K = 1`, `topKCentralAverage` selects a single observed signal in `Set.range f`. -/
theorem topKCentralAverage_one_mem_range (f : Fin N → EuclideanSpace ℝ (Fin D))
    (c : Fin N → ℝ) (h1 : 1 ≤ N) :
    topKCentralAverage f c 1 h1 ∈ Set.range f := by
  refine ⟨Tuple.sort c ⟨0, h1⟩, ?_⟩
  simp [topKCentralAverage_def]

/-- For `1 ≤ K ≤ N`, `topKCentralAverage` belongs to the convex hull of the observed vectors
`Set.range f`. -/
theorem topKCentralAverage_mem_convexHull (f : Fin N → EuclideanSpace ℝ (Fin D))
    (c : Fin N → ℝ) {K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N) :
    topKCentralAverage f c K hKN ∈ convexHull ℝ (Set.range f) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hK1)
  have hcm : (Finset.univ : Finset (Fin K)).centerMass (fun _ ↦ (1 : ℝ))
      (fun r : Fin K ↦ f (Tuple.sort c ⟨r.1, lt_of_lt_of_le r.2 hKN⟩)) =
      topKCentralAverage f c K hKN := by
    simp [Finset.centerMass, topKCentralAverage_def]
  rw [← hcm]
  refine Finset.centerMass_mem_convexHull _ (fun _ _ ↦ zero_le_one) ?_ (fun r _ ↦ ⟨_, rfl⟩)
  simpa using hKpos

/-- If every one of the `K` most central observations approximates a target signal `fTrue`
within `δ` in $\ell_2$ norm, then `topKCentralAverage` also approximates `fTrue` within `δ`. -/
theorem topKCentralAverage_norm_sub_le (f : Fin N → EuclideanSpace ℝ (Fin D))
    (c : Fin N → ℝ) {K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N)
    (fTrue : EuclideanSpace ℝ (Fin D)) {δ : ℝ}
    (hclose : ∀ r : Fin K, ‖f (Tuple.sort c ⟨r.1, lt_of_lt_of_le r.2 hKN⟩) - fTrue‖ ≤ δ) :
    ‖topKCentralAverage f c K hKN - fTrue‖ ≤ δ := by
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hK1)
  have hKne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
  have hfTrue : fTrue = (K : ℝ)⁻¹ • ∑ _r : Fin K, fTrue := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, inv_mul_cancel₀ hKne, one_smul]
  rw [topKCentralAverage_def]
  conv_lhs => rw [hfTrue, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hKpos)]
  calc
    (K : ℝ)⁻¹ * ‖∑ r : Fin K, (f (Tuple.sort c ⟨r.1, lt_of_lt_of_le r.2 hKN⟩) - fTrue)‖
      ≤ (K : ℝ)⁻¹ * ∑ r : Fin K, ‖f (Tuple.sort c ⟨r.1, lt_of_lt_of_le r.2 hKN⟩) - fTrue‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hKpos.le)
    _ ≤ (K : ℝ)⁻¹ * ∑ _r : Fin K, δ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hclose r) (inv_nonneg.mpr hKpos.le)
    _ = δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hKne, one_mul]

/-- Algorithm 3 (`algo:complete`) of `arXiv:2112.01464v1`: constructs the normalized
$M$-nearest-neighbor Laplacian via Algorithm 2, computes Dirichlet temperature variance scores via
Algorithm 1 across `J` seed pairs, and averages the `K` most central observations. -/
noncomputable def algoComplete (f : Fin N → EuclideanSpace ℝ (Fin D)) (M : ℕ)
    (hconn : (SimpleGraph.weightedSupportGraph (normalizedAffinity_symm f M)).Connected)
    (J : ℕ) (seeds : Fin J → DistinctSeedPair (Fin N))
    (K : ℕ) (hK : K ≤ N) : EuclideanSpace ℝ (Fin D) :=
  topKCentralAverage f
    (algoCenter (normalizedAffinity_symm f M) (normalizedAffinity_nonneg f M) hconn J seeds)
    K hK

/-- For `K = 1`, Algorithm 3 returns one of the observed vectors in `Set.range f`. -/
theorem algoComplete_one_mem_range (f : Fin N → EuclideanSpace ℝ (Fin D)) (M : ℕ)
    (hconn : (SimpleGraph.weightedSupportGraph (normalizedAffinity_symm f M)).Connected)
    (J : ℕ) (seeds : Fin J → DistinctSeedPair (Fin N)) (h1 : 1 ≤ N) :
    algoComplete f M hconn J seeds 1 h1 ∈ Set.range f :=
  topKCentralAverage_one_mem_range f _ h1

/-- For `1 ≤ K ≤ N`, the prototype signal estimated by Algorithm 3 lies in the convex hull of
the observed vectors `Set.range f`. -/
theorem algoComplete_mem_convexHull (f : Fin N → EuclideanSpace ℝ (Fin D)) (M : ℕ)
    (hconn : (SimpleGraph.weightedSupportGraph (normalizedAffinity_symm f M)).Connected)
    (J : ℕ) (seeds : Fin J → DistinctSeedPair (Fin N))
    {K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N) :
    algoComplete f M hconn J seeds K hKN ∈ convexHull ℝ (Set.range f) :=
  topKCentralAverage_mem_convexHull f _ hK1 hKN

/-- If the `K` most central observations selected by Algorithm 3 each lie within `δ` of a target
signal `fTrue` in $\ell_2$ norm, then `algoComplete` lies within `δ` of `fTrue`. -/
theorem algoComplete_norm_sub_le (f : Fin N → EuclideanSpace ℝ (Fin D)) (M : ℕ)
    (hconn : (SimpleGraph.weightedSupportGraph (normalizedAffinity_symm f M)).Connected)
    (J : ℕ) (seeds : Fin J → DistinctSeedPair (Fin N))
    {K : ℕ} (hK1 : 1 ≤ K) (hKN : K ≤ N)
    (fTrue : EuclideanSpace ℝ (Fin D)) {δ : ℝ}
    (hclose : ∀ r : Fin K, ‖f (Tuple.sort
      (algoCenter (normalizedAffinity_symm f M) (normalizedAffinity_nonneg f M) hconn J seeds)
      ⟨r.1, lt_of_lt_of_le r.2 hKN⟩) - fTrue‖ ≤ δ) :
    ‖algoComplete f M hconn J seeds K hKN - fTrue‖ ≤ δ :=
  topKCentralAverage_norm_sub_le f _ hK1 hKN fTrue hclose

end AlgorithmThree

section OverlapAddWindowing

/-- Overlap-add chunked signal reconstruction $\hat{f}_{\mathrm{OA}}(t) = \sum_{m=0}^{T-1} w_m(t)
\hat{f}^{(m)}(t)$ described in Section 5 (`sec:outlook`, `main.tex:391`). -/
@[expose]
def overlapAddEstimate (T : ℕ) (win est : Fin T → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ m : Fin T, win m t * est m t

/-- Unfolded formula for `overlapAddEstimate`. -/
theorem overlapAddEstimate_def (T : ℕ) (win est : Fin T → ℝ → ℝ) (t : ℝ) :
    overlapAddEstimate T win est t = ∑ m : Fin T, win m t * est m t :=
  rfl

/-- If the tapered windows form a partition of unity ($\sum_m w_m(t) = 1$) and every chunk
estimate agrees with `f(t)`, then `overlapAddEstimate` recovers `f(t)` exactly. -/
theorem overlapAddEstimate_eq_of_exact (T : ℕ) (win est : Fin T → ℝ → ℝ) (f : ℝ → ℝ) (t : ℝ)
    (hpart : ∑ m : Fin T, win m t = 1)
    (hexact : ∀ m : Fin T, est m t = f t) :
    overlapAddEstimate T win est t = f t := by
  simp only [overlapAddEstimate_def, hexact, ← Finset.sum_mul, hpart, one_mul]

/-- If the tapered windows are non-negative and sum to `1`, and every chunk estimate approximates
`f(t)` within `δ`, then `overlapAddEstimate` approximates `f(t)` within `δ`. -/
theorem abs_overlapAddEstimate_sub_le (T : ℕ) (win est : Fin T → ℝ → ℝ) (f : ℝ → ℝ) (t δ : ℝ)
    (hnonneg : ∀ m : Fin T, 0 ≤ win m t)
    (hpart : ∑ m : Fin T, win m t = 1)
    (hclose : ∀ m : Fin T, |est m t - f t| ≤ δ) :
    |overlapAddEstimate T win est t - f t| ≤ δ := by
  have hft : f t = ∑ m : Fin T, win m t * f t := by
    rw [← Finset.sum_mul, hpart, one_mul]
  rw [overlapAddEstimate_def, hft, ← Finset.sum_sub_distrib]
  calc
    |∑ m : Fin T, (win m t * est m t - win m t * f t)|
      ≤ ∑ m : Fin T, |win m t * est m t - win m t * f t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : Fin T, win m t * δ := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hfac : win m t * est m t - win m t * f t = win m t * (est m t - f t) := by ring
        rw [hfac, abs_mul, abs_of_nonneg (hnonneg m)]
        exact mul_le_mul_of_nonneg_left (hclose m) (hnonneg m)
    _ = δ := by
        rw [← Finset.sum_mul, hpart, one_mul]

end OverlapAddWindowing

end Papers.arxiv_2112_01464
