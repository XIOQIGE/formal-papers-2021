module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leigh A Roberts, "On the derivation of the
   Khmaladze transforms", arXiv:2101.07795, https://arxiv.org/abs/2101.07795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Discrete Grid Approximations and Time-Changed Brownian Motion

This module formalizes Section 2.1, the Section 2.3 preamble, and Section 2.3.1 of Leigh A
Roberts, *On the derivation of the Khmaladze transforms* (`arXiv:2101.07795`), in Lean with
standard axioms. Given a real probability distribution partitioned across a strictly increasing
finite grid $x_1 < \dots < x_N < x_{N+1} = \infty$, we construct the half-open grid cells, cell
probability simplex, discrete atomic probability law, and right-continuous step cumulative
distribution function $P$, followed by the diagonal and accumulation matrices and the
linear-algebraic construction of $P$-Brownian motion.

## Main declarations

- **Section 2.1**: `Papers.arxiv_2101_07795.gridCell`,
  `Papers.arxiv_2101_07795.gridCellProb`, `Papers.arxiv_2101_07795.sum_gridCellProb_eq_one`,
  `Papers.arxiv_2101_07795.gridStdSimplex`, `Papers.arxiv_2101_07795.discreteGridMeasure`,
  `Papers.arxiv_2101_07795.discreteGridCdf`,
  `Papers.arxiv_2101_07795.discreteGridCdf_eq_sum_ic_of_mem_gridCell`,
  `Papers.arxiv_2101_07795.discreteGridCdf_jump_of_strictMono`,
  `Papers.arxiv_2101_07795.discreteGridCdf_eq_zero_of_lt`,
  `Papers.arxiv_2101_07795.discreteGridCdf_eq_one_of_le`,
  `Papers.arxiv_2101_07795.integral_discreteGridMeasure`.
- **Section 2.3 preamble & Section 2.3.1**: `Papers.arxiv_2101_07795.diagProbMatrix`,
  `Papers.arxiv_2101_07795.diagSqrtProbMatrix`, `Papers.arxiv_2101_07795.accumMatrix`,
  `Papers.arxiv_2101_07795.prefixOnesVec`, `Papers.arxiv_2101_07795.onesVec`,
  `Papers.arxiv_2101_07795.bmIncrementVec`, `Papers.arxiv_2101_07795.bmVec`,
  `Papers.arxiv_2101_07795.bmAt`, `Papers.arxiv_2101_07795.covariance_bmAt`,
  `Papers.arxiv_2101_07795.variance_bmAt_sub_bmAt_of_mem_gridCell`.

## Source correspondence

From `main.tex` (`arXiv:2101.07795`):

- Section 2.1 (``, lines 95–113): `Papers.arxiv_2101_07795.gridCell`,
  `Papers.arxiv_2101_07795.gridCellProb`, `Papers.arxiv_2101_07795.notMem_gridCell_of_ne`,
  `Papers.arxiv_2101_07795.measureReal_singleton_le_gridCellProb`,
  `Papers.arxiv_2101_07795.sum_gridCellProb_eq_one`, `Papers.arxiv_2101_07795.gridStdSimplex`,
  `Papers.arxiv_2101_07795.discreteGridMeasure`, `Papers.arxiv_2101_07795.discreteGridCdf`,
  `Papers.arxiv_2101_07795.discreteGridCdf_eq_sum_ic_of_mem_gridCell`,
  `Papers.arxiv_2101_07795.discreteGridCdf_jump_of_strictMono`,
  `Papers.arxiv_2101_07795.discreteGridCdf_eq_zero_of_lt`,
  `Papers.arxiv_2101_07795.discreteGridCdf_eq_one_of_le`,
  `Papers.arxiv_2101_07795.integral_discreteGridMeasure`,
  `Papers.arxiv_2101_07795.integral_sq_discreteGridMeasure`.
- Section 2.3 preamble (lines 243–258): `Papers.arxiv_2101_07795.diagProbMatrix`,
  `Papers.arxiv_2101_07795.diagSqrtProbMatrix`,
  `Papers.arxiv_2101_07795.diagSqrtProbMatrix_mul_self`,
  `Papers.arxiv_2101_07795.accumMatrix`,
  `Papers.arxiv_2101_07795.mulVec_accumMatrix_apply`,
  `Papers.arxiv_2101_07795.prefixOnesVec`, `Papers.arxiv_2101_07795.accumMatrix_row`,
  `Papers.arxiv_2101_07795.prefixOnesVec_dotProduct`, `Papers.arxiv_2101_07795.onesVec`,
  `Papers.arxiv_2101_07795.onesVec_dotProduct_diagProbMatrix_mulVec`.
- Section 2.3.1 (``, lines 259–301): `Papers.arxiv_2101_07795.bmIncrementVec`,
  `Papers.arxiv_2101_07795.covMatrix_map_bmIncrementVec`,
  `Papers.arxiv_2101_07795.bmVec`, `Papers.arxiv_2101_07795.covMatrix_map_bmVec`,
  `Papers.arxiv_2101_07795.bmAt`,
  `Papers.arxiv_2101_07795.bmAt_eq_prefixOnesVec_dotProduct_of_mem_gridCell`,
  `Papers.arxiv_2101_07795.map_bmAt_stdGaussian`,
  `Papers.arxiv_2101_07795.covariance_bmAt`,
  `Papers.arxiv_2101_07795.covariance_bmAt_of_mem_gridCell`,
  `Papers.arxiv_2101_07795.bmAt_sub_bmAt_eq_sub_prefixOnesVec_dotProduct`,
  `Papers.arxiv_2101_07795.variance_bmAt_sub_bmAt_of_mem_gridCell`.
-/

@[expose] public section

noncomputable section

open Convexity Filter MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2101_07795

/-! ### Section 2.1: Grid Discretization, Cell Simplex, and Right-Continuous Step CDF -/

section GridCells
variable {N : ℕ}
/-- The $j$-th cell of a grid $x : \mathrm{Fin}\,N \to \mathbb{R}$, equal to $[x_j, x_{j+1})$ when
$j + 1 < N$ and $[x_j, \infty)$ when $j + 1 = N$. -/
def gridCell (x : Fin N → ℝ) (j : Fin N) : Set ℝ :=
  if h : j.val + 1 < N then Set.Ico (x j) (x ⟨j.val + 1, h⟩) else Set.Ici (x j)
lemma gridCell_def (x : Fin N → ℝ) (j : Fin N) : gridCell x j =
      if h : j.val + 1 < N then Set.Ico (x j) (x ⟨j.val + 1, h⟩) else Set.Ici (x j) := rfl

/-- For $j + 1 < N$, `gridCell x j` is the half-open interval $[x_j, x_{j+1})$. -/
lemma gridCell_of_lt (x : Fin N → ℝ) {j : Fin N} (h : j.val + 1 < N) :
    gridCell x j = Set.Ico (x j) (x ⟨j.val + 1, h⟩) := by simp [gridCell_def, h]

/-- When $j + 1$ is not less than $N$, `gridCell x j` is $[x_j, \infty)$. -/
lemma gridCell_of_not_lt (x : Fin N → ℝ) {j : Fin N} (h : ¬ j.val + 1 < N) :
    gridCell x j = Set.Ici (x j) := by simp [gridCell_def, h]

/-- For the terminal grid index $j + 1 = N$, `gridCell x j` is $[x_j, \infty)$. -/
lemma gridCell_of_succ_eq (x : Fin N → ℝ) {j : Fin N} (h : j.val + 1 = N) :
    gridCell x j = Set.Ici (x j) := gridCell_of_not_lt x (by omega)
@[simp, grind =] lemma gridCell_castSucc {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin n) :
    gridCell x j.castSucc = Set.Ico (x j.castSucc) (x j.succ) :=
  gridCell_of_lt x (Nat.succ_lt_succ j.isLt)
@[simp, grind =] lemma gridCell_last {n : ℕ} (x : Fin (n + 1) → ℝ) :
    gridCell x (Fin.last n) = Set.Ici (x (Fin.last n)) := gridCell_of_not_lt x (by simp)

/-- Every cell `gridCell x j` is Borel measurable. -/
theorem measurableSet_gridCell (x : Fin N → ℝ) (j : Fin N) : MeasurableSet (gridCell x j) := by
  rw [gridCell_def]; split_ifs <;> [exact measurableSet_Ico; exact measurableSet_Ici]

/-- Every point of `gridCell x j` is at least $x_j$. -/
lemma le_of_mem_gridCell {x : Fin N → ℝ} {j : Fin N} {t : ℝ} (ht : t ∈ gridCell x j) : x j ≤ t := by
  rw [gridCell_def] at ht; split_ifs at ht with h; exacts [ht.1, ht]

/-- Under strict monotonicity of $x$, $x_j \in \mathrm{gridCell}\,x\,j$. -/
theorem self_mem_gridCell {x : Fin N → ℝ} (hx : StrictMono x) (j : Fin N) : x j ∈ gridCell x j := by
  rw [gridCell_def]; split_ifs with h; exacts [⟨le_rfl, hx (Nat.lt_succ_self j.val)⟩, le_rfl]

/-- Under strict monotonicity of $x$, any $t \in \mathrm{gridCell}\,x\,j$ satisfies $t < x_k$ for
$j < k$. -/
lemma lt_of_mem_gridCell_of_lt {x : Fin N → ℝ} (hx : StrictMono x) {j k : Fin N} (hjk : j < k)
    {t : ℝ} (ht : t ∈ gridCell x j) : t < x k := by
  have hlt : j.val + 1 < N := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjk) k.isLt
  rw [gridCell_of_lt x hlt] at ht; exact ht.2.trans_le (hx.monotone (Nat.succ_le_of_lt hjk))

/-- Under strict monotonicity of $x$, $x_j \notin \mathrm{gridCell}\,x\,k$ whenever $j \ne k$, so an
atom at $x_j$ belongs to cell $j$ and not to any other cell. -/
theorem notMem_gridCell_of_ne {x : Fin N → ℝ} (hx : StrictMono x) {j k : Fin N} (hjk : j ≠ k) :
    x j ∉ gridCell x k := fun hmem ↦ by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact (hx hlt).not_ge (le_of_mem_gridCell hmem)
  · exact (lt_of_mem_gridCell_of_lt hx hgt hmem).false

/-- Under strict monotonicity of $x$, the cells `gridCell x j` are pairwise disjoint. -/
theorem pairwiseDisjoint_gridCell {x : Fin N → ℝ} (hx : StrictMono x) :
    (Set.univ : Set (Fin N)).PairwiseDisjoint (gridCell x) := by
  intro j _ k _ hjk
  change Disjoint (gridCell x j) (gridCell x k); rw [Set.disjoint_left]; intro t htj htk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact (lt_of_mem_gridCell_of_lt hx hlt htj).not_ge (le_of_mem_gridCell htk)
  · exact (lt_of_mem_gridCell_of_lt hx hgt htk).not_ge (le_of_mem_gridCell htj)

/-- For $t \in \mathrm{gridCell}\,x\,k$ along a strictly increasing grid $x$, $x_j \le t \iff
j \le k$. -/
theorem le_iff_of_mem_gridCell {x : Fin N → ℝ} (hx : StrictMono x) {k j : Fin N} {t : ℝ}
    (ht : t ∈ gridCell x k) : x j ≤ t ↔ j ≤ k :=
  ⟨fun hle ↦ by by_contra! hkj; exact (lt_of_mem_gridCell_of_lt hx hkj ht).not_ge hle,
   fun hjk ↦ (hx.monotone hjk).trans (le_of_mem_gridCell ht)⟩

/-- On a nonempty strictly increasing grid (`[NeZero N]`), the cells `gridCell x j` cover
$[x_0, \infty)$. -/
theorem iUnion_gridCell [NeZero N] {x : Fin N → ℝ} (hx : StrictMono x) :
    (⋃ j : Fin N, gridCell x j) = Set.Ici (x 0) := by
  ext t; simp only [Set.mem_iUnion, Set.mem_Ici]
  refine ⟨fun ⟨j, hj⟩ ↦ (hx.monotone (Fin.zero_le j)).trans (le_of_mem_gridCell hj), fun ht ↦ ?_⟩
  let S : Finset (Fin N) := Finset.univ.filter fun j ↦ x j ≤ t
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ht⟩⟩
  let k : Fin N := S.max' hS
  have hk_le : x k ≤ t := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  refine ⟨k, ?_⟩; rw [gridCell_def]; split_ifs with hlt
  · refine ⟨hk_le, lt_of_not_ge fun hsucc ↦ Nat.not_succ_le_self k.val ?_⟩
    exact Finset.le_max' S ⟨k.val + 1, hlt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsucc⟩)
  · exact hk_le

/-- For $t \in \mathrm{gridCell}\,x\,k$ and $t' \in \mathrm{gridCell}\,x\,l$ with $k \le l$ under
`StrictMono x`, the minimum $\min(t, t')$ lies in `gridCell x k`. -/
theorem min_mem_gridCell_of_le {x : Fin N → ℝ} (hx : StrictMono x) {k l : Fin N} (hkl : k ≤ l)
    {t t' : ℝ} (ht : t ∈ gridCell x k) (ht' : t' ∈ gridCell x l) : min t t' ∈ gridCell x k := by
  rcases eq_or_lt_of_le hkl with rfl | hlt
  · rcases min_choice t t' with hmin | hmin <;> rwa [hmin]
  · rw [min_eq_left ((lt_of_mem_gridCell_of_lt hx hlt ht).trans_le (le_of_mem_gridCell ht')).le]
    exact ht

/-- Real probability mass $p_j = \mu_{\mathbb{R}}(\mathrm{gridCell}\,x\,j)$ of cell $j$. -/
def gridCellProb (μ : Measure ℝ) (x : Fin N → ℝ) (j : Fin N) : ℝ := μ.real (gridCell x j)
lemma gridCellProb_def (μ : Measure ℝ) (x : Fin N → ℝ) (j : Fin N) :
    gridCellProb μ x j = μ.real (gridCell x j) := rfl

/-- Every cell mass `gridCellProb μ x j` is nonnegative. -/
theorem gridCellProb_nonneg (μ : Measure ℝ) (x : Fin N → ℝ) (j : Fin N) :
    0 ≤ gridCellProb μ x j := measureReal_nonneg

/-- Under a finite measure $\mu$ and `StrictMono x`, any atom $\mu_{\mathbb{R}}\{x_j\}$ is included
in `gridCellProb μ x j`. -/
theorem measureReal_singleton_le_gridCellProb (μ : Measure ℝ) [IsFiniteMeasure μ]
    {x : Fin N → ℝ} (hx : StrictMono x) (j : Fin N) : μ.real {x j} ≤ gridCellProb μ x j :=
  measureReal_mono (Set.singleton_subset_iff.mpr (self_mem_gridCell hx j))

/-- Under `StrictMono x`, any atom at $x_j$ is excluded from `gridCell x k` for $k \ne j$. -/
theorem gridCellProb_sdiff_singleton_of_ne (μ : Measure ℝ) {x : Fin N → ℝ} (hx : StrictMono x)
    {j k : Fin N} (hjk : j ≠ k) : μ.real (gridCell x k \ {x j}) = gridCellProb μ x k := by
  rw [sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr (notMem_gridCell_of_ne hx hjk)),
    gridCellProb_def]

/-- On a nonempty strictly increasing grid, the cell masses sum to
$\mu_{\mathbb{R}}([x_0, \infty))$. -/
theorem sum_gridCellProb_eq_measureReal_Ici [NeZero N] (μ : Measure ℝ) [IsFiniteMeasure μ]
    {x : Fin N → ℝ} (hx : StrictMono x) :
    ∑ j : Fin N, gridCellProb μ x j = μ.real (Set.Ici (x 0)) := by
  simp only [gridCellProb_def]
  rw [← measureReal_biUnion_finset ((pairwiseDisjoint_gridCell hx).subset (Set.subset_univ _))
    (fun j _ ↦ measurableSet_gridCell x j)]
  congr 1; simpa using iUnion_gridCell hx

/-- For a probability measure $\mu$ with $\mu(-\infty, x_0) = 0$ and `StrictMono x` (`[NeZero N]`),
the cell probabilities sum to $1$. -/
theorem sum_gridCellProb_eq_one [NeZero N] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {x : Fin N → ℝ} (hx : StrictMono x) (hsupp : μ (Set.Iio (x 0)) = 0) :
    ∑ j : Fin N, gridCellProb μ x j = 1 := by
  rw [sum_gridCellProb_eq_measureReal_Ici μ hx, ← compl_Iio,
    probReal_compl_eq_one_sub measurableSet_Iio, measureReal_def, hsupp, ENNReal.toReal_zero,
    sub_zero]

/-- Probability simplex element in `StdSimplex ℝ≥0 (Fin N)` induced by $\mu$ on `gridCell x`. -/
def gridStdSimplex (μ : Measure ℝ) [IsProbabilityMeasure μ] [NeZero N] (x : Fin N → ℝ)
    (hx : StrictMono x) (hsupp : μ (Set.Iio (x 0)) = 0) : StdSimplex ℝ≥0 (Fin N) where
  weights := Finsupp.equivFunOnFinite.symm fun j ↦ ⟨gridCellProb μ x j, gridCellProb_nonneg μ x j⟩
  nonneg _ := NNReal.coe_nonneg _
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; ext; push_cast
    exact sum_gridCellProb_eq_one μ hx hsupp
@[simp, grind =]
lemma gridStdSimplex_weights_apply (μ : Measure ℝ) [IsProbabilityMeasure μ] [NeZero N]
    (x : Fin N → ℝ) (hx : StrictMono x) (hsupp : μ (Set.Iio (x 0)) = 0) (j : Fin N) :
    (gridStdSimplex μ x hx hsupp).weights j = ⟨gridCellProb μ x j, gridCellProb_nonneg μ x j⟩ := rfl

/-- Real coercion of `(gridStdSimplex μ x hx hsupp).weights j` equals `gridCellProb μ x j`. -/
lemma coe_gridStdSimplex_weights (μ : Measure ℝ) [IsProbabilityMeasure μ] [NeZero N]
    (x : Fin N → ℝ) (hx : StrictMono x) (hsupp : μ (Set.Iio (x 0)) = 0) (j : Fin N) :
    ((gridStdSimplex μ x hx hsupp).weights j : ℝ) = gridCellProb μ x j := rfl
end GridCells

section DiscreteMeasureAndCdf
variable {ι : Type*} [Fintype ι]
/-- Discrete atomic probability measure $\sum_{j \in \iota} p_j \delta_{x_j}$ on $\mathbb{R}$. -/
def discreteGridMeasure (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) : Measure ℝ :=
  ∑ j : ι, (p.weights j : ℝ≥0∞) • Measure.dirac (x j)
lemma discreteGridMeasure_def (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) :
    discreteGridMeasure p x = ∑ j : ι, (p.weights j : ℝ≥0∞) • Measure.dirac (x j) := rfl

/-- `discreteGridMeasure p x` is a probability measure on $\mathbb{R}$. -/
instance isProbabilityMeasure_discreteGridMeasure (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) :
    IsProbabilityMeasure (discreteGridMeasure p x) where
  measure_univ := by
    rw [discreteGridMeasure_def, _root_.sum_apply]
    simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact_mod_cast p.total_of_fintype
private lemma discreteGridMeasure_real_apply (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (discreteGridMeasure p x).real s = ∑ j : ι, s.indicator (fun _ ↦ (p.weights j : ℝ)) (x j) := by
  rw [measureReal_def, discreteGridMeasure_def, _root_.sum_apply, ENNReal.toReal_sum fun j _ ↦ by
    rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases hmem : x j ∈ s <;> simp [hmem]

/-- Right-continuous discrete cumulative distribution function $P : \mathbb{R} \to \mathbb{R}$ of
`discreteGridMeasure p x`, bundled as a `StieltjesFunction ℝ`. -/
def discreteGridCdf (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) : StieltjesFunction ℝ :=
  ProbabilityTheory.cdf (discreteGridMeasure p x)
lemma discreteGridCdf_def (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) :
    discreteGridCdf p x = ProbabilityTheory.cdf (discreteGridMeasure p x) := rfl

/-- The Stieltjes measure of `discreteGridCdf p x` recovers `discreteGridMeasure p x`. -/
@[simp, grind =] theorem measure_discreteGridCdf (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) :
    (discreteGridCdf p x).measure = discreteGridMeasure p x :=
  ProbabilityTheory.measure_cdf (discreteGridMeasure p x)

/-- Step-sum formula $P(t) = \sum_{j : \iota} p_j \mathbf{1}_{\{x_j \le t\}}$. -/
@[simp, grind =] theorem discreteGridCdf_apply (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ) :
    discreteGridCdf p x t = ∑ j : ι, if x j ≤ t then (p.weights j : ℝ) else 0 := by
  rw [discreteGridCdf_def, ProbabilityTheory.cdf_eq_real,
    discreteGridMeasure_real_apply p x measurableSet_Iic]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hj : x j ≤ t <;> simp [hj]

/-- `discreteGridCdf p x` is monotone nondecreasing on $\mathbb{R}$. -/
theorem monotone_discreteGridCdf (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) :
    Monotone (discreteGridCdf p x) := (discreteGridCdf p x).mono

/-- `discreteGridCdf p x` is right-continuous at every $t \in \mathbb{R}$. -/
theorem continuousWithinAt_discreteGridCdf_Ici (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ) :
    ContinuousWithinAt (discreteGridCdf p x) (Set.Ici t) t :=
  (discreteGridCdf p x).right_continuous t

/-- `discreteGridCdf p x` is nonnegative at every $t \in \mathbb{R}$. -/
theorem discreteGridCdf_nonneg (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ) :
    0 ≤ discreteGridCdf p x t := ProbabilityTheory.cdf_nonneg _ t

/-- `discreteGridCdf p x` is at most $1$ at every $t \in \mathbb{R}$. -/
theorem discreteGridCdf_le_one (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ) :
    discreteGridCdf p x t ≤ 1 := ProbabilityTheory.cdf_le_one _ t

/-- Every value of `discreteGridCdf p x` lies in $[0, 1]$. -/
theorem discreteGridCdf_mem_Icc (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ) :
    discreteGridCdf p x t ∈ Set.Icc 0 1 :=
  ⟨discreteGridCdf_nonneg p x t, discreteGridCdf_le_one p x t⟩

/-- Left limit $P(t-) = \sum_{x_j < t} p_j$ of `discreteGridCdf p x`. -/
theorem leftLim_discreteGridCdf (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ) :
    Function.leftLim (discreteGridCdf p x) t =
      ∑ j : ι, if x j < t then (p.weights j : ℝ) else 0 := by
  rw [discreteGridCdf_def, Measure.leftLim_cdf,
    discreteGridMeasure_real_apply p x measurableSet_Iio]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; by_cases hj : x j < t <;> simp [hj]

/-- Jump $P(t) - P(t-)$ of `discreteGridCdf p x` at any $t \in \mathbb{R}$. -/
theorem discreteGridCdf_sub_leftLim (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ) :
    discreteGridCdf p x t - Function.leftLim (discreteGridCdf p x) t =
      ∑ j : ι, if x j = t then (p.weights j : ℝ) else 0 := by
  rw [discreteGridCdf_apply, leftLim_discreteGridCdf, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy (x j) t with hlt | rfl | hgt
  · simp [hlt, hlt.le, hlt.ne]
  · simp
  · simp [hgt.not_ge, hgt.not_gt, hgt.ne']

/-- When $x$ is injective, the jump of `discreteGridCdf p x` at $x_j$ equals $p_j$. -/
theorem discreteGridCdf_jump_of_injective (p : StdSimplex ℝ≥0 ι) {x : ι → ℝ}
    (hx : Function.Injective x) (j : ι) :
    discreteGridCdf p x (x j) - Function.leftLim (discreteGridCdf p x) (x j) =
      (p.weights j : ℝ) := by
  rw [discreteGridCdf_sub_leftLim, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hx.ne hkj]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Away from the grid nodes $\{x_j\}$, `discreteGridCdf p x` is continuous. -/
theorem continuousAt_discreteGridCdf_of_forall_ne (p : StdSimplex ℝ≥0 ι) {x : ι → ℝ} {t : ℝ}
    (ht : ∀ j, x j ≠ t) : ContinuousAt (discreteGridCdf p x) t := by
  rw [discreteGridCdf_def, Measure.continuousAt_cdf_iff,
    ← measureReal_eq_zero_iff (h := measure_ne_top _ _),
    discreteGridMeasure_real_apply p x (measurableSet_singleton t)]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [ht j]

/-- Every function $\varphi : \mathbb{R} \to \mathbb{R}$ is integrable under
`discreteGridMeasure p x`. -/
theorem integrable_discreteGridMeasure (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (φ : ℝ → ℝ) :
    Integrable φ (discreteGridMeasure p x) := by
  rw [discreteGridMeasure_def]; exact integrable_finsetSum_measure.mpr fun j _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top

/-- Lebesgue–Stieltjes integration formula
$\int \varphi(y)\,\mathrm{d}P(y) = \sum_{j : \iota} p_j \varphi(x_j)$. -/
theorem integral_discreteGridMeasure (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (φ : ℝ → ℝ) :
    ∫ y, φ y ∂(discreteGridMeasure p x) = ∑ j : ι, (p.weights j : ℝ) * φ (x j) := by
  rw [discreteGridMeasure_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.coe_toReal, smul_eq_mul]
  · exact fun j _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
end DiscreteMeasureAndCdf

section OrderedGridCdf
variable {N : ℕ}
/-- Under `StrictMono x`, the jump (saltus) of `discreteGridCdf p x` at $x_j$ equals $p_j$. -/
theorem discreteGridCdf_jump_of_strictMono (p : StdSimplex ℝ≥0 (Fin N)) {x : Fin N → ℝ}
    (hx : StrictMono x) (j : Fin N) :
    discreteGridCdf p x (x j) - Function.leftLim (discreteGridCdf p x) (x j) =
      (p.weights j : ℝ) :=
  discreteGridCdf_jump_of_injective p hx.injective j

/-- Under `StrictMono x`, any positive weight $p_j > 0$ gives a strictly positive jump at $x_j$. -/
theorem discreteGridCdf_jump_pos_of_strictMono (p : StdSimplex ℝ≥0 (Fin N)) {x : Fin N → ℝ}
    (hx : StrictMono x) {j : Fin N} (hp : 0 < p.weights j) :
    0 < discreteGridCdf p x (x j) - Function.leftLim (discreteGridCdf p x) (x j) := by
  rw [discreteGridCdf_jump_of_strictMono p hx j]; exact_mod_cast hp

/-- Under `StrictMono x`, for $t \in \mathrm{gridCell}\,x\,k$, $P(t) = \sum_{j \le k} p_j$. -/
theorem discreteGridCdf_eq_sum_ic_of_mem_gridCell (p : StdSimplex ℝ≥0 (Fin N)) {x : Fin N → ℝ}
    (hx : StrictMono x) {k : Fin N} {t : ℝ} (ht : t ∈ gridCell x k) :
    discreteGridCdf p x t = ∑ j ≤ k, (p.weights j : ℝ) := by
  rw [discreteGridCdf_apply, ← Finset.sum_filter]
  congr 1; ext j; simp [le_iff_of_mem_gridCell hx ht]

/-- Under `StrictMono x` and `[NeZero N]`, $P(t) = 0$ for $t < x_0$. -/
theorem discreteGridCdf_eq_zero_of_lt [NeZero N] (p : StdSimplex ℝ≥0 (Fin N)) {x : Fin N → ℝ}
    (hx : StrictMono x) {t : ℝ} (ht : t < x 0) : discreteGridCdf p x t = 0 := by
  rw [discreteGridCdf_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [(ht.trans_le (hx.monotone (Fin.zero_le j))).not_ge]

/-- Under `StrictMono x` and `[NeZero N]`, $P(t) = 1$ for $t \ge x_{N-1}$. -/
theorem discreteGridCdf_eq_one_of_le [NeZero N] (p : StdSimplex ℝ≥0 (Fin N)) {x : Fin N → ℝ}
    (hx : StrictMono x) {t : ℝ} (ht : x ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ ≤ t) :
    discreteGridCdf p x t = 1 := by
  rw [discreteGridCdf_apply]
  have h_all (j : Fin N) : x j ≤ t :=
    (hx.monotone (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt j.isLt))).trans ht
  simp only [h_all, ↓reduceIte]; exact_mod_cast p.total_of_fintype

/-- Under `StrictMono x`, for $t_1 \in \mathrm{gridCell}\,x\,k$ and
$t_2 \in \mathrm{gridCell}\,x\,m$ with $k \le m$, $P(t_2) - P(t_1) = \sum_{k < j \le m} p_j$. -/
theorem discreteGridCdf_sub_eq_sum_Ioc_of_mem_gridCell (p : StdSimplex ℝ≥0 (Fin N))
    {x : Fin N → ℝ} (hx : StrictMono x) {k m : Fin N} (hkm : k ≤ m) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ gridCell x k) (ht₂ : t₂ ∈ gridCell x m) :
    discreteGridCdf p x t₂ - discreteGridCdf p x t₁ = ∑ j ∈ Finset.Ioc k m, (p.weights j : ℝ) := by
  rw [discreteGridCdf_eq_sum_ic_of_mem_gridCell p hx ht₁,
    discreteGridCdf_eq_sum_ic_of_mem_gridCell p hx ht₂,
    ← Finset.sum_sdiff_eq_sub (Finset.Iic_subset_Iic.mpr hkm)]
  congr 1; ext j; simp [and_comm]
end OrderedGridCdf

/-! ### Section 2.3: Diagonal and Accumulation Matrices -/

section DiagMatrices
variable {ι : Type*} [DecidableEq ι]
/-- Diagonal probability matrix $D_p = \mathrm{diag}(p)$. -/
def diagProbMatrix (p : StdSimplex ℝ≥0 ι) : Matrix ι ι ℝ :=
  Matrix.diagonal fun j ↦ (p.weights j : ℝ)
lemma diagProbMatrix_def (p : StdSimplex ℝ≥0 ι) :
    diagProbMatrix p = Matrix.diagonal fun j ↦ (p.weights j : ℝ) := rfl
@[simp, grind =] lemma diagProbMatrix_apply_same (p : StdSimplex ℝ≥0 ι) (j : ι) :
    diagProbMatrix p j j = (p.weights j : ℝ) := by simp [diagProbMatrix_def]

@[simp] lemma diagProbMatrix_apply_of_ne (p : StdSimplex ℝ≥0 ι) {j k : ι} (h : j ≠ k) :
    diagProbMatrix p j k = 0 := by simp [diagProbMatrix_def, h]

/-- Symmetry $(D_p)^T = D_p$. -/
@[simp]
theorem transpose_diagProbMatrix (p : StdSimplex ℝ≥0 ι) : (diagProbMatrix p)ᵀ = diagProbMatrix p :=
  by simp [diagProbMatrix_def]

/-- Square-root diagonal probability matrix $D_p^{1/2} = D_{\sqrt{p}} = \mathrm{diag}(\sqrt{p_j})$.
-/
def diagSqrtProbMatrix (p : StdSimplex ℝ≥0 ι) : Matrix ι ι ℝ :=
  Matrix.diagonal fun j ↦ Real.sqrt (p.weights j : ℝ)
lemma diagSqrtProbMatrix_def (p : StdSimplex ℝ≥0 ι) :
    diagSqrtProbMatrix p = Matrix.diagonal fun j ↦ Real.sqrt (p.weights j : ℝ) := rfl
@[simp, grind =] lemma diagSqrtProbMatrix_apply_same (p : StdSimplex ℝ≥0 ι) (j : ι) :
    diagSqrtProbMatrix p j j = Real.sqrt (p.weights j : ℝ) := by simp [diagSqrtProbMatrix_def]

@[simp] lemma diagSqrtProbMatrix_apply_of_ne (p : StdSimplex ℝ≥0 ι) {j k : ι} (h : j ≠ k) :
    diagSqrtProbMatrix p j k = 0 := by simp [diagSqrtProbMatrix_def, h]

/-- Symmetry $(D_p^{1/2})^T = D_p^{1/2}$. -/
@[simp] theorem transpose_diagSqrtProbMatrix (p : StdSimplex ℝ≥0 ι) :
    (diagSqrtProbMatrix p)ᵀ = diagSqrtProbMatrix p := by simp [diagSqrtProbMatrix_def]
end DiagMatrices

section DiagMatrixMul
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
@[simp, grind =] lemma mulVec_diagProbMatrix_apply (p : StdSimplex ℝ≥0 ι) (v : ι → ℝ) (j : ι) :
    (diagProbMatrix p *ᵥ v) j = (p.weights j : ℝ) * v j := by
  simp [diagProbMatrix_def, Matrix.mulVec_diagonal]

/-- Square-root matrix identity $D_p^{1/2} D_p^{1/2} = D_p$. -/
@[simp] theorem diagSqrtProbMatrix_mul_self (p : StdSimplex ℝ≥0 ι) :
    diagSqrtProbMatrix p * diagSqrtProbMatrix p = diagProbMatrix p := by
  rw [diagSqrtProbMatrix_def, Matrix.diagonal_mul_diagonal, diagProbMatrix_def]
  congr 1 with j; exact Real.mul_self_sqrt (NNReal.coe_nonneg _)
@[simp, grind =] lemma mulVec_diagSqrtProbMatrix_apply (p : StdSimplex ℝ≥0 ι) (v : ι → ℝ) (j : ι) :
    (diagSqrtProbMatrix p *ᵥ v) j = Real.sqrt (p.weights j : ℝ) * v j := by
  simp [diagSqrtProbMatrix_def, Matrix.mulVec_diagonal]

/-- Squared $L^2_P$ integration bridge
$\int \varphi(y)^2\,\mathrm{d}P(y) = \vec{\varphi}^T D_p \vec{\varphi}$. -/
theorem integral_sq_discreteGridMeasure (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (φ : ℝ → ℝ) :
    ∫ y, φ y ^ 2 ∂(discreteGridMeasure p x) =
      (fun j ↦ φ (x j)) ⬝ᵥ (diagProbMatrix p *ᵥ fun j ↦ φ (x j)) := by
  rw [integral_discreteGridMeasure]; simp only [dotProduct, mulVec_diagProbMatrix_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring
end DiagMatrixMul

section AccumAndOnes
/-- Lower-triangular $N \times N$ accumulation matrix $J$ with ones on and below the diagonal. -/
def accumMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun j k ↦ if k ≤ j then 1 else 0
lemma accumMatrix_def (N : ℕ) : accumMatrix N = Matrix.of fun j k ↦ if k ≤ j then 1 else 0 := rfl
@[simp, grind =]
lemma accumMatrix_apply (N : ℕ) (j k : Fin N) : accumMatrix N j k = if k ≤ j then 1 else 0 := rfl

/-- Prefix indicator vector $j_k \in \mathbb{R}^N$ with $1$ on indices $j \le k$ and $0$ above. -/
def prefixOnesVec {N : ℕ} (k : Fin N) : Fin N → ℝ := fun j ↦ if j ≤ k then 1 else 0
lemma prefixOnesVec_def {N : ℕ} (k : Fin N) : prefixOnesVec k = fun j ↦ if j ≤ k then 1 else 0 :=
  rfl
@[simp, grind =]
lemma prefixOnesVec_apply {N : ℕ} (k j : Fin N) : prefixOnesVec k j = if j ≤ k then 1 else 0 := rfl

/-- The $k$-th row of `accumMatrix N` equals `prefixOnesVec k`. -/
theorem accumMatrix_row {N : ℕ} (k : Fin N) : accumMatrix N k = prefixOnesVec k := rfl

/-- Cumulative-sum action $(J y)_j = \sum_{k \le j} y_k$ of `accumMatrix N`. -/
@[simp, grind =] theorem mulVec_accumMatrix_apply {N : ℕ} (y : Fin N → ℝ) (j : Fin N) :
    (accumMatrix N *ᵥ y) j = ∑ k ≤ j, y k := by
  rw [mulVec, dotProduct]
  simp only [accumMatrix_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  congr 1; ext k; simp

/-- Prefix-sum identity $j_k^T y = \sum_{j \le k} y_j$. -/
@[simp, grind =] theorem prefixOnesVec_dotProduct {N : ℕ} (k : Fin N) (y : Fin N → ℝ) :
    prefixOnesVec k ⬝ᵥ y = ∑ j ≤ k, y j := by
  rw [dotProduct]; simp only [prefixOnesVec_apply, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  congr 1; ext j; simp

/-- Interval-sum identity $(j_m - j_k)^T y = \sum_{k < j \le m} y_j$ for $k \le m$. -/
theorem prefixOnesVec_sub_dotProduct {N : ℕ} {k m : Fin N} (hkm : k ≤ m) (y : Fin N → ℝ) :
    (prefixOnesVec m - prefixOnesVec k) ⬝ᵥ y = ∑ j ∈ Finset.Ioc k m, y j := by
  rw [sub_dotProduct, prefixOnesVec_dotProduct, prefixOnesVec_dotProduct,
    ← Finset.sum_sdiff_eq_sub (Finset.Iic_subset_Iic.mpr hkm)]
  congr 1; ext j; simp [and_comm]

/-- All-ones vector $q_0 = (1, \dots, 1)^T$ indexed by $\iota$. -/
def onesVec (ι : Type*) : ι → ℝ := fun _ ↦ 1
lemma onesVec_def (ι : Type*) : onesVec ι = fun _ ↦ 1 := rfl
@[simp, grind =] lemma onesVec_apply (ι : Type*) (j : ι) : onesVec ι j = 1 := rfl

/-- Normalization $q_0^T D_p q_0 = 1$ of `onesVec` with respect to $D_p$. -/
@[simp] theorem onesVec_dotProduct_diagProbMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : StdSimplex ℝ≥0 ι) : onesVec ι ⬝ᵥ (diagProbMatrix p *ᵥ onesVec ι) = 1 := by
  simp only [dotProduct, onesVec_apply, mulVec_diagProbMatrix_apply, mul_one, one_mul]
  exact_mod_cast p.total_of_fintype
end AccumAndOnes

/-! ### Gaussian Linear Functional and Matrix Helpers -/

section GaussianHelpers
variable {ι : Type*} [Fintype ι]
private lemma dotProduct_ofLp_eq_innerSL (u : ι → ℝ) :
    (fun z : EuclideanSpace ℝ ι ↦ u ⬝ᵥ z.ofLp) = ⇑(innerSL ℝ (WithLp.toLp 2 u)) := by
  ext z
  simp only [innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (u j) (z j)
private lemma integral_dotProduct_stdGaussian (u : ι → ℝ) :
    ∫ z, u ⬝ᵥ z.ofLp ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
  rw [dotProduct_ofLp_eq_innerSL]; exact integral_strongDual_stdGaussian _
private lemma covariance_dotProduct_stdGaussian (u v : ι → ℝ) :
    cov[fun z : EuclideanSpace ℝ ι ↦ u ⬝ᵥ z.ofLp,
        fun z : EuclideanSpace ℝ ι ↦ v ⬝ᵥ z.ofLp;
        stdGaussian (EuclideanSpace ℝ ι)] = u ⬝ᵥ v := by
  have hu : (fun z : EuclideanSpace ℝ ι ↦ u ⬝ᵥ z.ofLp) = fun z ↦ ⟪WithLp.toLp 2 u, z⟫ :=
    dotProduct_ofLp_eq_innerSL u
  have hv : (fun z : EuclideanSpace ℝ ι ↦ v ⬝ᵥ z.ofLp) = fun z ↦ ⟪WithLp.toLp 2 v, z⟫ :=
    dotProduct_ofLp_eq_innerSL v
  rw [hu, hv, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, covarianceBilin_stdGaussian,
    innerSL_apply_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (v j) (u j)
private lemma variance_dotProduct_stdGaussian (u : ι → ℝ) :
    Var[fun z : EuclideanSpace ℝ ι ↦ u ⬝ᵥ z.ofLp; stdGaussian (EuclideanSpace ℝ ι)] = u ⬝ᵥ u := by
  have hmeas : AEMeasurable (fun z : EuclideanSpace ℝ ι ↦ u ⬝ᵥ z.ofLp)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [dotProduct_ofLp_eq_innerSL]; exact (innerSL ℝ _).continuous.measurable.aemeasurable
  rw [← covariance_self hmeas, covariance_dotProduct_stdGaussian]
private lemma map_dotProduct_stdGaussian (u : ι → ℝ) {v : ℝ} (hv : u ⬝ᵥ u = v) (hnonneg : 0 ≤ v) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ u ⬝ᵥ z.ofLp) =
      gaussianReal 0 (⟨v, hnonneg⟩ : ℝ≥0) := by
  have hvar : Var[innerSL ℝ (WithLp.toLp 2 u); stdGaussian (EuclideanSpace ℝ ι)] = v := by
    rw [← hv, ← variance_dotProduct_stdGaussian u, dotProduct_ofLp_eq_innerSL]
  rw [dotProduct_ofLp_eq_innerSL, IsGaussian.map_eq_gaussianReal,
    integral_strongDual_stdGaussian, hvar]
  exact congrArg (gaussianReal 0) (Subtype.ext (Real.coe_toNNReal v hnonneg))
private lemma covMatrix_map_toEuclideanCLM_stdGaussian [DecidableEq ι] (A : Matrix ι ι ℝ) :
    TauCeti.covMatrix
      ((stdGaussian (EuclideanSpace ℝ ι)).map (Matrix.toEuclideanCLM (𝕜 := ℝ) A)) = A * Aᵀ := by
  ext i j; rw [TauCeti.covMatrix_apply]
  have hp (k : ι) : (fun z : EuclideanSpace ℝ ι ↦ z k) = ⇑(EuclideanSpace.proj k) := rfl
  rw [hp i, hp j,
    covariance_map (EuclideanSpace.proj i).continuous.aestronglyMeasurable
      (EuclideanSpace.proj j).continuous.aestronglyMeasurable
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.measurable.aemeasurable]
  have hrow (k : ι) :
      (⇑(EuclideanSpace.proj k) ∘ ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) A)) =
        fun z : EuclideanSpace ℝ ι ↦ A k ⬝ᵥ z.ofLp := rfl
  rw [hrow i, hrow j, covariance_dotProduct_stdGaussian, Matrix.mul_apply]; rfl
private lemma integral_toEuclideanCLM_stdGaussian [DecidableEq ι] (A : Matrix ι ι ℝ) :
    ∫ z, Matrix.toEuclideanCLM (𝕜 := ℝ) A z ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
  rw [(Matrix.toEuclideanCLM (𝕜 := ℝ) A).integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_stdGaussian, map_zero]
private lemma map_toEuclideanCLM_stdGaussian_eq_multivariateGaussian [DecidableEq ι]
    (A : Matrix ι ι ℝ) : (stdGaussian (EuclideanSpace ℝ ι)).map (Matrix.toEuclideanCLM (𝕜 := ℝ) A) =
      multivariateGaussian 0 (A * Aᵀ) := by
  have hpos : (A * Aᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    exact (integral_map (by fun_prop) (by fun_prop)).trans (integral_toEuclideanCLM_stdGaussian A)
  · rw [← ContinuousLinearMap.toBilinForm_inj]; ext x y
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_multivariateGaussian hpos,
      covarianceBilin_map IsGaussian.memLp_two_id (Matrix.toEuclideanCLM (𝕜 := ℝ) A),
      covarianceBilin_stdGaussian, innerSL_apply_apply]
    have hadj : (Matrix.toEuclideanCLM (𝕜 := ℝ) A).adjoint =
        Matrix.toEuclideanCLM (𝕜 := ℝ) Aᵀ := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]; simp [Matrix.star_eq_conjTranspose]
    rw [ContinuousLinearMap.adjoint_inner_left, hadj, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def, ← map_mul, Matrix.inner_toEuclideanCLM]
end GaussianHelpers

/-! ### Section 2.3.1: Brownian Motion in Time $P(x)$ -/

section BmIncrement
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Vectorized increments $\vec{\Delta w_P} = D_p^{1/2} Z$ of $P$-Brownian motion. -/
def bmIncrementVec (p : StdSimplex ℝ≥0 ι) (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (diagSqrtProbMatrix p) z
lemma bmIncrementVec_def (p : StdSimplex ℝ≥0 ι) (z : EuclideanSpace ℝ ι) :
    bmIncrementVec p z = Matrix.toEuclideanCLM (𝕜 := ℝ) (diagSqrtProbMatrix p) z := rfl
@[simp, grind =] lemma bmIncrementVec_ofLp (p : StdSimplex ℝ≥0 ι) (z : EuclideanSpace ℝ ι) :
    (bmIncrementVec p z).ofLp = diagSqrtProbMatrix p *ᵥ z.ofLp := rfl
@[simp, grind =]
lemma bmIncrementVec_apply (p : StdSimplex ℝ≥0 ι) (z : EuclideanSpace ℝ ι) (j : ι) :
    bmIncrementVec p z j = Real.sqrt (p.weights j : ℝ) * z j := by
  change (diagSqrtProbMatrix p *ᵥ z.ofLp) j = _; simp

/-- Vectorized $P$-Brownian motion increments have mean $0$ under `stdGaussian`. -/
@[simp] theorem integral_bmIncrementVec (p : StdSimplex ℝ≥0 ι) :
    ∫ z, bmIncrementVec p z ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 :=
  integral_toEuclideanCLM_stdGaussian (diagSqrtProbMatrix p)

/-- The covariance matrix of $\vec{\Delta w_P} = D_p^{1/2} Z$ under `stdGaussian` equals $D_p$. -/
@[simp] theorem covMatrix_map_bmIncrementVec (p : StdSimplex ℝ≥0 ι) :
    TauCeti.covMatrix ((stdGaussian (EuclideanSpace ℝ ι)).map (bmIncrementVec p)) =
      diagProbMatrix p := by
  change TauCeti.covMatrix ((stdGaussian (EuclideanSpace ℝ ι)).map
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (diagSqrtProbMatrix p))) = _
  rw [covMatrix_map_toEuclideanCLM_stdGaussian, transpose_diagSqrtProbMatrix,
    diagSqrtProbMatrix_mul_self]

/-- Under `stdGaussian`, $\vec{\Delta w_P}$ has law `multivariateGaussian 0 (diagProbMatrix p)`. -/
theorem map_bmIncrementVec_stdGaussian (p : StdSimplex ℝ≥0 ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (bmIncrementVec p) =
      multivariateGaussian 0 (diagProbMatrix p) := by
  change (stdGaussian (EuclideanSpace ℝ ι)).map
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (diagSqrtProbMatrix p)) = _
  rw [map_toEuclideanCLM_stdGaussian_eq_multivariateGaussian, transpose_diagSqrtProbMatrix,
    diagSqrtProbMatrix_mul_self]
end BmIncrement

section BmPoint
variable {ι : Type*} [Fintype ι]
/-- Point-parametric $P$-Brownian motion $w_P(t) = \sum_{x_j \le t} \sqrt{p_j}\,Z_j$. -/
def bmAt (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  ∑ j : ι, if x j ≤ t then Real.sqrt (p.weights j : ℝ) * z j else 0
lemma bmAt_def (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ) (z : EuclideanSpace ℝ ι) :
    bmAt p x t z = ∑ j : ι, if x j ≤ t then Real.sqrt (p.weights j : ℝ) * z j else 0 := rfl
@[simp, grind =] lemma bmAt_zero (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ) : bmAt p x t 0 = 0 := by
  simp [bmAt_def]
private lemma bmAt_eq_dotProduct (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ) : bmAt p x t =
      fun z ↦ (fun j ↦ if x j ≤ t then Real.sqrt (p.weights j : ℝ) else 0) ⬝ᵥ z.ofLp := by
  ext z; simp only [bmAt_def, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring

/-- `bmAt p x t` has expectation $0$ under `stdGaussian`. -/
@[simp] theorem integral_bmAt (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ) :
    ∫ z, bmAt p x t z ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0 := by
  simp_rw [congrFun (bmAt_eq_dotProduct p x t)]; exact integral_dotProduct_stdGaussian _

/-- Covariance $\mathrm{Cov}(w_P(t), w_P(t')) = P(\min(t, t'))$ for all $t, t' \in \mathbb{R}$. -/
theorem covariance_bmAt (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t t' : ℝ) :
    cov[bmAt p x t, bmAt p x t'; stdGaussian (EuclideanSpace ℝ ι)] =
      discreteGridCdf p x (min t t') := by
  rw [bmAt_eq_dotProduct p x t, bmAt_eq_dotProduct p x t', covariance_dotProduct_stdGaussian,
    dotProduct, discreteGridCdf_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h1 : x j ≤ t <;> by_cases h2 : x j ≤ t' <;>
    simp [h1, h2, Real.mul_self_sqrt (NNReal.coe_nonneg _)]

/-- Variance $\mathrm{Var}(w_P(t)) = P(t)$ under `stdGaussian`. -/
theorem variance_bmAt (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ) :
    Var[bmAt p x t; stdGaussian (EuclideanSpace ℝ ι)] = discreteGridCdf p x t := by
  have hmeas : AEMeasurable (bmAt p x t) (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [bmAt_eq_dotProduct p x t, dotProduct_ofLp_eq_innerSL]
    exact (innerSL ℝ _).continuous.measurable.aemeasurable
  rw [← covariance_self hmeas, covariance_bmAt, min_self]

/-- Under `stdGaussian`, $w_P(t)$ has Gaussian law $\mathcal{N}(0, P(t))$. -/
theorem map_bmAt_stdGaussian (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t : ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (bmAt p x t) =
      gaussianReal 0 (⟨discreteGridCdf p x t, discreteGridCdf_nonneg p x t⟩ : ℝ≥0) := by
  have hv := variance_bmAt p x t
  rw [bmAt_eq_dotProduct p x t] at hv ⊢; rw [variance_dotProduct_stdGaussian] at hv
  exact map_dotProduct_stdGaussian _ hv (discreteGridCdf_nonneg p x t)

private lemma bmAt_sub_bmAt_eq_dotProduct (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) (t₁ t₂ : ℝ) :
    (fun z ↦ bmAt p x t₂ z - bmAt p x t₁ z) = fun z ↦
      ((fun j ↦ if x j ≤ t₂ then Real.sqrt (p.weights j : ℝ) else 0) -
        fun j ↦ if x j ≤ t₁ then Real.sqrt (p.weights j : ℝ) else 0) ⬝ᵥ z.ofLp := by
  ext z; rw [congrFun (bmAt_eq_dotProduct p x t₂) z, congrFun (bmAt_eq_dotProduct p x t₁) z,
    ← sub_dotProduct]

/-- For $t_1 \le t_2$, $\mathrm{Var}(w_P(t_2) - w_P(t_1)) = P(t_2) - P(t_1)$. -/
theorem variance_bmAt_sub_bmAt (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    Var[fun z ↦ bmAt p x t₂ z - bmAt p x t₁ z; stdGaussian (EuclideanSpace ℝ ι)] =
      discreteGridCdf p x t₂ - discreteGridCdf p x t₁ := by
  rw [bmAt_sub_bmAt_eq_dotProduct, variance_dotProduct_stdGaussian, dotProduct,
    discreteGridCdf_apply, discreteGridCdf_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h1 : x j ≤ t₁
  · simp [h1, h1.trans ht]
  · by_cases h2 : x j ≤ t₂ <;> simp [h1, h2, Real.mul_self_sqrt (NNReal.coe_nonneg _)]

/-- For $t_1 \le t_2$, $w_P(t_2) - w_P(t_1)$ has Gaussian law $\mathcal{N}(0, P(t_2) - P(t_1))$. -/
theorem map_bmAt_sub_bmAt_stdGaussian (p : StdSimplex ℝ≥0 ι) (x : ι → ℝ) {t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂) :
    (stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ bmAt p x t₂ z - bmAt p x t₁ z) =
      gaussianReal 0 (⟨discreteGridCdf p x t₂ - discreteGridCdf p x t₁,
        sub_nonneg.mpr ((discreteGridCdf p x).mono ht)⟩ : ℝ≥0) := by
  have hv := variance_bmAt_sub_bmAt p x ht
  rw [bmAt_sub_bmAt_eq_dotProduct] at hv ⊢; rw [variance_dotProduct_stdGaussian] at hv
  exact map_dotProduct_stdGaussian _ hv (sub_nonneg.mpr ((discreteGridCdf p x).mono ht))
end BmPoint

section BmOrderedGrid
variable {N : ℕ}
/-- Vectorized $P$-Brownian motion $\vec{w_P} = J D_p^{1/2} Z$ on `Fin N`. -/
def bmVec (p : StdSimplex ℝ≥0 (Fin N)) (z : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (accumMatrix N * diagSqrtProbMatrix p) z
lemma bmVec_def (p : StdSimplex ℝ≥0 (Fin N)) (z : EuclideanSpace ℝ (Fin N)) :
    bmVec p z = Matrix.toEuclideanCLM (𝕜 := ℝ) (accumMatrix N * diagSqrtProbMatrix p) z := rfl

/-- Accumulation relation $\vec{w_P} = J \vec{\Delta w_P}$. -/
theorem bmVec_eq_accumMatrix_bmIncrementVec (p : StdSimplex ℝ≥0 (Fin N))
    (z : EuclideanSpace ℝ (Fin N)) :
    bmVec p z = Matrix.toEuclideanCLM (𝕜 := ℝ) (accumMatrix N) (bmIncrementVec p z) := by
  rw [bmVec_def, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    bmIncrementVec_def]
@[simp, grind =]
lemma bmVec_apply (p : StdSimplex ℝ≥0 (Fin N)) (z : EuclideanSpace ℝ (Fin N)) (k : Fin N) :
    bmVec p z k = ∑ j ≤ k, Real.sqrt (p.weights j : ℝ) * z j := by
  rw [bmVec_eq_accumMatrix_bmIncrementVec]
  change (accumMatrix N *ᵥ (bmIncrementVec p z).ofLp) k = _; simp

/-- Vectorized $P$-Brownian motion `bmVec p` has mean $0$ under `stdGaussian`. -/
@[simp] theorem integral_bmVec (p : StdSimplex ℝ≥0 (Fin N)) :
    ∫ z, bmVec p z ∂(stdGaussian (EuclideanSpace ℝ (Fin N))) = 0 :=
  integral_toEuclideanCLM_stdGaussian (accumMatrix N * diagSqrtProbMatrix p)

/-- The covariance matrix of $\vec{w_P} = J D_p^{1/2} Z$ under `stdGaussian` equals $J D_p J^T$. -/
@[simp] theorem covMatrix_map_bmVec (p : StdSimplex ℝ≥0 (Fin N)) :
    TauCeti.covMatrix ((stdGaussian (EuclideanSpace ℝ (Fin N))).map (bmVec p)) =
      accumMatrix N * diagProbMatrix p * (accumMatrix N)ᵀ := by
  change TauCeti.covMatrix ((stdGaussian (EuclideanSpace ℝ (Fin N))).map
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (accumMatrix N * diagSqrtProbMatrix p))) = _
  rw [covMatrix_map_toEuclideanCLM_stdGaussian, Matrix.transpose_mul, transpose_diagSqrtProbMatrix,
    ← Matrix.mul_assoc, Matrix.mul_assoc (accumMatrix N), diagSqrtProbMatrix_mul_self]

/-- Under `stdGaussian`, $\vec{w_P}$ has law
`multivariateGaussian 0 (accumMatrix N * diagProbMatrix p * (accumMatrix N)ᵀ)`. -/
theorem map_bmVec_stdGaussian (p : StdSimplex ℝ≥0 (Fin N)) :
    (stdGaussian (EuclideanSpace ℝ (Fin N))).map (bmVec p) =
      multivariateGaussian 0 (accumMatrix N * diagProbMatrix p * (accumMatrix N)ᵀ) := by
  change (stdGaussian (EuclideanSpace ℝ (Fin N))).map
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (accumMatrix N * diagSqrtProbMatrix p)) = _
  rw [map_toEuclideanCLM_stdGaussian_eq_multivariateGaussian, Matrix.transpose_mul,
    transpose_diagSqrtProbMatrix, ← Matrix.mul_assoc, Matrix.mul_assoc (accumMatrix N),
    diagSqrtProbMatrix_mul_self]

/-- Under `StrictMono x`, for $t \in \mathrm{gridCell}\,x\,k$,
$w_P(t) = \sum_{j \le k} \sqrt{p_j}\,Z_j$. -/
theorem bmAt_eq_sum_ic_of_mem_gridCell (p : StdSimplex ℝ≥0 (Fin N)) {x : Fin N → ℝ}
    (hx : StrictMono x) {k : Fin N} {t : ℝ} (ht : t ∈ gridCell x k)
    (z : EuclideanSpace ℝ (Fin N)) : bmAt p x t z = ∑ j ≤ k, Real.sqrt (p.weights j : ℝ) * z j := by
  rw [bmAt_def, ← Finset.sum_filter]; congr 1; ext j; simp [le_iff_of_mem_gridCell hx ht]

/-- Under `StrictMono x`, for $t \in \mathrm{gridCell}\,x\,k$, $w_P(t) = (\vec{w_P})_k$. -/
theorem bmAt_eq_bmVec_of_mem_gridCell (p : StdSimplex ℝ≥0 (Fin N)) {x : Fin N → ℝ}
    (hx : StrictMono x) {k : Fin N} {t : ℝ} (ht : t ∈ gridCell x k)
    (z : EuclideanSpace ℝ (Fin N)) : bmAt p x t z = bmVec p z k := by
  rw [bmAt_eq_sum_ic_of_mem_gridCell p hx ht z, bmVec_apply]

/-- Matrix–vector formula $w_P(t) = j_k^T D_p^{1/2} Z$ for $t \in \mathrm{gridCell}\,x\,k$. -/
theorem bmAt_eq_prefixOnesVec_dotProduct_of_mem_gridCell (p : StdSimplex ℝ≥0 (Fin N))
    {x : Fin N → ℝ} (hx : StrictMono x) {k : Fin N} {t : ℝ} (ht : t ∈ gridCell x k)
    (z : EuclideanSpace ℝ (Fin N)) :
    bmAt p x t z = prefixOnesVec k ⬝ᵥ (diagSqrtProbMatrix p *ᵥ z.ofLp) := by
  rw [bmAt_eq_sum_ic_of_mem_gridCell p hx ht z, prefixOnesVec_dotProduct]; simp

/-- Cell specialization $\mathrm{Cov}(w_P(t), w_P(t')) = \sum_{j \le k} p_j$ for
$t \in \mathrm{gridCell}\,x\,k$, $t' \in \mathrm{gridCell}\,x\,l$, and $k \le l$. -/
theorem covariance_bmAt_of_mem_gridCell (p : StdSimplex ℝ≥0 (Fin N)) {x : Fin N → ℝ}
    (hx : StrictMono x) {k l : Fin N} (hkl : k ≤ l) {t t' : ℝ}
    (ht : t ∈ gridCell x k) (ht' : t' ∈ gridCell x l) :
    cov[bmAt p x t, bmAt p x t'; stdGaussian (EuclideanSpace ℝ (Fin N))] =
      ∑ j ≤ k, (p.weights j : ℝ) := by
  rw [covariance_bmAt,
    discreteGridCdf_eq_sum_ic_of_mem_gridCell p hx (min_mem_gridCell_of_le hx hkl ht ht')]

/-- Increment representation $w_P(t_2) - w_P(t_1) = (j_m - j_k)^T D_p^{1/2} Z$ on grid cells. -/
theorem bmAt_sub_bmAt_eq_sub_prefixOnesVec_dotProduct (p : StdSimplex ℝ≥0 (Fin N))
    {x : Fin N → ℝ} (hx : StrictMono x) {k m : Fin N} {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ gridCell x k) (ht₂ : t₂ ∈ gridCell x m) (z : EuclideanSpace ℝ (Fin N)) :
    bmAt p x t₂ z - bmAt p x t₁ z =
      (prefixOnesVec m - prefixOnesVec k) ⬝ᵥ (diagSqrtProbMatrix p *ᵥ z.ofLp) := by
  rw [bmAt_eq_prefixOnesVec_dotProduct_of_mem_gridCell p hx ht₁ z,
    bmAt_eq_prefixOnesVec_dotProduct_of_mem_gridCell p hx ht₂ z, ← sub_dotProduct]

/-- Sum formula $w_P(t_2) - w_P(t_1) = \sum_{k < j \le m} \sqrt{p_j}\,Z_j$ for $k \le m$. -/
theorem bmAt_sub_bmAt_of_mem_gridCell (p : StdSimplex ℝ≥0 (Fin N)) {x : Fin N → ℝ}
    (hx : StrictMono x) {k m : Fin N} (hkm : k ≤ m) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ gridCell x k) (ht₂ : t₂ ∈ gridCell x m) (z : EuclideanSpace ℝ (Fin N)) :
    bmAt p x t₂ z - bmAt p x t₁ z =
      ∑ j ∈ Finset.Ioc k m, Real.sqrt (p.weights j : ℝ) * z j := by
  rw [bmAt_sub_bmAt_eq_sub_prefixOnesVec_dotProduct p hx ht₁ ht₂ z,
    prefixOnesVec_sub_dotProduct hkm]; simp

/-- For $t_1 \in \mathrm{gridCell}\,x\,k$ and $t_2 \in \mathrm{gridCell}\,x\,m$ with $k \le m$,
$\mathrm{Var}(w_P(t_2) - w_P(t_1)) = \sum_{k < j \le m} p_j$. -/
theorem variance_bmAt_sub_bmAt_of_mem_gridCell (p : StdSimplex ℝ≥0 (Fin N)) {x : Fin N → ℝ}
    (hx : StrictMono x) {k m : Fin N} (hkm : k ≤ m) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ gridCell x k) (ht₂ : t₂ ∈ gridCell x m) :
    Var[fun z ↦ bmAt p x t₂ z - bmAt p x t₁ z; stdGaussian (EuclideanSpace ℝ (Fin N))] =
      ∑ j ∈ Finset.Ioc k m, (p.weights j : ℝ) := by
  rcases eq_or_lt_of_le hkm with rfl | hlt
  · have heq : (fun z : EuclideanSpace ℝ (Fin N) ↦ bmAt p x t₂ z - bmAt p x t₁ z) = 0 := by
      ext z; rw [Pi.zero_apply, bmAt_sub_bmAt_of_mem_gridCell p hx le_rfl ht₁ ht₂ z,
        Finset.Ioc_self, Finset.sum_empty]
    simp [heq]
  · have htt : t₁ ≤ t₂ := (lt_of_mem_gridCell_of_lt hx hlt ht₁).le.trans (le_of_mem_gridCell ht₂)
    rw [variance_bmAt_sub_bmAt p x htt,
      discreteGridCdf_sub_eq_sum_Ioc_of_mem_gridCell p hx hkm ht₁ ht₂]
end BmOrderedGrid

end Papers.arxiv_2101_07795
