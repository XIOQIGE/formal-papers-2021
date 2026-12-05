module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Farnan, Franklin H. J. Kenter, "A
   Tale of Two Limits: An Extremal Pagerank Problem", arXiv:2104.07727,
   https://arxiv.org/abs/2104.07727. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Probability.MarkovChain.Unichain

/-!
# PageRank Transition Matrix, Unichain Stationary Vectors, and Basic Bounds

This module formalizes the PageRank transition matrix $\mathbf{R}$, stationary PageRank vectors,
Perron-Frobenius / unichain existence and uniqueness for jumping parameter $0 \le \alpha < 1$, and
the five elementary norm and uniform-distribution facts of Section 1 of Farnan and Kenter,
*A Tale of Two Limits: An Extremal Pagerank Problem* (`arXiv:2104.07727`, 2021).

## Main declarations

- `Papers.arxiv_2104_07727.pageRankMatrix`: the column-stochastic PageRank transition matrix
  $\mathbf{R}$ on a finite digraph `D : Digraph V` with jumping parameter `α : ℝ`.
- `Papers.arxiv_2104_07727.IsPageRankVector`: predicate stating that `π : V → ℝ` is a
  probability distribution satisfying `pageRankMatrix D α *ᵥ π = π`.
- `Papers.arxiv_2104_07727.isUnichain_pageRankMatrix_transpose_of_lt_one`,
  `Papers.arxiv_2104_07727.IsPageRankConvergent`,
  `Papers.arxiv_2104_07727.isPageRankConvergent_of_lt_one`,
  `Papers.arxiv_2104_07727.pageRankVector`,
  `Papers.arxiv_2104_07727.existsUnique_isPageRankVector_of_lt_one`,
  `Papers.arxiv_2104_07727.tendsto_pageRankMatrix_pow_of_lt_one`: unichain uniqueness and
  Markov-chain convergence for $0 \le \alpha < 1$.
- `Papers.arxiv_2104_07727.fact_alpha_zero_pageRankVector`,
  `Papers.arxiv_2104_07727.fact_l2_norm_le_one`,
  `Papers.arxiv_2104_07727.fact_linf_norm_le_one`,
  `Papers.arxiv_2104_07727.fact_diff_linf_norm_le_one`,
  `Papers.arxiv_2104_07727.fact_diff_l2_norm_le_sqrt_two`,
  `Papers.arxiv_2104_07727.fact_diff_l1_norm_le_two`: Section 1.4 and Section 3 norm facts.

## Source correspondence

- `ATaleOfLimitsPageRank.tex` (`arXiv:2104.07727`, Section 1):
  - Section 1.1: `pageRankMatrix`, `IsPageRankVector`, `IsPageRankConvergent`, `pageRankVector`,
    `existsUnique_isPageRankVector_of_lt_one`, `tendsto_pageRankMatrix_pow_of_lt_one`.
  - Section 1.4 (Facts 1-5) and Section 3 ($\ell_1$ bound): `fact_alpha_zero_pageRankVector`,
    `fact_alpha_zero_isPageRankVector_iff`, `fact_l2_norm_le_one`, `fact_linf_norm_le_one`,
    `fact_diff_linf_norm_le_one`, `fact_diff_l2_norm_le_sqrt_two`, `fact_diff_l1_norm_le_two`.

## Formalization Notes

- `ATaleOfLimitsPageRank.tex` (`arXiv:2104.07727`, Section 1.1,
  lines 185–188): the displayed definition of $\mathbf{R}_{i,j}$ omits the arc condition
  $(j, i) \in E$ on the $\alpha / d_j^+$ case (`erratum_pageRankMatrix_missing_adj` in
  `Errata.lean`). Here `pageRankMatrix` includes `D.Adj j i`.
-/

public section

namespace Papers.arxiv_2104_07727

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators ENNReal Topology

section PageRankMatrix

variable {V : Type*} [Fintype V]

/-- The PageRank Markov transition matrix $\mathbf{R}$ of a finite digraph `D : Digraph V` with
jumping parameter `α : ℝ`. Entry `(i, j)` gives the transition probability from `j` to `i`:
`(α / D.outDegree j) + (1 - α) / Fintype.card V` if `D.Adj j i`, `(1 - α) / Fintype.card V` if
`D.outDegree j ≠ 0` and `¬ D.Adj j i`, and `1 / Fintype.card V` if `D.outDegree j = 0`. -/
noncomputable def pageRankMatrix (D : Digraph V) (α : ℝ) : Matrix V V ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if D.outDegree j ≠ 0 then
      (if D.Adj j i then α / (D.outDegree j : ℝ) else 0) + (1 - α) / (Fintype.card V : ℝ)
    else
      1 / (Fintype.card V : ℝ)

/-- Entrywise evaluation of `pageRankMatrix` when `D.Adj j i` holds. -/
theorem pageRankMatrix_apply_of_adj {D : Digraph V} (α : ℝ) {i j : V} (hadj : D.Adj j i) :
    pageRankMatrix D α i j = α / (D.outDegree j : ℝ) + (1 - α) / (Fintype.card V : ℝ) := by
  classical
  have hdeg : D.outDegree j ≠ 0 := Nat.ne_of_gt (D.outDegree_pos_iff.mpr ⟨i, hadj⟩)
  change (if D.outDegree j ≠ 0 then
    (if D.Adj j i then α / (D.outDegree j : ℝ) else 0) + (1 - α) / (Fintype.card V : ℝ)
    else 1 / (Fintype.card V : ℝ)) = _
  simp [hdeg, hadj]

/-- Entrywise evaluation of `pageRankMatrix` when `D.outDegree j ≠ 0` and `¬ D.Adj j i`. -/
theorem pageRankMatrix_apply_of_not_adj {D : Digraph V} (α : ℝ) {i j : V}
    (hdeg : D.outDegree j ≠ 0) (hnadj : ¬ D.Adj j i) :
    pageRankMatrix D α i j = (1 - α) / (Fintype.card V : ℝ) := by
  classical
  change (if D.outDegree j ≠ 0 then
    (if D.Adj j i then α / (D.outDegree j : ℝ) else 0) + (1 - α) / (Fintype.card V : ℝ)
    else 1 / (Fintype.card V : ℝ)) = _
  simp [hdeg, hnadj]

/-- Entrywise evaluation of `pageRankMatrix` when `D.outDegree j = 0`. -/
theorem pageRankMatrix_apply_of_outDegree_eq_zero {D : Digraph V} (α : ℝ) (i : V) {j : V}
    (hdeg : D.outDegree j = 0) :
    pageRankMatrix D α i j = 1 / (Fintype.card V : ℝ) := by
  classical
  change (if D.outDegree j ≠ 0 then
    (if D.Adj j i then α / (D.outDegree j : ℝ) else 0) + (1 - α) / (Fintype.card V : ℝ)
    else 1 / (Fintype.card V : ℝ)) = _
  simp [hdeg]

/-- Every entry of `pageRankMatrix D α` is nonnegative when `0 ≤ α ≤ 1`. -/
theorem pageRankMatrix_nonneg (D : Digraph V) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (i j : V) :
    0 ≤ pageRankMatrix D α i j := by
  by_cases hdeg : D.outDegree j = 0
  · rw [pageRankMatrix_apply_of_outDegree_eq_zero α i hdeg]
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · by_cases hadj : D.Adj j i
    · rw [pageRankMatrix_apply_of_adj α hadj]
      exact add_nonneg (div_nonneg hα₀ (Nat.cast_nonneg _))
        (div_nonneg (sub_nonneg.mpr hα₁) (Nat.cast_nonneg _))
    · rw [pageRankMatrix_apply_of_not_adj α hdeg hadj]
      exact div_nonneg (sub_nonneg.mpr hα₁) (Nat.cast_nonneg _)

/-- On a nonempty finite vertex set, every column of `pageRankMatrix D α` sums to `1`. -/
theorem sum_col_pageRankMatrix [Nonempty V] (D : Digraph V) (α : ℝ) (j : V) :
    ∑ i : V, pageRankMatrix D α i j = 1 := by
  classical
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hdeg : D.outDegree j = 0
  · simp [pageRankMatrix_apply_of_outDegree_eq_zero α _ hdeg]
  · have hd : (D.outDegree j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg
    have hcard : (#(univ.filter fun i : V ↦ D.Adj j i) : ℝ) = (D.outDegree j : ℝ) := by
      rw [← D.outDegree_eq_card_filter j]
    have hentry (i : V) :
        pageRankMatrix D α i j =
          (if D.Adj j i then α / (D.outDegree j : ℝ) else 0) + (1 - α) / (Fintype.card V : ℝ) := by
      by_cases hadj : D.Adj j i
      · simp [pageRankMatrix_apply_of_adj α hadj, hadj]
      · simp [pageRankMatrix_apply_of_not_adj α hdeg hadj, hadj]
    simp_rw [hentry]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter]
    simp [hcard, mul_div_cancel₀ _ hd, mul_div_cancel₀ _ hn]

/-- `pageRankMatrix D α` is column-stochastic for `0 ≤ α ≤ 1` on any nonempty finite type. -/
theorem pageRankMatrix_mem_colStochastic [Nonempty V] [DecidableEq V] (D : Digraph V) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    pageRankMatrix D α ∈ Matrix.colStochastic ℝ V :=
  Matrix.mem_colStochastic_iff_sum.mpr
    ⟨pageRankMatrix_nonneg D hα₀ hα₁, sum_col_pageRankMatrix D α⟩

/-- `(pageRankMatrix D α).transpose` is row-stochastic for `0 ≤ α ≤ 1` on any nonempty finite
type. -/
theorem isStochasticMatrix_pageRankMatrix_transpose [Nonempty V] (D : Digraph V) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    IsStochasticMatrix (pageRankMatrix D α).transpose :=
  ⟨fun i j ↦ pageRankMatrix_nonneg D hα₀ hα₁ j i, fun i ↦ sum_col_pageRankMatrix D α i⟩

/-- For `0 ≤ α < 1`, every entry of `pageRankMatrix D α` is strictly positive. -/
theorem pageRankMatrix_pos_of_lt_one [Nonempty V] (D : Digraph V) {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α < 1) (i j : V) :
    0 < pageRankMatrix D α i j := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hdeg : D.outDegree j = 0
  · rw [pageRankMatrix_apply_of_outDegree_eq_zero α i hdeg]
    exact div_pos zero_lt_one hn
  · by_cases hadj : D.Adj j i
    · rw [pageRankMatrix_apply_of_adj α hadj]
      exact add_pos_of_nonneg_of_pos (div_nonneg hα₀ (Nat.cast_nonneg _))
        (div_pos (sub_pos.mpr hα₁) hn)
    · rw [pageRankMatrix_apply_of_not_adj α hdeg hadj]
      exact div_pos (sub_pos.mpr hα₁) hn

/-- For `0 ≤ α < 1`, `(pageRankMatrix D α).transpose` is a finite matrix unichain. -/
theorem isUnichain_pageRankMatrix_transpose_of_lt_one [Nonempty V] [DecidableEq V]
    (D : Digraph V) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    (pageRankMatrix D α).transpose.IsUnichain := by
  obtain ⟨y₀⟩ := ‹Nonempty V›
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos
    (isStochasticMatrix_pageRankMatrix_transpose D hα₀ hα₁.le)]
  refine ⟨y₀, fun x ↦ ⟨1, ?_⟩⟩
  simpa using pageRankMatrix_pos_of_lt_one D hα₀ hα₁ y₀ x

end PageRankMatrix

section PageRankVector

variable {V : Type*} [Fintype V]

/-- A vector `π : V → ℝ` is a PageRank vector for `(D, α)` if it is a probability distribution
(`IsProbDist π`) and satisfies `pageRankMatrix D α *ᵥ π = π`. -/
@[expose] def IsPageRankVector (D : Digraph V) (α : ℝ) (π : V → ℝ) : Prop :=
  IsProbDist π ∧ pageRankMatrix D α *ᵥ π = π

/-- Definitional unfolding of `IsPageRankVector`. -/
lemma isPageRankVector_def (D : Digraph V) (α : ℝ) (π : V → ℝ) :
    IsPageRankVector D α π = (IsProbDist π ∧ pageRankMatrix D α *ᵥ π = π) :=
  rfl

/-- Unfolding equivalence for `IsPageRankVector`. -/
@[simp, grind =]
theorem isPageRankVector_iff {D : Digraph V} {α : ℝ} {π : V → ℝ} :
    IsPageRankVector D α π ↔ IsProbDist π ∧ pageRankMatrix D α *ᵥ π = π :=
  .rfl

/-- `pageRankMatrix D α *ᵥ π = π` is equivalent to `IsStationaryMeasure (pageRankMatrix D α)ᵀ π`.
-/
theorem isPageRankVector_iff_isStationaryMeasure {D : Digraph V} {α : ℝ} {π : V → ℝ} :
    IsPageRankVector D α π ↔
      IsProbDist π ∧ IsStationaryMeasure (pageRankMatrix D α).transpose π := by
  simp only [isPageRankVector_iff, isStationaryMeasure_iff, Matrix.vecMul_transpose]

/-- The canonical unique PageRank vector associated with a unichain PageRank transition matrix. -/
@[expose] noncomputable def pageRankVector [DecidableEq V] (D : Digraph V) (α : ℝ)
    (hU : (pageRankMatrix D α).transpose.IsUnichain) : V → ℝ :=
  hU.stationary

/-- Definitional unfolding of `pageRankVector`. -/
lemma pageRankVector_def [DecidableEq V] (D : Digraph V) (α : ℝ)
    (hU : (pageRankMatrix D α).transpose.IsUnichain) :
    pageRankVector D α hU = hU.stationary :=
  rfl

/-- `pageRankVector D α hU` satisfies `IsPageRankVector D α`. -/
theorem isPageRankVector_pageRankVector [DecidableEq V] (D : Digraph V) (α : ℝ)
    (hU : (pageRankMatrix D α).transpose.IsUnichain) :
    IsPageRankVector D α (pageRankVector D α hU) :=
  isPageRankVector_iff_isStationaryMeasure.mpr
    ⟨hU.isProbDist_stationary, hU.isStationaryMeasure_stationary⟩

/-- Any `IsPageRankVector D α π` coincides with `pageRankVector D α hU` when `(R D α)ᵀ` is unichain.
-/
theorem eq_pageRankVector_of_isPageRankVector [DecidableEq V] {D : Digraph V} {α : ℝ}
    (hU : (pageRankMatrix D α).transpose.IsUnichain) {π : V → ℝ}
    (hπ : IsPageRankVector D α π) :
    π = pageRankVector D α hU := by
  obtain ⟨hprob, hstat⟩ := isPageRankVector_iff_isStationaryMeasure.mp hπ
  exact hU.eq_stationary hprob hstat

/-- Existence and uniqueness of the PageRank vector for `0 ≤ α < 1` on any nonempty finite
digraph. -/
theorem existsUnique_isPageRankVector_of_lt_one [Nonempty V] (D : Digraph V)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ∃! π : V → ℝ, IsPageRankVector D α π := by
  classical
  let hU := isUnichain_pageRankMatrix_transpose_of_lt_one D hα₀ hα₁
  exact ⟨pageRankVector D α hU, isPageRankVector_pageRankVector D α hU,
    fun π hπ ↦ eq_pageRankVector_of_isPageRankVector hU hπ⟩

private lemma pow_succ_pos_of_entry_pos [DecidableEq V] {M : Matrix V V ℝ}
    (hpos : ∀ u v, 0 < M u v) (r : ℕ) :
    ∀ u v : V, 0 < (M ^ (r + 1)) u v := by
  induction r with
  | zero =>
    intro u v
    simpa using hpos u v
  | succ r ih =>
    intro u v
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos' (fun z _ ↦ mul_nonneg (ih u z).le (hpos z v).le)
      ⟨v, Finset.mem_univ v, mul_pos (ih u v) (hpos v v)⟩

/-- A finite digraph `D` has a well-defined limiting PageRank vector at jumping parameter `α`
when `(pageRankMatrix D α)ᵀ` is unichain and aperiodic on its unique closed communicating
class. -/
@[expose] def IsPageRankConvergent [DecidableEq V] (D : Digraph V) (α : ℝ) : Prop :=
  ∃ hU : (pageRankMatrix D α).transpose.IsUnichain,
    ∀ x ∈ hU.uniqueClosedClass, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      0 < ((pageRankMatrix D α).transpose ^ m) x x

/-- Definitional unfolding of `IsPageRankConvergent`. -/
lemma isPageRankConvergent_def [DecidableEq V] (D : Digraph V) (α : ℝ) :
    IsPageRankConvergent D α =
      (∃ hU : (pageRankMatrix D α).transpose.IsUnichain,
        ∀ x ∈ hU.uniqueClosedClass, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
          0 < ((pageRankMatrix D α).transpose ^ m) x x) :=
  rfl

/-- Unfolding equivalence for `IsPageRankConvergent`. -/
@[simp]
theorem isPageRankConvergent_iff [DecidableEq V] {D : Digraph V} {α : ℝ} :
    IsPageRankConvergent D α ↔
      ∃ hU : (pageRankMatrix D α).transpose.IsUnichain,
        ∀ x ∈ hU.uniqueClosedClass, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
          0 < ((pageRankMatrix D α).transpose ^ m) x x :=
  .rfl

/-- Extract the unichain witness from `IsPageRankConvergent`. -/
theorem IsPageRankConvergent.isUnichain [DecidableEq V] {D : Digraph V} {α : ℝ}
    (hC : IsPageRankConvergent D α) : (pageRankMatrix D α).transpose.IsUnichain :=
  hC.1

/-- Markov-chain convergence of `(pageRankMatrix D α) ^ t` from `IsPageRankConvergent`. -/
theorem IsPageRankConvergent.tendsto_pow [DecidableEq V] {D : Digraph V} {α : ℝ}
    (hC : IsPageRankConvergent D α) (i j : V) :
    Tendsto (fun t : ℕ ↦ ((pageRankMatrix D α) ^ t) i j) atTop
      (𝓝 (pageRankVector D α hC.isUnichain i)) := by
  obtain ⟨hU, hAp⟩ := hC
  have hlim := hU.tendsto_pow_of_isAperiodic_on_closedClass hAp j i
  refine hlim.congr fun t ↦ ?_
  rw [← Matrix.transpose_pow, Matrix.transpose_apply]

/-- Every nonempty finite digraph is PageRank-convergent for `0 ≤ α < 1`. -/
theorem isPageRankConvergent_of_lt_one [Nonempty V] [DecidableEq V] (D : Digraph V)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    IsPageRankConvergent D α := by
  refine ⟨isUnichain_pageRankMatrix_transpose_of_lt_one D hα₀ hα₁, fun x _ ↦ ⟨1, fun k hk ↦ ?_⟩⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm]
  exact pow_succ_pos_of_entry_pos (fun u v ↦ pageRankMatrix_pos_of_lt_one D hα₀ hα₁ v u) m x x

/-- Markov-chain limiting characterization for `0 ≤ α < 1`: for every `i j : V`,
`((pageRankMatrix D α) ^ t) i j → pageRankVector D α hU i` as `t → ∞`. -/
theorem tendsto_pageRankMatrix_pow_of_lt_one [Nonempty V] [DecidableEq V] (D : Digraph V)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (i j : V) :
    Tendsto (fun t : ℕ ↦ ((pageRankMatrix D α) ^ t) i j) atTop
      (𝓝 (pageRankVector D α (isUnichain_pageRankMatrix_transpose_of_lt_one D hα₀ hα₁) i)) :=
  (isPageRankConvergent_of_lt_one D hα₀ hα₁).tendsto_pow i j

/-- Any PageRank-convergent pair `(D, α)` (including `α = 1` when unichain and aperiodic on its
unique closed class) admits a unique stationary PageRank vector `pageRankVector D α hC.isUnichain`.
-/
theorem IsPageRankConvergent.existsUnique_isPageRankVector [DecidableEq V] {D : Digraph V} {α : ℝ}
    (hC : IsPageRankConvergent D α) :
    ∃! π : V → ℝ, IsPageRankVector D α π :=
  ⟨pageRankVector D α hC.isUnichain, isPageRankVector_pageRankVector D α hC.isUnichain,
    fun _ hπ ↦ eq_pageRankVector_of_isPageRankVector hC.isUnichain hπ⟩

end PageRankVector

section SectionOneFacts

variable {V : Type*} [Fintype V]

/-- **Section 1.4, Fact 1 (uniqueness form)**: when `α = 0`, the unique PageRank vector on a
nonempty finite digraph is the uniform distribution `fun _ ↦ 1 / Fintype.card V`. -/
theorem fact_alpha_zero_isPageRankVector_iff [Nonempty V] (D : Digraph V) (π : V → ℝ) :
    IsPageRankVector D 0 π ↔ π = fun _ ↦ 1 / (Fintype.card V : ℝ) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hentry (i j : V) : pageRankMatrix D 0 i j = 1 / (Fintype.card V : ℝ) := by
    by_cases hdeg : D.outDegree j = 0
    · exact pageRankMatrix_apply_of_outDegree_eq_zero 0 i hdeg
    · by_cases hadj : D.Adj j i
      · simp [pageRankMatrix_apply_of_adj 0 hadj]
      · simp [pageRankMatrix_apply_of_not_adj 0 hdeg hadj]
  constructor
  · rintro ⟨hprob, hstat⟩
    ext i
    have hi := congrFun hstat i
    simp only [Matrix.mulVec, dotProduct, hentry, ← Finset.mul_sum, hprob.sum_eq_one,
      mul_one] at hi
    exact hi.symm
  · rintro rfl
    refine ⟨⟨fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _), ?_⟩, ?_⟩
    · simp
    · ext i
      simp [Matrix.mulVec, dotProduct, hentry]

/-- **Section 1.4, Fact 1 (unichain form)**: when `α = 0`, `pageRankVector D 0 _` equals the
uniform distribution `fun _ ↦ 1 / Fintype.card V`. -/
theorem fact_alpha_zero_pageRankVector [Nonempty V] [DecidableEq V] (D : Digraph V) :
    pageRankVector D 0 (isUnichain_pageRankMatrix_transpose_of_lt_one D le_rfl zero_lt_one) =
      fun _ ↦ 1 / (Fintype.card V : ℝ) :=
  (fact_alpha_zero_isPageRankVector_iff D _).mp
    (isPageRankVector_pageRankVector D 0 _)

/-- **Section 1.4, Fact 2**: for any probability distribution `π : V → ℝ`, `‖π‖₂ ≤ 1`. -/
theorem fact_l2_norm_le_one {π : V → ℝ} (hπ : IsProbDist π) :
    ‖WithLp.toLp 2 π‖ ≤ 1 := by
  have hsq : ‖WithLp.toLp 2 π‖ ^ 2 ≤ 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ v : V, ‖π v‖ ^ 2 = ∑ v : V, π v * π v := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs, sq]
      _ ≤ ∑ v : V, π v * 1 := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hπ.le_one v) (hπ.nonneg v)
      _ = 1 := by simp [hπ.sum_eq_one]
  nlinarith [norm_nonneg (WithLp.toLp 2 π)]

/-- **Section 1.4, Fact 3**: for any probability distribution `π : V → ℝ`, `‖π‖_∞ ≤ 1`, i.e.,
`|π v| ≤ 1` for every vertex `v`. -/
theorem fact_linf_norm_le_one {π : V → ℝ} (hπ : IsProbDist π) (v : V) :
    |π v| ≤ 1 := by
  rw [abs_of_nonneg (hπ.nonneg v)]
  exact hπ.le_one v

/-- **Section 1.4, Fact 3 ($\ell_\infty$ `PiLp` form)**: for any probability distribution
`π : V → ℝ`, `‖WithLp.toLp (⊤ : ℝ≥0∞) π‖ ≤ 1`. -/
theorem fact_piLp_top_norm_le_one {π : V → ℝ} (hπ : IsProbDist π) :
    ‖WithLp.toLp (⊤ : ℝ≥0∞) π‖ ≤ 1 := by
  rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg zero_le_one]
  intro v
  simpa only [Real.norm_eq_abs] using fact_linf_norm_le_one hπ v

/-- **Section 1.4, Fact 4**: for any two probability distributions `π₁ π₂ : V → ℝ`,
`‖π₁ - π₂‖_∞ ≤ 1`, i.e., `|π₁ v - π₂ v| ≤ 1` for every vertex `v`. -/
theorem fact_diff_linf_norm_le_one {π₁ π₂ : V → ℝ} (hπ₁ : IsProbDist π₁) (hπ₂ : IsProbDist π₂)
    (v : V) :
    |π₁ v - π₂ v| ≤ 1 := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith [hπ₁.nonneg v, hπ₂.le_one v]
  · linarith [hπ₁.le_one v, hπ₂.nonneg v]

/-- **Section 1.4, Fact 5**: for any two probability distributions `π₁ π₂ : V → ℝ`,
`‖π₁ - π₂‖₂ ≤ √2`. -/
theorem fact_diff_l2_norm_le_sqrt_two {π₁ π₂ : V → ℝ} (hπ₁ : IsProbDist π₁)
    (hπ₂ : IsProbDist π₂) :
    ‖WithLp.toLp 2 (π₁ - π₂)‖ ≤ Real.sqrt 2 := by
  have hsq : ‖WithLp.toLp 2 (π₁ - π₂)‖ ^ 2 ≤ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ v : V, ‖(π₁ - π₂) v‖ ^ 2 = ∑ v : V, (π₁ v - π₂ v) ^ 2 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ v : V, (π₁ v + π₂ v) := by
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have h10 := hπ₁.nonneg v
        have h11 := hπ₁.le_one v
        have h20 := hπ₂.nonneg v
        have h21 := hπ₂.le_one v
        nlinarith
      _ = 2 := by
        rw [Finset.sum_add_distrib, hπ₁.sum_eq_one, hπ₂.sum_eq_one]
        norm_num
  calc
    ‖WithLp.toLp 2 (π₁ - π₂)‖ = Real.sqrt (‖WithLp.toLp 2 (π₁ - π₂)‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hsq

/-- **Section 1.4, Fact 4 ($\ell_\infty$ `PiLp` form)**: for any two probability distributions
`π₁ π₂ : V → ℝ`, `‖WithLp.toLp (⊤ : ℝ≥0∞) (π₁ - π₂)‖ ≤ 1`. -/
theorem fact_diff_piLp_top_norm_le_one {π₁ π₂ : V → ℝ} (hπ₁ : IsProbDist π₁)
    (hπ₂ : IsProbDist π₂) :
    ‖WithLp.toLp (⊤ : ℝ≥0∞) (π₁ - π₂)‖ ≤ 1 := by
  rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg zero_le_one]
  intro v
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using fact_diff_linf_norm_le_one hπ₁ hπ₂ v

/-- **Section 3 ($\ell_1$ bound)**: for any two probability distributions `π₁ π₂ : V → ℝ`,
`‖π₁ - π₂‖₁ ≤ 2`. -/
theorem fact_diff_l1_norm_le_two {π₁ π₂ : V → ℝ} (hπ₁ : IsProbDist π₁) (hπ₂ : IsProbDist π₂) :
    ‖WithLp.toLp 1 (π₁ - π₂)‖ ≤ 2 := by
  rw [PiLp.norm_eq_of_L1]
  calc
    ∑ v : V, ‖WithLp.toLp 1 (π₁ - π₂) v‖ = ∑ v : V, |π₁ v - π₂ v| := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [Real.norm_eq_abs]
    _ ≤ ∑ v : V, (π₁ v + π₂ v) := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      rw [abs_le]
      refine ⟨?_, ?_⟩ <;> linarith [hπ₁.nonneg v, hπ₂.nonneg v]
    _ = 2 := by
      rw [Finset.sum_add_distrib, hπ₁.sum_eq_one, hπ₂.sum_eq_one]
      norm_num

/-- Exact squared $\ell_2$-distance between a Dirac distribution `Pi.single a 1` and any vector
`π : V → ℝ`: `‖Pi.single a 1 - π‖₂² = 1 - 2 * π a + ‖π‖₂²`. -/
theorem l2_norm_sq_pi_single_sub [DecidableEq V] (a : V) (π : V → ℝ) :
    ‖WithLp.toLp 2 ((Pi.single a (1 : ℝ) : V → ℝ) - π)‖ ^ 2 =
      1 - 2 * π a + ‖WithLp.toLp 2 π‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have hterm (v : V) :
      ‖((Pi.single a (1 : ℝ) : V → ℝ) - π) v‖ ^ 2 =
        (if v = a then 1 - 2 * π a else 0) + ‖π v‖ ^ 2 := by
    simp only [Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    by_cases hva : v = a
    · subst hva
      simp only [Pi.single_eq_same, ite_true]
      ring
    · simp only [Pi.single_eq_of_ne hva, hva, ite_false]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Exact $\ell_1$-distance between a Dirac distribution `Pi.single a 1` and any probability
distribution `π : V → ℝ`: `‖Pi.single a 1 - π‖₁ = 2 * (1 - π a)`. -/
theorem l1_norm_pi_single_sub [DecidableEq V] (a : V) {π : V → ℝ} (hπ : IsProbDist π) :
    ‖WithLp.toLp 1 ((Pi.single a (1 : ℝ) : V → ℝ) - π)‖ = 2 * (1 - π a) := by
  rw [PiLp.norm_eq_of_L1]
  have hterm (v : V) :
      ‖WithLp.toLp 1 ((Pi.single a (1 : ℝ) : V → ℝ) - π) v‖ =
        (if v = a then 1 - 2 * π a else 0) + π v := by
    change |((Pi.single a (1 : ℝ) : V → ℝ) - π) v| = _
    rw [Pi.sub_apply]
    by_cases hva : v = a
    · subst hva
      rw [Pi.single_eq_same, abs_of_nonneg (sub_nonneg.mpr (hπ.le_one v))]
      simp only [ite_true]
      ring
    · rw [Pi.single_eq_of_ne hva, zero_sub, abs_neg, abs_of_nonneg (hπ.nonneg v)]
      simp only [hva, ite_false, zero_add]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    hπ.sum_eq_one]
  ring

/-- Exact $\ell_\infty$-distance between a Dirac distribution `Pi.single a 1` and any probability
distribution `π : V → ℝ`: `‖Pi.single a 1 - π‖_∞ = 1 - π a`. -/
theorem piLp_top_norm_pi_single_sub [DecidableEq V] (a : V) {π : V → ℝ} (hπ : IsProbDist π) :
    ‖WithLp.toLp (⊤ : ℝ≥0∞) ((Pi.single a (1 : ℝ) : V → ℝ) - π)‖ = 1 - π a := by
  have hle : ‖WithLp.toLp (⊤ : ℝ≥0∞) ((Pi.single a (1 : ℝ) : V → ℝ) - π)‖ ≤ 1 - π a := by
    rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg (sub_nonneg.mpr (hπ.le_one a))]
    intro v
    rw [Pi.sub_apply, Real.norm_eq_abs]
    by_cases hva : v = a
    · subst hva
      rw [Pi.single_eq_same, abs_of_nonneg (sub_nonneg.mpr (hπ.le_one v))]
    · rw [Pi.single_eq_of_ne hva, zero_sub, abs_neg, abs_of_nonneg (hπ.nonneg v)]
      have hsub : π v + π a ≤ ∑ u : V, π u := by
        have h2 : ∑ u ∈ ({v, a} : Finset V), π u ≤ ∑ u : V, π u :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ ↦ hπ.nonneg u
        rwa [Finset.sum_pair hva] at h2
      linarith [hπ.sum_eq_one]
  have hge : 1 - π a ≤ ‖WithLp.toLp (⊤ : ℝ≥0∞) ((Pi.single a (1 : ℝ) : V → ℝ) - π)‖ := by
    rw [PiLp.norm_toLp]
    have ha := norm_le_pi_norm ((Pi.single a (1 : ℝ) : V → ℝ) - π) a
    simpa only [Pi.sub_apply, Pi.single_eq_same, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hπ.le_one a))] using ha
  exact le_antisymm hle hge

/-- Net probability change $\Delta \pi_v = (\mathbf{R} \pi)_v - \pi_v$ at vertex `v`. -/
@[expose] noncomputable def deltaPi (D : Digraph V) (α : ℝ) (π : V → ℝ) (v : V) : ℝ :=
  (pageRankMatrix D α *ᵥ π) v - π v

/-- Definitional unfolding of `deltaPi`. -/
lemma deltaPi_def (D : Digraph V) (α : ℝ) (π : V → ℝ) (v : V) :
    deltaPi D α π v = (pageRankMatrix D α *ᵥ π) v - π v :=
  rfl

/-- Stationary condition `pageRankMatrix D α *ᵥ π = π` is equivalent to `∀ v, deltaPi D α π v = 0`.
-/
theorem deltaPi_eq_zero_iff (D : Digraph V) (α : ℝ) (π : V → ℝ) :
    (∀ v : V, deltaPi D α π v = 0) ↔ pageRankMatrix D α *ᵥ π = π := by
  simp only [deltaPi_def, sub_eq_zero, funext_iff]

/-- **Section 2.2.2, Lemma**: any PageRank vector satisfies `deltaPi D α π v = 0` at every vertex
`v`. -/
theorem IsPageRankVector.deltaPi_eq_zero {D : Digraph V} {α : ℝ} {π : V → ℝ}
    (hπ : IsPageRankVector D α π) (v : V) :
    deltaPi D α π v = 0 :=
  (deltaPi_eq_zero_iff D α π).mpr hπ.2 v

end SectionOneFacts

section DigraphIsoTransport

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Digraph isomorphisms preserve the PageRank transition matrix entrywise. -/
theorem pageRankMatrix_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (α : ℝ) (i j : V) :
    pageRankMatrix E α (φ i) (φ j) = pageRankMatrix D α i j := by
  have hcard : Fintype.card W = Fintype.card V := Fintype.card_congr φ.toEquiv.symm
  have hdeg : E.outDegree (φ j) = D.outDegree j := φ.outDegree_eq j
  by_cases hdz : D.outDegree j = 0
  · have hdz' : E.outDegree (φ j) = 0 := hdeg.trans hdz
    rw [pageRankMatrix_apply_of_outDegree_eq_zero α (φ i) hdz',
      pageRankMatrix_apply_of_outDegree_eq_zero α i hdz, hcard]
  · have hdz' : E.outDegree (φ j) ≠ 0 := hdeg ▸ hdz
    by_cases hadj : D.Adj j i
    · have hadj' : E.Adj (φ j) (φ i) := φ.map_rel_iff.mpr hadj
      rw [pageRankMatrix_apply_of_adj α hadj', pageRankMatrix_apply_of_adj α hadj, hdeg, hcard]
    · have hadj' : ¬ E.Adj (φ j) (φ i) := fun h ↦ hadj (φ.map_rel_iff.mp h)
      rw [pageRankMatrix_apply_of_not_adj α hdz' hadj',
        pageRankMatrix_apply_of_not_adj α hdz hadj, hcard]

private lemma pageRankMatrix_transpose_pow_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    [DecidableEq V] [DecidableEq W] (α : ℝ) (n : ℕ) (i j : V) :
    ((pageRankMatrix E α).transpose ^ n) (φ i) (φ j) =
      ((pageRankMatrix D α).transpose ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    simp [φ.injective.eq_iff]
  | succ n ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply,
      ← Equiv.sum_comp φ.toEquiv (fun w ↦
        ((pageRankMatrix E α).transpose ^ n) (φ i) w *
          (pageRankMatrix E α).transpose w (φ j))]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    change ((pageRankMatrix E α).transpose ^ n) (φ i) (φ u) *
        (pageRankMatrix E α).transpose (φ u) (φ j) =
      ((pageRankMatrix D α).transpose ^ n) i u * (pageRankMatrix D α).transpose u j
    rw [ih i u, Matrix.transpose_apply, Matrix.transpose_apply, pageRankMatrix_iso φ α j u]

/-- Digraph isomorphisms preserve `IsPageRankVector` under pullback along `φ`. -/
theorem isPageRankVector_iso_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (α : ℝ)
    (π : W → ℝ) :
    IsPageRankVector E α π ↔ IsPageRankVector D α (π ∘ φ) := by
  have hprob : IsProbDist π ↔ IsProbDist (π ∘ φ) := by
    simp only [isProbDist_iff, Function.comp_apply]
    constructor
    · rintro ⟨hn, hs⟩
      exact ⟨fun v ↦ hn (φ v), (Equiv.sum_comp φ.toEquiv π).trans hs⟩
    · rintro ⟨hn, hs⟩
      refine ⟨fun w ↦ ?_, (Equiv.sum_comp φ.toEquiv π).symm.trans hs⟩
      obtain ⟨v, rfl⟩ := φ.surjective w
      exact hn v
  have hstat : pageRankMatrix E α *ᵥ π = π ↔ pageRankMatrix D α *ᵥ (π ∘ φ) = (π ∘ φ) := by
    simp only [funext_iff, Matrix.mulVec, dotProduct, Function.comp_apply]
    constructor
    · intro h i
      have hi := h (φ i)
      rw [← Equiv.sum_comp φ.toEquiv (fun w ↦ pageRankMatrix E α (φ i) w * π w)] at hi
      refine Eq.trans ?_ hi
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change pageRankMatrix D α i j * π (φ j) = pageRankMatrix E α (φ i) (φ j) * π (φ j)
      rw [pageRankMatrix_iso φ α i j]
    · intro h w
      obtain ⟨i, rfl⟩ := φ.surjective w
      have hi := h i
      rw [← Equiv.sum_comp φ.toEquiv (fun u ↦ pageRankMatrix E α (φ i) u * π u)]
      refine Eq.trans ?_ hi
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change pageRankMatrix E α (φ i) (φ j) * π (φ j) = pageRankMatrix D α i j * π (φ j)
      rw [pageRankMatrix_iso φ α i j]
  simp only [isPageRankVector_iff, hprob, hstat]

/-- Digraph isomorphisms preserve unichainness of `(pageRankMatrix _ α)ᵀ`. -/
theorem isUnichain_pageRankMatrix_iso_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    [DecidableEq V] [DecidableEq W] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    (pageRankMatrix E α).transpose.IsUnichain ↔ (pageRankMatrix D α).transpose.IsUnichain := by
  have hne : Nonempty V ↔ Nonempty W := φ.toEquiv.nonempty_congr
  by_cases hV : Nonempty V
  · have hW : Nonempty W := hne.mp hV
    have hSE := isStochasticMatrix_pageRankMatrix_transpose E hα₀ hα₁
    have hSD := isStochasticMatrix_pageRankMatrix_transpose D hα₀ hα₁
    rw [Matrix.isUnichain_iff_exists_forall_pow_pos hSE,
      Matrix.isUnichain_iff_exists_forall_pow_pos hSD]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨v, rfl⟩ := φ.surjective y
      refine ⟨v, fun x ↦ ?_⟩
      obtain ⟨n, hn⟩ := hy (φ x)
      exact ⟨n, by rwa [pageRankMatrix_transpose_pow_iso] at hn⟩
    · rintro ⟨v, hv⟩
      refine ⟨φ v, fun y ↦ ?_⟩
      obtain ⟨x, rfl⟩ := φ.surjective y
      obtain ⟨n, hn⟩ := hv x
      exact ⟨n, by rwa [pageRankMatrix_transpose_pow_iso]⟩
  · constructor <;> intro hU
    · exact absurd (hne.mpr hU.nonempty) hV
    · exact absurd hU.nonempty hV

/-- Digraph isomorphisms transport the canonical `pageRankVector` coordinatewise. -/
theorem pageRankVector_iso {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    [DecidableEq V] [DecidableEq W] {α : ℝ}
    (hUD : (pageRankMatrix D α).transpose.IsUnichain)
    (hUE : (pageRankMatrix E α).transpose.IsUnichain) (v : V) :
    pageRankVector E α hUE (φ v) = pageRankVector D α hUD v := by
  have hpr : IsPageRankVector D α (pageRankVector E α hUE ∘ φ) :=
    (isPageRankVector_iso_iff φ α _).mp (isPageRankVector_pageRankVector E α hUE)
  exact congrFun (eq_pageRankVector_of_isPageRankVector hUD hpr) v

/-- Digraph isomorphisms preserve `IsPageRankConvergent`. -/
theorem isPageRankConvergent_iso_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    [DecidableEq V] [DecidableEq W] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    IsPageRankConvergent E α ↔ IsPageRankConvergent D α := by
  constructor
  · rintro ⟨hUE, hAp⟩
    have hUD : (pageRankMatrix D α).transpose.IsUnichain :=
      (isUnichain_pageRankMatrix_iso_iff φ hα₀ hα₁).mp hUE
    refine ⟨hUD, fun v hv ↦ ?_⟩
    have hpos : 0 < hUE.stationary (φ v) := by
      rw [← pageRankVector_def E α hUE, pageRankVector_iso φ hUD hUE v, pageRankVector_def]
      exact (hUD.stationary_pos_iff_mem_uniqueClosedClass v).mpr hv
    obtain ⟨N, hN⟩ := hAp (φ v) ((hUE.stationary_pos_iff_mem_uniqueClosedClass (φ v)).mp hpos)
    exact ⟨N, fun m hm ↦ by simpa [pageRankMatrix_transpose_pow_iso] using hN m hm⟩
  · rintro ⟨hUD, hAp⟩
    have hUE : (pageRankMatrix E α).transpose.IsUnichain :=
      (isUnichain_pageRankMatrix_iso_iff φ hα₀ hα₁).mpr hUD
    refine ⟨hUE, fun w hw ↦ ?_⟩
    obtain ⟨v, rfl⟩ := φ.surjective w
    have hpos : 0 < hUD.stationary v := by
      rw [← pageRankVector_def D α hUD, ← pageRankVector_iso φ hUD hUE v, pageRankVector_def]
      exact (hUE.stationary_pos_iff_mem_uniqueClosedClass (φ v)).mpr hw
    obtain ⟨N, hN⟩ := hAp v ((hUD.stationary_pos_iff_mem_uniqueClosedClass v).mp hpos)
    exact ⟨N, fun m hm ↦ by simpa [pageRankMatrix_transpose_pow_iso] using hN m hm⟩

/-- Precomposing by an equivalence preserves the `PiLp 2` norm on finite types. -/
theorem piLp_two_norm_comp_equiv (e : V ≃ W) (f : W → ℝ) :
    ‖WithLp.toLp 2 (f ∘ e)‖ = ‖WithLp.toLp 2 f‖ := by
  have hsq : ‖WithLp.toLp 2 (f ∘ e)‖ ^ 2 = ‖WithLp.toLp 2 f‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Equiv.sum_comp e fun w ↦ ‖f w‖ ^ 2
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (f ∘ e))), hsq,
    Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 f))]

end DigraphIsoTransport

end Papers.arxiv_2104_07727
