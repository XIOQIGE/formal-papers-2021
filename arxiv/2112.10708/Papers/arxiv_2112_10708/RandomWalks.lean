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

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Papers.arxiv_2112_10708.GeneralizedSpectrum

/-!
# Random Walks, Bistochastic Variance Reduction, and Graph Metropolis Moran's $I$

Random-walk and variance-reduction interpretations of Moran's spatial autocorrelation index
$\mathcal{I}(v; W)$ for bistochastic Markov matrices and uniformizing graph Metropolis transition
matrices, formalizing Section 5 (standard-eigenvalue reduction for $M$) and Section 7
(`\label{sec:WalksandI}`) of Moon Duchin, James M. Murphy, and Thomas Weighill, *Measuring
Segregation via Analysis on Graphs* (`arXiv:2112.10708`,
`arXiv.tex`) under standard Lean axioms.

1. **Markov evolution and bistochastic moment contraction**: preservation of
   `ProbabilityTheory.sampleMean` under left row-stochastic steps `v ᵥ* Q` (and right
   column-stochastic steps `Q *ᵥ v`), commutation of `ProbabilityTheory.centerVec` with `v ᵥ* Q` for
   `Q ∈ doublyStochastic ℝ V`, and one-step contraction of `ProbabilityTheory.sampleVariance` and
   `ProbabilityTheory.sampleStdDev`.
2. **Bistochastic variance reduction and autocorrelation decomposition**:
   $\mathcal{I}(v; Q Q^\top) = \mathrm{Var}_n(v^\top Q) / \mathrm{Var}_n(v) =
   (\sigma_1 / \sigma_0)^2 \in [0, 1]$, one-step decomposition $\mathcal{I}(v; Q) =
   (\mathbf{y}^\top \mathbf{x}) / (\mathbf{x}^\top \mathbf{x}) = \rho(v, v^\top Q) \cdot
   (\sigma_1 / \sigma_0)$, general bistochastic enclosure $\mathcal{I}(v; Q) \in [-1, 1]$ (even for
   non-symmetric bistochastic matrices), and the forward implication of the Gram decomposition
   remark with an explicit `Fin 3` counterexample to its converse.
3. **Graph Metropolis approximation, ordinary-eigenvalue extremization, and $[-1, 1]$ range**:
   realization of `G.metropolisMatrix` as `Matrix.metropolisHastings G.walkMatrix (fun _ ↦ (|V|)⁻¹)`
   on nonempty graphs, `IsLeast` off-diagonal $\ell^1$ optimality among symmetric bistochastic
   matrices (via Billera–Diaconis), top stationary eigenvalue $\lambda_1(M) = 1$ realized at
   $\mathbf{1}$, descending orthonormal eigenbasis and exact ordinary-eigenvalue interval
   `moranRange G.metropolisMatrix = [λ_{|V|}(M), λ_2(M)] ⊆ [-1, 1]`, regular-graph coincidence with
   `G.walkMatrix`, and concrete `[Nontrivial]` witnesses on `Fin 2`, `Fin 3`, and `pathGraph 3`.

## Main declarations

- **Markov moment preservation & contraction**:
  `sampleMean_vecMul_of_mem_rowStochastic`, `sampleMean_mulVec_of_mem_colStochastic`,
  `sampleMean_vecMul_of_mem_doublyStochastic`,
  `vecMul_mem_meanZeroSubspace_of_mem_rowStochastic`,
  `centerVec_vecMul_of_mem_doublyStochastic`, `centerVec_vecMul_dotProduct_self_le`,
  `sampleVariance_vecMul_le_of_mem_doublyStochastic`,
  `sampleStdDev_vecMul_le_of_mem_doublyStochastic`.
- **Bistochastic Moran's $\mathcal{I}$, symmetric spectrum & Gram decomposition**:
  `moranI_mul_transpose_eq_sampleVariance_div`, `moranI_mul_transpose_eq_sq_sampleStdDev_div`,
  `moranI_mul_transpose_of_sampleStdDev_eq_zero`, `moranI_mul_transpose_nonneg`,
  `moranI_mul_transpose_le_one`, `moranRange_mul_transpose_subset_Icc`,
  `moranI_eq_centerVec_vecMul_dotProduct_div`, `moranI_eq_zero_of_sampleStdDev_vecMul_eq_zero`,
  `moranI_eq_empiricalCorrelation_mul_sampleStdDev_div`,
  `abs_moranI_le_one_of_mem_doublyStochastic`, `moranI_mem_Icc_of_mem_doublyStochastic`,
  `moranRange_subset_Icc_of_mem_doublyStochastic`, `mulVec_one_of_mem_doublyStochastic`,
  `eigenvalues₀_zero_of_symm_mem_doublyStochastic`,
  `exists_orthonormal_eigenbasis_of_symm_mem_doublyStochastic`,
  `moranRange_eq_Icc_of_symm_mem_doublyStochastic`,
  `isLeast_moranRange_of_symm_mem_doublyStochastic`,
  `isGreatest_moranRange_of_symm_mem_doublyStochastic`,
  `exists_mem_doublyStochastic_mul_transpose_imp`,
  `bistochasticPsdCounterexample`, `not_iff_doublyStochastic_posSemidef_isSymm_fin_three`.
- **Graph Metropolis Moran's $\mathcal{I}$, ordinary-eigenvalue interval & witnesses**:
  `metropolisMatrix_mem_doublyStochastic_and_isSymm`,
  `metropolisMatrix_eq_metropolisHastings_uniform`, `isLeast_offDiag_l1_metropolisMatrix`,
  `moranI_sq_metropolisMatrix_eq_sq_sampleStdDev_div`, `moranI_sq_metropolisMatrix_mem_Icc`,
  `moranI_metropolisMatrix_eq_centerVec_dotProduct_div`,
  `moranI_metropolisMatrix_eq_empiricalCorrelation_mul_sampleStdDev_div`,
  `metropolisMatrix_mulVec_one`, `eigenvalues₀_metropolisMatrix_zero`,
  `exists_orthonormal_metropolisMatrix_eigenbasis`,
  `moranRange_metropolisMatrix_eq_Icc`, `isLeast_moranRange_metropolisMatrix`,
  `isGreatest_moranRange_metropolisMatrix`,
  `moranI_metropolisMatrix_mem_Icc`, `abs_moranI_metropolisMatrix_le_one`,
  `moranRange_metropolisMatrix_subset_Icc`,
  `moranI_metropolisMatrix_eq_walkMatrix_of_isRegularOfDegree`,
  `moranRange_metropolisMatrix_eq_walkMatrix_of_isRegularOfDegree`,
  `exists_doublyStochastic_sampleStdDev_pos_vecMul_eq_zero`,
  `exists_nonsymm_doublyStochastic_moranI_fin_three`, `moranI_metropolisMatrix_top_fin_two`,
  `moranI_walkMatrix_pathGraph_three_gradient`,
  `moranI_metropolisMatrix_pathGraph_three_gradient`,
  `moranI_metropolisMatrix_pathGraph_three_ne_walkMatrix`.

## Source correspondence

Corresponds to Section 5 (line 594) and Section 7 (`\label{sec:WalksandI}`, lines 927–1000) of
`arXiv.tex` (`arXiv:2112.10708`):
- Prose on Markov evolution & Metropolis–Hastings (lines 930–939):
  `sampleMean_vecMul_of_mem_rowStochastic`, `sampleMean_mulVec_of_mem_colStochastic`,
  `sampleMean_vecMul_of_mem_doublyStochastic`, `vecMul_mem_meanZeroSubspace_of_mem_rowStochastic`,
  `centerVec_vecMul_of_mem_doublyStochastic`, `centerVec_vecMul_dotProduct_self_le`,
  `sampleVariance_vecMul_le_of_mem_doublyStochastic`,
  `sampleStdDev_vecMul_le_of_mem_doublyStochastic`.
- Theorem 7.1 (`\label{thm:randomwalks}`, lines 941–965):
  - Part (a): `moranI_mul_transpose_eq_sampleVariance_div`,
    `moranI_mul_transpose_eq_sq_sampleStdDev_div`, `moranI_mul_transpose_of_sampleStdDev_eq_zero`,
    `moranI_mul_transpose_nonneg`, `moranI_mul_transpose_le_one`,
    `moranRange_mul_transpose_subset_Icc`.
  - Part (b): `moranI_eq_centerVec_vecMul_dotProduct_div`,
    `moranI_eq_zero_of_sampleStdDev_vecMul_eq_zero`,
    `moranI_eq_empiricalCorrelation_mul_sampleStdDev_div`,
    `exists_doublyStochastic_sampleStdDev_pos_vecMul_eq_zero`.
- Post-theorem prose on Gram decomposition & autocorrelation bounds (lines 967–968):
  `abs_moranI_le_one_of_mem_doublyStochastic`, `moranI_mem_Icc_of_mem_doublyStochastic`,
  `moranRange_subset_Icc_of_mem_doublyStochastic`, `exists_mem_doublyStochastic_mul_transpose_imp`,
  `bistochasticPsdCounterexample`, `bistochasticPsdCounterexample_def`,
  `bistochasticPsdCounterexample_apply`, `bistochasticPsdCounterexample_mem_doublyStochastic`,
  `isSymm_bistochasticPsdCounterexample`, `posSemidef_bistochasticPsdCounterexample`,
  `not_exists_mem_doublyStochastic_mul_transpose_eq_counterexample`,
  `not_iff_doublyStochastic_posSemidef_isSymm_fin_three`,
  `exists_nonsymm_doublyStochastic_moranI_fin_three`.
- Billera–Diaconis symmetric bistochastic approximation & regular graphs (lines 970–979):
  `metropolisMatrix_mem_doublyStochastic_and_isSymm`,
  `metropolisMatrix_eq_metropolisHastings_uniform`, `isLeast_offDiag_l1_metropolisMatrix`,
  `moranI_sq_metropolisMatrix_eq_sq_sampleStdDev_div`, `moranI_sq_metropolisMatrix_mem_Icc`,
  `moranI_metropolisMatrix_eq_centerVec_dotProduct_div`,
  `moranI_metropolisMatrix_eq_empiricalCorrelation_mul_sampleStdDev_div`,
  `moranI_metropolisMatrix_eq_walkMatrix_of_isRegularOfDegree`,
  `moranRange_metropolisMatrix_eq_walkMatrix_of_isRegularOfDegree`.
- Standard-eigenvalue reduction, top stationary eigenvalue $\lambda_1(M) = 1$, Corollary 7.2, &
  spectral gap $1 - \lambda_2(M)$ (lines 594, 990–996):
  `mulVec_one_of_mem_doublyStochastic`, `eigenvalues₀_zero_of_symm_mem_doublyStochastic`,
  `exists_orthonormal_eigenbasis_of_symm_mem_doublyStochastic`,
  `moranRange_eq_Icc_of_symm_mem_doublyStochastic`,
  `isLeast_moranRange_of_symm_mem_doublyStochastic`,
  `isGreatest_moranRange_of_symm_mem_doublyStochastic`,
  `metropolisMatrix_mulVec_one`, `eigenvalues₀_metropolisMatrix_zero`,
  `exists_orthonormal_metropolisMatrix_eigenbasis`,
  `moranRange_metropolisMatrix_eq_Icc`, `isLeast_moranRange_metropolisMatrix`,
  `isGreatest_moranRange_metropolisMatrix`,
  `moranI_metropolisMatrix_mem_Icc`, `abs_moranI_metropolisMatrix_le_one`,
  `moranRange_metropolisMatrix_subset_Icc`, `moranI_metropolisMatrix_top_fin_two`,
  `moranI_walkMatrix_pathGraph_three_gradient`,
  `moranI_metropolisMatrix_pathGraph_three_gradient`,
  `moranI_metropolisMatrix_pathGraph_three_ne_walkMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2112_10708

open Finset Matrix SimpleGraph
open scoped Matrix InnerProductSpace

/-! ### 1. Markov Evolution and Bistochastic Moment Contraction -/

section BistochasticMoments

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One left step `v ᵥ* Q` of a row-stochastic matrix `Q` preserves `ProbabilityTheory.sampleMean`.
-/
theorem sampleMean_vecMul_of_mem_rowStochastic {Q : Matrix V V ℝ}
    (hQ : Q ∈ rowStochastic ℝ V) (v : V → ℝ) :
    ProbabilityTheory.sampleMean (v ᵥ* Q) = ProbabilityTheory.sampleMean v := by
  have hsum : ∑ j : V, (v ᵥ* Q) j = ∑ i : V, v i := by
    calc ∑ j : V, (v ᵥ* Q) j = (v ᵥ* Q) ⬝ᵥ 1 := by simp [dotProduct]
      _ = v ⬝ᵥ (Q *ᵥ 1) := (dotProduct_mulVec v Q 1).symm
      _ = v ⬝ᵥ 1 := by rw [one_vecMul_of_mem_rowStochastic hQ]
      _ = ∑ i : V, v i := by simp [dotProduct]
  simp only [ProbabilityTheory.sampleMean_apply, hsum]

/-- Right multiplication `Q *ᵥ v` by a column-stochastic matrix `Q` preserves
`ProbabilityTheory.sampleMean`. -/
theorem sampleMean_mulVec_of_mem_colStochastic {Q : Matrix V V ℝ}
    (hQ : Q ∈ colStochastic ℝ V) (v : V → ℝ) :
    ProbabilityTheory.sampleMean (Q *ᵥ v) = ProbabilityTheory.sampleMean v := by
  have hsum : ∑ i : V, (Q *ᵥ v) i = ∑ j : V, v j := by
    calc ∑ i : V, (Q *ᵥ v) i = 1 ⬝ᵥ (Q *ᵥ v) := by simp [dotProduct]
      _ = (1 ᵥ* Q) ⬝ᵥ v := dotProduct_mulVec 1 Q v
      _ = 1 ⬝ᵥ v := by rw [one_vecMul_of_mem_colStochastic hQ]
      _ = ∑ j : V, v j := by simp [dotProduct]
  simp only [ProbabilityTheory.sampleMean_apply, hsum]

/-- One left step `v ᵥ* Q` of a doubly stochastic matrix `Q` preserves
`ProbabilityTheory.sampleMean`. -/
theorem sampleMean_vecMul_of_mem_doublyStochastic {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) (v : V → ℝ) :
    ProbabilityTheory.sampleMean (v ᵥ* Q) = ProbabilityTheory.sampleMean v :=
  sampleMean_vecMul_of_mem_rowStochastic
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hQ).1 v

/-- Left multiplication by a row-stochastic matrix `Q` maps `Matrix.meanZeroSubspace V` into itself.
-/
theorem vecMul_mem_meanZeroSubspace_of_mem_rowStochastic {Q : Matrix V V ℝ}
    (hQ : Q ∈ rowStochastic ℝ V) {x : V → ℝ} (hx : x ∈ meanZeroSubspace V) :
    x ᵥ* Q ∈ meanZeroSubspace V := by
  rw [mem_meanZeroSubspace_iff_dotProduct_one, ← dotProduct_mulVec,
    one_vecMul_of_mem_rowStochastic hQ]
  exact mem_meanZeroSubspace_iff_dotProduct_one.mp hx

/-- For a doubly stochastic matrix `Q`, zero-centering commutes with one left Markov step:
`centerVec (v ᵥ* Q) = centerVec v ᵥ* Q`. -/
theorem centerVec_vecMul_of_mem_doublyStochastic {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) (v : V → ℝ) :
    ProbabilityTheory.centerVec (v ᵥ* Q) = ProbabilityTheory.centerVec v ᵥ* Q := by
  ext j
  rw [ProbabilityTheory.centerVec_apply, sampleMean_vecMul_of_mem_doublyStochastic hQ v]
  simp only [vecMul, dotProduct, ProbabilityTheory.centerVec_apply, sub_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, sum_col_of_mem_doublyStochastic hQ j, mul_one]

/-- One left step of a doubly stochastic matrix `Q` contracts the squared Euclidean norm of
`ProbabilityTheory.centerVec v`. -/
theorem centerVec_vecMul_dotProduct_self_le {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) (v : V → ℝ) :
    ProbabilityTheory.centerVec (v ᵥ* Q) ⬝ᵥ ProbabilityTheory.centerVec (v ᵥ* Q) ≤
      ProbabilityTheory.centerVec v ⬝ᵥ ProbabilityTheory.centerVec v := by
  rw [centerVec_vecMul_of_mem_doublyStochastic hQ v]
  exact vecMul_dotProduct_self_le_of_mem_doublyStochastic hQ (ProbabilityTheory.centerVec v)

omit [DecidableEq V] in
private lemma sampleVariance_eq_dotProduct_centerVec_div (u : V → ℝ) :
    ProbabilityTheory.sampleVariance u =
      (ProbabilityTheory.centerVec u ⬝ᵥ ProbabilityTheory.centerVec u) / (Fintype.card V : ℝ) := by
  rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_eq_sum_centerVec]
  simp [dotProduct, sq]

/-- One left step of a doubly stochastic matrix `Q` contracts `ProbabilityTheory.sampleVariance`. -/
theorem sampleVariance_vecMul_le_of_mem_doublyStochastic {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) (v : V → ℝ) :
    ProbabilityTheory.sampleVariance (v ᵥ* Q) ≤ ProbabilityTheory.sampleVariance v := by
  rw [sampleVariance_eq_dotProduct_centerVec_div, sampleVariance_eq_dotProduct_centerVec_div]
  exact div_le_div_of_nonneg_right (centerVec_vecMul_dotProduct_self_le hQ v) (Nat.cast_nonneg _)

/-- One left step of a doubly stochastic matrix `Q` contracts `ProbabilityTheory.sampleStdDev`. -/
theorem sampleStdDev_vecMul_le_of_mem_doublyStochastic {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) (v : V → ℝ) :
    ProbabilityTheory.sampleStdDev (v ᵥ* Q) ≤ ProbabilityTheory.sampleStdDev v := by
  rw [ProbabilityTheory.sampleStdDev_def, ProbabilityTheory.sampleStdDev_def]
  exact Real.sqrt_le_sqrt (sampleVariance_vecMul_le_of_mem_doublyStochastic hQ v)

end BistochasticMoments

/-! ### 2. Bistochastic Variance Reduction, Autocorrelation, and Gram Counterexample -/

section RandomWalkMoranI

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For any doubly stochastic matrix `Q` and vector `v : V → ℝ`, Moran's $\mathcal{I}(v; Q Q^\top)$
equals the one-step variance ratio `sampleVariance (v ᵥ* Q) / sampleVariance v`. -/
theorem moranI_mul_transpose_eq_sampleVariance_div {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) (v : V → ℝ) :
    moranI (Q * Qᵀ) v =
      ProbabilityTheory.sampleVariance (v ᵥ* Q) / ProbabilityTheory.sampleVariance v := by
  have hQQT_row : Q * Qᵀ ∈ rowStochastic ℝ V :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
      (mul_transpose_mem_doublyStochastic hQ)).1
  rw [moranI_of_mem_rowStochastic hQQT_row, dotProduct_mul_transpose_mulVec,
    ← centerVec_vecMul_of_mem_doublyStochastic hQ v]
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [sampleVariance_eq_dotProduct_centerVec_div, sampleVariance_eq_dotProduct_centerVec_div,
      div_div_div_cancel_right₀ hn]

/-- For any doubly stochastic matrix `Q` and vector `v : V → ℝ`, Moran's $\mathcal{I}(v; Q Q^\top)$
equals the squared standard-deviation ratio `(sampleStdDev (v ᵥ* Q) / sampleStdDev v) ^ 2`. -/
theorem moranI_mul_transpose_eq_sq_sampleStdDev_div {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) (v : V → ℝ) :
    moranI (Q * Qᵀ) v =
      (ProbabilityTheory.sampleStdDev (v ᵥ* Q) / ProbabilityTheory.sampleStdDev v) ^ 2 := by
  rw [div_pow, ProbabilityTheory.sampleStdDev_sq, ProbabilityTheory.sampleStdDev_sq,
    moranI_mul_transpose_eq_sampleVariance_div hQ v]

/-- When `sampleStdDev v = 0`, `moranI (Q * Qᵀ) v` evaluates to `0` under totalized division
(whereas under `0 < sampleStdDev v`, the denominator of `sampleStdDev (v ᵥ* Q) / sampleStdDev v`
is strictly positive). -/
theorem moranI_mul_transpose_of_sampleStdDev_eq_zero {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) {v : V → ℝ} (hv : ProbabilityTheory.sampleStdDev v = 0) :
    moranI (Q * Qᵀ) v = 0 := by
  rw [moranI_mul_transpose_eq_sq_sampleStdDev_div hQ v, hv, div_zero, zero_pow two_ne_zero]

/-- For any doubly stochastic matrix `Q`, Moran's $\mathcal{I}(v; Q Q^\top)$ is nonnegative. -/
theorem moranI_mul_transpose_nonneg {Q : Matrix V V ℝ} (hQ : Q ∈ doublyStochastic ℝ V)
    (v : V → ℝ) : 0 ≤ moranI (Q * Qᵀ) v := by
  rw [moranI_mul_transpose_eq_sq_sampleStdDev_div hQ v]
  exact sq_nonneg _

/-- For any doubly stochastic matrix `Q`, Moran's $\mathcal{I}(v; Q Q^\top) \le 1$. -/
theorem moranI_mul_transpose_le_one {Q : Matrix V V ℝ} (hQ : Q ∈ doublyStochastic ℝ V)
    (v : V → ℝ) : moranI (Q * Qᵀ) v ≤ 1 := by
  rw [moranI_mul_transpose_eq_sampleVariance_div hQ v]
  rcases eq_or_lt_of_le (ProbabilityTheory.sampleVariance_nonneg v) with hv0 | hv_pos
  · rw [← hv0, div_zero]; exact zero_le_one
  · exact (div_le_one hv_pos).mpr (sampleVariance_vecMul_le_of_mem_doublyStochastic hQ v)

/-- For any doubly stochastic matrix `Q`, the achievable range `moranRange (Q * Qᵀ)` lies in
`[0, 1]`. -/
theorem moranRange_mul_transpose_subset_Icc {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) : moranRange (Q * Qᵀ) ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro r ⟨x, -, -, rfl⟩
  exact ⟨moranI_mul_transpose_nonneg hQ x, moranI_mul_transpose_le_one hQ x⟩

/-- For any doubly stochastic matrix `Q` and `v : V → ℝ`, Moran's $\mathcal{I}(v; Q)$ equals
`(centerVec (v ᵥ* Q) ⬝ᵥ centerVec v) / (centerVec v ⬝ᵥ centerVec v)`. -/
theorem moranI_eq_centerVec_vecMul_dotProduct_div {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) (v : V → ℝ) :
    moranI Q v =
      (ProbabilityTheory.centerVec (v ᵥ* Q) ⬝ᵥ ProbabilityTheory.centerVec v) /
        (ProbabilityTheory.centerVec v ⬝ᵥ ProbabilityTheory.centerVec v) := by
  have hQ_row : Q ∈ rowStochastic ℝ V :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hQ).1
  rw [moranI_of_mem_rowStochastic hQ_row, dotProduct_mulVec,
    ← centerVec_vecMul_of_mem_doublyStochastic hQ v]

/-- If one step `v ᵥ* Q` of a doubly stochastic matrix `Q` has zero standard deviation, then
`moranI Q v = 0`. -/
theorem moranI_eq_zero_of_sampleStdDev_vecMul_eq_zero {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) {v : V → ℝ}
    (hvQ : ProbabilityTheory.sampleStdDev (v ᵥ* Q) = 0) :
    moranI Q v = 0 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [moranI_def]
  · have hconst := (ProbabilityTheory.sampleStdDev_eq_zero_iff (v ᵥ* Q)).mp hvQ
    obtain ⟨i₀⟩ := ‹Nonempty V›
    have heq_const : v ᵥ* Q = fun _ ↦ (v ᵥ* Q) i₀ := funext fun i ↦ hconst i i₀
    rw [moranI_eq_centerVec_vecMul_dotProduct_div hQ v, heq_const,
      ProbabilityTheory.centerVec_const, zero_dotProduct, zero_div]

/-- One-step autocorrelation and standard-deviation decomposition of Moran's $\mathcal{I}$: for any
doubly stochastic matrix `Q` and `v : V → ℝ`,
`moranI Q v = empiricalCorrelation v (v ᵥ* Q) * (sampleStdDev (v ᵥ* Q) / sampleStdDev v)`. -/
theorem moranI_eq_empiricalCorrelation_mul_sampleStdDev_div {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) (v : V → ℝ) :
    moranI Q v =
      ProbabilityTheory.empiricalCorrelation v (v ᵥ* Q) *
        (ProbabilityTheory.sampleStdDev (v ᵥ* Q) / ProbabilityTheory.sampleStdDev v) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [moranI_def]
  · set σ₀ : ℝ := ProbabilityTheory.sampleStdDev v
    set σ₁ : ℝ := ProbabilityTheory.sampleStdDev (v ᵥ* Q)
    rcases eq_or_lt_of_le (ProbabilityTheory.sampleStdDev_nonneg (v ᵥ* Q)) with hσ₁0 | hσ₁_pos
    · have h0 : σ₁ = 0 := hσ₁0.symm
      rw [moranI_eq_zero_of_sampleStdDev_vecMul_eq_zero hQ h0, h0, zero_div, mul_zero]
    · have hσ₀_pos : 0 < σ₀ :=
        hσ₁_pos.trans_le (sampleStdDev_vecMul_le_of_mem_doublyStochastic hQ v)
      have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hcov : ProbabilityTheory.sampleCovariance v (v ᵥ* Q) =
          (ProbabilityTheory.centerVec (v ᵥ* Q) ⬝ᵥ ProbabilityTheory.centerVec v) /
            (Fintype.card V : ℝ) := by
        rw [ProbabilityTheory.sampleCovariance_eq_sum_centerVec, dotProduct_comm]
        rfl
      have hσ₁_ne : σ₁ ≠ 0 := hσ₁_pos.ne'
      have hdiv :
          ProbabilityTheory.sampleCovariance v (v ᵥ* Q) / (σ₀ * σ₁) * (σ₁ / σ₀) =
            ProbabilityTheory.sampleCovariance v (v ᵥ* Q) / σ₀ ^ 2 := by
        field_simp [hσ₀_pos.ne', hσ₁_ne]
      rw [ProbabilityTheory.empiricalCorrelation_def, hdiv, ProbabilityTheory.sampleStdDev_sq,
        hcov, sampleVariance_eq_dotProduct_centerVec_div v, div_div_div_cancel_right₀ hn,
        moranI_eq_centerVec_vecMul_dotProduct_div hQ v]

/-- For every (not necessarily symmetric) doubly stochastic matrix `Q` and vector `v : V → ℝ`,
`|moranI Q v| ≤ 1`. -/
theorem abs_moranI_le_one_of_mem_doublyStochastic {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) (v : V → ℝ) :
    |moranI Q v| ≤ 1 := by
  rw [moranI_eq_empiricalCorrelation_mul_sampleStdDev_div hQ v, abs_mul]
  have hcorr : |ProbabilityTheory.empiricalCorrelation v (v ᵥ* Q)| ≤ 1 :=
    ProbabilityTheory.abs_empiricalCorrelation_le_one v (v ᵥ* Q)
  have hratio_nn : 0 ≤ ProbabilityTheory.sampleStdDev (v ᵥ* Q) / ProbabilityTheory.sampleStdDev v :=
    div_nonneg (ProbabilityTheory.sampleStdDev_nonneg _) (ProbabilityTheory.sampleStdDev_nonneg _)
  have hratio_le :
      |ProbabilityTheory.sampleStdDev (v ᵥ* Q) / ProbabilityTheory.sampleStdDev v| ≤ 1 := by
    rw [abs_of_nonneg hratio_nn]
    rcases eq_or_lt_of_le (ProbabilityTheory.sampleStdDev_nonneg v) with hv0 | hv_pos
    · rw [← hv0, div_zero]; exact zero_le_one
    · exact (div_le_one hv_pos).mpr (sampleStdDev_vecMul_le_of_mem_doublyStochastic hQ v)
  exact (mul_le_mul hcorr hratio_le (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- For every doubly stochastic matrix `Q` and vector `v : V → ℝ`, `-1 ≤ moranI Q v ≤ 1`. -/
theorem moranI_mem_Icc_of_mem_doublyStochastic {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) (v : V → ℝ) :
    -1 ≤ moranI Q v ∧ moranI Q v ≤ 1 :=
  abs_le.mp (abs_moranI_le_one_of_mem_doublyStochastic hQ v)

/-- For every doubly stochastic matrix `Q`, `moranRange Q ⊆ [-1, 1]`. -/
theorem moranRange_subset_Icc_of_mem_doublyStochastic {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) :
    moranRange Q ⊆ Set.Icc (-1 : ℝ) 1 := by
  rintro r ⟨x, -, -, rfl⟩
  exact moranI_mem_Icc_of_mem_doublyStochastic hQ x

/-- Every doubly stochastic matrix `Q` fixes the all-ones vector on the right: `Q *ᵥ 1 = 1`. -/
theorem mulVec_one_of_mem_doublyStochastic {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) : Q *ᵥ (1 : V → ℝ) = 1 := by
  ext i; simp [mulVec, dotProduct, sum_row_of_mem_doublyStochastic hQ i]

private lemma eigenvalues₀_eq_of_orthonormalBasis_antitone_rw {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Antitone lam)
    (hBeig : ∀ k, A *ᵥ ⇑(B k) = lam k • ⇑(B k)) : hA.eigenvalues₀ = lam := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let B' := B.reindex e; let T : Module.End ℝ (EuclideanSpace ℝ V) := Matrix.toEuclideanLin A
  have hT_std : LinearMap.toMatrix (EuclideanSpace.basisFun V ℝ).toBasis
      (EuclideanSpace.basisFun V ℝ).toBasis T = A := by
    ext i j; simp [LinearMap.toMatrix_apply, T, Matrix.toLpLin_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply]
  have hT_B' : LinearMap.toMatrix B'.toBasis B'.toBasis T = Matrix.diagonal (lam ∘ e.symm) := by
    ext i j; rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, B'.repr_apply_apply]
    have hTj : T (B' j) = lam (e.symm j) • B' j := PiLp.ext fun x ↦ by
      simpa [B', T, Matrix.toLpLin_apply] using congr_fun (hBeig (e.symm j)) x
    rw [hTj, inner_smul_right, orthonormal_iff_ite.mp B'.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]
  have hchar : A.charpoly = ∏ k : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (lam k)) := by
    have h1 : A.charpoly = T.charpoly := by rw [← hT_std, LinearMap.charpoly_toMatrix]
    have h2 : (Matrix.diagonal (lam ∘ e.symm)).charpoly = T.charpoly := by
      rw [← hT_B', LinearMap.charpoly_toMatrix]
    rw [h1, ← h2, Matrix.charpoly_diagonal]; exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl
  have hroots : A.charpoly.roots = Multiset.map lam Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod] <;> simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort : (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) = List.ofFn lam := by
    rw [hroots]; simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    exact List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hlam.sortedGE_ofFn)
  exact List.ofFn_inj.mp (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)

private lemma exists_symm_doublyStochastic_piBasis_and_descending [Nonempty V]
    {Q : Matrix V V ℝ} (hQ : Q ∈ doublyStochastic ℝ V) (hH : Q.IsHermitian) :
    ∃ (μ : Fin (Fintype.card V - 1) → ℝ) (Φ : Fin (Fintype.card V - 1) → V → ℝ)
      (Ψ : Fin (Fintype.card V) → V → ℝ),
      IsPiOrthonormalGenBasis Q μ Φ ∧
        hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 ∧
        (∀ i : Fin (Fintype.card V - 1), μ i = hH.eigenvalues₀ ⟨i.val + 1, by omega⟩) ∧
        Orthonormal ℝ (WithLp.toLp 2 ∘ Ψ) ∧
        (∀ k, Q *ᵥ Ψ k = hH.eigenvalues₀ k • Ψ k) ∧
        Ψ ⟨0, Fintype.card_pos⟩ = (Real.sqrt (Fintype.card V : ℝ))⁻¹ • (1 : V → ℝ) ∧
        ∀ k : Fin (Fintype.card V), 0 < k.val →
          Ψ k ∈ meanZeroSubspace V ∧ Ψ k ≠ 0 ∧ moranI Q (Ψ k) = hH.eigenvalues₀ k := by
  have hSymm : Q.IsSymm := hH.isSymm
  obtain ⟨μ, Φ, hB, hΦ_mem⟩ := exists_isPiOrthonormalGenBasis_of_isSymm hSymm
  have hn_pos : 0 < Fintype.card V := Fintype.card_pos
  have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn_pos
  have hQ1 : Q *ᵥ (1 : V → ℝ) = (1 : ℝ) • (1 : V → ℝ) := by
    rw [one_smul]; exact mulVec_one_of_mem_doublyStochastic hQ
  have hΦ_eig : ∀ i, Q *ᵥ Φ i = μ i • Φ i := fun i ↦
    (mulVec_eq_smul_iff_isCenteredGenEigenpair hSymm hQ1 (hΦ_mem i)).mpr (hB.eigenpair i)
  have hΦ_dot : ∀ i j, Φ i ⬝ᵥ Φ j = if i = j then 1 else 0 := fun i j ↦ by
    simpa [centeringProj_mulVec_eq_self_of_sum_eq_zero V
      (mem_meanZeroSubspace_iff.mp (hΦ_mem j))] using hB.dotProduct_centeringProj i j
  have hμ_le_one : ∀ i, μ i ≤ 1 := fun i ↦ by
    have hq := dotProduct_mulVec_le_of_symm_doublyStochastic hQ hSymm (Φ i)
    simpa [hΦ_eig i, dotProduct_smul, hΦ_dot i i] using hq
  let c : ℝ := (Real.sqrt (Fintype.card V : ℝ))⁻¹
  let Bvec : Fin (Fintype.card V) → EuclideanSpace ℝ V := fun k ↦
    if hk : 0 < k.val then WithLp.toLp 2 (Φ ⟨k.val - 1, by omega⟩)
    else WithLp.toLp 2 (c • (1 : V → ℝ))
  let lam : Fin (Fintype.card V) → ℝ := fun k ↦
    if hk : 0 < k.val then μ ⟨k.val - 1, by omega⟩ else 1
  have hB_orth : Orthonormal ℝ Bvec := by
    rw [orthonormal_iff_ite]; intro i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    by_cases hi : 0 < i.val <;> by_cases hj : 0 < j.val
    · simp only [Bvec, hi, hj, ↓reduceDIte, WithLp.ofLp_toLp, hΦ_dot, Fin.ext_iff]
      congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
    · simp only [Bvec, hi, hj, ↓reduceDIte, WithLp.ofLp_toLp, dotProduct_smul, smul_eq_mul,
        show i ≠ j from fun h ↦ hj (h ▸ hi), ↓reduceIte,
        mem_meanZeroSubspace_iff_dotProduct_one.mp (hΦ_mem ⟨i.val - 1, by omega⟩), mul_zero]
    · rw [dotProduct_comm]
      simp only [Bvec, hi, hj, ↓reduceDIte, WithLp.ofLp_toLp, dotProduct_smul, smul_eq_mul,
        show i ≠ j from fun h ↦ hi (h.symm ▸ hj), ↓reduceIte,
        mem_meanZeroSubspace_iff_dotProduct_one.mp (hΦ_mem ⟨j.val - 1, by omega⟩), mul_zero]
    · simp only [Bvec, hj, ↓reduceDIte, WithLp.ofLp_toLp, show i = j from Fin.ext (by omega),
        ↓reduceIte, smul_dotProduct, dotProduct_smul, smul_eq_mul, c]
      rw [show (1 : V → ℝ) ⬝ᵥ (1 : V → ℝ) = (Fintype.card V : ℝ) by simp [dotProduct]]
      field_simp [hnR.ne']; rw [Real.sq_sqrt hnR.le]
  let B := OrthonormalBasis.mk hB_orth
    (hB_orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hBk : ∀ k, B k = Bvec k := fun k ↦ by dsimp [B]; rw [OrthonormalBasis.coe_mk]
  have hBeig : ∀ k, Q *ᵥ ⇑(B k) = lam k • ⇑(B k) := fun k ↦ by
    rw [hBk k]; by_cases hk : 0 < k.val
    · simp only [Bvec, lam, hk, ↓reduceDIte, WithLp.ofLp_toLp]; exact hΦ_eig ⟨k.val - 1, by omega⟩
    · simp only [Bvec, lam, hk, ↓reduceDIte, WithLp.ofLp_toLp, Matrix.mulVec_smul,
        mulVec_one_of_mem_doublyStochastic hQ, one_smul]
  have hlam_anti : Antitone lam := fun i j hij ↦ by
    by_cases hi : 0 < i.val
    · have hj : 0 < j.val := lt_of_lt_of_le hi hij
      simp only [lam, hi, hj, ↓reduceDIte]
      exact hB.antitone (show (⟨i.val - 1, by omega⟩ : Fin _) ≤ ⟨j.val - 1, by omega⟩ from
        Nat.sub_le_sub_right hij 1)
    · by_cases hj : 0 < j.val
      · simp only [lam, hi, hj, ↓reduceDIte]; exact hμ_le_one ⟨j.val - 1, by omega⟩
      · simp only [lam, hi, hj, ↓reduceDIte]; exact le_rfl
  have heig0 := eigenvalues₀_eq_of_orthonormalBasis_antitone_rw hH B lam hlam_anti hBeig
  let Ψ : Fin (Fintype.card V) → V → ℝ := fun k ↦ WithLp.ofLp (Bvec k)
  refine ⟨μ, Φ, Ψ, hB, ?_, fun i ↦ ?_, hB_orth, fun k ↦ ?_, ?_, fun k hk ↦ ?_⟩
  · rw [heig0]; simp [lam]
  · rw [heig0]; simp only [lam, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
  · simpa [Ψ, heig0, hBk k] using hBeig k
  · simp [Ψ, Bvec, c]
  · have hΨk : Ψ k = Φ ⟨k.val - 1, by omega⟩ := by
      simp only [Ψ, Bvec, hk, ↓reduceDIte, WithLp.ofLp_toLp]
    have hmem : Ψ k ∈ meanZeroSubspace V := hΨk ▸ hΦ_mem _
    have hunit : Ψ k ⬝ᵥ Ψ k = 1 := by
      simpa [hΨk] using hΦ_dot ⟨k.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩
    have hne : Ψ k ≠ 0 := fun h0 ↦ by simp [h0] at hunit
    have hQk : Q *ᵥ Ψ k = hH.eigenvalues₀ k • Ψ k := by simpa [Ψ, heig0, hBk k] using hBeig k
    refine ⟨hmem, hne, ?_⟩
    rw [moranI_of_mem_meanZeroSubspace Q hmem, moranTotalWeight_of_mem_doublyStochastic hQ,
      hQk, dotProduct_smul, smul_eq_mul, hunit, mul_one, mul_one, mul_div_cancel_left₀ _ hnR.ne']

/-- For every Hermitian (symmetric) doubly stochastic matrix `Q` on a nonempty finite type `V`, its
largest sorted eigenvalue equals `1`. -/
theorem eigenvalues₀_zero_of_symm_mem_doublyStochastic [Nonempty V] {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) (hH : Q.IsHermitian) :
    hH.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 := by
  obtain ⟨_, _, _, -, h0, -⟩ := exists_symm_doublyStochastic_piBasis_and_descending hQ hH
  exact h0

/-- Every Hermitian doubly stochastic matrix `Q` on a nonempty finite type `V` admits a descending
orthonormal eigenbasis `Ψ` with `Ψ 0 = (√|V|)⁻¹ • 1` whose non-constant modes `Ψ k` (`0 < k.val`)
lie in `meanZeroSubspace V` and satisfy `moranI Q (Ψ k) = hH.eigenvalues₀ k`. -/
theorem exists_orthonormal_eigenbasis_of_symm_mem_doublyStochastic [Nonempty V] {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) (hH : Q.IsHermitian) :
    ∃ Ψ : Fin (Fintype.card V) → V → ℝ, Orthonormal ℝ (WithLp.toLp 2 ∘ Ψ) ∧
      (∀ k, Q *ᵥ Ψ k = hH.eigenvalues₀ k • Ψ k) ∧
      Ψ ⟨0, Fintype.card_pos⟩ = (Real.sqrt (Fintype.card V : ℝ))⁻¹ • (1 : V → ℝ) ∧
      ∀ k : Fin (Fintype.card V), 0 < k.val →
        Ψ k ∈ meanZeroSubspace V ∧ Ψ k ≠ 0 ∧ moranI Q (Ψ k) = hH.eigenvalues₀ k := by
  obtain ⟨_, _, Ψ, -, -, -, horth, heig, h0, hpos⟩ :=
    exists_symm_doublyStochastic_piBasis_and_descending hQ hH
  exact ⟨Ψ, horth, heig, h0, hpos⟩

/-- On `[Nontrivial V]`, the achievable Moran range of any Hermitian doubly stochastic matrix `Q`
equals the closed interval `[λ_{|V| - 1}(Q), λ_1(Q)]` between its smallest and second-largest
ordinary eigenvalues. -/
theorem moranRange_eq_Icc_of_symm_mem_doublyStochastic [Nontrivial V] {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) (hH : Q.IsHermitian) :
    moranRange Q =
      Set.Icc (hH.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
        (hH.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩) := by
  have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨μ, Φ, _, hB, -, hμ_eq, -⟩ :=
    exists_symm_doublyStochastic_piBasis_and_descending hQ hH
  have hmin : μ ⟨Fintype.card V - 2, by omega⟩ =
      hH.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    rw [hμ_eq]; congr 1; ext; dsimp; omega
  have hmax : μ ⟨0, by omega⟩ = hH.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ := by rw [hμ_eq]
  rw [hB.moranRange_eq_Icc hcard, moranTotalWeight_of_mem_doublyStochastic hQ, div_self hnR.ne',
    one_mul, one_mul, hmin, hmax]

/-- Minimum of `moranRange Q` for any Hermitian doubly stochastic matrix `Q` on `[Nontrivial V]`. -/
theorem isLeast_moranRange_of_symm_mem_doublyStochastic [Nontrivial V] {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) (hH : Q.IsHermitian) :
    IsLeast (moranRange Q)
      (hH.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) := by
  rw [moranRange_eq_Icc_of_symm_mem_doublyStochastic hQ hH]
  exact isLeast_Icc (hH.eigenvalues₀_antitone
    (show (⟨1, Fintype.one_lt_card⟩ : Fin _) ≤
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ from
      Nat.le_sub_one_of_lt Fintype.one_lt_card))

/-- Maximum of `moranRange Q` for any Hermitian doubly stochastic matrix `Q` on `[Nontrivial V]`. -/
theorem isGreatest_moranRange_of_symm_mem_doublyStochastic [Nontrivial V] {Q : Matrix V V ℝ}
    (hQ : Q ∈ doublyStochastic ℝ V) (hH : Q.IsHermitian) :
    IsGreatest (moranRange Q) (hH.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩) := by
  rw [moranRange_eq_Icc_of_symm_mem_doublyStochastic hQ hH]
  exact isGreatest_Icc (hH.eigenvalues₀_antitone
    (show (⟨1, Fintype.one_lt_card⟩ : Fin _) ≤
      ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ from
      Nat.le_sub_one_of_lt Fintype.one_lt_card))

/-- True forward implication of the bistochastic Gram characterization: if `W = Q * Qᵀ` for some
`Q ∈ doublyStochastic ℝ V`, then `W` is doubly stochastic, positive semidefinite, and symmetric. -/
theorem exists_mem_doublyStochastic_mul_transpose_imp {W : Matrix V V ℝ}
    (h : ∃ Q ∈ doublyStochastic ℝ V, W = Q * Qᵀ) :
    W ∈ doublyStochastic ℝ V ∧ W.PosSemidef ∧ W.IsSymm := by
  rcases h with ⟨Q, hQ, rfl⟩
  exact ⟨mul_transpose_mem_doublyStochastic hQ, posSemidef_mul_transpose Q, isSymm_mul_transpose Q⟩

end RandomWalkMoranI

section GramErratumCounterexample

/-- Concrete $3 \times 3$ symmetric positive-definite doubly stochastic matrix witnessing the
failure of the converse of `exists_mem_doublyStochastic_mul_transpose_imp`:
entries `(3/4, 0, 1/4)`, `(0, 3/4, 1/4)`, `(1/4, 1/4, 1/2)`. -/
noncomputable def bistochasticPsdCounterexample : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then 3 / 4
    else if i = 1 ∧ j = 1 then 3 / 4
    else if i = 2 ∧ j = 2 then 1 / 2
    else if i = 2 ∨ j = 2 then 1 / 4
    else 0

/-- Definitional expansion of `Matrix.bistochasticPsdCounterexample`. -/
theorem bistochasticPsdCounterexample_def :
    bistochasticPsdCounterexample = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 3 / 4
      else if i = 1 ∧ j = 1 then 3 / 4
      else if i = 2 ∧ j = 2 then 1 / 2
      else if i = 2 ∨ j = 2 then 1 / 4
      else 0 := rfl

@[simp, grind =]
theorem bistochasticPsdCounterexample_apply (i j : Fin 3) :
    bistochasticPsdCounterexample i j =
      if i = 0 ∧ j = 0 then 3 / 4
      else if i = 1 ∧ j = 1 then 3 / 4
      else if i = 2 ∧ j = 2 then 1 / 2
      else if i = 2 ∨ j = 2 then 1 / 4
      else 0 := rfl

/-- `Matrix.bistochasticPsdCounterexample` is doubly stochastic. -/
theorem bistochasticPsdCounterexample_mem_doublyStochastic :
    bistochasticPsdCounterexample ∈ doublyStochastic ℝ (Fin 3) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num
  · rw [Fin.sum_univ_three]; fin_cases i <;> norm_num
  · rw [Fin.sum_univ_three]; fin_cases j <;> norm_num

/-- `Matrix.bistochasticPsdCounterexample` is symmetric. -/
theorem isSymm_bistochasticPsdCounterexample : bistochasticPsdCounterexample.IsSymm :=
  IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num

/-- `Matrix.bistochasticPsdCounterexample` is positive semidefinite. -/
theorem posSemidef_bistochasticPsdCounterexample : bistochasticPsdCounterexample.PosSemidef := by
  refine ⟨isHermitian_iff_isSymm.mpr isSymm_bistochasticPsdCounterexample, fun x ↦ ?_⟩
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦
      star xi * bistochasticPsdCounterexample i j * xj) =
        ∑ i : Fin 3, ∑ j : Fin 3, x i * bistochasticPsdCounterexample i j * x j := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hsum]
  simp only [Fin.sum_univ_three]
  norm_num [bistochasticPsdCounterexample_apply]
  nlinarith [sq_nonneg (x 0 + x 2), sq_nonneg (x 1 + x 2), sq_nonneg (x 0), sq_nonneg (x 1)]

/-- `Matrix.bistochasticPsdCounterexample` admits no decomposition `Q * Qᵀ` with
`Q ∈ doublyStochastic ℝ (Fin 3)`. -/
theorem not_exists_mem_doublyStochastic_mul_transpose_eq_counterexample :
    ¬ ∃ Q ∈ doublyStochastic ℝ (Fin 3), bistochasticPsdCounterexample = Q * Qᵀ := by
  rintro ⟨Q, hQ, hM⟩
  have hnn (i k : Fin 3) : 0 ≤ Q i k := nonneg_of_mem_doublyStochastic hQ
  have hrow (i : Fin 3) : Q i 0 + Q i 1 + Q i 2 = 1 := by
    simpa only [Fin.sum_univ_three] using sum_row_of_mem_doublyStochastic hQ i
  have hcol (k : Fin 3) : Q 0 k + Q 1 k + Q 2 k = 1 := by
    simpa only [Fin.sum_univ_three] using sum_col_of_mem_doublyStochastic hQ k
  have hentry (i j : Fin 3) :
      Q i 0 * Q j 0 + Q i 1 * Q j 1 + Q i 2 * Q j 2 = bistochasticPsdCounterexample i j := by
    have heq := congr_fun (congr_fun hM i) j
    rw [Matrix.mul_apply, Fin.sum_univ_three] at heq
    simpa only [transpose_apply] using heq.symm
  have h01 : Q 0 0 * Q 1 0 + Q 0 1 * Q 1 1 + Q 0 2 * Q 1 2 = 0 := by
    simpa [bistochasticPsdCounterexample_apply] using hentry 0 1
  have h02 : Q 0 0 * Q 2 0 + Q 0 1 * Q 2 1 + Q 0 2 * Q 2 2 = 1 / 4 := by
    simpa [bistochasticPsdCounterexample_apply] using hentry 0 2
  have h12 : Q 1 0 * Q 2 0 + Q 1 1 * Q 2 1 + Q 1 2 * Q 2 2 = 1 / 4 := by
    simpa [bistochasticPsdCounterexample_apply] using hentry 1 2
  have hm0 := mul_nonneg (hnn 0 0) (hnn 1 0)
  have hm1 := mul_nonneg (hnn 0 1) (hnn 1 1)
  have hm2 := mul_nonneg (hnn 0 2) (hnn 1 2)
  have hp0 : Q 0 0 = 0 ∨ Q 1 0 = 0 := mul_eq_zero.mp (by linarith)
  have hp1 : Q 0 1 = 0 ∨ Q 1 1 = 0 := mul_eq_zero.mp (by linarith)
  have hp2 : Q 0 2 = 0 ∨ Q 1 2 = 0 := mul_eq_zero.mp (by linarith)
  rcases hp0 with h00 | h10 <;> rcases hp1 with h01' | h11 <;> rcases hp2 with h02' | h12' <;>
    nlinarith [hrow 0, hrow 1, hcol 0, hcol 1, hcol 2, hnn 2 0, hnn 2 1, hnn 2 2, h02, h12]

/-- Refutation of the converse in the bistochastic Gram characterization on `Fin 3`: it is not true
that every symmetric positive-semidefinite doubly stochastic matrix admits a factorization
`W = Q * Qᵀ` with `Q ∈ doublyStochastic ℝ (Fin 3)`. -/
theorem not_iff_doublyStochastic_posSemidef_isSymm_fin_three :
    ¬ ∀ W : Matrix (Fin 3) (Fin 3) ℝ,
      ((∃ Q ∈ doublyStochastic ℝ (Fin 3), W = Q * Qᵀ) ↔
        W ∈ doublyStochastic ℝ (Fin 3) ∧ W.PosSemidef ∧ W.IsSymm) := by
  intro hall
  exact not_exists_mem_doublyStochastic_mul_transpose_eq_counterexample
    ((hall bistochasticPsdCounterexample).mpr
      ⟨bistochasticPsdCounterexample_mem_doublyStochastic,
        posSemidef_bistochasticPsdCounterexample, isSymm_bistochasticPsdCounterexample⟩)

end GramErratumCounterexample

/-! ### 3. Graph Metropolis Matrix, Billera–Diaconis Optimality, and Universal $[-1, 1]$ Range -/

section GraphMetropolisMoranI

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For every finite simple graph `G`, `G.metropolisMatrix` is both doubly stochastic and
symmetric. -/
theorem metropolisMatrix_mem_doublyStochastic_and_isSymm :
    G.metropolisMatrix ∈ doublyStochastic ℝ V ∧ G.metropolisMatrix.IsSymm :=
  ⟨G.metropolisMatrix_mem_doublyStochastic, G.isSymm_metropolisMatrix⟩

/-- On any nonempty vertex set `V`, `G.metropolisMatrix` coincides with the Metropolis–Hastings
matrix `Matrix.metropolisHastings G.walkMatrix (fun _ ↦ (Fintype.card V : ℝ)⁻¹)` targeting the
uniform distribution `1 / |V|`. -/
theorem metropolisMatrix_eq_metropolisHastings_uniform [Nonempty V] :
    G.metropolisMatrix =
      Matrix.metropolisHastings G.walkMatrix (fun _ ↦ (Fintype.card V : ℝ)⁻¹) :=
  G.metropolisMatrix_eq_metropolisHastings_walkMatrix_const
    (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))

/-- **Billera–Diaconis symmetric bistochastic approximation**: `G.metropolisMatrix` achieves the
minimum off-diagonal $\ell^1$ distance `∑ i, ∑ j ≠ i, |Q i j - G.walkMatrix i j|` to `G.walkMatrix`
over all symmetric doubly stochastic matrices `Q`. -/
theorem isLeast_offDiag_l1_metropolisMatrix :
    IsLeast
      ((fun Q : Matrix V V ℝ ↦
          ∑ i : V, ∑ j ∈ Finset.univ.erase i, |Q i j - G.walkMatrix i j|) ''
        {Q : Matrix V V ℝ | Q ∈ doublyStochastic ℝ V ∧ Q.IsSymm})
      (∑ i : V, ∑ j ∈ Finset.univ.erase i, |G.metropolisMatrix i j - G.walkMatrix i j|) := by
  refine ⟨⟨G.metropolisMatrix, metropolisMatrix_mem_doublyStochastic_and_isSymm G, rfl⟩, ?_⟩
  rintro _ ⟨Q, ⟨-, hQ_symm⟩, rfl⟩
  exact G.sum_offDiag_abs_metropolisMatrix_sub_walkMatrix_le hQ_symm

/-- Two-step Metropolis variance-reduction identity:
`moranI (G.metropolisMatrix ^ 2) v = (sampleStdDev (v ᵥ* G.metropolisMatrix) / sampleStdDev v) ^ 2`.
-/
theorem moranI_sq_metropolisMatrix_eq_sq_sampleStdDev_div (v : V → ℝ) :
    moranI (G.metropolisMatrix ^ 2) v =
      (ProbabilityTheory.sampleStdDev (v ᵥ* G.metropolisMatrix) /
        ProbabilityTheory.sampleStdDev v) ^ 2 := by
  have hsq : G.metropolisMatrix ^ 2 = G.metropolisMatrix * G.metropolisMatrixᵀ := by
    rw [sq, G.isSymm_metropolisMatrix.eq]
  rw [hsq]
  exact moranI_mul_transpose_eq_sq_sampleStdDev_div G.metropolisMatrix_mem_doublyStochastic v

/-- For every finite simple graph `G` and `v : V → ℝ`,
`0 ≤ moranI (G.metropolisMatrix ^ 2) v ≤ 1`. -/
theorem moranI_sq_metropolisMatrix_mem_Icc (v : V → ℝ) :
    0 ≤ moranI (G.metropolisMatrix ^ 2) v ∧
      moranI (G.metropolisMatrix ^ 2) v ≤ 1 := by
  have hsq : G.metropolisMatrix ^ 2 = G.metropolisMatrix * G.metropolisMatrixᵀ := by
    rw [sq, G.isSymm_metropolisMatrix.eq]
  rw [hsq]
  exact ⟨moranI_mul_transpose_nonneg G.metropolisMatrix_mem_doublyStochastic v,
    moranI_mul_transpose_le_one G.metropolisMatrix_mem_doublyStochastic v⟩

/-- Centered inner-product formula for Moran's $\mathcal{I}$ with `G.metropolisMatrix` weights. -/
theorem moranI_metropolisMatrix_eq_centerVec_dotProduct_div (v : V → ℝ) :
    moranI G.metropolisMatrix v =
      (ProbabilityTheory.centerVec (v ᵥ* G.metropolisMatrix) ⬝ᵥ ProbabilityTheory.centerVec v) /
        (ProbabilityTheory.centerVec v ⬝ᵥ ProbabilityTheory.centerVec v) :=
  moranI_eq_centerVec_vecMul_dotProduct_div G.metropolisMatrix_mem_doublyStochastic v

/-- One-step autocorrelation and standard-deviation decomposition for `G.metropolisMatrix`:
`moranI G.metropolisMatrix v = empiricalCorrelation v (v ᵥ* M) * (sampleStdDev (v ᵥ* M) /
sampleStdDev v)`. -/
theorem moranI_metropolisMatrix_eq_empiricalCorrelation_mul_sampleStdDev_div (v : V → ℝ) :
    moranI G.metropolisMatrix v =
      ProbabilityTheory.empiricalCorrelation v (v ᵥ* G.metropolisMatrix) *
        (ProbabilityTheory.sampleStdDev (v ᵥ* G.metropolisMatrix) /
          ProbabilityTheory.sampleStdDev v) :=
  moranI_eq_empiricalCorrelation_mul_sampleStdDev_div
    G.metropolisMatrix_mem_doublyStochastic v

/-- For every finite simple graph `G`, `G.metropolisMatrix` has the all-ones vector `1` as a right
eigenvector with eigenvalue `1`: `G.metropolisMatrix *ᵥ 1 = 1`. -/
theorem metropolisMatrix_mulVec_one : G.metropolisMatrix *ᵥ (1 : V → ℝ) = 1 :=
  mulVec_one_of_mem_doublyStochastic G.metropolisMatrix_mem_doublyStochastic

/-- On `[Nonempty V]`, the largest sorted eigenvalue of `G.metropolisMatrix` equals `1`. -/
theorem eigenvalues₀_metropolisMatrix_zero [Nonempty V] :
    G.isHermitian_metropolisMatrix.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 :=
  eigenvalues₀_zero_of_symm_mem_doublyStochastic
    G.metropolisMatrix_mem_doublyStochastic G.isHermitian_metropolisMatrix

/-- On `[Nonempty V]`, `G.metropolisMatrix` admits a descending orthonormal eigenbasis `Ψ` with
`Ψ 0 = (√|V|)⁻¹ • 1` whose non-constant modes `Ψ k` (`0 < k.val`) lie in `meanZeroSubspace V` and
satisfy `moranI G.metropolisMatrix (Ψ k) = G.isHermitian_metropolisMatrix.eigenvalues₀ k`. -/
theorem exists_orthonormal_metropolisMatrix_eigenbasis [Nonempty V] :
    ∃ Ψ : Fin (Fintype.card V) → V → ℝ, Orthonormal ℝ (WithLp.toLp 2 ∘ Ψ) ∧
      (∀ k, G.metropolisMatrix *ᵥ Ψ k = G.isHermitian_metropolisMatrix.eigenvalues₀ k • Ψ k) ∧
      Ψ ⟨0, Fintype.card_pos⟩ = (Real.sqrt (Fintype.card V : ℝ))⁻¹ • (1 : V → ℝ) ∧
      ∀ k : Fin (Fintype.card V), 0 < k.val →
        Ψ k ∈ meanZeroSubspace V ∧ Ψ k ≠ 0 ∧
          moranI G.metropolisMatrix (Ψ k) = G.isHermitian_metropolisMatrix.eigenvalues₀ k :=
  exists_orthonormal_eigenbasis_of_symm_mem_doublyStochastic
    G.metropolisMatrix_mem_doublyStochastic G.isHermitian_metropolisMatrix

/-- On `[Nontrivial V]`, the achievable Moran range of `G.metropolisMatrix` equals the closed
interval between its smallest and second-largest ordinary eigenvalues. -/
theorem moranRange_metropolisMatrix_eq_Icc [Nontrivial V] :
    moranRange G.metropolisMatrix =
      Set.Icc (G.isHermitian_metropolisMatrix.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
        (G.isHermitian_metropolisMatrix.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩) :=
  moranRange_eq_Icc_of_symm_mem_doublyStochastic
    G.metropolisMatrix_mem_doublyStochastic G.isHermitian_metropolisMatrix

/-- Minimum of `moranRange G.metropolisMatrix` on `[Nontrivial V]`. -/
theorem isLeast_moranRange_metropolisMatrix [Nontrivial V] :
    IsLeast (moranRange G.metropolisMatrix)
      (G.isHermitian_metropolisMatrix.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) :=
  isLeast_moranRange_of_symm_mem_doublyStochastic
    G.metropolisMatrix_mem_doublyStochastic G.isHermitian_metropolisMatrix

/-- Maximum of `moranRange G.metropolisMatrix` on `[Nontrivial V]`. -/
theorem isGreatest_moranRange_metropolisMatrix [Nontrivial V] :
    IsGreatest (moranRange G.metropolisMatrix)
      (G.isHermitian_metropolisMatrix.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩) :=
  isGreatest_moranRange_of_symm_mem_doublyStochastic
    G.metropolisMatrix_mem_doublyStochastic G.isHermitian_metropolisMatrix

/-- For every finite simple graph `G` and every function `v : V → ℝ`, Moran's $\mathcal{I}$ with
uniformizing Metropolis weights satisfies `-1 ≤ moranI G.metropolisMatrix v ≤ 1`. -/
theorem moranI_metropolisMatrix_mem_Icc (v : V → ℝ) :
    -1 ≤ moranI G.metropolisMatrix v ∧ moranI G.metropolisMatrix v ≤ 1 :=
  moranI_mem_Icc_of_mem_doublyStochastic G.metropolisMatrix_mem_doublyStochastic v

/-- For every finite simple graph `G` and `v : V → ℝ`, `|moranI G.metropolisMatrix v| ≤ 1`. -/
theorem abs_moranI_metropolisMatrix_le_one (v : V → ℝ) :
    |moranI G.metropolisMatrix v| ≤ 1 :=
  abs_moranI_le_one_of_mem_doublyStochastic G.metropolisMatrix_mem_doublyStochastic v

/-- For every finite simple graph `G`, `moranRange G.metropolisMatrix ⊆ [-1, 1]`. -/
theorem moranRange_metropolisMatrix_subset_Icc :
    moranRange G.metropolisMatrix ⊆ Set.Icc (-1 : ℝ) 1 :=
  moranRange_subset_Icc_of_mem_doublyStochastic G.metropolisMatrix_mem_doublyStochastic

variable {G} in
/-- On any `d`-regular graph with `0 < d`, Moran's $\mathcal{I}$ for `G.metropolisMatrix` agrees
with Moran's $\mathcal{I}$ for `G.walkMatrix`. -/
theorem moranI_metropolisMatrix_eq_walkMatrix_of_isRegularOfDegree {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) (v : V → ℝ) :
    moranI G.metropolisMatrix v = moranI G.walkMatrix v := by
  rw [hreg.metropolisMatrix_eq_walkMatrix hd]

variable {G} in
/-- On any `d`-regular graph with `0 < d`,
`moranRange G.metropolisMatrix = moranRange G.walkMatrix`. -/
theorem moranRange_metropolisMatrix_eq_walkMatrix_of_isRegularOfDegree {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    moranRange G.metropolisMatrix = moranRange G.walkMatrix := by
  rw [hreg.metropolisMatrix_eq_walkMatrix hd]

end GraphMetropolisMoranI

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `Fin 2`, `Fin 3`, and `pathGraph 3` -/

/-- Concrete degenerate-diffusion witness on `Fin 2`: the rank-one bistochastic matrix
`Q = Matrix.of fun _ _ ↦ 1 / 2` maps the non-constant vector `v = ![-1, 1]` (`0 < sampleStdDev v`)
to `0` (`sampleStdDev (v ᵥ* Q) = 0`), with `moranI Q v = 0` and `moranI (Q * Qᵀ) v = 0`. -/
theorem exists_doublyStochastic_sampleStdDev_pos_vecMul_eq_zero :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ),
      Q ∈ doublyStochastic ℝ (Fin 2) ∧
        0 < ProbabilityTheory.sampleStdDev v ∧
        ProbabilityTheory.sampleStdDev (v ᵥ* Q) = 0 ∧
        moranI Q v = 0 ∧
        moranI (Q * Qᵀ) v = 0 := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  let v : Fin 2 → ℝ := ![(-1 : ℝ), 1]
  have hQ : Q ∈ doublyStochastic ℝ (Fin 2) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun _ _ ↦ by norm_num [Q], fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
      · rw [Fin.sum_univ_two]; norm_num [Q]
  have hv_pos : 0 < ProbabilityTheory.sampleStdDev v :=
    (ProbabilityTheory.sampleStdDev_pos_iff v).mpr ⟨0, 1, by norm_num [v]⟩
  have hvQ : v ᵥ* Q = 0 := by
    ext j; simp [Q, v, vecMul, dotProduct, Fin.sum_univ_two]
  have hσ₁ : ProbabilityTheory.sampleStdDev (v ᵥ* Q) = 0 := by
    rw [hvQ, show (0 : Fin 2 → ℝ) = fun _ ↦ 0 from rfl, ProbabilityTheory.sampleStdDev_const]
  refine ⟨Q, v, hQ, hv_pos, hσ₁, moranI_eq_zero_of_sampleStdDev_vecMul_eq_zero hQ hσ₁, ?_⟩
  rw [moranI_mul_transpose_eq_sq_sampleStdDev_div hQ v, hσ₁, zero_div, zero_pow two_ne_zero]

/-- Concrete non-symmetric bistochastic witness on `Fin 3`: the cyclic shift matrix
`Q i j = if j = i + 1 then 1 else 0` is doubly stochastic and non-symmetric, preserves variance
(`moranI (Q * Qᵀ) ![1, 0, -1] = 1`), and has `moranI Q ![1, 0, -1] = -1 / 2`. -/
theorem exists_nonsymm_doublyStochastic_moranI_fin_three :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ),
      Q ∈ doublyStochastic ℝ (Fin 3) ∧
        ¬ Q.IsSymm ∧
        moranI Q v = -1 / 2 ∧
        moranI (Q * Qᵀ) v = 1 := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if j = i + 1 then 1 else 0
  let v : Fin 3 → ℝ := ![1, 0, -1]
  have hQ : Q ∈ doublyStochastic ℝ (Fin 3) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [Q, of_apply]; split_ifs <;> norm_num
    · rw [Fin.sum_univ_three]; fin_cases i <;> simp [Q]
    · rw [Fin.sum_univ_three]; fin_cases j <;> simp [Q]
  have hnsymm : ¬ Q.IsSymm := by
    intro hs
    have heq := hs.apply 0 1
    simp [Q] at heq
  have hv_mem : v ∈ meanZeroSubspace (Fin 3) := by
    rw [mem_meanZeroSubspace_iff, Fin.sum_univ_three]; norm_num [v]
  have hQ_row : Q ∈ rowStochastic ℝ (Fin 3) :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp hQ).1
  have hcv : ProbabilityTheory.centerVec v = v := centerVec_eq_self_of_mem_meanZeroSubspace hv_mem
  have hIv : moranI Q v = -1 / 2 := by
    rw [moranI_of_mem_rowStochastic hQ_row, hcv]
    simp only [Q, of_apply, dotProduct, mulVec, Fin.sum_univ_three, v]
    norm_num
  have hQQT : Q * Qᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Q]
  refine ⟨Q, v, hQ, hnsymm, hIv, ?_⟩
  rw [hQQT, moranI_of_mem_rowStochastic (Submonoid.one_mem _), hcv, one_mulVec]
  simp [dotProduct, Fin.sum_univ_three, v]

/-- Lower-bound attainment witness on `K₂ = (⊤ : SimpleGraph (Fin 2))`:
`moranI (⊤ : SimpleGraph (Fin 2)).metropolisMatrix ![1, -1] = -1`. -/
theorem moranI_metropolisMatrix_top_fin_two :
    moranI (⊤ : SimpleGraph (Fin 2)).metropolisMatrix ![1, -1] = -1 := by
  have hx : (![1, -1] : Fin 2 → ℝ) ∈ meanZeroSubspace (Fin 2) := by
    rw [mem_meanZeroSubspace_iff, Fin.sum_univ_two]; norm_num
  have hrow : (⊤ : SimpleGraph (Fin 2)).metropolisMatrix ∈ Matrix.rowStochastic ℝ (Fin 2) :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
      (⊤ : SimpleGraph (Fin 2)).metropolisMatrix_mem_doublyStochastic).1
  rw [moranI_of_mem_rowStochastic hrow,
    centerVec_eq_self_of_mem_meanZeroSubspace hx,
    metropolisMatrix_top_fin_two_eq_walkMatrix]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, walkMatrix_apply, adjMatrix_apply]
  norm_num

private lemma pathGraph_three_degrees :
    (pathGraph 3).degree 0 = 1 ∧ (pathGraph 3).degree 1 = 2 ∧ (pathGraph 3).degree 2 = 1 := by
  decide

/-- On the irregular path `pathGraph 3`, the linear gradient `![1, 0, -1]` has Moran's
$\mathcal{I} = 0$ under the simple random-walk matrix `(pathGraph 3).walkMatrix`. -/
theorem moranI_walkMatrix_pathGraph_three_gradient :
    moranI (pathGraph 3).walkMatrix ![1, 0, -1] = 0 := by
  obtain ⟨hd0, hd1, hd2⟩ := pathGraph_three_degrees
  have hpos : ∀ i : Fin 3, 0 < (pathGraph 3).degree i := by
    intro i; fin_cases i <;> simp [hd0, hd1, hd2]
  have hx : (![1, 0, -1] : Fin 3 → ℝ) ∈ meanZeroSubspace (Fin 3) := by
    rw [mem_meanZeroSubspace_iff, Fin.sum_univ_three]; norm_num
  rw [moranI_of_mem_rowStochastic ((pathGraph 3).walkMatrix_mem_rowStochastic hpos),
    centerVec_eq_self_of_mem_meanZeroSubspace hx]
  have h01 : (pathGraph 3).Adj 0 1 := by decide
  have h02 : ¬ (pathGraph 3).Adj 0 2 := by decide
  have h10 : (pathGraph 3).Adj 1 0 := by decide
  have h12 : (pathGraph 3).Adj 1 2 := by decide
  have h20 : ¬ (pathGraph 3).Adj 2 0 := by decide
  have h21 : (pathGraph 3).Adj 2 1 := by decide
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, walkMatrix_apply, adjMatrix_apply,
    (pathGraph 3).loopless.irrefl, h01, h02, h10, h12, h20, h21, ↓reduceIte, hd0, hd1, hd2]
  norm_num

/-- On the irregular path `pathGraph 3`, the linear gradient `![1, 0, -1]` has Moran's
$\mathcal{I} = 1 / 2$ under the lazy uniformizing Metropolis matrix
`(pathGraph 3).metropolisMatrix`. -/
theorem moranI_metropolisMatrix_pathGraph_three_gradient :
    moranI (pathGraph 3).metropolisMatrix ![1, 0, -1] = 1 / 2 := by
  obtain ⟨hd0, hd1, hd2⟩ := pathGraph_three_degrees
  have hrow : (pathGraph 3).metropolisMatrix ∈ Matrix.rowStochastic ℝ (Fin 3) :=
    (mem_doublyStochastic_iff_mem_rowStochastic_and_mem_colStochastic.mp
      (pathGraph 3).metropolisMatrix_mem_doublyStochastic).1
  have hx : (![1, 0, -1] : Fin 3 → ℝ) ∈ meanZeroSubspace (Fin 3) := by
    rw [mem_meanZeroSubspace_iff, Fin.sum_univ_three]; norm_num
  rw [moranI_of_mem_rowStochastic hrow,
    centerVec_eq_self_of_mem_meanZeroSubspace hx]
  have h01 : (pathGraph 3).Adj 0 1 := by decide
  have h02 : ¬ (pathGraph 3).Adj 0 2 := by decide
  have h10 : (pathGraph 3).Adj 1 0 := by decide
  have h12 : (pathGraph 3).Adj 1 2 := by decide
  have h20 : ¬ (pathGraph 3).Adj 2 0 := by decide
  have h21 : (pathGraph 3).Adj 2 1 := by decide
  have hm00 : (pathGraph 3).metropolisMatrix 0 0 = 1 / 2 := by
    rw [metropolisMatrix_apply_self]
    have her : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    rw [her, Finset.sum_pair (by decide)]
    simp only [adjMatrix_apply, h01, h02, ↓reduceIte, hd0, hd1, hd2]; norm_num
  have hm22 : (pathGraph 3).metropolisMatrix 2 2 = 1 / 2 := by
    rw [metropolisMatrix_apply_self]
    have her : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    rw [her, Finset.sum_pair (by decide)]
    simp only [adjMatrix_apply, h20, h21, ↓reduceIte, hd0, hd1, hd2]; norm_num
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hm00, hm22]
  rw [metropolisMatrix_apply_of_ne _ (by decide : (0 : Fin 3) ≠ 1),
    metropolisMatrix_apply_of_ne _ (by decide : (0 : Fin 3) ≠ 2),
    metropolisMatrix_apply_of_ne _ (by decide : (2 : Fin 3) ≠ 0),
    metropolisMatrix_apply_of_ne _ (by decide : (2 : Fin 3) ≠ 1)]
  simp only [adjMatrix_apply, h01, h02, h20, h21, ↓reduceIte, hd0, hd1, hd2]
  norm_num

/-- On the irregular path `pathGraph 3`, `moranI` for `metropolisMatrix` (`1 / 2`) strictly differs
from `moranI` for `walkMatrix` (`0`) on `![1, 0, -1]`. -/
theorem moranI_metropolisMatrix_pathGraph_three_ne_walkMatrix :
    moranI (pathGraph 3).metropolisMatrix ![1, 0, -1] ≠
      moranI (pathGraph 3).walkMatrix ![1, 0, -1] := by
  rw [moranI_metropolisMatrix_pathGraph_three_gradient, moranI_walkMatrix_pathGraph_three_gradient]
  norm_num

end Papers.arxiv_2112_10708
