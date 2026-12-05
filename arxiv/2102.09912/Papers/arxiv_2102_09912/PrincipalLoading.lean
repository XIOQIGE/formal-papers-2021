/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan O. Bauer, "Correlation Based Principal
   Loading Analysis", arXiv:2102.09912 (v1), https://arxiv.org/abs/2102.09912. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09912.Defs

import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import PaperLib.Probability.LinearQuadraticGaussian.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Principal Loading Analysis: Explained Variance, Block Eigenstructure, and Algorithm 3.1

Formalizes Section 3 (``) of Jan O. Bauer, *"Correlation Based Principal Loading
Analysis"* (`arXiv:2102.09912v1`):

1. **Explained variance criteria (Section 3.1, ``)**: `plaExplainedVar`
   (``), `pcaExplainedVar` (``), exact block-trace
   identity, exact equivalence under $\tau = 0$ zero off-block loadings, quantitative $\tau^2$
   approximation bound, quadratic-form population variance identities on `ProbabilityTheory.vecCov`
   and `TauCeti.covMatrix`, and Weyl eigenvalue stability in Frobenius norm.
2. **Block-diagonal eigenstructure and Algorithm 3.1 (``, ``)**:
   existence of an orthonormal eigenbasis whose eigenvectors are block-supported
   (``) for any block-diagonal symmetric matrix, permutation
   covariance, single- and multi-block covariance-based PLA `PlaCovAccepts` (Steps 1–2), and
   retained subvector/submatrix projection `plaRetainedVec` / `plaRetainedCov` (Step 3).

## Main declarations

* `Papers.arxiv_2102_09912.plaExplainedVar`, `Papers.arxiv_2102_09912.pcaExplainedVar`
* `Papers.arxiv_2102_09912.plaExplainedVar_eq_blockTrace_div_trace`,
  `Papers.arxiv_2102_09912.plaExplainedVar_eq_pcaExplainedVar_of_zero`,
  `Papers.arxiv_2102_09912.abs_plaExplainedVar_sub_pcaExplainedVar_le`
* `Papers.arxiv_2102_09912.variance_linearComb_eq_dotProduct_vecCov`,
  `Papers.arxiv_2102_09912.variance_eigenvector_eq_eigenvalue`,
  `Papers.arxiv_2102_09912.variance_discardBlock_eigenvector_eq`,
  `Papers.arxiv_2102_09912.variance_linearComb_covMatrix`
* `Papers.arxiv_2102_09912.abs_eigenvalues₀_perturbedCov_sub_le`,
  `Papers.arxiv_2102_09912.abs_eigenvalues₀_samplePerturbedCov_sub_le`
* `Papers.arxiv_2102_09912.exists_blockSupported_eigenDecomp`,
  `Papers.arxiv_2102_09912.eigenvector_block_support_of_unique_block`,
  `Papers.arxiv_2102_09912.isSortedEigenDecomp_reindex`
* `Papers.arxiv_2102_09912.IsOffBlockSmall`, `Papers.arxiv_2102_09912.PlaCovAccepts`,
  `Papers.arxiv_2102_09912.plaRetainedVec`, `Papers.arxiv_2102_09912.plaRetainedCov`,
  `Papers.arxiv_2102_09912.plaCovAccepts_of_isBlockDiagMatrix`,
  `Papers.arxiv_2102_09912.plaCovAccepts_multiBlock_of_isBlockDiagMatrix`

## Source correspondence

`CorrPLA.tex` (`arXiv:2102.09912v1`):
* Section 3.1 (``, ``, ``):
  `plaExplainedVar`, `pcaExplainedVar`, `plaExplainedVar_eq_blockTrace_div_trace`,
  `plaExplainedVar_eq_pcaExplainedVar_of_zero`, `abs_plaExplainedVar_sub_pcaExplainedVar_le`,
  `variance_linearComb_eq_dotProduct_vecCov`, `variance_discardBlock_eigenvector_eq`,
  `abs_eigenvalues₀_perturbedCov_sub_le`, `abs_eigenvalues₀_samplePerturbedCov_sub_le`.
* Section 3.2 (``, ``, ``):
  `exists_blockSupported_eigenDecomp`, `isSortedEigenDecomp_reindex`, `IsOffBlockSmall`,
  `PlaCovAccepts`, `plaRetainedVec`, `plaRetainedCov`, `plaCovAccepts_of_isBlockDiagMatrix`,
  `plaCovAccepts_multiBlock_of_isBlockDiagMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_09912

open Matrix MeasureTheory ProbabilityTheory

open scoped InnerProductSpace Matrix.Norms.Frobenius

/-! ### 1. Section 3.1: Explained Variance and Population Quadratic Form -/

section ExplainedVariance

/-- PCA/reduced explained variance share (``):
$(\sum_i \lambda_i)^{-1} \sum_{\delta \in \Delta} \lambda_\delta$. -/
noncomputable def pcaExplainedVar {ι : Type*} [Fintype ι]
    (lam : ι → ℝ) (Delta : Finset ι) : ℝ :=
  (∑ i, lam i)⁻¹ * ∑ δ ∈ Delta, lam δ

/-- Definitional expansion of `pcaExplainedVar`. -/
theorem pcaExplainedVar_def {ι : Type*} [Fintype ι] (lam : ι → ℝ) (Delta : Finset ι) :
    pcaExplainedVar lam Delta = (∑ i, lam i)⁻¹ * ∑ δ ∈ Delta, lam δ := by
  rfl

section DecidableEV

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- PLA explained variance share (``):
$(\sum_i \lambda_i)^{-1} (\sum_{\delta \in \Delta} \lambda_\delta \sum_{d \in D} V_{d,\delta}^2
  + \sum_{\delta^c \notin \Delta} \lambda_{\delta^c} \sum_{d \in D} V_{d,\delta^c}^2)$. -/
noncomputable def plaExplainedVar (lam : ι → ℝ) (V : Matrix ι ι ℝ)
    (D Delta : Finset ι) : ℝ :=
  (∑ i, lam i)⁻¹ *
    (∑ δ ∈ Delta, lam δ * ∑ d ∈ D, (V d δ) ^ 2 +
      ∑ δ ∈ Deltaᶜ, lam δ * ∑ d ∈ D, (V d δ) ^ 2)

/-- Definitional expansion of `plaExplainedVar`. -/
theorem plaExplainedVar_def (lam : ι → ℝ) (V : Matrix ι ι ℝ) (D Delta : Finset ι) :
    plaExplainedVar lam V D Delta =
      (∑ i, lam i)⁻¹ *
        (∑ δ ∈ Delta, lam δ * ∑ d ∈ D, (V d δ) ^ 2 +
          ∑ δ ∈ Deltaᶜ, lam δ * ∑ d ∈ D, (V d δ) ^ 2) := by
  rfl

/-- Algebraic simplification: summing over $\Delta$ and $\Delta^c$ collapses `plaExplainedVar` to
the trace share $\sum_{d \in D} S_{dd} / \mathrm{tr}(S)$ of the variables indexed by `D`. -/
theorem plaExplainedVar_eq_blockTrace_div_trace [Preorder ι] {S : Matrix ι ι ℝ} {lam : ι → ℝ}
    {V : Matrix ι ι ℝ} (heig : IsSortedEigenDecomp S lam V) (D Delta : Finset ι) :
    plaExplainedVar lam V D Delta = (∑ d ∈ D, S d d) / S.trace := by
  rw [plaExplainedVar_def, trace_eq_sum_of_isSortedEigenDecomp heig, div_eq_inv_mul]
  congr 1
  rw [Finset.sum_add_sum_compl Delta (fun δ ↦ lam δ * ∑ d ∈ D, (V d δ) ^ 2)]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [entry_eq_sum_eigen heig d d]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  ring

/-- **Block-orthogonality equivalence at threshold $\tau = 0$**: if `V` is orthogonal,
`D.card = Delta.card`, and the off-block loadings $V_{d^c,\delta}$ vanish for $\delta \in \Delta$
and $d^c \notin D$, then $\sum_{d \in D} V_{d,\delta}^2 = 1$, the complementary off-block
$V_{d,\delta^c}$ also vanishes, and `plaExplainedVar = pcaExplainedVar`. -/
theorem plaExplainedVar_eq_pcaExplainedVar_of_zero [Preorder ι] {S : Matrix ι ι ℝ} {lam : ι → ℝ}
    {V : Matrix ι ι ℝ} (heig : IsSortedEigenDecomp S lam V)
    {D Delta : Finset ι} (hcard : D.card = Delta.card)
    (hoff : ∀ δ ∈ Delta, ∀ d ∉ D, V d δ = 0) :
    (∀ δ ∈ Delta, ∑ d ∈ D, (V d δ) ^ 2 = 1) ∧
    (∀ d ∈ D, ∀ δ ∉ Delta, V d δ = 0) ∧
    plaExplainedVar lam V D Delta = pcaExplainedVar lam Delta := by
  have hcol_one : ∀ δ ∈ Delta, ∑ d ∈ D, (V d δ) ^ 2 = 1 := fun δ hδ ↦ by
    have hsum := sum_sq_eigCol heig δ
    rw [← Finset.sum_add_sum_compl D (fun d ↦ (V d δ) ^ 2)] at hsum
    have hc : ∑ d ∈ Dᶜ, (V d δ) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [hoff δ hδ d (Finset.mem_compl.1 hd), zero_pow two_ne_zero]
    linarith
  have hsum_eq : ∑ d ∈ D, ∑ δ ∈ Deltaᶜ, (V d δ) ^ 2 = 0 := by
    have h1 : ∑ δ ∈ Delta, ∑ d ∈ D, (V d δ) ^ 2 = (Delta.card : ℝ) := by
      trans ∑ _δ ∈ Delta, (1 : ℝ)
      · exact Finset.sum_congr rfl fun δ hδ ↦ hcol_one δ hδ
      · simp
    have h2 : ∑ d ∈ D, ∑ δ ∈ Delta, (V d δ) ^ 2 =
        (D.card : ℝ) - ∑ d ∈ D, ∑ δ ∈ Deltaᶜ, (V d δ) ^ 2 := by
      have hrow : ∀ d ∈ D, ∑ δ ∈ Delta, (V d δ) ^ 2 =
          1 - ∑ δ ∈ Deltaᶜ, (V d δ) ^ 2 := fun d _ ↦ by
        have hs := sum_sq_row_of_isSortedEigenDecomp heig d
        rw [← Finset.sum_add_sum_compl Delta (fun δ ↦ (V d δ) ^ 2)] at hs
        linarith
      rw [Finset.sum_congr rfl hrow, Finset.sum_sub_distrib]
      simp
    rw [Finset.sum_comm] at h2
    rw [h1, hcard] at h2
    linarith
  have hother : ∀ d ∈ D, ∀ δ ∉ Delta, V d δ = 0 := fun d hd δ hδ ↦ by
    have hinner : ∑ δ' ∈ Deltaᶜ, (V d δ') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun d' _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).1 hsum_eq d hd
    have hterm : (V d δ) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hinner δ
        (Finset.mem_compl.2 hδ)
    exact sq_eq_zero_iff.mp hterm
  refine ⟨hcol_one, hother, ?_⟩
  rw [plaExplainedVar_def, pcaExplainedVar_def]
  congr 1
  have hc1 : ∑ δ ∈ Delta, lam δ * ∑ d ∈ D, (V d δ) ^ 2 = ∑ δ ∈ Delta, lam δ := by
    refine Finset.sum_congr rfl fun δ hδ ↦ ?_
    rw [hcol_one δ hδ, mul_one]
  have hc2 : ∑ δ ∈ Deltaᶜ, lam δ * ∑ d ∈ D, (V d δ) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun δ hδ ↦ ?_
    have hz : ∑ d ∈ D, (V d δ) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [hother d hd δ (Finset.mem_compl.1 hδ), zero_pow two_ne_zero]
    rw [hz, mul_zero]
  rw [hc1, hc2, add_zero]

/-- **Quantitative approximation at small threshold $\tau \ge 0$** (``): if `S` is
positive semidefinite with positive trace and off-block eigenvector magnitudes are bounded by `τ`,
then `|plaExplainedVar - pcaExplainedVar| ≤ max D.card Dᶜ.card * τ ^ 2`. -/
theorem abs_plaExplainedVar_sub_pcaExplainedVar_le [Preorder ι] {S : Matrix ι ι ℝ}
    {lam : ι → ℝ} {V : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (heig : IsSortedEigenDecomp S lam V) (htr : 0 < ∑ i, lam i)
    {D Delta : Finset ι} {τ : ℝ} (hτ : 0 ≤ τ)
    (h1 : ∀ δ ∈ Delta, ∀ d ∉ D, |V d δ| ≤ τ)
    (h2 : ∀ d ∈ D, ∀ δ ∉ Delta, |V d δ| ≤ τ) :
    |plaExplainedVar lam V D Delta - pcaExplainedVar lam Delta| ≤
      (max D.card Dᶜ.card : ℝ) * τ ^ 2 := by
  have hlam_nn : ∀ δ, 0 ≤ lam δ := fun δ ↦ by
    have hq := hS.dotProduct_mulVec_nonneg (eigCol V δ)
    simpa [eigCol_dot_mulVec_eigCol heig δ] using hq
  have hdiff : plaExplainedVar lam V D Delta - pcaExplainedVar lam Delta =
      (∑ i, lam i)⁻¹ *
        (∑ δ ∈ Deltaᶜ, lam δ * ∑ d ∈ D, (V d δ) ^ 2 -
          ∑ δ ∈ Delta, lam δ * ∑ d ∈ Dᶜ, (V d δ) ^ 2) := by
    rw [plaExplainedVar_def, pcaExplainedVar_def, ← mul_sub]
    congr 1
    have hsub : ∀ δ ∈ Delta, lam δ * ∑ d ∈ D, (V d δ) ^ 2 - lam δ =
        -(lam δ * ∑ d ∈ Dᶜ, (V d δ) ^ 2) := fun δ _ ↦ by
      have hsq := sum_sq_eigCol heig δ
      rw [← Finset.sum_add_sum_compl D (fun d ↦ (V d δ) ^ 2)] at hsq
      have hm := congrArg (lam δ * ·) hsq
      linarith
    calc ∑ δ ∈ Delta, lam δ * ∑ d ∈ D, (V d δ) ^ 2 +
            ∑ δ ∈ Deltaᶜ, lam δ * ∑ d ∈ D, (V d δ) ^ 2 - ∑ δ ∈ Delta, lam δ
        = ∑ δ ∈ Deltaᶜ, lam δ * ∑ d ∈ D, (V d δ) ^ 2 +
            (∑ δ ∈ Delta, lam δ * ∑ d ∈ D, (V d δ) ^ 2 - ∑ δ ∈ Delta, lam δ) := by ring
      _ = ∑ δ ∈ Deltaᶜ, lam δ * ∑ d ∈ D, (V d δ) ^ 2 +
            ∑ δ ∈ Delta, (lam δ * ∑ d ∈ D, (V d δ) ^ 2 - lam δ) := by
          rw [← Finset.sum_sub_distrib]
      _ = ∑ δ ∈ Deltaᶜ, lam δ * ∑ d ∈ D, (V d δ) ^ 2 -
            ∑ δ ∈ Delta, lam δ * ∑ d ∈ Dᶜ, (V d δ) ^ 2 := by
          rw [Finset.sum_congr rfl hsub, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  let M : ℝ := ((max D.card Dᶜ.card : ℕ) : ℝ) * τ ^ 2
  have hM_nn : 0 ≤ M := by positivity
  have hA_nn : 0 ≤ ∑ δ ∈ Deltaᶜ, lam δ * ∑ d ∈ D, (V d δ) ^ 2 :=
    Finset.sum_nonneg fun δ _ ↦ mul_nonneg (hlam_nn δ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hB_nn : 0 ≤ ∑ δ ∈ Delta, lam δ * ∑ d ∈ Dᶜ, (V d δ) ^ 2 :=
    Finset.sum_nonneg fun δ _ ↦ mul_nonneg (hlam_nn δ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hA_le : ∑ δ ∈ Deltaᶜ, lam δ * ∑ d ∈ D, (V d δ) ^ 2 ≤ (∑ i, lam i) * M := by
    calc ∑ δ ∈ Deltaᶜ, lam δ * ∑ d ∈ D, (V d δ) ^ 2
        ≤ ∑ δ ∈ Deltaᶜ, lam δ * ((D.card : ℝ) * τ ^ 2) := by
          refine Finset.sum_le_sum fun δ hδ ↦ mul_le_mul_of_nonneg_left ?_ (hlam_nn δ)
          calc ∑ d ∈ D, (V d δ) ^ 2
              ≤ ∑ _d ∈ D, τ ^ 2 := by
                refine Finset.sum_le_sum fun d hd ↦ ?_
                simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (V d δ)])
                  (h2 d hd δ (Finset.mem_compl.1 hδ))
            _ = (D.card : ℝ) * τ ^ 2 := by simp
      _ ≤ ∑ δ ∈ Deltaᶜ, lam δ * M := by
          refine Finset.sum_le_sum fun δ _ ↦ mul_le_mul_of_nonneg_left ?_ (hlam_nn δ)
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left D.card Dᶜ.card))
            (sq_nonneg _)
      _ = (∑ δ ∈ Deltaᶜ, lam δ) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i, lam i) * M := by
          refine mul_le_mul_of_nonneg_right ?_ hM_nn
          exact Finset.sum_le_univ_sum_of_nonneg hlam_nn
  have hB_le : ∑ δ ∈ Delta, lam δ * ∑ d ∈ Dᶜ, (V d δ) ^ 2 ≤ (∑ i, lam i) * M := by
    calc ∑ δ ∈ Delta, lam δ * ∑ d ∈ Dᶜ, (V d δ) ^ 2
        ≤ ∑ δ ∈ Delta, lam δ * ((Dᶜ.card : ℝ) * τ ^ 2) := by
          refine Finset.sum_le_sum fun δ hδ ↦ mul_le_mul_of_nonneg_left ?_ (hlam_nn δ)
          calc ∑ d ∈ Dᶜ, (V d δ) ^ 2
              ≤ ∑ _d ∈ Dᶜ, τ ^ 2 := by
                refine Finset.sum_le_sum fun d hd ↦ ?_
                simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (V d δ)])
                  (h1 δ hδ d (Finset.mem_compl.1 hd))
            _ = (Dᶜ.card : ℝ) * τ ^ 2 := by simp
      _ ≤ ∑ δ ∈ Delta, lam δ * M := by
          refine Finset.sum_le_sum fun δ _ ↦ mul_le_mul_of_nonneg_left ?_ (hlam_nn δ)
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right D.card Dᶜ.card))
            (sq_nonneg _)
      _ = (∑ δ ∈ Delta, lam δ) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i, lam i) * M := by
          refine mul_le_mul_of_nonneg_right ?_ hM_nn
          exact Finset.sum_le_univ_sum_of_nonneg hlam_nn
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr htr)]
  have habs : |∑ δ ∈ Deltaᶜ, lam δ * ∑ d ∈ D, (V d δ) ^ 2 -
        ∑ δ ∈ Delta, lam δ * ∑ d ∈ Dᶜ, (V d δ) ^ 2| ≤ (∑ i, lam i) * M :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hres : (∑ i, lam i)⁻¹ * |∑ δ ∈ Deltaᶜ, lam δ * ∑ d ∈ D, (V d δ) ^ 2 -
          ∑ δ ∈ Delta, lam δ * ∑ d ∈ Dᶜ, (V d δ) ^ 2| ≤ M := by
    calc (∑ i, lam i)⁻¹ * |∑ δ ∈ Deltaᶜ, lam δ * ∑ d ∈ D, (V d δ) ^ 2 -
            ∑ δ ∈ Delta, lam δ * ∑ d ∈ Dᶜ, (V d δ) ^ 2|
        ≤ (∑ i, lam i)⁻¹ * ((∑ i, lam i) * M) :=
          mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr htr.le)
      _ = M := by field_simp [htr.ne']
  simpa [M] using hres

end DecidableEV

section VarianceAndWeyl

/-- Population variance of any linear combination $\mathbf{w}^\top \mathbf{X}$ equals the
quadratic form $\mathbf{w}^\top \mathrm{vecCov}(P, \mathbf{X}) \mathbf{w}$. -/
theorem variance_linearComb_eq_dotProduct_vecCov {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) (w : ι → ℝ) :
    Var[fun ω ↦ ∑ i, w i * X ω i; P] = w ⬝ᵥ (vecCov P X *ᵥ w) := by
  let R : Matrix Unit ι ℝ := Matrix.of fun _ i ↦ w i
  have hcov := vecCov_mulVec R hX
  have h00 := congrFun (congrFun hcov ()) ()
  have hcomb : (fun ω ↦ (R *ᵥ X ω) ()) = fun ω ↦ ∑ i, w i * X ω i := by
    ext ω
    simp [R, Matrix.mulVec, dotProduct]
  have hm : AEMeasurable (fun ω ↦ (R *ᵥ X ω) ()) P := (memLp_mulVec R hX ()).aemeasurable
  rw [vecCov_apply, covariance_self hm] at h00
  simp only [Matrix.mul_apply, Matrix.transpose_apply, R, Matrix.of_apply,
    Finset.sum_mul] at h00
  rw [hcomb] at h00
  rw [h00]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Population variance of the $\delta$-th principal component loading
(`Var(v_δ^⊤ X) = v_δ^⊤ Σ v_δ = λ_δ`). -/
theorem variance_eigenvector_eq_eigenvalue {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) {lam : ι → ℝ} {V : Matrix ι ι ℝ}
    (heig : IsSortedEigenDecomp (vecCov P X) lam V) (δ : ι) :
    Var[fun ω ↦ ∑ i, V i δ * X ω i; P] = lam δ := by
  simpa [eigCol_apply] using
    (variance_linearComb_eq_dotProduct_vecCov hX (eigCol V δ)).trans
      (eigCol_dot_mulVec_eigCol heig δ)

/-- Exact $\tau = 0$ support form (``): if $v_\delta^{(d^c)} = 0$ for all
$d^c \notin D$, then $\mathrm{Var}(\sum_{d \in D} v_\delta^{(d)} X_d) = \lambda_\delta$. -/
theorem variance_discardBlock_eigenvector_eq {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ι → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 P) {lam : ι → ℝ} {V : Matrix ι ι ℝ}
    (heig : IsSortedEigenDecomp (vecCov P X) lam V) {D : Finset ι} {δ : ι}
    (hsupp : ∀ d ∉ D, V d δ = 0) :
    Var[fun ω ↦ ∑ d ∈ D, V d δ * X ω d; P] = lam δ := by
  have hsum : (fun ω ↦ ∑ d ∈ D, V d δ * X ω d) = fun ω ↦ ∑ i, V i δ * X ω i := by
    ext ω
    rw [← Finset.sum_add_sum_compl D (fun i ↦ V i δ * X ω i)]
    have hzero : ∑ d ∈ Dᶜ, V d δ * X ω d = 0 :=
      Finset.sum_eq_zero fun d hd ↦ by rw [hsupp d (Finset.mem_compl.1 hd), zero_mul]
    rw [hzero, add_zero]
  rw [hsum]
  exact variance_eigenvector_eq_eigenvalue hX heig δ

/-- `EuclideanSpace`-measure version via `TauCeti.covMatrix`: for $\mu$ with finite second
moment, $\mathrm{Var}_\mu(\sum_i w_i Z_i) = \mathbf{w}^\top \mathrm{cov}(\mu) \mathbf{w}$. -/
theorem variance_linearComb_covMatrix {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure μ]
    (hμ : MemLp id 2 μ) (w : ι → ℝ) :
    Var[fun z : EuclideanSpace ℝ ι ↦ ∑ i, w i * z i; μ] = w ⬝ᵥ (TauCeti.covMatrix μ *ᵥ w) := by
  classical
  have hcoord : ∀ i : ι, MemLp (fun z : EuclideanSpace ℝ ι ↦ z i) 2 μ := fun i ↦ by
    simpa only [id_eq, EuclideanSpace.coe_proj] using
      hμ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)
  have hcov : vecCov μ (fun z : EuclideanSpace ℝ ι ↦ fun i ↦ z i) = TauCeti.covMatrix μ := by
    ext i j
    rw [vecCov_apply, TauCeti.covMatrix_apply]
  simpa [hcov] using variance_linearComb_eq_dotProduct_vecCov hcoord w

/-- **Population Weyl eigenvalue perturbation bound in Frobenius norm** (``):
$|\tilde{\lambda}_j - \lambda_j| \le \Vert \mathbf{E} \Vert_F$ for
$\tilde{\bm{\Sigma}} = \bm{\Sigma} + \mathbf{E}$. -/
theorem abs_eigenvalues₀_perturbedCov_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Sigma Eps : Matrix ι ι ℝ} (hSigma : Sigma.IsHermitian) (hEps : Eps.IsHermitian)
    (j : Fin (Fintype.card ι)) :
    |(isHermitian_perturbedCov hSigma hEps).eigenvalues₀ j - hSigma.eigenvalues₀ j| ≤ ‖Eps‖ := by
  have hweyl := (isHermitian_perturbedCov hSigma hEps).abs_eigenvalues₀_sub_le_norm hSigma j
  have hsub : perturbedCov Sigma Eps - Sigma = Eps := by rw [perturbedCov_def]; abel
  rw [hsub, ← Matrix.spectralNorm_eq_l2OpNorm] at hweyl
  exact hweyl.trans (Matrix.spectralNorm_le_frobenius_norm Eps)

/-- **Sample Weyl eigenvalue perturbation bound in Frobenius norm** (``):
$|\hat{\tilde{\lambda}}_j - \lambda_j| \le \Vert \mathbf{E} + \mathbf{H}_N \Vert_F$ for
$\hat{\tilde{\bm{\Sigma}}} = \bm{\Sigma} + \mathbf{E} + \mathbf{H}_N$. -/
theorem abs_eigenvalues₀_samplePerturbedCov_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Sigma Eps Eta : Matrix ι ι ℝ} (hSigma : Sigma.IsHermitian) (hEps : Eps.IsHermitian)
    (hEta : Eta.IsHermitian) (j : Fin (Fintype.card ι)) :
    |(isHermitian_samplePerturbedCov hSigma hEps hEta).eigenvalues₀ j - hSigma.eigenvalues₀ j| ≤
      ‖Eps + Eta‖ := by
  have hweyl := (isHermitian_samplePerturbedCov hSigma hEps hEta).abs_eigenvalues₀_sub_le_norm
    hSigma j
  have hsub : samplePerturbedCov Sigma Eps Eta - Sigma = Eps + Eta := by
    rw [samplePerturbedCov_def]; abel
  rw [hsub, ← Matrix.spectralNorm_eq_l2OpNorm] at hweyl
  exact hweyl.trans (Matrix.spectralNorm_le_frobenius_norm (Eps + Eta))

end VarianceAndWeyl

end ExplainedVariance

/-! ### 2. Section 3.2: Block-Diagonal Eigenstructure and PLA Algorithm -/

section BlockStructureAndAlg

/-- **Block-diagonal eigenstructure (``)**: any symmetric matrix
`Sigma` that is block-diagonal under `blockOf : ι → κ` admits an orthogonal eigenvector matrix
`U ∈ orthogonalGroup ι ℝ` and eigenvalue profile `mu : ι → ℝ` with `Sigma = U * diag(mu) * Uᵀ`
such that every eigenvector column `eigCol U k` vanishes outside block `blockOf k`. -/
theorem exists_blockSupported_eigenDecomp {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.IsHermitian)
    {blockOf : ι → κ} (hblk : IsBlockDiagMatrix Sigma blockOf) :
    ∃ (mu : ι → ℝ) (U : Matrix ι ι ℝ),
      U ∈ orthogonalGroup ι ℝ ∧
      Sigma = U * diagonal mu * Uᵀ ∧
      ∀ k i, blockOf i ≠ blockOf k → U i k = 0 := by
  classical
  rw [isBlockDiagMatrix_iff] at hblk
  let S (l : κ) : Matrix {i : ι // blockOf i = l} {i : ι // blockOf i = l} ℝ :=
    Sigma.submatrix Subtype.val Subtype.val
  have hS : ∀ l, (S l).IsHermitian := fun _ ↦ hSigma.submatrix Subtype.val
  let g : ∀ (l : κ), {i : ι // blockOf i = l} → {i : ι // blockOf i = l} → ℝ :=
    fun l c r ↦ (hS l).eigenvectorBasis r c
  let U : Matrix ι ι ℝ := fun i k ↦
    if h : blockOf i = blockOf k then g (blockOf k) ⟨i, h⟩ ⟨k, rfl⟩ else 0
  let mu : ι → ℝ := fun k ↦ (hS (blockOf k)).eigenvalues ⟨k, rfl⟩
  have hU_at : ∀ {l : κ} {j i : ι} (hj : blockOf j = l) (hi : blockOf i = l),
      U i j = g l ⟨i, hi⟩ ⟨j, hj⟩ := by
    intro l j i hj hi
    subst hj
    simp [U, hi]
  have hU_orth : U ∈ orthogonalGroup ι ℝ := by
    rw [mem_orthogonalGroup_iff']
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply]
    by_cases hjk_blk : blockOf j = blockOf k
    · let l := blockOf k
      have hj : blockOf j = l := hjk_blk
      have hk : blockOf k = l := rfl
      have hfib : ∑ i, U i j * U i k = ∑ i with blockOf i = l, U i j * U i k := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
          (fun i ↦ blockOf i = l)]
        have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ blockOf i = l), U i j * U i k = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hne : blockOf i ≠ blockOf k := (Finset.mem_filter.1 hi).2
          simp [U, hne]
        rw [h0, add_zero]
      rw [hfib]
      have hsub : (∑ i ∈ Finset.univ.filter (fun i ↦ blockOf i = l), U i j * U i k) =
          ⟪(hS l).eigenvectorBasis ⟨j, hj⟩, (hS l).eigenvectorBasis ⟨k, hk⟩⟫_ℝ := by
        rw [PiLp.inner_apply, Finset.sum_subtype (p := fun x ↦ blockOf x = l) _ (fun _ ↦ by simp)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hU_at hj a.2, hU_at hk a.2]
        simp [g, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hsub, (hS l).eigenvectorBasis.inner_eq_ite]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne_sub : (⟨j, hj⟩ : {i : ι // blockOf i = l}) ≠ ⟨k, hk⟩ :=
          fun h ↦ hjk (congrArg Subtype.val h)
        simp [hjk, hne_sub]
    · have h0 : ∑ i, U i j * U i k = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hij : blockOf i = blockOf j
        · have hik : blockOf i ≠ blockOf k := by rw [hij]; exact hjk_blk
          simp [U, hik]
        · simp [U, hij]
      have hjk : j ≠ k := fun h ↦ hjk_blk (by rw [h])
      simp [h0, hjk]
  have hdecom : Sigma = U * diagonal mu * Uᵀ := by
    have hmul_col : ∀ k : ι, Sigma *ᵥ eigCol U k = mu k • eigCol U k := by
      intro k
      let l := blockOf k
      have hk : blockOf k = l := rfl
      ext i
      by_cases hi : blockOf i = l
      · have hfib : ∑ r, Sigma i r * U r k = ∑ r with blockOf r = l, Sigma i r * U r k := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
            (fun r ↦ blockOf r = l)]
          have h0 : ∑ r ∈ Finset.univ.filter (fun r ↦ ¬ blockOf r = l), Sigma i r * U r k = 0 :=
            Finset.sum_eq_zero fun r hr ↦ by
              have hne : blockOf r ≠ blockOf k := (Finset.mem_filter.1 hr).2
              simp [U, hne]
          rw [h0, add_zero]
        have hvec := congrFun ((hS l).mulVec_eigenvectorBasis ⟨k, hk⟩) ⟨i, hi⟩
        simp only [Matrix.mulVec, dotProduct, S, Matrix.submatrix_apply, Pi.smul_apply,
          smul_eq_mul] at hvec
        simp only [Matrix.mulVec, dotProduct, eigCol_apply, Pi.smul_apply, smul_eq_mul]
        rw [hfib, hU_at hk hi, Finset.sum_subtype (p := fun x ↦ blockOf x = l) _ (fun _ ↦ by simp)]
        refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans hvec
        rw [hU_at hk a.2]
      · have h0 : ∑ r, Sigma i r * U r k = 0 := by
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          by_cases hr : blockOf r = blockOf k
          · have hir : blockOf i ≠ blockOf r := by rw [hr]; exact hi
            rw [hblk i r hir, zero_mul]
          · simp [U, hr]
        have hik : blockOf i ≠ blockOf k := hi
        simp only [Matrix.mulVec, dotProduct, eigCol_apply, Pi.smul_apply, smul_eq_mul]
        rw [h0]
        simp [U, hik]
    have hSU : Sigma * U = U * diagonal mu := by
      ext i k
      rw [Matrix.mul_diagonal]
      have h := congrFun (hmul_col k) i
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h
    have hUUt : U * Uᵀ = 1 := by rwa [mem_orthogonalGroup_iff] at hU_orth
    calc Sigma
        = Sigma * (U * Uᵀ) := by rw [hUUt, Matrix.mul_one]
      _ = (Sigma * U) * Uᵀ := by rw [Matrix.mul_assoc]
      _ = U * diagonal mu * Uᵀ := by rw [hSU]
  refine ⟨mu, U, hU_orth, hdecom, fun k i hik ↦ ?_⟩
  simp [U, hik]

/-- If `Sigma` is block-diagonal under `blockOf`, any eigenvector `v` whose eigenvalue `lam`
is not an eigenvalue of any block other than `l₀` (in particular, any simple eigenvalue) must
vanish identically outside block `l₀`. -/
theorem eigenvector_block_support_of_unique_block {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {Sigma : Matrix ι ι ℝ} {blockOf : ι → κ} (hblk : IsBlockDiagMatrix Sigma blockOf)
    {v : ι → ℝ} {lam : ℝ} (heig : Sigma *ᵥ v = lam • v) {l₀ : κ}
    (hother : ∀ l ≠ l₀, ∀ w : {i : ι // blockOf i = l} → ℝ,
      (fun a b ↦ Sigma a.1 b.1) *ᵥ w = lam • w → w = 0)
    {i : ι} (hi : blockOf i ≠ l₀) : v i = 0 := by
  classical
  rw [isBlockDiagMatrix_iff] at hblk
  let l := blockOf i
  let w : {j : ι // blockOf j = l} → ℝ := fun j ↦ v j.1
  have hw : (fun a b ↦ Sigma a.1 b.1) *ᵥ w = lam • w := by
    ext a
    have hrow := congrFun heig a.1
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow ⊢
    have hfib : ∑ j, Sigma a.1 j * v j = ∑ j with blockOf j = l, Sigma a.1 j * v j := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
        (fun j ↦ blockOf j = l)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬ blockOf j = l), Sigma a.1 j * v j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hne : blockOf a.1 ≠ blockOf j := by
            rw [a.2]; exact Ne.symm (Finset.mem_filter.1 hj).2
          rw [hblk a.1 j hne, zero_mul]
      rw [h0, add_zero]
    rw [hfib, Finset.sum_subtype (p := fun x ↦ blockOf x = l) _ (fun _ ↦ by simp)] at hrow
    exact hrow
  have hw0 := hother l hi w hw
  exact congrFun hw0 ⟨i, rfl⟩

/-- Reindexing (permuting variables via `e : ι' ≃ ι`, footnote 1 of Section 3.2) transforms
eigenvectors covariantly and preserves sorted eigendecomposition. -/
theorem isSortedEigenDecomp_reindex {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Preorder ι]
    [Fintype ι'] [DecidableEq ι'] [Preorder ι'] {S : Matrix ι ι ℝ} {lam : ι → ℝ}
    {V : Matrix ι ι ℝ} (heig : IsSortedEigenDecomp S lam V)
    (e : ι' ≃ ι) (pi : ι' ≃ ι') (hanti : Antitone (fun k ↦ lam (e (pi k)))) :
    IsSortedEigenDecomp (S.submatrix e e) (fun k ↦ lam (e (pi k)))
      (V.submatrix e (e ∘ pi)) := by
  rcases (isSortedEigenDecomp_iff).1 heig with ⟨hV, _, hdecomp⟩
  rw [isSortedEigenDecomp_iff]
  refine ⟨?_, hanti, ?_⟩
  · rw [mem_orthogonalGroup_iff']
    ext j k
    have hVtV : Vᵀ * V = 1 := by rwa [mem_orthogonalGroup_iff'] at hV
    have h := congrFun (congrFun hVtV (e (pi j))) (e (pi k))
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      Function.comp_apply, Matrix.one_apply] at h ⊢
    rw [Equiv.sum_comp e (fun m ↦ V m (e (pi j)) * V m (e (pi k)))]
    simpa [Equiv.apply_eq_iff_eq] using h
  · ext i j
    conv_lhs => rw [Matrix.submatrix_apply, hdecomp, Matrix.mul_apply]
    conv_rhs => rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    rw [← Equiv.sum_comp (pi.trans e) (fun k ↦ V (e i) k * lam k * V (e j) k)]
    rfl

/-- Step 1 of **Algorithm 3.1 (``)**: a column subset `Delta` and variable block
`D` satisfy the `τ`-threshold loading condition with respect to eigenvector matrix `V` if every
entry $V_{d^c, \delta}$ ($\delta \in \Delta, d^c \notin D$) has magnitude at most `τ`. -/
def IsOffBlockSmall {ι : Type*} (V : Matrix ι ι ℝ) (D Delta : Finset ι) (tau : ℝ) : Prop :=
  ∀ δ ∈ Delta, ∀ d ∉ D, |V d δ| ≤ tau

/-- Definitional expansion of `IsOffBlockSmall`. -/
theorem isOffBlockSmall_def {ι : Type*} (V : Matrix ι ι ℝ) (D Delta : Finset ι) (tau : ℝ) :
    IsOffBlockSmall V D Delta tau ↔ ∀ δ ∈ Delta, ∀ d ∉ D, |V d δ| ≤ tau := by
  rfl

@[simp, grind =]
theorem isOffBlockSmall_iff {ι : Type*} {V : Matrix ι ι ℝ} {D Delta : Finset ι} {tau : ℝ} :
    IsOffBlockSmall V D Delta tau ↔ ∀ δ ∈ Delta, ∀ d ∉ D, |V d δ| ≤ tau := by
  rfl

/-- **Algorithm 3.1 (``, Steps 1–2)**: block `D` linked to eigen-indices `Delta`
is selected for discarding under threshold `τ` and explained-variance bound `θ` if `(D, Delta)`
passes `IsOffBlockSmall V D Delta τ` (Step 1) and `plaExplainedVar lam V D Delta ≤ θ` (Step 2). -/
def PlaCovAccepts {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (V : Matrix ι ι ℝ) (D Delta : Finset ι) (tau theta : ℝ) : Prop :=
  IsDiscardIndexPair D Delta ∧ IsOffBlockSmall V D Delta tau ∧
    plaExplainedVar lam V D Delta ≤ theta

/-- Definitional expansion of `PlaCovAccepts`. -/
theorem plaCovAccepts_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) (V : Matrix ι ι ℝ) (D Delta : Finset ι) (tau theta : ℝ) :
    PlaCovAccepts lam V D Delta tau theta ↔
      IsDiscardIndexPair D Delta ∧ IsOffBlockSmall V D Delta tau ∧
        plaExplainedVar lam V D Delta ≤ theta := by
  rfl

@[simp, grind =]
theorem plaCovAccepts_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam : ι → ℝ} {V : Matrix ι ι ℝ} {D Delta : Finset ι} {tau theta : ℝ} :
    PlaCovAccepts lam V D Delta tau theta ↔
      IsDiscardIndexPair D Delta ∧ IsOffBlockSmall V D Delta tau ∧
        plaExplainedVar lam V D Delta ≤ theta := by
  rfl

/-- **Step 3 of Algorithms 3.1, 5.1, and 6.1**: reduced vector of retained variables on
$\mathcal{D}^c = \{i : \iota \mid i \notin D\}$ after discarding `D`. -/
def plaRetainedVec {ι α : Type*} (D : Finset ι) (x : ι → α) : {i : ι // i ∉ D} → α :=
  fun i ↦ x i.1

/-- Definitional expansion of `plaRetainedVec`. -/
theorem plaRetainedVec_def {ι α : Type*} (D : Finset ι) (x : ι → α) :
    plaRetainedVec D x = fun i ↦ x i.1 := by
  rfl

@[simp, grind =]
theorem plaRetainedVec_apply {ι α : Type*} (D : Finset ι) (x : ι → α) (i : {i : ι // i ∉ D}) :
    plaRetainedVec D x i = x i.1 := by
  rfl

/-- **Step 3 of Algorithm 3.1 (``)**: principal submatrix of `S` on the retained
variables $\{i : \iota \mid i \notin D\}$ after discarding `D`. -/
def plaRetainedCov {ι : Type*} (D : Finset ι) (S : Matrix ι ι ℝ) :
    Matrix {i : ι // i ∉ D} {i : ι // i ∉ D} ℝ :=
  S.submatrix Subtype.val Subtype.val

/-- Definitional expansion of `plaRetainedCov`. -/
theorem plaRetainedCov_def {ι : Type*} (D : Finset ι) (S : Matrix ι ι ℝ) :
    plaRetainedCov D S = S.submatrix Subtype.val Subtype.val := by
  rfl

@[simp, grind =]
theorem plaRetainedCov_apply {ι : Type*} (D : Finset ι) (S : Matrix ι ι ℝ)
    (i j : {i : ι // i ∉ D}) :
    plaRetainedCov D S i j = S i.1 j.1 := by
  rfl

/-- Population covariance of the retained subvector `plaRetainedVec D (X ω)` equals the principal
submatrix `plaRetainedCov D (vecCov P X)`. -/
theorem vecCov_plaRetainedVec {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (D : Finset ι) (X : Ω → ι → ℝ) :
    vecCov P (fun ω ↦ plaRetainedVec D (X ω)) = plaRetainedCov D (vecCov P X) := by
  ext i j
  simp [vecCov_apply]

/-- Discarding any subset `D` from a block-diagonal covariance matrix preserves block-diagonality
on the retained variables. -/
theorem isBlockDiagMatrix_plaRetainedCov {ι κ : Type*} {S : Matrix ι ι ℝ} {blockOf : ι → κ}
    (hblk : IsBlockDiagMatrix S blockOf) (D : Finset ι) :
    IsBlockDiagMatrix (plaRetainedCov D S) (fun i ↦ blockOf i.1) := by
  rw [isBlockDiagMatrix_iff] at hblk ⊢
  intro i j hij
  exact hblk i.1 j.1 hij

/-- On an unperturbed block-diagonal covariance matrix `Sigma`, every non-trivial collection of
`B` blocks `D = multiBlockIndices blockOf Bset` (``) admits an aligned orthogonal
eigenbasis in which Step 1 passes at `τ = 0` and Step 2 reduces to the combined block trace
share. -/
theorem plaCovAccepts_multiBlock_of_isBlockDiagMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.IsHermitian)
    {blockOf : ι → κ} (hblk : IsBlockDiagMatrix Sigma blockOf) (Bset : Finset κ)
    (hne : (multiBlockIndices blockOf Bset).Nonempty)
    (hnu : multiBlockIndices blockOf Bset ≠ Finset.univ)
    {theta : ℝ} :
    ∃ (mu : ι → ℝ) (U : Matrix ι ι ℝ),
      U ∈ orthogonalGroup ι ℝ ∧
      Sigma = U * diagonal mu * Uᵀ ∧
      IsOffBlockSmall U (multiBlockIndices blockOf Bset) (multiBlockIndices blockOf Bset) 0 ∧
      ((∑ d ∈ multiBlockIndices blockOf Bset, Sigma d d) / Sigma.trace ≤ theta →
        PlaCovAccepts mu U (multiBlockIndices blockOf Bset) (multiBlockIndices blockOf Bset) 0
          theta) := by
  obtain ⟨mu, U, hU, hdecomp, hsupp⟩ := exists_blockSupported_eigenDecomp hSigma hblk
  let D := multiBlockIndices blockOf Bset
  have hoff : IsOffBlockSmall U D D 0 := by
    rw [isOffBlockSmall_iff]
    intro δ hδ d hd
    have hδB : blockOf δ ∈ Bset := (mem_multiBlockIndices_iff).1 hδ
    have hdB : blockOf d ∉ Bset := by simpa [D, mem_multiBlockIndices_iff] using hd
    have hne_blk : blockOf d ≠ blockOf δ := fun heq ↦ hdB (heq ▸ hδB)
    rw [hsupp δ d hne_blk, abs_zero]
  refine ⟨mu, U, hU, hdecomp, hoff, fun htr ↦ ?_⟩
  rw [plaCovAccepts_iff, isDiscardIndexPair_iff]
  refine ⟨⟨hne, hnu, rfl⟩, hoff, ?_⟩
  have htr_eq : Sigma.trace = ∑ i, mu i := by
    have hUtU : Uᵀ * U = 1 := by rwa [mem_orthogonalGroup_iff'] at hU
    rw [hdecomp, Matrix.trace_mul_cycle, hUtU, one_mul, Matrix.trace_diagonal]
  have hpla_eq : plaExplainedVar mu U D D = (∑ d ∈ D, Sigma d d) / Sigma.trace := by
    rw [plaExplainedVar_def, htr_eq, div_eq_inv_mul]
    congr 1
    rw [Finset.sum_add_sum_compl D (fun δ ↦ mu δ * ∑ d ∈ D, (U d δ) ^ 2)]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hdd : Sigma d d = ∑ δ, U d δ * mu δ * U d δ := by
      conv_lhs => rw [hdecomp, Matrix.mul_apply]
      simp [Matrix.mul_diagonal]
    rw [hdd]
    refine Finset.sum_congr rfl fun δ _ ↦ by ring
  rwa [hpla_eq]

/-- Single-block specialization (`\Beta = 1`) of `plaCovAccepts_multiBlock_of_isBlockDiagMatrix`. -/
theorem plaCovAccepts_of_isBlockDiagMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] {Sigma : Matrix ι ι ℝ} (hSigma : Sigma.IsHermitian)
    {blockOf : ι → κ} (hblk : IsBlockDiagMatrix Sigma blockOf) (l : κ)
    (hne : (blockIndices blockOf l).Nonempty)
    (hnu : blockIndices blockOf l ≠ Finset.univ)
    {theta : ℝ} :
    ∃ (mu : ι → ℝ) (U : Matrix ι ι ℝ),
      U ∈ orthogonalGroup ι ℝ ∧
      Sigma = U * diagonal mu * Uᵀ ∧
      IsOffBlockSmall U (blockIndices blockOf l) (blockIndices blockOf l) 0 ∧
      ((∑ d ∈ blockIndices blockOf l, Sigma d d) / Sigma.trace ≤ theta →
        PlaCovAccepts mu U (blockIndices blockOf l) (blockIndices blockOf l) 0 theta) := by
  have heq : multiBlockIndices blockOf ({l} : Finset κ) = blockIndices blockOf l := by
    ext i; simp
  simpa only [heq] using
    plaCovAccepts_multiBlock_of_isBlockDiagMatrix hSigma hblk ({l} : Finset κ)
      (by rwa [heq]) (by rwa [heq]) (theta := theta)

end BlockStructureAndAlg

end Papers.arxiv_2102_09912
