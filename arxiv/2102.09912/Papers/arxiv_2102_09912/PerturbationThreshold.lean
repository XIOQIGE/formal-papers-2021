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

public import PaperLib.Analysis.Matrix.DavisKahan
public import Papers.arxiv_2102_09912.CorrelationPLA

/-!
# Eigenvector Perturbation Thresholds and Davis–Kahan Bounds (Section 7)

Formalizes Section 7 (``, Theorem 7.1 ``) of Jan O. Bauer,
*"Correlation Based Principal Loading Analysis"* (`arXiv:2102.09912v1`), deriving the
$\ell^\infty$ eigenvector perturbation threshold guarantees for covariance, correlation, and
max-rescaled correlation matrices from `PaperLib.Analysis.Matrix.DavisKahan`:

1. **Eigenvector perturbation decomposition**: sparse-perturbation shift
   `eigVecEps` ($\bm{\varepsilon}_j = \tilde{\mathbf{v}}_j - \mathbf{v}_j$), finite-sample noise
   shift `eigVecEta` ($\bm{\eta}_{j|N} = \hat{\tilde{\mathbf{v}}}_j - \tilde{\mathbf{v}}_j$),
   their telescoping sum `eigVecEps_add_eigVecEta`, matrix perturbation identity
   `samplePerturbedCov_sub_base`, and the equivalence `vecMaxAbs_eq_norm` between `vecMaxAbs` and
   the canonical `Pi` sup-norm.
2. **Theorem 7.1 (``)**: intermediate two-step $\ell^2 \to \ell^\infty$ bound
   `thm_kahan_l2_bound`, literal infinite-boundary `ENNReal` form
   `thm_kahan_covariance_ennreal` (with $\lambda_0 = +\infty, \lambda_{M+1} = -\infty$ represented
   by `Matrix.eigenNeighborGap`), sign-free `∃ s ∈ {1, -1}` form
   `thm_kahan_covariance_exists_sign`, and the simulated $\mathbf{E} = \mathbf{0}$ specialization
   `thm_kahan_zero_eps`. Note: the standard Yu–Wang–Samworth (2015, Corollary 1) eigenvector sign
   alignment `0 ≤ VtildeHat.col j ⬝ᵥ V.col j` and positive spectral gap
   `0 < eigenNeighborGap lam j` (explicitly noted on line 417 of `CorrPLA.tex`) are stated
   explicitly alongside the sign-free `∃ s ∈ {1, -1}` formulation.
3. **Correlation-matrix analogue and PLA Step 1 guarantees**: `thm_kahan_correlation_ennreal`
   for `Matrix.covToCorr`, and unconditional sign-free Step 1 block-drop guarantees
   `plaCov_offBlockSmall_of_kahan`, `plaCor_offBlockSmall_of_kahan`, and
   `plaCorScale_offBlockSmall_of_kahan` (covering Algorithms 3.1, 5.1, and 6.1).
4. **Joint non-degenerate `Fin 3` witness**: `thm_kahan_finThree_witness`, instantiating
   `Sigma = diag(10, 4, 1)` with nonzero sparse `Eps`, nonzero symmetric `Eta`, strict positive
   definiteness and `Matrix.sampleCovariance` realization of `samplePerturbedCov Sigma Eps Eta`,
   and guaranteed Step 1 drop acceptance `IsOffBlockSmall VtildeHat {2} {2} (1 / 2)` for every
   sorted eigendecomposition.

## Main declarations

* `Papers.arxiv_2102_09912.eigVecEps`, `Papers.arxiv_2102_09912.eigVecEta`,
  `Papers.arxiv_2102_09912.eigVecEps_add_eigVecEta`,
  `Papers.arxiv_2102_09912.samplePerturbedCov_sub_base`,
  `Papers.arxiv_2102_09912.vecMaxAbs_eq_norm`
* `Papers.arxiv_2102_09912.thm_kahan_l2_bound`,
  `Papers.arxiv_2102_09912.thm_kahan_covariance_ennreal`,
  `Papers.arxiv_2102_09912.thm_kahan_covariance_ennreal_vecMaxAbs`,
  `Papers.arxiv_2102_09912.thm_kahan_covariance_exists_sign`,
  `Papers.arxiv_2102_09912.thm_kahan_zero_eps`
* `Papers.arxiv_2102_09912.thm_kahan_correlation_ennreal`,
  `Papers.arxiv_2102_09912.plaCov_offBlockSmall_of_kahan`,
  `Papers.arxiv_2102_09912.plaCor_offBlockSmall_of_kahan`,
  `Papers.arxiv_2102_09912.plaCorScale_offBlockSmall_of_kahan`
* `Papers.arxiv_2102_09912.thm_kahan_finThree_witness`

## Source correspondence

`CorrPLA.tex` (`arXiv:2102.09912v1`):
* Section 7 (``, ``, L409, L415, L417):
  `eigVecEps`, `eigVecEta`, `thm_kahan_l2_bound`, `thm_kahan_covariance_ennreal`,
  `thm_kahan_covariance_ennreal_vecMaxAbs`, `thm_kahan_covariance_exists_sign`,
  `thm_kahan_zero_eps`, `thm_kahan_correlation_ennreal`, `plaCov_offBlockSmall_of_kahan`,
  `plaCor_offBlockSmall_of_kahan`, `plaCorScale_offBlockSmall_of_kahan`,
  `thm_kahan_finThree_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_09912

open Matrix

open scoped Matrix.Norms.Frobenius

/-! ### 1. Eigenvector Perturbation Decomposition and Sup-Norm Bridge -/

section Decomposition

/-- Population sparse-perturbation eigenvector shift
$\bm{\varepsilon}_j = \tilde{\mathbf{v}}_j - \mathbf{v}_j$. -/
def eigVecEps {ι κ : Type*} (V Vtilde : Matrix ι κ ℝ) (j : κ) : ι → ℝ :=
  eigCol Vtilde j - eigCol V j

/-- Definitional expansion of `eigVecEps`. -/
theorem eigVecEps_def {ι κ : Type*} (V Vtilde : Matrix ι κ ℝ) (j : κ) :
    eigVecEps V Vtilde j = eigCol Vtilde j - eigCol V j := by
  rfl

@[simp, grind =]
theorem eigVecEps_apply {ι κ : Type*} (V Vtilde : Matrix ι κ ℝ) (j : κ) (i : ι) :
    eigVecEps V Vtilde j i = Vtilde i j - V i j := by
  simp [eigVecEps]

@[simp]
theorem eigVecEps_self {ι κ : Type*} (V : Matrix ι κ ℝ) (j : κ) : eigVecEps V V j = 0 := by
  ext i
  simp

/-- Finite-sample noise eigenvector shift
$\bm{\eta}_{j|N} = \hat{\tilde{\mathbf{v}}}_j - \tilde{\mathbf{v}}_j$. -/
def eigVecEta {ι κ : Type*} (Vtilde VtildeHat : Matrix ι κ ℝ) (j : κ) : ι → ℝ :=
  eigCol VtildeHat j - eigCol Vtilde j

/-- Definitional expansion of `eigVecEta`. -/
theorem eigVecEta_def {ι κ : Type*} (Vtilde VtildeHat : Matrix ι κ ℝ) (j : κ) :
    eigVecEta Vtilde VtildeHat j = eigCol VtildeHat j - eigCol Vtilde j := by
  rfl

@[simp, grind =]
theorem eigVecEta_apply {ι κ : Type*} (Vtilde VtildeHat : Matrix ι κ ℝ) (j : κ) (i : ι) :
    eigVecEta Vtilde VtildeHat j i = VtildeHat i j - Vtilde i j := by
  simp [eigVecEta]

/-- Telescoping eigenvector shift $\bm{\varepsilon}_j + \bm{\eta}_{j|N} =
\hat{\tilde{\mathbf{v}}}_j - \mathbf{v}_j$. -/
@[simp]
theorem eigVecEps_add_eigVecEta {ι κ : Type*} (V Vtilde VtildeHat : Matrix ι κ ℝ) (j : κ) :
    eigVecEps V Vtilde j + eigVecEta Vtilde VtildeHat j = eigCol VtildeHat j - eigCol V j := by
  ext i
  simp

/-- Zero sparse perturbation leaves the population covariance unchanged:
$\bm{\Sigma} + \mathbf{0} = \bm{\Sigma}$. -/
@[simp]
theorem perturbedCov_zero {ι : Type*} (Sigma : Matrix ι ι ℝ) :
    perturbedCov Sigma 0 = Sigma := by
  rw [perturbedCov_def, add_zero]

/-- Net perturbation matrix
$\hat{\tilde{\bm{\Sigma}}} - \bm{\Sigma} = \mathbf{E} + \mathbf{H}_N$. -/
@[simp]
theorem samplePerturbedCov_sub_base {ι : Type*} (Sigma Eps Eta : Matrix ι ι ℝ) :
    samplePerturbedCov Sigma Eps Eta - Sigma = Eps + Eta := by
  rw [samplePerturbedCov_def]
  abel

/-- Equivalence between `vecMaxAbs v` and the canonical `Pi` sup-norm `‖v‖` on any nonempty
finite index type. -/
theorem vecMaxAbs_eq_norm {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) :
    vecMaxAbs v = ‖v‖ := by
  refine le_antisymm ?_ ?_
  · rw [vecMaxAbs_le_iff]
    intro i
    simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
  · rw [pi_norm_le_iff_of_nonneg (vecMaxAbs_nonneg v)]
    intro i
    simpa [Real.norm_eq_abs] using abs_le_vecMaxAbs v i

end Decomposition

/-! ### 2. Davis–Kahan Eigenvector Perturbation Bounds (``) -/

section CovarianceKahan

private lemma sorted_ennreal_pair {M : ℕ} {A Ahat : Matrix (Fin M) (Fin M) ℝ}
    {lam lamHat : Fin M → ℝ} {V Vhat : Matrix (Fin M) (Fin M) ℝ}
    (heig : IsSortedEigenDecomp A lam V) (heigHat : IsSortedEigenDecomp Ahat lamHat Vhat)
    (j : Fin M) {τ : ℝ} (hgap : 0 < eigenNeighborGap lam j)
    (hlt :
      ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Ahat - A‖) / eigenNeighborGap lam j <
        ENNReal.ofReal τ) :
    (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ i, |Vhat i j - s * V i j| < τ) ∧
      (0 ≤ Vhat.col j ⬝ᵥ V.col j → ∀ i, |Vhat i j - V i j| < τ) := by
  have hA : A.IsHermitian := isHermitian_of_isSortedEigenDecomp heig
  have hAhat : Ahat.IsHermitian := isHermitian_of_isSortedEigenDecomp heigHat
  rcases isSortedEigenDecomp_iff.1 heig with ⟨hV, hanti, hdecomp⟩
  rcases isSortedEigenDecomp_iff.1 heigHat with ⟨hVhat, hantiHat, hdecompHat⟩
  exact ⟨Matrix.yuWangSamworth_sorted_ennreal hA hAhat hV hanti hdecomp
      hVhat hantiHat hdecompHat j hgap hlt,
    fun horient ↦ Matrix.yuWangSamworth_sorted_ennreal_of_dotProduct_nonneg hA hAhat hV hanti
      hdecomp hVhat hantiHat hdecompHat j horient hgap hlt⟩

/-- Two-step $\ell^2 \to \ell^\infty$ Davis–Kahan bound (`` proof): under
sorted eigendecompositions of $\bm{\Sigma}$ and $\hat{\tilde{\bm{\Sigma}}}$, eigenvector sign
alignment $0 \le \hat{\tilde{\mathbf{v}}}_j \cdot \mathbf{v}_j$, and positive neighbor gap
$0 < \delta \le \min(\lambda_{j-1} - \lambda_j, \lambda_j - \lambda_{j+1})$, the combined
perturbation $\bm{\varepsilon}_j + \bm{\eta}_{j|N}$ satisfies both the Yu–Wang–Samworth
$\ell^2$ bound $2^{3/2} \Vert \mathbf{E} + \mathbf{H}_N \Vert_F / \delta$ and
$\Vert \bm{\varepsilon}_j + \bm{\eta}_{j|N} \Vert_\infty \le
\Vert \bm{\varepsilon}_j + \bm{\eta}_{j|N} \Vert_2$. -/
theorem thm_kahan_l2_bound {M : ℕ} {Sigma Eps Eta : Matrix (Fin M) (Fin M) ℝ}
    {lam lamHat : Fin M → ℝ} {V VtildeHat : Matrix (Fin M) (Fin M) ℝ}
    (heig : IsSortedEigenDecomp Sigma lam V)
    (heigHat : IsSortedEigenDecomp (samplePerturbedCov Sigma Eps Eta) lamHat VtildeHat)
    (Vtilde : Matrix (Fin M) (Fin M) ℝ) (j : Fin M)
    (horient : 0 ≤ VtildeHat.col j ⬝ᵥ V.col j) {δ : ℝ} (hδ : 0 < δ)
    (hleft : ∀ hj : 0 < j.1, δ ≤ lam ⟨j.1 - 1, by omega⟩ - lam j)
    (hright : ∀ hj : j.1 + 1 < M, δ ≤ lam j - lam ⟨j.1 + 1, hj⟩) :
    ‖WithLp.toLp 2 (eigVecEps V Vtilde j + eigVecEta Vtilde VtildeHat j)‖ ≤
        (2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Eps + Eta‖ / δ ∧
      ‖eigVecEps V Vtilde j + eigVecEta Vtilde VtildeHat j‖ ≤
        ‖WithLp.toLp 2 (eigVecEps V Vtilde j + eigVecEta Vtilde VtildeHat j)‖ := by
  have hA : Sigma.IsHermitian := isHermitian_of_isSortedEigenDecomp heig
  have hAhat : (samplePerturbedCov Sigma Eps Eta).IsHermitian :=
    isHermitian_of_isSortedEigenDecomp heigHat
  rcases isSortedEigenDecomp_iff.1 heig with ⟨hV, hanti, hdecomp⟩
  rcases isSortedEigenDecomp_iff.1 heigHat with ⟨hVhat, hantiHat, hdecompHat⟩
  obtain ⟨hl2, _⟩ :=
    Matrix.yuWangSamworth_sorted_fin_of_dotProduct_nonneg hA hAhat hV hanti hdecomp
      hVhat hantiHat hdecompHat j horient hδ hleft hright
  have hvec_eq :
      WithLp.toLp 2 (eigVecEps V Vtilde j + eigVecEta Vtilde VtildeHat j) =
        WithLp.toLp 2 (VtildeHat.col j) - WithLp.toLp 2 (V.col j) := by
    rw [eigVecEps_add_eigVecEta]
    ext i
    simp [Matrix.col]
  rw [samplePerturbedCov_sub_base, ← hvec_eq] at hl2
  refine ⟨hl2, ?_⟩
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  simpa [Real.norm_eq_abs] using
    PiLp.norm_apply_le (WithLp.toLp 2 (eigVecEps V Vtilde j + eigVecEta Vtilde VtildeHat j)) i

/-- Literal infinite-boundary `ENNReal` Davis–Kahan bound (``): with
$\lambda_0 = +\infty$ and $\lambda_{M+1} = -\infty$ encoded in `Matrix.eigenNeighborGap lam j`,
if `0 ≤ VtildeHat.col j ⬝ᵥ V.col j`, `0 < eigenNeighborGap lam j`, and
`2 ^ (3 / 2) * ‖Eps + Eta‖ / eigenNeighborGap lam j < τ` in `ENNReal`, then
`‖eigVecEps V Vtilde j + eigVecEta Vtilde VtildeHat j‖ < τ`. -/
theorem thm_kahan_covariance_ennreal {M : ℕ} {Sigma Eps Eta : Matrix (Fin M) (Fin M) ℝ}
    {lam lamHat : Fin M → ℝ} {V VtildeHat : Matrix (Fin M) (Fin M) ℝ}
    (heig : IsSortedEigenDecomp Sigma lam V)
    (heigHat : IsSortedEigenDecomp (samplePerturbedCov Sigma Eps Eta) lamHat VtildeHat)
    (Vtilde : Matrix (Fin M) (Fin M) ℝ) (j : Fin M)
    (horient : 0 ≤ VtildeHat.col j ⬝ᵥ V.col j) {τ : ℝ}
    (hgap : 0 < eigenNeighborGap lam j)
    (hlt :
      ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Eps + Eta‖) / eigenNeighborGap lam j <
        ENNReal.ofReal τ) :
    ‖eigVecEps V Vtilde j + eigVecEta Vtilde VtildeHat j‖ < τ := by
  have hτ_pos : 0 < τ := by
    by_contra hle
    push Not at hle
    rw [ENNReal.ofReal_of_nonpos hle] at hlt
    exact not_lt_zero hlt
  rw [← samplePerturbedCov_sub_base Sigma Eps Eta] at hlt
  have hcoord := (sorted_ennreal_pair heig heigHat j hgap hlt).2 horient
  rw [eigVecEps_add_eigVecEta, pi_norm_lt_iff hτ_pos]
  intro i
  simpa [Real.norm_eq_abs, eigCol_apply] using hcoord i

/-- Explicit `vecMaxAbs` form of `thm_kahan_covariance_ennreal` when `[NeZero M]`. -/
theorem thm_kahan_covariance_ennreal_vecMaxAbs {M : ℕ} [NeZero M]
    {Sigma Eps Eta : Matrix (Fin M) (Fin M) ℝ}
    {lam lamHat : Fin M → ℝ} {V VtildeHat : Matrix (Fin M) (Fin M) ℝ}
    (heig : IsSortedEigenDecomp Sigma lam V)
    (heigHat : IsSortedEigenDecomp (samplePerturbedCov Sigma Eps Eta) lamHat VtildeHat)
    (Vtilde : Matrix (Fin M) (Fin M) ℝ) (j : Fin M)
    (horient : 0 ≤ VtildeHat.col j ⬝ᵥ V.col j) {τ : ℝ}
    (hgap : 0 < eigenNeighborGap lam j)
    (hlt :
      ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Eps + Eta‖) / eigenNeighborGap lam j <
        ENNReal.ofReal τ) :
    vecMaxAbs (eigVecEps V Vtilde j + eigVecEta Vtilde VtildeHat j) < τ := by
  rw [vecMaxAbs_eq_norm]
  exact thm_kahan_covariance_ennreal heig heigHat Vtilde j horient hgap hlt

/-- Sign-free infinite-boundary Davis–Kahan bound (`` without sign alignment):
for any sorted eigendecompositions `(lam, V)` of `Sigma` and `(lamHat, VtildeHat)` of
`samplePerturbedCov Sigma Eps Eta`, if `0 < eigenNeighborGap lam j` and
`2 ^ (3 / 2) * ‖Eps + Eta‖ / eigenNeighborGap lam j < τ` in `ENNReal`, then there exists
`s ∈ {1, -1}` such that `|VtildeHat i j - s * V i j| < τ` for every coordinate `i`. -/
theorem thm_kahan_covariance_exists_sign {M : ℕ} {Sigma Eps Eta : Matrix (Fin M) (Fin M) ℝ}
    {lam lamHat : Fin M → ℝ} {V VtildeHat : Matrix (Fin M) (Fin M) ℝ}
    (heig : IsSortedEigenDecomp Sigma lam V)
    (heigHat : IsSortedEigenDecomp (samplePerturbedCov Sigma Eps Eta) lamHat VtildeHat)
    (j : Fin M) {τ : ℝ} (hgap : 0 < eigenNeighborGap lam j)
    (hlt :
      ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Eps + Eta‖) / eigenNeighborGap lam j <
        ENNReal.ofReal τ) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ i, |VtildeHat i j - s * V i j| < τ := by
  rw [← samplePerturbedCov_sub_base Sigma Eps Eta] at hlt
  exact (sorted_ennreal_pair heig heigHat j hgap hlt).1

/-- Special case $\mathbf{E} = \mathbf{0}$ simulated in Section 7 (``, L417):
when the sparse perturbation vanishes, `perturbedCov Sigma 0 = Sigma` and `eigVecEps V V j = 0`,
so the Davis–Kahan bound reduces purely to the finite-sample noise `Eta` and bounds
`‖eigVecEta V VtildeHat j‖ < τ`. -/
theorem thm_kahan_zero_eps {M : ℕ} {Sigma Eta : Matrix (Fin M) (Fin M) ℝ}
    {lam lamHat : Fin M → ℝ} {V VtildeHat : Matrix (Fin M) (Fin M) ℝ}
    (heig : IsSortedEigenDecomp Sigma lam V)
    (heigHat : IsSortedEigenDecomp (samplePerturbedCov Sigma 0 Eta) lamHat VtildeHat)
    (j : Fin M) (horient : 0 ≤ VtildeHat.col j ⬝ᵥ V.col j) {τ : ℝ}
    (hgap : 0 < eigenNeighborGap lam j)
    (hlt :
      ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Eta‖) / eigenNeighborGap lam j <
        ENNReal.ofReal τ) :
    ‖eigVecEta V VtildeHat j‖ < τ := by
  rw [← zero_add Eta] at hlt
  have h := thm_kahan_covariance_ennreal heig heigHat V j horient hgap hlt
  simpa using h

end CovarianceKahan

/-! ### 3. Correlation-Matrix Analogue and PLA Step 1 Guarantees -/

section CorrelationAndStepOne

/-- Correlation-matrix analogue of the infinite-boundary Davis–Kahan bound (``,
L409): for sorted eigendecompositions `(om, U)` of `P = Matrix.covToCorr Sigma` and
`(omHat, UtildeHat)` of `PtildeHat = Matrix.covToCorr (samplePerturbedCov Sigma Eps Eta)`, if
`0 < eigenNeighborGap om j` and `2 ^ (3 / 2) * ‖PtildeHat - P‖ / eigenNeighborGap om j < τ` in
`ENNReal`, then both the sign-free bound `∃ s ∈ {1, -1}, ∀ i, |UtildeHat i j - s * U i j| < τ`
and (under `0 ≤ UtildeHat.col j ⬝ᵥ U.col j`) the aligned bound `∀ i, |UtildeHat i j - U i j| < τ`
hold. -/
theorem thm_kahan_correlation_ennreal {M : ℕ} {Sigma Eps Eta : Matrix (Fin M) (Fin M) ℝ}
    {om omHat : Fin M → ℝ} {U UtildeHat : Matrix (Fin M) (Fin M) ℝ}
    (heig : IsSortedEigenDecomp (Matrix.covToCorr Sigma) om U)
    (heigHat :
      IsSortedEigenDecomp (Matrix.covToCorr (samplePerturbedCov Sigma Eps Eta)) omHat UtildeHat)
    (j : Fin M) {τ : ℝ} (hgap : 0 < eigenNeighborGap om j)
    (hlt :
      ENNReal.ofReal
          ((2 : ℝ) ^ ((3 : ℝ) / 2) *
            ‖Matrix.covToCorr (samplePerturbedCov Sigma Eps Eta) - Matrix.covToCorr Sigma‖) /
          eigenNeighborGap om j <
        ENNReal.ofReal τ) :
    (∃ s ∈ ({1, -1} : Set ℝ), ∀ i, |UtildeHat i j - s * U i j| < τ) ∧
      (0 ≤ UtildeHat.col j ⬝ᵥ U.col j → ∀ i, |UtildeHat i j - U i j| < τ) := by
  obtain ⟨⟨s, hs, hcoord⟩, hal⟩ := sorted_ennreal_pair heig heigHat j hgap hlt
  exact ⟨⟨s, by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hs, hcoord⟩, hal⟩

/-- Sign-free PLA Step 1 drop guarantee for covariance-based PLA (Algorithm 3.1): if the
unperturbed covariance eigenmatrix `V` satisfies exact block-zero structure `V d δ = 0` for
`δ ∈ Delta` and `d ∉ D` (``), and every `δ ∈ Delta` satisfies
`0 < eigenNeighborGap lam δ` and
`2 ^ (3 / 2) * ‖Eps + Eta‖ / eigenNeighborGap lam δ < τ`, then `IsOffBlockSmall VtildeHat D Delta τ`
holds unconditionally without any sign-alignment assumption. -/
theorem plaCov_offBlockSmall_of_kahan {M : ℕ} {Sigma Eps Eta : Matrix (Fin M) (Fin M) ℝ}
    {lam lamHat : Fin M → ℝ} {V VtildeHat : Matrix (Fin M) (Fin M) ℝ}
    (heig : IsSortedEigenDecomp Sigma lam V)
    (heigHat : IsSortedEigenDecomp (samplePerturbedCov Sigma Eps Eta) lamHat VtildeHat)
    {D Delta : Finset (Fin M)} {τ : ℝ}
    (hoff : ∀ δ ∈ Delta, ∀ d ∉ D, V d δ = 0)
    (hgap : ∀ δ ∈ Delta, 0 < eigenNeighborGap lam δ)
    (hlt :
      ∀ δ ∈ Delta,
        ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Eps + Eta‖) / eigenNeighborGap lam δ <
          ENNReal.ofReal τ) :
    IsOffBlockSmall VtildeHat D Delta τ := by
  rw [isOffBlockSmall_iff]
  intro δ hδ d hd
  obtain ⟨s, _, hcoord⟩ :=
    thm_kahan_covariance_exists_sign heig heigHat δ (hgap δ hδ) (hlt δ hδ)
  have hd0 := hcoord d
  rw [hoff δ hδ d hd, mul_zero, sub_zero] at hd0
  exact hd0.le

/-- Sign-free PLA Step 1 drop guarantee for correlation-based PLA (Algorithm 5.1): if the
unperturbed correlation eigenmatrix `U` of `P = Matrix.covToCorr Sigma` satisfies `U d δ = 0` for
`δ ∈ Delta, d ∉ D`, and every `δ ∈ Delta` satisfies `0 < eigenNeighborGap om δ` and
`2 ^ (3 / 2) * ‖PtildeHat - P‖ / eigenNeighborGap om δ < τ`, then
`IsOffBlockSmall UtildeHat D Delta τ` holds unconditionally. -/
theorem plaCor_offBlockSmall_of_kahan {M : ℕ} {Sigma Eps Eta : Matrix (Fin M) (Fin M) ℝ}
    {om omHat : Fin M → ℝ} {U UtildeHat : Matrix (Fin M) (Fin M) ℝ}
    (heig : IsSortedEigenDecomp (Matrix.covToCorr Sigma) om U)
    (heigHat :
      IsSortedEigenDecomp (Matrix.covToCorr (samplePerturbedCov Sigma Eps Eta)) omHat UtildeHat)
    {D Delta : Finset (Fin M)} {τ : ℝ}
    (hoff : ∀ δ ∈ Delta, ∀ d ∉ D, U d δ = 0)
    (hgap : ∀ δ ∈ Delta, 0 < eigenNeighborGap om δ)
    (hlt :
      ∀ δ ∈ Delta,
        ENNReal.ofReal
            ((2 : ℝ) ^ ((3 : ℝ) / 2) *
              ‖Matrix.covToCorr (samplePerturbedCov Sigma Eps Eta) - Matrix.covToCorr Sigma‖) /
            eigenNeighborGap om δ <
          ENNReal.ofReal τ) :
    IsOffBlockSmall UtildeHat D Delta τ := by
  rw [isOffBlockSmall_iff]
  intro δ hδ d hd
  obtain ⟨⟨s, _, hcoord⟩, _⟩ :=
    thm_kahan_correlation_ennreal heig heigHat δ (hgap δ hδ) (hlt δ hδ)
  have hd0 := hcoord d
  rw [hoff δ hδ d hd, mul_zero, sub_zero] at hd0
  exact hd0.le

/-- Sign-free PLA Step 1 drop guarantee for max-rescaled correlation-based PLA (Algorithm 6.1,
simulated in Section 7): on `Fin M` with `[NeZero M]`, if the unperturbed correlation eigenmatrix
`U` of `P = Matrix.covToCorr Sigma` satisfies `U d δ = 0` for `δ ∈ Delta, d ∉ D`, and every
`δ ∈ Delta` satisfies `0 < eigenNeighborGap om δ` and
`2 ^ (3 / 2) * ‖PtildeHat - P‖ / eigenNeighborGap om δ < τ / √M`, then
`IsOffBlockSmall (rescaleCols UtildeHat) D Delta τ` holds unconditionally. -/
theorem plaCorScale_offBlockSmall_of_kahan {M : ℕ} [NeZero M]
    {Sigma Eps Eta : Matrix (Fin M) (Fin M) ℝ}
    {om omHat : Fin M → ℝ} {U UtildeHat : Matrix (Fin M) (Fin M) ℝ}
    (heig : IsSortedEigenDecomp (Matrix.covToCorr Sigma) om U)
    (heigHat :
      IsSortedEigenDecomp (Matrix.covToCorr (samplePerturbedCov Sigma Eps Eta)) omHat UtildeHat)
    {D Delta : Finset (Fin M)} {τ : ℝ}
    (hoff : ∀ δ ∈ Delta, ∀ d ∉ D, U d δ = 0)
    (hgap : ∀ δ ∈ Delta, 0 < eigenNeighborGap om δ)
    (hlt :
      ∀ δ ∈ Delta,
        ENNReal.ofReal
            ((2 : ℝ) ^ ((3 : ℝ) / 2) *
              ‖Matrix.covToCorr (samplePerturbedCov Sigma Eps Eta) - Matrix.covToCorr Sigma‖) /
            eigenNeighborGap om δ <
          ENNReal.ofReal (τ / Real.sqrt (M : ℝ))) :
    IsOffBlockSmall (rescaleCols UtildeHat) D Delta τ := by
  rw [isOffBlockSmall_iff]
  intro δ hδ d hd
  obtain ⟨⟨s, _, hcoord⟩, _⟩ :=
    thm_kahan_correlation_ennreal heig heigHat δ (hgap δ hδ) (hlt δ hδ)
  have hd0 := hcoord d
  rw [hoff δ hδ d hd, mul_zero, sub_zero] at hd0
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hmax_low : (Real.sqrt (M : ℝ))⁻¹ ≤ vecMaxAbs (eigCol UtildeHat δ) := by
    have hlow : 1 / Real.sqrt (M : ℝ) ≤ vecMaxAbs (eigCol UtildeHat δ) := by
      simpa [Fintype.card_fin] using (unit_vec_vecMaxAbs_bounds (eigCol_dot_self heigHat δ)).1
    rwa [one_div] at hlow
  have hmax_pos : 0 < vecMaxAbs (eigCol UtildeHat δ) :=
    lt_of_lt_of_le (inv_pos.mpr hsqrt_pos) hmax_low
  have hinv_le : (vecMaxAbs (eigCol UtildeHat δ))⁻¹ ≤ Real.sqrt (M : ℝ) := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hsqrt_pos) hmax_low
  rw [rescaleCols_apply, rescaledEigenvector_apply, eigCol_apply, abs_div,
    abs_of_pos hmax_pos, div_eq_mul_inv]
  calc |UtildeHat d δ| * (vecMaxAbs (eigCol UtildeHat δ))⁻¹
      ≤ (τ / Real.sqrt (M : ℝ)) * Real.sqrt (M : ℝ) :=
        mul_le_mul hd0.le hinv_le (inv_nonneg.mpr hmax_pos.le)
          (le_trans (abs_nonneg _) hd0.le)
    _ = τ := div_mul_cancel₀ τ hsqrt_pos.ne'

end CorrelationAndStepOne

/-! ### 4. Joint Non-Degenerate `Fin 3` Positive-Definite Witness -/

section Witness

/-- Joint non-degenerate `3 × 3` positive-definite witness instantiating
`thm_kahan_covariance_exists_sign` and `plaCov_offBlockSmall_of_kahan`:
- `Sigma = diag(10, 4, 1)` is strictly positive definite and block-diagonal separating `{2}` from
  `{0, 1}`;
- `Eps` is nonzero and sparse (`IsSparsePerturb Sigma Eps`), `Eta` is nonzero and symmetric;
- `samplePerturbedCov Sigma Eps Eta` is strictly positive definite and realized as a
  `Matrix.sampleCovariance`;
- `0 < ‖Eps + Eta‖ = 1 / 10`, `eigenNeighborGap ![10, 4, 1] 2 = ENNReal.ofReal 3 > 0`, and
  `2 ^ (3 / 2) * ‖Eps + Eta‖ / 3 < 1 / 2`;
- consequently, every sorted eigendecomposition `(lamHat, VtildeHat)` of
  `samplePerturbedCov Sigma Eps Eta` exists and passes Step 1
  `IsOffBlockSmall VtildeHat {2} {2} (1 / 2)`. -/
theorem thm_kahan_finThree_witness :
    let Sigma : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![10, 4, 1]
    let Eps : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![0, 0, (1 : ℝ) / 20], ![0, 0, 0], ![(1 : ℝ) / 20, 0, 0]]
    let Eta : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![0, (1 : ℝ) / 20, 0], ![(1 : ℝ) / 20, 0, 0], ![0, 0, 0]]
    let lam : Fin 3 → ℝ := ![10, 4, 1]
    Sigma.PosDef ∧
    IsBlockDiagMatrix Sigma (fun i : Fin 3 ↦ i == 2) ∧
    IsSparsePerturb Sigma Eps ∧
    Eps ≠ 0 ∧
    Eta.IsHermitian ∧
    Eta ≠ 0 ∧
    (samplePerturbedCov Sigma Eps Eta).PosDef ∧
    (∃ X : Matrix (Fin 3) (Fin 3) ℝ,
      Matrix.sampleCovariance X = samplePerturbedCov Sigma Eps Eta) ∧
    0 < ‖Eps + Eta‖ ∧
    0 < eigenNeighborGap lam 2 ∧
    ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Eps + Eta‖) / eigenNeighborGap lam 2 <
      ENNReal.ofReal (1 / 2) ∧
    (∃ (lamHat : Fin 3 → ℝ) (VtildeHat : Matrix (Fin 3) (Fin 3) ℝ),
      IsSortedEigenDecomp (samplePerturbedCov Sigma Eps Eta) lamHat VtildeHat) ∧
    (∀ (lamHat : Fin 3 → ℝ) (VtildeHat : Matrix (Fin 3) (Fin 3) ℝ),
      IsSortedEigenDecomp (samplePerturbedCov Sigma Eps Eta) lamHat VtildeHat →
        IsOffBlockSmall VtildeHat ({2} : Finset (Fin 3)) ({2} : Finset (Fin 3)) (1 / 2)) := by
  intro Sigma Eps Eta lam
  have hSigma_pd : Sigma.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  have hblk : IsBlockDiagMatrix Sigma (fun i : Fin 3 ↦ i == 2) := by
    rw [isBlockDiagMatrix_iff]
    intro i j hij
    have hne : i ≠ j := fun heq ↦ hij (by rw [heq])
    simp [Sigma, hne]
  have hsparse : IsSparsePerturb Sigma Eps := by
    rw [isSparsePerturb_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Sigma, Eps]
  have hEps_ne : Eps ≠ 0 := by
    intro h0
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 2) h0
    norm_num [Eps] at h
  have hEta_herm : Eta.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Eta]
  have hEta_ne : Eta ≠ 0 := by
    intro h0
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) h0
    norm_num [Eta] at h
  have hhat_herm : (samplePerturbedCov Sigma Eps Eta).IsHermitian := by
    have hEps_herm : Eps.IsHermitian := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Eps]
    exact isHermitian_samplePerturbedCov hSigma_pd.isHermitian hEps_herm hEta_herm
  have hhat_pd : (samplePerturbedCov Sigma Eps Eta).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hhat_herm, fun x hx ↦ ?_⟩
    have hsos :
        star x ⬝ᵥ (samplePerturbedCov Sigma Eps Eta *ᵥ x) =
          8 * x 0 ^ 2 + 3 * x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 +
            (x 0 + x 1 / 20) ^ 2 + (x 0 + x 2 / 20) ^ 2 +
            (399 / 400 : ℝ) * x 1 ^ 2 + (199 / 400 : ℝ) * x 2 ^ 2 := by
      simp [Sigma, Eps, Eta, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [hsos]
    by_contra hle
    push Not at hle
    have h0 : x 0 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
        sq_nonneg (x 0 + x 1 / 20), sq_nonneg (x 0 + x 2 / 20)]
    have h1 : x 1 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
        sq_nonneg (x 0 + x 1 / 20), sq_nonneg (x 0 + x 2 / 20)]
    have h2 : x 2 = 0 := by
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
        sq_nonneg (x 0 + x 1 / 20), sq_nonneg (x 0 + x 2 / 20)]
    apply hx
    ext k
    fin_cases k <;> assumption
  have hsample := posDef_eq_sampleCovariance (by norm_num : 0 < 3) hhat_pd
  have hnorm_eq : ‖Eps + Eta‖ = (1 / 10 : ℝ) := by
    rw [Matrix.frobenius_norm_def]
    have hsum : ∑ i : Fin 3, ∑ j : Fin 3, ‖(Eps + Eta) i j‖ ^ (2 : ℝ) = (1 / 100 : ℝ) := by
      simp [Fin.sum_univ_three, Eps, Eta, Real.norm_eq_abs]
      norm_num
    rw [hsum, show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ (2 : ℕ) by norm_num,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
  have hnorm_pos : 0 < ‖Eps + Eta‖ := by
    rw [hnorm_eq]
    norm_num
  have hgap_eq : eigenNeighborGap lam 2 = ENNReal.ofReal 3 := by
    rw [eigenNeighborGap_def]
    have hleft : (0 : ℕ) < (2 : Fin 3).1 := by decide
    have hright : ¬ ((2 : Fin 3).1 + 1 < 3) := by decide
    simp only [hleft, ↓reduceDIte, hright]
    have hval : lam ⟨(2 : Fin 3).1 - 1, by omega⟩ - lam 2 = 3 := by norm_num [lam]
    rw [hval, min_top_right]
  have hgap_pos : 0 < eigenNeighborGap lam 2 := by
    rw [hgap_eq]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hlt :
      ENNReal.ofReal ((2 : ℝ) ^ ((3 : ℝ) / 2) * ‖Eps + Eta‖) / eigenNeighborGap lam 2 <
        ENNReal.ofReal (1 / 2) := by
    rw [hnorm_eq, hgap_eq, ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3),
      ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    have hpow : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
      rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add zero_lt_two,
        Real.rpow_one, Real.sqrt_eq_rpow]
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      calc Real.sqrt 2 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hpow]
    linarith
  have heig : IsSortedEigenDecomp Sigma lam (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [isSortedEigenDecomp_iff]
    refine ⟨Submonoid.one_mem _, ?_, by simp [Sigma, lam]⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [lam]; norm_num
  have hoff :
      ∀ δ ∈ ({2} : Finset (Fin 3)), ∀ d ∉ ({2} : Finset (Fin 3)),
        (1 : Matrix (Fin 3) (Fin 3) ℝ) d δ = 0 := by
    intro δ hδ d hd
    rw [Finset.mem_singleton.1 hδ]
    fin_cases d <;> simp_all
  have hex_decomp := hhat_herm.exists_isSortedEigenDecomp
  refine ⟨hSigma_pd, hblk, hsparse, hEps_ne, hEta_herm, hEta_ne, hhat_pd, hsample, hnorm_pos,
    hgap_pos, hlt, hex_decomp, fun lamHat VtildeHat heigHat ↦ ?_⟩
  exact plaCov_offBlockSmall_of_kahan heig heigHat hoff
    (fun δ hδ ↦ by rwa [Finset.mem_singleton.1 hδ])
    (fun δ hδ ↦ by rwa [Finset.mem_singleton.1 hδ])

end Witness

end Papers.arxiv_2102_09912
