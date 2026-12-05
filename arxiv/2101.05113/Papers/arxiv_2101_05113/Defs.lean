module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Ma, Yuanxin Li, Yuejie Chi, "Beyond
   Procrustes: Balancing-Free Gradient Descent for Asymmetric Low-Rank Matrix Sensing",
   arXiv:2101.05113 (v1), https://arxiv.org/abs/2101.05113, DOI:
   https://doi.org/10.1109/TSP.2021.3051425. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.InvertibleAlignment
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Statistics.HighDimensional.MatrixRIP
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
import Mathlib.Topology.Compactness.Compact

/-!
# Problem Setup, Algorithms, and Alignment Primitives for `arXiv:2101.05113`

This module formalizes the mathematical setup, ground-truth factor decomposition, alignment
distance, loss functions, spectral initialization, and unregularized gradient descent updates from:

- Cong Ma, Yuanxin Li, Yuejie Chi, *"Beyond Procrustes: Balancing-Free Gradient Descent for
  Asymmetric Low-Rank Matrix Sensing"*, `arXiv:2101.05113v1` (2021).

## Main declarations

- `Papers.arxiv_2101_05113.GroundTruthSVD`: compact rank-$r$ SVD
  $M_\star = U_\star \Sigma_\star V_\star^\top$ with balanced ground-truth factors
  $X_\star = U_\star \Sigma_\star^{1/2}$ and $Y_\star = V_\star \Sigma_\star^{1/2}$, largest and
  smallest singular values $\sigma_{\max}, \sigma_{\min}$, and condition number
  $\kappa = \sigma_{\max} / \sigma_{\min}$.
- `Papers.arxiv_2101_05113.stackFactors` and `Papers.arxiv_2101_05113.orthAlignDist`:
  stacked factor matrix $Z = [X; Y]$ and orthogonal alignment distance
  $\min_{R \in \mathcal{O}^{r \times r}} \|Z R - Z_\star\|_{\mathrm{F}}$.
- `Papers.arxiv_2101_05113.sensingLoss`, `Papers.arxiv_2101_05113.spectralInit`,
  `Papers.arxiv_2101_05113.sensingGDStep`, `Papers.arxiv_2101_05113.sensingGDIter`,
  `Papers.arxiv_2101_05113.sensingNormGDStep`, `Papers.arxiv_2101_05113.sensingNormGDIter`:
  matrix sensing objective, spectral initialization (`alg:matrix_sensing`) and unregularized
  gradient descent, and $\sigma_{\max}$-normalized gradient descent.
- `Papers.arxiv_2101_05113.mfLoss`, `Papers.arxiv_2101_05113.mfGDStep`,
  `Papers.arxiv_2101_05113.mfGDIter`: warm-up matrix factorization loss and gradient descent.
- `Papers.arxiv_2101_05113.alignment_near_rotation` and
  `Papers.arxiv_2101_05113.alignment_first_order`: paper specializations of invertible alignment
  stability (`lemma:alignment-near-rotation`) and first-order optimality (`lemma:alignment`).

## Source correspondence

- `results.tex`:
  - `eq:ground_truth` (`results.tex:18-46`): `GroundTruthSVD`, `Xstar`, `Ystar`, `sigmaMax`,
    `sigmaMin`, `kappa`.
  - `eq:squared_loss_sensing` (`results.tex:66`): `sensingLoss`.
  - `alg:matrix_sensing` and `subeq:gd_sensing` (`results.tex:85-106`): `spectralInit`,
    `sensingGDStep`, `sensingGDIter`.
- `analysis.tex`:
  - `lemma:alignment-near-rotation` (`analysis.tex:33-49`): `alignment_near_rotation`.
  - `lemma:alignment` (`analysis.tex:53-60`): `alignment_first_order`.
  - `eq:loss-mf` and `eq:gd-update` (`analysis.tex:74-84`): `mfLoss`, `mfGDStep`, `mfGDIter`.
  - `eq:sensing-gd-update` (`analysis.tex:340-344`): `sensingNormGDStep`, `sensingNormGDIter`.

## Formalization Notes

Literal `spectralInit` follows `alg:matrix_sensing` (`results.tex:96`) with the `1/m` surrogate
normalization; see `README.md#formalization-notes` and `Initialization.lean` for its
refutation under unnormalized RIP and the unscaled repair `spectralInitUnscaled`.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2101_05113

section GroundTruth

/-- Compact rank-`r` singular value decomposition $M_\star = U_\star \Sigma_\star V_\star^\top$
with positive ordered singular values $\sigma_0 \ge \dots \ge \sigma_{r-1} > 0$. -/
structure GroundTruthSVD (n₁ n₂ r : ℕ) where
  /-- Ground-truth low-rank matrix $M_\star \in \mathbb{R}^{n_1 \times n_2}$. -/
  Mstar : Matrix (Fin n₁) (Fin n₂) ℝ
  /-- Left singular vector matrix $U_\star \in \mathbb{R}^{n_1 \times r}$. -/
  Ustar : Matrix (Fin n₁) (Fin r) ℝ
  /-- Right singular vector matrix $V_\star \in \mathbb{R}^{n_2 \times r}$. -/
  Vstar : Matrix (Fin n₂) (Fin r) ℝ
  /-- Ordered positive singular values $\sigma_0 \ge \dots \ge \sigma_{r-1} > 0$. -/
  sigma : Fin r → ℝ
  /-- Orthonormality of columns of $U_\star$. -/
  hu : Ustarᵀ * Ustar = 1
  /-- Orthonormality of columns of $V_\star$. -/
  hv : Vstarᵀ * Vstar = 1
  /-- Positivity of all $r$ singular values. -/
  hsigma_pos : ∀ i : Fin r, 0 < sigma i
  /-- Nonincreasing ordering of singular values. -/
  hsigma_anti : Antitone sigma
  /-- Compact SVD identity $M_\star = U_\star \mathrm{diag}(\sigma) V_\star^\top$. -/
  hMstar : Mstar = Ustar * Matrix.diagonal sigma * Vstarᵀ

namespace GroundTruthSVD

variable {n₁ n₂ r : ℕ} (gt : GroundTruthSVD n₁ n₂ r)

/-- Balanced ground-truth left factor $X_\star = U_\star \Sigma_\star^{1/2}$. -/
noncomputable def Xstar : Matrix (Fin n₁) (Fin r) ℝ :=
  gt.Ustar * Matrix.diagonal (fun i ↦ Real.sqrt (gt.sigma i))

/-- Definitional expansion of `GroundTruthSVD.Xstar`. -/
theorem xstar_def :
    gt.Xstar = gt.Ustar * Matrix.diagonal (fun i ↦ Real.sqrt (gt.sigma i)) := by
  rfl

/-- Balanced ground-truth right factor $Y_\star = V_\star \Sigma_\star^{1/2}$. -/
noncomputable def Ystar : Matrix (Fin n₂) (Fin r) ℝ :=
  gt.Vstar * Matrix.diagonal (fun i ↦ Real.sqrt (gt.sigma i))

/-- Definitional expansion of `GroundTruthSVD.Ystar`. -/
theorem ystar_def :
    gt.Ystar = gt.Vstar * Matrix.diagonal (fun i ↦ Real.sqrt (gt.sigma i)) := by
  rfl

/-- Reconstruction identity $X_\star Y_\star^\top = M_\star$. -/
theorem xstar_mul_ystar_transpose : gt.Xstar * gt.Ystarᵀ = gt.Mstar := by
  rw [xstar_def, ystar_def, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  have hdiag :
      Matrix.diagonal (fun i ↦ Real.sqrt (gt.sigma i) * Real.sqrt (gt.sigma i)) =
        Matrix.diagonal gt.sigma := by
    congr 1; ext i; exact Real.mul_self_sqrt (gt.hsigma_pos i).le
  rw [hdiag, ← Matrix.mul_assoc, gt.hMstar]

/-- Rank bound `Mstar.rank ≤ r`. -/
theorem mstar_rank_le : gt.Mstar.rank ≤ r := by
  rw [← gt.xstar_mul_ystar_transpose]
  exact (Matrix.rank_mul_le_left gt.Xstar gt.Ystarᵀ).trans
    (by simpa [Fintype.card_fin] using Matrix.rank_le_card_width gt.Xstar)

/-- Gram identity $X_\star^\top X_\star = \mathrm{diag}(\sigma)$. -/
theorem xstar_transpose_mul_xstar : gt.Xstarᵀ * gt.Xstar = Matrix.diagonal gt.sigma := by
  rw [xstar_def, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc gt.Ustarᵀ, gt.hu, one_mul, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; exact Real.mul_self_sqrt (gt.hsigma_pos i).le

/-- Gram identity $Y_\star^\top Y_\star = \mathrm{diag}(\sigma)$. -/
theorem ystar_transpose_mul_ystar : gt.Ystarᵀ * gt.Ystar = Matrix.diagonal gt.sigma := by
  rw [ystar_def, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc gt.Vstarᵀ, gt.hv, one_mul, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; exact Real.mul_self_sqrt (gt.hsigma_pos i).le

/-- Largest singular value $\sigma_{\max} = \sigma_0$ of $M_\star$. -/
def sigmaMax (hr : 1 ≤ r) : ℝ := gt.sigma ⟨0, hr⟩

/-- Definitional expansion of `GroundTruthSVD.sigmaMax`. -/
theorem sigmaMax_def (hr : 1 ≤ r) : gt.sigmaMax hr = gt.sigma ⟨0, hr⟩ := by
  rfl

/-- Smallest nonzero singular value $\sigma_{\min} = \sigma_{r-1}$ of $M_\star$. -/
def sigmaMin (hr : 1 ≤ r) : ℝ := gt.sigma ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩

/-- Definitional expansion of `GroundTruthSVD.sigmaMin`. -/
theorem sigmaMin_def (hr : 1 ≤ r) :
    gt.sigmaMin hr = gt.sigma ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := by
  rfl

/-- Condition number $\kappa = \sigma_{\max} / \sigma_{\min}$ of $M_\star$. -/
noncomputable def kappa (hr : 1 ≤ r) : ℝ := gt.sigmaMax hr / gt.sigmaMin hr

/-- Definitional expansion of `GroundTruthSVD.kappa`. -/
theorem kappa_def (hr : 1 ≤ r) : gt.kappa hr = gt.sigmaMax hr / gt.sigmaMin hr := by
  rfl

/-- Positivity of $\sigma_{\min}$. -/
theorem sigmaMin_pos (hr : 1 ≤ r) : 0 < gt.sigmaMin hr :=
  gt.hsigma_pos ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩

/-- Ordering $\sigma_{\min} \le \sigma_{\max}$. -/
theorem sigmaMin_le_sigmaMax (hr : 1 ≤ r) : gt.sigmaMin hr ≤ gt.sigmaMax hr :=
  gt.hsigma_anti (show (⟨0, hr⟩ : Fin r) ≤ ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ by
    simp only [Fin.le_def]; omega)

/-- Positivity of $\sigma_{\max}$. -/
theorem sigmaMax_pos (hr : 1 ≤ r) : 0 < gt.sigmaMax hr :=
  (gt.sigmaMin_pos hr).trans_le (gt.sigmaMin_le_sigmaMax hr)

/-- Condition number satisfies $\kappa \ge 1$. -/
theorem one_le_kappa (hr : 1 ≤ r) : 1 ≤ gt.kappa hr := by
  rw [kappa_def, one_le_div (gt.sigmaMin_pos hr)]
  exact gt.sigmaMin_le_sigmaMax hr

/-- Positivity of $\kappa$. -/
theorem kappa_pos (hr : 1 ≤ r) : 0 < gt.kappa hr :=
  zero_lt_one.trans_le (gt.one_le_kappa hr)

/-- Every singular value satisfies $\sigma_{\min} \le \sigma_i \le \sigma_{\max}$. -/
theorem sigmaMin_le_sigma_and_le_sigmaMax (hr : 1 ≤ r) (i : Fin r) :
    gt.sigmaMin hr ≤ gt.sigma i ∧ gt.sigma i ≤ gt.sigmaMax hr := by
  refine ⟨gt.hsigma_anti ?_, gt.hsigma_anti ?_⟩
  · simp only [Fin.le_def]; omega
  · simp only [Fin.le_def]; omega

private lemma orthonormal_mul_diag_norm_sq {m k : ℕ} (U : Matrix (Fin m) (Fin k) ℝ)
    (hU : Uᵀ * U = 1) (d : Fin k → ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    ‖(U * Matrix.diagonal d).toEuclideanLin v‖ ^ 2 = ∑ j : Fin k, d j ^ 2 * v.ofLp j ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hcol : ∀ j : Fin k, ∑ i : Fin m, U i j * U i j = 1 := by
    intro j
    have hjj := congrFun (congrFun hU j) j
    simpa [Matrix.mul_apply] using hjj
  have horth : ∀ j l : Fin k, j ≠ l → ∑ i : Fin m, U i j * U i l = 0 := by
    intro j l hjl
    have hjl_eq := congrFun (congrFun hU j) l
    simpa [Matrix.mul_apply, Matrix.one_apply, hjl] using hjl_eq
  have hentry : ∀ i : Fin m,
      ‖((U * Matrix.diagonal d).toEuclideanLin v).ofLp i‖ ^ 2 =
        (∑ j : Fin k, U i j * (d j * v.ofLp j)) ^ 2 := by
    intro i
    rw [Real.norm_eq_abs, sq_abs]
    congr 1
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]
  simp_rw [hentry, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have hcross : ∑ l : Fin k, ∑ i : Fin m,
      U i j * (d j * v.ofLp j) * (U i l * (d l * v.ofLp l)) =
      ∑ l : Fin k, (∑ i : Fin m, U i j * U i l) * ((d j * v.ofLp j) * (d l * v.ofLp l)) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hcross, Finset.sum_eq_single j]
  · rw [hcol j, one_mul]; ring
  · intro l _ hlj
    rw [horth j l hlj.symm, zero_mul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma xstar_norm_apply_sq (v : EuclideanSpace ℝ (Fin r)) :
    ‖gt.Xstar.toEuclideanLin v‖ ^ 2 = ∑ i : Fin r, gt.sigma i * v.ofLp i ^ 2 := by
  rw [xstar_def, orthonormal_mul_diag_norm_sq gt.Ustar gt.hu]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.sq_sqrt (gt.hsigma_pos i).le]

private lemma ystar_norm_apply_sq (v : EuclideanSpace ℝ (Fin r)) :
    ‖gt.Ystar.toEuclideanLin v‖ ^ 2 = ∑ i : Fin r, gt.sigma i * v.ofLp i ^ 2 := by
  rw [ystar_def, orthonormal_mul_diag_norm_sq gt.Vstar gt.hv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.sq_sqrt (gt.hsigma_pos i).le]

/-- Spectral norm of $X_\star$ equals $\sqrt{\sigma_{\max}}$. -/
theorem xstar_spectralNorm (hr : 1 ≤ r) :
    Matrix.spectralNorm gt.Xstar = Real.sqrt (gt.sigmaMax hr) := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.spectralNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    change ‖gt.Xstar.toEuclideanLin v‖ ^ 2 ≤ (Real.sqrt (gt.sigmaMax hr) * ‖v‖) ^ 2
    rw [mul_pow, Real.sq_sqrt (gt.sigmaMax_pos hr).le, gt.xstar_norm_apply_sq,
      EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (gt.sigmaMin_le_sigma_and_le_sigmaMax hr i).2 (sq_nonneg _)
  · let e0 : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (Pi.single ⟨0, hr⟩ 1)
    have he0 : ‖e0‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, EuclideanSpace.norm_sq_eq]
      simp [e0, Pi.single_apply]
    have hlow := Matrix.norm_toEuclideanLin_le_spectralNorm gt.Xstar e0
    rw [he0, mul_one] at hlow
    refine le_trans ?_ hlow
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp ?_
    rw [Real.sq_sqrt (gt.sigmaMax_pos hr).le, gt.xstar_norm_apply_sq, sigmaMax_def]
    simp [e0, Pi.single_apply]

/-- Spectral norm of $Y_\star$ equals $\sqrt{\sigma_{\max}}$. -/
theorem ystar_spectralNorm (hr : 1 ≤ r) :
    Matrix.spectralNorm gt.Ystar = Real.sqrt (gt.sigmaMax hr) := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.spectralNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    change ‖gt.Ystar.toEuclideanLin v‖ ^ 2 ≤ (Real.sqrt (gt.sigmaMax hr) * ‖v‖) ^ 2
    rw [mul_pow, Real.sq_sqrt (gt.sigmaMax_pos hr).le, gt.ystar_norm_apply_sq,
      EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (gt.sigmaMin_le_sigma_and_le_sigmaMax hr i).2 (sq_nonneg _)
  · let e0 : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (Pi.single ⟨0, hr⟩ 1)
    have he0 : ‖e0‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [one_pow, EuclideanSpace.norm_sq_eq]
      simp [e0, Pi.single_apply]
    have hlow := Matrix.norm_toEuclideanLin_le_spectralNorm gt.Ystar e0
    rw [he0, mul_one] at hlow
    refine le_trans ?_ hlow
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp ?_
    rw [Real.sq_sqrt (gt.sigmaMax_pos hr).le, gt.ystar_norm_apply_sq, sigmaMax_def]
    simp [e0, Pi.single_apply]

/-- Smallest singular value $\sigma_{r-1}(X_\star)$ equals $\sqrt{\sigma_{\min}}$. -/
theorem xstar_singularValue_min (hr : 1 ≤ r) :
    gt.Xstar.singularValue (r - 1) = Real.sqrt (gt.sigmaMin hr) := by
  let idx : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  let er : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (Pi.single idx 1)
  have her : ‖er‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq]
    simp [er, Pi.single_apply]
  have hupper : gt.Xstar.singularValue (r - 1) ≤ Real.sqrt (gt.sigmaMin hr) := by
    have h1 := Matrix.singularValue_min_mul_norm_le_norm_apply hr gt.Xstar er
    rw [her, mul_one] at h1
    refine h1.trans ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_)
    rw [Real.sq_sqrt (gt.sigmaMin_pos hr).le, gt.xstar_norm_apply_sq, sigmaMin_def]
    simp [er, idx, Pi.single_apply]
  have hlower : Real.sqrt (gt.sigmaMin hr) ≤ gt.Xstar.singularValue (r - 1) := by
    have hinj : Function.Injective gt.Xstar.toEuclideanLin := by
      intro x y hxy
      have hdiff : gt.Xstar.toEuclideanLin (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      have hsq0 : ∑ i : Fin r, gt.sigma i * (x - y).ofLp i ^ 2 = 0 := by
        rw [← gt.xstar_norm_apply_sq, hdiff, norm_zero, sq, zero_mul]
      have hterm0 : ∀ i ∈ (Finset.univ : Finset (Fin r)),
          gt.sigma i * (x - y).ofLp i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          mul_nonneg (gt.hsigma_pos i).le (sq_nonneg _)).mp hsq0
      ext i
      have hi := mul_eq_zero.mp (hterm0 i (Finset.mem_univ i))
      have hsub0 : (x - y).ofLp i = 0 :=
        sq_eq_zero_iff.mp (hi.resolve_left (gt.hsigma_pos i).ne')
      exact sub_eq_zero.mp hsub0
    have hker : LinearMap.ker gt.Xstar.toEuclideanLin = ⊥ :=
      LinearMap.ker_eq_bot.mpr hinj
    have hrank : gt.Xstar.rank = r := by
      rw [Matrix.rank_eq_finrank_range_toEuclideanLin]
      have h := LinearMap.finrank_range_add_finrank_ker gt.Xstar.toEuclideanLin
      rw [hker, finrank_bot, add_zero, finrank_euclideanSpace, Fintype.card_fin] at h
      exact h
    let T : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin n₁) :=
      LinearMap.toContinuousLinearMap gt.Xstar.toEuclideanLin
    have hT_ne : T ≠ 0 := fun h0 ↦ by
      have hX0 : gt.Xstar = 0 := Matrix.toEuclideanLin.injective (LinearMap.ext fun x ↦ by
        have hx := ContinuousLinearMap.ext_iff.mp h0 x
        simpa [T] using hx)
      rw [hX0] at hrank; simp at hrank; omega
    have hT_rank : Module.finrank ℝ (LinearMap.range T.toLinearMap) = r := by
      change Module.finrank ℝ (LinearMap.range gt.Xstar.toEuclideanLin) = r
      rw [← Matrix.rank_eq_finrank_range_toEuclideanLin]; exact hrank
    obtain ⟨v, _, hv_norm, hv_apply⟩ :=
      ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq (A := T) hT_ne
    have hT_sv : T.smallestNonzeroSingularValue = gt.Xstar.singularValue (r - 1) := by
      rw [ContinuousLinearMap.smallestNonzeroSingularValue_def, hT_rank, ite_eq_right (by omega),
        Matrix.singularValue_def]
      rfl
    rw [← hT_sv, ← hv_apply]
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp ?_
    rw [Real.sq_sqrt (gt.sigmaMin_pos hr).le]
    change gt.sigmaMin hr ≤ ‖gt.Xstar.toEuclideanLin v‖ ^ 2
    rw [gt.xstar_norm_apply_sq]
    have hv_sq : ∑ i : Fin r, v.ofLp i ^ 2 = 1 := by
      have h := congrArg (fun x : ℝ ↦ x ^ 2) hv_norm
      rw [EuclideanSpace.norm_sq_eq] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    calc
      gt.sigmaMin hr = gt.sigmaMin hr * ∑ i : Fin r, v.ofLp i ^ 2 := by rw [hv_sq, mul_one]
      _ = ∑ i : Fin r, gt.sigmaMin hr * v.ofLp i ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin r, gt.sigma i * v.ofLp i ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (gt.sigmaMin_le_sigma_and_le_sigmaMax hr i).1 (sq_nonneg _)
  exact le_antisymm hupper hlower

/-- Smallest singular value $\sigma_{r-1}(Y_\star)$ equals $\sqrt{\sigma_{\min}}$. -/
theorem ystar_singularValue_min (hr : 1 ≤ r) :
    gt.Ystar.singularValue (r - 1) = Real.sqrt (gt.sigmaMin hr) := by
  let gtT : GroundTruthSVD n₂ n₁ r :=
    { Mstar := gt.Mstarᵀ
      Ustar := gt.Vstar
      Vstar := gt.Ustar
      sigma := gt.sigma
      hu := gt.hv
      hv := gt.hu
      hsigma_pos := gt.hsigma_pos
      hsigma_anti := gt.hsigma_anti
      hMstar := by
        rw [gt.hMstar, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose, Matrix.mul_assoc] }
  exact gtT.xstar_singularValue_min hr

end GroundTruthSVD

end GroundTruth

section StackedFactorsAndOrthogonalDistance

variable {n₁ n₂ r : ℕ}

/-- Vertically stacked factor matrix $Z = \begin{bmatrix} X \\ Y \end{bmatrix}
\in \mathbb{R}^{(n_1 + n_2) \times r}$. -/
def stackFactors (X : Matrix (Fin n₁) (Fin r) ℝ) (Y : Matrix (Fin n₂) (Fin r) ℝ) :
    Matrix (Fin n₁ ⊕ Fin n₂) (Fin r) ℝ :=
  Matrix.of fun idx j ↦ match idx with
    | Sum.inl i => X i j
    | Sum.inr i => Y i j

/-- Top block evaluation of `stackFactors`. -/
@[simp]
theorem stackFactors_inl (X : Matrix (Fin n₁) (Fin r) ℝ) (Y : Matrix (Fin n₂) (Fin r) ℝ)
    (i : Fin n₁) (j : Fin r) : stackFactors X Y (Sum.inl i) j = X i j := by
  rfl

/-- Bottom block evaluation of `stackFactors`. -/
@[simp]
theorem stackFactors_inr (X : Matrix (Fin n₁) (Fin r) ℝ) (Y : Matrix (Fin n₂) (Fin r) ℝ)
    (i : Fin n₂) (j : Fin r) : stackFactors X Y (Sum.inr i) j = Y i j := by
  rfl

/-- Right multiplication distributes into `stackFactors`:
`stackFactors X Y * P = stackFactors (X * P) (Y * P)`. -/
theorem stackFactors_mul (X : Matrix (Fin n₁) (Fin r) ℝ) (Y : Matrix (Fin n₂) (Fin r) ℝ)
    (P : Matrix (Fin r) (Fin r) ℝ) :
    stackFactors X Y * P = stackFactors (X * P) (Y * P) := by
  ext (i | i) j <;> simp [Matrix.mul_apply]

/-- Subtraction distributes into `stackFactors`. -/
theorem stackFactors_sub (X₁ X₂ : Matrix (Fin n₁) (Fin r) ℝ)
    (Y₁ Y₂ : Matrix (Fin n₂) (Fin r) ℝ) :
    stackFactors X₁ Y₁ - stackFactors X₂ Y₂ = stackFactors (X₁ - X₂) (Y₁ - Y₂) := by
  ext (i | i) j <;> simp

/-- Squared Frobenius norm of `stackFactors X Y` equals `‖X‖ ^ 2 + ‖Y‖ ^ 2`. -/
theorem norm_sq_stackFactors (X : Matrix (Fin n₁) (Fin r) ℝ) (Y : Matrix (Fin n₂) (Fin r) ℝ) :
    ‖stackFactors X Y‖ ^ 2 = ‖X‖ ^ 2 + ‖Y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq X,
    ← real_inner_self_eq_norm_sq Y, Matrix.frobenius_real_inner_eq_sum_mul,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    Fintype.sum_sum_type]
  simp

/-- Orthogonal-group alignment distance
$\min_{R \in \mathcal{O}^{r \times r}} \|Z R - Z_\star\|_{\mathrm{F}}$. -/
noncomputable def orthAlignDist (Z Zstar : Matrix (Fin n₁ ⊕ Fin n₂) (Fin r) ℝ) : ℝ :=
  sInf { d : ℝ | ∃ R : Matrix.orthogonalGroup (Fin r) ℝ,
    d = ‖Z * (R : Matrix (Fin r) (Fin r) ℝ) - Zstar‖ }

/-- Definitional expansion of `orthAlignDist`. -/
theorem orthAlignDist_def (Z Zstar : Matrix (Fin n₁ ⊕ Fin n₂) (Fin r) ℝ) :
    orthAlignDist Z Zstar =
      sInf { d : ℝ | ∃ R : Matrix.orthogonalGroup (Fin r) ℝ,
        d = ‖Z * (R : Matrix (Fin r) (Fin r) ℝ) - Zstar‖ } := by
  rfl

/-- Nonnegativity of `orthAlignDist`. -/
theorem orthAlignDist_nonneg (Z Zstar : Matrix (Fin n₁ ⊕ Fin n₂) (Fin r) ℝ) :
    0 ≤ orthAlignDist Z Zstar := by
  rw [orthAlignDist_def]
  refine le_csInf ⟨_, ⟨1, rfl⟩⟩ ?_
  rintro _ ⟨_, rfl⟩
  exact norm_nonneg _

/-- Upper bound `orthAlignDist Z Zstar ≤ ‖Z * R - Zstar‖` for any `R ∈ orthogonalGroup`. -/
theorem orthAlignDist_le (Z Zstar : Matrix (Fin n₁ ⊕ Fin n₂) (Fin r) ℝ)
    (R : Matrix.orthogonalGroup (Fin r) ℝ) :
    orthAlignDist Z Zstar ≤ ‖Z * (R : Matrix (Fin r) (Fin r) ℝ) - Zstar‖ := by
  rw [orthAlignDist_def]
  exact csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ ⟨R, rfl⟩

/-- For any orthogonal matrix $R \in \mathcal{O}^{r \times r}$, $R^\top R = 1$. -/
theorem orthogonal_transpose_mul_self (R : Matrix.orthogonalGroup (Fin r) ℝ) :
    (R : Matrix (Fin r) (Fin r) ℝ)ᵀ * (R : Matrix (Fin r) (Fin r) ℝ) = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (n := Fin r) (R := ℝ)).mp R.2

/-- For any orthogonal matrix $R \in \mathcal{O}^{r \times r}$, $R R^\top = 1$. -/
theorem orthogonal_mul_transpose_self (R : Matrix.orthogonalGroup (Fin r) ℝ) :
    (R : Matrix (Fin r) (Fin r) ℝ) * (R : Matrix (Fin r) (Fin r) ℝ)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (n := Fin r) (R := ℝ)).mp R.2

/-- For any orthogonal matrix $R \in \mathcal{O}^{r \times r}$, $(R^{-1})^\top = R$. -/
theorem orthogonal_inv_transpose (R : Matrix.orthogonalGroup (Fin r) ℝ) :
    ((R : Matrix (Fin r) (Fin r) ℝ)⁻¹)ᵀ = (R : Matrix (Fin r) (Fin r) ℝ) := by
  have hinv : (R : Matrix (Fin r) (Fin r) ℝ)⁻¹ = (R : Matrix (Fin r) (Fin r) ℝ)ᵀ :=
    Matrix.inv_eq_right_inv (orthogonal_mul_transpose_self R)
  rw [hinv, Matrix.transpose_transpose]

/-- Every orthogonal matrix $R \in \mathcal{O}^{r \times r}$ has $\det(R) \ne 0$. -/
theorem orthogonal_det_ne_zero (R : Matrix.orthogonalGroup (Fin r) ℝ) :
    (R : Matrix (Fin r) (Fin r) ℝ).det ≠ 0 := by
  intro h0
  have h1 := congrArg Matrix.det (orthogonal_mul_transpose_self R)
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

/-- Frobenius norm squared of an orthogonal matrix is `r`. -/
theorem orthogonal_frobenius_norm_sq (R : Matrix.orthogonalGroup (Fin r) ℝ) :
    ‖(R : Matrix (Fin r) (Fin r) ℝ)‖ ^ 2 = r := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  have hconj : (R : Matrix (Fin r) (Fin r) ℝ)ᴴ = (R : Matrix (Fin r) (Fin r) ℝ)ᵀ := by simp
  rw [hconj, orthogonal_transpose_mul_self R]
  simp

/-- Existence of an optimal rotation matrix $\hat{R} \in \mathcal{O}^{r \times r}$ attaining
`orthAlignDist Z Zstar`. -/
theorem exists_best_rotation (Z Zstar : Matrix (Fin n₁ ⊕ Fin n₂) (Fin r) ℝ) :
    ∃ Rhat : Matrix.orthogonalGroup (Fin r) ℝ,
      ‖Z * (Rhat : Matrix (Fin r) (Fin r) ℝ) - Zstar‖ = orthAlignDist Z Zstar ∧
      ∀ R : Matrix.orthogonalGroup (Fin r) ℝ,
        ‖Z * (Rhat : Matrix (Fin r) (Fin r) ℝ) - Zstar‖ ≤
          ‖Z * (R : Matrix (Fin r) (Fin r) ℝ) - Zstar‖ := by
  let S : Set (Matrix (Fin r) (Fin r) ℝ) := { M | M * Mᵀ = 1 }
  have h_entry : ∀ i j : Fin r, Continuous (fun M : Matrix (Fin r) (Fin r) ℝ ↦ M i j) :=
    fun i j ↦ continuous_iff_continuousAt.mpr fun M ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun M' hM' ↦ (Matrix.norm_apply_le_frobenius_norm (M' - M) i j).trans_lt hM'⟩
  have hS_closed : IsClosed S := by
    have heq : S = ⋂ i : Fin r, ⋂ j : Fin r,
        { M : Matrix (Fin r) (Fin r) ℝ | (M * Mᵀ) i j = (1 : Matrix (Fin r) (Fin r) ℝ) i j } := by
      ext M; simp [S, ← Matrix.ext_iff]
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ continuous_const
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨r, fun M hM ↦ ?_⟩
    have hR : M ∈ Matrix.orthogonalGroup (Fin r) ℝ :=
      (Matrix.mem_orthogonalGroup_iff (n := Fin r) (R := ℝ)).mpr hM
    have hsq := orthogonal_frobenius_norm_sq ⟨M, hR⟩
    have hle : ‖M‖ ≤ r := by
      by_cases hr0 : r = 0
      · subst hr0; simp at hsq; simp [hsq]
      · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr0
        nlinarith [norm_nonneg M]
    simpa [Metric.mem_closedBall, dist_zero_right] using hle
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hS_nonempty : S.Nonempty := ⟨1, by simp [S]⟩
  have hobj_cont : Continuous (fun M : Matrix (Fin r) (Fin r) ℝ ↦ ‖Z * M - Zstar‖) := by
    have heq : (fun M : Matrix (Fin r) (Fin r) ℝ ↦ ‖Z * M - Zstar‖) =
        fun M ↦ Real.sqrt (∑ i : Fin n₁ ⊕ Fin n₂, ∑ j : Fin r, (Z * M - Zstar) i j ^ 2) := by
      ext M
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        Matrix.frobenius_real_inner_eq_sum_mul]
      simp only [sq]
    rw [heq]
    refine Continuous.sqrt ?_
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    fun_prop
  obtain ⟨M₀, hM₀_mem, hM₀_min⟩ := hS_compact.exists_isMinOn hS_nonempty hobj_cont.continuousOn
  let Rhat : Matrix.orthogonalGroup (Fin r) ℝ :=
    ⟨M₀, (Matrix.mem_orthogonalGroup_iff (n := Fin r) (R := ℝ)).mpr hM₀_mem⟩
  have hle : ∀ R : Matrix.orthogonalGroup (Fin r) ℝ,
      ‖Z * (Rhat : Matrix (Fin r) (Fin r) ℝ) - Zstar‖ ≤
        ‖Z * (R : Matrix (Fin r) (Fin r) ℝ) - Zstar‖ :=
    fun R ↦ hM₀_min (orthogonal_mul_transpose_self R)
  have heq : ‖Z * (Rhat : Matrix (Fin r) (Fin r) ℝ) - Zstar‖ = orthAlignDist Z Zstar := by
    refine le_antisymm ?_ (orthAlignDist_le Z Zstar Rhat)
    rw [orthAlignDist_def]
    refine le_csInf ⟨_, ⟨1, rfl⟩⟩ ?_
    rintro _ ⟨R, rfl⟩
    exact hle R
  exact ⟨Rhat, heq, hle⟩

/-- Orthogonal matrices preserve Euclidean vector norms. -/
theorem orthogonal_norm_apply (R : Matrix.orthogonalGroup (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin r)) :
    ‖(R : Matrix (Fin r) (Fin r) ℝ).toEuclideanLin v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h1 : (R : Matrix (Fin r) (Fin r) ℝ) * Matrix.diagonal (fun _ : Fin r ↦ (1 : ℝ)) =
      (R : Matrix (Fin r) (Fin r) ℝ) := by simp
  have hsq := GroundTruthSVD.orthonormal_mul_diag_norm_sq (R : Matrix (Fin r) (Fin r) ℝ)
    (orthogonal_transpose_mul_self R) (fun _ ↦ 1) v
  rw [h1] at hsq
  rw [hsq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, one_pow, one_mul]

/-- Spectral norm of an orthogonal matrix is at most $1$. -/
theorem orthogonal_spectralNorm_le_one (R : Matrix.orthogonalGroup (Fin r) ℝ) :
    Matrix.spectralNorm (R : Matrix (Fin r) (Fin r) ℝ) ≤ 1 := by
  rw [Matrix.spectralNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul]
  exact (orthogonal_norm_apply R v).le

/-- Smallest singular value of an orthogonal matrix is at least $1$ when $r \ge 1$. -/
theorem one_le_orthogonal_singularValue_min (hr : 1 ≤ r)
    (R : Matrix.orthogonalGroup (Fin r) ℝ) :
    1 ≤ (R : Matrix (Fin r) (Fin r) ℝ).singularValue (r - 1) := by
  let hgt : GroundTruthSVD r r r :=
    { Mstar := (R : Matrix (Fin r) (Fin r) ℝ)
      Ustar := (R : Matrix (Fin r) (Fin r) ℝ)
      Vstar := 1
      sigma := fun _ ↦ 1
      hu := orthogonal_transpose_mul_self R
      hv := by simp
      hsigma_pos := fun _ ↦ zero_lt_one
      hsigma_anti := fun _ _ _ ↦ le_rfl
      hMstar := by simp }
  have hX : hgt.Xstar = (R : Matrix (Fin r) (Fin r) ℝ) := by
    simp [GroundTruthSVD.xstar_def, hgt]
  have hsv := hgt.xstar_singularValue_min hr
  rw [hX, GroundTruthSVD.sigmaMin_def] at hsv
  simpa [hgt] using hsv.ge

/-- Invertible alignment distance is bounded above by orthogonal alignment distance:
`invertibleAlignDist ≤ orthAlignDist`. -/
theorem invertibleAlignDist_le_orthAlignDist
    (X Xstar : Matrix (Fin n₁) (Fin r) ℝ) (Y Ystar : Matrix (Fin n₂) (Fin r) ℝ) :
    Matrix.invertibleAlignDist X Xstar Y Ystar ≤
      orthAlignDist (stackFactors X Y) (stackFactors Xstar Ystar) := by
  obtain ⟨Rhat, hRhat_eq, _⟩ :=
    exists_best_rotation (stackFactors X Y) (stackFactors Xstar Ystar)
  rw [← hRhat_eq]
  have hobj : Matrix.invertibleAlignObj X Xstar Y Ystar (Rhat : Matrix (Fin r) (Fin r) ℝ) =
      ‖stackFactors X Y * (Rhat : Matrix (Fin r) (Fin r) ℝ) - stackFactors Xstar Ystar‖ ^ 2 := by
    rw [Matrix.invertibleAlignObj_def, orthogonal_inv_transpose Rhat, stackFactors_mul,
      stackFactors_sub, norm_sq_stackFactors]
  have hle := Matrix.invertibleAlignDist_le_sqrt_of_det_ne_zero X Xstar Y Ystar
    (orthogonal_det_ne_zero Rhat)
  rwa [hobj, Real.sqrt_sq (norm_nonneg _)] at hle

/-- Specialization of `Matrix.exists_isOptimalAlignment_of_near_wellConditioned`
(`lemma:alignment-near-rotation`) to stacked factors $Z = [X; Y]$ and
$Z_\star = [X_\star; Y_\star]$. -/
theorem alignment_near_rotation (hr : 1 ≤ r)
    {X Xstar : Matrix (Fin n₁) (Fin r) ℝ} {Y Ystar : Matrix (Fin n₂) (Fin r) ℝ}
    {P : Matrix (Fin r) (Fin r) ℝ} {δ : ℝ}
    (hσ_pos : 0 < Xstar.singularValue (r - 1))
    (hP_min : (1 : ℝ) / 2 ≤ P.singularValue (r - 1))
    (hP_max : Matrix.spectralNorm P ≤ (3 : ℝ) / 2)
    (hX_close : ‖X * P - Xstar‖ ≤ δ)
    (hY_close : ‖Y * (P⁻¹)ᵀ - Ystar‖ ≤ δ)
    (hδ_small : δ ≤ Xstar.singularValue (r - 1) / 80) :
    ∃ Q : Matrix (Fin r) (Fin r) ℝ,
      Matrix.IsOptimalAlignment X Xstar Y Ystar Q ∧
      Matrix.spectralNorm (P - Q) ≤ ‖P - Q‖ ∧
      ‖P - Q‖ ≤ 5 * δ / Xstar.singularValue (r - 1) :=
  Matrix.exists_isOptimalAlignment_of_near_wellConditioned hr hσ_pos hP_min hP_max
    hX_close hY_close hδ_small

/-- Specialization of `Matrix.IsOptimalAlignment.aligned_gram_eq` (`lemma:alignment`). -/
theorem alignment_first_order
    {X Xstar : Matrix (Fin n₁) (Fin r) ℝ} {Y Ystar : Matrix (Fin n₂) (Fin r) ℝ}
    {Q : Matrix (Fin r) (Fin r) ℝ} (hQ : Matrix.IsOptimalAlignment X Xstar Y Ystar Q) :
    (X * Q)ᵀ * (X * Q - Xstar) = (Y * (Q⁻¹)ᵀ - Ystar)ᵀ * (Y * (Q⁻¹)ᵀ) :=
  hQ.aligned_gram_eq

end StackedFactorsAndOrthogonalDistance

section AlgorithmsAndObjectives

variable {m n₁ n₂ r : ℕ}

/-- Matrix sensing least-squares objective
$f(X, Y) = \frac{1}{2} \|y - \mathcal{A}(X Y^\top)\|_2^2$ (`eq:squared_loss_sensing`). -/
noncomputable def sensingLoss (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ)
    (X : Matrix (Fin n₁) (Fin r) ℝ) (Y : Matrix (Fin n₂) (Fin r) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖WithLp.toLp 2 (y - Matrix.matrixRIPOp A (X * Yᵀ))‖ ^ 2

/-- Definitional expansion of `sensingLoss`. -/
theorem sensingLoss_def (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ)
    (X : Matrix (Fin n₁) (Fin r) ℝ) (Y : Matrix (Fin n₂) (Fin r) ℝ) :
    sensingLoss A y X Y =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (y - Matrix.matrixRIPOp A (X * Yᵀ))‖ ^ 2 := by
  rfl

/-- Spectral initialization $(X_0, Y_0) = (U \Sigma^{1/2}, V \Sigma^{1/2})$ from the top-$r$
singular triplets of the surrogate matrix $K = \frac{1}{m} \mathcal{A}^*(y)$
(`alg:matrix_sensing`). -/
noncomputable def spectralInit (h₁ : r ≤ n₁) (h₂ : r ≤ n₂)
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ) :
    Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ :=
  let svd := Matrix.canonicalThinSVD ((1 / (m : ℝ)) • Matrix.matrixRIPAdjoint A y)
  let emb : Fin r → Fin (min n₁ n₂) := Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩)
  ((Matrix.of fun i j ↦ svd.U i (emb j)) *
      Matrix.diagonal (fun j ↦ Real.sqrt (svd.s (emb j))),
   (Matrix.of fun i j ↦ svd.V i (emb j)) *
      Matrix.diagonal (fun j ↦ Real.sqrt (svd.s (emb j))))

/-- Definitional expansion of `spectralInit`. -/
theorem spectralInit_def (h₁ : r ≤ n₁) (h₂ : r ≤ n₂)
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ) :
    spectralInit h₁ h₂ A y =
      let svd := Matrix.canonicalThinSVD ((1 / (m : ℝ)) • Matrix.matrixRIPAdjoint A y)
      let emb : Fin r → Fin (min n₁ n₂) := Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩)
      ((Matrix.of fun i j ↦ svd.U i (emb j)) *
          Matrix.diagonal (fun j ↦ Real.sqrt (svd.s (emb j))),
       (Matrix.of fun i j ↦ svd.V i (emb j)) *
          Matrix.diagonal (fun j ↦ Real.sqrt (svd.s (emb j)))) := by
  rfl

/-- One unregularized gradient descent step for matrix sensing (`subeq:gd_sensing`):
$X_{t+1} = X_t - \frac{\eta}{\|Y_0\|^2} [\mathcal{A}^*(\mathcal{A}(X_t Y_t^\top) - y)] Y_t$ and
$Y_{t+1} = Y_t - \frac{\eta}{\|X_0\|^2} [\mathcal{A}^*(\mathcal{A}(X_t Y_t^\top) - y)]^\top X_t$. -/
noncomputable def sensingGDStep (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ)
    (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ) (η : ℝ)
    (Z : Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ) :
    Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ :=
  let res := Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A (Z.1 * Z.2ᵀ) - y)
  (Z.1 - (η / Matrix.spectralNorm Y₀ ^ 2) • (res * Z.2),
   Z.2 - (η / Matrix.spectralNorm X₀ ^ 2) • (resᵀ * Z.1))

/-- Definitional expansion of `sensingGDStep`. -/
theorem sensingGDStep_def (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ)
    (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ) (η : ℝ)
    (Z : Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ) :
    sensingGDStep A y X₀ Y₀ η Z =
      let res := Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A (Z.1 * Z.2ᵀ) - y)
      (Z.1 - (η / Matrix.spectralNorm Y₀ ^ 2) • (res * Z.2),
       Z.2 - (η / Matrix.spectralNorm X₀ ^ 2) • (resᵀ * Z.1)) := by
  rfl

/-- `t`-th iterate `(X_t, Y_t)` of unregularized gradient descent (`subeq:gd_sensing`) starting from
`(X₀, Y₀)` with step size `η`. -/
noncomputable def sensingGDIter (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ)
    (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ) (η : ℝ) :
    ℕ → Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ
  | 0 => (X₀, Y₀)
  | t + 1 => sensingGDStep A y X₀ Y₀ η (sensingGDIter A y X₀ Y₀ η t)

/-- Base case of `sensingGDIter`. -/
@[simp]
theorem sensingGDIter_zero (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ)
    (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ) (η : ℝ) :
    sensingGDIter A y X₀ Y₀ η 0 = (X₀, Y₀) := by
  rfl

/-- Recursive step of `sensingGDIter`. -/
@[simp]
theorem sensingGDIter_succ (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ)
    (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ) (η : ℝ) (t : ℕ) :
    sensingGDIter A y X₀ Y₀ η (t + 1) =
      sensingGDStep A y X₀ Y₀ η (sensingGDIter A y X₀ Y₀ η t) := by
  rfl

/-- Idealized $\sigma_{\max}$-normalized gradient descent step for matrix sensing
(`eq:sensing-gd-update`). -/
noncomputable def sensingNormGDStep (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ)
    (sigmaMax η : ℝ) (Z : Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ) :
    Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ :=
  let res := Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A (Z.1 * Z.2ᵀ) - y)
  (Z.1 - (η / sigmaMax) • (res * Z.2),
   Z.2 - (η / sigmaMax) • (resᵀ * Z.1))

/-- Definitional expansion of `sensingNormGDStep`. -/
theorem sensingNormGDStep_def (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ)
    (sigmaMax η : ℝ) (Z : Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ) :
    sensingNormGDStep A y sigmaMax η Z =
      let res := Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A (Z.1 * Z.2ᵀ) - y)
      (Z.1 - (η / sigmaMax) • (res * Z.2),
       Z.2 - (η / sigmaMax) • (resᵀ * Z.1)) := by
  rfl

/-- `t`-th iterate of $\sigma_{\max}$-normalized gradient descent for matrix sensing. -/
noncomputable def sensingNormGDIter (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ)
    (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ)
    (sigmaMax η : ℝ) : ℕ → Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ
  | 0 => (X₀, Y₀)
  | t + 1 => sensingNormGDStep A y sigmaMax η (sensingNormGDIter A y X₀ Y₀ sigmaMax η t)

/-- Base case of `sensingNormGDIter`. -/
@[simp]
theorem sensingNormGDIter_zero (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ)
    (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ) (sigmaMax η : ℝ) :
    sensingNormGDIter A y X₀ Y₀ sigmaMax η 0 = (X₀, Y₀) := by
  rfl

/-- Recursive step of `sensingNormGDIter`. -/
@[simp]
theorem sensingNormGDIter_succ (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ)
    (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ)
    (sigmaMax η : ℝ) (t : ℕ) :
    sensingNormGDIter A y X₀ Y₀ sigmaMax η (t + 1) =
      sensingNormGDStep A y sigmaMax η (sensingNormGDIter A y X₀ Y₀ sigmaMax η t) := by
  rfl

/-- Warm-up matrix factorization objective
$f_{\mathrm{MF}}(X, Y) = \frac{1}{2} \|X Y^\top - M_\star\|_{\mathrm{F}}^2$ (`eq:loss-mf`). -/
noncomputable def mfLoss (Mstar : Matrix (Fin n₁) (Fin n₂) ℝ)
    (X : Matrix (Fin n₁) (Fin r) ℝ) (Y : Matrix (Fin n₂) (Fin r) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖X * Yᵀ - Mstar‖ ^ 2

/-- Definitional expansion of `mfLoss`. -/
theorem mfLoss_def (Mstar : Matrix (Fin n₁) (Fin n₂) ℝ)
    (X : Matrix (Fin n₁) (Fin r) ℝ) (Y : Matrix (Fin n₂) (Fin r) ℝ) :
    mfLoss Mstar X Y = (1 / 2 : ℝ) * ‖X * Yᵀ - Mstar‖ ^ 2 := by
  rfl

/-- One unregularized gradient descent step for matrix factorization (`eq:gd-update`). -/
noncomputable def mfGDStep (Mstar : Matrix (Fin n₁) (Fin n₂) ℝ) (sigmaMax η : ℝ)
    (Z : Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ) :
    Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ :=
  (Z.1 - (η / sigmaMax) • ((Z.1 * Z.2ᵀ - Mstar) * Z.2),
   Z.2 - (η / sigmaMax) • ((Z.1 * Z.2ᵀ - Mstar)ᵀ * Z.1))

/-- Definitional expansion of `mfGDStep`. -/
theorem mfGDStep_def (Mstar : Matrix (Fin n₁) (Fin n₂) ℝ) (sigmaMax η : ℝ)
    (Z : Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ) :
    mfGDStep Mstar sigmaMax η Z =
      (Z.1 - (η / sigmaMax) • ((Z.1 * Z.2ᵀ - Mstar) * Z.2),
       Z.2 - (η / sigmaMax) • ((Z.1 * Z.2ᵀ - Mstar)ᵀ * Z.1)) := by
  rfl

/-- `t`-th iterate of unregularized gradient descent for matrix factorization. -/
noncomputable def mfGDIter (Mstar : Matrix (Fin n₁) (Fin n₂) ℝ)
    (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ)
    (sigmaMax η : ℝ) : ℕ → Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ
  | 0 => (X₀, Y₀)
  | t + 1 => mfGDStep Mstar sigmaMax η (mfGDIter Mstar X₀ Y₀ sigmaMax η t)

/-- Base case of `mfGDIter`. -/
@[simp]
theorem mfGDIter_zero (Mstar : Matrix (Fin n₁) (Fin n₂) ℝ)
    (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ) (sigmaMax η : ℝ) :
    mfGDIter Mstar X₀ Y₀ sigmaMax η 0 = (X₀, Y₀) := by
  rfl

/-- Recursive step of `mfGDIter`. -/
@[simp]
theorem mfGDIter_succ (Mstar : Matrix (Fin n₁) (Fin n₂) ℝ)
    (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ)
    (sigmaMax η : ℝ) (t : ℕ) :
    mfGDIter Mstar X₀ Y₀ sigmaMax η (t + 1) =
      mfGDStep Mstar sigmaMax η (mfGDIter Mstar X₀ Y₀ sigmaMax η t) := by
  rfl

end AlgorithmsAndObjectives

end Papers.arxiv_2101_05113
