module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adem Kaya, "Multigrid as an exact solver",
   arXiv:2101.12005 (v1), https://arxiv.org/abs/2101.12005. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import «Papers».arxiv_2101_12005.IntergridSpectrum

/-!
# Spectrum of the Two-Grid Iteration Matrix, Optimal Weights, and Error Equation

Derives the explicit eigenvectors and eigenvalues of the two-grid iteration matrix `R^{TG}`,
analyses single-step (`ω = 2 / 3`, spectral radius `1 / 3`) and two-step (`(ω₁, ω₂) = (1, 1 / 2)`,
all eigenvalues zero) weighted-Jacobi smoothing, proves the trigonometric identity
`3(sin⁴ x + cos⁴ x) - 2(sin⁶ x + cos⁶ x) = 1`, and establishes the modal error expansion after `m`
iterations.

## Main declarations

- `Papers.arxiv_2101_12005.mulVec_amgErrorPropagation_fineSineMode_low`,
  `Papers.arxiv_2101_12005.mulVec_amgErrorPropagation_fineSineMode_high`,
  `Papers.arxiv_2101_12005.mulVec_amgErrorPropagation_fineSineMode_mid`: action of the
  Galerkin coarse-grid correction `I - I_{2h}^h (A^{2h})⁻¹ I_h^{2h} A^h` on fine sine modes.
- `Papers.arxiv_2101_12005.twoGridCoeffOne_eq_one`,
  `Papers.arxiv_2101_12005.twoGrid_coeff_quadratic`,
  `Papers.arxiv_2101_12005.mulVec_twoGridMatrix_twoGridEigenvector`,
  `Papers.arxiv_2101_12005.twoGridEigenvectorReduced_eq`,
  `Papers.arxiv_2101_12005.mulVec_twoGridMatrix_twoGridEigenvectorReduced`: explicit eigenpairs
  `(b_k, λ_k(R^{TG}))` of the two-grid iteration matrix `R^{TG}`.
- `Papers.arxiv_2101_12005.twoGridEig_oneStep`,
  `Papers.arxiv_2101_12005.sin_pow_four_add_cos_pow_four_bounds`,
  `Papers.arxiv_2101_12005.optimal_oneStep_weight`,
  `Papers.arxiv_2101_12005.abs_twoGridEig_oneStep_two_thirds_le`: single-step weighted-Jacobi
  spectrum and optimal weight `ω = 2 / 3` giving `|λ_k(R^{TG})| ≤ 1 / 3`.
- `Papers.arxiv_2101_12005.twoGridEig_twoStep`,
  `Papers.arxiv_2101_12005.sin_pow_four_cos_pow_four_sin_pow_six_cos_pow_six_id`,
  `Papers.arxiv_2101_12005.twoGridEig_twoStep_two_thirds`,
  `Papers.arxiv_2101_12005.twoGridEig_twoStep_exact_weights`,
  `Papers.arxiv_2101_12005.twoGridMatrix_exact_weights_sq_eq_zero`: two-step weighted-Jacobi
  spectrum, the trigonometric lemma (``), and exact-solver annihilation for
  `(ω₁, ω₂) = (1, 1 / 2)`.
- `Papers.arxiv_2101_12005.error_expansion_iter`: Section 4 modal error equation after `m ≥ 1`
  two-grid iterations.

## Source correspondence

- `manuscript.tex` (`arXiv:2101.12005v1`):
  - Section 3 (``, ``,
    ``, ``,
    ``, ``, ``):
    `twoGridCoeffOne_eq_one`, `twoGrid_coeff_quadratic`, `mulVec_twoGridMatrix_twoGridEigenvector`,
    `mulVec_twoGridMatrix_twoGridEigenvectorReduced`, `twoGridEig_oneStep`,
    `optimal_oneStep_weight`, `twoGridEig_twoStep`,
    `sin_pow_four_cos_pow_four_sin_pow_six_cos_pow_six_id`,
    `twoGridEig_twoStep_two_thirds`, `twoGridEig_twoStep_exact_weights`,
    `twoGridMatrix_exact_weights_sq_eq_zero`.
  - Section 4 (`The error equation`): `error_expansion_iter`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2101_12005

/-! ### 1. Coarse-Grid Error Propagator on Fine Sine Modes -/

private lemma coarseStiffness_inv_mulVec_coarseSineMode (p : ℕ) (k : Fin p) :
    (coarseStiffness p)⁻¹ *ᵥ coarseSineMode p k = (coarseEig p k)⁻¹ • coarseSineMode p k := by
  have hmul : coarseStiffness p *ᵥ ((coarseEig p k)⁻¹ • coarseSineMode p k) =
      coarseSineMode p k := by
    rw [Matrix.mulVec_smul, mulVec_coarseStiffness_coarseSineMode, smul_smul,
      inv_mul_cancel₀ (ne_of_gt (coarseEig_pos p k)), one_smul]
  have hdet : IsUnit (coarseStiffness p).det :=
    (Matrix.isUnit_iff_isUnit_det (coarseStiffness p)).mp (isUnit_coarseStiffness p)
  calc (coarseStiffness p)⁻¹ *ᵥ coarseSineMode p k
      = (coarseStiffness p)⁻¹ *ᵥ
          (coarseStiffness p *ᵥ ((coarseEig p k)⁻¹ • coarseSineMode p k)) := by rw [hmul]
    _ = ((coarseStiffness p)⁻¹ * coarseStiffness p) *ᵥ
          ((coarseEig p k)⁻¹ • coarseSineMode p k) :=
        Matrix.mulVec_mulVec ((coarseEig p k)⁻¹ • coarseSineMode p k)
          (coarseStiffness p)⁻¹ (coarseStiffness p)
    _ = (coarseEig p k)⁻¹ • coarseSineMode p k := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Coarse-grid error propagator `I - I_{2h}^h (A^{2h})⁻¹ I_h^{2h} A^h` on a low-frequency mode
`v_k^h` (`1 ≤ k ≤ (n - 3) / 2`, `k : Fin p`). -/
theorem mulVec_amgErrorPropagation_fineSineMode_low (p : ℕ) (k : Fin p) :
    let kf : Fin (2 * p + 1) := ⟨k.1, by omega⟩
    Matrix.amgErrorPropagation (restriction1D p) (fineStiffness p) (prolongation1D p) *ᵥ
        fineSineMode p kf =
      (1 - 2 * Real.cos (modeAngle p kf) ^ 4 * fineEig p kf / coarseEig p k) •
          fineSineMode p kf +
        (2 * Real.sin (modeAngle p kf) ^ 2 * Real.cos (modeAngle p kf) ^ 2 * fineEig p kf /
          coarseEig p k) • fineSineMode p (compMode p kf) := by
  intro kf
  rw [Matrix.amgErrorPropagation_def, Matrix.amgCoarseCorrection_def, ← coarseStiffness_def,
    Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, mulVec_fineStiffness_fineSineMode, Matrix.mulVec_smul,
    mulVec_restriction1D_fineSineMode_low p k, smul_smul, Matrix.mulVec_smul,
    coarseStiffness_inv_mulVec_coarseSineMode, smul_smul, Matrix.mulVec_smul,
    mulVec_prolongation1D_coarseSineMode p k, smul_sub, smul_smul, smul_smul, sub_sub_eq_add_sub,
    sub_eq_add_neg, ← neg_smul, add_right_comm (fineSineMode p kf)]
  conv_lhs =>
    arg 1
    arg 1
    rw [← one_smul ℝ (fineSineMode p kf)]
  rw [← add_smul]
  congr 1
  · congr 1
    dsimp only [kf]
    ring
  · congr 1
    dsimp only [kf]
    ring

/-- Coarse-grid error propagator `I - I_{2h}^h (A^{2h})⁻¹ I_h^{2h} A^h` on a complementary
high-frequency mode `v_{n-1-k}^h` (`1 ≤ k ≤ (n - 3) / 2`, `k : Fin p`). -/
theorem mulVec_amgErrorPropagation_fineSineMode_high (p : ℕ) (k : Fin p) :
    let kf : Fin (2 * p + 1) := ⟨k.1, by omega⟩
    Matrix.amgErrorPropagation (restriction1D p) (fineStiffness p) (prolongation1D p) *ᵥ
        fineSineMode p (compMode p kf) =
      (2 * Real.sin (modeAngle p kf) ^ 2 * Real.cos (modeAngle p kf) ^ 2 *
          fineEig p (compMode p kf) / coarseEig p k) • fineSineMode p kf +
        (1 - 2 * Real.sin (modeAngle p kf) ^ 4 * fineEig p (compMode p kf) / coarseEig p k) •
          fineSineMode p (compMode p kf) := by
  intro kf
  rw [Matrix.amgErrorPropagation_def, Matrix.amgCoarseCorrection_def, ← coarseStiffness_def,
    Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, mulVec_fineStiffness_fineSineMode, Matrix.mulVec_smul,
    mulVec_restriction1D_fineSineMode_high p k, smul_smul, Matrix.mulVec_smul,
    coarseStiffness_inv_mulVec_coarseSineMode, smul_smul, Matrix.mulVec_smul,
    mulVec_prolongation1D_coarseSineMode p k, smul_sub, smul_smul, smul_smul, sub_sub_eq_add_sub,
    sub_eq_add_neg, ← neg_smul, add_right_comm]
  conv_lhs =>
    arg 1
    arg 1
    rw [← one_smul ℝ (fineSineMode p (compMode p kf))]
  rw [add_right_comm, ← add_smul]
  apply Eq.trans (add_comm _ _)
  congr 1
  · congr 1
    dsimp only [kf]
    ring
  · congr 1
    dsimp only [kf]
    ring

/-- Coarse-grid error propagator fixes the middle mode `v_{(n-1)/2}^h` (`k.1 = p`). -/
theorem mulVec_amgErrorPropagation_fineSineMode_mid (p : ℕ) :
    Matrix.amgErrorPropagation (restriction1D p) (fineStiffness p) (prolongation1D p) *ᵥ
        fineSineMode p ⟨p, by omega⟩ =
      fineSineMode p ⟨p, by omega⟩ := by
  rw [Matrix.amgErrorPropagation_def, Matrix.amgCoarseCorrection_def, ← coarseStiffness_def,
    Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, mulVec_fineStiffness_fineSineMode, Matrix.mulVec_smul,
    mulVec_restriction1D_fineSineMode_mid, smul_zero, Matrix.mulVec_zero, Matrix.mulVec_zero,
    sub_zero]

/-! ### 2. Two-Grid Eigenvector Quadratic Equation and Explicit Spectrum -/

private lemma sin_modeAngle_pos (p : ℕ) (k : Fin (2 * p + 1)) : 0 < Real.sin (modeAngle p k) := by
  have hpos : 0 < modeAngle p k := by
    rw [modeAngle_def]
    positivity
  have hlt : modeAngle p k < Real.pi := by
    rw [modeAngle_def, div_lt_iff₀ (by positivity)]
    have hk : (k.1 : ℝ) + 1 < (2 * p + 1 : ℕ) + 1 := by
      exact_mod_cast Nat.succ_lt_succ k.isLt
    nlinarith [Real.pi_pos]
  exact Real.sin_pos_of_pos_of_lt_pi hpos hlt

private lemma cos_modeAngle_pos (p : ℕ) (k : Fin (2 * p + 1)) : 0 < Real.cos (modeAngle p k) := by
  rw [← sin_modeAngle_compMode]
  exact sin_modeAngle_pos p (compMode p k)

/-- **First root `c₁ = 1`**: substituting `λ_k(A^h) = (4 / h²) sin²(k π h / 2)` and
`λ_{n-1-k}(A^h) = (4 / h²) cos²(k π h / 2)` into `c₁` gives `c₁ = 1`. -/
theorem twoGridCoeffOne_eq_one (p : ℕ) (k : Fin (2 * p + 1)) :
    twoGridCoeffOne p k = 1 := by
  rw [twoGridCoeffOne_def, fineEig_eq_four_div_sq_mul_sin_sq, fineEig_compMode]
  have hs : Real.sin (modeAngle p k) ≠ 0 := ne_of_gt (sin_modeAngle_pos p k)
  have hc : Real.cos (modeAngle p k) ≠ 0 := ne_of_gt (cos_modeAngle_pos p k)
  have hh : gridSpacing p ≠ 0 := gridSpacing_ne_zero p
  field_simp

/-- Action of `R^{TG}` on a coupled pair `v_k^h + c v_{n-1-k}^h` for `1 ≤ k ≤ (n - 3) / 2`
(`k : Fin p`). -/
theorem mulVec_twoGridMatrix_coupled_pair (p : ℕ) (ωs : List ℝ) (k : Fin p) (c : ℝ) :
    let kf : Fin (2 * p + 1) := ⟨k.1, by omega⟩
    let θ := modeAngle p kf
    let μ₁ := weightedJacobiSmootherEig p ωs kf
    let μ₂ := weightedJacobiSmootherEig p ωs (compMode p kf)
    twoGridMatrix p ωs *ᵥ (fineSineMode p kf + c • fineSineMode p (compMode p kf)) =
      (μ₁ - 2 * Real.cos θ ^ 4 * fineEig p kf * μ₁ / coarseEig p k +
          c * (2 * Real.sin θ ^ 2 * Real.cos θ ^ 2 * fineEig p (compMode p kf) * μ₂ /
            coarseEig p k)) • fineSineMode p kf +
        (c * (μ₂ - 2 * Real.sin θ ^ 4 * fineEig p (compMode p kf) * μ₂ / coarseEig p k) +
          2 * Real.sin θ ^ 2 * Real.cos θ ^ 2 * fineEig p kf * μ₁ / coarseEig p k) •
            fineSineMode p (compMode p kf) := by
  intro kf θ μ₁ μ₂
  rw [twoGridMatrix_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
    mulVec_weightedJacobiSmoother_fineSineMode, mulVec_weightedJacobiSmoother_fineSineMode,
    smul_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    mulVec_amgErrorPropagation_fineSineMode_low p k,
    mulVec_amgErrorPropagation_fineSineMode_high p k]
  simp only [smul_add, smul_smul]
  rw [add_add_add_comm, ← add_smul, ← add_smul]
  congr 1
  · congr 1
    dsimp only [θ, μ₁, μ₂, kf]
    ring
  · congr 1
    dsimp only [θ, μ₁, μ₂, kf]
    ring

/-- **Quadratic equation for the eigenvector coupling coefficient `c`** (Section 3, eq. for `c`):
`c = 1` and `c = -(sin²(k π h / 2) λ_k(S_J^m)) / (cos²(k π h / 2) λ_{n-1-k}(S_J^m))` are the two
roots of `c² (2 sin² θ cos² θ λ_{n-1-k}(A^h) λ_{n-1-k}(S_J^m)) +
c (2 sin⁴ θ λ_{n-1-k}(A^h) λ_k(S_J^m) - 2 cos⁴ θ λ_k(A^h) λ_{n-1-k}(S_J^m)) -
2 sin² θ cos² θ λ_k(A^h) λ_k(S_J^m) = 0`. -/
theorem twoGrid_coeff_quadratic (p : ℕ) (ωs : List ℝ) (k : Fin p) :
    let kf : Fin (2 * p + 1) := ⟨k.1, by omega⟩
    let θ := modeAngle p kf
    let μ₁ := weightedJacobiSmootherEig p ωs kf
    let μ₂ := weightedJacobiSmootherEig p ωs (compMode p kf)
    let qa := 2 * Real.sin θ ^ 2 * Real.cos θ ^ 2 * fineEig p (compMode p kf) * μ₂
    let qb := 2 * Real.sin θ ^ 4 * fineEig p (compMode p kf) * μ₁ -
      2 * Real.cos θ ^ 4 * fineEig p kf * μ₂
    let qc := -(2 * Real.sin θ ^ 2 * Real.cos θ ^ 2 * fineEig p kf * μ₁)
    (qa * (twoGridCoeffOne p kf) ^ 2 + qb * twoGridCoeffOne p kf + qc = 0) ∧
    (μ₂ ≠ 0 → qa * (twoGridCoeffTwo p ωs kf) ^ 2 + qb * twoGridCoeffTwo p ωs kf + qc = 0) := by
  intro kf θ μ₁ μ₂ qa qb qc
  have hs : Real.sin θ ≠ 0 := ne_of_gt (sin_modeAngle_pos p kf)
  have hc : Real.cos θ ≠ 0 := ne_of_gt (cos_modeAngle_pos p kf)
  have hh : gridSpacing p ≠ 0 := gridSpacing_ne_zero p
  refine ⟨?_, fun hμ₂ ↦ ?_⟩
  · simp only [qa, qb, qc, θ, kf, twoGridCoeffOne_eq_one,
      fineEig_eq_four_div_sq_mul_sin_sq, sin_modeAngle_compMode]
    ring
  · have hμ₂' : weightedJacobiSmootherEig p ωs (compMode p kf) ≠ 0 := hμ₂
    have hc2 : Real.cos (modeAngle p kf) ^ 2 ≠ 0 := pow_ne_zero 2 hc
    have hden1 : Real.cos (modeAngle p kf) ^ 2 *
        weightedJacobiSmootherEig p ωs (compMode p kf) ≠ 0 := mul_ne_zero hc2 hμ₂'
    have hden2 : (Real.cos (modeAngle p kf) ^ 2 *
        weightedJacobiSmootherEig p ωs (compMode p kf)) ^ 2 ≠ 0 := pow_ne_zero 2 hden1
    have hden1' : Real.cos (modeAngle p ⟨k.1, by omega⟩) ^ 2 *
        weightedJacobiSmootherEig p ωs (compMode p ⟨k.1, by omega⟩) ≠ 0 := hden1
    have hden3' : Real.cos (modeAngle p ⟨k.1, by omega⟩) ^ 2 *
        weightedJacobiSmootherEig p ωs (compMode p ⟨k.1, by omega⟩) *
        (Real.cos (modeAngle p ⟨k.1, by omega⟩) ^ 2 *
          weightedJacobiSmootherEig p ωs (compMode p ⟨k.1, by omega⟩)) *
        (Real.cos (modeAngle p ⟨k.1, by omega⟩) ^ 2 *
          weightedJacobiSmootherEig p ωs (compMode p ⟨k.1, by omega⟩)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hden1' hden1') hden1'
    simp only [qa, qb, qc, twoGridCoeffTwo_def, θ, μ₁, μ₂, kf]
    rw [neg_sq, div_pow, mul_div, mul_neg, mul_div,
      pow_two (Real.cos (modeAngle p ⟨k.1, by omega⟩) ^ 2 *
        weightedJacobiSmootherEig p ωs (compMode p ⟨k.1, by omega⟩)),
      ← neg_div, div_add_div _ _ (mul_ne_zero hden1' hden1') hden1',
      div_add' _ _ _ hden3', div_eq_zero_iff]
    left
    ring

/-- **Null-mode action without division**: for every high-frequency mode `p < k.1`, the
denominator-cleared combination
`λ_{n-1-k}(S_J^m) cos²(k π h / 2) v_k^h - λ_k(S_J^m) sin²(k π h / 2) v_{n-1-k}^h` lies in the
kernel of `R^{TG}` unconditionally (even when `λ_{n-1-k}(S_J^m) = 0`). -/
theorem mulVec_twoGridMatrix_null_mode (p : ℕ) (ωs : List ℝ) (k : Fin (2 * p + 1))
    (hk : p < k.1) :
    twoGridMatrix p ωs *ᵥ
      ((weightedJacobiSmootherEig p ωs (compMode p k) * Real.cos (modeAngle p k) ^ 2) •
          fineSineMode p k -
        (weightedJacobiSmootherEig p ωs k * Real.sin (modeAngle p k) ^ 2) •
          fineSineMode p (compMode p k)) = 0 := by
  let k' : Fin p := ⟨2 * p - k.1, by omega⟩
  have hk'_eq : (⟨k'.1, by omega⟩ : Fin (2 * p + 1)) = compMode p k :=
    Fin.ext (by rw [val_compMode])
  have hk_eq : compMode p ⟨k'.1, by omega⟩ = k := by
    rw [hk'_eq, compMode_compMode]
  have hcos_eq : Real.cos (modeAngle p k) = Real.sin (modeAngle p ⟨k'.1, by omega⟩) := by
    rw [hk'_eq, sin_modeAngle_compMode]
  have hsin_eq : Real.sin (modeAngle p k) = Real.cos (modeAngle p ⟨k'.1, by omega⟩) := by
    rw [hk'_eq, cos_modeAngle_compMode]
  have hce : coarseEig p k' ≠ 0 := ne_of_gt (coarseEig_pos p k')
  rw [twoGridMatrix_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_smul, mulVec_weightedJacobiSmoother_fineSineMode,
    mulVec_weightedJacobiSmoother_fineSineMode, smul_smul, smul_smul]
  conv_lhs =>
    arg 2
    arg 2
    rw [← hk'_eq]
  conv_lhs =>
    arg 2
    arg 1
    rw [← hk_eq]
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
    mulVec_amgErrorPropagation_fineSineMode_high p k',
    mulVec_amgErrorPropagation_fineSineMode_low p k']
  simp only [hk'_eq, compMode_compMode, hcos_eq, hsin_eq]
  simp only [smul_add, smul_smul]
  rw [sub_eq_add_neg, neg_add, add_add_add_comm]
  simp only [← neg_smul, ← add_smul]
  have h1 :
      weightedJacobiSmootherEig p ωs (compMode p k) *
          Real.sin (modeAngle p (compMode p k)) ^ 2 *
          weightedJacobiSmootherEig p ωs k *
          (2 * Real.sin (modeAngle p (compMode p k)) ^ 2 *
            Real.cos (modeAngle p (compMode p k)) ^ 2 *
            fineEig p k / coarseEig p k') +
        -(weightedJacobiSmootherEig p ωs k * Real.cos (modeAngle p (compMode p k)) ^ 2 *
            weightedJacobiSmootherEig p ωs (compMode p k) *
            (1 - 2 * Real.cos (modeAngle p (compMode p k)) ^ 4 *
              fineEig p (compMode p k) / coarseEig p k')) =
      (weightedJacobiSmootherEig p ωs k * weightedJacobiSmootherEig p ωs (compMode p k) *
        Real.cos (modeAngle p (compMode p k)) ^ 2 / coarseEig p k') *
        (2 * fineEig p (compMode p k) * Real.cos (modeAngle p (compMode p k)) ^ 4 +
          2 * fineEig p k * Real.sin (modeAngle p (compMode p k)) ^ 4 - coarseEig p k') := by
    field_simp
    ring
  have h2 :
      weightedJacobiSmootherEig p ωs (compMode p k) *
          Real.sin (modeAngle p (compMode p k)) ^ 2 *
          weightedJacobiSmootherEig p ωs k *
          (1 - 2 * Real.sin (modeAngle p (compMode p k)) ^ 4 *
            fineEig p k / coarseEig p k') +
        -(weightedJacobiSmootherEig p ωs k * Real.cos (modeAngle p (compMode p k)) ^ 2 *
            weightedJacobiSmootherEig p ωs (compMode p k) *
            (2 * Real.sin (modeAngle p (compMode p k)) ^ 2 *
              Real.cos (modeAngle p (compMode p k)) ^ 2 *
              fineEig p (compMode p k) / coarseEig p k')) =
      (weightedJacobiSmootherEig p ωs k * weightedJacobiSmootherEig p ωs (compMode p k) *
        Real.sin (modeAngle p (compMode p k)) ^ 2 / coarseEig p k') *
        (coarseEig p k' -
          (2 * fineEig p (compMode p k) * Real.cos (modeAngle p (compMode p k)) ^ 4 +
            2 * fineEig p k * Real.sin (modeAngle p (compMode p k)) ^ 4)) := by
    field_simp
    ring
  have hce_expand : coarseEig p k' =
      2 * fineEig p (compMode p k) * Real.cos (modeAngle p (compMode p k)) ^ 4 +
        2 * fineEig p k * Real.sin (modeAngle p (compMode p k)) ^ 4 := by
    rw [coarseEig_def]
    dsimp only
    rw [hk'_eq, compMode_compMode]
  rw [h1, h2]
  simp only [hce_expand, sub_self, mul_zero, zero_smul, add_zero]

/-- **Complete eigenpair theorem for the two-grid iteration matrix `R^{TG}`**:
for every `k = 1, …, n - 2`, `R^{TG} b_k = λ_k(R^{TG}) b_k`, where `b_k = v_k + c₁ v_{n-1-k}`
(`c₁ = 1`) with `λ_k(R^{TG}) = λ_k(S_J^m) sin²(k π h / 2) + λ_{n-1-k}(S_J^m) cos²(k π h / 2)` for
`1 ≤ k ≤ (n - 1) / 2`, and `b_k = v_k + c₂ v_{n-1-k}` with `λ_k(R^{TG}) = 0` for
`(n - 1) / 2 < k ≤ n - 2`. -/
theorem mulVec_twoGridMatrix_twoGridEigenvector (p : ℕ) (ωs : List ℝ) (k : Fin (2 * p + 1))
    (hdenom : p < k.1 → weightedJacobiSmootherEig p ωs (compMode p k) ≠ 0) :
    twoGridMatrix p ωs *ᵥ twoGridEigenvector p ωs k =
      twoGridEig p ωs k • twoGridEigenvector p ωs k := by
  rw [twoGridEigenvector_def, twoGridEig_def]
  split_ifs with hk
  · rw [twoGridCoeffOne_eq_one, one_smul]
    by_cases hlt : k.1 < p
    · let kl : Fin p := ⟨k.1, hlt⟩
      have hkl_eq : (⟨kl.1, by omega⟩ : Fin (2 * p + 1)) = k := Fin.ext rfl
      have hce : coarseEig p kl ≠ 0 := ne_of_gt (coarseEig_pos p kl)
      have hpair := mulVec_twoGridMatrix_coupled_pair p ωs kl 1
      dsimp only at hpair
      rw [hkl_eq, one_smul, one_mul, one_mul] at hpair
      rw [hpair, smul_add]
      have hce_expand : coarseEig p kl =
          2 * fineEig p k * Real.cos (modeAngle p k) ^ 4 +
            2 * fineEig p (compMode p k) * Real.sin (modeAngle p k) ^ 4 := by
        rw [coarseEig_def, hkl_eq]
      have hrel_eig : fineEig p (compMode p k) * Real.sin (modeAngle p k) ^ 2 =
          fineEig p k * Real.cos (modeAngle p k) ^ 2 := by
        rw [fineEig_eq_four_div_sq_mul_sin_sq, fineEig_eq_four_div_sq_mul_sin_sq,
          sin_modeAngle_compMode]
        ring
      have hcoeff :
          weightedJacobiSmootherEig p ωs k -
              2 * Real.cos (modeAngle p k) ^ 4 * fineEig p k *
                weightedJacobiSmootherEig p ωs k / coarseEig p kl +
            2 * Real.sin (modeAngle p k) ^ 2 * Real.cos (modeAngle p k) ^ 2 *
              fineEig p (compMode p k) * weightedJacobiSmootherEig p ωs (compMode p k) /
              coarseEig p kl =
          weightedJacobiSmootherEig p ωs k * Real.sin (modeAngle p k) ^ 2 +
            weightedJacobiSmootherEig p ωs (compMode p k) * Real.cos (modeAngle p k) ^ 2 := by
        rw [hce_expand]
        have hden : 2 * fineEig p k * Real.cos (modeAngle p k) ^ 4 +
            2 * fineEig p (compMode p k) * Real.sin (modeAngle p k) ^ 4 ≠ 0 := by
          rw [← hce_expand]; exact hce
        have hpyth := Real.sin_sq_add_cos_sq (modeAngle p k)
        rw [sub_div' hden, ← add_div, div_eq_iff hden]
        linear_combination
          2 * (weightedJacobiSmootherEig p ωs k * Real.sin (modeAngle p k) ^ 2 +
            weightedJacobiSmootherEig p ωs (compMode p k) * Real.cos (modeAngle p k) ^ 2) *
          Real.cos (modeAngle p k) ^ 2 * hrel_eig -
          2 * (weightedJacobiSmootherEig p ωs k * Real.sin (modeAngle p k) ^ 2 +
            weightedJacobiSmootherEig p ωs (compMode p k) * Real.cos (modeAngle p k) ^ 2) *
          Real.sin (modeAngle p k) ^ 2 * fineEig p (compMode p k) * hpyth
      have hcoeff2 :
          weightedJacobiSmootherEig p ωs (compMode p k) -
              2 * Real.sin (modeAngle p k) ^ 4 * fineEig p (compMode p k) *
                weightedJacobiSmootherEig p ωs (compMode p k) / coarseEig p kl +
            2 * Real.sin (modeAngle p k) ^ 2 * Real.cos (modeAngle p k) ^ 2 * fineEig p k *
              weightedJacobiSmootherEig p ωs k / coarseEig p kl =
          weightedJacobiSmootherEig p ωs k * Real.sin (modeAngle p k) ^ 2 +
            weightedJacobiSmootherEig p ωs (compMode p k) * Real.cos (modeAngle p k) ^ 2 := by
        rw [hce_expand]
        have hden : 2 * fineEig p k * Real.cos (modeAngle p k) ^ 4 +
            2 * fineEig p (compMode p k) * Real.sin (modeAngle p k) ^ 4 ≠ 0 := by
          rw [← hce_expand]; exact hce
        have hpyth := Real.sin_sq_add_cos_sq (modeAngle p k)
        rw [sub_div' hden, ← add_div, div_eq_iff hden]
        linear_combination
          -2 * (weightedJacobiSmootherEig p ωs k * Real.sin (modeAngle p k) ^ 2 +
            weightedJacobiSmootherEig p ωs (compMode p k) * Real.cos (modeAngle p k) ^ 2) *
          Real.sin (modeAngle p k) ^ 2 * hrel_eig -
          2 * (weightedJacobiSmootherEig p ωs k * Real.sin (modeAngle p k) ^ 2 +
            weightedJacobiSmootherEig p ωs (compMode p k) * Real.cos (modeAngle p k) ^ 2) *
          fineEig p k * Real.cos (modeAngle p k) ^ 2 * hpyth
      rw [hcoeff, hcoeff2]
    · have hkp : k.1 = p := Nat.le_antisymm hk (Nat.not_lt.mp hlt)
      have hk_eq : k = ⟨p, by omega⟩ := Fin.ext hkp
      rw [hk_eq]
      have hcomp_self : compMode p ⟨p, by omega⟩ = ⟨p, by omega⟩ :=
        Fin.ext (by rw [val_compMode]; omega)
      rw [hcomp_self, twoGridMatrix_def, ← Matrix.mulVec_mulVec, Matrix.mulVec_add,
        mulVec_weightedJacobiSmoother_fineSineMode, Matrix.mulVec_add, Matrix.mulVec_smul,
        mulVec_amgErrorPropagation_fineSineMode_mid, ← add_smul, smul_add, ← add_smul]
      refine congrArg (fun s : ℝ ↦ s • fineSineMode p ⟨p, by omega⟩) ?_
      have hpyth := Real.sin_sq_add_cos_sq (modeAngle p ⟨p, by omega⟩)
      calc weightedJacobiSmootherEig p ωs ⟨p, by omega⟩ +
              weightedJacobiSmootherEig p ωs ⟨p, by omega⟩
          = (weightedJacobiSmootherEig p ωs ⟨p, by omega⟩ +
              weightedJacobiSmootherEig p ωs ⟨p, by omega⟩) *
              (Real.sin (modeAngle p ⟨p, by omega⟩) ^ 2 +
                Real.cos (modeAngle p ⟨p, by omega⟩) ^ 2) := by rw [hpyth, mul_one]
        _ = (weightedJacobiSmootherEig p ωs ⟨p, by omega⟩ *
              Real.sin (modeAngle p ⟨p, by omega⟩) ^ 2 +
            weightedJacobiSmootherEig p ωs ⟨p, by omega⟩ *
              Real.cos (modeAngle p ⟨p, by omega⟩) ^ 2) +
            (weightedJacobiSmootherEig p ωs ⟨p, by omega⟩ *
              Real.sin (modeAngle p ⟨p, by omega⟩) ^ 2 +
            weightedJacobiSmootherEig p ωs ⟨p, by omega⟩ *
              Real.cos (modeAngle p ⟨p, by omega⟩) ^ 2) := by ring
  · have hlt : p < k.1 := Nat.not_le.mp hk
    have hμ₂ : weightedJacobiSmootherEig p ωs (compMode p k) ≠ 0 := hdenom hlt
    have hc : Real.cos (modeAngle p k) ≠ 0 := ne_of_gt (cos_modeAngle_pos p k)
    have hscale :
        weightedJacobiSmootherEig p ωs (compMode p k) * Real.cos (modeAngle p k) ^ 2 ≠ 0 :=
      mul_ne_zero hμ₂ (pow_ne_zero 2 hc)
    rw [zero_smul]
    have hnull := mulVec_twoGridMatrix_null_mode p ωs k hlt
    have hrel :
        (weightedJacobiSmootherEig p ωs (compMode p k) * Real.cos (modeAngle p k) ^ 2) •
          (fineSineMode p k + twoGridCoeffTwo p ωs k • fineSineMode p (compMode p k)) =
        (weightedJacobiSmootherEig p ωs (compMode p k) * Real.cos (modeAngle p k) ^ 2) •
            fineSineMode p k -
          (weightedJacobiSmootherEig p ωs k * Real.sin (modeAngle p k) ^ 2) •
            fineSineMode p (compMode p k) := by
      rw [smul_add, smul_smul, twoGridCoeffTwo_def, sub_eq_add_neg, ← neg_smul]
      congr 2
      field_simp
    have hsmul_zero :
        (weightedJacobiSmootherEig p ωs (compMode p k) * Real.cos (modeAngle p k) ^ 2) •
          (twoGridMatrix p ωs *ᵥ
            (fineSineMode p k + twoGridCoeffTwo p ωs k • fineSineMode p (compMode p k))) = 0 := by
      rw [← Matrix.mulVec_smul, hrel, hnull]
    exact (smul_eq_zero.mp hsmul_zero).resolve_left hscale

/-- Compact eigenvector form `b_k = v_k + v_{n-1-k}` (`1 ≤ k ≤ (n - 1) / 2`) coincides with
`twoGridEigenvector`. -/
theorem twoGridEigenvectorReduced_eq (p : ℕ) (ωs : List ℝ) (k : Fin (2 * p + 1)) :
    twoGridEigenvectorReduced p ωs k = twoGridEigenvector p ωs k := by
  rw [twoGridEigenvectorReduced_def, twoGridEigenvector_def, twoGridCoeffOne_eq_one, one_smul]

/-- Eigenvalue equation for the compact eigenvector `twoGridEigenvectorReduced`. -/
theorem mulVec_twoGridMatrix_twoGridEigenvectorReduced (p : ℕ) (ωs : List ℝ)
    (k : Fin (2 * p + 1))
    (hdenom : p < k.1 → weightedJacobiSmootherEig p ωs (compMode p k) ≠ 0) :
    twoGridMatrix p ωs *ᵥ twoGridEigenvectorReduced p ωs k =
      twoGridEig p ωs k • twoGridEigenvectorReduced p ωs k := by
  rw [twoGridEigenvectorReduced_eq]
  exact mulVec_twoGridMatrix_twoGridEigenvector p ωs k hdenom

/-! ### 3. Single-Step Weighted-Jacobi (`m = 1`) and Optimal Weight `ω = 2 / 3` -/

/-- For one pre-smoothing step `S_J(ω)` and `1 ≤ k ≤ (n - 1) / 2` (`k.1 ≤ p`),
`λ_k(R^{TG}) = 1 - 2 ω (sin⁴(k π h / 2) + cos⁴(k π h / 2))`. -/
theorem twoGridEig_oneStep (p : ℕ) (ω : ℝ) (k : Fin (2 * p + 1)) (hk : k.1 ≤ p) :
    twoGridEig p [ω] k =
      1 - 2 * ω * (Real.sin (modeAngle p k) ^ 4 + Real.cos (modeAngle p k) ^ 4) := by
  rw [twoGridEig_def]
  simp only [hk, ↓reduceIte, weightedJacobiSmootherEig_cons, weightedJacobiSmootherEig_nil,
    mul_one, weightedJacobiStepEig_def, sin_modeAngle_compMode]
  have hpyth := Real.sin_sq_add_cos_sq (modeAngle p k)
  calc (1 - 2 * ω * Real.sin (modeAngle p k) ^ 2) * Real.sin (modeAngle p k) ^ 2 +
          (1 - 2 * ω * Real.cos (modeAngle p k) ^ 2) * Real.cos (modeAngle p k) ^ 2
      = (Real.sin (modeAngle p k) ^ 2 + Real.cos (modeAngle p k) ^ 2) -
          2 * ω * (Real.sin (modeAngle p k) ^ 4 + Real.cos (modeAngle p k) ^ 4) := by ring
    _ = 1 - 2 * ω * (Real.sin (modeAngle p k) ^ 4 + Real.cos (modeAngle p k) ^ 4) := by
          rw [hpyth]

/-- Range bounds `1 / 2 ≤ sin⁴ x + cos⁴ x ≤ 1` for all `x ∈ ℝ`, with minimum `1 / 2` at
`x = π / 4`. -/
theorem sin_pow_four_add_cos_pow_four_bounds (x : ℝ) :
    1 / 2 ≤ Real.sin x ^ 4 + Real.cos x ^ 4 ∧ Real.sin x ^ 4 + Real.cos x ^ 4 ≤ 1 := by
  have hpyth := Real.sin_sq_add_cos_sq x
  have hid : Real.sin x ^ 4 + Real.cos x ^ 4 =
      1 - 2 * (Real.sin x * Real.cos x) ^ 2 := by
    calc Real.sin x ^ 4 + Real.cos x ^ 4
        = (Real.sin x ^ 2 + Real.cos x ^ 2) ^ 2 - 2 * (Real.sin x * Real.cos x) ^ 2 := by ring
      _ = 1 - 2 * (Real.sin x * Real.cos x) ^ 2 := by rw [hpyth, one_pow]
  have hsq_nonneg : 0 ≤ (Real.sin x * Real.cos x) ^ 2 := sq_nonneg _
  have hsq_le : (Real.sin x * Real.cos x) ^ 2 ≤ 1 / 4 := by
    have hdiff : 0 ≤ (Real.sin x ^ 2 - Real.cos x ^ 2) ^ 2 := sq_nonneg _
    nlinarith
  rw [hid]
  exact ⟨by linarith, by linarith⟩

/-- At the middle mode `k = (n - 1) / 2` (`k.1 = p`), `modeAngle p ⟨p, _⟩ = π / 4` and
`sin⁴ θ + cos⁴ θ = 1 / 2`. -/
theorem sin_pow_four_add_cos_pow_four_mid (p : ℕ) :
    modeAngle p ⟨p, by omega⟩ = Real.pi / 4 ∧
      Real.sin (modeAngle p ⟨p, by omega⟩) ^ 4 + Real.cos (modeAngle p ⟨p, by omega⟩) ^ 4 =
        1 / 2 := by
  have hang : modeAngle p ⟨p, by omega⟩ = Real.pi / 4 := by
    rw [modeAngle_def]
    have hden : (2 : ℝ) * ((2 * p + 1 : ℕ) + 1) ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  refine ⟨hang, ?_⟩
  rw [hang, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  calc (Real.sqrt 2 / 2) ^ 4 + (Real.sqrt 2 / 2) ^ 4
      = (Real.sqrt 2 ^ 2) ^ 2 / 8 := by ring
    _ = 1 / 2 := by rw [hsq]; norm_num

/-- **Optimal single-step weight `ω = 2 / 3`**: equating `1 - 2 ω · 1 = -1 + 2 ω · (1 / 2)`
uniquely selects `ω = 2 / 3`, and at `ω = 2 / 3` every two-grid eigenvalue satisfies
`|λ_k(R^{TG})| ≤ 1 / 3`. -/
theorem optimal_oneStep_weight (ω : ℝ) :
    (1 - 2 * ω * 1 = -1 + 2 * ω * (1 / 2)) ↔ ω = 2 / 3 := by
  constructor <;> intro h <;> linarith

/-- Unique minimax optimality of `ω = 2 / 3` over `[1 / 2, 1]`: for every `ω : ℝ`,
`(∀ s ∈ Set.Icc (1 / 2 : ℝ) 1, |1 - 2 * ω * s| ≤ 1 / 3) ↔ ω = 2 / 3`. -/
theorem optimal_oneStep_weight_minimax (ω : ℝ) :
    (∀ s ∈ Set.Icc (1 / 2 : ℝ) 1, |1 - 2 * ω * s| ≤ 1 / 3) ↔ ω = 2 / 3 := by
  constructor
  · intro h
    have hlo := abs_le.mp (h (1 / 2) (by norm_num))
    have hhi := abs_le.mp (h 1 (by norm_num))
    linarith
  · rintro rfl s ⟨hs0, hs1⟩
    rw [abs_le]
    constructor <;> linarith

/-- Uniform spectral radius bound `|λ_k(R^{TG})| ≤ 1 / 3` for single-step weighted-Jacobi with
`ω = 2 / 3`. -/
theorem abs_twoGridEig_oneStep_two_thirds_le (p : ℕ) (k : Fin (2 * p + 1)) :
    |twoGridEig p [2 / 3] k| ≤ 1 / 3 := by
  by_cases hk : k.1 ≤ p
  · rw [twoGridEig_oneStep p (2 / 3) k hk]
    obtain ⟨hlo, hhi⟩ := sin_pow_four_add_cos_pow_four_bounds (modeAngle p k)
    rw [abs_le]
    constructor <;> linarith
  · rw [twoGridEig_def]
    simp only [hk, ↓reduceIte, abs_zero]
    norm_num

/-! ### 4. Two-Step Weighted-Jacobi (`m = 2`), Trigonometric Lemma, and Exact Solver -/

/-- **Two-step two-grid eigenvalue formula**: for `S_J(ω₁, ω₂)` and `1 ≤ k ≤ (n - 1) / 2`
(`k.1 ≤ p`),
`λ_k(R^{TG}) = 1 - 2 (ω₁ + ω₂) (sin⁴ θ + cos⁴ θ) + 4 ω₁ ω₂ (sin⁶ θ + cos⁶ θ)`. -/
theorem twoGridEig_twoStep (p : ℕ) (ω₁ ω₂ : ℝ) (k : Fin (2 * p + 1)) (hk : k.1 ≤ p) :
    twoGridEig p [ω₁, ω₂] k =
      1 - 2 * (ω₁ + ω₂) * (Real.sin (modeAngle p k) ^ 4 + Real.cos (modeAngle p k) ^ 4) +
        4 * ω₁ * ω₂ * (Real.sin (modeAngle p k) ^ 6 + Real.cos (modeAngle p k) ^ 6) := by
  rw [twoGridEig_def]
  simp only [hk, ↓reduceIte, weightedJacobiSmootherEig_cons, weightedJacobiSmootherEig_nil,
    mul_one, weightedJacobiStepEig_def, sin_modeAngle_compMode]
  have hpyth := Real.sin_sq_add_cos_sq (modeAngle p k)
  calc (1 - 2 * ω₁ * Real.sin (modeAngle p k) ^ 2) *
          (1 - 2 * ω₂ * Real.sin (modeAngle p k) ^ 2) * Real.sin (modeAngle p k) ^ 2 +
        (1 - 2 * ω₁ * Real.cos (modeAngle p k) ^ 2) *
          (1 - 2 * ω₂ * Real.cos (modeAngle p k) ^ 2) * Real.cos (modeAngle p k) ^ 2
      = (Real.sin (modeAngle p k) ^ 2 + Real.cos (modeAngle p k) ^ 2) -
          2 * (ω₁ + ω₂) * (Real.sin (modeAngle p k) ^ 4 + Real.cos (modeAngle p k) ^ 4) +
          4 * ω₁ * ω₂ * (Real.sin (modeAngle p k) ^ 6 + Real.cos (modeAngle p k) ^ 6) := by ring
    _ = 1 - 2 * (ω₁ + ω₂) * (Real.sin (modeAngle p k) ^ 4 + Real.cos (modeAngle p k) ^ 4) +
          4 * ω₁ * ω₂ * (Real.sin (modeAngle p k) ^ 6 + Real.cos (modeAngle p k) ^ 6) := by
          rw [hpyth]

/-- **Trigonometric identity** (``):
`3 (sin⁴ x + cos⁴ x) - 2 (sin⁶ x + cos⁶ x) = 1` for all `x ∈ ℝ`. -/
theorem sin_pow_four_cos_pow_four_sin_pow_six_cos_pow_six_id
    (x : ℝ) :
    3 * (Real.sin x ^ 4 + Real.cos x ^ 4) - 2 * (Real.sin x ^ 6 + Real.cos x ^ 6) = 1 := by
  have hpyth := Real.sin_sq_add_cos_sq x
  calc 3 * (Real.sin x ^ 4 + Real.cos x ^ 4) - 2 * (Real.sin x ^ 6 + Real.cos x ^ 6)
      = 3 * (Real.sin x ^ 4 + Real.cos x ^ 4) -
          2 * (Real.sin x ^ 2 + Real.cos x ^ 2) *
            (Real.sin x ^ 4 - Real.sin x ^ 2 * Real.cos x ^ 2 + Real.cos x ^ 4) := by ring
    _ = 3 * (Real.sin x ^ 4 + Real.cos x ^ 4) -
          2 * 1 * (Real.sin x ^ 4 - Real.sin x ^ 2 * Real.cos x ^ 2 + Real.cos x ^ 4) := by
          rw [hpyth]
    _ = (Real.sin x ^ 2 + Real.cos x ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hpyth, one_pow]

/-- Repeating the single-step weight `ω₁ = ω₂ = 2 / 3` yields constant low-band eigenvalue
`λ_k(R^{TG}) = 1 / 9`. -/
theorem twoGridEig_twoStep_two_thirds (p : ℕ) (k : Fin (2 * p + 1)) (hk : k.1 ≤ p) :
    twoGridEig p [2 / 3, 2 / 3] k = 1 / 9 := by
  rw [twoGridEig_twoStep p (2 / 3) (2 / 3) k hk]
  have hid := sin_pow_four_cos_pow_four_sin_pow_six_cos_pow_six_id
    (modeAngle p k)
  linarith

/-- **Exact-solver eigenvalue vanishing (`ω₁ = 1`, `ω₂ = 1 / 2`)**: every eigenvalue
`λ_k(R^{TG})` (`1 ≤ k ≤ n - 2`) vanishes identically when `ω₁ = 1` and `ω₂ = 1 / 2`. -/
theorem twoGridEig_twoStep_exact_weights (p : ℕ) (k : Fin (2 * p + 1)) :
    twoGridEig p [1, 1 / 2] k = 0 := by
  by_cases hk : k.1 ≤ p
  · rw [twoGridEig_twoStep p 1 (1 / 2) k hk]
    have hid := sin_pow_four_cos_pow_four_sin_pow_six_cos_pow_six_id
      (modeAngle p k)
    linarith
  · rw [twoGridEig_def]
    simp only [hk, ↓reduceIte]

/-- For `(ω₁, ω₂) = (1, 1 / 2)` and any off-center mode `k` (`k.1 ≠ p`), the complementary
smoother eigenvalue `λ_{n-1-k}(S_J(1, 1 / 2))` is nonzero, and `c₂(k) = 1`. -/
theorem smootherEig_exact_weights_compMode_ne_zero (p : ℕ) (k : Fin (2 * p + 1)) (hk : k.1 ≠ p) :
    weightedJacobiSmootherEig p [1, 1 / 2] (compMode p k) ≠ 0 ∧
      twoGridCoeffTwo p [1, 1 / 2] k = 1 := by
  have hpyth := Real.sin_sq_add_cos_sq (modeAngle p k)
  have hcos_ne : Real.cos (modeAngle p k) ≠ 0 := ne_of_gt (cos_modeAngle_pos p k)
  have hsin_ne : Real.sin (modeAngle p k) ≠ 0 := ne_of_gt (sin_modeAngle_pos p k)
  have hdiff_ne : Real.sin (modeAngle p k) ^ 2 - Real.cos (modeAngle p k) ^ 2 ≠ 0 := by
    intro hdiff
    have hsin2 : Real.sin (modeAngle p k) ^ 2 = 1 / 2 := by linarith
    have hcos2 : Real.cos (modeAngle p k) ^ 2 = 1 / 2 := by linarith
    have hsin_eq_cos : Real.sin (modeAngle p k) = Real.cos (modeAngle p k) := by
      have hs_pos := sin_modeAngle_pos p k
      have hc_pos := cos_modeAngle_pos p k
      nlinarith
    have hang_pos : 0 < modeAngle p k := by
      rw [modeAngle_def]
      positivity
    have hang_lt : modeAngle p k < Real.pi / 2 := by
      rw [modeAngle_def, div_lt_div_iff₀ (by positivity) two_pos]
      have hk_lt : (k.1 : ℝ) + 1 < (2 * p + 1 : ℕ) + 1 := by
        exact_mod_cast Nat.succ_lt_succ k.isLt
      nlinarith [Real.pi_pos]
    have hmem1 : modeAngle p k ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], le_of_lt hang_lt⟩
    have hmem2 : modeAngle p (compMode p k) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      rw [modeAngle_compMode]
      exact Set.mem_Icc.mpr ⟨by linarith [Real.pi_pos], by linarith⟩
    have hang_eq := Real.injOn_sin hmem1 hmem2 (by rwa [sin_modeAngle_compMode])
    rw [modeAngle_compMode] at hang_eq
    have hang_val : modeAngle p k = Real.pi / 4 := by linarith
    rw [modeAngle_def] at hang_val
    have hden : (2 : ℝ) * ((2 * p + 1 : ℕ) + 1) ≠ 0 := by positivity
    have hmul := (div_eq_div_iff hden four_ne_zero).mp hang_val
    have hk_nat : k.1 = p := by
      have hpi_eq : (((k.1 : ℝ) + 1) * 4) * Real.pi =
          (2 * ((2 * p + 1 : ℕ) + 1 : ℝ)) * Real.pi := by linarith
      have hcast : ((k.1 : ℝ) + 1) * 4 = 2 * ((2 * p + 1 : ℕ) + 1 : ℝ) :=
        mul_right_cancel₀ Real.pi_ne_zero hpi_eq
      push_cast at hcast
      have hnat : (k.1 + 1) * 4 = 2 * (2 * p + 1 + 1) := by exact_mod_cast hcast
      omega
    exact hk hk_nat
  have hhalf : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  have hcomp_val : weightedJacobiSmootherEig p [1, 1 / 2] (compMode p k) =
      (Real.sin (modeAngle p k) ^ 2 - Real.cos (modeAngle p k) ^ 2) *
        Real.sin (modeAngle p k) ^ 2 := by
    simp only [weightedJacobiSmootherEig_cons, weightedJacobiSmootherEig_nil, mul_one,
      weightedJacobiStepEig_compMode, hhalf, one_mul]
    calc (1 - 2 * Real.cos (modeAngle p k) ^ 2) *
            (1 - Real.cos (modeAngle p k) ^ 2)
        = ((Real.sin (modeAngle p k) ^ 2 + Real.cos (modeAngle p k) ^ 2) -
              2 * Real.cos (modeAngle p k) ^ 2) *
            ((Real.sin (modeAngle p k) ^ 2 + Real.cos (modeAngle p k) ^ 2) -
              Real.cos (modeAngle p k) ^ 2) := by rw [hpyth]
      _ = (Real.sin (modeAngle p k) ^ 2 - Real.cos (modeAngle p k) ^ 2) *
            Real.sin (modeAngle p k) ^ 2 := by ring
  have hk_val : weightedJacobiSmootherEig p [1, 1 / 2] k =
      (Real.cos (modeAngle p k) ^ 2 - Real.sin (modeAngle p k) ^ 2) *
        Real.cos (modeAngle p k) ^ 2 := by
    simp only [weightedJacobiSmootherEig_cons, weightedJacobiSmootherEig_nil, mul_one,
      weightedJacobiStepEig_def, hhalf, one_mul]
    calc (1 - 2 * Real.sin (modeAngle p k) ^ 2) *
            (1 - Real.sin (modeAngle p k) ^ 2)
        = ((Real.sin (modeAngle p k) ^ 2 + Real.cos (modeAngle p k) ^ 2) -
              2 * Real.sin (modeAngle p k) ^ 2) *
            ((Real.sin (modeAngle p k) ^ 2 + Real.cos (modeAngle p k) ^ 2) -
              Real.sin (modeAngle p k) ^ 2) := by rw [hpyth]
      _ = (Real.cos (modeAngle p k) ^ 2 - Real.sin (modeAngle p k) ^ 2) *
            Real.cos (modeAngle p k) ^ 2 := by ring
  have hcomp_ne : weightedJacobiSmootherEig p [1, 1 / 2] (compMode p k) ≠ 0 := by
    rw [hcomp_val]
    exact mul_ne_zero hdiff_ne (pow_ne_zero 2 hsin_ne)
  refine ⟨hcomp_ne, ?_⟩
  rw [twoGridCoeffTwo_def, hk_val, hcomp_val]
  field_simp [hcos_ne, hsin_ne, hdiff_ne]
  ring

/-- **Two-grid exact solver theorem (`ω₁ = 1`, `ω₂ = 1 / 2`)**:
(1) `R^{TG}` annihilates every eigenvector `b_k` in a single iteration (`R^{TG} b_k = 0`), and
(2) `(R^{TG})² = 0` identically on `ℝ^{2p+1}`, so two-grid with `(ω₁, ω₂) = (1, 1 / 2)` is an
exact solver on the symmetric subspace in 1 iteration and on all vectors in at most 2 iterations. -/
theorem twoGridMatrix_exact_weights_sq_eq_zero (p : ℕ) :
    (∀ k : Fin (2 * p + 1), twoGridMatrix p [1, 1 / 2] *ᵥ twoGridEigenvector p [1, 1 / 2] k = 0) ∧
    twoGridMatrix p [1, 1 / 2] ^ 2 = 0 := by
  have heig_zero : ∀ k : Fin (2 * p + 1),
      twoGridMatrix p [1, 1 / 2] *ᵥ twoGridEigenvector p [1, 1 / 2] k = 0 := by
    intro k
    rw [mulVec_twoGridMatrix_twoGridEigenvector p [1, 1 / 2] k
      (fun hlt ↦ (smootherEig_exact_weights_compMode_ne_zero p k (by omega)).1),
      twoGridEig_twoStep_exact_weights, zero_smul]
  refine ⟨heig_zero, ?_⟩
  have hmode : ∀ k : Fin (2 * p + 1),
      (twoGridMatrix p [1, 1 / 2] ^ 2) *ᵥ fineSineMode p k = 0 := by
    intro k
    by_cases hk : k.1 ≤ p
    · by_cases hlt : k.1 < p
      · have h1 : twoGridMatrix p [1, 1 / 2] *ᵥ
            (fineSineMode p k + fineSineMode p (compMode p k)) = 0 := by
          have h := heig_zero k
          rw [twoGridEigenvector_def] at h
          simp only [hk, ↓reduceIte, twoGridCoeffOne_eq_one, one_smul] at h
          exact h
        have hcomp_gt : p < (compMode p k).1 := by rw [val_compMode]; omega
        have h2 : twoGridMatrix p [1, 1 / 2] *ᵥ
            (fineSineMode p (compMode p k) + fineSineMode p k) = 0 := by
          have h := heig_zero (compMode p k)
          have hnotle : ¬ (compMode p k).1 ≤ p := by omega
          rw [twoGridEigenvector_def] at h
          simp only [hnotle, ↓reduceIte,
            (smootherEig_exact_weights_compMode_ne_zero p (compMode p k) (by omega)).2,
            one_smul, compMode_compMode] at h
          exact h
        have hsum_zero : twoGridMatrix p [1, 1 / 2] *ᵥ fineSineMode p k +
            twoGridMatrix p [1, 1 / 2] *ᵥ fineSineMode p (compMode p k) = 0 := by
          rw [← Matrix.mulVec_add]; exact h1
        have hsub_zero : twoGridMatrix p [1, 1 / 2] *ᵥ fineSineMode p k =
            -(twoGridMatrix p [1, 1 / 2] *ᵥ fineSineMode p (compMode p k)) :=
          eq_neg_of_add_eq_zero_left hsum_zero
        let hkl : Fin p := ⟨k.1, hlt⟩
        have hpair := mulVec_twoGridMatrix_coupled_pair p [1, 1 / 2] hkl 0
        simp only [zero_smul, add_zero, zero_mul] at hpair
        have hkl_eq : (⟨hkl.1, by omega⟩ : Fin (2 * p + 1)) = k := Fin.ext rfl
        rw [hkl_eq] at hpair
        obtain ⟨c_low, hc_low⟩ : ∃ c_low : ℝ,
            twoGridMatrix p [1, 1 / 2] *ᵥ fineSineMode p k =
              c_low • (fineSineMode p k + fineSineMode p (compMode p k)) := by
          rw [hpair]
          have hce : coarseEig p hkl ≠ 0 := ne_of_gt (coarseEig_pos p hkl)
          have hce_expand : coarseEig p hkl =
              2 * fineEig p k * Real.cos (modeAngle p k) ^ 4 +
                2 * fineEig p (compMode p k) * Real.sin (modeAngle p k) ^ 4 := by
            rw [coarseEig_def]
          have heq_coeff :
              weightedJacobiSmootherEig p [1, 1 / 2] k -
                  2 * Real.cos (modeAngle p k) ^ 4 * fineEig p k *
                    weightedJacobiSmootherEig p [1, 1 / 2] k / coarseEig p hkl =
                2 * Real.sin (modeAngle p k) ^ 2 * Real.cos (modeAngle p k) ^ 2 *
                  fineEig p k * weightedJacobiSmootherEig p [1, 1 / 2] k / coarseEig p hkl := by
            rw [hce_expand]
            have hden : 2 * fineEig p k * Real.cos (modeAngle p k) ^ 4 +
                2 * fineEig p (compMode p k) * Real.sin (modeAngle p k) ^ 4 ≠ 0 := by
              rw [← hce_expand]; exact hce
            have hrel_eig : fineEig p (compMode p k) * Real.sin (modeAngle p k) ^ 2 =
                fineEig p k * Real.cos (modeAngle p k) ^ 2 := by
              rw [fineEig_eq_four_div_sq_mul_sin_sq, fineEig_eq_four_div_sq_mul_sin_sq,
                sin_modeAngle_compMode]
              ring
            rw [sub_div' hden, div_eq_div_iff hden hden]
            linear_combination
              2 * (2 * fineEig p k * Real.cos (modeAngle p k) ^ 4 +
                2 * fineEig p (compMode p k) * Real.sin (modeAngle p k) ^ 4) *
              weightedJacobiSmootherEig p [1, 1 / 2] k *
              Real.sin (modeAngle p k) ^ 2 * hrel_eig
          simp only [zero_add]
          rw [heq_coeff, ← smul_add]
          exact ⟨_, rfl⟩
        rw [pow_two, ← Matrix.mulVec_mulVec, hc_low, Matrix.mulVec_smul, h1, smul_zero]
      · have hkp : k.1 = p := Nat.le_antisymm hk (Nat.not_lt.mp hlt)
        have hk_eq : k = ⟨p, by omega⟩ := Fin.ext hkp
        rw [hk_eq]
        have hcomp_self : compMode p ⟨p, by omega⟩ = ⟨p, by omega⟩ :=
          Fin.ext (by rw [val_compMode]; omega)
        have h := heig_zero ⟨p, by omega⟩
        rw [twoGridEigenvector_def] at h
        simp only [le_rfl, ↓reduceIte, twoGridCoeffOne_eq_one, one_smul, hcomp_self] at h
        rw [← two_smul ℝ, Matrix.mulVec_smul, smul_eq_zero] at h
        have h1 : twoGridMatrix p [1, 1 / 2] *ᵥ fineSineMode p ⟨p, by omega⟩ = 0 :=
          h.resolve_left two_ne_zero
        rw [pow_two, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
    · have hgt : p < k.1 := Nat.not_le.mp hk
      let kl : Fin p := ⟨2 * p - k.1, by omega⟩
      have hkl_eq : (⟨kl.1, by omega⟩ : Fin (2 * p + 1)) = compMode p k :=
        Fin.ext (by rw [val_compMode])
      have hk_eq : compMode p ⟨kl.1, by omega⟩ = k := by rw [hkl_eq, compMode_compMode]
      have h1 : twoGridMatrix p [1, 1 / 2] *ᵥ
          (fineSineMode p (compMode p k) + fineSineMode p k) = 0 := by
        have h := heig_zero (compMode p k)
        have hcomp_le : (compMode p k).1 ≤ p := by rw [val_compMode]; omega
        rw [twoGridEigenvector_def] at h
        simp only [hcomp_le, ↓reduceIte, twoGridCoeffOne_eq_one,
          one_smul, compMode_compMode] at h
        exact h
      have hpair := mulVec_twoGridMatrix_coupled_pair p [1, 1 / 2] kl 1
      have hsum_coupled : fineSineMode p (compMode p k) + fineSineMode p k =
          fineSineMode p ⟨kl.1, by omega⟩ +
            (1 : ℝ) • fineSineMode p (compMode p ⟨kl.1, by omega⟩) := by
        rw [hkl_eq, compMode_compMode, one_smul]
      have h1' : twoGridMatrix p [1, 1 / 2] *ᵥ
          (fineSineMode p ⟨kl.1, by omega⟩ +
            (1 : ℝ) • fineSineMode p (compMode p ⟨kl.1, by omega⟩)) = 0 := by
        rw [← hsum_coupled]; exact h1
      have hpair0 := mulVec_twoGridMatrix_coupled_pair p [1, 1 / 2] kl 0
      simp only [zero_smul, add_zero, zero_mul] at hpair0
      have hdiff_pair :
          twoGridMatrix p [1, 1 / 2] *ᵥ fineSineMode p (compMode p ⟨kl.1, by omega⟩) =
            twoGridMatrix p [1, 1 / 2] *ᵥ
              (fineSineMode p ⟨kl.1, by omega⟩ +
                (1 : ℝ) • fineSineMode p (compMode p ⟨kl.1, by omega⟩)) -
            twoGridMatrix p [1, 1 / 2] *ᵥ fineSineMode p ⟨kl.1, by omega⟩ := by
        rw [Matrix.mulVec_add, one_smul, add_sub_cancel_left]
      rw [h1', zero_sub, hpair0, hk_eq] at hdiff_pair
      obtain ⟨c_hi, hc_hi⟩ : ∃ c_hi : ℝ,
          twoGridMatrix p [1, 1 / 2] *ᵥ fineSineMode p k =
            c_hi • (fineSineMode p (compMode p k) + fineSineMode p k) := by
        rw [hdiff_pair, hkl_eq]
        have hce : coarseEig p kl ≠ 0 := ne_of_gt (coarseEig_pos p kl)
        have hce_expand : coarseEig p kl =
            2 * fineEig p (compMode p k) * Real.cos (modeAngle p (compMode p k)) ^ 4 +
              2 * fineEig p k * Real.sin (modeAngle p (compMode p k)) ^ 4 := by
          rw [coarseEig_def]; dsimp only; rw [hkl_eq, compMode_compMode]
        have heq_coeff :
            weightedJacobiSmootherEig p [1, 1 / 2] (compMode p k) -
                2 * Real.cos (modeAngle p (compMode p k)) ^ 4 * fineEig p (compMode p k) *
                  weightedJacobiSmootherEig p [1, 1 / 2] (compMode p k) / coarseEig p kl =
              2 * Real.sin (modeAngle p (compMode p k)) ^ 2 *
                Real.cos (modeAngle p (compMode p k)) ^ 2 *
                fineEig p (compMode p k) *
                weightedJacobiSmootherEig p [1, 1 / 2] (compMode p k) / coarseEig p kl := by
          rw [hce_expand]
          have hden : 2 * fineEig p (compMode p k) * Real.cos (modeAngle p (compMode p k)) ^ 4 +
              2 * fineEig p k * Real.sin (modeAngle p (compMode p k)) ^ 4 ≠ 0 := by
            rw [← hce_expand]; exact hce
          have hrel_eig : fineEig p k * Real.sin (modeAngle p (compMode p k)) ^ 2 =
              fineEig p (compMode p k) * Real.cos (modeAngle p (compMode p k)) ^ 2 := by
            rw [fineEig_eq_four_div_sq_mul_sin_sq, fineEig_eq_four_div_sq_mul_sin_sq,
              cos_modeAngle_compMode]
            ring
          rw [sub_div' hden, div_eq_div_iff hden hden]
          linear_combination
            2 * (2 * fineEig p (compMode p k) * Real.cos (modeAngle p (compMode p k)) ^ 4 +
              2 * fineEig p k * Real.sin (modeAngle p (compMode p k)) ^ 4) *
            weightedJacobiSmootherEig p [1, 1 / 2] (compMode p k) *
            Real.sin (modeAngle p (compMode p k)) ^ 2 * hrel_eig
        simp only [zero_add]
        rw [heq_coeff, neg_add, ← neg_smul, ← neg_smul, ← smul_add]
        exact ⟨_, rfl⟩
      rw [pow_two, ← Matrix.mulVec_mulVec, hc_hi, Matrix.mulVec_smul, h1, smul_zero]
  ext i j
  have hbasis : ∃ c : Fin (2 * p + 1) → ℝ,
      (Pi.single j 1 : Fin (2 * p + 1) → ℝ) = ∑ k : Fin (2 * p + 1), c k • fineSineMode p k := by
    let m := 2 * p + 1
    refine ⟨fun k ↦ (2 / ((m : ℝ) + 1)) * fineSineMode p k j, ?_⟩
    ext r
    rw [Finset.sum_apply]
    have hterm : ∀ k : Fin m,
        (((2 / ((m : ℝ) + 1)) * fineSineMode p k j) • fineSineMode p k) r =
          Matrix.dstOneMatrix m r k * Matrix.dstOneMatrix m k j := fun k ↦ by
      have hcomm : Matrix.discreteSineMode m j k = Matrix.discreteSineMode m k j := by
        simp only [Matrix.discreteSineMode_apply, mul_comm (j.1 + 1)]
      have hsq : Real.sqrt (2 / ((m : ℝ) + 1)) * Real.sqrt (2 / ((m : ℝ) + 1)) =
          2 / ((m : ℝ) + 1) := Real.mul_self_sqrt (by positivity)
      calc (((2 / ((m : ℝ) + 1)) * fineSineMode p k j) • fineSineMode p k) r
          = (2 / ((m : ℝ) + 1)) *
              (Matrix.discreteSineMode m k r * Matrix.discreteSineMode m k j) := by
              simp only [Pi.smul_apply, smul_eq_mul, fineSineMode_def]
              ring
        _ = (Real.sqrt (2 / ((m : ℝ) + 1)) * Real.sqrt (2 / ((m : ℝ) + 1))) *
              (Matrix.discreteSineMode m k r * Matrix.discreteSineMode m k j) := by rw [hsq]
        _ = Matrix.dstOneMatrix m r k * Matrix.dstOneMatrix m k j := by
              simp only [Matrix.dstOneMatrix_apply]
              rw [hcomm]
              ring
    simp_rw [hterm]
    have hmul := congrFun (congrFun (Matrix.dstOneMatrix_mul_self m) r) j
    rw [Matrix.mul_apply, Matrix.one_apply] at hmul
    rw [Pi.single_apply, eq_comm]
    exact hmul
  obtain ⟨c, hc⟩ := hbasis
  have hcol : (twoGridMatrix p [1, 1 / 2] ^ 2) *ᵥ Pi.single j 1 = 0 := by
    rw [hc, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Matrix.mulVec_smul, hmode k, smul_zero]
  have hij := congrFun hcol i
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Pi.zero_apply] at hij
  exact hij

/-! ### 5. Section 4: Modal Error Equation After `m` Two-Grid Iterations -/

private lemma pow_mulVec_twoGridEigenvector (p : ℕ) (ωs : List ℝ) (k : Fin (2 * p + 1))
    (hdenom : p < k.1 → weightedJacobiSmootherEig p ωs (compMode p k) ≠ 0) (m : ℕ) :
    (twoGridMatrix p ωs ^ m) *ᵥ twoGridEigenvector p ωs k =
      (twoGridEig p ωs k ^ m) • twoGridEigenvector p ωs k := by
  induction m with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      mulVec_twoGridMatrix_twoGridEigenvector p ωs k hdenom, smul_smul, ← pow_succ]

/-- **Section 4 Error Equation**: if the initial error decomposes in the two-grid eigenbasis as
`e = ∑_{k=1}^{n-2} d_k b_k`, then after `m ≥ 1` iterations `e^m = (R^{TG})^m e` equals
`∑_{k=1}^{(n-1)/2} d_k λ_k(R^{TG})^m v_k +`
`∑_{k=(n-1)/2}^{n-2} d_{n-1-k} λ_{n-1-k}(R^{TG})^m c₁ v_k`,
separating smooth modes (`1 ≤ k ≤ (n - 1) / 2`) from oscillatory modes
(`(n - 1) / 2 ≤ k ≤ n - 2`). -/
theorem error_expansion_iter (p : ℕ) (ωs : List ℝ) (d : Fin (2 * p + 1) → ℝ)
    (hdenom : ∀ k : Fin (2 * p + 1), p < k.1 → weightedJacobiSmootherEig p ωs (compMode p k) ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    (twoGridMatrix p ωs ^ m) *ᵥ
        (∑ k : Fin (2 * p + 1), d k • twoGridEigenvector p ωs k) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * p + 1) ↦ k.1 ≤ p),
        (d k * twoGridEig p ωs k ^ m) • fineSineMode p k) +
      (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * p + 1) ↦ p ≤ k.1),
        (d (compMode p k) * twoGridEig p ωs (compMode p k) ^ m *
          twoGridCoeffOne p (compMode p k)) • fineSineMode p k) := by
  rw [Matrix.mulVec_sum]
  have hterm : ∀ k : Fin (2 * p + 1),
      (twoGridMatrix p ωs ^ m) *ᵥ (d k • twoGridEigenvector p ωs k) =
        if k.1 ≤ p then
          (d k * twoGridEig p ωs k ^ m) •
            (fineSineMode p k + twoGridCoeffOne p k • fineSineMode p (compMode p k))
        else 0 := fun k ↦ by
    rw [Matrix.mulVec_smul, pow_mulVec_twoGridEigenvector p ωs k (hdenom k) m, smul_smul]
    by_cases hk : k.1 ≤ p
    · rw [twoGridEigenvector_def]
      simp only [hk, ↓reduceIte]
    · rw [twoGridEig_def]
      simp only [hk, ↓reduceIte, zero_pow (Nat.ne_of_gt hm), mul_zero, zero_smul]
  simp_rw [hterm, ← Finset.sum_filter, smul_add, Finset.sum_add_distrib, smul_smul]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ compMode p k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, val_compMode] at hk ⊢
    omega
  · intro k₁ _ k₂ _ h
    calc k₁ = compMode p (compMode p k₁) := (compMode_compMode p k₁).symm
      _ = compMode p (compMode p k₂) := by rw [h]
      _ = k₂ := compMode_compMode p k₂
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨compMode p k, ?_, compMode_compMode p k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, val_compMode]
    omega
  · intro k _
    rw [compMode_compMode]

/-! ### 6. Non-Vacuity Witness on `n = 5` (`p = 1`) -/

/-- Joint non-vacuity and exact-solver witness for `n = 5` (`p = 1`, `3` interior fine grid points,
`1` interior coarse grid point): `A^h` and `A^{2h}` are positive definite, `c₂` has nonzero
denominator on the high mode, every eigenvalue of `R^{TG}(1, 1 / 2)` is zero, and
`(R^{TG}(1, 1 / 2))² = 0`. -/
theorem witness_five_grid_exact_solver :
    (fineStiffness 1).PosDef ∧
    (coarseStiffness 1).PosDef ∧
    (∀ k : Fin 3, 1 < k.1 → weightedJacobiSmootherEig 1 [1, 1 / 2] (compMode 1 k) ≠ 0) ∧
    (∀ k : Fin 3, twoGridEig 1 [1, 1 / 2] k = 0) ∧
    twoGridMatrix 1 [1, 1 / 2] ^ 2 = 0 :=
  ⟨posDef_fineStiffness 1,
   posDef_coarseStiffness 1,
   fun k hk ↦ (smootherEig_exact_weights_compMode_ne_zero 1 k (by omega)).1,
   fun k ↦ twoGridEig_twoStep_exact_weights 1 k,
   (twoGridMatrix_exact_weights_sq_eq_zero 1).2⟩

end Papers.arxiv_2101_12005
