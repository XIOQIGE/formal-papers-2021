module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammad Khosravi and Roy S. Smith, "On Robustness of Kernel-Based Regularized System
Identification", arXiv:2105.12516, https://arxiv.org/abs/2105.12516. Original paper copyright
(c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2105_12516.Notation

/-!
# Regularized System Identification, FIR Prediction Error, and Ridge Solutions

This module formalizes Section 3 (`sec_03_REgSysID.tex`, including
Sections 3.1, 3.2 `\label{sec:LS_or_PEM}`, and 3.3 `\label{sec:RegLS_method}`) of Khosravi and
Smith, *On Robustness of Kernel-Based Regularized System Identification* (`arXiv:2105.12516`).

## Main declarations

- **LTI causal stable `ℓ₁` systems, truncation, and BIBO stability**:
  `Papers.arxiv_2105_12516.ltiTransferSeries`,
  `Papers.arxiv_2105_12516.ltiTransferSeries_def`,
  `Papers.arxiv_2105_12516.summable_ltiTransferSeries_of_summable_abs`,
  `Papers.arxiv_2105_12516.exists_tail_sum_abs_lt`,
  `Papers.arxiv_2105_12516.firTransferPoly`,
  `Papers.arxiv_2105_12516.firTransferPoly_def`,
  `Papers.arxiv_2105_12516.aeval_firTransferPoly`,
  `Papers.arxiv_2105_12516.ltiTransferSeries_sub_aeval_firTransferPoly_le`,
  `Papers.arxiv_2105_12516.ltiOutput`, `Papers.arxiv_2105_12516.ltiOutput_def`,
  `Papers.arxiv_2105_12516.ltiOutput_bounded`, `Papers.arxiv_2105_12516.firOutput`,
  `Papers.arxiv_2105_12516.firOutput_def`, `Papers.arxiv_2105_12516.firOutput_bounded`.
- **Prediction error method and Toeplitz design matrix**:
  `Papers.arxiv_2105_12516.regressor`, `Papers.arxiv_2105_12516.regressor_def`,
  `Papers.arxiv_2105_12516.regressor_apply`, `Papers.arxiv_2105_12516.firPredict`,
  `Papers.arxiv_2105_12516.firPredict_def`, `Papers.arxiv_2105_12516.firPredict_eq_sum`,
  `Papers.arxiv_2105_12516.firOutput_eq_firPredict_add`,
  `Papers.arxiv_2105_12516.empiricalLoss`, `Papers.arxiv_2105_12516.empiricalLoss_def`,
  `Papers.arxiv_2105_12516.empiricalLoss_nonneg`,
  `Papers.arxiv_2105_12516.toeplitzDesign`, `Papers.arxiv_2105_12516.toeplitzDesign_def`,
  `Papers.arxiv_2105_12516.toeplitzDesign_apply`,
  `Papers.arxiv_2105_12516.toEuclideanLin_toeplitzDesign_apply`,
  `Papers.arxiv_2105_12516.toeplitzDesign_initiallyAtRest`,
  `Papers.arxiv_2105_12516.toeplitzDesign_eq_zero_of_lt`,
  `Papers.arxiv_2105_12516.toeplitzDesign_eq_of_eqOn_initiallyAtRest`,
  `Papers.arxiv_2105_12516.firVec_eq_toeplitzDesign_mulVec_add`,
  `Papers.arxiv_2105_12516.empiricalLoss_eq_norm_sq`,
  `Papers.arxiv_2105_12516.empiricalLoss_eq_norm_toEuclideanLin_sq`.
- **Ordinary least squares**:
  `Papers.arxiv_2105_12516.lsObjective`, `Papers.arxiv_2105_12516.lsObjective_def`,
  `Papers.arxiv_2105_12516.lsObjective_nonneg`,
  `Papers.arxiv_2105_12516.empiricalLoss_eq_lsObjective`, `Papers.arxiv_2105_12516.gLS`,
  `Papers.arxiv_2105_12516.gLS_def`, `Papers.arxiv_2105_12516.normalEq_gLS`,
  `Papers.arxiv_2105_12516.lsObjective_completion`,
  `Papers.arxiv_2105_12516.isMinOn_lsObjective_iff`,
  `Papers.arxiv_2105_12516.exists_isMinOn_lsObjective`,
  `Papers.arxiv_2105_12516.isMinOn_lsObjective_gLS`,
  `Papers.arxiv_2105_12516.eq_gLS_of_isMinOn_lsObjective`,
  `Papers.arxiv_2105_12516.isMinOn_lsObjective_iff_eq_gLS`,
  `Papers.arxiv_2105_12516.existsUnique_isMinOn_lsObjective_iff_isUnit`,
  `Papers.arxiv_2105_12516.not_isUnit_transpose_mul_self_of_lt`,
  `Papers.arxiv_2105_12516.not_existsUnique_isMinOn_lsObjective_of_lt`,
  `Papers.arxiv_2105_12516.convexOn_lsObjective`.
- **Kernel-based regularized least squares**:
  `Papers.arxiv_2105_12516.regPenalty`, `Papers.arxiv_2105_12516.regPenalty_def`,
  `Papers.arxiv_2105_12516.regPenalty_eq_kernelVecNorm_sq`,
  `Papers.arxiv_2105_12516.regPenalty_nonneg`, `Papers.arxiv_2105_12516.regObjective`,
  `Papers.arxiv_2105_12516.regObjective_def`, `Papers.arxiv_2105_12516.regObjective_nonneg`,
  `Papers.arxiv_2105_12516.regObjective_eq_empiricalLoss_add`,
  `Papers.arxiv_2105_12516.posDef_gram_add_smul_inv`,
  `Papers.arxiv_2105_12516.isUnit_gram_add_smul_inv`, `Papers.arxiv_2105_12516.gReg`,
  `Papers.arxiv_2105_12516.gReg_def`, `Papers.arxiv_2105_12516.normalEq_gReg`,
  `Papers.arxiv_2105_12516.regObjective_completion`,
  `Papers.arxiv_2105_12516.isMinOn_regObjective_gReg`,
  `Papers.arxiv_2105_12516.eq_gReg_of_isMinOn_regObjective`,
  `Papers.arxiv_2105_12516.isMinOn_regObjective_iff_eq_gReg`,
  `Papers.arxiv_2105_12516.strictConvexOn_regObjective`.
- **Erratum counterexample and ill-posed separation witness**:
  `Papers.arxiv_2105_12516.erratum_eqnRegLS_missing_inv_counterexample`,
  `Papers.arxiv_2105_12516.illPosed_ls_vs_reg_separation_fin_two`.

## Source correspondence

- `sec_03_REgSysID.tex`:
  - LTI transfer series, `ℓ₁` tail truncation, and FIR transfer polynomial (lines 1–26):
    `Papers.arxiv_2105_12516.ltiTransferSeries`,
    `Papers.arxiv_2105_12516.exists_tail_sum_abs_lt`,
    `Papers.arxiv_2105_12516.firTransferPoly`,
    `Papers.arxiv_2105_12516.ltiTransferSeries_sub_aeval_firTransferPoly_le`.
  - FIR input-output equation `\eqref{eqn:y_t=sum_kg_ku_t-k}` and BIBO stability (lines 28–43):
    `Papers.arxiv_2105_12516.ltiOutput`, `Papers.arxiv_2105_12516.ltiOutput_bounded`,
    `Papers.arxiv_2105_12516.firOutput`, `Papers.arxiv_2105_12516.firOutput_bounded`.
  - Prediction error method `\label{sec:LS_or_PEM}`, empirical loss `\eqref{eqn:V_sum_quared_err}`,
    and Toeplitz matrix `\eqref{eqn:Phi_teoplitz}` (lines 45–101):
    `Papers.arxiv_2105_12516.regressor`, `Papers.arxiv_2105_12516.firPredict`,
    `Papers.arxiv_2105_12516.empiricalLoss`, `Papers.arxiv_2105_12516.toeplitzDesign`,
    `Papers.arxiv_2105_12516.toeplitzDesign_initiallyAtRest`,
    `Papers.arxiv_2105_12516.firVec_eq_toeplitzDesign_mulVec_add`,
    `Papers.arxiv_2105_12516.empiricalLoss_eq_norm_sq`.
  - Ordinary least squares `\eqref{eqn:LS}` and small-sample rank-deficiency remark
    (lines 102–112): `Papers.arxiv_2105_12516.lsObjective`, `Papers.arxiv_2105_12516.gLS`,
    `Papers.arxiv_2105_12516.lsObjective_completion`,
    `Papers.arxiv_2105_12516.isMinOn_lsObjective_iff`,
    `Papers.arxiv_2105_12516.exists_isMinOn_lsObjective`,
    `Papers.arxiv_2105_12516.isMinOn_lsObjective_iff_eq_gLS`,
    `Papers.arxiv_2105_12516.existsUnique_isMinOn_lsObjective_iff_isUnit`,
    `Papers.arxiv_2105_12516.not_isUnit_transpose_mul_self_of_lt`,
    `Papers.arxiv_2105_12516.not_existsUnique_isMinOn_lsObjective_of_lt`,
    `Papers.arxiv_2105_12516.convexOn_lsObjective`.
  - Regularization method `\label{sec:RegLS_method}`, `\eqref{eqn:J_general}`,
    `\eqref{eqn:J_RegLS}`, `\eqref{eqn:RegLS}` (lines 114–142):
    `Papers.arxiv_2105_12516.regPenalty`, `Papers.arxiv_2105_12516.regObjective`,
    `Papers.arxiv_2105_12516.posDef_gram_add_smul_inv`, `Papers.arxiv_2105_12516.gReg`,
    `Papers.arxiv_2105_12516.regObjective_completion`,
    `Papers.arxiv_2105_12516.isMinOn_regObjective_iff_eq_gReg`,
    `Papers.arxiv_2105_12516.strictConvexOn_regObjective`.

## Formalization Notes

- `sec_03_REgSysID.tex:132` (`\eqref{eqn:RegLS}`): the closed-form
  expression omits the matrix inverse exponent `⁻¹` on `Φᵀ * Φ + λ • K⁻¹`, writing
  `(Φᵀ * Φ + λ • K⁻¹) *ᵥ (Φᵀ *ᵥ y)` instead of `(Φᵀ * Φ + λ • K⁻¹)⁻¹ *ᵥ (Φᵀ *ᵥ y)` (compare
  with the inverse present in `sec_04_RobustnessRegSysID.tex:171–173`). See
  `Papers.arxiv_2105_12516.erratum_eqnRegLS_missing_inv_counterexample` for a concrete `1 × 1`
  counterexample satisfying all standing assumptions (`K.PosDef` and `0 < λ`) where the expression
  without the inverse equals `2` while the unique minimizer `gReg` equals `1 / 2`.
-/

@[expose] public section

namespace Papers.arxiv_2105_12516

open scoped Matrix InnerProductSpace RealInnerProductSpace

noncomputable section

/-! ### LTI Causal Stable `ℓ₁` Systems, Truncation, and BIBO Stability -/

section LTISystems

/-- The forward-shift transfer series `G_S(q) = ∑' k, g k * q ^ k` of a causal LTI impulse
response `g : ℕ → ℝ`. -/
def ltiTransferSeries (g : ℕ → ℝ) (q : ℂ) : ℂ :=
  ∑' k : ℕ, (g k : ℂ) * q ^ k

/-- Unfolded definition of `Papers.arxiv_2105_12516.ltiTransferSeries`. -/
theorem ltiTransferSeries_def (g : ℕ → ℝ) (q : ℂ) :
    ltiTransferSeries g q = ∑' k : ℕ, (g k : ℂ) * q ^ k := by rfl

/-- Absolute summability `Summable (fun k ↦ |g k|)` implies summability of the transfer series
`ltiTransferSeries g q` on the closed unit disk `‖q‖ ≤ 1`. -/
theorem summable_ltiTransferSeries_of_summable_abs {g : ℕ → ℝ}
    (hg : Summable fun k : ℕ ↦ |g k|) {q : ℂ} (hq : ‖q‖ ≤ 1) :
    Summable fun k : ℕ ↦ (g k : ℂ) * q ^ k := by
  refine .of_norm_bounded hg fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  calc |g k| * ‖q‖ ^ k ≤ |g k| * 1 ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg q) hq k) (abs_nonneg _)
    _ = |g k| := by rw [one_pow, mul_one]

/-- Tail truncation of an `ℓ₁` impulse response: for any `g` with `Summable (fun k ↦ |g k|)` and
any `ε > 0`, there exists `nS : ℕ` such that the tail sum `∑' k, |g (nS + k)|` is less than `ε`.
-/
theorem exists_tail_sum_abs_lt {g : ℕ → ℝ} (hg : Summable fun k : ℕ ↦ |g k|)
    {ε : ℝ} (hε : 0 < ε) : ∃ nS : ℕ, ∑' k : ℕ, |g (nS + k)| < ε := by
  have htend : Filter.Tendsto (fun nS : ℕ ↦ ∑' k : ℕ, |g k| - ∑ k ∈ Finset.range nS, |g k|)
      Filter.atTop (nhds 0) := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' k : ℕ, |g k|)).sub hg.hasSum.tendsto_sum_nat
  obtain ⟨nS, hnS⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine ⟨nS, ?_⟩
  have hsplit := hg.sum_add_tsum_nat_add nS
  have htail : ∑' k : ℕ, |g (nS + k)| = ∑' k : ℕ, |g k| - ∑ k ∈ Finset.range nS, |g k| := by
    simp only [add_comm nS]
    linarith
  rwa [htail]

/-- The finite impulse response (FIR) transfer polynomial `G(q) = ∑ k, g k * X ^ k`. -/
def firTransferPoly {ng : ℕ} (g : EuclideanSpace ℝ (Fin ng)) : Polynomial ℝ :=
  ∑ k : Fin ng, Polynomial.C (g k) * Polynomial.X ^ (k : ℕ)

/-- Unfolded definition of `Papers.arxiv_2105_12516.firTransferPoly`. -/
theorem firTransferPoly_def {ng : ℕ} (g : EuclideanSpace ℝ (Fin ng)) :
    firTransferPoly g = ∑ k : Fin ng, Polynomial.C (g k) * Polynomial.X ^ (k : ℕ) := by rfl

/-- Evaluation of `firTransferPoly g` at `q : ℂ` via `Polynomial.aeval`. -/
theorem aeval_firTransferPoly {ng : ℕ} (g : EuclideanSpace ℝ (Fin ng)) (q : ℂ) :
    Polynomial.aeval q (firTransferPoly g) = ∑ k : Fin ng, (g k : ℂ) * q ^ (k : ℕ) := by
  rw [firTransferPoly_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap]

/-- Uniform approximation error on `‖q‖ ≤ 1` between an `ℓ₁` transfer series `ltiTransferSeries g q`
and its `ng`-term FIR truncation `firTransferPoly`. -/
theorem ltiTransferSeries_sub_aeval_firTransferPoly_le {g : ℕ → ℝ}
    (hg : Summable fun k : ℕ ↦ |g k|) (ng : ℕ) {q : ℂ} (hq : ‖q‖ ≤ 1) :
    ‖ltiTransferSeries g q -
      Polynomial.aeval q (firTransferPoly (WithLp.toLp 2 fun k : Fin ng ↦ g k))‖ ≤
      ∑' k : ℕ, |g (ng + k)| := by
  have hs : Summable fun k : ℕ ↦ (g k : ℂ) * q ^ k :=
    summable_ltiTransferSeries_of_summable_abs hg hq
  have hsplit := hs.sum_add_tsum_nat_add ng
  have hfir : Polynomial.aeval q (firTransferPoly (WithLp.toLp 2 fun k : Fin ng ↦ g k)) =
      ∑ k ∈ Finset.range ng, (g k : ℂ) * q ^ k := by
    rw [aeval_firTransferPoly, Fin.sum_univ_eq_sum_range (fun k ↦ (g k : ℂ) * q ^ k)]
  rw [ltiTransferSeries_def, hfir, ← hsplit, add_sub_cancel_left]
  have hs_shift : Summable fun k : ℕ ↦ (g (k + ng) : ℂ) * q ^ (k + ng) :=
    (summable_nat_add_iff ng).mpr hs
  have htail_abs : Summable fun k : ℕ ↦ |g (ng + k)| := by
    simpa only [add_comm ng] using (summable_nat_add_iff ng).mpr hg
  calc ‖∑' k : ℕ, (g (k + ng) : ℂ) * q ^ (k + ng)‖
      ≤ ∑' k : ℕ, ‖(g (k + ng) : ℂ) * q ^ (k + ng)‖ := norm_tsum_le_tsum_norm hs_shift.norm
    _ ≤ ∑' k : ℕ, |g (ng + k)| := by
        refine hs_shift.norm.tsum_le_tsum (fun k ↦ ?_) htail_abs
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, add_comm k ng]
        calc |g (ng + k)| * ‖q‖ ^ (ng + k) ≤ |g (ng + k)| * 1 ^ (ng + k) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg q) hq (ng + k))
                (abs_nonneg _)
          _ = |g (ng + k)| := by rw [one_pow, mul_one]

/-- Infinite-horizon causal LTI output with additive disturbance `w`:
`y_t = (∑' k, g k * u (t - k)) + w t`. -/
def ltiOutput (g : ℕ → ℝ) (u w : ℤ → ℝ) (t : ℤ) : ℝ :=
  (∑' k : ℕ, g k * u (t - (k : ℤ))) + w t

/-- Unfolded definition of `Papers.arxiv_2105_12516.ltiOutput`. -/
theorem ltiOutput_def (g : ℕ → ℝ) (u w : ℤ → ℝ) (t : ℤ) :
    ltiOutput g u w t = (∑' k : ℕ, g k * u (t - (k : ℤ))) + w t := by rfl

/-- **BIBO stability for causal `ℓ₁` LTI systems**: if `g ∈ ℓ₁`, `u` is bounded, and `w` is
bounded, then the convolution series converges at every `t : ℤ` and `ltiOutput g u w` is globally
bounded. -/
theorem ltiOutput_bounded {g : ℕ → ℝ} {u w : ℤ → ℝ}
    (hg : Summable fun k : ℕ ↦ |g k|)
    (hu : ∃ Mᵤ : ℝ, ∀ t : ℤ, |u t| ≤ Mᵤ)
    (hw : ∃ Mw : ℝ, ∀ t : ℤ, |w t| ≤ Mw) :
    (∀ t : ℤ, Summable fun k : ℕ ↦ g k * u (t - (k : ℤ))) ∧
      ∃ My : ℝ, ∀ t : ℤ, |ltiOutput g u w t| ≤ My := by
  obtain ⟨Mᵤ, hMᵤ⟩ := hu
  obtain ⟨Mw, hMw⟩ := hw
  have hbound : ∀ t : ℤ, ∀ k : ℕ, ‖g k * u (t - (k : ℤ))‖ ≤ |g k| * Mᵤ := fun t k ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hMᵤ (t - (k : ℤ))) (abs_nonneg _)
  have hsum : ∀ t : ℤ, Summable fun k : ℕ ↦ g k * u (t - (k : ℤ)) := fun t ↦
    .of_norm_bounded (hg.mul_right Mᵤ) (hbound t)
  refine ⟨hsum, (∑' k : ℕ, |g k|) * Mᵤ + Mw, fun t ↦ ?_⟩
  rw [ltiOutput_def]
  calc |(∑' k : ℕ, g k * u (t - (k : ℤ))) + w t|
      ≤ |∑' k : ℕ, g k * u (t - (k : ℤ))| + |w t| := abs_add_le _ _
    _ ≤ (∑' k : ℕ, ‖g k * u (t - (k : ℤ))‖) + Mw := by
        refine add_le_add ?_ (hMw t)
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hsum t).norm
    _ ≤ (∑' k : ℕ, |g k| * Mᵤ) + Mw := by
        refine add_le_add_left ?_ Mw
        exact (hsum t).norm.tsum_le_tsum (hbound t) (hg.mul_right Mᵤ)
    _ = (∑' k : ℕ, |g k|) * Mᵤ + Mw := by rw [tsum_mul_right]

/-- Truncated FIR output with additive noise/unmodeled term `w`:
`y_t = (∑ k : Fin ng, g k * u (t - k)) + w t`. -/
def firOutput {ng : ℕ} (g : EuclideanSpace ℝ (Fin ng)) (u w : ℤ → ℝ) (t : ℤ) : ℝ :=
  (∑ k : Fin ng, g k * u (t - ((k : ℕ) : ℤ))) + w t

/-- Unfolded definition of `Papers.arxiv_2105_12516.firOutput`. -/
theorem firOutput_def {ng : ℕ} (g : EuclideanSpace ℝ (Fin ng)) (u w : ℤ → ℝ) (t : ℤ) :
    firOutput g u w t = (∑ k : Fin ng, g k * u (t - ((k : ℕ) : ℤ))) + w t := by rfl

/-- BIBO boundedness for FIR systems with bounded input `u` and bounded disturbance `w`. -/
theorem firOutput_bounded {ng : ℕ} (g : EuclideanSpace ℝ (Fin ng)) {u w : ℤ → ℝ}
    (hu : ∃ Mᵤ : ℝ, ∀ t : ℤ, |u t| ≤ Mᵤ)
    (hw : ∃ Mw : ℝ, ∀ t : ℤ, |w t| ≤ Mw) :
    ∃ My : ℝ, ∀ t : ℤ, |firOutput g u w t| ≤ My := by
  obtain ⟨Mᵤ, hMᵤ⟩ := hu
  obtain ⟨Mw, hMw⟩ := hw
  refine ⟨(∑ k : Fin ng, |g k|) * Mᵤ + Mw, fun t ↦ ?_⟩
  rw [firOutput_def]
  calc |(∑ k : Fin ng, g k * u (t - ((k : ℕ) : ℤ))) + w t|
      ≤ |∑ k : Fin ng, g k * u (t - ((k : ℕ) : ℤ))| + |w t| := abs_add_le _ _
    _ ≤ (∑ k : Fin ng, |g k * u (t - ((k : ℕ) : ℤ))|) + Mw :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (hMw t)
    _ ≤ (∑ k : Fin ng, |g k| * Mᵤ) + Mw := by
        refine add_le_add_left (Finset.sum_le_sum fun k _ ↦ ?_) Mw
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hMᵤ (t - ((k : ℕ) : ℤ))) (abs_nonneg _)
    _ = (∑ k : Fin ng, |g k|) * Mᵤ + Mw := by rw [Finset.sum_mul]

end LTISystems

/-! ### Prediction Error Method and Toeplitz Design Matrix -/

section PredictionError

/-- Regression vector `φ_t = [u_t, u_{t-1}, ..., u_{t - ng + 1}]ᵀ ∈ EuclideanSpace ℝ (Fin ng)`. -/
def regressor (u : ℤ → ℝ) (ng : ℕ) (t : ℤ) : EuclideanSpace ℝ (Fin ng) :=
  WithLp.toLp 2 fun k : Fin ng ↦ u (t - ((k : ℕ) : ℤ))

/-- Unfolded definition of `Papers.arxiv_2105_12516.regressor`. -/
theorem regressor_def (u : ℤ → ℝ) (ng : ℕ) (t : ℤ) :
    regressor u ng t = WithLp.toLp 2 fun k : Fin ng ↦ u (t - ((k : ℕ) : ℤ)) := by rfl

@[simp, grind =]
theorem regressor_apply (u : ℤ → ℝ) (ng : ℕ) (t : ℤ) (k : Fin ng) :
    regressor u ng t k = u (t - ((k : ℕ) : ℤ)) := by rfl

/-- One-step-ahead FIR predictor `ŷ(t | g) = ⟪φ_t, g⟫_ℝ`. -/
def firPredict (u : ℤ → ℝ) {ng : ℕ} (g : EuclideanSpace ℝ (Fin ng)) (t : ℤ) : ℝ :=
  ⟪regressor u ng t, g⟫_ℝ

/-- Unfolded definition of `Papers.arxiv_2105_12516.firPredict`. -/
theorem firPredict_def (u : ℤ → ℝ) {ng : ℕ} (g : EuclideanSpace ℝ (Fin ng)) (t : ℤ) :
    firPredict u g t = ⟪regressor u ng t, g⟫_ℝ := by rfl

/-- Coordinate sum formula `firPredict u g t = ∑ k : Fin ng, g k * u (t - k)`. -/
theorem firPredict_eq_sum (u : ℤ → ℝ) {ng : ℕ} (g : EuclideanSpace ℝ (Fin ng)) (t : ℤ) :
    firPredict u g t = ∑ k : Fin ng, g k * u (t - ((k : ℕ) : ℤ)) := by
  rw [firPredict_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [regressor_apply]

/-- Relation between `firOutput` and `firPredict`: `firOutput g u w t = firPredict u g t + w t`. -/
theorem firOutput_eq_firPredict_add {ng : ℕ} (g : EuclideanSpace ℝ (Fin ng)) (u w : ℤ → ℝ)
    (t : ℤ) : firOutput g u w t = firPredict u g t + w t := by
  rw [firOutput_def, firPredict_eq_sum]

/-- Empirical squared-error prediction loss `V_D(g) = ∑ t : Fin nd, (y t - ŷ(t | g)) ^ 2`. -/
def empiricalLoss {nd ng : ℕ} (y : EuclideanSpace ℝ (Fin nd)) (u : ℤ → ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) : ℝ :=
  ∑ t : Fin nd, (y t - firPredict u g ((t : ℕ) : ℤ)) ^ 2

/-- Unfolded definition of `Papers.arxiv_2105_12516.empiricalLoss`. -/
theorem empiricalLoss_def {nd ng : ℕ} (y : EuclideanSpace ℝ (Fin nd)) (u : ℤ → ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) :
    empiricalLoss y u g = ∑ t : Fin nd, (y t - firPredict u g ((t : ℕ) : ℤ)) ^ 2 := by rfl

/-- Nonnegativity of `Papers.arxiv_2105_12516.empiricalLoss`. -/
theorem empiricalLoss_nonneg {nd ng : ℕ} (y : EuclideanSpace ℝ (Fin nd)) (u : ℤ → ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) : 0 ≤ empiricalLoss y u g := by
  rw [empiricalLoss_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Toeplitz regression matrix `Φ ∈ Matrix (Fin nd) (Fin ng) ℝ` with `(t, k)` entry `u (t - k)`.
-/
def toeplitzDesign (u : ℤ → ℝ) (nd ng : ℕ) : Matrix (Fin nd) (Fin ng) ℝ :=
  Matrix.of fun (t : Fin nd) (k : Fin ng) ↦ u (((t : ℕ) : ℤ) - ((k : ℕ) : ℤ))

/-- Unfolded definition of `Papers.arxiv_2105_12516.toeplitzDesign`. -/
theorem toeplitzDesign_def (u : ℤ → ℝ) (nd ng : ℕ) :
    toeplitzDesign u nd ng =
      Matrix.of fun (t : Fin nd) (k : Fin ng) ↦ u (((t : ℕ) : ℤ) - ((k : ℕ) : ℤ)) := by rfl

@[simp, grind =]
theorem toeplitzDesign_apply (u : ℤ → ℝ) (nd ng : ℕ) (t : Fin nd) (k : Fin ng) :
    toeplitzDesign u nd ng t k = u (((t : ℕ) : ℤ) - ((k : ℕ) : ℤ)) := by rfl

/-- Applying `(toeplitzDesign u nd ng).toEuclideanLin` to `g` evaluates `firPredict u g` at each
time index `t : Fin nd`. -/
theorem toEuclideanLin_toeplitzDesign_apply (u : ℤ → ℝ) {nd ng : ℕ}
    (g : EuclideanSpace ℝ (Fin ng)) (t : Fin nd) :
    (toeplitzDesign u nd ng).toEuclideanLin g t = firPredict u g ((t : ℕ) : ℤ) := by
  change (toeplitzDesign u nd ng *ᵥ g.ofLp) t = firPredict u g ((t : ℕ) : ℤ)
  rw [Matrix.mulVec, dotProduct, firPredict_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [toeplitzDesign_apply, mul_comm]

/-- Strict upper-triangular zero property of `toeplitzDesign` when `u` is initially at rest:
if `∀ t < 0, u t = 0` and `(t : ℕ) < (k : ℕ)`, then `toeplitzDesign u nd ng t k = 0`. -/
theorem toeplitzDesign_eq_zero_of_lt {u : ℤ → ℝ} (hrest : ∀ t < 0, u t = 0) {nd ng : ℕ}
    {t : Fin nd} {k : Fin ng} (htk : (t : ℕ) < (k : ℕ)) :
    toeplitzDesign u nd ng t k = 0 := by
  rw [toeplitzDesign_apply]
  exact hrest _ (sub_neg.mpr (Int.ofNat_lt.mpr htk))

/-- Initially-at-rest formula for `toeplitzDesign`: when `∀ t < 0, u t = 0`, entry `(t, k)` equals
`u (t - k)` for `k ≤ t` and `0` otherwise. -/
theorem toeplitzDesign_initiallyAtRest {u : ℤ → ℝ} (hrest : ∀ t < 0, u t = 0)
    (nd ng : ℕ) (t : Fin nd) (k : Fin ng) :
    toeplitzDesign u nd ng t k =
      if (k : ℕ) ≤ (t : ℕ) then u (((t : ℕ) : ℤ) - ((k : ℕ) : ℤ)) else 0 := by
  split_ifs with hkt
  · rw [toeplitzDesign_apply]
  · exact toeplitzDesign_eq_zero_of_lt hrest (Nat.lt_of_not_ge hkt)

/-- Under the initially-at-rest assumption (`u t = 0` for `t < 0`), `toeplitzDesign u nd ng`
depends only on the observed input samples `u 0, …, u (nd - 1)`. -/
theorem toeplitzDesign_eq_of_eqOn_initiallyAtRest {u v : ℤ → ℝ}
    (hu : ∀ t < 0, u t = 0) (hv : ∀ t < 0, v t = 0) {nd : ℕ}
    (huv : ∀ t : Fin nd, u ((t : ℕ) : ℤ) = v ((t : ℕ) : ℤ)) (ng : ℕ) :
    toeplitzDesign u nd ng = toeplitzDesign v nd ng := by
  ext t k
  rw [toeplitzDesign_initiallyAtRest hu, toeplitzDesign_initiallyAtRest hv]
  split_ifs with hkt
  · have hlt : (t : ℕ) - (k : ℕ) < nd := lt_of_le_of_lt (Nat.sub_le _ _) t.isLt
    have hsub : (((t : ℕ) : ℤ) - ((k : ℕ) : ℤ)) =
        (((⟨(t : ℕ) - (k : ℕ), hlt⟩ : Fin nd) : ℕ) : ℤ) := by
      simp [Int.ofNat_sub hkt]
    rw [hsub]
    exact huv ⟨(t : ℕ) - (k : ℕ), hlt⟩
  · rfl

/-- Vector-matrix observation equation `y = Φ g + w` for the FIR model over `Fin nd`. -/
theorem firVec_eq_toeplitzDesign_mulVec_add {nd ng : ℕ} {y : EuclideanSpace ℝ (Fin nd)}
    {g : EuclideanSpace ℝ (Fin ng)} {u w : ℤ → ℝ}
    (hy : ∀ t : Fin nd, y t = firOutput g u w ((t : ℕ) : ℤ)) :
    y.ofLp = toeplitzDesign u nd ng *ᵥ g.ofLp + fun t : Fin nd ↦ w ((t : ℕ) : ℤ) := by
  ext t
  change y t = (toeplitzDesign u nd ng).toEuclideanLin g t + w ((t : ℕ) : ℤ)
  rw [hy t, firOutput_eq_firPredict_add, toEuclideanLin_toeplitzDesign_apply]

/-- Matrix form of the empirical loss:
`empiricalLoss y u g = ‖y - (EuclideanSpace.equiv (Fin nd) ℝ).symm (Φ *ᵥ g.ofLp)‖ ^ 2`. -/
theorem empiricalLoss_eq_norm_sq {nd ng : ℕ} (y : EuclideanSpace ℝ (Fin nd)) (u : ℤ → ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) :
    empiricalLoss y u g =
      ‖y - (EuclideanSpace.equiv (Fin nd) ℝ).symm (toeplitzDesign u nd ng *ᵥ g.ofLp)‖ ^ 2 := by
  have heq : (EuclideanSpace.equiv (Fin nd) ℝ).symm (toeplitzDesign u nd ng *ᵥ g.ofLp) =
      (toeplitzDesign u nd ng).toEuclideanLin g := rfl
  rw [heq, empiricalLoss_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, toEuclideanLin_toeplitzDesign_apply]

/-- Linear-map norm-squared form of `empiricalLoss`:
`empiricalLoss y u g = ‖y - (toeplitzDesign u nd ng).toEuclideanLin g‖ ^ 2`. -/
theorem empiricalLoss_eq_norm_toEuclideanLin_sq {nd ng : ℕ} (y : EuclideanSpace ℝ (Fin nd))
    (u : ℤ → ℝ) (g : EuclideanSpace ℝ (Fin ng)) :
    empiricalLoss y u g = ‖y - (toeplitzDesign u nd ng).toEuclideanLin g‖ ^ 2 := by
  have heq : (EuclideanSpace.equiv (Fin nd) ℝ).symm (toeplitzDesign u nd ng *ᵥ g.ofLp) =
      (toeplitzDesign u nd ng).toEuclideanLin g := rfl
  rw [← heq]
  exact empiricalLoss_eq_norm_sq y u g

end PredictionError

/-! ### Ordinary Least Squares -/

section OrdinaryLeastSquares

/-- Ordinary least-squares objective `‖y - Φ g‖ ^ 2`. -/
def lsObjective {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (g : EuclideanSpace ℝ (Fin ng)) : ℝ :=
  ‖y - Φ.toEuclideanLin g‖ ^ 2

/-- Unfolded definition of `Papers.arxiv_2105_12516.lsObjective`. -/
theorem lsObjective_def {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (g : EuclideanSpace ℝ (Fin ng)) :
    lsObjective Φ y g = ‖y - Φ.toEuclideanLin g‖ ^ 2 := by rfl

/-- Nonnegativity of `Papers.arxiv_2105_12516.lsObjective`. -/
theorem lsObjective_nonneg {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (g : EuclideanSpace ℝ (Fin ng)) :
    0 ≤ lsObjective Φ y g := by
  rw [lsObjective_def]
  exact sq_nonneg _

/-- Identification of `empiricalLoss y u g` with `lsObjective (toeplitzDesign u nd ng) y g`. -/
theorem empiricalLoss_eq_lsObjective {nd ng : ℕ} (y : EuclideanSpace ℝ (Fin nd)) (u : ℤ → ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) :
    empiricalLoss y u g = lsObjective (toeplitzDesign u nd ng) y g := by
  rw [empiricalLoss_eq_norm_toEuclideanLin_sq, lsObjective_def]

/-- Closed-form ordinary least-squares estimator `(Φᵀ * Φ)⁻¹ *ᵥ (Φᵀ *ᵥ y)`. -/
def gLS {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) : EuclideanSpace ℝ (Fin ng) :=
  (EuclideanSpace.equiv (Fin ng) ℝ).symm ((Φᵀ * Φ)⁻¹ *ᵥ (Φᵀ *ᵥ y.ofLp))

/-- Unfolded definition of `Papers.arxiv_2105_12516.gLS`. -/
theorem gLS_def {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) :
    gLS Φ y = (EuclideanSpace.equiv (Fin ng) ℝ).symm ((Φᵀ * Φ)⁻¹ *ᵥ (Φᵀ *ᵥ y.ofLp)) := by rfl

/-- When `Φᵀ * Φ` is invertible, `gLS Φ y` satisfies the normal equations
`(Φᵀ * Φ) *ᵥ (gLS Φ y).ofLp = Φᵀ *ᵥ y.ofLp`. -/
theorem normalEq_gLS {nd ng : ℕ} {Φ : Matrix (Fin nd) (Fin ng) ℝ}
    (hU : IsUnit (Φᵀ * Φ)) (y : EuclideanSpace ℝ (Fin nd)) :
    (Φᵀ * Φ) *ᵥ (gLS Φ y).ofLp = Φᵀ *ᵥ y.ofLp := by
  rw [gLS_def]
  change (Φᵀ * Φ) *ᵥ ((Φᵀ * Φ)⁻¹ *ᵥ (Φᵀ *ᵥ y.ofLp)) = Φᵀ *ᵥ y.ofLp
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (Φᵀ * Φ)).mp hU),
    Matrix.one_mulVec]

private lemma inner_residual_toEuclideanLin {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (g₀ d : EuclideanSpace ℝ (Fin ng)) :
    ⟪y - Φ.toEuclideanLin g₀, Φ.toEuclideanLin d⟫_ℝ =
      d.ofLp ⬝ᵥ (Φᵀ *ᵥ y.ofLp - (Φᵀ * Φ) *ᵥ g₀.ofLp) := by
  rw [Matrix.inner_toEuclideanLin_eq_inner_transpose, real_inner_comm,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hdiff : (Φᵀ.toEuclideanLin (y - Φ.toEuclideanLin g₀)).ofLp =
      Φᵀ *ᵥ y.ofLp - (Φᵀ * Φ) *ᵥ g₀.ofLp := by
    rw [map_sub, WithLp.ofLp_sub, ← Matrix.mul_toEuclideanLin_apply]
    rfl
  rw [hdiff]

/-- Exact quadratic completion identity for the ordinary least-squares objective around any
solution `g₀` of the normal equations `(Φᵀ * Φ) *ᵥ g₀.ofLp = Φᵀ *ᵥ y.ofLp`. -/
theorem lsObjective_completion {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {g₀ : EuclideanSpace ℝ (Fin ng)}
    (hg₀ : (Φᵀ * Φ) *ᵥ g₀.ofLp = Φᵀ *ᵥ y.ofLp) (g : EuclideanSpace ℝ (Fin ng)) :
    lsObjective Φ y g = lsObjective Φ y g₀ + ‖Φ.toEuclideanLin (g - g₀)‖ ^ 2 := by
  have hdecomp : y - Φ.toEuclideanLin g =
      (y - Φ.toEuclideanLin g₀) - Φ.toEuclideanLin (g - g₀) := by
    rw [map_sub]; abel
  have horth : ⟪y - Φ.toEuclideanLin g₀, Φ.toEuclideanLin (g - g₀)⟫_ℝ = 0 := by
    rw [inner_residual_toEuclideanLin, hg₀, sub_self, dotProduct_zero]
  rw [lsObjective_def, lsObjective_def, hdecomp, norm_sub_sq_real, horth]
  ring

/-- Global minimizers of `lsObjective Φ y` are characterized by the normal equations
`(Φᵀ * Φ) *ᵥ g.ofLp = Φᵀ *ᵥ y.ofLp`. -/
theorem isMinOn_lsObjective_iff {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (g : EuclideanSpace ℝ (Fin ng)) :
    IsMinOn (lsObjective Φ y) Set.univ g ↔ (Φᵀ * Φ) *ᵥ g.ofLp = Φᵀ *ᵥ y.ofLp := by
  refine ⟨fun hmin ↦ ?_, fun hnorm g' _ ↦ ?_⟩
  · by_contra hne
    let r : EuclideanSpace ℝ (Fin ng) :=
      (EuclideanSpace.equiv (Fin ng) ℝ).symm ((Φᵀ * Φ) *ᵥ g.ofLp - Φᵀ *ᵥ y.ofLp)
    have hr_ne : r ≠ 0 := fun hr0 ↦ hne <| by
      have hof : r.ofLp = 0 := congrArg WithLp.ofLp hr0
      exact sub_eq_zero.mp hof
    set c : ℝ := ‖r‖ ^ 2
    set a : ℝ := ‖Φ.toEuclideanLin r‖ ^ 2
    have hc_pos : 0 < c := sq_pos_iff.mpr (norm_ne_zero_iff.mpr hr_ne)
    set t : ℝ := -c / (a + 1)
    have hexp : lsObjective Φ y (g + t • r) =
        lsObjective Φ y g + 2 * t * c + t ^ 2 * a := by
      have hdecomp : y - Φ.toEuclideanLin (g + t • r) =
          (y - Φ.toEuclideanLin g) - t • Φ.toEuclideanLin r := by
        rw [map_add, map_smul]; abel
      have hcross : ⟪y - Φ.toEuclideanLin g, t • Φ.toEuclideanLin r⟫_ℝ = -t * c := by
        rw [inner_smul_right, inner_residual_toEuclideanLin]
        have hr_dot : r.ofLp ⬝ᵥ (Φᵀ *ᵥ y.ofLp - (Φᵀ * Φ) *ᵥ g.ofLp) = -c := by
          have hneg : Φᵀ *ᵥ y.ofLp - (Φᵀ * Φ) *ᵥ g.ofLp = -r.ofLp := by
            change _ = -((Φᵀ * Φ) *ᵥ g.ofLp - Φᵀ *ᵥ y.ofLp)
            abel
          rw [hneg, dotProduct_neg]
          have hnorm_sq : r.ofLp ⬝ᵥ r.ofLp = c := by
            change r.ofLp ⬝ᵥ star r.ofLp = ‖r‖ ^ 2
            rw [← EuclideanSpace.inner_eq_star_dotProduct, real_inner_self_eq_norm_sq]
          rw [hnorm_sq]
        rw [hr_dot]; ring
      rw [lsObjective_def, lsObjective_def, hdecomp, norm_sub_sq_real, hcross, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      dsimp only [a]
      ring
    have hlt : lsObjective Φ y (g + t • r) < lsObjective Φ y g := by
      have ha_nonneg : 0 ≤ a := sq_nonneg _
      have hval : 2 * t * c + t ^ 2 * a = -(c ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
        dsimp only [t]
        field_simp [show (a + 1 : ℝ) ≠ 0 by linarith]
        ring
      have hneg_diff : 2 * t * c + t ^ 2 * a < 0 := by
        rw [hval]
        exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (sq_pos_of_pos hc_pos) (by linarith)))
          (sq_pos_of_pos (by linarith))
      linarith
    exact hlt.not_ge (hmin (Set.mem_univ (g + t • r)))
  · change lsObjective Φ y g ≤ lsObjective Φ y g'
    rw [lsObjective_completion Φ y hnorm g']
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- Existence of a global minimizer of `lsObjective Φ y` for any matrix `Φ` (even when `Φᵀ * Φ`
is singular), constructed via orthogonal projection onto the range of `Φ.toEuclideanLin`. -/
theorem exists_isMinOn_lsObjective {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) :
    ∃ g : EuclideanSpace ℝ (Fin ng), IsMinOn (lsObjective Φ y) Set.univ g := by
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin nd)) := LinearMap.range Φ.toEuclideanLin
  have hmem : U.starProjection y ∈ U := U.starProjection_apply_mem y
  obtain ⟨g₀, hg₀⟩ := LinearMap.mem_range.mp hmem
  refine ⟨g₀, (isMinOn_lsObjective_iff Φ y g₀).mpr ?_⟩
  have horth : ∀ x : EuclideanSpace ℝ (Fin ng),
      ⟪y - Φ.toEuclideanLin g₀, Φ.toEuclideanLin x⟫_ℝ = 0 := fun x ↦ by
    rw [hg₀]
    exact U.starProjection_inner_eq_zero y (Φ.toEuclideanLin x)
      (LinearMap.mem_range_self Φ.toEuclideanLin x)
  have hdiff : (Φᵀ * Φ) *ᵥ g₀.ofLp - Φᵀ *ᵥ y.ofLp = 0 := by
    let r : EuclideanSpace ℝ (Fin ng) :=
      (EuclideanSpace.equiv (Fin ng) ℝ).symm ((Φᵀ * Φ) *ᵥ g₀.ofLp - Φᵀ *ᵥ y.ofLp)
    have hdot : r.ofLp ⬝ᵥ ((Φᵀ * Φ) *ᵥ g₀.ofLp - Φᵀ *ᵥ y.ofLp) = 0 := by
      have hr0 := horth r
      rw [inner_residual_toEuclideanLin] at hr0
      have hneg : (Φᵀ * Φ) *ᵥ g₀.ofLp - Φᵀ *ᵥ y.ofLp =
          -(Φᵀ *ᵥ y.ofLp - (Φᵀ * Φ) *ᵥ g₀.ofLp) := by abel
      rw [hneg, dotProduct_neg, hr0, neg_zero]
    have hnorm : ‖r‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      exact hdot
    have hr0 : r = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    exact congrArg WithLp.ofLp hr0
  exact sub_eq_zero.mp hdiff

/-- When `Φᵀ * Φ` is invertible, `gLS Φ y` is a global minimizer of `lsObjective Φ y`. -/
theorem isMinOn_lsObjective_gLS {nd ng : ℕ} {Φ : Matrix (Fin nd) (Fin ng) ℝ}
    (hU : IsUnit (Φᵀ * Φ)) (y : EuclideanSpace ℝ (Fin nd)) :
    IsMinOn (lsObjective Φ y) Set.univ (gLS Φ y) :=
  (isMinOn_lsObjective_iff Φ y (gLS Φ y)).mpr (normalEq_gLS hU y)

/-- When `Φᵀ * Φ` is invertible, any global minimizer of `lsObjective Φ y` equals `gLS Φ y`. -/
theorem eq_gLS_of_isMinOn_lsObjective {nd ng : ℕ} {Φ : Matrix (Fin nd) (Fin ng) ℝ}
    (hU : IsUnit (Φᵀ * Φ)) {y : EuclideanSpace ℝ (Fin nd)} {g : EuclideanSpace ℝ (Fin ng)}
    (hg : IsMinOn (lsObjective Φ y) Set.univ g) : g = gLS Φ y := by
  have hnorm : (Φᵀ * Φ) *ᵥ g.ofLp = (Φᵀ * Φ) *ᵥ (gLS Φ y).ofLp := by
    rw [(isMinOn_lsObjective_iff Φ y g).mp hg, normalEq_gLS hU y]
  exact WithLp.ofLp_injective 2 ((Matrix.mulVec_injective_iff_isUnit.mpr hU) hnorm)

/-- When `Φᵀ * Φ` is invertible, `g` minimizes `lsObjective Φ y` globally if and only if
`g = gLS Φ y`. -/
theorem isMinOn_lsObjective_iff_eq_gLS {nd ng : ℕ} {Φ : Matrix (Fin nd) (Fin ng) ℝ}
    (hU : IsUnit (Φᵀ * Φ)) (y : EuclideanSpace ℝ (Fin nd)) (g : EuclideanSpace ℝ (Fin ng)) :
    IsMinOn (lsObjective Φ y) Set.univ g ↔ g = gLS Φ y :=
  ⟨eq_gLS_of_isMinOn_lsObjective hU, fun h ↦ h ▸ isMinOn_lsObjective_gLS hU y⟩

/-- The ordinary least-squares problem has a unique global minimizer if and only if `Φᵀ * Φ` is
invertible. -/
theorem existsUnique_isMinOn_lsObjective_iff_isUnit {nd ng : ℕ}
    (Φ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd)) :
    (∃! g : EuclideanSpace ℝ (Fin ng), IsMinOn (lsObjective Φ y) Set.univ g) ↔
      IsUnit (Φᵀ * Φ) := by
  refine ⟨fun ⟨g₀, hg₀, huniq⟩ ↦ ?_, fun hU ↦
    ⟨gLS Φ y, isMinOn_lsObjective_gLS hU y, fun g hg ↦ eq_gLS_of_isMinOn_lsObjective hU hg⟩⟩
  by_contra hnot
  have hnot_inj : ¬ Function.Injective (Φᵀ * Φ).mulVec := by
    rwa [Matrix.mulVec_injective_iff_isUnit]
  obtain ⟨v₁, v₂, hv_eq, hv_ne⟩ := Function.not_injective_iff.mp hnot_inj
  let v : EuclideanSpace ℝ (Fin ng) := (EuclideanSpace.equiv (Fin ng) ℝ).symm (v₁ - v₂)
  have hv_ne0 : v ≠ 0 := fun h0 ↦ hv_ne <| sub_eq_zero.mp (congrArg WithLp.ofLp h0)
  have hv_ker : (Φᵀ * Φ) *ᵥ v.ofLp = 0 := by
    change (Φᵀ * Φ) *ᵥ (v₁ - v₂) = 0
    rw [Matrix.mulVec_sub, hv_eq, sub_self]
  have hg₀v : IsMinOn (lsObjective Φ y) Set.univ (g₀ + v) := by
    dsimp only at hg₀
    rw [isMinOn_lsObjective_iff] at hg₀ ⊢
    rw [WithLp.ofLp_add, Matrix.mulVec_add, hg₀, hv_ker, add_zero]
  have heq : g₀ + v = g₀ := huniq (g₀ + v) hg₀v
  exact hv_ne0 (add_left_cancel (heq.trans (add_zero g₀).symm))

/-- Small-sample rank deficiency: whenever the sample size `nd` is strictly smaller than the FIR
order `ng`, the normal matrix `Φᵀ * Φ` is singular. -/
theorem not_isUnit_transpose_mul_self_of_lt {nd ng : ℕ} (h : nd < ng)
    (Φ : Matrix (Fin nd) (Fin ng) ℝ) : ¬ IsUnit (Φᵀ * Φ) := by
  intro hU
  have hinj : Function.Injective Φ.mulVecLin := fun v₁ v₂ hv ↦ by
    have hmul : (Φᵀ * Φ) *ᵥ v₁ = (Φᵀ * Φ) *ᵥ v₂ := by
      simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] using congrArg (Φᵀ *ᵥ ·) hv
    exact (Matrix.mulVec_injective_iff_isUnit.mpr hU) hmul
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_fin_fun] at hle
  omega

/-- Small-sample non-uniqueness: whenever `nd < ng`, the ordinary least-squares problem does not
have a unique global minimizer. -/
theorem not_existsUnique_isMinOn_lsObjective_of_lt {nd ng : ℕ} (h : nd < ng)
    (Φ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd)) :
    ¬ ∃! g : EuclideanSpace ℝ (Fin ng), IsMinOn (lsObjective Φ y) Set.univ g := by
  rw [existsUnique_isMinOn_lsObjective_iff_isUnit]
  exact not_isUnit_transpose_mul_self_of_lt h Φ

private lemma norm_sq_convex_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₁ x₂ : E) {a b : ℝ} (hab : a + b = 1) :
    a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2 - ‖a • x₁ + b • x₂‖ ^ 2 = a * b * ‖x₁ - x₂‖ ^ 2 := by
  have ha : a - a ^ 2 = a * b := by
    rw [show b = 1 - a by linarith]; ring
  have hb : b - b ^ 2 = a * b := by
    rw [show a = 1 - b by linarith]; ring
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, norm_sub_sq_real]
  calc a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2 -
        (a ^ 2 * ‖x₁‖ ^ 2 + 2 * (a * (b * ⟪x₁, x₂⟫_ℝ)) + b ^ 2 * ‖x₂‖ ^ 2)
      = (a - a ^ 2) * ‖x₁‖ ^ 2 + (b - b ^ 2) * ‖x₂‖ ^ 2 - 2 * (a * b) * ⟪x₁, x₂⟫_ℝ := by ring
    _ = a * b * (‖x₁‖ ^ 2 - 2 * ⟪x₁, x₂⟫_ℝ + ‖x₂‖ ^ 2) := by rw [ha, hb]; ring

/-- Convexity of the ordinary least-squares objective `lsObjective Φ y` on `Set.univ`. -/
theorem convexOn_lsObjective {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) : ConvexOn ℝ Set.univ (lsObjective Φ y) := by
  refine ⟨convex_univ, fun g₁ _ g₂ _ a b ha hb hab ↦ ?_⟩
  rw [lsObjective_def, lsObjective_def, lsObjective_def, smul_eq_mul, smul_eq_mul]
  have hlin : y - Φ.toEuclideanLin (a • g₁ + b • g₂) =
      a • (y - Φ.toEuclideanLin g₁) + b • (y - Φ.toEuclideanLin g₂) := by
    calc y - Φ.toEuclideanLin (a • g₁ + b • g₂)
        = (a + b) • y - (a • Φ.toEuclideanLin g₁ + b • Φ.toEuclideanLin g₂) := by
            rw [hab, one_smul, map_add, map_smul, map_smul]
      _ = a • (y - Φ.toEuclideanLin g₁) + b • (y - Φ.toEuclideanLin g₂) := by module
  rw [hlin]
  have hid := norm_sq_convex_identity (y - Φ.toEuclideanLin g₁) (y - Φ.toEuclideanLin g₂) hab
  have hnn : 0 ≤ a * b * ‖(y - Φ.toEuclideanLin g₁) - (y - Φ.toEuclideanLin g₂)‖ ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

end OrdinaryLeastSquares

/-! ### Kernel-Based Regularized Least Squares -/

section RegularizedLeastSquares

/-- Kernel regularization penalty `R(g) = gᵀ K⁻¹ g = kernelVecInner K⁻¹ g g`. -/
def regPenalty {ng : ℕ} (K : Matrix (Fin ng) (Fin ng) ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) : ℝ :=
  kernelVecInner K⁻¹ g g

/-- Unfolded definition of `Papers.arxiv_2105_12516.regPenalty`. -/
theorem regPenalty_def {ng : ℕ} (K : Matrix (Fin ng) (Fin ng) ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) :
    regPenalty K g = kernelVecInner K⁻¹ g g := by rfl

/-- When `K.PosDef`, `regPenalty K g = kernelVecNorm K⁻¹ g ^ 2`. -/
theorem regPenalty_eq_kernelVecNorm_sq {ng : ℕ} {K : Matrix (Fin ng) (Fin ng) ℝ}
    (hK : K.PosDef) (g : EuclideanSpace ℝ (Fin ng)) :
    regPenalty K g = kernelVecNorm K⁻¹ g ^ 2 := by
  rw [regPenalty_def, kernelVecNorm_sq_of_posSemidef hK.inv.posSemidef]

/-- Nonnegativity of `regPenalty K g` when `K.PosDef`. -/
theorem regPenalty_nonneg {ng : ℕ} {K : Matrix (Fin ng) (Fin ng) ℝ}
    (hK : K.PosDef) (g : EuclideanSpace ℝ (Fin ng)) : 0 ≤ regPenalty K g := by
  rw [regPenalty_def]
  exact kernelVecInner_self_nonneg hK.inv.posSemidef g

/-- Regularized least-squares objective `J(g) = ‖y - Φ g‖ ^ 2 + λ * gᵀ K⁻¹ g`. -/
def regObjective {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin ng) (Fin ng) ℝ) (lam : ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) : ℝ :=
  lsObjective Φ y g + lam * regPenalty K g

/-- Unfolded definition of `Papers.arxiv_2105_12516.regObjective`. -/
theorem regObjective_def {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin ng) (Fin ng) ℝ) (lam : ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) :
    regObjective Φ y K lam g = lsObjective Φ y g + lam * regPenalty K g := by rfl

/-- Nonnegativity of `regObjective` when `K.PosDef` and `0 ≤ lam`. -/
theorem regObjective_nonneg {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {lam : ℝ} (hlam : 0 ≤ lam) (g : EuclideanSpace ℝ (Fin ng)) :
    0 ≤ regObjective Φ y K lam g := by
  rw [regObjective_def]
  exact add_nonneg (lsObjective_nonneg Φ y g) (mul_nonneg hlam (regPenalty_nonneg hK g))

/-- Identification of `regObjective` on `toeplitzDesign u nd ng` with
`empiricalLoss y u g + lam * regPenalty K g`. -/
theorem regObjective_eq_empiricalLoss_add {nd ng : ℕ} (y : EuclideanSpace ℝ (Fin nd))
    (u : ℤ → ℝ) (K : Matrix (Fin ng) (Fin ng) ℝ) (lam : ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) :
    regObjective (toeplitzDesign u nd ng) y K lam g =
      empiricalLoss y u g + lam * regPenalty K g := by
  rw [regObjective_def, empiricalLoss_eq_lsObjective]

/-- For `K.PosDef` and `0 < lam`, the regularized normal matrix `Φᵀ * Φ + lam • K⁻¹` is
strictly positive definite. -/
theorem posDef_gram_add_smul_inv {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    (Φᵀ * Φ + lam • K⁻¹).PosDef := by
  have hgram : (Φᵀ * Φ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Φ
  exact Matrix.PosDef.posSemidef_add hgram (hK.inv.smul hlam)

/-- For `K.PosDef` and `0 < lam`, the regularized normal matrix `Φᵀ * Φ + lam • K⁻¹` is
invertible. -/
theorem isUnit_gram_add_smul_inv {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (Φᵀ * Φ + lam • K⁻¹) :=
  (posDef_gram_add_smul_inv Φ hK hlam).isUnit

/-- Closed-form kernel-regularized least-squares estimator
`(Φᵀ * Φ + lam • K⁻¹)⁻¹ *ᵥ (Φᵀ *ᵥ y)`. -/
def gReg {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin ng) (Fin ng) ℝ) (lam : ℝ) :
    EuclideanSpace ℝ (Fin ng) :=
  (EuclideanSpace.equiv (Fin ng) ℝ).symm ((Φᵀ * Φ + lam • K⁻¹)⁻¹ *ᵥ (Φᵀ *ᵥ y.ofLp))

/-- Unfolded definition of `Papers.arxiv_2105_12516.gReg`. -/
theorem gReg_def {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin ng) (Fin ng) ℝ) (lam : ℝ) :
    gReg Φ y K lam =
      (EuclideanSpace.equiv (Fin ng) ℝ).symm ((Φᵀ * Φ + lam • K⁻¹)⁻¹ *ᵥ (Φᵀ *ᵥ y.ofLp)) := by rfl

/-- When `K.PosDef` and `0 < lam`, `gReg Φ y K lam` solves the regularized normal equations
`(Φᵀ * Φ + lam • K⁻¹) *ᵥ (gReg Φ y K lam).ofLp = Φᵀ *ᵥ y.ofLp`. -/
theorem normalEq_gReg {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {lam : ℝ} (hlam : 0 < lam) :
    (Φᵀ * Φ + lam • K⁻¹) *ᵥ (gReg Φ y K lam).ofLp = Φᵀ *ᵥ y.ofLp := by
  rw [gReg_def]
  change (Φᵀ * Φ + lam • K⁻¹) *ᵥ ((Φᵀ * Φ + lam • K⁻¹)⁻¹ *ᵥ (Φᵀ *ᵥ y.ofLp)) = Φᵀ *ᵥ y.ofLp
  have hU := isUnit_gram_add_smul_inv Φ hK hlam
  rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU),
    Matrix.one_mulVec]

/-- Exact quadratic completion identity for `regObjective`: for `K.PosDef` and `0 < lam`,
`regObjective Φ y K lam g = regObjective Φ y K lam g₀ +`
`kernelVecInner (Φᵀ * Φ + lam • K⁻¹) (g - g₀) (g - g₀)` where `g₀ = gReg Φ y K lam`. -/
theorem regObjective_completion {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {lam : ℝ} (hlam : 0 < lam) (g : EuclideanSpace ℝ (Fin ng)) :
    regObjective Φ y K lam g =
      regObjective Φ y K lam (gReg Φ y K lam) +
        kernelVecInner (Φᵀ * Φ + lam • K⁻¹) (g - gReg Φ y K lam) (g - gReg Φ y K lam) := by
  set g₀ := gReg Φ y K lam
  set d := g - g₀
  have hg_eq : g = g₀ + d := (add_sub_cancel g₀ g).symm
  have hsymK : K⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hK.inv.isHermitian
  have hls : lsObjective Φ y g =
      lsObjective Φ y g₀ -
        2 * (d.ofLp ⬝ᵥ (Φᵀ *ᵥ y.ofLp - (Φᵀ * Φ) *ᵥ g₀.ofLp)) +
        d.ofLp ⬝ᵥ (Φᵀ * Φ) *ᵥ d.ofLp := by
    have hdecomp : y - Φ.toEuclideanLin g =
        (y - Φ.toEuclideanLin g₀) - Φ.toEuclideanLin d := by
      rw [hg_eq, map_add]; abel
    have hquad : ‖Φ.toEuclideanLin d‖ ^ 2 = d.ofLp ⬝ᵥ (Φᵀ * Φ) *ᵥ d.ofLp := by
      rw [← Matrix.inner_transpose_mul_self_toEuclideanLin,
        ← kernelVecInner_eq_inner_toEuclideanLin, kernelVecInner_def]
    rw [lsObjective_def, lsObjective_def, hdecomp, norm_sub_sq_real,
      inner_residual_toEuclideanLin, hquad]
  have hpen : regPenalty K g =
      regPenalty K g₀ + 2 * kernelVecInner K⁻¹ d g₀ + kernelVecInner K⁻¹ d d := by
    rw [regPenalty_def, regPenalty_def, hg_eq, kernelVecInner_add_left, kernelVecInner_add_right,
      kernelVecInner_add_right, kernelVecInner_comm_of_isSymm hsymK g₀ d]
    ring
  have hcross : -2 * (d.ofLp ⬝ᵥ (Φᵀ *ᵥ y.ofLp - (Φᵀ * Φ) *ᵥ g₀.ofLp)) +
      lam * (2 * kernelVecInner K⁻¹ d g₀) = 0 := by
    have hnorm := normalEq_gReg Φ y hK hlam
    have hker : kernelVecInner K⁻¹ d g₀ = d.ofLp ⬝ᵥ K⁻¹ *ᵥ g₀.ofLp := kernelVecInner_def K⁻¹ d g₀
    rw [hker]
    have hlin : d.ofLp ⬝ᵥ (Φᵀ * Φ) *ᵥ g₀.ofLp + lam * (d.ofLp ⬝ᵥ K⁻¹ *ᵥ g₀.ofLp) =
        d.ofLp ⬝ᵥ (Φᵀ * Φ + lam • K⁻¹) *ᵥ g₀.ofLp := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hdiff : d.ofLp ⬝ᵥ (Φᵀ *ᵥ y.ofLp - (Φᵀ * Φ) *ᵥ g₀.ofLp) =
        d.ofLp ⬝ᵥ (Φᵀ *ᵥ y.ofLp) - d.ofLp ⬝ᵥ ((Φᵀ * Φ) *ᵥ g₀.ofLp) := dotProduct_sub _ _ _
    linarith [show d.ofLp ⬝ᵥ (Φᵀ * Φ + lam • K⁻¹) *ᵥ g₀.ofLp = d.ofLp ⬝ᵥ (Φᵀ *ᵥ y.ofLp) by
      rw [hnorm]]
  have hquad_sum : d.ofLp ⬝ᵥ (Φᵀ * Φ) *ᵥ d.ofLp + lam * kernelVecInner K⁻¹ d d =
      kernelVecInner (Φᵀ * Φ + lam • K⁻¹) d d := by
    rw [kernelVecInner_def, kernelVecInner_def, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [regObjective_def, regObjective_def, hls, hpen]
  linarith

/-- For `K.PosDef` and `0 < lam`, `gReg Φ y K lam` is a global minimizer of
`regObjective Φ y K lam`. -/
theorem isMinOn_regObjective_gReg {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {lam : ℝ} (hlam : 0 < lam) :
    IsMinOn (regObjective Φ y K lam) Set.univ (gReg Φ y K lam) := by
  intro g _
  change regObjective Φ y K lam (gReg Φ y K lam) ≤ regObjective Φ y K lam g
  rw [regObjective_completion Φ y hK hlam g]
  exact le_add_of_nonneg_right
    (kernelVecInner_self_nonneg (posDef_gram_add_smul_inv Φ hK hlam).posSemidef _)

/-- Uniqueness of the regularized minimizer: for `K.PosDef` and `0 < lam`, every global minimizer
of `regObjective Φ y K lam` equals `gReg Φ y K lam`. -/
theorem eq_gReg_of_isMinOn_regObjective {nd ng : ℕ} {Φ : Matrix (Fin nd) (Fin ng) ℝ}
    {y : EuclideanSpace ℝ (Fin nd)} {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {lam : ℝ} (hlam : 0 < lam) {g : EuclideanSpace ℝ (Fin ng)}
    (hg : IsMinOn (regObjective Φ y K lam) Set.univ g) :
    g = gReg Φ y K lam := by
  have hle : regObjective Φ y K lam g ≤ regObjective Φ y K lam (gReg Φ y K lam) :=
    hg (Set.mem_univ (gReg Φ y K lam))
  rw [regObjective_completion Φ y hK hlam g] at hle
  have hH := posDef_gram_add_smul_inv Φ hK hlam
  have hnn : 0 ≤ kernelVecInner (Φᵀ * Φ + lam • K⁻¹) (g - gReg Φ y K lam) (g - gReg Φ y K lam) :=
    kernelVecInner_self_nonneg hH.posSemidef _
  have hzero : kernelVecInner (Φᵀ * Φ + lam • K⁻¹) (g - gReg Φ y K lam) (g - gReg Φ y K lam) = 0 :=
    le_antisymm (by linarith) hnn
  exact sub_eq_zero.mp ((kernelVecInner_self_eq_zero_iff_of_posDef hH).mp hzero)

/-- Global minimality characterization for `regObjective`: for `K.PosDef` and `0 < lam`,
`g` minimizes `regObjective Φ y K lam` globally if and only if `g = gReg Φ y K lam`. -/
theorem isMinOn_regObjective_iff_eq_gReg {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {lam : ℝ} (hlam : 0 < lam) (g : EuclideanSpace ℝ (Fin ng)) :
    IsMinOn (regObjective Φ y K lam) Set.univ g ↔ g = gReg Φ y K lam :=
  ⟨eq_gReg_of_isMinOn_regObjective hK hlam, fun h ↦ h ▸ isMinOn_regObjective_gReg Φ y hK hlam⟩

/-- Strict convexity of the regularized objective `regObjective Φ y K lam` on `Set.univ`
whenever `K.PosDef` and `0 < lam`. -/
theorem strictConvexOn_regObjective {nd ng : ℕ} (Φ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {lam : ℝ} (hlam : 0 < lam) :
    StrictConvexOn ℝ Set.univ (regObjective Φ y K lam) := by
  refine ⟨convex_univ, fun g₁ _ g₂ _ hne a b ha hb hab ↦ ?_⟩
  have hls_conv := (convexOn_lsObjective Φ y).2 (Set.mem_univ g₁) (Set.mem_univ g₂) ha.le hb.le hab
  simp only [smul_eq_mul] at hls_conv ⊢
  have hsymK : K⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hK.inv.isHermitian
  have ha_id : a - a ^ 2 = a * b := by
    rw [show b = 1 - a by linarith]; ring
  have hb_id : b - b ^ 2 = a * b := by
    rw [show a = 1 - b by linarith]; ring
  have hpen_id : a * regPenalty K g₁ + b * regPenalty K g₂ -
      regPenalty K (a • g₁ + b • g₂) =
      a * b * kernelVecInner K⁻¹ (g₁ - g₂) (g₁ - g₂) := by
    simp only [regPenalty_def, kernelVecInner_add_left, kernelVecInner_add_right,
      kernelVecInner_smul_left, kernelVecInner_smul_right, kernelVecInner_sub_left,
      kernelVecInner_sub_right, kernelVecInner_comm_of_isSymm hsymK g₂ g₁]
    calc a * kernelVecInner K⁻¹ g₁ g₁ + b * kernelVecInner K⁻¹ g₂ g₂ -
          (a * (a * kernelVecInner K⁻¹ g₁ g₁ + b * kernelVecInner K⁻¹ g₁ g₂) +
            b * (a * kernelVecInner K⁻¹ g₁ g₂ + b * kernelVecInner K⁻¹ g₂ g₂))
        = (a - a ^ 2) * kernelVecInner K⁻¹ g₁ g₁ +
            (b - b ^ 2) * kernelVecInner K⁻¹ g₂ g₂ -
            2 * (a * b) * kernelVecInner K⁻¹ g₁ g₂ := by ring
      _ = a * b * (kernelVecInner K⁻¹ g₁ g₁ - 2 * kernelVecInner K⁻¹ g₁ g₂ +
            kernelVecInner K⁻¹ g₂ g₂) := by rw [ha_id, hb_id]; ring
      _ = a * b * ((kernelVecInner K⁻¹ g₁ g₁ - kernelVecInner K⁻¹ g₁ g₂) -
            (kernelVecInner K⁻¹ g₁ g₂ - kernelVecInner K⁻¹ g₂ g₂)) := by ring
  have hpen_pos : 0 < a * b * kernelVecInner K⁻¹ (g₁ - g₂) (g₁ - g₂) :=
    mul_pos (mul_pos ha hb) (kernelVecInner_self_pos hK.inv (sub_ne_zero.mpr hne))
  have hpen_lt : regPenalty K (a • g₁ + b • g₂) < a * regPenalty K g₁ + b * regPenalty K g₂ := by
    linarith
  rw [regObjective_def, regObjective_def, regObjective_def]
  linarith [mul_lt_mul_of_pos_left hpen_lt hlam]

end RegularizedLeastSquares

/-! ### Erratum Counterexample and Ill-Posed Separation Witness -/

section Witnesses

/-- Counterexample demonstrating the omitted matrix inverse in `sec_03_REgSysID.tex:132`
(`\eqref{eqn:RegLS}`): for `nd = 1`, `ng = 1`, `Φ = 1`, `y = ![1]`, `K = 1`, `lam = 1`, all
standing assumptions (`K.PosDef` and `0 < lam`) hold, yet the literal expression without `⁻¹`
evaluates to `2` at coordinate `0` whereas `gReg Φ y K lam 0 = 1 / 2` and the expression without
the inverse fails to minimize `regObjective`. -/
theorem erratum_eqnRegLS_missing_inv_counterexample :
    let Φ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let K : Matrix (Fin 1) (Fin 1) ℝ := 1
    let lam : ℝ := 1
    let gMissing : EuclideanSpace ℝ (Fin 1) :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm ((Φᵀ * Φ + lam • K⁻¹) *ᵥ (Φᵀ *ᵥ y.ofLp))
    K.PosDef ∧ 0 < lam ∧ gMissing 0 = 2 ∧ gReg Φ y K lam 0 = 1 / 2 ∧
      gMissing ≠ gReg Φ y K lam ∧ ¬ IsMinOn (regObjective Φ y K lam) Set.univ gMissing := by
  dsimp only
  set Φ : Matrix (Fin 1) (Fin 1) ℝ := 1
  set y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  set K : Matrix (Fin 1) (Fin 1) ℝ := 1
  set lam : ℝ := 1
  set gMissing : EuclideanSpace ℝ (Fin 1) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm ((Φᵀ * Φ + lam • K⁻¹) *ᵥ (Φᵀ *ᵥ y.ofLp))
  have hK : K.PosDef := Matrix.PosDef.one
  have hlam : (0 : ℝ) < lam := zero_lt_one
  have hmat : Φᵀ * Φ + lam • K⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp [Φ, K, lam, two_smul]
  have hmiss0 : gMissing 0 = 2 := by
    change ((Φᵀ * Φ + lam • K⁻¹) *ᵥ (Φᵀ *ᵥ y.ofLp)) 0 = 2
    rw [hmat, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [Φ, y]
  have hinv_mat : (Φᵀ * Φ + lam • K⁻¹)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hmat]
    refine Matrix.inv_eq_right_inv ?_
    simp [smul_smul]
  have hreg0 : gReg Φ y K lam 0 = 1 / 2 := by
    rw [gReg_def]
    change ((Φᵀ * Φ + lam • K⁻¹)⁻¹ *ᵥ (Φᵀ *ᵥ y.ofLp)) 0 = 1 / 2
    rw [hinv_mat, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [Φ, y]
  have hne : gMissing ≠ gReg Φ y K lam := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    rw [hmiss0, hreg0] at h0
    norm_num at h0
  refine ⟨hK, hlam, hmiss0, hreg0, hne, fun hmin ↦ ?_⟩
  exact hne (eq_gReg_of_isMinOn_regObjective hK hlam hmin)

/-- Non-vacuity and ill-posed separation witness on `Fin 2`: a constant input `u = 1` produces a
rank-1 singular Toeplitz Gram matrix `Φᵀ * Φ` with distinct OLS minimizers `g₁ ≠ g₂`, while
regularizing with `witnessKernelFinTwo` and `lam = 1` yields a strictly positive definite normal
matrix `Φᵀ * Φ + lam • K⁻¹` and a unique regularized minimizer `gReg`. -/
theorem illPosed_ls_vs_reg_separation_fin_two :
    let u : ℤ → ℝ := fun _ ↦ 1
    let Φ : Matrix (Fin 2) (Fin 2) ℝ := toeplitzDesign u 2 2
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let g₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let g₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let K : Matrix (Fin 2) (Fin 2) ℝ := witnessKernelFinTwo
    let lam : ℝ := 1
    ¬ IsUnit (Φᵀ * Φ) ∧ g₁ ≠ g₂ ∧
      IsMinOn (lsObjective Φ y) Set.univ g₁ ∧ IsMinOn (lsObjective Φ y) Set.univ g₂ ∧
      K.PosDef ∧ (Φᵀ * Φ + lam • K⁻¹).PosDef ∧ IsUnit (Φᵀ * Φ + lam • K⁻¹) ∧
      (∀ g : EuclideanSpace ℝ (Fin 2),
        IsMinOn (regObjective Φ y K lam) Set.univ g ↔ g = gReg Φ y K lam) := by
  dsimp only
  set u : ℤ → ℝ := fun _ ↦ 1
  set Φ : Matrix (Fin 2) (Fin 2) ℝ := toeplitzDesign u 2 2
  set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set g₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set g₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  set K : Matrix (Fin 2) (Fin 2) ℝ := witnessKernelFinTwo
  set lam : ℝ := 1
  have hΦ : ∀ i j : Fin 2, Φ i j = 1 := fun i j ↦ by
    simp [Φ, toeplitzDesign_apply, u]
  have hdet0 : (Φᵀ * Φ).det = 0 := by
    have hG : Φᵀ * Φ = Matrix.of fun _ _ : Fin 2 ↦ (2 : ℝ) := by
      ext i j
      simp [Matrix.mul_apply, hΦ]
    rw [hG, Matrix.det_fin_two]
    norm_num
  have hnotU : ¬ IsUnit (Φᵀ * Φ) := fun hU ↦ by
    have hdetU := (Matrix.isUnit_iff_isUnit_det _).mp hU
    rw [hdet0] at hdetU
    exact not_isUnit_zero hdetU
  have hgne : g₁ ≠ g₂ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [g₁, g₂] at h0
  have hg₁_min : IsMinOn (lsObjective Φ y) Set.univ g₁ := by
    intro g _
    have hy₁ : Φ.toEuclideanLin g₁ = y := by
      apply WithLp.ofLp_injective 2
      ext i
      change (Φ *ᵥ g₁.ofLp) i = y i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hΦ, g₁, y]
    rw [lsObjective_def, hy₁, sub_self, norm_zero, zero_pow two_ne_zero]
    exact lsObjective_nonneg Φ y g
  have hg₂_min : IsMinOn (lsObjective Φ y) Set.univ g₂ := by
    intro g _
    have hy₂ : Φ.toEuclideanLin g₂ = y := by
      apply WithLp.ofLp_injective 2
      ext i
      change (Φ *ᵥ g₂.ofLp) i = y i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hΦ, g₂, y]
    rw [lsObjective_def, hy₂, sub_self, norm_zero, zero_pow two_ne_zero]
    exact lsObjective_nonneg Φ y g
  have hK : K.PosDef := witnessKernelFinTwo_posDef
  have hlam : (0 : ℝ) < lam := zero_lt_one
  refine ⟨hnotU, hgne, hg₁_min, hg₂_min, hK, posDef_gram_add_smul_inv Φ hK hlam,
    isUnit_gram_add_smul_inv Φ hK hlam, isMinOn_regObjective_iff_eq_gReg Φ y hK hlam⟩

end Witnesses

end

end Papers.arxiv_2105_12516

end
