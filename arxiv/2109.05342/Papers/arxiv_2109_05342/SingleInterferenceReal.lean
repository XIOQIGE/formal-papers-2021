module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takehiro Kono, Masahiro Yukawa, Tomasz
   Piotrowski, "Relaxed Zero-Forcing Beamformer under Temporally-Correlated Interference",
   arXiv:2109.05342 (v1), https://arxiv.org/abs/2109.05342. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05342.TwoDimReduction

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Analytical MSE Characterization for Single-Interference Real Signals

Exact closed-form beamformers, mean squared error (MSE) formulas, optimal Lagrange multiplier
characterizations, achieved MSE regimes across `γ ≤ 0`, `γ ∈ (0, 1)`, and `γ ≥ 1`, and weight
component sign/norm analysis for real-valued single-interference models from Kono, Yukawa, and
Piotrowski, *Relaxed Zero-Forcing Beamformer under Temporally-Correlated Interference*
(`arXiv:2109.05342v1`), Sections 4.2 and 4.4.1--4.4.2.

## Main declarations

- **Analytical Parameters and Formulas**: `realDelta`, `singleInterfDenom`, `realGamma`,
  `realOptimalLambda`, `realRzfMseFormula`, `singleInterfMvdrMse`, `singleInterfZfMse`,
  `singleInterfMmseDrMse`.
- **Two-Dimensional Closed Forms (Lemma 2 & Proposition 1)**: `realTwoDimRzf`, `realTwoDimMmseDr`,
  `realTwoDimMvdr`, `realTwoDimRzf_eq_rzfBeamformerOfLambda`,
  `realTwoDimMmseDr_eq_mmseDrBeamformer`, `realTwoDimMvdr_eq_mvdrBeamformer`,
  `realTwoDimMvdr_eq_sub`.
- **Main Theorems (Theorems 1 & 2, Lemma 2)**: `realRzfMseFormula_eq_mmseDr_add_sq`,
  `realRzfMseFormula_isMinOn`, `beamformerMSE_rzf_real_eq`, `beamformerMSE_mvdr_real_eq`,
  `beamformerMSE_mmseDr_real_eq`, `beamformerMSE_zf_real_eq`, `achieved_mse_real_eq`,
  `singleInterfMmseDrMse_eq_mvdr_sub`, `singleInterfMmseDrMse_eq_zf_sub`.
- **Sign and Norm Suppression Analysis (Remark 4)**: `realTwoDimRzf_coordZero_sign_uncorr`,
  `realTwoDimRzf_norm_sq_lt_mvdr_and_zf`.

## Source correspondence

Anchored to `yukawa_correctionSept11.tex`:
- Section 4.2, Theorem 1 (eqs. (14)--(18)): `realDelta`, `singleInterfDenom`, `realGamma`,
  `realOptimalLambda`, `realRzfMseFormula`, `realRzfMseFormula_isMinOn`,
  `beamformerMSE_rzf_real_eq`.
- Section 4.2, Theorem 2 (eqs. (19)--(24)): `singleInterfMvdrMse`, `singleInterfZfMse`,
  `singleInterfMmseDrMse`, `beamformerMSE_mvdr_real_eq`, `beamformerMSE_mmseDr_real_eq`,
  `beamformerMSE_zf_real_eq`, `achieved_mse_real_eq`, `singleInterfMmseDrMse_eq_mvdr_sub`,
  `singleInterfMmseDrMse_eq_zf_sub`.
- Section 4.4.1, Lemma 2 (eqs. (31)--(35)): `realTwoDimRzf`,
  `realTwoDimRzf_eq_rzfBeamformerOfLambda`.
- Section 4.4.2, Proposition 1 (eqs. (38)--(41)) & Remark 4: `realTwoDimMmseDr`,
  `realTwoDimMvdr`, `realTwoDimMmseDr_eq_mmseDrBeamformer`, `realTwoDimMvdr_eq_mvdrBeamformer`,
  `realTwoDimMvdr_eq_sub`, `realTwoDimRzf_coordZero_sign_uncorr`,
  `realTwoDimRzf_norm_sq_lt_mvdr_and_zf`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix ComplexOrder Topology

namespace Papers.arxiv_2109_05342

section RealDefinitions

/-- Auxiliary parameter `δ = σₙ² tan τ - c₁ cos τ` in the real single-interference case. -/
@[expose]
noncomputable def realDelta (σnSq τ c₁ : ℝ) : ℝ :=
  σnSq * Real.tan τ - c₁ * Real.cos τ

/-- Denominator `g(λ) = cos² τ * λ + σ₁² cos² τ + σₙ²` in the single-interference MSE formula. -/
@[expose]
noncomputable def singleInterfDenom (σ₁Sq σnSq τ lam : ℝ) : ℝ :=
  Real.cos τ ^ 2 * lam + σ₁Sq * Real.cos τ ^ 2 + σnSq

/-- Definitional equation for `singleInterfDenom`. -/
theorem singleInterfDenom_def (σ₁Sq σnSq τ lam : ℝ) :
    singleInterfDenom σ₁Sq σnSq τ lam =
      Real.cos τ ^ 2 * lam + σ₁Sq * Real.cos τ ^ 2 + σnSq :=
  rfl

/-- Regime ratio `γ = (σₙ² tan τ) / δ` for `δ ≠ 0` in the real single-interference case. -/
@[expose]
noncomputable def realGamma (σnSq τ c₁ : ℝ) : ℝ :=
  σnSq * Real.tan τ / realDelta σnSq τ c₁

/-- Optimal Lagrange multiplier `λ_ε` in the real single-interference case when `γ > 0`:
`-c₁ (σ₁² cos² τ + σₙ²) / (σₙ² sin τ)` for `γ ∈ (0, 1)` and `0` for `γ ≥ 1`. -/
@[expose]
noncomputable def realOptimalLambda (σ₁Sq σnSq τ c₁ : ℝ) : ℝ :=
  if realGamma σnSq τ c₁ ∈ Set.Ioo 0 1 then
    -(c₁ * (σ₁Sq * Real.cos τ ^ 2 + σnSq)) / (σnSq * Real.sin τ)
  else 0

/-- Closed-form MSE `MSE(λ)` as a function of the Lagrange multiplier `λ` in the real
single-interference case. -/
@[expose]
noncomputable def realRzfMseFormula (σ₁Sq σnSq τ c₁ lam : ℝ) : ℝ :=
  (realDelta σnSq τ c₁) ^ 2 * (σ₁Sq * Real.cos τ ^ 2 + σnSq) /
    (singleInterfDenom σ₁Sq σnSq τ lam) ^ 2 -
    2 * σnSq * realDelta σnSq τ c₁ * Real.tan τ / singleInterfDenom σ₁Sq σnSq τ lam +
    σnSq * (Real.tan τ ^ 2 + 1)

/-- Achieved MSE of the MVDR beamformer in the single-interference case. -/
@[expose]
noncomputable def singleInterfMvdrMse (σ₁Sq σnSq τ c₁NormSq : ℝ) : ℝ :=
  (σnSq * (σ₁Sq + σnSq) + c₁NormSq * Real.cos τ ^ 2) / (σ₁Sq * Real.cos τ ^ 2 + σnSq)

/-- Definitional equation for `singleInterfMvdrMse`. -/
theorem singleInterfMvdrMse_def (σ₁Sq σnSq τ c₁NormSq : ℝ) :
    singleInterfMvdrMse σ₁Sq σnSq τ c₁NormSq =
      (σnSq * (σ₁Sq + σnSq) + c₁NormSq * Real.cos τ ^ 2) / (σ₁Sq * Real.cos τ ^ 2 + σnSq) :=
  rfl

/-- Achieved MSE of the ZF beamformer in the single-interference case. -/
@[expose]
noncomputable def singleInterfZfMse (σnSq τ : ℝ) : ℝ :=
  σnSq * (Real.tan τ ^ 2 + 1)

/-- Definitional equation for `singleInterfZfMse`. -/
theorem singleInterfZfMse_def (σnSq τ : ℝ) :
    singleInterfZfMse σnSq τ = σnSq * (Real.tan τ ^ 2 + 1) :=
  rfl

/-- Achieved MSE of the MMSE-DR beamformer in the single-interference case. -/
@[expose]
noncomputable def singleInterfMmseDrMse (σ₁Sq σnSq τ : ℝ) : ℝ :=
  σnSq * (σ₁Sq + σnSq) / (σ₁Sq * Real.cos τ ^ 2 + σnSq)

/-- Definitional equation for `singleInterfMmseDrMse`. -/
theorem singleInterfMmseDrMse_def (σ₁Sq σnSq τ : ℝ) :
    singleInterfMmseDrMse σ₁Sq σnSq τ =
      σnSq * (σ₁Sq + σnSq) / (σ₁Sq * Real.cos τ ^ 2 + σnSq) :=
  rfl

/-- Closed-form 2D real RZF beamformer `w_RZF(λ)` for `h₀ = [0, 1]ᵀ`, `h₁ = [cos τ, sin τ]ᵀ`. -/
@[expose]
noncomputable def realTwoDimRzf (σ₁Sq σnSq τ c₁ lam : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-(Real.cos τ * ((σ₁Sq + lam) * Real.sin τ + c₁)) /
      ((σ₁Sq + lam) * Real.cos τ ^ 2 + σnSq), 1]

/-- Closed-form 2D real MMSE-DR beamformer for `h₀ = [0, 1]ᵀ`, `h₁ = [cos τ, sin τ]ᵀ`. -/
@[expose]
noncomputable def realTwoDimMmseDr (σ₁Sq σnSq τ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(σ₁Sq * Real.sin τ * Real.cos τ) / (σ₁Sq * Real.cos τ ^ 2 + σnSq), 1]

/-- Closed-form 2D real MVDR beamformer for `h₀ = [0, 1]ᵀ`, `h₁ = [cos τ, sin τ]ᵀ`. -/
@[expose]
noncomputable def realTwoDimMvdr (σ₁Sq σnSq τ c₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-(Real.cos τ * (σ₁Sq * Real.sin τ + c₁)) / (σ₁Sq * Real.cos τ ^ 2 + σnSq), 1]

/-- `singleInterfDenom` is strictly positive whenever `0 < σnSq` and `0 ≤ σ₁Sq`, `0 ≤ lam`. -/
theorem singleInterfDenom_pos {σ₁Sq σnSq τ lam : ℝ} (hσ₁ : 0 ≤ σ₁Sq) (hσn : 0 < σnSq)
    (hlam : 0 ≤ lam) :
    0 < singleInterfDenom σ₁Sq σnSq τ lam := by
  unfold singleInterfDenom
  have h1 : 0 ≤ Real.cos τ ^ 2 * lam := mul_nonneg (sq_nonneg _) hlam
  have h2 : 0 ≤ σ₁Sq * Real.cos τ ^ 2 := mul_nonneg hσ₁ (sq_nonneg _)
  linarith

/-- Strict monotonicity of `singleInterfDenom` in `lam` when `Real.cos τ ≠ 0`. -/
theorem singleInterfDenom_strictMono {σ₁Sq σnSq τ : ℝ} (hcos : Real.cos τ ≠ 0) :
    StrictMono (singleInterfDenom σ₁Sq σnSq τ) := by
  intro a b hab
  unfold singleInterfDenom
  have hc2 : 0 < Real.cos τ ^ 2 := sq_pos_of_ne_zero hcos
  nlinarith

/-- Difference formula `w_MVDR = w_MMSE-DR - [c₁ cos τ / (σ₁² cos² τ + σₙ²), 0]ᵀ` in 2D real
coordinates. -/
theorem realTwoDimMvdr_eq_sub (σ₁Sq σnSq τ c₁ : ℝ) :
    realTwoDimMvdr σ₁Sq σnSq τ c₁ =
      realTwoDimMmseDr σ₁Sq σnSq τ -
        WithLp.toLp 2 ![c₁ * Real.cos τ / (σ₁Sq * Real.cos τ ^ 2 + σnSq), 0] := by
  ext i
  fin_cases i
  · simp [realTwoDimMvdr, realTwoDimMmseDr]
    ring
  · simp [realTwoDimMvdr, realTwoDimMmseDr]

/-- Exact algebraic relation between `MSE_MMSE-DR` and `MSE_MVDR`. -/
theorem singleInterfMmseDrMse_eq_mvdr_sub (σ₁Sq σnSq τ c₁NormSq : ℝ) :
    singleInterfMmseDrMse σ₁Sq σnSq τ =
      singleInterfMvdrMse σ₁Sq σnSq τ c₁NormSq -
        c₁NormSq * Real.cos τ ^ 2 / (σ₁Sq * Real.cos τ ^ 2 + σnSq) := by
  unfold singleInterfMmseDrMse singleInterfMvdrMse
  ring

/-- Exact algebraic relation between `MSE_MMSE-DR` and `MSE_ZF` for `Real.cos τ ≠ 0`. -/
theorem singleInterfMmseDrMse_eq_zf_sub {σ₁Sq σnSq τ : ℝ} (hcos : Real.cos τ ≠ 0)
    (hden : σ₁Sq * Real.cos τ ^ 2 + σnSq ≠ 0) :
    singleInterfMmseDrMse σ₁Sq σnSq τ =
      singleInterfZfMse σnSq τ -
        σnSq ^ 2 * Real.tan τ ^ 2 / (σ₁Sq * Real.cos τ ^ 2 + σnSq) := by
  unfold singleInterfMmseDrMse singleInterfZfMse
  rw [Real.tan_eq_sin_div_cos]
  have hsc : Real.sin τ ^ 2 + Real.cos τ ^ 2 = 1 := Real.sin_sq_add_cos_sq τ
  field_simp [hcos, hden]
  ring_nf
  have hsc2 : Real.sin τ ^ 2 = 1 - Real.cos τ ^ 2 := by linarith
  rw [hsc2]
  ring

end RealDefinitions

section RealTwoDimClosedForms

private lemma cos_pos_of_mem_Ioo_pi_half {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < Real.cos τ :=
  Real.cos_pos_of_mem_Ioo hτ

lemma abs_sin_lt_one_of_mem_Ioo_pi_half {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    |Real.sin τ| < 1 := by
  have hcos : 0 < Real.cos τ := cos_pos_of_mem_Ioo_pi_half hτ
  have hsc : Real.sin τ ^ 2 + Real.cos τ ^ 2 = 1 := Real.sin_sq_add_cos_sq τ
  have hsin2 : Real.sin τ ^ 2 < 1 := by nlinarith [sq_pos_of_pos hcos]
  rw [← sq_abs] at hsin2
  nlinarith [abs_nonneg (Real.sin τ)]

/-- Closed-form verification of the 2D real RZF beamformer `w_RZF(λ)`. -/
theorem realTwoDimRzf_eq_rzfBeamformerOfLambda {σ₀Sq σ₁Sq σnSq τ c₁ lam : ℝ}
    (hτ : τ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hσ₀ : 0 < σ₀Sq) (hσ₁ : 0 ≤ σ₁Sq) (hσn : 0 < σnSq)
    (hc₁ : c₁ ^ 2 ≤ σ₀Sq * σ₁Sq) (hlam : 0 ≤ lam) :
    let h₀ := canonicalTwoDir₀ ℝ
    let h₁ := canonicalTwoDir₁Real τ
    let R₂ := twoDimSignalCovMatrix σ₀Sq σnSq c₁ (Matrix.of ![![σ₁Sq]]) h₀ h₁
    rzfBeamformerOfLambda R₂ h₀ (interferenceMatrix (fun _ : Fin 1 => h₁)) lam =
      realTwoDimRzf σ₁Sq σnSq τ c₁ lam := by
  intro h₀ h₁ R₂
  have hcos_pos : 0 < Real.cos τ := cos_pos_of_mem_Ioo_pi_half hτ
  have hden_pos : 0 < (σ₁Sq + lam) * Real.cos τ ^ 2 + σnSq := by
    have : 0 ≤ (σ₁Sq + lam) * Real.cos τ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hR₂_pos : R₂.PosDef := by
    have hS : (sourceCovMatrix σ₀Sq (fun _ : Fin 1 => c₁) (Matrix.of ![![σ₁Sq]])).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · ext a b
        fin_cases a <;> fin_cases b <;> simp [sourceCovMatrix_def]
      · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, sourceCovMatrix_zero_zero,
          sourceCovMatrix_zero_succ, sourceCovMatrix_succ_zero, sourceCovMatrix_succ_succ,
          Matrix.of_apply, Matrix.cons_val_zero, RCLike.ofReal_real_eq_id, id_eq, star_trivial]
        have hfin : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := rfl
        rw [hfin]
        have hquad : σ₀Sq * (x 0 * (σ₀Sq * x 0 + c₁ * x 1) +
            x 1 * (c₁ * x 0 + σ₁Sq * x 1)) =
            (σ₀Sq * x 0 + c₁ * x 1) ^ 2 + (σ₀Sq * σ₁Sq - c₁ ^ 2) * x 1 ^ 2 := by ring
        have hnonneg : 0 ≤ (σ₀Sq * x 0 + c₁ * x 1) ^ 2 +
            (σ₀Sq * σ₁Sq - c₁ ^ 2) * x 1 ^ 2 :=
          add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hc₁) (sq_nonneg _))
        nlinarith [hσ₀, hnonneg]
    exact ((Matrix.PosDef.one (n := Fin 2) (R := ℝ)).smul hσn).add_mul_posSemidef_mul_conjTranspose
      hS (channelMatrix h₀ (fun _ : Fin 1 => h₁))
  let M := rzfRegMatrix R₂ (interferenceMatrix (fun _ : Fin 1 => h₁)) lam
  have hM : M.PosDef := rzfRegMatrix_posDef hR₂_pos _ hlam
  let wStar := realTwoDimRzf σ₁Sq σnSq τ c₁ lam
  have hwStar_mem : wStar ∈ DistortionlessSet h₀ := by
    simp [DistortionlessSet_def, wStar, realTwoDimRzf, h₀, canonicalTwoDir₀_def, PiLp.inner_apply]
  have hh₀_ne : h₀ ≠ 0 := fun h => by
    have := norm_canonicalTwoDir₀ ℝ
    change ‖h₀‖ = 1 at this
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hMw0 : (M *ᵥ wStar.ofLp) 0 = 0 := by
    change ((rzfRegMatrix (twoDimSignalCovMatrix σ₀Sq σnSq c₁ (Matrix.of ![![σ₁Sq]]) h₀ h₁)
      (interferenceMatrix (fun _ : Fin 1 => h₁)) lam) *ᵥ wStar.ofLp) 0 = 0
    simp only [rzfRegMatrix_def, twoDimSignalCovMatrix_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.mul_apply,
      Matrix.conjTranspose_apply, RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul, h₀, h₁,
      canonicalTwoDir₀_def, canonicalTwoDir₁Real_def, channelMatrix_zero, channelMatrix_succ,
      sourceCovMatrix_zero_zero, sourceCovMatrix_zero_succ, sourceCovMatrix_succ_zero,
      sourceCovMatrix_succ_succ, interferenceMatrix_apply, Matrix.of_apply,
      Matrix.cons_val_zero, wStar, realTwoDimRzf, PiLp.toLp_apply, star_trivial]
    simp only [Fin.succ_zero_eq_one, Matrix.cons_val_one]
    simp only [Matrix.cons_val_zero,
      Matrix.one_apply_ne (by decide : (0 : Fin (1 + 1)) ≠ Fin.succ 0)]
    field_simp [hden_pos.ne']
    ring
  have horth : ∀ w ∈ DistortionlessSet h₀, ⟪w - wStar, M.toEuclideanLin wStar⟫_ℝ = 0 := by
    intro w hw
    have hw1 : w 1 = 1 := by
      have := (mem_distortionlessSet_iff h₀ w).mp hw
      simpa [h₀, canonicalTwoDir₀_def, PiLp.inner_apply] using this
    have hwStar1 : wStar 1 = 1 := rfl
    simp only [PiLp.inner_apply, PiLp.sub_apply, Fin.sum_univ_two, hw1, hwStar1, sub_self,
      RCLike.inner_apply, starRingEnd_apply, star_trivial]
    rw [mul_zero, add_zero]
    change (M *ᵥ wStar.ofLp) 0 * (w 0 - wStar 0) = 0
    rw [hMw0, zero_mul]
  obtain ⟨_, hmin₁, _⟩ := posDef_distortionless_isUniqueMinOn hM hh₀_ne
  obtain ⟨_, huniq₂⟩ := posDef_quad_isUniqueMinOn hM hwStar_mem horth
  exact huniq₂ _ (posDef_distortionless_isUniqueMinOn hM hh₀_ne).1 (hmin₁ hwStar_mem)

/-- Closed-form verification of the 2D real MMSE-DR beamformer (Proposition 1). -/
theorem realTwoDimMmseDr_eq_mmseDrBeamformer {σ₁Sq σnSq τ : ℝ}
    (_hτ : τ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hσ₁ : 0 < σ₁Sq) (hσn : 0 < σnSq) :
    let h₀ := canonicalTwoDir₀ ℝ
    let h₁ := canonicalTwoDir₁Real τ
    let Rtilde₂ := twoDimDistortionlessMseMatrix σnSq h₁ (Matrix.of ![![σ₁Sq]])
    mmseDrBeamformer Rtilde₂ h₀ = realTwoDimMmseDr σ₁Sq σnSq τ := by
  intro h₀ h₁ Rtilde₂
  have hden_pos : 0 < σ₁Sq * Real.cos τ ^ 2 + σnSq := by
    have : 0 ≤ σ₁Sq * Real.cos τ ^ 2 := mul_nonneg hσ₁.le (sq_nonneg _)
    linarith
  have hC : (Matrix.of ![![σ₁Sq]] : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext a b; fin_cases a; fin_cases b; rfl, fun x => ?_⟩
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, star_trivial]
    have hsq : x 0 * (σ₁Sq * x 0) = σ₁Sq * x 0 ^ 2 := by ring
    rw [hsq]
    exact mul_nonneg hσ₁.le (sq_nonneg _)
  have hRtilde₂ : Rtilde₂.PosDef := by
    dsimp only [Rtilde₂]
    rw [twoDimDistortionlessMseMatrix_def, distortionlessMseMatrix_def]
    exact ((Matrix.PosDef.one (n := Fin 2) (R := ℝ)).smul hσn).add_mul_posSemidef_mul_conjTranspose
      hC.transpose (interferenceMatrix (fun _ : Fin 1 => h₁))
  let wStar := realTwoDimMmseDr σ₁Sq σnSq τ
  have hwStar_mem : wStar ∈ DistortionlessSet h₀ := by
    simp [DistortionlessSet_def, wStar, realTwoDimMmseDr, h₀, canonicalTwoDir₀_def,
      PiLp.inner_apply]
  have hh₀_ne : h₀ ≠ 0 := fun h => by
    have := norm_canonicalTwoDir₀ ℝ
    change ‖h₀‖ = 1 at this
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hRw0 : (Rtilde₂ *ᵥ wStar.ofLp) 0 = 0 := by
    change ((twoDimDistortionlessMseMatrix σnSq h₁ (Matrix.of ![![σ₁Sq]])) *ᵥ wStar.ofLp) 0 = 0
    rw [twoDimDistortionlessMseMatrix_def, distortionlessMseMatrix_def]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
      interferenceMatrix_apply, RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul,
      h₁, canonicalTwoDir₁Real_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, wStar, realTwoDimMmseDr, PiLp.toLp_apply, star_trivial]
    field_simp [hden_pos.ne']
    ring
  have horth : ∀ w ∈ DistortionlessSet h₀, ⟪w - wStar, Rtilde₂.toEuclideanLin wStar⟫_ℝ = 0 := by
    intro w hw
    have hw1 : w 1 = 1 := by
      have := (mem_distortionlessSet_iff h₀ w).mp hw
      simpa [h₀, canonicalTwoDir₀_def, PiLp.inner_apply] using this
    have hwStar1 : wStar 1 = 1 := rfl
    simp only [PiLp.inner_apply, PiLp.sub_apply, Fin.sum_univ_two, hw1, hwStar1, sub_self,
      RCLike.inner_apply, starRingEnd_apply, star_trivial]
    rw [mul_zero, add_zero]
    change (Rtilde₂ *ᵥ wStar.ofLp) 0 * (w 0 - wStar 0) = 0
    rw [hRw0, zero_mul]
  obtain ⟨_, hmin₁, _⟩ := posDef_distortionless_isUniqueMinOn hRtilde₂ hh₀_ne
  obtain ⟨_, huniq₂⟩ := posDef_quad_isUniqueMinOn hRtilde₂ hwStar_mem horth
  exact huniq₂ _ (posDef_distortionless_isUniqueMinOn hRtilde₂ hh₀_ne).1 (hmin₁ hwStar_mem)

/-- Closed-form verification of the 2D real MVDR beamformer (Proposition 1). -/
theorem realTwoDimMvdr_eq_mvdrBeamformer {σ₀Sq σ₁Sq σnSq τ c₁ : ℝ}
    (hτ : τ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hσ₀ : 0 < σ₀Sq) (hσ₁ : 0 < σ₁Sq) (hσn : 0 < σnSq)
    (hc₁ : c₁ ^ 2 ≤ σ₀Sq * σ₁Sq) :
    let h₀ := canonicalTwoDir₀ ℝ
    let h₁ := canonicalTwoDir₁Real τ
    let R₂ := twoDimSignalCovMatrix σ₀Sq σnSq c₁ (Matrix.of ![![σ₁Sq]]) h₀ h₁
    mvdrBeamformer R₂ h₀ = realTwoDimMvdr σ₁Sq σnSq τ c₁ := by
  have h0 := realTwoDimRzf_eq_rzfBeamformerOfLambda hτ hσ₀ hσ₁.le hσn hc₁ le_rfl
  simpa only [rzfBeamformerOfLambda_zero, realTwoDimRzf, add_zero, realTwoDimMvdr] using h0

/-- Closed-form verification of the 2D real ZF beamformer `[-tan τ, 1]ᵀ`. -/
theorem realTwoDimZf_eq_zfBeamformer {σ₀Sq σ₁Sq σnSq τ c₁ : ℝ}
    (hτ : τ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hσ₀ : 0 < σ₀Sq) (_hσ₁ : 0 < σ₁Sq) (hσn : 0 < σnSq)
    (hc₁ : c₁ ^ 2 ≤ σ₀Sq * σ₁Sq) :
    let h₀ := canonicalTwoDir₀ ℝ
    let h₁ := canonicalTwoDir₁Real τ
    let R₂ := twoDimSignalCovMatrix σ₀Sq σnSq c₁ (Matrix.of ![![σ₁Sq]]) h₀ h₁
    zfBeamformer R₂ h₀ (interferenceMatrix (fun _ : Fin 1 => h₁)) =
      WithLp.toLp 2 ![-Real.tan τ, 1] := by
  intro h₀ h₁ R₂
  have hcos_pos : 0 < Real.cos τ := cos_pos_of_mem_Ioo_pi_half hτ
  have hsin_lt : |Real.sin τ| < 1 := abs_sin_lt_one_of_mem_Ioo_pi_half hτ
  have hz : ⟪h₀, h₁⟫_ℝ = Real.sin τ := inner_canonicalTwoDir₀_dir₁Real τ
  have hH : Function.Injective
      (augChannelMatrix h₀ (interferenceMatrix (fun _ : Fin 1 => h₁))).mulVec := by
    rw [augChannelMatrix_interferenceMatrix]
    exact injective_channelMatrix_two (norm_canonicalTwoDir₀ ℝ) (norm_canonicalTwoDir₁Real τ)
      hz (by simpa using hsin_lt)
  have hR₂_pos : R₂.PosDef := by
    have hS : (sourceCovMatrix σ₀Sq (fun _ : Fin 1 => c₁) (Matrix.of ![![σ₁Sq]])).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · ext a b
        fin_cases a <;> fin_cases b <;> simp [sourceCovMatrix_def]
      · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, sourceCovMatrix_zero_zero,
          sourceCovMatrix_zero_succ, sourceCovMatrix_succ_zero, sourceCovMatrix_succ_succ,
          Matrix.of_apply, Matrix.cons_val_zero, RCLike.ofReal_real_eq_id, id_eq, star_trivial]
        have hfin : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := rfl
        rw [hfin]
        have hquad : σ₀Sq * (x 0 * (σ₀Sq * x 0 + c₁ * x 1) +
            x 1 * (c₁ * x 0 + σ₁Sq * x 1)) =
            (σ₀Sq * x 0 + c₁ * x 1) ^ 2 + (σ₀Sq * σ₁Sq - c₁ ^ 2) * x 1 ^ 2 := by ring
        have hnonneg : 0 ≤ (σ₀Sq * x 0 + c₁ * x 1) ^ 2 +
            (σ₀Sq * σ₁Sq - c₁ ^ 2) * x 1 ^ 2 :=
          add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hc₁) (sq_nonneg _))
        nlinarith [hσ₀, hnonneg]
    exact ((Matrix.PosDef.one (n := Fin 2) (R := ℝ)).smul hσn).add_mul_posSemidef_mul_conjTranspose
      hS (channelMatrix h₀ (fun _ : Fin 1 => h₁))
  let wZf : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.tan τ, 1]
  have hwZf_mem : wZf ∈
      {w ∈ DistortionlessSet h₀ |
        ‖WithLp.toLp 2 ((interferenceMatrix (fun _ : Fin 1 => h₁))ᴴ *ᵥ w.ofLp)‖ ^ 2 ≤ 0} := by
    refine ⟨?_, ?_⟩
    · simp [DistortionlessSet_def, wZf, h₀, canonicalTwoDir₀_def, PiLp.inner_apply]
    · rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        interferenceMatrix_apply, h₁, canonicalTwoDir₁Real_def, wZf, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_trivial, Real.tan_eq_sin_div_cos]
      have hzero : Real.cos τ * -(Real.sin τ / Real.cos τ) + Real.sin τ * 1 = 0 := by
        field_simp [hcos_pos.ne']
        ring
      rw [hzero, norm_zero, sq, mul_zero]
  obtain ⟨_, hmin₁, _⟩ := zfBeamformer_isUniqueMinOn hR₂_pos hH
  have horth : ∀ w ∈
      {w ∈ DistortionlessSet h₀ |
        ‖WithLp.toLp 2 ((interferenceMatrix (fun _ : Fin 1 => h₁))ᴴ *ᵥ w.ofLp)‖ ^ 2 ≤ 0},
      ⟪w - wZf, R₂.toEuclideanLin wZf⟫_ℝ = 0 := by
    intro w hw
    have hw1 : w 1 = 1 := by
      have := (mem_distortionlessSet_iff h₀ w).mp hw.1
      simpa [h₀, canonicalTwoDir₀_def, PiLp.inner_apply] using this
    have hw0 : w 0 = -Real.tan τ := by
      have hleak := hw.2
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one] at hleak
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        interferenceMatrix_apply, h₁, canonicalTwoDir₁Real_def, hw1, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_trivial, Real.norm_eq_abs, sq_abs] at hleak
      have hlin : Real.cos τ * w 0 + Real.sin τ * 1 = 0 := by
        nlinarith [sq_nonneg (Real.cos τ * w 0 + Real.sin τ * 1)]
      rw [Real.tan_eq_sin_div_cos]
      calc
        w 0 = (Real.cos τ * w 0) / Real.cos τ := by rw [mul_div_cancel_left₀ _ hcos_pos.ne']
        _ = (-Real.sin τ) / Real.cos τ := by congr 1; linarith
        _ = -(Real.sin τ / Real.cos τ) := neg_div _ _
    have hw_eq : w = wZf := by
      ext i; fin_cases i <;> simp [wZf, hw0, hw1]
    rw [hw_eq, sub_self, inner_zero_left]
  obtain ⟨_, huniq₂⟩ := posDef_quad_isUniqueMinOn hR₂_pos hwZf_mem horth
  exact huniq₂ _ (zfBeamformer_isUniqueMinOn hR₂_pos hH).1 (hmin₁ hwZf_mem)

end RealTwoDimClosedForms

section RealMainTheorems

/-- Exact MSE evaluation of the 2D real RZF beamformer `realTwoDimRzf` (Lemma 2, eq. (14)). -/
theorem beamformerMSE_realTwoDimRzf_eq {σ₁Sq σnSq τ c₁ lam : ℝ} (hcos : Real.cos τ ≠ 0)
    (hden : singleInterfDenom σ₁Sq σnSq τ lam ≠ 0) :
    beamformerMSE σnSq (fun _ : Fin 1 => canonicalTwoDir₁Real τ) (Matrix.of ![![σ₁Sq]])
      (realTwoDimRzf σ₁Sq σnSq τ c₁ lam) =
      realRzfMseFormula σ₁Sq σnSq τ c₁ lam := by
  let g : ℝ := singleInterfDenom σ₁Sq σnSq τ lam
  let δ : ℝ := realDelta σnSq τ c₁
  have hg : g ≠ 0 := hden
  have hg_eq : (σ₁Sq + lam) * Real.cos τ ^ 2 + σnSq = g := by
    dsimp [g, singleInterfDenom]; ring
  have hkey : Real.cos τ * ((σ₁Sq + lam) * Real.sin τ + c₁) = g * Real.tan τ - δ := by
    dsimp [g, singleInterfDenom, δ, realDelta]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos]
    ring
  have hw0 : (realTwoDimRzf σ₁Sq σnSq τ c₁ lam) 0 = δ / g - Real.tan τ := by
    simp only [realTwoDimRzf, PiLp.toLp_apply, Matrix.cons_val_zero, hg_eq, hkey]
    calc
      -(g * Real.tan τ - δ) / g = -(g / g) * Real.tan τ + δ / g := by ring
      _ = -1 * Real.tan τ + δ / g := by rw [div_self hg]
      _ = δ / g - Real.tan τ := by ring
  have hinner : ⟪canonicalTwoDir₁Real τ, realTwoDimRzf σ₁Sq σnSq τ c₁ lam⟫_ℝ =
      Real.cos τ * (δ / g) := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.conj_to_real,
      canonicalTwoDir₁Real_def, Matrix.cons_val_zero, Matrix.cons_val_one, hw0]
    have hw1 : (realTwoDimRzf σ₁Sq σnSq τ c₁ lam) 1 = 1 := rfl
    rw [hw1, Real.tan_eq_sin_div_cos]
    field_simp [hcos]
    ring
  have hnorm : ‖realTwoDimRzf σ₁Sq σnSq τ c₁ lam‖ ^ 2 =
      (δ / g) ^ 2 - 2 * (δ / g) * Real.tan τ + 1 / Real.cos τ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, hw0]
    have hw1 : (realTwoDimRzf σ₁Sq σnSq τ c₁ lam) 1 = 1 := rfl
    rw [hw1, Real.tan_eq_sin_div_cos]
    have hsc : Real.sin τ ^ 2 + Real.cos τ ^ 2 = 1 := Real.sin_sq_add_cos_sq τ
    field_simp [hcos, hg]
    linear_combination g ^ 2 * hsc
  have hinner_symm : ⟪realTwoDimRzf σ₁Sq σnSq τ c₁ lam, canonicalTwoDir₁Real τ⟫_ℝ =
      Real.cos τ * (δ / g) := by
    rw [real_inner_comm, hinner]
  simp only [beamformerMSE_def, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
    RCLike.re_to_real, hnorm, hinner_symm, hinner]
  unfold realRzfMseFormula
  rw [Real.tan_eq_sin_div_cos]
  have hsc : Real.sin τ ^ 2 + Real.cos τ ^ 2 = 1 := Real.sin_sq_add_cos_sq τ
  change σnSq * ((δ / g) ^ 2 - 2 * (δ / g) * (Real.sin τ / Real.cos τ) + 1 / Real.cos τ ^ 2) +
      σ₁Sq * (Real.cos τ * (δ / g)) * (Real.cos τ * (δ / g)) =
    δ ^ 2 * (σ₁Sq * Real.cos τ ^ 2 + σnSq) / g ^ 2 -
      2 * σnSq * δ * (Real.sin τ / Real.cos τ) / g +
      σnSq * ((Real.sin τ / Real.cos τ) ^ 2 + 1)
  field_simp [hcos, hg]
  linear_combination -σnSq * g ^ 2 * hsc

/-- Complete-the-square identity expressing `realRzfMseFormula` as `MSE_MMSE-DR` plus a
nonnegative quadratic deviation term. -/
theorem realRzfMseFormula_eq_mmseDr_add_sq {σ₁Sq σnSq τ c₁ lam : ℝ} (hcos : Real.cos τ ≠ 0)
    (hden0 : σ₁Sq * Real.cos τ ^ 2 + σnSq ≠ 0)
    (hden : singleInterfDenom σ₁Sq σnSq τ lam ≠ 0) :
    realRzfMseFormula σ₁Sq σnSq τ c₁ lam =
      singleInterfMmseDrMse σ₁Sq σnSq τ +
        (σ₁Sq * Real.cos τ ^ 2 + σnSq) *
          (realDelta σnSq τ c₁ / singleInterfDenom σ₁Sq σnSq τ lam -
            σnSq * Real.tan τ / (σ₁Sq * Real.cos τ ^ 2 + σnSq)) ^ 2 := by
  unfold realRzfMseFormula singleInterfMmseDrMse
  rw [Real.tan_eq_sin_div_cos]
  have hsc : Real.sin τ ^ 2 + Real.cos τ ^ 2 = 1 := Real.sin_sq_add_cos_sq τ
  field_simp [hcos, hden0, hden]
  ring_nf
  have hsc2 : Real.sin τ ^ 2 = 1 - Real.cos τ ^ 2 := by linarith
  rw [hsc2]
  ring

/-- Evaluation of `realRzfMseFormula` at `lam = 0` equals `singleInterfMvdrMse`. -/
theorem realRzfMseFormula_zero {σ₁Sq σnSq τ c₁ : ℝ} (hcos : Real.cos τ ≠ 0)
    (hden0 : σ₁Sq * Real.cos τ ^ 2 + σnSq ≠ 0) :
    realRzfMseFormula σ₁Sq σnSq τ c₁ 0 = singleInterfMvdrMse σ₁Sq σnSq τ (c₁ ^ 2) := by
  have hden : singleInterfDenom σ₁Sq σnSq τ 0 = σ₁Sq * Real.cos τ ^ 2 + σnSq := by
    simp [singleInterfDenom]
  rw [realRzfMseFormula_eq_mmseDr_add_sq hcos hden0 (by rwa [hden]), hden]
  unfold singleInterfMmseDrMse singleInterfMvdrMse realDelta
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hcos, hden0]
  ring

/-- Limit `lim_{λ → ∞} realRzfMseFormula(λ) = singleInterfZfMse`. -/
theorem tendsto_realRzfMseFormula_atTop {σ₁Sq σnSq τ c₁ : ℝ} (hcos : Real.cos τ ≠ 0) :
    Tendsto (realRzfMseFormula σ₁Sq σnSq τ c₁) atTop (𝓝 (singleInterfZfMse σnSq τ)) := by
  have hg : Tendsto (singleInterfDenom σ₁Sq σnSq τ) atTop atTop := by
    unfold singleInterfDenom
    simpa only [id_eq, add_assoc] using
      ((tendsto_id.const_mul_atTop (sq_pos_of_ne_zero hcos)).atTop_add tendsto_const_nhds)
  have h1 : Tendsto (fun lam =>
      (realDelta σnSq τ c₁) ^ 2 * (σ₁Sq * Real.cos τ ^ 2 + σnSq) /
        (singleInterfDenom σ₁Sq σnSq τ lam) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (by simpa only [sq] using hg.atTop_mul_atTop₀ hg)
  have h2 : Tendsto (fun lam =>
      2 * σnSq * realDelta σnSq τ c₁ * Real.tan τ /
        singleInterfDenom σ₁Sq σnSq τ lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hg
  unfold realRzfMseFormula singleInterfZfMse
  simpa using (h1.sub h2).add tendsto_const_nhds

/-- Case (1) and Case (2) of Lemma 2 / Theorem 1: exact behavior and global minimization of
`realRzfMseFormula` over `lam ∈ [0, ∞)` across `δ = 0`, `γ ≤ 0`, `γ ∈ (0, 1)`, and `γ ≥ 1`. -/
theorem realRzfMseFormula_isMinOn {σ₁Sq σnSq τ c₁ : ℝ}
    (hτ : τ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hσ₁ : 0 < σ₁Sq) (hσn : 0 < σnSq) :
    let δ := realDelta σnSq τ c₁
    let γ := realGamma σnSq τ c₁
    (δ = 0 → ∀ lam : ℝ, realRzfMseFormula σ₁Sq σnSq τ c₁ lam = singleInterfZfMse σnSq τ) ∧
    (δ ≠ 0 → γ ≤ 0 →
      StrictAntiOn (realRzfMseFormula σ₁Sq σnSq τ c₁) (Set.Ici 0) ∧
      ∀ lam ∈ Set.Ici (0 : ℝ), singleInterfZfMse σnSq τ < realRzfMseFormula σ₁Sq σnSq τ c₁ lam) ∧
    (δ ≠ 0 → 0 < γ →
      Real.sin τ ≠ 0 ∧
      0 ≤ realOptimalLambda σ₁Sq σnSq τ c₁ ∧
      (γ ∈ Set.Ioo 0 1 → 0 < realOptimalLambda σ₁Sq σnSq τ c₁) ∧
      IsMinOn (realRzfMseFormula σ₁Sq σnSq τ c₁) (Set.Ici 0)
        (realOptimalLambda σ₁Sq σnSq τ c₁) ∧
      (γ ∈ Set.Ioo 0 1 →
        realRzfMseFormula σ₁Sq σnSq τ c₁ (realOptimalLambda σ₁Sq σnSq τ c₁) =
          singleInterfMmseDrMse σ₁Sq σnSq τ) ∧
      (1 ≤ γ →
        realRzfMseFormula σ₁Sq σnSq τ c₁ (realOptimalLambda σ₁Sq σnSq τ c₁) =
          singleInterfMvdrMse σ₁Sq σnSq τ (c₁ ^ 2))) := by
  intro δ γ
  have hcos : 0 < Real.cos τ := cos_pos_of_mem_Ioo_pi_half hτ
  have hden0 : 0 < σ₁Sq * Real.cos τ ^ 2 + σnSq := by
    have : 0 ≤ σ₁Sq * Real.cos τ ^ 2 := mul_nonneg hσ₁.le (sq_nonneg _)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hδ0 lam
    simp only [realRzfMseFormula, singleInterfZfMse, show realDelta σnSq τ c₁ = 0 from hδ0]
    ring
  · intro hδne hγle
    have hanti : StrictAntiOn (realRzfMseFormula σ₁Sq σnSq τ c₁) (Set.Ici 0) := by
      intro lam₁ hlam₁ lam₂ hlam₂ hlt
      have hg₁ : 0 < singleInterfDenom σ₁Sq σnSq τ lam₁ :=
        singleInterfDenom_pos hσ₁.le hσn hlam₁
      have hg₂ : 0 < singleInterfDenom σ₁Sq σnSq τ lam₂ :=
        singleInterfDenom_pos hσ₁.le hσn hlam₂
      have hglt : singleInterfDenom σ₁Sq σnSq τ lam₁ < singleInterfDenom σ₁Sq σnSq τ lam₂ :=
        singleInterfDenom_strictMono hcos.ne' hlt
      rw [realRzfMseFormula_eq_mmseDr_add_sq hcos.ne' hden0.ne' hg₂.ne',
        realRzfMseFormula_eq_mmseDr_add_sq hcos.ne' hden0.ne' hg₁.ne', add_lt_add_iff_left,
        mul_lt_mul_iff_of_pos_left hden0, sq_lt_sq]
      let a := σnSq * Real.tan τ / (σ₁Sq * Real.cos τ ^ 2 + σnSq)
      have hprod : δ * a ≤ 0 := by
        have hda : δ * a = (σnSq * Real.tan τ / δ) * (δ ^ 2 / (σ₁Sq * Real.cos τ ^ 2 + σnSq)) := by
          dsimp [a]
          field_simp [hδne, hden0.ne']
        rw [hda]
        exact mul_nonpos_of_nonpos_of_nonneg hγle (div_nonneg (sq_nonneg δ) hden0.le)
      rcases lt_or_gt_of_ne hδne with hδneg | hδpos
      · have ha_nonneg : 0 ≤ a := nonneg_of_mul_nonpos_right hprod hδneg
        have hdiv : δ / singleInterfDenom σ₁Sq σnSq τ lam₁ <
            δ / singleInterfDenom σ₁Sq σnSq τ lam₂ := by
          rw [div_lt_div_iff₀ hg₁ hg₂]
          nlinarith
        have hneg1 : δ / singleInterfDenom σ₁Sq σnSq τ lam₁ - a < 0 := by
          have : δ / singleInterfDenom σ₁Sq σnSq τ lam₁ < 0 := div_neg_of_neg_of_pos hδneg hg₁
          linarith
        have hneg2 : δ / singleInterfDenom σ₁Sq σnSq τ lam₂ - a < 0 := by
          have : δ / singleInterfDenom σ₁Sq σnSq τ lam₂ < 0 := div_neg_of_neg_of_pos hδneg hg₂
          linarith
        rw [abs_of_neg hneg2, abs_of_neg hneg1]
        linarith
      · have ha_nonpos : a ≤ 0 := nonpos_of_mul_nonpos_right hprod hδpos
        have hdiv : δ / singleInterfDenom σ₁Sq σnSq τ lam₂ <
            δ / singleInterfDenom σ₁Sq σnSq τ lam₁ := by
          rw [div_lt_div_iff₀ hg₂ hg₁]
          nlinarith
        have hpos1 : 0 < δ / singleInterfDenom σ₁Sq σnSq τ lam₁ - a := by
          have : 0 < δ / singleInterfDenom σ₁Sq σnSq τ lam₁ := div_pos hδpos hg₁
          linarith
        have hpos2 : 0 < δ / singleInterfDenom σ₁Sq σnSq τ lam₂ - a := by
          have : 0 < δ / singleInterfDenom σ₁Sq σnSq τ lam₂ := div_pos hδpos hg₂
          linarith
        rw [abs_of_pos hpos2, abs_of_pos hpos1]
        linarith
    refine ⟨hanti, fun lam hlam => ?_⟩
    have hlam0 : 0 ≤ lam := hlam
    have htend := tendsto_realRzfMseFormula_atTop (σ₁Sq := σ₁Sq) (σnSq := σnSq) (c₁ := c₁) hcos.ne'
    have hgt : realRzfMseFormula σ₁Sq σnSq τ c₁ (lam + 1) <
        realRzfMseFormula σ₁Sq σnSq τ c₁ lam :=
      hanti hlam0 (show (0 : ℝ) ≤ lam + 1 by linarith) (by linarith)
    have hle : singleInterfZfMse σnSq τ ≤ realRzfMseFormula σ₁Sq σnSq τ c₁ (lam + 1) :=
      le_of_tendsto htend (by
        filter_upwards [eventually_ge_atTop (lam + 1)] with x hx
        rcases eq_or_lt_of_le hx with rfl | hlt'
        · exact le_rfl
        · exact (hanti (show (0 : ℝ) ≤ lam + 1 by linarith)
            (show (0 : ℝ) ≤ x by linarith) hlt').le)
    linarith
  · intro hδne hγpos
    have hsin_ne : Real.sin τ ≠ 0 := by
      intro hsin0
      have htan0 : Real.tan τ = 0 := by rw [Real.tan_eq_sin_div_cos, hsin0, zero_div]
      have hγ0 : γ = 0 := by simp [γ, realGamma, htan0]
      linarith
    have hopt_spec :
        0 ≤ realOptimalLambda σ₁Sq σnSq τ c₁ ∧
        (γ ∈ Set.Ioo 0 1 → 0 < realOptimalLambda σ₁Sq σnSq τ c₁) ∧
        (γ ∈ Set.Ioo 0 1 →
          singleInterfDenom σ₁Sq σnSq τ (realOptimalLambda σ₁Sq σnSq τ c₁) =
            (σ₁Sq * Real.cos τ ^ 2 + σnSq) / γ) := by
      by_cases hγIoo : γ ∈ Set.Ioo 0 1
      · have hγlt1 : γ < 1 := hγIoo.2
        have hrel : -(c₁ * (σ₁Sq * Real.cos τ ^ 2 + σnSq)) / (σnSq * Real.sin τ) =
            (σ₁Sq * Real.cos τ ^ 2 + σnSq) / Real.cos τ ^ 2 * (1 / γ - 1) := by
          dsimp [γ, realGamma, realDelta]
          rw [Real.tan_eq_sin_div_cos]
          field_simp [hcos.ne', hsin_ne, hσn.ne', hδne]
          ring
        have hlam_pos : 0 < realOptimalLambda σ₁Sq σnSq τ c₁ := by
          simp only [realOptimalLambda, show realGamma σnSq τ c₁ ∈ Set.Ioo 0 1 from hγIoo,
            ↓reduceIte, hrel]
          refine mul_pos (div_pos hden0 (sq_pos_of_pos hcos)) ?_
          exact sub_pos.mpr (one_lt_one_div hγpos hγlt1)
        have hg_eq : singleInterfDenom σ₁Sq σnSq τ (realOptimalLambda σ₁Sq σnSq τ c₁) =
            (σ₁Sq * Real.cos τ ^ 2 + σnSq) / γ := by
          simp only [realOptimalLambda, show realGamma σnSq τ c₁ ∈ Set.Ioo 0 1 from hγIoo,
            ↓reduceIte, hrel, singleInterfDenom]
          field_simp [hcos.ne', hγpos.ne']
          ring
        exact ⟨hlam_pos.le, fun _ => hlam_pos, fun _ => hg_eq⟩
      · have hlam0 : realOptimalLambda σ₁Sq σnSq τ c₁ = 0 := by
          simp [realOptimalLambda, show ¬ (realGamma σnSq τ c₁ ∈ Set.Ioo 0 1) from hγIoo]
        exact ⟨by simp [hlam0], fun h => absurd h hγIoo, fun h => absurd h hγIoo⟩
    refine ⟨hsin_ne, hopt_spec.1, hopt_spec.2.1, ?_, ?_, ?_⟩
    · by_cases hγIoo : γ ∈ Set.Ioo 0 1
      · have hg_opt := hopt_spec.2.2 hγIoo
        have hmse_opt : realRzfMseFormula σ₁Sq σnSq τ c₁ (realOptimalLambda σ₁Sq σnSq τ c₁) =
            singleInterfMmseDrMse σ₁Sq σnSq τ := by
          have hg_pos : 0 < singleInterfDenom σ₁Sq σnSq τ (realOptimalLambda σ₁Sq σnSq τ c₁) :=
            singleInterfDenom_pos hσ₁.le hσn hopt_spec.1
          rw [realRzfMseFormula_eq_mmseDr_add_sq hcos.ne' hden0.ne' hg_pos.ne', hg_opt]
          have hzero : δ / ((σ₁Sq * Real.cos τ ^ 2 + σnSq) / γ) -
              σnSq * Real.tan τ / (σ₁Sq * Real.cos τ ^ 2 + σnSq) = 0 := by
            dsimp [γ, realGamma]
            field_simp [hden0.ne', hδne]
            dsimp [δ]
            rw [div_self hδne, sub_self, mul_zero, mul_zero]
          rw [hzero, zero_pow two_ne_zero, mul_zero, add_zero]
        intro lam hlam
        have hg_pos : 0 < singleInterfDenom σ₁Sq σnSq τ lam :=
          singleInterfDenom_pos hσ₁.le hσn hlam
        change realRzfMseFormula σ₁Sq σnSq τ c₁ (realOptimalLambda σ₁Sq σnSq τ c₁) ≤
          realRzfMseFormula σ₁Sq σnSq τ c₁ lam
        rw [hmse_opt, realRzfMseFormula_eq_mmseDr_add_sq hcos.ne' hden0.ne' hg_pos.ne',
          le_add_iff_nonneg_right]
        exact mul_nonneg hden0.le (sq_nonneg _)
      · have hγge1 : 1 ≤ γ := by
          by_contra hlt1
          exact hγIoo ⟨hγpos, not_le.mp hlt1⟩
        have hlam0 : realOptimalLambda σ₁Sq σnSq τ c₁ = 0 := by
          simp [realOptimalLambda, show ¬ (realGamma σnSq τ c₁ ∈ Set.Ioo 0 1) from hγIoo]
        intro lam hlam
        change realRzfMseFormula σ₁Sq σnSq τ c₁ (realOptimalLambda σ₁Sq σnSq τ c₁) ≤
          realRzfMseFormula σ₁Sq σnSq τ c₁ lam
        rw [hlam0]
        have hg0 : singleInterfDenom σ₁Sq σnSq τ 0 = σ₁Sq * Real.cos τ ^ 2 + σnSq := by
          simp [singleInterfDenom]
        have hg_pos : 0 < singleInterfDenom σ₁Sq σnSq τ lam :=
          singleInterfDenom_pos hσ₁.le hσn hlam
        have hg_ge : singleInterfDenom σ₁Sq σnSq τ 0 ≤ singleInterfDenom σ₁Sq σnSq τ lam := by
          rcases eq_or_lt_of_le hlam with rfl | hlt
          · exact le_rfl
          · exact (singleInterfDenom_strictMono hcos.ne' hlt).le
        rw [realRzfMseFormula_eq_mmseDr_add_sq hcos.ne' hden0.ne' (by rw [hg0]; exact hden0.ne'),
          realRzfMseFormula_eq_mmseDr_add_sq hcos.ne' hden0.ne' hg_pos.ne', hg0,
          add_le_add_iff_left, mul_le_mul_iff_of_pos_left hden0, sq_le_sq]
        have hγ_eq : σnSq * Real.tan τ = γ * δ := (div_eq_iff hδne).mp rfl
        have hg_ge' : σ₁Sq * Real.cos τ ^ 2 + σnSq ≤ singleInterfDenom σ₁Sq σnSq τ lam := by
          rwa [hg0] at hg_ge
        rcases lt_or_gt_of_ne hδne with hδneg | hδpos
        · have h1 : δ / (σ₁Sq * Real.cos τ ^ 2 + σnSq) -
              σnSq * Real.tan τ / (σ₁Sq * Real.cos τ ^ 2 + σnSq) ≤
              δ / singleInterfDenom σ₁Sq σnSq τ lam -
              σnSq * Real.tan τ / (σ₁Sq * Real.cos τ ^ 2 + σnSq) := by
            refine sub_le_sub_right ?_ _
            rw [div_le_div_iff₀ hden0 hg_pos]
            have hmul := mul_le_mul_of_nonpos_left hg_ge' hδneg.le
            linarith
          have h2 : 0 ≤ δ / (σ₁Sq * Real.cos τ ^ 2 + σnSq) -
              σnSq * Real.tan τ / (σ₁Sq * Real.cos τ ^ 2 + σnSq) := by
            rw [← sub_div]
            refine div_nonneg ?_ hden0.le
            rw [hγ_eq]
            have hmul : δ * γ ≤ δ * 1 := mul_le_mul_of_nonpos_left hγge1 hδneg.le
            have hcomm : γ * δ = δ * γ := mul_comm γ δ
            linarith
          rw [abs_of_nonneg h2, abs_of_nonneg (le_trans h2 h1)]
          linarith
        · have h1 : δ / singleInterfDenom σ₁Sq σnSq τ lam -
              σnSq * Real.tan τ / (σ₁Sq * Real.cos τ ^ 2 + σnSq) ≤
              δ / (σ₁Sq * Real.cos τ ^ 2 + σnSq) -
              σnSq * Real.tan τ / (σ₁Sq * Real.cos τ ^ 2 + σnSq) := by
            refine sub_le_sub_right ?_ _
            rw [div_le_div_iff₀ hg_pos hden0]
            have hmul := mul_le_mul_of_nonneg_left hg_ge' hδpos.le
            linarith
          have h2 : δ / (σ₁Sq * Real.cos τ ^ 2 + σnSq) -
              σnSq * Real.tan τ / (σ₁Sq * Real.cos τ ^ 2 + σnSq) ≤ 0 := by
            rw [← sub_div]
            refine div_nonpos_of_nonpos_of_nonneg ?_ hden0.le
            rw [hγ_eq]
            have hmul : δ * 1 ≤ δ * γ := mul_le_mul_of_nonneg_left hγge1 hδpos.le
            have hcomm : γ * δ = δ * γ := mul_comm γ δ
            linarith
          rw [abs_of_nonpos (le_trans h1 h2), abs_of_nonpos h2]
          linarith
    · intro hγIoo
      have hg_opt := hopt_spec.2.2 hγIoo
      have hg_pos : 0 < singleInterfDenom σ₁Sq σnSq τ (realOptimalLambda σ₁Sq σnSq τ c₁) :=
        singleInterfDenom_pos hσ₁.le hσn hopt_spec.1
      rw [realRzfMseFormula_eq_mmseDr_add_sq hcos.ne' hden0.ne' hg_pos.ne', hg_opt]
      have hzero : δ / ((σ₁Sq * Real.cos τ ^ 2 + σnSq) / γ) -
          σnSq * Real.tan τ / (σ₁Sq * Real.cos τ ^ 2 + σnSq) = 0 := by
        dsimp [γ, realGamma]
        field_simp [hden0.ne', hδne]
        dsimp [δ]
        rw [div_self hδne, sub_self, mul_zero, mul_zero]
      rw [hzero, zero_pow two_ne_zero, mul_zero, add_zero]
    · intro hγge1
      have hnot : ¬ (realGamma σnSq τ c₁ ∈ Set.Ioo 0 1) := fun h => not_lt_of_ge hγge1 h.2
      simp only [realOptimalLambda, hnot, ↓reduceIte]
      exact realRzfMseFormula_zero hcos.ne' hden0.ne'

private lemma canonicalTwoDir₁Real_eq_sqrt {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    (WithLp.toLp 2 ![Real.sqrt (1 - ‖Real.sin τ‖ ^ 2), Real.sin τ] :
      EuclideanSpace ℝ (Fin 2)) = canonicalTwoDir₁Real τ := by
  have hcos : 0 < Real.cos τ := cos_pos_of_mem_Ioo_pi_half hτ
  have hsqrt : Real.sqrt (1 - Real.sin τ ^ 2) = Real.cos τ := by
    have h1 : 1 - Real.sin τ ^ 2 = Real.cos τ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq τ]
    rw [h1, Real.sqrt_sq hcos.le]
  ext i; fin_cases i
  · simp [canonicalTwoDir₁Real_def, hsqrt]
  · rfl

private lemma singleInterf_real_c₁_bound {Ω : Type*} [MeasureSpace Ω] {N : ℕ}
    (m : CorrelatedSignalModel ℝ Ω N 1) {σ₁Sq : ℝ}
    (hC : m.cI = Matrix.of ![![σ₁Sq]]) :
    0 ≤ σ₁Sq ∧ (m.c 0) ^ 2 ≤ m.σ₀Sq * σ₁Sq := by
  have hσ₁_nonneg : 0 ≤ σ₁Sq := by
    have hpsd := m.C_I_posSemidef
    rw [hC, Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
    have h0 := hpsd.2 ![1]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, star_trivial, mul_one, one_mul] at h0
    exact h0
  refine ⟨hσ₁_nonneg, ?_⟩
  have hS := sourceCovMatrix_posSemidef m
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hS
  have hq := hS.2 (Fin.cases (-(m.c 0)) (fun _ => m.σ₀Sq))
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, Fin.cases_zero, Fin.cases_succ,
    sourceCovMatrix_zero_zero, sourceCovMatrix_zero_succ, sourceCovMatrix_succ_zero,
    sourceCovMatrix_succ_succ, hC, Matrix.of_apply, Matrix.cons_val_zero, star_trivial,
    RCLike.ofReal_real_eq_id, id_eq] at hq
  have hid : -(m.c 0) * (m.σ₀Sq * -(m.c 0) + m.c 0 * m.σ₀Sq) +
      m.σ₀Sq * (m.c 0 * -(m.c 0) + σ₁Sq * m.σ₀Sq) =
      m.σ₀Sq * (m.σ₀Sq * σ₁Sq - (m.c 0) ^ 2) := by ring
  rw [hid] at hq
  have hsub : 0 ≤ m.σ₀Sq * σ₁Sq - (m.c 0) ^ 2 :=
    nonneg_of_mul_nonneg_right hq m.σ₀Sq_pos
  linarith

private lemma twoDimRealCovMatrix_posDef_of_model {Ω : Type*} [MeasureSpace Ω] {N : ℕ}
    (m : CorrelatedSignalModel ℝ Ω N 1) (τ : ℝ) :
    (twoDimSignalCovMatrix m.σ₀Sq m.σnSq (m.c 0) m.cI
      (canonicalTwoDir₀ ℝ) (canonicalTwoDir₁Real τ)).PosDef := by
  have hS_psd : (sourceCovMatrix m.σ₀Sq (fun _ : Fin 1 => m.c 0) m.cI).PosSemidef := by
    have hc_eq : (fun _ : Fin 1 => m.c 0) = m.c := funext fun j => by fin_cases j; rfl
    rw [hc_eq]
    exact sourceCovMatrix_posSemidef m
  exact ((Matrix.PosDef.one (n := Fin 2) (R := ℝ)).smul
    m.σnSq_pos).add_mul_posSemidef_mul_conjTranspose
    hS_psd (channelMatrix (canonicalTwoDir₀ ℝ) (fun _ : Fin 1 => canonicalTwoDir₁Real τ))

/-- Theorem 1 (`theorem:rzf_real_Nd`): for any `N`-sensor real single-interference model `m` with
`⟪m.h₀, m.hI 0⟫_ℝ = sin τ` and `τ ∈ (-π / 2, π / 2)`, the MSE of `rzfBeamformerOfLambda` equals
`realRzfMseFormula` for all `lam ≥ 0`. -/
theorem beamformerMSE_rzf_real_eq {Ω : Type*} [MeasureSpace Ω] {N : ℕ}
    (m : CorrelatedSignalModel ℝ Ω N 1) {σ₁Sq τ : ℝ}
    (hτ : τ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hC : m.cI = Matrix.of ![![σ₁Sq]])
    (hz : ⟪m.h₀, m.hI 0⟫_ℝ = Real.sin τ)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    beamformerMSE m.σnSq m.hI m.cI
      (rzfBeamformerOfLambda (signalCovMatrix m) m.h₀ (interferenceMatrix m.hI) lam) =
      realRzfMseFormula σ₁Sq m.σnSq τ (m.c 0) lam := by
  have hcos : 0 < Real.cos τ := cos_pos_of_mem_Ioo_pi_half hτ
  have hsin_lt : ‖Real.sin τ‖ < 1 := by
    rw [Real.norm_eq_abs]; exact abs_sin_lt_one_of_mem_Ioo_pi_half hτ
  have hdir1 := canonicalTwoDir₁Real_eq_sqrt hτ
  obtain ⟨hσ₁_nonneg, hc₁_bound⟩ := singleInterf_real_c₁_bound m hC
  let h₀' := canonicalTwoDir₀ ℝ
  let h₁' := canonicalTwoDir₁Real τ
  let R₂ := twoDimSignalCovMatrix m.σ₀Sq m.σnSq (m.c 0) m.cI h₀' h₁'
  have hR₂_pos : R₂.PosDef := twoDimRealCovMatrix_posDef_of_model m τ
  have hw_iso := rzfBeamformerOfLambda_eq_twoDimIso m hz hsin_lt hlam hR₂_pos
    (by dsimp only [R₂, h₀', h₁']; simp only [RCLike.ofReal_real_eq_id, id_eq, hdir1])
  rw [hw_iso, beamformerMSE_twoDimIso_eq m hz hsin_lt]
  simp only [RCLike.ofReal_real_eq_id, id_eq, hdir1]
  have hw2 : rzfBeamformerOfLambda R₂ h₀' (interferenceMatrix (fun _ : Fin 1 => h₁')) lam =
      realTwoDimRzf σ₁Sq m.σnSq τ (m.c 0) lam := by
    dsimp only [R₂, h₀', h₁']
    rw [hC]
    exact realTwoDimRzf_eq_rzfBeamformerOfLambda hτ m.σ₀Sq_pos hσ₁_nonneg m.σnSq_pos
      hc₁_bound hlam
  rw [hw2, hC]
  exact beamformerMSE_realTwoDimRzf_eq hcos.ne'
    (singleInterfDenom_pos hσ₁_nonneg m.σnSq_pos hlam).ne'

/-- Theorem 2 (`theorem:real_mse`, eq. (20)): for any `N`-sensor real single-interference model `m`
with `⟪m.h₀, m.hI 0⟫_ℝ = sin τ` and `τ ∈ (-π / 2, π / 2)`, the MSE of `mvdrBeamformer` equals
`singleInterfMvdrMse`. -/
theorem beamformerMSE_mvdr_real_eq {Ω : Type*} [MeasureSpace Ω] {N : ℕ}
    (m : CorrelatedSignalModel ℝ Ω N 1) {σ₁Sq τ : ℝ}
    (hτ : τ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hC : m.cI = Matrix.of ![![σ₁Sq]])
    (hz : ⟪m.h₀, m.hI 0⟫_ℝ = Real.sin τ) :
    beamformerMSE m.σnSq m.hI m.cI (mvdrBeamformer (signalCovMatrix m) m.h₀) =
      singleInterfMvdrMse σ₁Sq m.σnSq τ (m.c 0 ^ 2) := by
  have hcos : 0 < Real.cos τ := cos_pos_of_mem_Ioo_pi_half hτ
  have hσ₁_nonneg := (singleInterf_real_c₁_bound m hC).1
  have hden0 : σ₁Sq * Real.cos τ ^ 2 + m.σnSq ≠ 0 := by
    have : 0 ≤ σ₁Sq * Real.cos τ ^ 2 := mul_nonneg hσ₁_nonneg (sq_nonneg _)
    linarith [m.σnSq_pos]
  simpa only [rzfBeamformerOfLambda_zero, realRzfMseFormula_zero hcos.ne' hden0] using
    beamformerMSE_rzf_real_eq m hτ hC hz le_rfl

/-- Theorem 2 (`theorem:real_mse`, eq. (22)): for any `N`-sensor real single-interference model `m`
with `⟪m.h₀, m.hI 0⟫_ℝ = sin τ`, `τ ∈ (-π / 2, π / 2)`, and `0 < σ₁Sq`, the MSE of
`mmseDrBeamformer` equals `singleInterfMmseDrMse`. -/
theorem beamformerMSE_mmseDr_real_eq {Ω : Type*} [MeasureSpace Ω] {N : ℕ}
    (m : CorrelatedSignalModel ℝ Ω N 1) {σ₁Sq τ : ℝ}
    (hτ : τ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hσ₁ : 0 < σ₁Sq) (hC : m.cI = Matrix.of ![![σ₁Sq]])
    (hz : ⟪m.h₀, m.hI 0⟫_ℝ = Real.sin τ) :
    beamformerMSE m.σnSq m.hI m.cI
      (mmseDrBeamformer (distortionlessMseMatrix m.σnSq m.hI m.cI) m.h₀) =
      singleInterfMmseDrMse σ₁Sq m.σnSq τ := by
  have hcos : 0 < Real.cos τ := cos_pos_of_mem_Ioo_pi_half hτ
  have hsin_lt : ‖Real.sin τ‖ < 1 := by
    rw [Real.norm_eq_abs]; exact abs_sin_lt_one_of_mem_Ioo_pi_half hτ
  have hdir1 := canonicalTwoDir₁Real_eq_sqrt hτ
  let h₀' := canonicalTwoDir₀ ℝ
  let h₁' := canonicalTwoDir₁Real τ
  let Rtilde₂ := twoDimDistortionlessMseMatrix m.σnSq h₁' m.cI
  have hRtilde₂_pos : Rtilde₂.PosDef := by
    have hCI_psd : m.cI.PosSemidef := m.C_I_posSemidef
    exact ((Matrix.PosDef.one (n := Fin 2) (R := ℝ)).smul
      m.σnSq_pos).add_mul_posSemidef_mul_conjTranspose
      hCI_psd.transpose (interferenceMatrix (fun _ : Fin 1 => h₁'))
  have hw_iso := mmseDrBeamformer_eq_twoDimIso m hz hsin_lt hRtilde₂_pos
    (by dsimp only [Rtilde₂, h₁']; simp only [RCLike.ofReal_real_eq_id, id_eq, hdir1])
  rw [hw_iso, beamformerMSE_twoDimIso_eq m hz hsin_lt]
  simp only [RCLike.ofReal_real_eq_id, id_eq, hdir1]
  have hw2 : mmseDrBeamformer Rtilde₂ h₀' = realTwoDimMmseDr σ₁Sq m.σnSq τ := by
    dsimp only [Rtilde₂, h₀', h₁']
    rw [hC]
    exact realTwoDimMmseDr_eq_mmseDrBeamformer hτ hσ₁ m.σnSq_pos
  have hw2_eq : realTwoDimMmseDr σ₁Sq m.σnSq τ = realTwoDimRzf σ₁Sq m.σnSq τ 0 0 := by
    ext i; fin_cases i
    · simp [realTwoDimMmseDr, realTwoDimRzf]; ring
    · simp [realTwoDimMmseDr, realTwoDimRzf]
  have hden0 : σ₁Sq * Real.cos τ ^ 2 + m.σnSq ≠ 0 := by
    have : 0 ≤ σ₁Sq * Real.cos τ ^ 2 := mul_nonneg hσ₁.le (sq_nonneg _)
    linarith [m.σnSq_pos]
  rw [hw2, hw2_eq, hC, beamformerMSE_realTwoDimRzf_eq hcos.ne'
    (singleInterfDenom_pos hσ₁.le m.σnSq_pos le_rfl).ne',
    realRzfMseFormula_zero hcos.ne' hden0]
  simp [singleInterfMvdrMse_def, singleInterfMmseDrMse_def]

/-- Theorem 2 (`theorem:real_mse`, eq. (21)): for any `N`-sensor real single-interference model `m`
with `⟪m.h₀, m.hI 0⟫_ℝ = sin τ`, `τ ∈ (-π / 2, π / 2)`, and `0 < σ₁Sq`, the MSE of `zfBeamformer`
equals `singleInterfZfMse`. -/
theorem beamformerMSE_zf_real_eq {Ω : Type*} [MeasureSpace Ω] {N : ℕ}
    (m : CorrelatedSignalModel ℝ Ω N 1) {σ₁Sq τ : ℝ}
    (hτ : τ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hσ₁ : 0 < σ₁Sq) (hC : m.cI = Matrix.of ![![σ₁Sq]])
    (hz : ⟪m.h₀, m.hI 0⟫_ℝ = Real.sin τ) :
    beamformerMSE m.σnSq m.hI m.cI
      (zfBeamformer (signalCovMatrix m) m.h₀ (interferenceMatrix m.hI)) =
      singleInterfZfMse m.σnSq τ := by
  have hcos : 0 < Real.cos τ := cos_pos_of_mem_Ioo_pi_half hτ
  have hsin_lt : ‖Real.sin τ‖ < 1 := by
    rw [Real.norm_eq_abs]; exact abs_sin_lt_one_of_mem_Ioo_pi_half hτ
  have hdir1 := canonicalTwoDir₁Real_eq_sqrt hτ
  have hc₁_bound := (singleInterf_real_c₁_bound m hC).2
  let h₀' := canonicalTwoDir₀ ℝ
  let h₁' := canonicalTwoDir₁Real τ
  let R₂ := twoDimSignalCovMatrix m.σ₀Sq m.σnSq (m.c 0) m.cI h₀' h₁'
  have hR₂_pos : R₂.PosDef := twoDimRealCovMatrix_posDef_of_model m τ
  have hw_iso := zfBeamformer_eq_twoDimIso m hz hsin_lt hR₂_pos
    (by dsimp only [R₂, h₀', h₁']; simp only [RCLike.ofReal_real_eq_id, id_eq, hdir1])
  rw [hw_iso, beamformerMSE_twoDimIso_eq m hz hsin_lt]
  simp only [RCLike.ofReal_real_eq_id, id_eq, hdir1]
  have hw2 : zfBeamformer R₂ h₀' (interferenceMatrix (fun _ : Fin 1 => h₁')) =
      WithLp.toLp 2 ![-Real.tan τ, 1] := by
    dsimp only [R₂, h₀', h₁']
    rw [hC]
    exact realTwoDimZf_eq_zfBeamformer hτ m.σ₀Sq_pos hσ₁ m.σnSq_pos hc₁_bound
  rw [hw2, hC]
  have hinner0 : ⟪canonicalTwoDir₁Real τ, (WithLp.toLp 2 ![-Real.tan τ, 1] :
      EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Fin.sum_univ_two, canonicalTwoDir₁Real_zero, canonicalTwoDir₁Real_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.tan_eq_sin_div_cos]
    field_simp [hcos.ne']
    ring
  have hnorm_sq : ‖(WithLp.toLp 2 ![-Real.tan τ, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      Real.tan τ ^ 2 + 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp
  simp [beamformerMSE_def, singleInterfZfMse_def, hinner0, hnorm_sq]

/-- Theorem 2 (`theorem:real_mse`): achieved MSE of RZF in the real single-interference case
across `δ = 0`, `γ ∈ (0, 1)`, `γ ≥ 1`, and the limiting branch `γ ≤ 0` (`λ → ∞`). -/
theorem achieved_mse_real_eq {σ₁Sq σnSq τ c₁ : ℝ}
    (hτ : τ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hσ₁ : 0 < σ₁Sq) (hσn : 0 < σnSq) :
    let δ := realDelta σnSq τ c₁
    let γ := realGamma σnSq τ c₁
    (δ = 0 → ∀ lam ≥ 0,
      realRzfMseFormula σ₁Sq σnSq τ c₁ lam = singleInterfZfMse σnSq τ ∧
      singleInterfZfMse σnSq τ = singleInterfMvdrMse σ₁Sq σnSq τ (c₁ ^ 2)) ∧
    (δ ≠ 0 → γ ∈ Set.Ioo 0 1 →
      realRzfMseFormula σ₁Sq σnSq τ c₁ (realOptimalLambda σ₁Sq σnSq τ c₁) =
        singleInterfMmseDrMse σ₁Sq σnSq τ) ∧
    (δ ≠ 0 → 1 ≤ γ →
      realRzfMseFormula σ₁Sq σnSq τ c₁ (realOptimalLambda σ₁Sq σnSq τ c₁) =
        singleInterfMvdrMse σ₁Sq σnSq τ (c₁ ^ 2)) ∧
    (δ ≠ 0 → γ ≤ 0 →
      Tendsto (realRzfMseFormula σ₁Sq σnSq τ c₁) atTop (𝓝 (singleInterfZfMse σnSq τ)) ∧
      sInf (realRzfMseFormula σ₁Sq σnSq τ c₁ '' Set.Ici 0) = singleInterfZfMse σnSq τ) := by
  intro δ γ
  have hcos : 0 < Real.cos τ := cos_pos_of_mem_Ioo_pi_half hτ
  have hden0 : 0 < σ₁Sq * Real.cos τ ^ 2 + σnSq := by
    have : 0 ≤ σ₁Sq * Real.cos τ ^ 2 := mul_nonneg hσ₁.le (sq_nonneg _)
    linarith
  obtain ⟨hcase1, hcase2le, hcase2⟩ := realRzfMseFormula_isMinOn (σ₁Sq := σ₁Sq) hτ hσ₁ hσn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hδ0 lam _
    refine ⟨hcase1 hδ0 lam, ?_⟩
    rw [← hcase1 hδ0 0, realRzfMseFormula_zero hcos.ne' hden0.ne']
  · intro hδne hγIoo
    exact (hcase2 hδne hγIoo.1).2.2.2.2.1 hγIoo
  · intro hδne hγge1
    exact (hcase2 hδne (by linarith)).2.2.2.2.2 hγge1
  · intro hδne hγle0
    have htend : Tendsto (realRzfMseFormula σ₁Sq σnSq τ c₁) atTop
        (𝓝 (singleInterfZfMse σnSq τ)) :=
      tendsto_realRzfMseFormula_atTop hcos.ne'
    refine ⟨htend, ?_⟩
    have hlb : ∀ lam ∈ Set.Ici (0 : ℝ),
        singleInterfZfMse σnSq τ ≤ realRzfMseFormula σ₁Sq σnSq τ c₁ lam :=
      fun lam hlam => ((hcase2le hδne hγle0).2 lam hlam).le
    have hne : (realRzfMseFormula σ₁Sq σnSq τ c₁ '' Set.Ici (0 : ℝ)).Nonempty :=
      ⟨realRzfMseFormula σ₁Sq σnSq τ c₁ 0, 0, le_rfl, rfl⟩
    have hbdd : BddBelow (realRzfMseFormula σ₁Sq σnSq τ c₁ '' Set.Ici (0 : ℝ)) :=
      ⟨singleInterfZfMse σnSq τ, by rintro y ⟨lam, hlam, rfl⟩; exact hlb lam hlam⟩
    refine le_antisymm ?_ (le_csInf hne (by rintro y ⟨lam, hlam, rfl⟩; exact hlb lam hlam))
    exact ge_of_tendsto htend (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
      exact csInf_le hbdd ⟨lam, hlam, rfl⟩)

/-- Remark 4 (sign of `w₁` in the real case): when `c₁ = 0`, for all `τ ∈ (-π / 2, π / 2)`
(so `cos τ > 0`), the first coordinates of RZF (`lam ≥ 0`), MVDR, MMSE-DR, and ZF are all positive
real multiples of `-sin τ` (hence strictly negative when `sin τ > 0`, zero when `sin τ = 0`, and
strictly positive when `sin τ < 0`). -/
theorem realTwoDimRzf_coordZero_sign_uncorr {σ₁Sq σnSq τ lam : ℝ}
    (hτ : τ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hσ₁ : 0 < σ₁Sq) (hσn : 0 < σnSq) (hlam : 0 ≤ lam) :
    let aRzf := (σ₁Sq + lam) * Real.cos τ / ((σ₁Sq + lam) * Real.cos τ ^ 2 + σnSq)
    let aMvdr := σ₁Sq * Real.cos τ / (σ₁Sq * Real.cos τ ^ 2 + σnSq)
    let aZf := (Real.cos τ)⁻¹
    (0 < aRzf ∧ 0 < aMvdr ∧ 0 < aZf) ∧
      realTwoDimRzf σ₁Sq σnSq τ 0 lam 0 = aRzf * (-Real.sin τ) ∧
      realTwoDimMvdr σ₁Sq σnSq τ 0 0 = aMvdr * (-Real.sin τ) ∧
      realTwoDimMmseDr σ₁Sq σnSq τ 0 = aMvdr * (-Real.sin τ) ∧
      -Real.tan τ = aZf * (-Real.sin τ) := by
  have hcos : 0 < Real.cos τ := cos_pos_of_mem_Ioo_pi_half hτ
  have hden_lam : 0 < (σ₁Sq + lam) * Real.cos τ ^ 2 + σnSq := by
    have : 0 ≤ (σ₁Sq + lam) * Real.cos τ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hden0 : 0 < σ₁Sq * Real.cos τ ^ 2 + σnSq := by
    have : 0 ≤ σ₁Sq * Real.cos τ ^ 2 := mul_nonneg hσ₁.le (sq_nonneg _)
    linarith
  refine ⟨⟨div_pos (mul_pos (by linarith) hcos) hden_lam,
      div_pos (mul_pos hσ₁ hcos) hden0, inv_pos.mpr hcos⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp only [realTwoDimRzf, realTwoDimMvdr, realTwoDimMmseDr, PiLp.toLp_apply,
      Matrix.cons_val_zero, add_zero, Real.tan_eq_sin_div_cos] <;>
    ring

/-- Remark 4 (norm suppression): in the real single-interference case with `γ ∈ (0, 1)` and
`c₁ ≠ 0`, the optimal RZF beamformer `realTwoDimRzf` at `λ_ε` always has strictly smaller squared
Euclidean norm than the ZF beamformer `[-tan τ, 1]ᵀ`, and has strictly smaller squared norm than
`realTwoDimMvdr` if and only if `(σ₁² sin τ)² < (σ₁² sin τ + c₁)²` (in particular whenever
`0 < c₁ sin τ`). -/
theorem realTwoDimRzf_norm_sq_lt_mvdr_and_zf {σ₁Sq σnSq τ c₁ : ℝ}
    (hτ : τ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hσ₁ : 0 < σ₁Sq) (hσn : 0 < σnSq)
    (hγ : realGamma σnSq τ c₁ ∈ Set.Ioo 0 1) :
    let wRzf := realTwoDimRzf σ₁Sq σnSq τ c₁ (realOptimalLambda σ₁Sq σnSq τ c₁)
    let wMvdr := realTwoDimMvdr σ₁Sq σnSq τ c₁
    let wZf : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.tan τ, 1]
    ‖wRzf‖ ^ 2 < ‖wZf‖ ^ 2 ∧
      (‖wRzf‖ ^ 2 < ‖wMvdr‖ ^ 2 ↔
        (σ₁Sq * Real.sin τ) ^ 2 < (σ₁Sq * Real.sin τ + c₁) ^ 2) := by
  intro wRzf wMvdr wZf
  have hcos : 0 < Real.cos τ := cos_pos_of_mem_Ioo_pi_half hτ
  have hden0 : 0 < σ₁Sq * Real.cos τ ^ 2 + σnSq := by
    have : 0 ≤ σ₁Sq * Real.cos τ ^ 2 := mul_nonneg hσ₁.le (sq_nonneg _)
    linarith
  have hsin_ne : Real.sin τ ≠ 0 := by
    intro h0
    have htan0 : Real.tan τ = 0 := by rw [Real.tan_eq_sin_div_cos, h0, zero_div]
    have hγ0 : realGamma σnSq τ c₁ = 0 := by simp [realGamma, htan0]
    linarith [hγ.1]
  have hwRzf_eq : wRzf = realTwoDimMmseDr σ₁Sq σnSq τ := by
    have hlam_nonneg : 0 ≤ realOptimalLambda σ₁Sq σnSq τ c₁ := by
      simp only [realOptimalLambda, hγ, ↓reduceIte]
      have hδne : realDelta σnSq τ c₁ ≠ 0 := by
        intro h0
        have hγ0 : realGamma σnSq τ c₁ = 0 := by simp [realGamma, h0]
        linarith [hγ.1]
      have hrel : -(c₁ * (σ₁Sq * Real.cos τ ^ 2 + σnSq)) / (σnSq * Real.sin τ) =
          (σ₁Sq * Real.cos τ ^ 2 + σnSq) / Real.cos τ ^ 2 *
            (1 / realGamma σnSq τ c₁ - 1) := by
        dsimp [realGamma, realDelta]
        rw [Real.tan_eq_sin_div_cos]
        field_simp [hcos.ne', hsin_ne, hσn.ne', hδne]
        ring
      rw [hrel]
      exact mul_nonneg (div_nonneg hden0.le (sq_nonneg _))
        (sub_nonneg.mpr (one_lt_one_div hγ.1 hγ.2).le)
    have hden_opt : (σ₁Sq + realOptimalLambda σ₁Sq σnSq τ c₁) * Real.cos τ ^ 2 + σnSq ≠ 0 := by
      have : 0 ≤ (σ₁Sq + realOptimalLambda σ₁Sq σnSq τ c₁) * Real.cos τ ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    ext i; fin_cases i
    · change wRzf 0 = realTwoDimMmseDr σ₁Sq σnSq τ 0
      simp only [wRzf, realTwoDimRzf, realTwoDimMmseDr, realOptimalLambda, hγ, ↓reduceIte,
        PiLp.toLp_apply, Matrix.cons_val_zero]
      have hden_opt' : (σ₁Sq + -(c₁ * (σ₁Sq * Real.cos τ ^ 2 + σnSq)) / (σnSq * Real.sin τ)) *
          Real.cos τ ^ 2 + σnSq ≠ 0 := by
        simpa only [realOptimalLambda, hγ, ↓reduceIte] using hden_opt
      have hD : Real.cos τ ^ 2 * σnSq * σ₁Sq * Real.sin τ - Real.cos τ ^ 2 * σnSq * c₁ -
          Real.cos τ ^ 4 * σ₁Sq * c₁ + σnSq ^ 2 * Real.sin τ ≠ 0 := by
        intro h0
        apply hden_opt'
        have hmul : (σnSq * Real.sin τ) *
            ((σ₁Sq + -(c₁ * (σ₁Sq * Real.cos τ ^ 2 + σnSq)) / (σnSq * Real.sin τ)) *
              Real.cos τ ^ 2 + σnSq) = 0 := by
          field_simp [hsin_ne, hσn.ne']
          linarith
        exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hσn.ne' hsin_ne)
      have hD2 : Real.cos τ ^ 2 *
          (σ₁Sq * σnSq * Real.sin τ + -(c₁ * (Real.cos τ ^ 2 * σ₁Sq + σnSq))) +
          σnSq ^ 2 * Real.sin τ ≠ 0 := by
        convert hD using 1
        ring
      field_simp [hsin_ne, hσn.ne', hden0.ne', hD2]
      ring
    · change wRzf 1 = realTwoDimMmseDr σ₁Sq σnSq τ 1
      simp [wRzf, realTwoDimRzf, realTwoDimMmseDr]
  rw [hwRzf_eq]
  dsimp only [wMvdr]
  simp only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, realTwoDimMmseDr, realTwoDimMvdr, wZf,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
    Real.tan_eq_sin_div_cos]
  have hlt_zf : (-(σ₁Sq * Real.sin τ * Real.cos τ) / (σ₁Sq * Real.cos τ ^ 2 + σnSq)) ^ 2 <
      (-(Real.sin τ / Real.cos τ)) ^ 2 := by
    rw [neg_sq, div_pow, div_pow, div_lt_div_iff₀ (sq_pos_of_pos hden0) (sq_pos_of_pos hcos)]
    have hdiff : Real.sin τ ^ 2 * (σ₁Sq * Real.cos τ ^ 2 + σnSq) ^ 2 -
        (-(σ₁Sq * Real.sin τ * Real.cos τ)) ^ 2 * Real.cos τ ^ 2 =
        Real.sin τ ^ 2 * σnSq * (2 * σ₁Sq * Real.cos τ ^ 2 + σnSq) := by ring
    have hpos_diff : 0 < Real.sin τ ^ 2 * σnSq * (2 * σ₁Sq * Real.cos τ ^ 2 + σnSq) := by
      refine mul_pos (mul_pos (sq_pos_of_ne_zero hsin_ne) hσn) ?_
      have : 0 ≤ 2 * σ₁Sq * Real.cos τ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      linarith
    linarith
  have hiff_mvdr : (-(σ₁Sq * Real.sin τ * Real.cos τ) / (σ₁Sq * Real.cos τ ^ 2 + σnSq)) ^ 2 <
      (-(Real.cos τ * (σ₁Sq * Real.sin τ + c₁)) / (σ₁Sq * Real.cos τ ^ 2 + σnSq)) ^ 2 ↔
      (σ₁Sq * Real.sin τ) ^ 2 < (σ₁Sq * Real.sin τ + c₁) ^ 2 := by
    rw [div_pow, div_pow, div_lt_div_iff_of_pos_right (sq_pos_of_pos hden0)]
    have hid1 : (-(σ₁Sq * Real.sin τ * Real.cos τ)) ^ 2 =
        Real.cos τ ^ 2 * (σ₁Sq * Real.sin τ) ^ 2 := by ring
    have hid2 : (-(Real.cos τ * (σ₁Sq * Real.sin τ + c₁))) ^ 2 =
        Real.cos τ ^ 2 * (σ₁Sq * Real.sin τ + c₁) ^ 2 := by ring
    rw [hid1, hid2]
    exact mul_lt_mul_iff_of_pos_left (sq_pos_of_pos hcos)
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h; exact hiff_mvdr.mp (by linarith)
  · intro h; linarith [hiff_mvdr.mpr h]

/-- Remark 4 concrete witness (`τ = π / 6`, `σ₁² = 1 / 10`, `σₙ² = 1`, `c₁ = -1 / 5`):
`γ ∈ (0, 1)` holds and the optimal RZF beamformer has strictly smaller squared norm than both
MVDR and ZF. -/
theorem realTwoDimRzf_norm_sq_lt_mvdr_and_zf_exists :
    ∃ (σ₁Sq σnSq τ c₁ : ℝ),
      τ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      0 < σ₁Sq ∧ 0 < σnSq ∧ c₁ ≠ 0 ∧
      realGamma σnSq τ c₁ ∈ Set.Ioo 0 1 ∧
      let wRzf := realTwoDimRzf σ₁Sq σnSq τ c₁ (realOptimalLambda σ₁Sq σnSq τ c₁)
      let wMvdr := realTwoDimMvdr σ₁Sq σnSq τ c₁
      let wZf : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.tan τ, 1]
      ‖wRzf‖ ^ 2 < ‖wMvdr‖ ^ 2 ∧ ‖wRzf‖ ^ 2 < ‖wZf‖ ^ 2 := by
  refine ⟨1 / 10, 1, Real.pi / 6, -1 / 5, ?_, by norm_num, one_pos, by norm_num, ?_, ?_⟩
  · constructor <;> linarith [Real.pi_pos]
  · have hsin : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
    have hcos : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
    have htan : Real.tan (Real.pi / 6) = 1 / Real.sqrt 3 := by
      rw [Real.tan_eq_sin_div_cos, hsin, hcos]
      field_simp [Real.sqrt_ne_zero'.mpr (show (0 : ℝ) < 3 by norm_num)]
    have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hδ : realDelta 1 (Real.pi / 6) (-1 / 5) = 1 / Real.sqrt 3 + Real.sqrt 3 / 10 := by
      unfold realDelta; rw [htan, hcos]; ring
    have hδ_pos : 0 < realDelta 1 (Real.pi / 6) (-1 / 5) := by rw [hδ]; positivity
    unfold realGamma
    rw [htan, one_mul]
    constructor
    · exact div_pos (by positivity) hδ_pos
    · rw [div_lt_one hδ_pos, hδ]
      linarith
  · have hsin : Real.sin (Real.pi / 6) = 1 / 2 := Real.sin_pi_div_six
    have hcos : Real.cos (Real.pi / 6) = Real.sqrt 3 / 2 := Real.cos_pi_div_six
    have htan : Real.tan (Real.pi / 6) = 1 / Real.sqrt 3 := by
      rw [Real.tan_eq_sin_div_cos, hsin, hcos]
      field_simp [Real.sqrt_ne_zero'.mpr (show (0 : ℝ) < 3 by norm_num)]
    have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hδ : realDelta 1 (Real.pi / 6) (-1 / 5) = 1 / Real.sqrt 3 + Real.sqrt 3 / 10 := by
      unfold realDelta; rw [htan, hcos]; ring
    have hδ_pos : 0 < realDelta 1 (Real.pi / 6) (-1 / 5) := by rw [hδ]; positivity
    have hγ : realGamma 1 (Real.pi / 6) (-1 / 5) ∈ Set.Ioo 0 1 := by
      unfold realGamma; rw [htan, one_mul]
      exact ⟨div_pos (by positivity) hδ_pos, (div_lt_one hδ_pos).mpr (by rw [hδ]; linarith)⟩
    have hmain := realTwoDimRzf_norm_sq_lt_mvdr_and_zf (σ₁Sq := 1 / 10)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by norm_num) one_pos hγ
    refine ⟨hmain.2.mpr ?_, hmain.1⟩
    rw [hsin]
    norm_num

end RealMainTheorems

end Papers.arxiv_2109_05342
