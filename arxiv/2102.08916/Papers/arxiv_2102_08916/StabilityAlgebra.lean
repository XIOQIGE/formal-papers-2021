module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Trakhinin, "On weak stability of shock
   waves in 2D compressible elastodynamics", arXiv:2102.08916v1,
   https://arxiv.org/abs/2102.08916v1.
   Original paper copyright (c) 2021 Yuri Trakhinin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2102_08916.Defs

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.Tendsto
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability Algebra and Dispersion-Branch Analysis

Algebraic identities, parameter positivity, uniform stability condition equivalences, discriminant
analysis, reduced Lopatinski polynomials `(47)` and `(48)`, right-half-plane dispersion branches
`λ±`, nonexistence of violently unstable roots (`η > 0`), boundary limits `η → 0⁺`, and exact
root classification at `K = K₁ + K₂`.

## References

- Yuri Trakhinin, *On weak stability of shock waves in 2D compressible elastodynamics*,
  `arXiv:2102.08916v1` (2021-02-17, §§2–3).
-/

public section

namespace Papers.arxiv_2102_08916

open Filter Matrix Set
open scoped Topology

/-! ### 1. Positivity, Algebraic Identities, and Uniform Stability Equivalences -/

/-- Squared normal elastic Mach parameter `M₁²` is nonnegative. -/
theorem m1Sq_nonneg (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ m1Sq ℱ := by rw [m1Sq_apply]; positivity
/-- Squared tangential elastic Mach parameter `M₂²` is nonnegative. -/
theorem m2Sq_nonneg (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ m2Sq ℱ := by rw [m2Sq_apply]; positivity
/-- Squared fast elastic speed `M_*² = 1 + M₁²` satisfies `1 ≤ M_*²`. -/
theorem mStarSq_ge_one (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : 1 ≤ mStarSq ℱ := by
  rw [mStarSq_apply]; linarith [m1Sq_nonneg ℱ]
/-- Squared fast elastic speed `M_*²` is strictly positive. -/
theorem mStarSq_pos (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : 0 < mStarSq ℱ := by
  linarith [mStarSq_ge_one ℱ]
/-- Downstream Mach number `M` is strictly positive when `M₁ < M`. -/
theorem m_pos {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ} (hM₁ : Real.sqrt (m1Sq ℱ) < M) :
    0 < M := by linarith [Real.sqrt_nonneg (m1Sq ℱ)]
/-- `M₁² < M²` when `M₁ < M`. -/
theorem m1Sq_lt_mSq {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ} (hM₁ : Real.sqrt (m1Sq ℱ) < M) :
    m1Sq ℱ < M ^ 2 := by
  rw [← Real.sq_sqrt (m1Sq_nonneg ℱ)]; nlinarith [Real.sqrt_nonneg (m1Sq ℱ)]
/-- `M² < M_*²` when `0 ≤ M` and `M < M_*`. -/
theorem mSq_lt_mStarSq {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ} (hM0 : 0 ≤ M)
    (hM : M < Real.sqrt (mStarSq ℱ)) : M ^ 2 < mStarSq ℱ := by
  rw [← Real.sq_sqrt (mStarSq_pos ℱ).le]; nlinarith [Real.sqrt_nonneg (mStarSq ℱ)]
/-- Squared elastic Mach number `M̃² = M² - M₁²` is strictly positive when `M₁ < M`. -/
theorem tildeMSq_pos {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ} (hM₁ : Real.sqrt (m1Sq ℱ) < M) :
    0 < tildeMSq M ℱ := by rw [tildeMSq_apply]; linarith [m1Sq_lt_mSq hM₁]
/-- Squared elastic Mach number `M̃²` satisfies `M̃² < 1` when `0 ≤ M < M_*`. -/
theorem tildeMSq_lt_one {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ} (hM0 : 0 ≤ M)
    (hM : M < Real.sqrt (mStarSq ℱ)) : tildeMSq M ℱ < 1 := by
  rw [tildeMSq_apply]; linarith [mSq_lt_mStarSq hM0 hM, mStarSq_apply ℱ]
/-- Squared subsonic parameter `β² = M_*² - M²` is strictly positive under `0 ≤ M < M_*`. -/
theorem betaSq_pos {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ} (hM0 : 0 ≤ M)
    (hM : M < Real.sqrt (mStarSq ℱ)) : 0 < betaSq M ℱ := by
  rw [betaSq_apply]; linarith [mSq_lt_mStarSq hM0 hM]
/-- Subsonic parameter `β = √(M_*² - M²)` is strictly positive under `0 ≤ M < M_*`. -/
theorem betaParam_pos {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ} (hM0 : 0 ≤ M)
    (hM : M < Real.sqrt (mStarSq ℱ)) : 0 < betaParam M ℱ := by
  rw [betaParam_apply]; exact Real.sqrt_pos.mpr (betaSq_pos hM0 hM)
/-- `betaParam M ℱ ^ 2 = betaSq M ℱ` when `0 ≤ betaSq M ℱ`. -/
theorem betaParam_sq {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ} (hβ : 0 ≤ betaSq M ℱ) :
    betaParam M ℱ ^ 2 = betaSq M ℱ := by rw [betaParam_apply, Real.sq_sqrt hβ]
/-- Identity `M̃² + β² = 1`. -/
theorem tildeMSq_add_betaSq (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) :
    tildeMSq M ℱ + betaSq M ℱ = 1 := by rw [tildeMSq_apply, betaSq_apply, mStarSq_apply]; ring
/-- Baseline parameter `K₂ = 1 + M₂²` satisfies `1 ≤ K₂`. -/
theorem k2Param_ge_one (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : 1 ≤ k2Param ℱ := by
  rw [k2Param_apply]; linarith [m2Sq_nonneg ℱ]
/-- Baseline parameter `K₂ = 1 + M₂²` is strictly positive. -/
theorem k2Param_pos (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : 0 < k2Param ℱ := by
  linarith [k2Param_ge_one ℱ]
/-- Lagrange identity `ℓ₀² + (det ℱ)² = M₁² M₂²`. -/
theorem ell0_sq_add_det_sq_eq (ℱ : Matrix (Fin 2) (Fin 2) ℝ) :
    ell0 ℱ ^ 2 + ℱ.det ^ 2 = m1Sq ℱ * m2Sq ℱ := by
  rw [ell0_apply, m1Sq_apply, m2Sq_apply, Matrix.det_fin_two]; ring
/-- Cauchy-Schwarz inequality `ℓ₀² ≤ M₁² M₂²`. -/
theorem ell0_sq_le_m1Sq_mul_m2Sq (ℱ : Matrix (Fin 2) (Fin 2) ℝ) :
    ell0 ℱ ^ 2 ≤ m1Sq ℱ * m2Sq ℱ := by linarith [ell0_sq_add_det_sq_eq ℱ, sq_nonneg ℱ.det]
/-- Identity `M_*² K₂ - ℓ₀² = M_*² + M₂² + (det ℱ)²`. -/
theorem mStarSq_mul_k2Param_sub_ell0_sq_eq (ℱ : Matrix (Fin 2) (Fin 2) ℝ) :
    mStarSq ℱ * k2Param ℱ - ell0 ℱ ^ 2 = mStarSq ℱ + m2Sq ℱ + ℱ.det ^ 2 := by
  have h := ell0_sq_add_det_sq_eq ℱ; rw [mStarSq_apply, k2Param_apply]; linarith
/-- Squared auxiliary radical `σ² = M_*² K₂ - ℓ₀²`. -/
theorem sigmaParam_sq (ℱ : Matrix (Fin 2) (Fin 2) ℝ) :
    sigmaParam ℱ ^ 2 = mStarSq ℱ * k2Param ℱ - ell0 ℱ ^ 2 := by
  rw [sigmaParam_apply, ← k2Param_apply, mStarSq_mul_k2Param_sub_ell0_sq_eq, Real.sq_sqrt]
  linarith [mStarSq_ge_one ℱ, m2Sq_nonneg ℱ, sq_nonneg ℱ.det]
/-- Auxiliary radical `σ` satisfies `1 ≤ σ`. -/
theorem sigmaParam_ge_one (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : 1 ≤ sigmaParam ℱ := by
  rw [sigmaParam_apply, ← k2Param_apply, mStarSq_mul_k2Param_sub_ell0_sq_eq]
  exact Real.one_le_sqrt.mpr (by linarith [mStarSq_ge_one ℱ, m2Sq_nonneg ℱ, sq_nonneg ℱ.det])
/-- Auxiliary radical `σ` is strictly positive. -/
theorem sigmaParam_pos (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : 0 < sigmaParam ℱ := by
  linarith [sigmaParam_ge_one ℱ]
/-- Alternative radical formula `σ = √(1 + (ℱ : ℱ) + (det ℱ)²)`. -/
theorem sigmaParam_eq_alt (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : sigmaParam ℱ =
    Real.sqrt (1 + (ℱ 0 0 ^ 2 + ℱ 1 0 ^ 2 + ℱ 0 1 ^ 2 + ℱ 1 1 ^ 2) + ℱ.det ^ 2) := by
  rw [sigmaParam_apply, ← k2Param_apply, mStarSq_mul_k2Param_sub_ell0_sq_eq, mStarSq_apply,
    m1Sq_apply, m2Sq_apply]; congr 1; ring
/-- Key identity `M² σ² - ℓ₀² β² = M_*² (M₂² (M² - M₁²) + M² + (det ℱ)²)`. -/
theorem mSq_mul_sigmaSq_sub_ell0_sq_mul_betaSq (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) :
    M ^ 2 * sigmaParam ℱ ^ 2 - ell0 ℱ ^ 2 * betaSq M ℱ =
      mStarSq ℱ * (m2Sq ℱ * (M ^ 2 - m1Sq ℱ) + M ^ 2 + ℱ.det ^ 2) := by
  have h1 := sigmaParam_sq ℱ; rw [k2Param_apply, mStarSq_apply] at h1
  rw [betaSq_apply, mStarSq_apply]
  linear_combination M ^ 2 * h1 - (1 + m1Sq ℱ) * ell0_sq_add_det_sq_eq ℱ
/-- Strict bound `|ℓ₀| β < M σ` under `M₁ < M < M_*`. -/
theorem ell0_mul_beta_lt_m_mul_sigma {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) :
    |ell0 ℱ| * betaParam M ℱ < M * sigmaParam ℱ := by
  have hm := m_pos hMach.1; have hβ := betaParam_pos hm.le hMach.2
  have h1 := m1Sq_lt_mSq hMach.1; have h2 := mSq_mul_sigmaSq_sub_ell0_sq_mul_betaSq M ℱ
  rw [← betaParam_sq (betaSq_pos hm.le hMach.2).le, ← sq_abs (ell0 ℱ)] at h2
  have h3 : 0 < mStarSq ℱ * (m2Sq ℱ * (M ^ 2 - m1Sq ℱ) + M ^ 2 + ℱ.det ^ 2) :=
    mul_pos (mStarSq_pos ℱ) (by nlinarith [m2Sq_nonneg ℱ, sq_nonneg ℱ.det])
  by_contra hle; nlinarith [mul_pos hm (sigmaParam_pos ℱ), mul_nonneg (abs_nonneg (ell0 ℱ)) hβ.le]
/-- Lower stability threshold `K₁` is strictly positive under `M₁ < M < M_*`. -/
theorem k1Param_pos {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) : 0 < k1Param M ℱ := by
  rw [k1Param_apply]; exact div_pos (sq_pos_of_pos (sub_pos.mpr
    (ell0_mul_beta_lt_m_mul_sigma hMach))) (pow_pos (mStarSq_pos ℱ) 2)
/-- Non-strict comparison `K₁ ≤ K₃` whenever `0 ≤ M`. -/
theorem k1Param_le_k3Param {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ} (hM0 : 0 ≤ M) :
    k1Param M ℱ ≤ k3Param M ℱ := by
  rw [k1Param_apply, k3Param_apply, betaParam_apply]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith [mul_nonneg hM0 (sigmaParam_pos ℱ).le,
    mul_nonneg (abs_nonneg (ell0 ℱ)) (Real.sqrt_nonneg (betaSq M ℱ))]
/-- Strict comparison `K₁ < K₃` under `M₁ < M < M_*` and `ℓ₀ ≠ 0`. -/
theorem k1Param_lt_k3Param {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) (hell : ell0 ℱ ≠ 0) :
    k1Param M ℱ < k3Param M ℱ := by
  rw [k1Param_apply, k3Param_apply]; refine div_lt_div_of_pos_right ?_ (pow_pos (mStarSq_pos ℱ) 2)
  have hm := m_pos hMach.1; have := mul_pos (mul_pos hm (sigmaParam_pos ℱ))
    (mul_pos (abs_pos.mpr hell) (betaParam_pos hm.le hMach.2)); nlinarith
/-- Stability parameter `K` is strictly positive for `0 < R` and `M₁ < M`. -/
theorem kParam_pos {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ} (hR : 0 < R)
    (hM₁ : Real.sqrt (m1Sq ℱ) < M) : 0 < kParam M R ℱ := by
  rw [kParam_apply]; linarith [mul_pos hR (sub_pos.mpr (m1Sq_lt_mSq hM₁)), m2Sq_nonneg ℱ]
/-- Strict inequality `ℓ₀² < M² K` for `0 < R` and `M₁ < M`. -/
theorem mSq_mul_kParam_sub_ell0_sq_pos {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ} (hR : 0 < R)
    (hM₁ : Real.sqrt (m1Sq ℱ) < M) : ell0 ℱ ^ 2 < M ^ 2 * kParam M R ℱ := by
  rw [kParam_apply]
  have hpos := mul_pos (sq_pos_of_pos (m_pos hM₁)) (mul_pos hR (sub_pos.mpr (m1Sq_lt_mSq hM₁)))
  have hle : ell0 ℱ ^ 2 ≤ M ^ 2 * m2Sq ℱ :=
    (ell0_sq_le_m1Sq_mul_m2Sq ℱ).trans (mul_le_mul_of_nonneg_right (m1Sq_lt_mSq hM₁).le
      (m2Sq_nonneg ℱ))
  linarith
/-- Equivalence between `(25)` and `(40)` (`K < K₁ + K₂`) under `M₁ < M < M_*`. -/
theorem uniformStabilityCondition_iff_k {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) :
    UniformStabilityCondition M R ℱ ↔ UniformStabilityConditionK M R ℱ := by
  have hβsq := betaSq_pos (m_pos hMach.1).le hMach.2; have hms0 := (mStarSq_pos ℱ).ne'
  have hσsq : sigmaParam ℱ ^ 2 =
      1 + (ℱ 0 0 ^ 2 + ℱ 1 0 ^ 2 + ℱ 0 1 ^ 2 + ℱ 1 1 ^ 2) + ℱ.det ^ 2 := by
    rw [sigmaParam_eq_alt, Real.sq_sqrt]; positivity
  have hsqrt : Real.sqrt ((1 + ℱ 0 0 ^ 2 + ℱ 0 1 ^ 2 - M ^ 2) * (1 + (ℱ 0 0 ^ 2 + ℱ 1 0 ^ 2 +
      ℱ 0 1 ^ 2 + ℱ 1 1 ^ 2) + ℱ.det ^ 2)) = betaParam M ℱ * sigmaParam ℱ := by
    rw [betaParam_apply, ← Real.sqrt_sq (sigmaParam_pos ℱ).le, ← Real.sqrt_mul hβsq.le, hσsq,
      betaSq_apply, mStarSq_apply, m1Sq_apply]; congr 1; ring
  conv_rhs =>
    rw [uniformStabilityConditionK_iff, ← mul_lt_mul_iff_left₀ (pow_pos (mStarSq_pos ℱ) 2),
      add_mul, k1Param_apply, div_mul_cancel₀ _ (pow_ne_zero 2 hms0), ← sub_pos]
  conv_lhs => rw [uniformStabilityCondition_iff, hsqrt, gt_iff_lt, ← sub_pos]
  refine iff_of_eq (congrArg (0 < ·) ?_)
  have h2 : k2Param ℱ * mStarSq ℱ ^ 2 = mStarSq ℱ * (sigmaParam ℱ ^ 2 + ell0 ℱ ^ 2) := by
    rw [sigmaParam_sq]; ring
  have h3 := betaParam_sq hβsq.le; have h4 := sq_abs (ell0 ℱ); rw [betaSq_apply] at h3
  rw [show (M * sigmaParam ℱ - |ell0 ℱ| * betaParam M ℱ) ^ 2 + k2Param ℱ * mStarSq ℱ ^ 2 -
      kParam M R ℱ * mStarSq ℱ ^ 2 = (mStarSq ℱ + M ^ 2) * sigmaParam ℱ ^ 2 -
      kParam M R ℱ * mStarSq ℱ ^ 2 + ell0 ℱ ^ 2 * (2 * mStarSq ℱ - M ^ 2) -
      2 * M * |ell0 ℱ| * (betaParam M ℱ * sigmaParam ℱ) by nlinarith, hσsq, kParam_apply,
    mStarSq_apply, m1Sq_apply, m2Sq_apply, ell0_apply]; ring
/-- Equivalence between `(27)` and `(40)` (`K < K₁ + K₂`) under `M₁ < M < M_*`. -/
theorem uniformStabilityCondition1_iff_k {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) :
    UniformStabilityCondition1 M R ℱ ↔ UniformStabilityConditionK M R ℱ := by
  have hms := (mStarSq_pos ℱ).ne'; have hsq := Real.sq_sqrt (tildeMSq_pos hMach.1).le
  have hd : dDiscrim M ℱ / mStarSq ℱ ^ 2 = k1Param M ℱ - tildeMSq M ℱ := by
    rw [dDiscrim_apply, k1Param_apply]; field_simp; linear_combination -mStarSq ℱ ^ 2 * hsq
  rw [uniformStabilityCondition1_iff, uniformStabilityConditionK_iff, ← sub_pos,
    show 1 + dDiscrim M ℱ / mStarSq ℱ ^ 2 - tildeMSq M ℱ * (R - 1) = k1Param M ℱ + k2Param ℱ -
      kParam M R ℱ by rw [hd, tildeMSq_apply, k2Param_apply, kParam_apply]; ring, sub_pos]
private theorem dDiscrim_gap (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ)
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) :
    |ell0 ℱ| * betaParam M ℱ + mStarSq ℱ * Real.sqrt (tildeMSq M ℱ) ≤
      M * Real.sqrt (1 + m1Sq ℱ + m2Sq ℱ) := by
  have hm := m_pos hMach.1; have hβ := betaParam_pos hm.le hMach.2
  set m1 := Real.sqrt (m1Sq ℱ); set m2 := Real.sqrt (m2Sq ℱ); set mt := Real.sqrt (tildeMSq M ℱ)
  have h1 := Real.sq_sqrt (m1Sq_nonneg ℱ); have h2 := Real.sq_sqrt (m2Sq_nonneg ℱ)
  have h3 : mt ^ 2 = M ^ 2 - m1Sq ℱ := by
    rw [← tildeMSq_apply, Real.sq_sqrt (tildeMSq_pos hMach.1).le]
  have h4 := Real.sq_sqrt (by linarith [m1Sq_nonneg ℱ, m2Sq_nonneg ℱ] : 0 ≤ 1 + m1Sq ℱ + m2Sq ℱ)
  have hB : betaParam M ℱ ^ 2 = 1 - mt ^ 2 := by
    rw [betaParam_sq (betaSq_pos hm.le hMach.2).le, h3, betaSq_apply, mStarSq_apply]; ring
  have hdiff : (M * Real.sqrt (1 + m1Sq ℱ + m2Sq ℱ)) ^ 2 -
      (m1 * m2 * betaParam M ℱ + mStarSq ℱ * mt) ^ 2 =
      mStarSq ℱ * (m1 * betaParam M ℱ - m2 * mt) ^ 2 := by
    rw [mul_pow, h4, mStarSq_apply, ← h1, ← h2]
    linear_combination (1 + m1 ^ 2 + m2 ^ 2) * (by linarith : M ^ 2 = m1 ^ 2 + mt ^ 2) -
      m1 ^ 2 * (1 + m1 ^ 2 + m2 ^ 2) * hB
  have hell : |ell0 ℱ| ≤ m1 * m2 := by
    rw [← Real.sqrt_mul (m1Sq_nonneg ℱ), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (ell0_sq_le_m1Sq_mul_m2Sq ℱ)
  have hge : m1 * m2 * betaParam M ℱ + mStarSq ℱ * mt ≤ M * Real.sqrt (1 + m1Sq ℱ + m2Sq ℱ) := by
    by_contra hlt
    nlinarith [mul_nonneg (mStarSq_pos ℱ).le (sq_nonneg (m1 * betaParam M ℱ - m2 * mt)),
      mul_nonneg hm.le (Real.sqrt_nonneg (1 + m1Sq ℱ + m2Sq ℱ))]
  nlinarith [hβ.le]
/-- Stabilizing elastic discriminant `𝒟 ≥ 0` under `M₁ < M < M_*`. -/
theorem dDiscrim_nonneg {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) : 0 ≤ dDiscrim M ℱ := by
  have hm := m_pos hMach.1; have hσ : Real.sqrt (1 + m1Sq ℱ + m2Sq ℱ) ≤ sigmaParam ℱ := by
    rw [sigmaParam_apply, ← k2Param_apply, mStarSq_mul_k2Param_sub_ell0_sq_eq, mStarSq_apply]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ℱ.det])
  rw [dDiscrim_apply]; exact mul_nonneg (by nlinarith [dDiscrim_gap M ℱ hMach])
    (by linarith [ell0_mul_beta_lt_m_mul_sigma hMach,
      mul_nonneg (mStarSq_pos ℱ).le (Real.sqrt_nonneg (tildeMSq M ℱ))])
/-- Strict positivity `0 < 𝒟` whenever `det ℱ ≠ 0` and `M₁ < M < M_*`. -/
theorem dDiscrim_pos_of_det_ne_zero {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) (hdet : ℱ.det ≠ 0) :
    0 < dDiscrim M ℱ := by
  have hm := m_pos hMach.1; have hσ : Real.sqrt (1 + m1Sq ℱ + m2Sq ℱ) < sigmaParam ℱ := by
    rw [sigmaParam_apply, ← k2Param_apply, mStarSq_mul_k2Param_sub_ell0_sq_eq, mStarSq_apply]
    exact Real.sqrt_lt_sqrt (by linarith [m1Sq_nonneg ℱ, m2Sq_nonneg ℱ])
      (by linarith [sq_pos_of_ne_zero hdet])
  rw [dDiscrim_apply]; exact mul_pos (by nlinarith [dDiscrim_gap M ℱ hMach])
    (by linarith [ell0_mul_beta_lt_m_mul_sigma hMach,
      mul_nonneg (mStarSq_pos ℱ).le (Real.sqrt_nonneg (tildeMSq M ℱ))])
/-- Degenerate matrix `ℱ = !![1, 0; 1, 0]` at `M = √(3/2)` satisfies `SatisfiesDimensionlessLax`
with `M₋ = 2` while `𝒟 = 0`. -/
theorem dDiscrim_zero_counterexample :
    SatisfiesDimensionlessLax (Real.sqrt (3 / 2)) 2 !![(1 : ℝ), 0; 1, 0] ∧
      dDiscrim (Real.sqrt (3 / 2)) !![(1 : ℝ), 0; 1, 0] = 0 := by
  let ℱ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 0]
  have hm1 : m1Sq ℱ = 1 := by simp [m1Sq_apply, ℱ]
  have hms : mStarSq ℱ = 2 := by rw [mStarSq_apply, hm1]; norm_num
  have hell : ell0 ℱ = 1 := by simp [ell0_apply, ℱ]
  have hσ : sigmaParam ℱ = Real.sqrt 3 := by
    rw [sigmaParam_apply, hms, show m2Sq ℱ = 1 by simp [m2Sq_apply, ℱ], hell]; norm_num
  have hβ : betaParam (Real.sqrt (3 / 2)) ℱ = Real.sqrt (1 / 2) := by
    rw [betaParam_apply, betaSq_apply, hms, Real.sq_sqrt (by norm_num)]; norm_num
  have hmul : Real.sqrt (3 / 2) * Real.sqrt 3 = 3 * Real.sqrt (1 / 2) := by
    rw [← Real.sqrt_mul (by norm_num), show (3 / 2 : ℝ) * 3 = 3 ^ 2 * (1 / 2) by norm_num,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_⟩
  · rw [satisfiesDimensionlessLax_iff, hm1, hms, Real.sq_sqrt (by norm_num), Real.sqrt_one,
      ← Real.sqrt_div (by norm_num)]
    refine ⟨Real.lt_sqrt_of_sq_lt (by norm_num),
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num), ?_⟩
    norm_num; exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  · change dDiscrim (Real.sqrt (3 / 2)) ℱ = 0
    rw [dDiscrim_apply, hσ, hell, hβ, hms, tildeMSq_apply, hm1, Real.sq_sqrt (by norm_num),
      show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, show Real.sqrt (3 / 2) * Real.sqrt 3 -
      |(1 : ℝ)| * Real.sqrt (1 / 2) - 2 * Real.sqrt (1 / 2) = 0 by rw [hmul, abs_one]; ring,
      zero_mul]
/-- Any parameter triple satisfying `M̃² (R - 1) < 1` under `M₁ < M < M_*` satisfies
`UniformStabilityCondition`. -/
theorem uniformStabilityCondition_of_compressive_bound {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ))
    (hbd : tildeMSq M ℱ * (R - 1) < 1) : UniformStabilityCondition M R ℱ := by
  rw [uniformStabilityCondition_iff_k hMach, ← uniformStabilityCondition1_iff_k hMach,
    uniformStabilityCondition1_iff]
  linarith [div_nonneg (dDiscrim_nonneg hMach) (sq_nonneg (mStarSq ℱ))]
/-- Rarefaction shocks (`R ≤ 1`) are always uniformly stable under `M₁ < M < M_*`. -/
theorem uniformStabilityCondition_of_rarefaction {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) (hR : R ≤ 1) :
    UniformStabilityCondition M R ℱ :=
  uniformStabilityCondition_of_compressive_bound hMach (by
    linarith [mul_nonpos_of_nonneg_of_nonpos (tildeMSq_pos hMach.1).le (by linarith : R - 1 ≤ 0)])
/-- Diagonal Cauchy-Green specialization `ℓ₀ = 0` of the uniform stability condition. -/
theorem uniformStabilityCondition_of_ell0_eq_zero {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) (hell : ell0 ℱ = 0) :
    UniformStabilityCondition M R ℱ ↔
      kParam M R ℱ < M ^ 2 * k2Param ℱ / mStarSq ℱ + k2Param ℱ := by
  rw [uniformStabilityCondition_iff_k hMach, uniformStabilityConditionK_iff, k1Param_apply, hell]
  have hσsq : sigmaParam ℱ ^ 2 = mStarSq ℱ * k2Param ℱ := by rw [sigmaParam_sq, hell]; ring
  have hms := (mStarSq_pos ℱ).ne'
  rw [abs_zero, zero_mul, sub_zero, mul_pow, hσsq, show M ^ 2 * (mStarSq ℱ * k2Param ℱ) /
      mStarSq ℱ ^ 2 = M ^ 2 * k2Param ℱ / mStarSq ℱ by field_simp]

/-! ### 2. Reduced System `(45)–(48)`, RHP Square Root, and Dispersion Branches -/

/-- Dispersion polynomial `(45)`: `M² (s + λ)² - M_*² λ² + K₂ w² - 2 i ℓ₀ λ w`. -/
def eq83Poly (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s lam : ℂ) (w : ℝ) : ℂ :=
  (M : ℂ) ^ 2 * (s + lam) ^ 2 - (mStarSq ℱ : ℂ) * lam ^ 2 +
    (k2Param ℱ : ℂ) * (w : ℂ) ^ 2 - 2 * Complex.I * (ell0 ℱ : ℂ) * lam * (w : ℂ)
theorem eq83Poly_def : eq83Poly = fun (M : ℝ) ℱ (s lam : ℂ) (w : ℝ) ↦ (M : ℂ) ^ 2 *
    (s + lam) ^ 2 - (mStarSq ℱ : ℂ) * lam ^ 2 + (k2Param ℱ : ℂ) * (w : ℂ) ^ 2 -
    2 * Complex.I * (ell0 ℱ : ℂ) * lam * (w : ℂ) := by rfl
@[simp] theorem eq83Poly_apply (M ℱ s lam w) : eq83Poly M ℱ s lam w = (M : ℂ) ^ 2 *
    (s + lam) ^ 2 - (mStarSq ℱ : ℂ) * lam ^ 2 + (k2Param ℱ : ℂ) * (w : ℂ) ^ 2 -
    2 * Complex.I * (ell0 ℱ : ℂ) * lam * (w : ℂ) := by rfl
/-- Boundary Lopatinski polynomial `(46)`: `M² (s + λ)² - M² λ² + K w² - 2 i ℓ₀ λ w`. -/
def eq86Poly (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s lam : ℂ) (w : ℝ) : ℂ :=
  (M : ℂ) ^ 2 * (s + lam) ^ 2 - (M : ℂ) ^ 2 * lam ^ 2 +
    (kParam M R ℱ : ℂ) * (w : ℂ) ^ 2 - 2 * Complex.I * (ell0 ℱ : ℂ) * lam * (w : ℂ)
theorem eq86Poly_def : eq86Poly = fun (M R : ℝ) ℱ (s lam : ℂ) (w : ℝ) ↦ (M : ℂ) ^ 2 *
    (s + lam) ^ 2 - (M : ℂ) ^ 2 * lam ^ 2 + (kParam M R ℱ : ℂ) * (w : ℂ) ^ 2 -
    2 * Complex.I * (ell0 ℱ : ℂ) * lam * (w : ℂ) := by rfl
@[simp] theorem eq86Poly_apply (M R ℱ s lam w) : eq86Poly M R ℱ s lam w = (M : ℂ) ^ 2 *
    (s + lam) ^ 2 - (M : ℂ) ^ 2 * lam ^ 2 + (kParam M R ℱ : ℂ) * (w : ℂ) ^ 2 -
    2 * Complex.I * (ell0 ℱ : ℂ) * lam * (w : ℂ) := by rfl
/-- Normalized dispersion polynomial `(47)` with `|ℓ₀|`. -/
def eq83Abs (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s lam : ℂ) (w : ℝ) : ℂ :=
  (M : ℂ) ^ 2 * (s + lam) ^ 2 - (mStarSq ℱ : ℂ) * lam ^ 2 +
    (k2Param ℱ : ℂ) * (w : ℂ) ^ 2 - 2 * Complex.I * ((|ell0 ℱ| : ℝ) : ℂ) * lam * (w : ℂ)
theorem eq83Abs_def : eq83Abs = fun (M : ℝ) ℱ (s lam : ℂ) (w : ℝ) ↦ (M : ℂ) ^ 2 *
    (s + lam) ^ 2 - (mStarSq ℱ : ℂ) * lam ^ 2 + (k2Param ℱ : ℂ) * (w : ℂ) ^ 2 -
    2 * Complex.I * ((|ell0 ℱ| : ℝ) : ℂ) * lam * (w : ℂ) := by rfl
@[simp] theorem eq83Abs_apply (M ℱ s lam w) : eq83Abs M ℱ s lam w = (M : ℂ) ^ 2 *
    (s + lam) ^ 2 - (mStarSq ℱ : ℂ) * lam ^ 2 + (k2Param ℱ : ℂ) * (w : ℂ) ^ 2 -
    2 * Complex.I * ((|ell0 ℱ| : ℝ) : ℂ) * lam * (w : ℂ) := by rfl
/-- Normalized boundary Lopatinski polynomial `(48)` with `|ℓ₀|`. -/
def eq86Abs (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s lam : ℂ) (w : ℝ) : ℂ :=
  (M : ℂ) ^ 2 * (s + lam) ^ 2 - (M : ℂ) ^ 2 * lam ^ 2 +
    (kParam M R ℱ : ℂ) * (w : ℂ) ^ 2 - 2 * Complex.I * ((|ell0 ℱ| : ℝ) : ℂ) * lam * (w : ℂ)
theorem eq86Abs_def : eq86Abs = fun (M R : ℝ) ℱ (s lam : ℂ) (w : ℝ) ↦ (M : ℂ) ^ 2 *
    (s + lam) ^ 2 - (M : ℂ) ^ 2 * lam ^ 2 + (kParam M R ℱ : ℂ) * (w : ℂ) ^ 2 -
    2 * Complex.I * ((|ell0 ℱ| : ℝ) : ℂ) * lam * (w : ℂ) := by rfl
@[simp] theorem eq86Abs_apply (M R ℱ s lam w) : eq86Abs M R ℱ s lam w = (M : ℂ) ^ 2 *
    (s + lam) ^ 2 - (M : ℂ) ^ 2 * lam ^ 2 + (kParam M R ℱ : ℂ) * (w : ℂ) ^ 2 -
    2 * Complex.I * ((|ell0 ℱ| : ℝ) : ℂ) * lam * (w : ℂ) := by rfl
/-- Equality relating `eq83Poly` and `eq83Abs` via frequency sign flip. -/
theorem eq83Poly_eq_eq83Abs (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s lam : ℂ) (w : ℝ) :
    eq83Poly M ℱ s lam w = eq83Abs M ℱ s lam (if 0 ≤ ell0 ℱ then w else -w) := by
  rw [eq83Poly_apply, eq83Abs_apply]; split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h)]; push_cast; ring
/-- Equality relating `eq86Poly` and `eq86Abs` via frequency sign flip. -/
theorem eq86Poly_eq_eq86Abs (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s lam : ℂ) (w : ℝ) :
    eq86Poly M R ℱ s lam w = eq86Abs M R ℱ s lam (if 0 ≤ ell0 ℱ then w else -w) := by
  rw [eq86Poly_apply, eq86Abs_apply]; split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h)]; push_cast; ring
/-- Equivalence between roots of `(45)–(46)` and `(47)–(48)` under frequency sign flip. -/
theorem eq83_eq86_iff_abs (M R : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s lam : ℂ) (w : ℝ) :
    (eq83Poly M ℱ s lam w = 0 ∧ eq86Poly M R ℱ s lam w = 0) ↔
      (eq83Abs M ℱ s lam (if 0 ≤ ell0 ℱ then w else -w) = 0 ∧
        eq86Abs M R ℱ s lam (if 0 ≤ ell0 ℱ then w else -w) = 0) := by
  rw [eq83Poly_eq_eq83Abs, eq86Poly_eq_eq86Abs]
/-- Explicit right-half-plane complex square root with `0 ≤ (rhpSqrt z).re` and
`(rhpSqrt z)^2 = z` everywhere on `ℂ`. -/
noncomputable def rhpSqrt (z : ℂ) : ℂ := ⟨Real.sqrt ((‖z‖ + z.re) / 2),
  if 0 ≤ z.im then Real.sqrt ((‖z‖ - z.re) / 2) else -Real.sqrt ((‖z‖ - z.re) / 2)⟩
theorem rhpSqrt_def : rhpSqrt = fun z : ℂ ↦ (⟨Real.sqrt ((‖z‖ + z.re) / 2), if 0 ≤ z.im then
    Real.sqrt ((‖z‖ - z.re) / 2) else -Real.sqrt ((‖z‖ - z.re) / 2)⟩ : ℂ) := by rfl
@[simp] theorem rhpSqrt_re (z : ℂ) : (rhpSqrt z).re = Real.sqrt ((‖z‖ + z.re) / 2) := by rfl
@[simp] theorem rhpSqrt_im (z : ℂ) : (rhpSqrt z).im =
    if 0 ≤ z.im then Real.sqrt ((‖z‖ - z.re) / 2) else -Real.sqrt ((‖z‖ - z.re) / 2) := by rfl
/-- Fundamental squaring identity `(rhpSqrt z)^2 = z` for all `z : ℂ`. -/
theorem rhpSqrt_sq (z : ℂ) : rhpSqrt z ^ 2 = z := by
  have habs := abs_le.mp (Complex.abs_re_le_norm z)
  set u := Real.sqrt ((‖z‖ + z.re) / 2); set v := Real.sqrt ((‖z‖ - z.re) / 2)
  have hu : u ^ 2 = (‖z‖ + z.re) / 2 := Real.sq_sqrt (by linarith)
  have hr : v ^ 2 = (‖z‖ - z.re) / 2 := Real.sq_sqrt (by linarith)
  have hur : 2 * u * v = |z.im| := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * u * v), mul_pow, mul_pow, hu, hr,
      show (2 : ℝ) ^ 2 * ((‖z‖ + z.re) / 2) * ((‖z‖ - z.re) / 2) = ‖z‖ ^ 2 - z.re ^ 2 by ring,
      Complex.sq_norm_sub_sq_re, Real.sqrt_sq_eq_abs]
  refine Complex.ext (by simp only [sq, Complex.mul_re, rhpSqrt_re, rhpSqrt_im]; split_ifs <;>
    nlinarith [hu, hr]) ?_
  simp only [sq, Complex.mul_im, rhpSqrt_re, rhpSqrt_im]; split_ifs with him
  · rw [abs_of_nonneg him] at hur; linarith
  · rw [abs_of_neg (lt_of_not_ge him)] at hur; linarith
/-- Nonnegativity `0 ≤ (rhpSqrt z).re` for all `z : ℂ`. -/
theorem rhpSqrt_nonneg_re (z : ℂ) : 0 ≤ (rhpSqrt z).re := by
  rw [rhpSqrt_re]; exact Real.sqrt_nonneg _
private theorem norm_eq_re_of_im_zero {z : ℂ} (him : z.im = 0) (hre : 0 ≤ z.re) : ‖z‖ = z.re := by
  rw [show z = (z.re : ℂ) from Complex.ext rfl him, Complex.norm_real, Real.norm_of_nonneg hre,
    Complex.ofReal_re]
/-- Strict positivity `0 < (rhpSqrt z).re` away from the nonpositive real axis. -/
theorem rhpSqrt_re_pos {z : ℂ} (hz : z.im = 0 → 0 < z.re) : 0 < (rhpSqrt z).re := by
  rw [rhpSqrt_re, Real.sqrt_pos]; by_cases him : z.im = 0
  · rw [norm_eq_re_of_im_zero him (hz him).le]; linarith [hz him]
  · nlinarith [Complex.sq_norm_sub_sq_re z, sq_pos_of_ne_zero him, norm_nonneg z]
/-- Agreement of `rhpSqrt` with `Real.sqrt` on `[0, ∞)`. -/
theorem rhpSqrt_of_nonneg {x : ℝ} (hx : 0 ≤ x) : rhpSqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  have hnorm : ‖(x : ℂ)‖ = x := by simp [Complex.norm_real, Real.norm_of_nonneg hx]
  refine Complex.ext ?_ ?_
  · rw [rhpSqrt_re, hnorm, Complex.ofReal_re, Complex.ofReal_re]; congr 1; ring
  · rw [rhpSqrt_im, hnorm, Complex.ofReal_re, Complex.ofReal_im, sub_self, zero_div,
      Real.sqrt_zero]
    simp
/-- Uniqueness of the right-half-plane square root. -/
theorem eq_rhpSqrt_of_sq_eq_of_re_pos {z w : ℂ} (hsq : w ^ 2 = z) (hre : 0 < w.re) :
    w = rhpSqrt z := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq.trans (rhpSqrt_sq z).symm) with h | h
  · exact h
  · exfalso; have := congrArg Complex.re h
    rw [Complex.neg_re] at this; linarith [rhpSqrt_nonneg_re z]
/-- Continuity of `rhpSqrt` everywhere on `ℂ \ (-∞, 0]`. -/
theorem continuousAt_rhpSqrt {z : ℂ} (hz : z.im = 0 → 0 < z.re) : ContinuousAt rhpSqrt z := by
  have hre : ContinuousAt (fun w : ℂ ↦ (rhpSqrt w).re) z :=
    (by fun_prop : Continuous fun w : ℂ ↦ Real.sqrt ((‖w‖ + w.re) / 2)).continuousAt
  let g : ℂ → ℝ := fun w ↦ Real.sqrt ((‖w‖ - w.re) / 2)
  have hg : Continuous g := by fun_prop
  have him : ContinuousAt (fun w : ℂ ↦ (rhpSqrt w).im) z := by
    rcases lt_trichotomy z.im 0 with hlt | heq | hgt
    · refine hg.neg.continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hlt] with w hw
      simp only [rhpSqrt_im, Pi.neg_apply, g, hw.not_ge, ↓reduceIte]
    · have hnorm := norm_eq_re_of_im_zero heq (hz heq).le
      rw [ContinuousAt, show (rhpSqrt z).im = 0 by rw [rhpSqrt_im, heq, hnorm]; simp]
      refine tendsto_zero_iff_abs_tendsto_zero _ |>.mpr ?_
      have habs : (abs ∘ fun w : ℂ ↦ (rhpSqrt w).im) = g := funext fun w ↦ by
        simp only [Function.comp_apply, rhpSqrt_im, g]
        split_ifs <;> [skip; rw [abs_neg]] <;> exact abs_of_nonneg (Real.sqrt_nonneg _)
      rw [habs, ← show g z = 0 by dsimp [g]; rw [hnorm, sub_self, zero_div, Real.sqrt_zero]]
      exact hg.continuousAt
    · refine hg.continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hgt] with w hw
      simp only [rhpSqrt_im, g, hw.le, ↓reduceIte]
  exact ((Complex.continuous_ofReal.continuousAt.comp hre).add
    ((Complex.continuous_ofReal.continuousAt.comp him).mul_const Complex.I)).congr
    (Eventually.of_forall fun w ↦ Complex.re_add_im (rhpSqrt w))
/-- Discriminant of the reduced dispersion quadratic `(47)`. -/
def discr83 (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s : ℂ) (w : ℝ) : ℂ :=
  (M : ℂ) ^ 2 * (mStarSq ℱ : ℂ) * s ^ 2 - 2 * Complex.I * ((|ell0 ℱ| : ℝ) : ℂ) * (M : ℂ) ^ 2 *
    s * (w : ℂ) + ((k2Param ℱ * betaSq M ℱ - ell0 ℱ ^ 2 : ℝ) : ℂ) * (w : ℂ) ^ 2
theorem discr83_def : discr83 = fun (M : ℝ) ℱ (s : ℂ) (w : ℝ) ↦ (M : ℂ) ^ 2 * (mStarSq ℱ : ℂ) *
    s ^ 2 - 2 * Complex.I * ((|ell0 ℱ| : ℝ) : ℂ) * (M : ℂ) ^ 2 * s * (w : ℂ) +
    ((k2Param ℱ * betaSq M ℱ - ell0 ℱ ^ 2 : ℝ) : ℂ) * (w : ℂ) ^ 2 := by rfl
@[simp] theorem discr83_apply (M ℱ s w) : discr83 M ℱ s w = (M : ℂ) ^ 2 * (mStarSq ℱ : ℂ) *
    s ^ 2 - 2 * Complex.I * ((|ell0 ℱ| : ℝ) : ℂ) * (M : ℂ) ^ 2 * s * (w : ℂ) +
    ((k2Param ℱ * betaSq M ℱ - ell0 ℱ ^ 2 : ℝ) : ℂ) * (w : ℂ) ^ 2 := by rfl
/-- Right-half-plane dispersion root `λ⁺` for normalized `(47)` with `|ℓ₀|`. -/
noncomputable def lamPlusAbs (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s : ℂ) (w : ℝ) : ℂ :=
  ((M : ℂ) ^ 2 * s - Complex.I * ((|ell0 ℱ| : ℝ) : ℂ) * (w : ℂ) + rhpSqrt (discr83 M ℱ s w)) /
    (betaSq M ℱ : ℂ)
theorem lamPlusAbs_def : lamPlusAbs = fun (M : ℝ) ℱ (s : ℂ) (w : ℝ) ↦ ((M : ℂ) ^ 2 * s -
    Complex.I * ((|ell0 ℱ| : ℝ) : ℂ) * (w : ℂ) + rhpSqrt (discr83 M ℱ s w)) /
    (betaSq M ℱ : ℂ) := by rfl
@[simp] theorem lamPlusAbs_apply (M ℱ s w) : lamPlusAbs M ℱ s w = ((M : ℂ) ^ 2 * s -
    Complex.I * ((|ell0 ℱ| : ℝ) : ℂ) * (w : ℂ) + rhpSqrt (discr83 M ℱ s w)) /
    (betaSq M ℱ : ℂ) := by rfl
/-- Left-half-plane dispersion root `λ⁻` for normalized `(47)` with `|ℓ₀|`. -/
noncomputable def lamMinusAbs (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s : ℂ) (w : ℝ) : ℂ :=
  ((M : ℂ) ^ 2 * s - Complex.I * ((|ell0 ℱ| : ℝ) : ℂ) * (w : ℂ) - rhpSqrt (discr83 M ℱ s w)) /
    (betaSq M ℱ : ℂ)
theorem lamMinusAbs_def : lamMinusAbs = fun (M : ℝ) ℱ (s : ℂ) (w : ℝ) ↦ ((M : ℂ) ^ 2 * s -
    Complex.I * ((|ell0 ℱ| : ℝ) : ℂ) * (w : ℂ) - rhpSqrt (discr83 M ℱ s w)) /
    (betaSq M ℱ : ℂ) := by rfl
@[simp] theorem lamMinusAbs_apply (M ℱ s w) : lamMinusAbs M ℱ s w = ((M : ℂ) ^ 2 * s -
    Complex.I * ((|ell0 ℱ| : ℝ) : ℂ) * (w : ℂ) - rhpSqrt (discr83 M ℱ s w)) /
    (betaSq M ℱ : ℂ) := by rfl
/-- Right-half-plane dispersion root `λ⁺` for `(45)` with signed `ℓ₀`. -/
noncomputable def lamPlus (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s : ℂ) (w : ℝ) : ℂ :=
  lamPlusAbs M ℱ s (if 0 ≤ ell0 ℱ then w else -w)
theorem lamPlus_def : lamPlus = fun (M : ℝ) ℱ (s : ℂ) (w : ℝ) ↦
    lamPlusAbs M ℱ s (if 0 ≤ ell0 ℱ then w else -w) := by rfl
@[simp] theorem lamPlus_apply (M ℱ s w) :
    lamPlus M ℱ s w = lamPlusAbs M ℱ s (if 0 ≤ ell0 ℱ then w else -w) := by rfl
/-- Left-half-plane dispersion root `λ⁻` for `(45)` with signed `ℓ₀`. -/
noncomputable def lamMinus (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s : ℂ) (w : ℝ) : ℂ :=
  lamMinusAbs M ℱ s (if 0 ≤ ell0 ℱ then w else -w)
theorem lamMinus_def : lamMinus = fun (M : ℝ) ℱ (s : ℂ) (w : ℝ) ↦
    lamMinusAbs M ℱ s (if 0 ≤ ell0 ℱ then w else -w) := by rfl
@[simp] theorem lamMinus_apply (M ℱ s w) :
    lamMinus M ℱ s w = lamMinusAbs M ℱ s (if 0 ≤ ell0 ℱ then w else -w) := by rfl
/-- Complete characterization of the roots of `(47)` as `λ⁺` and `λ⁻`. -/
theorem eq83Abs_iff_lamPlus_or_lamMinus {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hβ : betaSq M ℱ ≠ 0) (s lam : ℂ) (w : ℝ) :
    eq83Abs M ℱ s lam w = 0 ↔ lam = lamPlusAbs M ℱ s w ∨ lam = lamMinusAbs M ℱ s w := by
  have hβc : (betaSq M ℱ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  have hms : (mStarSq ℱ : ℂ) = (M : ℂ) ^ 2 + (betaSq M ℱ : ℂ) := by
    exact_mod_cast (by rw [betaSq_apply]; ring : mStarSq ℱ = M ^ 2 + betaSq M ℱ)
  have hell : ((|ell0 ℱ| : ℝ) : ℂ) ^ 2 = (ell0 ℱ : ℂ) ^ 2 := by exact_mod_cast sq_abs (ell0 ℱ)
  have hq : -(betaSq M ℱ : ℂ) * eq83Abs M ℱ s lam w = ((betaSq M ℱ : ℂ) * lam -
      ((M : ℂ) ^ 2 * s - Complex.I * ((|ell0 ℱ| : ℝ) : ℂ) * (w : ℂ))) ^ 2 -
      discr83 M ℱ s w := by
    rw [eq83Abs_apply, discr83_apply]; push_cast
    linear_combination (w : ℂ) ^ 2 * hell + ((M : ℂ) ^ 2 * s ^ 2 + (betaSq M ℱ : ℂ) * lam ^ 2) *
      hms - ((|ell0 ℱ| : ℝ) : ℂ) ^ 2 * (w : ℂ) ^ 2 * Complex.I_sq
  have hfact : -(betaSq M ℱ : ℂ) * eq83Abs M ℱ s lam w =
      (betaSq M ℱ : ℂ) ^ 2 * (lam - lamPlusAbs M ℱ s w) * (lam - lamMinusAbs M ℱ s w) := by
    rw [hq, ← rhpSqrt_sq (discr83 M ℱ s w), lamPlusAbs_apply, lamMinusAbs_apply]; field_simp; ring
  constructor
  · intro h0; rcases mul_eq_zero.mp (by rw [← hfact, h0, mul_zero]) with h1 | h2
    · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hβc)))
    · exact Or.inr (sub_eq_zero.mp h2)
  · rintro (rfl | rfl) <;> exact (mul_eq_zero.mp (by rw [hfact]; simp)).resolve_left
      (neg_ne_zero.mpr hβc)
/-- Complete characterization of the roots of `(45)` as `lamPlus` and `lamMinus`. -/
theorem eq83Poly_iff_lamPlus_or_lamMinus {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hβ : betaSq M ℱ ≠ 0) (s lam : ℂ) (w : ℝ) :
    eq83Poly M ℱ s lam w = 0 ↔ lam = lamPlus M ℱ s w ∨ lam = lamMinus M ℱ s w := by
  rw [eq83Poly_eq_eq83Abs, lamPlus_apply, lamMinus_apply]
  exact eq83Abs_iff_lamPlus_or_lamMinus hβ s lam _
private theorem poly_re_im (A B C D : ℝ) (s lam : ℂ) (w : ℝ) :
    ((A : ℂ) ^ 2 * (s + lam) ^ 2 - (B : ℂ) * lam ^ 2 + (C : ℂ) * (w : ℂ) ^ 2 -
      2 * Complex.I * (D : ℂ) * lam * (w : ℂ)).re = A ^ 2 * ((s.re + lam.re) ^ 2 -
      (s.im + lam.im) ^ 2) - B * (lam.re ^ 2 - lam.im ^ 2) + C * w ^ 2 + 2 * D * lam.im * w ∧
    ((A : ℂ) ^ 2 * (s + lam) ^ 2 - (B : ℂ) * lam ^ 2 + (C : ℂ) * (w : ℂ) ^ 2 -
      2 * Complex.I * (D : ℂ) * lam * (w : ℂ)).im = 2 * A ^ 2 * (s.re + lam.re) *
      (s.im + lam.im) - 2 * B * lam.re * lam.im - 2 * D * lam.re * w := by
  constructor <;> (simp only [sq, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]; ring)
private theorem discr83_re_im (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (s : ℂ) (w : ℝ) :
    (discr83 M ℱ s w).re = M ^ 2 * mStarSq ℱ * (s.re ^ 2 - s.im ^ 2) +
      2 * |ell0 ℱ| * M ^ 2 * s.im * w + (k2Param ℱ * betaSq M ℱ - ell0 ℱ ^ 2) * w ^ 2 ∧
    (discr83 M ℱ s w).im = 2 * M ^ 2 * s.re * (mStarSq ℱ * s.im - |ell0 ℱ| * w) := by
  rw [discr83_apply]; constructor <;> (simp only [sq, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]; ring)
private theorem eq83_eq86_lam_sq {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ} {s lam : ℂ} {w : ℝ}
    (hβ : betaSq M ℱ ≠ 0) (h83 : eq83Abs M ℱ s lam w = 0) (h86 : eq86Abs M R ℱ s lam w = 0) :
    lam ^ 2 = (((k2Param ℱ - kParam M R ℱ) * w ^ 2 / betaSq M ℱ : ℝ) : ℂ) := by
  have hsub := sub_eq_zero.mpr (h86.trans h83.symm)
  have hβeq : (mStarSq ℱ : ℂ) - (M : ℂ) ^ 2 = (betaSq M ℱ : ℂ) := by
    exact_mod_cast (betaSq_apply M ℱ).symm
  simp only [eq86Abs_apply, eq83Abs_apply] at hsub
  have hdiff : (betaSq M ℱ : ℂ) * lam ^ 2 = (((k2Param ℱ - kParam M R ℱ) * w ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination hsub - lam ^ 2 * hβeq
  push_cast at hdiff ⊢
  exact eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr hβ) (by rw [mul_comm]; exact hdiff)
private theorem im_eq_zero_of_sq_real_of_re_pos {z : ℂ} {x : ℝ}
    (hsq : z ^ 2 = (x : ℂ)) (hre : 0 < z.re) : z.im = 0 := by
  have him0 : (z ^ 2).im = 0 := by rw [hsq, Complex.ofReal_im]
  rw [sq, Complex.mul_im] at him0
  exact (mul_eq_zero.mp (by linarith : (2 * z.re) * z.im = 0)).resolve_left (by positivity)
/-- For `0 < s.re` and `M₁ < M < M_*`, `discr83` avoids the nonpositive real axis `(-∞, 0]`. -/
theorem discr83_im_eq_zero_imp_re_pos {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) {s : ℂ} (hs : 0 < s.re)
    (w : ℝ) (him : (discr83 M ℱ s w).im = 0) : 0 < (discr83 M ℱ s w).re := by
  have hm := m_pos hMach.1; have hβ := betaSq_pos hm.le hMach.2
  have hms := mStarSq_pos ℱ; have hσ := sigmaParam_pos ℱ
  obtain ⟨hre, him'⟩ := discr83_re_im M ℱ s w
  have hξ : s.im = |ell0 ℱ| * w / mStarSq ℱ := eq_div_of_mul_eq hms.ne'
    (by linarith [(mul_eq_zero.mp (him' ▸ him)).resolve_left (by positivity)])
  have h1 := sigmaParam_sq ℱ; have h2 := sq_abs (ell0 ℱ)
  have h3 : mStarSq ℱ = M ^ 2 + betaSq M ℱ := by rw [betaSq_apply]; ring
  rw [hre, hξ, show M ^ 2 * mStarSq ℱ * (s.re ^ 2 - (|ell0 ℱ| * w / mStarSq ℱ) ^ 2) +
      2 * |ell0 ℱ| * M ^ 2 * (|ell0 ℱ| * w / mStarSq ℱ) * w +
      (k2Param ℱ * betaSq M ℱ - ell0 ℱ ^ 2) * w ^ 2 = M ^ 2 * mStarSq ℱ * s.re ^ 2 +
      betaSq M ℱ * sigmaParam ℱ ^ 2 * w ^ 2 / mStarSq ℱ by
      field_simp [hms.ne']; ring_nf; rw [h1, h2, h3]; ring]
  exact add_pos_of_pos_of_nonneg (by positivity) (div_nonneg (by positivity) hms.le)
private theorem eq83Abs_re_ne_zero_of_re_pos {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) {s lam : ℂ} (hs : 0 < s.re)
    (w : ℝ) (heq : eq83Abs M ℱ s lam w = 0) : lam.re ≠ 0 := by
  intro hre0; have hm := m_pos hMach.1; have hms := mStarSq_pos ℱ; have hσ := sigmaParam_pos ℱ
  obtain ⟨hre_0, him0⟩ := poly_re_im M (mStarSq ℱ) (k2Param ℱ) |ell0 ℱ| s lam w
  rw [← eq83Abs_apply, heq, Complex.zero_re] at hre_0
  rw [← eq83Abs_apply, heq, Complex.zero_im] at him0; rw [hre0] at hre_0 him0
  have hsum : s.im + lam.im = 0 := (mul_eq_zero.mp (by linarith :
    2 * M ^ 2 * s.re * (s.im + lam.im) = 0)).resolve_left (by positivity)
  rw [hsum, zero_pow two_ne_zero, sub_zero] at hre_0
  have h1 := sigmaParam_sq ℱ; have h2 := sq_abs (ell0 ℱ)
  have hid : mStarSq ℱ * (M ^ 2 * s.re ^ 2 + mStarSq ℱ * lam.im ^ 2 +
      k2Param ℱ * w ^ 2 + 2 * |ell0 ℱ| * lam.im * w) = mStarSq ℱ * M ^ 2 * s.re ^ 2 +
      (mStarSq ℱ * lam.im + |ell0 ℱ| * w) ^ 2 + sigmaParam ℱ ^ 2 * w ^ 2 := by nlinarith
  nlinarith [show 0 < mStarSq ℱ * M ^ 2 * s.re ^ 2 by positivity,
    show 0 ≤ sigmaParam ℱ ^ 2 * w ^ 2 by positivity,
    sq_nonneg (mStarSq ℱ * lam.im + |ell0 ℱ| * w)]
private theorem lamBranchAbs_re_sign {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) {s : ℂ} (hs : 0 < s.re)
    (w sg : ℝ) (hsg : sg = 1 ∨ sg = -1) :
    0 < sg * (((M : ℂ) ^ 2 * s - Complex.I * ((|ell0 ℱ| : ℝ) : ℂ) * (w : ℂ) +
      (sg : ℂ) * rhpSqrt (discr83 M ℱ s w)) / (betaSq M ℱ : ℂ)).re := by
  have hm := m_pos hMach.1; have hβ := betaSq_pos hm.le hMach.2; have hms := mStarSq_pos ℱ
  let γ : ℝ → ℂ := fun t ↦ (s.re : ℂ) + Complex.I * ((t * s.im : ℝ) : ℂ)
  let d : ℝ → ℂ := fun t ↦ discr83 M ℱ (γ t) (t * w)
  let b : ℝ → ℂ := fun t ↦ ((M : ℂ) ^ 2 * γ t - Complex.I * ((|ell0 ℱ| : ℝ) : ℂ) *
    ((t * w : ℝ) : ℂ) + (sg : ℂ) * rhpSqrt (d t)) / (betaSq M ℱ : ℂ)
  have hγre : ∀ t : ℝ, 0 < (γ t).re := fun t ↦ by simp [γ, hs]
  have hd_cont : Continuous d := by simp only [d, discr83_apply, γ]; fun_prop
  have hrhp : Continuous (fun t ↦ rhpSqrt (d t)) := continuous_iff_continuousAt.mpr fun t ↦
    ContinuousAt.comp (f := d)
      (continuousAt_rhpSqrt (discr83_im_eq_zero_imp_re_pos hMach (hγre t) (t * w)))
      (hd_cont.continuousAt (x := t))
  have hf_cont : Continuous (fun t ↦ sg * (b t).re) := by
    have h1 : Continuous fun t : ℝ ↦ (M : ℂ) ^ 2 * γ t -
        Complex.I * ((|ell0 ℱ| : ℝ) : ℂ) * ((t * w : ℝ) : ℂ) := by dsimp [γ]; fun_prop
    exact continuous_const.mul
      (Complex.continuous_re.comp ((h1.add (continuous_const.mul hrhp)).div_const _))
  have hrhp0 : rhpSqrt (d 0) = ((M * Real.sqrt (mStarSq ℱ) * s.re : ℝ) : ℂ) := by
    have hsq : d 0 = (((M * Real.sqrt (mStarSq ℱ) * s.re) ^ 2 : ℝ) : ℂ) := by
      simp only [d, discr83_apply, γ, Complex.ofReal_zero, zero_mul, mul_zero, add_zero,
        zero_pow two_ne_zero, sub_zero]
      exact_mod_cast (by rw [mul_pow, mul_pow, Real.sq_sqrt hms.le] :
        M ^ 2 * mStarSq ℱ * s.re ^ 2 = (M * Real.sqrt (mStarSq ℱ) * s.re) ^ 2)
    rw [hsq, rhpSqrt_of_nonneg (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hf0 : 0 < sg * (b 0).re := by
    have hval : sg * (b 0).re =
        (sg * M ^ 2 * s.re + sg ^ 2 * (M * Real.sqrt (mStarSq ℱ) * s.re)) / betaSq M ℱ := by
      simp only [b, γ, zero_mul, Complex.ofReal_zero, mul_zero, add_zero, hrhp0]; norm_cast
      ring
    rw [hval]; have hlt := mul_lt_mul_of_pos_left hMach.2 (mul_pos hm hs)
    rcases hsg with rfl | rfl <;> exact div_pos (by nlinarith) hβ
  have hf_ne : ∀ t ∈ Icc (0 : ℝ) 1, sg * (b t).re ≠ 0 := fun t _ ↦ by
    have hb : b t = lamPlusAbs M ℱ (γ t) (t * w) ∨ b t = lamMinusAbs M ℱ (γ t) (t * w) := by
      rcases hsg with rfl | rfl <;> [left; right] <;>
        simp [b, d, lamPlusAbs_apply, lamMinusAbs_apply, sub_eq_add_neg]
    exact mul_ne_zero (by rcases hsg with rfl | rfl <;> norm_num)
      (eq83Abs_re_ne_zero_of_re_pos hMach (hγre t) (t * w)
        ((eq83Abs_iff_lamPlus_or_lamMinus hβ.ne' (γ t) (b t) (t * w)).mpr hb))
  have hf1 : 0 < sg * (b 1).re := by
    by_contra hle
    rcases intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf_cont.continuousOn
        ⟨not_lt.mp hle, hf0.le⟩ with ⟨t, ht, hft⟩
    exact hf_ne t ht hft
  have hγ1 : γ 1 = s := by simp only [γ, one_mul]; simpa [mul_comm] using Complex.re_add_im s
  simpa [b, d, hγ1] using hf1
/-- The dispersion root `λ⁺` lies strictly in the open right half-plane whenever `0 < s.re`. -/
theorem lamPlusAbs_re_pos_of_re_pos {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) {s : ℂ} (hs : 0 < s.re)
    (w : ℝ) : 0 < (lamPlusAbs M ℱ s w).re := by
  simpa [lamPlusAbs_apply] using lamBranchAbs_re_sign hMach hs w 1 (Or.inl rfl)
/-- The dispersion root `λ⁻` lies strictly in the open left half-plane whenever `0 < s.re`. -/
theorem lamMinusAbs_re_neg_of_re_pos {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) {s : ℂ} (hs : 0 < s.re)
    (w : ℝ) : (lamMinusAbs M ℱ s w).re < 0 := by
  have h := lamBranchAbs_re_sign hMach hs w (-1) (Or.inr rfl)
  simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul, ← sub_eq_add_neg,
    ← lamMinusAbs_apply] at h; linarith
/-- Signed-`ℓ₀` dispersion root `lamPlus` lies strictly in the open right half-plane. -/
theorem lamPlus_re_pos_of_re_pos {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) {s : ℂ} (hs : 0 < s.re)
    (w : ℝ) : 0 < (lamPlus M ℱ s w).re := lamPlusAbs_re_pos_of_re_pos hMach hs _
/-- Signed-`ℓ₀` dispersion root `lamMinus` lies strictly in the open left half-plane. -/
theorem lamMinus_re_neg_of_re_pos {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) {s : ℂ} (hs : 0 < s.re)
    (w : ℝ) : (lamMinus M ℱ s w).re < 0 := lamMinusAbs_re_neg_of_re_pos hMach hs _
/-- Nonexistence of violently unstable roots (`0 < s.re`) for the normalized `(47)–(48)` system,
showing every rectilinear 1-shock satisfies the Lopatinski condition for all `K`. -/
theorem no_violent_instability_abs {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ} (hR : 0 < R)
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) {s : ℂ} (hs : 0 < s.re)
    (w : ℝ) : eq86Abs M R ℱ s (lamPlusAbs M ℱ s w) w ≠ 0 := by
  intro heq86; have hm := m_pos hMach.1; have hβ := betaSq_pos hm.le hMach.2
  set lam := lamPlusAbs M ℱ s w; have hlam_re := lamPlusAbs_re_pos_of_re_pos hMach hs w
  have hlamsq := eq83_eq86_lam_sq hβ.ne' ((eq83Abs_iff_lamPlus_or_lamMinus hβ.ne' s lam w).mpr
    (Or.inl rfl)) heq86
  have him_lam := im_eq_zero_of_sq_real_of_re_pos hlamsq hlam_re
  by_cases hw : w = 0
  · subst hw; simp only [zero_pow two_ne_zero, mul_zero, zero_div, Complex.ofReal_zero] at hlamsq
    linarith [show lam.re = 0 by rw [eq_zero_of_pow_eq_zero hlamsq]; rfl]
  · by_cases hK : k2Param ℱ ≤ kParam M R ℱ
    · have hle0 : (k2Param ℱ - kParam M R ℱ) * w ^ 2 / betaSq M ℱ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg w)) hβ.le
      have hre := congrArg Complex.re hlamsq
      rw [sq, Complex.mul_re, Complex.ofReal_re, him_lam] at hre
      nlinarith [sq_pos_of_pos hlam_re]
    · set r := lam.re
      obtain ⟨hre_real, him_real⟩ := poly_re_im M (M ^ 2) (kParam M R ℱ) |ell0 ℱ| s lam w
      simp only [Complex.ofReal_pow] at hre_real him_real
      rw [← eq86Abs_apply, heq86, Complex.zero_re] at hre_real
      rw [← eq86Abs_apply, heq86, Complex.zero_im] at him_real; rw [him_lam] at hre_real him_real
      have hξ : M ^ 2 * (s.re + r) * s.im = |ell0 ℱ| * r * w := by linarith
      have hξsq : M ^ 2 * (s.re + r) ^ 2 * (M ^ 2 * s.im ^ 2) = (|ell0 ℱ| * r * w) ^ 2 := by
        linear_combination (M ^ 2 * (s.re + r) * s.im + |ell0 ℱ| * r * w) * hξ
      have ht1 : 0 < M ^ 2 * (s.re + r) ^ 2 * (M ^ 2 * ((s.re + r) ^ 2 - r ^ 2)) :=
        mul_pos (by positivity) (mul_pos (sq_pos_of_pos hm) (by nlinarith))
      have ht3 : 0 < (M ^ 2 * kParam M R ℱ * (s.re + r) ^ 2 - ell0 ℱ ^ 2 * r ^ 2) * w ^ 2 := by
        have h1 : ell0 ℱ ^ 2 * r ^ 2 ≤ ell0 ℱ ^ 2 * (s.re + r) ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
        have h2 := mul_lt_mul_of_pos_right (mSq_mul_kParam_sub_ell0_sq_pos hR hMach.1)
          (by positivity : 0 < (s.re + r) ^ 2)
        exact mul_pos (by linarith) (sq_pos_of_ne_zero hw)
      have hzero : M ^ 2 * (s.re + r) ^ 2 * (M ^ 2 * ((s.re + r) ^ 2 - r ^ 2)) +
          (M ^ 2 * kParam M R ℱ * (s.re + r) ^ 2 - ell0 ℱ ^ 2 * r ^ 2) * w ^ 2 = 0 := by
        linear_combination -M ^ 2 * (s.re + r) ^ 2 * hre_real + hξsq +
          r ^ 2 * w ^ 2 * sq_abs (ell0 ℱ)
      linarith
/-- Nonexistence of violently unstable roots (`0 < s.re`) for the signed `(45)–(46)` system. -/
theorem no_violent_instability {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ} (hR : 0 < R)
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) {s : ℂ} (hs : 0 < s.re)
    (w : ℝ) : eq86Poly M R ℱ s (lamPlus M ℱ s w) w ≠ 0 := by
  rw [eq86Poly_eq_eq86Abs, lamPlus_apply]; exact no_violent_instability_abs hR hMach hs _

/-! ### 3. Boundary Limit `η → 0⁺`, Dispersion Branches `δ±`, and Exact Root Equivalence -/

/-- Upper transition frequency `ξ_*⁺ = (M |ℓ₀| + β σ) / (M M_*²)`. -/
noncomputable def xiStarPlus (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (M * |ell0 ℱ| + betaParam M ℱ * sigmaParam ℱ) / (M * mStarSq ℱ)
theorem xiStarPlus_def : xiStarPlus = fun (M : ℝ) ℱ ↦
    (M * |ell0 ℱ| + betaParam M ℱ * sigmaParam ℱ) / (M * mStarSq ℱ) := by rfl
@[simp] theorem xiStarPlus_apply (M ℱ) : xiStarPlus M ℱ =
    (M * |ell0 ℱ| + betaParam M ℱ * sigmaParam ℱ) / (M * mStarSq ℱ) := by rfl
/-- Lower transition frequency `ξ_*⁻ = (M |ℓ₀| - β σ) / (M M_*²)`. -/
noncomputable def xiStarMinus (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (M * |ell0 ℱ| - betaParam M ℱ * sigmaParam ℱ) / (M * mStarSq ℱ)
theorem xiStarMinus_def : xiStarMinus = fun (M : ℝ) ℱ ↦
    (M * |ell0 ℱ| - betaParam M ℱ * sigmaParam ℱ) / (M * mStarSq ℱ) := by rfl
@[simp] theorem xiStarMinus_apply (M ℱ) : xiStarMinus M ℱ =
    (M * |ell0 ℱ| - betaParam M ℱ * sigmaParam ℱ) / (M * mStarSq ℱ) := by rfl
/-- Boundary quadratic discriminant `D(ξ) = M² M_*² ξ² - 2 |ℓ₀| M² ξ + ℓ₀² - K₂ β²`. -/
def quadD (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (ξ : ℝ) : ℝ :=
  M ^ 2 * mStarSq ℱ * ξ ^ 2 - 2 * |ell0 ℱ| * M ^ 2 * ξ + ell0 ℱ ^ 2 - k2Param ℱ * betaSq M ℱ
theorem quadD_def : quadD = fun (M : ℝ) ℱ (ξ : ℝ) ↦ M ^ 2 * mStarSq ℱ * ξ ^ 2 -
    2 * |ell0 ℱ| * M ^ 2 * ξ + ell0 ℱ ^ 2 - k2Param ℱ * betaSq M ℱ := by rfl
@[simp] theorem quadD_apply (M ℱ ξ) : quadD M ℱ ξ = M ^ 2 * mStarSq ℱ * ξ ^ 2 -
    2 * |ell0 ℱ| * M ^ 2 * ξ + ell0 ℱ ^ 2 - k2Param ℱ * betaSq M ℱ := by rfl
/-- Homogeneous boundary quadratic discriminant `D(ξ, w)`. -/
def quadDW (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (ξ w : ℝ) : ℝ := M ^ 2 * mStarSq ℱ * ξ ^ 2 -
  2 * |ell0 ℱ| * M ^ 2 * ξ * w + (ell0 ℱ ^ 2 - k2Param ℱ * betaSq M ℱ) * w ^ 2
theorem quadDW_def : quadDW = fun (M : ℝ) ℱ (ξ w : ℝ) ↦ M ^ 2 * mStarSq ℱ * ξ ^ 2 -
    2 * |ell0 ℱ| * M ^ 2 * ξ * w + (ell0 ℱ ^ 2 - k2Param ℱ * betaSq M ℱ) * w ^ 2 := by rfl
@[simp] theorem quadDW_apply (M ℱ ξ w) : quadDW M ℱ ξ w = M ^ 2 * mStarSq ℱ * ξ ^ 2 -
    2 * |ell0 ℱ| * M ^ 2 * ξ * w + (ell0 ℱ ^ 2 - k2Param ℱ * betaSq M ℱ) * w ^ 2 := by rfl
/-- Boundary dispersion branch `δ⁺(ξ) = (M² ξ - |ℓ₀| + √D(ξ)) / β²`. -/
noncomputable def deltaPlus (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (ξ : ℝ) : ℝ :=
  (M ^ 2 * ξ - |ell0 ℱ| + Real.sqrt (quadD M ℱ ξ)) / betaSq M ℱ
theorem deltaPlus_def : deltaPlus = fun (M : ℝ) ℱ (ξ : ℝ) ↦
    (M ^ 2 * ξ - |ell0 ℱ| + Real.sqrt (quadD M ℱ ξ)) / betaSq M ℱ := by rfl
@[simp] theorem deltaPlus_apply (M ℱ ξ) : deltaPlus M ℱ ξ =
    (M ^ 2 * ξ - |ell0 ℱ| + Real.sqrt (quadD M ℱ ξ)) / betaSq M ℱ := by rfl
/-- Boundary dispersion branch `δ⁻(ξ) = (M² ξ - |ℓ₀| - √D(ξ)) / β²`. -/
noncomputable def deltaMinus (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (ξ : ℝ) : ℝ :=
  (M ^ 2 * ξ - |ell0 ℱ| - Real.sqrt (quadD M ℱ ξ)) / betaSq M ℱ
theorem deltaMinus_def : deltaMinus = fun (M : ℝ) ℱ (ξ : ℝ) ↦
    (M ^ 2 * ξ - |ell0 ℱ| - Real.sqrt (quadD M ℱ ξ)) / betaSq M ℱ := by rfl
@[simp] theorem deltaMinus_apply (M ℱ ξ) : deltaMinus M ℱ ξ =
    (M ^ 2 * ξ - |ell0 ℱ| - Real.sqrt (quadD M ℱ ξ)) / betaSq M ℱ := by rfl
/-- Directional `η → 0⁺` limit of `rhpSqrt (discr83 M ℱ (η + i ξ) w)`. -/
noncomputable def rhpSqrtZero (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (ξ w : ℝ) : ℂ :=
  if quadDW M ℱ ξ w < 0 then (Real.sqrt (-quadDW M ℱ ξ w) : ℂ)
  else if 0 ≤ mStarSq ℱ * ξ - |ell0 ℱ| * w then Complex.I * Real.sqrt (quadDW M ℱ ξ w)
  else -Complex.I * Real.sqrt (quadDW M ℱ ξ w)
theorem rhpSqrtZero_def : rhpSqrtZero = fun (M : ℝ) ℱ (ξ w : ℝ) ↦
    if quadDW M ℱ ξ w < 0 then (Real.sqrt (-quadDW M ℱ ξ w) : ℂ)
    else if 0 ≤ mStarSq ℱ * ξ - |ell0 ℱ| * w then Complex.I * Real.sqrt (quadDW M ℱ ξ w)
    else -Complex.I * Real.sqrt (quadDW M ℱ ξ w) := by rfl
@[simp] theorem rhpSqrtZero_apply (M ℱ ξ w) : rhpSqrtZero M ℱ ξ w =
    if quadDW M ℱ ξ w < 0 then (Real.sqrt (-quadDW M ℱ ξ w) : ℂ)
    else if 0 ≤ mStarSq ℱ * ξ - |ell0 ℱ| * w then Complex.I * Real.sqrt (quadDW M ℱ ξ w)
    else -Complex.I * Real.sqrt (quadDW M ℱ ξ w) := by rfl
/-- Boundary limit `λ⁺(0, ξ, w) = lim_{η → 0⁺} λ⁺(η + i ξ, w)`. -/
noncomputable def lamPlusZero (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (ξ w : ℝ) : ℂ :=
  (Complex.I * ((M ^ 2 * ξ - |ell0 ℱ| * w : ℝ) : ℂ) + rhpSqrtZero M ℱ ξ w) / (betaSq M ℱ : ℂ)
theorem lamPlusZero_def : lamPlusZero = fun (M : ℝ) ℱ (ξ w : ℝ) ↦ (Complex.I *
    ((M ^ 2 * ξ - |ell0 ℱ| * w : ℝ) : ℂ) + rhpSqrtZero M ℱ ξ w) / (betaSq M ℱ : ℂ) := by rfl
@[simp] theorem lamPlusZero_apply (M ℱ ξ w) : lamPlusZero M ℱ ξ w = (Complex.I *
    ((M ^ 2 * ξ - |ell0 ℱ| * w : ℝ) : ℂ) + rhpSqrtZero M ℱ ξ w) / (betaSq M ℱ : ℂ) := by rfl

private theorem quadDW_one (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (ξ : ℝ) :
    quadDW M ℱ ξ 1 = quadD M ℱ ξ := by rw [quadDW_apply, quadD_apply]; ring

/-- Ordering `ξ_*⁻ < ξ_*⁺` under `M₁ < M < M_*`. -/
theorem xiStarMinus_lt_xiStarPlus {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) :
    xiStarMinus M ℱ < xiStarPlus M ℱ := by
  have hm := m_pos hMach.1; have := mul_pos (betaParam_pos hm.le hMach.2) (sigmaParam_pos ℱ)
  rw [xiStarMinus_apply, xiStarPlus_apply]
  exact div_lt_div_of_pos_right (by linarith) (mul_pos hm (mStarSq_pos ℱ))
/-- Factorization `quadD M ℱ ξ = M² M_*² (ξ - ξ_*⁺) (ξ - ξ_*⁻)` under `M₁ < M < M_*`. -/
theorem quadD_eq_factor {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) (ξ : ℝ) :
    quadD M ℱ ξ = M ^ 2 * mStarSq ℱ * (ξ - xiStarPlus M ℱ) * (ξ - xiStarMinus M ℱ) := by
  have hm := m_pos hMach.1; have hm0 := hm.ne'; have hms := (mStarSq_pos ℱ).ne'
  have h1 := betaParam_sq (betaSq_pos hm.le hMach.2).le; have h2 := sigmaParam_sq ℱ
  have h3 : mStarSq ℱ = M ^ 2 + betaSq M ℱ := by rw [betaSq_apply]; ring
  have h4 := sq_abs (ell0 ℱ)
  have hsum : mStarSq ℱ * (xiStarPlus M ℱ + xiStarMinus M ℱ) = 2 * |ell0 ℱ| := by
    rw [xiStarPlus_apply, xiStarMinus_apply]; field_simp; ring
  have hprod : M ^ 2 * mStarSq ℱ * (xiStarPlus M ℱ * xiStarMinus M ℱ) =
      ell0 ℱ ^ 2 - k2Param ℱ * betaSq M ℱ := by
    rw [xiStarPlus_apply, xiStarMinus_apply]; field_simp; nlinarith
  rw [quadD_apply]; linear_combination M ^ 2 * ξ * hsum - hprod
/-- Sign characterization `quadD M ℱ ξ < 0 ↔ ξ_*⁻ < ξ ∧ ξ < ξ_*⁺`. -/
theorem quadD_neg_iff {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) (ξ : ℝ) :
    quadD M ℱ ξ < 0 ↔ xiStarMinus M ℱ < ξ ∧ ξ < xiStarPlus M ℱ := by
  have hpos : 0 < M ^ 2 * mStarSq ℱ := mul_pos (sq_pos_of_pos (m_pos hMach.1)) (mStarSq_pos ℱ)
  have hord := xiStarMinus_lt_xiStarPlus hMach; rw [quadD_eq_factor hMach, mul_assoc]
  exact ⟨fun h ↦ by
    have hlt : (ξ - xiStarPlus M ℱ) * (ξ - xiStarMinus M ℱ) < 0 :=
      by_contra fun h1 ↦ by nlinarith
    exact ⟨by_contra fun h1 ↦ by nlinarith, by_contra fun h1 ↦ by nlinarith⟩, fun ⟨_, _⟩ ↦
    mul_neg_of_pos_of_neg hpos (mul_neg_of_neg_of_pos (by linarith) (by linarith))⟩
/-- Sign characterization `0 ≤ quadD M ℱ ξ ↔ ξ ≤ ξ_*⁻ ∨ ξ_*⁺ ≤ ξ`. -/
theorem quadD_nonneg_iff {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) (ξ : ℝ) :
    0 ≤ quadD M ℱ ξ ↔ ξ ≤ xiStarMinus M ℱ ∨ xiStarPlus M ℱ ≤ ξ := by
  rw [← not_lt, quadD_neg_iff hMach, not_and_or, not_lt, not_lt]
private theorem mStarSq_mul_quadDW_eq (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ) (ξ w : ℝ) :
    mStarSq ℱ * quadDW M ℱ ξ w =
      M ^ 2 * (mStarSq ℱ * ξ - |ell0 ℱ| * w) ^ 2 - betaSq M ℱ * sigmaParam ℱ ^ 2 * w ^ 2 := by
  have h1 := sigmaParam_sq ℱ; have h2 := sq_abs (ell0 ℱ)
  have h3 : mStarSq ℱ = M ^ 2 + betaSq M ℱ := by rw [betaSq_apply]; ring
  rw [quadDW_apply]
  linear_combination w ^ 2 * ell0 ℱ ^ 2 * h3 + betaSq M ℱ * w ^ 2 * h1 - M ^ 2 * w ^ 2 * h2
/-- Boundary convergence `λ⁺(η + i ξ, w) → λ⁺(0, ξ, w)` as `η → 0⁺`. -/
theorem tendsto_lamPlusAbs_nhdsWithin_zero {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) (ξ w : ℝ) :
    Tendsto (fun η : ℝ ↦ lamPlusAbs M ℱ ((η : ℂ) + Complex.I * ξ) w)
      (𝓝[>] 0) (𝓝 (lamPlusZero M ℱ ξ w)) := by
  have hm := m_pos hMach.1
  let z : ℝ → ℂ := fun η ↦ discr83 M ℱ ((η : ℂ) + Complex.I * ξ) w
  have hz0 : z 0 = ((-quadDW M ℱ ξ w : ℝ) : ℂ) := by
    obtain ⟨hre, him⟩ := discr83_re_im M ℱ (Complex.I * ξ) w
    refine Complex.ext ?_ ?_ <;> simp only [z, zero_add, Complex.ofReal_zero, hre, him,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, quadDW_apply] <;> ring
  have hz_cont : Continuous z := by simp only [z, discr83_apply]; fun_prop
  have hz_tend : Tendsto z (𝓝[>] 0) (𝓝 ((-quadDW M ℱ ξ w : ℝ) : ℂ)) :=
    hz0 ▸ tendsto_nhdsWithin_of_tendsto_nhds hz_cont.continuousAt
  have hrhp_tend : Tendsto (fun η : ℝ ↦ rhpSqrt (z η)) (𝓝[>] 0) (𝓝 (rhpSqrtZero M ℱ ξ w)) := by
    by_cases hneg : quadDW M ℱ ξ w < 0
    · rw [show rhpSqrtZero M ℱ ξ w = rhpSqrt ((-quadDW M ℱ ξ w : ℝ) : ℂ) by
        simp only [rhpSqrtZero_apply, hneg, ↓reduceIte,
          rhpSqrt_of_nonneg (by linarith : 0 ≤ -quadDW M ℱ ξ w)]]
      exact (continuousAt_rhpSqrt (fun _ ↦ by
        simpa only [Complex.ofReal_im, Complex.ofReal_re, Left.neg_pos_iff] using
          hneg)).tendsto.comp hz_tend
    · have hnn := not_lt.mp hneg
      have hz_im : ∀ η : ℝ, (z η).im = 2 * M ^ 2 * η * (mStarSq ℱ * ξ - |ell0 ℱ| * w) :=
        fun η ↦ by simp only [z, (discr83_re_im M ℱ _ w).2, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
          Complex.I_im]; ring
      let br : ℝ → ℂ → ℂ := fun s v ↦ ((Real.sqrt ((‖v‖ + v.re) / 2) : ℝ) : ℂ) +
        Complex.I * ((s * Real.sqrt ((‖v‖ - v.re) / 2) : ℝ) : ℂ)
      have hbr : ∀ s : ℝ, Continuous (br s) := fun s ↦ by fun_prop
      have hval : ∀ s : ℝ, br s ((-quadDW M ℱ ξ w : ℝ) : ℂ) =
          (s : ℂ) * Complex.I * Real.sqrt (quadDW M ℱ ξ w) := fun s ↦ by
        have hnorm : ‖((-quadDW M ℱ ξ w : ℝ) : ℂ)‖ = quadDW M ℱ ξ w := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hnn]
        simp only [br, hnorm, Complex.ofReal_re, add_neg_cancel, zero_div, Real.sqrt_zero,
          Complex.ofReal_zero, zero_add, sub_neg_eq_add,
          show (quadDW M ℱ ξ w + quadDW M ℱ ξ w) / 2 = quadDW M ℱ ξ w by ring]
        push_cast; ring
      by_cases hlin : 0 ≤ mStarSq ℱ * ξ - |ell0 ℱ| * w
      · rw [show rhpSqrtZero M ℱ ξ w = br 1 ((-quadDW M ℱ ξ w : ℝ) : ℂ) by
          rw [hval]; simp only [rhpSqrtZero_apply, hneg, hlin, ↓reduceIte]; push_cast; ring]
        refine ((hbr 1).tendsto _ |>.comp hz_tend).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
        have him : 0 ≤ (z η).im := by rw [hz_im]; exact mul_nonneg (by positivity) hlin
        exact Complex.ext (by simp [br]) (by simp [br, rhpSqrt_im, him])
      · rw [show rhpSqrtZero M ℱ ξ w = br (-1) ((-quadDW M ℱ ξ w : ℝ) : ℂ) by
          rw [hval]; simp only [rhpSqrtZero_apply, hneg, hlin, ↓reduceIte]; push_cast; ring]
        refine ((hbr (-1)).tendsto _ |>.comp hz_tend).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
        have him : (z η).im < 0 := by
          rw [hz_im]; exact mul_neg_of_pos_of_neg (by positivity) (lt_of_not_ge hlin)
        exact Complex.ext (by simp [br]) (by simp [br, rhpSqrt_im, him.not_ge])
  have hlin : Tendsto (fun η : ℝ ↦ (M : ℂ) ^ 2 * ((η : ℂ) + Complex.I * ξ) -
      Complex.I * ((|ell0 ℱ| : ℝ) : ℂ) * (w : ℂ)) (𝓝[>] 0)
      (𝓝 (Complex.I * ((M ^ 2 * ξ - |ell0 ℱ| * w : ℝ) : ℂ))) := by
    rw [show Complex.I * ((M ^ 2 * ξ - |ell0 ℱ| * w : ℝ) : ℂ) = (M : ℂ) ^ 2 * (((0 : ℝ) : ℂ) +
      Complex.I * ξ) - Complex.I * ((|ell0 ℱ| : ℝ) : ℂ) * (w : ℂ) by push_cast; ring]
    exact tendsto_nhdsWithin_of_tendsto_nhds (by fun_prop : Continuous fun η : ℝ ↦
      (M : ℂ) ^ 2 * ((η : ℂ) + Complex.I * ξ) - Complex.I * ((|ell0 ℱ| : ℝ) : ℂ) * w).continuousAt
  simpa only [lamPlusAbs_apply, lamPlusZero_apply] using (hlin.add hrhp_tend).div_const _
/-- Every boundary limit `lamPlusZero M ℱ ξ w` satisfies `(47)`. -/
theorem eq83Abs_lamPlusZero {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) (ξ w : ℝ) :
    eq83Abs M ℱ (Complex.I * ξ) (lamPlusZero M ℱ ξ w) w = 0 := by
  have hβ := betaSq_pos (m_pos hMach.1).le hMach.2
  have hlim := tendsto_lamPlusAbs_nhdsWithin_zero hMach ξ w
  have hs_lim : Tendsto (fun η : ℝ ↦ (η : ℂ) + Complex.I * ξ) (𝓝[>] 0) (𝓝 (Complex.I * ξ)) := by
    simpa only [Complex.ofReal_zero, zero_add] using tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun η : ℝ ↦ (η : ℂ) + Complex.I * ξ).continuousAt (x := 0))
  have heq_lim : Tendsto (fun η : ℝ ↦ eq83Abs M ℱ ((η : ℂ) + Complex.I * ξ)
        (lamPlusAbs M ℱ ((η : ℂ) + Complex.I * ξ) w) w)
      (𝓝[>] 0) (𝓝 (eq83Abs M ℱ (Complex.I * ξ) (lamPlusZero M ℱ ξ w) w)) := by
    simp only [eq83Abs_apply]
    exact (((tendsto_const_nhds.mul ((hs_lim.add hlim).pow 2)).sub
      (tendsto_const_nhds.mul (hlim.pow 2))).add tendsto_const_nhds).sub
      ((tendsto_const_nhds.mul hlim).mul tendsto_const_nhds)
  refine tendsto_nhds_unique heq_lim (tendsto_const_nhds.congr' ?_)
  filter_upwards with η
  exact ((eq83Abs_iff_lamPlus_or_lamMinus hβ.ne' _ _ w).mpr (Or.inl rfl)).symm
/-- Inside the elliptic frequency interval `D(ξ) < 0`, `Re λ⁺(0, ξ, 1) > 0`. -/
theorem lamPlusZero_one_re_pos_of_quadD_neg {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) {ξ : ℝ}
    (hD : quadD M ℱ ξ < 0) : 0 < (lamPlusZero M ℱ ξ 1).re := by
  have hβ := betaSq_pos (m_pos hMach.1).le hMach.2
  simp only [lamPlusZero_apply, rhpSqrtZero_apply, quadDW_one, hD, ↓reduceIte,
    Complex.div_ofReal_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_self, zero_add]
  exact div_pos (Real.sqrt_pos.mpr (by linarith)) hβ
/-- On the upper hyperbolic branch `ξ_*⁺ ≤ ξ`, `λ⁺(0, ξ, 1) = i δ⁺(ξ)`. -/
theorem lamPlusZero_one_eq_deltaPlus {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) {ξ : ℝ}
    (hξ : xiStarPlus M ℱ ≤ ξ) : lamPlusZero M ℱ ξ 1 = Complex.I * (deltaPlus M ℱ ξ : ℂ) := by
  have hm := m_pos hMach.1; have hms := (mStarSq_pos ℱ).ne'; have hm0 := hm.ne'
  have hD := (quadD_nonneg_iff hMach ξ).mpr (Or.inr hξ)
  have h1 : mStarSq ℱ * xiStarPlus M ℱ - |ell0 ℱ| = betaParam M ℱ * sigmaParam ℱ / M := by
    rw [xiStarPlus_apply]; field_simp; ring
  have hlin : 0 ≤ mStarSq ℱ * ξ - |ell0 ℱ| * 1 := by
    have := div_pos (mul_pos (betaParam_pos hm.le hMach.2) (sigmaParam_pos ℱ)) hm
    linarith [mul_le_mul_of_nonneg_left hξ (mStarSq_pos ℱ).le]
  simp only [lamPlusZero_apply, rhpSqrtZero_apply, quadDW_one, hD.not_gt, hlin, ↓reduceIte,
    deltaPlus_apply]; push_cast; ring
/-- On the lower hyperbolic branch `ξ ≤ ξ_*⁻`, `λ⁺(0, ξ, 1) = i δ⁻(ξ)`. -/
theorem lamPlusZero_one_eq_deltaMinus {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) {ξ : ℝ}
    (hξ : ξ ≤ xiStarMinus M ℱ) : lamPlusZero M ℱ ξ 1 = Complex.I * (deltaMinus M ℱ ξ : ℂ) := by
  have hm := m_pos hMach.1; have hms := (mStarSq_pos ℱ).ne'; have hm0 := hm.ne'
  have hD := (quadD_nonneg_iff hMach ξ).mpr (Or.inl hξ)
  have h1 : mStarSq ℱ * xiStarMinus M ℱ - |ell0 ℱ| = -(betaParam M ℱ * sigmaParam ℱ / M) := by
    rw [xiStarMinus_apply]; field_simp; ring
  have hlin : mStarSq ℱ * ξ - |ell0 ℱ| * 1 < 0 := by
    have := div_pos (mul_pos (betaParam_pos hm.le hMach.2) (sigmaParam_pos ℱ)) hm
    linarith [mul_le_mul_of_nonneg_left hξ (mStarSq_pos ℱ).le]
  simp only [lamPlusZero_apply, rhpSqrtZero_apply, quadDW_one, hD.not_gt, hlin.not_ge, ↓reduceIte,
    deltaMinus_apply]; push_cast; ring
/-- Exact transition value `δ⁺(ξ_*⁺) = √K₁ / β`. -/
theorem deltaPlus_xiStarPlus {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) :
    deltaPlus M ℱ (xiStarPlus M ℱ) = Real.sqrt (k1Param M ℱ) / betaParam M ℱ := by
  have hm := m_pos hMach.1; have hβsq := betaSq_pos hm.le hMach.2
  have hβ := betaParam_pos hm.le hMach.2; have hms := mStarSq_pos ℱ
  have h1 := betaParam_sq hβsq.le; have h2 : mStarSq ℱ = M ^ 2 + betaSq M ℱ := by
    rw [betaSq_apply]; ring
  rw [deltaPlus_apply, show quadD M ℱ (xiStarPlus M ℱ) = 0 by rw [quadD_eq_factor hMach]; simp,
    Real.sqrt_zero, add_zero, xiStarPlus_apply, k1Param_apply, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (sub_pos.mpr (ell0_mul_beta_lt_m_mul_sigma hMach)).le, Real.sqrt_sq hms.le]
  have hm0 := hm.ne'; have hms0 := hms.ne'; have hβ0 := hβ.ne'; have hβsq0 := hβsq.ne'
  field_simp; linear_combination M * sigmaParam ℱ * h1 - betaParam M ℱ * |ell0 ℱ| * h2
/-- Lower bound `√K₁ / β ≤ δ⁺(ξ)` for all `ξ_*⁺ ≤ ξ`. -/
theorem deltaPlus_ge_sqrt_k1_div_beta {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) {ξ : ℝ}
    (hξ : xiStarPlus M ℱ ≤ ξ) : Real.sqrt (k1Param M ℱ) / betaParam M ℱ ≤ deltaPlus M ℱ ξ := by
  rw [← deltaPlus_xiStarPlus hMach, deltaPlus_apply, deltaPlus_apply,
    show quadD M ℱ (xiStarPlus M ℱ) = 0 by rw [quadD_eq_factor hMach]; simp,
    Real.sqrt_zero, add_zero]
  refine div_le_div_of_nonneg_right ?_ (betaSq_pos (m_pos hMach.1).le hMach.2).le
  linarith [mul_le_mul_of_nonneg_left hξ (sq_nonneg M), Real.sqrt_nonneg (quadD M ℱ ξ)]
/-- Exact transition value `δ⁻(ξ_*⁻) = -√K₃ / β`. -/
theorem deltaMinus_xiStarMinus {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) :
    deltaMinus M ℱ (xiStarMinus M ℱ) = -(Real.sqrt (k3Param M ℱ) / betaParam M ℱ) := by
  have hm := m_pos hMach.1; have hβsq := betaSq_pos hm.le hMach.2
  have hβ := betaParam_pos hm.le hMach.2; have hms := mStarSq_pos ℱ
  have h1 := betaParam_sq hβsq.le; have h2 : mStarSq ℱ = M ^ 2 + betaSq M ℱ := by
    rw [betaSq_apply]; ring
  rw [deltaMinus_apply, show quadD M ℱ (xiStarMinus M ℱ) = 0 by rw [quadD_eq_factor hMach]; simp,
    Real.sqrt_zero, sub_zero, xiStarMinus_apply, k3Param_apply, Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (by have := (sigmaParam_pos ℱ).le; positivity), Real.sqrt_sq hms.le]
  have hm0 := hm.ne'; have hms0 := hms.ne'; have hβ0 := hβ.ne'; have hβsq0 := hβsq.ne'
  field_simp; linear_combination -(M * sigmaParam ℱ) * h1 - betaParam M ℱ * |ell0 ℱ| * h2
/-- Upper bound `δ⁻(ξ) ≤ -√K₃ / β` for all `ξ ≤ ξ_*⁻`. -/
theorem deltaMinus_le_neg_sqrt_k3_div_beta {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) {ξ : ℝ}
    (hξ : ξ ≤ xiStarMinus M ℱ) :
    deltaMinus M ℱ ξ ≤ -(Real.sqrt (k3Param M ℱ) / betaParam M ℱ) := by
  rw [← deltaMinus_xiStarMinus hMach, deltaMinus_apply, deltaMinus_apply,
    show quadD M ℱ (xiStarMinus M ℱ) = 0 by rw [quadD_eq_factor hMach]; simp,
    Real.sqrt_zero, sub_zero]
  refine div_le_div_of_nonneg_right ?_ (betaSq_pos (m_pos hMach.1).le hMach.2).le
  linarith [mul_le_mul_of_nonneg_left hξ (sq_nonneg M), Real.sqrt_nonneg (quadD M ℱ ξ)]
/-- Positive homogeneity `λ⁺(0, c ξ, c w) = c λ⁺(0, ξ, w)` for `0 < c`. -/
theorem lamPlusZero_scale {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ} {c : ℝ} (hc : 0 < c)
    (ξ w : ℝ) : lamPlusZero M ℱ (c * ξ) (c * w) = (c : ℂ) * lamPlusZero M ℱ ξ w := by
  have hq : quadDW M ℱ (c * ξ) (c * w) = c ^ 2 * quadDW M ℱ ξ w := by
    rw [quadDW_apply, quadDW_apply]; ring
  have hqneg : quadDW M ℱ (c * ξ) (c * w) < 0 ↔ quadDW M ℱ ξ w < 0 := by
    rw [hq]; exact ⟨fun h ↦ by nlinarith [sq_pos_of_pos hc],
      fun h ↦ mul_neg_of_pos_of_neg (sq_pos_of_pos hc) h⟩
  have hlin0 : 0 ≤ mStarSq ℱ * (c * ξ) - |ell0 ℱ| * (c * w) ↔
      0 ≤ mStarSq ℱ * ξ - |ell0 ℱ| * w := by
    rw [show mStarSq ℱ * (c * ξ) - |ell0 ℱ| * (c * w) =
      c * (mStarSq ℱ * ξ - |ell0 ℱ| * w) by ring]
    exact ⟨fun h ↦ nonneg_of_mul_nonneg_right h hc, fun h ↦ mul_nonneg hc.le h⟩
  have hrhp : rhpSqrtZero M ℱ (c * ξ) (c * w) = (c : ℂ) * rhpSqrtZero M ℱ ξ w := by
    simp only [rhpSqrtZero_apply, hqneg, hlin0]; rw [hq]
    simp only [show -(c ^ 2 * quadDW M ℱ ξ w) = c ^ 2 * (-quadDW M ℱ ξ w) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    split_ifs <;> push_cast <;> ring
  rw [lamPlusZero_apply, lamPlusZero_apply, hrhp]; push_cast; ring
/-- Conjugation symmetry `λ⁺(0, -ξ, -w) = star (λ⁺(0, ξ, w))`. -/
theorem lamPlusZero_neg {M : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) (ξ w : ℝ) :
    lamPlusZero M ℱ (-ξ) (-w) = star (lamPlusZero M ℱ ξ w) := by
  have hβ := betaSq_pos (m_pos hMach.1).le hMach.2; have hms := mStarSq_pos ℱ
  have hq : quadDW M ℱ (-ξ) (-w) = quadDW M ℱ ξ w := by rw [quadDW_apply, quadDW_apply]; ring
  have hrhp : rhpSqrtZero M ℱ (-ξ) (-w) = star (rhpSqrtZero M ℱ ξ w) := by
    rw [rhpSqrtZero_apply, rhpSqrtZero_apply, hq]; by_cases hneg : quadDW M ℱ ξ w < 0
    · simp only [hneg, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
    · simp only [hneg, ↓reduceIte]; by_cases hq0 : quadDW M ℱ ξ w = 0
      · rw [hq0, Real.sqrt_zero]; split_ifs <;> simp
      · have hqpos := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hq0)
        have hne0 : mStarSq ℱ * ξ - |ell0 ℱ| * w ≠ 0 := fun hzero ↦ by
          have hid := mStarSq_mul_quadDW_eq M ℱ ξ w
          rw [hzero, zero_pow two_ne_zero, mul_zero, zero_sub] at hid
          linarith [mul_pos hms hqpos,
            show 0 ≤ betaSq M ℱ * sigmaParam ℱ ^ 2 * w ^ 2 by positivity]
        have heq : (0 ≤ mStarSq ℱ * (-ξ) - |ell0 ℱ| * (-w)) ↔
            ¬ (0 ≤ mStarSq ℱ * ξ - |ell0 ℱ| * w) :=
          ⟨fun h h' ↦ hne0 (by linarith), fun h ↦ by linarith⟩
        by_cases hlin : 0 ≤ mStarSq ℱ * ξ - |ell0 ℱ| * w <;>
          simp only [heq, hlin, ↓reduceIte, not_true_eq_false, not_false_eq_true,
            Complex.star_def, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [lamPlusZero_apply, lamPlusZero_apply, hrhp]
  simp only [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.star_def, Complex.conj_I]
  push_cast; ring
private theorem eq86Abs_lamPlusZero_one_ne_zero_of_lt {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : 0 < R) (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ))
    (hk : kParam M R ℱ < k1Param M ℱ + k2Param ℱ) (ξ : ℝ) :
    eq86Abs M R ℱ (Complex.I * ξ) (lamPlusZero M ℱ ξ 1) 1 ≠ 0 := by
  intro heq86; have hm := m_pos hMach.1; have hβsq := betaSq_pos hm.le hMach.2
  have hβ := betaParam_pos hm.le hMach.2; set lam := lamPlusZero M ℱ ξ 1
  have hlamsq := eq83_eq86_lam_sq hβsq.ne' (eq83Abs_lamPlusZero hMach ξ 1) heq86
  rcases lt_or_ge (quadD M ℱ ξ) 0 with hD | hD
  · have him_lam :=
      im_eq_zero_of_sq_real_of_re_pos hlamsq (lamPlusZero_one_re_pos_of_quadD_neg hMach hD)
    have him_calc : lam.im = (M ^ 2 * ξ - |ell0 ℱ|) / betaSq M ℱ := by
      simp only [lam, lamPlusZero_apply, rhpSqrtZero_apply, quadDW_one, hD, ↓reduceIte,
        Complex.div_ofReal_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, add_zero, zero_add]
      ring
    have hξ_eq : M ^ 2 * ξ = |ell0 ℱ| :=
      sub_eq_zero.mp ((div_eq_zero_iff.mp (him_lam ▸ him_calc).symm).resolve_right hβsq.ne')
    have hre86 := (poly_re_im M (M ^ 2) (kParam M R ℱ) |ell0 ℱ| (Complex.I * ξ) lam 1).1
    rw [Complex.ofReal_pow, ← eq86Abs_apply, heq86, Complex.zero_re] at hre86
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_add, one_pow, mul_one] at hre86
    rw [him_lam] at hre86
    have : M ^ 2 * kParam M R ℱ = ell0 ℱ ^ 2 := by rw [← sq_abs (ell0 ℱ), ← hξ_eq]; nlinarith
    linarith [mSq_mul_kParam_sub_ell0_sq_pos hR hMach.1]
  · have hcontra : ∀ δ : ℝ, lam = Complex.I * (δ : ℂ) →
        Real.sqrt (k1Param M ℱ) / betaParam M ℱ ≤ |δ| → False := fun δ hlam hbd ↦ by
      have hre_eq : -(δ ^ 2) = (k2Param ℱ - kParam M R ℱ) / betaSq M ℱ := by
        rw [← show (lam ^ 2).re = -(δ ^ 2) by rw [hlam]; simp [sq], hlamsq, Complex.ofReal_re]
        ring
      have hsq_ge : k1Param M ℱ / betaSq M ℱ ≤ δ ^ 2 := by
        have : 0 ≤ Real.sqrt (k1Param M ℱ) / betaParam M ℱ := by positivity
        rw [← sq_abs δ, ← Real.sq_sqrt (k1Param_pos hMach).le, ← betaParam_sq hβsq.le, ← div_pow]
        nlinarith
      have hmul := mul_le_mul_of_nonneg_right hsq_ge hβsq.le
      rw [div_mul_cancel₀ _ hβsq.ne', show δ ^ 2 = -((k2Param ℱ - kParam M R ℱ) / betaSq M ℱ)
        by linarith, neg_mul, div_mul_cancel₀ _ hβsq.ne'] at hmul; linarith
    rcases (quadD_nonneg_iff hMach ξ).mp hD with hlo | hhi
    · have := deltaMinus_le_neg_sqrt_k3_div_beta hMach hlo
      have := div_le_div_of_nonneg_right
        (Real.sqrt_le_sqrt (k1Param_le_k3Param (ℱ := ℱ) hm.le)) hβ.le
      exact hcontra (deltaMinus M ℱ ξ) (lamPlusZero_one_eq_deltaMinus hMach hlo)
        (le_trans (by linarith) (neg_le_abs _))
    · exact hcontra (deltaPlus M ℱ ξ) (lamPlusZero_one_eq_deltaPlus hMach hhi)
        (le_trans (deltaPlus_ge_sqrt_k1_div_beta hMach hhi) (le_abs_self _))
/-- Nonvanishing of `eq86Abs` along `η = 0` for all `(ξ, w) ≠ (0, 0)` when `K < K₁ + K₂`. -/
theorem eq86Abs_lamPlusZero_ne_zero_of_lt {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ} (hR : 0 < R)
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ))
    (hk : kParam M R ℱ < k1Param M ℱ + k2Param ℱ) {ξ w : ℝ} (hnz : (ξ, w) ≠ (0, 0)) :
    eq86Abs M R ℱ (Complex.I * ξ) (lamPlusZero M ℱ ξ w) w ≠ 0 := by
  have hm := m_pos hMach.1; have hβsq := betaSq_pos hm.le hMach.2
  have hpos : ∀ {ξ w : ℝ}, 0 < w → eq86Abs M R ℱ (Complex.I * ξ) (lamPlusZero M ℱ ξ w) w ≠ 0 := by
    intro ξ w hw; have hsc := lamPlusZero_scale (M := M) (ℱ := ℱ) hw (ξ / w) 1
    rw [mul_div_cancel₀ _ hw.ne', mul_one] at hsc
    have heq : eq86Abs M R ℱ (Complex.I * ξ) (lamPlusZero M ℱ ξ w) w =
        (w : ℂ) ^ 2 *
          eq86Abs M R ℱ (Complex.I * ((ξ / w : ℝ) : ℂ)) (lamPlusZero M ℱ (ξ / w) 1) 1 := by
      rw [hsc]; simp only [eq86Abs_apply]; push_cast
      rw [show (ξ : ℂ) = (w : ℂ) * ((ξ / w : ℝ) : ℂ) by
        exact_mod_cast (mul_div_cancel₀ ξ hw.ne').symm]
      field_simp [Complex.ofReal_ne_zero.mpr hw.ne']
    rw [heq]; exact mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hw.ne'))
      (eq86Abs_lamPlusZero_one_ne_zero_of_lt hR hMach hk _)
  rcases lt_trichotomy w 0 with hw_neg | hw0 | hw_pos
  · have hconj : eq86Abs M R ℱ (Complex.I * ((-ξ : ℝ) : ℂ)) (lamPlusZero M ℱ (-ξ) (-w)) (-w) =
        star (eq86Abs M R ℱ (Complex.I * ξ) (lamPlusZero M ℱ ξ w) w) := by
      rw [lamPlusZero_neg hMach]; simp only [eq86Abs_apply, Complex.star_def, map_sub, map_add,
        map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; push_cast; ring
    exact fun h ↦ hpos (neg_pos.mpr hw_neg) (by rw [hconj, h, star_zero])
  · have hξne : ξ ≠ 0 := fun h0 ↦ hnz (Prod.ext h0 hw0); subst hw0
    intro heq86; have h83 := eq83Abs_lamPlusZero hMach ξ 0; set lam := lamPlusZero M ℱ ξ 0
    simp only [eq86Abs_apply, eq83Abs_apply, Complex.ofReal_zero, zero_pow two_ne_zero, mul_zero,
      add_zero, sub_zero] at heq86 h83
    have hmul : (M : ℂ) ^ 2 * (Complex.I * ξ) * (Complex.I * ξ + 2 * lam) = 0 := by
      linear_combination heq86
    have h2lam : 2 * lam = -(Complex.I * ξ) := eq_neg_of_add_eq_zero_right
      ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr
        hm.ne')) (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξne))))
    have hzero : ((betaSq M ℱ * ξ ^ 2 : ℝ) : ℂ) = 0 := by
      have hsq : (2 * Complex.I * (ξ : ℂ) + -(Complex.I * ξ)) ^ 2 = -(ξ : ℂ) ^ 2 ∧
          (-(Complex.I * (ξ : ℂ))) ^ 2 = -(ξ : ℂ) ^ 2 := by
        constructor <;> linear_combination (ξ : ℂ) ^ 2 * Complex.I_sq
      have hβeq : (mStarSq ℱ : ℂ) = (M : ℂ) ^ 2 + (betaSq M ℱ : ℂ) := by
        exact_mod_cast (by rw [betaSq_apply]; ring : mStarSq ℱ = M ^ 2 + betaSq M ℱ)
      have h4 : (M : ℂ) ^ 2 * (2 * Complex.I * ξ + 2 * lam) ^ 2 -
          (mStarSq ℱ : ℂ) * (2 * lam) ^ 2 = 0 := by linear_combination 4 * h83
      rw [h2lam, hsq.1, hsq.2, hβeq] at h4; push_cast; linear_combination h4
    have : betaSq M ℱ * ξ ^ 2 = 0 := Complex.ofReal_eq_zero.mp hzero
    exact absurd this (mul_ne_zero hβsq.ne' (pow_ne_zero 2 hξne))
  · exact hpos hw_pos
/-- Nonvanishing of `eq86Poly` along the boundary `η = 0` when `K < K₁ + K₂`. -/
theorem eq86Poly_lamPlusZero_ne_zero_of_lt {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ} (hR : 0 < R)
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ))
    (hk : kParam M R ℱ < k1Param M ℱ + k2Param ℱ) {ξ w : ℝ} (hnz : (ξ, w) ≠ (0, 0)) :
    eq86Poly M R ℱ (Complex.I * ξ) (lamPlusZero M ℱ ξ (if 0 ≤ ell0 ℱ then w else -w)) w ≠ 0 := by
  rw [eq86Poly_eq_eq86Abs]
  refine eq86Abs_lamPlusZero_ne_zero_of_lt hR hMach hk (fun h0 ↦ hnz ?_)
  rcases Prod.ext_iff.mp h0 with ⟨hξ, hw⟩; refine Prod.ext hξ ?_; split_ifs at hw <;> linarith
private theorem weak_root_Sstar (M : ℝ) (ℱ : Matrix (Fin 2) (Fin 2) ℝ)
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) :
    let δs := Real.sqrt (k1Param M ℱ) / betaParam M ℱ
    mStarSq ℱ * δs + |ell0 ℱ| = M * sigmaParam ℱ / betaParam M ℱ ∧
      M * (xiStarPlus M ℱ + δs) = sigmaParam ℱ / betaParam M ℱ ∧
      mStarSq ℱ * δs ^ 2 + 2 * |ell0 ℱ| * δs + k2Param ℱ = (sigmaParam ℱ / betaParam M ℱ) ^ 2 ∧
      mStarSq ℱ * betaSq M ℱ * δs ^ 2 + 2 * betaSq M ℱ * |ell0 ℱ| * δs +
        ell0 ℱ ^ 2 - M ^ 2 * k2Param ℱ = 0 := by
  have hm := m_pos hMach.1; have hβsq := betaSq_pos hm.le hMach.2
  have hβ := betaParam_pos hm.le hMach.2; have hms := mStarSq_pos ℱ
  have hm0 := hm.ne'; have hms0 := hms.ne'; have hβ0 := hβ.ne'
  have hδs : Real.sqrt (k1Param M ℱ) / betaParam M ℱ =
      (M * sigmaParam ℱ - |ell0 ℱ| * betaParam M ℱ) / (betaParam M ℱ * mStarSq ℱ) := by
    rw [k1Param_apply, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (sub_pos.mpr (ell0_mul_beta_lt_m_mul_sigma hMach)).le,
      Real.sqrt_sq hms.le, div_div, mul_comm (mStarSq ℱ)]
  have h1 := betaParam_sq hβsq.le; have h3 := sigmaParam_sq ℱ; have h4 := sq_abs (ell0 ℱ)
  have h2 : mStarSq ℱ = M ^ 2 + betaSq M ℱ := by rw [betaSq_apply]; ring
  have h5 : mStarSq ℱ * k2Param ℱ = sigmaParam ℱ ^ 2 + |ell0 ℱ| ^ 2 := by linarith
  have h6 : mStarSq ℱ = M ^ 2 + betaParam M ℱ ^ 2 := by linarith
  have hS : mStarSq ℱ * (Real.sqrt (k1Param M ℱ) / betaParam M ℱ) ^ 2 +
      2 * |ell0 ℱ| * (Real.sqrt (k1Param M ℱ) / betaParam M ℱ) + k2Param ℱ =
      (sigmaParam ℱ / betaParam M ℱ) ^ 2 := by
    rw [hδs]; field_simp; linear_combination betaParam M ℱ ^ 2 * h5 - sigmaParam ℱ ^ 2 * h6
  refine ⟨by rw [hδs]; field_simp; ring,
    by rw [xiStarPlus_apply, hδs]; field_simp; rw [h6]; ring, hS, ?_⟩
  have hS' : betaSq M ℱ * (mStarSq ℱ * (Real.sqrt (k1Param M ℱ) / betaParam M ℱ) ^ 2 +
      2 * |ell0 ℱ| * (Real.sqrt (k1Param M ℱ) / betaParam M ℱ) + k2Param ℱ) =
      sigmaParam ℱ ^ 2 := by rw [hS, div_pow, ← h1, mul_div_cancel₀ _ (pow_ne_zero 2 hβ0)]
  linear_combination hS' + h3 + k2Param ℱ * h2
/-- Explicit frequency `ξ₀ ≥ ξ_*⁺` witnessing weak stability whenever `K₁ + K₂ ≤ K`. -/
theorem weak_stability_root_exists {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ))
    (hk : k1Param M ℱ + k2Param ℱ ≤ kParam M R ℱ) :
    let δ₀ := Real.sqrt ((kParam M R ℱ - k2Param ℱ) / betaSq M ℱ)
    let ξ₀ := -δ₀ + Real.sqrt (δ₀ ^ 2 + (kParam M R ℱ + 2 * |ell0 ℱ| * δ₀) / M ^ 2)
    0 < ξ₀ ∧ xiStarPlus M ℱ ≤ ξ₀ ∧ lamPlusZero M ℱ ξ₀ 1 = Complex.I * δ₀ ∧
      eq83Abs M ℱ (Complex.I * ξ₀) (lamPlusZero M ℱ ξ₀ 1) 1 = 0 ∧
      eq86Abs M R ℱ (Complex.I * ξ₀) (lamPlusZero M ℱ ξ₀ 1) 1 = 0 := by
  intro δ₀ ξ₀; have hm := m_pos hMach.1; have hβsq := betaSq_pos hm.le hMach.2
  have hβ := betaParam_pos hm.le hMach.2; have hk1 := k1Param_pos hMach; have hms := mStarSq_pos ℱ
  have hK_eq : kParam M R ℱ = k2Param ℱ + betaSq M ℱ * δ₀ ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg (by linarith) hβsq.le), mul_div_cancel₀ _ hβsq.ne']; ring
  let δs := Real.sqrt (k1Param M ℱ) / betaParam M ℱ
  have hδ_ge : δs ≤ δ₀ := by
    dsimp [δs, δ₀]; rw [betaParam_apply, ← Real.sqrt_div hk1.le]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hβsq.le)
  have hδ_pos : 0 < δ₀ := lt_of_lt_of_le (div_pos (Real.sqrt_pos.mpr hk1) hβ) hδ_ge
  have hnum_pos : 0 < kParam M R ℱ + 2 * |ell0 ℱ| * δ₀ := by
    linarith [k2Param_ge_one ℱ, mul_nonneg (abs_nonneg (ell0 ℱ)) hδ_pos.le]
  have hξ_pos : 0 < ξ₀ := by
    have hlt := Real.sqrt_lt_sqrt (sq_nonneg δ₀)
      (lt_add_of_pos_right _ (div_pos hnum_pos (sq_pos_of_pos hm)))
    rw [Real.sqrt_sq hδ_pos.le] at hlt; dsimp [ξ₀]; linarith
  have hξ_sq : (ξ₀ + δ₀) ^ 2 = δ₀ ^ 2 + (kParam M R ℱ + 2 * |ell0 ℱ| * δ₀) / M ^ 2 := by
    rw [show ξ₀ + δ₀ = Real.sqrt (δ₀ ^ 2 + (kParam M R ℱ + 2 * |ell0 ℱ| * δ₀) / M ^ 2) by
      dsimp [ξ₀]; ring, Real.sq_sqrt (by positivity)]
  have hMξ_sq : M ^ 2 * (ξ₀ + δ₀) ^ 2 = mStarSq ℱ * δ₀ ^ 2 + 2 * |ell0 ℱ| * δ₀ + k2Param ℱ := by
    rw [show M ^ 2 * (ξ₀ + δ₀) ^ 2 = M ^ 2 * δ₀ ^ 2 + kParam M R ℱ + 2 * |ell0 ℱ| * δ₀ by
      rw [hξ_sq]; field_simp [hm.ne']; ring, hK_eq, betaSq_apply]; ring
  obtain ⟨hlin, hsum, hSs2, hquad0⟩ := weak_root_Sstar M ℱ hMach
  have hβeq : betaSq M ℱ = mStarSq ℱ - M ^ 2 := betaSq_apply M ℱ
  have hξ_ge : xiStarPlus M ℱ ≤ ξ₀ := by
    let S0 := M * (ξ₀ + δ₀); let Ss := M * (xiStarPlus M ℱ + δs)
    have hS0 : S0 ^ 2 = mStarSq ℱ * δ₀ ^ 2 + 2 * |ell0 ℱ| * δ₀ + k2Param ℱ := by
      dsimp [S0]; rw [mul_pow, hMξ_sq]
    have hSs : Ss ^ 2 = mStarSq ℱ * δs ^ 2 + 2 * |ell0 ℱ| * δs + k2Param ℱ := by
      dsimp [Ss]; rw [hsum, hSs2]
    have hMS : M * Ss = mStarSq ℱ * δs + |ell0 ℱ| := by dsimp [Ss]; rw [hsum, hlin]; ring
    have hdiff : S0 ^ 2 - (Ss + M * (δ₀ - δs)) ^ 2 = betaSq M ℱ * (δ₀ - δs) ^ 2 := by
      linear_combination hS0 - hSs - 2 * (δ₀ - δs) * hMS - (δ₀ - δs) ^ 2 * hβeq
    have : (Ss + M * (δ₀ - δs)) ^ 2 ≤ S0 ^ 2 := by
      linarith [mul_nonneg hβsq.le (sq_nonneg (δ₀ - δs))]
    have : 0 ≤ S0 := mul_nonneg hm.le (by linarith)
    exact le_of_mul_le_mul_left (by nlinarith : M * xiStarPlus M ℱ ≤ M * ξ₀) hm
  have h83 : eq83Abs M ℱ (Complex.I * ξ₀) (Complex.I * δ₀) 1 = 0 := by
    obtain ⟨hre, him⟩ := poly_re_im M (mStarSq ℱ) (k2Param ℱ) |ell0 ℱ|
      (Complex.I * ξ₀) (Complex.I * δ₀) 1
    rw [← eq83Abs_apply] at hre him
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_add, zero_pow two_ne_zero, zero_sub,
      one_pow, mul_one] at hre him
    exact Complex.ext (by rw [hre, Complex.zero_re]; linarith)
      (by rw [him, Complex.zero_im]; ring)
  have h86 : eq86Abs M R ℱ (Complex.I * ξ₀) (Complex.I * δ₀) 1 = 0 := by
    obtain ⟨hre, him⟩ := poly_re_im M (M ^ 2) (kParam M R ℱ) |ell0 ℱ|
      (Complex.I * ξ₀) (Complex.I * δ₀) 1
    rw [Complex.ofReal_pow, ← eq86Abs_apply] at hre him
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_add, zero_pow two_ne_zero, zero_sub,
      one_pow, mul_one] at hre him
    exact Complex.ext
      (by rw [hre, Complex.zero_re]; linear_combination -hMξ_sq + hK_eq + δ₀ ^ 2 * hβeq)
      (by rw [him, Complex.zero_im]; ring)
  have h2 := sq_abs (ell0 ℱ)
  have hq_sq : quadD M ℱ ξ₀ = (betaSq M ℱ * δ₀ - (M ^ 2 * ξ₀ - |ell0 ℱ|)) ^ 2 := by
    rw [quadD_apply]; linear_combination betaSq M ℱ * hMξ_sq -
      (M ^ 2 * ξ₀ ^ 2 + betaSq M ℱ * δ₀ ^ 2) * hβeq - h2
  have hsign : 0 ≤ betaSq M ℱ * δ₀ - (M ^ 2 * ξ₀ - |ell0 ℱ|) := by
    have hdiff : (|ell0 ℱ| + mStarSq ℱ * δ₀) ^ 2 - (M ^ 2 * (ξ₀ + δ₀)) ^ 2 =
        mStarSq ℱ * betaSq M ℱ * δ₀ ^ 2 + 2 * betaSq M ℱ * |ell0 ℱ| * δ₀ +
          ell0 ℱ ^ 2 - M ^ 2 * k2Param ℱ := by
      rw [show (M ^ 2 * (ξ₀ + δ₀)) ^ 2 = M ^ 2 * (M ^ 2 * (ξ₀ + δ₀) ^ 2) by ring, hMξ_sq]
      linear_combination h2 - mStarSq ℱ * δ₀ ^ 2 * hβeq - 2 * |ell0 ℱ| * δ₀ * hβeq
    have hsq_diff : 0 ≤ δ₀ ^ 2 - δs ^ 2 := by
      nlinarith only [div_nonneg (Real.sqrt_nonneg (k1Param M ℱ)) hβ.le, hδ_ge]
    have h0_diff : 0 ≤ δ₀ - δs := sub_nonneg.mpr hδ_ge
    have hge : 0 ≤ (|ell0 ℱ| + mStarSq ℱ * δ₀) ^ 2 - (M ^ 2 * (ξ₀ + δ₀)) ^ 2 := by
      linarith only [hdiff, hquad0, show 0 ≤ mStarSq ℱ * betaSq M ℱ * (δ₀ ^ 2 - δs ^ 2) +
        2 * betaSq M ℱ * |ell0 ℱ| * (δ₀ - δs) by positivity]
    have hnn1 : 0 ≤ M ^ 2 * (ξ₀ + δ₀) := by positivity
    have hnn2 : 0 ≤ |ell0 ℱ| + mStarSq ℱ * δ₀ := by positivity
    rw [hβeq]; nlinarith only [hge, hnn1, hnn2]
  have hlam : lamPlusZero M ℱ ξ₀ 1 = Complex.I * δ₀ := by
    rw [lamPlusZero_one_eq_deltaPlus hMach hξ_ge, deltaPlus_apply, hq_sq, Real.sqrt_sq hsign]
    congr 1; exact_mod_cast (by field_simp [hβsq.ne']; ring :
      (M ^ 2 * ξ₀ - |ell0 ℱ| + (betaSq M ℱ * δ₀ - (M ^ 2 * ξ₀ - |ell0 ℱ|))) / betaSq M ℱ = δ₀)
  exact ⟨hξ_pos, hξ_ge, hlam, hlam ▸ h83, hlam ▸ h86⟩
/-- Explicit weak-stability root witness for `(45)–(46)` when `K₁ + K₂ ≤ K`. -/
theorem weak_stability_root_poly_exists {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ}
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ))
    (hk : k1Param M ℱ + k2Param ℱ ≤ kParam M R ℱ) :
    ∃ (ξ₀ w₀ : ℝ), (ξ₀, w₀) ≠ (0, 0) ∧
      eq83Poly M ℱ (Complex.I * ξ₀)
        (lamPlusZero M ℱ ξ₀ (if 0 ≤ ell0 ℱ then w₀ else -w₀)) w₀ = 0 ∧
      eq86Poly M R ℱ (Complex.I * ξ₀)
        (lamPlusZero M ℱ ξ₀ (if 0 ≤ ell0 ℱ then w₀ else -w₀)) w₀ = 0 := by
  obtain ⟨hξ, _, _, h83, h86⟩ := weak_stability_root_exists hMach hk
  let w₀ : ℝ := if 0 ≤ ell0 ℱ then 1 else -1
  have hwflip : (if 0 ≤ ell0 ℱ then w₀ else -w₀) = 1 := by dsimp [w₀]; split_ifs <;> ring
  refine ⟨_, w₀, fun h0 ↦ hξ.ne' (Prod.ext_iff.mp h0).1, ?_, ?_⟩
  · rw [eq83Poly_eq_eq83Abs, hwflip]; exact h83
  · rw [eq86Poly_eq_eq86Abs, hwflip]; exact h86
/-- Exact boundary nonvanishing characterization for `(47)–(48)`. -/
theorem eq86Abs_lamPlusZero_ne_zero_iff {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ} (hR : 0 < R)
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) :
    (∀ ξ w : ℝ, (ξ, w) ≠ (0, 0) → eq86Abs M R ℱ (Complex.I * ξ) (lamPlusZero M ℱ ξ w) w ≠ 0) ↔
      UniformStabilityConditionK M R ℱ := by
  rw [uniformStabilityConditionK_iff]; refine ⟨fun hall ↦ ?_, fun hk ξ w hnz ↦ ?_⟩
  · by_contra hk; obtain ⟨hξ, _, _, _, h86⟩ := weak_stability_root_exists hMach (not_lt.mp hk)
    exact hall _ 1 (fun h0 ↦ hξ.ne' (Prod.ext_iff.mp h0).1) h86
  · exact eq86Abs_lamPlusZero_ne_zero_of_lt hR hMach hk hnz
/-- Exact boundary nonvanishing characterization for `(45)–(46)`. -/
theorem eq86Poly_lamPlusZero_ne_zero_iff {M R : ℝ} {ℱ : Matrix (Fin 2) (Fin 2) ℝ} (hR : 0 < R)
    (hMach : Real.sqrt (m1Sq ℱ) < M ∧ M < Real.sqrt (mStarSq ℱ)) :
    (∀ ξ w : ℝ, (ξ, w) ≠ (0, 0) →
      eq86Poly M R ℱ (Complex.I * ξ) (lamPlusZero M ℱ ξ (if 0 ≤ ell0 ℱ then w else -w)) w ≠ 0) ↔
      UniformStabilityCondition M R ℱ := by
  rw [uniformStabilityCondition_iff_k hMach, uniformStabilityConditionK_iff]
  refine ⟨fun hall ↦ ?_, fun hk ξ w hnz ↦ eq86Poly_lamPlusZero_ne_zero_of_lt hR hMach hk hnz⟩
  by_contra hk
  obtain ⟨ξ₀, w₀, hnz, _, h86⟩ := weak_stability_root_poly_exists hMach (not_lt.mp hk)
  exact hall ξ₀ w₀ hnz h86

end Papers.arxiv_2102_08916
