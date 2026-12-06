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

public import Papers.arxiv_2109_05342.MSEDecompositions

import PaperLib.Optimization.Convex.Tikhonov.BalancingPrinciple
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.PosDef

/-!
# RZF, MVDR, and ZF Beamformers: Optimality, Bijection, Unbiasedness, and Span Reduction

Formalization of the relaxed zero-forcing (RZF), minimum variance distortionless response (MVDR),
and zero-forcing (ZF) beamformers, their variational optimality properties, the strict monotone
bijection between `λ_ε ∈ [0, ∞)` and `ε ∈ (0, ε_MVDR]`, estimator unbiasedness, and subspace
span reduction from Kono, Yukawa, and Piotrowski, *Relaxed Zero-Forcing Beamformer under
Temporally-Correlated Interference* (`arXiv:2109.05342v1`), Sections 3 and 4.1.

## Main declarations

- **Beamformer Definitions**: `rzfRegMatrix`, `rzfBeamformerOfLambda`, `mvdrBeamformer`,
  `epsMvdr`, `zfBeamformer`, `rzfLambda`, `rzfBeamformer`.
- **Positive Definiteness, Woodbury & Optimality**: `rzfRegMatrix_posDef`,
  `rzfRegMatrix_inv_eq_woodbury`, `mvdrBeamformer_isUniqueMinOn`,
  `rzfBeamformerOfLambda_isUniqueMinOn`, `rzfBeamformerOfLambda_isUniqueMinOn_ball`,
  `mvdrBeamformer_isUniqueMinOn_rzf_of_ge`, `zfBeamformer_isUniqueMinOn`,
  `rzfBeamformer_isUniqueMinOn`.
- **Leakage Bijection**: `strictAntiOn_interferenceLeakage`, `existsUnique_lambda_of_eps_mem_Ioc`,
  `rzfBeamformer_eq_of_lambda`.
- **Unbiasedness (Remark 1)**: `expectation_linearEstimator_eq`,
  `unbiased_of_zero_mean_interference`, `unbiased_of_nulling_nonzero_mean_interference`.
- **Subspace Span Reduction (eq. (13))**: `rzfBeamformerOfLambda_mem_span`,
  `zfBeamformer_mem_span`, `mmseDrBeamformer_mem_span`.

## Source correspondence

Anchored to `yukawa_correctionSept11.tex`:
- Section 3, eqs. (6a)--(7): `rzfRegMatrix`, `rzfBeamformerOfLambda`, `mvdrBeamformer`, `epsMvdr`,
  `zfBeamformer`, `rzfLambda`, `rzfBeamformer`, `rzfBeamformerOfLambda_isUniqueMinOn_ball`,
  `zfBeamformer_isUniqueMinOn`, `rzfBeamformer_isUniqueMinOn`, `strictAntiOn_interferenceLeakage`,
  `existsUnique_lambda_of_eps_mem_Ioc`.
- Section 3, Remark 1: `expectation_linearEstimator_eq`, `unbiased_of_zero_mean_interference`,
  `unbiased_of_nulling_nonzero_mean_interference`.
- Section 4.1, eq. (13): `rzfBeamformerOfLambda_mem_span`, `zfBeamformer_mem_span`,
  `mmseDrBeamformer_mem_span`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix ComplexOrder Topology

namespace Papers.arxiv_2109_05342

section Beamformers

variable {𝕜 : Type*} [RCLike 𝕜] {N J : ℕ}

/-- Regularized covariance matrix `R_λ = R + λ H_I H_Iᴴ` for RZF beamforming. -/
@[expose]
def rzfRegMatrix (R : Matrix (Fin N) (Fin N) 𝕜) (H_I : Matrix (Fin N) (Fin J) 𝕜)
    (lam : ℝ) : Matrix (Fin N) (Fin N) 𝕜 :=
  R + (lam : 𝕜) • (H_I * H_Iᴴ)

/-- Definitional unfolding of `rzfRegMatrix`. -/
theorem rzfRegMatrix_def (R : Matrix (Fin N) (Fin N) 𝕜) (H_I : Matrix (Fin N) (Fin J) 𝕜)
    (lam : ℝ) :
    rzfRegMatrix R H_I lam = R + (lam : 𝕜) • (H_I * H_Iᴴ) :=
  rfl

@[simp]
theorem rzfRegMatrix_zero (R : Matrix (Fin N) (Fin N) 𝕜) (H_I : Matrix (Fin N) (Fin J) 𝕜) :
    rzfRegMatrix R H_I 0 = R := by
  simp [rzfRegMatrix_def]

/-- RZF beamformer parameterized by Lagrange multiplier `λ ≥ 0`. -/
@[expose]
noncomputable def rzfBeamformerOfLambda (R : Matrix (Fin N) (Fin N) 𝕜)
    (h₀ : EuclideanSpace 𝕜 (Fin N)) (H_I : Matrix (Fin N) (Fin J) 𝕜) (lam : ℝ) :
    EuclideanSpace 𝕜 (Fin N) :=
  (⟪h₀, (rzfRegMatrix R H_I lam)⁻¹.toEuclideanLin h₀⟫_𝕜)⁻¹ •
    (rzfRegMatrix R H_I lam)⁻¹.toEuclideanLin h₀

/-- Definitional unfolding of `rzfBeamformerOfLambda`. -/
theorem rzfBeamformerOfLambda_def (R : Matrix (Fin N) (Fin N) 𝕜)
    (h₀ : EuclideanSpace 𝕜 (Fin N)) (H_I : Matrix (Fin N) (Fin J) 𝕜) (lam : ℝ) :
    rzfBeamformerOfLambda R h₀ H_I lam =
      (⟪h₀, (rzfRegMatrix R H_I lam)⁻¹.toEuclideanLin h₀⟫_𝕜)⁻¹ •
        (rzfRegMatrix R H_I lam)⁻¹.toEuclideanLin h₀ :=
  rfl

/-- Minimum variance distortionless response (MVDR) beamformer `R⁻¹ h₀ / ⟪h₀, R⁻¹ h₀⟫_𝕜`. -/
@[expose]
noncomputable def mvdrBeamformer (R : Matrix (Fin N) (Fin N) 𝕜)
    (h₀ : EuclideanSpace 𝕜 (Fin N)) : EuclideanSpace 𝕜 (Fin N) :=
  (⟪h₀, R⁻¹.toEuclideanLin h₀⟫_𝕜)⁻¹ • R⁻¹.toEuclideanLin h₀

/-- Definitional unfolding of `mvdrBeamformer`. -/
theorem mvdrBeamformer_def (R : Matrix (Fin N) (Fin N) 𝕜) (h₀ : EuclideanSpace 𝕜 (Fin N)) :
    mvdrBeamformer R h₀ = (⟪h₀, R⁻¹.toEuclideanLin h₀⟫_𝕜)⁻¹ • R⁻¹.toEuclideanLin h₀ :=
  rfl

@[simp]
theorem rzfBeamformerOfLambda_zero (R : Matrix (Fin N) (Fin N) 𝕜)
    (h₀ : EuclideanSpace 𝕜 (Fin N)) (H_I : Matrix (Fin N) (Fin J) 𝕜) :
    rzfBeamformerOfLambda R h₀ H_I 0 = mvdrBeamformer R h₀ := by
  simp [rzfBeamformerOfLambda_def, mvdrBeamformer_def]

/-- Interference leakage power `ε_MVDR = ‖H_Iᴴ w_MVDR‖²` attained by the MVDR beamformer. -/
@[expose]
noncomputable def epsMvdr (R : Matrix (Fin N) (Fin N) 𝕜) (h₀ : EuclideanSpace 𝕜 (Fin N))
    (H_I : Matrix (Fin N) (Fin J) 𝕜) : ℝ :=
  ‖WithLp.toLp 2 (H_Iᴴ *ᵥ (mvdrBeamformer R h₀).ofLp)‖ ^ 2

/-- Definitional unfolding of `epsMvdr`. -/
theorem epsMvdr_def (R : Matrix (Fin N) (Fin N) 𝕜) (h₀ : EuclideanSpace 𝕜 (Fin N))
    (H_I : Matrix (Fin N) (Fin J) 𝕜) :
    epsMvdr R h₀ H_I = ‖WithLp.toLp 2 (H_Iᴴ *ᵥ (mvdrBeamformer R h₀).ofLp)‖ ^ 2 :=
  rfl

/-- `epsMvdr` is always nonnegative. -/
theorem epsMvdr_nonneg (R : Matrix (Fin N) (Fin N) 𝕜) (h₀ : EuclideanSpace 𝕜 (Fin N))
    (H_I : Matrix (Fin N) (Fin J) 𝕜) :
    0 ≤ epsMvdr R h₀ H_I :=
  sq_nonneg _

@[simp]
theorem epsMvdr_interferenceMatrix (R : Matrix (Fin N) (Fin N) 𝕜)
    (h₀ : EuclideanSpace 𝕜 (Fin N)) (hI : Fin J → EuclideanSpace 𝕜 (Fin N)) :
    epsMvdr R h₀ (interferenceMatrix hI) = interferenceLeakageSq hI (mvdrBeamformer R h₀) := by
  rw [epsMvdr_def, interferenceLeakageSq_eq_norm_sq]

/-- Zero-forcing (ZF) beamformer `R⁻¹ H (Hᴴ R⁻¹ H)⁻¹ c₀` where `c₀ = [1, 0, ..., 0]ᵀ`. -/
@[expose]
noncomputable def zfBeamformer (R : Matrix (Fin N) (Fin N) 𝕜) (h₀ : EuclideanSpace 𝕜 (Fin N))
    (H_I : Matrix (Fin N) (Fin J) 𝕜) : EuclideanSpace 𝕜 (Fin N) :=
  let H := augChannelMatrix h₀ H_I
  let c₀ : Fin (J + 1) → 𝕜 := Fin.cases 1 (fun _ => 0)
  WithLp.toLp 2 ((R⁻¹ * H * (Hᴴ * R⁻¹ * H)⁻¹) *ᵥ c₀)

/-- Definitional unfolding of `zfBeamformer`. -/
theorem zfBeamformer_def (R : Matrix (Fin N) (Fin N) 𝕜) (h₀ : EuclideanSpace 𝕜 (Fin N))
    (H_I : Matrix (Fin N) (Fin J) 𝕜) :
    zfBeamformer R h₀ H_I =
      let H := augChannelMatrix h₀ H_I
      let c₀ : Fin (J + 1) → 𝕜 := Fin.cases 1 (fun _ => 0)
      WithLp.toLp 2 ((R⁻¹ * H * (Hᴴ * R⁻¹ * H)⁻¹) *ᵥ c₀) :=
  rfl

/-- Lagrange multiplier `λ_ε ≥ 0` associated with interference leakage threshold `ε`. -/
@[expose]
noncomputable def rzfLambda (R : Matrix (Fin N) (Fin N) 𝕜) (h₀ : EuclideanSpace 𝕜 (Fin N))
    (H_I : Matrix (Fin N) (Fin J) 𝕜) (eps : ℝ) : ℝ := by
  classical
  exact if h : ∃ lam : ℝ, 0 ≤ lam ∧
      ‖WithLp.toLp 2 (H_Iᴴ *ᵥ (rzfBeamformerOfLambda R h₀ H_I lam).ofLp)‖ ^ 2 = eps
    then Classical.choose h
    else 0

/-- Relaxed zero-forcing (RZF) beamformer for interference leakage bound `ε ≥ 0`, reducing to
`zfBeamformer` at `ε = 0` and `rzfBeamformerOfLambda R h₀ H_I (rzfLambda R h₀ H_I ε)` for `ε > 0`.
-/
@[expose]
noncomputable def rzfBeamformer (R : Matrix (Fin N) (Fin N) 𝕜) (h₀ : EuclideanSpace 𝕜 (Fin N))
    (H_I : Matrix (Fin N) (Fin J) 𝕜) (eps : ℝ) : EuclideanSpace 𝕜 (Fin N) :=
  if eps ≤ 0 then zfBeamformer R h₀ H_I
  else rzfBeamformerOfLambda R h₀ H_I (rzfLambda R h₀ H_I eps)

@[simp]
theorem rzfBeamformer_zero (R : Matrix (Fin N) (Fin N) 𝕜) (h₀ : EuclideanSpace 𝕜 (Fin N))
    (H_I : Matrix (Fin N) (Fin J) 𝕜) :
    rzfBeamformer R h₀ H_I 0 = zfBeamformer R h₀ H_I := by
  simp [rzfBeamformer]

/-- Positive definiteness of `rzfRegMatrix R H_I lam` for `R.PosDef` and `0 ≤ lam`. -/
theorem rzfRegMatrix_posDef {R : Matrix (Fin N) (Fin N) 𝕜} (hR : R.PosDef)
    (H_I : Matrix (Fin N) (Fin J) 𝕜) {lam : ℝ} (hlam : 0 ≤ lam) :
    (rzfRegMatrix R H_I lam).PosDef := by
  rw [rzfRegMatrix_def]
  simpa only [div_one] using
    hR.add_div_smul_self_mul_conjTranspose (by norm_num : (0 : ℝ) < 1) hlam H_I

/-- Sherman--Morrison--Woodbury inverse identity for `(R + lam • H_I * H_Iᴴ)⁻¹` when `R.PosDef`
and `0 ≤ lam`. -/
theorem rzfRegMatrix_inv_eq_woodbury {R : Matrix (Fin N) (Fin N) 𝕜} (hR : R.PosDef)
    (H_I : Matrix (Fin N) (Fin J) 𝕜) {lam : ℝ} (hlam : 0 ≤ lam) :
    (rzfRegMatrix R H_I lam)⁻¹ =
      R⁻¹ - (lam : 𝕜) • (R⁻¹ * H_I *
        ((1 : Matrix (Fin J) (Fin J) 𝕜) + (lam : 𝕜) • (H_Iᴴ * R⁻¹ * H_I))⁻¹ * H_Iᴴ * R⁻¹) := by
  rw [rzfRegMatrix_def]
  simpa only [div_one, RCLike.ofReal_one, one_smul] using
    hR.woodbury_inv_add_div_smul_self_mul_conjTranspose (by norm_num : (0 : ℝ) < 1) hlam H_I

/-- The MVDR beamformer is the unique global minimizer of the output variance
`w ↦ Re ⟪w, R w⟫_𝕜` on `DistortionlessSet h₀`. -/
theorem mvdrBeamformer_isUniqueMinOn {R : Matrix (Fin N) (Fin N) 𝕜} (hR : R.PosDef)
    {h₀ : EuclideanSpace 𝕜 (Fin N)} (hh₀ : h₀ ≠ 0) :
    let wStar := mvdrBeamformer R h₀
    wStar ∈ DistortionlessSet h₀ ∧
      IsMinOn (fun w => RCLike.re ⟪w, R.toEuclideanLin w⟫_𝕜) (DistortionlessSet h₀) wStar ∧
      ∀ w ∈ DistortionlessSet h₀,
        RCLike.re ⟪w, R.toEuclideanLin w⟫_𝕜 ≤ RCLike.re ⟪wStar, R.toEuclideanLin wStar⟫_𝕜 →
          w = wStar :=
  posDef_distortionless_isUniqueMinOn hR hh₀

private lemma toEuclideanLin_add_eq (A B : Matrix (Fin N) (Fin N) 𝕜) :
    (A + B).toEuclideanLin = A.toEuclideanLin + B.toEuclideanLin := by
  ext x i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma toEuclideanLin_smul_eq (c : 𝕜) (A : Matrix (Fin N) (Fin N) 𝕜) :
    (c • A).toEuclideanLin = c • A.toEuclideanLin := by
  ext x i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]

private lemma inner_rzfRegMatrix_eq (R : Matrix (Fin N) (Fin N) 𝕜)
    (H_I : Matrix (Fin N) (Fin J) 𝕜) (lam : ℝ) (w : EuclideanSpace 𝕜 (Fin N)) :
    RCLike.re ⟪w, (rzfRegMatrix R H_I lam).toEuclideanLin w⟫_𝕜 =
      RCLike.re ⟪w, R.toEuclideanLin w⟫_𝕜 +
        lam * ‖WithLp.toLp 2 (H_Iᴴ *ᵥ w.ofLp)‖ ^ 2 := by
  rw [rzfRegMatrix_def, toEuclideanLin_add_eq, toEuclideanLin_smul_eq,
    LinearMap.add_apply, LinearMap.smul_apply, inner_add_right, inner_smul_right,
    inner_conjTranspose_mul_self_toEuclideanLin, map_add, ← RCLike.ofReal_mul, RCLike.ofReal_re]

/-- For `0 ≤ lam`, `rzfBeamformerOfLambda R h₀ H_I lam` is the unique global minimizer of the
Lagrangian output-variance objective `w ↦ Re ⟪w, R w⟫_𝕜 + lam * ‖H_Iᴴ w‖²` on
`DistortionlessSet h₀`. -/
theorem rzfBeamformerOfLambda_isUniqueMinOn {R : Matrix (Fin N) (Fin N) 𝕜} (hR : R.PosDef)
    {h₀ : EuclideanSpace 𝕜 (Fin N)} (hh₀ : h₀ ≠ 0) (H_I : Matrix (Fin N) (Fin J) 𝕜)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    let wStar := rzfBeamformerOfLambda R h₀ H_I lam
    let obj := fun w : EuclideanSpace 𝕜 (Fin N) =>
      RCLike.re ⟪w, R.toEuclideanLin w⟫_𝕜 + lam * ‖WithLp.toLp 2 (H_Iᴴ *ᵥ w.ofLp)‖ ^ 2
    wStar ∈ DistortionlessSet h₀ ∧
      IsMinOn obj (DistortionlessSet h₀) wStar ∧
      ∀ w ∈ DistortionlessSet h₀, obj w ≤ obj wStar → w = wStar := by
  intro wStar obj
  obtain ⟨hwStar, hmin, huniq⟩ :=
    posDef_distortionless_isUniqueMinOn (rzfRegMatrix_posDef hR H_I hlam) hh₀
  have heq : ∀ w, obj w = RCLike.re ⟪w, (rzfRegMatrix R H_I lam).toEuclideanLin w⟫_𝕜 :=
    fun w => (inner_rzfRegMatrix_eq R H_I lam w).symm
  refine ⟨hwStar, fun w hw => ?_, fun w hw hle => ?_⟩
  · change obj wStar ≤ obj w
    rw [heq w, heq wStar]
    exact hmin hw
  · rw [heq w, heq wStar] at hle
    exact huniq w hw hle

/-- Whenever `0 ≤ lam` and `rzfBeamformerOfLambda R h₀ H_I lam` attains interference leakage `eps`,
it is the unique global minimizer of the output variance over the distortionless `eps`-ball. -/
theorem rzfBeamformerOfLambda_isUniqueMinOn_ball {R : Matrix (Fin N) (Fin N) 𝕜} (hR : R.PosDef)
    {h₀ : EuclideanSpace 𝕜 (Fin N)} (hh₀ : h₀ ≠ 0) (H_I : Matrix (Fin N) (Fin J) 𝕜)
    {lam eps : ℝ} (hlam : 0 ≤ lam)
    (heps : ‖WithLp.toLp 2 (H_Iᴴ *ᵥ (rzfBeamformerOfLambda R h₀ H_I lam).ofLp)‖ ^ 2 = eps) :
    let wStar := rzfBeamformerOfLambda R h₀ H_I lam
    let S := {w ∈ DistortionlessSet h₀ | ‖WithLp.toLp 2 (H_Iᴴ *ᵥ w.ofLp)‖ ^ 2 ≤ eps}
    wStar ∈ S ∧
      IsMinOn (fun w => RCLike.re ⟪w, R.toEuclideanLin w⟫_𝕜) S wStar ∧
      ∀ w ∈ S,
        RCLike.re ⟪w, R.toEuclideanLin w⟫_𝕜 ≤ RCLike.re ⟪wStar, R.toEuclideanLin wStar⟫_𝕜 →
          w = wStar := by
  intro wStar S
  obtain ⟨hwStar, hmin, huniq⟩ := rzfBeamformerOfLambda_isUniqueMinOn hR hh₀ H_I hlam
  refine ⟨⟨hwStar, le_of_eq heps⟩, fun w hw => ?_, fun w hw hle => ?_⟩
  · change RCLike.re ⟪wStar, R.toEuclideanLin wStar⟫_𝕜 ≤ RCLike.re ⟪w, R.toEuclideanLin w⟫_𝕜
    have hlag := hmin hw.1
    change RCLike.re ⟪wStar, R.toEuclideanLin wStar⟫_𝕜 +
        lam * ‖WithLp.toLp 2 (H_Iᴴ *ᵥ wStar.ofLp)‖ ^ 2 ≤
      RCLike.re ⟪w, R.toEuclideanLin w⟫_𝕜 +
        lam * ‖WithLp.toLp 2 (H_Iᴴ *ᵥ w.ofLp)‖ ^ 2 at hlag
    rw [heps] at hlag
    have hpen := mul_le_mul_of_nonneg_left hw.2 hlam
    linarith
  · have hpen := mul_le_mul_of_nonneg_left hw.2 hlam
    refine huniq w hw.1 ?_
    change RCLike.re ⟪w, R.toEuclideanLin w⟫_𝕜 + lam * ‖WithLp.toLp 2 (H_Iᴴ *ᵥ w.ofLp)‖ ^ 2 ≤
      RCLike.re ⟪wStar, R.toEuclideanLin wStar⟫_𝕜 +
        lam * ‖WithLp.toLp 2 (H_Iᴴ *ᵥ wStar.ofLp)‖ ^ 2
    rw [heps]
    linarith

/-- When `epsMvdr R h₀ H_I ≤ eps`, the MVDR beamformer itself is the unique global minimizer of
the output variance over the distortionless `eps`-ball. -/
theorem mvdrBeamformer_isUniqueMinOn_rzf_of_ge {R : Matrix (Fin N) (Fin N) 𝕜} (hR : R.PosDef)
    {h₀ : EuclideanSpace 𝕜 (Fin N)} (hh₀ : h₀ ≠ 0) (H_I : Matrix (Fin N) (Fin J) 𝕜)
    {eps : ℝ} (heps : epsMvdr R h₀ H_I ≤ eps) :
    let wStar := mvdrBeamformer R h₀
    let S := {w ∈ DistortionlessSet h₀ | ‖WithLp.toLp 2 (H_Iᴴ *ᵥ w.ofLp)‖ ^ 2 ≤ eps}
    wStar ∈ S ∧
      IsMinOn (fun w => RCLike.re ⟪w, R.toEuclideanLin w⟫_𝕜) S wStar ∧
      ∀ w ∈ S,
        RCLike.re ⟪w, R.toEuclideanLin w⟫_𝕜 ≤ RCLike.re ⟪wStar, R.toEuclideanLin wStar⟫_𝕜 →
          w = wStar := by
  intro wStar S
  obtain ⟨hwStar, hmin, huniq⟩ := mvdrBeamformer_isUniqueMinOn hR hh₀
  exact ⟨⟨hwStar, heps⟩, fun _ hw => hmin hw.1, fun w hw hle => huniq w hw.1 hle⟩

private lemma ne_zero_of_injective_augChannelMatrix {h₀ : EuclideanSpace 𝕜 (Fin N)}
    {H_I : Matrix (Fin N) (Fin J) 𝕜}
    (hH : Function.Injective (augChannelMatrix h₀ H_I).mulVec) :
    h₀ ≠ 0 := by
  intro h0
  let e₀ : Fin (J + 1) → 𝕜 := Fin.cases 1 (fun _ => 0)
  have hmul : (augChannelMatrix h₀ H_I) *ᵥ e₀ = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [Fin.sum_univ_succ]
    simp [e₀, h0]
  exact one_ne_zero (congrFun (hH (hmul.trans (Matrix.mulVec_zero _).symm)) 0)

private lemma notMem_range_of_injective_augChannelMatrix {h₀ : EuclideanSpace 𝕜 (Fin N)}
    {H_I : Matrix (Fin N) (Fin J) 𝕜}
    (hH : Function.Injective (augChannelMatrix h₀ H_I).mulVec) :
    h₀ ∉ LinearMap.range H_I.toEuclideanLin := by
  rintro ⟨u, hu⟩
  let v : Fin (J + 1) → 𝕜 := Fin.cases 1 (fun j => -u j)
  have hmul : (augChannelMatrix h₀ H_I) *ᵥ v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [Fin.sum_univ_succ]
    have hui : (∑ j : Fin J, H_I i j * u j) = h₀ i := by
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
        congrArg (fun x : EuclideanSpace 𝕜 (Fin N) => x i) hu
    simp only [augChannelMatrix_zero, augChannelMatrix_succ, v, Fin.cases_zero, Fin.cases_succ,
      mul_one, mul_neg, Finset.sum_neg_distrib, hui, add_neg_cancel]
  exact one_ne_zero (congrFun (hH (hmul.trans (Matrix.mulVec_zero _).symm)) 0)

private lemma inner_eq_sum_star_mul' {M : ℕ} (u v : EuclideanSpace 𝕜 (Fin M)) :
    ⟪u, v⟫_𝕜 = ∑ i : Fin M, star (u i) * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, mul_comm]

private lemma conjTranspose_augChannelMatrix_mulVec_iff (h₀ : EuclideanSpace 𝕜 (Fin N))
    (H_I : Matrix (Fin N) (Fin J) 𝕜) (w : EuclideanSpace 𝕜 (Fin N)) :
    (augChannelMatrix h₀ H_I)ᴴ *ᵥ w.ofLp = Fin.cases 1 (fun _ => (0 : 𝕜)) ↔
      w ∈ DistortionlessSet h₀ ∧ ‖WithLp.toLp 2 (H_Iᴴ *ᵥ w.ofLp)‖ ^ 2 ≤ 0 := by
  rw [funext_iff, Fin.forall_fin_succ]
  have h0 : ((augChannelMatrix h₀ H_I)ᴴ *ᵥ w.ofLp) 0 = 1 ↔ w ∈ DistortionlessSet h₀ := by
    have hinner : ((augChannelMatrix h₀ H_I)ᴴ *ᵥ w.ofLp) 0 = ⟪h₀, w⟫_𝕜 := by
      rw [inner_eq_sum_star_mul']; simp [Matrix.mulVec, dotProduct]
    rw [hinner, mem_distortionlessSet_iff, ← inner_conj_symm h₀ w, starRingEnd_apply]
    exact ⟨fun h => by simpa using congrArg star h, fun h => by rw [h, star_one]⟩
  have hsucc : (∀ j : Fin J, ((augChannelMatrix h₀ H_I)ᴴ *ᵥ w.ofLp) j.succ = 0) ↔
      ‖WithLp.toLp 2 (H_Iᴴ *ᵥ w.ofLp)‖ ^ 2 ≤ 0 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine ⟨fun h => le_of_eq (Finset.sum_eq_zero fun j _ => ?_), fun h j => ?_⟩
    · simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] using h j
    · have hsum0 := le_antisymm h (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hj0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum0 j (Finset.mem_univ j)
      simp only [sq_eq_zero_iff, norm_eq_zero] at hj0
      simpa [Matrix.mulVec, dotProduct] using hj0
  simp only [Fin.cases_zero, Fin.cases_succ]
  exact and_congr h0 hsucc

/-- When `H = augChannelMatrix h₀ H_I` has injective `mulVec` and `R.PosDef`,
`zfBeamformer R h₀ H_I` is the unique global minimizer of the output variance over the zero-forcing
distortionless set. -/
theorem zfBeamformer_isUniqueMinOn {R : Matrix (Fin N) (Fin N) 𝕜} (hR : R.PosDef)
    {h₀ : EuclideanSpace 𝕜 (Fin N)} {H_I : Matrix (Fin N) (Fin J) 𝕜}
    (hH : Function.Injective (augChannelMatrix h₀ H_I).mulVec) :
    let wStar := zfBeamformer R h₀ H_I
    let S := {w ∈ DistortionlessSet h₀ | ‖WithLp.toLp 2 (H_Iᴴ *ᵥ w.ofLp)‖ ^ 2 ≤ 0}
    wStar ∈ S ∧
      IsMinOn (fun w => RCLike.re ⟪w, R.toEuclideanLin w⟫_𝕜) S wStar ∧
      ∀ w ∈ S,
        RCLike.re ⟪w, R.toEuclideanLin w⟫_𝕜 ≤ RCLike.re ⟪wStar, R.toEuclideanLin wStar⟫_𝕜 →
          w = wStar := by
  intro wStar S
  let H := augChannelMatrix h₀ H_I
  let c₀ : Fin (J + 1) → 𝕜 := Fin.cases 1 (fun _ => 0)
  have hA : (Hᴴ * R⁻¹ * H).PosDef := hR.inv.conjTranspose_mul_mul_same hH
  have hwStar_con : Hᴴ *ᵥ wStar.ofLp = c₀ := by
    change Hᴴ *ᵥ ((R⁻¹ * H * (Hᴴ * R⁻¹ * H)⁻¹) *ᵥ c₀) = c₀
    rw [Matrix.mulVec_mulVec]
    have hassoc : Hᴴ * (R⁻¹ * H * (Hᴴ * R⁻¹ * H)⁻¹) =
        (Hᴴ * R⁻¹ * H) * (Hᴴ * R⁻¹ * H)⁻¹ := by simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_nonsing_inv _ hA.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hwStar_mem : wStar ∈ S :=
    (conjTranspose_augChannelMatrix_mulVec_iff h₀ H_I wStar).mp hwStar_con
  have hRwStar : R *ᵥ wStar.ofLp = H *ᵥ ((Hᴴ * R⁻¹ * H)⁻¹ *ᵥ c₀) := by
    change R *ᵥ ((R⁻¹ * H * (Hᴴ * R⁻¹ * H)⁻¹) *ᵥ c₀) = _
    rw [Matrix.mulVec_mulVec]
    have hassoc : R * (R⁻¹ * H * (Hᴴ * R⁻¹ * H)⁻¹) =
        (R * R⁻¹) * (H * (Hᴴ * R⁻¹ * H)⁻¹) := by simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_nonsing_inv R hR.det_pos.ne'.isUnit, Matrix.one_mul,
      Matrix.mulVec_mulVec]
  refine ⟨hwStar_mem, posDef_quad_isUniqueMinOn hR hwStar_mem fun w hw => ?_⟩
  have hv_con : Hᴴ *ᵥ (w - wStar).ofLp = 0 := by
    change Hᴴ *ᵥ (w.ofLp - wStar.ofLp) = 0
    rw [Matrix.mulVec_sub, (conjTranspose_augChannelMatrix_mulVec_iff h₀ H_I w).mpr hw,
      hwStar_con, sub_self]
  have hstar : star (w - wStar).ofLp ᵥ* H = 0 := by
    rw [← Matrix.conjTranspose_conjTranspose H, ← Matrix.star_mulVec, hv_con, star_zero]
  rw [inner_toEuclideanLin_eq_dotProduct]
  change star (w - wStar).ofLp ⬝ᵥ (R *ᵥ wStar.ofLp) = 0
  rw [hRwStar, Matrix.dotProduct_mulVec, hstar, zero_dotProduct]

private lemma rzfLeakage_antitoneOn {R : Matrix (Fin N) (Fin N) 𝕜} (hR : R.PosDef)
    {h₀ : EuclideanSpace 𝕜 (Fin N)} (hh₀ : h₀ ≠ 0) (H_I : Matrix (Fin N) (Fin J) 𝕜) :
    AntitoneOn
      (fun lam => ‖WithLp.toLp 2 (H_Iᴴ *ᵥ (rzfBeamformerOfLambda R h₀ H_I lam).ofLp)‖ ^ 2)
      (Set.Ici 0) := by
  intro lam₁ hlam₁ lam₂ _ hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · obtain ⟨hw₁, hmin₁, _⟩ := rzfBeamformerOfLambda_isUniqueMinOn hR hh₀ H_I hlam₁
    obtain ⟨hw₂, hmin₂, _⟩ :=
      rzfBeamformerOfLambda_isUniqueMinOn hR hh₀ H_I (le_trans hlam₁ hlt.le)
    let Φ : EuclideanSpace 𝕜 (Fin N) → ℝ := fun w => RCLike.re ⟪w, R.toEuclideanLin w⟫_𝕜
    let Ψ : EuclideanSpace 𝕜 (Fin N) → ℝ := fun w => ‖WithLp.toLp 2 (H_Iᴴ *ᵥ w.ofLp)‖ ^ 2
    have hmin₁' : IsMinOn (PaperLib.Optimization.tikhonovObj Φ Ψ lam₁)
        (DistortionlessSet h₀) (rzfBeamformerOfLambda R h₀ H_I lam₁) := by
      rw [PaperLib.Optimization.tikhonovObj_def Φ Ψ lam₁]
      exact hmin₁
    have hmin₂' : IsMinOn (PaperLib.Optimization.tikhonovObj Φ Ψ lam₂)
        (DistortionlessSet h₀) (rzfBeamformerOfLambda R h₀ H_I lam₂) := by
      rw [PaperLib.Optimization.tikhonovObj_def Φ Ψ lam₂]
      exact hmin₂
    exact PaperLib.Optimization.penalty_le_of_isMinOn_lt hlt hw₁ hw₂ hmin₁' hmin₂'

private lemma rzfLeakage_strictAntiOn_of_notMem {R : Matrix (Fin N) (Fin N) 𝕜} (hR : R.PosDef)
    {h₀ : EuclideanSpace 𝕜 (Fin N)} {H_I : Matrix (Fin N) (Fin J) 𝕜}
    (hnotMem : h₀ ∉ LinearMap.range H_I.toEuclideanLin)
    (heps : 0 < epsMvdr R h₀ H_I) :
    StrictAntiOn
      (fun lam => ‖WithLp.toLp 2 (H_Iᴴ *ᵥ (rzfBeamformerOfLambda R h₀ H_I lam).ofLp)‖ ^ 2)
      (Set.Ici 0) := by
  have hh₀ : h₀ ≠ 0 := fun h0 => hnotMem (h0 ▸ Submodule.zero_mem _)
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  have hle := rzfLeakage_antitoneOn hR hh₀ H_I hlam₁ hlam₂ hlt.le
  rcases lt_or_eq_of_le hle with hlt' | heq
  · exact hlt'
  · exfalso
    let f := fun w : EuclideanSpace 𝕜 (Fin N) => RCLike.re ⟪w, R.toEuclideanLin w⟫_𝕜
    let g := fun w : EuclideanSpace 𝕜 (Fin N) => ‖WithLp.toLp 2 (H_Iᴴ *ᵥ w.ofLp)‖ ^ 2
    let w₁ := rzfBeamformerOfLambda R h₀ H_I lam₁
    let w₂ := rzfBeamformerOfLambda R h₀ H_I lam₂
    obtain ⟨hw₁, hmin₁, huniq₁⟩ := rzfBeamformerOfLambda_isUniqueMinOn hR hh₀ H_I hlam₁
    obtain ⟨hw₂, hmin₂, _⟩ := rzfBeamformerOfLambda_isUniqueMinOn hR hh₀ H_I hlam₂
    have hfeq : f w₂ = f w₁ := by
      have ha : f w₁ ≤ f w₂ := by
        have h1 := hmin₁ hw₂
        change f w₁ + lam₁ * g w₁ ≤ f w₂ + lam₁ * g w₂ at h1
        change g w₂ = g w₁ at heq
        rw [heq] at h1
        linarith
      have hb : f w₂ ≤ f w₁ := by
        have h2 := hmin₂ hw₁
        change f w₂ + lam₂ * g w₂ ≤ f w₁ + lam₂ * g w₁ at h2
        change g w₂ = g w₁ at heq
        rw [heq] at h2
        linarith
      exact le_antisymm hb ha
    have hw_eq : w₂ = w₁ := by
      refine huniq₁ w₂ hw₂ ?_
      change f w₂ + lam₁ * g w₂ ≤ f w₁ + lam₁ * g w₁
      change g w₂ = g w₁ at heq
      rw [heq, hfeq]
    have hR₁ := posDef_distortionless_mul_eq (rzfRegMatrix_posDef hR H_I hlam₁) h₀
    have hR₂ := posDef_distortionless_mul_eq (rzfRegMatrix_posDef hR H_I hlam₂) h₀
    change (rzfRegMatrix R H_I lam₁).toEuclideanLin w₁ = _ at hR₁
    change (rzfRegMatrix R H_I lam₂).toEuclideanLin w₂ = _ at hR₂
    rw [hw_eq] at hR₂
    set d₁ := ⟪h₀, (rzfRegMatrix R H_I lam₁)⁻¹.toEuclideanLin h₀⟫_𝕜
    set d₂ := ⟪h₀, (rzfRegMatrix R H_I lam₂)⁻¹.toEuclideanLin h₀⟫_𝕜
    have hsub : ((lam₂ - lam₁ : ℝ) : 𝕜) • ((H_I * H_Iᴴ).toEuclideanLin w₁) =
        (d₂⁻¹ - d₁⁻¹) • h₀ := by
      have hdiff := congrArg₂ (· - ·) hR₂ hR₁
      simp only [rzfRegMatrix_def, toEuclideanLin_add_eq, toEuclideanLin_smul_eq,
        LinearMap.add_apply, LinearMap.smul_apply] at hdiff
      simpa only [add_sub_add_left_eq_sub, ← sub_smul, RCLike.ofReal_sub] using hdiff
    have hd_eq : d₂⁻¹ - d₁⁻¹ = 0 := by
      by_contra hdne
      refine hnotMem ⟨((d₂⁻¹ - d₁⁻¹)⁻¹ * ((lam₂ - lam₁ : ℝ) : 𝕜)) •
        WithLp.toLp 2 (H_Iᴴ *ᵥ w₁.ofLp), ?_⟩
      have hmul : H_I.toEuclideanLin (WithLp.toLp 2 (H_Iᴴ *ᵥ w₁.ofLp)) =
          (H_I * H_Iᴴ).toEuclideanLin w₁ := by
        ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      rw [map_smul, hmul, ← smul_smul, hsub, smul_smul, inv_mul_cancel₀ hdne, one_smul]
    have hlam_ne : ((lam₂ - lam₁ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hlt.ne'
    have hHHw : (H_I * H_Iᴴ).toEuclideanLin w₁ = 0 := by
      rw [hd_eq, zero_smul, smul_eq_zero] at hsub
      exact hsub.resolve_left hlam_ne
    have hRw₁ : R.toEuclideanLin w₁ = d₁⁻¹ • h₀ := by
      rw [rzfRegMatrix_def, toEuclideanLin_add_eq, toEuclideanLin_smul_eq,
        LinearMap.add_apply, LinearMap.smul_apply, hHHw, smul_zero, add_zero] at hR₁
      exact hR₁
    have hw₁_mvdr : w₁ = mvdrBeamformer R h₀ := by
      have hw₁_eq : w₁ = d₁⁻¹ • R⁻¹.toEuclideanLin h₀ := by
        ext i
        have hvec : R *ᵥ w₁.ofLp = d₁⁻¹ • h₀.ofLp := by
          ext k
          simpa [Matrix.toLpLin_apply] using
            congrArg (fun x : EuclideanSpace 𝕜 (Fin N) => x k) hRw₁
        have := congrArg (R⁻¹ *ᵥ ·) hvec
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R hR.det_pos.ne'.isUnit,
          Matrix.one_mulVec, Matrix.mulVec_smul] at this
        exact congrFun this i
      have hd₁_eq : d₁⁻¹ = (⟪h₀, R⁻¹.toEuclideanLin h₀⟫_𝕜)⁻¹ := by
        have h1 : ⟪w₁, h₀⟫_𝕜 = 1 := (mem_distortionlessSet_iff h₀ w₁).mp hw₁
        have hconj1 : star (d₁⁻¹) = d₁⁻¹ := by
          rw [← starRingEnd_apply, map_inv₀, starRingEnd_apply,
            posDef_inner_inv_conj (rzfRegMatrix_posDef hR H_I hlam₁) h₀]
        have hsymm : ⟪R⁻¹.toEuclideanLin h₀, h₀⟫_𝕜 = ⟪h₀, R⁻¹.toEuclideanLin h₀⟫_𝕜 := by
          rw [← inner_conj_symm, starRingEnd_apply, posDef_inner_inv_conj hR h₀]
        rw [hw₁_eq, inner_smul_left, starRingEnd_apply, hconj1, hsymm] at h1
        exact eq_inv_of_mul_eq_one_left h1
      rw [hw₁_eq, hd₁_eq, mvdrBeamformer_def]
    have heps0 : epsMvdr R h₀ H_I = 0 := by
      rw [epsMvdr_def, ← hw₁_mvdr]
      have hre : ((‖WithLp.toLp 2 (H_Iᴴ *ᵥ w₁.ofLp)‖ ^ 2 : ℝ) : 𝕜) = 0 := by
        rw [← inner_conjTranspose_mul_self_toEuclideanLin, hHHw, inner_zero_right]
      exact_mod_cast hre
    linarith

/-- Strict monotone decreasing behavior of the interference leakage
`λ ↦ interferenceLeakageSq hI w(λ)` on `[0, ∞)` when `channelMatrix h₀ hI` has injective `mulVec`
and `0 < interferenceLeakageSq hI w_MVDR`. -/
theorem strictAntiOn_interferenceLeakage {R : Matrix (Fin N) (Fin N) 𝕜} (hR : R.PosDef)
    {h₀ : EuclideanSpace 𝕜 (Fin N)} {hI : Fin J → EuclideanSpace 𝕜 (Fin N)}
    (hH : Function.Injective (channelMatrix h₀ hI).mulVec)
    (heps : 0 < interferenceLeakageSq hI (mvdrBeamformer R h₀)) :
    StrictAntiOn
      (fun lam => interferenceLeakageSq hI
        (rzfBeamformerOfLambda R h₀ (interferenceMatrix hI) lam))
      (Set.Ici 0) := by
  have hnotMem : h₀ ∉ LinearMap.range (interferenceMatrix hI).toEuclideanLin :=
    notMem_range_of_injective_augChannelMatrix
      (by simpa only [augChannelMatrix_interferenceMatrix] using hH)
  have heps' : 0 < epsMvdr R h₀ (interferenceMatrix hI) := by
    simpa only [epsMvdr_interferenceMatrix] using heps
  simpa only [interferenceLeakageSq_eq_norm_sq] using
    rzfLeakage_strictAntiOn_of_notMem hR hnotMem heps'

private lemma exists_mem_distortionlessSet_conjTranspose_mulVec_eq_zero_of_notMem
    {h₀ : EuclideanSpace 𝕜 (Fin N)} {H_I : Matrix (Fin N) (Fin J) 𝕜}
    (hnotMem : h₀ ∉ LinearMap.range H_I.toEuclideanLin) :
    ∃ w₀ ∈ DistortionlessSet h₀, H_Iᴴ *ᵥ w₀.ofLp = 0 := by
  let K := LinearMap.range H_I.toEuclideanLin
  let u := h₀ - K.starProjection h₀
  have hu_ne : u ≠ 0 := fun h0 =>
    hnotMem (Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp h0).symm)
  have hu_orth : ∀ y ∈ K, ⟪u, y⟫_𝕜 = 0 := Submodule.starProjection_inner_eq_zero h₀
  have hHu : H_Iᴴ *ᵥ u.ofLp = 0 := by
    ext j
    rw [Pi.zero_apply]
    have hinner := hu_orth _ ⟨EuclideanSpace.single j (1 : 𝕜), rfl⟩
    rw [inner_toEuclideanLin_eq_dotProduct] at hinner
    have hrow : (H_Iᴴ *ᵥ u.ofLp) j =
        star (star u.ofLp ⬝ᵥ (H_I *ᵥ (EuclideanSpace.single j (1 : 𝕜)).ofLp)) := by
      simp [Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.single_apply, mul_comm]
    rw [hrow, hinner, star_zero]
  have hu_h₀ : ⟪u, h₀⟫_𝕜 = ((‖u‖ ^ 2 : ℝ) : 𝕜) := by
    have hsum : u + K.starProjection h₀ = h₀ := sub_add_cancel h₀ (K.starProjection h₀)
    rw [← hsum, inner_add_right, hu_orth _ (Submodule.starProjection_apply_mem K h₀), add_zero]
    simp
  have hunorm : ((‖u‖ ^ 2 : ℝ) : 𝕜) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hu_ne)
  refine ⟨((‖u‖ ^ 2 : ℝ) : 𝕜)⁻¹ • u, ?_, ?_⟩
  · rw [mem_distortionlessSet_iff, inner_smul_left, map_inv₀,
      RCLike.conj_ofReal, hu_h₀, inv_mul_cancel₀ hunorm]
  · change H_Iᴴ *ᵥ (((‖u‖ ^ 2 : ℝ) : 𝕜)⁻¹ • u.ofLp) = 0
    rw [Matrix.mulVec_smul, hHu, smul_zero]

private lemma rzfLeakage_tendsto_zero {R : Matrix (Fin N) (Fin N) 𝕜} (hR : R.PosDef)
    {h₀ : EuclideanSpace 𝕜 (Fin N)} {H_I : Matrix (Fin N) (Fin J) 𝕜}
    (hnotMem : h₀ ∉ LinearMap.range H_I.toEuclideanLin) :
    Tendsto
      (fun lam => ‖WithLp.toLp 2 (H_Iᴴ *ᵥ (rzfBeamformerOfLambda R h₀ H_I lam).ofLp)‖ ^ 2)
      atTop (𝓝 0) := by
  have hh₀ : h₀ ≠ 0 := fun h0 => hnotMem (h0 ▸ Submodule.zero_mem _)
  obtain ⟨w₀, hw₀, hHw₀⟩ :=
    exists_mem_distortionlessSet_conjTranspose_mulVec_eq_zero_of_notMem hnotMem
  let C := RCLike.re ⟪w₀, R.toEuclideanLin w₀⟫_𝕜
  have hbound : ∀ᶠ lam in atTop,
      ‖WithLp.toLp 2 (H_Iᴴ *ᵥ (rzfBeamformerOfLambda R h₀ H_I lam).ofLp)‖ ^ 2 ≤ C / lam := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    obtain ⟨_, hmin, _⟩ := rzfBeamformerOfLambda_isUniqueMinOn hR hh₀ H_I hlam.le
    have hle : RCLike.re ⟪rzfBeamformerOfLambda R h₀ H_I lam,
          R.toEuclideanLin (rzfBeamformerOfLambda R h₀ H_I lam)⟫_𝕜 +
        lam * ‖WithLp.toLp 2 (H_Iᴴ *ᵥ (rzfBeamformerOfLambda R h₀ H_I lam).ofLp)‖ ^ 2 ≤
        RCLike.re ⟪w₀, R.toEuclideanLin w₀⟫_𝕜 +
          lam * ‖WithLp.toLp 2 (H_Iᴴ *ᵥ w₀.ofLp)‖ ^ 2 := hmin hw₀
    have hg₀ : lam * ‖WithLp.toLp 2 (H_Iᴴ *ᵥ w₀.ofLp)‖ ^ 2 = 0 := by simp [hHw₀]
    have hf_nonneg : 0 ≤ RCLike.re ⟪rzfBeamformerOfLambda R h₀ H_I lam,
        R.toEuclideanLin (rzfBeamformerOfLambda R h₀ H_I lam)⟫_𝕜 := by
      rw [inner_toEuclideanLin_eq_dotProduct]
      exact (RCLike.nonneg_iff.mp (hR.posSemidef.dotProduct_mulVec_nonneg _)).1
    rw [le_div_iff₀ hlam, mul_comm]
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_id) (Eventually.of_forall fun _ => sq_nonneg _) hbound

private lemma continuousOn_sum' {α ι E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (f : ι → α → E) (t : Set α)
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sum' {α ι E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma rzfLeakage_continuousOn {R : Matrix (Fin N) (Fin N) 𝕜} (hR : R.PosDef)
    {h₀ : EuclideanSpace 𝕜 (Fin N)} (hh₀ : h₀ ≠ 0) (H_I : Matrix (Fin N) (Fin J) 𝕜) :
    ContinuousOn
      (fun lam => ‖WithLp.toLp 2 (H_Iᴴ *ᵥ (rzfBeamformerOfLambda R h₀ H_I lam).ofLp)‖ ^ 2)
      (Set.Ici 0) := by
  have hmat : Continuous (fun lam : ℝ => rzfRegMatrix R H_I lam) := by
    change Continuous (fun lam : ℝ => fun i j => rzfRegMatrix R H_I lam i j)
    rw [continuous_pi_iff]
    intro i
    rw [continuous_pi_iff]
    intro j
    simp only [rzfRegMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_const.add ((RCLike.ofRealCLM (K := 𝕜)).continuous.mul continuous_const)
  have hinv_entry : ∀ i j : Fin N,
      ContinuousOn (fun lam : ℝ => (rzfRegMatrix R H_I lam)⁻¹ i j) (Set.Ici 0) := by
    intro i j
    have hform : ∀ lam : ℝ, (rzfRegMatrix R H_I lam)⁻¹ i j =
        (rzfRegMatrix R H_I lam).det⁻¹ * (rzfRegMatrix R H_I lam).adjugate i j := fun lam => by
      rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
    simp_rw [hform]
    refine ContinuousOn.mul (ContinuousOn.inv₀ hmat.matrix_det.continuousOn fun lam hlam => ?_)
      ((continuous_apply j).comp ((continuous_apply i).comp hmat.matrix_adjugate)).continuousOn
    exact (rzfRegMatrix_posDef hR H_I hlam).det_pos.ne'
  have hvec : ContinuousOn (fun lam : ℝ => rzfBeamformerOfLambda R h₀ H_I lam) (Set.Ici 0) := by
    have hlin_entry : ∀ i : Fin N,
        ContinuousOn (fun lam : ℝ => ((rzfRegMatrix R H_I lam)⁻¹.toEuclideanLin h₀) i)
          (Set.Ici 0) := by
      intro i
      have hform : ∀ lam : ℝ, ((rzfRegMatrix R H_I lam)⁻¹.toEuclideanLin h₀) i =
          ∑ j : Fin N, (rzfRegMatrix R H_I lam)⁻¹ i j * h₀ j := fun lam => by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      simp_rw [hform]
      exact continuousOn_sum' Finset.univ _ _ fun j _ =>
        (hinv_entry i j).mul continuousOn_const
    have hlin : ContinuousOn
        (fun lam : ℝ => (rzfRegMatrix R H_I lam)⁻¹.toEuclideanLin h₀) (Set.Ici 0) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine PiLp.continuous_toLp 2 (fun _ : Fin N => 𝕜) |>.comp ?_
      rw [continuous_pi_iff]
      intro i
      exact continuousOn_iff_continuous_domRestrict.mp (hlin_entry i)
    have hden : ContinuousOn
        (fun lam : ℝ => ⟪h₀, (rzfRegMatrix R H_I lam)⁻¹.toEuclideanLin h₀⟫_𝕜) (Set.Ici 0) :=
      ContinuousOn.inner continuousOn_const hlin
    exact (hden.inv₀ fun lam hlam =>
      posDef_inner_inv_ne_zero (rzfRegMatrix_posDef hR H_I hlam) hh₀).smul hlin
  have hmul : ContinuousOn
      (fun lam : ℝ => WithLp.toLp 2 (H_Iᴴ *ᵥ (rzfBeamformerOfLambda R h₀ H_I lam).ofLp))
      (Set.Ici 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine PiLp.continuous_toLp 2 (fun _ : Fin J => 𝕜) |>.comp ?_
    rw [continuous_pi_iff]
    intro j
    have hform : ∀ lam : Set.Ici (0 : ℝ),
        (H_Iᴴ *ᵥ (rzfBeamformerOfLambda R h₀ H_I lam.1).ofLp) j =
          ∑ i : Fin N, H_Iᴴ j i * (rzfBeamformerOfLambda R h₀ H_I lam.1) i := fun lam => by
      simp [Matrix.mulVec, dotProduct]
    simp_rw [hform]
    exact continuous_sum' Finset.univ _ fun i _ =>
      continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin N => 𝕜) i).comp
        (continuousOn_iff_continuous_domRestrict.mp hvec))
  exact (continuous_norm.comp_continuousOn hmul).pow 2

private lemma existsUnique_lambda_of_eps_mem_Ioc_of_notMem {R : Matrix (Fin N) (Fin N) 𝕜}
    (hR : R.PosDef) {h₀ : EuclideanSpace 𝕜 (Fin N)} {H_I : Matrix (Fin N) (Fin J) 𝕜}
    (hnotMem : h₀ ∉ LinearMap.range H_I.toEuclideanLin)
    (hepsPos : 0 < epsMvdr R h₀ H_I) {eps : ℝ}
    (heps : eps ∈ Set.Ioc 0 (epsMvdr R h₀ H_I)) :
    ∃! lam : ℝ, 0 ≤ lam ∧
      ‖WithLp.toLp 2 (H_Iᴴ *ᵥ (rzfBeamformerOfLambda R h₀ H_I lam).ofLp)‖ ^ 2 = eps := by
  have hh₀ : h₀ ≠ 0 := fun h0 => hnotMem (h0 ▸ Submodule.zero_mem _)
  let φ : ℝ → ℝ := fun lam =>
    ‖WithLp.toLp 2 (H_Iᴴ *ᵥ (rzfBeamformerOfLambda R h₀ H_I lam).ofLp)‖ ^ 2
  have hφ0 : φ 0 = epsMvdr R h₀ H_I := by simp [φ, epsMvdr_def]
  have htend : Tendsto φ atTop (𝓝 0) := rzfLeakage_tendsto_zero hR hnotMem
  obtain ⟨b, hb0, hble⟩ : ∃ b : ℝ, 0 ≤ b ∧ φ b ≤ eps := by
    obtain ⟨b, hb⟩ := ((htend.eventually (gt_mem_nhds heps.1)).and
      (eventually_ge_atTop (0 : ℝ))).exists
    exact ⟨b, hb.2, hb.1.le⟩
  obtain ⟨lam, hlamIcc, hlam_eq⟩ := intermediate_value_Icc' hb0
    ((rzfLeakage_continuousOn hR hh₀ H_I).mono Set.Icc_subset_Ici_self)
    ⟨hble, by change eps ≤ φ 0; rw [hφ0]; exact heps.2⟩
  refine ⟨lam, ⟨hlamIcc.1, hlam_eq⟩, fun lam' ⟨hlam'0, hlam'_eq⟩ => ?_⟩
  exact (rzfLeakage_strictAntiOn_of_notMem hR hnotMem hepsPos).injOn
    hlam'0 hlamIcc.1 (hlam'_eq.trans hlam_eq.symm)

/-- Bijective correspondence between `lam ∈ [0, ∞)` and `eps ∈ (0, epsMvdr]` when
`channelMatrix h₀ hI` has injective `mulVec` and
`0 < interferenceLeakageSq hI (mvdrBeamformer R h₀)`. -/
theorem existsUnique_lambda_of_eps_mem_Ioc {R : Matrix (Fin N) (Fin N) 𝕜} (hR : R.PosDef)
    {h₀ : EuclideanSpace 𝕜 (Fin N)} {hI : Fin J → EuclideanSpace 𝕜 (Fin N)}
    (hH : Function.Injective (channelMatrix h₀ hI).mulVec)
    (hepsPos : 0 < interferenceLeakageSq hI (mvdrBeamformer R h₀)) {eps : ℝ}
    (heps : eps ∈ Set.Ioc 0 (interferenceLeakageSq hI (mvdrBeamformer R h₀))) :
    ∃! lam : ℝ, 0 ≤ lam ∧
      interferenceLeakageSq hI (rzfBeamformerOfLambda R h₀ (interferenceMatrix hI) lam) = eps := by
  have hnotMem : h₀ ∉ LinearMap.range (interferenceMatrix hI).toEuclideanLin :=
    notMem_range_of_injective_augChannelMatrix
      (by simpa only [augChannelMatrix_interferenceMatrix] using hH)
  have hepsPos' : 0 < epsMvdr R h₀ (interferenceMatrix hI) := by
    simpa only [epsMvdr_interferenceMatrix] using hepsPos
  have heps' : eps ∈ Set.Ioc 0 (epsMvdr R h₀ (interferenceMatrix hI)) := by
    simpa only [epsMvdr_interferenceMatrix] using heps
  simpa only [interferenceLeakageSq_eq_norm_sq] using
    existsUnique_lambda_of_eps_mem_Ioc_of_notMem hR hnotMem hepsPos' heps'

/-- When `0 < eps ≤ epsMvdr R h₀ H_I` and `0 < epsMvdr R h₀ H_I`, `rzfBeamformer R h₀ H_I eps`
equals `rzfBeamformerOfLambda R h₀ H_I lam` for the unique `lam ≥ 0` achieving leakage `eps`. -/
theorem rzfBeamformer_eq_of_lambda {R : Matrix (Fin N) (Fin N) 𝕜} (hR : R.PosDef)
    {h₀ : EuclideanSpace 𝕜 (Fin N)} {H_I : Matrix (Fin N) (Fin J) 𝕜}
    (hnotMem : h₀ ∉ LinearMap.range H_I.toEuclideanLin)
    (hepsPos : 0 < epsMvdr R h₀ H_I) {eps lam : ℝ} (heps0 : 0 < eps)
    (hlam0 : 0 ≤ lam)
    (hlam : ‖WithLp.toLp 2 (H_Iᴴ *ᵥ (rzfBeamformerOfLambda R h₀ H_I lam).ofLp)‖ ^ 2 = eps) :
    rzfBeamformer R h₀ H_I eps = rzfBeamformerOfLambda R h₀ H_I lam := by
  classical
  have hh₀ : h₀ ≠ 0 := fun h0 => hnotMem (h0 ▸ Submodule.zero_mem _)
  have hepsLe : eps ≤ epsMvdr R h₀ H_I := by
    rw [← hlam, epsMvdr_def, ← rzfBeamformerOfLambda_zero R h₀ H_I]
    exact rzfLeakage_antitoneOn hR hh₀ H_I le_rfl hlam0 hlam0
  have hex : ∃ l : ℝ, 0 ≤ l ∧
      ‖WithLp.toLp 2 (H_Iᴴ *ᵥ (rzfBeamformerOfLambda R h₀ H_I l).ofLp)‖ ^ 2 = eps :=
    ⟨lam, hlam0, hlam⟩
  rw [rzfBeamformer, ite_eq_right (not_le_of_gt heps0), rzfLambda, dite_eq_left hex]
  rw [(existsUnique_lambda_of_eps_mem_Ioc_of_notMem hR hnotMem hepsPos ⟨heps0, hepsLe⟩).unique
    (Classical.choose_spec hex) ⟨hlam0, hlam⟩]

/-- For `0 ≤ eps` and injective `(augChannelMatrix h₀ H_I).mulVec`, `rzfBeamformer R h₀ H_I eps`
is the unique global minimizer of the output variance over the distortionless `eps`-ball. -/
theorem rzfBeamformer_isUniqueMinOn {R : Matrix (Fin N) (Fin N) 𝕜} (hR : R.PosDef)
    {h₀ : EuclideanSpace 𝕜 (Fin N)} {H_I : Matrix (Fin N) (Fin J) 𝕜}
    (hH : Function.Injective (augChannelMatrix h₀ H_I).mulVec)
    {eps : ℝ} (heps0 : 0 ≤ eps) :
    let wStar := rzfBeamformer R h₀ H_I eps
    let S := {w ∈ DistortionlessSet h₀ | ‖WithLp.toLp 2 (H_Iᴴ *ᵥ w.ofLp)‖ ^ 2 ≤ eps}
    wStar ∈ S ∧
      IsMinOn (fun w => RCLike.re ⟪w, R.toEuclideanLin w⟫_𝕜) S wStar ∧
      ∀ w ∈ S,
        RCLike.re ⟪w, R.toEuclideanLin w⟫_𝕜 ≤ RCLike.re ⟪wStar, R.toEuclideanLin wStar⟫_𝕜 →
          w = wStar := by
  classical
  have hh₀ : h₀ ≠ 0 := ne_zero_of_injective_augChannelMatrix hH
  have hnotMem : h₀ ∉ LinearMap.range H_I.toEuclideanLin :=
    notMem_range_of_injective_augChannelMatrix hH
  rcases eq_or_lt_of_le heps0 with rfl | hepsPos
  · simpa only [rzfBeamformer_zero] using zfBeamformer_isUniqueMinOn hR hH
  · by_cases hle : eps ≤ epsMvdr R h₀ H_I
    · have hmvdrPos : 0 < epsMvdr R h₀ H_I := lt_of_lt_of_le hepsPos hle
      obtain ⟨lam, ⟨hlam0, hlamEq⟩, _⟩ :=
        existsUnique_lambda_of_eps_mem_Ioc_of_notMem hR hnotMem hmvdrPos ⟨hepsPos, hle⟩
      have heq : rzfBeamformer R h₀ H_I eps = rzfBeamformerOfLambda R h₀ H_I lam :=
        rzfBeamformer_eq_of_lambda hR hnotMem hmvdrPos hepsPos hlam0 hlamEq
      simpa only [heq] using rzfBeamformerOfLambda_isUniqueMinOn_ball hR hh₀ H_I hlam0 hlamEq
    · have hge : epsMvdr R h₀ H_I ≤ eps := le_of_not_ge hle
      have hno : ¬ ∃ lam : ℝ, 0 ≤ lam ∧
          ‖WithLp.toLp 2 (H_Iᴴ *ᵥ (rzfBeamformerOfLambda R h₀ H_I lam).ofLp)‖ ^ 2 = eps := by
        rintro ⟨lam, hlam0, hlamEq⟩
        have hant : ‖WithLp.toLp 2 (H_Iᴴ *ᵥ (rzfBeamformerOfLambda R h₀ H_I lam).ofLp)‖ ^ 2 ≤
            ‖WithLp.toLp 2 (H_Iᴴ *ᵥ (rzfBeamformerOfLambda R h₀ H_I 0).ofLp)‖ ^ 2 :=
          rzfLeakage_antitoneOn hR hh₀ H_I le_rfl hlam0 hlam0
        rw [rzfBeamformerOfLambda_zero, ← epsMvdr_def, hlamEq] at hant
        exact hle hant
      have heq : rzfBeamformer R h₀ H_I eps = mvdrBeamformer R h₀ := by
        rw [rzfBeamformer, ite_eq_right (not_le_of_gt hepsPos), rzfLambda, dite_eq_right hno,
          rzfBeamformerOfLambda_zero]
      simpa only [heq] using mvdrBeamformer_isUniqueMinOn_rzf_of_ge hR hh₀ H_I hge

section UnbiasednessAndSpan

variable {Ω : Type*} [MeasureSpace Ω]

private lemma integral_add_fn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Ω → E} (hf : Integrable f ℙ) (hg : Integrable g ℙ) :
    ∫ ω, f ω + g ω ∂ℙ = ∫ ω, f ω ∂ℙ + ∫ ω, g ω ∂ℙ :=
  integral_add hf hg

private lemma integral_finsetSum_fn' {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → Ω → E) (hf : ∀ i ∈ s, Integrable (f i) ℙ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂ℙ = ∑ i ∈ s, ∫ ω, f i ω ∂ℙ := by
  simpa only [← Finset.sum_apply] using integral_finsetSum s hf

/-- General expectation formula for a distortionless linear estimator `⟪w, y⟫_𝕜` under zero-mean
additive sensor noise: `E[⟪w, y⟫_𝕜] = E[s₀] + ∑ j, E[s_j] ⟪w, h_j⟫_𝕜`. -/
theorem expectation_linearEstimator_eq {h₀ : EuclideanSpace 𝕜 (Fin N)}
    {hI : Fin J → EuclideanSpace 𝕜 (Fin N)} {s₀ : Ω → 𝕜} {sI : Fin J → Ω → 𝕜}
    {noise : Ω → EuclideanSpace 𝕜 (Fin N)}
    (hs₀ : Integrable s₀ ℙ) (hsI : ∀ j, Integrable (sI j) ℙ) (hnoise : Integrable noise ℙ)
    (hnoiseMean : ∫ ω, noise ω ∂ℙ = 0) {w : EuclideanSpace 𝕜 (Fin N)}
    (hw : w ∈ DistortionlessSet h₀) :
    ∫ ω, ⟪w, s₀ ω • h₀ + ∑ j, sI j ω • hI j + noise ω⟫_𝕜 ∂ℙ =
      (∫ ω, s₀ ω ∂ℙ) + ∑ j, (∫ ω, sI j ω ∂ℙ) * ⟪w, hI j⟫_𝕜 := by
  have hexp : (fun ω => ⟪w, s₀ ω • h₀ + ∑ j, sI j ω • hI j + noise ω⟫_𝕜) =
      fun ω => (s₀ ω + ∑ j, sI j ω * ⟪w, hI j⟫_𝕜) + ⟪w, noise ω⟫_𝕜 := by
    ext ω
    simp only [inner_add_right, inner_sum, inner_smul_right, (mem_distortionlessSet_iff h₀ w).mp hw]
    ring
  have hI1 : Integrable (fun ω => ∑ j, sI j ω * ⟪w, hI j⟫_𝕜) ℙ :=
    integrable_finsetSum Finset.univ fun j _ => (hsI j).mul_const _
  have hI2 : Integrable (fun ω => ⟪w, noise ω⟫_𝕜) ℙ :=
    (innerSL 𝕜 w).integrable_comp hnoise
  have hnoiseInt : ∫ ω, ⟪w, noise ω⟫_𝕜 ∂ℙ = 0 := by
    change ∫ ω, (innerSL 𝕜 w) (noise ω) ∂ℙ = 0
    rw [(innerSL 𝕜 w).integral_comp_comm hnoise, hnoiseMean, map_zero]
  rw [hexp]
  calc
    ∫ ω, (s₀ ω + ∑ j, sI j ω * ⟪w, hI j⟫_𝕜) + ⟪w, noise ω⟫_𝕜 ∂ℙ
      = (∫ ω, s₀ ω + ∑ j, sI j ω * ⟪w, hI j⟫_𝕜 ∂ℙ) + ∫ ω, ⟪w, noise ω⟫_𝕜 ∂ℙ :=
          integral_add_fn (hs₀.add hI1) hI2
    _ = ((∫ ω, s₀ ω ∂ℙ) + ∫ ω, ∑ j, sI j ω * ⟪w, hI j⟫_𝕜 ∂ℙ) + 0 := by
          rw [integral_add_fn hs₀ hI1, hnoiseInt]
    _ = (∫ ω, s₀ ω ∂ℙ) + ∑ j, (∫ ω, sI j ω ∂ℙ) * ⟪w, hI j⟫_𝕜 := by
          rw [add_zero, integral_finsetSum_fn' Finset.univ (fun j ω => sI j ω * ⟪w, hI j⟫_𝕜)
            (fun j _ => (hsI j).mul_const _)]
          simp_rw [integral_mul_const]

/-- Unbiasedness of any distortionless linear estimator when all interfering sources have zero
mean. -/
theorem unbiased_of_zero_mean_interference {h₀ : EuclideanSpace 𝕜 (Fin N)}
    {hI : Fin J → EuclideanSpace 𝕜 (Fin N)} {s₀ : Ω → 𝕜} {sI : Fin J → Ω → 𝕜}
    {noise : Ω → EuclideanSpace 𝕜 (Fin N)}
    (hs₀ : Integrable s₀ ℙ) (hsI : ∀ j, Integrable (sI j) ℙ) (hnoise : Integrable noise ℙ)
    (hnoiseMean : ∫ ω, noise ω ∂ℙ = 0) (hsIMean : ∀ j, ∫ ω, sI j ω ∂ℙ = 0)
    {w : EuclideanSpace 𝕜 (Fin N)} (hw : w ∈ DistortionlessSet h₀) :
    ∫ ω, ⟪w, s₀ ω • h₀ + ∑ j, sI j ω • hI j + noise ω⟫_𝕜 ∂ℙ = ∫ ω, s₀ ω ∂ℙ := by
  rw [expectation_linearEstimator_eq hs₀ hsI hnoise hnoiseMean hw]
  simp [hsIMean]

/-- Unbiasedness of a distortionless linear estimator when every interfering source either has zero
mean or is nulled by the beamformer (`⟪w, h_j⟫_𝕜 = 0`). -/
theorem unbiased_of_nulling_nonzero_mean_interference {h₀ : EuclideanSpace 𝕜 (Fin N)}
    {hI : Fin J → EuclideanSpace 𝕜 (Fin N)} {s₀ : Ω → 𝕜} {sI : Fin J → Ω → 𝕜}
    {noise : Ω → EuclideanSpace 𝕜 (Fin N)}
    (hs₀ : Integrable s₀ ℙ) (hsI : ∀ j, Integrable (sI j) ℙ) (hnoise : Integrable noise ℙ)
    (hnoiseMean : ∫ ω, noise ω ∂ℙ = 0) {w : EuclideanSpace 𝕜 (Fin N)}
    (hw : w ∈ DistortionlessSet h₀)
    (hnull : ∀ j, ∫ ω, sI j ω ∂ℙ = 0 ∨ ⟪w, hI j⟫_𝕜 = 0) :
    ∫ ω, ⟪w, s₀ ω • h₀ + ∑ j, sI j ω • hI j + noise ω⟫_𝕜 ∂ℙ = ∫ ω, s₀ ω ∂ℙ := by
  rw [expectation_linearEstimator_eq hs₀ hsI hnoise hnoiseMean hw]
  have hsum0 : ∑ j, (∫ ω, sI j ω ∂ℙ) * ⟪w, hI j⟫_𝕜 = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases hnull j with hμ | hwj
    · rw [hμ, zero_mul]
    · rw [hwj, mul_zero]
  rw [hsum0, add_zero]

private lemma mulVec_mem_span_cols {M K : ℕ} (U : Matrix (Fin M) (Fin K) 𝕜) (z : Fin K → 𝕜) :
    WithLp.toLp 2 (U *ᵥ z) ∈
      Submodule.span 𝕜 (Set.range fun j : Fin K => WithLp.toLp 2 (U.col j)) := by
  have hsum : WithLp.toLp 2 (U *ᵥ z) =
      ∑ j : Fin K, z j • WithLp.toLp 2 (U.col j) := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma mulVec_inv_mem_span_of_eq_smul_one_add {M K : ℕ}
    {A : Matrix (Fin M) (Fin M) 𝕜} (hA : A.PosDef) {σnSq : ℝ} (hσ : σnSq ≠ 0)
    (U : Matrix (Fin M) (Fin K) 𝕜) (Ψ : Matrix (Fin K) (Fin K) 𝕜)
    (hdecomp : A = (σnSq : 𝕜) • 1 + U * Ψ * Uᴴ) (v : EuclideanSpace 𝕜 (Fin M)) :
    A⁻¹.toEuclideanLin v ∈
      Submodule.span 𝕜 ({v} ∪ Set.range fun j : Fin K => WithLp.toLp 2 (U.col j)) := by
  set x := A⁻¹.toEuclideanLin v
  have hAx : A *ᵥ x.ofLp = v.ofLp := by
    change A *ᵥ (A⁻¹ *ᵥ v.ofLp) = v.ofLp
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA.det_pos.ne'.isUnit, Matrix.one_mulVec]
  have hσK : (σnSq : 𝕜) ≠ 0 := by exact_mod_cast hσ
  have hx_eq : x = (σnSq : 𝕜)⁻¹ • v -
      (σnSq : 𝕜)⁻¹ • WithLp.toLp 2 (U *ᵥ ((Ψ * Uᴴ) *ᵥ x.ofLp)) := by
    ext i
    have hrow := congrFun hAx i
    rw [hdecomp] at hrow
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hrow
    have hassoc : (U *ᵥ ((Ψ * Uᴴ) *ᵥ x.ofLp)) i = ((U * Ψ * Uᴴ) *ᵥ x.ofLp) i := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hxi : x i = (σnSq : 𝕜)⁻¹ * (v i - (U *ᵥ ((Ψ * Uᴴ) *ᵥ x.ofLp)) i) := by
      rw [eq_inv_mul_iff_mul_eq₀ hσK, hassoc]
      linear_combination hrow
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hxi, mul_sub]
  rw [hx_eq]
  refine Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
    (Submodule.smul_mem _ _ ?_)
  exact Submodule.span_mono Set.subset_union_right
    (mulVec_mem_span_cols U ((Ψ * Uᴴ) *ᵥ x.ofLp))

private lemma span_channelMatrix_cols (m : CorrelatedSignalModel 𝕜 Ω N J) :
    Submodule.span 𝕜 (Set.range fun a : Fin (J + 1) =>
        WithLp.toLp 2 ((channelMatrix m.h₀ m.hI).col a)) =
      Submodule.span 𝕜 (insert m.h₀ (Set.range m.hI)) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ ?_ a
    · have h0 : (fun a => WithLp.toLp 2 ((channelMatrix m.h₀ m.hI).col a)) 0 = m.h₀ := by
        ext i; simp
      rw [h0]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · intro j
      have hj : (fun a => WithLp.toLp 2 ((channelMatrix m.h₀ m.hI).col a)) j.succ = m.hI j := by
        ext i; simp
      rw [hj]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro x (rfl | ⟨j, rfl⟩)
    · have h0 : WithLp.toLp 2 ((channelMatrix m.h₀ m.hI).col 0) = m.h₀ := by ext i; simp
      rw [← h0]
      exact Submodule.subset_span ⟨0, rfl⟩
    · have hj : WithLp.toLp 2 ((channelMatrix m.h₀ m.hI).col j.succ) = m.hI j := by ext i; simp
      rw [← hj]
      exact Submodule.subset_span ⟨j.succ, rfl⟩

/-- Span reduction: for any `lam ≥ 0`, `rzfBeamformerOfLambda` for `signalCovMatrix m` lies in
`Submodule.span 𝕜 (insert m.h₀ (Set.range m.hI))`. -/
theorem rzfBeamformerOfLambda_mem_span (m : CorrelatedSignalModel 𝕜 Ω N J)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    rzfBeamformerOfLambda (signalCovMatrix m) m.h₀ (interferenceMatrix m.hI) lam ∈
      Submodule.span 𝕜 (insert m.h₀ (Set.range m.hI)) := by
  rw [rzfBeamformerOfLambda_def]
  refine Submodule.smul_mem _ _ ?_
  let H := channelMatrix m.h₀ m.hI
  let Ψ : Matrix (Fin (J + 1)) (Fin (J + 1)) 𝕜 :=
    sourceCovMatrix m.σ₀Sq m.c m.cI +
      Matrix.diagonal (Fin.cases (0 : 𝕜) (fun _ => (lam : 𝕜)))
  have hdecomp : rzfRegMatrix (signalCovMatrix m) (interferenceMatrix m.hI) lam =
      (m.σnSq : 𝕜) • 1 + H * Ψ * Hᴴ := by
    ext i i'
    rw [rzfRegMatrix_def, signalCovMatrix_def]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, H, Ψ]
    rw [Fin.sum_univ_succ]
    simp only [Fin.sum_univ_succ, channelMatrix_zero, channelMatrix_succ, interferenceMatrix_apply]
    simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
    simp only [↓reduceIte, Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero, Fin.succ_inj,
      mul_zero, add_zero, ite_self, Finset.sum_const_zero]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    ring
  have hmem := mulVec_inv_mem_span_of_eq_smul_one_add
    (rzfRegMatrix_posDef (signalCovMatrix_posDef m) (interferenceMatrix m.hI) hlam)
    m.σnSq_pos.ne' H Ψ hdecomp m.h₀
  have hspan : Submodule.span 𝕜
      ({m.h₀} ∪ Set.range fun a : Fin (J + 1) => WithLp.toLp 2 (H.col a)) =
      Submodule.span 𝕜 (insert m.h₀ (Set.range m.hI)) := by
    rw [Set.singleton_union, Submodule.span_insert, span_channelMatrix_cols,
      ← Submodule.span_insert, Set.insert_eq_of_mem (Set.mem_insert _ _)]
  rwa [hspan] at hmem

/-- Span reduction: `zfBeamformer` for `signalCovMatrix m` lies in
`Submodule.span 𝕜 (insert m.h₀ (Set.range m.hI))`. -/
theorem zfBeamformer_mem_span (m : CorrelatedSignalModel 𝕜 Ω N J) :
    zfBeamformer (signalCovMatrix m) m.h₀ (interferenceMatrix m.hI) ∈
      Submodule.span 𝕜 (insert m.h₀ (Set.range m.hI)) := by
  rw [zfBeamformer_def]
  simp only [augChannelMatrix_interferenceMatrix]
  let H := channelMatrix m.h₀ m.hI
  let c₀ : Fin (J + 1) → 𝕜 := Fin.cases 1 (fun _ => 0)
  let u : Fin (J + 1) → 𝕜 := (Hᴴ * (signalCovMatrix m)⁻¹ * H)⁻¹ *ᵥ c₀
  have hsum :
      WithLp.toLp 2 (((signalCovMatrix m)⁻¹ * H * (Hᴴ * (signalCovMatrix m)⁻¹ * H)⁻¹) *ᵥ c₀) =
      ∑ a : Fin (J + 1), u a •
        (signalCovMatrix m)⁻¹.toEuclideanLin (WithLp.toLp 2 (H.col a)) := by
    ext i
    simp only [u, Matrix.mulVec, dotProduct, Matrix.toLpLin_apply, WithLp.ofLp_sum,
      WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.col_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i' _ => ?_
    ring
  rw [hsum]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
  have hmem := mulVec_inv_mem_span_of_eq_smul_one_add
    (signalCovMatrix_posDef m) m.σnSq_pos.ne' H (sourceCovMatrix m.σ₀Sq m.c m.cI)
    (signalCovMatrix_def m) (WithLp.toLp 2 (H.col a))
  have hcol : WithLp.toLp 2 (H.col a) ∈ Submodule.span 𝕜 (insert m.h₀ (Set.range m.hI)) := by
    rw [← span_channelMatrix_cols]
    exact Submodule.subset_span ⟨a, rfl⟩
  have hsub : Submodule.span 𝕜
      ({WithLp.toLp 2 (H.col a)} ∪ Set.range fun b : Fin (J + 1) => WithLp.toLp 2 (H.col b)) ≤
      Submodule.span 𝕜 (insert m.h₀ (Set.range m.hI)) := by
    rw [Set.singleton_union, Submodule.span_insert, span_channelMatrix_cols]
    exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hcol) le_rfl
  exact hsub hmem

/-- Span reduction: `mmseDrBeamformer` for `distortionlessMseMatrix m.σnSq m.hI m.cI` lies in
`Submodule.span 𝕜 (insert m.h₀ (Set.range m.hI))`. -/
theorem mmseDrBeamformer_mem_span (m : CorrelatedSignalModel 𝕜 Ω N J) :
    mmseDrBeamformer (distortionlessMseMatrix m.σnSq m.hI m.cI) m.h₀ ∈
      Submodule.span 𝕜 (insert m.h₀ (Set.range m.hI)) := by
  rw [mmseDrBeamformer_def]
  refine Submodule.smul_mem _ _ ?_
  have hmem := mulVec_inv_mem_span_of_eq_smul_one_add
    (distortionlessMseMatrix_posDef m) m.σnSq_pos.ne' (interferenceMatrix m.hI) m.cIᵀ
    (distortionlessMseMatrix_def m.σnSq m.hI m.cI) m.h₀
  have hcol : ∀ j : Fin J,
      WithLp.toLp 2 ((interferenceMatrix m.hI).col j) = m.hI j := fun j => by
    ext i; simp
  have hrange : (Set.range fun j : Fin J => m.hI j) = Set.range m.hI := rfl
  simp_rw [hcol] at hmem
  rw [hrange, Set.singleton_union] at hmem
  exact hmem

end UnbiasednessAndSpan

end Beamformers

end Papers.arxiv_2109_05342
