module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abanoub M. Girgis, Jihong Park, Mehdi
   Bennis, Mérouane Debbah, "Predictive Control and Communication Co-Design via Two-Way Gaussian
   Process Regression and AoI-Aware Scheduling", arXiv:2101.11647 (v1),
   https://arxiv.org/abs/2101.11647. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11647.FeedbackActuation
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.HasLawExists
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Quadratic Lyapunov Stability, Contraction Thresholds, and Clamped Co-Design

Formalizes Sections III-A–III-B (`\label{sec3.Comm_Control_Codesign}`) and Appendices A–B
(`\label{App.lemma1}`, `\label{App.lemma2}`) of `arXiv:2101.11647v1` under standard Lean axioms.

## Source correspondence (`IEEE_TCOM_V2_JH.tex`)

- `\label{Lyapunov_fun}` (lines 350–351): `quadLyapunov`, `sqrtWeightedNormSq`,
  `sqrtWeightedNormSq_eq_quadLyapunov`, `continuous_lyapunov_discrepancy`.
- `\label{lemma_1}`, `\label{Lyapunov_Expec}`, `\label{lemm1.1b}`–`\label{lemm1.2}` (lines
  352–360, 680–690): `quadLyapunov_sub`, `integral_quadLyapunov_eq_add_trace_vecCov`,
  `lemma1_condExp_quadLyapunov`, `lemma1_integral_quadLyapunov_uncorrelated`,
  `lemma1_integral_quadLyapunov_sub`.
- `\label{Future_Lyapunov}`, `\label{eqopt1e}`, `\label{lemm2.1}`–`\label{lemm2.11}` (lines
  362–376, 699–738): `openLoopLyapunovExp`–`integral_quadLyapunov_regimeNextState`, `IsP1Feasible`.
- `\label{Stability_Constraints}`, `\label{eq32}`–`\label{eq33e}`, `\label{lemm2.4}`,
  `\label{lemm2.12}` (lines 378–398, 708–744): `paperUlThreshold`–`repairedCoupledThreshold`,
  `ulVarianceGain_sub_paperUlDenom`, `repaired_joint_contraction_iff`–
  `cesaroLimsupReal_expected_drift_dl_only_iff`, `lemma2_forward_counterexample`,
  `lemma2_converse_counterexample`, `cesaroLimsupReal_drift_converse_oscillating_counterexample`.
- `\label{eqopt2}`, `\label{eqopt1_1a}`–`\label{eqopt1_1c}` (lines 416–426):
  `cesaroLimsup_txIndicator_eq`–`isP2Feasible_repaired_of_isP1Feasible_coupled`,
  `isP1Feasible_decoupled_not_isP2Feasible_counterexample`.

## Formalization notes

1. Line 351 writes $(A^c)^\top \mathcal{Z} + \mathcal{Z} A^c = -I_D$ for Schur-stable $A^c$,
   admitting no $\mathcal{Z} \succ 0$ (`continuous_lyapunov_discrepancy`), unlike Stein's law.
2. Appendix B `\label{lemm2.2}` step (3) (lines 708, 731) omits
   $\mathrm{Tr}[((A^c)^\top \mathcal{Z} B\Phi + (B\Phi)^\top \mathcal{Z} A^c)\mathcal{J}^u]$
   (`ulVarianceGain_sub_paperUlDenom`).
3. Lemma 2 (`\label{eq32}`–`\label{eq33e}`) groups
   $\|(A^c - \zeta I)\hat{x}^u\|_{\mathcal{Z}^{1/2}}^2$ and takes Cesàro `limsup`, invalidating
   both directions (`lemma2_forward_counterexample`, `lemma2_converse_counterexample`); drift
   converse needs `hlim` (`cesaroLimsupReal_le_of_drift_nonpos`,
   `cesaroLimsupReal_drift_converse_oscillating_counterexample`), and P2 fails for decoupled P1
   (`isP1Feasible_decoupled_not_isP2Feasible_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2101_11647

open Filter Finset Matrix MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal Matrix Topology

section QuadraticLyapunov
variable {d p : Type*} [Fintype d] [Fintype p]

/-- Quadratic Lyapunov value $\mathcal{L}(x) = x^\top \mathcal{Z} x$. -/
def quadLyapunov (Z : Matrix d d ℝ) (x : d → ℝ) : ℝ := x ⬝ᵥ (Z *ᵥ x)

/-- Definitional formula for `quadLyapunov`. -/
theorem quadLyapunov_def (Z : Matrix d d ℝ) (x : d → ℝ) : quadLyapunov Z x = x ⬝ᵥ (Z *ᵥ x) := rfl

/-- Evaluation of `quadLyapunov` at the zero state vector. -/
@[simp] lemma quadLyapunov_zero (Z : Matrix d d ℝ) : quadLyapunov Z 0 = 0 := by
  simp [quadLyapunov]

/-- Evenness of `quadLyapunov` under state negation. -/
@[simp] lemma quadLyapunov_neg (Z : Matrix d d ℝ) (x : d → ℝ) :
    quadLyapunov Z (-x) = quadLyapunov Z x := by simp [quadLyapunov, Matrix.mulVec_neg]

/-- Pullback of `quadLyapunov` along matrix-vector multiplication $M y$. -/
theorem quadLyapunov_mulVec (Z : Matrix d d ℝ) (M : Matrix d p ℝ) (y : p → ℝ) :
    quadLyapunov Z (M *ᵥ y) = quadLyapunov (Mᵀ * Z * M) y := by
  rw [quadLyapunov_def, quadLyapunov_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec y Mᵀ, Matrix.vecMul_transpose]

/-- Nonnegativity of `quadLyapunov Z x` when $\mathcal{Z} \succeq 0$. -/
theorem quadLyapunov_nonneg {Z : Matrix d d ℝ} (hZ : Z.PosSemidef) (x : d → ℝ) :
    0 ≤ quadLyapunov Z x := by simpa [quadLyapunov] using hZ.dotProduct_mulVec_nonneg x

/-- Strict positivity of `quadLyapunov Z x` for nonzero $x$ and $\mathcal{Z} \succ 0$. -/
theorem quadLyapunov_pos {Z : Matrix d d ℝ} (hZ : Z.PosDef) {x : d → ℝ} (hx : x ≠ 0) :
    0 < quadLyapunov Z x := by simpa [quadLyapunov] using hZ.dotProduct_mulVec_pos hx

/-- Algebraic expansion of `quadLyapunov Z (xHat - eu)` into state, cross, and error terms. -/
theorem quadLyapunov_sub (Z : Matrix d d ℝ) (xHat eu : d → ℝ) :
    quadLyapunov Z (xHat - eu) =
      quadLyapunov Z xHat - xHat ⬝ᵥ (Z *ᵥ eu) - eu ⬝ᵥ (Z *ᵥ xHat) + quadLyapunov Z eu := by
  simp only [quadLyapunov_def, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]; ring

private lemma quadLyapunov_sub_symm_cross (Z : Matrix d d ℝ) (x y : d → ℝ) :
    quadLyapunov Z (x - y) = (quadLyapunov Z x - ((Zᵀ + Z) *ᵥ x) ⬝ᵥ y) + quadLyapunov Z y := by
  have hcross : x ⬝ᵥ (Z *ᵥ y) + y ⬝ᵥ (Z *ᵥ x) = ((Zᵀ + Z) *ᵥ x) ⬝ᵥ y := by
    rw [Matrix.add_mulVec, add_dotProduct, dotProduct_comm (Z *ᵥ x) y,
      Matrix.dotProduct_mulVec x Z, ← Matrix.mulVec_transpose]
  rw [quadLyapunov_sub]; linarith

end QuadraticLyapunov

section WeightedSqrtNorm
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {d : Type*} [Fintype d]

/-- Matrix-square-root weighted squared norm $\|\mathcal{Z}^{1/2} x\|_2^2$ via `CFC.sqrt`. -/
noncomputable def sqrtWeightedNormSq (Z : Matrix d d ℝ) (x : d → ℝ) : ℝ :=
  let _ := Classical.decEq d; ‖toLp 2 (CFC.sqrt Z *ᵥ x)‖ ^ 2

/-- Unconditional nonnegativity of `sqrtWeightedNormSq`. -/
theorem sqrtWeightedNormSq_nonneg (Z : Matrix d d ℝ) (x : d → ℝ) : 0 ≤ sqrtWeightedNormSq Z x :=
  sq_nonneg _

/-- Equality $\|\mathcal{Z}^{1/2} x\|_2^2 = x^\top \mathcal{Z} x$ for $\mathcal{Z} \succeq 0$. -/
theorem sqrtWeightedNormSq_eq_quadLyapunov {Z : Matrix d d ℝ} (hZ : Z.PosSemidef) (x : d → ℝ) :
    sqrtWeightedNormSq Z x = quadLyapunov Z x := by
  classical
  have hnorm : ‖(toLp 2 (CFC.sqrt Z *ᵥ x) : EuclideanSpace ℝ d)‖ ^ 2 =
      quadLyapunov (1 : Matrix d d ℝ) (CFC.sqrt Z *ᵥ x) := by
    simpa [quadLyapunov_def, dotProduct, sq] using
      EuclideanSpace.real_norm_sq_eq (toLp 2 (CFC.sqrt Z *ᵥ x))
  have hsq : (CFC.sqrt Z)ᵀ * 1 * CFC.sqrt Z = Z := by
    rw [Matrix.mul_one, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Z)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self Z hZ.nonneg
  change ‖toLp 2 (CFC.sqrt Z *ᵥ x)‖ ^ 2 = quadLyapunov Z x
  rw [hnorm, quadLyapunov_mulVec, hsq]

/-- Strict positivity of `sqrtWeightedNormSq Z x` for nonzero $x$ and $\mathcal{Z} \succ 0$. -/
theorem sqrtWeightedNormSq_pos {Z : Matrix d d ℝ} (hZ : Z.PosDef) {x : d → ℝ} (hx : x ≠ 0) :
    0 < sqrtWeightedNormSq Z x :=
  sqrtWeightedNormSq_eq_quadLyapunov hZ.posSemidef x ▸ quadLyapunov_pos hZ hx

end WeightedSqrtNorm

section ExpectedCurrentLyapunov
variable {Ω d : Type*} {mΩ : MeasurableSpace Ω} [Fintype d] {μ : Measure Ω}

private lemma integrable_quadLyapunov {e : Ω → d → ℝ} (he : ∀ i, MemLp (e · i) 2 μ)
    (Z : Matrix d d ℝ) : Integrable (fun ω ↦ quadLyapunov Z (e ω)) μ := by
  have hsum : (fun ω ↦ quadLyapunov Z (e ω)) = fun ω ↦ ∑ i, ∑ j, Z i j * (e ω i * e ω j) :=
    funext fun _ ↦ by
      simp only [quadLyapunov_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  exact integrable_finsetSum univ fun i _ ↦
    integrable_finsetSum univ fun j _ ↦ ((he i).integrable_mul (he j)).const_mul (Z i j)

variable [IsProbabilityMeasure μ]

private lemma integral_quadLyapunov_sub_of_uncorrelated (Z : Matrix d d ℝ) {X Y : Ω → d → ℝ}
    (hX : ∀ i, MemLp (X · i) 2 μ) (hY : ∀ i, MemLp (Y · i) 2 μ)
    (hXY : IsVecUncorrelated μ X Y) (hY0 : vecMean μ Y = 0) :
    ∫ ω, quadLyapunov Z (X ω - Y ω) ∂μ =
      (∫ ω, quadLyapunov Z (X ω) ∂μ) + (Z * vecCov μ Y).trace := by
  let S : Ω → d → ℝ := fun ω ↦ (Zᵀ + Z) *ᵥ X ω
  have hS : ∀ i, MemLp (S · i) 2 μ := memLp_mulVec (Zᵀ + Z) hX
  have hSY : IsVecUncorrelated μ S Y := isVecUncorrelated_mulVec_left hX hY hXY (Zᵀ + Z)
  have hiSY_i : ∀ i, Integrable (fun ω ↦ S ω i * Y ω i) μ := fun i ↦ (hS i).integrable_mul (hY i)
  have hiSY : Integrable (fun ω ↦ S ω ⬝ᵥ Y ω) μ := by
    simp only [dotProduct]; exact integrable_finsetSum univ fun i _ ↦ hiSY_i i
  have hcross : ∫ ω, S ω ⬝ᵥ Y ω ∂μ = 0 := by
    simp only [dotProduct]; rw [integral_finsetSum univ (fun i _ ↦ hiSY_i i)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hcov := covariance_eq_sub (hS i) (hY i)
    have hyi : ∫ ω, Y ω i ∂μ = 0 := by simpa [vecMean_apply] using congr_fun hY0 i
    rw [hSY i i] at hcov; simp only [Pi.mul_apply, hyi, mul_zero, sub_zero] at hcov
    exact hcov.symm
  have hYq : ∫ ω, quadLyapunov Z (Y ω) ∂μ = (Z * vecCov μ Y).trace := by
    simpa [quadLyapunov_def, hY0] using integral_sub_vecMean_dotProduct_mulVec Z hY
  have hX_int := integrable_quadLyapunov hX Z
  have hY_int := integrable_quadLyapunov hY Z
  have hsub_int : Integrable (fun ω ↦ quadLyapunov Z (X ω) - S ω ⬝ᵥ Y ω) μ := hX_int.sub hiSY
  calc
    ∫ ω, quadLyapunov Z (X ω - Y ω) ∂μ
        = ∫ ω, (quadLyapunov Z (X ω) - S ω ⬝ᵥ Y ω) + quadLyapunov Z (Y ω) ∂μ :=
          integral_congr_ae (Eventually.of_forall fun ω ↦ quadLyapunov_sub_symm_cross Z (X ω) (Y ω))
    _ = (∫ ω, quadLyapunov Z (X ω) - S ω ⬝ᵥ Y ω ∂μ) + ∫ ω, quadLyapunov Z (Y ω) ∂μ :=
          integral_add hsub_int hY_int
    _ = (∫ ω, quadLyapunov Z (X ω) ∂μ) - (∫ ω, S ω ⬝ᵥ Y ω ∂μ) + ∫ ω, quadLyapunov Z (Y ω) ∂μ :=
          congrArg (· + _) (integral_sub hX_int hiSY)
    _ = (∫ ω, quadLyapunov Z (X ω) ∂μ) + (Z * vecCov μ Y).trace := by rw [hcross, hYq, sub_zero]

/-- Second-moment expectation $\mathbb{E}[e^\top \mathcal{Z} e] =
(\mathbb{E}[e])^\top \mathcal{Z} (\mathbb{E}[e]) + \mathrm{Tr}(\mathcal{Z}\,\mathrm{Cov}(e))$. -/
theorem integral_quadLyapunov_eq_add_trace_vecCov (Z : Matrix d d ℝ) {e : Ω → d → ℝ}
    (he : ∀ i, MemLp (e · i) 2 μ) :
    ∫ ω, quadLyapunov Z (e ω) ∂μ = quadLyapunov Z (vecMean μ e) + (Z * vecCov μ e).trace := by
  let m : d → ℝ := vecMean μ e; let Y : Ω → d → ℝ := fun ω ↦ m - e ω
  have hY : ∀ i, MemLp (Y · i) 2 μ := fun i ↦ (memLp_const (m i)).sub (he i)
  have hY0 : vecMean μ Y = 0 := funext fun i ↦ by
    simp only [Y, vecMean_apply, Pi.sub_apply, Pi.zero_apply]
    rw [integral_sub (integrable_const (m i)) ((he i).integrable one_le_two), integral_const]
    simp [m, vecMean_apply]
  have hcov : vecCov μ Y = vecCov μ e := by
    ext i j; rw [vecCov_apply, vecCov_apply]
    change cov[(fun _ ↦ m i) - (e · i), (fun _ ↦ m j) - (e · j); μ] = _
    rw [covariance_sub_left (memLp_const _) (he i) ((memLp_const _).sub (he j)),
      covariance_const_left, zero_sub,
      covariance_sub_right (he i) (memLp_const _) (he j), covariance_const_right, zero_sub, neg_neg]
  nth_rw 1 [show e = fun ω ↦ m - Y ω from funext fun _ ↦ funext fun _ ↦ (sub_sub_self _ _).symm]
  simpa [integral_const, hcov] using integral_quadLyapunov_sub_of_uncorrelated Z
    (fun i ↦ memLp_const (m i)) hY (isVecUncorrelated_const_left m Y) hY0

/-- Zero-mean specialization $\mathbb{E}[e^\top \mathcal{Z} e] =
\mathrm{Tr}(\mathcal{Z}\,\mathrm{Cov}(e))$. -/
theorem integral_quadLyapunov_of_vecMean_eq_zero (Z : Matrix d d ℝ) {e : Ω → d → ℝ}
    (he : ∀ i, MemLp (e · i) 2 μ) (he0 : vecMean μ e = 0) :
    ∫ ω, quadLyapunov Z (e ω) ∂μ = (Z * vecCov μ e).trace := by
  rw [integral_quadLyapunov_eq_add_trace_vecCov Z he, he0, quadLyapunov_zero, zero_add]

/-- Expected current Lyapunov value $\|\hat{x}^u\|_{\mathcal{Z}^{1/2}}^2 +
\mathrm{Tr}(\mathcal{Z} \mathcal{J}^u)$. -/
noncomputable def currentLyapunovExp (Z : Matrix d d ℝ) (xHat : d → ℝ) (Ju : Matrix d d ℝ) : ℝ :=
  sqrtWeightedNormSq Z xHat + (Z * Ju).trace

/-- Almost-sure conditional expectation $\mathbb{E}[\mathcal{L}(x^u) \mid \sigma(\hat{x}^u)] =
\|\hat{x}^u\|_{\mathcal{Z}^{1/2}}^2 + \mathrm{Tr}(\mathcal{Z}\mathcal{J}^u)$ under independence of
$\hat{x}^u$ and zero-mean $L^2(\mu)$ error $e^u$ with $x^u = \hat{x}^u - e^u$ and
$\mathcal{Z} \succeq 0$. -/
theorem lemma1_condExp_quadLyapunov {Z Ju : Matrix d d ℝ} (hZ : Z.PosSemidef)
    {xu xHat eu : Ω → d → ℝ} (hxHat_meas : Measurable xHat) (heu_meas : Measurable eu)
    (hxHat : ∀ i, MemLp (xHat · i) 2 μ) (heu : ∀ i, MemLp (eu · i) 2 μ)
    (heu0 : vecMean μ eu = 0) (hJu : vecCov μ eu = Ju) (hind : xHat ⟂ᵢ[μ] eu)
    (hxu : ∀ ω, xu ω = xHat ω - eu ω) :
    μ[fun ω ↦ quadLyapunov Z (xu ω) | MeasurableSpace.comap xHat inferInstance] =ᵐ[μ]
      fun ω ↦ sqrtWeightedNormSq Z (xHat ω) + (Z * Ju).trace := by
  let f : Ω → d → ℝ := fun ω ↦ (Zᵀ + Z) *ᵥ xHat ω
  have hf_lp : ∀ i, MemLp (f · i) 2 μ := memLp_mulVec (Zᵀ + Z) hxHat
  have h1_int := integrable_quadLyapunov hxHat Z; have h3_int := integrable_quadLyapunov heu Z
  have h2_int_i : ∀ i, Integrable (fun ω ↦ f ω i * eu ω i) μ :=
    fun i ↦ (hf_lp i).integrable_mul (heu i)
  have h2_int : Integrable (fun ω ↦ f ω ⬝ᵥ eu ω) μ := by
    simp only [dotProduct]; exact integrable_finsetSum univ fun i _ ↦ h2_int_i i
  have heu_int1 : ∀ i, Integrable (eu · i) μ := fun i ↦ (heu i).integrable one_le_two
  have hei0 : ∀ i, ∫ ω, eu ω i ∂μ = 0 := fun i ↦ by simpa [vecMean_apply] using congr_fun heu0 i
  have h3_val : ∫ ω, quadLyapunov Z (eu ω) ∂μ = (Z * Ju).trace := by
    rw [integral_quadLyapunov_of_vecMean_eq_zero Z heu heu0, hJu]
  let mX := MeasurableSpace.comap xHat inferInstance
  let mE := MeasurableSpace.comap eu inferInstance
  have hx_mX : @Measurable Ω (d → ℝ) mX _ xHat := comap_measurable xHat
  have he_mE : @Measurable Ω (d → ℝ) mE _ eu := comap_measurable eu
  have hq_cont : Continuous (fun v : d → ℝ ↦ quadLyapunov Z v) := by
    simp only [quadLyapunov_def, dotProduct, Matrix.mulVec]; fun_prop
  have hf_mX : @Measurable Ω (d → ℝ) mX _ f :=
    (by fun_prop : Continuous fun v : d → ℝ ↦ (Zᵀ + Z) *ᵥ v).measurable.comp hx_mX
  have h1_ce :
      μ[fun ω ↦ quadLyapunov Z (xHat ω) | mX] = fun ω ↦ sqrtWeightedNormSq Z (xHat ω) := by
    rw [condExp_of_stronglyMeasurable hxHat_meas.comap_le
      (hq_cont.comp_stronglyMeasurable hx_mX.stronglyMeasurable) h1_int]
    exact funext fun ω ↦ (sqrtWeightedNormSq_eq_quadLyapunov hZ (xHat ω)).symm
  have h3_ce : μ[fun ω ↦ quadLyapunov Z (eu ω) | mX] =ᵐ[μ] fun _ ↦ (Z * Ju).trace :=
    (condExp_indep_eq heu_meas.comap_le hxHat_meas.comap_le
      (hq_cont.comp_stronglyMeasurable he_mE.stronglyMeasurable) hind.symm).trans
      (EventuallyEq.of_eq (funext fun _ ↦ h3_val))
  have hterm : ∀ i : d, μ[fun ω ↦ f ω i * eu ω i | mX] =ᵐ[μ] (0 : Ω → ℝ) := fun i ↦ by
    have hfi : StronglyMeasurable[mX] (f · i) :=
      ((measurable_pi_apply i).comp hf_mX).stronglyMeasurable
    have hei : StronglyMeasurable[mE] (eu · i) :=
      ((measurable_pi_apply i).comp he_mE).stronglyMeasurable
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hfi (h2_int_i i) (heu_int1 i),
      condExp_indep_eq heu_meas.comap_le hxHat_meas.comap_le hei hind.symm] with ω h1 h2
    change μ[fun ω ↦ f ω i * eu ω i | mX] ω = f ω i * μ[fun ω ↦ eu ω i | mX] ω at h1
    change μ[fun ω ↦ eu ω i | mX] ω = ∫ x, eu x i ∂μ at h2; simp [h1, h2, hei0 i]
  have h2_ce : μ[fun ω ↦ f ω ⬝ᵥ eu ω | mX] =ᵐ[μ] 0 := by
    rw [show (fun ω ↦ f ω ⬝ᵥ eu ω) = ∑ i : d, fun ω ↦ f ω i * eu ω i from
      funext fun _ ↦ by simp [dotProduct]]
    filter_upwards [condExp_finsetSum (s := univ) (fun i _ ↦ h2_int_i i) mX,
      Filter.eventually_all.mpr hterm] with ω hcs h0
    dsimp only [Pi.zero_apply] at h0 ⊢
    exact (hcs.trans (by rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun i _ ↦ h0 i))
  rw [show (fun ω ↦ quadLyapunov Z (xu ω)) =
      ((fun ω ↦ quadLyapunov Z (xHat ω)) - fun ω ↦ f ω ⬝ᵥ eu ω) + fun ω ↦ quadLyapunov Z (eu ω)
      from funext fun ω ↦ by simpa [f, hxu ω] using quadLyapunov_sub_symm_cross Z (xHat ω) (eu ω)]
  filter_upwards [condExp_add (h1_int.sub h2_int) h3_int mX, condExp_sub h1_int h2_int mX,
    h2_ce, h3_ce] with ω ha hb h2 h3
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at ha hb h2 ⊢
  rw [ha, hb, h1_ce, h2, h3]; ring

/-- Uncorrelated total-expectation identity $\mathbb{E}[\mathcal{L}(\hat{x}^u - e^u)] =
\mathbb{E}[\|\hat{x}^u\|_{\mathcal{Z}^{1/2}}^2] + \mathrm{Tr}(\mathcal{Z}\mathcal{J}^u)$. -/
theorem lemma1_integral_quadLyapunov_uncorrelated {Z Ju : Matrix d d ℝ} (hZ : Z.PosSemidef)
    {xHat eu : Ω → d → ℝ} (hxHat : ∀ i, MemLp (xHat · i) 2 μ) (heu : ∀ i, MemLp (eu · i) 2 μ)
    (heu0 : vecMean μ eu = 0) (hunc : IsVecUncorrelated μ xHat eu) (hJu : vecCov μ eu = Ju) :
    ∫ ω, quadLyapunov Z (xHat ω - eu ω) ∂μ =
      (∫ ω, sqrtWeightedNormSq Z (xHat ω) ∂μ) + (Z * Ju).trace := by
  rw [integral_quadLyapunov_sub_of_uncorrelated Z hxHat heu hunc heu0, hJu]
  exact congrArg (· + (Z * Ju).trace) (integral_congr_ae (Eventually.of_forall fun ω ↦
    (sqrtWeightedNormSq_eq_quadLyapunov hZ (xHat ω)).symm))

/-- Fixed-prediction identity $\mathbb{E}[\mathcal{L}(\hat{x}^u - e^u)] =
\|\hat{x}^u\|_{\mathcal{Z}^{1/2}}^2 + \mathrm{Tr}(\mathcal{Z}\mathcal{J}^u)$ for deterministic
$\hat{x}^u \in \mathbb{R}^d$ and zero-mean $L^2(\mu)$ error $e^u$. -/
theorem lemma1_integral_quadLyapunov_sub {Z Ju : Matrix d d ℝ} (hZ : Z.PosSemidef) (xHat : d → ℝ)
    {eu : Ω → d → ℝ} (heu : ∀ i, MemLp (eu · i) 2 μ) (heu0 : vecMean μ eu = 0)
    (hJu : vecCov μ eu = Ju) :
    ∫ ω, quadLyapunov Z (xHat - eu ω) ∂μ = sqrtWeightedNormSq Z xHat + (Z * Ju).trace := by
  simpa [integral_const] using lemma1_integral_quadLyapunov_uncorrelated hZ
    (fun i ↦ memLp_const (xHat i)) heu heu0 (isVecUncorrelated_const_left xHat eu) hJu

end ExpectedCurrentLyapunov

section FutureLyapunovAndP1
variable {Ω m d p : Type*} [MeasurableSpace Ω]

/-- Second-order zero-mean uncorrelatedness predicate for the five single-step plant, estimation,
and prediction error vectors $(e^u, v^u, e^d, v^d, w)$ on $(\Omega, \mu)$. -/
def IsStepNoiseRealization (μ : Measure Ω) (Ju Vu : Matrix d d ℝ) (Jd Vd : Matrix p p ℝ)
    (W : Matrix d d ℝ) (eu vu : Ω → d → ℝ) (ed vd : Ω → p → ℝ) (w : Ω → d → ℝ) : Prop :=
  (∀ i, MemLp (eu · i) 2 μ) ∧ (∀ i, MemLp (vu · i) 2 μ) ∧ (∀ i, MemLp (ed · i) 2 μ) ∧
  (∀ i, MemLp (vd · i) 2 μ) ∧ (∀ i, MemLp (w · i) 2 μ) ∧
  vecMean μ eu = 0 ∧ vecMean μ vu = 0 ∧ vecMean μ ed = 0 ∧ vecMean μ vd = 0 ∧ vecMean μ w = 0 ∧
  vecCov μ eu = Ju ∧ vecCov μ vu = Vu ∧ vecCov μ ed = Jd ∧ vecCov μ vd = Vd ∧ vecCov μ w = W ∧
  IsVecUncorrelated μ eu vu ∧ IsVecUncorrelated μ eu ed ∧ IsVecUncorrelated μ eu vd ∧
  IsVecUncorrelated μ eu w ∧ IsVecUncorrelated μ vu ed ∧ IsVecUncorrelated μ vu vd ∧
  IsVecUncorrelated μ vu w ∧ IsVecUncorrelated μ ed w ∧ IsVecUncorrelated μ vd w

private lemma isVecUncorrelated_sub_mulVec {q r : Type*} [Fintype q] {μ : Measure Ω}
    [IsFiniteMeasure μ] (U : Ω → d → ℝ) (N : Matrix d q ℝ) (e : Ω → q → ℝ) (v : Ω → r → ℝ)
    (hU : ∀ i, MemLp (U · i) 2 μ) (he : ∀ i, MemLp (e · i) 2 μ) (hv : ∀ i, MemLp (v · i) 2 μ)
    (hUv : IsVecUncorrelated μ U v) (hev : IsVecUncorrelated μ e v) :
    IsVecUncorrelated μ (fun ω ↦ U ω - N *ᵥ e ω) v := by
  rw [show (fun ω ↦ U ω - N *ᵥ e ω) = U + fun ω ↦ -(N *ᵥ e ω) from
    funext fun _ ↦ sub_eq_add_neg _ _]
  exact isVecUncorrelated_add_left hU (fun i ↦ (memLp_mulVec N he i).neg) hv hUv
    (isVecUncorrelated_neg_left (isVecUncorrelated_mulVec_left he hv hev N))

variable [Fintype d] [Fintype p]

/-- Closed-form open-loop expected future Lyapunov value. -/
noncomputable def openLoopLyapunovExp (A : Matrix d d ℝ) (B : Matrix d p ℝ) (Φ : Matrix p d ℝ)
    (Z : Matrix d d ℝ) (xHat : d → ℝ) (Ju : Matrix d d ℝ) (Jd : Matrix p p ℝ)
    (W : Matrix d d ℝ) : ℝ :=
  sqrtWeightedNormSq Z (closedLoopMatrix A B Φ *ᵥ xHat) +
    (Aᵀ * Z * A * Ju).trace + (Bᵀ * Z * B * Jd).trace + (Z * W).trace

/-- Uplink Lyapunov variance reduction achieved by switching $\xi^u$ from $0$ to $1$. -/
def ulVarianceGain (A : Matrix d d ℝ) (B : Matrix d p ℝ) (Φ : Matrix p d ℝ)
    (Z Ju Vu : Matrix d d ℝ) : ℝ :=
  ((Aᵀ * Z * A - (closedLoopMatrix A B Φ)ᵀ * Z * closedLoopMatrix A B Φ) * Ju).trace -
    ((B * Φ)ᵀ * Z * (B * Φ) * Vu).trace

/-- Downlink Lyapunov variance reduction achieved by switching $\xi^d$ from $0$ to $1$. -/
def dlVarianceGain (B : Matrix d p ℝ) (Z : Matrix d d ℝ) (Jd Vd : Matrix p p ℝ) : ℝ :=
  (Bᵀ * Z * B * (Jd - Vd)).trace

section RegimeIntegrals
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Matrix d d ℝ} {B : Matrix d p ℝ}
  {Φ : Matrix p d ℝ} {Z : Matrix d d ℝ} {Ju Vu W : Matrix d d ℝ} {Jd Vd : Matrix p p ℝ}
  {eu vu w : Ω → d → ℝ} {ed vd : Ω → p → ℝ}

private lemma integral_quadLyapunov_sub_mulVec {q : Type*} [Fintype q] (Z : Matrix d d ℝ)
    (M : Matrix d q ℝ) (X : Ω → d → ℝ) (e : Ω → q → ℝ) (hX : ∀ i, MemLp (X · i) 2 μ)
    (he : ∀ i, MemLp (e · i) 2 μ) (hXe : IsVecUncorrelated μ X e) (he0 : vecMean μ e = 0) :
    ∫ ω, quadLyapunov Z (X ω - M *ᵥ e ω) ∂μ =
      (∫ ω, quadLyapunov Z (X ω) ∂μ) + (Mᵀ * Z * M * vecCov μ e).trace := by
  have hY0 : vecMean μ (fun ω ↦ M *ᵥ e ω) = 0 := by
    rw [vecMean_mulVec M fun i ↦ (he i).integrable one_le_two, he0, Matrix.mulVec_zero]
  rw [integral_quadLyapunov_sub_of_uncorrelated Z hX (memLp_mulVec M he)
      (isVecUncorrelated_mulVec_right hX he hXe M) hY0, vecCov_mulVec M he,
    Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc, Matrix.trace_mul_comm]

private lemma integral_quadLyapunov_four_errors (hZ : Z.PosSemidef) (c : d → ℝ)
    (M₁ M₂ : Matrix d d ℝ) (M₃ : Matrix d p ℝ) {u₁ u₂ : Ω → d → ℝ} {u₃ : Ω → p → ℝ}
    (hu₁ : ∀ i, MemLp (u₁ · i) 2 μ) (hu₂ : ∀ i, MemLp (u₂ · i) 2 μ)
    (hu₃ : ∀ i, MemLp (u₃ · i) 2 μ) (hw : ∀ i, MemLp (w · i) 2 μ) (hu₁0 : vecMean μ u₁ = 0)
    (hu₂0 : vecMean μ u₂ = 0) (hu₃0 : vecMean μ u₃ = 0) (hw0 : vecMean μ w = 0)
    (h12 : IsVecUncorrelated μ u₁ u₂) (h13 : IsVecUncorrelated μ u₁ u₃)
    (h1w : IsVecUncorrelated μ u₁ w) (h23 : IsVecUncorrelated μ u₂ u₃)
    (h2w : IsVecUncorrelated μ u₂ w) (h3w : IsVecUncorrelated μ u₃ w) :
    ∫ ω, quadLyapunov Z (c - M₁ *ᵥ u₁ ω - M₂ *ᵥ u₂ ω - M₃ *ᵥ u₃ ω + w ω) ∂μ =
      sqrtWeightedNormSq Z c + (M₁ᵀ * Z * M₁ * vecCov μ u₁).trace +
        (M₂ᵀ * Z * M₂ * vecCov μ u₂).trace + (M₃ᵀ * Z * M₃ * vecCov μ u₃).trace +
        (Z * vecCov μ w).trace := by
  let s₀ : Ω → d → ℝ := fun _ ↦ c; let s₁ : Ω → d → ℝ := fun ω ↦ s₀ ω - M₁ *ᵥ u₁ ω
  let s₂ : Ω → d → ℝ := fun ω ↦ s₁ ω - M₂ *ᵥ u₂ ω; let s₃ : Ω → d → ℝ := fun ω ↦ s₂ ω - M₃ *ᵥ u₃ ω
  have hs₀ : ∀ i, MemLp (s₀ · i) 2 μ := fun i ↦ memLp_const (c i)
  have hs₁ : ∀ i, MemLp (s₁ · i) 2 μ := fun i ↦ (hs₀ i).sub (memLp_mulVec M₁ hu₁ i)
  have hs₂ : ∀ i, MemLp (s₂ · i) 2 μ := fun i ↦ (hs₁ i).sub (memLp_mulVec M₂ hu₂ i)
  have hs₃ : ∀ i, MemLp (s₃ · i) 2 μ := fun i ↦ (hs₂ i).sub (memLp_mulVec M₃ hu₃ i)
  let nw : Ω → d → ℝ := fun ω ↦ -w ω
  have hnw : ∀ i, MemLp (nw · i) 2 μ := fun i ↦ (hw i).neg
  have hw_neg0 : vecMean μ nw = 0 := funext fun i ↦ by
    have hi : ∫ ω, w ω i ∂μ = 0 := by simpa [vecMean_apply] using congr_fun hw0 i
    simp [nw, vecMean_apply, integral_neg, hi]
  have hw_cov : vecCov μ nw = vecCov μ w := by ext i j; simp [nw, vecCov_apply]
  have hstep_eq : (fun ω ↦ quadLyapunov Z (c - M₁ *ᵥ u₁ ω - M₂ *ᵥ u₂ ω - M₃ *ᵥ u₃ ω + w ω)) =
      fun ω ↦ quadLyapunov Z (s₃ ω - nw ω) :=
    funext fun ω ↦ congrArg (quadLyapunov Z) (sub_neg_eq_add (s₃ ω) (w ω)).symm
  rw [hstep_eq,
    integral_quadLyapunov_sub_of_uncorrelated Z hs₃ hnw
      (isVecUncorrelated_neg_right (isVecUncorrelated_sub_mulVec s₂ M₃ u₃ w hs₂ hu₃ hw
        (isVecUncorrelated_sub_mulVec s₁ M₂ u₂ w hs₁ hu₂ hw (isVecUncorrelated_sub_mulVec s₀ M₁ u₁
          w hs₀ hu₁ hw (isVecUncorrelated_const_left c w) h1w) h2w) h3w)) hw_neg0, hw_cov,
    integral_quadLyapunov_sub_mulVec Z M₃ s₂ u₃ hs₂ hu₃ (isVecUncorrelated_sub_mulVec s₁ M₂ u₂ u₃
      hs₁ hu₂ hu₃ (isVecUncorrelated_sub_mulVec s₀ M₁ u₁ u₃ hs₀ hu₁ hu₃
        (isVecUncorrelated_const_left c u₃) h13) h23) hu₃0,
    integral_quadLyapunov_sub_mulVec Z M₂ s₁ u₂ hs₁ hu₂ (isVecUncorrelated_sub_mulVec s₀ M₁ u₁ u₂
      hs₀ hu₁ hu₂ (isVecUncorrelated_const_left c u₂) h12) hu₂0,
    integral_quadLyapunov_sub_mulVec Z M₁ s₀ u₁ hs₀ hu₁ (isVecUncorrelated_const_left c u₁) hu₁0]
  dsimp only [s₀]
  rw [integral_const, show μ.real Set.univ = 1 by simp, one_smul,
    sqrtWeightedNormSq_eq_quadLyapunov hZ c]

/-- Exact expected future Lyapunov value in the open-loop regime ($\xi^u = 0, \xi^d = 0$). -/
theorem integral_quadLyapunov_openLoopNextState (hZ : Z.PosSemidef) (xHat : d → ℝ)
    (heu : ∀ i, MemLp (eu · i) 2 μ) (hed : ∀ i, MemLp (ed · i) 2 μ) (hw : ∀ i, MemLp (w · i) 2 μ)
    (heu0 : vecMean μ eu = 0) (hed0 : vecMean μ ed = 0) (hw0 : vecMean μ w = 0)
    (hJu : vecCov μ eu = Ju) (hJd : vecCov μ ed = Jd) (hW : vecCov μ w = W)
    (heued : IsVecUncorrelated μ eu ed) (heuw : IsVecUncorrelated μ eu w)
    (hedw : IsVecUncorrelated μ ed w) :
    ∫ ω, quadLyapunov Z (openLoopNextState A B Φ (xHat - eu ω) xHat (ed ω) (w ω)) ∂μ =
      openLoopLyapunovExp A B Φ Z xHat Ju Jd W := by
  simp_rw [show ∀ ω, openLoopNextState A B Φ (xHat - eu ω) xHat (ed ω) (w ω) =
      closedLoopMatrix A B Φ *ᵥ xHat - A *ᵥ eu ω - 0 *ᵥ (0 : d → ℝ) - B *ᵥ ed ω + w ω
      from fun _ ↦ by simp [openLoopNextState_eq_error_decomp]]
  simpa [openLoopLyapunovExp, hJu, hJd, hW] using
    integral_quadLyapunov_four_errors hZ (closedLoopMatrix A B Φ *ᵥ xHat) A 0 B heu
      (fun _ ↦ memLp_const 0) hed hw heu0 (by ext i; simp [vecMean_apply]) hed0 hw0
      (isVecUncorrelated_const_right eu 0) heued heuw (isVecUncorrelated_const_left 0 ed)
      (isVecUncorrelated_const_left 0 w) hedw

/-- Exact expected future Lyapunov value in the sensing-loop regime ($\xi^u = 1, \xi^d = 0$). -/
theorem integral_quadLyapunov_sensingLoopNextState (hZ : Z.PosSemidef) (xHat : d → ℝ)
    (heu : ∀ i, MemLp (eu · i) 2 μ) (hvu : ∀ i, MemLp (vu · i) 2 μ) (hed : ∀ i, MemLp (ed · i) 2 μ)
    (hw : ∀ i, MemLp (w · i) 2 μ) (heu0 : vecMean μ eu = 0) (hvu0 : vecMean μ vu = 0)
    (hed0 : vecMean μ ed = 0) (hw0 : vecMean μ w = 0) (hJu : vecCov μ eu = Ju)
    (hVu : vecCov μ vu = Vu) (hJd : vecCov μ ed = Jd) (hW : vecCov μ w = W)
    (heuvu : IsVecUncorrelated μ eu vu) (heued : IsVecUncorrelated μ eu ed)
    (heuw : IsVecUncorrelated μ eu w) (hvued : IsVecUncorrelated μ vu ed)
    (hvuw : IsVecUncorrelated μ vu w) (hedw : IsVecUncorrelated μ ed w) :
    ∫ ω, quadLyapunov Z
        (sensingLoopNextState A B Φ (xHat - eu ω) (xHat - eu ω + vu ω) (ed ω) (w ω)) ∂μ =
      sqrtWeightedNormSq Z (closedLoopMatrix A B Φ *ᵥ xHat) +
        ((closedLoopMatrix A B Φ)ᵀ * Z * closedLoopMatrix A B Φ * Ju).trace +
        ((B * Φ)ᵀ * Z * (B * Φ) * Vu).trace + (Bᵀ * Z * B * Jd).trace + (Z * W).trace := by
  simp_rw [sensingLoopNextState_eq_error_decomp]
  simpa [hJu, hVu, hJd, hW] using integral_quadLyapunov_four_errors hZ
    (closedLoopMatrix A B Φ *ᵥ xHat) (closedLoopMatrix A B Φ) (B * Φ) B
    heu hvu hed hw heu0 hvu0 hed0 hw0 heuvu heued heuw hvued hvuw hedw

/-- Exact expected future Lyapunov value in the actuating-loop regime ($\xi^u = 0, \xi^d = 1$). -/
theorem integral_quadLyapunov_actuatingLoopNextState (hZ : Z.PosSemidef) (xHat : d → ℝ)
    (heu : ∀ i, MemLp (eu · i) 2 μ) (hvd : ∀ i, MemLp (vd · i) 2 μ) (hw : ∀ i, MemLp (w · i) 2 μ)
    (heu0 : vecMean μ eu = 0) (hvd0 : vecMean μ vd = 0) (hw0 : vecMean μ w = 0)
    (hJu : vecCov μ eu = Ju) (hVd : vecCov μ vd = Vd) (hW : vecCov μ w = W)
    (heuvd : IsVecUncorrelated μ eu vd) (heuw : IsVecUncorrelated μ eu w)
    (hvdw : IsVecUncorrelated μ vd w) :
    ∫ ω, quadLyapunov Z (actuatingLoopNextState A B Φ (xHat - eu ω) xHat (vd ω) (w ω)) ∂μ =
      sqrtWeightedNormSq Z (closedLoopMatrix A B Φ *ᵥ xHat) +
        (Aᵀ * Z * A * Ju).trace + (Bᵀ * Z * B * Vd).trace + (Z * W).trace :=
  integral_quadLyapunov_openLoopNextState hZ xHat heu hvd hw heu0 hvd0 hw0 hJu hVd hW
    heuvd heuw hvdw

/-- Exact expected future Lyapunov value in the closed-loop regime ($\xi^u = 1, \xi^d = 1$). -/
theorem integral_quadLyapunov_closedLoopNextState (hZ : Z.PosSemidef) (xHat : d → ℝ)
    (heu : ∀ i, MemLp (eu · i) 2 μ) (hvu : ∀ i, MemLp (vu · i) 2 μ) (hvd : ∀ i, MemLp (vd · i) 2 μ)
    (hw : ∀ i, MemLp (w · i) 2 μ) (heu0 : vecMean μ eu = 0) (hvu0 : vecMean μ vu = 0)
    (hvd0 : vecMean μ vd = 0) (hw0 : vecMean μ w = 0) (hJu : vecCov μ eu = Ju)
    (hVu : vecCov μ vu = Vu) (hVd : vecCov μ vd = Vd) (hW : vecCov μ w = W)
    (heuvu : IsVecUncorrelated μ eu vu) (heuvd : IsVecUncorrelated μ eu vd)
    (heuw : IsVecUncorrelated μ eu w) (hvuvd : IsVecUncorrelated μ vu vd)
    (hvuw : IsVecUncorrelated μ vu w) (hvdw : IsVecUncorrelated μ vd w) :
    ∫ ω, quadLyapunov Z
        (closedLoopNextState A B Φ (xHat - eu ω) (xHat - eu ω + vu ω) (vd ω) (w ω)) ∂μ =
      sqrtWeightedNormSq Z (closedLoopMatrix A B Φ *ᵥ xHat) +
        ((closedLoopMatrix A B Φ)ᵀ * Z * closedLoopMatrix A B Φ * Ju).trace +
        ((B * Φ)ᵀ * Z * (B * Φ) * Vu).trace + (Bᵀ * Z * B * Vd).trace + (Z * W).trace :=
  integral_quadLyapunov_sensingLoopNextState hZ xHat heu hvu hvd hw heu0 hvu0 hvd0 hw0
    hJu hVu hVd hW heuvu heuvd heuw hvuvd hvuw hvdw

/-- Exact two-way bilinear identity for the expected future Lyapunov value across
$(\xi^u, \xi^d) \in \{0, 1\}^2$. -/
theorem integral_quadLyapunov_regimeNextState (hZ : Z.PosSemidef) {ξu ξd : ℝ}
    (hξu : ξu = 0 ∨ ξu = 1) (hξd : ξd = 0 ∨ ξd = 1) (xHat : d → ℝ)
    (hNoise : IsStepNoiseRealization μ Ju Vu Jd Vd W eu vu ed vd w) :
    ∫ ω, quadLyapunov Z (regimeNextState A B Φ ξu ξd (xHat - eu ω) (xHat - eu ω + vu ω) xHat
        (vd ω) (ed ω) (w ω)) ∂μ =
      openLoopLyapunovExp A B Φ Z xHat Ju Jd W -
        ξu * ulVarianceGain A B Φ Z Ju Vu - ξd * dlVarianceGain B Z Jd Vd := by
  rcases hNoise with ⟨heu, hvu, hed, hvd, hw, heu0, hvu0, hed0, hvd0, hw0,
    hJu, hVu, hJd, hVd, hW, heuvu, heued, heuvd, heuw, hvued, hvuvd, hvuw, hedw, hvdw⟩
  rcases hξu with rfl | rfl <;> rcases hξd with rfl | rfl
  · simpa using integral_quadLyapunov_openLoopNextState hZ xHat heu hed hw heu0 hed0 hw0
      hJu hJd hW heued heuw hedw
  · simp only [regimeNextState_zero_one, zero_mul, one_mul, sub_zero]
    rw [integral_quadLyapunov_actuatingLoopNextState hZ xHat heu hvd hw heu0 hvd0 hw0
      hJu hVd hW heuvd heuw hvdw, openLoopLyapunovExp, dlVarianceGain, Matrix.mul_sub,
      Matrix.trace_sub]; ring
  · simp only [regimeNextState_one_zero, one_mul, zero_mul, sub_zero]
    rw [integral_quadLyapunov_sensingLoopNextState hZ xHat heu hvu hed hw heu0 hvu0 hed0 hw0
      hJu hVu hJd hW heuvu heued heuw hvued hvuw hedw, openLoopLyapunovExp, ulVarianceGain,
      Matrix.sub_mul, Matrix.trace_sub]; ring
  · simp only [regimeNextState_one_one, one_mul]
    rw [integral_quadLyapunov_closedLoopNextState hZ xHat heu hvu hvd hw heu0 hvu0 hvd0 hw0
      hJu hVu hVd hW heuvu heuvd heuw hvuvd hvuw hvdw, openLoopLyapunovExp, ulVarianceGain,
      dlVarianceGain, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]; ring

end RegimeIntegrals

/-- Feasibility of scheduling and transmit-power trajectories for per-step Lyapunov contraction
across $1$-indexed epochs $k + 1$. -/
def IsP1Feasible [Fintype m] (A : m → Matrix d d ℝ) (B : m → Matrix d p ℝ)
    (Φ : m → Matrix p d ℝ) (Z : m → Matrix d d ℝ) (ζ : m → ℝ) (PuMax PdMax snrThU snrThD N₀ : ℝ)
    (Hu : m → ℕ → Matrix d d ℝ) (Hd : m → ℕ → Matrix p p ℝ) (xHat : m → ℕ → d → ℝ)
    (Ju Vu : m → ℕ → Matrix d d ℝ) (Jd Vd : m → ℕ → Matrix p p ℝ) (W : m → Matrix d d ℝ)
    (αu αd Pu Pd : m → ℕ → ℝ) : Prop :=
  (∀ i k, 0 ≤ Pu i (k + 1) ∧ Pu i (k + 1) ≤ PuMax) ∧
  (∀ i k, 0 ≤ Pd i (k + 1) ∧ Pd i (k + 1) ≤ PdMax) ∧
  (∀ i k, snrThU ≤ channelSNR (Pu i (k + 1)) (Hu i (k + 1)) N₀) ∧
  (∀ i k, snrThD ≤ channelSNR (Pd i (k + 1)) (Hd i (k + 1)) N₀) ∧
  (∀ k, IsBinarySchedule (αu · (k + 1))) ∧ (∀ k, IsAtMostOneScheduled (αu · (k + 1))) ∧
  (∀ k, IsBinarySchedule (αd · (k + 1))) ∧ (∀ k, IsAtMostOneScheduled (αd · (k + 1))) ∧
  ∀ i k, openLoopLyapunovExp (A i) (B i) (Φ i) (Z i) (xHat i (k + 1)) (Ju i (k + 1))
      (Jd i (k + 1)) (W i) -
    txIndicator (αu i (k + 1)) (channelSNR (Pu i (k + 1)) (Hu i (k + 1)) N₀) snrThU *
      ulVarianceGain (A i) (B i) (Φ i) (Z i) (Ju i (k + 1)) (Vu i (k + 1)) -
    txIndicator (αd i (k + 1)) (channelSNR (Pd i (k + 1)) (Hd i (k + 1)) N₀) snrThD *
      dlVarianceGain (B i) (Z i) (Jd i (k + 1)) (Vd i (k + 1)) ≤
    ζ i * currentLyapunovExp (Z i) (xHat i (k + 1)) (Ju i (k + 1))

end FutureLyapunovAndP1

section ThresholdDefs
variable {d p : Type*} [Fintype d] [Fintype p]
variable (A : Matrix d d ℝ) (B : Matrix d p ℝ) (Φ : Matrix p d ℝ) (Z : Matrix d d ℝ)

/-- Grouped-prediction stability numerator with
$\|(A^c - \zeta I)\hat{x}^u\|_{\mathcal{Z}^{1/2}}^2$. -/
noncomputable def paperStabilityNumerator [DecidableEq d] (ζ : ℝ) (xHat : d → ℝ)
    (Ju : Matrix d d ℝ) (Jd : Matrix p p ℝ) (W : Matrix d d ℝ) : ℝ :=
  sqrtWeightedNormSq Z ((closedLoopMatrix A B Φ - ζ • 1) *ᵥ xHat) +
    ((Aᵀ * Z * A - ζ • Z) * Ju).trace + (Bᵀ * Z * B * Jd).trace + (Z * W).trace

/-- Feedback-gain uplink trace difference
$\mathrm{Tr}((B\Phi)^\top \mathcal{Z} B\Phi \mathcal{J}^u) -
\mathrm{Tr}((B\Phi)^\top \mathcal{Z} B\Phi V^u)$. -/
def paperUlDenom (Ju Vu : Matrix d d ℝ) : ℝ :=
  ((B * Φ)ᵀ * Z * (B * Φ) * Ju).trace - ((B * Φ)ᵀ * Z * (B * Φ) * Vu).trace

/-- Input-gain downlink trace difference
$\mathrm{Tr}(B^\top \mathcal{Z} B \mathcal{J}^d) - \mathrm{Tr}(B^\top \mathcal{Z} B V^d)$. -/
def paperDlDenom (Jd Vd : Matrix p p ℝ) : ℝ :=
  (Bᵀ * Z * B * Jd).trace - (Bᵀ * Z * B * Vd).trace

/-- Exact agreement between `paperDlDenom` and `dlVarianceGain`. -/
theorem paperDlDenom_eq_dlVarianceGain (Jd Vd : Matrix p p ℝ) :
    paperDlDenom B Z Jd Vd = dlVarianceGain B Z Jd Vd := by
  rw [paperDlDenom, dlVarianceGain, Matrix.mul_sub, Matrix.trace_sub]

/-- Grouped-numerator uplink threshold ratio `paperStabilityNumerator / paperUlDenom`. -/
noncomputable def paperUlThreshold [DecidableEq d] (ζ : ℝ) (xHat : d → ℝ) (Ju Vu : Matrix d d ℝ)
    (Jd : Matrix p p ℝ) (W : Matrix d d ℝ) : ℝ :=
  paperStabilityNumerator A B Φ Z ζ xHat Ju Jd W / paperUlDenom B Φ Z Ju Vu

/-- Grouped-numerator downlink threshold ratio `paperStabilityNumerator / paperDlDenom`. -/
noncomputable def paperDlThreshold [DecidableEq d] (ζ : ℝ) (xHat : d → ℝ) (Ju : Matrix d d ℝ)
    (Jd Vd : Matrix p p ℝ) (W : Matrix d d ℝ) : ℝ :=
  paperStabilityNumerator A B Φ Z ζ xHat Ju Jd W / paperDlDenom B Z Jd Vd

/-- Grouped-numerator coupled threshold ratio
`paperStabilityNumerator / (paperUlDenom + paperDlDenom)`. -/
noncomputable def paperCoupledThreshold [DecidableEq d] (ζ : ℝ) (xHat : d → ℝ)
    (Ju Vu : Matrix d d ℝ) (Jd Vd : Matrix p p ℝ) (W : Matrix d d ℝ) : ℝ :=
  paperStabilityNumerator A B Φ Z ζ xHat Ju Jd W /
    (paperUlDenom B Φ Z Ju Vu + paperDlDenom B Z Jd Vd)

/-- Exact open-loop Lyapunov drift numerator with
$\|A^c \hat{x}^u\|_{\mathcal{Z}^{1/2}}^2 - \zeta \|\hat{x}^u\|_{\mathcal{Z}^{1/2}}^2$. -/
noncomputable def repairedStabilityNumerator (ζ : ℝ) (xHat : d → ℝ) (Ju : Matrix d d ℝ)
    (Jd : Matrix p p ℝ) (W : Matrix d d ℝ) : ℝ :=
  (sqrtWeightedNormSq Z (closedLoopMatrix A B Φ *ᵥ xHat) - ζ * sqrtWeightedNormSq Z xHat) +
    ((Aᵀ * Z * A - ζ • Z) * Ju).trace + (Bᵀ * Z * B * Jd).trace + (Z * W).trace

/-- Definitional formula for `repairedStabilityNumerator`. -/
theorem repairedStabilityNumerator_def (ζ : ℝ) (xHat : d → ℝ) (Ju : Matrix d d ℝ)
    (Jd : Matrix p p ℝ) (W : Matrix d d ℝ) :
    repairedStabilityNumerator A B Φ Z ζ xHat Ju Jd W =
      (sqrtWeightedNormSq Z (closedLoopMatrix A B Φ *ᵥ xHat) - ζ * sqrtWeightedNormSq Z xHat) +
        ((Aᵀ * Z * A - ζ • Z) * Ju).trace + (Bᵀ * Z * B * Jd).trace + (Z * W).trace := rfl

/-- Identification of `repairedStabilityNumerator` with `openLoopLyapunovExp -
ζ * currentLyapunovExp`. -/
theorem openLoopLyapunovExp_sub_eq_repairedStabilityNumerator (ζ : ℝ) (xHat : d → ℝ)
    (Ju : Matrix d d ℝ) (Jd : Matrix p p ℝ) (W : Matrix d d ℝ) :
    openLoopLyapunovExp A B Φ Z xHat Ju Jd W - ζ * currentLyapunovExp Z xHat Ju =
      repairedStabilityNumerator A B Φ Z ζ xHat Ju Jd W := by
  rw [openLoopLyapunovExp, currentLyapunovExp, repairedStabilityNumerator,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]; ring

/-- Repaired decoupled uplink transmission threshold. -/
noncomputable def repairedUlThreshold (ζ : ℝ) (xHat : d → ℝ) (Ju Vu : Matrix d d ℝ)
    (Jd : Matrix p p ℝ) (W : Matrix d d ℝ) : ℝ :=
  repairedStabilityNumerator A B Φ Z ζ xHat Ju Jd W / ulVarianceGain A B Φ Z Ju Vu

/-- Repaired decoupled downlink transmission threshold. -/
noncomputable def repairedDlThreshold (ζ : ℝ) (xHat : d → ℝ) (Ju : Matrix d d ℝ)
    (Jd Vd : Matrix p p ℝ) (W : Matrix d d ℝ) : ℝ :=
  repairedStabilityNumerator A B Φ Z ζ xHat Ju Jd W / dlVarianceGain B Z Jd Vd

/-- Repaired coupled uplink-downlink transmission threshold. -/
noncomputable def repairedCoupledThreshold (ζ : ℝ) (xHat : d → ℝ) (Ju Vu : Matrix d d ℝ)
    (Jd Vd : Matrix p p ℝ) (W : Matrix d d ℝ) : ℝ :=
  repairedStabilityNumerator A B Φ Z ζ xHat Ju Jd W /
    (ulVarianceGain A B Φ Z Ju Vu + dlVarianceGain B Z Jd Vd)

/-- Cross-term trace identity isolating `ulVarianceGain - paperUlDenom`. -/
theorem ulVarianceGain_sub_paperUlDenom (Ju Vu : Matrix d d ℝ) :
    ulVarianceGain A B Φ Z Ju Vu - paperUlDenom B Φ Z Ju Vu =
      (((closedLoopMatrix A B Φ)ᵀ * Z * (B * Φ) +
        (B * Φ)ᵀ * Z * closedLoopMatrix A B Φ) * Ju).trace := by
  set Ac := closedLoopMatrix A B Φ
  have hmat : (Aᵀ * Z * A - Acᵀ * Z * Ac) - (B * Φ)ᵀ * Z * (B * Φ) =
      Acᵀ * Z * (B * Φ) + (B * Φ)ᵀ * Z * Ac := by
    rw [(closedLoopMatrix_add_mul A B Φ).symm, Matrix.transpose_add, Matrix.add_mul,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
  have htr : ((Aᵀ * Z * A - Acᵀ * Z * Ac) * Ju).trace - ((B * Φ)ᵀ * Z * (B * Φ) * Ju).trace =
      ((Acᵀ * Z * (B * Φ) + (B * Φ)ᵀ * Z * Ac) * Ju).trace := by
    rw [← Matrix.trace_sub, ← Matrix.sub_mul, hmat]
  rw [ulVarianceGain, paperUlDenom]; linarith

end ThresholdDefs

section ContractionAndP2
variable {Ω m d p : Type*} [MeasurableSpace Ω] [Fintype d] [Fintype p]

section StepAndDriftContraction
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Matrix d d ℝ} {B : Matrix d p ℝ}
  {Φ : Matrix p d ℝ} {Z : Matrix d d ℝ} {Ju Vu W : Matrix d d ℝ} {Jd Vd : Matrix p p ℝ}
  {eu vu w : Ω → d → ℝ} {ed vd : Ω → p → ℝ}

/-- Repaired joint per-step contraction equivalence on $(\xi^u, \xi^d) \in \{0, 1\}^2$. -/
theorem repaired_joint_contraction_iff (hZ : Z.PosSemidef) (ζ : ℝ) {ξu ξd : ℝ}
    (hξu : ξu = 0 ∨ ξu = 1) (hξd : ξd = 0 ∨ ξd = 1) (xHat : d → ℝ)
    (hNoise : IsStepNoiseRealization μ Ju Vu Jd Vd W eu vu ed vd w) :
    (∫ ω, quadLyapunov Z (regimeNextState A B Φ ξu ξd (xHat - eu ω) (xHat - eu ω + vu ω) xHat
        (vd ω) (ed ω) (w ω)) ∂μ ≤ ζ * ∫ ω, quadLyapunov Z (xHat - eu ω) ∂μ) ↔
    repairedStabilityNumerator A B Φ Z ζ xHat Ju Jd W ≤
      ξu * ulVarianceGain A B Φ Z Ju Vu + ξd * dlVarianceGain B Z Jd Vd := by
  obtain ⟨heu0, _, _, _, _, hJu, -⟩ := hNoise.2.2.2.2.2
  rw [integral_quadLyapunov_regimeNextState hZ hξu hξd xHat hNoise,
    lemma1_integral_quadLyapunov_sub hZ xHat hNoise.1 heu0 hJu, ← currentLyapunovExp,
    ← openLoopLyapunovExp_sub_eq_repairedStabilityNumerator A B Φ Z ζ xHat Ju Jd W]
  constructor <;> intro h <;> linarith

/-- Repaired decoupled uplink contraction equivalence ($\xi^d = 0$, `0 < ulVarianceGain`). -/
theorem repaired_ul_only_contraction_iff (hZ : Z.PosSemidef) (ζ : ℝ) {ξu : ℝ}
    (hξu : ξu = 0 ∨ ξu = 1) (xHat : d → ℝ)
    (hNoise : IsStepNoiseRealization μ Ju Vu Jd Vd W eu vu ed vd w)
    (hgU : 0 < ulVarianceGain A B Φ Z Ju Vu) :
    (∫ ω, quadLyapunov Z (regimeNextState A B Φ ξu 0 (xHat - eu ω) (xHat - eu ω + vu ω) xHat
        (vd ω) (ed ω) (w ω)) ∂μ ≤ ζ * ∫ ω, quadLyapunov Z (xHat - eu ω) ∂μ) ↔
    repairedUlThreshold A B Φ Z ζ xHat Ju Vu Jd W ≤ ξu := by
  rw [repaired_joint_contraction_iff hZ ζ hξu (Or.inl rfl) xHat hNoise, zero_mul, add_zero,
    repairedUlThreshold, div_le_iff₀ hgU]

/-- Repaired decoupled downlink contraction equivalence ($\xi^u = 0$, `0 < dlVarianceGain`). -/
theorem repaired_dl_only_contraction_iff (hZ : Z.PosSemidef) (ζ : ℝ) {ξd : ℝ}
    (hξd : ξd = 0 ∨ ξd = 1) (xHat : d → ℝ)
    (hNoise : IsStepNoiseRealization μ Ju Vu Jd Vd W eu vu ed vd w)
    (hgD : 0 < dlVarianceGain B Z Jd Vd) :
    (∫ ω, quadLyapunov Z (regimeNextState A B Φ 0 ξd (xHat - eu ω) (xHat - eu ω + vu ω) xHat
        (vd ω) (ed ω) (w ω)) ∂μ ≤ ζ * ∫ ω, quadLyapunov Z (xHat - eu ω) ∂μ) ↔
    repairedDlThreshold A B Φ Z ζ xHat Ju Jd Vd W ≤ ξd := by
  rw [repaired_joint_contraction_iff hZ ζ (Or.inl rfl) hξd xHat hNoise, zero_mul, zero_add,
    repairedDlThreshold, div_le_iff₀ hgD]

/-- Repaired coupled contraction equivalence ($\xi^u = \xi^d \in \{0, 1\}$,
`0 < ulVarianceGain + dlVarianceGain`). -/
theorem repaired_coupled_contraction_iff (hZ : Z.PosSemidef) (ζ : ℝ) {ξu ξd : ℝ}
    (hξ : ξu = 0 ∨ ξu = 1) (hcoupl : ξd = ξu) (xHat : d → ℝ)
    (hNoise : IsStepNoiseRealization μ Ju Vu Jd Vd W eu vu ed vd w)
    (hgUD : 0 < ulVarianceGain A B Φ Z Ju Vu + dlVarianceGain B Z Jd Vd) :
    (∫ ω, quadLyapunov Z (regimeNextState A B Φ ξu ξd (xHat - eu ω) (xHat - eu ω + vu ω) xHat
        (vd ω) (ed ω) (w ω)) ∂μ ≤ ζ * ∫ ω, quadLyapunov Z (xHat - eu ω) ∂μ) ↔
    repairedCoupledThreshold A B Φ Z ζ xHat Ju Vu Jd Vd W ≤ ξu * ξd := by
  have hprod : ξu * ulVarianceGain A B Φ Z Ju Vu + ξd * dlVarianceGain B Z Jd Vd =
      (ξu * ξd) * (ulVarianceGain A B Φ Z Ju Vu + dlVarianceGain B Z Jd Vd) := by
    subst hcoupl; rcases hξ with rfl | rfl <;> ring
  rw [repaired_joint_contraction_iff hZ ζ hξ (hcoupl ▸ hξ) xHat hNoise, hprod,
    repairedCoupledThreshold, div_le_iff₀ hgUD]

/-- Per-step threshold dominance at every epoch $k + 1$ implies extended-real `cesaroLimsup`
dominance and bounded real `cesaroLimsupReal` dominance. -/
theorem cesaroLimsup_le_of_forall_step {mSeq ξ : ℕ → ℝ} (h : ∀ k, mSeq (k + 1) ≤ ξ (k + 1)) :
    cesaroLimsup mSeq ≤ cesaroLimsup ξ ∧
      ∀ {a b : ℝ}, (∀ k, a ≤ mSeq (k + 1)) → (∀ k, ξ (k + 1) ≤ b) →
        cesaroLimsupReal mSeq ≤ cesaroLimsupReal ξ :=
  ⟨cesaroLimsup_mono h, fun ha hb ↦ cesaroLimsupReal_mono ha hb
    (Eventually.of_forall (cesaroMean_mono h))⟩

/-- Unconditional forward time-averaged drift implication without Cesàro convergence of $\xi$. -/
theorem cesaroLimsupReal_le_of_drift_nonpos {mSeq ξ : ℕ → ℝ} {a b g : ℝ} (hg : 0 < g)
    (hlo : ∀ k, a ≤ mSeq (k + 1)) (hhi : ∀ k, mSeq (k + 1) ≤ b) (hξ0 : ∀ k, 0 ≤ ξ (k + 1))
    (hξ1 : ∀ k, ξ (k + 1) ≤ 1) (hdrift : cesaroLimsupReal (fun k ↦ g * (mSeq k - ξ k)) ≤ 0) :
    cesaroLimsupReal mSeq ≤ cesaroLimsupReal ξ := by
  let drift : ℕ → ℝ := fun k ↦ g * (mSeq k - ξ k)
  have hb := fun {z : ℕ → ℝ} {l u : ℝ} (hl : ∀ k, l ≤ z (k + 1)) (hu : ∀ k, z (k + 1) ≤ u) ↦
    (⟨Filter.isCoboundedUnder_le_of_eventually_le atTop (eventually_atTop.mpr ⟨1, fun _ hK ↦
      (cesaroMean_mem_Icc hl hu hK).1⟩), ⟨u, eventually_atTop.mpr ⟨1, fun _ hK ↦
      (cesaroMean_mem_Icc hl hu hK).2⟩⟩⟩ : _ ∧ IsBoundedUnder (· ≤ ·) atTop (cesaroMean z))
  have hbm := hb hlo hhi; have hbξ := hb hξ0 hξ1; have hbd := hb (z := drift)
    (fun k ↦ mul_le_mul_of_nonneg_left (sub_le_sub (hlo k) (hξ1 k)) hg.le)
    (fun k ↦ mul_le_mul_of_nonneg_left (sub_le_sub (hhi k) (hξ0 k)) hg.le)
  rw [cesaroLimsupReal_def, Filter.limsup_le_iff hbm.1 hbm.2]; intro y hy
  filter_upwards [(Filter.limsup_le_iff hbd.1 hbd.2).mp hdrift
      (g * ((y - cesaroLimsupReal ξ) / 2)) (mul_pos hg (by linarith)),
    (Filter.limsup_le_iff hbξ.1 hbξ.2).mp le_rfl ((y + cesaroLimsupReal ξ) / 2)
      (by rw [← cesaroLimsupReal_def]; linarith)] with K hKd hKξ
  rw [show cesaroMean drift K = g * (cesaroMean mSeq K - cesaroMean ξ K) by
    simp only [cesaroMean_def, drift, ← Finset.mul_sum, Finset.sum_sub_distrib]; ring] at hKd
  linarith [lt_of_mul_lt_mul_left hKd hg.le]

/-- Time-averaged drift equivalence under stationary positive variance gain $g > 0$ and
Cesàro-convergent schedule $\frac{1}{K}\sum_{k=1}^K \xi_k \to \bar{\xi}$. -/
theorem cesaroLimsupReal_drift_nonpos_iff {mSeq ξ : ℕ → ℝ} {a b g ξBar : ℝ} (hg : 0 < g)
    (hlo : ∀ k, a ≤ mSeq (k + 1)) (hhi : ∀ k, mSeq (k + 1) ≤ b) (hξ0 : ∀ k, 0 ≤ ξ (k + 1))
    (hξ1 : ∀ k, ξ (k + 1) ≤ 1) (hlim : Tendsto (cesaroMean ξ) atTop (𝓝 ξBar)) :
    cesaroLimsupReal (fun k ↦ g * (mSeq k - ξ k)) ≤ 0 ↔
      cesaroLimsupReal mSeq ≤ cesaroLimsupReal ξ := by
  let drift : ℕ → ℝ := fun k ↦ g * (mSeq k - ξ k)
  have hm_cobdd := Filter.isCoboundedUnder_le_of_eventually_le atTop
    (eventually_atTop.mpr ⟨1, fun _ hK ↦ (cesaroMean_mem_Icc hlo hhi hK).1⟩)
  have hm_bdd : IsBoundedUnder (· ≤ ·) atTop (cesaroMean mSeq) :=
    ⟨b, eventually_atTop.mpr ⟨1, fun _ hK ↦ (cesaroMean_mem_Icc hlo hhi hK).2⟩⟩
  have hd_bds := fun {K : ℕ} (hK : 1 ≤ K) ↦ cesaroMean_mem_Icc (z := drift)
    (fun k ↦ mul_le_mul_of_nonneg_left (sub_le_sub (hlo k) (hξ1 k)) hg.le)
    (fun k ↦ mul_le_mul_of_nonneg_left (sub_le_sub (hhi k) (hξ0 k)) hg.le) hK
  have hd_cobdd := Filter.isCoboundedUnder_le_of_eventually_le atTop
    (eventually_atTop.mpr ⟨1, fun _ hK ↦ (hd_bds hK).1⟩)
  have hd_bdd : IsBoundedUnder (· ≤ ·) atTop (cesaroMean drift) :=
    ⟨g * (b - 0), eventually_atTop.mpr ⟨1, fun _ hK ↦ (hd_bds hK).2⟩⟩
  have hmean_eq : ∀ K, cesaroMean drift K = g * (cesaroMean mSeq K - cesaroMean ξ K) := fun K ↦ by
    simp only [cesaroMean_def, drift, ← Finset.mul_sum, Finset.sum_sub_distrib]; ring
  rw [cesaroLimsupReal_def ξ, hlim.limsup_eq]; constructor
  · intro hdrift; by_contra! hgt
    let ε := cesaroLimsupReal mSeq - ξBar; have hε : 0 < ε := sub_pos.mpr hgt
    have hev_m : ∀ᶠ K in atTop, cesaroMean mSeq K ≤ ξBar + 2 * (ε / 3) := by
      filter_upwards [(Filter.limsup_le_iff hd_cobdd hd_bdd).mp hdrift (g * (ε / 3))
        (mul_pos hg (by linarith)), (tendsto_order.mp hlim).2 (ξBar + ε / 3) (by linarith)]
        with K hKd hKξ
      rw [hmean_eq K] at hKd; linarith [lt_of_mul_lt_mul_left hKd hg.le]
    have hle := Filter.limsup_le_of_le hm_cobdd hev_m
    rw [← cesaroLimsupReal_def] at hle; dsimp [ε] at hle; linarith
  · intro hm_le; rw [cesaroLimsupReal_def, Filter.limsup_le_iff hd_cobdd hd_bdd]; intro y hy
    have h2g : 0 < y / (2 * g) := div_pos hy (mul_pos zero_lt_two hg)
    filter_upwards [(Filter.limsup_le_iff hm_cobdd hm_bdd).mp hm_le (ξBar + y / (2 * g))
      (by linarith), (tendsto_order.mp hlim).1 (ξBar - y / (2 * g)) (by linarith)] with K hKm hKξ
    have hdiff : cesaroMean mSeq K - cesaroMean ξ K < y / g := by
      have : y / (2 * g) + y / (2 * g) = y / g := by field_simp; ring
      linarith
    rw [hmean_eq K]; exact (mul_lt_mul_of_pos_left hdiff hg).trans_eq (mul_div_cancel₀ y hg.ne')

/-- Equivalence between nonpositive Cesàro time-averaged expected Lyapunov drift and the repaired
coupled Cesàro threshold inequality under stationary positive variance gain and Cesàro-convergent
coupled binary scheduling. -/
theorem cesaroLimsupReal_expected_drift_coupled_iff (hZ : Z.PosSemidef) (ζ : ℝ) {ξu ξd : ℕ → ℝ}
    (hξ : ∀ k, ξu (k + 1) = 0 ∨ ξu (k + 1) = 1) (hcoupl : ∀ k, ξd (k + 1) = ξu (k + 1))
    (xHat : ℕ → d → ℝ) (hNoise : IsStepNoiseRealization μ Ju Vu Jd Vd W eu vu ed vd w)
    (hgUD : 0 < ulVarianceGain A B Φ Z Ju Vu + dlVarianceGain B Z Jd Vd) {a b ξBar : ℝ}
    (hlo : ∀ k, a ≤ repairedCoupledThreshold A B Φ Z ζ (xHat (k + 1)) Ju Vu Jd Vd W)
    (hhi : ∀ k, repairedCoupledThreshold A B Φ Z ζ (xHat (k + 1)) Ju Vu Jd Vd W ≤ b)
    (hlim : Tendsto (cesaroMean (fun k ↦ ξu k * ξd k)) atTop (𝓝 ξBar)) :
    cesaroLimsupReal (fun k ↦
        (∫ ω, quadLyapunov Z (regimeNextState A B Φ (ξu k) (ξd k) (xHat k - eu ω)
          (xHat k - eu ω + vu ω) (xHat k) (vd ω) (ed ω) (w ω)) ∂μ) -
        ζ * ∫ ω, quadLyapunov Z (xHat k - eu ω) ∂μ) ≤ 0 ↔
      cesaroLimsupReal (fun k ↦ repairedCoupledThreshold A B Φ Z ζ (xHat k) Ju Vu Jd Vd W) ≤
        cesaroLimsupReal (fun k ↦ ξu k * ξd k) := by
  obtain ⟨heu0, _, _, _, _, hJu, -⟩ := hNoise.2.2.2.2.2
  let g := ulVarianceGain A B Φ Z Ju Vu + dlVarianceGain B Z Jd Vd
  have hstep : ∀ k, (∫ ω, quadLyapunov Z (regimeNextState A B Φ (ξu (k + 1)) (ξd (k + 1))
        (xHat (k + 1) - eu ω) (xHat (k + 1) - eu ω + vu ω) (xHat (k + 1))
        (vd ω) (ed ω) (w ω)) ∂μ) - ζ * ∫ ω, quadLyapunov Z (xHat (k + 1) - eu ω) ∂μ =
      g * (repairedCoupledThreshold A B Φ Z ζ (xHat (k + 1)) Ju Vu Jd Vd W -
        ξu (k + 1) * ξd (k + 1)) := fun k ↦ by
    have hp : ξu (k + 1) * ulVarianceGain A B Φ Z Ju Vu + ξd (k + 1) * dlVarianceGain B Z Jd Vd =
        (ξu (k + 1) * ξd (k + 1)) * g := by rw [hcoupl k]; rcases hξ k with h | h <;> simp [h, g]
    have hdiv : g * repairedCoupledThreshold A B Φ Z ζ (xHat (k + 1)) Ju Vu Jd Vd W =
        repairedStabilityNumerator A B Φ Z ζ (xHat (k + 1)) Ju Jd W :=
      mul_div_cancel₀ _ hgUD.ne'
    rw [integral_quadLyapunov_regimeNextState hZ (hξ k) (hcoupl k ▸ hξ k) (xHat (k + 1)) hNoise,
      lemma1_integral_quadLyapunov_sub hZ (xHat (k + 1)) hNoise.1 heu0 hJu, ← currentLyapunovExp]
    linarith [openLoopLyapunovExp_sub_eq_repairedStabilityNumerator A B Φ Z ζ (xHat (k + 1))
      Ju Jd W]
  have hmean : cesaroMean (fun k ↦ (∫ ω, quadLyapunov Z (regimeNextState A B Φ (ξu k) (ξd k)
        (xHat k - eu ω) (xHat k - eu ω + vu ω) (xHat k) (vd ω) (ed ω) (w ω)) ∂μ) -
        ζ * ∫ ω, quadLyapunov Z (xHat k - eu ω) ∂μ) =
      cesaroMean (fun k ↦ g * (repairedCoupledThreshold A B Φ Z ζ (xHat k) Ju Vu Jd Vd W -
        ξu k * ξd k)) :=
    funext fun K ↦ congrArg ((K : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ hstep k)
  rw [cesaroLimsupReal_def, hmean, ← cesaroLimsupReal_def]
  exact cesaroLimsupReal_drift_nonpos_iff hgUD hlo hhi
    (fun k ↦ by rw [hcoupl k]; rcases hξ k with h | h <;> simp [h])
    (fun k ↦ by rw [hcoupl k]; rcases hξ k with h | h <;> simp [h]) hlim

/-- Repaired decoupled uplink Cesàro expected-drift equivalence under idle downlink. -/
theorem cesaroLimsupReal_expected_drift_ul_only_iff (hZ : Z.PosSemidef) (ζ : ℝ) {ξu ξd : ℕ → ℝ}
    (hξu : ∀ k, ξu (k + 1) = 0 ∨ ξu (k + 1) = 1) (hξd : ∀ k, ξd (k + 1) = 0) (xHat : ℕ → d → ℝ)
    (hNoise : IsStepNoiseRealization μ Ju Vu Jd Vd W eu vu ed vd w)
    (hgU : 0 < ulVarianceGain A B Φ Z Ju Vu) {a b ξBar : ℝ}
    (hlo : ∀ k, a ≤ repairedUlThreshold A B Φ Z ζ (xHat (k + 1)) Ju Vu Jd W)
    (hhi : ∀ k, repairedUlThreshold A B Φ Z ζ (xHat (k + 1)) Ju Vu Jd W ≤ b)
    (hlim : Tendsto (cesaroMean ξu) atTop (𝓝 ξBar)) : cesaroLimsupReal (fun k ↦
      (∫ ω, quadLyapunov Z (regimeNextState A B Φ (ξu k) (ξd k) (xHat k - eu ω)
        (xHat k - eu ω + vu ω) (xHat k) (vd ω) (ed ω) (w ω)) ∂μ) -
      ζ * ∫ ω, quadLyapunov Z (xHat k - eu ω) ∂μ) ≤ 0 ↔
    cesaroLimsupReal (fun k ↦ repairedUlThreshold A B Φ Z ζ (xHat k) Ju Vu Jd W) ≤
      cesaroLimsupReal ξu := by
  obtain ⟨heu0, _, _, _, _, hJu, -⟩ := hNoise.2.2.2.2.2
  rw [cesaroLimsupReal_def, show cesaroMean _ = cesaroMean (fun k ↦ ulVarianceGain A B Φ Z Ju Vu *
      (repairedUlThreshold A B Φ Z ζ (xHat k) Ju Vu Jd W - ξu k)) from funext fun _ ↦
      congrArg (_ * ·) (Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [repairedUlThreshold]; rw [integral_quadLyapunov_regimeNextState hZ (hξu k)
          (Or.inl (hξd k)) (xHat (k + 1)) hNoise, lemma1_integral_quadLyapunov_sub hZ
          (xHat (k + 1)) hNoise.1 heu0 hJu, ← currentLyapunovExp, hξd k, zero_mul, sub_zero]
        linarith [openLoopLyapunovExp_sub_eq_repairedStabilityNumerator A B Φ Z ζ (xHat (k + 1))
          Ju Jd W, mul_div_cancel₀ (repairedStabilityNumerator A B Φ Z ζ (xHat (k + 1)) Ju Jd W)
          hgU.ne']), ← cesaroLimsupReal_def]
  exact cesaroLimsupReal_drift_nonpos_iff hgU hlo hhi (fun k ↦ by rcases hξu k with h | h <;>
    linarith) (fun k ↦ by rcases hξu k with h | h <;> linarith) hlim

/-- Repaired decoupled downlink Cesàro expected-drift equivalence under idle uplink. -/
theorem cesaroLimsupReal_expected_drift_dl_only_iff (hZ : Z.PosSemidef) (ζ : ℝ) {ξu ξd : ℕ → ℝ}
    (hξu : ∀ k, ξu (k + 1) = 0) (hξd : ∀ k, ξd (k + 1) = 0 ∨ ξd (k + 1) = 1) (xHat : ℕ → d → ℝ)
    (hNoise : IsStepNoiseRealization μ Ju Vu Jd Vd W eu vu ed vd w)
    (hgD : 0 < dlVarianceGain B Z Jd Vd) {a b ξBar : ℝ}
    (hlo : ∀ k, a ≤ repairedDlThreshold A B Φ Z ζ (xHat (k + 1)) Ju Jd Vd W)
    (hhi : ∀ k, repairedDlThreshold A B Φ Z ζ (xHat (k + 1)) Ju Jd Vd W ≤ b)
    (hlim : Tendsto (cesaroMean ξd) atTop (𝓝 ξBar)) : cesaroLimsupReal (fun k ↦
      (∫ ω, quadLyapunov Z (regimeNextState A B Φ (ξu k) (ξd k) (xHat k - eu ω)
        (xHat k - eu ω + vu ω) (xHat k) (vd ω) (ed ω) (w ω)) ∂μ) -
      ζ * ∫ ω, quadLyapunov Z (xHat k - eu ω) ∂μ) ≤ 0 ↔
    cesaroLimsupReal (fun k ↦ repairedDlThreshold A B Φ Z ζ (xHat k) Ju Jd Vd W) ≤
      cesaroLimsupReal ξd := by
  obtain ⟨heu0, _, _, _, _, hJu, -⟩ := hNoise.2.2.2.2.2
  rw [cesaroLimsupReal_def, show cesaroMean _ = cesaroMean (fun k ↦ dlVarianceGain B Z Jd Vd *
      (repairedDlThreshold A B Φ Z ζ (xHat k) Ju Jd Vd W - ξd k)) from funext fun _ ↦
      congrArg (_ * ·) (Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [repairedDlThreshold]; rw [integral_quadLyapunov_regimeNextState hZ
          (Or.inl (hξu k)) (hξd k) (xHat (k + 1)) hNoise, lemma1_integral_quadLyapunov_sub hZ
          (xHat (k + 1)) hNoise.1 heu0 hJu, ← currentLyapunovExp, hξu k, zero_mul, sub_zero]
        linarith [openLoopLyapunovExp_sub_eq_repairedStabilityNumerator A B Φ Z ζ (xHat (k + 1))
          Ju Jd W, mul_div_cancel₀ (repairedStabilityNumerator A B Φ Z ζ (xHat (k + 1)) Ju Jd W)
          hgD.ne']), ← cesaroLimsupReal_def]
  exact cesaroLimsupReal_drift_nonpos_iff hgD hlo hhi (fun k ↦ by rcases hξd k with h | h <;>
    linarith) (fun k ↦ by rcases hξd k with h | h <;> linarith) hlim

end StepAndDriftContraction

/-- Under reliable SNR at every epoch $k + 1$, the Cesàro upper limit of `txIndicator` equals
`cesaroLimsup α`. -/
theorem cesaroLimsup_txIndicator_eq {ι : Type*} [Fintype ι] (α P : ℕ → ℝ)
    (H : ℕ → Matrix ι ι ℝ) {N₀ snrTh : ℝ}
    (hSNR : ∀ k, snrTh ≤ channelSNR (P (k + 1)) (H (k + 1)) N₀) :
    cesaroLimsup (fun k ↦ txIndicator (α k) (channelSNR (P k) (H k) N₀) snrTh) =
      cesaroLimsup α := by
  have hmean : cesaroMean (fun k ↦ txIndicator (α k) (channelSNR (P k) (H k) N₀) snrTh) =
      cesaroMean α := funext fun K ↦ congrArg ((K : ℝ)⁻¹ * ·)
    (Finset.sum_congr rfl fun k _ ↦ txIndicator_channelSNR_eq_of_ge _ _ _ (hSNR k))
  rw [cesaroLimsup_def, cesaroLimsup_def, hmean]

/-- For binary $\alpha \in \{0, 1\}$ and $m \le 1$, $m \le \alpha \leftrightarrow
\mathrm{clampUnit}\,m \le \alpha$. -/
theorem le_iff_clampUnit_le_of_le_one {m α : ℝ} (hm : m ≤ 1) (hα : α = 0 ∨ α = 1) :
    m ≤ α ↔ clampUnit m ≤ α := by
  rcases hα with rfl | rfl
  · refine ⟨fun h ↦ by simp [clampUnit_of_nonpos h], fun h ↦ ?_⟩
    by_contra! hm_pos; linarith [clampUnit_of_mem_Icc hm_pos.le hm]
  · simp [hm, clampUnit_le_one]

/-- Feasibility predicate for the clamped time-averaged co-design reformulation. -/
def IsP2Feasible [Fintype m] (PuMax PdMax snrThU snrThD N₀ : ℝ)
    (Hu : m → ℕ → Matrix d d ℝ) (Hd : m → ℕ → Matrix p p ℝ)
    (mU mD mUD αu αd Pu Pd : m → ℕ → ℝ) : Prop :=
  (∀ i, cesaroLimsup (fun k ↦ clampUnit (mU i k)) ≤ cesaroLimsup (αu i)) ∧
  (∀ i, cesaroLimsup (fun k ↦ clampUnit (mD i k)) ≤ cesaroLimsup (αd i)) ∧
  (∀ i, cesaroLimsup (fun k ↦ clampUnit (mUD i k)) ≤ cesaroLimsup (fun k ↦ αu i k * αd i k)) ∧
  (∀ i k, 0 ≤ Pu i (k + 1) ∧ Pu i (k + 1) ≤ PuMax) ∧
  (∀ i k, 0 ≤ Pd i (k + 1) ∧ Pd i (k + 1) ≤ PdMax) ∧
  (∀ i k, snrThU ≤ channelSNR (Pu i (k + 1)) (Hu i (k + 1)) N₀) ∧
  (∀ i k, snrThD ≤ channelSNR (Pd i (k + 1)) (Hd i (k + 1)) N₀) ∧
  (∀ k, IsBinarySchedule (αu · (k + 1))) ∧ (∀ k, IsAtMostOneScheduled (αu · (k + 1))) ∧
  (∀ k, IsBinarySchedule (αd · (k + 1))) ∧ (∀ k, IsAtMostOneScheduled (αd · (k + 1)))

/-- Equivalence of extended-real `cesaroLimsup` and real `cesaroLimsupReal` for unit-clamped
thresholds against any binary schedule sequence. -/
theorem cesaroLimsup_clampUnit_le_iff_cesaroLimsupReal (r : ℕ → ℝ) {z : ℕ → ℝ}
    (hz : ∀ k, z (k + 1) = 0 ∨ z (k + 1) = 1) :
    cesaroLimsup (fun k ↦ clampUnit (r k)) ≤ cesaroLimsup z ↔
      cesaroLimsupReal (fun k ↦ clampUnit (r k)) ≤ cesaroLimsupReal z := by
  rw [← coe_cesaroLimsupReal_eq_cesaroLimsup (a := 0) (b := 1) (fun _ ↦ clampUnit_nonneg _)
      (fun _ ↦ clampUnit_le_one _),
    ← coe_cesaroLimsupReal_eq_cesaroLimsup (a := 0) (b := 1)
      (fun k ↦ by rcases hz k with h | h <;> linarith)
      (fun k ↦ by rcases hz k with h | h <;> linarith), EReal.coe_le_coe_iff]

private lemma clampUnit_div_le_of_bin {r g α : ℝ} (hg : 0 < g) (hb : α = 0 ∨ α = 1)
    (h0 : α = 0 → r ≤ 0) : clampUnit (r / g) ≤ α := by
  rcases hb with rfl | rfl <;>
    [simp [clampUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (h0 rfl) hg.le)];
     exact clampUnit_le_one _]

/-- Idle-downlink ($\alpha^d_{i, k} = 0$) P1 feasibility implies clamped uplink Cesàro bound. -/
theorem cesaroLimsup_clampUnit_ul_le_of_isP1Feasible [Fintype m] {A Z W : m → Matrix d d ℝ}
    {B : m → Matrix d p ℝ} {Φ : m → Matrix p d ℝ} {ζ : m → ℝ} {PuMax PdMax snrThU snrThD N₀ : ℝ}
    {Hu Ju Vu : m → ℕ → Matrix d d ℝ} {Hd Jd Vd : m → ℕ → Matrix p p ℝ} {xHat : m → ℕ → d → ℝ}
    {αu αd Pu Pd : m → ℕ → ℝ} {i : m} (hαd : ∀ k, αd i (k + 1) = 0)
    (hgU : ∀ k, 0 < ulVarianceGain (A i) (B i) (Φ i) (Z i) (Ju i (k + 1)) (Vu i (k + 1)))
    (hP1 : IsP1Feasible A B Φ Z ζ PuMax PdMax snrThU snrThD N₀ Hu Hd xHat Ju Vu Jd Vd W
      αu αd Pu Pd) : cesaroLimsup (fun k ↦ clampUnit (repairedUlThreshold (A i) (B i) (Φ i) (Z i)
        (ζ i) (xHat i k) (Ju i k) (Vu i k) (Jd i k) (W i))) ≤ cesaroLimsup (αu i) := by
  rcases hP1 with ⟨_, _, hSu, _, hBu, _, _, _, hLyap⟩
  refine cesaroLimsup_mono fun k ↦ clampUnit_div_le_of_bin (hgU k) (hBu k i) fun h0 ↦ ?_
  have h := hLyap i k; simp only [txIndicator_channelSNR_eq_of_ge _ _ _ (hSu i k), h0, hαd k,
    txIndicator_def, zero_mul, sub_zero] at h
  linarith [openLoopLyapunovExp_sub_eq_repairedStabilityNumerator (A i) (B i) (Φ i) (Z i) (ζ i)
    (xHat i (k + 1)) (Ju i (k + 1)) (Jd i (k + 1)) (W i)]

/-- Idle-uplink ($\alpha^u_{i, k} = 0$) P1 feasibility implies clamped downlink Cesàro bound. -/
theorem cesaroLimsup_clampUnit_dl_le_of_isP1Feasible [Fintype m] {A Z W : m → Matrix d d ℝ}
    {B : m → Matrix d p ℝ} {Φ : m → Matrix p d ℝ} {ζ : m → ℝ} {PuMax PdMax snrThU snrThD N₀ : ℝ}
    {Hu Ju Vu : m → ℕ → Matrix d d ℝ} {Hd Jd Vd : m → ℕ → Matrix p p ℝ} {xHat : m → ℕ → d → ℝ}
    {αu αd Pu Pd : m → ℕ → ℝ} {i : m} (hαu : ∀ k, αu i (k + 1) = 0)
    (hgD : ∀ k, 0 < dlVarianceGain (B i) (Z i) (Jd i (k + 1)) (Vd i (k + 1)))
    (hP1 : IsP1Feasible A B Φ Z ζ PuMax PdMax snrThU snrThD N₀ Hu Hd xHat Ju Vu Jd Vd W
      αu αd Pu Pd) : cesaroLimsup (fun k ↦ clampUnit (repairedDlThreshold (A i) (B i) (Φ i) (Z i)
        (ζ i) (xHat i k) (Ju i k) (Jd i k) (Vd i k) (W i))) ≤ cesaroLimsup (αd i) := by
  rcases hP1 with ⟨_, _, _, hSd, _, _, hBd, _, hLyap⟩
  refine cesaroLimsup_mono fun k ↦ clampUnit_div_le_of_bin (hgD k) (hBd k i) fun h0 ↦ ?_
  have h := hLyap i k; simp only [txIndicator_channelSNR_eq_of_ge _ _ _ (hSd i k), h0, hαu k,
    txIndicator_def, zero_mul, sub_zero] at h
  linarith [openLoopLyapunovExp_sub_eq_repairedStabilityNumerator (A i) (B i) (Φ i) (Z i) (ζ i)
    (xHat i (k + 1)) (Ju i (k + 1)) (Jd i (k + 1)) (W i)]

/-- Coupled per-step contraction implies clamped time-averaged feasibility under positive uplink
and downlink variance gains. -/
theorem isP2Feasible_repaired_of_isP1Feasible_coupled [Fintype m]
    (A : m → Matrix d d ℝ) (B : m → Matrix d p ℝ) (Φ : m → Matrix p d ℝ)
    (Z : m → Matrix d d ℝ) (ζ : m → ℝ) (PuMax PdMax snrThU snrThD N₀ : ℝ)
    (Hu : m → ℕ → Matrix d d ℝ) (Hd : m → ℕ → Matrix p p ℝ) (xHat : m → ℕ → d → ℝ)
    (Ju Vu : m → ℕ → Matrix d d ℝ) (Jd Vd : m → ℕ → Matrix p p ℝ) (W : m → Matrix d d ℝ)
    {αu αd Pu Pd : m → ℕ → ℝ} (hcoupl : ∀ i k, αd i (k + 1) = αu i (k + 1))
    (hgU : ∀ i k, 0 < ulVarianceGain (A i) (B i) (Φ i) (Z i) (Ju i (k + 1)) (Vu i (k + 1)))
    (hgD : ∀ i k, 0 < dlVarianceGain (B i) (Z i) (Jd i (k + 1)) (Vd i (k + 1)))
    (hP1 : IsP1Feasible A B Φ Z ζ PuMax PdMax snrThU snrThD N₀ Hu Hd xHat Ju Vu Jd Vd W
      αu αd Pu Pd) :
    IsP2Feasible PuMax PdMax snrThU snrThD N₀ Hu Hd
      (fun i k ↦ repairedUlThreshold (A i) (B i) (Φ i) (Z i) (ζ i)
        (xHat i k) (Ju i k) (Vu i k) (Jd i k) (W i))
      (fun i k ↦ repairedDlThreshold (A i) (B i) (Φ i) (Z i) (ζ i)
        (xHat i k) (Ju i k) (Jd i k) (Vd i k) (W i))
      (fun i k ↦ repairedCoupledThreshold (A i) (B i) (Φ i) (Z i) (ζ i)
        (xHat i k) (Ju i k) (Vu i k) (Jd i k) (Vd i k) (W i)) αu αd Pu Pd := by
  rcases hP1 with ⟨hPu, hPd, hSu, hSd, hBu, hAu, hBd, hAd, hLyap⟩
  have hcl :
      ∀ {r g α : ℝ}, 0 < g → (α = 0 ∨ α = 1) → (α = 0 → r ≤ 0) → clampUnit (r / g) ≤ α := by
    intro r g α hg hbin hr0; rcases hbin with rfl | rfl
    · rw [clampUnit_of_nonpos (div_nonpos_of_nonpos_of_nonneg (hr0 rfl) hg.le)]
    · exact clampUnit_le_one _
  have hnum : ∀ i k, αu i (k + 1) = 0 → repairedStabilityNumerator (A i) (B i) (Φ i) (Z i) (ζ i)
      (xHat i (k + 1)) (Ju i (k + 1)) (Jd i (k + 1)) (W i) ≤ 0 := fun i k hα0 ↦ by
    have h := hLyap i k
    rw [txIndicator_channelSNR_eq_of_ge _ _ _ (hSu i k),
      txIndicator_channelSNR_eq_of_ge _ _ _ (hSd i k), hcoupl i k, hα0,
      zero_mul, sub_zero, zero_mul, sub_zero] at h
    linarith [openLoopLyapunovExp_sub_eq_repairedStabilityNumerator (A i) (B i) (Φ i) (Z i)
      (ζ i) (xHat i (k + 1)) (Ju i (k + 1)) (Jd i (k + 1)) (W i)]
  refine ⟨fun i ↦ cesaroLimsup_mono fun k ↦ hcl (hgU i k) (hBu k i) (hnum i k),
    fun i ↦ cesaroLimsup_mono fun k ↦ hcoupl i k ▸ hcl (hgD i k) (hBu k i) (hnum i k),
    fun i ↦ cesaroLimsup_mono fun k ↦ ?_, hPu, hPd, hSu, hSd, hBu, hAu, hBd, hAd⟩
  have hsq : αu i (k + 1) * αd i (k + 1) = αu i (k + 1) := by
    rw [hcoupl i k]; rcases hBu k i with h | h <;> simp [h]
  dsimp only; rw [hsq]; exact hcl (add_pos (hgU i k) (hgD i k)) (hBu k i) (hnum i k)

end ContractionAndP2

section Counterexamples
open scoped Matrix.Norms.Frobenius

private noncomputable def witnessA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 2]
private noncomputable def witnessZs : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4 / 5, 7 / 8]
private def witnessP : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
private noncomputable def witnessPhi : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![8 / 5, 1 / 4]
private noncomputable def witnessAc : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2 / 5, 1 / 4]
private noncomputable def witnessZ : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![25 / 21, 16 / 15]

private lemma posDef_diag2 {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) :
    (Matrix.diagonal ![c₀, c₁]).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_diagonal _), fun x hx ↦ ?_⟩
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h; exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  have hq : star x ⬝ᵥ Matrix.diagonal ![c₀, c₁] *ᵥ x = c₀ * x 0 ^ 2 + c₁ * x 1 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, star_trivial, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hq]; rcases hne with h0 | h1
  · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
  · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1]

private lemma sub_diag2 (a₀ a₁ b₀ b₁ : ℝ) :
    Matrix.diagonal ![a₀, a₁] - Matrix.diagonal ![b₀, b₁] =
      Matrix.diagonal ![a₀ - b₀, a₁ - b₁] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma witness_plant_props :
    witnessA 0 0 ≠ witnessA 1 1 ∧ IsOpenLoopUnstable witnessA ∧ witnessZs.PosDef ∧
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧ witnessP.PosDef ∧
    Matrix.IsStabilizingDARE witnessA (1 : Matrix (Fin 2) (Fin 2) ℝ) witnessZs 1 witnessP ∧
    witnessPhi = Matrix.lqrGain witnessA (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 witnessP ∧
    witnessAc = closedLoopMatrix witnessA (1 : Matrix (Fin 2) (Fin 2) ℝ) witnessPhi ∧
    witnessAc.IsSchurStable ∧
    (witnessAcᵀ * witnessZ * witnessAc - witnessZ = -1) ∧ witnessZ.PosDef := by
  have hZ_pos : witnessZ.PosDef := posDef_diag2 (by norm_num) (by norm_num)
  have hP_pos : witnessP.PosDef := posDef_diag2 (by norm_num) (by norm_num)
  have hstein : witnessAcᵀ * witnessZ * witnessAc - witnessZ = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessAc, witnessZ] <;> norm_num
  have hschur : witnessAc.IsSchurStable :=
    Matrix.isSchurStable_iff_exists_posDef_steinLinearMap.mpr ⟨witnessZ, 1, hZ_pos,
      Matrix.PosDef.one, by
        rw [Matrix.steinLinearMap_apply]
        exact (show witnessZ - witnessAcᵀ * witnessZ * witnessAc =
          -(witnessAcᵀ * witnessZ * witnessAc - witnessZ) by abel).trans
            (by rw [hstein, neg_neg])⟩
  have hhess_inv : (Matrix.lqrControlHessian (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 witnessP)⁻¹ =
      Matrix.diagonal ![1 / 5, 1 / 2] := Matrix.inv_eq_left_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.lqrControlHessian_def, witnessP] <;>
      norm_num)
  have hgain : witnessPhi =
      Matrix.lqrGain witnessA (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 witnessP := by
    rw [Matrix.lqrGain_def, hhess_inv]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [witnessPhi, witnessP, witnessA] <;> norm_num
  have hAc : witnessAc =
      closedLoopMatrix witnessA (1 : Matrix (Fin 2) (Fin 2) ℝ) witnessPhi := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [witnessAc, witnessA, witnessPhi] <;> norm_num
  have hdare :
      Matrix.IsStabilizingDARE witnessA (1 : Matrix (Fin 2) (Fin 2) ℝ) witnessZs 1 witnessP :=
    ⟨hP_pos.posSemidef, by rw [Matrix.riccatiStep_def, hhess_inv]; ext i j; fin_cases i <;>
      fin_cases j <;> simp [witnessZs, witnessA, witnessP] <;> norm_num,
      by rwa [← hgain, ← closedLoopMatrix_def, ← hAc]⟩
  have heig : (2 : ℂ) ∈ spectrum ℂ (witnessA.map Complex.ofRealHom) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨![1, 0],
      fun h ↦ by simpa using congr_fun h 0,
      by ext i; fin_cases i <;> simp [witnessA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]⟩
  have hunst : IsOpenLoopUnstable witnessA := by
    rw [isOpenLoopUnstable_iff, spectralRadius_eq_of_unital]
    exact (by simp : (1 : ℝ≥0∞) < (‖(2 : ℂ)‖₊ : ℝ≥0∞)).trans_le
      (le_iSup₂_of_le (2 : ℂ) heig le_rfl)
  exact ⟨by simp [witnessA]; norm_num, hunst, posDef_diag2 (by norm_num) (by norm_num),
    Matrix.PosDef.one, hP_pos, hdare, hgain, hAc, hschur, hstein, hZ_pos⟩

private lemma exists_gaussian_stepNoise_fin_two {Ju Vu Jd Vd W : Matrix (Fin 2) (Fin 2) ℝ}
    (hJu : Ju.PosSemidef) (hVu : Vu.PosSemidef) (hJd : Jd.PosSemidef)
    (hVd : Vd.PosSemidef) (hW : W.PosSemidef) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (eu vu ed vd w : Ω → Fin 2 → ℝ), IsStepNoiseRealization μ Ju Vu Jd Vd W eu vu ed vd w := by
  let covFam : Fin 5 → Matrix (Fin 2) (Fin 2) ℝ := ![Ju, Vu, Jd, Vd, W]
  have hpsd : ∀ r : Fin 5, (covFam r).PosSemidef := fun r ↦ by fin_cases r <;> simpa [covFam]
  obtain ⟨Ω, mΩ, μ, X, _, hX_law, hX_ind, hμ⟩ := exists_hasLaw_indepFun
    (fun _ : Fin 5 ↦ EuclideanSpace ℝ (Fin 2)) (fun r ↦ multivariateGaussian 0 (covFam r))
  let Y : Fin 5 → Ω → Fin 2 → ℝ := fun r ω ↦ (X r ω).ofLp
  have hmom : ∀ r : Fin 5, (∀ i, MemLp (Y r · i) 2 μ) ∧
      vecMean μ (Y r) = 0 ∧ vecCov μ (Y r) = covFam r := fun r ↦ by
    have hLaw := hX_law r
    have hYi : ∀ i : Fin 2, HasLaw (Y r · i) (gaussianReal 0 ((covFam r) i i).toNNReal) μ :=
      fun i ↦ by simpa [Y, Function.comp_def] using (measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ (Fin 2))) (hpsd r) (i := i)).hasLaw.comp hLaw
    refine ⟨fun i ↦ (hYi i).hasGaussianLaw.memLp_two, funext fun i ↦ by
      rw [vecMean_apply, (hYi i).integral_eq, integral_id_gaussianReal]; rfl, ?_⟩
    ext i j; rw [vecCov_apply]
    simpa [Y, Function.comp_def, hLaw.map_eq, covariance_eval_multivariateGaussian (hpsd r)] using
      (covariance_map (μ := μ) (X := fun z : EuclideanSpace ℝ (Fin 2) ↦ z i)
        (Y := fun z : EuclideanSpace ℝ (Fin 2) ↦ z j) (Z := X r) (by fun_prop) (by fun_prop)
        hLaw.aemeasurable).symm
  have hunc : ∀ {r s : Fin 5}, r ≠ s → IsVecUncorrelated μ (Y r) (Y s) := fun hrs ↦
    ((hX_ind.indepFun hrs).comp (PiLp.continuous_ofLp 2 _).measurable
      (PiLp.continuous_ofLp 2 _).measurable).isVecUncorrelated (hmom _).1 (hmom _).1
  exact ⟨Ω, mΩ, μ, hμ, Y 0, Y 1, Y 2, Y 3, Y 4,
    (hmom 0).1, (hmom 1).1, (hmom 2).1, (hmom 3).1, (hmom 4).1,
    (hmom 0).2.1, (hmom 1).2.1, (hmom 2).2.1, (hmom 3).2.1, (hmom 4).2.1,
    by simpa [covFam] using (hmom 0).2.2, by simpa [covFam] using (hmom 1).2.2,
    by simpa [covFam] using (hmom 2).2.2, by simpa [covFam] using (hmom 3).2.2,
    by simpa [covFam] using (hmom 4).2.2,
    hunc (by decide), hunc (by decide), hunc (by decide), hunc (by decide),
    hunc (by decide), hunc (by decide), hunc (by decide), hunc (by decide), hunc (by decide)⟩

private lemma cesaroLimsup_const (c : ℝ) : cesaroLimsup (fun _ ↦ c) = (c : EReal) := by
  rw [← coe_cesaroLimsupReal_eq_cesaroLimsup (a := c) (b := c) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)]
  have hev : ∀ᶠ K in atTop, cesaroMean (fun _ ↦ c) K = c := eventually_atTop.mpr ⟨1, fun K hK ↦ by
    rw [cesaroMean_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]⟩
  rw [cesaroLimsupReal_def, Filter.limsup_congr hev, Filter.limsup_const]

private lemma witness_eval_formulas (j₀ j₁ d₀ ζ x₀ : ℝ) :
    let Ju := Matrix.diagonal ![j₀, j₁]; let Jd := Matrix.diagonal ![d₀, d₀]
    let V1 := Matrix.diagonal ![(1 : ℝ), 1]
    paperUlDenom 1 witnessPhi witnessZ Ju V1 =
      (64 / 21) * j₀ + (1 / 15) * j₁ - (64 / 21 + 1 / 15) ∧
    paperDlDenom 1 witnessZ Jd V1 = (79 / 35) * d₀ - 79 / 35 ∧
    ulVarianceGain witnessA 1 witnessPhi witnessZ Ju V1 =
      (96 / 21) * j₀ + (1 / 5) * j₁ - (64 / 21 + 1 / 15) ∧
    repairedStabilityNumerator witnessA 1 witnessPhi witnessZ ζ ![x₀, 0] Ju Jd V1 =
      ((4 / 21) - ζ * (25 / 21)) * x₀ ^ 2 +
        ((4 - ζ) * (25 / 21) * j₀ + (1 / 4 - ζ) * (16 / 15) * j₁) + (79 / 35) * d₀ + 79 / 35 ∧
    paperStabilityNumerator witnessA 1 witnessPhi witnessZ ζ ![x₀, 0] Ju Jd V1 =
      (25 / 21) * ((2 / 5 - ζ) * x₀) ^ 2 +
        ((4 - ζ) * (25 / 21) * j₀ + (1 / 4 - ζ) * (16 / 15) * j₁) + (79 / 35) * d₀ + 79 / 35 := by
  have hZ_pos : witnessZ.PosDef := posDef_diag2 (by norm_num) (by norm_num)
  have hq : ∀ v : Fin 2 → ℝ, sqrtWeightedNormSq witnessZ v =
      (25 / 21) * v 0 ^ 2 + (16 / 15) * v 1 ^ 2 := fun v ↦ by
    rw [sqrtWeightedNormSq_eq_quadLyapunov hZ_pos.posSemidef, quadLyapunov_def]
    simp only [witnessZ, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [paperUlDenom, witnessPhi, witnessZ, Matrix.trace, Fin.sum_univ_two]; ring
  · simp [paperDlDenom, witnessZ, Matrix.trace, Fin.sum_univ_two]; ring
  · simp [ulVarianceGain, witnessA, witnessPhi, witnessZ, Matrix.trace, Matrix.mul_apply,
      Fin.sum_univ_two]; ring
  · rw [repairedStabilityNumerator, hq, hq]
    simp [witnessA, witnessPhi, witnessZ, Matrix.mulVec, dotProduct, Matrix.trace,
      Fin.sum_univ_two]; ring
  · rw [paperStabilityNumerator, hq]
    simp [witnessA, witnessPhi, witnessZ, Matrix.mulVec, dotProduct, Matrix.trace,
      Fin.sum_univ_two]; ring

/-- Non-scalar `Fin 2` open-loop spectrally unstable plant stabilized by its positive-definite
DARE feedback gain whose Schur-stable closed-loop matrix $A^c$ admits a positive-definite discrete
Stein solution $\mathcal{Z} \succ 0$ while $(A^c)^\top \mathcal{Z}_c + \mathcal{Z}_c A^c = -I_2$
admits none. -/
theorem continuous_lyapunov_discrepancy :
    ∃ (A B Zs Zu P Φ Ac Z : Matrix (Fin 2) (Fin 2) ℝ),
      A 0 0 ≠ A 1 1 ∧ IsOpenLoopUnstable A ∧ Zs.PosDef ∧ Zu.PosDef ∧ P.PosDef ∧
      Matrix.IsStabilizingDARE A B Zs Zu P ∧ Φ = Matrix.lqrGain A B Zu P ∧
      Ac = closedLoopMatrix A B Φ ∧ Ac.IsSchurStable ∧ (Acᵀ * Z * Ac - Z = -1) ∧ Z.PosDef ∧
      ¬ ∃ Zc : Matrix (Fin 2) (Fin 2) ℝ, Zc.PosDef ∧ Acᵀ * Zc + Zc * Ac = -1 := by
  obtain ⟨hne, hunst, hZs, hZu, hP, hdare, hgain, hAc, hschur, hstein, hZ⟩ := witness_plant_props
  refine ⟨witnessA, 1, witnessZs, 1, witnessP, witnessPhi, witnessAc, witnessZ, hne, hunst, hZs,
    hZu, hP, hdare, hgain, hAc, hschur, hstein, hZ, fun ⟨Zc, hZc_pos, hcont⟩ ↦ ?_⟩
  have hdiag : 0 < Zc 0 0 := by
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using
      hZc_pos.dotProduct_mulVec_pos (x := ![1, 0]) (fun h ↦ by simpa using congr_fun h 0)
  have h00 := congr_fun (congr_fun hcont 0) 0
  simp only [witnessAc, Matrix.diagonal_transpose, Matrix.add_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.cons_val_zero, Matrix.neg_apply, Matrix.one_apply_eq] at h00
  linarith

/-- Non-scalar `Fin 2` stabilizing DARE and Stein witness with $\zeta \in (0, 1]$,
positive-definite covariances satisfying $\mathcal{J}^u \succ V^u \succ 0$ and
$\mathcal{J}^d \succ V^d \succ 0$, positive variance-gain denominators, and Gaussian $L^2(\mu)$
noises where per-step Lyapunov contraction holds for every binary schedule while all three
grouped-numerator Cesàro threshold inequalities fail. -/
theorem lemma2_forward_counterexample :
    ∃ (A B Zs Zu P Φ Ac Z Ju Vu Jd Vd W : Matrix (Fin 2) (Fin 2) ℝ) (ζ : ℝ) (xHat : Fin 2 → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (eu vu ed vd w : Ω → Fin 2 → ℝ),
      IsOpenLoopUnstable A ∧ Zs.PosDef ∧ Zu.PosDef ∧ P.PosDef ∧
      Matrix.IsStabilizingDARE A B Zs Zu P ∧ Φ = Matrix.lqrGain A B Zu P ∧
      Ac = closedLoopMatrix A B Φ ∧ Ac.IsSchurStable ∧ (Acᵀ * Z * Ac - Z = -1) ∧ Z.PosDef ∧
      ζ ∈ Set.Ioc (0 : ℝ) 1 ∧ xHat ≠ 0 ∧ Ju.PosDef ∧ Vu.PosDef ∧ (Ju - Vu).PosDef ∧
      Jd.PosDef ∧ Vd.PosDef ∧ (Jd - Vd).PosDef ∧ W.PosDef ∧ 0 < paperUlDenom B Φ Z Ju Vu ∧
      0 < paperDlDenom B Z Jd Vd ∧ 0 < ulVarianceGain A B Φ Z Ju Vu ∧
      0 < dlVarianceGain B Z Jd Vd ∧ IsStepNoiseRealization μ Ju Vu Jd Vd W eu vu ed vd w ∧
      ∀ ξu ξd : ℕ → ℝ,
        (∀ k, (ξu (k + 1) = 0 ∨ ξu (k + 1) = 1) ∧ (ξd (k + 1) = 0 ∨ ξd (k + 1) = 1)) →
        (∀ k, ∫ ω, quadLyapunov Z (regimeNextState A B Φ (ξu (k + 1)) (ξd (k + 1)) (xHat - eu ω)
            (xHat - eu ω + vu ω) xHat (vd ω) (ed ω) (w ω)) ∂μ ≤
          ζ * ∫ ω, quadLyapunov Z (xHat - eu ω) ∂μ) ∧
        cesaroLimsup ξu < cesaroLimsup (fun _ ↦ paperUlThreshold A B Φ Z ζ xHat Ju Vu Jd W) ∧
        cesaroLimsup ξd < cesaroLimsup (fun _ ↦ paperDlThreshold A B Φ Z ζ xHat Ju Jd Vd W) ∧
        cesaroLimsup (fun k ↦ ξu k * ξd k) <
          cesaroLimsup (fun _ ↦ paperCoupledThreshold A B Φ Z ζ xHat Ju Vu Jd Vd W) := by
  obtain ⟨_, hunst, hZs, hZu, hP, hdare, hgain, hAc, hschur, hstein, hZ⟩ := witness_plant_props
  obtain ⟨hpU, hpD, hgU, hrep, hpap⟩ := witness_eval_formulas 2 2 2 (1 / 2) 10
  let Ju := Matrix.diagonal ![(2 : ℝ), 2]; let V1 := Matrix.diagonal ![(1 : ℝ), 1]
  have hJu_pos : Ju.PosDef := posDef_diag2 (by norm_num) (by norm_num)
  have hV1_pos : V1.PosDef := posDef_diag2 (by norm_num) (by norm_num)
  have hDiff_pos : (Ju - V1).PosDef :=
    sub_diag2 2 2 1 1 ▸ posDef_diag2 (by norm_num) (by norm_num)
  obtain ⟨Ω, mΩ, μ, hμ, eu, vu, ed, vd, w, hNoise⟩ := exists_gaussian_stepNoise_fin_two
    hJu_pos.posSemidef hV1_pos.posSemidef hJu_pos.posSemidef hV1_pos.posSemidef hV1_pos.posSemidef
  have hgD := (paperDlDenom_eq_dlVarianceGain 1 witnessZ Ju V1).symm.trans hpD
  refine ⟨witnessA, 1, witnessZs, 1, witnessP, witnessPhi, witnessAc, witnessZ, Ju, V1, Ju, V1,
    V1, 1 / 2, ![10, 0], Ω, mΩ, μ, hμ, eu, vu, ed, vd, w, hunst, hZs, hZu, hP, hdare, hgain, hAc,
    hschur, hstein, hZ, ⟨by norm_num, by norm_num⟩, fun h ↦ by simpa using congr_fun h 0, hJu_pos,
    hV1_pos, hDiff_pos, hJu_pos, hV1_pos, hDiff_pos, hV1_pos, by linarith, by linarith,
    by linarith, by linarith, hNoise, fun ξu ξd hbin ↦ ⟨fun k ↦ ?_, ?_⟩⟩
  · rw [repaired_joint_contraction_iff hZ.posSemidef (1 / 2) (hbin k).1 (hbin k).2
      ![10, 0] hNoise]
    have hξu0 : 0 ≤ ξu (k + 1) := by rcases (hbin k).1 with h | h <;> linarith
    have hξd0 : 0 ≤ ξd (k + 1) := by rcases (hbin k).2 with h | h <;> linarith
    linarith [mul_nonneg hξu0
        (by linarith : 0 ≤ ulVarianceGain witnessA 1 witnessPhi witnessZ Ju V1),
      mul_nonneg hξd0 (by linarith : 0 ≤ dlVarianceGain 1 witnessZ Ju V1)]
  · have hsup1 : ∀ {z : ℕ → ℝ}, (∀ k, z (k + 1) ≤ 1) → cesaroLimsup z ≤ ((1 : ℝ) : EReal) :=
      fun hz ↦ (cesaroLimsup_mono hz).trans_eq (cesaroLimsup_const 1)
    refine ⟨(hsup1 fun k ↦ by rcases (hbin k).1 with h | h <;> linarith).trans_lt ?_,
      (hsup1 fun k ↦ by rcases (hbin k).2 with h | h <;> linarith).trans_lt ?_,
      (hsup1 fun k ↦ by rcases (hbin k).1 with hu | hu <;> rcases (hbin k).2 with hd | hd <;>
        simp [hu, hd]).trans_lt ?_⟩ <;> rw [cesaroLimsup_const, EReal.coe_lt_coe_iff]
    · rw [paperUlThreshold, lt_div_iff₀ (by linarith)]; linarith
    · rw [paperDlThreshold, lt_div_iff₀ (by linarith)]; linarith
    · rw [paperCoupledThreshold, lt_div_iff₀ (by linarith)]; linarith

/-- Non-scalar `Fin 2` stabilizing DARE and Stein witness with $\zeta \in (0, 1]$,
positive-definite covariances satisfying $\mathcal{J}^u \succ V^u \succ 0$ and
$\mathcal{J}^d \succ V^d \succ 0$, positive variance-gain denominators, and Gaussian $L^2(\mu)$
noises where both grouped-numerator and exact Cesàro threshold inequalities hold while initial
per-step Lyapunov contraction fails. -/
theorem lemma2_converse_counterexample :
    ∃ (A B Zs Zu P Φ Ac Z Ju Vu Jd Vd W : Matrix (Fin 2) (Fin 2) ℝ) (ζ : ℝ) (xHat : Fin 2 → ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (eu vu ed vd w : Ω → Fin 2 → ℝ) (ξu ξd : ℕ → ℝ),
      IsOpenLoopUnstable A ∧ Zs.PosDef ∧ Zu.PosDef ∧ P.PosDef ∧
      Matrix.IsStabilizingDARE A B Zs Zu P ∧ Φ = Matrix.lqrGain A B Zu P ∧
      Ac = closedLoopMatrix A B Φ ∧ Ac.IsSchurStable ∧ (Acᵀ * Z * Ac - Z = -1) ∧ Z.PosDef ∧
      ζ ∈ Set.Ioc (0 : ℝ) 1 ∧ xHat ≠ 0 ∧ Ju.PosDef ∧ Vu.PosDef ∧ (Ju - Vu).PosDef ∧
      Jd.PosDef ∧ Vd.PosDef ∧ (Jd - Vd).PosDef ∧ W.PosDef ∧ 0 < paperUlDenom B Φ Z Ju Vu ∧
      0 < paperDlDenom B Z Jd Vd ∧ 0 < ulVarianceGain A B Φ Z Ju Vu ∧
      0 < dlVarianceGain B Z Jd Vd ∧ IsStepNoiseRealization μ Ju Vu Jd Vd W eu vu ed vd w ∧
      (∀ k, (ξu (k + 1) = 0 ∨ ξu (k + 1) = 1) ∧ (ξd (k + 1) = 0 ∨ ξd (k + 1) = 1)) ∧
      cesaroLimsup (fun _ ↦ paperUlThreshold A B Φ Z ζ xHat Ju Vu Jd W) ≤ cesaroLimsup ξu ∧
      cesaroLimsup (fun _ ↦ paperDlThreshold A B Φ Z ζ xHat Ju Jd Vd W) ≤ cesaroLimsup ξd ∧
      cesaroLimsup (fun _ ↦ paperCoupledThreshold A B Φ Z ζ xHat Ju Vu Jd Vd W) ≤
        cesaroLimsup (fun k ↦ ξu k * ξd k) ∧
      cesaroLimsup (fun _ ↦ repairedUlThreshold A B Φ Z ζ xHat Ju Vu Jd W) ≤ cesaroLimsup ξu ∧
      cesaroLimsup (fun _ ↦ repairedDlThreshold A B Φ Z ζ xHat Ju Jd Vd W) ≤ cesaroLimsup ξd ∧
      cesaroLimsup (fun _ ↦ repairedCoupledThreshold A B Φ Z ζ xHat Ju Vu Jd Vd W) ≤
        cesaroLimsup (fun k ↦ ξu k * ξd k) ∧
      ζ * ∫ ω, quadLyapunov Z (xHat - eu ω) ∂μ <
        ∫ ω, quadLyapunov Z (regimeNextState A B Φ (ξu 1) (ξd 1) (xHat - eu ω)
          (xHat - eu ω + vu ω) xHat (vd ω) (ed ω) (w ω)) ∂μ := by
  obtain ⟨_, hunst, hZs, hZu, hP, hdare, hgain, hAc, hschur, hstein, hZ⟩ := witness_plant_props
  obtain ⟨hpU, hpD, hgU, hrep, hpap⟩ := witness_eval_formulas 4 28 5 1 1
  let Ju := Matrix.diagonal ![(4 : ℝ), 28]; let Jd := Matrix.diagonal ![(5 : ℝ), 5]
  let V1 := Matrix.diagonal ![(1 : ℝ), 1]; let ξ : ℕ → ℝ := fun k ↦ if k ≤ 1 then 0 else 1
  have hJu_pos : Ju.PosDef := posDef_diag2 (by norm_num) (by norm_num)
  have hJd_pos : Jd.PosDef := posDef_diag2 (by norm_num) (by norm_num)
  have hV1_pos : V1.PosDef := posDef_diag2 (by norm_num) (by norm_num)
  have hJu_sub : (Ju - V1).PosDef := sub_diag2 4 28 1 1 ▸ posDef_diag2 (by norm_num) (by norm_num)
  have hJd_sub : (Jd - V1).PosDef := sub_diag2 5 5 1 1 ▸ posDef_diag2 (by norm_num) (by norm_num)
  obtain ⟨Ω, mΩ, μ, hμ, eu, vu, ed, vd, w, hNoise⟩ := exists_gaussian_stepNoise_fin_two
    hJu_pos.posSemidef hV1_pos.posSemidef hJd_pos.posSemidef hV1_pos.posSemidef hV1_pos.posSemidef
  have hgD := (paperDlDenom_eq_dlVarianceGain 1 witnessZ Jd V1).symm.trans hpD
  have hξ_bin : ∀ k, ξ (k + 1) = 0 ∨ ξ (k + 1) = 1 := fun k ↦ by dsimp [ξ]; split_ifs <;> simp
  have hξ_sq : (fun k ↦ ξ k * ξ k) = ξ := funext fun k ↦ by dsimp [ξ]; split_ifs <;> norm_num
  have hξ_mean : ∀ K : ℕ, 1 ≤ K → cesaroMean ξ K = 1 - (K : ℝ)⁻¹ := fun K hK ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    have ht : ∑ x ∈ Finset.range m, ξ (x + 1 + 1) = (m : ℝ) := by
      rw [Finset.sum_congr rfl fun x _ ↦
        show ξ (x + 1 + 1) = (1 : ℝ) by simp [ξ, show ¬ x + 1 + 1 ≤ 1 by omega]]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hKne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [cesaroMean_def, Finset.sum_range_succ', ht, show ξ (0 + 1) = 0 by simp [ξ], add_zero,
      Nat.cast_add, Nat.cast_one]; field_simp [hKne]; ring
  have hξ_tendsto : Tendsto (cesaroMean ξ) atTop (𝓝 1) := by
    have h0 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa using h0.congr' (eventually_atTop.mpr ⟨1, fun K hK ↦ (hξ_mean K hK).symm⟩)
  have hξ_sup : cesaroLimsup ξ = ((1 : ℝ) : EReal) := by
    rw [← coe_cesaroLimsupReal_eq_cesaroLimsup (a := 0) (b := 1)
      (fun k ↦ by rcases hξ_bin k with h | h <;> linarith)
      (fun k ↦ by rcases hξ_bin k with h | h <;> linarith),
      cesaroLimsupReal_def, hξ_tendsto.limsup_eq]
  have hconst_le : ∀ {c : ℝ}, c ≤ 1 → cesaroLimsup (fun _ ↦ c) ≤ ((1 : ℝ) : EReal) :=
    fun hc ↦ (cesaroLimsup_const _).trans_le (EReal.coe_le_coe_iff.mpr hc)
  refine ⟨witnessA, 1, witnessZs, 1, witnessP, witnessPhi, witnessAc, witnessZ, Ju, V1, Jd, V1,
    V1, 1, ![1, 0], Ω, mΩ, μ, hμ, eu, vu, ed, vd, w, ξ, ξ, hunst, hZs, hZu, hP, hdare, hgain, hAc,
    hschur, hstein, hZ, ⟨by norm_num, le_rfl⟩, fun h ↦ by simpa using congr_fun h 0, hJu_pos,
    hV1_pos, hJu_sub, hJd_pos, hV1_pos, hJd_sub, hV1_pos, by linarith, by linarith, by linarith,
    by linarith, hNoise, fun k ↦ ⟨hξ_bin k, hξ_bin k⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hξ_sup]; exact hconst_le (by rw [paperUlThreshold, hpap, hpU]; norm_num)
  · rw [hξ_sup]; exact hconst_le (by rw [paperDlThreshold, hpap, hpD]; norm_num)
  · rw [hξ_sq, hξ_sup]; exact hconst_le (by rw [paperCoupledThreshold, hpap, hpU, hpD]; norm_num)
  · rw [hξ_sup]; exact hconst_le (by rw [repairedUlThreshold, hrep, hgU]; norm_num)
  · rw [hξ_sup]; exact hconst_le (by rw [repairedDlThreshold, hrep, hgD]; norm_num)
  · rw [hξ_sq, hξ_sup]
    exact hconst_le (by rw [repairedCoupledThreshold, hrep, hgU, hgD]; norm_num)
  · refine lt_of_not_ge fun hle ↦ ?_
    rw [show ξ 1 = 0 by simp [ξ], repaired_joint_contraction_iff hZ.posSemidef 1 (Or.inl rfl)
      (Or.inl rfl) ![1, 0] hNoise, hrep] at hle; norm_num at hle

/-- Counterexample showing `hlim` in `cesaroLimsupReal_drift_nonpos_iff` is required. -/
theorem cesaroLimsupReal_drift_converse_oscillating_counterexample :
    ∃ (mSeq ξ : ℕ → ℝ) (g : ℝ), 0 < g ∧ (∀ k, 0 ≤ mSeq (k + 1) ∧ mSeq (k + 1) ≤ 1) ∧
      (∀ k, ξ (k + 1) = 0 ∨ ξ (k + 1) = 1) ∧ (¬ ∃ b, Tendsto (cesaroMean ξ) atTop (𝓝 b)) ∧
      cesaroLimsupReal mSeq < cesaroLimsupReal ξ ∧ cesaroLimsupReal mSeq ≤ cesaroLimsupReal ξ ∧
      0 < cesaroLimsupReal (fun k ↦ g * (mSeq k - ξ k)) := by
  let ξ : ℕ → ℝ := fun n ↦ if Nat.log 3 (n - 1) % 2 = 0 then 1 else 0
  let mSeq : ℕ → ℝ := fun _ ↦ 1 / 2; let drift : ℕ → ℝ := fun k ↦ (1 : ℝ) * (mSeq k - ξ k)
  have hb : ∀ k, (ξ (k + 1) = 0 ∨ ξ (k + 1) = 1) ∧ 0 ≤ ξ (k + 1) ∧ ξ (k + 1) ≤ 1 := fun _ ↦ by
    dsimp [ξ]; split_ifs <;> norm_num
  have hblk (r) : ∑ k ∈ Finset.range (3 ^ (r + 1)), ξ (k + 1) =
      (∑ k ∈ Finset.range (3 ^ r), ξ (k + 1)) + 2 * (3 : ℝ) ^ r * if r % 2 = 0 then 1 else 0 := by
    have hc : ∑ x ∈ Finset.range (2 * 3 ^ r), ξ (3 ^ r + x + 1) =
        ∑ _ ∈ Finset.range (2 * 3 ^ r), if r % 2 = 0 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun x hx ↦ by
        have := Finset.mem_range.mp hx; have := Nat.one_le_pow r 3 (by decide)
        have hl : Nat.log 3 (3 ^ r + x) = r := (Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr
          ⟨by omega, by rw [Nat.pow_succ]; omega⟩
        simp [ξ, hl]
    rw [show 3 ^ (r + 1) = 3 ^ r + 2 * 3 ^ r by ring, Finset.sum_range_add, hc, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hm_sup : cesaroLimsupReal mSeq = 1 / 2 := EReal.coe_injective
    ((coe_cesaroLimsupReal_eq_cesaroLimsup (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)).trans
      (cesaroLimsup_const _))
  have hp3 (N m) (hm : N ≤ m) : N ≤ 3 ^ m := (Nat.lt_two_pow_self).le.trans
    ((Nat.pow_le_pow_left (by decide) N).trans (Nat.pow_le_pow_right (by decide) hm))
  have hmd (K) (hK : 1 ≤ K) : cesaroMean drift K = 1 / 2 - cesaroMean ξ K := by
    have : (K : ℝ) ≠ 0 := by positivity
    simp only [cesaroMean_def, drift, mSeq, one_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]; field_simp
  have hξ_sup : 2 / 3 ≤ cesaroLimsupReal ξ := Filter.le_limsup_of_frequently_le
    (Filter.frequently_atTop.mpr fun N ↦ ⟨3 ^ (2 * N + 1), hp3 N _ (by omega), by
      rw [cesaroMean_def, hblk (2 * N), show (2 * N) % 2 = 0 by omega, Nat.cast_pow,
        Nat.cast_ofNat, le_inv_mul_iff₀ (by positivity), pow_succ (3 : ℝ) (2 * N)]
      simp only [↓reduceIte, mul_one]
      linarith [Finset.sum_nonneg (s := Finset.range (3 ^ (2 * N))) fun k _ ↦ (hb k).2.1]⟩)
    ⟨1, eventually_atTop.mpr ⟨1, fun _ hK ↦
      (cesaroMean_mem_Icc (fun k ↦ (hb k).2.1) (fun k ↦ (hb k).2.2) hK).2⟩⟩
  have hd_pos : 0 < cesaroLimsupReal drift := (by norm_num : (0 : ℝ) < 1 / 6).trans_le
    (Filter.le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun N ↦ ⟨3 ^ (2 * N + 2),
      hp3 N _ (by omega), by
        rw [hmd _ (Nat.one_le_pow _ 3 (by decide)), le_sub_comm, cesaroMean_def,
          show 2 * N + 2 = (2 * N + 1) + 1 by omega, hblk (2 * N + 1),
          show (2 * N + 1) % 2 = 1 by omega, Nat.cast_pow, Nat.cast_ofNat,
          inv_mul_le_iff₀ (by positivity), pow_succ (3 : ℝ) (2 * N + 1)]
        have hle := Finset.sum_le_card_nsmul (Finset.range (3 ^ (2 * N + 1)))
          (fun k ↦ ξ (k + 1)) 1 fun k _ ↦ (hb k).2.2
        simp only [Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at hle
        simp only [one_ne_zero, ↓reduceIte, mul_zero, add_zero]; linarith⟩)
      ⟨1 / 2, eventually_atTop.mpr ⟨1, fun K hK ↦ by
        change cesaroMean drift K ≤ 1 / 2; rw [hmd K hK]
        linarith [(cesaroMean_mem_Icc (fun k ↦ (hb k).2.1) (fun k ↦ (hb k).2.2) hK).1]⟩⟩)
  have hm : ∀ k, 0 ≤ mSeq (k + 1) ∧ mSeq (k + 1) ≤ 1 := fun _ ↦ by dsimp [mSeq]; norm_num
  exact ⟨mSeq, ξ, 1, zero_lt_one, hm, fun k ↦ (hb k).1, fun ⟨_, hl⟩ ↦ not_le_of_gt hd_pos
    ((cesaroLimsupReal_drift_nonpos_iff zero_lt_one (fun k ↦ (hm k).1) (fun k ↦ (hm k).2)
      (fun k ↦ (hb k).2.1) (fun k ↦ (hb k).2.2) hl).mpr (by linarith)), by linarith, by linarith,
    hd_pos⟩

/-- Non-scalar `Fin 2` witness (`m = Unit`) showing `hcoupl` is sharp for decoupled P1-to-P2. -/
theorem isP1Feasible_decoupled_not_isP2Feasible_counterexample :
    ∃ (A B Zs Zu P Φ Ac Z Ju Vu Jd Vd W : Matrix (Fin 2) (Fin 2) ℝ)
      (ζ PuMax PdMax snrThU snrThD N₀ : ℝ) (xHat : Fin 2 → ℝ)
      (Hu Hd : Unit → ℕ → Matrix (Fin 2) (Fin 2) ℝ) (αu αd Pu Pd : Unit → ℕ → ℝ) (Ω : Type)
      (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (eu vu ed vd w : Ω → Fin 2 → ℝ), A 0 0 ≠ A 1 1 ∧ IsOpenLoopUnstable A ∧ Zs.PosDef ∧
      Zu.PosDef ∧ P.PosDef ∧ Matrix.IsStabilizingDARE A B Zs Zu P ∧ Φ = Matrix.lqrGain A B Zu P ∧
      Ac = closedLoopMatrix A B Φ ∧ Ac.IsSchurStable ∧ (Acᵀ * Z * Ac - Z = -1) ∧ Z.PosDef ∧
      ζ ∈ Set.Ioc (0 : ℝ) 1 ∧ 0 < PuMax ∧ 0 < PdMax ∧ 0 < snrThU ∧ 0 < snrThD ∧ 0 < N₀ ∧
      xHat ≠ 0 ∧ Ju.PosDef ∧ Vu.PosDef ∧ (Ju - Vu).PosDef ∧ Jd.PosDef ∧ Vd.PosDef ∧
      (Jd - Vd).PosDef ∧ W.PosDef ∧ 0 < paperUlDenom B Φ Z Ju Vu ∧ 0 < paperDlDenom B Z Jd Vd ∧
      0 < ulVarianceGain A B Φ Z Ju Vu ∧ 0 < dlVarianceGain B Z Jd Vd ∧
      IsStepNoiseRealization μ Ju Vu Jd Vd W eu vu ed vd w ∧
      (∀ i k, αu i (k + 1) = 1 ∧ αd i (k + 1) = 0) ∧
      (∀ k, ∫ ω, quadLyapunov Z (regimeNextState A B Φ (αu () (k + 1)) (αd () (k + 1))
          (xHat - eu ω) (xHat - eu ω + vu ω) xHat (vd ω) (ed ω) (w ω)) ∂μ ≤
        ζ * ∫ ω, quadLyapunov Z (xHat - eu ω) ∂μ) ∧
      IsP1Feasible (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ Φ) (fun _ ↦ Z) (fun _ ↦ ζ) PuMax PdMax snrThU
        snrThD N₀ Hu Hd (fun _ _ ↦ xHat) (fun _ _ ↦ Ju) (fun _ _ ↦ Vu) (fun _ _ ↦ Jd)
        (fun _ _ ↦ Vd) (fun _ ↦ W) αu αd Pu Pd ∧
      ¬ IsP2Feasible PuMax PdMax snrThU snrThD N₀ Hu Hd
        (fun _ _ ↦ paperUlThreshold A B Φ Z ζ xHat Ju Vu Jd W)
        (fun _ _ ↦ paperDlThreshold A B Φ Z ζ xHat Ju Jd Vd W)
        (fun _ _ ↦ paperCoupledThreshold A B Φ Z ζ xHat Ju Vu Jd Vd W) αu αd Pu Pd ∧
      ¬ IsP2Feasible PuMax PdMax snrThU snrThD N₀ Hu Hd
        (fun _ _ ↦ repairedUlThreshold A B Φ Z ζ xHat Ju Vu Jd W)
        (fun _ _ ↦ repairedDlThreshold A B Φ Z ζ xHat Ju Jd Vd W)
        (fun _ _ ↦ repairedCoupledThreshold A B Φ Z ζ xHat Ju Vu Jd Vd W) αu αd Pu Pd := by
  obtain ⟨hne, hunst, hZs, hZu, hP, hdare, hgain, hAc, hschur, hstein, hZ⟩ := witness_plant_props
  obtain ⟨hpU, hpD, hgU, hrep, hpap⟩ := witness_eval_formulas 8 2 2 1 1
  let Ju := Matrix.diagonal ![(8 : ℝ), 2]; let Jd := Matrix.diagonal ![(2 : ℝ), 2]
  let V1 := Matrix.diagonal ![(1 : ℝ), 1]; have hV1 := posDef_diag2 zero_lt_one zero_lt_one
  have hJu := posDef_diag2 (by norm_num : (0 : ℝ) < 8) zero_lt_two
  have hJd := posDef_diag2 zero_lt_two zero_lt_two
  obtain ⟨Ω, mΩ, μ, hμ, eu, vu, ed, vd, w, hNoise⟩ := exists_gaussian_stepNoise_fin_two
    hJu.posSemidef hV1.posSemidef hJd.posSemidef hV1.posSemidef hV1.posSemidef
  have hgD := (paperDlDenom_eq_dlVarianceGain 1 witnessZ Jd V1).symm.trans hpD
  have hsnr : 1 ≤ channelSNR 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 := by
    rw [channelSNR_def, show ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = Real.sqrt 2 by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]; congr 1; simp [Fin.sum_univ_two]
      norm_num, Real.sq_sqrt zero_le_two]; norm_num
  have hcl {c : ℝ} (hc : 0 < c) : ¬ cesaroLimsup (fun _ ↦ clampUnit c) ≤
      cesaroLimsup (fun _ ↦ (0 : ℝ)) := by
    rw [cesaroLimsup_const, cesaroLimsup_const, EReal.coe_le_coe_iff, not_le, clampUnit_def]
    exact lt_of_lt_of_le (lt_min hc zero_lt_one) (le_max_left _ _)
  refine ⟨witnessA, 1, witnessZs, 1, witnessP, witnessPhi, witnessAc, witnessZ, Ju, V1, Jd, V1,
    V1, 1, 1, 1, 1, 1, 1, ![1, 0], fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 1, fun _ _ ↦ 0,
    fun _ _ ↦ 1, fun _ _ ↦ 1, Ω, mΩ, μ, hμ, eu, vu, ed, vd, w, hne, hunst, hZs, hZu, hP, hdare,
    hgain, hAc, hschur, hstein, hZ, ⟨zero_lt_one, le_rfl⟩, zero_lt_one, zero_lt_one, zero_lt_one,
    zero_lt_one, zero_lt_one, fun h ↦ by simpa using congr_fun h 0, hJu, hV1,
    sub_diag2 8 2 1 1 ▸ posDef_diag2 (by norm_num) (by norm_num), hJd, hV1,
    sub_diag2 2 2 1 1 ▸ posDef_diag2 (by norm_num) (by norm_num), hV1, by linarith, by linarith,
    by linarith, by linarith, hNoise, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ ↦ by
      rw [repaired_joint_contraction_iff hZ.posSemidef 1 (Or.inr rfl) (Or.inl rfl) ![1, 0] hNoise]
      linarith, ⟨fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun _ _ ↦ hsnr,
      fun _ _ ↦ hsnr, fun _ _ ↦ Or.inr rfl, fun _ ↦ by simp, fun _ _ ↦ Or.inl rfl,
      fun _ ↦ by simp, fun _ _ ↦ by
        rw [txIndicator_channelSNR_eq_of_ge _ _ _ hsnr,
          txIndicator_channelSNR_eq_of_ge _ _ _ hsnr]
        linarith [openLoopLyapunovExp_sub_eq_repairedStabilityNumerator witnessA 1 witnessPhi
          witnessZ 1 ![1, 0] Ju Jd V1]⟩,
    fun h ↦ hcl (div_pos (by linarith) (by linarith)) (h.2.1 ()),
    fun h ↦ hcl (div_pos (by linarith) (by linarith)) (h.2.1 ())⟩

end Counterexamples

end Papers.arxiv_2101_11647
