module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Newman, Julianne Chung, Matthias
   Chung, Lars Ruthotto, "slimTrain---A Stochastic Approximation Method for Training Separable
   Deep Neural Networks", arXiv:2109.14002, https://arxiv.org/abs/2109.14002, DOI:
   https://doi.org/10.1137/21m1452512. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_14002.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Moments.Variance

/-!
# Closed-Form Elimination for the Stochastic Linear Tikhonov Problem

Formalization of Section 2.1 and Appendix A of
Newman, Chung, Chung, and Ruthotto (`arXiv:2109.14002`):

1. **Feature and target moments (`featureMean`, `featureCov`, `targetMean`, `targetCov`,
   `targetFeatureCross`, `featureRegularizedGram`, `optimalLinearWeights`)**: second-moment
   decomposition, positive semidefiniteness, and positive definiteness for `0 < lam`.
2. **Appendix A derivation and variable-projection elimination**: full moment–trace expansion of
   `separableLSObj`, Fréchet derivative with respect to `W` via `frobeniusInnerCLM`, normal
   equation `Ŵ(θ) (Σ_y(θ) + μ_y(θ) μ_y(θ)ᵀ + lam • I) = E[c F(y, θ)ᵀ]`, quadratic excess, unique
   global optimality, and equivalence between joint minimization of `separableLSObj` and
   minimization of `reducedLSObj`.

## Main declarations

- `Papers.arxiv_2109_14002.frobeniusInnerCLM`,
  `Papers.arxiv_2109_14002.featureMean`,
  `Papers.arxiv_2109_14002.featureCov`,
  `Papers.arxiv_2109_14002.targetMean`,
  `Papers.arxiv_2109_14002.targetCov`,
  `Papers.arxiv_2109_14002.targetFeatureCross`,
  `Papers.arxiv_2109_14002.featureRegularizedGram`,
  `Papers.arxiv_2109_14002.optimalLinearWeights`,
  `Papers.arxiv_2109_14002.reducedLSObj`.
- `Papers.arxiv_2109_14002.separableLSObj_eq_moment_trace`,
  `Papers.arxiv_2109_14002.hasFDerivAt_separableLSObj_weights`,
  `Papers.arxiv_2109_14002.optimalLinearWeights_mul_featureRegularizedGram`,
  `Papers.arxiv_2109_14002.separableLSObj_sub_optimalLinearWeights`,
  `Papers.arxiv_2109_14002.forall_separableLSObj_le_iff_eq_optimalLinearWeights_of_posDef`,
  `Papers.arxiv_2109_14002.forall_separableLSObj_le_iff_eq_optimalLinearWeights`,
  `Papers.arxiv_2109_14002.forall_separableLSObj_le_iff_reducedLSObj`.

## Source correspondence

Corresponds to `slimTrain_arXiv.tex`:
- Section 2.1 (`\label{eqn:objFctnReducedphi}`,
  lines 169–185): `optimalLinearWeights`, `reducedLSObj`,
  `forall_separableLSObj_le_iff_eq_optimalLinearWeights`,
  `forall_separableLSObj_le_iff_reducedLSObj`.
- Appendix A (`\label{sec:stochlinearTik}`, lines 656–677): `featureMean`, `featureCov`,
  `targetMean`, `targetCov`, `targetFeatureCross`, `featureRegularizedGram`,
  `separableLSObj_eq_moment_trace`, `hasFDerivAt_separableLSObj_weights`,
  `optimalLinearWeights_mul_featureRegularizedGram`, `separableLSObj_sub_optimalLinearWeights`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_14002

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

section StochasticLinearTikhonov

private lemma frob_inner_eq_trace_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma frob_inner_mul_hermitian {m n : Type*} [Fintype m] [Fintype n]
    {G : Matrix n n ℝ} (hG : G.IsHermitian) (A B : Matrix m n ℝ) :
    ⟪A * G, B⟫_ℝ = (B * G * Aᵀ).trace := by
  have hGt : Gᵀ = G := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hG.eq
  rw [frob_inner_eq_trace_transpose_mul, Matrix.transpose_mul, hGt, Matrix.mul_assoc,
    Matrix.trace_mul_comm G, Matrix.mul_assoc, Matrix.trace_mul_comm Aᵀ]

private lemma trace_mul_posSemidef_mul_transpose_nonneg {m n : Type*} [Fintype m] [Fintype n]
    {G : Matrix n n ℝ} (hG : G.PosSemidef) (Δ : Matrix m n ℝ) : 0 ≤ (Δ * G * Δᵀ).trace := by
  have hrow : ∀ i : m, 0 ≤ (fun j ↦ Δ i j) ⬝ᵥ (G *ᵥ fun j ↦ Δ i j) := fun i ↦ by
    simpa only [star_trivial] using hG.dotProduct_mulVec_nonneg (fun j ↦ Δ i j)
  have hident : (∑ i : m, (fun j ↦ Δ i j) ⬝ᵥ (G *ᵥ fun j ↦ Δ i j)) = (Δ * G * Δᵀ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      dotProduct, Matrix.mulVec, mul_sum, sum_mul]
    exact sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_comm]; exact sum_congr rfl fun l _ ↦ sum_congr rfl fun j _ ↦ by ring
  rw [← hident]; exact Finset.sum_nonneg fun i _ ↦ hrow i

private lemma trace_mul_posDef_mul_transpose_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n]
    {G : Matrix n n ℝ} (hG : G.PosDef) (Δ : Matrix m n ℝ) : (Δ * G * Δᵀ).trace = 0 ↔ Δ = 0 := by
  have hident : (Δ * G * Δᵀ).trace =
      ∑ i : m, (fun j ↦ Δ i j) ⬝ᵥ (G *ᵥ fun j ↦ Δ i j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      dotProduct, Matrix.mulVec, mul_sum, sum_mul]
    exact sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_comm]; exact sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ by ring
  rw [hident, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by
    simpa only [star_trivial] using hG.posSemidef.dotProduct_mulVec_nonneg (fun j ↦ Δ i j)]
  refine ⟨fun h ↦ ?_, fun h i _ ↦ by subst h; simp⟩
  ext i j
  have hi := h i (mem_univ i)
  by_contra hne
  have hrow_ne : (fun l ↦ Δ i l) ≠ 0 := fun h0 ↦ hne (congrFun h0 j)
  have hpos : 0 < (fun l ↦ Δ i l) ⬝ᵥ (G *ᵥ fun l ↦ Δ i l) := by
    simpa only [star_trivial] using hG.dotProduct_mulVec_pos hrow_ne
  linarith

/-- Continuous `ℝ`-linear functional `Δ ↦ ⟪G, Δ⟫_ℝ` representing `innerSL ℝ G` on `Matrix m n ℝ`
equipped with `Matrix.module` and the Frobenius norm. -/
def frobeniusInnerCLM {m n : Type*} [Fintype m] [Fintype n] (G : Matrix m n ℝ) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Δ ↦ ⟪G, Δ⟫_ℝ
      map_add' := fun _ _ ↦ inner_add_right _ _ _
      map_smul' := fun c X ↦ by
        rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
          RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Matrix.smul_apply, smul_eq_mul]; ring }

theorem frobeniusInnerCLM_def {m n : Type*} [Fintype m] [Fintype n] (G Δ : Matrix m n ℝ) :
    frobeniusInnerCLM G Δ = ⟪G, Δ⟫_ℝ := by rfl

@[simp, grind =]
theorem frobeniusInnerCLM_apply {m n : Type*} [Fintype m] [Fintype n] (G Δ : Matrix m n ℝ) :
    frobeniusInnerCLM G Δ = ⟪G, Δ⟫_ℝ := by rfl

@[simp]
theorem frobeniusInnerCLM_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobeniusInnerCLM (0 : Matrix m n ℝ) = 0 := by ext Δ; simp

private lemma hasFDerivAt_of_quad_trace {m n : Type*} [Fintype m] [Fintype n]
    {J : Matrix m n ℝ → ℝ} {G : Matrix n n ℝ} {R W : Matrix m n ℝ} (hG : G.IsHermitian)
    (hquad : ∀ Δ : Matrix m n ℝ, J (W + Δ) = J W + ⟪R, Δ⟫_ℝ + (1 / 2 : ℝ) * (Δ * G * Δᵀ).trace) :
    HasFDerivAt J (frobeniusInnerCLM R) W := by
  refine hasFDerivAt_iff_tendsto.mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (f := fun W' : Matrix m n ℝ ↦
      ‖W' - W‖⁻¹ * ‖J W' - J W - (frobeniusInnerCLM R) (W' - W)‖)
    (h := fun W' : Matrix m n ℝ ↦ ((1 / 2 : ℝ) * ‖G‖) * ‖W' - W‖) ?_
    (fun _ ↦ by positivity) fun W' ↦ ?_
  · rw [Metric.tendsto_nhds]
    intro ε hε
    refine Metric.eventually_nhds_iff.mpr ⟨ε / ((1 / 2 : ℝ) * ‖G‖ + 1), by positivity,
      fun W' hW' ↦ ?_⟩
    rw [dist_eq_norm] at hW'; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hle : ((1 / 2 : ℝ) * ‖G‖) * ‖W' - W‖ ≤ ((1 / 2 : ℝ) * ‖G‖ + 1) * ‖W' - W‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hlt : ((1 / 2 : ℝ) * ‖G‖ + 1) * ‖W' - W‖ <
        ((1 / 2 : ℝ) * ‖G‖ + 1) * (ε / ((1 / 2 : ℝ) * ‖G‖ + 1)) :=
      mul_lt_mul_of_pos_left hW' (by positivity)
    have heq : ((1 / 2 : ℝ) * ‖G‖ + 1) * (ε / ((1 / 2 : ℝ) * ‖G‖ + 1)) = ε :=
      mul_div_cancel₀ ε (by positivity)
    linarith
  · dsimp only; set Δ := W' - W
    have hJW' :
        J W' - J W - (frobeniusInnerCLM R) Δ = (1 / 2 : ℝ) * (Δ * G * Δᵀ).trace := by
      have h1 := hquad Δ; rw [show W + Δ = W' by simp [Δ]] at h1
      rw [frobeniusInnerCLM_apply]; linarith
    rw [hJW', ← frob_inner_mul_hermitian hG Δ Δ]
    have htr : ‖(1 / 2 : ℝ) * ⟪Δ * G, Δ⟫_ℝ‖ ≤ ((1 / 2 : ℝ) * ‖G‖) * ‖Δ‖ ^ 2 := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc (1 / 2 : ℝ) * |⟪Δ * G, Δ⟫_ℝ|
          ≤ (1 / 2 : ℝ) * (‖Δ * G‖ * ‖Δ‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
        _ ≤ (1 / 2 : ℝ) * ((‖Δ‖ * ‖G‖) * ‖Δ‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul Δ G) (norm_nonneg Δ))
              (by positivity)
        _ = ((1 / 2 : ℝ) * ‖G‖) * ‖Δ‖ ^ 2 := by ring
    by_cases h0 : ‖Δ‖ = 0
    · simp [h0]
    · have hpos : 0 < ‖Δ‖ := lt_of_le_of_ne (norm_nonneg Δ) (Ne.symm h0)
      calc ‖Δ‖⁻¹ * ‖(1 / 2 : ℝ) * ⟪Δ * G, Δ⟫_ℝ‖
          ≤ ‖Δ‖⁻¹ * (((1 / 2 : ℝ) * ‖G‖) * ‖Δ‖ ^ 2) :=
            mul_le_mul_of_nonneg_left htr (by positivity)
        _ = ((1 / 2 : ℝ) * ‖G‖) * ‖Δ‖ := by field_simp [hpos.ne']

section MomentDefs

variable {Ω Y Θ nTarget nOut : Type*} [MeasurableSpace Ω]

/-- Feature mean `μ_y(θ) = E[F(y, θ)]` under `μ`. -/
def featureMean [Fintype nOut] (μ : Measure Ω) (F : Y → Θ → EuclideanSpace ℝ nOut)
    (y : Ω → Y) (θ : Θ) : nOut → ℝ := (∫ ω, F (y ω) θ ∂μ).ofLp

theorem featureMean_def [Fintype nOut] (μ : Measure Ω) (F : Y → Θ → EuclideanSpace ℝ nOut)
    (y : Ω → Y) (θ : Θ) :
    featureMean μ F y θ = (∫ ω, F (y ω) θ ∂μ).ofLp := by rfl

theorem featureMean_apply [Fintype nOut] {μ : Measure Ω}
    {F : Y → Θ → EuclideanSpace ℝ nOut} {y : Ω → Y} {θ : Θ}
    (hF : Integrable (fun ω ↦ F (y ω) θ) μ) (j : nOut) :
    featureMean μ F y θ j = ∫ ω, F (y ω) θ j ∂μ := by
  simpa only [featureMean, EuclideanSpace.coe_proj] using
    ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hF).symm

/-- Centered feature covariance matrix `Σ_y(θ) = TauCeti.covMatrix (μ.map fun ω ↦ F (y ω) θ)`. -/
def featureCov (μ : Measure Ω) (F : Y → Θ → EuclideanSpace ℝ nOut)
    (y : Ω → Y) (θ : Θ) : Matrix nOut nOut ℝ :=
  TauCeti.covMatrix (μ.map fun ω ↦ F (y ω) θ)

theorem featureCov_def (μ : Measure Ω) (F : Y → Θ → EuclideanSpace ℝ nOut)
    (y : Ω → Y) (θ : Θ) :
    featureCov μ F y θ = TauCeti.covMatrix (μ.map fun ω ↦ F (y ω) θ) := by rfl

@[simp, grind =]
theorem featureCov_apply (μ : Measure Ω) (F : Y → Θ → EuclideanSpace ℝ nOut)
    (y : Ω → Y) (θ : Θ) (i j : nOut) :
    featureCov μ F y θ i j =
      cov[fun z : EuclideanSpace ℝ nOut ↦ z i, fun z ↦ z j; μ.map fun ω ↦ F (y ω) θ] := by
  rw [featureCov_def, TauCeti.covMatrix_apply]

/-- Centered integral representation of `featureCov` for square-integrable features on a
finite measure space. -/
theorem featureCov_apply_eq_integral [Fintype nOut] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Y → Θ → EuclideanSpace ℝ nOut} {y : Ω → Y} {θ : Θ}
    (hF : MemLp (fun ω ↦ F (y ω) θ) 2 μ) (i j : nOut) :
    featureCov μ F y θ i j =
      ∫ ω, (F (y ω) θ i - featureMean μ F y θ i) *
        (F (y ω) θ j - featureMean μ F y θ j) ∂μ := by
  rw [featureCov_def, ← crossCovMatrix_self_eq_covMatrix_map hF.aestronglyMeasurable.aemeasurable,
    crossCovMatrix_apply, covariance]
  simp_rw [featureMean_apply (hF.integrable one_le_two)]

/-- Target mean `μ_c = E[c]` under `μ`. -/
def targetMean [Fintype nTarget] (μ : Measure Ω) (c : Ω → EuclideanSpace ℝ nTarget) :
    nTarget → ℝ := (∫ ω, c ω ∂μ).ofLp

theorem targetMean_def [Fintype nTarget] (μ : Measure Ω) (c : Ω → EuclideanSpace ℝ nTarget) :
    targetMean μ c = (∫ ω, c ω ∂μ).ofLp := by rfl

theorem targetMean_apply [Fintype nTarget] {μ : Measure Ω} {c : Ω → EuclideanSpace ℝ nTarget}
    (hc : Integrable c μ) (i : nTarget) : targetMean μ c i = ∫ ω, c ω i ∂μ := by
  simpa only [targetMean, EuclideanSpace.coe_proj] using
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hc).symm

/-- Centered target covariance matrix `Σ_c = TauCeti.covMatrix (μ.map c)`. -/
def targetCov (μ : Measure Ω) (c : Ω → EuclideanSpace ℝ nTarget) : Matrix nTarget nTarget ℝ :=
  TauCeti.covMatrix (μ.map c)

theorem targetCov_def (μ : Measure Ω) (c : Ω → EuclideanSpace ℝ nTarget) :
    targetCov μ c = TauCeti.covMatrix (μ.map c) := by rfl

@[simp, grind =]
theorem targetCov_apply (μ : Measure Ω) (c : Ω → EuclideanSpace ℝ nTarget) (i j : nTarget) :
    targetCov μ c i j = cov[fun z : EuclideanSpace ℝ nTarget ↦ z i, fun z ↦ z j; μ.map c] := by
  rw [targetCov_def, TauCeti.covMatrix_apply]

/-- Centered integral representation of `targetCov` for square-integrable targets on a finite
measure space. -/
theorem targetCov_apply_eq_integral [Fintype nTarget] {μ : Measure Ω} [IsFiniteMeasure μ]
    {c : Ω → EuclideanSpace ℝ nTarget} (hc : MemLp c 2 μ) (i j : nTarget) :
    targetCov μ c i j =
      ∫ ω, (c ω i - targetMean μ c i) * (c ω j - targetMean μ c j) ∂μ := by
  rw [targetCov_def, ← crossCovMatrix_self_eq_covMatrix_map hc.aestronglyMeasurable.aemeasurable,
    crossCovMatrix_apply, covariance]
  simp_rw [targetMean_apply (hc.integrable one_le_two)]

/-- Target-feature cross-moment matrix `E[c F(y, θ)ᵀ]` (`ProbabilityTheory.popCross`). -/
def targetFeatureCross (μ : Measure Ω) (F : Y → Θ → EuclideanSpace ℝ nOut)
    (y : Ω → Y) (c : Ω → EuclideanSpace ℝ nTarget) (θ : Θ) : Matrix nTarget nOut ℝ :=
  popCross μ (fun ω ↦ F (y ω) θ) c

theorem targetFeatureCross_def (μ : Measure Ω) (F : Y → Θ → EuclideanSpace ℝ nOut)
    (y : Ω → Y) (c : Ω → EuclideanSpace ℝ nTarget) (θ : Θ) :
    targetFeatureCross μ F y c θ = popCross μ (fun ω ↦ F (y ω) θ) c := by rfl

@[simp, grind =]
theorem targetFeatureCross_apply (μ : Measure Ω) (F : Y → Θ → EuclideanSpace ℝ nOut)
    (y : Ω → Y) (c : Ω → EuclideanSpace ℝ nTarget) (θ : Θ) (i : nTarget) (j : nOut) :
    targetFeatureCross μ F y c θ i j = ∫ ω, c ω i * F (y ω) θ j ∂μ := by rfl

/-- Tikhonov-regularized uncentered feature Gram matrix
`Σ_y(θ) + μ_y(θ) μ_y(θ)ᵀ + lam • I`. -/
def featureRegularizedGram [Fintype nOut] [DecidableEq nOut] (μ : Measure Ω)
    (F : Y → Θ → EuclideanSpace ℝ nOut) (y : Ω → Y) (θ : Θ) (lam : ℝ) : Matrix nOut nOut ℝ :=
  featureCov μ F y θ + Matrix.vecMulVec (featureMean μ F y θ) (featureMean μ F y θ) +
    lam • (1 : Matrix nOut nOut ℝ)

theorem featureRegularizedGram_def [Fintype nOut] [DecidableEq nOut] (μ : Measure Ω)
    (F : Y → Θ → EuclideanSpace ℝ nOut) (y : Ω → Y) (θ : Θ) (lam : ℝ) :
    featureRegularizedGram μ F y θ lam =
      featureCov μ F y θ + Matrix.vecMulVec (featureMean μ F y θ) (featureMean μ F y θ) +
        lam • (1 : Matrix nOut nOut ℝ) := by rfl

@[simp, grind =]
theorem featureRegularizedGram_apply [Fintype nOut] [DecidableEq nOut] (μ : Measure Ω)
    (F : Y → Θ → EuclideanSpace ℝ nOut) (y : Ω → Y) (θ : Θ) (lam : ℝ) (i j : nOut) :
    featureRegularizedGram μ F y θ lam i j =
      featureCov μ F y θ i j + featureMean μ F y θ i * featureMean μ F y θ j +
        lam * (1 : Matrix nOut nOut ℝ) i j := by rfl

/-- Symmetry (`IsHermitian`) of `featureRegularizedGram`. -/
theorem isHermitian_featureRegularizedGram [Fintype nOut] [DecidableEq nOut] (μ : Measure Ω)
    (F : Y → Θ → EuclideanSpace ℝ nOut) (y : Ω → Y) (θ : Θ) (lam : ℝ) :
    (featureRegularizedGram μ F y θ lam).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j
  simp only [Matrix.transpose_apply, featureRegularizedGram_apply, Matrix.one_apply, eq_comm]
  rw [show featureCov μ F y θ j i = featureCov μ F y θ i j from
    TauCeti.covMatrix_apply_comm _ j i]
  ring

/-- Closed-form optimal linear weight matrix
`Ŵ(θ) = E[c F(y, θ)ᵀ] (Σ_y(θ) + μ_y(θ) μ_y(θ)ᵀ + lam • I)⁻¹`
for the stochastic linear Tikhonov subproblem. -/
def optimalLinearWeights [Fintype nOut] [DecidableEq nOut] (μ : Measure Ω)
    (F : Y → Θ → EuclideanSpace ℝ nOut) (y : Ω → Y) (c : Ω → EuclideanSpace ℝ nTarget)
    (lam : ℝ) (θ : Θ) : Matrix nTarget nOut ℝ :=
  targetFeatureCross μ F y c θ * (featureRegularizedGram μ F y θ lam)⁻¹

theorem optimalLinearWeights_def [Fintype nOut] [DecidableEq nOut] (μ : Measure Ω)
    (F : Y → Θ → EuclideanSpace ℝ nOut) (y : Ω → Y) (c : Ω → EuclideanSpace ℝ nTarget)
    (lam : ℝ) (θ : Θ) :
    optimalLinearWeights μ F y c lam θ =
      targetFeatureCross μ F y c θ * (featureRegularizedGram μ F y θ lam)⁻¹ := by rfl

end MomentDefs

section GramProperties

variable {Ω Y Θ nOut : Type*} [MeasurableSpace Ω] [Fintype nOut]

/-- Second-moment identity `Σ_y(θ) + μ_y(θ) μ_y(θ)ᵀ = E[F(y, θ) F(y, θ)ᵀ]` (`popGram`). -/
theorem featureCov_add_vecMulVec_featureMean_eq_popGram {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Y → Θ → EuclideanSpace ℝ nOut} {y : Ω → Y} {θ : Θ}
    (hF : MemLp (fun ω ↦ F (y ω) θ) 2 μ) :
    featureCov μ F y θ + Matrix.vecMulVec (featureMean μ F y θ) (featureMean μ F y θ) =
      popGram μ (fun ω ↦ F (y ω) θ) := by
  rw [featureCov_def, featureMean_def]
  exact covMatrix_map_add_outer_eq_popGram hF

/-- Positive semidefiniteness of `Σ_y(θ) + μ_y(θ) μ_y(θ)ᵀ` under square-integrability of
`F(y, θ)`. -/
theorem posSemidef_featureCov_add_vecMulVec_featureMean {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Y → Θ → EuclideanSpace ℝ nOut} {y : Ω → Y} {θ : Θ}
    (hF : MemLp (fun ω ↦ F (y ω) θ) 2 μ) :
    (featureCov μ F y θ +
      Matrix.vecMulVec (featureMean μ F y θ) (featureMean μ F y θ)).PosSemidef := by
  rw [featureCov_add_vecMulVec_featureMean_eq_popGram hF]
  exact posSemidef_popGram hF

/-- Identification `featureRegularizedGram μ F y θ lam = popGram μ (F(y, θ)) + lam • 1`. -/
theorem featureRegularizedGram_eq_popGram_add_smul_one [DecidableEq nOut] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Y → Θ → EuclideanSpace ℝ nOut} {y : Ω → Y} {θ : Θ}
    (hF : MemLp (fun ω ↦ F (y ω) θ) 2 μ) (lam : ℝ) :
    featureRegularizedGram μ F y θ lam =
      popGram μ (fun ω ↦ F (y ω) θ) + lam • (1 : Matrix nOut nOut ℝ) := by
  rw [featureRegularizedGram_def, featureCov_add_vecMulVec_featureMean_eq_popGram hF]

/-- For `0 < lam`, `featureRegularizedGram μ F y θ lam` is symmetric positive definite. -/
theorem posDef_featureRegularizedGram [DecidableEq nOut] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Y → Θ → EuclideanSpace ℝ nOut} {y : Ω → Y} {θ : Θ}
    (hF : MemLp (fun ω ↦ F (y ω) θ) 2 μ) {lam : ℝ} (hlam : 0 < lam) :
    (featureRegularizedGram μ F y θ lam).PosDef :=
  Matrix.PosDef.posSemidef_add (posSemidef_featureCov_add_vecMulVec_featureMean hF)
    (Matrix.PosDef.one.smul hlam)

/-- For `0 < lam`, `featureRegularizedGram μ F y θ lam` is nonsingular (`IsUnit`). -/
theorem isUnit_featureRegularizedGram [DecidableEq nOut] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Y → Θ → EuclideanSpace ℝ nOut} {y : Ω → Y} {θ : Θ}
    (hF : MemLp (fun ω ↦ F (y ω) θ) 2 μ) {lam : ℝ} (hlam : 0 < lam) :
    IsUnit (featureRegularizedGram μ F y θ lam) :=
  (posDef_featureRegularizedGram hF hlam).isUnit

end GramProperties

section MomentExpansionAndClosedForm

variable {Ω Y nTarget nOut nTheta nReg : Type*} [MeasurableSpace Ω]
  [Fintype nTarget] [Fintype nOut] [DecidableEq nOut] [Fintype nReg]

/-- **Full Moment–Trace Expansion** of the stochastic Tikhonov least-squares objective
`separableLSObj` in terms of `featureCov`, `featureMean`, `targetFeatureCross`, `targetCov`, and
`targetMean`. -/
theorem separableLSObj_eq_moment_trace {μ : Measure Ω} [IsProbabilityMeasure μ]
    {y : Ω → Y} {c : Ω → EuclideanSpace ℝ nTarget}
    {F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut}
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W : Matrix nTarget nOut ℝ) {θ : EuclideanSpace ℝ nTheta}
    (hF : MemLp (fun ω ↦ F (y ω) θ) 2 μ) (hc : MemLp c 2 μ) :
    separableLSObj μ y c F L α lam W θ =
      (1 / 2 : ℝ) * (Wᵀ * W * featureCov μ F y θ).trace +
        (1 / 2 : ℝ) * (featureMean μ F y θ ⬝ᵥ ((Wᵀ * W) *ᵥ featureMean μ F y θ)) -
        (Wᵀ * targetFeatureCross μ F y c θ).trace +
        (1 / 2 : ℝ) * (targetCov μ c).trace +
        (1 / 2 : ℝ) * (targetMean μ c ⬝ᵥ targetMean μ c) +
        (α / 2) * ‖L θ‖ ^ 2 + (lam / 2) * ‖W‖ ^ 2 := by
  set f : Ω → EuclideanSpace ℝ nOut := fun ω ↦ F (y ω) θ
  have hWf : MemLp (fun ω ↦ W.toEuclideanLin (f ω)) 2 μ :=
    W.toEuclideanLin.toContinuousLinearMap.comp_memLp' hF
  have hWf2 : Integrable (fun ω ↦ ‖W.toEuclideanLin (f ω)‖ ^ 2) μ := hWf.norm.integrable_sq
  have hc2 : Integrable (fun ω ↦ ‖c ω‖ ^ 2) μ := hc.norm.integrable_sq
  have hinner : Integrable (fun ω ↦ ⟪W.toEuclideanLin (f ω), c ω⟫_ℝ) μ :=
    (hWf.norm.integrable_mul hc.norm).mono'
      (hWf.aestronglyMeasurable.inner hc.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs, Pi.mul_apply] using abs_real_inner_le_norm _ _)
  have hpt : ∀ ω, (1 / 2 : ℝ) * ‖W.toEuclideanLin (f ω) - c ω‖ ^ 2 =
      ((1 / 2 : ℝ) * ‖W.toEuclideanLin (f ω)‖ ^ 2 - ⟪W.toEuclideanLin (f ω), c ω⟫_ℝ) +
        (1 / 2 : ℝ) * ‖c ω‖ ^ 2 := fun ω ↦ by rw [norm_sub_sq_real]; ring
  have hterm1 : (∫ ω, ‖W.toEuclideanLin (f ω)‖ ^ 2 ∂μ) =
      (Wᵀ * W * featureCov μ F y θ).trace +
        featureMean μ F y θ ⬝ᵥ ((Wᵀ * W) *ᵥ featureMean μ F y θ) := by
    rw [integral_norm_mulVec_sq hF W, secondMomentMatrix_eq_covMatrix_add_outer hF,
      Matrix.mul_add, Matrix.trace_add, ← featureCov_def, ← featureMean_def]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.vecMulVec_apply, mul_sum, sum_mul]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun i _ ↦ by ring
  have hterm2 : (∫ ω, ⟪W.toEuclideanLin (f ω), c ω⟫_ℝ ∂μ) =
      (Wᵀ * targetFeatureCross μ F y c θ).trace := by
    classical
    have hcr : crossSecondMomentMatrix μ c f = targetFeatureCross μ F y c θ := by
      ext i j; simp [crossSecondMomentMatrix_apply, targetFeatureCross_apply, f]
    simpa [hcr] using
      integral_inner_toEuclideanLin_eq_trace_crossSecondMoment hF hc W
        (1 : Matrix nTarget nTarget ℝ)
  have hterm3 : (∫ ω, ‖c ω‖ ^ 2 ∂μ) =
      (targetCov μ c).trace + (targetMean μ c ⬝ᵥ targetMean μ c) := by
    classical
    have hq := integral_dotProduct_mulVec_eq_trace_covMatrix_add
      (1 : Matrix nTarget nTarget ℝ) hc
    have hnorm : ∀ ω, (c ω).ofLp ⬝ᵥ ((1 : Matrix nTarget nTarget ℝ) *ᵥ (c ω).ofLp) =
        ‖c ω‖ ^ 2 := fun ω ↦ by
      rw [EuclideanSpace.norm_sq_eq, Matrix.one_mulVec, dotProduct]
      exact sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    simp_rw [hnorm, Matrix.one_mul, Matrix.one_mulVec, ← targetCov_def, ← targetMean_def] at hq
    exact hq
  set u₁ : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * ‖W.toEuclideanLin (f ω)‖ ^ 2
  set u₂ : Ω → ℝ := fun ω ↦ ⟪W.toEuclideanLin (f ω), c ω⟫_ℝ
  set u₃ : Ω → ℝ := fun ω ↦ (1 / 2 : ℝ) * ‖c ω‖ ^ 2
  have hu₁ : Integrable u₁ μ := hWf2.const_mul _
  have hu₁₂ : Integrable (fun ω ↦ u₁ ω - u₂ ω) μ := hu₁.sub hinner
  have hu₃ : Integrable u₃ μ := hc2.const_mul _
  have hpt' : ∀ ω, (1 / 2 : ℝ) * ‖W.toEuclideanLin (f ω) - c ω‖ ^ 2 =
      (u₁ ω - u₂ ω) + u₃ ω := fun ω ↦ by simp only [u₁, u₂, u₃]; exact hpt ω
  rw [separableLSObj_def]
  change (∫ ω, (1 / 2 : ℝ) * ‖W.toEuclideanLin (f ω) - c ω‖ ^ 2 ∂μ) + _ + _ = _
  simp_rw [hpt']
  rw [integral_add hu₁₂ hu₃, integral_sub hu₁ hinner]
  simp only [u₁, u₂, u₃, integral_const_mul, hterm1, hterm2, hterm3]; ring

/-- Compact trace rewrite of `separableLSObj` via `featureRegularizedGram`. -/
theorem separableLSObj_eq_regularizedGram_trace {μ : Measure Ω} [IsProbabilityMeasure μ]
    {y : Ω → Y} {c : Ω → EuclideanSpace ℝ nTarget}
    {F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut}
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W : Matrix nTarget nOut ℝ) {θ : EuclideanSpace ℝ nTheta}
    (hF : MemLp (fun ω ↦ F (y ω) θ) 2 μ) (hc : MemLp c 2 μ) :
    separableLSObj μ y c F L α lam W θ =
      (1 / 2 : ℝ) * (W * featureRegularizedGram μ F y θ lam * Wᵀ).trace -
        (Wᵀ * targetFeatureCross μ F y c θ).trace +
        (1 / 2 : ℝ) * (targetCov μ c).trace +
        (1 / 2 : ℝ) * (targetMean μ c ⬝ᵥ targetMean μ c) + (α / 2) * ‖L θ‖ ^ 2 := by
  rw [separableLSObj_eq_moment_trace L α lam W hF hc, featureRegularizedGram_def]
  have hmean : featureMean μ F y θ ⬝ᵥ ((Wᵀ * W) *ᵥ featureMean μ F y θ) =
      (Wᵀ * W * Matrix.vecMulVec (featureMean μ F y θ) (featureMean μ F y θ)).trace := by
    simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.vecMulVec_apply, mul_sum, sum_mul]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ sum_congr rfl fun i _ ↦ by ring
  have hnorm : ‖W‖ ^ 2 = (W * (1 : Matrix nOut nOut ℝ) * Wᵀ).trace := by
    rw [← real_inner_self_eq_norm_sq, frob_inner_eq_trace_transpose_mul, Matrix.mul_one,
      Matrix.trace_mul_comm]
  have hcyc : ∀ M : Matrix nOut nOut ℝ, (Wᵀ * W * M).trace = (W * M * Wᵀ).trace := fun M ↦ by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm Wᵀ]
  rw [hmean, hnorm, hcyc, hcyc]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Exact second-order Taylor perturbation identity of `separableLSObj` in `W`. -/
theorem separableLSObj_add_weights {μ : Measure Ω} [IsProbabilityMeasure μ]
    {y : Ω → Y} {c : Ω → EuclideanSpace ℝ nTarget}
    {F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut}
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W Δ : Matrix nTarget nOut ℝ) {θ : EuclideanSpace ℝ nTheta}
    (hF : MemLp (fun ω ↦ F (y ω) θ) 2 μ) (hc : MemLp c 2 μ) :
    separableLSObj μ y c F L α lam (W + Δ) θ =
      separableLSObj μ y c F L α lam W θ +
        ⟪W * featureRegularizedGram μ F y θ lam - targetFeatureCross μ F y c θ, Δ⟫_ℝ +
        (1 / 2 : ℝ) * (Δ * featureRegularizedGram μ F y θ lam * Δᵀ).trace := by
  set G := featureRegularizedGram μ F y θ lam
  set C := targetFeatureCross μ F y c θ
  have hGs : Gᵀ = G := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (isHermitian_featureRegularizedGram μ F y θ lam).eq
  have hcross : (W * G * Δᵀ).trace = (Δ * G * Wᵀ).trace :=
    (Matrix.trace_transpose _).symm.trans (by simp [Matrix.transpose_mul, hGs, Matrix.mul_assoc])
  have hC : (Cᵀ * Δ).trace = (Δᵀ * C).trace :=
    (Matrix.trace_transpose _).symm.trans (by simp [Matrix.transpose_mul])
  rw [separableLSObj_eq_regularizedGram_trace L α lam (W + Δ) hF hc,
    separableLSObj_eq_regularizedGram_trace L α lam W hF hc]
  change (1 / 2 : ℝ) * ((W + Δ) * G * (W + Δ)ᵀ).trace - ((W + Δ)ᵀ * C).trace + _ + _ + _ =
    (1 / 2 : ℝ) * (W * G * Wᵀ).trace - (Wᵀ * C).trace + _ + _ + _ +
      ⟪W * G - C, Δ⟫_ℝ + (1 / 2 : ℝ) * (Δ * G * Δᵀ).trace
  rw [inner_sub_left, frob_inner_mul_hermitian (isHermitian_featureRegularizedGram μ F y θ lam),
    frob_inner_eq_trace_transpose_mul, hC]
  simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, hcross]
  ring

/-- **Fréchet derivative of `separableLSObj` with respect to `W`**:
`D_W Φ(W, θ) = W Σ_y(θ) + W μ_y(θ) μ_y(θ)ᵀ + lam • W - E[c F(y, θ)ᵀ]` paired via the Frobenius
inner product (`frobeniusInnerCLM`). -/
theorem hasFDerivAt_separableLSObj_weights {μ : Measure Ω} [IsProbabilityMeasure μ]
    {y : Ω → Y} {c : Ω → EuclideanSpace ℝ nTarget}
    {F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut}
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W : Matrix nTarget nOut ℝ) {θ : EuclideanSpace ℝ nTheta}
    (hF : MemLp (fun ω ↦ F (y ω) θ) 2 μ) (hc : MemLp c 2 μ) :
    HasFDerivAt (fun W' ↦ separableLSObj μ y c F L α lam W' θ)
      (frobeniusInnerCLM (W * featureCov μ F y θ +
        W * Matrix.vecMulVec (featureMean μ F y θ) (featureMean μ F y θ) +
        lam • W - targetFeatureCross μ F y c θ)) W := by
  have hgrad : W * featureCov μ F y θ +
      W * Matrix.vecMulVec (featureMean μ F y θ) (featureMean μ F y θ) +
      lam • W - targetFeatureCross μ F y c θ =
      W * featureRegularizedGram μ F y θ lam - targetFeatureCross μ F y c θ := by
    simp [featureRegularizedGram_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
  rw [hgrad]
  exact hasFDerivAt_of_quad_trace (isHermitian_featureRegularizedGram μ F y θ lam) fun Δ ↦
    separableLSObj_add_weights L α lam W Δ hF hc

omit [Fintype nTarget] [Fintype nReg] in
/-- **Normal equation** for `optimalLinearWeights`: whenever `featureRegularizedGram μ F y θ lam`
is nonsingular (`IsUnit`), `Ŵ(θ) (Σ_y(θ) + μ_y(θ) μ_y(θ)ᵀ + lam • I) = E[c F(y, θ)ᵀ]`. -/
theorem optimalLinearWeights_mul_featureRegularizedGram {μ : Measure Ω}
    {F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut} {y : Ω → Y}
    {c : Ω → EuclideanSpace ℝ nTarget} {lam : ℝ} {θ : EuclideanSpace ℝ nTheta}
    (hG : IsUnit (featureRegularizedGram μ F y θ lam)) :
    optimalLinearWeights μ F y c lam θ * featureRegularizedGram μ F y θ lam =
      targetFeatureCross μ F y c θ := by
  rw [optimalLinearWeights_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hG), Matrix.mul_one]

omit [Fintype nTarget] [Fintype nReg] in
/-- Normal equation specialized to `0 < lam` under square-integrable features. -/
theorem optimalLinearWeights_mul_featureRegularizedGram_of_pos {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut}
    {y : Ω → Y} {c : Ω → EuclideanSpace ℝ nTarget} {lam : ℝ} {θ : EuclideanSpace ℝ nTheta}
    (hF : MemLp (fun ω ↦ F (y ω) θ) 2 μ) (hlam : 0 < lam) :
    optimalLinearWeights μ F y c lam θ * featureRegularizedGram μ F y θ lam =
      targetFeatureCross μ F y c θ :=
  optimalLinearWeights_mul_featureRegularizedGram (isUnit_featureRegularizedGram hF hlam)

/-- Stationarity `D_W Φ(Ŵ(θ), θ) = 0` of `optimalLinearWeights` when `featureRegularizedGram` is
nonsingular. -/
theorem fderiv_separableLSObj_weights_optimalLinearWeights_eq_zero {μ : Measure Ω}
    [IsProbabilityMeasure μ] {y : Ω → Y} {c : Ω → EuclideanSpace ℝ nTarget}
    {F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut}
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    {θ : EuclideanSpace ℝ nTheta}
    (hF : MemLp (fun ω ↦ F (y ω) θ) 2 μ) (hc : MemLp c 2 μ)
    (hG : IsUnit (featureRegularizedGram μ F y θ lam)) :
    fderiv ℝ (fun W' ↦ separableLSObj μ y c F L α lam W' θ)
      (optimalLinearWeights μ F y c lam θ) = 0 := by
  rw [(hasFDerivAt_separableLSObj_weights L α lam
    (optimalLinearWeights μ F y c lam θ) hF hc).fderiv]
  have hzero : optimalLinearWeights μ F y c lam θ * featureCov μ F y θ +
      optimalLinearWeights μ F y c lam θ *
        Matrix.vecMulVec (featureMean μ F y θ) (featureMean μ F y θ) +
      lam • optimalLinearWeights μ F y c lam θ - targetFeatureCross μ F y c θ = 0 := by
    rw [show optimalLinearWeights μ F y c lam θ * featureCov μ F y θ +
        optimalLinearWeights μ F y c lam θ *
          Matrix.vecMulVec (featureMean μ F y θ) (featureMean μ F y θ) +
        lam • optimalLinearWeights μ F y c lam θ =
        optimalLinearWeights μ F y c lam θ * featureRegularizedGram μ F y θ lam by
      simp [featureRegularizedGram_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one],
      optimalLinearWeights_mul_featureRegularizedGram hG, sub_self]
  rw [hzero]; ext Δ; simp

/-- **Exact quadratic excess identity**: for any nonsingular `featureRegularizedGram`,
`Φ(W, θ) - Φ(Ŵ(θ), θ) = (1 / 2) * tr((W - Ŵ(θ)) G_lam (W - Ŵ(θ))ᵀ)`. -/
theorem separableLSObj_sub_optimalLinearWeights {μ : Measure Ω} [IsProbabilityMeasure μ]
    {y : Ω → Y} {c : Ω → EuclideanSpace ℝ nTarget}
    {F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut}
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W : Matrix nTarget nOut ℝ) {θ : EuclideanSpace ℝ nTheta}
    (hF : MemLp (fun ω ↦ F (y ω) θ) 2 μ) (hc : MemLp c 2 μ)
    (hG : IsUnit (featureRegularizedGram μ F y θ lam)) :
    separableLSObj μ y c F L α lam W θ -
      separableLSObj μ y c F L α lam (optimalLinearWeights μ F y c lam θ) θ =
      (1 / 2 : ℝ) *
        ((W - optimalLinearWeights μ F y c lam θ) * featureRegularizedGram μ F y θ lam *
          (W - optimalLinearWeights μ F y c lam θ)ᵀ).trace := by
  set W_hat := optimalLinearWeights μ F y c lam θ
  have hadd := separableLSObj_add_weights L α lam W_hat (W - W_hat) hF hc
  rw [add_sub_cancel, optimalLinearWeights_mul_featureRegularizedGram hG, sub_self,
    inner_zero_left] at hadd
  linarith

/-- **Unique global optimality** of `optimalLinearWeights` whenever `featureRegularizedGram` is
positive definite (covering both `0 < lam` and coercive `lam = 0`). -/
theorem forall_separableLSObj_le_iff_eq_optimalLinearWeights_of_posDef {μ : Measure Ω}
    [IsProbabilityMeasure μ] {y : Ω → Y} {c : Ω → EuclideanSpace ℝ nTarget}
    {F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut}
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W : Matrix nTarget nOut ℝ) {θ : EuclideanSpace ℝ nTheta}
    (hF : MemLp (fun ω ↦ F (y ω) θ) 2 μ) (hc : MemLp c 2 μ)
    (hG : (featureRegularizedGram μ F y θ lam).PosDef) :
    (∀ W' : Matrix nTarget nOut ℝ,
      separableLSObj μ y c F L α lam W θ ≤ separableLSObj μ y c F L α lam W' θ) ↔
      W = optimalLinearWeights μ F y c lam θ := by
  set W_hat := optimalLinearWeights μ F y c lam θ
  refine ⟨fun hmin ↦ ?_, fun hW W' ↦ ?_⟩
  · have hle := hmin W_hat
    have hex := separableLSObj_sub_optimalLinearWeights L α lam W hF hc hG.isUnit
    have hnn := trace_mul_posSemidef_mul_transpose_nonneg hG.posSemidef (W - W_hat)
    have htr0 : ((W - W_hat) * featureRegularizedGram μ F y θ lam * (W - W_hat)ᵀ).trace = 0 := by
      linarith
    exact sub_eq_zero.mp ((trace_mul_posDef_mul_transpose_eq_zero_iff hG (W - W_hat)).mp htr0)
  · subst hW
    have hex := separableLSObj_sub_optimalLinearWeights L α lam W' hF hc hG.isUnit
    have hnn := trace_mul_posSemidef_mul_transpose_nonneg hG.posSemidef (W' - W_hat)
    linarith

/-- **Unique global optimality** of `optimalLinearWeights` for `0 < lam`. -/
theorem forall_separableLSObj_le_iff_eq_optimalLinearWeights {μ : Measure Ω}
    [IsProbabilityMeasure μ] {y : Ω → Y} {c : Ω → EuclideanSpace ℝ nTarget}
    {F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut}
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (W : Matrix nTarget nOut ℝ) {θ : EuclideanSpace ℝ nTheta}
    (hF : MemLp (fun ω ↦ F (y ω) θ) 2 μ) (hc : MemLp c 2 μ) :
    (∀ W' : Matrix nTarget nOut ℝ,
      separableLSObj μ y c F L α lam W θ ≤ separableLSObj μ y c F L α lam W' θ) ↔
      W = optimalLinearWeights μ F y c lam θ :=
  forall_separableLSObj_le_iff_eq_optimalLinearWeights_of_posDef L α lam W hF hc
    (posDef_featureRegularizedGram hF hlam)

/-- Variable-projection reduced stochastic least-squares objective
`Φ^red(θ) = Φ(Ŵ(θ), θ)` obtained by eliminating the linear weights `W` in closed form. -/
def reducedLSObj (μ : Measure Ω) (y : Ω → Y) (c : Ω → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (θ : EuclideanSpace ℝ nTheta) : ℝ :=
  separableLSObj μ y c F L α lam (optimalLinearWeights μ F y c lam θ) θ

theorem reducedLSObj_def (μ : Measure Ω) (y : Ω → Y) (c : Ω → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (θ : EuclideanSpace ℝ nTheta) :
    reducedLSObj μ y c F L α lam θ =
      separableLSObj μ y c F L α lam (optimalLinearWeights μ F y c lam θ) θ := by rfl

/-- At every `θ` with positive-definite `featureRegularizedGram`, `Φ^red(θ) ≤ Φ(W, θ)` for all
`W`. -/
theorem reducedLSObj_le_separableLSObj {μ : Measure Ω} [IsProbabilityMeasure μ]
    {y : Ω → Y} {c : Ω → EuclideanSpace ℝ nTarget}
    {F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut}
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W : Matrix nTarget nOut ℝ) {θ : EuclideanSpace ℝ nTheta}
    (hF : MemLp (fun ω ↦ F (y ω) θ) 2 μ) (hc : MemLp c 2 μ)
    (hG : (featureRegularizedGram μ F y θ lam).PosDef) :
    reducedLSObj μ y c F L α lam θ ≤ separableLSObj μ y c F L α lam W θ :=
  (forall_separableLSObj_le_iff_eq_optimalLinearWeights_of_posDef L α lam
    (optimalLinearWeights μ F y c lam θ) hF hc hG).mpr rfl W

/-- **Joint-versus-reduced global minimization equivalence**: `(W_star, θ_star)` globally minimizes
`Φ(W, θ)` if and only if `θ_star` globally minimizes `Φ^red(θ)` and
`W_star = optimalLinearWeights μ F y c lam θ_star`. -/
theorem forall_separableLSObj_le_iff_reducedLSObj {μ : Measure Ω} [IsProbabilityMeasure μ]
    {y : Ω → Y} {c : Ω → EuclideanSpace ℝ nTarget}
    {F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut}
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W_star : Matrix nTarget nOut ℝ) (θ_star : EuclideanSpace ℝ nTheta)
    (hF : ∀ θ, MemLp (fun ω ↦ F (y ω) θ) 2 μ) (hc : MemLp c 2 μ)
    (hG : ∀ θ, (featureRegularizedGram μ F y θ lam).PosDef) :
    (∀ (W' : Matrix nTarget nOut ℝ) (θ' : EuclideanSpace ℝ nTheta),
      separableLSObj μ y c F L α lam W_star θ_star ≤ separableLSObj μ y c F L α lam W' θ') ↔
      (∀ θ' : EuclideanSpace ℝ nTheta,
        reducedLSObj μ y c F L α lam θ_star ≤ reducedLSObj μ y c F L α lam θ') ∧
        W_star = optimalLinearWeights μ F y c lam θ_star := by
  refine ⟨fun hmin ↦ ?_, fun ⟨hred, hW⟩ W' θ' ↦ ?_⟩
  · have hW : W_star = optimalLinearWeights μ F y c lam θ_star :=
      (forall_separableLSObj_le_iff_eq_optimalLinearWeights_of_posDef L α lam W_star
        (hF θ_star) hc (hG θ_star)).mp fun W' ↦ hmin W' θ_star
    refine ⟨fun θ' ↦ ?_, hW⟩
    rw [reducedLSObj_def, reducedLSObj_def, ← hW]
    exact hmin (optimalLinearWeights μ F y c lam θ') θ'
  · rw [hW, ← reducedLSObj_def]
    exact (hred θ').trans (reducedLSObj_le_separableLSObj L α lam W' (hF θ') hc (hG θ'))

end MomentExpansionAndClosedForm

end StochasticLinearTikhonov

end Papers.arxiv_2109_14002
