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

public import Papers.arxiv_2109_14002.StochasticLinearTikhonov
public import Papers.arxiv_2109_14002.KroneckerLayer
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Variable Projection Unbiasedness and Mini-Batch Least Squares

Formalization of Section 2.2 of Elizabeth Newman, Julianne Chung,
Matthias Chung, and Lars Ruthotto, *slimTrain — A Stochastic Approximation Method for Training
Separable Deep Neural Networks* (`arXiv:2109.14002`):

1. **General VarPro chain-rule unbiasedness (`hasFDerivAt_reducedBatchObj`,
   `fderiv_weights_eq_zero_of_isMin_weights`, `integral_fderiv_comp_implicit_eq_zero`,
   `integral_fderiv_reducedBatchObj_eq`)**: holds for any differentiable objective minimized with
   respect to the linear block `W` (including least-squares and convex losses such as
   cross-entropy).
2. **Mini-batch least-squares, SA updates, and explicit `W`/`θ`-derivatives (`batchLSObj`,
   `reducedBatchLSObj`, `varProSAUpdate`, `batchLSGradWeightsMatrix`, `batchLSGradWeightsCLM`,
   `batchLSGradThetaCLM`, `varProBatchDirection`)**: equal-sized epoch averaging, expectation
   unbiasedness of `batchLSObj` and its partial `W`-derivative from `IdentDistrib` + `MemLp`, joint
   `(W, θ)` Fréchet differentiability, and explicit residual-transpose backpropagation formula
   (note: `\label{eq:p_approx}` line 238 in the source TeX places `ᵀ` inside on `F` rather than
   outside `(W F - c)ᵀ`, whereas `fderiv_batchLSObj_theta_apply_eq_dotProduct` captures the
   dimensionally consistent `(W F - c)ᵀ W D_θ F δθ` form).
   Population differentiation under the expectation (`D_θ E = E D_θ`) and the concrete `Fin 2`
   implicit-term witness continue in `Papers.arxiv_2109_14002.VarProPopulation`.

## Main declarations

- `Papers.arxiv_2109_14002.hasFDerivAt_reducedBatchObj`,
  `Papers.arxiv_2109_14002.fderiv_weights_eq_zero_of_isMin_weights`,
  `Papers.arxiv_2109_14002.integral_fderiv_comp_implicit_eq_zero`,
  `Papers.arxiv_2109_14002.integral_fderiv_reducedBatchObj_eq`.
- `Papers.arxiv_2109_14002.batchLSObj`,
  `Papers.arxiv_2109_14002.reducedBatchLSObj`,
  `Papers.arxiv_2109_14002.varProSAUpdate`,
  `Papers.arxiv_2109_14002.avg_partition_batchLSObj_eq_empiricalFullLSObj`,
  `Papers.arxiv_2109_14002.integral_batchLSObj_eq_separableLSObj`,
  `Papers.arxiv_2109_14002.batchLSGradWeightsMatrix`,
  `Papers.arxiv_2109_14002.batchLSGradWeightsCLM`,
  `Papers.arxiv_2109_14002.batchLSGradThetaCLM`,
  `Papers.arxiv_2109_14002.hasFDerivAt_batchLSObj_weights`,
  `Papers.arxiv_2109_14002.hasFDerivAt_batchLSObj_theta`,
  `Papers.arxiv_2109_14002.hasFDerivAt_batchLSObj_uncurry`,
  `Papers.arxiv_2109_14002.fderiv_batchLSObj_theta_apply_eq_dotProduct`,
  `Papers.arxiv_2109_14002.integral_inner_residual_eq_fderiv_weights`,
  `Papers.arxiv_2109_14002.integral_fderiv_batchLSObj_weights_eq`,
  `Papers.arxiv_2109_14002.integral_fderiv_batchLSObj_weights_optimalLinearWeights_eq_zero`,
  `Papers.arxiv_2109_14002.varProBatchDirection`,
  `Papers.arxiv_2109_14002.integral_inner_varProBatchDirection_eq`.

## Source correspondence

Corresponds to `slimTrain_arXiv.tex`:
- `\label{eq:Varpro_grad}` & line 190 convexity remark: `hasFDerivAt_reducedBatchObj`,
  `fderiv_weights_eq_zero_of_isMin_weights`, `hasFDerivAt_batchLSObj_uncurry`.
- `\label{eq:unbiasedVarPro}`: `integral_fderiv_comp_implicit_eq_zero`,
  `integral_fderiv_reducedBatchObj_eq`, `integral_inner_residual_eq_fderiv_weights`,
  `integral_fderiv_batchLSObj_weights_eq`,
  `integral_fderiv_batchLSObj_weights_optimalLinearWeights_eq_zero`.
- `\label{eq:batchObjFctn}`, line 199, line 205 & `\label{eq:direction}`: `batchLSObj`,
  `reducedBatchLSObj`, `varProSAUpdate`, `avg_partition_batchLSObj_eq_empiricalFullLSObj`,
  `integral_batchLSObj_eq_separableLSObj`, `varProBatchDirection`,
  `integral_inner_varProBatchDirection_eq`.
- `\label{eq:p_approx}`: `hasFDerivAt_batchLSObj_theta`,
  `fderiv_batchLSObj_theta_apply_eq_dotProduct`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_14002

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

section GeneralVarProUnbiasedness

variable {Ω W Θ : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

/-- **VarPro Chain-Rule Decomposition**: given a batch objective `Φ_batch : W → Θ → ℝ` that is
jointly Fréchet-differentiable at `(W_hat θ, θ)` with partial derivatives `dW : W →L[ℝ] ℝ` and
`dθ : Θ →L[ℝ] ℝ`, and `W_hat : Θ → W` differentiable at `θ` with derivative `dWhat : Θ →L[ℝ] W`,
the reduced batch objective `τ ↦ Φ_batch (W_hat τ) τ` has Fréchet derivative
`dW ∘L dWhat + dθ` at `θ`. -/
theorem hasFDerivAt_reducedBatchObj {Φ_batch : W → Θ → ℝ} {W_hat : Θ → W}
    {θ : Θ} {dW : W →L[ℝ] ℝ} {dθ : Θ →L[ℝ] ℝ} {dWhat : Θ →L[ℝ] W}
    (hΦ : HasFDerivAt (Function.uncurry Φ_batch) (dW.coprod dθ) (W_hat θ, θ))
    (hWhat : HasFDerivAt W_hat dWhat θ) :
    HasFDerivAt (fun τ ↦ Φ_batch (W_hat τ) τ) (dW.comp dWhat + dθ) θ := by
  have hprod : HasFDerivAt (fun τ ↦ (W_hat τ, τ))
      (dWhat.prod (ContinuousLinearMap.id ℝ Θ)) θ :=
    hWhat.prodMk (hasFDerivAt_id θ)
  have hcomp : HasFDerivAt (Function.uncurry Φ_batch ∘ fun τ ↦ (W_hat τ, τ))
      ((dW.coprod dθ).comp (dWhat.prod (ContinuousLinearMap.id ℝ Θ))) θ :=
    HasFDerivAt.comp θ hΦ hprod
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  simp [ContinuousLinearMap.coprod_apply]

/-- When `Φ : W → Θ → ℝ` is jointly Fréchet-differentiable at `(W_hat θ, θ)` and `W_hat θ`
minimizes `W ↦ Φ W θ`, the partial `W`-derivative of `Φ` at `(W_hat θ, θ)` vanishes. -/
theorem fderiv_weights_eq_zero_of_isMin_weights {Φ : W → Θ → ℝ} {W_hat : Θ → W}
    {θ : Θ} {dW : W →L[ℝ] ℝ} {dθ : Θ →L[ℝ] ℝ}
    (hΦ : HasFDerivAt (Function.uncurry Φ) (dW.coprod dθ) (W_hat θ, θ))
    (hmin : ∀ W' : W, Φ (W_hat θ) θ ≤ Φ W' θ) :
    dW = 0 := by
  have hW : HasFDerivAt (fun w : W ↦ Φ w θ) dW (W_hat θ) := by
    have hcomp : HasFDerivAt (Function.uncurry Φ ∘ fun w : W ↦ (w, θ))
        ((dW.coprod dθ).comp (ContinuousLinearMap.inl ℝ W Θ)) (W_hat θ) :=
      HasFDerivAt.comp (W_hat θ) hΦ (hasFDerivAt_prodMk_left (W_hat θ) θ)
    refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp
  have hloc : IsLocalMin (fun w : W ↦ Φ w θ) (W_hat θ) :=
    Filter.Eventually.of_forall fun w ↦ hmin w
  exact hloc.hasFDerivAt_eq_zero hW

/-- **Vanishing in Expectation of the Implicit VarPro Term**: if `dW_pop = 0` and
`E[dW ω v] = dW_pop v` for every `v : W`, then for every direction `u : Θ`,
`E[(dW ω ∘L dWhat) u] = 0`. -/
theorem integral_fderiv_comp_implicit_eq_zero {μ : Measure Ω}
    {dW : Ω → W →L[ℝ] ℝ} {dWhat : Θ →L[ℝ] W} {dW_pop : W →L[ℝ] ℝ}
    (hdW_pop : dW_pop = 0)
    (hexp : ∀ v : W, ∫ ω, dW ω v ∂μ = dW_pop v) (u : Θ) :
    ∫ ω, ((dW ω).comp dWhat) u ∂μ = 0 := by
  simp only [ContinuousLinearMap.comp_apply]
  rw [hexp (dWhat u), hdW_pop, zero_apply]

/-- **VarPro Unbiasedness Theorem**: for a population objective `Φ`, random batch objectives
`Φ_batch ω`, and an optimal (or stationary) linear-weight map `W_hat : Θ → W` (`dW_pop = 0`),
the reduced population derivative at `θ` equals `dθ_pop`, and both the reduced batch derivative
`D_θ(Φ_batch ω (W_hat θ) θ)` and the partial batch derivative `dθ ω` are unbiased estimators of
the reduced population derivative `D_θ(Φ (W_hat θ) θ)`. -/
theorem integral_fderiv_reducedBatchObj_eq {μ : Measure Ω}
    {Φ : W → Θ → ℝ} {Φ_batch : Ω → W → Θ → ℝ} {W_hat : Θ → W} {θ : Θ}
    {dW : Ω → W →L[ℝ] ℝ} {dθ : Ω → Θ →L[ℝ] ℝ}
    {dW_pop : W →L[ℝ] ℝ} {dθ_pop : Θ →L[ℝ] ℝ} {dWhat : Θ →L[ℝ] W}
    (hΦ_pop : HasFDerivAt (Function.uncurry Φ) (dW_pop.coprod dθ_pop) (W_hat θ, θ))
    (hdW_pop : dW_pop = 0)
    (hΦ_batch : ∀ ω, HasFDerivAt (Function.uncurry (Φ_batch ω))
      ((dW ω).coprod (dθ ω)) (W_hat θ, θ))
    (hWhat : HasFDerivAt W_hat dWhat θ)
    (hintW : ∀ v : W, Integrable (fun ω ↦ dW ω v) μ)
    (hintθ : ∀ u : Θ, Integrable (fun ω ↦ dθ ω u) μ)
    (hexpW : ∀ v : W, ∫ ω, dW ω v ∂μ = dW_pop v)
    (hexpθ : ∀ u : Θ, ∫ ω, dθ ω u ∂μ = dθ_pop u) :
    HasFDerivAt (fun τ ↦ Φ (W_hat τ) τ) dθ_pop θ ∧
      (∀ u : Θ, ∫ ω, fderiv ℝ (fun τ ↦ Φ_batch ω (W_hat τ) τ) θ u ∂μ = dθ_pop u) ∧
      (∀ u : Θ, ∫ ω, dθ ω u ∂μ = fderiv ℝ (fun τ ↦ Φ (W_hat τ) τ) θ u) := by
  have hred_pop : HasFDerivAt (fun τ ↦ Φ (W_hat τ) τ) dθ_pop θ := by
    have h0 := hasFDerivAt_reducedBatchObj hΦ_pop hWhat
    rwa [hdW_pop, ContinuousLinearMap.zero_comp, zero_add] at h0
  refine ⟨hred_pop, fun u ↦ ?_, fun u ↦ ?_⟩
  · have hbatch_eq : ∀ ω, fderiv ℝ (fun τ ↦ Φ_batch ω (W_hat τ) τ) θ u =
        ((dW ω).comp dWhat) u + dθ ω u := fun ω ↦ by
      rw [(hasFDerivAt_reducedBatchObj (hΦ_batch ω) hWhat).fderiv]
      rfl
    simp_rw [hbatch_eq]
    have himp_int : Integrable (fun ω ↦ ((dW ω).comp dWhat) u) μ := by
      simpa only [ContinuousLinearMap.comp_apply] using hintW (dWhat u)
    rw [integral_add himp_int (hintθ u),
      integral_fderiv_comp_implicit_eq_zero hdW_pop hexpW u, zero_add, hexpθ u]
  · rw [hred_pop.fderiv, hexpθ u]

end GeneralVarProUnbiasedness

section VecDerivativeHelpers

private def evalVecCLM (nTarget nOut : Type*) [Fintype nTarget] [Fintype nOut] :
    EuclideanSpace ℝ (nOut × nTarget) →L[ℝ]
      (EuclideanSpace ℝ nOut →L[ℝ] EuclideanSpace ℝ nTarget) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2 fun r : nTarget ↦ ∑ j : nOut, w (j, r) * v j
          map_add' := fun u v ↦ by ext r; simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c u ↦ by
            ext r
            change (∑ j : nOut, w (j, r) * (c * u j)) = c * ∑ j : nOut, w (j, r) * u j
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun w₁ w₂ ↦ by ext v r; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        ext v r
        change (∑ j : nOut, (c * w (j, r)) * v j) = c * ∑ j : nOut, w (j, r) * v j
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }

private lemma evalVecCLM_apply {nTarget nOut : Type*} [Fintype nTarget] [Fintype nOut]
    [DecidableEq nOut] (W : Matrix nTarget nOut ℝ) (v : EuclideanSpace ℝ nOut) :
    evalVecCLM nTarget nOut (vecEuclideanEquiv nTarget nOut W) v = W.toEuclideanLin v := by
  ext r; simp [evalVecCLM, vecEuclideanEquiv_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

private lemma hasFDerivAt_of_vecEuclideanEquiv {nTarget nOut : Type*} [Fintype nTarget]
    [Fintype nOut] {g : EuclideanSpace ℝ (nOut × nTarget) → ℝ}
    {dg : EuclideanSpace ℝ (nOut × nTarget) →L[ℝ] ℝ} {W₀ : Matrix nTarget nOut ℝ}
    (dW : Matrix nTarget nOut ℝ →L[ℝ] ℝ)
    (hg : HasFDerivAt g dg (vecEuclideanEquiv nTarget nOut W₀))
    (hdW : ∀ Δ : Matrix nTarget nOut ℝ, dW Δ = dg (vecEuclideanEquiv nTarget nOut Δ)) :
    HasFDerivAt (fun W' : Matrix nTarget nOut ℝ ↦ g (vecEuclideanEquiv nTarget nOut W'))
      dW W₀ := by
  let e : Matrix nTarget nOut ℝ →L[ℝ] EuclideanSpace ℝ (nOut × nTarget) :=
    (vecEuclideanEquiv nTarget nOut).toContinuousLinearEquiv.toContinuousLinearMap
  exact (hg.comp W₀ e.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun Δ ↦ (hdW Δ).symm)

private lemma hasFDerivAt_of_vecEuclideanEquiv_prod {nTarget nOut : Type*} {Θ : Type*}
    [Fintype nTarget] [Fintype nOut] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {g : EuclideanSpace ℝ (nOut × nTarget) × Θ → ℝ}
    {dgW : EuclideanSpace ℝ (nOut × nTarget) →L[ℝ] ℝ} {dgθ : Θ →L[ℝ] ℝ}
    {W₀ : Matrix nTarget nOut ℝ} {θ₀ : Θ}
    (dW : Matrix nTarget nOut ℝ →L[ℝ] ℝ)
    (hg : HasFDerivAt g (dgW.coprod dgθ) (vecEuclideanEquiv nTarget nOut W₀, θ₀))
    (hdW : ∀ Δ : Matrix nTarget nOut ℝ, dW Δ = dgW (vecEuclideanEquiv nTarget nOut Δ)) :
    HasFDerivAt (fun p : Matrix nTarget nOut ℝ × Θ ↦
        g (vecEuclideanEquiv nTarget nOut p.1, p.2))
      (dW.coprod dgθ) (W₀, θ₀) := by
  let e : Matrix nTarget nOut ℝ →L[ℝ] EuclideanSpace ℝ (nOut × nTarget) :=
    (vecEuclideanEquiv nTarget nOut).toContinuousLinearEquiv.toContinuousLinearMap
  have hpair : HasFDerivAt (fun p : Matrix nTarget nOut ℝ × Θ ↦ (e p.1, p.2))
      ((e.comp (ContinuousLinearMap.fst ℝ (Matrix nTarget nOut ℝ) Θ)).prod
        (ContinuousLinearMap.snd ℝ (Matrix nTarget nOut ℝ) Θ)) (W₀, θ₀) :=
    (e.hasFDerivAt.comp (W₀, θ₀) hasFDerivAt_fst).prodMk hasFDerivAt_snd
  refine (hg.comp (W₀, θ₀) hpair).congr_fderiv (ContinuousLinearMap.ext fun ⟨Δ, δθ⟩ ↦ ?_)
  change dgW (vecEuclideanEquiv nTarget nOut Δ) + dgθ δθ = dW Δ + dgθ δθ
  rw [hdW Δ]

private lemma frob_inner_smul_left {m n : Type*} [Fintype m] [Fintype n] (r : ℝ)
    (A B : Matrix m n ℝ) : ⟪r • A, B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

private lemma inner_vecMulVec_eq_inner_toEuclideanLin {nTarget nOut : Type*} [Fintype nTarget]
    [Fintype nOut] [DecidableEq nOut] (u : nTarget → ℝ) (v : nOut → ℝ)
    (Δ : Matrix nTarget nOut ℝ) :
    ⟪Matrix.vecMulVec u v, Δ⟫_ℝ = ⟪WithLp.toLp 2 u, Δ.toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, PiLp.inner_apply]
  simp only [Matrix.vecMulVec_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  refine sum_congr rfl fun r _ ↦ ?_
  change (∑ j : nOut, u r * v j * Δ r j) = (∑ j : nOut, Δ r j * v j) * u r
  rw [Finset.sum_mul]
  exact sum_congr rfl fun j _ ↦ by ring

end VecDerivativeHelpers

section MiniBatchLeastSquares

variable {Y nTarget nOut nTheta nReg : Type*} [Fintype nOut] [DecidableEq nOut]

/-- Mini-batch Tikhonov-regularized least-squares objective
`Φ_k(W, θ) = |T_k|⁻¹ ∑_{i ∈ T_k} (1 / 2) ‖W F(y_i, θ) - c_i‖₂² + (α / 2) ‖L θ‖₂² +
(lam / 2) ‖W‖_F²`. -/
def batchLSObj {batch : Type*} [Fintype batch] [Fintype nTarget] [Fintype nReg] (y_b : batch → Y)
    (c_b : batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) : ℝ :=
  ((Fintype.card batch : ℝ)⁻¹) *
    ∑ i : batch, (1 / 2 : ℝ) * ‖W.toEuclideanLin (F (y_b i) θ) - c_b i‖ ^ 2 +
    (α / 2) * ‖L θ‖ ^ 2 + (lam / 2) * ‖W‖ ^ 2

theorem batchLSObj_def {batch : Type*} [Fintype batch] [Fintype nTarget] [Fintype nReg]
    (y_b : batch → Y) (c_b : batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) :
    batchLSObj y_b c_b F L α lam W θ =
      ((Fintype.card batch : ℝ)⁻¹) *
        ∑ i : batch, (1 / 2 : ℝ) * ‖W.toEuclideanLin (F (y_b i) θ) - c_b i‖ ^ 2 +
        (α / 2) * ‖L θ‖ ^ 2 + (lam / 2) * ‖W‖ ^ 2 := by rfl

@[simp, grind =]
theorem batchLSObj_empty {batch : Type*} [Fintype batch] [IsEmpty batch] [Fintype nTarget]
    [Fintype nReg] (y_b : batch → Y) (c_b : batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) :
    batchLSObj y_b c_b F L α lam W θ = (α / 2) * ‖L θ‖ ^ 2 + (lam / 2) * ‖W‖ ^ 2 := by
  simp [batchLSObj]

/-- Nonnegativity of `batchLSObj` for `0 ≤ α` and `0 ≤ lam`. -/
theorem batchLSObj_nonneg {batch : Type*} [Fintype batch] [Fintype nTarget] [Fintype nReg]
    (y_b : batch → Y) (c_b : batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) {α lam : ℝ}
    (hα : 0 ≤ α) (hlam : 0 ≤ lam) (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) :
    0 ≤ batchLSObj y_b c_b F L α lam W θ := by
  rw [batchLSObj_def]
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ by positivity)) (by positivity)) (by positivity)

/-- Reduced mini-batch least-squares objective `Φ_k^red(θ) = Φ_k(Ŵ(θ), θ)` evaluated at the
population-optimal linear weights `Ŵ(θ)`. -/
def reducedBatchLSObj {Ω batch : Type*} [MeasurableSpace Ω] [Fintype batch] [Fintype nTarget]
    [Fintype nReg] (μ : Measure Ω) (y : Ω → Y) (c : Ω → EuclideanSpace ℝ nTarget)
    (y_b : batch → Y) (c_b : batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (θ : EuclideanSpace ℝ nTheta) : ℝ :=
  batchLSObj y_b c_b F L α lam (optimalLinearWeights μ F y c lam θ) θ

theorem reducedBatchLSObj_def {Ω batch : Type*} [MeasurableSpace Ω] [Fintype batch]
    [Fintype nTarget] [Fintype nReg] (μ : Measure Ω) (y : Ω → Y)
    (c : Ω → EuclideanSpace ℝ nTarget) (y_b : batch → Y) (c_b : batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (θ : EuclideanSpace ℝ nTheta) :
    reducedBatchLSObj μ y c y_b c_b F L α lam θ =
      batchLSObj y_b c_b F L α lam (optimalLinearWeights μ F y c lam θ) θ := by rfl

/-- Stochastic approximation update `θ_next = θ_prev + γ • p_k` for the nonlinear weights with
learning rate `γ` and search direction `p_k`. -/
def varProSAUpdate {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] (γ : ℝ) (θ_prev p : Θ) : Θ :=
  θ_prev + γ • p

theorem varProSAUpdate_def {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] (γ : ℝ) (θ_prev p : Θ) :
    varProSAUpdate γ θ_prev p = θ_prev + γ • p := by rfl

@[simp, grind =]
theorem varProSAUpdate_zero_lr {Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ] (θ_prev p : Θ) :
    varProSAUpdate 0 θ_prev p = θ_prev := by simp [varProSAUpdate]

/-- **Equal-sized epoch partition average**: when a dataset is partitioned into `m` nonempty
equal-sized mini-batches of size `b`, the uniform average of `batchLSObj` across the `m` batches
equals the full empirical `batchLSObj` over `Fin m × Fin b`. -/
theorem avg_partition_batchLSObj_eq_empiricalFullLSObj [Fintype nTarget] [Fintype nReg]
    {m b : ℕ} (hm : 0 < m) (hb : 0 < b)
    (y_p : Fin m → Fin b → Y) (c_p : Fin m → Fin b → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) :
    (m : ℝ)⁻¹ * ∑ k : Fin m, batchLSObj (y_p k) (c_p k) F L α lam W θ =
      batchLSObj (fun p : Fin m × Fin b ↦ y_p p.1 p.2)
        (fun p : Fin m × Fin b ↦ c_p p.1 p.2) F L α lam W θ := by
  have hmne : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hbne : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [batchLSObj_def, Fintype.card_fin, Fintype.card_prod]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum,
    Fintype.sum_prod_type]
  push_cast
  field_simp [hmne, hbne]

/-- **Expectation unbiasedness of `batchLSObj`**: when each sample `(y_b · i, c_b · i)` in a
nonempty mini-batch has the same marginal distribution as `(y, c)` under `μ`,
`E[batchLSObj (y_b ·) (c_b ·) F L α lam W θ] = separableLSObj μ y c F L α lam W θ`. -/
theorem integral_batchLSObj_eq_separableLSObj {Ω batch : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype batch] [Nonempty batch]
    [Fintype nTarget] [Fintype nReg] {mY : MeasurableSpace Y}
    (y : Ω → Y) (c : Ω → EuclideanSpace ℝ nTarget)
    (y_b : Ω → batch → Y) (c_b : Ω → batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta)
    (hident : ∀ i : batch, IdentDistrib (fun ω ↦ (y_b ω i, c_b ω i))
      (fun ω ↦ (y ω, c ω)) μ μ)
    (hFmeas : Measurable fun z : Y ↦ F z θ)
    (hint : Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖W.toEuclideanLin (F (y ω) θ) - c ω‖ ^ 2) μ) :
    (∫ ω, batchLSObj (y_b ω) (c_b ω) F L α lam W θ ∂μ) =
      separableLSObj μ y c F L α lam W θ := by
  let lossFn : Y × EuclideanSpace ℝ nTarget → ℝ :=
    fun p ↦ (1 / 2 : ℝ) * ‖W.toEuclideanLin (F p.1 θ) - p.2‖ ^ 2
  have hloss_meas : Measurable lossFn :=
    measurable_const.mul
      ((((W.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
        hFmeas).comp measurable_fst).sub measurable_snd).norm.pow_const 2)
  have hident_loss : ∀ i : batch,
      IdentDistrib (fun ω ↦ lossFn (y_b ω i, c_b ω i)) (fun ω ↦ lossFn (y ω, c ω)) μ μ :=
    fun i ↦ (hident i).comp hloss_meas
  have hint_i : ∀ i : batch, Integrable (fun ω ↦ lossFn (y_b ω i, c_b ω i)) μ :=
    fun i ↦ (hident_loss i).symm.integrable_snd hint
  have hint_sum : Integrable (fun ω ↦ ((Fintype.card batch : ℝ)⁻¹) *
      ∑ i : batch, lossFn (y_b ω i, c_b ω i)) μ :=
    (integrable_finsetSum univ fun i _ ↦ hint_i i).const_mul _
  have hbne : (Fintype.card batch : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := batch)
  set g_sum : Ω → ℝ := fun ω ↦ ((Fintype.card batch : ℝ)⁻¹) *
    ∑ i : batch, lossFn (y_b ω i, c_b ω i)
  set c_reg : ℝ := (α / 2) * ‖L θ‖ ^ 2 + (lam / 2) * ‖W‖ ^ 2
  have hbatch_eq : ∀ ω, batchLSObj (y_b ω) (c_b ω) F L α lam W θ = g_sum ω + c_reg := fun ω ↦ by
    simp only [batchLSObj_def, g_sum, c_reg, lossFn]; ring
  simp_rw [hbatch_eq]
  rw [integral_add hint_sum (integrable_const c_reg), integral_const, probReal_univ, one_smul]
  have hg : ∫ ω, g_sum ω ∂μ = ∫ ω, lossFn (y ω, c ω) ∂μ := by
    simp only [g_sum]
    rw [integral_const_mul, integral_finsetSum univ fun i _ ↦ hint_i i]
    have hi_eq : ∀ i : batch, (∫ ω, lossFn (y_b ω i, c_b ω i) ∂μ) =
        ∫ ω, lossFn (y ω, c ω) ∂μ := fun i ↦ (hident_loss i).integral_eq
    simp_rw [hi_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hbne, one_mul]
  rw [hg, separableLSObj_def]
  simp only [lossFn, c_reg]; ring

/-- Explicit continuous linear functional giving the partial `θ`-derivative of `batchLSObj`
(`(1 / |T_k|) ∑_i ⟨W F(y_i, θ) - c_i, W (dF_i δθ)⟩ + α ⟨L θ, L δθ⟩`). -/
def batchLSGradThetaCLM {batch : Type*} [Fintype batch] [Fintype nTarget]
    [Fintype nReg] (y_b : batch → Y) (c_b : batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (dF : batch → EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α : ℝ)
    (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) :
    EuclideanSpace ℝ nTheta →L[ℝ] ℝ :=
  ((Fintype.card batch : ℝ)⁻¹) •
    (∑ i : batch, (innerSL ℝ (W.toEuclideanLin (F (y_b i) θ) - c_b i)).comp
      (W.toEuclideanLin.toContinuousLinearMap.comp (dF i))) +
    α • ((innerSL ℝ (L θ)).comp L)

theorem batchLSGradThetaCLM_def {batch : Type*} [Fintype batch] [Fintype nTarget]
    [Fintype nReg] (y_b : batch → Y) (c_b : batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (dF : batch → EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α : ℝ)
    (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) :
    batchLSGradThetaCLM y_b c_b F dF L α W θ =
      ((Fintype.card batch : ℝ)⁻¹) •
        (∑ i : batch, (innerSL ℝ (W.toEuclideanLin (F (y_b i) θ) - c_b i)).comp
          (W.toEuclideanLin.toContinuousLinearMap.comp (dF i))) +
        α • ((innerSL ℝ (L θ)).comp L) := by rfl

@[simp, grind =]
theorem batchLSGradThetaCLM_apply {batch : Type*} [Fintype batch] [Fintype nTarget]
    [Fintype nReg] (y_b : batch → Y) (c_b : batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (dF : batch → EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α : ℝ)
    (W : Matrix nTarget nOut ℝ) (θ δθ : EuclideanSpace ℝ nTheta) :
    batchLSGradThetaCLM y_b c_b F dF L α W θ δθ =
      ((Fintype.card batch : ℝ)⁻¹) *
        ∑ i : batch, ⟪W.toEuclideanLin (F (y_b i) θ) - c_b i,
          W.toEuclideanLin (dF i δθ)⟫_ℝ +
        α * ⟪L θ, L δθ⟫_ℝ := by
  simp only [batchLSGradThetaCLM, add_apply, smul_apply, smul_eq_mul, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    LinearMap.coe_toContinuousLinearMap']

/-- **Explicit Partial `θ`-Derivative Formula** for `batchLSObj`: if `F (y_b i)` has Fréchet
derivative `dF i` at `θ` for every `i : batch`, then `batchLSObj y_b c_b F L α lam W` has
Fréchet derivative `batchLSGradThetaCLM y_b c_b F dF L α W θ` at `θ`. -/
theorem hasFDerivAt_batchLSObj_theta {batch : Type*} [Fintype batch] [Fintype nTarget]
    [Finite nTheta] [Fintype nReg] (y_b : batch → Y)
    (c_b : batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    {dF : batch → EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nOut}
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W : Matrix nTarget nOut ℝ) {θ : EuclideanSpace ℝ nTheta}
    (hF : ∀ i : batch, HasFDerivAt (F (y_b i)) (dF i) θ) :
    HasFDerivAt (fun τ ↦ batchLSObj y_b c_b F L α lam W τ)
      (batchLSGradThetaCLM y_b c_b F dF L α W θ) θ := by
  have := Fintype.ofFinite nTheta
  have hterm : ∀ i : batch,
      HasFDerivAt (fun τ ↦ (1 / 2 : ℝ) * ‖W.toEuclideanLin (F (y_b i) τ) - c_b i‖ ^ 2)
        ((innerSL ℝ (W.toEuclideanLin (F (y_b i) θ) - c_b i)).comp
          (W.toEuclideanLin.toContinuousLinearMap.comp (dF i))) θ := fun i ↦ by
    have hlin : HasFDerivAt (fun τ ↦ W.toEuclideanLin (F (y_b i) τ) - c_b i)
        (W.toEuclideanLin.toContinuousLinearMap.comp (dF i)) θ :=
      ((W.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp θ (hF i)).sub_const (c_b i))
    refine ((hlin.norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun δθ ↦ ?_)
    simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, innerSL_apply_apply]; ring
  have hsum : HasFDerivAt
      (fun τ ↦ ((Fintype.card batch : ℝ)⁻¹) *
        ∑ i : batch, (1 / 2 : ℝ) * ‖W.toEuclideanLin (F (y_b i) τ) - c_b i‖ ^ 2)
      (((Fintype.card batch : ℝ)⁻¹) •
        ∑ i : batch, (innerSL ℝ (W.toEuclideanLin (F (y_b i) θ) - c_b i)).comp
          (W.toEuclideanLin.toContinuousLinearMap.comp (dF i))) θ :=
    (HasFDerivAt.fun_sum fun i _ ↦ hterm i).const_mul _
  have hreg : HasFDerivAt (fun τ ↦ (α / 2) * ‖L τ‖ ^ 2)
      (α • ((innerSL ℝ (L θ)).comp L)) θ := by
    refine ((L.hasFDerivAt.norm_sq).const_mul (α / 2)).congr_fderiv
      (ContinuousLinearMap.ext fun δθ ↦ ?_)
    simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, innerSL_apply_apply]; ring
  exact (hsum.add hreg).add_const ((lam / 2) * ‖W‖ ^ 2)

/-- **Residual-Transpose Matrix Form**: rewriting each inner product in
`batchLSGradThetaCLM` as `((Wᵀ *ᵥ (W *ᵥ F - c)) ⬝ᵥ (dF i δθ)) + α * ⟪L θ, L δθ⟫_ℝ`,
giving the dimensionally well-typed residual-transpose directional derivative
`(1 / |T_k|) ∑_i (W F(y_i, θ) - c_i)ᵀ W D_θ F(y_i, θ) δθ + α (L θ)ᵀ (L δθ)`. -/
theorem fderiv_batchLSObj_theta_apply_eq_dotProduct {batch : Type*} [Fintype batch]
    [Fintype nTarget] [Finite nTheta] [Fintype nReg] (y_b : batch → Y)
    (c_b : batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    {dF : batch → EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nOut}
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W : Matrix nTarget nOut ℝ) {θ : EuclideanSpace ℝ nTheta}
    (hF : ∀ i : batch, HasFDerivAt (F (y_b i)) (dF i) θ)
    (δθ : EuclideanSpace ℝ nTheta) :
    fderiv ℝ (fun τ ↦ batchLSObj y_b c_b F L α lam W τ) θ δθ =
      ((Fintype.card batch : ℝ)⁻¹) *
        ∑ i : batch,
          (Wᵀ *ᵥ fun r ↦ W.toEuclideanLin (F (y_b i) θ) r - c_b i r) ⬝ᵥ
            (fun j ↦ dF i δθ j) +
        α * ⟪L θ, L δθ⟫_ℝ := by
  have := Fintype.ofFinite nTheta
  have hfd := (hasFDerivAt_batchLSObj_theta y_b c_b F L α lam W hF).fderiv
  rw [hfd, batchLSGradThetaCLM_apply]
  congr 2
  refine sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, PiLp.sub_apply, sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun r _ ↦ by ring

/-- The VarPro stochastic approximation search direction `p_k(θ; Ŵ(θ)) = -∇_θ Φ_k(Ŵ(θ), θ)`
in the Riesz gradient space `EuclideanSpace ℝ nTheta`. -/
def varProBatchDirection {Ω batch : Type*} [MeasurableSpace Ω] [Fintype batch] [Fintype nTarget]
    [Fintype nTheta] [Fintype nReg] (μ : Measure Ω) (y : Ω → Y)
    (c : Ω → EuclideanSpace ℝ nTarget) (y_b : batch → Y) (c_b : batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (θ : EuclideanSpace ℝ nTheta) : EuclideanSpace ℝ nTheta :=
  -(gradient (fun τ ↦ batchLSObj y_b c_b F L α lam (optimalLinearWeights μ F y c lam θ) τ) θ)

theorem varProBatchDirection_def {Ω batch : Type*} [MeasurableSpace Ω] [Fintype batch]
    [Fintype nTarget] [Fintype nTheta] [Fintype nReg] (μ : Measure Ω) (y : Ω → Y)
    (c : Ω → EuclideanSpace ℝ nTarget) (y_b : batch → Y) (c_b : batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (θ : EuclideanSpace ℝ nTheta) :
    varProBatchDirection μ y c y_b c_b F L α lam θ =
      -(gradient (fun τ ↦ batchLSObj y_b c_b F L α lam (optimalLinearWeights μ F y c lam θ) τ)
        θ) := by rfl

/-- **Unbiasedness of `varProBatchDirection`**: when the partial `θ`-derivatives of `batchLSObj`
at `(Ŵ(θ), θ)` are integrable and average to the reduced population derivative `D_θ Φ^red(θ)`, the
expectation of the VarPro SA search direction `p_k(θ; Ŵ(θ))` equals `-∇ Φ^red(θ)` against every
direction `u : EuclideanSpace ℝ nTheta`. -/
theorem integral_inner_varProBatchDirection_eq {Ω batch : Type*} [MeasurableSpace Ω]
    [Fintype batch] [Fintype nTarget] [Fintype nTheta] [Fintype nReg]
    {μ : Measure Ω} (y : Ω → Y) (c : Ω → EuclideanSpace ℝ nTarget) (y_b : Ω → batch → Y)
    (c_b : Ω → batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    {θ : EuclideanSpace ℝ nTheta} {dθ_pop : EuclideanSpace ℝ nTheta →L[ℝ] ℝ}
    (hred : HasFDerivAt (reducedLSObj μ y c F L α lam) dθ_pop θ)
    (hint : Integrable
      (fun ω ↦ varProBatchDirection μ y c (y_b ω) (c_b ω) F L α lam θ) μ)
    (hexp : ∀ u : EuclideanSpace ℝ nTheta,
      ∫ ω, fderiv ℝ (fun τ ↦ batchLSObj (y_b ω) (c_b ω) F L α lam
        (optimalLinearWeights μ F y c lam θ) τ) θ u ∂μ = dθ_pop u)
    (u : EuclideanSpace ℝ nTheta) :
    ⟪∫ ω, varProBatchDirection μ y c (y_b ω) (c_b ω) F L α lam θ ∂μ, u⟫_ℝ =
      ⟪-(gradient (reducedLSObj μ y c F L α lam) θ), u⟫_ℝ := by
  have hinter : ∀ ω, ⟪u, varProBatchDirection μ y c (y_b ω) (c_b ω) F L α lam θ⟫_ℝ =
      -(fderiv ℝ (fun τ ↦ batchLSObj (y_b ω) (c_b ω) F L α lam
        (optimalLinearWeights μ F y c lam θ) τ) θ u) := fun ω ↦ by
    rw [real_inner_comm, varProBatchDirection_def, inner_neg_left, gradient,
      InnerProductSpace.toDual_symm_apply]
  rw [real_inner_comm, ← integral_inner hint, integral_congr_ae (Eventually.of_forall hinter),
    integral_neg, hexp u, inner_neg_left, hred.hasGradientAt.gradient]
  simp

private lemma hasFDerivAt_vecSampleLoss_uncurry
    [Fintype nTarget] [Finite nTheta]
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut) (y : Y)
    (c : EuclideanSpace ℝ nTarget) {df : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nOut}
    (W₀ : Matrix nTarget nOut ℝ) {θ₀ : EuclideanSpace ℝ nTheta}
    (hf : HasFDerivAt (F y) df θ₀) :
    HasFDerivAt
      (fun p : EuclideanSpace ℝ (nOut × nTarget) × EuclideanSpace ℝ nTheta ↦
        (1 / 2 : ℝ) * ‖evalVecCLM nTarget nOut p.1 (F y p.2) - c‖ ^ 2)
      ((innerSL ℝ (W₀.toEuclideanLin (F y θ₀) - c)).comp
        ((evalVecCLM nTarget nOut (vecEuclideanEquiv nTarget nOut W₀)).comp
            (df.comp (ContinuousLinearMap.snd ℝ
              (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta))) +
          ((evalVecCLM nTarget nOut).flip (F y θ₀)).comp
            (ContinuousLinearMap.fst ℝ
              (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta))))
      (vecEuclideanEquiv nTarget nOut W₀, θ₀) := by
  have := Fintype.ofFinite nTheta
  let w₀ := vecEuclideanEquiv nTarget nOut W₀
  have hfst : HasFDerivAt
      (fun p : EuclideanSpace ℝ (nOut × nTarget) × EuclideanSpace ℝ nTheta ↦
        evalVecCLM nTarget nOut p.1)
      ((evalVecCLM nTarget nOut).comp (ContinuousLinearMap.fst ℝ
        (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta))) (w₀, θ₀) :=
    (evalVecCLM nTarget nOut).hasFDerivAt.comp (w₀, θ₀) hasFDerivAt_fst
  have hsnd : HasFDerivAt
      (fun p : EuclideanSpace ℝ (nOut × nTarget) × EuclideanSpace ℝ nTheta ↦ F y p.2)
      (df.comp (ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta))) (w₀, θ₀) :=
    hf.comp (w₀, θ₀) hasFDerivAt_snd
  have hclm : HasFDerivAt
      (fun p : EuclideanSpace ℝ (nOut × nTarget) × EuclideanSpace ℝ nTheta ↦
        evalVecCLM nTarget nOut p.1 (F y p.2) - c)
      ((evalVecCLM nTarget nOut w₀).comp (df.comp (ContinuousLinearMap.snd ℝ
          (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta))) +
        ((evalVecCLM nTarget nOut).flip (F y θ₀)).comp
          (ContinuousLinearMap.fst ℝ
            (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta)))
      (w₀, θ₀) :=
    ((hfst.clm_apply hsnd).sub_const c).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨δw, δθ⟩ ↦ by
        simp [ContinuousLinearMap.flip_apply])
  refine ((hclm.norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨δw, δθ⟩ ↦ ?_)
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', w₀, evalVecCLM_apply]
  ring

/-- Matrix gradient `(1 / |T_k|) ∑_i (W F(y_i, θ) - c_i) F(y_i, θ)ᵀ + lam • W` representing
the partial Fréchet derivative of `batchLSObj` with respect to `W`. -/
def batchLSGradWeightsMatrix {batch : Type*} [Fintype batch]
    (y_b : batch → Y) (c_b : batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (lam : ℝ) (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) :
    Matrix nTarget nOut ℝ :=
  ((Fintype.card batch : ℝ)⁻¹) •
    (∑ i : batch, Matrix.vecMulVec
      (fun r ↦ W.toEuclideanLin (F (y_b i) θ) r - c_b i r) (fun j ↦ F (y_b i) θ j)) +
    lam • W

theorem batchLSGradWeightsMatrix_def {batch : Type*} [Fintype batch]
    (y_b : batch → Y) (c_b : batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (lam : ℝ) (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) :
    batchLSGradWeightsMatrix y_b c_b F lam W θ =
      ((Fintype.card batch : ℝ)⁻¹) •
        (∑ i : batch, Matrix.vecMulVec
          (fun r ↦ W.toEuclideanLin (F (y_b i) θ) r - c_b i r) (fun j ↦ F (y_b i) θ j)) +
        lam • W := by rfl

/-- Continuous linear functional `Δ ↦ ⟪batchLSGradWeightsMatrix y_b c_b F lam W θ, Δ⟫_ℝ`
giving the partial Fréchet derivative of `batchLSObj` with respect to `W`. -/
def batchLSGradWeightsCLM {batch : Type*} [Fintype batch] [Fintype nTarget]
    (y_b : batch → Y) (c_b : batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (lam : ℝ) (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) :
    Matrix nTarget nOut ℝ →L[ℝ] ℝ :=
  frobeniusInnerCLM (batchLSGradWeightsMatrix y_b c_b F lam W θ)

theorem batchLSGradWeightsCLM_def {batch : Type*} [Fintype batch] [Fintype nTarget]
    (y_b : batch → Y) (c_b : batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (lam : ℝ) (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) :
    batchLSGradWeightsCLM y_b c_b F lam W θ =
      frobeniusInnerCLM (batchLSGradWeightsMatrix y_b c_b F lam W θ) := by rfl

@[simp, grind =]
theorem batchLSGradWeightsCLM_apply {batch : Type*} [Fintype batch] [Fintype nTarget]
    (y_b : batch → Y) (c_b : batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (lam : ℝ) (W Δ : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) :
    batchLSGradWeightsCLM y_b c_b F lam W θ Δ =
      ((Fintype.card batch : ℝ)⁻¹) *
        ∑ i : batch,
          ⟪W.toEuclideanLin (F (y_b i) θ) - c_b i, Δ.toEuclideanLin (F (y_b i) θ)⟫_ℝ +
        lam * ⟪W, Δ⟫_ℝ := by
  rw [batchLSGradWeightsCLM_def, frobeniusInnerCLM_apply, batchLSGradWeightsMatrix_def,
    inner_add_left, frob_inner_smul_left, frob_inner_smul_left, sum_inner]
  congr 2
  refine sum_congr rfl fun i _ ↦ ?_
  convert inner_vecMulVec_eq_inner_toEuclideanLin
    (fun r ↦ W.toEuclideanLin (F (y_b i) θ) r - c_b i r) (fun j ↦ F (y_b i) θ j) Δ
  rfl

/-- **Partial `W`-Derivative Formula** for `batchLSObj`. -/
theorem hasFDerivAt_batchLSObj_weights {batch : Type*} [Fintype batch] [Fintype nTarget]
    [Fintype nReg] (y_b : batch → Y) (c_b : batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) :
    HasFDerivAt (fun W' ↦ batchLSObj y_b c_b F L α lam W' θ)
      (batchLSGradWeightsCLM y_b c_b F lam W θ) W := by
  let w₀ := vecEuclideanEquiv nTarget nOut W
  let hterm_w : ∀ i : batch,
      HasFDerivAt (fun w' : EuclideanSpace ℝ (nOut × nTarget) ↦
          (1 / 2 : ℝ) * ‖(evalVecCLM nTarget nOut).flip (F (y_b i) θ) w' - c_b i‖ ^ 2)
        ((innerSL ℝ (W.toEuclideanLin (F (y_b i) θ) - c_b i)).comp
          ((evalVecCLM nTarget nOut).flip (F (y_b i) θ))) w₀ := fun i ↦ by
    have hlin : HasFDerivAt
        (fun w' : EuclideanSpace ℝ (nOut × nTarget) ↦
          (evalVecCLM nTarget nOut).flip (F (y_b i) θ) w' - c_b i)
        ((evalVecCLM nTarget nOut).flip (F (y_b i) θ)) w₀ :=
      ((evalVecCLM nTarget nOut).flip (F (y_b i) θ)).hasFDerivAt.sub_const (c_b i)
    refine ((hlin.norm_sq).const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun δw ↦ ?_)
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, innerSL_apply_apply, w₀,
      evalVecCLM_apply]
    ring
  have hsum : HasFDerivAt
      (fun w' : EuclideanSpace ℝ (nOut × nTarget) ↦ ((Fintype.card batch : ℝ)⁻¹) *
        ∑ i : batch, (1 / 2 : ℝ) *
          ‖(evalVecCLM nTarget nOut).flip (F (y_b i) θ) w' - c_b i‖ ^ 2)
      (((Fintype.card batch : ℝ)⁻¹) •
        ∑ i : batch, (innerSL ℝ (W.toEuclideanLin (F (y_b i) θ) - c_b i)).comp
          ((evalVecCLM nTarget nOut).flip (F (y_b i) θ))) w₀ :=
    (HasFDerivAt.fun_sum fun i _ ↦ hterm_w i).const_mul _
  have hreg : HasFDerivAt (fun w' : EuclideanSpace ℝ (nOut × nTarget) ↦ (lam / 2) * ‖w'‖ ^ 2)
      (lam • innerSL ℝ w₀) w₀ := by
    refine (((hasFDerivAt_id w₀).norm_sq).const_mul (lam / 2)).congr_fderiv
      (ContinuousLinearMap.ext fun δw ↦ ?_)
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq, innerSL_apply_apply]
    ring
  have htot := (hsum.add_const ((α / 2) * ‖L θ‖ ^ 2)).add hreg
  have hvec := hasFDerivAt_of_vecEuclideanEquiv (batchLSGradWeightsCLM y_b c_b F lam W θ) htot
    fun Δ ↦ by
      simp only [add_apply, smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, innerSL_apply_apply,
        evalVecCLM_apply, w₀, inner_vecEuclideanEquiv, batchLSGradWeightsCLM_apply]
  refine hvec.congr_of_eventuallyEq (Eventually.of_forall fun W' ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [batchLSObj_def]
  simp only [ContinuousLinearMap.flip_apply, evalVecCLM_apply, norm_vecEuclideanEquiv]

/-- **Joint `(W, θ)` Fréchet Differentiability** of `Function.uncurry (batchLSObj ...)`. -/
theorem hasFDerivAt_batchLSObj_uncurry {batch : Type*} [Fintype batch] [Fintype nTarget]
    [Finite nTheta] [Fintype nReg] (y_b : batch → Y)
    (c_b : batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    {dF : batch → EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nOut}
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W : Matrix nTarget nOut ℝ) {θ : EuclideanSpace ℝ nTheta}
    (hF : ∀ i : batch, HasFDerivAt (F (y_b i)) (dF i) θ) :
    HasFDerivAt (Function.uncurry (batchLSObj y_b c_b F L α lam))
      ((batchLSGradWeightsCLM y_b c_b F lam W θ).coprod
        (batchLSGradThetaCLM y_b c_b F dF L α W θ)) (W, θ) := by
  have := Fintype.ofFinite nTheta
  let w₀ := vecEuclideanEquiv nTarget nOut W
  let dgW : EuclideanSpace ℝ (nOut × nTarget) →L[ℝ] ℝ :=
    ((Fintype.card batch : ℝ)⁻¹) •
      ∑ i : batch, (innerSL ℝ (W.toEuclideanLin (F (y_b i) θ) - c_b i)).comp
        ((evalVecCLM nTarget nOut).flip (F (y_b i) θ)) +
      lam • innerSL ℝ w₀
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    hasFDerivAt_vecSampleLoss_uncurry F (y_b i) (c_b i) W (hF i)).const_mul
    ((Fintype.card batch : ℝ)⁻¹)
  have hregθ : HasFDerivAt
      (fun p : EuclideanSpace ℝ (nOut × nTarget) × EuclideanSpace ℝ nTheta ↦ (α / 2) * ‖L p.2‖ ^ 2)
      (α • ((innerSL ℝ (L θ)).comp (L.comp (ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta))))) (w₀, θ) := by
    refine (((L.hasFDerivAt.comp (w₀, θ) hasFDerivAt_snd).norm_sq).const_mul
      (α / 2)).congr_fderiv (ContinuousLinearMap.ext fun ⟨δw, δθ⟩ ↦ ?_)
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
      ContinuousLinearMap.comp_apply, Function.comp_apply, ContinuousLinearMap.coe_snd',
      innerSL_apply_apply]; ring
  have hregW : HasFDerivAt
      (fun p : EuclideanSpace ℝ (nOut × nTarget) × EuclideanSpace ℝ nTheta ↦
        (lam / 2) * ‖p.1‖ ^ 2)
      (lam • ((innerSL ℝ w₀).comp (ContinuousLinearMap.fst ℝ
        (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta)))) (w₀, θ) := by
    refine ((hasFDerivAt_fst.norm_sq).const_mul (lam / 2)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨δw, δθ⟩ ↦ ?_)
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', innerSL_apply_apply]; ring
  have htot : HasFDerivAt
      (fun p : EuclideanSpace ℝ (nOut × nTarget) × EuclideanSpace ℝ nTheta ↦
        ((Fintype.card batch : ℝ)⁻¹) *
          ∑ i : batch, (1 / 2 : ℝ) * ‖evalVecCLM nTarget nOut p.1 (F (y_b i) p.2) - c_b i‖ ^ 2 +
          (α / 2) * ‖L p.2‖ ^ 2 + (lam / 2) * ‖p.1‖ ^ 2)
      (dgW.coprod (batchLSGradThetaCLM y_b c_b F dF L α W θ)) (w₀, θ) := by
    refine ((hsum.add hregθ).add hregW).congr_fderiv (ContinuousLinearMap.ext fun ⟨δw, δθ⟩ ↦ ?_)
    simp only [dgW, ContinuousLinearMap.coprod_apply, batchLSGradThetaCLM_apply,
      add_apply, smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', w₀, evalVecCLM_apply,
      inner_add_right, Finset.sum_add_distrib, mul_add]
    ring
  have hpull := hasFDerivAt_of_vecEuclideanEquiv_prod
    (batchLSGradWeightsCLM y_b c_b F lam W θ) htot fun Δ ↦ by
      simp only [dgW, add_apply, smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, innerSL_apply_apply,
        evalVecCLM_apply, w₀, inner_vecEuclideanEquiv, batchLSGradWeightsCLM_apply]
  refine hpull.congr_of_eventuallyEq (Eventually.of_forall fun ⟨W', θ'⟩ ↦ ?_)
  simp only [Function.uncurry_apply_pair, batchLSObj_def, evalVecCLM_apply]
  rw [norm_vecEuclideanEquiv]

/-- Expectation-inner representation of the partial `W`-derivative of `separableLSObj`:
`E[⟪W F(y, θ) - c, Δ F(y, θ)⟫] + lam * ⟪W, Δ⟫ = ⟪W (Σ_y + μ_y μ_yᵀ + lam I) - E[c Fᵀ], Δ⟫`. -/
theorem integral_inner_residual_eq_fderiv_weights {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype nTarget] {y : Ω → Y} {c : Ω → EuclideanSpace ℝ nTarget}
    {F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut}
    (lam : ℝ) (W Δ : Matrix nTarget nOut ℝ) {θ : EuclideanSpace ℝ nTheta}
    (hF_memLp : MemLp (fun ω ↦ F (y ω) θ) 2 μ) (hc_memLp : MemLp c 2 μ) :
    (∫ ω, ⟪W.toEuclideanLin (F (y ω) θ) - c ω, Δ.toEuclideanLin (F (y ω) θ)⟫_ℝ ∂μ) +
      lam * ⟪W, Δ⟫_ℝ =
      ⟪W * featureCov μ F y θ +
        W * Matrix.vecMulVec (featureMean μ F y θ) (featureMean μ F y θ) +
        lam • W - targetFeatureCross μ F y c θ, Δ⟫_ℝ := by
  have hWf_memLp : MemLp (fun ω ↦ W.toEuclideanLin (F (y ω) θ)) 2 μ :=
    W.toEuclideanLin.toContinuousLinearMap.comp_memLp' hF_memLp
  have hΔf_memLp : MemLp (fun ω ↦ Δ.toEuclideanLin (F (y ω) θ)) 2 μ :=
    Δ.toEuclideanLin.toContinuousLinearMap.comp_memLp' hF_memLp
  have hWf_int : Integrable (fun ω ↦ ⟪W.toEuclideanLin (F (y ω) θ),
      Δ.toEuclideanLin (F (y ω) θ)⟫_ℝ) μ :=
    (hWf_memLp.norm.integrable_mul hΔf_memLp.norm).mono'
      (hWf_memLp.aestronglyMeasurable.inner hΔf_memLp.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs, Pi.mul_apply] using abs_real_inner_le_norm _ _)
  have hc_int : Integrable (fun ω ↦ ⟪c ω, Δ.toEuclideanLin (F (y ω) θ)⟫_ℝ) μ :=
    (hc_memLp.norm.integrable_mul hΔf_memLp.norm).mono'
      (hc_memLp.aestronglyMeasurable.inner hΔf_memLp.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs, Pi.mul_apply] using abs_real_inner_le_norm _ _)
  have hsplit : ∀ ω, ⟪W.toEuclideanLin (F (y ω) θ) - c ω, Δ.toEuclideanLin (F (y ω) θ)⟫_ℝ =
      ⟪W.toEuclideanLin (F (y ω) θ), Δ.toEuclideanLin (F (y ω) θ)⟫_ℝ -
        ⟪c ω, Δ.toEuclideanLin (F (y ω) θ)⟫_ℝ := fun ω ↦ inner_sub_left _ _ _
  simp_rw [hsplit]
  rw [integral_sub hWf_int hc_int]
  classical
  have htr1 := integral_inner_toEuclideanLin_eq_trace_crossSecondMoment hF_memLp hF_memLp W Δ
  have htr2 : (∫ ω, ⟪c ω, Δ.toEuclideanLin (F (y ω) θ)⟫_ℝ ∂μ) =
      (Δ * crossSecondMomentMatrix μ (fun ω ↦ F (y ω) θ) c).trace := by
    simpa only [Matrix.toLpLin_one, LinearMap.id_coe, id_eq, Matrix.transpose_one,
      Matrix.one_mul] using
      integral_inner_toEuclideanLin_eq_trace_crossSecondMoment hc_memLp hF_memLp
        (1 : Matrix nTarget nTarget ℝ) Δ
  have hp1 : secondMomentMatrix μ (fun ω ↦ F (y ω) θ) =
      popGram μ (fun ω ↦ F (y ω) θ) := (popGram_eq_secondMomentMatrix μ _).symm
  have hp2 : (crossSecondMomentMatrix μ (fun ω ↦ F (y ω) θ) c)ᵀ =
      targetFeatureCross μ F y c θ := by
    ext i j
    simp only [Matrix.transpose_apply, crossSecondMomentMatrix_apply, targetFeatureCross_apply]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
  have hgram_eq : W * featureCov μ F y θ +
      W * Matrix.vecMulVec (featureMean μ F y θ) (featureMean μ F y θ) + lam • W =
      W * popGram μ (fun ω ↦ F (y ω) θ) + lam • W := by
    rw [← Matrix.mul_add, featureCov_add_vecMulVec_featureMean_eq_popGram hF_memLp]
  rw [hgram_eq, inner_sub_left, inner_add_left, frob_inner_smul_left, htr1, htr2,
    ← secondMomentMatrix_eq_crossSecondMomentMatrix_self, hp1,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  have hGs : (popGram μ (fun ω ↦ F (y ω) θ))ᵀ = popGram μ (fun ω ↦ F (y ω) θ) := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (isHermitian_popGram μ (fun ω ↦ F (y ω) θ)).eq
  have htr_lhs : (Wᵀ * Δ * popGram μ fun ω ↦ F (y ω) θ).trace =
      (popGram μ (fun ω ↦ F (y ω) θ) * Wᵀ * Δ).trace := by
    rw [Matrix.trace_mul_comm (Wᵀ * Δ), Matrix.mul_assoc]
  rw [htr_lhs, hGs]
  have hc_cyc : (Δ * crossSecondMomentMatrix μ (fun ω ↦ F (y ω) θ) c).trace =
      ((targetFeatureCross μ F y c θ)ᵀ * Δ).trace := by
    rw [← hp2, Matrix.transpose_transpose, Matrix.trace_mul_comm Δ]
  rw [hc_cyc]; ring

/-- **Unbiasedness of the Partial `W`-Derivative of `batchLSObj`**: derived directly from
`IdentDistrib` and `MemLp` (without an unproved expectation hypothesis). -/
theorem integral_fderiv_batchLSObj_weights_eq {Ω batch : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype batch] [Nonempty batch]
    [Fintype nTarget] [Fintype nReg] {mY : MeasurableSpace Y}
    (y : Ω → Y) (c : Ω → EuclideanSpace ℝ nTarget)
    (y_b : Ω → batch → Y) (c_b : Ω → batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta)
    (hident : ∀ i : batch, IdentDistrib (fun ω ↦ (y_b ω i, c_b ω i))
      (fun ω ↦ (y ω, c ω)) μ μ)
    (hF_meas : Measurable fun z : Y ↦ F z θ)
    (hF_memLp : MemLp (fun ω ↦ F (y ω) θ) 2 μ)
    (hc_memLp : MemLp c 2 μ) (Δ : Matrix nTarget nOut ℝ) :
    (∫ ω, fderiv ℝ (fun W' ↦ batchLSObj (y_b ω) (c_b ω) F L α lam W' θ) W Δ ∂μ) =
      fderiv ℝ (fun W' ↦ separableLSObj μ y c F L α lam W' θ) W Δ := by
  let g : Y × EuclideanSpace ℝ nTarget → ℝ :=
    fun p ↦ ⟪W.toEuclideanLin (F p.1 θ) - p.2, Δ.toEuclideanLin (F p.1 θ)⟫_ℝ
  have hg_meas : Measurable g :=
    continuous_inner.measurable.comp
      ((((W.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
        hF_meas).comp measurable_fst).sub measurable_snd).prodMk
        ((Δ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hF_meas).comp
          measurable_fst))
  have hident_g : ∀ i : batch,
      IdentDistrib (fun ω ↦ g (y_b ω i, c_b ω i)) (fun ω ↦ g (y ω, c ω)) μ μ :=
    fun i ↦ (hident i).comp hg_meas
  have hres_memLp : MemLp (fun ω ↦ W.toEuclideanLin (F (y ω) θ) - c ω) 2 μ :=
    (W.toEuclideanLin.toContinuousLinearMap.comp_memLp' hF_memLp).sub hc_memLp
  have hΔf_memLp : MemLp (fun ω ↦ Δ.toEuclideanLin (F (y ω) θ)) 2 μ :=
    Δ.toEuclideanLin.toContinuousLinearMap.comp_memLp' hF_memLp
  have hg_int : Integrable (fun ω ↦ g (y ω, c ω)) μ :=
    (hres_memLp.norm.integrable_mul hΔf_memLp.norm).mono'
      (hres_memLp.aestronglyMeasurable.inner hΔf_memLp.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs, Pi.mul_apply, Function.comp_apply,
          LinearMap.coe_toContinuousLinearMap', g] using abs_real_inner_le_norm _ _)
  have hint_i : ∀ i : batch, Integrable (fun ω ↦ g (y_b ω i, c_b ω i)) μ :=
    fun i ↦ (hident_g i).symm.integrable_snd hg_int
  have hbatch_eq : ∀ ω,
      fderiv ℝ (fun W' ↦ batchLSObj (y_b ω) (c_b ω) F L α lam W' θ) W Δ =
        ((Fintype.card batch : ℝ)⁻¹) * ∑ i : batch, g (y_b ω i, c_b ω i) +
          lam * ⟪W, Δ⟫_ℝ := fun ω ↦ by
    rw [(hasFDerivAt_batchLSObj_weights (y_b ω) (c_b ω) F L α lam W θ).fderiv,
      batchLSGradWeightsCLM_apply]
  simp_rw [hbatch_eq]
  have hint_sum : Integrable (fun ω ↦ ((Fintype.card batch : ℝ)⁻¹) *
      ∑ i : batch, g (y_b ω i, c_b ω i)) μ :=
    (integrable_finsetSum univ fun i _ ↦ hint_i i).const_mul _
  rw [integral_add hint_sum (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_finsetSum univ fun i _ ↦ hint_i i]
  have hsum_eq : ∑ i : batch, ∫ ω, g (y_b ω i, c_b ω i) ∂μ =
      ∑ _i : batch, ∫ ω, g (y ω, c ω) ∂μ :=
    sum_congr rfl fun i _ ↦ (hident_g i).integral_eq
  have hbne : (Fintype.card batch : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero (α := batch)
  rw [hsum_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hbne, one_mul]
  change (∫ ω, ⟪W.toEuclideanLin (F (y ω) θ) - c ω, Δ.toEuclideanLin (F (y ω) θ)⟫_ℝ ∂μ) +
      lam * ⟪W, Δ⟫_ℝ = _
  rw [integral_inner_residual_eq_fderiv_weights lam W Δ hF_memLp hc_memLp,
    (hasFDerivAt_separableLSObj_weights L α lam W hF_memLp hc_memLp).fderiv,
    frobeniusInnerCLM_apply]

/-- **Equation (2.10)**: the implicit VarPro chain-rule term
`[D_W Φ_k(W, θ)]_{W = Ŵ(θ)} ∘ D_θ Ŵ(θ)` has zero expectation directly from `IdentDistrib` +
`MemLp`. -/
theorem integral_fderiv_batchLSObj_weights_optimalLinearWeights_eq_zero
    {Ω batch : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype batch] [Nonempty batch] [Fintype nTarget] [Fintype nReg] {mY : MeasurableSpace Y}
    (y : Ω → Y) (c : Ω → EuclideanSpace ℝ nTarget)
    (y_b : Ω → batch → Y) (c_b : Ω → batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (θ : EuclideanSpace ℝ nTheta) (dWhat : EuclideanSpace ℝ nTheta →L[ℝ] Matrix nTarget nOut ℝ)
    (hident : ∀ i : batch, IdentDistrib (fun ω ↦ (y_b ω i, c_b ω i))
      (fun ω ↦ (y ω, c ω)) μ μ)
    (hF_meas : Measurable fun z : Y ↦ F z θ)
    (hF_memLp : MemLp (fun ω ↦ F (y ω) θ) 2 μ)
    (hc_memLp : MemLp c 2 μ)
    (hG : IsUnit (featureRegularizedGram μ F y θ lam))
    (u : EuclideanSpace ℝ nTheta) :
    (∫ ω, ((fderiv ℝ (fun W' ↦ batchLSObj (y_b ω) (c_b ω) F L α lam W' θ)
        (optimalLinearWeights μ F y c lam θ)).comp dWhat) u ∂μ) = 0 := by
  simp only [ContinuousLinearMap.comp_apply]
  rw [integral_fderiv_batchLSObj_weights_eq y c y_b c_b F L α lam
      (optimalLinearWeights μ F y c lam θ) θ hident hF_meas hF_memLp hc_memLp (dWhat u),
    fderiv_separableLSObj_weights_optimalLinearWeights_eq_zero L α lam hF_memLp hc_memLp hG,
    zero_apply]

end MiniBatchLeastSquares

end Papers.arxiv_2109_14002
