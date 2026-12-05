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

public import Papers.arxiv_2109_14002.SeparableVarPro
public import Papers.arxiv_2109_14002.StochasticLinearTikhonov
public import Papers.arxiv_2109_14002.KroneckerLayer
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.IdentDistrib

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Population VarPro Differentiability and Unbiasedness Under the Expectation

Continuation of Section 2.2 of Elizabeth Newman, Julianne Chung,
Matthias Chung, and Lars Ruthotto, *slimTrain — A Stochastic Approximation Method for Training
Separable Deep Neural Networks* (`arXiv:2109.14002`), proving differentiation under the
expectation (`D_θ E = E D_θ`) via dominated convergence and deducing Equation (2.10) and
unbiasedness of `varProBatchDirection`
directly from `IdentDistrib` and `MemLp` (with zero unproved expectation assumptions), together with
the concrete `Fin 2` non-vanishing implicit-term witness.

## Main declarations

- `Papers.arxiv_2109_14002.separableLSGradThetaCLM`,
  `Papers.arxiv_2109_14002.separableLSGradThetaCLM_def`,
  `Papers.arxiv_2109_14002.separableLSGradThetaCLM_apply`.
- `Papers.arxiv_2109_14002.hasFDerivAt_separableLSObj_uncurry`,
  `Papers.arxiv_2109_14002.hasFDerivAt_separableLSObj_theta`,
  `Papers.arxiv_2109_14002.integral_fderiv_batchLSObj_theta_eq`,
  `Papers.arxiv_2109_14002.integral_fderiv_reducedBatchLSObj_eq_of_identDistrib`,
  `Papers.arxiv_2109_14002.integral_inner_varProBatchDirection_eq_of_identDistrib`,
  `Papers.arxiv_2109_14002.exists_nonzero_batch_implicit_varpro_term_fin_two`.

## Source correspondence

Corresponds to `slimTrain_arXiv.tex`, Section 2.2
(`\label{sub:updatetheta}`, lines 187–242):
- `\label{eq:Varpro_grad}` & joint `(W, θ)` population regularity:
  `hasFDerivAt_separableLSObj_uncurry`.
- `\label{eq:p_approx}` & `D_θ E = E D_θ`: `separableLSGradThetaCLM`,
  `hasFDerivAt_separableLSObj_theta`, `integral_fderiv_batchLSObj_theta_eq`.
- `\label{eq:unbiasedVarPro}`, `\label{eq:direction}` & line 214 remark:
  `integral_fderiv_reducedBatchLSObj_eq_of_identDistrib`,
  `integral_inner_varProBatchDirection_eq_of_identDistrib`,
  `exists_nonzero_batch_implicit_varpro_term_fin_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_14002

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

section VecPopulationHelpers

private def popEvalVecCLM (nTarget nOut : Type*) [Fintype nTarget] [Fintype nOut] :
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

private lemma popEvalVecCLM_apply {nTarget nOut : Type*} [Fintype nTarget] [Fintype nOut]
    [DecidableEq nOut] (W : Matrix nTarget nOut ℝ) (v : EuclideanSpace ℝ nOut) :
    popEvalVecCLM nTarget nOut (vecEuclideanEquiv nTarget nOut W) v = W.toEuclideanLin v := by
  ext r; simp [popEvalVecCLM, vecEuclideanEquiv_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct]

private lemma norm_popEvalVecCLM_le (nTarget nOut : Type*) [Fintype nTarget] [Fintype nOut]
    (w : EuclideanSpace ℝ (nOut × nTarget)) :
    ‖popEvalVecCLM nTarget nOut w‖ ≤ ‖w‖ := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) fun v ↦ ?_
  let W := (vecEuclideanEquiv nTarget nOut).symm w
  have hw : vecEuclideanEquiv nTarget nOut W = w :=
    (vecEuclideanEquiv nTarget nOut).apply_symm_apply w
  rw [← hw, popEvalVecCLM_apply, norm_vecEuclideanEquiv]
  exact Matrix.norm_toEuclideanLin_le_frobenius_mul W v

private lemma norm_popEvalVecCLM_flip_le (nTarget nOut : Type*) [Fintype nTarget] [Fintype nOut]
    (f : EuclideanSpace ℝ nOut) :
    ‖(popEvalVecCLM nTarget nOut).flip f‖ ≤ ‖f‖ := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun w ↦ ?_
  let W := (vecEuclideanEquiv nTarget nOut).symm w
  have hw : vecEuclideanEquiv nTarget nOut W = w :=
    (vecEuclideanEquiv nTarget nOut).apply_symm_apply w
  rw [ContinuousLinearMap.flip_apply, ← hw, popEvalVecCLM_apply, norm_vecEuclideanEquiv, mul_comm]
  exact Matrix.norm_toEuclideanLin_le_frobenius_mul W f

private lemma hasFDerivAt_of_vecEuclideanEquiv_prod' {nTarget nOut Θ : Type*}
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

private lemma hasFDerivAt_popVecSampleLoss_uncurry
    {Y nTarget nOut nTheta : Type*} [Fintype nTarget] [Fintype nOut] [DecidableEq nOut]
    [Finite nTheta] (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut) (y : Y)
    (c : EuclideanSpace ℝ nTarget) {df : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nOut}
    (W₀ : Matrix nTarget nOut ℝ) {θ₀ : EuclideanSpace ℝ nTheta}
    (hf : HasFDerivAt (F y) df θ₀) :
    HasFDerivAt
      (fun p : EuclideanSpace ℝ (nOut × nTarget) × EuclideanSpace ℝ nTheta ↦
        (1 / 2 : ℝ) * ‖popEvalVecCLM nTarget nOut p.1 (F y p.2) - c‖ ^ 2)
      ((innerSL ℝ (W₀.toEuclideanLin (F y θ₀) - c)).comp
        ((popEvalVecCLM nTarget nOut (vecEuclideanEquiv nTarget nOut W₀)).comp
            (df.comp (ContinuousLinearMap.snd ℝ
              (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta))) +
          ((popEvalVecCLM nTarget nOut).flip (F y θ₀)).comp
            (ContinuousLinearMap.fst ℝ
              (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta))))
      (vecEuclideanEquiv nTarget nOut W₀, θ₀) := by
  have := Fintype.ofFinite nTheta
  let w₀ := vecEuclideanEquiv nTarget nOut W₀
  have hfst : HasFDerivAt
      (fun p : EuclideanSpace ℝ (nOut × nTarget) × EuclideanSpace ℝ nTheta ↦
        popEvalVecCLM nTarget nOut p.1)
      ((popEvalVecCLM nTarget nOut).comp (ContinuousLinearMap.fst ℝ
        (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta))) (w₀, θ₀) :=
    (popEvalVecCLM nTarget nOut).hasFDerivAt.comp (w₀, θ₀) hasFDerivAt_fst
  have hsnd : HasFDerivAt
      (fun p : EuclideanSpace ℝ (nOut × nTarget) × EuclideanSpace ℝ nTheta ↦ F y p.2)
      (df.comp (ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta))) (w₀, θ₀) :=
    hf.comp (w₀, θ₀) hasFDerivAt_snd
  have hclm : HasFDerivAt
      (fun p : EuclideanSpace ℝ (nOut × nTarget) × EuclideanSpace ℝ nTheta ↦
        popEvalVecCLM nTarget nOut p.1 (F y p.2) - c)
      ((popEvalVecCLM nTarget nOut w₀).comp (df.comp (ContinuousLinearMap.snd ℝ
          (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta))) +
        ((popEvalVecCLM nTarget nOut).flip (F y θ₀)).comp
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
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', w₀, popEvalVecCLM_apply]
  ring

end VecPopulationHelpers

section PopulationDifferentiability

variable {Ω Y nTarget nOut nTheta nReg : Type*} [MeasurableSpace Ω]
  [Fintype nTarget] [Fintype nOut] [DecidableEq nOut] [Fintype nTheta] [Fintype nReg]

/-- Population partial `θ`-derivative continuous linear functional
`E[(innerSL ℝ (W F(y, θ) - c)) ∘ (W ∘ dF(y, θ))] + α * (innerSL ℝ (L θ)) ∘ L`
of `separableLSObj` obtained by differentiating under the expectation. -/
def separableLSGradThetaCLM (μ : Measure Ω) (y : Ω → Y) (c : Ω → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (dF : Y → EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α : ℝ)
    (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) :
    EuclideanSpace ℝ nTheta →L[ℝ] ℝ :=
  (∫ ω, (innerSL ℝ (W.toEuclideanLin (F (y ω) θ) - c ω)).comp
    (W.toEuclideanLin.toContinuousLinearMap.comp (dF (y ω))) ∂μ) +
    α • ((innerSL ℝ (L θ)).comp L)

theorem separableLSGradThetaCLM_def (μ : Measure Ω) (y : Ω → Y)
    (c : Ω → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (dF : Y → EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α : ℝ)
    (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) :
    separableLSGradThetaCLM μ y c F dF L α W θ =
      (∫ ω, (innerSL ℝ (W.toEuclideanLin (F (y ω) θ) - c ω)).comp
        (W.toEuclideanLin.toContinuousLinearMap.comp (dF (y ω))) ∂μ) +
        α • ((innerSL ℝ (L θ)).comp L) := by rfl

theorem separableLSGradThetaCLM_apply {μ : Measure Ω} {y : Ω → Y}
    {c : Ω → EuclideanSpace ℝ nTarget}
    {F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut}
    {dF : Y → EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nOut}
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α : ℝ)
    (W : Matrix nTarget nOut ℝ) (θ δθ : EuclideanSpace ℝ nTheta)
    (hint : Integrable (fun ω ↦ (innerSL ℝ (W.toEuclideanLin (F (y ω) θ) - c ω)).comp
      (W.toEuclideanLin.toContinuousLinearMap.comp (dF (y ω)))) μ) :
    separableLSGradThetaCLM μ y c F dF L α W θ δθ =
      (∫ ω, ⟪W.toEuclideanLin (F (y ω) θ) - c ω, W.toEuclideanLin (dF (y ω) δθ)⟫_ℝ ∂μ) +
        α * ⟪L θ, L δθ⟫_ℝ := by
  rw [separableLSGradThetaCLM_def, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.integral_apply hint]
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    LinearMap.coe_toContinuousLinearMap']

private lemma integrable_separableDataGradTheta {μ : Measure Ω} {y : Ω → Y}
    {c : Ω → EuclideanSpace ℝ nTarget}
    {F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut}
    {dF : Y → EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nOut}
    (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) {M : Ω → ℝ}
    (hF_memLp : MemLp (fun ω ↦ F (y ω) θ) 2 μ) (hc_memLp : MemLp c 2 μ)
    (hdF_aesm : AEStronglyMeasurable (fun ω ↦ dF (y ω)) μ)
    (hdF_bound : ∀ᵐ ω ∂μ, ‖dF (y ω)‖ ≤ M ω) (hM_memLp : MemLp M 2 μ) :
    Integrable (fun ω ↦ (innerSL ℝ (W.toEuclideanLin (F (y ω) θ) - c ω)).comp
      (W.toEuclideanLin.toContinuousLinearMap.comp (dF (y ω)))) μ := by
  have hres_memLp : MemLp (fun ω ↦ W.toEuclideanLin (F (y ω) θ) - c ω) 2 μ :=
    (W.toEuclideanLin.toContinuousLinearMap.comp_memLp' hF_memLp).sub hc_memLp
  let f₁ : Ω → (EuclideanSpace ℝ nOut →L[ℝ] ℝ) := fun ω ↦
    (innerSL ℝ (W.toEuclideanLin (F (y ω) θ) - c ω)).comp W.toEuclideanLin.toContinuousLinearMap
  have hf₁_cont : Continuous fun r : EuclideanSpace ℝ nTarget ↦
      (innerSL ℝ r).comp W.toEuclideanLin.toContinuousLinearMap :=
    (innerSL ℝ).continuous.clm_comp continuous_const
  have hf₁_aesm : AEStronglyMeasurable f₁ μ :=
    hf₁_cont.comp_aestronglyMeasurable hres_memLp.aestronglyMeasurable
  have haesm : AEStronglyMeasurable (fun ω ↦ (f₁ ω).comp (dF (y ω))) μ :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ nTheta)
      (EuclideanSpace ℝ nOut) ℝ).continuous₂.comp_aestronglyMeasurable
      (hf₁_aesm.prodMk hdF_aesm)
  have hW_op : ‖W.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖W‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg W) fun x ↦
      Matrix.norm_toEuclideanLin_le_frobenius_mul W x
  have hprod : Integrable (fun ω ↦
      (‖W‖ * ‖W.toEuclideanLin (F (y ω) θ) - c ω‖) * M ω) μ :=
    (hres_memLp.norm.const_mul ‖W‖).integrable_mul hM_memLp
  refine hprod.mono' ?_ (hdF_bound.mono fun ω hMω ↦ ?_)
  · simpa only [f₁, ContinuousLinearMap.comp_assoc] using haesm
  · have hnorm : ‖(innerSL ℝ (W.toEuclideanLin (F (y ω) θ) - c ω)).comp
        (W.toEuclideanLin.toContinuousLinearMap.comp (dF (y ω)))‖ ≤
        ‖W.toEuclideanLin (F (y ω) θ) - c ω‖ * (‖W‖ * M ω) := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [innerSL_apply_norm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact mul_le_mul hW_op hMω (norm_nonneg _) (norm_nonneg W)
    exact hnorm.trans_eq (by ring)

private def popDataLoss (y : Ω → Y) (c : Ω → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (p : EuclideanSpace ℝ (nOut × nTarget) × EuclideanSpace ℝ nTheta) (ω : Ω) : ℝ :=
  (1 / 2 : ℝ) * ‖popEvalVecCLM nTarget nOut p.1 (F (y ω) p.2) - c ω‖ ^ 2

private def popDataDg (y : Ω → Y) (c : Ω → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (dF : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nOut)
    (p : EuclideanSpace ℝ (nOut × nTarget) × EuclideanSpace ℝ nTheta) (ω : Ω) :
    EuclideanSpace ℝ (nOut × nTarget) × EuclideanSpace ℝ nTheta →L[ℝ] ℝ :=
  (innerSL ℝ (popEvalVecCLM nTarget nOut p.1 (F (y ω) p.2) - c ω)).comp
    ((popEvalVecCLM nTarget nOut p.1).comp
        ((dF (y ω) p.2).comp (ContinuousLinearMap.snd ℝ
          (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta))) +
      ((popEvalVecCLM nTarget nOut).flip (F (y ω) p.2)).comp
        (ContinuousLinearMap.fst ℝ
          (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta)))

omit [DecidableEq nOut] in
private lemma hasFDerivAt_separableDataLoss {μ : Measure Ω}
    {y : Ω → Y} {c : Ω → EuclideanSpace ℝ nTarget}
    {F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut}
    {dF : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nOut}
    (w₀ : EuclideanSpace ℝ (nOut × nTarget)) {θ₀ : EuclideanSpace ℝ nTheta}
    {s : Set (EuclideanSpace ℝ nTheta)} {M : Ω → ℝ}
    (hs : s ∈ 𝓝 θ₀)
    (hF_aesm : ∀ᶠ τ in 𝓝 θ₀, AEStronglyMeasurable (fun ω ↦ F (y ω) τ) μ)
    (hF_memLp : MemLp (fun ω ↦ F (y ω) θ₀) 2 μ)
    (hc_memLp : MemLp c 2 μ)
    (hdF_aesm : AEStronglyMeasurable (fun ω ↦ dF (y ω) θ₀) μ)
    (hF_diff : ∀ᵐ ω ∂μ, ∀ τ ∈ s, HasFDerivAt (F (y ω)) (dF (y ω) τ) τ)
    (hdF_bound : ∀ᵐ ω ∂μ, ∀ τ ∈ s, ‖dF (y ω) τ‖ ≤ M ω)
    (hM_memLp : MemLp M 2 μ) :
    HasFDerivAt (fun p ↦ ∫ ω, popDataLoss y c F p ω ∂μ)
      (∫ ω, popDataDg y c F dF (w₀, θ₀) ω ∂μ) (w₀, θ₀) ∧
      Integrable (popDataDg y c F dF (w₀, θ₀)) μ := by
  rcases Metric.mem_nhds_iff.mp hs with ⟨ε, hε, hball_s⟩
  let S_ball : Set (EuclideanSpace ℝ (nOut × nTarget) × EuclideanSpace ℝ nTheta) :=
    Metric.ball (w₀, θ₀) ε
  let bound : Ω → ℝ := fun ω ↦
    ((‖w₀‖ + ε) * (‖F (y ω) θ₀‖ + ε * M ω) + ‖c ω‖) *
      ((‖w₀‖ + ε) * M ω + (‖F (y ω) θ₀‖ + ε * M ω))
  have hg_meas : ∀ᶠ p in 𝓝 (w₀, θ₀), AEStronglyMeasurable (popDataLoss y c F p) μ := by
    filter_upwards [(continuous_snd.continuousAt (x := (w₀, θ₀))).eventually hF_aesm] with p hp
    have hres_aesm : AEStronglyMeasurable
        (fun ω ↦ popEvalVecCLM nTarget nOut p.1 (F (y ω) p.2) - c ω) μ :=
      ((popEvalVecCLM nTarget nOut p.1).continuous.comp_aestronglyMeasurable hp).sub
        hc_memLp.aestronglyMeasurable
    exact (continuous_const.mul (continuous_norm.pow 2)).comp_aestronglyMeasurable hres_aesm
  have hg_int : Integrable (popDataLoss y c F (w₀, θ₀)) μ := by
    have hres_memLp : MemLp (fun ω ↦ popEvalVecCLM nTarget nOut w₀ (F (y ω) θ₀) - c ω) 2 μ :=
      ((popEvalVecCLM nTarget nOut w₀).comp_memLp' hF_memLp).sub hc_memLp
    exact hres_memLp.norm.integrable_sq.const_mul (1 / 2 : ℝ)
  have hdg_meas : AEStronglyMeasurable (popDataDg y c F dF (w₀, θ₀)) μ := by
    have hres_aesm : AEStronglyMeasurable
        (fun ω ↦ popEvalVecCLM nTarget nOut w₀ (F (y ω) θ₀) - c ω) μ :=
      ((popEvalVecCLM nTarget nOut w₀).continuous.comp_aestronglyMeasurable
        hF_memLp.aestronglyMeasurable).sub hc_memLp.aestronglyMeasurable
    have hdual_aesm : AEStronglyMeasurable
        (fun ω ↦ innerSL ℝ (popEvalVecCLM nTarget nOut w₀ (F (y ω) θ₀) - c ω)) μ :=
      (innerSL ℝ).continuous.comp_aestronglyMeasurable hres_aesm
    have hlin1_aesm : AEStronglyMeasurable (fun ω ↦
        (popEvalVecCLM nTarget nOut w₀).comp
          ((dF (y ω) θ₀).comp (ContinuousLinearMap.snd ℝ
            (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta)))) μ := by
      let E := EuclideanSpace ℝ (nOut × nTarget) × EuclideanSpace ℝ nTheta
      have hsnd : AEStronglyMeasurable (fun ω ↦
          (dF (y ω) θ₀).comp (ContinuousLinearMap.snd ℝ
            (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta))) μ :=
        ((ContinuousLinearMap.compL ℝ E (EuclideanSpace ℝ nTheta)
          (EuclideanSpace ℝ nOut)).flip
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (nOut × nTarget))
            (EuclideanSpace ℝ nTheta))).continuous.comp_aestronglyMeasurable hdF_aesm
      exact (ContinuousLinearMap.compL ℝ E (EuclideanSpace ℝ nOut)
        (EuclideanSpace ℝ nTarget)
        (popEvalVecCLM nTarget nOut w₀)).continuous.comp_aestronglyMeasurable hsnd
    have hlin2_aesm : AEStronglyMeasurable (fun ω ↦
        ((popEvalVecCLM nTarget nOut).flip (F (y ω) θ₀)).comp
          (ContinuousLinearMap.fst ℝ
            (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta))) μ := by
      have hflip := (popEvalVecCLM nTarget nOut).flip.continuous.comp_aestronglyMeasurable
        hF_memLp.aestronglyMeasurable
      exact ((ContinuousLinearMap.compL ℝ
        (EuclideanSpace ℝ (nOut × nTarget) × EuclideanSpace ℝ nTheta)
        (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTarget)).flip
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (nOut × nTarget))
            (EuclideanSpace ℝ nTheta))).continuous.comp_aestronglyMeasurable hflip
    exact (ContinuousLinearMap.compL ℝ
      (EuclideanSpace ℝ (nOut × nTarget) × EuclideanSpace ℝ nTheta)
      (EuclideanSpace ℝ nTarget) ℝ).continuous₂.comp_aestronglyMeasurable
      (hdual_aesm.prodMk (hlin1_aesm.add hlin2_aesm))
  have hfst_norm : ‖ContinuousLinearMap.fst ℝ
      (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
      rw [one_mul, ContinuousLinearMap.coe_fst', Prod.norm_def]; exact le_max_left _ _
  have hsnd_norm : ‖ContinuousLinearMap.snd ℝ
      (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
      rw [one_mul, ContinuousLinearMap.coe_snd', Prod.norm_def]; exact le_max_right _ _
  have hdg_bound : ∀ᵐ ω ∂μ, ∀ p ∈ S_ball, ‖popDataDg y c F dF p ω‖ ≤ bound ω := by
    filter_upwards [hF_diff, hdF_bound] with ω hdiffω hboundω p hp
    rcases p with ⟨w, τ⟩
    have hp_lt : ‖(w, τ) - (w₀, θ₀)‖ < ε := by
      simpa [S_ball, Metric.mem_ball, dist_eq_norm] using hp
    have hw_lt : ‖w - w₀‖ < ε :=
      (le_max_left _ _).trans_lt (by simpa [Prod.norm_def] using hp_lt)
    have hτ_lt : ‖τ - θ₀‖ < ε :=
      (le_max_right _ _).trans_lt (by simpa [Prod.norm_def] using hp_lt)
    have hτ_ball : τ ∈ Metric.ball θ₀ ε := by simpa [Metric.mem_ball, dist_eq_norm] using hτ_lt
    have hw_le : ‖w‖ ≤ ‖w₀‖ + ε := by
      calc ‖w‖ = ‖w₀ + (w - w₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖w₀‖ + ‖w - w₀‖ := norm_add_le _ _
        _ ≤ ‖w₀‖ + ε := add_le_add le_rfl hw_lt.le
    have hM_nn : 0 ≤ M ω :=
      (norm_nonneg _).trans (hboundω θ₀ (hball_s (Metric.mem_ball_self hε)))
    have hmv : ‖F (y ω) τ - F (y ω) θ₀‖ ≤ M ω * ‖τ - θ₀‖ :=
      (convex_ball θ₀ ε).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun x hx ↦ (hdiffω x (hball_s hx)).hasFDerivWithinAt)
        (fun x hx ↦ hboundω x (hball_s hx)) (Metric.mem_ball_self hε) hτ_ball
    have hF_le : ‖F (y ω) τ‖ ≤ ‖F (y ω) θ₀‖ + ε * M ω := by
      calc ‖F (y ω) τ‖ = ‖F (y ω) θ₀ + (F (y ω) τ - F (y ω) θ₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖F (y ω) θ₀‖ + ‖F (y ω) τ - F (y ω) θ₀‖ := norm_add_le _ _
        _ ≤ ‖F (y ω) θ₀‖ + M ω * ‖τ - θ₀‖ := add_le_add le_rfl hmv
        _ ≤ ‖F (y ω) θ₀‖ + ε * M ω := by nlinarith [hτ_lt.le, hM_nn]
    have hres_le : ‖popEvalVecCLM nTarget nOut w (F (y ω) τ) - c ω‖ ≤
        (‖w₀‖ + ε) * (‖F (y ω) θ₀‖ + ε * M ω) + ‖c ω‖ := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      exact ((popEvalVecCLM nTarget nOut w).le_opNorm _).trans
        (mul_le_mul ((norm_popEvalVecCLM_le nTarget nOut w).trans hw_le) hF_le
          (norm_nonneg _) (by positivity))
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    refine mul_le_mul hres_le ((norm_add_le _ _).trans (add_le_add ?_ ?_))
      (norm_nonneg _) (by positivity)
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h1 : ‖popEvalVecCLM nTarget nOut w‖ ≤ ‖w₀‖ + ε :=
        (norm_popEvalVecCLM_le nTarget nOut w).trans hw_le
      have h2 : ‖(dF (y ω) τ).comp (ContinuousLinearMap.snd ℝ
          (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta))‖ ≤ M ω :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
          (mul_le_mul (hboundω τ (hball_s hτ_ball)) hsnd_norm (norm_nonneg _) hM_nn).trans_eq
            (mul_one _)
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact (mul_le_mul ((norm_popEvalVecCLM_flip_le nTarget nOut _).trans hF_le) hfst_norm
        (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hbound_int : Integrable bound μ := by
    have hf1 : MemLp (fun ω ↦ (‖w₀‖ + ε) * (‖F (y ω) θ₀‖ + ε * M ω) + ‖c ω‖) 2 μ :=
      ((hF_memLp.norm.add (hM_memLp.const_mul ε)).const_mul (‖w₀‖ + ε)).add hc_memLp.norm
    have hf2 : MemLp (fun ω ↦ (‖w₀‖ + ε) * M ω + (‖F (y ω) θ₀‖ + ε * M ω)) 2 μ :=
      (hM_memLp.const_mul (‖w₀‖ + ε)).add (hF_memLp.norm.add (hM_memLp.const_mul ε))
    exact hf1.integrable_mul hf2
  have hdg_diff : ∀ᵐ ω ∂μ, ∀ p ∈ S_ball,
      HasFDerivAt (fun p' ↦ popDataLoss y c F p' ω) (popDataDg y c F dF p ω) p := by
    filter_upwards [hF_diff] with ω hdiffω p hp
    rcases p with ⟨w, τ⟩
    have hp_lt : ‖(w, τ) - (w₀, θ₀)‖ < ε := by
      simpa [S_ball, Metric.mem_ball, dist_eq_norm] using hp
    have hτ_lt : ‖τ - θ₀‖ < ε :=
      (le_max_right _ _).trans_lt (by simpa [Prod.norm_def] using hp_lt)
    have hτ_ball : τ ∈ Metric.ball θ₀ ε := by simpa [Metric.mem_ball, dist_eq_norm] using hτ_lt
    let W := (vecEuclideanEquiv nTarget nOut).symm w
    classical
    have hw : vecEuclideanEquiv nTarget nOut W = w :=
      (vecEuclideanEquiv nTarget nOut).apply_symm_apply w
    have hpop : popEvalVecCLM nTarget nOut w (F (y ω) τ) = W.toEuclideanLin (F (y ω) τ) := by
      rw [← hw, popEvalVecCLM_apply]
    have hsub :=
      hasFDerivAt_popVecSampleLoss_uncurry F (y ω) (c ω) W (hdiffω τ (hball_s hτ_ball))
    simpa only [popDataLoss, popDataDg, hw, hpop] using hsub
  refine ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds (w₀, θ₀) hε) hg_meas hg_int hdg_meas hdg_bound hbound_int hdg_diff,
    hbound_int.mono' hdg_meas (hdg_bound.mono fun ω h ↦ h (w₀, θ₀) (Metric.mem_ball_self hε))⟩

/-- **Joint `(W, θ)` Population Fréchet Differentiability** of
`Function.uncurry (separableLSObj μ y c F L α lam)` via dominated convergence
(`hasFDerivAt_integral_of_dominated_of_fderiv_le`). -/
theorem hasFDerivAt_separableLSObj_uncurry {μ : Measure Ω} [IsProbabilityMeasure μ]
    {y : Ω → Y} {c : Ω → EuclideanSpace ℝ nTarget}
    {F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut}
    {dF : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nOut}
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W₀ : Matrix nTarget nOut ℝ) {θ₀ : EuclideanSpace ℝ nTheta}
    {s : Set (EuclideanSpace ℝ nTheta)} {M : Ω → ℝ}
    (hs : s ∈ 𝓝 θ₀)
    (hF_aesm : ∀ᶠ τ in 𝓝 θ₀, AEStronglyMeasurable (fun ω ↦ F (y ω) τ) μ)
    (hF_memLp : MemLp (fun ω ↦ F (y ω) θ₀) 2 μ)
    (hc_memLp : MemLp c 2 μ)
    (hdF_aesm : AEStronglyMeasurable (fun ω ↦ dF (y ω) θ₀) μ)
    (hF_diff : ∀ᵐ ω ∂μ, ∀ τ ∈ s, HasFDerivAt (F (y ω)) (dF (y ω) τ) τ)
    (hdF_bound : ∀ᵐ ω ∂μ, ∀ τ ∈ s, ‖dF (y ω) τ‖ ≤ M ω)
    (hM_memLp : MemLp M 2 μ) :
    HasFDerivAt (Function.uncurry (separableLSObj μ y c F L α lam))
      ((frobeniusInnerCLM (W₀ * featureCov μ F y θ₀ +
        W₀ * Matrix.vecMulVec (featureMean μ F y θ₀) (featureMean μ F y θ₀) +
        lam • W₀ - targetFeatureCross μ F y c θ₀)).coprod
        (separableLSGradThetaCLM μ y c F (fun z ↦ dF z θ₀) L α W₀ θ₀)) (W₀, θ₀) := by
  let w₀ : EuclideanSpace ℝ (nOut × nTarget) := vecEuclideanEquiv nTarget nOut W₀
  rcases Metric.mem_nhds_iff.mp hs with ⟨ε, hε, hball_s⟩
  obtain ⟨hint_data, hdg_int⟩ := hasFDerivAt_separableDataLoss w₀ hs hF_aesm hF_memLp hc_memLp
    hdF_aesm hF_diff hdF_bound hM_memLp
  have hdθ_bound : ∀ᵐ ω ∂μ, ‖dF (y ω) θ₀‖ ≤ M ω :=
    hdF_bound.mono fun ω h ↦ h θ₀ (hball_s (Metric.mem_ball_self hε))
  have hint_dθ : Integrable (fun ω ↦ (innerSL ℝ (W₀.toEuclideanLin (F (y ω) θ₀) - c ω)).comp
      (W₀.toEuclideanLin.toContinuousLinearMap.comp (dF (y ω) θ₀))) μ :=
    integrable_separableDataGradTheta (y := y) (dF := fun z ↦ dF z θ₀) W₀ θ₀ hF_memLp hc_memLp
      hdF_aesm hdθ_bound hM_memLp
  have hregθ : HasFDerivAt
      (fun p : EuclideanSpace ℝ (nOut × nTarget) × EuclideanSpace ℝ nTheta ↦ (α / 2) * ‖L p.2‖ ^ 2)
      (α • ((innerSL ℝ (L θ₀)).comp (L.comp (ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta))))) (w₀, θ₀) := by
    refine (((L.hasFDerivAt.comp (w₀, θ₀) hasFDerivAt_snd).norm_sq).const_mul
      (α / 2)).congr_fderiv (ContinuousLinearMap.ext fun ⟨δw, δθ⟩ ↦ ?_)
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
      ContinuousLinearMap.comp_apply, Function.comp_apply, ContinuousLinearMap.coe_snd',
      innerSL_apply_apply]; ring
  have hregW : HasFDerivAt
      (fun p : EuclideanSpace ℝ (nOut × nTarget) × EuclideanSpace ℝ nTheta ↦
        (lam / 2) * ‖p.1‖ ^ 2)
      (lam • ((innerSL ℝ w₀).comp (ContinuousLinearMap.fst ℝ
        (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta)))) (w₀, θ₀) := by
    refine ((hasFDerivAt_fst.norm_sq).const_mul (lam / 2)).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨δw, δθ⟩ ↦ ?_)
    simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', innerSL_apply_apply]; ring
  let dW_lin : Matrix nTarget nOut ℝ →L[ℝ] ℝ :=
    frobeniusInnerCLM (W₀ * featureCov μ F y θ₀ +
      W₀ * Matrix.vecMulVec (featureMean μ F y θ₀) (featureMean μ F y θ₀) +
      lam • W₀ - targetFeatureCross μ F y c θ₀)
  let dgW : EuclideanSpace ℝ (nOut × nTarget) →L[ℝ] ℝ :=
    dW_lin.comp (vecEuclideanEquiv nTarget nOut).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have htot := (hint_data.add hregθ).add hregW
  have htot_eq : HasFDerivAt
      (fun p : EuclideanSpace ℝ (nOut × nTarget) × EuclideanSpace ℝ nTheta ↦
        (∫ ω, popDataLoss y c F p ω ∂μ) + (α / 2) * ‖L p.2‖ ^ 2 + (lam / 2) * ‖p.1‖ ^ 2)
      (dgW.coprod (separableLSGradThetaCLM μ y c F (fun z ↦ dF z θ₀) L α W₀ θ₀)) (w₀, θ₀) := by
    refine htot.congr_fderiv (ContinuousLinearMap.ext fun ⟨δw, δθ⟩ ↦ ?_)
    let Δ : Matrix nTarget nOut ℝ := (vecEuclideanEquiv nTarget nOut).symm δw
    have hΔ : vecEuclideanEquiv nTarget nOut Δ = δw :=
      (vecEuclideanEquiv nTarget nOut).apply_symm_apply δw
    have hw_part_int : Integrable (fun ω ↦
        ⟪W₀.toEuclideanLin (F (y ω) θ₀) - c ω, Δ.toEuclideanLin (F (y ω) θ₀)⟫_ℝ) μ := by
      have hres_memLp : MemLp (fun ω ↦ W₀.toEuclideanLin (F (y ω) θ₀) - c ω) 2 μ :=
        (W₀.toEuclideanLin.toContinuousLinearMap.comp_memLp' hF_memLp).sub hc_memLp
      have hΔf_memLp : MemLp (fun ω ↦ Δ.toEuclideanLin (F (y ω) θ₀)) 2 μ :=
        Δ.toEuclideanLin.toContinuousLinearMap.comp_memLp' hF_memLp
      exact (hres_memLp.norm.integrable_mul hΔf_memLp.norm).mono'
        (hres_memLp.aestronglyMeasurable.inner hΔf_memLp.aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs, Pi.mul_apply] using abs_real_inner_le_norm _ _)
    have hθ_part_int : Integrable (fun ω ↦
        ⟪W₀.toEuclideanLin (F (y ω) θ₀) - c ω, W₀.toEuclideanLin (dF (y ω) θ₀ δθ)⟫_ℝ) μ := by
      simpa only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, LinearMap.coe_toContinuousLinearMap'] using
        ((ContinuousLinearMap.apply ℝ ℝ δθ).integrable_comp hint_dθ)
    have hid_eval : (∫ ω, popDataDg y c F dF (w₀, θ₀) ω ∂μ) (δw, δθ) =
        (∫ ω, ⟪W₀.toEuclideanLin (F (y ω) θ₀) - c ω, Δ.toEuclideanLin (F (y ω) θ₀)⟫_ℝ ∂μ) +
          (∫ ω, ⟪W₀.toEuclideanLin (F (y ω) θ₀) - c ω,
            W₀.toEuclideanLin (dF (y ω) θ₀ δθ)⟫_ℝ ∂μ) := by
      rw [ContinuousLinearMap.integral_apply hdg_int]
      have hpt : ∀ ω, popDataDg y c F dF (w₀, θ₀) ω (δw, δθ) =
          ⟪W₀.toEuclideanLin (F (y ω) θ₀) - c ω, Δ.toEuclideanLin (F (y ω) θ₀)⟫_ℝ +
            ⟪W₀.toEuclideanLin (F (y ω) θ₀) - c ω, W₀.toEuclideanLin (dF (y ω) θ₀ δθ)⟫_ℝ :=
        fun ω ↦ by
          simp only [popDataDg, ContinuousLinearMap.comp_apply, add_apply,
            ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst',
            ContinuousLinearMap.coe_snd', innerSL_apply_apply, w₀, ← hΔ, popEvalVecCLM_apply,
            inner_add_right]
          ring
      simp_rw [hpt]
      exact integral_add hw_part_int hθ_part_int
    have hgrad_W : (∫ ω, ⟪W₀.toEuclideanLin (F (y ω) θ₀) - c ω,
          Δ.toEuclideanLin (F (y ω) θ₀)⟫_ℝ ∂μ) + lam * ⟪W₀, Δ⟫_ℝ = dW_lin Δ := by
      rw [integral_inner_residual_eq_fderiv_weights lam W₀ Δ hF_memLp hc_memLp,
        frobeniusInnerCLM_apply]
    have hgrad_θ : (∫ ω, ⟪W₀.toEuclideanLin (F (y ω) θ₀) - c ω,
          W₀.toEuclideanLin (dF (y ω) θ₀ δθ)⟫_ℝ ∂μ) + α * ⟪L θ₀, L δθ⟫_ℝ =
        separableLSGradThetaCLM μ y c F (fun z ↦ dF z θ₀) L α W₀ θ₀ δθ :=
      (separableLSGradThetaCLM_apply (y := y) (dF := fun z ↦ dF z θ₀) L α W₀ θ₀ δθ
        hint_dθ).symm
    have hdgW_apply : dgW δw = dW_lin Δ := rfl
    calc ((∫ ω, popDataDg y c F dF (w₀, θ₀) ω ∂μ) +
          α • ((innerSL ℝ (L θ₀)).comp (L.comp (ContinuousLinearMap.snd ℝ
            (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta)))) +
          lam • ((innerSL ℝ w₀).comp (ContinuousLinearMap.fst ℝ
            (EuclideanSpace ℝ (nOut × nTarget)) (EuclideanSpace ℝ nTheta)))) (δw, δθ)
        = (∫ ω, popDataDg y c F dF (w₀, θ₀) ω ∂μ) (δw, δθ) + α * ⟪L θ₀, L δθ⟫_ℝ +
            lam * ⟪W₀, Δ⟫_ℝ := by
          simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
            w₀, ← hΔ, inner_vecEuclideanEquiv]
      _ = ((∫ ω, ⟪W₀.toEuclideanLin (F (y ω) θ₀) - c ω, Δ.toEuclideanLin (F (y ω) θ₀)⟫_ℝ ∂μ) +
            lam * ⟪W₀, Δ⟫_ℝ) +
          ((∫ ω, ⟪W₀.toEuclideanLin (F (y ω) θ₀) - c ω,
            W₀.toEuclideanLin (dF (y ω) θ₀ δθ)⟫_ℝ ∂μ) + α * ⟪L θ₀, L δθ⟫_ℝ) := by
          rw [hid_eval]; ring
      _ = (dgW.coprod (separableLSGradThetaCLM μ y c F (fun z ↦ dF z θ₀) L α W₀ θ₀))
            (δw, δθ) := by
          rw [hgrad_W, hgrad_θ, ContinuousLinearMap.coprod_apply, hdgW_apply]
  have hpull := hasFDerivAt_of_vecEuclideanEquiv_prod' dW_lin htot_eq fun Δ ↦ by
    change dW_lin Δ =
      dW_lin ((vecEuclideanEquiv nTarget nOut).symm (vecEuclideanEquiv nTarget nOut Δ))
    rw [LinearIsometryEquiv.symm_apply_apply]
  refine hpull.congr_of_eventuallyEq (Eventually.of_forall fun ⟨W', θ'⟩ ↦ ?_)
  simp only [Function.uncurry_apply_pair, separableLSObj_def, popDataLoss, popEvalVecCLM_apply,
    norm_vecEuclideanEquiv]

/-- **Differentiation Under the Expectation (`D_θ E = E D_θ`)** for `separableLSObj` at fixed `W`
via dominated convergence. -/
theorem hasFDerivAt_separableLSObj_theta {μ : Measure Ω} [IsProbabilityMeasure μ]
    {y : Ω → Y} {c : Ω → EuclideanSpace ℝ nTarget}
    {F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut}
    {dF : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nOut}
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W : Matrix nTarget nOut ℝ) {θ : EuclideanSpace ℝ nTheta}
    {s : Set (EuclideanSpace ℝ nTheta)} {M : Ω → ℝ}
    (hs : s ∈ 𝓝 θ)
    (hF_aesm : ∀ᶠ τ in 𝓝 θ, AEStronglyMeasurable (fun ω ↦ F (y ω) τ) μ)
    (hF_memLp : MemLp (fun ω ↦ F (y ω) θ) 2 μ)
    (hc_memLp : MemLp c 2 μ)
    (hdF_aesm : AEStronglyMeasurable (fun ω ↦ dF (y ω) θ) μ)
    (hF_diff : ∀ᵐ ω ∂μ, ∀ τ ∈ s, HasFDerivAt (F (y ω)) (dF (y ω) τ) τ)
    (hdF_bound : ∀ᵐ ω ∂μ, ∀ τ ∈ s, ‖dF (y ω) τ‖ ≤ M ω)
    (hM_memLp : MemLp M 2 μ) :
    HasFDerivAt (fun τ ↦ separableLSObj μ y c F L α lam W τ)
      (separableLSGradThetaCLM μ y c F (fun z ↦ dF z θ) L α W θ) θ := by
  let dW := frobeniusInnerCLM (W * featureCov μ F y θ +
    W * Matrix.vecMulVec (featureMean μ F y θ) (featureMean μ F y θ) +
    lam • W - targetFeatureCross μ F y c θ)
  let dθ := separableLSGradThetaCLM μ y c F (fun z ↦ dF z θ) L α W θ
  have hjoint : HasFDerivAt (Function.uncurry (separableLSObj μ y c F L α lam))
      (dW.coprod dθ) (W, θ) :=
    hasFDerivAt_separableLSObj_uncurry L α lam W hs hF_aesm hF_memLp hc_memLp
      hdF_aesm hF_diff hdF_bound hM_memLp
  refine (hjoint.comp θ (hasFDerivAt_prodMk_right W θ)).congr_fderiv
    (ContinuousLinearMap.ext fun δθ ↦ ?_)
  change (dW.coprod dθ) (ContinuousLinearMap.inr ℝ (Matrix nTarget nOut ℝ)
    (EuclideanSpace ℝ nTheta) δθ) = dθ δθ
  simp only [ContinuousLinearMap.inr_apply, ContinuousLinearMap.coprod_apply, map_zero, zero_add]

private lemma integral_batchLSGradThetaCLM_eq_separableLSGradThetaCLM {batch : Type*}
    [Fintype batch] [Nonempty batch] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {mY : MeasurableSpace Y}
    (y : Ω → Y) (c : Ω → EuclideanSpace ℝ nTarget)
    (y_b : Ω → batch → Y) (c_b : Ω → batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (dF : Y → EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α : ℝ)
    (W : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta) {M : Ω → ℝ}
    (hident : ∀ i : batch, IdentDistrib (fun ω ↦ (y_b ω i, c_b ω i))
      (fun ω ↦ (y ω, c ω)) μ μ)
    (hF_meas : Measurable fun z : Y ↦ F z θ)
    (hdF_meas : Measurable fun z : Y ↦ dF z)
    (hF_memLp : MemLp (fun ω ↦ F (y ω) θ) 2 μ)
    (hc_memLp : MemLp c 2 μ)
    (hdF_aesm : AEStronglyMeasurable (fun ω ↦ dF (y ω)) μ)
    (hdF_bound : ∀ᵐ ω ∂μ, ‖dF (y ω)‖ ≤ M ω)
    (hM_memLp : MemLp M 2 μ) (u : EuclideanSpace ℝ nTheta) :
    (∫ ω, batchLSGradThetaCLM (y_b ω) (c_b ω) F (fun i ↦ dF (y_b ω i)) L α W θ u ∂μ) =
      separableLSGradThetaCLM μ y c F dF L α W θ u := by
  let g : Y × EuclideanSpace ℝ nTarget → ℝ :=
    fun p ↦ ⟪W.toEuclideanLin (F p.1 θ) - p.2, W.toEuclideanLin (dF p.1 u)⟫_ℝ
  have hg_meas : Measurable g :=
    continuous_inner.measurable.comp
      ((((W.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
        hF_meas).comp measurable_fst).sub measurable_snd).prodMk
        (W.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
          ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ nOut) u).continuous.measurable.comp
            (hdF_meas.comp measurable_fst))))
  have hident_g : ∀ i : batch,
      IdentDistrib (fun ω ↦ g (y_b ω i, c_b ω i)) (fun ω ↦ g (y ω, c ω)) μ μ :=
    fun i ↦ (hident i).comp hg_meas
  have hint_clm := integrable_separableDataGradTheta W θ hF_memLp hc_memLp hdF_aesm
    hdF_bound hM_memLp
  have hg_int : Integrable (fun ω ↦ g (y ω, c ω)) μ := by
    simpa only [g, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply, LinearMap.coe_toContinuousLinearMap'] using
      (ContinuousLinearMap.apply ℝ ℝ u).integrable_comp hint_clm
  have hint_i : ∀ i : batch, Integrable (fun ω ↦ g (y_b ω i, c_b ω i)) μ :=
    fun i ↦ (hident_g i).symm.integrable_snd hg_int
  have hbatch_eq : ∀ ω,
      batchLSGradThetaCLM (y_b ω) (c_b ω) F (fun i ↦ dF (y_b ω i)) L α W θ u =
        ((Fintype.card batch : ℝ)⁻¹) * ∑ i : batch, g (y_b ω i, c_b ω i) +
          α * ⟪L θ, L u⟫_ℝ := fun ω ↦ by
    rw [batchLSGradThetaCLM_apply]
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
    inv_mul_cancel₀ hbne, one_mul, separableLSGradThetaCLM_apply L α W θ u hint_clm]

/-- **Partial `θ`-Derivative Unbiasedness (`E[D_θ Φ_k] = D_θ Φ`)**: derived directly from
`IdentDistrib`, `MemLp`, and dominated convergence (`D_θ E = E D_θ`). -/
theorem integral_fderiv_batchLSObj_theta_eq {batch : Type*} [Fintype batch] [Nonempty batch]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {mY : MeasurableSpace Y}
    (y : Ω → Y) (c : Ω → EuclideanSpace ℝ nTarget)
    (y_b : Ω → batch → Y) (c_b : Ω → batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    {dF : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nOut}
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    (W : Matrix nTarget nOut ℝ) {θ : EuclideanSpace ℝ nTheta}
    {s : Set (EuclideanSpace ℝ nTheta)} {M : Ω → ℝ}
    (hident : ∀ i : batch, IdentDistrib (fun ω ↦ (y_b ω i, c_b ω i))
      (fun ω ↦ (y ω, c ω)) μ μ)
    (hs : s ∈ 𝓝 θ)
    (hF_meas : Measurable fun z : Y ↦ F z θ)
    (hdF_meas : Measurable fun z : Y ↦ dF z θ)
    (hF_aesm : ∀ᶠ τ in 𝓝 θ, AEStronglyMeasurable (fun ω ↦ F (y ω) τ) μ)
    (hF_memLp : MemLp (fun ω ↦ F (y ω) θ) 2 μ)
    (hc_memLp : MemLp c 2 μ)
    (hdF_aesm : AEStronglyMeasurable (fun ω ↦ dF (y ω) θ) μ)
    (hF_diff : ∀ z : Y, ∀ τ ∈ s, HasFDerivAt (F z) (dF z τ) τ)
    (hdF_bound : ∀ᵐ ω ∂μ, ∀ τ ∈ s, ‖dF (y ω) τ‖ ≤ M ω)
    (hM_memLp : MemLp M 2 μ) (u : EuclideanSpace ℝ nTheta) :
    (∫ ω, fderiv ℝ (fun τ ↦ batchLSObj (y_b ω) (c_b ω) F L α lam W τ) θ u ∂μ) =
      fderiv ℝ (fun τ ↦ separableLSObj μ y c F L α lam W τ) θ u := by
  have hθ_s : θ ∈ s := mem_of_mem_nhds hs
  have hpop := hasFDerivAt_separableLSObj_theta L α lam W hs hF_aesm hF_memLp hc_memLp
    hdF_aesm (Eventually.of_forall fun ω τ hτ ↦ hF_diff (y ω) τ hτ) hdF_bound hM_memLp
  have hbatch : ∀ ω, fderiv ℝ (fun τ ↦ batchLSObj (y_b ω) (c_b ω) F L α lam W τ) θ u =
      batchLSGradThetaCLM (y_b ω) (c_b ω) F (fun i ↦ dF (y_b ω i) θ) L α W θ u := fun ω ↦ by
    rw [(hasFDerivAt_batchLSObj_theta (y_b ω) (c_b ω) F L α lam W
      fun i ↦ hF_diff (y_b ω i) θ hθ_s).fderiv]
  simp_rw [hbatch]
  rw [hpop.fderiv]
  exact integral_batchLSGradThetaCLM_eq_separableLSGradThetaCLM y c y_b c_b F (fun z ↦ dF z θ)
    L α W θ hident hF_meas hdF_meas hF_memLp hc_memLp hdF_aesm
    (hdF_bound.mono fun ω h ↦ h θ hθ_s) hM_memLp u

omit [Fintype nTheta] in
private lemma integrable_batchLSGradWeightsCLM_apply {batch : Type*} [Fintype batch]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {mY : MeasurableSpace Y}
    {y : Ω → Y} {c : Ω → EuclideanSpace ℝ nTarget}
    {y_b : Ω → batch → Y} {c_b : Ω → batch → EuclideanSpace ℝ nTarget}
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (lam : ℝ) (W₀ v : Matrix nTarget nOut ℝ) (θ : EuclideanSpace ℝ nTheta)
    (hident : ∀ i : batch, IdentDistrib (fun ω ↦ (y_b ω i, c_b ω i))
      (fun ω ↦ (y ω, c ω)) μ μ)
    (hF_meas : Measurable fun z : Y ↦ F z θ)
    (hF_memLp : MemLp (fun ω ↦ F (y ω) θ) 2 μ) (hc_memLp : MemLp c 2 μ) :
    Integrable (fun ω ↦ batchLSGradWeightsCLM (y_b ω) (c_b ω) F lam W₀ θ v) μ := by
  let gW : Y × EuclideanSpace ℝ nTarget → ℝ :=
    fun p ↦ ⟪W₀.toEuclideanLin (F p.1 θ) - p.2, v.toEuclideanLin (F p.1 θ)⟫_ℝ
  have hgW_meas : Measurable gW :=
    continuous_inner.measurable.comp
      ((((W₀.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
        hF_meas).comp measurable_fst).sub measurable_snd).prodMk
        ((v.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hF_meas).comp
          measurable_fst))
  have hres_memLp : MemLp (fun ω ↦ W₀.toEuclideanLin (F (y ω) θ) - c ω) 2 μ :=
    (W₀.toEuclideanLin.toContinuousLinearMap.comp_memLp' hF_memLp).sub hc_memLp
  have hvf_memLp : MemLp (fun ω ↦ v.toEuclideanLin (F (y ω) θ)) 2 μ :=
    v.toEuclideanLin.toContinuousLinearMap.comp_memLp' hF_memLp
  have hgW_int : Integrable (fun ω ↦ gW (y ω, c ω)) μ :=
    (hres_memLp.norm.integrable_mul hvf_memLp.norm).mono'
      (hres_memLp.aestronglyMeasurable.inner hvf_memLp.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs, Pi.mul_apply, gW] using abs_real_inner_le_norm _ _)
  have hint_i : ∀ i : batch, Integrable (fun ω ↦ gW (y_b ω i, c_b ω i)) μ := fun i ↦
    ((hident i).comp hgW_meas).symm.integrable_snd hgW_int
  have hpt : (fun ω ↦ batchLSGradWeightsCLM (y_b ω) (c_b ω) F lam W₀ θ v) =
      fun ω ↦ ((Fintype.card batch : ℝ)⁻¹) * ∑ i : batch, gW (y_b ω i, c_b ω i) +
        lam * ⟪W₀, v⟫_ℝ := funext fun ω ↦ by
    rw [batchLSGradWeightsCLM_apply]
  rw [hpt]
  exact ((integrable_finsetSum univ fun i _ ↦ hint_i i).const_mul _).add (integrable_const _)

private lemma integrable_batchLSGradThetaCLM_apply {batch : Type*} [Fintype batch]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {mY : MeasurableSpace Y}
    {y : Ω → Y} {c : Ω → EuclideanSpace ℝ nTarget}
    {y_b : Ω → batch → Y} {c_b : Ω → batch → EuclideanSpace ℝ nTarget}
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    (dF : Y → EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nOut)
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α : ℝ)
    (W₀ : Matrix nTarget nOut ℝ) (θ u : EuclideanSpace ℝ nTheta) {M : Ω → ℝ}
    (hident : ∀ i : batch, IdentDistrib (fun ω ↦ (y_b ω i, c_b ω i))
      (fun ω ↦ (y ω, c ω)) μ μ)
    (hF_meas : Measurable fun z : Y ↦ F z θ)
    (hdF_meas : Measurable fun z : Y ↦ dF z)
    (hF_memLp : MemLp (fun ω ↦ F (y ω) θ) 2 μ) (hc_memLp : MemLp c 2 μ)
    (hdF_aesm : AEStronglyMeasurable (fun ω ↦ dF (y ω)) μ)
    (hdF_bound : ∀ᵐ ω ∂μ, ‖dF (y ω)‖ ≤ M ω) (hM_memLp : MemLp M 2 μ) :
    Integrable (fun ω ↦ batchLSGradThetaCLM (y_b ω) (c_b ω) F
      (fun i ↦ dF (y_b ω i)) L α W₀ θ u) μ := by
  let gθ : Y × EuclideanSpace ℝ nTarget → ℝ :=
    fun p ↦ ⟪W₀.toEuclideanLin (F p.1 θ) - p.2, W₀.toEuclideanLin (dF p.1 u)⟫_ℝ
  have hdFu_meas : Measurable fun z : Y ↦ dF z u :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ nOut) u).continuous.measurable.comp hdF_meas
  have hgθ_meas : Measurable gθ :=
    continuous_inner.measurable.comp
      ((((W₀.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
        hF_meas).comp measurable_fst).sub measurable_snd).prodMk
        ((W₀.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp hdFu_meas).comp
          measurable_fst))
  have hint_clm := integrable_separableDataGradTheta W₀ θ hF_memLp hc_memLp hdF_aesm
    hdF_bound hM_memLp
  have hgθ_int : Integrable (fun ω ↦ gθ (y ω, c ω)) μ := by
    simpa only [gθ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      innerSL_apply_apply, LinearMap.coe_toContinuousLinearMap'] using
      (ContinuousLinearMap.apply ℝ ℝ u).integrable_comp hint_clm
  have hint_i : ∀ i : batch, Integrable (fun ω ↦ gθ (y_b ω i, c_b ω i)) μ := fun i ↦
    ((hident i).comp hgθ_meas).symm.integrable_snd hgθ_int
  have hpt : (fun ω ↦ batchLSGradThetaCLM (y_b ω) (c_b ω) F
      (fun i ↦ dF (y_b ω i)) L α W₀ θ u) =
      fun ω ↦ ((Fintype.card batch : ℝ)⁻¹) * ∑ i : batch, gθ (y_b ω i, c_b ω i) +
        α * ⟪L θ, L u⟫_ℝ := funext fun ω ↦ by
    rw [batchLSGradThetaCLM_apply]
  rw [hpt]
  exact ((integrable_finsetSum univ fun i _ ↦ hint_i i).const_mul _).add (integrable_const _)

/-- **Full VarPro Unbiasedness (Equations (2.9)–(2.11))**:
combining `hasFDerivAt_separableLSObj_uncurry`,
`fderiv_separableLSObj_weights_optimalLinearWeights_eq_zero`,
`integral_fderiv_batchLSObj_weights_eq`, `integral_fderiv_reducedBatchObj_eq`, and
`integral_batchLSGradThetaCLM_eq_separableLSGradThetaCLM` directly from `IdentDistrib` and `MemLp`
(zero unproved expectation assumptions). -/
theorem integral_fderiv_reducedBatchLSObj_eq_of_identDistrib {batch : Type*} [Fintype batch]
    [Nonempty batch] {μ : Measure Ω} [IsProbabilityMeasure μ] {mY : MeasurableSpace Y}
    (y : Ω → Y) (c : Ω → EuclideanSpace ℝ nTarget)
    (y_b : Ω → batch → Y) (c_b : Ω → batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    {dF : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nOut}
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    {θ : EuclideanSpace ℝ nTheta} {dWhat : EuclideanSpace ℝ nTheta →L[ℝ] Matrix nTarget nOut ℝ}
    {s : Set (EuclideanSpace ℝ nTheta)} {M : Ω → ℝ}
    (hident : ∀ i : batch, IdentDistrib (fun ω ↦ (y_b ω i, c_b ω i))
      (fun ω ↦ (y ω, c ω)) μ μ)
    (hs : s ∈ 𝓝 θ)
    (hF_meas : Measurable fun z : Y ↦ F z θ)
    (hdF_meas : Measurable fun z : Y ↦ dF z θ)
    (hF_aesm : ∀ᶠ τ in 𝓝 θ, AEStronglyMeasurable (fun ω ↦ F (y ω) τ) μ)
    (hF_memLp : MemLp (fun ω ↦ F (y ω) θ) 2 μ)
    (hc_memLp : MemLp c 2 μ)
    (hdF_aesm : AEStronglyMeasurable (fun ω ↦ dF (y ω) θ) μ)
    (hF_diff : ∀ z : Y, ∀ τ ∈ s, HasFDerivAt (F z) (dF z τ) τ)
    (hdF_bound : ∀ᵐ ω ∂μ, ∀ τ ∈ s, ‖dF (y ω) τ‖ ≤ M ω)
    (hM_memLp : MemLp M 2 μ)
    (hWhat : HasFDerivAt (optimalLinearWeights μ F y c lam) dWhat θ)
    (hG : IsUnit (featureRegularizedGram μ F y θ lam)) :
    HasFDerivAt (reducedLSObj μ y c F L α lam)
      (separableLSGradThetaCLM μ y c F (fun z ↦ dF z θ) L α
        (optimalLinearWeights μ F y c lam θ) θ) θ ∧
      (∀ u : EuclideanSpace ℝ nTheta,
        ∫ ω, fderiv ℝ (fun τ ↦ reducedBatchLSObj μ y c (y_b ω) (c_b ω) F L α lam τ) θ u ∂μ =
          fderiv ℝ (reducedLSObj μ y c F L α lam) θ u) ∧
      (∀ u : EuclideanSpace ℝ nTheta,
        ∫ ω, fderiv ℝ (fun τ ↦ batchLSObj (y_b ω) (c_b ω) F L α lam
          (optimalLinearWeights μ F y c lam θ) τ) θ u ∂μ =
          fderiv ℝ (reducedLSObj μ y c F L α lam) θ u) := by
  let W_hat := optimalLinearWeights μ F y c lam
  have hθ_s : θ ∈ s := mem_of_mem_nhds hs
  have hΦ_pop := hasFDerivAt_separableLSObj_uncurry L α lam (W_hat θ) hs hF_aesm hF_memLp
    hc_memLp hdF_aesm (Eventually.of_forall fun ω τ hτ ↦ hF_diff (y ω) τ hτ) hdF_bound hM_memLp
  have hdW_pop : W_hat θ * featureCov μ F y θ +
      W_hat θ * Matrix.vecMulVec (featureMean μ F y θ) (featureMean μ F y θ) +
      lam • W_hat θ - targetFeatureCross μ F y c θ = 0 := by
    rw [show W_hat θ * featureCov μ F y θ +
        W_hat θ * Matrix.vecMulVec (featureMean μ F y θ) (featureMean μ F y θ) +
        lam • W_hat θ = W_hat θ * featureRegularizedGram μ F y θ lam by
      simp [featureRegularizedGram_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one],
      optimalLinearWeights_mul_featureRegularizedGram hG, sub_self]
  have hdW_zero : frobeniusInnerCLM (W_hat θ * featureCov μ F y θ +
      W_hat θ * Matrix.vecMulVec (featureMean μ F y θ) (featureMean μ F y θ) +
      lam • W_hat θ - targetFeatureCross μ F y c θ) = 0 := by
    rw [hdW_pop, frobeniusInnerCLM_zero]
  have hΦ_batch : ∀ ω, HasFDerivAt (Function.uncurry (batchLSObj (y_b ω) (c_b ω) F L α lam))
      ((batchLSGradWeightsCLM (y_b ω) (c_b ω) F lam (W_hat θ) θ).coprod
        (batchLSGradThetaCLM (y_b ω) (c_b ω) F (fun i ↦ dF (y_b ω i) θ) L α (W_hat θ) θ))
      (W_hat θ, θ) := fun ω ↦
    hasFDerivAt_batchLSObj_uncurry (y_b ω) (c_b ω) F L α lam (W_hat θ)
      fun i ↦ hF_diff (y_b ω i) θ hθ_s
  have hintW : ∀ v : Matrix nTarget nOut ℝ,
      Integrable (fun ω ↦ batchLSGradWeightsCLM (y_b ω) (c_b ω) F lam (W_hat θ) θ v) μ :=
    fun v ↦ integrable_batchLSGradWeightsCLM_apply F lam (W_hat θ) v θ hident hF_meas hF_memLp
      hc_memLp
  have hintθ : ∀ u : EuclideanSpace ℝ nTheta, Integrable (fun ω ↦
      batchLSGradThetaCLM (y_b ω) (c_b ω) F (fun i ↦ dF (y_b ω i) θ) L α (W_hat θ) θ u) μ :=
    fun u ↦ integrable_batchLSGradThetaCLM_apply F (fun z ↦ dF z θ) L α (W_hat θ) θ u hident
      hF_meas hdF_meas hF_memLp hc_memLp hdF_aesm (hdF_bound.mono fun ω h ↦ h θ hθ_s) hM_memLp
  have hexpW : ∀ v : Matrix nTarget nOut ℝ,
      ∫ ω, batchLSGradWeightsCLM (y_b ω) (c_b ω) F lam (W_hat θ) θ v ∂μ =
        frobeniusInnerCLM (W_hat θ * featureCov μ F y θ +
          W_hat θ * Matrix.vecMulVec (featureMean μ F y θ) (featureMean μ F y θ) +
          lam • W_hat θ - targetFeatureCross μ F y c θ) v := fun v ↦ by
    have hbatch_eq : ∀ ω, batchLSGradWeightsCLM (y_b ω) (c_b ω) F lam (W_hat θ) θ v =
        fderiv ℝ (fun W' ↦ batchLSObj (y_b ω) (c_b ω) F L α lam W' θ) (W_hat θ) v := fun ω ↦ by
      rw [(hasFDerivAt_batchLSObj_weights (y_b ω) (c_b ω) F L α lam (W_hat θ) θ).fderiv]
    simp_rw [hbatch_eq]
    rw [integral_fderiv_batchLSObj_weights_eq y c y_b c_b F L α lam (W_hat θ) θ hident hF_meas
        hF_memLp hc_memLp v,
      fderiv_separableLSObj_weights_optimalLinearWeights_eq_zero L α lam hF_memLp hc_memLp hG,
      hdW_zero, zero_apply]
  have hexpθ : ∀ u : EuclideanSpace ℝ nTheta,
      ∫ ω, batchLSGradThetaCLM (y_b ω) (c_b ω) F (fun i ↦ dF (y_b ω i) θ) L α
        (W_hat θ) θ u ∂μ =
        separableLSGradThetaCLM μ y c F (fun z ↦ dF z θ) L α (W_hat θ) θ u :=
    integral_batchLSGradThetaCLM_eq_separableLSGradThetaCLM y c y_b c_b F (fun z ↦ dF z θ) L α
      (W_hat θ) θ hident hF_meas hdF_meas hF_memLp hc_memLp hdF_aesm
      (hdF_bound.mono fun ω h ↦ h θ hθ_s) hM_memLp
  obtain ⟨hred_pop, hred_batch, hpart⟩ :=
    integral_fderiv_reducedBatchObj_eq hΦ_pop hdW_zero hΦ_batch hWhat hintW hintθ hexpW hexpθ
  have hred_pop' : HasFDerivAt (reducedLSObj μ y c F L α lam)
      (separableLSGradThetaCLM μ y c F (fun z ↦ dF z θ) L α (W_hat θ) θ) θ :=
    hred_pop.congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ reducedLSObj_def μ y c F L α lam τ)
  refine ⟨hred_pop', fun u ↦ ?_, fun u ↦ ?_⟩
  · have hrb : ∀ ω, (fun τ ↦ reducedBatchLSObj μ y c (y_b ω) (c_b ω) F L α lam τ) =
        fun τ ↦ batchLSObj (y_b ω) (c_b ω) F L α lam (W_hat τ) τ := fun ω ↦
      funext fun τ ↦ reducedBatchLSObj_def μ y c (y_b ω) (c_b ω) F L α lam τ
    simp_rw [hrb, hred_batch u, hred_pop'.fderiv]
  · have hbatch_eq : ∀ ω, fderiv ℝ (fun τ ↦ batchLSObj (y_b ω) (c_b ω) F L α lam
        (optimalLinearWeights μ F y c lam θ) τ) θ u =
        batchLSGradThetaCLM (y_b ω) (c_b ω) F (fun i ↦ dF (y_b ω i) θ) L α (W_hat θ) θ u :=
      fun ω ↦ by
        rw [(hasFDerivAt_batchLSObj_theta (y_b ω) (c_b ω) F L α lam
          (optimalLinearWeights μ F y c lam θ) fun i ↦ hF_diff (y_b ω i) θ hθ_s).fderiv]
    rw [integral_congr_ae (Eventually.of_forall hbatch_eq), hpart u, hred_pop.fderiv,
      hred_pop'.fderiv]

/-- **Unbiasedness of `varProBatchDirection` from `IdentDistrib` +
`MemLp`**: proves integrability of `varProBatchDirection`, exact vector expectation identity
`E[p_k(θ; Ŵ(θ))] = -∇ Φ^red(θ)`, and inner-product equality against every direction `u`. -/
theorem integral_inner_varProBatchDirection_eq_of_identDistrib {batch : Type*} [Fintype batch]
    [Nonempty batch] {μ : Measure Ω} [IsProbabilityMeasure μ] {mY : MeasurableSpace Y}
    (y : Ω → Y) (c : Ω → EuclideanSpace ℝ nTarget)
    (y_b : Ω → batch → Y) (c_b : Ω → batch → EuclideanSpace ℝ nTarget)
    (F : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nOut)
    {dF : Y → EuclideanSpace ℝ nTheta → EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nOut}
    (L : EuclideanSpace ℝ nTheta →L[ℝ] EuclideanSpace ℝ nReg) (α lam : ℝ)
    {θ : EuclideanSpace ℝ nTheta} {dWhat : EuclideanSpace ℝ nTheta →L[ℝ] Matrix nTarget nOut ℝ}
    {s : Set (EuclideanSpace ℝ nTheta)} {M : Ω → ℝ}
    (hident : ∀ i : batch, IdentDistrib (fun ω ↦ (y_b ω i, c_b ω i))
      (fun ω ↦ (y ω, c ω)) μ μ)
    (hs : s ∈ 𝓝 θ)
    (hF_meas : Measurable fun z : Y ↦ F z θ)
    (hdF_meas : Measurable fun z : Y ↦ dF z θ)
    (hF_aesm : ∀ᶠ τ in 𝓝 θ, AEStronglyMeasurable (fun ω ↦ F (y ω) τ) μ)
    (hF_memLp : MemLp (fun ω ↦ F (y ω) θ) 2 μ)
    (hc_memLp : MemLp c 2 μ)
    (hdF_aesm : AEStronglyMeasurable (fun ω ↦ dF (y ω) θ) μ)
    (hF_diff : ∀ z : Y, ∀ τ ∈ s, HasFDerivAt (F z) (dF z τ) τ)
    (hdF_bound : ∀ᵐ ω ∂μ, ∀ τ ∈ s, ‖dF (y ω) τ‖ ≤ M ω)
    (hM_memLp : MemLp M 2 μ)
    (hWhat : HasFDerivAt (optimalLinearWeights μ F y c lam) dWhat θ)
    (hG : IsUnit (featureRegularizedGram μ F y θ lam)) :
    Integrable (fun ω ↦ varProBatchDirection μ y c (y_b ω) (c_b ω) F L α lam θ) μ ∧
      (∫ ω, varProBatchDirection μ y c (y_b ω) (c_b ω) F L α lam θ ∂μ) =
        -(gradient (reducedLSObj μ y c F L α lam) θ) ∧
      ∀ u : EuclideanSpace ℝ nTheta,
        ⟪∫ ω, varProBatchDirection μ y c (y_b ω) (c_b ω) F L α lam θ ∂μ, u⟫_ℝ =
          ⟪-(gradient (reducedLSObj μ y c F L α lam) θ), u⟫_ℝ := by
  have hθ_s : θ ∈ s := mem_of_mem_nhds hs
  let W_hatθ := optimalLinearWeights μ F y c lam θ
  obtain ⟨hred_pop, _, hpart⟩ := integral_fderiv_reducedBatchLSObj_eq_of_identDistrib
    y c y_b c_b F L α lam hident hs hF_meas hdF_meas hF_aesm hF_memLp hc_memLp hdF_aesm
    hF_diff hdF_bound hM_memLp hWhat hG
  have hint_dir : Integrable
      (fun ω ↦ varProBatchDirection μ y c (y_b ω) (c_b ω) F L α lam θ) μ := by
    let b := EuclideanSpace.basisFun nTheta ℝ
    have hsum_dir : (fun ω ↦ varProBatchDirection μ y c (y_b ω) (c_b ω) F L α lam θ) =
        fun ω ↦ - ∑ j : nTheta,
          (batchLSGradThetaCLM (y_b ω) (c_b ω) F (fun i ↦ dF (y_b ω i) θ) L α W_hatθ θ (b j)) •
            b j := funext fun ω ↦ by
      have hrepr := (b.sum_repr' (-varProBatchDirection μ y c (y_b ω) (c_b ω) F L α lam θ))
      have hcoord : ∀ j : nTheta,
          ⟪b j, -varProBatchDirection μ y c (y_b ω) (c_b ω) F L α lam θ⟫_ℝ =
            batchLSGradThetaCLM (y_b ω) (c_b ω) F (fun i ↦ dF (y_b ω i) θ) L α W_hatθ θ
              (b j) := fun j ↦ by
        rw [varProBatchDirection_def, neg_neg, gradient, real_inner_comm,
          InnerProductSpace.toDual_symm_apply,
          (hasFDerivAt_batchLSObj_theta (y_b ω) (c_b ω) F L α lam W_hatθ
            fun i ↦ hF_diff (y_b ω i) θ hθ_s).fderiv]
      simp_rw [hcoord] at hrepr
      calc varProBatchDirection μ y c (y_b ω) (c_b ω) F L α lam θ
          = -(-varProBatchDirection μ y c (y_b ω) (c_b ω) F L α lam θ) := (neg_neg _).symm
        _ = -∑ j : nTheta,
              (batchLSGradThetaCLM (y_b ω) (c_b ω) F (fun i ↦ dF (y_b ω i) θ) L α W_hatθ θ
                (b j)) • b j := congrArg Neg.neg hrepr.symm
    rw [hsum_dir]
    refine (integrable_finsetSum univ fun j _ ↦ ?_).neg
    exact (integrable_batchLSGradThetaCLM_apply F (fun z ↦ dF z θ) L α W_hatθ θ (b j) hident
      hF_meas hdF_meas hF_memLp hc_memLp hdF_aesm (hdF_bound.mono fun ω h ↦ h θ hθ_s)
      hM_memLp).smul_const (b j)
  have hinner : ∀ u : EuclideanSpace ℝ nTheta,
      ⟪∫ ω, varProBatchDirection μ y c (y_b ω) (c_b ω) F L α lam θ ∂μ, u⟫_ℝ =
        ⟪-(gradient (reducedLSObj μ y c F L α lam) θ), u⟫_ℝ :=
    fun u ↦ integral_inner_varProBatchDirection_eq y c y_b c_b F L α lam hred_pop hint_dir
      (fun v ↦ by rw [hpart v, hred_pop.fderiv]) u
  refine ⟨hint_dir, ?_, hinner⟩
  exact ext_inner_right ℝ fun u ↦ hinner u

/-- **Concrete `Fin 2` Witness for Section 2.2**:
exhibits a non-degenerate `2`-point distribution with `α = 1`, `lam = 1`, `L = id ≠ 0`,
`Ŵ(θ₀) ≠ 0`, `dWhat ≠ 0`, where all hypotheses of
`integral_fderiv_reducedBatchLSObj_eq_of_identDistrib` and
`integral_inner_varProBatchDirection_eq_of_identDistrib` hold jointly, the single-batch implicit
VarPro term `[D_W Φ_k(W, θ₀)]_{W=Ŵ(θ₀)} ∘ D_θ Ŵ(θ₀)` is strictly nonzero (`3 / 25 ≠ 0`) for
sample `0`, yet its expectation vanishes and `E[varProBatchDirection] = -∇ Φ^red(θ₀)`. -/
theorem exists_nonzero_batch_implicit_varpro_term_fin_two :
    let μ : Measure (Fin 2) := ((2 : ℝ≥0∞)⁻¹) • Measure.count
    let y : Fin 2 → Fin 2 := id
    let c : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun ω ↦ WithLp.toLp 2 ![if ω = 0 then (2 : ℝ) else 0, 0]
    let y_b : Fin 2 → Unit → Fin 2 := fun ω _ ↦ ω
    let c_b : Fin 2 → Unit → EuclideanSpace ℝ (Fin 2) := fun ω _ ↦ c ω
    let F : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun ω θ ↦ WithLp.toLp 2 ![θ 0, if ω = 0 then (1 : ℝ) else -1]
    let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 0]
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    ∃ dWhat : EuclideanSpace ℝ (Fin 2) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
      IsProbabilityMeasure μ ∧
      HasFDerivAt (optimalLinearWeights μ F y c 1) dWhat θ₀ ∧
      fderiv ℝ (fun W' ↦ batchLSObj (y_b 0) (c_b 0) F L 1 1 W' θ₀)
        (optimalLinearWeights μ F y c 1 θ₀) (dWhat u₀) ≠ 0 ∧
      (∫ ω, ((fderiv ℝ (fun W' ↦ batchLSObj (y_b ω) (c_b ω) F L 1 1 W' θ₀)
        (optimalLinearWeights μ F y c 1 θ₀)).comp dWhat) u₀ ∂μ) = 0 ∧
      (∫ ω, varProBatchDirection μ y c (y_b ω) (c_b ω) F L 1 1 θ₀ ∂μ) =
        -(gradient (reducedLSObj μ y c F L 1 1) θ₀) := by
  intro μ y c y_b c_b F L θ₀ u₀
  have hμ : IsProbabilityMeasure μ := ⟨by
    change (((2 : ℝ≥0∞)⁻¹) • Measure.count : Measure (Fin 2)) Set.univ = 1
    rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_fin, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hint_count : ∀ g : Fin 2 → ℝ, ∫ ω, g ω ∂μ = (1 / 2 : ℝ) * (g 0 + g 1) := fun g ↦ by
    change ∫ ω, g ω ∂(((2 : ℝ≥0∞)⁻¹) • Measure.count : Measure (Fin 2)) =
      (1 / 2 : ℝ) * (g 0 + g 1)
    rw [integral_smul_measure, integral_fintype Integrable.of_finite, Fin.sum_univ_two]
    simp [Measure.real, ENNReal.toReal_inv]
  have hint_clm_fin : ∀ (τ : EuclideanSpace ℝ (Fin 2)),
      optimalLinearWeights μ F y c 1 τ =
        Matrix.of ![![(τ 0) / ((τ 0) ^ 2 + 1), (1 / 2 : ℝ)], ![0, 0]] := fun τ ↦ by
    have hm : featureMean μ F y τ = ![τ 0, 0] := by
      ext j; rw [featureMean_apply Integrable.of_finite, hint_count]
      fin_cases j <;> simp [F, y]; ring
    have hcov_gram : featureCov μ F y τ +
        Matrix.vecMulVec (featureMean μ F y τ) (featureMean μ F y τ) +
        (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![(τ 0) ^ 2 + 1, (0 : ℝ)], ![0, 2]] := by
      have hcov : featureCov μ F y τ = Matrix.of ![![(0 : ℝ), 0], ![0, 1]] := by
        ext i j
        rw [featureCov_apply_eq_integral MemLp.of_discrete, hint_count, hm]
        fin_cases i <;> fin_cases j <;> simp [F, y]; ring
      rw [hcov, hm]; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
        smul_eq_mul]
      fin_cases i <;> fin_cases j <;> simp <;> ring
    have hGinv : (featureRegularizedGram μ F y τ 1)⁻¹ =
        Matrix.of ![![((τ 0) ^ 2 + 1)⁻¹, (0 : ℝ)], ![0, (2 : ℝ)⁻¹]] := by
      rw [featureRegularizedGram_def, hcov_gram]
      refine Matrix.inv_eq_right_inv ?_
      have hpos : (τ 0) ^ 2 + 1 ≠ 0 := by positivity
      ext i j; fin_cases i <;> fin_cases j
      · simpa [Matrix.mul_apply, Fin.sum_univ_two] using mul_inv_cancel₀ hpos
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hcross : targetFeatureCross μ F y c τ = Matrix.of ![![τ 0, (1 : ℝ)], ![0, 0]] := by
      ext i j; rw [targetFeatureCross_apply, hint_count]
      fin_cases i <;> fin_cases j <;> simp [F, y, c]
    rw [optimalLinearWeights_def, hcross, hGinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]
  let dWhatCLM : ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun r ↦ Matrix.of ![![r, (0 : ℝ)], ![0, 0]]
        map_add' := fun a b ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp
        map_smul' := fun r a ↦ by ext i j; fin_cases i <;> fin_cases j <;> simp }
  let dWhat : EuclideanSpace ℝ (Fin 2) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    ((-3 / 25 : ℝ) • dWhatCLM).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
  have hderiv_φ : HasDerivAt (fun t : ℝ ↦ t / (t ^ 2 + 1)) (-3 / 25 : ℝ) 2 := by
    have hnum : HasDerivAt (fun t : ℝ ↦ t) 1 2 := hasDerivAt_id 2
    have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * 2 ^ 1) 2 := by
      simpa using (hasDerivAt_pow 2 (2 : ℝ)).add_const 1
    convert hnum.div hden (by norm_num) using 1; norm_num
  have hWhat : HasFDerivAt (optimalLinearWeights μ F y c 1) dWhat θ₀ := by
    have hproj : HasFDerivAt (fun τ : EuclideanSpace ℝ (Fin 2) ↦ τ 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) θ₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hscalar : HasFDerivAt (fun τ : EuclideanSpace ℝ (Fin 2) ↦ τ 0 / ((τ 0) ^ 2 + 1))
        ((-3 / 25 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) θ₀ := by
      have hderiv_at : HasDerivAt (fun t : ℝ ↦ t / (t ^ 2 + 1)) (-3 / 25 : ℝ) (θ₀ 0) := by
        simpa [θ₀] using hderiv_φ
      simpa only [Function.comp_def, smul_eq_mul] using hderiv_at.comp_hasFDerivAt θ₀ hproj
    have hmat :=
      (dWhatCLM.hasFDerivAt.comp θ₀ hscalar).add_const (Matrix.of ![![(0 : ℝ), 1 / 2], ![0, 0]])
    refine (hmat.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_fderiv ?_
    · rw [hint_clm_fin τ]
      ext i j; fin_cases i <;> fin_cases j <;> simp [dWhatCLM]
    · ext u i j; fin_cases i <;> fin_cases j <;> simp [dWhat, dWhatCLM]
  let dF₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ WithLp.toLp 2 ![u 0, 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp }
  let dF : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ dF₀
  have hF_diff : ∀ z : Fin 2, ∀ τ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      HasFDerivAt (F z) (dF z τ) τ := fun z τ _ ↦ by
    have hconst : F z = fun τ ↦ dF₀ τ + WithLp.toLp 2 ![0, if z = 0 then (1 : ℝ) else -1] := by
      ext τ i; fin_cases i <;> simp [F, dF₀]
    rw [hconst]; exact dF₀.hasFDerivAt.add_const _
  have hdF_bound : ∀ᵐ ω ∂μ, ∀ τ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      ‖dF (y ω) τ‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun _ _ _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      change (u 0) ^ 2 + 0 ^ 2 ≤ (u 0) ^ 2 + (u 1) ^ 2
      linarith [sq_nonneg (u 1)]
  have hident : ∀ i : Unit, IdentDistrib (fun ω ↦ (y_b ω i, c_b ω i))
      (fun ω ↦ (y ω, c ω)) μ μ :=
    fun _ ↦ IdentDistrib.refl Measurable.of_discrete.aemeasurable
  have hW_eval : optimalLinearWeights μ F y c 1 θ₀ =
      Matrix.of ![![(2 / 5 : ℝ), (1 / 2 : ℝ)], ![0, 0]] := by
    rw [hint_clm_fin θ₀]; ext i j; fin_cases i <;> fin_cases j <;> simp [θ₀]; norm_num
  have hdWhat_eval : dWhat u₀ = Matrix.of ![![(-3 / 25 : ℝ), (0 : ℝ)], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dWhat, dWhatCLM, u₀]
  have hbatch0_ne : fderiv ℝ (fun W' ↦ batchLSObj (y_b 0) (c_b 0) F L 1 1 W' θ₀)
      (optimalLinearWeights μ F y c 1 θ₀) (dWhat u₀) ≠ 0 := by
    rw [(hasFDerivAt_batchLSObj_weights (y_b 0) (c_b 0) F L 1 1
      (optimalLinearWeights μ F y c 1 θ₀) θ₀).fderiv, batchLSGradWeightsCLM_apply,
      hW_eval, hdWhat_eval]
    simp only [PiLp.inner_apply, Matrix.frobenius_real_inner_eq_sum_mul, F, y_b, c_b, c, θ₀,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fintype.card_unit,
      Nat.cast_one, inv_one, one_mul, Finset.univ_unique, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    norm_num
  have hexp_imp : (∫ ω, ((fderiv ℝ (fun W' ↦ batchLSObj (y_b ω) (c_b ω) F L 1 1 W' θ₀)
      (optimalLinearWeights μ F y c 1 θ₀)).comp dWhat) u₀ ∂μ) = 0 :=
    integral_fderiv_batchLSObj_weights_optimalLinearWeights_eq_zero y c y_b c_b F L 1 1 θ₀ dWhat
      hident Measurable.of_discrete MemLp.of_discrete MemLp.of_discrete
      (isUnit_featureRegularizedGram MemLp.of_discrete one_pos) u₀
  have hdir := (integral_inner_varProBatchDirection_eq_of_identDistrib y c y_b c_b F L 1 1
    hident Filter.univ_mem Measurable.of_discrete Measurable.of_discrete
    (Eventually.of_forall fun _ ↦ Measurable.of_discrete.aestronglyMeasurable)
    MemLp.of_discrete MemLp.of_discrete Measurable.of_discrete.aestronglyMeasurable
    hF_diff hdF_bound MemLp.of_discrete hWhat
    (isUnit_featureRegularizedGram MemLp.of_discrete one_pos)).2.1
  exact ⟨dWhat, hμ, hWhat, hbatch0_ne, hexp_imp, hdir⟩

end PopulationDifferentiability

end Papers.arxiv_2109_14002
