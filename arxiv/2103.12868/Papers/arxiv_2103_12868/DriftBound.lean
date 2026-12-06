module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer McDonald, Yingnan Cui, Joseph E.
   Gaudio, Anuradha M. Annaswamy, "A High-order Tuner for Accelerated Learning and Control",
   arXiv:2103.12868 (v1), https://arxiv.org/abs/2103.12868. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12868.StepAlgebra

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Stochastic Lyapunov Drift Inequalities for the High-Order Tuner

This module derives the conditional and unconditional stochastic Lyapunov drift inequalities
for the regularized high-order tuner (HOT) algorithm, formalizing `Eq. (18)` (`main.tex:217–223`)
and its bounded-noise and noise-free corollaries from McDonald, Cui, Gaudio, and Annaswamy
(`arXiv:2103.12868v1`).

## Main declarations

* `Papers.arxiv_2103_12868.HotStochasticModel.condExp_lyapProcess_sub_le`: conditional
  expectation drift inequality (`Eq. (18)`, `main.tex:217–223`).
* `Papers.arxiv_2103_12868.HotStochasticModel.integral_lyapProcess_succ_le`: unconditional
  expected Lyapunov drift inequality via Cauchy–Schwarz on `Real.sqrt`.
* `Papers.arxiv_2103_12868.HotStochasticModel.ae_lyapProcess_sub_le_of_bdd_noise`,
  `HotStochasticModel.condExp_lyapProcess_sub_le_of_noisefree`: almost-sure bounded-noise and
  noise-free specialization corollaries.

## Source correspondence

* `arXiv:2103.12868v1` (`main.tex`), `Eq. (18)` (`main.tex:217–223`).
-/

public section

namespace Papers.arxiv_2103_12868

noncomputable section

open MeasureTheory
open scoped InnerProductSpace MeasureTheory ENNReal

/-! ## 2. Conditional and Unconditional Stochastic Lyapunov Drift Inequalities -/

namespace HotStochasticModel

variable {N : ℕ} {Ω : Type*}

private lemma stronglyMeasurable_noiseLinFactor (M : HotStochasticModel N Ω) (k : ℕ) :
    StronglyMeasurable[M.ℱ k]
      (fun ω ↦ noiseLinFactor M.params (M.φ k ω) M.θStar M.θ₀ (M.θ k ω) (M.ϑ k ω)) := by
  have hφ := M.φ_adapted k; have hθ := M.θ_adapted k; have hϑ := M.ϑ_adapted k
  have hnf : StronglyMeasurable[M.ℱ k] (fun ω ↦ normFactor (M.φ k ω)) := by
    simp only [normFactor_def]; exact stronglyMeasurable_const.add (hφ.norm.pow 2)
  have hs : StronglyMeasurable[M.ℱ k] (fun ω ↦ ‖M.φ k ω‖ ^ 2) := hφ.norm.pow 2
  have he0 : StronglyMeasurable[M.ℱ k] (fun ω ↦ ⟪M.θ k ω - M.θStar, M.φ k ω⟫_ℝ) :=
    (hθ.sub stronglyMeasurable_const).inner (𝕜 := ℝ) hφ
  have hθ_θ0 : StronglyMeasurable[M.ℱ k] (fun ω ↦ M.θ k ω - M.θ₀) :=
    hθ.sub stronglyMeasurable_const
  have ha0 : StronglyMeasurable[M.ℱ k]
      (fun ω ↦ (M.θ k ω - M.ϑ k ω) -
        ((M.params.γ * M.params.β / normFactor (M.φ k ω)) *
          ⟪M.θ k ω - M.θStar, M.φ k ω⟫_ℝ) • M.φ k ω -
        (M.params.γ * M.params.β * M.params.μ) • (M.θ k ω - M.θ₀)) := by
    refine ((hθ.sub hϑ).sub ?_).sub (hθ_θ0.const_smul (M.params.γ * M.params.β * M.params.μ))
    exact ((stronglyMeasurable_const.div hnf).mul he0).smul hφ
  have ha0φ := ha0.inner (𝕜 := ℝ) hφ
  have hbφ : StronglyMeasurable[M.ℱ k] (fun ω ↦ ⟪M.ϑ k ω - M.θStar, M.φ k ω⟫_ℝ) :=
    (hϑ.sub (stronglyMeasurable_const (b := M.θStar))).inner (𝕜 := ℝ) hφ
  have hdφ : StronglyMeasurable[M.ℱ k] (fun ω ↦ ⟪M.θStar - M.θ₀, M.φ k ω⟫_ℝ) :=
    stronglyMeasurable_const.inner (𝕜 := ℝ) hφ
  have hcA : StronglyMeasurable[M.ℱ k]
      (fun ω ↦ (2 * (1 - M.params.β) * (1 - M.params.γ * ‖M.φ k ω‖ ^ 2 / normFactor (M.φ k ω)) -
        2 * M.params.γ * (1 - M.params.β) * ‖M.φ k ω‖ ^ 2 / normFactor (M.φ k ω) -
        4 * (1 - (3 / 2 : ℝ) * M.params.β) +
        2 * M.params.γ * M.params.β ^ 2 * ‖M.φ k ω‖ ^ 2 / normFactor (M.φ k ω) -
        4 * M.params.μ * M.params.γ * (1 - M.params.β)) / normFactor (M.φ k ω)) := by
    refine (((((stronglyMeasurable_const.mul
      (stronglyMeasurable_const.sub ((hs.const_mul _).div hnf))).sub
      ((hs.const_mul _).div hnf)).sub stronglyMeasurable_const).add
      ((hs.const_mul _).div hnf)).sub stronglyMeasurable_const).div hnf
  have hcB : StronglyMeasurable[M.ℱ k]
      (fun ω ↦ (2 * (1 - M.params.γ * ‖M.φ k ω‖ ^ 2 / normFactor (M.φ k ω)) -
        2 * M.params.γ * ‖M.φ k ω‖ ^ 2 / normFactor (M.φ k ω) -
        4 * M.params.μ * M.params.γ) / normFactor (M.φ k ω)) := by
    refine (((stronglyMeasurable_const.mul
      (stronglyMeasurable_const.sub ((hs.const_mul _).div hnf))).sub
      ((hs.const_mul _).div hnf)).sub stronglyMeasurable_const).div hnf
  have hcC : StronglyMeasurable[M.ℱ k]
      (fun ω ↦ 2 * M.params.γ * M.params.β ^ 2 * ‖M.φ k ω‖ ^ 2 / normFactor (M.φ k ω) ^ 2) :=
    (hs.const_mul _).div (hnf.pow 2)
  have hcD : StronglyMeasurable[M.ℱ k]
      (fun ω ↦ 4 * M.params.μ * M.params.γ / normFactor (M.φ k ω)) :=
    stronglyMeasurable_const.div hnf
  simp only [noiseLinFactor_def]
  exact (((hcA.mul ha0φ).add (hcB.mul hbφ)).add (hcC.mul he0)).sub (hcD.mul hdφ)

private lemma memLp_noiseLinFactor (M : HotStochasticModel N Ω) (k : ℕ) :
    MemLp (fun ω ↦ noiseLinFactor M.params (M.φ k ω) M.θStar M.θ₀ (M.θ k ω) (M.ϑ k ω))
      2 M.P := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.prob
  have hsm : StronglyMeasurable
      (fun ω ↦ noiseLinFactor M.params (M.φ k ω) M.θStar M.θ₀ (M.θ k ω) (M.ϑ k ω)) :=
    (M.stronglyMeasurable_noiseLinFactor k).mono (M.ℱ.le k)
  set c0 : ℝ :=
    (67 / 256 : ℝ) * ‖M.θ₀‖ + (1 / 8 : ℝ) * ‖M.θStar - M.θ₀‖ +
      (15001 / 1536 : ℝ) * ‖M.θStar‖ + (26041 / 3072 : ℝ) * ‖M.θStar‖
  let g : Ω → ℝ := fun ω ↦
    (13177 / 3072 : ℝ) * ‖M.θ k ω‖ + (39218 / 3072 : ℝ) * ‖M.ϑ k ω‖ + c0
  have hg : MemLp g 2 M.P :=
    (((M.memLp_θ k).norm.const_mul _).add ((M.memLp_ϑ k).norm.const_mul _)).add
      (memLp_const c0)
  refine hg.mono' hsm.aestronglyMeasurable (ae_of_all M.P fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have habs := abs_noiseLinFactor_le M.params_admissible (M.φ k ω) M.θStar M.θ₀ (M.θ k ω) (M.ϑ k ω)
  rw [noiseLinearCoeff_def] at habs
  have h1 : ‖M.θ k ω - M.ϑ k ω‖ ≤ ‖M.θ k ω‖ + ‖M.ϑ k ω‖ := norm_sub_le _ _
  have h2 : ‖M.ϑ k ω - M.θStar‖ ≤ ‖M.ϑ k ω‖ + ‖M.θStar‖ := norm_sub_le _ _
  dsimp only [g, c0]; linarith only [habs, h1, h2]

/-- Conditional Lyapunov drift inequality (`Eq. (18)`, `main.tex:217–223`):
`E[V_{k+1} | ℱ_k] - V_k ≤ -c₁ V_k + c₂ √V_k + ĉ` almost surely. -/
theorem condExp_lyapProcess_sub_le (M : HotStochasticModel N Ω) (k : ℕ) :
    M.P[fun ω ↦ M.lyapProcess (k + 1) ω | M.ℱ k] - (fun ω ↦ M.lyapProcess k ω) ≤ᵐ[M.P]
      fun ω ↦ -driftC1 M.params * M.lyapProcess k ω +
        driftC2 M.dMax * Real.sqrt (M.lyapProcess k ω) +
        driftCHat M.params M.dMax M.σMaxSq M.θStar M.θ₀ := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.prob
  set Z : Ω → ℝ := fun ω ↦ noiseLinFactor M.params (M.φ k ω) M.θStar M.θ₀ (M.θ k ω) (M.ϑ k ω)
  set A : Ω → ℝ := fun ω ↦ -driftC1 M.params * M.lyapProcess k ω + driftC3 M.params M.θStar M.θ₀
  set q : ℝ := noiseQuadCoeff M.params
  have hZ_sm := M.stronglyMeasurable_noiseLinFactor k
  have hZ_L2 := M.memLp_noiseLinFactor k
  have hA_sm : StronglyMeasurable[M.ℱ k] A :=
    ((M.stronglyAdapted_lyapProcess k).const_mul _).add stronglyMeasurable_const
  have hV_int := M.integrable_lyapProcess k
  have hVA_int : Integrable (fun ω ↦ M.lyapProcess k ω + A ω) M.P :=
    hV_int.add ((hV_int.const_mul _).add (integrable_const _))
  have hZη_int : Integrable (fun ω ↦ Z ω * M.η (k + 1) ω) M.P :=
    hZ_L2.integrable_mul (M.η_memLp (k + 1))
  have hqηsq_int : Integrable (fun ω ↦ q * (M.η (k + 1) ω) ^ 2) M.P :=
    (M.η_memLp (k + 1)).integrable_sq.const_mul q
  have hpt :
      (fun ω ↦ M.lyapProcess (k + 1) ω) ≤ᵐ[M.P]
        fun ω ↦ (M.lyapProcess k ω + A ω) + Z ω * M.η (k + 1) ω + q * (M.η (k + 1) ω) ^ 2 := by
    refine ae_of_all M.P fun ω ↦ ?_
    have hVsucc :
        M.lyapProcess (k + 1) ω =
          lyapV M.params M.θStar
            (thetaNext M.params (M.φ k ω) M.θStar M.θ₀ (M.θ k ω) (M.ϑ k ω) (M.η (k + 1) ω))
            (varthetaNext M.params (M.φ k ω) M.θStar M.θ₀ (M.θ k ω) (M.ϑ k ω) (M.η (k + 1) ω)) := by
      rw [M.lyapProcess_def, M.θ_succ k ω, M.ϑ_succ k ω]
    have hstep := lyapV_step_le M.params_admissible (M.φ k ω) M.θStar M.θ₀
      (M.θ k ω) (M.ϑ k ω) (M.η (k + 1) ω)
    rw [← hVsucc, ← M.lyapProcess_def] at hstep
    dsimp only [A, Z, q]; linarith only [hstep]
  have hmono := condExp_mono (m := M.ℱ k) (M.integrable_lyapProcess (k + 1))
    ((hVA_int.add hZη_int).add hqηsq_int) hpt
  have hadd1 := condExp_add (hVA_int.add hZη_int) hqηsq_int (M.ℱ k)
  have hadd2 := condExp_add hVA_int hZη_int (M.ℱ k)
  have hVA_ce :
      M.P[fun ω ↦ M.lyapProcess k ω + A ω | M.ℱ k] =ᵐ[M.P]
        fun ω ↦ M.lyapProcess k ω + A ω :=
    ae_of_all M.P (congrFun (condExp_of_stronglyMeasurable (M.ℱ.le k)
      ((M.stronglyAdapted_lyapProcess k).add hA_sm) hVA_int))
  have hZη_ce := condExp_mul_of_stronglyMeasurable_left hZ_sm hZη_int
    ((M.η_memLp (k + 1)).integrable one_le_two)
  have hq_ce := condExp_smul (m₀ := M.mΩ) (μ := M.P) q (fun ω ↦ (M.η (k + 1) ω) ^ 2) (M.ℱ k)
  have hq_nn := noiseQuadCoeff_nonneg M.params_admissible
  have hd_nn := M.dMax_nonneg
  filter_upwards [hmono, hadd1, hadd2, hVA_ce, hZη_ce, hq_ce,
    M.condExp_η k, M.condExp_η_sq k, M.abs_d_le (k + 1), M.σSq_le (k + 1)] with
    ω h1 h2 h3 h4 h5 h6 hη1 hη2 hd_le hσ_le
  simp only [Pi.add_apply] at h2 h3
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h5 h6
  simp only [Pi.sub_apply] at ⊢
  have hce_eq :
      M.P[((fun ω' ↦ M.lyapProcess k ω' + A ω') + fun ω' ↦ Z ω' * M.η (k + 1) ω') +
          fun ω' ↦ q * (M.η (k + 1) ω') ^ 2 | M.ℱ k] ω =
        M.lyapProcess k ω + A ω + Z ω * M.d (k + 1) ω + q * M.σSq (k + 1) ω := by
    have h5' : M.P[fun ω' ↦ Z ω' * M.η (k + 1) ω' | M.ℱ k] ω = Z ω * M.d (k + 1) ω := by
      rw [← hη1]; exact h5
    have h6' : M.P[fun ω' ↦ q * (M.η (k + 1) ω') ^ 2 | M.ℱ k] ω = q * M.σSq (k + 1) ω := by
      rw [← hη2]; exact h6
    rw [h2, h3, h4, h5', h6']
  have hZd :
      Z ω * M.d (k + 1) ω ≤
        driftC2 M.dMax * Real.sqrt (M.lyapProcess k ω) + driftC4 M.dMax M.θStar M.θ₀ := by
    have h1' : Z ω * M.d (k + 1) ω ≤ |Z ω * M.d (k + 1) ω| := le_abs_self _
    rw [abs_mul] at h1'
    have h2' : |Z ω| * |M.d (k + 1) ω| ≤
        noiseLinearCoeff M.params M.θStar M.θ₀ (M.θ k ω) (M.ϑ k ω) * M.dMax :=
      mul_le_mul (abs_noiseLinFactor_le M.params_admissible _ _ _ _ _) hd_le
        (abs_nonneg _) (noiseLinearCoeff_nonneg _ _ _ _ _)
    have h3' := noiseLinearCoeff_mul_le M.params_admissible hd_nn M.θStar M.θ₀
      (M.θ k ω) (M.ϑ k ω)
    rw [← M.lyapProcess_def] at h3'
    linarith only [h1', h2', h3']
  have hqσ : q * M.σSq (k + 1) ω ≤ driftC5 M.params M.σMaxSq := by
    rw [driftC5_def]
    have hmul : q * M.σSq (k + 1) ω ≤ q * M.σMaxSq := mul_le_mul_of_nonneg_left hσ_le hq_nn
    dsimp only [q] at hmul ⊢
    rw [noiseQuadCoeff_def] at hmul ⊢
    linarith only [hmul]
  rw [driftCHat_def]; dsimp only [A] at hce_eq; linarith only [h1, hce_eq, hZd, hqσ]

private lemma integrable_sqrt_lyapProcess (M : HotStochasticModel N Ω) (k : ℕ) :
    Integrable (fun ω ↦ Real.sqrt (M.lyapProcess k ω)) M.P := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.prob
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.sqrt (M.lyapProcess k ω)) M.P :=
    (Real.continuous_sqrt.comp_stronglyMeasurable
      ((M.stronglyAdapted_lyapProcess k).mono (M.ℱ.le k))).aestronglyMeasurable
  refine ((integrable_const (1 : ℝ)).add (M.integrable_lyapProcess k)).mono' hmeas
    (ae_of_all M.P fun ω ↦ ?_)
  have hV := M.lyapProcess_nonneg k ω
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (M.lyapProcess k ω)
      ≤ Real.sqrt ((1 + M.lyapProcess k ω) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith only [hV, sq_nonneg (M.lyapProcess k ω)])
      _ = 1 + M.lyapProcess k ω := Real.sqrt_sq (by linarith only [hV])

private lemma integral_sqrt_lyapProcess_le (M : HotStochasticModel N Ω) (k : ℕ) :
    ∫ ω, Real.sqrt (M.lyapProcess k ω) ∂M.P ≤ Real.sqrt (∫ ω, M.lyapProcess k ω ∂M.P) := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.prob
  set g : Ω → ℝ := fun ω ↦ Real.sqrt (M.lyapProcess k ω)
  set c : ℝ := ∫ ω, g ω ∂M.P
  have hg_int := M.integrable_sqrt_lyapProcess k
  have hgsq_eq : (fun ω ↦ g ω ^ 2) = M.lyapProcess k := by
    ext ω; exact Real.sq_sqrt (M.lyapProcess_nonneg k ω)
  have hgsq_int : Integrable (fun ω ↦ g ω ^ 2) M.P := by
    rw [hgsq_eq]; exact M.integrable_lyapProcess k
  have hdiff_sq_eq :
      (fun ω ↦ (g ω - c) ^ 2) = fun ω ↦ g ω ^ 2 + (-2 * c) * g ω + c ^ 2 := by
    ext ω; ring
  have hnonneg : 0 ≤ ∫ ω, (g ω - c) ^ 2 ∂M.P := integral_nonneg fun ω ↦ sq_nonneg (g ω - c)
  have hexp :
      ∫ ω, (g ω - c) ^ 2 ∂M.P = (∫ ω, M.lyapProcess k ω ∂M.P) - c ^ 2 := by
    rw [hdiff_sq_eq]
    have h1 := integral_add (hgsq_int.add (hg_int.const_mul (-2 * c))) (integrable_const (c ^ 2))
    have h2 := integral_add hgsq_int (hg_int.const_mul (-2 * c))
    simp only [Pi.add_apply] at h1 h2
    rw [h1, h2, integral_const_mul, integral_const, hgsq_eq]; simp [c]; ring
  exact Real.le_sqrt_of_sq_le (by linarith only [hnonneg, hexp])

/-- Unconditional expected one-step Lyapunov drift inequality:
`E[V_{k+1}] ≤ (1 - c₁) E[V_k] + c₂ √(E[V_k]) + ĉ`. -/
theorem integral_lyapProcess_succ_le (M : HotStochasticModel N Ω) (k : ℕ) :
    ∫ ω, M.lyapProcess (k + 1) ω ∂M.P ≤
      (1 - driftC1 M.params) * ∫ ω, M.lyapProcess k ω ∂M.P +
        driftC2 M.dMax * Real.sqrt (∫ ω, M.lyapProcess k ω ∂M.P) +
        driftCHat M.params M.dMax M.σMaxSq M.θStar M.θ₀ := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.prob
  have hce := M.condExp_lyapProcess_sub_le k
  have hce_int : Integrable (M.P[fun ω ↦ M.lyapProcess (k + 1) ω | M.ℱ k]) M.P :=
    integrable_condExp
  have hV_int := M.integrable_lyapProcess k
  have hsqrt_int := M.integrable_sqrt_lyapProcess k
  have hrhs_int :
      Integrable (fun ω ↦ -driftC1 M.params * M.lyapProcess k ω +
        driftC2 M.dMax * Real.sqrt (M.lyapProcess k ω) +
        driftCHat M.params M.dMax M.σMaxSq M.θStar M.θ₀) M.P :=
    ((hV_int.const_mul _).add (hsqrt_int.const_mul _)).add (integrable_const _)
  have hint_mono := integral_mono_ae (hce_int.sub hV_int) hrhs_int hce
  simp only [Pi.sub_apply] at hint_mono
  rw [integral_sub hce_int hV_int, integral_condExp (M.ℱ.le k)] at hint_mono
  have hrhs :
      ∫ ω, (-driftC1 M.params * M.lyapProcess k ω +
        driftC2 M.dMax * Real.sqrt (M.lyapProcess k ω) +
        driftCHat M.params M.dMax M.σMaxSq M.θStar M.θ₀) ∂M.P =
      -driftC1 M.params * ∫ ω, M.lyapProcess k ω ∂M.P +
        driftC2 M.dMax * ∫ ω, Real.sqrt (M.lyapProcess k ω) ∂M.P +
        driftCHat M.params M.dMax M.σMaxSq M.θStar M.θ₀ := by
    have h1 := integral_add
      ((hV_int.const_mul (-driftC1 M.params)).add (hsqrt_int.const_mul (driftC2 M.dMax)))
      (integrable_const (driftCHat M.params M.dMax M.σMaxSq M.θStar M.θ₀))
    have h2 := integral_add
      (hV_int.const_mul (-driftC1 M.params)) (hsqrt_int.const_mul (driftC2 M.dMax))
    simp only [Pi.add_apply] at h1 h2
    rw [h1, h2, integral_const_mul, integral_const_mul, integral_const]; simp
  have hcs := mul_le_mul_of_nonneg_left (M.integral_sqrt_lyapProcess_le k)
    (driftC2_nonneg M.dMax_nonneg)
  linarith only [hint_mono, hrhs, hcs]

/-- Almost-sure pathwise Lyapunov drift inequality under uniformly bounded noise
`|η_{k+1}| ≤ ηMax`. -/
theorem ae_lyapProcess_sub_le_of_bdd_noise (M : HotStochasticModel N Ω) {ηMax : ℝ}
    (hη_nonneg : 0 ≤ ηMax) (hη : ∀ k, ∀ᵐ ω ∂M.P, |M.η (k + 1) ω| ≤ ηMax) (k : ℕ) :
    ∀ᵐ ω ∂M.P,
      M.lyapProcess (k + 1) ω - M.lyapProcess k ω ≤
        -driftC1 M.params * M.lyapProcess k ω + driftC2 ηMax * Real.sqrt (M.lyapProcess k ω) +
          (driftC3 M.params M.θStar M.θ₀ + driftC4 ηMax M.θStar M.θ₀ +
            noiseQuadCoeff M.params * ηMax ^ 2) := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.prob
  filter_upwards [hη k] with ω hω
  have hVsucc :
      M.lyapProcess (k + 1) ω =
        lyapV M.params M.θStar
          (thetaNext M.params (M.φ k ω) M.θStar M.θ₀ (M.θ k ω) (M.ϑ k ω) (M.η (k + 1) ω))
          (varthetaNext M.params (M.φ k ω) M.θStar M.θ₀ (M.θ k ω) (M.ϑ k ω) (M.η (k + 1) ω)) := by
    rw [M.lyapProcess_def, M.θ_succ k ω, M.ϑ_succ k ω]
  have hstep := lyapV_step_abs_le M.params_admissible (M.φ k ω) M.θStar M.θ₀
    (M.θ k ω) (M.ϑ k ω) (M.η (k + 1) ω)
  rw [← hVsucc, ← M.lyapProcess_def] at hstep
  have hlin_bdd := mul_le_mul_of_nonneg_left hω
    (noiseLinearCoeff_nonneg M.params M.θStar M.θ₀ (M.θ k ω) (M.ϑ k ω))
  have hlin_c24 := noiseLinearCoeff_mul_le M.params_admissible hη_nonneg M.θStar M.θ₀
    (M.θ k ω) (M.ϑ k ω)
  rw [← M.lyapProcess_def] at hlin_c24
  have hsq_bdd :
      noiseQuadCoeff M.params * |M.η (k + 1) ω| ^ 2 ≤ noiseQuadCoeff M.params * ηMax ^ 2 :=
    mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by simpa [abs_of_nonneg hη_nonneg] using hω))
      (noiseQuadCoeff_nonneg M.params_admissible)
  linarith only [hstep, hlin_bdd, hlin_c24, hsq_bdd]

/-- Noise-free and exact-initialization specialization (`dMax = 0`, `σMaxSq = 0`, `θStar = θ₀`):
`E[V_{k+1} | ℱ_k] - V_k ≤ -c₁ V_k` almost surely. -/
theorem condExp_lyapProcess_sub_le_of_noisefree (M : HotStochasticModel N Ω)
    (hd : M.dMax = 0) (hσ : M.σMaxSq = 0) (hθ : M.θStar = M.θ₀) (k : ℕ) :
    M.P[fun ω ↦ M.lyapProcess (k + 1) ω | M.ℱ k] - (fun ω ↦ M.lyapProcess k ω) ≤ᵐ[M.P]
      fun ω ↦ -driftC1 M.params * M.lyapProcess k ω := by
  let _ : MeasurableSpace Ω := M.mΩ
  have : IsProbabilityMeasure M.P := M.prob
  have hc2 : driftC2 M.dMax = 0 := by rw [driftC2_def, hd]; ring
  have hcHat : driftCHat M.params M.dMax M.σMaxSq M.θStar M.θ₀ = 0 := by
    rw [driftCHat_def, driftC3_def, driftC4_def, driftC5_def, hd, hσ, hθ]; simp
  filter_upwards [M.condExp_lyapProcess_sub_le k] with ω hω
  simp only [Pi.sub_apply] at hω ⊢
  rw [hc2, hcHat] at hω; linarith only [hω]

end HotStochasticModel

end

end Papers.arxiv_2103_12868
