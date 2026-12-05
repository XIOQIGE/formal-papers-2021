module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Li, Hoi-To Wai, "State Dependent
   Performative Prediction with Stochastic Approximation", arXiv:2110.00800,
   https://arxiv.org/abs/2110.00800. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00800.Defs
public import Papers.arxiv_2110_00800.NonConvexScore

import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Biased Markovian Non-Convex Stochastic Approximation Telescoping Rate

Core integrability, Poisson/Benveniste martingale orthogonality, and finite-horizon weighted
telescoping inequality (`\label{app:noncvx}`, `main.tex:755-757`) for Qiang Li and Hoi-To Wai,
*"State Dependent Performative Prediction with Stochastic Approximation"* (`arXiv:2110.00800v1`):

1. **Step-size cap and antitone schedule helper**:
   - `nonconvexStepCap`: small-step threshold `(8 * (L_V + L_V * L_hat / 2 + 2 * L_PH) + 1)⁻¹`.
   - `antitone_ge_one`: comparison lemma for schedules antitone on `k ≥ 1`.
2. **Integrability, martingale orthogonality, and Poisson telescoping**:
   - `sa_integrable_and_martingale`: square-integrability of iterates and gradients, integrability
     of `V(θ_k)`, and zero expectation of the Poisson-difference martingale term.
   - `master_weighted_gradV_sum_le`: finite-horizon step-weighted telescoping bound via the
     Poisson/Benveniste residual decomposition.

All results rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2110_00800.nonconvexStepCap`,
  `Papers.arxiv_2110_00800.nonconvexStepCap_pos`.
- `Papers.arxiv_2110_00800.antitone_ge_one`.
- `Papers.arxiv_2110_00800.sa_integrable_and_martingale`.
- `Papers.arxiv_2110_00800.master_weighted_gradV_sum_le`.

## Source correspondence

- `main.tex`:
  - Lines 753–760: `nonconvexStepCap`, `sa_integrable_and_martingale`,
    `master_weighted_gradV_sum_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_00800

open Filter Finset MeasureTheory ProbabilityTheory Performative Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Step-size cap and integrability / martingale estimates -/

section NonConvexRateHelpers

/-- Small-step threshold `(8 * (L_V + L_V * L_hat / 2 + 2 * L_PH) + 1)⁻¹` for the explicit
finite-time biased Markovian SA bound (`\label{app:noncvx}`, `main.tex:755-757`). -/
def nonconvexStepCap (L_V L_hat L_PH : ℝ) : ℝ :=
  (8 * (L_V + L_V * L_hat / 2 + 2 * L_PH) + 1)⁻¹

theorem nonconvexStepCap_def (L_V L_hat L_PH : ℝ) :
    nonconvexStepCap L_V L_hat L_PH =
      (8 * (L_V + L_V * L_hat / 2 + 2 * L_PH) + 1)⁻¹ := by rfl

@[simp, grind =]
theorem nonconvexStepCap_apply (L_V L_hat L_PH : ℝ) :
    nonconvexStepCap L_V L_hat L_PH =
      (8 * (L_V + L_V * L_hat / 2 + 2 * L_PH) + 1)⁻¹ := by rfl

/-- Positivity of `nonconvexStepCap` when `L_V, L_hat, L_PH ≥ 0`. -/
theorem nonconvexStepCap_pos {L_V L_hat L_PH : ℝ} (hLV : 0 ≤ L_V) (hLhat : 0 ≤ L_hat)
    (hLPH : 0 ≤ L_PH) : 0 < nonconvexStepCap L_V L_hat L_PH := by
  rw [nonconvexStepCap_apply]
  positivity

/-- Monotonicity comparison `γ j ≤ γ i` for `1 ≤ i ≤ j` when `γ` is antitone on `k ≥ 1`. -/
theorem antitone_ge_one {γ : ℕ → ℝ} (hanti : ∀ k ≥ 1, γ (k + 1) ≤ γ k) :
    ∀ {i j : ℕ}, 1 ≤ i → i ≤ j → γ j ≤ γ i := by
  intro i j hi hij
  induction hij with
  | refl => exact le_rfl
  | @step m hm ih => exact (hanti m (hi.trans hm)).trans ih

/-- Integrability of `‖gradV (θ k ω)‖ ^ 2`, `V (θ k ω)`, and the Poisson residual inner product,
together with zero expectation of the Poisson-difference martingale term at each step `k`. -/
theorem sa_integrable_and_martingale {Ω E Z : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    {mZ : MeasurableSpace Z} {P_Ω : Measure Ω} [IsProbabilityMeasure P_Ω]
    {ℱ : Filtration ℕ mΩ} {D : E → Measure Z} {P : Kernel (E × Z) Z} [IsMarkovKernel P]
    {V : E → ℝ} {gradV : E → E} {gradL hatGradL : E → Z → E} {γ : ℕ → ℝ}
    {θ : ℕ → Ω → E} {z : ℕ → Ω → Z} {L_V σ L_hat c₀ : ℝ}
    (hSA : IsControlledMarkovSA P_Ω ℱ P gradL γ θ z)
    (hV : TauCeti.HasLipschitzGrad L_V V gradV)
    (hnoise : IsUniformlyBoundedGradNoise σ D gradL)
    (hpoiss : IsPoissonSolution D P gradL hatGradL)
    (hbddP : HasUniformlyBoundedPoisson L_hat P hatGradL)
    (hdrift : IsBiasedDrift gradV (meanFieldGrad D gradL) c₀)
    (hθ0 : Integrable (fun ω ↦ ‖θ 0 ω‖ ^ 2) P_Ω) (k : ℕ) :
    Integrable (fun ω ↦ ‖gradV (θ k ω)‖ ^ 2) P_Ω ∧
      Integrable (fun ω ↦ V (θ k ω)) P_Ω ∧
      Integrable (fun ω ↦ ⟪γ (k + 1) • gradV (θ k ω),
        hatGradL (θ k ω) (z (k + 1) ω) -
          kernelExpect (sliceKernel P (θ k ω)) (hatGradL (θ k ω)) (z k ω)⟫_ℝ) P_Ω ∧
      ∫ ω, ⟪γ (k + 1) • gradV (θ k ω),
        hatGradL (θ k ω) (z (k + 1) ω) -
          kernelExpect (sliceKernel P (θ k ω)) (hatGradL (θ k ω)) (z k ω)⟫_ℝ ∂P_Ω = 0 := by
  rw [isUniformlyBoundedGradNoise_iff] at hnoise
  rw [isPoissonSolution_iff] at hpoiss
  have hLhat : 0 ≤ L_hat := (hasUniformlyBoundedPoisson_iff.mp hbddP).1
  have hLV : 0 ≤ L_V := hV.nonneg
  have hgradV_quad : ∀ x : E,
      ‖gradV x‖ ^ 2 ≤ 2 * ‖gradV 0‖ ^ 2 + 2 * L_V ^ 2 * ‖x‖ ^ 2 := by
    intro x
    have hl : ‖gradV x - gradV 0‖ ≤ L_V * ‖x‖ := by simpa using hV.lipschitz x 0
    have hn : ‖gradV x‖ ≤ ‖gradV 0‖ + L_V * ‖x‖ := by
      calc ‖gradV x‖ = ‖(gradV x - gradV 0) + gradV 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖gradV x - gradV 0‖ + ‖gradV 0‖ := norm_add_le _ _
        _ ≤ ‖gradV 0‖ + L_V * ‖x‖ := by linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖gradV 0‖ - L_V * ‖x‖)]
  have hθ_sq : ∀ n : ℕ, Integrable (fun ω ↦ ‖θ n ω‖ ^ 2) P_Ω := by
    intro n
    induction n with
    | zero => exact hθ0
    | succ m ih =>
      let A : ℝ := 2 * γ (m + 1) ^ 2 * (16 * ‖gradV 0‖ ^ 2 + 8 * c₀ + 2 * σ ^ 2)
      let B : ℝ := 2 + 32 * γ (m + 1) ^ 2 * L_V ^ 2
      have hdom : Integrable (fun ω ↦ A + B * ‖θ m ω‖ ^ 2) P_Ω :=
        (integrable_const A).add (ih.const_mul B)
      have hsm : StronglyMeasurable (θ (m + 1)) :=
        (hSA.stronglyMeasurable_theta (m + 1)).mono (ℱ.le (m + 1))
      refine hdom.mono' (hsm.norm.pow 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), hSA.theta_succ m ω, saStep_apply]
      have hstep : ‖θ m ω - γ (m + 1) • gradL (θ m ω) (z (m + 1) ω)‖ ≤
          ‖θ m ω‖ + |γ (m + 1)| * ‖gradL (θ m ω) (z (m + 1) ω)‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs]
      have hstep2 := pow_le_pow_left₀ (norm_nonneg _) hstep 2
      have hg_le : ‖gradL (θ m ω) (z (m + 1) ω)‖ ≤
          ‖meanFieldGrad D gradL (θ m ω)‖ + σ := by
        have h1 := hnoise.2 (θ m ω) (z (m + 1) ω)
        calc ‖gradL (θ m ω) (z (m + 1) ω)‖ =
            ‖(gradL (θ m ω) (z (m + 1) ω) - decoupledGrad D gradL (θ m ω) (θ m ω)) +
              meanFieldGrad D gradL (θ m ω)‖ := by rw [meanFieldGrad_apply, sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
          _ ≤ ‖meanFieldGrad D gradL (θ m ω)‖ + σ := by linarith
      have hg_sq : ‖gradL (θ m ω) (z (m + 1) ω)‖ ^ 2 ≤
          2 * (4 * ‖gradV (θ m ω)‖ ^ 2 + 4 * c₀) + 2 * σ ^ 2 := by
        have hs := pow_le_pow_left₀ (norm_nonneg _) hg_le 2
        have hd := hdrift.norm_drift_sq_le (θ m ω)
        nlinarith [sq_nonneg (‖meanFieldGrad D gradL (θ m ω)‖ - σ)]
      have hgv := hgradV_quad (θ m ω)
      have habs : |γ (m + 1)| ^ 2 = γ (m + 1) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (‖θ m ω‖ - |γ (m + 1)| * ‖gradL (θ m ω) (z (m + 1) ω)‖), habs]
  have hθk_sm : StronglyMeasurable (θ k) := (hSA.stronglyMeasurable_theta k).mono (ℱ.le k)
  have hgv_int : Integrable (fun ω ↦ ‖gradV (θ k ω)‖ ^ 2) P_Ω := by
    refine ((integrable_const (2 * ‖gradV 0‖ ^ 2)).add
      ((hθ_sq k).const_mul (2 * L_V ^ 2))).mono'
      ((hV.continuous_grad.comp_stronglyMeasurable hθk_sm).norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hgradV_quad (θ k ω)
  have hV_int : Integrable (fun ω ↦ V (θ k ω)) P_Ω := by
    refine ((integrable_const (|V 0| + ‖gradV 0‖ ^ 2 / 2)).add
      ((hθ_sq k).const_mul (1 / 2 + L_V / 2))).mono'
      (hV.continuous.comp_stronglyMeasurable hθk_sm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have habs := hV.abs_sub_sub_inner_le 0 (θ k ω)
    simp only [sub_zero] at habs
    have hin : |⟪gradV 0, θ k ω⟫_ℝ| ≤ ‖gradV 0‖ ^ 2 / 2 + ‖θ k ω‖ ^ 2 / 2 := by
      have := abs_real_inner_le_norm (gradV 0) (θ k ω)
      nlinarith [sq_nonneg (‖gradV 0‖ - ‖θ k ω‖)]
    rw [Real.norm_eq_abs, Pi.add_apply, abs_le]
    constructor <;> linarith [(abs_le.mp habs).1, (abs_le.mp habs).2,
      (abs_le.mp hin).1, (abs_le.mp hin).2, le_abs_self (V 0), neg_le_abs (V 0)]
  let u : Ω → E := fun ω ↦ γ (k + 1) • gradV (θ k ω)
  have hu_fk : StronglyMeasurable[ℱ k] u :=
    (hV.continuous_grad.comp_stronglyMeasurable (hSA.stronglyMeasurable_theta k)).const_smul _
  have hu_int : Integrable (fun ω ↦ 2 * ‖u ω‖ * L_hat) P_Ω := by
    have h1 : Integrable (fun ω ↦ 1 + ‖gradV (θ k ω)‖ ^ 2) P_Ω :=
      (integrable_const 1).add hgv_int
    refine (h1.const_mul (2 * |γ (k + 1)| * L_hat)).mono'
      (((hu_fk.mono (ℱ.le k)).norm.const_mul 2).mul_const L_hat).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ 2 * ‖u ω‖ * L_hat := by positivity
    rw [Real.norm_of_nonneg hnn]
    have hu_n : ‖u ω‖ = |γ (k + 1)| * ‖gradV (θ k ω)‖ := by simp [u, norm_smul]
    rw [hu_n]
    have hle : ‖gradV (θ k ω)‖ ≤ 1 + ‖gradV (θ k ω)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖gradV (θ k ω)‖ - 1 / 2)]
    calc 2 * (|γ (k + 1)| * ‖gradV (θ k ω)‖) * L_hat
        = (2 * |γ (k + 1)| * L_hat) * ‖gradV (θ k ω)‖ := by ring
      _ ≤ (2 * |γ (k + 1)| * L_hat) * (1 + ‖gradV (θ k ω)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
  have hzero := hSA.integral_inner_poisson_diff_eq_zero k hu_fk hpoiss.1
    (fun _ ↦ hLhat) (fun ω z' ↦ hbddP.norm_hatGradL_le (θ k ω) z') hu_int
  have hψ_sm : StronglyMeasurable (fun ω ↦ ⟪u ω, hatGradL (θ k ω) (z (k + 1) ω) -
      kernelExpect (sliceKernel P (θ k ω)) (hatGradL (θ k ω)) (z k ω)⟫_ℝ) := by
    have hθ_m : Measurable (θ k) := (hSA.measurable_theta k).mono (ℱ.le k) le_rfl
    have hzk_m : Measurable (z k) := (hSA.measurable_z k).mono (ℱ.le k) le_rfl
    have hz1_m : Measurable (z (k + 1)) := (hSA.measurable_z (k + 1)).mono (ℱ.le (k + 1)) le_rfl
    have hH1 : StronglyMeasurable (fun ω ↦ hatGradL (θ k ω) (z (k + 1) ω)) :=
      hpoiss.1.comp_measurable (hθ_m.prodMk hz1_m)
    have hPH : StronglyMeasurable (fun ω ↦
        kernelExpect (sliceKernel P (θ k ω)) (hatGradL (θ k ω)) (z k ω)) := by
      have harg : StronglyMeasurable (fun r : (E × Z) × Z ↦ hatGradL r.1.1 r.2) :=
        hpoiss.1.comp_measurable (measurable_fst.fst.prodMk measurable_snd)
      simpa [kernelExpect_def, sliceKernel_apply, Function.comp_def] using
        harg.integral_kernel_prod_right'.comp_measurable (hθ_m.prodMk hzk_m)
    exact (hu_fk.mono (ℱ.le k)).inner (hH1.sub hPH)
  have hψ_int : Integrable (fun ω ↦ ⟪u ω, hatGradL (θ k ω) (z (k + 1) ω) -
      kernelExpect (sliceKernel P (θ k ω)) (hatGradL (θ k ω)) (z k ω)⟫_ℝ) P_Ω := by
    refine hu_int.mono' hψ_sm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |⟪u ω, hatGradL (θ k ω) (z (k + 1) ω) -
          kernelExpect (sliceKernel P (θ k ω)) (hatGradL (θ k ω)) (z k ω)⟫_ℝ|
        ≤ ‖u ω‖ * (‖hatGradL (θ k ω) (z (k + 1) ω)‖ +
            ‖kernelExpect (sliceKernel P (θ k ω)) (hatGradL (θ k ω)) (z k ω)‖) :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _))
      _ ≤ ‖u ω‖ * (L_hat + L_hat) := mul_le_mul_of_nonneg_left
          (add_le_add (hbddP.norm_hatGradL_le _ _) (hbddP.norm_kernelExpect_le _ _))
          (norm_nonneg _)
      _ = 2 * ‖u ω‖ * L_hat := by ring
  exact ⟨hgv_int, hV_int, hψ_int, hzero⟩

/-- Master finite-horizon step-weighted gradient telescoping inequality for controlled Markov SA
with biased drift and Poisson residual decomposition. -/
theorem master_weighted_gradV_sum_le {Ω E Z : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    {mZ : MeasurableSpace Z} {P_Ω : Measure Ω} [IsProbabilityMeasure P_Ω]
    {ℱ : Filtration ℕ mΩ} {D : E → Measure Z} {P : Kernel (E × Z) Z} [IsMarkovKernel P]
    {V : E → ℝ} {gradV : E → E} {gradL hatGradL : E → Z → E} {γ : ℕ → ℝ}
    {θ : ℕ → Ω → E} {z : ℕ → Ω → Z} {L_V V_min σ L_PH L_hat c₀ : ℝ}
    (hSA : IsControlledMarkovSA P_Ω ℱ P gradL γ θ z)
    (hV : TauCeti.HasLipschitzGrad L_V V gradV) (hV_min : ∀ x : E, V_min ≤ V x)
    (hnoise : IsUniformlyBoundedGradNoise σ D gradL)
    (hpoiss : IsPoissonSolution D P gradL hatGradL)
    (hsmoothP : IsSmoothPoissonKernel L_PH P hatGradL)
    (hbddP : HasUniformlyBoundedPoisson L_hat P hatGradL)
    (hdrift : IsBiasedDrift gradV (meanFieldGrad D gradL) c₀)
    (hgradB : HasGradBiasUpperBound gradV (meanFieldGrad D gradL) c₀)
    (hθ0 : Integrable (fun ω ↦ ‖θ 0 ω‖ ^ 2) P_Ω)
    (hγ_nn : ∀ k ≥ 1, 0 ≤ γ k) (hγ_anti : ∀ k ≥ 1, γ (k + 1) ≤ γ k) (K : ℕ) :
    let Q := L_V + L_V * L_hat / 2 + 2 * L_PH
    let excess := fun m : ℕ ↦ max 0 (Q * γ (m + 1) ^ 2 - (1 / 8) * γ (m + 1))
    let C_sq := L_V * σ ^ 2 + L_V * L_hat * (1 / 2 + σ) + L_PH * σ ^ 2
    ∑ m ∈ Finset.range (K + 1), γ (m + 1) * ∫ ω, ‖gradV (θ m ω)‖ ^ 2 ∂P_Ω ≤
      8 * ((∫ ω, V (θ 0 ω) ∂P_Ω) - V_min + 48 * L_hat ^ 2 * γ 1 +
          ∑ m ∈ Finset.range (K + 1), 4 * excess m * ∫ ω, ‖gradV (θ m ω)‖ ^ 2 ∂P_Ω) +
        8 * C_sq * (∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2) +
        8 * (7 / 4 + 5 * Q * γ 1) * c₀ * (∑ m ∈ Finset.range (K + 1), γ (m + 1)) := by
  intro Q excess C_sq
  have hint := fun m ↦ sa_integrable_and_martingale hSA hV hnoise hpoiss hbddP hdrift hθ0 m
  have hLhat : 0 ≤ L_hat := (hasUniformlyBoundedPoisson_iff.mp hbddP).1
  have hc₀ : 0 ≤ c₀ := (isBiasedDrift_iff.mp hdrift).1
  have hdrift_bd := (isBiasedDrift_iff.mp hdrift).2
  have hgradB_bd := hasGradBiasUpperBound_iff.mp hgradB
  rw [isUniformlyBoundedGradNoise_iff] at hnoise
  rw [isPoissonSolution_iff] at hpoiss
  rw [isSmoothPoissonKernel_iff] at hsmoothP
  have hLV : 0 ≤ L_V := hV.nonneg
  have hLPH : 0 ≤ L_PH := hsmoothP.1
  have hσ : 0 ≤ σ := hnoise.1
  have hQ_nn : 0 ≤ Q := by positivity
  let PH : E → Z → E := fun x z' ↦ kernelExpect (sliceKernel P x) (hatGradL x) z'
  let ψ : ℕ → Ω → ℝ := fun m ω ↦
    ⟪γ (m + 1) • gradV (θ m ω), hatGradL (θ m ω) (z (m + 1) ω) - PH (θ m ω) (z m ω)⟫_ℝ
  have hγ_le_one : ∀ m : ℕ, γ (m + 1) ≤ γ 1 := fun m ↦
    antitone_ge_one hγ_anti le_rfl (by omega)
  have hpw : ∀ ω : Ω,
      (1 / 8) * ∑ m ∈ Finset.range (K + 1), γ (m + 1) * ‖gradV (θ m ω)‖ ^ 2 ≤
        (V (θ 0 ω) - V_min) - (∑ m ∈ Finset.range (K + 1), ψ m ω) +
          (∑ m ∈ Finset.range (K + 1), 4 * excess m * ‖gradV (θ m ω)‖ ^ 2) +
          48 * L_hat ^ 2 * γ 1 +
          C_sq * (∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2) +
          (7 / 4 + 5 * Q * γ 1) * c₀ * (∑ m ∈ Finset.range (K + 1), γ (m + 1)) := by
    intro ω
    let h : ℕ → E := fun m ↦ meanFieldGrad D gradL (θ m ω)
    let N : ℕ → ℝ := fun m ↦
      -γ (m + 1) * ⟪gradV (θ m ω), hatGradL (θ m ω) (z (m + 1) ω) - PH (θ m ω) (z (m + 1) ω)⟫_ℝ
    let T : ℕ → ℝ := fun m ↦ γ (m + 1) * ⟪gradV (θ m ω), PH (θ m ω) (z (m + 1) ω)⟫_ℝ
    let S₀ : ℝ := γ 1 * ⟪gradV (θ 0 ω), PH (θ 0 ω) (z 0 ω)⟫_ℝ
    let R₁ : ℕ → ℝ := fun j ↦
      (γ (j + 1) - γ (j + 2)) * ⟪gradV (θ j ω), PH (θ j ω) (z (j + 1) ω)⟫_ℝ
    let R₂ : ℕ → ℝ := fun j ↦
      γ (j + 2) * ⟪gradV (θ j ω) - gradV (θ (j + 1) ω), PH (θ j ω) (z (j + 1) ω)⟫_ℝ
    let R₃ : ℕ → ℝ := fun j ↦
      γ (j + 2) * ⟪gradV (θ (j + 1) ω),
        PH (θ j ω) (z (j + 1) ω) - PH (θ (j + 1) ω) (z (j + 1) ω)⟫_ℝ
    have hg_le : ∀ m : ℕ, ‖gradL (θ m ω) (z (m + 1) ω)‖ ≤ ‖h m‖ + σ := fun m ↦ by
      have h1 := hnoise.2 (θ m ω) (z (m + 1) ω)
      calc ‖gradL (θ m ω) (z (m + 1) ω)‖ =
          ‖(gradL (θ m ω) (z (m + 1) ω) - decoupledGrad D gradL (θ m ω) (θ m ω)) + h m‖ := by
            dsimp [h]; rw [meanFieldGrad_apply, sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
        _ ≤ ‖h m‖ + σ := by linarith
    have hstep_V : ∀ m : ℕ, V (θ (m + 1) ω) - V (θ m ω) ≤
        -(γ (m + 1) / 2) * ‖h m‖ ^ 2 + γ (m + 1) * c₀ + N m +
          L_V * γ (m + 1) ^ 2 * ‖h m‖ ^ 2 + L_V * σ ^ 2 * γ (m + 1) ^ 2 := fun m ↦ by
      have hγm : 0 ≤ γ (m + 1) := hγ_nn (m + 1) (by omega)
      have hsm := hV.apply_le_add_inner_add_div_norm_sq (θ m ω) (θ (m + 1) ω)
      have hdiff : θ (m + 1) ω - θ m ω = -(γ (m + 1) • gradL (θ m ω) (z (m + 1) ω)) := by
        rw [hSA.theta_succ m ω, saStep_apply, sub_sub_cancel_left]
      have hp := hpoiss.2 (θ m ω) (z (m + 1) ω)
      have hg_eq : gradL (θ m ω) (z (m + 1) ω) =
          h m + (hatGradL (θ m ω) (z (m + 1) ω) - PH (θ m ω) (z (m + 1) ω)) := by
        dsimp [h, PH]; rw [meanFieldGrad_apply]; exact sub_eq_iff_eq_add'.mp hp
      have hin : ⟪gradV (θ m ω), θ (m + 1) ω - θ m ω⟫_ℝ =
          -γ (m + 1) * ⟪gradV (θ m ω), h m⟫_ℝ + N m := by
        rw [hdiff, inner_neg_right, inner_smul_right, hg_eq, inner_add_right]
        dsimp [N]; ring
      have hn2 : ‖θ (m + 1) ω - θ m ω‖ ^ 2 ≤
          γ (m + 1) ^ 2 * (2 * ‖h m‖ ^ 2 + 2 * σ ^ 2) := by
        rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hγm, mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hs := pow_le_pow_left₀ (norm_nonneg _) (hg_le m) 2
        nlinarith only [hs, sq_nonneg (‖h m‖ - σ)]
      have hdr := mul_le_mul_of_nonneg_left (hdrift_bd (θ m ω)) hγm
      have hq := mul_le_mul_of_nonneg_left hn2 (show 0 ≤ L_V / 2 by positivity)
      linarith only [hsm, hin, hdr, hq]
    have hN0 : N 0 = -ψ 0 ω + T 0 - S₀ := by
      dsimp [N, ψ, T, S₀]
      rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right, inner_sub_right]
      ring
    have hN_succ : ∀ j : ℕ,
        N (j + 1) = -ψ (j + 1) ω + (T (j + 1) - T j) + R₁ j + R₂ j + R₃ j := by
      intro j
      dsimp [N, ψ, T, R₁, R₂, R₃]
      rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right, inner_sub_right,
        inner_sub_left, inner_sub_right]
      ring
    have hN_sum : ∑ m ∈ Finset.range (K + 1), N m =
        -(∑ m ∈ Finset.range (K + 1), ψ m ω) + T K - S₀ +
          ∑ j ∈ Finset.range K, (R₁ j + R₂ j + R₃ j) := by
      rw [Finset.sum_range_succ' N K, Finset.sum_range_succ' (fun m ↦ ψ m ω) K, hN0]
      have htel : ∑ j ∈ Finset.range K, (T (j + 1) - T j) = T K - T 0 :=
        Finset.sum_range_sub T K
      have hexp : ∑ j ∈ Finset.range K, N (j + 1) =
          -(∑ j ∈ Finset.range K, ψ (j + 1) ω) + ∑ j ∈ Finset.range K, (T (j + 1) - T j) +
            ∑ j ∈ Finset.range K, (R₁ j + R₂ j + R₃ j) := by
        simp_rw [hN_succ, add_assoc]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      linarith only [htel, hexp]
    have hyoung : ∀ x : ℝ, L_hat * x ≤ (1 / 64) * x ^ 2 + 16 * L_hat ^ 2 := fun x ↦ by
      nlinarith [sq_nonneg ((1 / 8) * x - 4 * L_hat)]
    have hgv_nonneg : ∀ m ∈ Finset.range (K + 1), 0 ≤ γ (m + 1) * ‖gradV (θ m ω)‖ ^ 2 :=
      fun m _ ↦ mul_nonneg (hγ_nn (m + 1) (by omega)) (sq_nonneg _)
    have hTK : T K ≤
        (1 / 64) * (∑ m ∈ Finset.range (K + 1), γ (m + 1) * ‖gradV (θ m ω)‖ ^ 2) +
          16 * L_hat ^ 2 * γ 1 := by
      have hγK : 0 ≤ γ (K + 1) := hγ_nn (K + 1) (by omega)
      have h1 : T K ≤ γ (K + 1) * (L_hat * ‖gradV (θ K ω)‖) := by
        dsimp [T]
        have hi : ⟪gradV (θ K ω), PH (θ K ω) (z (K + 1) ω)⟫_ℝ ≤ ‖gradV (θ K ω)‖ * L_hat :=
          (real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hbddP.norm_kernelExpect_le _ _) (norm_nonneg _))
        nlinarith
      have h2 := mul_le_mul_of_nonneg_left (hyoung ‖gradV (θ K ω)‖) hγK
      have h3 : γ (K + 1) * ‖gradV (θ K ω)‖ ^ 2 ≤
          ∑ m ∈ Finset.range (K + 1), γ (m + 1) * ‖gradV (θ m ω)‖ ^ 2 :=
        Finset.single_le_sum hgv_nonneg (Finset.mem_range.mpr (Nat.lt_succ_self K))
      have h4 : 16 * L_hat ^ 2 * γ (K + 1) ≤ 16 * L_hat ^ 2 * γ 1 :=
        mul_le_mul_of_nonneg_left (hγ_le_one K) (by positivity)
      linarith
    have hS0 : -S₀ ≤
        (1 / 64) * (∑ m ∈ Finset.range (K + 1), γ (m + 1) * ‖gradV (θ m ω)‖ ^ 2) +
          16 * L_hat ^ 2 * γ 1 := by
      have hγ1 : 0 ≤ γ 1 := hγ_nn 1 le_rfl
      have h1 : -S₀ ≤ γ 1 * (L_hat * ‖gradV (θ 0 ω)‖) := by
        dsimp [S₀]
        have hi : -⟪gradV (θ 0 ω), PH (θ 0 ω) (z 0 ω)⟫_ℝ ≤ ‖gradV (θ 0 ω)‖ * L_hat := by
          have := neg_abs_le ⟪gradV (θ 0 ω), PH (θ 0 ω) (z 0 ω)⟫_ℝ
          have hb := (abs_real_inner_le_norm (gradV (θ 0 ω)) (PH (θ 0 ω) (z 0 ω))).trans
            (mul_le_mul_of_nonneg_left (hbddP.norm_kernelExpect_le _ _) (norm_nonneg _))
          linarith
        nlinarith
      have h2 := mul_le_mul_of_nonneg_left (hyoung ‖gradV (θ 0 ω)‖) hγ1
      have h3 : γ 1 * ‖gradV (θ 0 ω)‖ ^ 2 ≤
          ∑ m ∈ Finset.range (K + 1), γ (m + 1) * ‖gradV (θ m ω)‖ ^ 2 :=
        Finset.single_le_sum hgv_nonneg (Finset.mem_range.mpr (Nat.zero_lt_succ K))
      linarith
    have hR1 : ∑ j ∈ Finset.range K, R₁ j ≤
        (1 / 64) * (∑ m ∈ Finset.range (K + 1), γ (m + 1) * ‖gradV (θ m ω)‖ ^ 2) +
          16 * L_hat ^ 2 * γ 1 := by
      have hp_j : ∀ j : ℕ, R₁ j ≤ (1 / 64) * γ (j + 1) * ‖gradV (θ j ω)‖ ^ 2 +
          16 * L_hat ^ 2 * (γ (j + 1) - γ (j + 2)) := fun j ↦ by
        have hδ : 0 ≤ γ (j + 1) - γ (j + 2) := sub_nonneg.mpr (hγ_anti (j + 1) (by omega))
        have hγ2 : 0 ≤ γ (j + 2) := hγ_nn (j + 2) (by omega)
        have hi :
            ⟪gradV (θ j ω), PH (θ j ω) (z (j + 1) ω)⟫_ℝ ≤ L_hat * ‖gradV (θ j ω)‖ := by
          have := (real_inner_le_norm (gradV (θ j ω)) (PH (θ j ω) (z (j + 1) ω))).trans
            (mul_le_mul_of_nonneg_left (hbddP.norm_kernelExpect_le _ _) (norm_nonneg _))
          linarith
        have h1 : R₁ j ≤ (γ (j + 1) - γ (j + 2)) * ((1 / 64) * ‖gradV (θ j ω)‖ ^ 2 +
            16 * L_hat ^ 2) := (mul_le_mul_of_nonneg_left hi hδ).trans
          (mul_le_mul_of_nonneg_left (hyoung _) hδ)
        have h2 : (γ (j + 1) - γ (j + 2)) * ((1 / 64) * ‖gradV (θ j ω)‖ ^ 2) ≤
            γ (j + 1) * ((1 / 64) * ‖gradV (θ j ω)‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      have hs1 := (Finset.sum_le_sum (s := Finset.range K) fun j _ ↦ hp_j j).trans_eq
        (Finset.sum_add_distrib)
      have hsub1 : ∑ j ∈ Finset.range K, (1 / 64) * γ (j + 1) * ‖gradV (θ j ω)‖ ^ 2 ≤
          (1 / 64) * ∑ m ∈ Finset.range (K + 1), γ (m + 1) * ‖gradV (θ m ω)‖ ^ 2 := by
        rw [Finset.mul_sum]
        simp_rw [← mul_assoc]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ K))
          fun m hm _ ↦ by
            have := hgv_nonneg m hm
            linarith only [this]
      have hsub2 : ∑ j ∈ Finset.range K, 16 * L_hat ^ 2 * (γ (j + 1) - γ (j + 2)) ≤
          16 * L_hat ^ 2 * γ 1 := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun n ↦ γ (n + 1)) K]
        exact mul_le_mul_of_nonneg_left (by linarith [hγ_nn (K + 1) (by omega)]) (by positivity)
      linarith
    have hR2 : ∑ j ∈ Finset.range K, R₂ j ≤
        (L_V * L_hat / 2) * (∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2 * ‖h m‖ ^ 2) +
          L_V * L_hat * (1 / 2 + σ) * (∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2) := by
      have hp_j : ∀ j : ℕ, R₂ j ≤ (L_V * L_hat / 2) * γ (j + 1) ^ 2 * ‖h j‖ ^ 2 +
          L_V * L_hat * (1 / 2 + σ) * γ (j + 1) ^ 2 := fun j ↦ by
        have hγ2 : 0 ≤ γ (j + 2) := hγ_nn (j + 2) (by omega)
        have hγ1 : 0 ≤ γ (j + 1) := hγ_nn (j + 1) (by omega)
        have hleγ : γ (j + 2) ≤ γ (j + 1) := hγ_anti (j + 1) (by omega)
        have hstep : ‖θ j ω - θ (j + 1) ω‖ ≤ γ (j + 1) * (‖h j‖ + σ) := by
          have hs : θ j ω - θ (j + 1) ω = γ (j + 1) • gradL (θ j ω) (z (j + 1) ω) := by
            rw [hSA.theta_succ j ω, saStep_apply]; abel
          rw [hs, norm_smul, Real.norm_of_nonneg hγ1]
          exact mul_le_mul_of_nonneg_left (hg_le j) hγ1
        have hgv_lip : ‖gradV (θ j ω) - gradV (θ (j + 1) ω)‖ ≤
            L_V * (γ (j + 1) * (‖h j‖ + σ)) :=
          (hV.lipschitz _ _).trans (mul_le_mul_of_nonneg_left hstep hLV)
        have hi : R₂ j ≤ γ (j + 2) * (L_V * (γ (j + 1) * (‖h j‖ + σ)) * L_hat) := by
          dsimp [R₂]
          refine mul_le_mul_of_nonneg_left ?_ hγ2
          exact (real_inner_le_norm _ _).trans
            (mul_le_mul hgv_lip (hbddP.norm_kernelExpect_le _ _) (norm_nonneg _)
              (by positivity))
        have hm1 : γ (j + 2) * (L_V * (γ (j + 1) * (‖h j‖ + σ)) * L_hat) ≤
            γ (j + 1) * (L_V * (γ (j + 1) * (‖h j‖ + σ)) * L_hat) :=
          mul_le_mul_of_nonneg_right hleγ (by positivity)
        have hy : ‖h j‖ + σ ≤ (1 / 2) * ‖h j‖ ^ 2 + (1 / 2 + σ) := by
          nlinarith [sq_nonneg (‖h j‖ - 1)]
        have hm2 := mul_le_mul_of_nonneg_left hy
          (show 0 ≤ L_V * L_hat * γ (j + 1) ^ 2 by positivity)
        linarith
      have hs := (Finset.sum_le_sum (s := Finset.range K) fun j _ ↦ hp_j j).trans_eq
        Finset.sum_add_distrib
      have h1 : ∑ j ∈ Finset.range K, (L_V * L_hat / 2) * γ (j + 1) ^ 2 * ‖h j‖ ^ 2 ≤
          (L_V * L_hat / 2) * ∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2 * ‖h m‖ ^ 2 := by
        rw [Finset.mul_sum]
        simp_rw [← mul_assoc]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ K))
          fun m _ _ ↦ by positivity
      have h2 : ∑ j ∈ Finset.range K, L_V * L_hat * (1 / 2 + σ) * γ (j + 1) ^ 2 ≤
          L_V * L_hat * (1 / 2 + σ) * ∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ K))
          fun m _ _ ↦ by positivity
      linarith
    have hR3 : ∑ j ∈ Finset.range K, R₃ j ≤
        2 * L_PH * (∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2 * ‖h m‖ ^ 2) +
          L_PH * σ ^ 2 * (∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2) +
          2 * L_PH * γ 1 * c₀ * (∑ m ∈ Finset.range (K + 1), γ (m + 1)) := by
      have hp_j : ∀ j : ℕ, R₃ j ≤ L_PH * γ (j + 2) ^ 2 * ‖h (j + 1)‖ ^ 2 +
          L_PH * γ (j + 1) ^ 2 * ‖h j‖ ^ 2 + L_PH * σ ^ 2 * γ (j + 1) ^ 2 +
          2 * L_PH * γ 1 * c₀ * γ (j + 2) := fun j ↦ by
        have hγ2 : 0 ≤ γ (j + 2) := hγ_nn (j + 2) (by omega)
        have hγ1 : 0 ≤ γ (j + 1) := hγ_nn (j + 1) (by omega)
        have hstep : ‖θ j ω - θ (j + 1) ω‖ ≤ γ (j + 1) * (‖h j‖ + σ) := by
          have hs : θ j ω - θ (j + 1) ω = γ (j + 1) • gradL (θ j ω) (z (j + 1) ω) := by
            rw [hSA.theta_succ j ω, saStep_apply]; abel
          rw [hs, norm_smul, Real.norm_of_nonneg hγ1]
          exact mul_le_mul_of_nonneg_left (hg_le j) hγ1
        have hph_lip : ‖PH (θ j ω) (z (j + 1) ω) - PH (θ (j + 1) ω) (z (j + 1) ω)‖ ≤
            L_PH * (γ (j + 1) * (‖h j‖ + σ)) :=
          (hsmoothP.2 _ _ _).trans (mul_le_mul_of_nonneg_left hstep hLPH)
        have hgv_ub : ‖gradV (θ (j + 1) ω)‖ ≤ ‖h (j + 1)‖ + Real.sqrt (2 * c₀) :=
          hgradB_bd (θ (j + 1) ω)
        have hi : R₃ j ≤
            L_PH * ((γ (j + 2) * (‖h (j + 1)‖ + Real.sqrt (2 * c₀))) *
              (γ (j + 1) * (‖h j‖ + σ))) := by
          dsimp [R₃]
          have hcs := (real_inner_le_norm _ _).trans
            (mul_le_mul hgv_ub hph_lip (norm_nonneg _)
              (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)))
          have hm := mul_le_mul_of_nonneg_left hcs hγ2
          linarith only [hm]
        let a := γ (j + 2) * (‖h (j + 1)‖ + Real.sqrt (2 * c₀))
        let b := γ (j + 1) * (‖h j‖ + σ)
        have hab : a * b ≤ (1 / 2) * a ^ 2 + (1 / 2) * b ^ 2 := by
          nlinarith only [sq_nonneg (a - b)]
        have ha2 : a ^ 2 ≤ γ (j + 2) ^ 2 * (2 * ‖h (j + 1)‖ ^ 2 + 4 * c₀) := by
          dsimp [a]; rw [mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have hsq : Real.sqrt (2 * c₀) ^ 2 = 2 * c₀ := Real.sq_sqrt (by positivity)
          nlinarith only [sq_nonneg (‖h (j + 1)‖ - Real.sqrt (2 * c₀)), hsq]
        have hb2 : b ^ 2 ≤ γ (j + 1) ^ 2 * (2 * ‖h j‖ ^ 2 + 2 * σ ^ 2) := by
          dsimp [b]; rw [mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          nlinarith only [sq_nonneg (‖h j‖ - σ)]
        have hγ2_le : γ (j + 2) ^ 2 * c₀ ≤ γ 1 * c₀ * γ (j + 2) := by
          have hle : γ (j + 2) ≤ γ 1 := hγ_le_one (j + 1)
          calc γ (j + 2) ^ 2 * c₀ = (γ (j + 2) * c₀) * γ (j + 2) := by ring
            _ ≤ (γ (j + 2) * c₀) * γ 1 := mul_le_mul_of_nonneg_left hle (mul_nonneg hγ2 hc₀)
            _ = γ 1 * c₀ * γ (j + 2) := by ring
        have hcomb : a * b ≤ γ (j + 2) ^ 2 * ‖h (j + 1)‖ ^ 2 +
            γ (j + 1) ^ 2 * ‖h j‖ ^ 2 + σ ^ 2 * γ (j + 1) ^ 2 +
            2 * γ 1 * c₀ * γ (j + 2) := by linarith only [hab, ha2, hb2, hγ2_le]
        have hm := mul_le_mul_of_nonneg_left hcomb hLPH
        linarith only [hi, hm]
      have hs := (Finset.sum_le_sum (s := Finset.range K) fun j _ ↦ hp_j j)
      simp only [Finset.sum_add_distrib] at hs
      have hs_shift1 : ∑ j ∈ Finset.range K, L_PH * γ (j + 2) ^ 2 * ‖h (j + 1)‖ ^ 2 ≤
          L_PH * ∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2 * ‖h m‖ ^ 2 := by
        rw [Finset.mul_sum,
          Finset.sum_range_succ' (fun m ↦ L_PH * (γ (m + 1) ^ 2 * ‖h m‖ ^ 2)) K]
        simp only [← mul_assoc]
        linarith only [show 0 ≤ L_PH * γ 1 ^ 2 * ‖h 0‖ ^ 2 by positivity]
      have hs_sub1 : ∑ j ∈ Finset.range K, L_PH * γ (j + 1) ^ 2 * ‖h j‖ ^ 2 ≤
          L_PH * ∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2 * ‖h m‖ ^ 2 := by
        rw [Finset.mul_sum]
        simp_rw [← mul_assoc]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ K))
          fun m _ _ ↦ by positivity
      have hs_sub2 : ∑ j ∈ Finset.range K, L_PH * σ ^ 2 * γ (j + 1) ^ 2 ≤
          L_PH * σ ^ 2 * ∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ K))
          fun m _ _ ↦ by positivity
      have hs_shift2 : ∑ j ∈ Finset.range K, 2 * L_PH * γ 1 * c₀ * γ (j + 2) ≤
          2 * L_PH * γ 1 * c₀ * ∑ m ∈ Finset.range (K + 1), γ (m + 1) := by
        rw [Finset.mul_sum,
          Finset.sum_range_succ' (fun m ↦ 2 * L_PH * γ 1 * c₀ * γ (m + 1)) K]
        have h0 : 0 ≤ 2 * L_PH * γ 1 * c₀ * γ 1 := by
          have := hγ_nn 1 le_rfl; positivity
        linarith only [h0]
      linarith only [hs, hs_shift1, hs_sub1, hs_sub2, hs_shift2]
    have htel_V : V (θ (K + 1) ω) - V (θ 0 ω) =
        ∑ m ∈ Finset.range (K + 1), (V (θ (m + 1) ω) - V (θ m ω)) :=
      (Finset.sum_range_sub (fun m ↦ V (θ m ω)) (K + 1)).symm
    have hsum_V := Finset.sum_le_sum (s := Finset.range (K + 1)) fun m _ ↦ hstep_V m
    simp only [Finset.sum_add_distrib] at hsum_V
    have hR_all : ∑ j ∈ Finset.range K, (R₁ j + R₂ j + R₃ j) =
        (∑ j ∈ Finset.range K, R₁ j) + (∑ j ∈ Finset.range K, R₂ j) +
          (∑ j ∈ Finset.range K, R₃ j) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hh_conv : ∀ m ∈ Finset.range (K + 1),
        -(γ (m + 1) / 2) * ‖h m‖ ^ 2 + Q * γ (m + 1) ^ 2 * ‖h m‖ ^ 2 ≤
          -(3 / 16) * γ (m + 1) * ‖gradV (θ m ω)‖ ^ 2 +
            4 * excess m * ‖gradV (θ m ω)‖ ^ 2 +
            (3 / 4 + 4 * Q * γ 1) * c₀ * γ (m + 1) := by
      intro m _
      have hγm : 0 ≤ γ (m + 1) := hγ_nn (m + 1) (by omega)
      have hex_nn : 0 ≤ excess m := le_max_left _ _
      have hex_ge : Q * γ (m + 1) ^ 2 - (1 / 8) * γ (m + 1) ≤ excess m := le_max_right _ _
      have hex_le : excess m ≤ Q * γ (m + 1) ^ 2 :=
        max_le (by positivity) (by linarith only [hQ_nn, hγm])
      have hg_sq := hgradB.norm_grad_sq_le hc₀ (θ m ω)
      have hd_sq := hdrift.norm_drift_sq_le (θ m ω)
      have h1 : -(3 / 8) * γ (m + 1) * ‖h m‖ ^ 2 ≤
          -(3 / 16) * γ (m + 1) * ‖gradV (θ m ω)‖ ^ 2 + (3 / 4) * c₀ * γ (m + 1) := by
        nlinarith only [hg_sq, hγm]
      have h2 : excess m * ‖h m‖ ^ 2 ≤
          4 * excess m * ‖gradV (θ m ω)‖ ^ 2 + 4 * c₀ * (Q * γ (m + 1) ^ 2) := by
        have := mul_le_mul_of_nonneg_left hd_sq hex_nn
        nlinarith only [this, hex_le, hc₀]
      have h3 : Q * γ (m + 1) ^ 2 * c₀ ≤ Q * γ 1 * c₀ * γ (m + 1) := by
        have hle := hγ_le_one m
        calc Q * γ (m + 1) ^ 2 * c₀ = (Q * c₀ * γ (m + 1)) * γ (m + 1) := by ring
          _ ≤ (Q * c₀ * γ (m + 1)) * γ 1 :=
              mul_le_mul_of_nonneg_left hle (mul_nonneg (mul_nonneg hQ_nn hc₀) hγm)
          _ = Q * γ 1 * c₀ * γ (m + 1) := by ring
      have hsplit : (-(γ (m + 1) / 2) + Q * γ (m + 1) ^ 2) * ‖h m‖ ^ 2 ≤
          (-(3 / 8) * γ (m + 1) + excess m) * ‖h m‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hex_ge]) (sq_nonneg _)
      linarith only [h1, h2, h3, hsplit]
    have hsum_h := Finset.sum_le_sum hh_conv
    simp only [Finset.sum_add_distrib] at hsum_h
    have hQ_comb : (∑ m ∈ Finset.range (K + 1), -(γ (m + 1) / 2) * ‖h m‖ ^ 2) +
        (∑ m ∈ Finset.range (K + 1), L_V * γ (m + 1) ^ 2 * ‖h m‖ ^ 2) +
        (L_V * L_hat / 2) * (∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2 * ‖h m‖ ^ 2) +
        2 * L_PH * (∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2 * ‖h m‖ ^ 2) =
        ∑ m ∈ Finset.range (K + 1),
          (-(γ (m + 1) / 2) * ‖h m‖ ^ 2 + Q * γ (m + 1) ^ 2 * ‖h m‖ ^ 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [Q]; ring
    have hCsq_comb : (∑ m ∈ Finset.range (K + 1), L_V * σ ^ 2 * γ (m + 1) ^ 2) +
        L_V * L_hat * (1 / 2 + σ) * (∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2) +
        L_PH * σ ^ 2 * (∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2) =
        C_sq * ∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [C_sq]; ring
    have hc0_comb : (∑ m ∈ Finset.range (K + 1), γ (m + 1) * c₀) +
        (∑ m ∈ Finset.range (K + 1), (3 / 4 + 4 * Q * γ 1) * c₀ * γ (m + 1)) +
        2 * L_PH * γ 1 * c₀ * (∑ m ∈ Finset.range (K + 1), γ (m + 1)) ≤
        (7 / 4 + 5 * Q * γ 1) * c₀ * ∑ m ∈ Finset.range (K + 1), γ (m + 1) := by
      have h2LPH : 2 * L_PH ≤ Q := by dsimp [Q]; linarith only [hLV, mul_nonneg hLV hLhat]
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.range (K + 1), γ (m + 1) :=
        Finset.sum_nonneg fun m _ ↦ hγ_nn (m + 1) (by omega)
      have hγ1_nn : 0 ≤ γ 1 := hγ_nn 1 le_rfl
      have hle_p : 2 * L_PH * γ 1 * c₀ * (∑ m ∈ Finset.range (K + 1), γ (m + 1)) ≤
          Q * γ 1 * c₀ * (∑ m ∈ Finset.range (K + 1), γ (m + 1)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2LPH hγ1_nn) hc₀) hsum_nn
      have heq_p : (∑ m ∈ Finset.range (K + 1), γ (m + 1) * c₀) +
          (∑ m ∈ Finset.range (K + 1), (3 / 4 + 4 * Q * γ 1) * c₀ * γ (m + 1)) +
          Q * γ 1 * c₀ * (∑ m ∈ Finset.range (K + 1), γ (m + 1)) =
          (7 / 4 + 5 * Q * γ 1) * c₀ * ∑ m ∈ Finset.range (K + 1), γ (m + 1) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      linarith only [hle_p, heq_p]
    have hQ_comb' : (∑ m ∈ Finset.range (K + 1), -(γ (m + 1) / 2) * ‖h m‖ ^ 2) +
        (∑ m ∈ Finset.range (K + 1), L_V * γ (m + 1) ^ 2 * ‖h m‖ ^ 2) +
        (L_V * L_hat / 2) * (∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2 * ‖h m‖ ^ 2) +
        2 * L_PH * (∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2 * ‖h m‖ ^ 2) =
        (∑ m ∈ Finset.range (K + 1), -(γ (m + 1) / 2) * ‖h m‖ ^ 2) +
          (∑ m ∈ Finset.range (K + 1), Q * γ (m + 1) ^ 2 * ‖h m‖ ^ 2) := by
      rw [hQ_comb, Finset.sum_add_distrib]
    have hgv_neg : ∑ m ∈ Finset.range (K + 1), -(3 / 16) * γ (m + 1) * ‖gradV (θ m ω)‖ ^ 2 =
        -(3 / 16) * ∑ m ∈ Finset.range (K + 1), γ (m + 1) * ‖gradV (θ m ω)‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hvmin := hV_min (θ (K + 1) ω)
    have hgv_sum_nn : 0 ≤ ∑ m ∈ Finset.range (K + 1), γ (m + 1) * ‖gradV (θ m ω)‖ ^ 2 :=
      Finset.sum_nonneg hgv_nonneg
    linarith only [htel_V, hsum_V, hN_sum, hR_all, hTK, hS0, hR1, hR2, hR3, hsum_h, hQ_comb',
      hCsq_comb, hc0_comb, hgv_neg, hvmin, hgv_sum_nn]
  have hlhs_int : Integrable (fun ω ↦
      (1 / 8) * ∑ m ∈ Finset.range (K + 1), γ (m + 1) * ‖gradV (θ m ω)‖ ^ 2) P_Ω :=
    (integrable_finsetSum _ fun m _ ↦ (hint m).1.const_mul (γ (m + 1))).const_mul (1 / 8)
  let rhs_const : ℝ :=
    48 * L_hat ^ 2 * γ 1 + C_sq * (∑ m ∈ Finset.range (K + 1), γ (m + 1) ^ 2) +
      (7 / 4 + 5 * Q * γ 1) * c₀ * (∑ m ∈ Finset.range (K + 1), γ (m + 1))
  have hV0_int : Integrable (fun ω ↦ V (θ 0 ω) - V_min) P_Ω :=
    (hint 0).2.1.sub (integrable_const V_min)
  have hψ_sum_int : Integrable (fun ω ↦ ∑ m ∈ Finset.range (K + 1), ψ m ω) P_Ω :=
    integrable_finsetSum _ fun m _ ↦ (hint m).2.2.1
  have hex_sum_int : Integrable (fun ω ↦
      ∑ m ∈ Finset.range (K + 1), 4 * excess m * ‖gradV (θ m ω)‖ ^ 2) P_Ω :=
    integrable_finsetSum _ fun m _ ↦ (hint m).1.const_mul (4 * excess m)
  have hrhs_int : Integrable (fun ω ↦ ((V (θ 0 ω) - V_min) -
      (∑ m ∈ Finset.range (K + 1), ψ m ω) +
      (∑ m ∈ Finset.range (K + 1), 4 * excess m * ‖gradV (θ m ω)‖ ^ 2)) + rhs_const) P_Ω :=
    ((hV0_int.sub hψ_sum_int).add hex_sum_int).add (integrable_const rhs_const)
  have hint_mono : ∫ ω, (1 / 8) * (∑ m ∈ Finset.range (K + 1),
        γ (m + 1) * ‖gradV (θ m ω)‖ ^ 2) ∂P_Ω ≤
      ∫ ω, (((V (θ 0 ω) - V_min) - (∑ m ∈ Finset.range (K + 1), ψ m ω) +
        (∑ m ∈ Finset.range (K + 1), 4 * excess m * ‖gradV (θ m ω)‖ ^ 2)) +
          rhs_const) ∂P_Ω := by
    refine integral_mono hlhs_int hrhs_int fun ω ↦ ?_
    dsimp [rhs_const]; linarith [hpw ω]
  have h_rhs_eq :
      ∫ ω, (((V (θ 0 ω) - V_min) - (∑ m ∈ Finset.range (K + 1), ψ m ω) +
        (∑ m ∈ Finset.range (K + 1), 4 * excess m * ‖gradV (θ m ω)‖ ^ 2)) +
          rhs_const) ∂P_Ω =
      (∫ ω, V (θ 0 ω) ∂P_Ω) - V_min - (∑ m ∈ Finset.range (K + 1), ∫ ω, ψ m ω ∂P_Ω) +
        (∑ m ∈ Finset.range (K + 1), 4 * excess m * ∫ ω, ‖gradV (θ m ω)‖ ^ 2 ∂P_Ω) +
        rhs_const := by
    have h1 := integral_add ((hV0_int.sub hψ_sum_int).add hex_sum_int)
      (integrable_const rhs_const)
    have h2 := integral_add (hV0_int.sub hψ_sum_int) hex_sum_int
    have h3 := integral_sub hV0_int hψ_sum_int
    have h4 := integral_sub (hint 0).2.1 (integrable_const V_min)
    have h5 := integral_finsetSum (Finset.range (K + 1)) fun m _ ↦ (hint m).2.2.1
    have h6 := integral_finsetSum (Finset.range (K + 1)) fun m _ ↦
      (hint m).1.const_mul (4 * excess m)
    simp only [Pi.add_apply, Pi.sub_apply, integral_const, probReal_univ, one_smul,
      integral_const_mul] at h1 h2 h3 h4 h5 h6
    linarith only [h1, h2, h3, h4, h5, h6]
  rw [integral_const_mul, integral_finsetSum _ (fun m _ ↦ (hint m).1.const_mul _),
    h_rhs_eq] at hint_mono
  simp_rw [integral_const_mul] at hint_mono
  have hψ_zero : ∑ m ∈ Finset.range (K + 1), ∫ ω, ψ m ω ∂P_Ω = 0 :=
    Finset.sum_eq_zero fun m _ ↦ (hint m).2.2.2
  rw [hψ_zero] at hint_mono
  dsimp [rhs_const] at hint_mono
  linarith only [hint_mono]

end NonConvexRateHelpers

end Papers.arxiv_2110_00800
end
