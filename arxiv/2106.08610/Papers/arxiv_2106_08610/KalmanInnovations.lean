module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalambos D. Charalambous, Christos
   Kourtellaris, Themistoklis Charalambous, "On the Fragile Rates of Linear Feedback Coding
   Schemes of Gaussian Channels with Memory", arXiv:2106.08610 (v1),
   https://arxiv.org/abs/2106.08610. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08610.KalmanFilter

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Conditional-Expectation Kalman Innovations and Initial-State Invariance

This module establishes the almost-sure equivalence between the conditional-expectation Butman
scheme and the explicit linear Kalman filter of `KalmanFilter.lean`, proves the Gaussian
innovations, conditional-mean, conditional and unconditional mean-square error, and transmit
power characterizations under both `IsARNoiseNoInit` and `IsARNoiseWithInit`, and establishes
deterministic-drift invariance for channels with fixed initial state $v_0$ under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2106_08610.butmanInput_ae_eq_kalmanExplicit`,
  `butmanOutput_ae_eq_kalmanExplicit`, `butmanEstMean_ae_eq_kalmanExplicit`,
  `butmanInnov_ae_eq_kalmanExplicit`: almost-sure equivalence between the explicit linear filter
  and the conditional-expectation Butman scheme without initial state.
* `Papers.arxiv_2106_08610.butmanInnov_hasLaw_noInit`, `butmanInnov_iIndepFun_noInit`,
  `butmanEstMean_zero_ae_eq_noInit`, `butmanEstMean_succ_ae_eq_noInit`, `butmanMse_eq_noInit`,
  `butmanCondMse_ae_eq_noInit`, `butmanStepPower_eq_noInit`, `butmanAvgPower_eq_noInit`:
  Gaussian law and independence of innovations, recursive conditional-mean updates, conditional
  and unconditional mean-square error, and transmit power without initial state.
* `Papers.arxiv_2106_08610.IsARNoiseWithInit.isARNoiseNoInit`, `arDetDrift`,
  `butmanInput_withInit_eq`, `butmanOutput_withInit_eq`, `prefixSigma_butmanOutput_withInit_eq`,
  `butmanEstMean_withInit_eq`, `butmanCenteredInnov`, `butmanCenteredInnov_withInit_ae_eq`,
  `butmanCenteredInnov_hasLaw_withInit`, `butmanCenteredInnov_iIndepFun_withInit`,
  `butmanMse_eq_withInit`, `butmanCondMse_ae_eq_withInit`, `butmanStepPower_eq_withInit`:
  deterministic-drift invariance and corresponding Kalman filtering, innovation, mean-square
  error, and transmit power theorems for channels with fixed deterministic initial state $v_0$.

## Source correspondence

* `arXiv:2106.08610v1`, Section I-A (Remark 1.1, L386--388) and Section II, Theorem 2.1(a)
  (`\label{thm_batman_gen}`, `\label{inn_b_a}`--`\label{inn_b_8}`, L985--1025, proof L1052--1072)
  and Corollary 2.1(a) (`\label{cor_batman_gen_a}`, L1093--1115).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_08610

/-! ### Almost-Sure Equivalence with the Conditional-Expectation Butman Scheme -/

private theorem measurable_butman_all {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Θ : Ω → ℝ} {V : ℕ → Ω → ℝ} (g : ℕ → ℝ) (hΘ : Measurable Θ)
    (hV : ∀ k, Measurable (V k)) : ∀ k, Measurable (butmanOutput P Θ V g k) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [show butmanOutput P Θ V g 0 = fun ω ↦ g 0 * Θ ω + V 0 ω from funext fun ω ↦ by simp]
      exact (hΘ.const_mul _).add (hV 0)
    | succ m =>
      have hm : prefixSigma (butmanOutput P Θ V g) (m + 1) ≤ ‹MeasurableSpace Ω› :=
        prefixSigma_le fun i hi ↦ ih i hi
      have hEst : Measurable (butmanEstMean P Θ V g m) := by
        rw [butmanEstMean_def]; exact (stronglyMeasurable_condExp.mono hm).measurable
      rw [show butmanOutput P Θ V g (m + 1) =
        fun ω ↦ g (m + 1) * (Θ ω - butmanEstMean P Θ V g m ω) + V (m + 1) ω from
        funext fun ω ↦ by simp]
      exact ((hΘ.sub hEst).const_mul _).add (hV (m + 1))

private theorem condExp_prefixSigma_eq_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y Y_exp : ℕ → Ω → ℝ} {m : ℕ}
    (hY_meas : ∀ i < m, Measurable (Y i)) (hY_ae : ∀ i < m, Y i =ᵐ[P] Y_exp i)
    {ϕ : (Fin m → ℝ) → ℝ} (hϕ : Continuous ϕ)
    (hIntϕ : Integrable (fun ω ↦ ϕ (prefixTuple Y_exp m ω)) P)
    {f R : Ω → ℝ} (hf : Integrable f P) (hR : Integrable R P)
    (hf_eq : f =ᵐ[P] fun ω ↦ ϕ (prefixTuple Y_exp m ω) + R ω)
    (hR_mean : ∫ ω, R ω ∂P = 0) (hR_indep : IndepFun R (prefixTuple Y_exp m) P) :
    P[f | prefixSigma Y m] =ᵐ[P] fun ω ↦ ϕ (prefixTuple Y m ω) := by
  have hm : prefixSigma Y m ≤ ‹MeasurableSpace Ω› := prefixSigma_le hY_meas
  have hTuple_ae : prefixTuple Y m =ᵐ[P] prefixTuple Y_exp m := by
    rw [Filter.eventuallyEq_iff_exists_mem]
    have hAll : ∀ᵐ ω ∂P, ∀ i : Fin m, Y i.val ω = Y_exp i.val ω :=
      ae_all_iff.mpr fun i ↦ hY_ae i.val i.isLt
    exact ⟨_, hAll, fun ω hω ↦ funext fun i ↦ by simp only [prefixTuple_apply, hω i]⟩
  have hϕ_ae : (fun ω ↦ ϕ (prefixTuple Y m ω)) =ᵐ[P] fun ω ↦ ϕ (prefixTuple Y_exp m ω) :=
    hTuple_ae.mono fun ω hω ↦ congr_arg ϕ hω
  have hMeasTuple : Measurable (prefixTuple Y m) :=
    measurable_pi_iff.mpr fun i ↦ by simpa using hY_meas i.val i.isLt
  have hIntϕY : Integrable (fun ω ↦ ϕ (prefixTuple Y m ω)) P := hIntϕ.congr hϕ_ae.symm
  have hSM : StronglyMeasurable[prefixSigma Y m] (fun ω ↦ ϕ (prefixTuple Y m ω)) := by
    rw [prefixSigma_def]
    exact hϕ.measurable.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hf
    (fun s _ _ ↦ hIntϕY.integrableOn) (fun s hs _ ↦ ?_) hSM.aestronglyMeasurable
  rw [prefixSigma_def] at hs; rcases hs with ⟨B, hB, rfl⟩
  let s_exp : Set Ω := prefixTuple Y_exp m ⁻¹' B
  have hs_ae : (prefixTuple Y m ⁻¹' B : Set Ω) =ᵐ[P] s_exp :=
    hTuple_ae.mono fun ω hω ↦ by simp [s_exp, Set.mem_preimage, hω]
  have hMeasYexp : AEMeasurable (prefixTuple Y_exp m) P := hMeasTuple.aemeasurable.congr hTuple_ae
  have hs_null : NullMeasurableSet s_exp P := hMeasYexp.nullMeasurable hB
  rw [setIntegral_congr_set hs_ae, setIntegral_congr_set hs_ae,
    setIntegral_congr_ae₀ hs_null (hϕ_ae.mono fun _ h _ ↦ h),
    setIntegral_congr_ae₀ hs_null (hf_eq.mono fun _ h _ ↦ h),
    integral_add hIntϕ.integrableOn hR.integrableOn]
  have hInd_eq : s_exp.indicator (fun _ ↦ (1 : ℝ)) =
      (B.indicator fun _ ↦ (1 : ℝ)) ∘ prefixTuple Y_exp m := by
    ext ω; by_cases hω : prefixTuple Y_exp m ω ∈ B <;> simp [s_exp, hω]
  have hIndB : IndepFun R (s_exp.indicator fun _ ↦ (1 : ℝ)) P := by
    rw [hInd_eq]; exact hR_indep.comp measurable_id (measurable_const.indicator hB)
  have hASM_ind : AEStronglyMeasurable (s_exp.indicator fun _ ↦ (1 : ℝ)) P := by
    rw [hInd_eq]
    exact ((measurable_const.indicator hB).comp_aemeasurable hMeasYexp).aestronglyMeasurable
  have hR_set : ∫ ω in s_exp, R ω ∂P = 0 := by
    rw [← integral_indicator₀ hs_null]
    have hMul : (fun ω ↦ s_exp.indicator R ω) =
        fun ω ↦ R ω * s_exp.indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext ω; by_cases hω : ω ∈ s_exp <;> simp [hω]
    rw [hMul, hIndB.integral_fun_mul_eq_mul_integral hR.aestronglyMeasurable hASM_ind,
      hR_mean, zero_mul]
  rw [hR_set, add_zero]

private theorem measurable_arNoiseNoInitSeq {Ω : Type*} [MeasurableSpace Ω] (c : ℕ → ℝ)
    {V_init : Ω → ℝ} {W : ℕ → Ω → ℝ} (hV : Measurable V_init)
    (hW : ∀ k, Measurable (W (k + 1))) : ∀ k, Measurable (arNoiseNoInitSeq c V_init W k)
  | 0 => by simpa using hV
  | k + 1 => by
    rw [show arNoiseNoInitSeq c V_init W (k + 1) =
      fun ω ↦ c (k + 1) * arNoiseNoInitSeq c V_init W k ω + W (k + 1) ω from
      funext fun ω ↦ by simp]
    exact ((measurable_arNoiseNoInitSeq c hV hW k).const_mul _).add (hW k)

private theorem butman_ae_eq_kalmanExplicit_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) :
    ∀ k : ℕ,
      butmanInput P Θ (arNoiseNoInitSeq c V_init W) g k =ᵐ[P]
        kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W k ∧
      butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g k =ᵐ[P]
        kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W k ∧
      butmanEstMean P Θ (arNoiseNoInitSeq c V_init W) g k =ᵐ[P]
        kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨_, _, _, hMΘ, hMV, hMW, hLΘ, _, _, _⟩
  have hMeasY := measurable_butman_all P g hMΘ (measurable_arNoiseNoInitSeq c hMV hMW)
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hXk : butmanInput P Θ (arNoiseNoInitSeq c V_init W) g k =ᵐ[P]
        kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W k := by
      cases k with
      | zero => exact .of_forall fun ω ↦ by simp
      | succ m => exact (ih m (Nat.lt_succ_self m)).2.2.mono fun ω hω ↦ by simp [hω]
    have hYk : butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g k =ᵐ[P]
        kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W k :=
      hXk.mono fun ω hω ↦ by simp [hω]
    have hY_le : ∀ i < k + 1, butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g i =ᵐ[P]
        kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W i := fun i hi ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
      · exact (ih i hik).2.1
      · exact hYk
    let R : Ω → ℝ := fun ω ↦ Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω
    have hLE := kalmanExplicitErr_hasLaw c g h k
    have hf : Integrable Θ P := hLΘ.hasGaussianLaw.integrable
    have hR : Integrable R P := hLE.hasGaussianLaw.integrable
    have hIntϕ : Integrable (fun ω ↦ kalmanEstCLM KΘ KV₁ KW c g k
        (prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) (k + 1) ω)) P :=
      (hf.sub hR).congr (.of_forall fun ω ↦ by simp [R])
    have hCond := condExp_prefixSigma_eq_of_indep (fun i _ ↦ hMeasY i) hY_le
      (kalmanEstCLM KΘ KV₁ KW c g k).continuous hIntϕ hf hR
      (.of_forall fun ω ↦ by simp [R])
      (hLE.integral_eq.trans integral_id_gaussianReal)
      (indepFun_err_explicitOutputPrefix c g h k)
    have hAll : ∀ᵐ ω ∂P, ∀ i : Fin (k + 1),
        butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g i.val ω =
          kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W i.val ω :=
      ae_all_iff.mpr fun i ↦ hY_le i.val i.isLt
    refine ⟨hXk, hYk, ?_⟩
    rw [butmanEstMean_def]
    refine hCond.trans (hAll.mono fun ω hω ↦ ?_)
    have hTup : prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g) (k + 1) ω =
        prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) (k + 1) ω :=
      funext fun i ↦ by simp only [prefixTuple_apply, hω i]
    change (kalmanEstCLM KΘ KV₁ KW c g k)
      (prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g) (k + 1) ω) = _
    rw [hTup, kalmanEstCLM_prefixTuple]

/-- Almost-sure equality between the conditional-expectation Butman input $X_k$ and the explicit
linear-filter input $\widetilde{X}_k$ under `IsARNoiseNoInit`. -/
theorem butmanInput_ae_eq_kalmanExplicit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (k : ℕ) :
    butmanInput P Θ (arNoiseNoInitSeq c V_init W) g k =ᵐ[P]
      kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W k :=
  (butman_ae_eq_kalmanExplicit_aux c g h k).1

/-- Almost-sure equality between the conditional-expectation Butman output $Y_k$ and the explicit
linear-filter output $\widetilde{Y}_k$ under `IsARNoiseNoInit`. -/
theorem butmanOutput_ae_eq_kalmanExplicit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (k : ℕ) :
    butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g k =ᵐ[P]
      kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W k :=
  (butman_ae_eq_kalmanExplicit_aux c g h k).2.1

/-- Almost-sure equality between the conditional mean $\widehat{\Theta}_k$ and the explicit Kalman
estimate $\widetilde{\Theta}_k$ under `IsARNoiseNoInit`. -/
theorem butmanEstMean_ae_eq_kalmanExplicit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (k : ℕ) :
    butmanEstMean P Θ (arNoiseNoInitSeq c V_init W) g k =ᵐ[P]
      kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k :=
  (butman_ae_eq_kalmanExplicit_aux c g h k).2.2

/-- Almost-sure equality between the conditional-expectation Butman innovation $I_k$ and the
explicit innovation $\widetilde{I}_k$ under `IsARNoiseNoInit`. -/
theorem butmanInnov_ae_eq_kalmanExplicit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (k : ℕ) :
    butmanInnov P Θ (arNoiseNoInitSeq c V_init W) g k =ᵐ[P]
      kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W k := by
  cases k with
  | zero => exact .of_forall fun ω ↦ by simp
  | succ k =>
    have : IsProbabilityMeasure P := h.isProbabilityMeasure
    have h1 := h; rw [isARNoiseNoInit_iff] at h1
    rcases h1 with ⟨_, _, _, hMΘ, hMV, hMW, _⟩
    have hMeasY := measurable_butman_all P g hMΘ (measurable_arNoiseNoInitSeq c hMV hMW)
    have hY_le : ∀ i < k + 1, butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g i =ᵐ[P]
        kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W i :=
      fun i _ ↦ butmanOutput_ae_eq_kalmanExplicit c g h i
    let L_last : (Fin (k + 2) → ℝ) →L[ℝ] (Unit → ℝ) :=
      ContinuousLinearMap.pi fun _ : Unit ↦ ContinuousLinearMap.proj (R := ℝ) (Fin.last (k + 1))
    let L_init : (Fin (k + 2) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
      ContinuousLinearMap.pi fun j : Fin (k + 1) ↦ ContinuousLinearMap.proj (R := ℝ) j.castSucc
    have hG_split := ((hasGaussianLaw_err_and_innovPrefix c g h (k + 1)).snd).map_fun
      (L_last.prod L_init)
    have hIndUnit := hG_split.indepFun_of_covariance_eval fun _ j ↦ by
      simp only [L_last, L_init, ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.proj_apply, prefixTuple_apply, Fin.val_last, Fin.val_castSucc]
      exact (kalmanExplicit_moments c g h (k + 1)).2.2.1
        (k + 1) le_rfl j.val (Nat.le_succ_of_le (Nat.le_of_lt_succ j.isLt)) (Nat.ne_of_gt j.isLt)
    have hIndOut : IndepFun (kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W (k + 1))
        (prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) (k + 1)) P := by
      have hComp := hIndUnit.comp (measurable_pi_apply ())
        (innovToOutputCLE KΘ KV₁ KW c g (k + 1)).continuous.measurable
      refine hComp.congr (.of_forall fun ω ↦ by simp [L_last]) (.of_forall fun ω ↦ ?_)
      rw [← innovToOutputCLE_prefixTuple KΘ KV₁ KW c g Θ V_init W (k + 1) ω]
      exact congr_arg (innovToOutputCLE KΘ KV₁ KW c g (k + 1)) (funext fun j ↦ by simp [L_init])
    have hY_int : Integrable (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W (k + 1)) P :=
      (kalmanExplicitOutput_memLp_two c g h (k + 1)).integrable one_le_two
    have hf : Integrable (butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g (k + 1)) P :=
      hY_int.congr (butmanOutput_ae_eq_kalmanExplicit c g h (k + 1)).symm
    have hLI := kalmanExplicitInnov_hasLaw c g h (k + 1)
    have hR : Integrable (kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W (k + 1)) P :=
      hLI.hasGaussianLaw.integrable
    have hIntϕ : Integrable (fun ω ↦ kalmanPredCLM KΘ KV₁ KW c g k
        (prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) (k + 1) ω)) P :=
      (hY_int.sub hR).congr (.of_forall fun ω ↦ by
        dsimp only [Pi.sub_apply]
        rw [kalmanPredCLM_prefixTuple KΘ KV₁ KW c g Θ V_init W k ω]; ring)
    have hCond := condExp_prefixSigma_eq_of_indep (fun i _ ↦ hMeasY i) hY_le
      (kalmanPredCLM KΘ KV₁ KW c g k).continuous hIntϕ hf hR
      ((butmanOutput_ae_eq_kalmanExplicit c g h (k + 1)).mono fun ω hω ↦ by
        rw [hω, kalmanPredCLM_prefixTuple])
      (hLI.integral_eq.trans integral_id_gaussianReal) hIndOut
    have hAll : ∀ᵐ ω ∂P, ∀ i : Fin (k + 1),
        butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g i.val ω =
          kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W i.val ω :=
      ae_all_iff.mpr fun i ↦ hY_le i.val i.isLt
    filter_upwards [butmanOutput_ae_eq_kalmanExplicit c g h (k + 1), hCond, hAll] with ω hY1 hC hω
    have hTup : prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g) (k + 1) ω =
        prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) (k + 1) ω :=
      funext fun i ↦ by simp only [prefixTuple_apply, hω i]
    rw [butmanInnov_succ, hY1, hC, hTup, kalmanPredCLM_prefixTuple]; ring

/-! ### Kalman Filtering, Gaussian Innovations, MSE, and Transmit Power (`IsARNoiseNoInit`) -/

/-- Step-1 output recursion
$Y_1 = g_1(\Theta - \widehat{\Theta}_0) - c_1 g_0 \Theta + c_1 Y_0 + W_1$ without initial state. -/
theorem butmanOutput_one_eq_noInit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c g : ℕ → ℝ) (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) (ω : Ω) :
    butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g 1 ω =
      g 1 * (Θ ω - butmanEstMean P Θ (arNoiseNoInitSeq c V_init W) g 0 ω) -
        c 1 * g 0 * Θ ω +
        c 1 * butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g 0 ω + W 1 ω := by
  simp; ring

/-- General output recursion
$Y_{k+2} = g_{k+2}(\Theta - \widehat{\Theta}_{k+1}) - c_{k+2} g_{k+1}(\Theta - \widehat{\Theta}_k)
+ c_{k+2} Y_{k+1} + W_{k+2}$ without initial state. -/
theorem butmanOutput_add_two_eq_noInit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c g : ℕ → ℝ) (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g (k + 2) ω =
      g (k + 2) * (Θ ω - butmanEstMean P Θ (arNoiseNoInitSeq c V_init W) g (k + 1) ω) -
        c (k + 2) * g (k + 1) *
          (Θ ω - butmanEstMean P Θ (arNoiseNoInitSeq c V_init W) g k ω) +
        c (k + 2) * butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g (k + 1) ω +
        W (k + 2) ω := by
  simp; ring

/-- Initial innovation identity $I_0 = g_0 \Theta + V_{\mathrm{init}}$ without initial state. -/
theorem butmanInnov_zero_eq_noInit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c g : ℕ → ℝ) (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) (ω : Ω) :
    butmanInnov P Θ (arNoiseNoInitSeq c V_init W) g 0 ω = g 0 * Θ ω + V_init ω := by
  simp

/-- Almost-sure representation of the innovation
$I_{k+1} = (g_{k+1} - c_{k+1} g_k)(\Theta - \widehat{\Theta}_k) + W_{k+1}$ under
`IsARNoiseNoInit`. -/
theorem butmanInnov_succ_ae_eq_noInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (k : ℕ) :
    butmanInnov P Θ (arNoiseNoInitSeq c V_init W) g (k + 1) =ᵐ[P] fun ω ↦
      (g (k + 1) - c (k + 1) * g k) *
        (Θ ω - butmanEstMean P Θ (arNoiseNoInitSeq c V_init W) g k ω) + W (k + 1) ω := by
  filter_upwards [butmanInnov_ae_eq_kalmanExplicit c g h (k + 1),
    butmanEstMean_ae_eq_kalmanExplicit c g h k] with ω hI hE
  rw [hI, kalmanExplicitInnov_succ, hE]

/-- Marginal Gaussian law $I_k \sim \mathcal{N}(0, K_{I_k})$ of the Butman innovations under
`IsARNoiseNoInit`. -/
theorem butmanInnov_hasLaw_noInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (k : ℕ) :
    HasLaw (butmanInnov P Θ (arNoiseNoInitSeq c V_init W) g k)
      (gaussianReal 0 (innovVarRec KΘ KV₁ KW c g k).toNNReal) P :=
  (kalmanExplicitInnov_hasLaw c g h k).congr (butmanInnov_ae_eq_kalmanExplicit c g h k)

/-- Mutual independence of the Butman innovations $(I_0, \dots, I_{n-1})$ under
`IsARNoiseNoInit`. -/
theorem butmanInnov_iIndepFun_noInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (n : ℕ) :
    iIndepFun (fun j : Fin n ↦ butmanInnov P Θ (arNoiseNoInitSeq c V_init W) g j.val) P :=
  (kalmanExplicitInnov_iIndepFun c g h n).congr fun j ↦
    (butmanInnov_ae_eq_kalmanExplicit c g h j.val).symm

/-- Pairwise orthogonality $\mathrm{cov}(I_i, I_j) = 0$ for $i \ne j$ under `IsARNoiseNoInit`. -/
theorem butmanInnov_covariance_eq_zero_noInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) {i j : ℕ} (hij : i ≠ j) :
    cov[butmanInnov P Θ (arNoiseNoInitSeq c V_init W) g i,
      butmanInnov P Θ (arNoiseNoInitSeq c V_init W) g j; P] = 0 := by
  have := h.isProbabilityMeasure
  have hInd := (butmanInnov_iIndepFun_noInit c g h (max i j + 1)).indepFun
    (show (⟨i, by omega⟩ : Fin (max i j + 1)) ≠ ⟨j, by omega⟩ from Fin.ne_of_val_ne hij)
  exact hInd.covariance_eq_zero
    (butmanInnov_hasLaw_noInit c g h i).hasGaussianLaw.memLp_two
    (butmanInnov_hasLaw_noInit c g h j).hasGaussianLaw.memLp_two

/-- Innovation second-moment formula $\mathbb{E}[I_k^2] = K_{I_k}$ (`innovVarRec`) under
`IsARNoiseNoInit`. -/
theorem butmanInnov_second_moment_noInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (k : ℕ) :
    ∫ ω, (butmanInnov P Θ (arNoiseNoInitSeq c V_init W) g k ω) ^ 2 ∂P =
      innovVarRec KΘ KV₁ KW c g k := by
  have := h.isProbabilityMeasure
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨hKΘ, hKV₁, hKW, _⟩
  have hL := butmanInnov_hasLaw_noInit c g h k
  have hMean : ∫ ω, butmanInnov P Θ (arNoiseNoInitSeq c V_init W) g k ω ∂P = 0 :=
    hL.integral_eq.trans integral_id_gaussianReal
  rw [← variance_of_integral_eq_zero hL.aemeasurable hMean, hL.variance_eq,
    variance_id_gaussianReal, Real.coe_toNNReal _ (innovVarRec_pos hKΘ hKV₁ hKW k).le]

/-- Initial Kalman conditional-mean formula
$\widehat{\Theta}_0 = \frac{g_0 K_\Theta}{g_0^2 K_\Theta + K_{V_1}} I_0$ almost surely under
`IsARNoiseNoInit`. -/
theorem butmanEstMean_zero_ae_eq_noInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) :
    butmanEstMean P Θ (arNoiseNoInitSeq c V_init W) g 0 =ᵐ[P]
      fun ω ↦ kalmanGainRec KΘ KV₁ KW c g 0 *
        butmanInnov P Θ (arNoiseNoInitSeq c V_init W) g 0 ω :=
  (butmanEstMean_ae_eq_kalmanExplicit c g h 0).mono fun ω hω ↦ by simp [hω]

/-- Recursive Kalman conditional-mean update
$\widehat{\Theta}_{k+1} = \widehat{\Theta}_k + \gamma_{k+1} I_{k+1}$ almost surely under
`IsARNoiseNoInit`. -/
theorem butmanEstMean_succ_ae_eq_noInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (k : ℕ) :
    butmanEstMean P Θ (arNoiseNoInitSeq c V_init W) g (k + 1) =ᵐ[P] fun ω ↦
      butmanEstMean P Θ (arNoiseNoInitSeq c V_init W) g k ω +
        kalmanGainRec KΘ KV₁ KW c g (k + 1) *
          butmanInnov P Θ (arNoiseNoInitSeq c V_init W) g (k + 1) ω := by
  filter_upwards [butmanEstMean_ae_eq_kalmanExplicit c g h (k + 1),
    butmanEstMean_ae_eq_kalmanExplicit c g h k,
    butmanInnov_ae_eq_kalmanExplicit c g h (k + 1)] with ω h1 h0 hI
  rw [h1, kalmanExplicitEst_succ, h0, hI, kalmanExplicitInnov_succ]

/-- Unconditional mean-square estimation error $\mathbb{E}[(\Theta - \widehat{\Theta}_k)^2] =
\Sigma_k$ (`mseRec`) under `IsARNoiseNoInit`. -/
theorem butmanMse_eq_noInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (k : ℕ) :
    ∫ ω, (Θ ω - butmanEstMean P Θ (arNoiseNoInitSeq c V_init W) g k ω) ^ 2 ∂P =
      mseRec KΘ KV₁ KW c g k := by
  have := h.isProbabilityMeasure
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨hKΘ, hKV₁, hKW, _⟩
  have hLE := kalmanExplicitErr_hasLaw c g h k
  have hMean : ∫ ω, (Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω) ∂P = 0 :=
    hLE.integral_eq.trans integral_id_gaussianReal
  have hIntEq : ∫ ω, (Θ ω - butmanEstMean P Θ (arNoiseNoInitSeq c V_init W) g k ω) ^ 2 ∂P =
      ∫ ω, (Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω) ^ 2 ∂P :=
    integral_congr_ae ((butmanEstMean_ae_eq_kalmanExplicit c g h k).mono fun ω hω ↦ by
      dsimp only; rw [hω])
  rw [hIntEq, ← variance_of_integral_eq_zero hLE.aemeasurable hMean, hLE.variance_eq,
    variance_id_gaussianReal, Real.coe_toNNReal _ (mseRec_nonneg hKΘ hKV₁ hKW k)]

/-- Conditional mean-square estimation error
$\mathbb{E}[(\Theta - \widehat{\Theta}_k)^2 \mid Y_0, \dots, Y_k] = \Sigma_k$ almost surely under
`IsARNoiseNoInit`. -/
theorem butmanCondMse_ae_eq_noInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (k : ℕ) :
    P[fun ω ↦ (Θ ω - butmanEstMean P Θ (arNoiseNoInitSeq c V_init W) g k ω) ^ 2 |
      prefixSigma (butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g) (k + 1)] =ᵐ[P]
      fun _ ↦ mseRec KΘ KV₁ KW c g k := by
  have := h.isProbabilityMeasure
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨hKΘ, hKV₁, hKW, hMΘ, hMV, hMW, _⟩
  have hMeasY := measurable_butman_all P g hMΘ (measurable_arNoiseNoInitSeq c hMV hMW)
  let E_exp : Ω → ℝ := fun ω ↦ Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω
  have hLE := kalmanExplicitErr_hasLaw c g h k
  have hSqInt : Integrable (fun ω ↦ E_exp ω ^ 2) P := hLE.hasGaussianLaw.memLp_two.integrable_sq
  have hf_ae : (fun ω ↦ (Θ ω - butmanEstMean P Θ (arNoiseNoInitSeq c V_init W) g k ω) ^ 2) =ᵐ[P]
      fun ω ↦ E_exp ω ^ 2 :=
    (butmanEstMean_ae_eq_kalmanExplicit c g h k).mono fun ω hω ↦ by dsimp only [E_exp]; rw [hω]
  have hSqMean : ∫ ω, E_exp ω ^ 2 ∂P = mseRec KΘ KV₁ KW c g k := by
    have hMean : ∫ ω, E_exp ω ∂P = 0 := hLE.integral_eq.trans integral_id_gaussianReal
    rw [← variance_of_integral_eq_zero hLE.aemeasurable hMean, hLE.variance_eq,
      variance_id_gaussianReal, Real.coe_toNNReal _ (mseRec_nonneg hKΘ hKV₁ hKW k)]
  let R : Ω → ℝ := fun ω ↦ E_exp ω ^ 2 - mseRec KΘ KV₁ KW c g k
  have hR_mean : ∫ ω, R ω ∂P = 0 := by
    change ∫ ω, (E_exp ω ^ 2 - mseRec KΘ KV₁ KW c g k) ∂P = 0
    rw [integral_sub hSqInt (integrable_const _), hSqMean]; simp [integral_const]
  have hR_indep : IndepFun R
      (prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) (k + 1)) P := by
    have hEq : R = (fun x : ℝ ↦ x ^ 2 - mseRec KΘ KV₁ KW c g k) ∘ E_exp := rfl
    rw [hEq]
    exact (indepFun_err_explicitOutputPrefix c g h k).comp
      ((measurable_id.pow_const 2).sub measurable_const) measurable_id
  exact condExp_prefixSigma_eq_of_indep (fun i _ ↦ hMeasY i)
    (fun i _ ↦ butmanOutput_ae_eq_kalmanExplicit c g h i) continuous_const
    (integrable_const _) (hSqInt.congr hf_ae.symm) (hSqInt.sub (integrable_const _))
    (hf_ae.mono fun ω hω ↦ by
      change (Θ ω - butmanEstMean P Θ (arNoiseNoInitSeq c V_init W) g k ω) ^ 2 =
        mseRec KΘ KV₁ KW c g k + (E_exp ω ^ 2 - mseRec KΘ KV₁ KW c g k)
      dsimp only at hω; rw [hω]; ring)
    hR_mean hR_indep

/-- Per-step transmit power $\mathbb{E}[X_k^2] = \kappa_k$ (`stepPowerRec`) of Butman's scheme
under `IsARNoiseNoInit`. -/
theorem butmanStepPower_eq_noInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (k : ℕ) :
    ∫ ω, (butmanInput P Θ (arNoiseNoInitSeq c V_init W) g k ω) ^ 2 ∂P =
      stepPowerRec KΘ KV₁ KW c g k := by
  have hIntEq : ∫ ω, (butmanInput P Θ (arNoiseNoInitSeq c V_init W) g k ω) ^ 2 ∂P =
      ∫ ω, (kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W k ω) ^ 2 ∂P :=
    integral_congr_ae ((butmanInput_ae_eq_kalmanExplicit c g h k).mono fun ω hω ↦ by
      dsimp only; rw [hω])
  rw [hIntEq, kalmanExplicitStepPower_eq c g h k]

/-- Finite-horizon average transmit power identity
$\frac{1}{n}\sum_{k=0}^{n-1} \mathbb{E}[X_k^2] = \frac{1}{n}\sum_{k=0}^{n-1} \kappa_k$ under
`IsARNoiseNoInit`. -/
theorem butmanAvgPower_eq_noInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (n : ℕ) :
    (1 / (n : ℝ)) *
        (∑ k ∈ Finset.range n, ∫ ω, (butmanInput P Θ (arNoiseNoInitSeq c V_init W) g k ω) ^ 2 ∂P) =
      (1 / (n : ℝ)) * ∑ k ∈ Finset.range n, stepPowerRec KΘ KV₁ KW c g k := by
  simp_rw [butmanStepPower_eq_noInit c g h]

/-! ### Channels with Fixed Deterministic Initial State $v_0$ (`IsARNoiseWithInit`) -/

/-- Any `IsARNoiseWithInit` channel model induces an `IsARNoiseNoInit` model with initial shock
$V_{\mathrm{init}} = W_0$ and variance $K_{V_1} = K_{W_0}$. -/
theorem IsARNoiseWithInit.isARNoiseNoInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ : ℝ} {KW : ℕ → ℝ} {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P KΘ KW Θ W) :
    IsARNoiseNoInit P KΘ (KW 0) KW Θ (W 0) W := by
  rw [isARNoiseWithInit_iff] at h
  rcases h with ⟨hKΘ, hKW, hMΘ, hMW, hLΘ, hLW, hIndep⟩
  have hShock : noInitShockFamily Θ (W 0) W = withInitShockFamily Θ W := by
    ext (_ | _ | k) ω <;> simp
  rw [isARNoiseNoInit_iff, hShock]
  exact ⟨hKΘ, hKW 0, fun k ↦ hKW (k + 1), hMΘ, hMW 0, fun k ↦ hMW (k + 1),
    hLΘ, hLW 0, fun k ↦ hLW (k + 1), hIndep⟩

/-- Deterministic drift $d_k$ propagated from the known initial noise state $v_0 \in \mathbb{R}$:
$d_0 = c_0 v_0$ and $d_{k+1} = c_{k+1} d_k$. -/
def arDetDrift (c : ℕ → ℝ) (v₀ : ℝ) : ℕ → ℝ
  | 0 => c 0 * v₀
  | k + 1 => c (k + 1) * arDetDrift c v₀ k
theorem arDetDrift_def (c : ℕ → ℝ) (v₀ : ℝ) :
    arDetDrift c v₀ = Nat.rec (c 0 * v₀) (fun k prev ↦ c (k + 1) * prev) := by
  ext k; induction k with | zero => rfl | succ k ih => simp [arDetDrift, ih]
@[simp, grind =] theorem arDetDrift_zero (c : ℕ → ℝ) (v₀ : ℝ) :
    arDetDrift c v₀ 0 = c 0 * v₀ := by rfl
@[simp, grind =] theorem arDetDrift_succ (c : ℕ → ℝ) (v₀ : ℝ) (k : ℕ) :
    arDetDrift c v₀ (k + 1) = c (k + 1) * arDetDrift c v₀ k := by rfl

/-- Decomposition of `arNoiseWithInitSeq c v₀ W` into the zero-initial-state autoregressive noise
`arNoiseNoInitSeq c (W 0) W` plus the deterministic drift `arDetDrift c v₀`. -/
theorem arNoiseWithInitSeq_eq_add_drift {Ω : Type*} (c : ℕ → ℝ) (v₀ : ℝ) (W : ℕ → Ω → ℝ)
    (k : ℕ) (ω : Ω) :
    arNoiseWithInitSeq c v₀ W k ω = arNoiseNoInitSeq c (W 0) W k ω + arDetDrift c v₀ k := by
  induction k with
  | zero => simp; ring
  | succ k ih => simp [ih]; ring

private theorem prefixSigma_eq_of_add_drift {Ω : Type*} {Y₁ Y₂ : ℕ → Ω → ℝ} {d : ℕ → ℝ} {m : ℕ}
    (hY : ∀ i < m, ∀ ω, Y₁ i ω = Y₂ i ω + d i) :
    prefixSigma Y₁ m = prefixSigma Y₂ m := by
  let e : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) := MeasurableEquiv.addRight fun i : Fin m ↦ d i.val
  have hEq : prefixTuple Y₁ m = e ∘ prefixTuple Y₂ m := by
    ext ω i; simp [e, hY i.val i.isLt ω]
  rw [prefixSigma_def, prefixSigma_def, hEq, ← MeasurableSpace.comap_comp,
    e.measurableEmbedding.comap_eq]

private theorem butman_withInit_eq_aux {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c g : ℕ → ℝ) (v₀ : ℝ) (Θ : Ω → ℝ) (W : ℕ → Ω → ℝ) :
    ∀ k : ℕ,
      butmanInput P Θ (arNoiseWithInitSeq c v₀ W) g k =
        butmanInput P Θ (arNoiseNoInitSeq c (W 0) W) g k ∧
      (∀ ω, butmanOutput P Θ (arNoiseWithInitSeq c v₀ W) g k ω =
        butmanOutput P Θ (arNoiseNoInitSeq c (W 0) W) g k ω + arDetDrift c v₀ k) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hX : butmanInput P Θ (arNoiseWithInitSeq c v₀ W) g k =
        butmanInput P Θ (arNoiseNoInitSeq c (W 0) W) g k := by
      cases k with
      | zero => ext ω; simp
      | succ m =>
        have hSig := prefixSigma_eq_of_add_drift fun i hi ↦ (ih i hi).2
        ext ω; simp [butmanEstMean_def, hSig]
    refine ⟨hX, fun ω ↦ ?_⟩
    simp [hX, arNoiseWithInitSeq_eq_add_drift]; ring

/-- Invariance of the Butman channel input $X_k$ under the deterministic initial noise state
$v_0$. -/
theorem butmanInput_withInit_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c g : ℕ → ℝ) (v₀ : ℝ) (Θ : Ω → ℝ) (W : ℕ → Ω → ℝ) (k : ℕ) :
    butmanInput P Θ (arNoiseWithInitSeq c v₀ W) g k =
      butmanInput P Θ (arNoiseNoInitSeq c (W 0) W) g k :=
  (butman_withInit_eq_aux P c g v₀ Θ W k).1

/-- Shift relation $Y_k = \widetilde{Y}_k + d_k$ between the Butman output with fixed initial
state $v_0$ and the zero-initial-state Butman output. -/
theorem butmanOutput_withInit_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c g : ℕ → ℝ) (v₀ : ℝ) (Θ : Ω → ℝ) (W : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    butmanOutput P Θ (arNoiseWithInitSeq c v₀ W) g k ω =
      butmanOutput P Θ (arNoiseNoInitSeq c (W 0) W) g k ω + arDetDrift c v₀ k :=
  (butman_withInit_eq_aux P c g v₀ Θ W k).2 ω

/-- Equality of generated output prefix $\sigma$-algebras between `arNoiseWithInitSeq c v₀ W` and
`arNoiseNoInitSeq c (W 0) W`. -/
theorem prefixSigma_butmanOutput_withInit_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c g : ℕ → ℝ) (v₀ : ℝ) (Θ : Ω → ℝ) (W : ℕ → Ω → ℝ) (k : ℕ) :
    prefixSigma (butmanOutput P Θ (arNoiseWithInitSeq c v₀ W) g) k =
      prefixSigma (butmanOutput P Θ (arNoiseNoInitSeq c (W 0) W) g) k :=
  prefixSigma_eq_of_add_drift fun i _ ↦ butmanOutput_withInit_eq P c g v₀ Θ W i

/-- Invariance of the conditional mean estimate $\widehat{\Theta}_k$ under the deterministic
initial noise state $v_0$. -/
theorem butmanEstMean_withInit_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (c g : ℕ → ℝ) (v₀ : ℝ) (Θ : Ω → ℝ) (W : ℕ → Ω → ℝ) (k : ℕ) :
    butmanEstMean P Θ (arNoiseWithInitSeq c v₀ W) g k =
      butmanEstMean P Θ (arNoiseNoInitSeq c (W 0) W) g k := by
  rw [butmanEstMean_def, butmanEstMean_def, prefixSigma_butmanOutput_withInit_eq]

/-- The explicit Butman sequences with deterministic drift form a genuine $n$-step causal linear
feedback coding strategy with known initial state $v_0$ (`IsCausalLinearFeedbackWithInit`). -/
theorem isCausalLinearFeedbackWithInit_kalmanExplicit (KΘ : ℝ) (KW c g : ℕ → ℝ) (v₀ : ℝ)
    {Ω : Type*} (Θ : Ω → ℝ) (W : ℕ → Ω → ℝ) (n : ℕ) :
    IsCausalLinearFeedbackWithInit v₀ Θ (arNoiseWithInitSeq c v₀ W) n
      (fun k ↦ kalmanExplicitInput KΘ (KW 0) KW c g Θ (W 0) W k.val)
      (fun k ω ↦ kalmanExplicitOutput KΘ (KW 0) KW c g Θ (W 0) W k.val ω +
        arDetDrift c v₀ k.val) := by
  have hLin : ∀ j, arDetDrift c v₀ j = arDetDrift c 1 j * v₀ := fun j ↦ by
    induction j with | zero => simp | succ j ih => simp [ih, mul_assoc]
  have hBase := isCausalLinearFeedback_kalmanExplicit KΘ (KW 0) KW c g Θ (W 0) W n
  rw [isCausalLinearFeedback_iff] at hBase
  rcases hBase with ⟨a, β, hX, hY⟩
  rw [isCausalLinearFeedbackWithInit_iff]
  refine ⟨fun k ↦ ∑ j : Fin k.val, -(β k j * arDetDrift c 1 j.val), a, β,
    fun k ω ↦ ?_, fun k ω ↦ ?_⟩
  · have hSum : (∑ j : Fin k.val, -(β k j * arDetDrift c 1 j.val) * v₀) +
        ∑ j : Fin k.val, β k j *
          (kalmanExplicitOutput KΘ (KW 0) KW c g Θ (W 0) W j.val ω + arDetDrift c v₀ j.val) =
        ∑ j : Fin k.val, β k j * kalmanExplicitOutput KΘ (KW 0) KW c g Θ (W 0) W j.val ω := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hLin]; ring
    rw [hX k ω, Finset.sum_mul]; linarith [hSum]
  · simp [arNoiseWithInitSeq_eq_add_drift, add_assoc]

/-- Centered output innovations process
$I_k = Y_k - \mathbb{E}[Y_k \mid Y_0, \dots, Y_{k-1}]$ for channels with a deterministic initial
state $v_0$. -/
noncomputable def butmanCenteredInnov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (g : ℕ → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  butmanOutput P Θ V g k ω - P[butmanOutput P Θ V g k | prefixSigma (butmanOutput P Θ V g) k] ω
theorem butmanCenteredInnov_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (g : ℕ → ℝ) :
    butmanCenteredInnov P Θ V g = fun k ω ↦
      butmanOutput P Θ V g k ω -
        P[butmanOutput P Θ V g k | prefixSigma (butmanOutput P Θ V g) k] ω := by rfl
@[simp, grind =] theorem butmanCenteredInnov_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (g : ℕ → ℝ) (k : ℕ) (ω : Ω) :
    butmanCenteredInnov P Θ V g k ω =
      butmanOutput P Θ V g k ω -
        P[butmanOutput P Θ V g k | prefixSigma (butmanOutput P Θ V g) k] ω := by rfl
@[simp, grind =] theorem butmanCenteredInnov_succ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Θ : Ω → ℝ) (V : ℕ → Ω → ℝ) (g : ℕ → ℝ) (k : ℕ) :
    butmanCenteredInnov P Θ V g (k + 1) = butmanInnov P Θ V g (k + 1) := by
  ext ω; simp

/-- Almost-sure equality between `butmanCenteredInnov` for `arNoiseWithInitSeq c v₀ W` and
`butmanInnov` for `arNoiseNoInitSeq c (W 0) W` under `IsARNoiseWithInit`. -/
theorem butmanCenteredInnov_withInit_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P KΘ KW Θ W) (k : ℕ) :
    butmanCenteredInnov P Θ (arNoiseWithInitSeq c v₀ W) g k =ᵐ[P]
      butmanInnov P Θ (arNoiseNoInitSeq c (W 0) W) g k := by
  have := h.isProbabilityMeasure
  have hNo := h.isARNoiseNoInit
  cases k with
  | zero =>
    have hL0 := butmanInnov_hasLaw_noInit c g hNo 0
    have hMean0 : ∫ ω, butmanOutput P Θ (arNoiseNoInitSeq c (W 0) W) g 0 ω ∂P = 0 := by
      simpa using hL0.integral_eq.trans integral_id_gaussianReal
    have hInt0 : Integrable (butmanOutput P Θ (arNoiseNoInitSeq c (W 0) W) g 0) P := by
      simpa using hL0.hasGaussianLaw.integrable
    have hEq0 : butmanOutput P Θ (arNoiseWithInitSeq c v₀ W) g 0 =
        fun ω ↦ butmanOutput P Θ (arNoiseNoInitSeq c (W 0) W) g 0 ω + arDetDrift c v₀ 0 :=
      funext (butmanOutput_withInit_eq P c g v₀ Θ W 0)
    have hIntSum : ∫ ω, butmanOutput P Θ (arNoiseWithInitSeq c v₀ W) g 0 ω ∂P =
        arDetDrift c v₀ 0 := by
      rw [hEq0, integral_add hInt0 (integrable_const _), hMean0, zero_add]
      simp [integral_const]
    refine .of_forall fun ω ↦ ?_
    rw [butmanCenteredInnov_apply, prefixSigma_zero, condExp_bot, hIntSum,
      butmanOutput_withInit_eq, butmanInnov_zero]
    ring
  | succ k =>
    have h1 := hNo; rw [isARNoiseNoInit_iff] at h1
    rcases h1 with ⟨_, _, _, hMΘ, hMV, hMW, _⟩
    have hMeasY := measurable_butman_all P g hMΘ (measurable_arNoiseNoInitSeq c hMV hMW)
    have hm : prefixSigma (butmanOutput P Θ (arNoiseNoInitSeq c (W 0) W) g) (k + 1) ≤
        ‹MeasurableSpace Ω› :=
      prefixSigma_le fun i _ ↦ hMeasY i
    have hIntY : Integrable (butmanOutput P Θ (arNoiseNoInitSeq c (W 0) W) g (k + 1)) P :=
      ((kalmanExplicitOutput_memLp_two c g hNo (k + 1)).integrable one_le_two).congr
        (butmanOutput_ae_eq_kalmanExplicit c g hNo (k + 1)).symm
    have hEqY : butmanOutput P Θ (arNoiseWithInitSeq c v₀ W) g (k + 1) =
        butmanOutput P Θ (arNoiseNoInitSeq c (W 0) W) g (k + 1) +
          fun _ ↦ arDetDrift c v₀ (k + 1) :=
      funext (butmanOutput_withInit_eq P c g v₀ Θ W (k + 1))
    have hCond := condExp_add hIntY (integrable_const (arDetDrift c v₀ (k + 1)))
      (prefixSigma (butmanOutput P Θ (arNoiseNoInitSeq c (W 0) W) g) (k + 1))
    rw [condExp_const hm] at hCond
    refine hCond.mono fun ω hω ↦ ?_
    rw [butmanCenteredInnov_apply, prefixSigma_butmanOutput_withInit_eq, hEqY]
    dsimp only [Pi.add_apply] at hω ⊢
    rw [hω, butmanInnov_succ]; ring

/-- Marginal Gaussian law $\mathcal{N}(0, K_{I_k})$ of the centered innovations under
`IsARNoiseWithInit` (with $K_{V_1} = K_{W_0}$). -/
theorem butmanCenteredInnov_hasLaw_withInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P KΘ KW Θ W) (k : ℕ) :
    HasLaw (butmanCenteredInnov P Θ (arNoiseWithInitSeq c v₀ W) g k)
      (gaussianReal 0 (innovVarRec KΘ (KW 0) KW c g k).toNNReal) P :=
  (butmanInnov_hasLaw_noInit c g h.isARNoiseNoInit k).congr
    (butmanCenteredInnov_withInit_ae_eq c g v₀ h k)

/-- Mutual independence of the centered innovations $(I_0, \dots, I_{n-1})$ under
`IsARNoiseWithInit`. -/
theorem butmanCenteredInnov_iIndepFun_withInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P KΘ KW Θ W) (n : ℕ) :
    iIndepFun
      (fun j : Fin n ↦ butmanCenteredInnov P Θ (arNoiseWithInitSeq c v₀ W) g j.val) P :=
  (butmanInnov_iIndepFun_noInit c g h.isARNoiseNoInit n).congr fun j ↦
    (butmanCenteredInnov_withInit_ae_eq c g v₀ h j.val).symm

/-- Initial Kalman conditional-mean formula
$\widehat{\Theta}_0 = \frac{g_0 K_\Theta}{g_0^2 K_\Theta + K_{W_0}} I_0$ almost surely under
`IsARNoiseWithInit`. -/
theorem butmanEstMean_zero_ae_eq_withInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P KΘ KW Θ W) :
    butmanEstMean P Θ (arNoiseWithInitSeq c v₀ W) g 0 =ᵐ[P]
      fun ω ↦ kalmanGainRec KΘ (KW 0) KW c g 0 *
        butmanCenteredInnov P Θ (arNoiseWithInitSeq c v₀ W) g 0 ω := by
  rw [butmanEstMean_withInit_eq]
  filter_upwards [butmanEstMean_zero_ae_eq_noInit c g h.isARNoiseNoInit,
    butmanCenteredInnov_withInit_ae_eq c g v₀ h 0] with ω hE hI
  rw [hE, hI]

/-- Recursive Kalman conditional-mean update
$\widehat{\Theta}_{k+1} = \widehat{\Theta}_k + \gamma_{k+1} I_{k+1}$ almost surely under
`IsARNoiseWithInit`. -/
theorem butmanEstMean_succ_ae_eq_withInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P KΘ KW Θ W) (k : ℕ) :
    butmanEstMean P Θ (arNoiseWithInitSeq c v₀ W) g (k + 1) =ᵐ[P] fun ω ↦
      butmanEstMean P Θ (arNoiseWithInitSeq c v₀ W) g k ω +
        kalmanGainRec KΘ (KW 0) KW c g (k + 1) *
          butmanCenteredInnov P Θ (arNoiseWithInitSeq c v₀ W) g (k + 1) ω := by
  rw [butmanEstMean_withInit_eq, butmanEstMean_withInit_eq]
  filter_upwards [butmanEstMean_succ_ae_eq_noInit c g h.isARNoiseNoInit k,
    butmanCenteredInnov_withInit_ae_eq c g v₀ h (k + 1)] with ω hE hI
  rw [hE, hI]

/-- Unconditional mean-square estimation error $\mathbb{E}[(\Theta - \widehat{\Theta}_k)^2] =
\Sigma_k$ under `IsARNoiseWithInit` (with $K_{V_1} = K_{W_0}$). -/
theorem butmanMse_eq_withInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P KΘ KW Θ W) (k : ℕ) :
    ∫ ω, (Θ ω - butmanEstMean P Θ (arNoiseWithInitSeq c v₀ W) g k ω) ^ 2 ∂P =
      mseRec KΘ (KW 0) KW c g k := by
  simp_rw [butmanEstMean_withInit_eq]
  exact butmanMse_eq_noInit c g h.isARNoiseNoInit k

/-- Conditional mean-square estimation error
$\mathbb{E}[(\Theta - \widehat{\Theta}_k)^2 \mid Y_0, \dots, Y_k] = \Sigma_k$ almost surely under
`IsARNoiseWithInit`. -/
theorem butmanCondMse_ae_eq_withInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P KΘ KW Θ W) (k : ℕ) :
    P[fun ω ↦ (Θ ω - butmanEstMean P Θ (arNoiseWithInitSeq c v₀ W) g k ω) ^ 2 |
      prefixSigma (butmanOutput P Θ (arNoiseWithInitSeq c v₀ W) g) (k + 1)] =ᵐ[P]
      fun _ ↦ mseRec KΘ (KW 0) KW c g k := by
  simp_rw [butmanEstMean_withInit_eq, prefixSigma_butmanOutput_withInit_eq]
  exact butmanCondMse_ae_eq_noInit c g h.isARNoiseNoInit k

/-- Per-step transmit power $\mathbb{E}[X_k^2] = \kappa_k$ of Butman's scheme under
`IsARNoiseWithInit` (with $K_{V_1} = K_{W_0}$). -/
theorem butmanStepPower_eq_withInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P KΘ KW Θ W) (k : ℕ) :
    ∫ ω, (butmanInput P Θ (arNoiseWithInitSeq c v₀ W) g k ω) ^ 2 ∂P =
      stepPowerRec KΘ (KW 0) KW c g k := by
  simp_rw [butmanInput_withInit_eq]
  exact butmanStepPower_eq_noInit c g h.isARNoiseNoInit k

end Papers.arxiv_2106_08610
