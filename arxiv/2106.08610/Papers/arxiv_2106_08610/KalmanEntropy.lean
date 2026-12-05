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

public import Papers.arxiv_2106_08610.KalmanInnovations
public import Papers.arxiv_2106_08610.ButmanReductions
public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Kernel.Randomization
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Moments.Variance

/-!
# Mutual Information and Differential Entropy Decompositions for Butman's Scheme

This module proves the closed-form mutual information formulas and differential entropy
decompositions of Theorem 2.1(a) and Corollary 2.1(a) (together with Remark 1.1) in
`arXiv:2106.08610v1` for Butman's linear feedback coding scheme on time-varying autoregressive
Gaussian channels both without initial state (`IsARNoiseNoInit`) and with a fixed deterministic
initial noise state $v_0$ (`IsARNoiseWithInit`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_08610.butmanMutualInfoFormula_nonneg`: nonnegativity of the closed-form
  mutual information expression under positive message and noise variances.
* `Papers.arxiv_2106_08610.mutualInfoRV_kalmanExplicitOutput`,
  `mutualInfoRV_butmanOutput_noInit`, `mutualInfoRV_butmanOutput_noInit_ne_top`,
  `toReal_mutualInfoRV_butmanOutput_noInit`, `toReal_mutualInfoRV_butmanOutput_ratio_noInit`:
  exact evaluation of $I(\Theta; Y^n)$ for both the explicit Kalman filter and the
  conditional-expectation Butman scheme without initial state.
* `Papers.arxiv_2106_08610.det_innovToOutputCLE`, `arNoiseCLE`, `det_arNoiseCLE`:
  unit-determinant causal continuous linear equivalences for the innovations-to-outputs and
  shocks-to-noise transformations.
* `Papers.arxiv_2106_08610.relDiffEntropy_butmanOutput_noInit`,
  `relDiffEntropy_butmanOutput_noInit_eq_log`, `relDiffEntropy_arNoiseNoInit_succ`,
  `relDiffEntropy_arNoiseNoInit`, `mutualInfoRV_eq_diffEntropy_sub_noInit`,
  `mutualInfoRV_eq_sum_diffEntropy_innov_sub_noInit`: joint differential entropy of $Y^n$ and
  $V^n$ and the differential entropy decomposition
  $I(\Theta; Y^n) = H(Y^n) - H(V^n) = \sum_{t=1}^n H(I_t) - H(V_1) - \sum_{t=2}^n H(W_t)$.
* `Papers.arxiv_2106_08610.mutualInfoRV_butmanOutput_withInit`,
  `mutualInfoRV_butmanOutput_withInit_ne_top`, `toReal_mutualInfoRV_butmanOutput_withInit`,
  `toReal_mutualInfoRV_butmanOutput_ratio_withInit`,
  `mutualInfoRV_butmanOutput_withInit_eq_noInit`, `mutualInfoRV_butmanOutput_withInit_eq_of_v₀`,
  `relDiffEntropy_butmanOutput_withInit`, `relDiffEntropy_arNoiseWithInit`,
  `mutualInfoRV_eq_diffEntropy_sub_withInit`,
  `mutualInfoRV_eq_sum_diffEntropy_innov_sub_withInit`: invariance under fixed deterministic
  initial state $v_0$ and corresponding differential entropy decomposition
  $I(\Theta; Y^n \mid v_0) = H(Y^n \mid v_0) - H(V^n \mid v_0) = \sum_{t=1}^n H(I_t \mid v_0) -
  \sum_{t=1}^n H(W_t)$.

## Source correspondence

* `arXiv:2106.08610v1`, Section I-A (Remark 1.1, L386--388) and Section II, Theorem 2.1(a)
  (`\label{thm_batman_gen}`, `\label{inn_b_9}`--`\label{inn_b_11}`, L1026--1032, proof L1072)
  and Corollary 2.1(a) (`\label{cor_batman_gen_a}`, L1093--1115).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_08610

/-! ### Measurability, Second-Moment, and Nonnegativity Helpers -/

private theorem measurable_arNoiseNoInitSeq {Ω : Type*} [MeasurableSpace Ω] (c : ℕ → ℝ)
    {V_init : Ω → ℝ} {W : ℕ → Ω → ℝ} (hV : Measurable V_init)
    (hW : ∀ k, Measurable (W (k + 1))) : ∀ k, Measurable (arNoiseNoInitSeq c V_init W k)
  | 0 => by simpa using hV
  | k + 1 => by
    rw [show arNoiseNoInitSeq c V_init W (k + 1) =
      fun ω ↦ c (k + 1) * arNoiseNoInitSeq c V_init W k ω + W (k + 1) ω from
      funext fun ω ↦ arNoiseNoInitSeq_succ c V_init W k ω]
    exact ((measurable_arNoiseNoInitSeq c hV hW k).const_mul _).add (hW k)

private theorem measurable_kalmanExplicit_all {Ω : Type*} [MeasurableSpace Ω]
    {KΘ KV₁ : ℝ} {KW c g : ℕ → ℝ} {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (hΘ : Measurable Θ) (hV : Measurable V_init) (hW : ∀ k, Measurable (W (k + 1))) :
    (∀ k, Measurable (kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k)) ∧
    (∀ k, Measurable (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W k)) := by
  have hEst : ∀ k, Measurable (kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k) := by
    intro k; induction k with
    | zero =>
      rw [show kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W 0 =
        fun ω ↦ kalmanGainRec KΘ KV₁ KW c g 0 * (g 0 * Θ ω + V_init ω) from
        funext fun ω ↦ by simp]
      exact ((hΘ.const_mul _).add hV).const_mul _
    | succ k ih =>
      rw [show kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W (k + 1) =
        fun ω ↦ kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω +
          kalmanGainRec KΘ KV₁ KW c g (k + 1) *
            ((g (k + 1) - c (k + 1) * g k) *
              (Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω) + W (k + 1) ω) from
        funext fun ω ↦ by simp]
      exact ih.add ((((hΘ.sub ih).const_mul _).add (hW k)).const_mul _)
  refine ⟨hEst, fun k ↦ ?_⟩
  rw [kalmanExplicitOutput_def]
  have hIn : Measurable (kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W k) := by
    cases k with
    | zero =>
      rw [show kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W 0 = fun ω ↦ g 0 * Θ ω from
        funext fun ω ↦ by simp]
      exact hΘ.const_mul _
    | succ m =>
      rw [show kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W (m + 1) =
        fun ω ↦ g (m + 1) * (Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W m ω) from
        funext fun ω ↦ by simp]
      exact (hΘ.sub (hEst m)).const_mul _
  exact hIn.add (measurable_arNoiseNoInitSeq c hV hW k)

private theorem measurable_butmanOutput_all {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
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

private theorem kalmanExplicitEst_integral_sq_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (m : ℕ) :
    ∫ ω, (kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W m ω) ^ 2 ∂P =
      KΘ - mseRec KΘ KV₁ KW c g m := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨hKΘ, _, _, _, _, _, hLΘ, _⟩
  let E : Ω → ℝ := fun ω ↦ Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W m ω
  let Est : Ω → ℝ := kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W m
  have hLE := kalmanExplicitErr_hasLaw c g h m
  have hMemΘ : MemLp Θ 2 P := hLΘ.hasGaussianLaw.memLp_two
  have hMemE : MemLp E 2 P := hLE.hasGaussianLaw.memLp_two
  have hEstSub : Est = fun ω ↦ Θ ω - E ω := funext fun ω ↦ by simp [E, Est]
  have hMemEst : MemLp Est 2 P := by rw [hEstSub]; exact hMemΘ.sub hMemE
  have hEst_eq : Est = kalmanEstCLM KΘ KV₁ KW c g m ∘
      prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) (m + 1) :=
    funext fun ω ↦ (kalmanEstCLM_prefixTuple KΘ KV₁ KW c g Θ V_init W m ω).symm
  have hInd : IndepFun E Est P := by
    rw [hEst_eq]
    exact (indepFun_err_explicitOutputPrefix c g h m).comp measurable_id
      (kalmanEstCLM KΘ KV₁ KW c g m).continuous.measurable
  have hCov : cov[E, Est; P] = 0 := hInd.covariance_eq_zero hMemE hMemEst
  have hSum : E + Est = Θ := funext fun ω ↦ by simp [E, Est]
  have hVarSum : Var[Θ; P] = Var[E; P] + Var[Est; P] := by
    rw [← hSum, variance_add hMemE hMemEst, hCov]; ring
  have hMeanΘ : ∫ ω, Θ ω ∂P = 0 := hLΘ.integral_eq.trans integral_id_gaussianReal
  have hMeanE : ∫ ω, E ω ∂P = 0 := hLE.integral_eq.trans integral_id_gaussianReal
  have hMeanEst : ∫ ω, Est ω ∂P = 0 := by
    rw [hEstSub, integral_sub (hMemΘ.integrable one_le_two) (hMemE.integrable one_le_two),
      hMeanΘ, hMeanE, sub_zero]
  have hVarΘ : Var[Θ; P] = KΘ := by
    rw [hLΘ.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal KΘ hKΘ.le]
  have hVarE : Var[E; P] = mseRec KΘ KV₁ KW c g m := (kalmanExplicit_moments c g h m).1
  have hVarEst : Var[Est; P] = ∫ ω, Est ω ^ 2 ∂P :=
    variance_of_integral_eq_zero hMemEst.aemeasurable hMeanEst
  linarith

/-- Nonnegativity of `butmanMutualInfoFormula` under positive message and noise variances. -/
theorem butmanMutualInfoFormula_nonneg {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ)
    (hKΘ : 0 < KΘ) (hKV₁ : 0 < KV₁) (hKW : ∀ k, 0 < KW (k + 1)) (n : ℕ) :
    0 ≤ butmanMutualInfoFormula KΘ KV₁ KW c g n := by
  cases n with
  | zero => rw [butmanMutualInfoFormula_zero]
  | succ m =>
    rw [butmanMutualInfoFormula_eq_half_log_div_mseRec hKΘ hKV₁ hKW m]
    exact mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div (mseRec_pos hKΘ hKV₁ hKW m)).mpr
      (mseRec_le hKΘ hKV₁ hKW m)))

/-! ### Mutual Information of Butman's Scheme without Initial State (`IsARNoiseNoInit`) -/

/-- Closed-form mutual information $I(\Theta; \widetilde{Y}^n)$ of the explicit linear Kalman
filter output prefix under `IsARNoiseNoInit`. -/
theorem mutualInfoRV_kalmanExplicitOutput {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (n : ℕ) :
    mutualInfoRV Θ (prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) n) P =
      ENNReal.ofReal (butmanMutualInfoFormula KΘ KV₁ KW c g n) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨hKΘ, hKV₁, hKW, hMΘ, hMV, hMW, hLΘ, _⟩
  cases n with
  | zero =>
    have hConst : prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) 0 =
        fun _ ↦ Fin.elim0 := by
      ext ω i; exact Fin.elim0 i
    rw [hConst, butmanMutualInfoFormula_zero, ENNReal.ofReal_zero]
    exact (mutualInfoRV_eq_zero_iff_indepFun hMΘ.aemeasurable
      measurable_const.aemeasurable).mpr (indepFun_const_right Θ Fin.elim0)
  | succ m =>
    have hMeasOut := (measurable_kalmanExplicit_all (KΘ := KΘ) (KV₁ := KV₁) (KW := KW)
      (c := c) (g := g) hMΘ hMV hMW).2
    let Y : Ω → (Fin (m + 1) → ℝ) :=
      prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) (m + 1)
    let L : (Fin (m + 1) → ℝ) →L[ℝ] ℝ := kalmanEstCLM KΘ KV₁ KW c g m
    let E : Ω → ℝ := fun ω ↦ Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W m ω
    let v_err : ℝ≥0 := (mseRec KΘ KV₁ KW c g m).toNNReal
    let v_Θ : ℝ≥0 := KΘ.toNNReal
    have hv_err : v_err ≠ 0 := (Real.toNNReal_pos.mpr (mseRec_pos hKΘ hKV₁ hKW m)).ne'
    have hv_Θ : v_Θ ≠ 0 := (Real.toNNReal_pos.mpr hKΘ).ne'
    have hMY : Measurable Y :=
      measurable_pi_iff.mpr fun i ↦ by simpa only [Y, prefixTuple_apply] using hMeasOut i.val
    have hLE := kalmanExplicitErr_hasLaw c g h m
    have hIndYE : IndepFun Y E P := (indepFun_err_explicitOutputPrefix c g h m).symm
    let κ : Kernel (Fin (m + 1) → ℝ) ℝ :=
      ((Kernel.deterministic L L.measurable) ×ₖ
        (Kernel.const (Fin (m + 1) → ℝ) (gaussianReal 0 v_err))).map
        (fun p : ℝ × ℝ ↦ p.1 + p.2)
    have hκ_apply : ∀ y : Fin (m + 1) → ℝ, κ y = gaussianReal (L y) v_err := by
      intro y
      rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.deterministic_apply,
        Kernel.const_apply, Measure.dirac_prod,
        Measure.map_map (by fun_prop) measurable_prodMk_left]
      simpa only [Function.comp_def, zero_add] using
        gaussianReal_map_const_add (μ := 0) (v := v_err) (L y)
    have hJoint : P.map (fun ω ↦ (Y ω, Θ ω)) = (P.map Y) ⊗ₘ κ := by
      have hEq : (fun ω ↦ (Y ω, Θ ω)) = fun ω ↦ (Y ω, L (Y ω) + E ω) := by
        ext ω <;> [rfl; (dsimp only [Y, L, E]; rw [kalmanEstCLM_prefixTuple]; ring)]
      rw [hEq]
      exact hIndYE.map_prodMk_eq_compProd_of_map hMY.aemeasurable hLE κ
        (fun y e ↦ L y + e) ((L.continuous.comp continuous_fst).add continuous_snd).measurable
        (fun y ↦ by
          rw [hκ_apply y]
          simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := v_err) (L y))
    have hProd : (P.map Y).prod (gaussianReal 0 v_Θ) =
        (P.map Y) ⊗ₘ Kernel.const (Fin (m + 1) → ℝ) (gaussianReal 0 v_Θ) :=
      Measure.compProd_const.symm
    have hMI : mutualInfoRV Θ Y P =
        ∫⁻ y, klDiv (gaussianReal (L y) v_err) (gaussianReal 0 v_Θ) ∂(P.map Y) := by
      rw [mutualInfoRV_comm hMΘ.aemeasurable hMY.aemeasurable, mutualInfoRV_def, mutualInfo_def,
        Measure.fst_map_prodMk hMY hMΘ, Measure.snd_map_prodMk hMY hMΘ, hLΘ.map_eq,
        hJoint, hProd, TauCeti.klDiv_compProd_right]
      exact lintegral_congr fun y ↦ by rw [hκ_apply y, Kernel.const_apply]
    let φ : (Fin (m + 1) → ℝ) → ℝ := fun y ↦
      2⁻¹ * (Real.log (KΘ / mseRec KΘ KV₁ KW c g m) +
        (mseRec KΘ KV₁ KW c g m + (L y) ^ 2) / KΘ - 1)
    have hφ_eq : ∀ y, klDiv (gaussianReal (L y) v_err) (gaussianReal 0 v_Θ) =
        ENNReal.ofReal (φ y) := by
      intro y
      rw [klDiv_gaussianReal (L y) 0 hv_err hv_Θ]
      simp [φ, v_err, v_Θ, Real.coe_toNNReal _ (mseRec_nonneg hKΘ hKV₁ hKW m),
        Real.coe_toNNReal _ hKΘ.le]
    have hφ_nn : ∀ y, 0 ≤ φ y := by
      intro y
      have htr : φ y = (klDiv (gaussianReal (L y) v_err) (gaussianReal 0 v_Θ)).toReal := by
        rw [toReal_klDiv_gaussianReal (L y) 0 hv_err hv_Θ]
        simp [φ, v_err, v_Θ, Real.coe_toNNReal _ (mseRec_nonneg hKΘ hKV₁ hKW m),
          Real.coe_toNNReal _ hKΘ.le]
      rw [htr]; exact ENNReal.toReal_nonneg
    have hφ_cont : Continuous φ := by
      unfold φ; fun_prop
    have hSqIntP : Integrable (fun ω ↦ (L (Y ω)) ^ 2) P := by
      have hEq : (fun ω ↦ (L (Y ω)) ^ 2) = fun ω ↦ (Θ - E) ω ^ 2 :=
        funext fun ω ↦ by
          dsimp only [L, Y, E, Pi.sub_apply]; rw [kalmanEstCLM_prefixTuple]; ring
      rw [hEq]
      exact (hLΘ.hasGaussianLaw.memLp_two.sub hLE.hasGaussianLaw.memLp_two).integrable_sq
    have hφ_intP : Integrable (φ ∘ Y) P := by
      have hEq : (φ ∘ Y) = fun ω ↦
          2⁻¹ * (Real.log (KΘ / mseRec KΘ KV₁ KW c g m) +
            mseRec KΘ KV₁ KW c g m / KΘ - 1) +
            (2⁻¹ / KΘ) * (L (Y ω)) ^ 2 := by
        ext ω; dsimp only [Function.comp_apply, φ]; ring
      rw [hEq]
      exact (integrable_const _).add (hSqIntP.const_mul _)
    have hφ_int : Integrable φ (P.map Y) :=
      (integrable_map_measure hφ_cont.aestronglyMeasurable hMY.aemeasurable).mpr hφ_intP
    have hSqIntY : Integrable (fun y : Fin (m + 1) → ℝ ↦ (L y) ^ 2) (P.map Y) :=
      (integrable_map_measure (by fun_prop) hMY.aemeasurable).mpr hSqIntP
    have hIntSq : ∫ y, (L y) ^ 2 ∂(P.map Y) = KΘ - mseRec KΘ KV₁ KW c g m := by
      rw [integral_map hMY.aemeasurable (by fun_prop)]
      have hEq : (fun ω ↦ (L (Y ω)) ^ 2) =
          fun ω ↦ (kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W m ω) ^ 2 :=
        funext fun ω ↦ by dsimp only [L, Y]; rw [kalmanEstCLM_prefixTuple]
      rw [hEq, kalmanExplicitEst_integral_sq_eq c g h m]
    have hIntφ : ∫ y, φ y ∂(P.map Y) = butmanMutualInfoFormula KΘ KV₁ KW c g (m + 1) := by
      have hEq : φ = fun y ↦
          2⁻¹ * (Real.log (KΘ / mseRec KΘ KV₁ KW c g m) +
            mseRec KΘ KV₁ KW c g m / KΘ - 1) +
            (2⁻¹ / KΘ) * (L y) ^ 2 := by
        ext y; dsimp only [φ]; ring
      rw [hEq, integral_add (integrable_const _) (hSqIntY.const_mul _), integral_const,
        integral_const_mul, probReal_univ, one_smul, hIntSq,
        butmanMutualInfoFormula_eq_half_log_div_mseRec hKΘ hKV₁ hKW m]
      have hKΘ_ne : KΘ ≠ 0 := hKΘ.ne'
      field_simp; ring
    rw [hMI]
    simp_rw [hφ_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal hφ_int (.of_forall hφ_nn), hIntφ]

/-- Closed-form mutual information $I(\Theta; Y^n)$ of the conditional-expectation Butman
scheme without initial state under `IsARNoiseNoInit` (Theorem 2.1(a), eq. `inn_b_11_a`). -/
theorem mutualInfoRV_butmanOutput_noInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (n : ℕ) :
    mutualInfoRV Θ (prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g) n) P =
      ENNReal.ofReal (butmanMutualInfoFormula KΘ KV₁ KW c g n) := by
  have hAll : ∀ᵐ ω ∂P, ∀ i : Fin n,
      butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g i.val ω =
        kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W i.val ω :=
    ae_all_iff.mpr fun i ↦ butmanOutput_ae_eq_kalmanExplicit c g h i.val
  have hPairAe :
      (fun ω ↦ (Θ ω, prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g) n ω))
      =ᵐ[P] fun ω ↦ (Θ ω, prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) n ω) :=
    hAll.mono fun ω hω ↦ Prod.ext rfl (funext fun i ↦ by simp only [prefixTuple_apply, hω i])
  have hMapEq :
      P.map (fun ω ↦ (Θ ω, prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g) n ω)) =
      P.map (fun ω ↦ (Θ ω, prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) n ω)) :=
    Measure.map_congr hPairAe
  rw [mutualInfoRV_def, hMapEq, ← mutualInfoRV_def]
  exact mutualInfoRV_kalmanExplicitOutput c g h n

/-- Finiteness of the mutual information $I(\Theta; Y^n) < \infty$ under `IsARNoiseNoInit`. -/
theorem mutualInfoRV_butmanOutput_noInit_ne_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (n : ℕ) :
    mutualInfoRV Θ (prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g) n) P ≠ ∞ := by
  rw [mutualInfoRV_butmanOutput_noInit c g h n]
  exact ENNReal.ofReal_ne_top

/-- Real-valued mutual information $I(\Theta; Y^n)$ of Butman's scheme without initial state
under `IsARNoiseNoInit`. -/
theorem toReal_mutualInfoRV_butmanOutput_noInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (n : ℕ) :
    (mutualInfoRV Θ (prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g) n) P).toReal =
      butmanMutualInfoFormula KΘ KV₁ KW c g n := by
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨hKΘ, hKV₁, hKW, _⟩
  rw [mutualInfoRV_butmanOutput_noInit c g h n,
    ENNReal.toReal_ofReal (butmanMutualInfoFormula_nonneg c g hKΘ hKV₁ hKW n)]

/-- Step-power / gain-ratio form of the $(n+1)$-step mutual information $I(\Theta; Y^{n+1})$
under `IsARNoiseNoInit` when $g_{k+1} \ne 0$ for all $k < n$ (Theorem 2.1(a), eq. `inn_b_11`). -/
theorem toReal_mutualInfoRV_butmanOutput_ratio_noInit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ}
    {W : ℕ → Ω → ℝ} (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (n : ℕ)
    (hg : ∀ k < n, g (k + 1) ≠ 0) :
    (mutualInfoRV Θ
      (prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g) (n + 1)) P).toReal =
      2⁻¹ * Real.log ((stepPowerRec KΘ KV₁ KW c g 0 + KV₁) / KV₁) +
        2⁻¹ * ∑ k ∈ Finset.range n,
          Real.log (((1 - c (k + 1) * (g k / g (k + 1))) ^ 2 *
            stepPowerRec KΘ KV₁ KW c g (k + 1) + KW (k + 1)) / KW (k + 1)) := by
  rw [toReal_mutualInfoRV_butmanOutput_noInit c g h (n + 1),
    butmanMutualInfoFormula_eq_stepPowerRec KΘ KV₁ KW c g hg]

/-! ### Unit-Lower-Triangular Transformations and Differential Entropy Decomposition -/

private theorem det_eq_one_of_unitLowerTriangular {n : ℕ} (f : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (hLower : ∀ (u : Fin n → ℝ) (i : Fin n), (∀ j ≤ i, u j = 0) → f u i = 0)
    (hDiag : ∀ i : Fin n, f (Pi.single i 1) i = 1) :
    LinearMap.det f = 1 := by
  have hTri : (LinearMap.toMatrix' f).IsLowerTriangular := by
    intro i j hij
    rw [LinearMap.toMatrix'_apply]
    refine hLower (Pi.single j 1) i fun k hki ↦ ?_
    exact Pi.single_eq_of_ne (ne_of_lt (lt_of_le_of_lt hki hij)) 1
  rw [← LinearMap.det_toMatrix' f, Matrix.det_of_isLowerTriangular (LinearMap.toMatrix' f) hTri]
  exact Finset.prod_eq_one fun i _ ↦ by rw [LinearMap.toMatrix'_apply, hDiag i]

private theorem relDiffEntropy_map_measurableEquiv_of_map_eq {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {m : Measure X} {m' : Measure Y}
    {μ : Measure X} [SigmaFinite m] [IsProbabilityMeasure μ]
    (e : X ≃ᵐ Y) (hm : m.map e = m') :
    relDiffEntropy m' (μ.map e) = relDiffEntropy m μ := by
  have := e.measurableEmbedding.sigmaFinite_map (μ := m)
  have := e.measurableEmbedding.sigmaFinite_map (μ := μ)
  have hboltz : TauCeti.boltzmannEntropy (m.map e) (μ.map e) = TauCeti.boltzmannEntropy m μ := by
    by_cases hac : μ ≪ m
    · rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous
          (e.measurableEmbedding.absolutelyContinuous_map hac),
        TauCeti.boltzmannEntropy_of_absolutelyContinuous hac,
        TauCeti.potentialEnergy_map (by fun_prop) e.measurable.aemeasurable]
      exact TauCeti.potentialEnergy_congr_ae
        ((e.measurableEmbedding.rnDeriv_map μ m).mono fun x hx ↦ by simp [hx])
    · have hac' : ¬ μ.map e ≪ m.map e := fun h ↦ hac fun s hs ↦ by
        have hμs := h (by rw [e.measurableEmbedding.map_apply,
          e.measurableEmbedding.injective.preimage_image]; exact hs)
        rwa [e.measurableEmbedding.map_apply,
          e.measurableEmbedding.injective.preimage_image] at hμs
      rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac',
        TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac]
  rw [relDiffEntropy_def, relDiffEntropy_def, ← hm, hboltz]

private theorem relDiffEntropy_map_cle_of_det_one {n : ℕ}
    (e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) (hdet : LinearMap.det e.toLinearMap = 1)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] :
    relDiffEntropy (volume : Measure (Fin n → ℝ)) (μ.map e) =
      relDiffEntropy (volume : Measure (Fin n → ℝ)) μ := by
  have hm : (volume : Measure (Fin n → ℝ)).map e.toHomeomorph.toMeasurableEquiv = volume := by
    change Measure.map e.toLinearMap volume = volume
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (by rw [hdet]; exact one_ne_zero),
      hdet, inv_one, abs_one, ENNReal.ofReal_one, one_smul]
  exact relDiffEntropy_map_measurableEquiv_of_map_eq e.toHomeomorph.toMeasurableEquiv hm

private theorem relDiffEntropy_map_add_right {n : ℕ} (d : Fin n → ℝ)
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] :
    relDiffEntropy (volume : Measure (Fin n → ℝ)) (μ.map (MeasurableEquiv.addRight d)) =
      relDiffEntropy (volume : Measure (Fin n → ℝ)) μ :=
  relDiffEntropy_map_measurableEquiv_of_map_eq (MeasurableEquiv.addRight d)
    (measurePreserving_add_right (volume : Measure (Fin n → ℝ)) d).map_eq

private def extUFin (n : ℕ) (u : Fin n → ℝ) (k : ℕ) : ℝ :=
  if hk : k < n then u ⟨k, hk⟩ else 0

private noncomputable def unitEstSeq (KΘ KV₁ : ℝ) (KW c g v : ℕ → ℝ) : ℕ → ℝ
  | 0 => kalmanGainRec KΘ KV₁ KW c g 0 * v 0
  | k + 1 => unitEstSeq KΘ KV₁ KW c g v k + kalmanGainRec KΘ KV₁ KW c g (k + 1) * v (k + 1)

private noncomputable def unitWSeq (KΘ KV₁ : ℝ) (KW c g v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => v (k + 1) + (g (k + 1) - c (k + 1) * g k) * unitEstSeq KΘ KV₁ KW c g v k

private theorem kalmanExplicit_unit_eval (KΘ KV₁ : ℝ) (KW c g v : ℕ → ℝ) (k : ℕ) :
    kalmanExplicitInnov KΘ KV₁ KW c g (fun _ : Unit ↦ 0) (fun _ ↦ v 0)
        (fun j _ ↦ unitWSeq KΘ KV₁ KW c g v j) k () = v k ∧
    kalmanExplicitEst KΘ KV₁ KW c g (fun _ : Unit ↦ 0) (fun _ ↦ v 0)
        (fun j _ ↦ unitWSeq KΘ KV₁ KW c g v j) k () = unitEstSeq KΘ KV₁ KW c g v k := by
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp
    · simp [unitEstSeq]
  | succ k ih =>
    have hInnov : kalmanExplicitInnov KΘ KV₁ KW c g (fun _ : Unit ↦ 0) (fun _ ↦ v 0)
        (fun j _ ↦ unitWSeq KΘ KV₁ KW c g v j) (k + 1) () = v (k + 1) := by
      rw [kalmanExplicitInnov_succ, ih.2]
      dsimp only [unitWSeq]
      ring
    refine ⟨hInnov, ?_⟩
    rw [kalmanExplicitEst_succ, ih.2]
    dsimp only [unitEstSeq, unitWSeq]
    ring

private theorem kalmanExplicit_unit_zero_of_le (KΘ KV₁ : ℝ) (KW c g v : ℕ → ℝ) (k : ℕ)
    (hv : ∀ j ≤ k, v j = 0) :
    unitEstSeq KΘ KV₁ KW c g v k = 0 ∧
    arNoiseNoInitSeq c (fun _ : Unit ↦ v 0) (fun j _ ↦ unitWSeq KΘ KV₁ KW c g v j) k () = 0 ∧
    kalmanExplicitOutput KΘ KV₁ KW c g (fun _ : Unit ↦ 0) (fun _ ↦ v 0)
      (fun j _ ↦ unitWSeq KΘ KV₁ KW c g v j) k () = 0 := by
  induction k with
  | zero =>
    have hv0 : v 0 = 0 := hv 0 le_rfl
    simp [unitEstSeq, hv0]
  | succ k ih =>
    obtain ⟨ihE, ihV, _⟩ := ih fun j hj ↦ hv j (hj.trans (Nat.le_succ k))
    have hvk1 : v (k + 1) = 0 := hv (k + 1) le_rfl
    have hEst1 : unitEstSeq KΘ KV₁ KW c g v (k + 1) = 0 := by
      rw [unitEstSeq, ihE, hvk1]; ring
    have hW1 : unitWSeq KΘ KV₁ KW c g v (k + 1) = 0 := by
      rw [unitWSeq, ihE, hvk1]; ring
    have hV1 : arNoiseNoInitSeq c (fun _ : Unit ↦ v 0)
        (fun j _ ↦ unitWSeq KΘ KV₁ KW c g v j) (k + 1) () = 0 := by
      rw [arNoiseNoInitSeq_succ, ihV, hW1]; ring
    have hOut1 : kalmanExplicitOutput KΘ KV₁ KW c g (fun _ : Unit ↦ 0) (fun _ ↦ v 0)
        (fun j _ ↦ unitWSeq KΘ KV₁ KW c g v j) (k + 1) () = 0 := by
      rw [kalmanExplicitOutput_apply, kalmanExplicitInput_succ,
        (kalmanExplicit_unit_eval KΘ KV₁ KW c g v k).2, ihE, hV1]
      ring
    exact ⟨hEst1, hV1, hOut1⟩

private theorem innovToOutputCLE_eval_unit (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) (n : ℕ)
    (u : Fin n → ℝ) (i : Fin n) :
    innovToOutputCLE KΘ KV₁ KW c g n u i =
      kalmanExplicitOutput KΘ KV₁ KW c g (fun _ : Unit ↦ 0) (fun _ ↦ extUFin n u 0)
        (fun j _ ↦ unitWSeq KΘ KV₁ KW c g (extUFin n u) j) i.val () := by
  have hTup : prefixTuple (kalmanExplicitInnov KΘ KV₁ KW c g (fun _ : Unit ↦ 0)
      (fun _ ↦ extUFin n u 0) (fun j _ ↦ unitWSeq KΘ KV₁ KW c g (extUFin n u) j)) n () = u := by
    ext j
    rw [prefixTuple_apply, (kalmanExplicit_unit_eval KΘ KV₁ KW c g (extUFin n u) j.val).1]
    simp [extUFin, j.isLt]
  have hCLE := congr_fun (innovToOutputCLE_prefixTuple KΘ KV₁ KW c g (fun _ : Unit ↦ 0)
    (fun _ ↦ extUFin n u 0) (fun j _ ↦ unitWSeq KΘ KV₁ KW c g (extUFin n u) j) n ()) i
  rw [hTup, prefixTuple_apply] at hCLE
  exact hCLE

/-- Unit-determinant property $\det(\mathrm{innovToOutputCLE}) = 1$ of the causal linear map from
innovations to outputs. -/
theorem det_innovToOutputCLE (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) (n : ℕ) :
    LinearMap.det (innovToOutputCLE KΘ KV₁ KW c g n).toLinearMap = 1 := by
  refine det_eq_one_of_unitLowerTriangular (innovToOutputCLE KΘ KV₁ KW c g n).toLinearMap ?_ ?_
  · intro u i hu
    change innovToOutputCLE KΘ KV₁ KW c g n u i = 0
    rw [innovToOutputCLE_eval_unit]
    refine (kalmanExplicit_unit_zero_of_le KΘ KV₁ KW c g (extUFin n u) i.val fun j hj ↦ ?_).2.2
    simp only [extUFin]
    split_ifs with hjn
    · exact hu ⟨j, hjn⟩ hj
    · rfl
  · intro i
    change innovToOutputCLE KΘ KV₁ KW c g n (Pi.single i 1) i = 1
    rw [innovToOutputCLE_eval_unit]
    let v : ℕ → ℝ := extUFin n (Pi.single i 1)
    have hvi : v i.val = 1 := by simp [v, extUFin, i.isLt]
    cases hi : i.val with
    | zero =>
      rw [kalmanExplicitOutput_apply, kalmanExplicitInput_zero, arNoiseNoInitSeq_zero]
      dsimp only [v, extUFin]
      split_ifs with hk
      · have hi0 : i = ⟨0, hk⟩ := Fin.ext hi
        subst hi0
        rw [Pi.single_eq_same]; ring
      · omega
    | succ m =>
      have hv_lt : ∀ j ≤ m, v j = 0 := by
        intro j hjm
        simp only [v, extUFin]
        split_ifs with hjn
        · have hjne : j ≠ i.val := by omega
          exact Pi.single_eq_of_ne (Fin.ne_of_val_ne hjne) 1
        · rfl
      obtain ⟨hEst, hV, _⟩ := kalmanExplicit_unit_zero_of_le KΘ KV₁ KW c g v m hv_lt
      have hvm1 : v (m + 1) = 1 := by simpa [hi] using hvi
      have hW1 : unitWSeq KΘ KV₁ KW c g v (m + 1) = 1 := by
        rw [unitWSeq, hEst, hvm1]; ring
      have hV1 : arNoiseNoInitSeq c (fun _ : Unit ↦ v 0)
          (fun j _ ↦ unitWSeq KΘ KV₁ KW c g v j) (m + 1) () = 1 := by
        rw [arNoiseNoInitSeq_succ, hV, hW1]; ring
      rw [kalmanExplicitOutput_apply, kalmanExplicitInput_succ,
        (kalmanExplicit_unit_eval KΘ KV₁ KW c g v m).2, hEst]
      change g (m + 1) * (0 - 0) + arNoiseNoInitSeq c (fun _ : Unit ↦ v 0)
        (fun j _ ↦ unitWSeq KΘ KV₁ KW c g v j) (m + 1) () = 1
      rw [hV1]; ring

private def arNoiseVec (c : ℕ → ℝ) (n : ℕ) (w : Fin n → ℝ) : ℕ → ℝ
  | 0 => if h0 : 0 < n then w ⟨0, h0⟩ else 0
  | k + 1 => c (k + 1) * arNoiseVec c n w k + (if hk : k + 1 < n then w ⟨k + 1, hk⟩ else 0)

private theorem arNoiseVec_linear (c : ℕ → ℝ) (n : ℕ) (a : ℝ) (w₁ w₂ : Fin n → ℝ) :
    ∀ k, arNoiseVec c n (a • w₁ + w₂) k =
      a * arNoiseVec c n w₁ k + arNoiseVec c n w₂ k
  | 0 => by
    simp only [arNoiseVec]
    split_ifs <;> simp
  | k + 1 => by
    simp only [arNoiseVec, arNoiseVec_linear c n a w₁ w₂ k]
    split_ifs <;> simp <;> ring

private def arNoiseInvVec (c : ℕ → ℝ) (n : ℕ) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  v i - if h : 0 < i.val then c i.val * v ⟨i.val - 1, by omega⟩ else 0

private theorem arNoiseVec_invVec (c : ℕ → ℝ) (n : ℕ) (v : Fin n → ℝ) :
    ∀ k (hk : k < n), arNoiseVec c n (arNoiseInvVec c n v) k = v ⟨k, hk⟩
  | 0, hk => by simp [arNoiseVec, arNoiseInvVec, hk]
  | k + 1, hk => by
    have hk' : k < n := Nat.lt_of_succ_lt hk
    simp [arNoiseVec, arNoiseVec_invVec c n v k hk', arNoiseInvVec, hk]

/-- Causal unit-lower-triangular continuous linear equivalence mapping the innovation vector
$(V_0, W_1, \dots, W_{n-1})$ to the autoregressive noise prefix $(V_0, V_1, \dots, V_{n-1})$. -/
noncomputable def arNoiseCLE (c : ℕ → ℝ) (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w i ↦ arNoiseVec c n w i.val
      invFun := arNoiseInvVec c n
      map_add' := fun w₁ w₂ ↦ by
        ext i; dsimp only [Pi.add_apply]
        have h := arNoiseVec_linear c n 1 w₁ w₂ i.val
        simpa using h
      map_smul' := fun a w ↦ by
        ext i; dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        have h := arNoiseVec_linear c n a w 0 i.val
        have h0 : ∀ k, arNoiseVec c n 0 k = 0 := fun k ↦ by
          induction k with | zero => simp [arNoiseVec] | succ m ih => simp [arNoiseVec, ih]
        simpa [h0] using h
      left_inv := fun w ↦ by
        ext i
        rcases i with ⟨_ | k, hk⟩
        · simp [arNoiseInvVec, arNoiseVec, hk]
        · simp [arNoiseInvVec, arNoiseVec, hk]
      right_inv := fun v ↦ by
        ext i; exact arNoiseVec_invVec c n v i.val i.isLt }

@[simp, grind =] theorem arNoiseCLE_zero (c : ℕ → ℝ) (n : ℕ) (w : Fin (n + 1) → ℝ) :
    arNoiseCLE c (n + 1) w 0 = w 0 := by
  change arNoiseVec c (n + 1) w 0 = w 0
  simp [arNoiseVec]

@[simp, grind =] theorem arNoiseCLE_succ (c : ℕ → ℝ) (n : ℕ) (w : Fin n → ℝ) (k : ℕ)
    (hk : k + 1 < n) :
    arNoiseCLE c n w ⟨k + 1, hk⟩ =
      c (k + 1) * arNoiseCLE c n w ⟨k, Nat.lt_of_succ_lt hk⟩ + w ⟨k + 1, hk⟩ := by
  change arNoiseVec c n w (k + 1) = c (k + 1) * arNoiseVec c n w k + w ⟨k + 1, hk⟩
  simp [arNoiseVec, hk]

@[simp, grind =] theorem arNoiseCLE_symm_zero (c : ℕ → ℝ) (n : ℕ) (v : Fin (n + 1) → ℝ) :
    (arNoiseCLE c (n + 1)).symm v 0 = v 0 := by
  change arNoiseInvVec c (n + 1) v 0 = v 0
  simp [arNoiseInvVec]

@[simp, grind =] theorem arNoiseCLE_symm_succ (c : ℕ → ℝ) (n : ℕ) (v : Fin n → ℝ) (k : ℕ)
    (hk : k + 1 < n) :
    (arNoiseCLE c n).symm v ⟨k + 1, hk⟩ =
      v ⟨k + 1, hk⟩ - c (k + 1) * v ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  change arNoiseInvVec c n v ⟨k + 1, hk⟩ = _
  simp [arNoiseInvVec]

/-- Pointwise evaluation of `arNoiseCLE` on the shifted shock tuple recovers `arNoiseNoInitSeq`.
-/
theorem arNoiseCLE_prefixTuple (c : ℕ → ℝ) {Ω : Type*} (Θ V_init : Ω → ℝ)
    (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    arNoiseCLE c n (fun i : Fin n ↦ noInitShockFamily Θ V_init W (i.val + 1) ω) =
      prefixTuple (arNoiseNoInitSeq c V_init W) n ω := by
  have hseq : ∀ k (hk : k < n),
      arNoiseCLE c n (fun i : Fin n ↦ noInitShockFamily Θ V_init W (i.val + 1) ω) ⟨k, hk⟩ =
        arNoiseNoInitSeq c V_init W k ω := by
    intro k; induction k with
    | zero =>
      intro hk
      have hn : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
      rcases hn with ⟨m, rfl⟩
      change (arNoiseCLE c (m + 1)) (fun i ↦ noInitShockFamily Θ V_init W (i.val + 1) ω) 0 =
        arNoiseNoInitSeq c V_init W 0 ω
      rw [arNoiseCLE_zero, arNoiseNoInitSeq_zero]
      simp only [Fin.val_zero, zero_add, noInitShockFamily_one]
    | succ k ih =>
      intro hk
      rw [arNoiseCLE_succ c n _ k hk, ih (Nat.lt_of_succ_lt hk), arNoiseNoInitSeq_succ,
        noInitShockFamily_add_two]
  ext i
  rw [prefixTuple_apply]
  exact hseq i.val i.isLt

/-- Unit-determinant property $\det(\mathrm{arNoiseCLE}) = 1$ of the causal linear map from
innovations to autoregressive noise. -/
theorem det_arNoiseCLE (c : ℕ → ℝ) (n : ℕ) :
    LinearMap.det (arNoiseCLE c n).toLinearMap = 1 := by
  refine det_eq_one_of_unitLowerTriangular (arNoiseCLE c n).toLinearMap ?_ ?_
  · intro w i hw
    have hzero : ∀ k (hk : k < n), k ≤ i.val → arNoiseCLE c n w ⟨k, hk⟩ = 0 := by
      intro k; induction k with
      | zero =>
        intro hk h0
        have hn : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
        rcases hn with ⟨m, rfl⟩
        exact (arNoiseCLE_zero c m w).trans (hw 0 h0)
      | succ k ih =>
        intro hk hsk
        rw [arNoiseCLE_succ c n w k hk, ih (Nat.lt_of_succ_lt hk) (Nat.le_of_succ_le hsk),
          hw ⟨k + 1, hk⟩ hsk, mul_zero, add_zero]
    exact hzero i.val i.isLt le_rfl
  · intro i
    have hlt : ∀ k (hk : k < n), k < i.val → arNoiseCLE c n (Pi.single i 1) ⟨k, hk⟩ = 0 := by
      intro k; induction k with
      | zero =>
        intro hk h0
        have hn : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
        rcases hn with ⟨m, rfl⟩
        refine (arNoiseCLE_zero c m (Pi.single i 1)).trans ?_
        exact Pi.single_eq_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt h0)) 1
      | succ k ih =>
        intro hk hsk
        rw [arNoiseCLE_succ c n (Pi.single i 1) k hk,
          ih (Nat.lt_of_succ_lt hk) (Nat.lt_of_succ_lt hsk),
          Pi.single_eq_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt hsk)) 1, mul_zero, add_zero]
    rcases i with ⟨_ | k, hk1⟩
    · have hn : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk1)
      rcases hn with ⟨m, rfl⟩
      change (arNoiseCLE c (m + 1)) (Pi.single 0 1) 0 = 1
      rw [arNoiseCLE_zero, Pi.single_eq_same]
    · change (arNoiseCLE c n) (Pi.single ⟨k + 1, hk1⟩ 1) ⟨k + 1, hk1⟩ = 1
      rw [arNoiseCLE_succ c n _ k hk1, hlt k (Nat.lt_of_succ_lt hk1) (Nat.lt_succ_self k),
        Pi.single_eq_same, mul_zero]
      exact zero_add 1

private theorem erealsum_coe {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, ((f i : ℝ) : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih, EReal.coe_add]

private theorem coe_ennreal_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ((ENNReal.ofReal x : ℝ≥0∞) : EReal) = (x : EReal) := by
  rw [EReal.coe_ennreal_ofReal, max_eq_left hx]

/-- Joint differential entropy of the Butman channel output prefix $Y^n$ equals the sum of the
marginal differential entropies of the innovations $I_0, \dots, I_{n-1}$ under
`IsARNoiseNoInit` (Theorem 2.1(a), eq. `inn_b_10`). -/
theorem relDiffEntropy_butmanOutput_noInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (n : ℕ) :
    relDiffEntropy (volume : Measure (Fin n → ℝ))
        (P.map (prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g) n)) =
      ∑ k : Fin n,
        diffEntropy (P.map (butmanInnov P Θ (arNoiseNoInitSeq c V_init W) g k.val)) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨hKΘ, hKV₁, hKW, hMΘ, hMV, hMW, _⟩
  have hAll : ∀ᵐ ω ∂P, ∀ i : Fin n,
      butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g i.val ω =
        kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W i.val ω :=
    ae_all_iff.mpr fun i ↦ butmanOutput_ae_eq_kalmanExplicit c g h i.val
  have hTupAe : prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g) n =ᵐ[P]
      prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) n :=
    hAll.mono fun ω hω ↦ funext fun i ↦ by simp only [prefixTuple_apply, hω i]
  have hMapOut : P.map (prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g) n) =
      P.map (prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) n) :=
    Measure.map_congr hTupAe
  have hMeasInnov : ∀ j : Fin n,
      Measurable (kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W j.val) := by
    intro j
    rcases hj : j.val with _ | m
    · rw [show kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W 0 = fun ω ↦ g 0 * Θ ω + V_init ω from
        funext fun ω ↦ by simp]
      exact (hMΘ.const_mul _).add hMV
    · rw [show kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W (m + 1) =
        fun ω ↦ (g (m + 1) - c (m + 1) * g m) *
          (Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W m ω) + W (m + 1) ω from
        funext fun ω ↦ by simp]
      exact ((hMΘ.sub ((measurable_kalmanExplicit_all (KΘ := KΘ) (KV₁ := KV₁) (KW := KW)
        (c := c) (g := g) hMΘ hMV hMW).1 m)).const_mul _).add (hMW m)
  have hMeasTupI : Measurable (prefixTuple (kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W) n) :=
    measurable_pi_iff.mpr fun j ↦ by simpa only [prefixTuple_apply] using hMeasInnov j
  have hIndI := kalmanExplicitInnov_iIndepFun c g h n
  have hMapI : P.map (prefixTuple (kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W) n) =
      Measure.pi fun j : Fin n ↦
        gaussianReal 0 (innovVarRec KΘ KV₁ KW c g j.val).toNNReal := by
    have hPi := (iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hMeasInnov j).aemeasurable).mp hIndI
    rw [prefixTuple_def, hPi]
    congr 1; exact funext fun j ↦ (kalmanExplicitInnov_hasLaw c g h j.val).map_eq
  have hComp : prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) n =
      (innovToOutputCLE KΘ KV₁ KW c g n) ∘
        prefixTuple (kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W) n :=
    funext fun ω ↦ (innovToOutputCLE_prefixTuple KΘ KV₁ KW c g Θ V_init W n ω).symm
  have : IsProbabilityMeasure
      (P.map (prefixTuple (kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W) n)) :=
    (Measure.isProbabilityMeasure_map_iff hMeasTupI.aemeasurable).mpr inferInstance
  have hv_ne : ∀ j : Fin n, (innovVarRec KΘ KV₁ KW c g j.val).toNNReal ≠ 0 := fun j ↦
    (Real.toNNReal_pos.mpr (innovVarRec_pos hKΘ hKV₁ hKW j.val)).ne'
  have hEntSum : ∀ k : Fin n,
      diffEntropy (P.map (butmanInnov P Θ (arNoiseNoInitSeq c V_init W) g k.val)) =
        ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
          innovVarRec KΘ KV₁ KW c g k.val) : ℝ) : EReal) := by
    intro k
    rw [(butmanInnov_hasLaw_noInit c g h k.val).map_eq, diffEntropy_gaussianReal 0 (hv_ne k),
      Real.coe_toNNReal _ (innovVarRec_pos hKΘ hKV₁ hKW k.val).le]
  rw [hMapOut, hComp,
    ← Measure.map_map (innovToOutputCLE KΘ KV₁ KW c g n).continuous.measurable hMeasTupI,
    relDiffEntropy_map_cle_of_det_one (innovToOutputCLE KΘ KV₁ KW c g n)
      (det_innovToOutputCLE KΘ KV₁ KW c g n),
    hMapI, MeasureTheory.volume_pi, relDiffEntropy_pi_gaussianReal _ hv_ne]
  simp_rw [hEntSum, erealsum_coe, Finset.mul_sum,
    Real.coe_toNNReal _ (innovVarRec_pos hKΘ hKV₁ hKW _).le]

/-- Closed-form logarithmic evaluation of the joint differential entropy of $Y^n$ under
`IsARNoiseNoInit`. -/
theorem relDiffEntropy_butmanOutput_noInit_eq_log {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (n : ℕ) :
    relDiffEntropy (volume : Measure (Fin n → ℝ))
        (P.map (prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g) n)) =
      ((2⁻¹ * ∑ k : Fin n,
        Real.log (2 * Real.pi * Real.exp 1 * innovVarRec KΘ KV₁ KW c g k.val) : ℝ) : EReal) := by
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨hKΘ, hKV₁, hKW, _⟩
  rw [relDiffEntropy_butmanOutput_noInit c g h n]
  have hEntSum : ∀ k : Fin n,
      diffEntropy (P.map (butmanInnov P Θ (arNoiseNoInitSeq c V_init W) g k.val)) =
        ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
          innovVarRec KΘ KV₁ KW c g k.val) : ℝ) : EReal) := by
    intro k
    have hv : (innovVarRec KΘ KV₁ KW c g k.val).toNNReal ≠ 0 :=
      (Real.toNNReal_pos.mpr (innovVarRec_pos hKΘ hKV₁ hKW k.val)).ne'
    rw [(butmanInnov_hasLaw_noInit c g h k.val).map_eq, diffEntropy_gaussianReal 0 hv,
      Real.coe_toNNReal _ (innovVarRec_pos hKΘ hKV₁ hKW k.val).le]
  simp_rw [hEntSum, erealsum_coe, Finset.mul_sum]

private noncomputable def arShockVar (KV₁ : ℝ) (KW : ℕ → ℝ) : ℕ → ℝ
  | 0 => KV₁
  | k + 1 => KW (k + 1)

private theorem relDiffEntropy_arNoiseNoInit_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (n : ℕ) :
    relDiffEntropy (volume : Measure (Fin n → ℝ))
        (P.map (prefixTuple (arNoiseNoInitSeq c V_init W) n)) =
      ∑ k : Fin n, diffEntropy (P.map (noInitShockFamily Θ V_init W (k.val + 1))) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨_, hKV₁, hKW, _, hMV, hMW, _, hLV, hLW, hIndep⟩
  let S : Ω → (Fin n → ℝ) := fun ω i ↦ noInitShockFamily Θ V_init W (i.val + 1) ω
  have hMeasS_i :
      ∀ i : Fin n, Measurable (fun ω ↦ noInitShockFamily Θ V_init W (i.val + 1) ω) := by
    intro i; rcases hi : i.val with _ | m
    · simpa using hMV
    · simpa using hMW m
  have hMeasS : Measurable S := measurable_pi_iff.mpr hMeasS_i
  have hIndS : iIndepFun (fun i : Fin n ↦ noInitShockFamily Θ V_init W (i.val + 1)) P :=
    hIndep.precomp (g := fun i : Fin n ↦ i.val + 1) (fun _ _ hij ↦ Fin.ext (Nat.succ.inj hij))
  have hLawS : ∀ k : ℕ,
      HasLaw (noInitShockFamily Θ V_init W (k + 1))
        (gaussianReal 0 (arShockVar KV₁ KW k).toNNReal) P := by
    intro k; cases k with
    | zero => simpa [arShockVar] using hLV
    | succ m => simpa [arShockVar] using hLW m
  have hVarPos : ∀ k : ℕ, 0 < arShockVar KV₁ KW k := by
    intro k; cases k with
    | zero => exact hKV₁
    | succ m => exact hKW m
  have hv_ne : ∀ i : Fin n, (arShockVar KV₁ KW i.val).toNNReal ≠ 0 := fun i ↦
    (Real.toNNReal_pos.mpr (hVarPos i.val)).ne'
  have hMapS : P.map S =
      Measure.pi fun i : Fin n ↦ gaussianReal 0 (arShockVar KV₁ KW i.val).toNNReal := by
    have hPi := (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hMeasS_i i).aemeasurable).mp hIndS
    change P.map S = _ at hPi
    rw [hPi]; congr 1; exact funext fun i ↦ (hLawS i.val).map_eq
  have hComp : prefixTuple (arNoiseNoInitSeq c V_init W) n = (arNoiseCLE c n) ∘ S :=
    funext fun ω ↦ (arNoiseCLE_prefixTuple c Θ V_init W n ω).symm
  have : IsProbabilityMeasure (P.map S) :=
    (Measure.isProbabilityMeasure_map_iff hMeasS.aemeasurable).mpr inferInstance
  have hEntSum : ∀ k : Fin n,
      diffEntropy (P.map (noInitShockFamily Θ V_init W (k.val + 1))) =
        ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
          arShockVar KV₁ KW k.val) : ℝ) : EReal) := by
    intro k
    rw [(hLawS k.val).map_eq, diffEntropy_gaussianReal 0 (hv_ne k),
      Real.coe_toNNReal _ (hVarPos k.val).le]
  rw [hComp, ← Measure.map_map (arNoiseCLE c n).continuous.measurable hMeasS,
    relDiffEntropy_map_cle_of_det_one (arNoiseCLE c n) (det_arNoiseCLE c n),
    hMapS, MeasureTheory.volume_pi, relDiffEntropy_pi_gaussianReal _ hv_ne]
  simp_rw [hEntSum, erealsum_coe, Finset.mul_sum, Real.coe_toNNReal _ (hVarPos _).le]

/-- Joint differential entropy of the $(n+1)$-step autoregressive noise prefix $V^{n+1}$ without
initial state: $H(V^{n+1}) = H(V_{\mathrm{init}}) + \sum_{k=0}^{n-1} H(W_{k+1})$ (Theorem 2.1(a),
eq. `inn_b_10`). -/
theorem relDiffEntropy_arNoiseNoInit_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (n : ℕ) :
    relDiffEntropy (volume : Measure (Fin (n + 1) → ℝ))
        (P.map (prefixTuple (arNoiseNoInitSeq c V_init W) (n + 1))) =
      diffEntropy (P.map V_init) + ∑ k : Fin n, diffEntropy (P.map (W (k.val + 1))) := by
  rw [relDiffEntropy_arNoiseNoInit_aux c h (n + 1), Fin.sum_univ_succ]
  simp

/-- Joint differential entropy of the $n$-step autoregressive noise prefix $V^n$ without initial
state for arbitrary $n \in \mathbb{N}$. -/
theorem relDiffEntropy_arNoiseNoInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (n : ℕ) :
    relDiffEntropy (volume : Measure (Fin n → ℝ))
        (P.map (prefixTuple (arNoiseNoInitSeq c V_init W) n)) =
      if n = 0 then 0 else
        diffEntropy (P.map V_init) +
          ∑ k ∈ Finset.range (n - 1), diffEntropy (P.map (W (k + 1))) := by
  cases n with
  | zero =>
    rw [relDiffEntropy_arNoiseNoInit_aux c h 0]; simp
  | succ m =>
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.succ_ne_zero m), Nat.succ_sub_one,
      relDiffEntropy_arNoiseNoInit_succ c h m,
      Fin.sum_univ_eq_sum_range (fun k ↦ diffEntropy (P.map (W (k + 1)))) m]

/-- Differential entropy difference identity $I(\Theta; Y^n) = H(Y^n) - H(V^n)$ under
`IsARNoiseNoInit` (Theorem 2.1(a), eq. `inn_b_9`). -/
theorem mutualInfoRV_eq_diffEntropy_sub_noInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (n : ℕ) :
    (mutualInfoRV Θ
        (prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g) n) P : EReal) =
      relDiffEntropy (volume : Measure (Fin n → ℝ))
          (P.map (prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g) n)) -
        relDiffEntropy (volume : Measure (Fin n → ℝ))
          (P.map (prefixTuple (arNoiseNoInitSeq c V_init W) n)) := by
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨hKΘ, hKV₁, hKW, _, _, _, _, hLV, hLW, _⟩
  cases n with
  | zero =>
    rw [mutualInfoRV_butmanOutput_noInit c g h 0, butmanMutualInfoFormula_zero,
      ENNReal.ofReal_zero, EReal.coe_ennreal_zero, relDiffEntropy_butmanOutput_noInit c g h 0,
      relDiffEntropy_arNoiseNoInit c h 0]
    simp
  | succ m =>
    have hPosC : 0 < 2 * Real.pi * Real.exp 1 := by positivity
    have hV1 : diffEntropy (P.map V_init) =
        ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * KV₁) : ℝ) : EReal) := by
      rw [hLV.map_eq, diffEntropy_gaussianReal 0 (Real.toNNReal_pos.mpr hKV₁).ne',
        Real.coe_toNNReal _ hKV₁.le]
    have hWk : ∀ k : Fin m, diffEntropy (P.map (W (k.val + 1))) =
        ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * KW (k.val + 1)) : ℝ) : EReal) := by
      intro k
      rw [(hLW k.val).map_eq, diffEntropy_gaussianReal 0 (Real.toNNReal_pos.mpr (hKW k.val)).ne',
        Real.coe_toNNReal _ (hKW k.val).le]
    have hDiffReal :
        2⁻¹ * (∑ k : Fin (m + 1),
          Real.log (2 * Real.pi * Real.exp 1 * innovVarRec KΘ KV₁ KW c g k.val)) -
        (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * KV₁) +
          ∑ k : Fin m, (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * KW (k.val + 1)))) =
        butmanMutualInfoFormula KΘ KV₁ KW c g (m + 1) := by
      rw [Fin.sum_univ_succ, mul_add, ← Finset.mul_sum]
      simp only [Fin.val_zero, Fin.val_succ]
      rw [Fin.sum_univ_eq_sum_range
          (fun k ↦ Real.log (2 * Real.pi * Real.exp 1 * innovVarRec KΘ KV₁ KW c g (k + 1))) m,
        Fin.sum_univ_eq_sum_range
          (fun k ↦ Real.log (2 * Real.pi * Real.exp 1 * KW (k + 1))) m,
        butmanMutualInfoFormula_succ]
      have h0 : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * innovVarRec KΘ KV₁ KW c g 0) -
          2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * KV₁) =
          2⁻¹ * Real.log ((g 0 ^ 2 * KΘ + KV₁) / KV₁) := by
        rw [← mul_sub, ← Real.log_div (mul_pos hPosC (innovVarRec_pos hKΘ hKV₁ hKW 0)).ne'
          (mul_pos hPosC hKV₁).ne', innovVarRec_zero,
          mul_div_mul_left _ _ hPosC.ne']
      have hsum : 2⁻¹ * (∑ k ∈ Finset.range m,
            Real.log (2 * Real.pi * Real.exp 1 * innovVarRec KΘ KV₁ KW c g (k + 1))) -
          2⁻¹ * (∑ k ∈ Finset.range m,
            Real.log (2 * Real.pi * Real.exp 1 * KW (k + 1))) =
          2⁻¹ * ∑ k ∈ Finset.range m,
            Real.log (((g (k + 1) - c (k + 1) * g k) ^ 2 *
              mseRec KΘ KV₁ KW c g k + KW (k + 1)) / KW (k + 1)) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Real.log_div (mul_pos hPosC (innovVarRec_pos hKΘ hKV₁ hKW (k + 1))).ne'
          (mul_pos hPosC (hKW k)).ne', innovVarRec_succ, mul_div_mul_left _ _ hPosC.ne']
      linarith
    rw [mutualInfoRV_butmanOutput_noInit c g h (m + 1),
      coe_ennreal_ofReal_of_nonneg (butmanMutualInfoFormula_nonneg c g hKΘ hKV₁ hKW (m + 1)),
      relDiffEntropy_butmanOutput_noInit_eq_log c g h (m + 1),
      relDiffEntropy_arNoiseNoInit_succ c h m, hV1]
    simp_rw [hWk, erealsum_coe]
    rw [← EReal.coe_add, ← EReal.coe_sub, hDiffReal]

/-- Innovations differential entropy decomposition
$I(\Theta; Y^{n+1}) = \sum_{k=0}^n H(I_k) - H(V_{\mathrm{init}}) - \sum_{k=0}^{n-1} H(W_{k+1})$
under `IsARNoiseNoInit` (Theorem 2.1(a), eq. `inn_b_10`). -/
theorem mutualInfoRV_eq_sum_diffEntropy_innov_sub_noInit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ}
    {W : ℕ → Ω → ℝ} (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (n : ℕ) :
    (mutualInfoRV Θ
      (prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g) (n + 1)) P : EReal) =
      (∑ k : Fin (n + 1),
        diffEntropy (P.map (butmanInnov P Θ (arNoiseNoInitSeq c V_init W) g k.val))) -
        diffEntropy (P.map V_init) - ∑ k : Fin n, diffEntropy (P.map (W (k.val + 1))) := by
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨hKΘ, hKV₁, hKW, _, _, _, _, hLV, hLW, _⟩
  rw [mutualInfoRV_eq_diffEntropy_sub_noInit c g h (n + 1),
    relDiffEntropy_butmanOutput_noInit c g h (n + 1),
    relDiffEntropy_arNoiseNoInit_succ c h n]
  have hI : ∀ k : Fin (n + 1),
      diffEntropy (P.map (butmanInnov P Θ (arNoiseNoInitSeq c V_init W) g k.val)) =
        ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 *
          innovVarRec KΘ KV₁ KW c g k.val) : ℝ) : EReal) := by
    intro k
    rw [(butmanInnov_hasLaw_noInit c g h k.val).map_eq,
      diffEntropy_gaussianReal 0 (Real.toNNReal_pos.mpr (innovVarRec_pos hKΘ hKV₁ hKW k.val)).ne',
      Real.coe_toNNReal _ (innovVarRec_pos hKΘ hKV₁ hKW k.val).le]
  have hV1 : diffEntropy (P.map V_init) =
      ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * KV₁) : ℝ) : EReal) := by
    rw [hLV.map_eq, diffEntropy_gaussianReal 0 (Real.toNNReal_pos.mpr hKV₁).ne',
      Real.coe_toNNReal _ hKV₁.le]
  have hWk : ∀ k : Fin n, diffEntropy (P.map (W (k.val + 1))) =
      ((2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * KW (k.val + 1)) : ℝ) : EReal) := by
    intro k
    rw [(hLW k.val).map_eq, diffEntropy_gaussianReal 0 (Real.toNNReal_pos.mpr (hKW k.val)).ne',
      Real.coe_toNNReal _ (hKW k.val).le]
  simp_rw [hI, hV1, hWk, erealsum_coe]
  rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, sub_add_eq_sub_sub]

/-! ### Channels with Fixed Deterministic Initial State $v_0$ (`IsARNoiseWithInit`) -/

private theorem mutualInfoRV_comp_measurableEquiv_right {Ω α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (e : β ≃ᵐ γ) :
    mutualInfoRV X (e ∘ Y) P = mutualInfoRV X Y P := by
  refine le_antisymm ?_ ?_
  · simpa using mutualInfoRV_comp_le hX hY measurable_id e.measurable
  · have h := mutualInfoRV_comp_le (X := X) (Y := e ∘ Y) hX (e.measurable.comp_aemeasurable hY)
      measurable_id e.symm.measurable
    rw [Function.id_comp, ← Function.comp_assoc, e.symm_comp_self, Function.id_comp] at h
    exact h

private theorem prefixTuple_butmanOutput_withInit_eq_addRight {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (c g : ℕ → ℝ) (v₀ : ℝ) (Θ : Ω → ℝ) (W : ℕ → Ω → ℝ) (n : ℕ) :
    prefixTuple (butmanOutput P Θ (arNoiseWithInitSeq c v₀ W) g) n =
      (MeasurableEquiv.addRight (fun i : Fin n ↦ arDetDrift c v₀ i.val)) ∘
        prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c (W 0) W) g) n := by
  ext ω i
  change prefixTuple (butmanOutput P Θ (arNoiseWithInitSeq c v₀ W) g) n ω i =
    prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c (W 0) W) g) n ω i +
      arDetDrift c v₀ i.val
  rw [prefixTuple_apply, prefixTuple_apply, butmanOutput_withInit_eq]

private theorem prefixTuple_arNoiseWithInitSeq_eq_addRight {Ω : Type*}
    (c : ℕ → ℝ) (v₀ : ℝ) (W : ℕ → Ω → ℝ) (n : ℕ) :
    prefixTuple (arNoiseWithInitSeq c v₀ W) n =
      (MeasurableEquiv.addRight (fun i : Fin n ↦ arDetDrift c v₀ i.val)) ∘
        prefixTuple (arNoiseNoInitSeq c (W 0) W) n := by
  ext ω i
  change prefixTuple (arNoiseWithInitSeq c v₀ W) n ω i =
    prefixTuple (arNoiseNoInitSeq c (W 0) W) n ω i + arDetDrift c v₀ i.val
  rw [prefixTuple_apply, prefixTuple_apply, arNoiseWithInitSeq_eq_add_drift]

private theorem measurable_prefixTuple_butmanOutput_noInit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ}
    {W : ℕ → Ω → ℝ} (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (n : ℕ) :
    Measurable (prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c V_init W) g) n) := by
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨_, _, _, hMΘ, hMV, hMW, _⟩
  have hMeasB := measurable_butmanOutput_all P g hMΘ (measurable_arNoiseNoInitSeq c hMV hMW)
  exact measurable_pi_iff.mpr fun i ↦ by simpa only [prefixTuple_apply] using hMeasB i.val

private theorem measurable_prefixTuple_arNoiseNoInitSeq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c : ℕ → ℝ) {Θ V_init : Ω → ℝ}
    {W : ℕ → Ω → ℝ} (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (n : ℕ) :
    Measurable (prefixTuple (arNoiseNoInitSeq c V_init W) n) := by
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨_, _, _, _, hMV, hMW, _⟩
  exact measurable_pi_iff.mpr fun i ↦ by
    simpa only [prefixTuple_apply] using measurable_arNoiseNoInitSeq c hMV hMW i.val

private theorem measurable_theta_of_isARNoiseNoInit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} {Θ V_init : Ω → ℝ}
    {W : ℕ → Ω → ℝ} (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) :
    Measurable Θ := by
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  exact h1.2.2.2.1

/-- Closed-form mutual information $I(\Theta; Y^n \mid v_0)$ of the conditional-expectation Butman
scheme with fixed deterministic initial state $v_0$ under `IsARNoiseWithInit` (Corollary 2.1(a),
L1111, & Remark 1.1). -/
theorem mutualInfoRV_butmanOutput_withInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P KΘ KW Θ W) (n : ℕ) :
    mutualInfoRV Θ (prefixTuple (butmanOutput P Θ (arNoiseWithInitSeq c v₀ W) g) n) P =
      ENNReal.ofReal (butmanMutualInfoFormula KΘ (KW 0) KW c g n) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hNo := h.isARNoiseNoInit
  rw [prefixTuple_butmanOutput_withInit_eq_addRight P c g v₀ Θ W n,
    mutualInfoRV_comp_measurableEquiv_right (measurable_theta_of_isARNoiseNoInit hNo).aemeasurable
      (measurable_prefixTuple_butmanOutput_noInit c g hNo n).aemeasurable _]
  exact mutualInfoRV_butmanOutput_noInit c g hNo n

/-- Finiteness of the mutual information $I(\Theta; Y^n \mid v_0) < \infty$ under
`IsARNoiseWithInit`. -/
theorem mutualInfoRV_butmanOutput_withInit_ne_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P KΘ KW Θ W) (n : ℕ) :
    mutualInfoRV Θ (prefixTuple (butmanOutput P Θ (arNoiseWithInitSeq c v₀ W) g) n) P ≠ ∞ := by
  rw [mutualInfoRV_butmanOutput_withInit c g v₀ h n]
  exact ENNReal.ofReal_ne_top

/-- Real-valued mutual information $I(\Theta; Y^n \mid v_0)$ of Butman's scheme with fixed
deterministic initial state $v_0$ under `IsARNoiseWithInit`. -/
theorem toReal_mutualInfoRV_butmanOutput_withInit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {KΘ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ}
    {W : ℕ → Ω → ℝ} (h : IsARNoiseWithInit P KΘ KW Θ W) (n : ℕ) :
    (mutualInfoRV Θ (prefixTuple (butmanOutput P Θ (arNoiseWithInitSeq c v₀ W) g) n) P).toReal =
      butmanMutualInfoFormula KΘ (KW 0) KW c g n := by
  have h1 := h; rw [isARNoiseWithInit_iff] at h1
  rcases h1 with ⟨hKΘ, hKW, _⟩
  rw [mutualInfoRV_butmanOutput_withInit c g v₀ h n,
    ENNReal.toReal_ofReal
      (butmanMutualInfoFormula_nonneg c g hKΘ (hKW 0) (fun k ↦ hKW (k + 1)) n)]

/-- Step-power / gain-ratio form of the $(n+1)$-step mutual information
$I(\Theta; Y^{n+1} \mid v_0)$ under `IsARNoiseWithInit` when $g_{k+1} \ne 0$ for all $k < n$. -/
theorem toReal_mutualInfoRV_butmanOutput_ratio_withInit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {KΘ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ}
    {W : ℕ → Ω → ℝ} (h : IsARNoiseWithInit P KΘ KW Θ W) (n : ℕ)
    (hg : ∀ k < n, g (k + 1) ≠ 0) :
    (mutualInfoRV Θ
      (prefixTuple (butmanOutput P Θ (arNoiseWithInitSeq c v₀ W) g) (n + 1)) P).toReal =
      2⁻¹ * Real.log ((stepPowerRec KΘ (KW 0) KW c g 0 + KW 0) / KW 0) +
        2⁻¹ * ∑ k ∈ Finset.range n,
          Real.log (((1 - c (k + 1) * (g k / g (k + 1))) ^ 2 *
            stepPowerRec KΘ (KW 0) KW c g (k + 1) + KW (k + 1)) / KW (k + 1)) := by
  rw [toReal_mutualInfoRV_butmanOutput_withInit c g v₀ h (n + 1),
    butmanMutualInfoFormula_eq_stepPowerRec KΘ (KW 0) KW c g hg]

/-- Equivalence between $I(\Theta; Y^n \mid v_0)$ with known initial state $v_0$ and
$I(\Theta; \widetilde{Y}^n)$ without initial state where $V_{\mathrm{init}} = W_0$ (Remark 1.1).
-/
theorem mutualInfoRV_butmanOutput_withInit_eq_noInit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {KΘ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ}
    {W : ℕ → Ω → ℝ} (h : IsARNoiseWithInit P KΘ KW Θ W) (n : ℕ) :
    mutualInfoRV Θ (prefixTuple (butmanOutput P Θ (arNoiseWithInitSeq c v₀ W) g) n) P =
      mutualInfoRV Θ (prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c (W 0) W) g) n) P := by
  rw [mutualInfoRV_butmanOutput_withInit c g v₀ h n,
    mutualInfoRV_butmanOutput_noInit c g h.isARNoiseNoInit n]

/-- Invariance of the mutual information $I(\Theta; Y^n \mid v_0)$ with respect to the
deterministic initial noise state $v_0 \in \mathbb{R}$. -/
theorem mutualInfoRV_butmanOutput_withInit_eq_of_v₀ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {KΘ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) (v₀ v₀' : ℝ) {Θ : Ω → ℝ}
    {W : ℕ → Ω → ℝ} (h : IsARNoiseWithInit P KΘ KW Θ W) (n : ℕ) :
    mutualInfoRV Θ (prefixTuple (butmanOutput P Θ (arNoiseWithInitSeq c v₀ W) g) n) P =
      mutualInfoRV Θ (prefixTuple (butmanOutput P Θ (arNoiseWithInitSeq c v₀' W) g) n) P := by
  rw [mutualInfoRV_butmanOutput_withInit c g v₀ h n,
    mutualInfoRV_butmanOutput_withInit c g v₀' h n]

/-- Joint differential entropy of the Butman channel output prefix $Y^n$ with fixed deterministic
initial state $v_0$ equals the sum of the marginal differential entropies of the centered
innovations under `IsARNoiseWithInit` (Corollary 2.1(a)). -/
theorem relDiffEntropy_butmanOutput_withInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P KΘ KW Θ W) (n : ℕ) :
    relDiffEntropy (volume : Measure (Fin n → ℝ))
        (P.map (prefixTuple (butmanOutput P Θ (arNoiseWithInitSeq c v₀ W) g) n)) =
      ∑ k : Fin n,
        diffEntropy (P.map (butmanCenteredInnov P Θ (arNoiseWithInitSeq c v₀ W) g k.val)) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hNo := h.isARNoiseNoInit
  have hMeasTup := measurable_prefixTuple_butmanOutput_noInit c g hNo n
  let d : Fin n → ℝ := fun i ↦ arDetDrift c v₀ i.val
  have : IsProbabilityMeasure
      (P.map (prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c (W 0) W) g) n)) :=
    (Measure.isProbabilityMeasure_map_iff hMeasTup.aemeasurable).mpr inferInstance
  have hInnovEq : ∀ k : Fin n,
      P.map (butmanCenteredInnov P Θ (arNoiseWithInitSeq c v₀ W) g k.val) =
        P.map (butmanInnov P Θ (arNoiseNoInitSeq c (W 0) W) g k.val) := fun k ↦
    Measure.map_congr (butmanCenteredInnov_withInit_ae_eq c g v₀ h k.val)
  rw [prefixTuple_butmanOutput_withInit_eq_addRight P c g v₀ Θ W n,
    ← Measure.map_map (MeasurableEquiv.addRight d).measurable hMeasTup,
    relDiffEntropy_map_add_right d, relDiffEntropy_butmanOutput_noInit c g hNo n]
  simp_rw [hInnovEq]

/-- Joint differential entropy of the autoregressive noise prefix $V^n$ with fixed deterministic
initial state $v_0$: $H(V^n \mid v_0) = \sum_{k=0}^{n-1} H(W_k)$ (Corollary 2.1(a)). -/
theorem relDiffEntropy_arNoiseWithInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ : ℝ} {KW : ℕ → ℝ} (c : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P KΘ KW Θ W) (n : ℕ) :
    relDiffEntropy (volume : Measure (Fin n → ℝ))
        (P.map (prefixTuple (arNoiseWithInitSeq c v₀ W) n)) =
      ∑ k : Fin n, diffEntropy (P.map (W k.val)) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hNo := h.isARNoiseNoInit
  have hMeasTup := measurable_prefixTuple_arNoiseNoInitSeq c hNo n
  let d : Fin n → ℝ := fun i ↦ arDetDrift c v₀ i.val
  have : IsProbabilityMeasure (P.map (prefixTuple (arNoiseNoInitSeq c (W 0) W) n)) :=
    (Measure.isProbabilityMeasure_map_iff hMeasTup.aemeasurable).mpr inferInstance
  rw [prefixTuple_arNoiseWithInitSeq_eq_addRight c v₀ W n,
    ← Measure.map_map (MeasurableEquiv.addRight d).measurable hMeasTup,
    relDiffEntropy_map_add_right d]
  cases n with
  | zero =>
    rw [relDiffEntropy_arNoiseNoInit c hNo 0]; simp
  | succ m =>
    rw [relDiffEntropy_arNoiseNoInit_succ c hNo m, Fin.sum_univ_succ]
    simp

/-- Differential entropy difference identity
$I(\Theta; Y^n \mid v_0) = H(Y^n \mid v_0) - H(V^n \mid v_0)$ under `IsARNoiseWithInit`
(Corollary 2.1(a), L1111). -/
theorem mutualInfoRV_eq_diffEntropy_sub_withInit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseWithInit P KΘ KW Θ W) (n : ℕ) :
    (mutualInfoRV Θ (prefixTuple (butmanOutput P Θ (arNoiseWithInitSeq c v₀ W) g) n) P : EReal) =
      relDiffEntropy (volume : Measure (Fin n → ℝ))
          (P.map (prefixTuple (butmanOutput P Θ (arNoiseWithInitSeq c v₀ W) g) n)) -
        relDiffEntropy (volume : Measure (Fin n → ℝ))
          (P.map (prefixTuple (arNoiseWithInitSeq c v₀ W) n)) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hNo := h.isARNoiseNoInit
  have hMeasTupY := measurable_prefixTuple_butmanOutput_noInit c g hNo n
  have hMeasTupV := measurable_prefixTuple_arNoiseNoInitSeq c hNo n
  let d : Fin n → ℝ := fun i ↦ arDetDrift c v₀ i.val
  have : IsProbabilityMeasure
      (P.map (prefixTuple (butmanOutput P Θ (arNoiseNoInitSeq c (W 0) W) g) n)) :=
    (Measure.isProbabilityMeasure_map_iff hMeasTupY.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map (prefixTuple (arNoiseNoInitSeq c (W 0) W) n)) :=
    (Measure.isProbabilityMeasure_map_iff hMeasTupV.aemeasurable).mpr inferInstance
  rw [mutualInfoRV_butmanOutput_withInit_eq_noInit c g v₀ h n,
    mutualInfoRV_eq_diffEntropy_sub_noInit c g hNo n,
    prefixTuple_butmanOutput_withInit_eq_addRight P c g v₀ Θ W n,
    prefixTuple_arNoiseWithInitSeq_eq_addRight c v₀ W n,
    ← Measure.map_map (MeasurableEquiv.addRight d).measurable hMeasTupY,
    ← Measure.map_map (MeasurableEquiv.addRight d).measurable hMeasTupV,
    relDiffEntropy_map_add_right d, relDiffEntropy_map_add_right d]

/-- Innovations differential entropy decomposition
$I(\Theta; Y^n \mid v_0) = \sum_{k=0}^{n-1} H(I_k \mid v_0) - \sum_{k=0}^{n-1} H(W_k)$ under
`IsARNoiseWithInit` (Corollary 2.1(a)). -/
theorem mutualInfoRV_eq_sum_diffEntropy_innov_sub_withInit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {KΘ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) (v₀ : ℝ) {Θ : Ω → ℝ}
    {W : ℕ → Ω → ℝ} (h : IsARNoiseWithInit P KΘ KW Θ W) (n : ℕ) :
    (mutualInfoRV Θ (prefixTuple (butmanOutput P Θ (arNoiseWithInitSeq c v₀ W) g) n) P : EReal) =
      (∑ k : Fin n,
        diffEntropy (P.map (butmanCenteredInnov P Θ (arNoiseWithInitSeq c v₀ W) g k.val))) -
        ∑ k : Fin n, diffEntropy (P.map (W k.val)) := by
  rw [mutualInfoRV_eq_diffEntropy_sub_withInit c g v₀ h n,
    relDiffEntropy_butmanOutput_withInit c g v₀ h n,
    relDiffEntropy_arNoiseWithInit c v₀ h n]

end Papers.arxiv_2106_08610
