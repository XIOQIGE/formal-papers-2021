module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Lin, Yating Wang, Zecheng Zhang,
   "Multi-variance replica exchange stochastic gradient MCMC for inverse and forward Bayesian
   physics-informed neural network", arXiv:2107.06330v1, https://arxiv.org/abs/2107.06330v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06330.Defs
public import Papers.arxiv_2107_06330.ReLDSpace
public import Papers.arxiv_2107_06330.ContinuousSwitching
public import Papers.arxiv_2107_06330.DiscreteSwitching
public import Papers.arxiv_2107_06330.SemiDiscreteSwitching
public import Papers.arxiv_2107_06330.ContinuousIBP
public import Papers.arxiv_2107_06330.IbpMoments
public import Papers.arxiv_2107_06330.ShiftFiltration
public import Papers.arxiv_2107_06330.GaussianLaws
public import Papers.arxiv_2107_06330.DiscretizationCloseness
public import Papers.arxiv_2107_06330.DiscretizationEvents

import PaperLib.Probability.LinearQuadraticGaussian.LinearItoSDE
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Post-Jump Innovation Variance and Event-Restricted `L²` Lower Bounds (Subsection 4.1)

Formalizes the pre-`t₁` / post-`t₁` switching-disagreement error decomposition
`preDiffVal + postDiffVal` on `disagreeEvent N k₁`, proves the uniform post-jump variance lower
bound `cPostVar = 1 / 20 ≤ E[postDiffVal²]`, and derives the conditioned set-integral lower
bound `∫ in disagreeEvent N k₁, (β_1 - β_1^η)_0² ≥ cDisagreeProb * η * √η * cPostVar` via
shift independence (`indep_reLDShiftSigma_reLDFullClock`) for Subsection 4.1 of Lin–Wang–Zhang
(`arXiv:2107.06330`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2107.06330».preDiffVal`, `Papers.«arxiv-2107.06330».postDiffVal`,
  `Papers.«arxiv-2107.06330».cPostVar`, `Papers.«arxiv-2107.06330».cPostVar_pos`:
  pre-`t₁` and post-`t₁` error decomposition and explicit post-jump variance constant.
* `Papers.«arxiv-2107.06330».integral_sq_discExpSum_ge`,
  `Papers.«arxiv-2107.06330».integral_sq_postDiffVal_ge`:
  `1 / 10` variance lower bound for the discrete Euler innovation `discExpSum` and
  `cPostVar ≤ E[(postDiffVal N k₁)²]`.
* `Papers.«arxiv-2107.06330».ae_sub_eq_preDiffVal_add_postDiffVal_on_disagreeEvent`,
  `Papers.«arxiv-2107.06330».setIntegral_sq_disagreeEvent_ge`:
  exact regime-1 vs regime-0 pathwise decomposition on `disagreeEvent N k₁` and set-integral lower
  bound `cDisagreeProb * η * √η * cPostVar`.

## Source correspondence

* `main26.tex`:
  Subsection 4.1 (`\label{strong_form}`, `\label{full_discretization}`, lines 337–390).
-/

namespace Papers.arxiv_2107_06330

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Pre-`t₁` and Post-`t₁` Disagreement Decomposition -/

section Decomposition

/-- Pre-`t₁` residual difference between the discounted continuous OU state and the
geometric-decay discrete grid state at coordinate `(0, 0)` on `ReLDSpace 1`. -/
def preDiffVal (N k₁ : ℕ) (ω : ReLDSpace 1) : ℝ :=
  let η := (N : ℝ)⁻¹
  let t₁ := gridTime η (k₁ + 1)
  Real.exp (-((1 : ℝ) - (t₁ : ℝ))) * (contSwitchingBeta 1 4 1 0 t₁ ω).ofLp (0, 0) -
    (1 - η) ^ (N - (k₁ + 1)) * (discGridBeta η 1 4 1 0 (k₁ + 1) ω).ofLp (0, 0)

/-- Definitional unfolding of `preDiffVal`. -/
theorem preDiffVal_def (N k₁ : ℕ) (ω : ReLDSpace 1) :
    preDiffVal N k₁ ω =
      let η := (N : ℝ)⁻¹
      let t₁ := gridTime η (k₁ + 1)
      Real.exp (-((1 : ℝ) - (t₁ : ℝ))) * (contSwitchingBeta 1 4 1 0 t₁ ω).ofLp (0, 0) -
        (1 - η) ^ (N - (k₁ + 1)) * (discGridBeta η 1 4 1 0 (k₁ + 1) ω).ofLp (0, 0) := by rfl

/-- Post-`t₁` switching-mismatch innovation at coordinate `(0, 0)` on `ReLDSpace 1`. -/
def postDiffVal (N k₁ : ℕ) (ω : ReLDSpace 1) : ℝ :=
  let η := (N : ℝ)⁻¹
  Real.sqrt 8 * contExpInc η (0, 0) (k₁ + 1) N ω -
    Real.sqrt 2 * discExpSum η (0, 0) (k₁ + 1) N ω

/-- Definitional unfolding of `postDiffVal`. -/
theorem postDiffVal_def (N k₁ : ℕ) (ω : ReLDSpace 1) :
    postDiffVal N k₁ ω =
      let η := (N : ℝ)⁻¹
      Real.sqrt 8 * contExpInc η (0, 0) (k₁ + 1) N ω -
        Real.sqrt 2 * discExpSum η (0, 0) (k₁ + 1) N ω := by rfl

/-- Explicit positive constant `cPostVar := 1 / 20` lower bounding `E[(postDiffVal N k₁)²]`. -/
def cPostVar : ℝ := 1 / 20

/-- Definitional unfolding of `cPostVar`. -/
theorem cPostVar_def : cPostVar = 1 / 20 := by rfl

/-- Positivity of `cPostVar`. -/
theorem cPostVar_pos : 0 < cPostVar := by rw [cPostVar_def]; norm_num

private lemma gridTime_inv_self {N : ℕ} (hN : 0 < N) : gridTime (N : ℝ)⁻¹ N = 1 := by
  apply NNReal.coe_injective
  rw [gridTime_coe_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)), NNReal.coe_one,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')]

private lemma twoChainDiffCol_1_4_zero_coord0' :
    (twoChainDiffCol 1 1 4 0 (0, 0)).ofLp (0, 0) = Real.sqrt 2 := by
  rw [twoChainDiffCol_apply, ite_eq_left rfl, ite_eq_left rfl, mul_one]

private lemma twoChainDiffCol_1_4_one_coord0' :
    (twoChainDiffCol 1 1 4 1 (0, 0)).ofLp (0, 0) = Real.sqrt 8 := by
  rw [twoChainDiffCol_apply, ite_eq_left rfl, ite_eq_right (by decide)]; norm_num

private lemma gridTime_bounds_Ico {N k₁ : ℕ} (hN : 10 ^ 20 ≤ N)
    (hk₁ : k₁ ∈ Finset.Ico (N / 4) (N / 2 - 1)) :
    let η := (N : ℝ)⁻¹
    0 < η ∧ η ≤ 1 / 2 ∧ k₁ + 1 < N / 2 ∧ N / 4 ≤ N - (k₁ + 1) ∧ k₁ + 1 ≤ N := by
  intro η
  have hk₁_mem := Finset.mem_Ico.mp hk₁
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hηpos : 0 < η := inv_pos.mpr hNpos
  have hη_le : η ≤ 1 / 2 := by
    rw [show η = (N : ℝ)⁻¹ from rfl, one_div, inv_le_inv₀ hNpos (by positivity)]
    exact_mod_cast (by omega : 2 ≤ N)
  have hk1_lt : k₁ + 1 < N / 2 := by omega
  have hsub : N / 4 ≤ N - (k₁ + 1) := by omega
  have hk1N : k₁ + 1 ≤ N := by omega
  exact ⟨hηpos, hη_le, hk1_lt, hsub, hk1N⟩

private lemma measurable_preDiffVal {N : ℕ} (hN : 0 < N) (k₁ : ℕ) :
    Measurable[reLDFullClockFiltration 1 (gridTime (N : ℝ)⁻¹ (k₁ + 1))] (preDiffVal N k₁) := by
  let η : ℝ := (N : ℝ)⁻¹
  let t₁ : ℝ≥0 := gridTime η (k₁ + 1)
  have hηpos : 0 < η := inv_pos.mpr (by positivity)
  let _ : MeasurableSpace (ReLDSpace 1) := reLDFullClockFiltration 1 t₁
  have hcoord : Continuous (fun β : EuclideanSpace ℝ (Fin 2 × Fin 1) ↦ β.ofLp (0, 0)) :=
    (continuous_apply (0, 0)).comp (PiLp.continuous_ofLp 2 _)
  have hcont_sm :
      StronglyMeasurable[reLDFiltration 1 1 t₁] (contSwitchingBeta 1 4 1 0 t₁) :=
    (isVectorMultiItoProcess_contSwitchingBeta 1 4 1 0).isStronglyPredictable.stronglyAdapted t₁
  have hcont_m : Measurable (fun ω : ReLDSpace 1 ↦ (contSwitchingBeta 1 4 1 0 t₁ ω).ofLp (0, 0)) :=
    (hcoord.measurable.comp hcont_sm.measurable).mono
      (reLDFiltration_le_reLDFullClockFiltration 1 1 t₁) le_rfl
  have hdisc_m :
      Measurable (fun ω : ReLDSpace 1 ↦ (discGridBeta η 1 4 1 0 (k₁ + 1) ω).ofLp (0, 0)) :=
    (hcoord.measurable.comp (measurable_discGridBeta hηpos 1 4 one_pos 0 (k₁ + 1))).mono
      (reLDGridFiltration_le_reLDFullClockFiltration 1 1 η t₁) le_rfl
  exact (measurable_const.mul hcont_m).sub (measurable_const.mul hdisc_m)

private lemma memLp_preDiffVal {N : ℕ} (hN : 0 < N) (k₁ : ℕ) :
    MemLp (preDiffVal N k₁) 2 (reLDMeasure 1) := by
  let η : ℝ := (N : ℝ)⁻¹
  let t₁ : ℝ≥0 := gridTime η (k₁ + 1)
  have hηpos : 0 < η := inv_pos.mpr (by positivity)
  have hcont_lp :
      MemLp (fun ω : ReLDSpace 1 ↦ (contSwitchingBeta 1 4 1 0 t₁ ω).ofLp (0, 0))
        2 (reLDMeasure 1) :=
    (memLp_two_euclidean_iff.mp
      ((isVectorMultiItoProcess_contSwitchingBeta 1 4 1 0).memLp t₁)) (0, 0)
  have hdisc_lp :
      MemLp (fun ω : ReLDSpace 1 ↦ (discGridBeta η 1 4 1 0 (k₁ + 1) ω).ofLp (0, 0))
        2 (reLDMeasure 1) :=
    (memLp_two_euclidean_iff.mp (memLp_discGridBeta hηpos 1 4 one_pos 0 (k₁ + 1))) (0, 0)
  exact (hcont_lp.const_mul _).sub (hdisc_lp.const_mul _)

private lemma measurable_postDiffVal_shiftSigma {N k₁ : ℕ} (hk1N : k₁ + 1 ≤ N) :
    Measurable[reLDShiftSigma 1 (0, 0) (gridTime (N : ℝ)⁻¹ (k₁ + 1))] (postDiffVal N k₁) := by
  let η : ℝ := (N : ℝ)⁻¹
  have hηnn : 0 ≤ η := by positivity
  let _ : MeasurableSpace (ReLDSpace 1) := reLDShiftSigma 1 (0, 0) (gridTime η (k₁ + 1))
  have hcont_m : Measurable (contExpInc (d := 1) η (0, 0) (k₁ + 1) N) := by
    rw [show contExpInc (d := 1) η (0, 0) (k₁ + 1) N = fun ω ↦
        Real.exp (-(gridTime η N : ℝ)) *
          (ibpPrim (0, 0) (gridTime η N) ω - ibpPrim (0, 0) (gridTime η (k₁ + 1)) ω) from
      funext (contExpInc_def η (0, 0) (k₁ + 1) N)]
    exact measurable_const.mul
      (measurable_ibpPrim_sub_shiftSigma (0, 0) (monotone_gridTime hηnn hk1N))
  have hdisc_m : Measurable (discExpSum (d := 1) η (0, 0) (k₁ + 1) N) :=
    measurable_discExpSum_shiftSigma hηnn (d := 1) (0, 0) (k₁ + 1) N
  exact (measurable_const.mul hcont_m).sub (measurable_const.mul hdisc_m)

private lemma memLp_postDiffVal {N k₁ : ℕ} (hk1N : k₁ + 1 ≤ N) :
    MemLp (postDiffVal N k₁) 2 (reLDMeasure 1) := by
  let η : ℝ := (N : ℝ)⁻¹
  have hηnn : 0 ≤ η := by positivity
  have hcont_lp : MemLp (contExpInc (d := 1) η (0, 0) (k₁ + 1) N) 2 (reLDMeasure 1) := by
    rw [show contExpInc (d := 1) η (0, 0) (k₁ + 1) N = fun ω ↦
        Real.exp (-(gridTime η N : ℝ)) *
          (ibpPrim (0, 0) (gridTime η N) ω - ibpPrim (0, 0) (gridTime η (k₁ + 1)) ω) from
      funext (contExpInc_def η (0, 0) (k₁ + 1) N)]
    exact (memLp_ibpPrim_sub (0, 0) (monotone_gridTime hηnn hk1N)).const_mul _
  have hdisc_lp : MemLp (discExpSum η (0, 0) (k₁ + 1) N) 2 (reLDMeasure 1) :=
    memLp_discExpSum hηnn (0, 0) (k₁ + 1) N
  exact (hcont_lp.const_mul (Real.sqrt 8)).sub (hdisc_lp.const_mul (Real.sqrt 2))

private lemma integral_postDiffVal {N k₁ : ℕ} (hk1N : k₁ + 1 ≤ N) :
    ∫ ω, postDiffVal N k₁ ω ∂reLDMeasure 1 = 0 := by
  let η : ℝ := (N : ℝ)⁻¹
  have hηnn : 0 ≤ η := by positivity
  have hcont_lp : MemLp (contExpInc (d := 1) η (0, 0) (k₁ + 1) N) 2 (reLDMeasure 1) := by
    rw [show contExpInc (d := 1) η (0, 0) (k₁ + 1) N = fun ω ↦
        Real.exp (-(gridTime η N : ℝ)) *
          (ibpPrim (0, 0) (gridTime η N) ω - ibpPrim (0, 0) (gridTime η (k₁ + 1)) ω) from
      funext (contExpInc_def η (0, 0) (k₁ + 1) N)]
    exact (memLp_ibpPrim_sub (0, 0) (monotone_gridTime hηnn hk1N)).const_mul _
  have hdisc_lp : MemLp (discExpSum η (0, 0) (k₁ + 1) N) 2 (reLDMeasure 1) :=
    memLp_discExpSum hηnn (0, 0) (k₁ + 1) N
  have hcont_int : ∫ ω, contExpInc (d := 1) η (0, 0) (k₁ + 1) N ω ∂reLDMeasure 1 = 0 := by
    rw [show contExpInc (d := 1) η (0, 0) (k₁ + 1) N = fun ω ↦
        Real.exp (-(gridTime η N : ℝ)) *
          (ibpPrim (0, 0) (gridTime η N) ω - ibpPrim (0, 0) (gridTime η (k₁ + 1)) ω) from
      funext (contExpInc_def η (0, 0) (k₁ + 1) N),
      integral_const_mul,
      integral_ibpPrim_sub (0, 0) (monotone_gridTime hηnn hk1N), mul_zero]
  have hdisc_int : ∫ ω, discExpSum η (0, 0) (k₁ + 1) N ω ∂reLDMeasure 1 = 0 :=
    integral_discExpSum hηnn (0, 0) (k₁ + 1) N
  rw [show postDiffVal N k₁ =
      fun ω ↦ Real.sqrt 8 * contExpInc η (0, 0) (k₁ + 1) N ω -
        Real.sqrt 2 * discExpSum η (0, 0) (k₁ + 1) N ω from funext (postDiffVal_def N k₁),
    integral_sub ((hcont_lp.const_mul _).integrable one_le_two)
      ((hdisc_lp.const_mul _).integrable one_le_two),
    integral_const_mul, integral_const_mul, hcont_int, hdisc_int, mul_zero, mul_zero, sub_zero]

end Decomposition

/-! ### 2. Post-`t₁` Innovation Variance Lower Bound -/

section PostVariance

/-- Lower bound `1 / 10 ≤ E[(discExpSum η (0, 0) (k₁ + 1) N)²]` when `10 ^ 20 ≤ N` and
`k₁ ∈ Ico (N / 4) (N / 2 - 1)`. -/
theorem integral_sq_discExpSum_ge {N k₁ : ℕ} (hN : 10 ^ 20 ≤ N)
    (hk₁ : k₁ ∈ Finset.Ico (N / 4) (N / 2 - 1)) :
    (1 / 10 : ℝ) ≤ ∫ ω, (discExpSum (N : ℝ)⁻¹ (0, 0) (k₁ + 1) N ω) ^ 2 ∂reLDMeasure 1 := by
  let η : ℝ := (N : ℝ)⁻¹
  obtain ⟨hηpos, _, _, _, hk1N⟩ := gridTime_bounds_Ico hN hk₁
  let n : ℕ := N - (k₁ + 1)
  let u : ℕ → ℝ≥0 := fun m ↦ gridTime η (k₁ + 1 + m)
  let c : ℕ → ℝ := fun m ↦ (1 - η) ^ (n - 1 - m)
  have hu : Monotone u := fun a b hab ↦ monotone_gridTime hηpos.le (by omega)
  have hlawW := hasLaw_linearComb_multiWienerCoord (κ := Fin 2 × Fin 1) (0, 0) hu c n
  have hmp : MeasurePreserving (Prod.fst : ReLDSpace 1 → MultiWienerSpace (Fin 2 × Fin 1))
      (reLDMeasure 1) (multiWienerMeasure (Fin 2 × Fin 1)) := by
    rw [reLDMeasure_def]; exact measurePreserving_fst
  have hlaw : HasLaw (discExpSum η (0, 0) (k₁ + 1) N)
      (gaussianReal 0
        (∑ m ∈ Finset.range n, (c m ^ 2 * ((u (m + 1) : ℝ) - (u m : ℝ))).toNNReal))
      (reLDMeasure 1) := by
    rw [show discExpSum η (0, 0) (k₁ + 1) N =
        (fun ω₁ ↦ ∑ m ∈ Finset.range n,
          c m * (multiWienerCoord (0, 0) (u (m + 1)) ω₁ - multiWienerCoord (0, 0) (u m) ω₁)) ∘
        Prod.fst by
      ext ω
      simp only [Function.comp_apply, discExpSum_def, reLDBrownian_apply, n, c, u, add_assoc]]
    exact hlawW.comp hmp.hasLaw
  have hsq_eq : ∫ ω, (discExpSum η (0, 0) (k₁ + 1) N ω) ^ 2 ∂reLDMeasure 1 =
      ∑ m ∈ Finset.range n, ((c m ^ 2 * ((u (m + 1) : ℝ) - (u m : ℝ))).toNNReal : ℝ) := by
    have hv1 := variance_eq_integral hlaw.aemeasurable
    rw [hlaw.integral_eq, integral_id_gaussianReal] at hv1
    simp only [sub_zero] at hv1
    rw [← hv1, hlaw.variance_eq, variance_id_gaussianReal, NNReal.coe_sum]
  rw [hsq_eq]
  have hterm_eq (m : ℕ) :
      ((c m ^ 2 * ((u (m + 1) : ℝ) - (u m : ℝ))).toNNReal : ℝ) =
        η * (1 - η) ^ (2 * (n - 1 - m)) := by
    have hstep : (u (m + 1) : ℝ) - (u m : ℝ) = η := by
      dsimp only [u]
      rw [show k₁ + 1 + (m + 1) = (k₁ + 1 + m) + 1 by ring, gridTime_succ hηpos.le]
      ring
    rw [hstep, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) hηpos.le), mul_comm]
    congr 1
    dsimp only [c]
    rw [← pow_mul, mul_comm (n - 1 - m) 2]
  simp_rw [hterm_eq]
  let S : Finset ℕ := Finset.Ico (n - N / 4) n
  have hS_sub : S ⊆ Finset.range n := fun m hm ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
  have hterm_ge (m : ℕ) (hm : m ∈ S) : η * (1 / 2 : ℝ) ≤ η * (1 - η) ^ (2 * (n - 1 - m)) := by
    have hm_ico := Finset.mem_Ico.mp hm
    let j : ℕ := n - 1 - m
    have hj_lt : j < N / 4 := by dsimp only [j]; omega
    have h2j_le : 2 * j ≤ N / 2 := by omega
    have h2jη : ((2 * j : ℕ) : ℝ) * η ≤ 1 / 2 := by
      have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
      have h1 : (2 : ℝ) * ((2 * j : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by omega : 2 * (2 * j) ≤ N)
      rw [show η = (N : ℝ)⁻¹ from rfl, mul_inv_le_iff₀ hNpos]
      linarith
    have hbern := one_add_mul_le_pow (a := -η) (by linarith) (2 * j)
    have hpow_ge : (1 / 2 : ℝ) ≤ (1 - η) ^ (2 * j) := by
      calc (1 / 2 : ℝ) ≤ 1 - ((2 * j : ℕ) : ℝ) * η := by linarith
        _ = 1 + ((2 * j : ℕ) : ℝ) * (-η) := by ring
        _ ≤ (1 - η) ^ (2 * j) := by rw [sub_eq_add_neg]; exact hbern
    exact mul_le_mul_of_nonneg_left hpow_ge hηpos.le
  have hcard_eq : S.card = N / 4 := by
    dsimp only [S]
    rw [Nat.card_Ico]
    omega
  have hcardη : (1 / 5 : ℝ) ≤ ((N / 4 : ℕ) : ℝ) * η := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have h1 : (N : ℝ) ≤ 4 * ((N / 4 : ℕ) : ℝ) + 3 := by
      exact_mod_cast (by omega : N ≤ 4 * (N / 4) + 3)
    have hmul : (N : ℝ) * η ≤ (4 * ((N / 4 : ℕ) : ℝ) + 3) * η :=
      mul_le_mul_of_nonneg_right h1 hηpos.le
    have hNη : (N : ℝ) * η = 1 := mul_inv_cancel₀ hNpos.ne'
    have hη_small : η ≤ 1 / 10 ^ 20 := by
      rw [show η = (N : ℝ)⁻¹ from rfl, one_div, inv_le_inv₀ hNpos (by positivity)]
      exact_mod_cast hN
    linarith
  calc (1 / 10 : ℝ)
      = (1 / 2 : ℝ) * (1 / 5 : ℝ) := by norm_num
    _ ≤ (1 / 2 : ℝ) * (((N / 4 : ℕ) : ℝ) * η) := mul_le_mul_of_nonneg_left hcardη (by norm_num)
    _ = (S.card : ℝ) * (η * (1 / 2 : ℝ)) := by rw [hcard_eq]; ring
    _ = ∑ _m ∈ S, (η * (1 / 2 : ℝ)) := by simp
    _ ≤ ∑ m ∈ S, η * (1 - η) ^ (2 * (n - 1 - m)) := Finset.sum_le_sum hterm_ge
    _ ≤ ∑ m ∈ Finset.range n, η * (1 - η) ^ (2 * (n - 1 - m)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦
          mul_nonneg hηpos.le (pow_nonneg (by linarith) _)

/-- Variance lower bound `cPostVar ≤ E[(postDiffVal N k₁)²]` when `10 ^ 20 ≤ N` and
`k₁ ∈ Ico (N / 4) (N / 2 - 1)`. -/
theorem integral_sq_postDiffVal_ge {N k₁ : ℕ} (hN : 10 ^ 20 ≤ N)
    (hk₁ : k₁ ∈ Finset.Ico (N / 4) (N / 2 - 1)) :
    cPostVar ≤ ∫ ω, (postDiffVal N k₁ ω) ^ 2 ∂reLDMeasure 1 := by
  let η : ℝ := (N : ℝ)⁻¹
  obtain ⟨hηpos, hη1, _, _, hk1N⟩ := gridTime_bounds_Ico hN hk₁
  let P := reLDMeasure 1
  let A : ReLDSpace 1 → ℝ := fun ω ↦ Real.sqrt 2 * discExpSum η (0, 0) (k₁ + 1) N ω
  let B : ReLDSpace 1 → ℝ :=
    fun ω ↦ Real.sqrt 8 * (contExpInc η (0, 0) (k₁ + 1) N ω - discExpSum η (0, 0) (k₁ + 1) N ω)
  have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hpost_eq : postDiffVal N k₁ = fun ω ↦ A ω + B ω := by
    ext ω
    dsimp only [postDiffVal, A, B]
    rw [hsqrt8]
    ring
  have hA_lp : MemLp A 2 P := (memLp_discExpSum hηpos.le (0, 0) (k₁ + 1) N).const_mul _
  have hcont_lp : MemLp (contExpInc (d := 1) η (0, 0) (k₁ + 1) N) 2 P := by
    rw [show contExpInc (d := 1) η (0, 0) (k₁ + 1) N = fun ω ↦
        Real.exp (-(gridTime η N : ℝ)) *
          (ibpPrim (0, 0) (gridTime η N) ω - ibpPrim (0, 0) (gridTime η (k₁ + 1)) ω) from
      funext (contExpInc_def η (0, 0) (k₁ + 1) N)]
    exact (memLp_ibpPrim_sub (0, 0) (monotone_gridTime hηpos.le hk1N)).const_mul _
  have hB_lp : MemLp B 2 P :=
    (hcont_lp.sub (memLp_discExpSum hηpos.le (0, 0) (k₁ + 1) N)).const_mul _
  have hpost_lp : MemLp (postDiffVal N k₁) 2 P := memLp_postDiffVal hk1N
  have hint_sub : Integrable (fun ω ↦ (1 / 2 : ℝ) * (A ω) ^ 2 - (B ω) ^ 2) P := by
    rw [show (fun ω ↦ (1 / 2 : ℝ) * (A ω) ^ 2 - (B ω) ^ 2) =
        (fun ω ↦ (1 / 2 : ℝ) * (A ω) ^ 2) - fun ω ↦ (B ω) ^ 2 from rfl]
    exact (hA_lp.integrable_sq.const_mul _).sub hB_lp.integrable_sq
  have hpw (ω : ReLDSpace 1) : (1 / 2 : ℝ) * (A ω) ^ 2 - (B ω) ^ 2 ≤ (A ω + B ω) ^ 2 := by
    nlinarith [sq_nonneg (A ω + 2 * B ω)]
  have hA_ge : (1 / 5 : ℝ) ≤ ∫ ω, (A ω) ^ 2 ∂P := by
    rw [show (fun ω ↦ (A ω) ^ 2) = fun ω ↦ 2 * (discExpSum η (0, 0) (k₁ + 1) N ω) ^ 2 by
        ext ω; dsimp only [A]; rw [mul_pow, Real.sq_sqrt (by norm_num)],
      integral_const_mul]
    linarith [integral_sq_discExpSum_ge hN hk₁]
  have hNη : (N : ℝ) * η = 1 := mul_inv_cancel₀ (by positivity)
  have hB_le : ∫ ω, (B ω) ^ 2 ∂P ≤ 24 * η ^ 2 := by
    rw [show (fun ω ↦ (B ω) ^ 2) = fun ω ↦
          8 * (contExpInc η (0, 0) (k₁ + 1) N ω - discExpSum η (0, 0) (k₁ + 1) N ω) ^ 2 by
        ext ω; dsimp only [B]; rw [mul_pow, Real.sq_sqrt (by norm_num)],
      integral_const_mul]
    have hclose := integral_sq_contExpInc_sub_discExpSum_le hηpos hη1 (d := 1) (0, 0) hk1N
      (by rw [hNη])
    linarith
  have hη_sq_le : 24 * η ^ 2 ≤ 1 / 20 := by
    have hη_le20 : η ≤ 1 / 10 ^ 20 := by
      rw [show η = (N : ℝ)⁻¹ from rfl, one_div, inv_le_inv₀ (by positivity) (by positivity)]
      exact_mod_cast hN
    nlinarith [hηpos]
  rw [hpost_eq]
  calc cPostVar = (1 / 2 : ℝ) * (1 / 5 : ℝ) - 1 / 20 := by rw [cPostVar_def]; norm_num
    _ ≤ (1 / 2 : ℝ) * ∫ ω, (A ω) ^ 2 ∂P - ∫ ω, (B ω) ^ 2 ∂P := by linarith
    _ = ∫ ω, ((1 / 2 : ℝ) * (A ω) ^ 2 - (B ω) ^ 2) ∂P := by
        rw [integral_sub (hA_lp.integrable_sq.const_mul _) hB_lp.integrable_sq, integral_const_mul]
    _ ≤ ∫ ω, (A ω + B ω) ^ 2 ∂P := integral_mono hint_sub (hpost_eq ▸ hpost_lp).integrable_sq hpw

end PostVariance

/-! ### 3. Event-Restricted Pathwise Identity and Set-Integral Lower Bound -/

section SetIntegralLowerBound

/-- On `disagreeEvent N k₁`, `contSwitchingBeta` hits regime `1` at the first jump while
`discGridState` stays at `0` through step `N`, so `(β_1 - β_1^η)_(0,0) = preDiffVal + postDiffVal`
almost surely on `disagreeEvent N k₁`. -/
theorem ae_sub_eq_preDiffVal_add_postDiffVal_on_disagreeEvent {N k₁ : ℕ} (hN : 10 ^ 20 ≤ N)
    (hk₁ : k₁ ∈ Finset.Ico (N / 4) (N / 2 - 1)) :
    ∀ᵐ ω ∂reLDMeasure 1, ω ∈ disagreeEvent N k₁ →
      (contSwitchingBeta 1 4 1 0 1 ω).ofLp (0, 0) -
          (discSwitchingBeta (N : ℝ)⁻¹ 1 4 1 0 1 ω).ofLp (0, 0) =
        preDiffVal N k₁ ω + postDiffVal N k₁ ω := by
  let η : ℝ := (N : ℝ)⁻¹
  let t₀ : ℝ≥0 := gridTime η k₁
  let t₁ : ℝ≥0 := gridTime η (k₁ + 1)
  obtain ⟨hηpos, _, hk1_lt, _, hk1N⟩ := gridTime_bounds_Ico hN hk₁
  have hNpos : 0 < N := by omega
  have hgridN : gridTime η N = 1 := gridTime_inv_self hNpos
  have ht₁_le_one : t₁ ≤ 1 := (monotone_gridTime hηpos.le hk1N).trans_eq hgridN
  filter_upwards [contSwitchingBeta_coord_secondInterval_ae (d := 1) 1 4 one_pos 0 1] with
    ω hcont hω
  rw [disagreeEvent_def] at hω
  rcases hω with ⟨he₀, he₁, hres, _, hmark⟩
  have harr1_eq : reLDArrival (d := 1) 1 1 ω = reLDExp 0 ω := by
    rw [reLDArrival_of_pos one_pos, Real.toNNReal_one, div_one, arrival_succ, arrival_zero,
      zero_add]
    simp [reLDExp_apply]
  have harr2_eq : reLDArrival (d := 1) 1 2 ω = reLDExp 0 ω + reLDExp 1 ω := by
    rw [reLDArrival_of_pos one_pos, Real.toNNReal_one, div_one, arrival_succ, arrival_succ,
      arrival_zero, zero_add]
    simp [reLDExp_apply]
  have harr1_gt : t₀ < reLDArrival (d := 1) 1 1 ω := by
    rw [harr1_eq]
    have hpos_half : (0 : ℝ≥0) < (η / 2).toNNReal :=
      NNReal.coe_pos.mp (by rw [Real.coe_toNNReal _ (by positivity)]; positivity)
    exact (lt_add_of_pos_right t₀ hpos_half).trans he₀.1
  have harr1_le : reLDArrival (d := 1) 1 1 ω ≤ t₁ := by
    rw [harr1_eq]; exact he₀.2
  have harr2_gt : (1 : ℝ≥0) < reLDArrival (d := 1) 1 2 ω := by
    rw [harr2_eq]
    have h1_lt : (1 : ℝ≥0) < reLDExp 1 ω := by exact_mod_cast he₁
    exact h1_lt.trans_le (le_add_self)
  have hcont_sw : switchJumpState 1 4 1 0 1 ω = 1 := by
    rw [switchJumpState_succ, switchJumpState_zero]
    dsimp only
    rw [zero_add, sub_zero, phiSwap_twoChain_eq, ← sContVal_def]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hmark.2 h
  have hcont_val : (contSwitchingBeta 1 4 1 0 1 ω).ofLp (0, 0) =
      Real.exp (-((1 : ℝ) - (t₁ : ℝ))) * (contSwitchingBeta 1 4 1 0 t₁ ω).ofLp (0, 0) +
        Real.sqrt 8 * contExpInc η (0, 0) (k₁ + 1) N ω := by
    have hc := hcont harr1_le ht₁_le_one (le_min le_rfl harr2_gt.le) (0, 0)
    rw [hcont_sw, twoChainDiffCol_1_4_one_coord0'] at hc
    simpa only [NNReal.coe_one, contExpInc_def, hgridN] using hc
  have hno_res := discGridState_noResJump hηpos 1 4 one_pos 0 (K := N) (k₁ := k₁)
    hres ⟨harr1_gt, harr1_le⟩ (hgridN.symm ▸ harr2_gt)
  have hzero_before : ∀ k < k₁, discGridState η 1 4 1 0 k ω = 0 :=
    fun k hk ↦ hno_res.1 k (by omega) hk.le
  have hsD_eq : clippedSwapRate (harmonicEnergy 1) 1 4
      (twoChainSplit₀ (discGridBeta η 1 4 1 0 k₁ ω))
      (twoChainSplit₁ (discGridBeta η 1 4 1 0 k₁ ω)) = sDiscVal η k₁ ω := by
    rw [phiSwap_twoChain_eq,
      discConstBeta₀_eq_discGridBeta_of_zeroState hηpos.le 1 4 1 hzero_before (0, 0),
      discConstBeta₀_eq_discGridBeta_of_zeroState hηpos.le 1 4 1 hzero_before (1, 0),
      ← sDiscVal_def]
  have hzero_const : ∀ k, k₁ + 1 ≤ k → k < N → discGridState η 1 4 1 0 k ω = 0 := by
    intro k hk1 hkN
    rw [hno_res.2 k hkN.le hk1, hsD_eq]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hmark.1)
  have hdisc_val : (discSwitchingBeta η 1 4 1 0 1 ω).ofLp (0, 0) =
      (1 - η) ^ (N - (k₁ + 1)) * (discGridBeta η 1 4 1 0 (k₁ + 1) ω).ofLp (0, 0) +
        Real.sqrt 2 * discExpSum η (0, 0) (k₁ + 1) N ω := by
    rw [show (1 : ℝ≥0) = gridTime η N from hgridN.symm, discSwitchingBeta_gridTime hηpos]
    have hd := discGridBeta_coord_constState hηpos.le 1 4 1 0 (k₀ := k₁ + 1) (K := N) hk1N
      hzero_const (0, 0)
    rw [twoChainDiffCol_1_4_zero_coord0'] at hd
    simpa only [discExpSum_def] using hd
  rw [hcont_val, hdisc_val, preDiffVal_def, postDiffVal_def]
  ring

/-- Event-restricted second-moment lower bound:
`cDisagreeProb * η * √η * cPostVar ≤ ∫ in disagreeEvent N k₁, ((β_1 - β_1^η)_(0,0))²`
for `10 ^ 20 ≤ N` and `k₁ ∈ Ico (N / 4) (N / 2 - 1)`. -/
theorem setIntegral_sq_disagreeEvent_ge {N k₁ : ℕ} (hN : 10 ^ 20 ≤ N)
    (hk₁ : k₁ ∈ Finset.Ico (N / 4) (N / 2 - 1)) :
    let η := (N : ℝ)⁻¹
    cDisagreeProb * η * Real.sqrt η * cPostVar ≤
      ∫ ω in disagreeEvent N k₁,
        ((contSwitchingBeta 1 4 1 0 1 ω).ofLp (0, 0) -
          (discSwitchingBeta η 1 4 1 0 1 ω).ofLp (0, 0)) ^ 2 ∂reLDMeasure 1 := by
  intro η
  obtain ⟨hηpos, _, _, _, hk1N⟩ := gridTime_bounds_Ico hN hk₁
  have hNpos : 0 < N := by omega
  let P := reLDMeasure 1
  let E := disagreeEvent N k₁
  let t₁ := gridTime η (k₁ + 1)
  let X := preDiffVal N k₁
  let Y := postDiffVal N k₁
  let χ : ReLDSpace 1 → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hE_full : MeasurableSet[reLDFullClockFiltration 1 t₁] E := measurableSet_disagreeEvent N k₁
  have hE_meas : MeasurableSet E := ((reLDFullClockFiltration 1).le t₁) _ hE_full
  have hX_full : Measurable[reLDFullClockFiltration 1 t₁] X := measurable_preDiffVal hNpos k₁
  have hY_shift : Measurable[reLDShiftSigma 1 (0, 0) t₁] Y :=
    measurable_postDiffVal_shiftSigma hk1N
  have hX_lp : MemLp X 2 P := memLp_preDiffVal hNpos k₁
  have hY_lp : MemLp Y 2 P := memLp_postDiffVal hk1N
  have hχ_full : Measurable[reLDFullClockFiltration 1 t₁] χ :=
    measurable_const.indicator hE_full
  have hχX_full : Measurable[reLDFullClockFiltration 1 t₁] (E.indicator X) :=
    hX_full.indicator hE_full
  have hY2_shift : Measurable[reLDShiftSigma 1 (0, 0) t₁] (fun ω ↦ Y ω ^ 2) :=
    hY_shift.pow_const 2
  have hχ_lp : MemLp χ 2 P := (memLp_const (1 : ℝ)).indicator hE_meas.nullMeasurableSet
  have hχX_lp : MemLp (E.indicator X) 2 P := hX_lp.indicator hE_meas.nullMeasurableSet
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) P := hY_lp.integrable_sq
  have hχY2_int : Integrable (fun ω ↦ χ ω * Y ω ^ 2) P :=
    (hY2_int.indicator hE_meas).congr (.of_forall fun ω ↦ by
      dsimp only [χ, Set.indicator]; split_ifs <;> simp)
  have hχXY_int : Integrable (fun ω ↦ (2 : ℝ) * (E.indicator X ω * Y ω)) P :=
    (hχX_lp.integrable_mul hY_lp).const_mul 2
  have hind := indep_reLDShiftSigma_reLDFullClock 1 (0, 0) t₁
  have hind_χ : IndepFun χ (fun ω ↦ Y ω ^ 2) P := by
    rw [IndepFun_iff_Indep]
    exact (indep_of_indep_of_le_left (indep_of_indep_of_le_right hind hχ_full.comap_le)
      hY2_shift.comap_le).symm
  have hind_χX : IndepFun (E.indicator X) Y P := by
    rw [IndepFun_iff_Indep]
    exact (indep_of_indep_of_le_left (indep_of_indep_of_le_right hind hχX_full.comap_le)
      hY_shift.comap_le).symm
  have hprod1 : ∫ ω, χ ω * Y ω ^ 2 ∂P = (∫ ω, χ ω ∂P) * ∫ ω, Y ω ^ 2 ∂P :=
    hind_χ.integral_fun_mul_eq_mul_integral
      hχ_lp.aestronglyMeasurable hY2_int.aestronglyMeasurable
  have hprod2 : ∫ ω, E.indicator X ω * Y ω ∂P =
      (∫ ω, E.indicator X ω ∂P) * ∫ ω, Y ω ∂P :=
    hind_χX.integral_fun_mul_eq_mul_integral (hχX_lp.aestronglyMeasurable)
      hY_lp.aestronglyMeasurable
  have hχ_eq : ∫ ω, χ ω ∂P = P.real E := by
    rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_one]
  have hXY_lp : MemLp (fun ω ↦ X ω + Y ω) 2 P := hX_lp.add hY_lp
  have hlb_set : ∫ ω in E, (Y ω ^ 2 + 2 * (X ω * Y ω)) ∂P ≤ ∫ ω in E, (X ω + Y ω) ^ 2 ∂P := by
    refine setIntegral_mono_on ?_ hXY_lp.integrable_sq.integrableOn hE_meas fun ω _ ↦
      by nlinarith [sq_nonneg (X ω)]
    refine (hY2_int.integrableOn).add ?_
    exact ((hX_lp.integrable_mul hY_lp).const_mul 2).integrableOn
  have hsplit_eq : ∫ ω in E, (Y ω ^ 2 + 2 * (X ω * Y ω)) ∂P =
      (∫ ω, χ ω * Y ω ^ 2 ∂P) + 2 * ∫ ω, E.indicator X ω * Y ω ∂P := by
    rw [← integral_indicator hE_meas,
      show E.indicator (fun ω ↦ Y ω ^ 2 + 2 * (X ω * Y ω)) =
          fun ω ↦ χ ω * Y ω ^ 2 + 2 * (E.indicator X ω * Y ω) by
        ext ω
        dsimp only [χ, Set.indicator]
        split_ifs <;> ring,
      integral_add hχY2_int hχXY_int, integral_const_mul]
  calc cDisagreeProb * η * Real.sqrt η * cPostVar
      ≤ P.real E * cPostVar :=
        mul_le_mul_of_nonneg_right (disagreeEvent_prob_ge hN hk₁) cPostVar_pos.le
    _ ≤ P.real E * ∫ ω, Y ω ^ 2 ∂P :=
        mul_le_mul_of_nonneg_left (integral_sq_postDiffVal_ge hN hk₁) ENNReal.toReal_nonneg
    _ = (∫ ω, χ ω * Y ω ^ 2 ∂P) + 2 * ∫ ω, E.indicator X ω * Y ω ∂P := by
        rw [hprod1, hχ_eq, hprod2, integral_postDiffVal hk1N, mul_zero, mul_zero, add_zero]
    _ = ∫ ω in E, (Y ω ^ 2 + 2 * (X ω * Y ω)) ∂P := hsplit_eq.symm
    _ ≤ ∫ ω in E, (X ω + Y ω) ^ 2 ∂P := hlb_set
    _ = ∫ ω in E, ((contSwitchingBeta 1 4 1 0 1 ω).ofLp (0, 0) -
          (discSwitchingBeta η 1 4 1 0 1 ω).ofLp (0, 0)) ^ 2 ∂P :=
        setIntegral_congr_ae hE_meas
          ((ae_sub_eq_preDiffVal_add_postDiffVal_on_disagreeEvent hN hk₁).mono
            fun ω h hω ↦ congrArg (· ^ 2) (h hω).symm)

end SetIntegralLowerBound

end

end

end Papers.arxiv_2107_06330
