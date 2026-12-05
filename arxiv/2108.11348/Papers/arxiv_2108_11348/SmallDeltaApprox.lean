module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Non-Parametric Quickest Mean Change Detection", arXiv:2108.11348 (v1),
   https://arxiv.org/abs/2108.11348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11348.KnownPreChange
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.Tilted
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Small-Δ Asymptotic Approximations and MCT Equivalence (Section III-B)

Formalizes Section III-B (`subsec:approx_small_delta`, lines 417–477) of Yuchen Liang and
Venugopal V. Veeravalli, *Non-Parametric Quickest Mean Change Detection* (`arXiv:2108.11348v1`).

## Main declarations

- `existsUnique_smallDeltaTiltParam`, `smallDeltaTiltParam`, `smallDeltaTiltParam_spec`,
  `tendsto_smallDeltaTiltParam_zero`, `smallDeltaTiltParam_sub_isBigO`,
  `smallDeltaTiltParam_sub_isLittleO`, `tendsto_smallDeltaTiltParam_div`: canonical small-`Δ`
  exponential tilt parameter `λ^*(Δ)` solving `κ₀'(λ^*) = μ₀ + 2 Δ` and its Taylor expansion
  `λ^*(Δ) = 2 Δ / σ₀² + O(Δ²)` as `Δ → 0+`.
- `cgf_taylor_zero_isLittleO`, `cgf_taylor_smallDelta_isLittleO`: second-order CGF Taylor
  expansion (`\label{taylor}`).
- `approx_llr_smallDelta_isBigO`, `approx_llr_smallDelta_isLittleO`,
  `knownPre_approx_llr_oDeltaSq_counterexample`: Case 1 erratum for line 440 showing the small-`Δ`
  LLR approximation error is `O(Δ²)` (and `o(Δ)`), together with a sharp `Exp(1)` counterexample
  showing the claimed `o(Δ²)` remainder fails (`error / Δ² → -4 ≠ 0` at `x = 2`).
- `tendsto_klDiv_tiltedPostMeasure_smallDelta`, `klDiv_tiltedPostMeasure_smallDelta_isLittleO`:
  small-`Δ` KL expansion `D(P̃₁ ‖ P₀) = 2 Δ² / σ₀² + o(Δ²)` (`\label{kldivapprox}`).
- `mctThresholdApprox_iff`, `mctThresholdApprox_eq`, `cusumRule_smallDeltaApprox_eq_mctRule`,
  `est_opt_delay_smallDelta`, `est_opt_delay_smallDelta_bounded`: threshold rescaling
  (`\label{balpha}`), identification of the small-`Δ` rule with the MCT (`\label{stat}`), and the
  asymptotic delay expansion `\label{est_opt_delay}`.
- `llr_gaussianReal_ae_volume`, `cusumStat_gaussianReal_ae_eq`, `cusumRule_gaussianReal_ae_eq`:
  Section III-B Remark showing that for `P₀ = 𝒩(μ₀, σ²)` and `P₁ = 𝒩(η, σ²)`, the exact CuSum
  statistic is a constant multiple of the MCT statistic and yields the same stopping rule a.s.

## Source correspondence

From `amain.tex` (`arXiv:2108.11348v1`):

- Section III-B (lines 417–477): `\label{taylor}`, `\label{kldivapprox}`, `\label{balpha}`,
  `\label{stat}`, `\label{est_opt_delay}`, and the Gaussian CuSum Remark (lines 474–476).

## Formalization Notes

See `README.md#formalization-notes`: line 440 writes `o(Δ²)` for the pointwise LLR
approximation error `(λ^* x - κ₀(λ^*)) - (2 Δ / σ₀²)(x - (μ₀ + η) / 2)`. Because
`λ^* - 2 Δ / σ₀²` has a nonzero `O(Δ²)` term proportional to `κ₀'''(0)` (for instance on
`Exp(1)` at `x = 2`), the true error is `O(Δ²)` (`o(Δ)`), not `o(Δ²)`.
-/

public section

open Asymptotics Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_11348

/-! ### Existence, uniqueness, and asymptotics of `λ^*(Δ)` -/

section SmallDeltaTilt

private lemma deriv_cgf_zero_eq_integral {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀)) :
    deriv (cgf id P₀) 0 = ∫ x, x ∂P₀ := by
  rw [deriv_cgf_zero h0]; simp

private lemma iteratedDeriv_two_cgf_zero_eq_variance {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀)) :
    iteratedDeriv 2 (cgf id P₀) 0 = variance id P₀ := by
  rw [← variance_tilted_mul h0]
  simp

/-- Uniqueness of `λ` in `interior (integrableExpSet id P₀)` solving `κ₀'(λ) = η` when
`0 < Var^{P₀}(X)`. -/
theorem smallDeltaTiltParam_unique {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (hσ : 0 < variance id P₀) {lam₁ lam₂ η : ℝ}
    (h₁ : lam₁ ∈ interior (integrableExpSet id P₀))
    (h₂ : lam₂ ∈ interior (integrableExpSet id P₀))
    (he₁ : deriv (cgf id P₀) lam₁ = η) (he₂ : deriv (cgf id P₀) lam₂ = η) : lam₁ = lam₂ := by
  by_contra hne
  have hmono := strictMonoOn_deriv_cgf_interior hσ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hmono h₁ h₂ hlt).ne (he₁.trans he₂.symm)
  · exact (hmono h₂ h₁ hgt).ne (he₂.trans he₁.symm)

/-- For any pre-change law `P₀` with `0 ∈ interior (integrableExpSet id P₀)` and positive
variance, there exists `Δ_max > 0` such that for all `Δ ∈ (0, Δ_max)`, there is a unique
`λ^*(Δ) ∈ interior (integrableExpSet id P₀)` with `λ^*(Δ) > 0` and
`κ₀'(λ^*(Δ)) = μ₀ + 2 Δ`. -/
theorem existsUnique_smallDeltaTiltParam {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀)) (hσ : 0 < variance id P₀) :
    ∃ Δ_max > (0 : ℝ), ∀ Δ ∈ Ioo (0 : ℝ) Δ_max,
      ∃! lam : ℝ, lam ∈ interior (integrableExpSet id P₀) ∧ 0 < lam ∧
        deriv (cgf id P₀) lam = ∫ x, x ∂P₀ + 2 * Δ := by
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  let u := r / 2
  have hu_pos : 0 < u := half_pos hr_pos
  have hu_mem : u ∈ interior (integrableExpSet id P₀) := hr_ball <| by
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hu_pos]
    dsimp [u]; linarith
  have hlt : deriv (cgf id P₀) 0 < deriv (cgf id P₀) u :=
    strictMonoOn_deriv_cgf_interior hσ h0 hu_mem hu_pos
  rw [deriv_cgf_zero_eq_integral h0] at hlt
  refine ⟨(deriv (cgf id P₀) u - ∫ x, x ∂P₀) / 2, by linarith, fun Δ hΔ ↦ ?_⟩
  exact existsUnique_tilted_param_of_gt h0 hσ (by linarith [hΔ.1]) hu_mem hu_pos
    (by linarith [hΔ.2])

/-- Canonical small-`Δ` exponential tilt parameter `λ^*(Δ)` solving `κ₀'(λ^*(Δ)) = μ₀ + 2 Δ`. -/
noncomputable def smallDeltaTiltParam (P₀ : Measure ℝ) (Δ : ℝ) : ℝ :=
  Classical.epsilon (fun lam : ℝ ↦
    lam ∈ interior (integrableExpSet id P₀) ∧ 0 < lam ∧
      deriv (cgf id P₀) lam = ∫ x, x ∂P₀ + 2 * Δ)

/-- Definitional characterization: if `v > 0` in `interior (integrableExpSet id P₀)` solves
`κ₀'(v) = μ₀ + 2 Δ`, then `smallDeltaTiltParam P₀ Δ = v` whenever `0 < Var^{P₀}(X)`. -/
theorem smallDeltaTiltParam_eq_of {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (hσ : 0 < variance id P₀) {Δ v : ℝ}
    (hv : v ∈ interior (integrableExpSet id P₀)) (hv_pos : 0 < v)
    (heq : deriv (cgf id P₀) v = ∫ x, x ∂P₀ + 2 * Δ) :
    smallDeltaTiltParam P₀ Δ = v := by
  have hspec := Classical.epsilon_spec (p := fun lam : ℝ ↦
    lam ∈ interior (integrableExpSet id P₀) ∧ 0 < lam ∧
      deriv (cgf id P₀) lam = ∫ x, x ∂P₀ + 2 * Δ) ⟨v, hv, hv_pos, heq⟩
  exact smallDeltaTiltParam_unique hσ hspec.1 hv hspec.2.2 heq

/-- Eventually as `Δ → 0+`, `smallDeltaTiltParam P₀ Δ` lies in `interior (integrableExpSet id P₀)`,
is strictly positive, and solves `κ₀'(λ^*(Δ)) = μ₀ + 2 Δ`. -/
theorem smallDeltaTiltParam_spec {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀)) (hσ : 0 < variance id P₀) :
    ∀ᶠ Δ in 𝓝[>] (0 : ℝ),
      smallDeltaTiltParam P₀ Δ ∈ interior (integrableExpSet id P₀) ∧
        0 < smallDeltaTiltParam P₀ Δ ∧
        deriv (cgf id P₀) (smallDeltaTiltParam P₀ Δ) = ∫ x, x ∂P₀ + 2 * Δ := by
  obtain ⟨Δ_max, hΔ_max, hex⟩ := existsUnique_smallDeltaTiltParam h0 hσ
  filter_upwards [Ioo_mem_nhdsGT hΔ_max] with Δ hΔ
  obtain ⟨lam, hlam, _⟩ := hex Δ hΔ
  have heq := smallDeltaTiltParam_eq_of hσ hlam.1 hlam.2.1 hlam.2.2
  simpa only [heq] using hlam

/-- As `Δ → 0+`, `smallDeltaTiltParam P₀ Δ → 0`. -/
theorem tendsto_smallDeltaTiltParam_zero {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀)) (hσ : 0 < variance id P₀) :
    Tendsto (smallDeltaTiltParam P₀) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := min (ε / 2) (r / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hr_pos)
  have hδ_mem : δ ∈ interior (integrableExpSet id P₀) := hr_ball <| by
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hr_pos)
  have hlt : ∫ x, x ∂P₀ < deriv (cgf id P₀) δ := by
    rw [← deriv_cgf_zero_eq_integral h0]
    exact strictMonoOn_deriv_cgf_interior hσ h0 hδ_mem hδ_pos
  have hΔ₁ : 0 < (deriv (cgf id P₀) δ - ∫ x, x ∂P₀) / 2 := by linarith
  filter_upwards [smallDeltaTiltParam_spec h0 hσ, Ioo_mem_nhdsGT hΔ₁] with Δ hspec hΔ
  have hlt_lam : smallDeltaTiltParam P₀ Δ < δ := by
    by_contra hge
    push Not at hge
    have hmono := (strictMonoOn_deriv_cgf_interior hσ).monotoneOn hδ_mem hspec.1 hge
    linarith [hspec.2.2, hΔ.2]
  rw [Real.dist_eq, sub_zero, abs_of_pos hspec.2.1]
  exact hlt_lam.trans ((min_le_left _ _).trans_lt (half_lt_self hε))

/-- Second-order Taylor bound for `λ^*(Δ)`:
`λ^*(Δ) - 2 Δ / σ₀² = O(Δ²)` as `Δ → 0+`. -/
theorem smallDeltaTiltParam_sub_isBigO {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀)) (hσ : 0 < variance id P₀) :
    (fun Δ : ℝ ↦ smallDeltaTiltParam P₀ Δ - 2 * Δ / variance id P₀) =O[𝓝[>] 0]
      fun Δ : ℝ ↦ Δ ^ 2 := by
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  let b := r / 2
  have hb_pos : 0 < b := half_pos hr_pos
  have hIcc_sub : Icc 0 b ⊆ interior (integrableExpSet id P₀) := fun v hv ↦ hr_ball <| by
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hv.1]
    exact hv.2.trans_lt (half_lt_self hr_pos)
  have hcd_cgf : ContDiffOn ℝ 3 (cgf id P₀) (Icc 0 b) :=
    ((analyticOnNhd_cgf.contDiffOn isOpen_interior.uniqueDiffOn).mono hIcc_sub).of_le le_top
  have hcd_deriv : ContDiffOn ℝ 2 (deriv (cgf id P₀)) (Icc 0 b) := by
    have hIcc_deriv : ContDiffOn ℝ 2 (derivWithin (cgf id P₀) (Icc 0 b)) (Icc 0 b) :=
      hcd_cgf.derivWithin (uniqueDiffOn_Icc hb_pos) (by norm_num)
    refine hIcc_deriv.congr fun v hv ↦ ?_
    exact ((analyticOnNhd_cgf v (hIcc_sub hv)).differentiableAt.derivWithin
      (uniqueDiffOn_Icc hb_pos v hv)).symm
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (n := 1) hcd_deriv
  let C' := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right _ _
  have htay_eq : ∀ v, taylorWithinEval (deriv (cgf id P₀)) 1 (Icc 0 b) 0 v =
      ∫ x, x ∂P₀ + variance id P₀ * v := fun v ↦ by
    rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one,
      (analyticOnNhd_cgf.deriv 0 h0).differentiableAt.derivWithin
        (uniqueDiffOn_Icc hb_pos 0 (left_mem_Icc.mpr hb_pos.le)),
      deriv_cgf_zero_eq_integral h0]
    have h2 : deriv (deriv (cgf id P₀)) 0 = variance id P₀ := by
      rw [← iteratedDeriv_one (f := cgf id P₀), ← iteratedDeriv_succ]
      exact iteratedDeriv_two_cgf_zero_eq_variance h0
    rw [h2]
    simp [smul_eq_mul, mul_comm v]
  let σ₀Sq := variance id P₀
  let K := C' * (4 / σ₀Sq) ^ 2 / σ₀Sq
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hlam_lim := tendsto_smallDeltaTiltParam_zero h0 hσ
  have hlam_le_b : ∀ᶠ Δ in 𝓝[>] 0, smallDeltaTiltParam P₀ Δ ≤ b :=
    hlam_lim.eventually (ge_mem_nhds hb_pos)
  have hlam_small : ∀ᶠ Δ in 𝓝[>] 0, C' * smallDeltaTiltParam P₀ Δ ≤ σ₀Sq / 2 := by
    have ht : Tendsto (fun Δ ↦ C' * smallDeltaTiltParam P₀ Δ) (𝓝[>] 0) (𝓝 0) := by
      simpa using hlam_lim.const_mul C'
    exact ht.eventually (ge_mem_nhds (half_pos hσ))
  refine IsBigO.of_bound K ?_
  filter_upwards [smallDeltaTiltParam_spec h0 hσ, hlam_le_b, hlam_small, self_mem_nhdsWithin] with
    Δ hspec hle_b hsmall hΔ_pos
  have hrem : |2 * Δ - σ₀Sq * smallDeltaTiltParam P₀ Δ| ≤ C' * smallDeltaTiltParam P₀ Δ ^ 2 := by
    have hmem : smallDeltaTiltParam P₀ Δ ∈ Icc 0 b := ⟨hspec.2.1.le, hle_b⟩
    have hbound := hC (smallDeltaTiltParam P₀ Δ) hmem
    rw [htay_eq, hspec.2.2, sub_zero, Real.norm_eq_abs] at hbound
    have heq : ∫ x, x ∂P₀ + 2 * Δ - (∫ x, x ∂P₀ + σ₀Sq * smallDeltaTiltParam P₀ Δ) =
        2 * Δ - σ₀Sq * smallDeltaTiltParam P₀ Δ := by ring
    rw [heq] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
  have hlam_le_4 : smallDeltaTiltParam P₀ Δ ≤ 4 * Δ / σ₀Sq := by
    have h1 : σ₀Sq * smallDeltaTiltParam P₀ Δ - 2 * Δ ≤ (σ₀Sq / 2) * smallDeltaTiltParam P₀ Δ := by
      have habs := (abs_le.mp hrem).1
      nlinarith [hsmall, hspec.2.1.le, sq_nonneg (smallDeltaTiltParam P₀ Δ)]
    have h2 : (σ₀Sq / 2) * smallDeltaTiltParam P₀ Δ ≤ 2 * Δ := by linarith
    exact (le_div_iff₀ hσ).mpr (by linarith)
  have hdiv_le : |smallDeltaTiltParam P₀ Δ - 2 * Δ / σ₀Sq| ≤
      C' * smallDeltaTiltParam P₀ Δ ^ 2 / σ₀Sq := by
    have heq : smallDeltaTiltParam P₀ Δ - 2 * Δ / σ₀Sq =
        -(2 * Δ - σ₀Sq * smallDeltaTiltParam P₀ Δ) / σ₀Sq := by
      rw [neg_sub, sub_div, mul_div_cancel_left₀ _ hσ.ne']
    rw [heq, abs_div, abs_neg, abs_of_pos hσ]
    exact div_le_div_of_nonneg_right hrem hσ.le
  have hsq_le : smallDeltaTiltParam P₀ Δ ^ 2 ≤ (4 * Δ / σ₀Sq) ^ 2 :=
    pow_le_pow_left₀ hspec.2.1.le hlam_le_4 2
  have hrhs_le : C' * smallDeltaTiltParam P₀ Δ ^ 2 / σ₀Sq ≤ K * Δ ^ 2 := by
    calc C' * smallDeltaTiltParam P₀ Δ ^ 2 / σ₀Sq
        ≤ C' * (4 * Δ / σ₀Sq) ^ 2 / σ₀Sq := by gcongr
      _ = K * Δ ^ 2 := by dsimp [K]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg Δ)]
  exact hdiv_le.trans hrhs_le

/-- First-order small-`Δ` asymptotic `λ^*(Δ) = 2 Δ / σ₀² + o(Δ)` (line 434). -/
theorem smallDeltaTiltParam_sub_isLittleO {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀)) (hσ : 0 < variance id P₀) :
    (fun Δ : ℝ ↦ smallDeltaTiltParam P₀ Δ - 2 * Δ / variance id P₀) =o[𝓝[>] 0] id := by
  have hsq : (fun Δ : ℝ ↦ Δ ^ 2) =o[𝓝[>] 0] id := by
    refine (isLittleO_iff_tendsto (fun Δ hΔ ↦ by simp_all)).mpr ?_
    have h0' : Tendsto (fun Δ : ℝ ↦ Δ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    exact (h0'.congr' (by
      filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : 0 < Δ)
      rw [id_eq, pow_two, mul_div_cancel_right₀ Δ hΔ.ne']))
  exact (smallDeltaTiltParam_sub_isBigO h0 hσ).trans_isLittleO hsq

/-- Ratio limit `λ^*(Δ) / (2 Δ / σ₀²) → 1` as `Δ → 0+`. -/
theorem tendsto_smallDeltaTiltParam_div {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀)) (hσ : 0 < variance id P₀) :
    Tendsto (fun Δ : ℝ ↦ smallDeltaTiltParam P₀ Δ / (2 * Δ / variance id P₀))
      (𝓝[>] 0) (𝓝 1) := by
  have ho := (smallDeltaTiltParam_sub_isLittleO h0 hσ).tendsto_div_nhds_zero
  have hscaled : Tendsto
      (fun Δ : ℝ ↦ (variance id P₀ / 2) * ((smallDeltaTiltParam P₀ Δ - 2 * Δ / variance id P₀) / Δ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ho.const_mul (variance id P₀ / 2)
  have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.add hscaled
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : 0 < Δ)
  field_simp [hΔ.ne', hσ.ne']
  ring

end SmallDeltaTilt

/-! ### CGF Taylor expansion (`\label{taylor}`), approximate LLR, and KL expansion -/

section SmallDeltaExpansions

/-- Second-order Taylor expansion (`\label{taylor}`, lines 424–428):
`κ₀(λ) = μ₀ λ + (σ₀² / 2) λ² + o(λ²)` as `λ → 0`. -/
theorem cgf_taylor_zero_isLittleO {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀)) :
    (fun v : ℝ ↦ knownPreCgf P₀ v - ((∫ x, x ∂P₀) * v + (variance id P₀ / 2) * v ^ 2))
      =o[𝓝 0] (fun v : ℝ ↦ v ^ 2) := by
  let S := interior (integrableExpSet id P₀)
  have htay := taylor_isLittleO (f := cgf id P₀) (x₀ := 0) (n := 2)
    convex_integrableExpSet.interior h0
    ((analyticOnNhd_cgf.contDiffOn isOpen_interior.uniqueDiffOn).of_le le_top)
  rw [isOpen_interior.nhdsWithin_eq h0] at htay
  have hpoly : ∀ v : ℝ, taylorWithinEval (cgf id P₀) 2 S 0 v =
      (∫ x, x ∂P₀) * v + (variance id P₀ / 2) * v ^ 2 := fun v ↦ by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval, cgf_zero, zero_add]
    have h1 : iteratedDerivWithin 1 (cgf id P₀) S 0 = ∫ x, x ∂P₀ := by
      rw [iteratedDerivWithin_one,
        (analyticAt_cgf h0).differentiableAt.derivWithin (isOpen_interior.uniqueDiffOn 0 h0),
        deriv_cgf_zero h0, probReal_univ, div_one]
      rfl
    have h2 : iteratedDerivWithin 2 (cgf id P₀) S 0 = variance id P₀ := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (isOpen_interior.uniqueDiffOn)
        ((analyticAt_cgf h0).contDiffAt) h0, ← variance_tilted_mul h0]
      simp
    rw [h1, h2, Nat.factorial_zero, Nat.factorial_one, sub_zero, pow_one]
    norm_num [smul_eq_mul]
    ring
  change ∀ v : ℝ, taylorWithinEval (cgf id P₀) 2 (interior (integrableExpSet id P₀)) 0 v =
      (∫ x, x ∂P₀) * v + (variance id P₀ / 2) * v ^ 2 at hpoly
  simpa only [knownPreCgf_apply, hpoly, sub_zero] using htay

/-- Second-order CGF Taylor expansion evaluated along `λ^*(Δ)` as `Δ → 0+` (`\label{taylor}`):
`κ₀(λ^*(Δ)) = μ₀ λ^*(Δ) + (σ₀² / 2) (λ^*(Δ))² + o((λ^*(Δ))²)`. -/
theorem cgf_taylor_smallDelta_isLittleO {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀)) (hσ : 0 < variance id P₀) :
    (fun Δ : ℝ ↦ knownPreCgf P₀ (smallDeltaTiltParam P₀ Δ) -
      ((∫ x, x ∂P₀) * smallDeltaTiltParam P₀ Δ +
        (variance id P₀ / 2) * smallDeltaTiltParam P₀ Δ ^ 2))
      =o[𝓝[>] 0] (fun Δ : ℝ ↦ smallDeltaTiltParam P₀ Δ ^ 2) :=
  (cgf_taylor_zero_isLittleO h0).comp_tendsto (tendsto_smallDeltaTiltParam_zero h0 hσ)

/-- **Repaired Section III-B LLR approximation (line 440)**: for fixed `x : ℝ`,
`λ^*(Δ) x - κ₀(λ^*(Δ)) = (2 Δ / σ₀²)(x - (μ₀ + η) / 2) + O(Δ²)` (and hence `+ o(Δ)`) as `Δ → 0+`,
where `η = μ₀ + 2 Δ`. -/
theorem approx_llr_smallDelta_isBigO {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀)) (hσ : 0 < variance id P₀) (x : ℝ) :
    (fun Δ : ℝ ↦
      (smallDeltaTiltParam P₀ Δ * x - knownPreCgf P₀ (smallDeltaTiltParam P₀ Δ)) -
        (2 * Δ / variance id P₀) * (x - (∫ y, y ∂P₀ + (∫ y, y ∂P₀ + 2 * Δ)) / 2))
      =O[𝓝[>] 0] (fun Δ : ℝ ↦ Δ ^ 2) := by
  let μ₀ := ∫ y, y ∂P₀
  let σ₀Sq := variance id P₀
  let lam := smallDeltaTiltParam P₀
  have hlam_big : lam =O[𝓝[>] 0] (fun Δ : ℝ ↦ Δ) := by
    have ht : (fun Δ : ℝ ↦ (2 / σ₀Sq) * Δ) =O[𝓝[>] 0] (fun Δ : ℝ ↦ Δ) :=
      (isBigO_refl _ _).const_mul_left _
    refine IsBigO.congr' ((smallDeltaTiltParam_sub_isLittleO h0 hσ).isBigO.add ht)
      (Eventually.of_forall fun Δ ↦ ?_) EventuallyEq.rfl
    dsimp [lam]; ring
  have hlam_sq_big : (fun Δ : ℝ ↦ lam Δ ^ 2) =O[𝓝[>] 0] (fun Δ : ℝ ↦ Δ ^ 2) :=
    hlam_big.pow 2
  have h1 : (fun Δ : ℝ ↦ (lam Δ - 2 * Δ / σ₀Sq) * (x - μ₀)) =O[𝓝[>] 0] (fun Δ : ℝ ↦ Δ ^ 2) :=
    ((smallDeltaTiltParam_sub_isBigO h0 hσ).const_mul_left (x - μ₀)).congr_left
      fun Δ ↦ mul_comm _ _
  have h2 : (fun Δ : ℝ ↦ knownPreCgf P₀ (lam Δ) - (μ₀ * lam Δ + (σ₀Sq / 2) * lam Δ ^ 2))
      =O[𝓝[>] 0] (fun Δ : ℝ ↦ Δ ^ 2) :=
    (cgf_taylor_smallDelta_isLittleO h0 hσ).isBigO.trans hlam_sq_big
  have h3_sum : (fun Δ : ℝ ↦ lam Δ + 2 * Δ / σ₀Sq) =O[𝓝[>] 0] (fun Δ : ℝ ↦ Δ) :=
    hlam_big.add ((isBigO_refl _ _).const_mul_left (2 / σ₀Sq) |>.congr_left fun Δ ↦ by ring)
  have h3_pow : (fun Δ : ℝ ↦ (σ₀Sq / 2) * (lam Δ ^ 2 - (2 * Δ / σ₀Sq) ^ 2))
      =O[𝓝[>] 0] (fun Δ : ℝ ↦ Δ ^ 2) := by
    have hΔ_sq : (fun Δ : ℝ ↦ Δ ^ 2 * Δ) =O[𝓝[>] 0] (fun Δ : ℝ ↦ Δ ^ 2) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with Δ hΔ
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hΔ.1),
        abs_of_pos hΔ.1]
      nlinarith [sq_nonneg Δ, hΔ.2]
    have hmul := (smallDeltaTiltParam_sub_isBigO h0 hσ).mul h3_sum
    have hmul' : (fun Δ : ℝ ↦ (σ₀Sq / 2) * ((lam Δ - 2 * Δ / σ₀Sq) * (lam Δ + 2 * Δ / σ₀Sq)))
        =O[𝓝[>] 0] (fun Δ : ℝ ↦ Δ ^ 2) :=
      (hmul.trans hΔ_sq).const_mul_left (σ₀Sq / 2)
    refine hmul'.congr_left fun Δ ↦ by ring
  refine ((h1.sub h2).sub h3_pow).congr_left fun Δ ↦ ?_
  dsimp [lam, μ₀, σ₀Sq]; field_simp [hσ.ne']; ring

/-- Little-`o(Δ)` version of the repaired LLR approximation (line 440). -/
theorem approx_llr_smallDelta_isLittleO {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀)) (hσ : 0 < variance id P₀) (x : ℝ) :
    (fun Δ : ℝ ↦
      (smallDeltaTiltParam P₀ Δ * x - knownPreCgf P₀ (smallDeltaTiltParam P₀ Δ)) -
        (2 * Δ / variance id P₀) * (x - (∫ y, y ∂P₀ + (∫ y, y ∂P₀ + 2 * Δ)) / 2))
      =o[𝓝[>] 0] id := by
  have hsq : (fun Δ : ℝ ↦ Δ ^ 2) =o[𝓝[>] 0] id := by
    refine (isLittleO_iff_tendsto (fun Δ hΔ ↦ by simp_all)).mpr ?_
    exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' (by
      filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : 0 < Δ)
      rw [id_eq, pow_two, mul_div_cancel_right₀ Δ hΔ.ne'])
  exact (approx_llr_smallDelta_isBigO h0 hσ x).trans_isLittleO hsq

/-- **Case 1 Erratum (`knownPre_approx_llr_oDeltaSq_counterexample`)**: for `P₀ = expMeasure 1`
(`μ₀ = 1`, `σ₀² = 1`, `P₀ ≪ volume`, `0 ∈ interior (Iio 1)`), the approximation error in line 440
of `amain.tex` satisfies `error(Δ, y) / Δ² → 4 (1 - y)` as `Δ → 0+`, failing `o(Δ²)` `P₀`-a.e.
and in particular at the topological support point `x = 2` (`error / Δ² → -4 ≠ 0`). -/
theorem knownPre_approx_llr_oDeltaSq_counterexample :
    ∃ (P₀ : Measure ℝ) (_ : IsProbabilityMeasure P₀) (x : ℝ),
      P₀ ≪ volume ∧
      0 ∈ interior (integrableExpSet id P₀) ∧
      0 < variance id P₀ ∧
      (∀ r > (0 : ℝ), 0 < P₀ (Metric.ball x r)) ∧
      Tendsto (fun Δ : ℝ ↦
        ((smallDeltaTiltParam P₀ Δ * x - knownPreCgf P₀ (smallDeltaTiltParam P₀ Δ)) -
          (2 * Δ / variance id P₀) * (x - (∫ y, y ∂P₀ + (∫ y, y ∂P₀ + 2 * Δ)) / 2)) / Δ ^ 2)
        (𝓝[>] 0) (𝓝 (-4)) ∧
      (∀ᵐ y ∂P₀, ¬ ((fun Δ : ℝ ↦
        (smallDeltaTiltParam P₀ Δ * y - knownPreCgf P₀ (smallDeltaTiltParam P₀ Δ)) -
          (2 * Δ / variance id P₀) * (y - (∫ z, z ∂P₀ + (∫ z, z ∂P₀ + 2 * Δ)) / 2))
        =o[𝓝[>] 0] (fun Δ : ℝ ↦ Δ ^ 2))) ∧
      ¬ ((fun Δ : ℝ ↦
        (smallDeltaTiltParam P₀ Δ * x - knownPreCgf P₀ (smallDeltaTiltParam P₀ Δ)) -
          (2 * Δ / variance id P₀) * (x - (∫ y, y ∂P₀ + (∫ y, y ∂P₀ + 2 * Δ)) / 2))
        =o[𝓝[>] 0] (fun Δ : ℝ ↦ Δ ^ 2)) := by
  let P₀ : Measure ℝ := expMeasure 1
  have _ : IsProbabilityMeasure P₀ := isProbabilityMeasure_expMeasure one_pos
  have hP₀_ac : P₀ ≪ volume := by
    rw [show P₀ = volume.withDensity (exponentialPDF 1) from
      TauCeti.Probability.expMeasure_eq_withDensity 1]
    exact withDensity_absolutelyContinuous _ _
  have hexp : integrableExpSet id P₀ = Iio 1 :=
    TauCeti.Probability.integrableExpSet_id_expMeasure one_pos
  have hint : interior (integrableExpSet id P₀) = Iio 1 := by rw [hexp, interior_Iio]
  have h0 : 0 ∈ interior (integrableExpSet id P₀) := by rw [hint]; norm_num
  have hmean : ∫ y, y ∂P₀ = 1 := by
    simp [P₀]
  have hvar : variance id P₀ = 1 := by
    simp [P₀]
  have hvar_pos : 0 < variance id P₀ := by rw [hvar]; exact one_pos
  have hcgf_eq : ∀ t < (1 : ℝ), cgf id P₀ t = -Real.log (1 - t) := fun t ht ↦ by
    rw [TauCeti.Probability.cgf_id_expMeasure one_pos ht, one_div, Real.log_inv]
  have hderiv_eq : ∀ t < (1 : ℝ), deriv (cgf id P₀) t = (1 - t)⁻¹ := fun t ht ↦ by
    have hev : cgf id P₀ =ᶠ[𝓝 t] fun s : ℝ ↦ -Real.log (1 - s) := by
      filter_upwards [Iio_mem_nhds ht] with s hs using hcgf_eq s hs
    have h1_sub : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
    have hder : HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) (1 - t)⁻¹ t := by
      have hid : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
        (hasDerivAt_id t).const_sub (1 : ℝ)
      have hlog := hid.log h1_sub
      convert hlog.neg using 1
      ring
    exact hev.deriv_eq ▸ hder.deriv
  have hlam_eq : ∀ {Δ : ℝ}, 0 < Δ → smallDeltaTiltParam P₀ Δ = 2 * Δ / (1 + 2 * Δ) := by
    intro Δ hΔ
    let v := 2 * Δ / (1 + 2 * Δ)
    have hden : 0 < 1 + 2 * Δ := by linarith
    have hv_pos : 0 < v := div_pos (by linarith) hden
    have hv_lt : v < 1 := (div_lt_one hden).mpr (by linarith)
    have hv_mem : v ∈ interior (integrableExpSet id P₀) := by rw [hint]; exact hv_lt
    have hv_deriv : deriv (cgf id P₀) v = ∫ y, y ∂P₀ + 2 * Δ := by
      rw [hderiv_eq v hv_lt, hmean]
      dsimp [v]; field_simp [hden.ne']; ring
    exact smallDeltaTiltParam_eq_of hvar_pos hv_mem hv_pos hv_deriv
  have hlog_tay : (fun u : ℝ ↦ Real.log (1 + u) - (u - u ^ 2 / 2)) =o[𝓝 0] (fun u : ℝ ↦ u ^ 2) := by
    let g : ℝ → ℝ := fun u ↦ Real.log (1 + u)
    have hcd : ContDiffOn ℝ 2 g (Ioo (-1) 1) := by
      refine ContDiffOn.log ?_ fun u hu ↦ by linarith [hu.1]
      exact (contDiffOn_const.add contDiffOn_id)
    have htay := taylor_isLittleO (convex_Ioo (-1) 1) (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1) hcd
    rw [isOpen_Ioo.nhdsWithin_eq (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)] at htay
    have hpoly : ∀ u : ℝ, taylorWithinEval g 2 (Ioo (-1) 1) 0 u = u - u ^ 2 / 2 := fun u ↦ by
      have hdg : deriv g =ᶠ[𝓝 (0 : ℝ)] fun s : ℝ ↦ (1 + s)⁻¹ := by
        filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with s hs
        have hs' : -1 < s := mem_Ioi.mp hs
        have hd : HasDerivAt g (1 + s)⁻¹ s := by
          rw [← one_div]
          exact ((hasDerivAt_id s).const_add (1 : ℝ)).log (by dsimp; linarith)
        exact hd.deriv
      have hd1 : deriv g 0 = 1 := by
        rw [hdg.self_of_nhds]; norm_num
      have hd2 : deriv (deriv g) 0 = -1 := by
        have hd' : HasDerivAt (fun s : ℝ ↦ (1 + s)⁻¹) (-1) 0 := by
          rw [show (-1 : ℝ) = -1 / (1 + 0) ^ 2 by norm_num]
          exact ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).inv (by norm_num)
        exact hdg.deriv_eq ▸ hd'.deriv
      have hcd_at : ContDiffAt ℝ 2 g 0 := hcd.contDiffAt (Ioo_mem_nhds (by norm_num) (by norm_num))
      rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
      simp only [Nat.zero_add, Nat.reduceAdd]
      rw [iteratedDerivWithin_eq_iteratedDeriv (n := 1) isOpen_Ioo.uniqueDiffOn
          (hcd_at.of_le (by norm_num)) (by norm_num),
        iteratedDerivWithin_eq_iteratedDeriv (n := 2) isOpen_Ioo.uniqueDiffOn hcd_at (by norm_num),
        iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2]
      dsimp [g]; norm_num [smul_eq_mul]; ring
    simpa only [g, hpoly, sub_zero] using htay
  have hlog_2Δ : Tendsto
      (fun Δ : ℝ ↦ (Real.log (1 + 2 * Δ) - (2 * Δ - 2 * Δ ^ 2)) / Δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have ht_2Δ : Tendsto (fun Δ : ℝ ↦ 2 * Δ) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun Δ : ℝ ↦ 2 * Δ) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hcomp := (hlog_tay.comp_tendsto ht_2Δ).tendsto_div_nhds_zero
    have h4 := (hcomp.const_mul (4 : ℝ)).congr'
      (f₂ := fun Δ : ℝ ↦ (Real.log (1 + 2 * Δ) - (2 * Δ - 2 * Δ ^ 2)) / Δ ^ 2) (by
        filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : 0 < Δ)
        dsimp [Function.comp_def]
        field_simp [hΔ.ne']
        ring)
    rwa [mul_zero] at h4
  have hball_pos : ∀ r > (0 : ℝ), 0 < P₀ (Metric.ball (2 : ℝ) r) := by
    intro r hr
    let δ := min (r / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos hr) one_pos
    let a : ℝ := 2 - δ
    let b : ℝ := 2
    have ha_nn : 0 ≤ a := by dsimp [a, δ]; linarith [min_le_right (r / 2) 1]
    have hab : a < b := by dsimp [a, b]; linarith
    have hsub : Ioc a b ⊆ Metric.ball (2 : ℝ) r := by
      intro y hy
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hδ_le : δ ≤ r / 2 := min_le_left _ _
      constructor <;> dsimp [a, b] at hy <;> linarith [hy.1, hy.2]
    have hsplit : Ioi a = Ioc a b ∪ Ioi b := by
      ext y; simp only [mem_Ioi, mem_union, mem_Ioc]
      exact ⟨fun h ↦ (le_or_gt y b).imp (fun hle ↦ ⟨h, hle⟩) id,
        fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ hab.trans h2)⟩
    have hdisj : Disjoint (Ioc a b) (Ioi b) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    have hmeas_eq : P₀ (Ioi a) = P₀ (Ioc a b) + P₀ (Ioi b) := by
      rw [hsplit, measure_union hdisj measurableSet_Ioi]
    have hb_nn : 0 ≤ b := by dsimp [b]; norm_num
    have hlt_meas : P₀ (Ioi b) < P₀ (Ioi a) := by
      rw [show P₀ = expMeasure 1 from rfl,
        TauCeti.Probability.measure_Ioi_expMeasure one_pos a,
        TauCeti.Probability.measure_Ioi_expMeasure one_pos b]
      simp only [ha_nn, hb_nn, ite_true, one_mul]
      exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr
        (Real.exp_lt_exp.mpr (by linarith))
    have hIoc_pos : 0 < P₀ (Ioc a b) := by
      by_contra h0_le
      have h0_eq : P₀ (Ioc a b) = 0 := le_antisymm (not_lt.mp h0_le) _root_.zero_le
      rw [h0_eq, zero_add] at hmeas_eq
      exact hlt_meas.ne hmeas_eq.symm
    exact hIoc_pos.trans_le (measure_mono hsub)
  have hlim_of : ∀ y : ℝ, Tendsto (fun Δ : ℝ ↦
      ((smallDeltaTiltParam P₀ Δ * y - knownPreCgf P₀ (smallDeltaTiltParam P₀ Δ)) -
        (2 * Δ / variance id P₀) * (y - (∫ z, z ∂P₀ + (∫ z, z ∂P₀ + 2 * Δ)) / 2)) / Δ ^ 2)
      (𝓝[>] 0) (𝓝 (4 * (1 - y))) := by
    intro y
    have hrat_lim : Tendsto (fun Δ : ℝ ↦ 8 * y * Δ / (1 + 2 * Δ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun Δ : ℝ ↦ 8 * y * Δ / (1 + 2 * Δ)) 0 := by
        fun_prop (disch := norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hcomb := (hrat_lim.add_const (4 * (1 - y))).sub hlog_2Δ
    rw [zero_add, sub_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : 0 < Δ)
    have hden : 0 < 1 + 2 * Δ := by linarith
    have hv_lt : 2 * Δ / (1 + 2 * Δ) < 1 := (div_lt_one hden).mpr (by linarith)
    have hone_sub : 1 - 2 * Δ / (1 + 2 * Δ) = (1 + 2 * Δ)⁻¹ := by
      field_simp [hden.ne']; ring
    rw [hlam_eq hΔ, knownPreCgf_apply, hcgf_eq _ hv_lt, hone_sub, Real.log_inv, hvar, hmean]
    field_simp [hΔ.ne', hden.ne']
    ring
  have hfail : ∀ y : ℝ, y ≠ 1 →
      ¬ ((fun Δ : ℝ ↦
        (smallDeltaTiltParam P₀ Δ * y - knownPreCgf P₀ (smallDeltaTiltParam P₀ Δ)) -
          (2 * Δ / variance id P₀) * (y - (∫ z, z ∂P₀ + (∫ z, z ∂P₀ + 2 * Δ)) / 2))
        =o[𝓝[>] 0] (fun Δ : ℝ ↦ Δ ^ 2)) := by
    intro y hy ho
    have heq_lim := tendsto_nhds_unique (hlim_of y) ho.tendsto_div_nhds_zero
    exact hy (by linarith)
  have hae_ne : ∀ᵐ y ∂P₀, y ≠ 1 := by
    rw [ae_iff, show {y : ℝ | ¬ y ≠ 1} = {1} from by ext; simp]
    exact measure_singleton (1 : ℝ)
  have hlim2 := hlim_of 2
  rw [show (4 * (1 - (2 : ℝ)) : ℝ) = -4 by norm_num] at hlim2
  exact ⟨P₀, inferInstance, 2, hP₀_ac, h0, hvar_pos, hball_pos, hlim2,
    hae_ne.mono fun y hy ↦ hfail y hy, hfail 2 (by norm_num)⟩

/-- Small-`Δ` KL divergence ratio limit (`\label{kldivapprox}`, line 445):
`D(P̃₁(Δ) ‖ P₀) / (2 Δ² / σ₀²) → 1` as `Δ → 0+`. -/
theorem tendsto_klDiv_tiltedPostMeasure_smallDelta {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀)) (hσ : 0 < variance id P₀) :
    Tendsto (fun Δ : ℝ ↦
      (klDiv (tiltedPostMeasure P₀ (smallDeltaTiltParam P₀ Δ)) P₀).toReal /
        (2 * Δ ^ 2 / variance id P₀)) (𝓝[>] 0) (𝓝 1) := by
  have hfish : Tendsto (fun h : ℝ ↦
      2 * (klDiv (P₀.tilted ((0 + h) * id ·)) (P₀.tilted ((0 : ℝ) * id ·))).toReal / h ^ 2)
      (𝓝[≠] 0) (𝓝 (fisherInfo (fun θ ↦ P₀.tilted (θ * id ·)) 0).toReal) :=
    tendsto_two_mul_toReal_klDiv_tilted_mul_rev_div_sq h0
  rw [toReal_fisherInfo_tilted_mul_eq_variance h0] at hfish
  have h0t : (P₀.tilted fun x ↦ (0 : ℝ) * id x) = P₀ := by
    rw [show (fun x : ℝ ↦ (0 : ℝ) * id x) = 0 from funext fun _ ↦ zero_mul _,
      MeasureTheory.tilted_zero]
  simp only [zero_add] at hfish
  rw [h0t] at hfish
  have hlam_lim : Tendsto (smallDeltaTiltParam P₀) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_smallDeltaTiltParam_zero h0 hσ)
      ((smallDeltaTiltParam_spec h0 hσ).mono fun _ h ↦ h.2.1.ne')
  have hkl_lam := hfish.comp hlam_lim
  have hrat := (tendsto_smallDeltaTiltParam_div h0 hσ).pow 2
  have hprod := (hkl_lam.mul hrat).div_const (variance id P₀)
  have hlim_val : (variance id P₀ * 1 ^ 2 / variance id P₀ : ℝ) = 1 := by
    field_simp [hσ.ne']
  rw [hlim_val] at hprod
  refine hprod.congr' ?_
  filter_upwards [smallDeltaTiltParam_spec h0 hσ, self_mem_nhdsWithin] with Δ hspec (hΔ : 0 < Δ)
  have hlam_ne : smallDeltaTiltParam P₀ Δ ≠ 0 := hspec.2.1.ne'
  dsimp only [Function.comp_def]
  rw [tiltedPostMeasure_eq_tilted_mul]
  field_simp [hσ.ne', hlam_ne, hΔ.ne']

/-- Little-`o(Δ²)` expansion of `D(P̃₁(Δ) ‖ P₀)` (`\label{kldivapprox}`, line 445):
`D(P̃₁(Δ) ‖ P₀) - 2 Δ² / σ₀² = o(Δ²)` as `Δ → 0+`. -/
theorem klDiv_tiltedPostMeasure_smallDelta_isLittleO {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀)) (hσ : 0 < variance id P₀) :
    (fun Δ : ℝ ↦
      (klDiv (tiltedPostMeasure P₀ (smallDeltaTiltParam P₀ Δ)) P₀).toReal -
        2 * Δ ^ 2 / variance id P₀) =o[𝓝[>] 0] (fun Δ : ℝ ↦ Δ ^ 2) := by
  have hsub : Tendsto (fun Δ : ℝ ↦
      ((klDiv (tiltedPostMeasure P₀ (smallDeltaTiltParam P₀ Δ)) P₀).toReal -
        2 * Δ ^ 2 / variance id P₀) / Δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hmul := ((tendsto_klDiv_tiltedPostMeasure_smallDelta h0 hσ).sub_const 1).const_mul
      (2 / variance id P₀)
    rw [sub_self, mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : 0 < Δ)
    field_simp [hΔ.ne', hσ.ne']
  refine (isLittleO_iff_tendsto' ?_).mpr hsub
  filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : 0 < Δ) h
  exact absurd h (sq_pos_of_pos hΔ).ne'

end SmallDeltaExpansions

/-! ### MCT threshold equivalence, small-`Δ` optimal delay, and Gaussian remark -/

section MCTEquivalenceAndGaussian

/-- Threshold equivalence (line 449 & `\label{balpha}`, line 454):
`b_α ≤ (2 Δ / σ₀²) * s ↔ mctThresholdApprox σ₀Sq Δ α ≤ s` (and strict version). -/
theorem mctThresholdApprox_iff {σ₀Sq Δ α s : ℝ} (hσ : 0 < σ₀Sq) (hΔ : 0 < Δ) :
    (|Real.log α| ≤ (2 * Δ / σ₀Sq) * s ↔ mctThresholdApprox σ₀Sq Δ α ≤ s) ∧
      (|Real.log α| < (2 * Δ / σ₀Sq) * s ↔ mctThresholdApprox σ₀Sq Δ α < s) := by
  have hpos : 0 < 2 * Δ / σ₀Sq := div_pos (by positivity) hσ
  have hmul : (2 * Δ / σ₀Sq) * (|Real.log α| * σ₀Sq / (2 * Δ)) = |Real.log α| := by
    field_simp [hσ.ne', hΔ.ne']
  rw [mctThresholdApprox_def]
  constructor
  · exact ⟨fun h ↦ le_of_mul_le_mul_left (hmul.symm ▸ h) hpos,
      fun h ↦ hmul ▸ mul_le_mul_of_nonneg_left h hpos.le⟩
  · exact ⟨fun h ↦ lt_of_mul_lt_mul_left (hmul.symm ▸ h) hpos.le,
      fun h ↦ hmul ▸ mul_lt_mul_of_pos_left h hpos⟩

/-- Alternative formula in `\label{balpha}` (line 454):
`mctThresholdApprox σ₀Sq (deltaGap μ₀ η) α = |ln α| * σ₀Sq / (η - μ₀)`. -/
theorem mctThresholdApprox_eq (μ₀ η σ₀Sq α : ℝ) :
    mctThresholdApprox σ₀Sq (deltaGap μ₀ η) α = |Real.log α| * σ₀Sq / (η - μ₀) := by
  rw [mctThresholdApprox_def, deltaGap_def]
  ring

private lemma cusumProcess_const_mul {c : ℝ} (hc : 0 ≤ c) (Z : ℕ → (ℕ → ℝ) → ℝ) :
    ∀ (t : ℕ) (ω : ℕ → ℝ),
      cusumProcess (fun n ω' ↦ c * Z n ω') t ω = c * cusumProcess Z t ω := by
  intro t ω
  induction t with
  | zero => simp
  | succ k ih =>
    rw [cusumProcess_succ, cusumProcess_succ, ih, mul_max_of_nonneg _ _ hc, mul_add, mul_zero]

/-- Exact stopping-rule identification (`\label{stat}`, lines 456–462): scaling the centered MCT
increments by `2 * deltaGap μ₀ η / σ₀Sq > 0` with CuSum threshold `|ln α|` produces the exact
same stopping time as `mctRule μ₀ η (mctThresholdApprox σ₀Sq (deltaGap μ₀ η) α)`. -/
theorem cusumRule_smallDeltaApprox_eq_mctRule {μ₀ η σ₀Sq α : ℝ} (hη : μ₀ < η) (hσ : 0 < σ₀Sq) :
    cusumStoppingTime (fun n (ω : ℕ → ℝ) ↦ (2 * deltaGap μ₀ η / σ₀Sq) * mctIncrement μ₀ η n ω)
        |Real.log α| =
      mctRule μ₀ η (mctThresholdApprox σ₀Sq (deltaGap μ₀ η) α) := by
  have hΔ : 0 < deltaGap μ₀ η := by rw [deltaGap_def]; linarith
  have hpos : 0 < 2 * deltaGap μ₀ η / σ₀Sq := div_pos (by positivity) hσ
  ext1 ω
  rw [mctRule_def, cusumStoppingTime_def, cusumStoppingTime_def]
  refine congrArg _ (Set.ext fun t ↦ ?_)
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine exists_congr fun n ↦ and_congr_left fun _ ↦ ?_
  rw [cusumProcess_const_mul hpos.le]
  exact (mctThresholdApprox_iff hσ hΔ).1

/-- **Asymptotic delay rate in the small-`Δ` regime (`\label{est_opt_delay}`, lines 464–468)**:
for `V = Var^{P₀}(X) + 1`, for eventually all `Δ > 0` as `Δ → 0+`, `known_pre_asymp_opt` yields
asymptotic minimax optimality at rate `|ln α| / I(Δ)` as `α → 0+`, and the delay coefficient ratio
`I(Δ)⁻¹ / (σ₀² / (2 Δ²)) → 1` as `Δ → 0+`. Consequently, for every `ε > 0`, eventually in `Δ → 0+`
and eventually in `α → 0+`, both the worst-case delay of the tilted CuSum rule and the minimax
value lie within `(1 ± ε)` of `|ln α| * σ₀² / (2 Δ²)`. -/
theorem est_opt_delay_smallDelta {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀)) (hσ : 0 < variance id P₀) :
    let μ₀ := ∫ x, x ∂P₀
    let σ₀Sq := variance id P₀
    let V := σ₀Sq + 1
    let tP₁ (Δ : ℝ) := tiltedPostMeasure P₀ (smallDeltaTiltParam P₀ Δ)
    let 𝒫₁ (Δ : ℝ) := {P₁ ∈ meanThresholdClass (μ₀ + 2 * Δ) |
      klDiv P₁ P₀ ≠ ⊤ ∧ MemLp (id : ℝ → ℝ) 2 P₁ ∧ variance id P₁ ≤ V}
    let worstWadd (Δ : ℝ) (τ : (ℕ → ℝ) → WithTop ℕ) : ℝ≥0∞ :=
      ⨆ (P₁ : ℕ → Measure ℝ) (_ : ∀ t, P₁ t ∈ 𝒫₁ Δ), wadd (fun _ ↦ P₀) P₁ τ
    let minimaxWadd (Δ α : ℝ) : ℝ≥0∞ :=
      ⨅ τ ∈ feasibleStoppingTimes {P₀} α, worstWadd Δ τ
    (∀ᶠ Δ in 𝓝[>] (0 : ℝ),
      variance id (tP₁ Δ) ≤ V ∧
      (∀ α ∈ Ioo (0 : ℝ) 1,
        cusumRule P₀ (tP₁ Δ) |Real.log α| ∈ feasibleStoppingTimes {P₀} α) ∧
      Tendsto (fun α ↦ (worstWadd Δ (cusumRule P₀ (tP₁ Δ) |Real.log α|)).toReal /
        (|Real.log α| / (klDiv (tP₁ Δ) P₀).toReal)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun α ↦ (minimaxWadd Δ α).toReal /
        (|Real.log α| / (klDiv (tP₁ Δ) P₀).toReal)) (𝓝[>] 0) (𝓝 1)) ∧
    Tendsto (fun Δ : ℝ ↦ (klDiv (tP₁ Δ) P₀).toReal⁻¹ / (σ₀Sq / (2 * Δ ^ 2)))
      (𝓝[>] 0) (𝓝 1) ∧
    ∀ ε > (0 : ℝ), ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ᶠ α in 𝓝[>] (0 : ℝ),
      |(worstWadd Δ (cusumRule P₀ (tP₁ Δ) |Real.log α|)).toReal /
          (|Real.log α| * σ₀Sq / (2 * Δ ^ 2)) - 1| ≤ ε ∧
        |(minimaxWadd Δ α).toReal / (|Real.log α| * σ₀Sq / (2 * Δ ^ 2)) - 1| ≤ ε := by
  intro μ₀ σ₀Sq V tP₁ 𝒫₁ worstWadd minimaxWadd
  have hvar_lim : Tendsto (fun Δ ↦ variance id (tP₁ Δ)) (𝓝[>] 0) (𝓝 σ₀Sq) := by
    have hcont : ContinuousAt (iteratedDeriv 2 (cgf id P₀)) 0 := by
      rw [iteratedDeriv_eq_iterate]
      exact (analyticOnNhd_cgf.iterated_deriv 2 0 h0).continuousAt
    have ht : Tendsto (fun Δ ↦ iteratedDeriv 2 (cgf id P₀) (smallDeltaTiltParam P₀ Δ))
        (𝓝[>] 0) (𝓝 σ₀Sq) := by
      dsimp only [σ₀Sq]
      rw [← iteratedDeriv_two_cgf_zero_eq_variance h0]
      exact hcont.tendsto.comp (tendsto_smallDeltaTiltParam_zero h0 hσ)
    refine ht.congr' ?_
    filter_upwards [smallDeltaTiltParam_spec h0 hσ] with Δ hspec
    dsimp only [tP₁]
    rw [tiltedPostMeasure_eq_tilted_mul]
    exact (variance_tilted_mul hspec.1).symm
  have hvar_le : ∀ᶠ Δ in 𝓝[>] 0, variance id (tP₁ Δ) ≤ V :=
    hvar_lim.eventually (ge_mem_nhds (by dsimp [V]; linarith))
  have hkl_inv_lim : Tendsto
      (fun Δ : ℝ ↦ (klDiv (tP₁ Δ) P₀).toReal⁻¹ / (σ₀Sq / (2 * Δ ^ 2))) (𝓝[>] 0) (𝓝 1) := by
    have hinv := (tendsto_klDiv_tiltedPostMeasure_smallDelta h0 hσ).inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : 0 < Δ)
    dsimp only [tP₁, σ₀Sq]
    rw [inv_div]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have hev_Δ : ∀ᶠ Δ in 𝓝[>] (0 : ℝ),
      variance id (tP₁ Δ) ≤ V ∧
      (∀ α ∈ Ioo (0 : ℝ) 1,
        cusumRule P₀ (tP₁ Δ) |Real.log α| ∈ feasibleStoppingTimes {P₀} α) ∧
      Tendsto (fun α ↦ (worstWadd Δ (cusumRule P₀ (tP₁ Δ) |Real.log α|)).toReal /
        (|Real.log α| / (klDiv (tP₁ Δ) P₀).toReal)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun α ↦ (minimaxWadd Δ α).toReal /
        (|Real.log α| / (klDiv (tP₁ Δ) P₀).toReal)) (𝓝[>] 0) (𝓝 1) := by
    filter_upwards [smallDeltaTiltParam_spec h0 hσ, hvar_le] with Δ hspec hV
    have hderiv_lam : deriv (cgf id P₀) (smallDeltaTiltParam P₀ Δ) = μ₀ + 2 * Δ := hspec.2.2
    have hopt := known_pre_asymp_opt h0 hσ hspec.1 hspec.2.1 hderiv_lam hV
    have hI_eq : (klDiv (tP₁ Δ) P₀).toReal =
        smallDeltaTiltParam P₀ Δ * (μ₀ + 2 * Δ) - knownPreCgf P₀ (smallDeltaTiltParam P₀ Δ) := by
      have hnn : 0 ≤ smallDeltaTiltParam P₀ Δ * (μ₀ + 2 * Δ) -
          knownPreCgf P₀ (smallDeltaTiltParam P₀ Δ) := by
        have hpos := klDiv_tiltedPostMeasure_pos h0 hσ hspec.1 hspec.2.1
        rw [klDiv_tiltedPostMeasure h0 hspec.1, hderiv_lam] at hpos
        by_contra hneg
        rw [ENNReal.ofReal_eq_zero.mpr (not_le.mp hneg).le] at hpos
        exact lt_irrefl 0 hpos
      rw [klDiv_tiltedPostMeasure h0 hspec.1, hderiv_lam, ENNReal.toReal_ofReal hnn]
    rcases hopt with ⟨hfeas, h1, h2, _, _⟩
    dsimp only at h1 h2
    simp_rw [← hI_eq] at h1 h2
    exact ⟨hV, hfeas, h1, h2⟩
  refine ⟨hev_Δ, hkl_inv_lim, fun ε hε ↦ ?_⟩
  let δ := min (ε / (3 + ε)) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (div_pos hε (by linarith)) (by norm_num)
  have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have h_ball := Metric.tendsto_nhds.mp hkl_inv_lim δ hδ_pos
  filter_upwards [hev_Δ, h_ball, self_mem_nhdsWithin] with Δ ⟨_, _, h1, h2⟩ hΔ_ratio (hΔ : 0 < Δ)
  have hkl_ne : (klDiv (tP₁ Δ) P₀).toReal ≠ 0 := by
    intro h0_kl
    rw [Real.dist_eq, h0_kl, inv_zero, zero_div, zero_sub, abs_neg, abs_one] at hΔ_ratio
    linarith
  have h_ball1 := Metric.tendsto_nhds.mp h1 δ hδ_pos
  have h_ball2 := Metric.tendsto_nhds.mp h2 δ hδ_pos
  filter_upwards [h_ball1, h_ball2, Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with
    α hα1 hα2 hα_ioo
  have hlog_ne : |Real.log α| ≠ 0 := (abs_pos.mpr (Real.log_neg hα_ioo.1 hα_ioo.2).ne).ne'
  have hr_eq : ∀ y : ℝ,
      y / (|Real.log α| * σ₀Sq / (2 * Δ ^ 2)) =
        (y / (|Real.log α| / (klDiv (tP₁ Δ) P₀).toReal)) *
          ((klDiv (tP₁ Δ) P₀).toReal⁻¹ / (σ₀Sq / (2 * Δ ^ 2))) := fun y ↦ by
    field_simp [hlog_ne, hσ.ne', hΔ.ne', hkl_ne]
  have hbound : ∀ {a b : ℝ}, |a - 1| < δ → |b - 1| < δ → |a * b - 1| ≤ ε := by
    intro a b ha hb
    have hmul : |a * b - 1| ≤ |a - 1| * |b - 1| + |a - 1| + |b - 1| := by
      have heq : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by ring
      rw [heq, ← abs_mul]
      exact (abs_add_le ((a - 1) * (b - 1) + (a - 1)) (b - 1)).trans
        (by linarith [abs_add_le ((a - 1) * (b - 1)) (a - 1)])
    have hδ_le : δ ≤ ε / (3 + ε) := min_le_left _ _
    have hstep : δ * δ + δ + δ ≤ 3 * δ := by nlinarith [hδ_lt1]
    have h3δ : 3 * δ ≤ ε := by
      have : 3 * (ε / (3 + ε)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith [sq_nonneg ε]
      linarith
    exact (hmul.trans (by gcongr)).trans (hstep.trans h3δ)
  rw [Real.dist_eq] at hΔ_ratio hα1 hα2
  exact ⟨(hr_eq _).symm ▸ hbound hα1 hΔ_ratio, (hr_eq _).symm ▸ hbound hα2 hΔ_ratio⟩

/-- Bounded-support `[0, 1]` version of `est_opt_delay_smallDelta` (`\label{est_opt_delay}`) on
`boundedMeanThresholdClass (μ₀ + 2 Δ)`. -/
theorem est_opt_delay_smallDelta_bounded {P₀ : Measure ℝ} [IsProbabilityMeasure P₀]
    (h0 : 0 ∈ interior (integrableExpSet id P₀)) (hσ : 0 < variance id P₀)
    (hsupp : ∀ᵐ x ∂P₀, x ∈ Icc (0 : ℝ) 1) :
    let μ₀ := ∫ x, x ∂P₀
    let σ₀Sq := variance id P₀
    let tP₁ (Δ : ℝ) := tiltedPostMeasure P₀ (smallDeltaTiltParam P₀ Δ)
    let 𝒫₁ (Δ : ℝ) := {P₁ ∈ boundedMeanThresholdClass (μ₀ + 2 * Δ) | klDiv P₁ P₀ ≠ ⊤}
    let worstWadd (Δ : ℝ) (τ : (ℕ → ℝ) → WithTop ℕ) : ℝ≥0∞ :=
      ⨆ (P₁ : ℕ → Measure ℝ) (_ : ∀ t, P₁ t ∈ 𝒫₁ Δ), wadd (fun _ ↦ P₀) P₁ τ
    let minimaxWadd (Δ α : ℝ) : ℝ≥0∞ :=
      ⨅ τ ∈ feasibleStoppingTimes {P₀} α, worstWadd Δ τ
    (∀ᶠ Δ in 𝓝[>] (0 : ℝ),
      (∀ α ∈ Ioo (0 : ℝ) 1,
        cusumRule P₀ (tP₁ Δ) |Real.log α| ∈ feasibleStoppingTimes {P₀} α) ∧
      Tendsto (fun α ↦ (worstWadd Δ (cusumRule P₀ (tP₁ Δ) |Real.log α|)).toReal /
        (|Real.log α| / (klDiv (tP₁ Δ) P₀).toReal)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun α ↦ (minimaxWadd Δ α).toReal /
        (|Real.log α| / (klDiv (tP₁ Δ) P₀).toReal)) (𝓝[>] 0) (𝓝 1)) ∧
    ∀ ε > (0 : ℝ), ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ᶠ α in 𝓝[>] (0 : ℝ),
      |(worstWadd Δ (cusumRule P₀ (tP₁ Δ) |Real.log α|)).toReal /
          (|Real.log α| * σ₀Sq / (2 * Δ ^ 2)) - 1| ≤ ε ∧
        |(minimaxWadd Δ α).toReal / (|Real.log α| * σ₀Sq / (2 * Δ ^ 2)) - 1| ≤ ε := by
  intro μ₀ σ₀Sq tP₁ 𝒫₁ worstWadd minimaxWadd
  have hkl_inv_lim : Tendsto
      (fun Δ : ℝ ↦ (klDiv (tP₁ Δ) P₀).toReal⁻¹ / (σ₀Sq / (2 * Δ ^ 2))) (𝓝[>] 0) (𝓝 1) := by
    have hinv := (tendsto_klDiv_tiltedPostMeasure_smallDelta h0 hσ).inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : 0 < Δ)
    dsimp only [tP₁, σ₀Sq]
    rw [inv_div]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have hev_Δ : ∀ᶠ Δ in 𝓝[>] (0 : ℝ),
      (∀ α ∈ Ioo (0 : ℝ) 1,
        cusumRule P₀ (tP₁ Δ) |Real.log α| ∈ feasibleStoppingTimes {P₀} α) ∧
      Tendsto (fun α ↦ (worstWadd Δ (cusumRule P₀ (tP₁ Δ) |Real.log α|)).toReal /
        (|Real.log α| / (klDiv (tP₁ Δ) P₀).toReal)) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun α ↦ (minimaxWadd Δ α).toReal /
        (|Real.log α| / (klDiv (tP₁ Δ) P₀).toReal)) (𝓝[>] 0) (𝓝 1) := by
    filter_upwards [smallDeltaTiltParam_spec h0 hσ] with Δ hspec
    have hderiv_lam : deriv (cgf id P₀) (smallDeltaTiltParam P₀ Δ) = μ₀ + 2 * Δ := hspec.2.2
    have hopt := known_pre_asymp_opt_bounded h0 hσ hsupp hspec.1 hspec.2.1 hderiv_lam
    have hI_eq : (klDiv (tP₁ Δ) P₀).toReal =
        smallDeltaTiltParam P₀ Δ * (μ₀ + 2 * Δ) - knownPreCgf P₀ (smallDeltaTiltParam P₀ Δ) := by
      have hnn : 0 ≤ smallDeltaTiltParam P₀ Δ * (μ₀ + 2 * Δ) -
          knownPreCgf P₀ (smallDeltaTiltParam P₀ Δ) := by
        have hpos := klDiv_tiltedPostMeasure_pos h0 hσ hspec.1 hspec.2.1
        rw [klDiv_tiltedPostMeasure h0 hspec.1, hderiv_lam] at hpos
        by_contra hneg
        rw [ENNReal.ofReal_eq_zero.mpr (not_le.mp hneg).le] at hpos
        exact lt_irrefl 0 hpos
      rw [klDiv_tiltedPostMeasure h0 hspec.1, hderiv_lam, ENNReal.toReal_ofReal hnn]
    rcases hopt with ⟨hfeas, h1, h2, _, _⟩
    dsimp only at h1 h2
    simp_rw [← hI_eq] at h1 h2
    exact ⟨hfeas, h1, h2⟩
  refine ⟨hev_Δ, fun ε hε ↦ ?_⟩
  let δ := min (ε / (3 + ε)) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (div_pos hε (by linarith)) (by norm_num)
  have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have h_ball := Metric.tendsto_nhds.mp hkl_inv_lim δ hδ_pos
  filter_upwards [hev_Δ, h_ball, self_mem_nhdsWithin] with Δ ⟨_, h1, h2⟩ hΔ_ratio (hΔ : 0 < Δ)
  have hkl_ne : (klDiv (tP₁ Δ) P₀).toReal ≠ 0 := by
    intro h0_kl
    rw [Real.dist_eq, h0_kl, inv_zero, zero_div, zero_sub, abs_neg, abs_one] at hΔ_ratio
    linarith
  have h_ball1 := Metric.tendsto_nhds.mp h1 δ hδ_pos
  have h_ball2 := Metric.tendsto_nhds.mp h2 δ hδ_pos
  filter_upwards [h_ball1, h_ball2, Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with
    α hα1 hα2 hα_ioo
  have hlog_ne : |Real.log α| ≠ 0 := (abs_pos.mpr (Real.log_neg hα_ioo.1 hα_ioo.2).ne).ne'
  have hr_eq : ∀ y : ℝ,
      y / (|Real.log α| * σ₀Sq / (2 * Δ ^ 2)) =
        (y / (|Real.log α| / (klDiv (tP₁ Δ) P₀).toReal)) *
          ((klDiv (tP₁ Δ) P₀).toReal⁻¹ / (σ₀Sq / (2 * Δ ^ 2))) := fun y ↦ by
    field_simp [hlog_ne, hσ.ne', hΔ.ne', hkl_ne]
  have hbound : ∀ {a b : ℝ}, |a - 1| < δ → |b - 1| < δ → |a * b - 1| ≤ ε := by
    intro a b ha hb
    have hmul : |a * b - 1| ≤ |a - 1| * |b - 1| + |a - 1| + |b - 1| := by
      have heq : a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) := by ring
      rw [heq, ← abs_mul]
      exact (abs_add_le ((a - 1) * (b - 1) + (a - 1)) (b - 1)).trans
        (by linarith [abs_add_le ((a - 1) * (b - 1)) (a - 1)])
    have hδ_le : δ ≤ ε / (3 + ε) := min_le_left _ _
    have hstep : δ * δ + δ + δ ≤ 3 * δ := by nlinarith [hδ_lt1]
    have h3δ : 3 * δ ≤ ε := by
      have : 3 * (ε / (3 + ε)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith [sq_nonneg ε]
      linarith
    exact (hmul.trans (by gcongr)).trans (hstep.trans h3δ)
  rw [Real.dist_eq] at hΔ_ratio hα1 hα2
  exact ⟨(hr_eq _).symm ▸ hbound hα1 hΔ_ratio, (hr_eq _).symm ▸ hbound hα2 hΔ_ratio⟩

private lemma gaussianReal_eq_withDensity_var (μ m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal μ v = (gaussianReal m v).withDensity
      (fun x ↦ ENNReal.ofReal (Real.exp (((μ - m) / v) * (x - (m + μ) / 2)))) := by
  rw [gaussianReal_of_var_ne_zero μ hv, gaussianReal_of_var_ne_zero m hv]
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hm_f : Measurable fun x : ℝ ↦
      ENNReal.ofReal (Real.exp (((μ - m) / v) * (x - (m + μ) / 2))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [← withDensity_mul volume (measurable_gaussianPDF m v) hm_f]
  congr 1; ext x; simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg m v x)]
  simp only [gaussianPDFReal, mul_assoc, ← Real.exp_add]
  refine congrArg ENNReal.ofReal (congrArg _ (congrArg Real.exp ?_))
  field_simp [hv_pos.ne']
  ring

/-- Lebesgue-a.e. log-likelihood ratio between `𝒩(η, v)` and `𝒩(μ₀, v)` (`v ≠ 0`):
`llr (𝒩(η, v)) (𝒩(μ₀, v)) x = ((η - μ₀) / v) * (x - (μ₀ + η) / 2)` (`Section III-B Remark`). -/
theorem llr_gaussianReal_ae_volume (μ₀ η : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    llr (gaussianReal η v) (gaussianReal μ₀ v) =ᵐ[volume]
      fun x ↦ ((η - μ₀) / (v : ℝ)) * (x - (μ₀ + η) / 2) := by
  have hm_f : Measurable fun x : ℝ ↦
      ENNReal.ofReal (Real.exp (((η - μ₀) / v) * (x - (μ₀ + η) / 2))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hrn : (gaussianReal η v).rnDeriv (gaussianReal μ₀ v) =ᵐ[gaussianReal μ₀ v]
      fun x ↦ ENNReal.ofReal (Real.exp (((η - μ₀) / v) * (x - (μ₀ + η) / 2))) := by
    conv_lhs => rw [gaussianReal_eq_withDensity_var η μ₀ hv]
    exact Measure.rnDeriv_withDensity (gaussianReal μ₀ v) hm_f
  filter_upwards [(gaussianReal_absolutelyContinuous' μ₀ hv).ae_le hrn] with x hx
  rw [llr, hx, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

/-- **Section III-B Remark (lines 474–476)**: for `P₀ = 𝒩(μ₀, v)` and `P₁ = 𝒩(η, v)` (`v ≠ 0`,
`μ₀ < η`), under any independent sequence with marginals `Q t ≪ volume`, the exact CuSum statistic
is the positive multiple `(η - μ₀) / v = 2 Δ / v` of `mctProcess μ₀ η` almost surely. -/
theorem cusumStat_gaussianReal_ae_eq {μ₀ η : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hη : μ₀ < η)
    {Q : ℕ → Measure ℝ} [∀ t, IsProbabilityMeasure (Q t)] (hQ : ∀ t, Q t ≪ volume) :
    ∀ᵐ ω ∂Measure.infinitePi Q, ∀ t : ℕ,
      cusumStat (gaussianReal μ₀ v) (gaussianReal η v) t ω =
        ((η - μ₀) / (v : ℝ)) * mctProcess μ₀ η t ω := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hc_nn : 0 ≤ (η - μ₀) / (v : ℝ) := div_nonneg (sub_nonneg.mpr hη.le) hv_pos.le
  have hae_coord : ∀ n : ℕ, ∀ᵐ ω ∂Measure.infinitePi Q,
      llr (gaussianReal η v) (gaussianReal μ₀ v) (ω n) =
        ((η - μ₀) / (v : ℝ)) * (ω n - (μ₀ + η) / 2) := fun n ↦ by
    have hmap : (Measure.infinitePi Q).map (fun ω : ℕ → ℝ ↦ ω n) = Q n :=
      Measure.infinitePi_map_eval (μ := Q) n
    exact ae_of_ae_map (measurable_pi_apply n).aemeasurable
      (hmap ▸ (hQ n).ae_le (llr_gaussianReal_ae_volume μ₀ η hv))
  filter_upwards [ae_all_iff.mpr hae_coord] with ω hω t
  have hproc : cusumStat (gaussianReal μ₀ v) (gaussianReal η v) t ω =
      cusumProcess (fun n ω' ↦ ((η - μ₀) / (v : ℝ)) * mctIncrement μ₀ η n ω') t ω := by
    induction t with
    | zero => simp
    | succ k ih =>
      rw [cusumStat_succ, cusumProcess_succ, ih, hω k, mctIncrement_apply]
  rw [hproc, cusumProcess_const_mul hc_nn, mctProcess_def]

/-- **Section III-B Remark (lines 474–476)**: for `P₀ = 𝒩(μ₀, v)` and `P₁ = 𝒩(η, v)` (`v ≠ 0`,
`μ₀ < η`), the CuSum stopping rule `cusumRule (𝒩(μ₀, v)) (𝒩(η, v)) |ln α|` coincides a.s.
with `mctRule μ₀ η (mctThresholdApprox v (deltaGap μ₀ η) α)`. -/
theorem cusumRule_gaussianReal_ae_eq {μ₀ η α : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hη : μ₀ < η)
    {Q : ℕ → Measure ℝ} [∀ t, IsProbabilityMeasure (Q t)] (hQ : ∀ t, Q t ≪ volume) :
    cusumRule (gaussianReal μ₀ v) (gaussianReal η v) |Real.log α| =ᵐ[Measure.infinitePi Q]
      mctRule μ₀ η (mctThresholdApprox v (deltaGap μ₀ η) α) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hΔ : 0 < deltaGap μ₀ η := by rw [deltaGap_def]; linarith
  have hratio : ((η - μ₀) / (v : ℝ)) = 2 * deltaGap μ₀ η / (v : ℝ) := by
    rw [deltaGap_def]; ring
  filter_upwards [cusumStat_gaussianReal_ae_eq hv hη hQ] with ω hω
  rw [cusumRule_def, mctRule_def, cusumStoppingTime_def, cusumStoppingTime_def]
  refine congrArg _ (Set.ext fun t ↦ ?_)
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine exists_congr fun n ↦ and_congr_left fun _ ↦ ?_
  rw [← cusumStat_def, hω n, ← mctProcess_def, hratio]
  exact (mctThresholdApprox_iff hv_pos hΔ).1

end MCTEquivalenceAndGaussian

end Papers.arxiv_2108_11348
