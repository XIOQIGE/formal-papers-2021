module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William W Symes, "Error bounds for extended
   source inversion applied to an acoustic transmission inverse problem", arXiv:2110.15494,
   https://arxiv.org/abs/2110.15494, DOI: https://doi.org/10.1088/1361-6420/ac8cac. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15494.NoisyBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Noisy Slowness Resolution, Inverse Problem Sufficiency, and Errata (`arXiv:2110.15494`)

Formalization of the remaining Section 5 noisy-data theorems
(`paper.ltx`, ll. 968–1199) of William W. Symes, *Error Bounds
for Extended Source Inversion applied to an Acoustic Transmission Inverse Problem*
(`arXiv:2110.15494`):
- **Noisy slowness resolution (`\label{thm:mnoiseres}`, ll. 968–1028)**:
  - `abs_sub_le_mnoiseres_of_domain_bound`: uniform domain slowness localization bound under
    any peak-matching `δ ≥ 0` and `α > 0`;
  - `exists_alpha_abs_sub_le_mnoiseres`: unconditional existence of `α > 0` (`4πrα D = 1 / √3`)
    yielding `|m - m_*| ≤ (1 + 2 η D / μ) (μ / r)` for all `‖n‖ < ‖d_*‖`;
  - `abs_sub_le_mnoiseres_small_alpha`: repaired small-`α` bound `|m - m_*| ≤ (1 + δ) (μ / r)`
    with `(2 + δ) μ` denominator under `4πrα ((mMax - mMin) r + μ) ≤ 1 / √3`;
  - `mnoiseres_symes_false`: compiling counterexample at `m_* = 2`, `m_\flat = 1000`,
    `w_* = 1_{[-1/25, 1/25]}`, `η = 1/10`, `α = 1` refuting the unguarded theorem.
- **Noisy inverse-problem sufficiency (`\label{thm:ipnoisesuf}`, ll. 1093–1199)**:
  - `norm_forwardOp_cutoff_normalSol_sub_le_of_abs_sub_le`: structural unconditional residual
    bound `‖F[m](E_λ w_α[m; d]) - d‖ ≤ (p + η) ‖d‖` via `sq_weighted_sum_le_add_mul_sum_sq`;
  - `isInverseProblemSolution_of_abs_sub_le` &
    `isInverseProblemSolution_of_abs_sub_le_symes_eps`: inverse-problem sufficiency once
    `|m - m_*| r ≤ λ - μ` and `p + η ≤ ε ≤ 1`;
  - `isInverseProblemSolution_of_stationary_vpmObj_ramp_noisy` &
    `isInverseProblemSolution_of_stationary_vpmObj_ramp_noisy_small_alpha`: stationary-point
    sufficiency theorems combining slowness localization with the residual bound;
  - `ipnoisesuf_symes_false`: compiling counterexample at `α = 1/1000`, `m_\flat = 10^5`,
    `ε = 1/2` refuting the unguarded statement.
- **Joint non-vacuity witness**: `noisy_intendedWitness` with genuinely non-proportional
  asymmetric-support noise `n = c_n 1_{[0, 4]}` where `w_α[m; d] ∉ W_λ` so `E_λ` is
  nontrivial while all positive noisy bounds hold simultaneously.

## Formalization Notes

- `paper.ltx`, ll. 968–1028:
  1. Inherits the `2 η` vs `η(1 + η)` perturbation factor from `\label{eqn:gradlip}` (`2 η < 1`
     replaces `η < (√5 - 1) / 2` and `4η / (1 - 2η)` replaces `2η(1 + η) / (1 - η(1 + η))`).
  2. Inherits the wide-domain `((mMax - mMin) r + μ)²` denominator discrepancy, and falsely
     asserts `\label{eqn:mnoisesuff}` holds for *all* `α > 0` without a small-`α` /
     peak-matching constraint (`mnoiseres_symes_false`; standing `w_* ≠ 0` is kept explicit).
- `paper.ltx`, ll. 1093–1199:
  1. Inherits the unguarded `\label{thm:mnoiseres}` slowness bound, which fails for small `α` on
     wide domains (`ipnoisesuf_symes_false`).
  2. Bounds the residual in terms of `‖d_*‖` instead of `‖d‖`, whereas `\label{eqn:probstat0}`
     requires `‖F[m]w - d‖ ≤ ε ‖d‖`; repaired via `sq_weighted_sum_le_add_mul_sum_sq`.
  3. Prints `(8πrαλ)² / (1 + (8πrαλ)²)` in `\label{eqn:ipnoiseeps}` (`(4πrαλ)² / (1 + (4πrαλ)²)`
     is already sharp), and `λ ≤ λ_max` is unneeded for the Hilbert-space estimate once
     `μ ∈ (0, λ_max]`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_15494

open MeasureTheory
open scoped ENNReal Topology Interval InnerProductSpace

/-! ### Shared Indicator, Symmetry, and Norm Helpers -/

private lemma norm_forwardOp_eq_of_fullRecordCondition
    {tMin tMax r mMin mMax lamMax lam m : ℝ}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hm : m ∈ Set.Ioo mMin mMax)
    {w : Lp ℝ 2 (volume : Measure ℝ)} (hw : w ∈ waveletSuppSubmodule lam) :
    ‖forwardOp tMin tMax r m w‖ = (4 * Real.pi * r)⁻¹ * ‖w‖ := by
  have h := norm_restrictedForwardOp_eq_of_fullRecordCondition hrec hr hlam hm ⟨w, hw⟩
  rw [restrictedForwardOp_apply] at h; exact h

private lemma norm_dStar_pos
    {tMin tMax r mMin mMax lamMax mu mStar : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {dStar : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule mu) (hwStar_ne : wStar ≠ 0)
    (hdStar : dStar = forwardOp tMin tMax r mStar wStar) :
    0 < ‖dStar‖ := by
  rw [hdStar, norm_forwardOp_eq_of_fullRecordCondition hrec hr hmu hmStar hwStar]
  exact mul_pos (inv_pos.mpr (by positivity)) (norm_pos_iff.mpr hwStar_ne)

private lemma norm_indicatorConstLp_Icc {a b c : ℝ} (hab : a ≤ b)
    (hμ : (volume : Measure ℝ) (Set.Icc a b) ≠ ∞) :
    ‖indicatorConstLp 2 measurableSet_Icc hμ c‖ = |c| * (b - a) ^ (1 / 2 : ℝ) := by
  rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, Real.norm_eq_abs,
    ENNReal.toReal_ofNat, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma indicatorConstLp_symm_props {mu c : ℝ} (hmu : 0 < mu) (hc : c ≠ 0)
    (hμ : (volume : Measure ℝ) (Set.Icc (-mu) mu) ≠ ∞) :
    let w : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμ c
    ‖w‖ = |c| * (2 * mu) ^ (1 / 2 : ℝ) ∧ w ≠ 0 ∧ w ∈ waveletSuppSubmodule mu := by
  let w : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμ c
  have hnorm : ‖w‖ = |c| * (2 * mu) ^ (1 / 2 : ℝ) := by
    rw [norm_indicatorConstLp_Icc (by linarith) hμ, sub_neg_eq_add, two_mul]
  exact ⟨hnorm, fun h0 ↦ by
    have hw0 : w = 0 := h0; rw [hw0, norm_zero] at hnorm
    exact (mul_pos (abs_pos.mpr hc) (Real.rpow_pos_of_pos (by linarith) _)).ne hnorm,
    mem_waveletSuppSubmodule_indicatorConstLp measurableSet_Icc hμ (Set.Subset.refl _) c⟩

private lemma coeFn_forwardOp_indicatorConstLp_symm {tMin tMax r mu m₀ c : ℝ}
    (hμ : (volume : Measure ℝ) (Set.Icc (-mu) mu) ≠ ∞) :
    (forwardOp tMin tMax r m₀ (indicatorConstLp 2 measurableSet_Icc hμ c) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Icc tMin tMax)]
      (Set.Icc (m₀ * r - mu) (m₀ * r + mu)).indicator (fun _ ↦ (4 * Real.pi * r)⁻¹ * c) := by
  have hae : (fun t ↦ (indicatorConstLp 2 measurableSet_Icc hμ c : ℝ → ℝ) (t - m₀ * r)) =ᵐ[
        volume]
      fun t ↦ (Set.Icc (-mu) mu).indicator (fun _ ↦ c) (t - m₀ * r) := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_right (volume : Measure ℝ)
        (-(m₀ * r))).quasiMeasurePreserving.ae_eq_comp
        (indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc) (hμs := hμ) (c := c))
  filter_upwards [coeFn_forwardOp tMin tMax r m₀ (indicatorConstLp 2 measurableSet_Icc hμ c),
    ae_restrict_of_ae hae] with t hf hw
  rw [hf, hw]
  by_cases hmem : t - m₀ * r ∈ Set.Icc (-mu) mu
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem
      (⟨by linarith [hmem.1], by linarith [hmem.2]⟩ : t ∈ Set.Icc (m₀ * r - mu) (m₀ * r + mu))]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem
      (fun h ↦ hmem ⟨by linarith [h.1], by linarith [h.2]⟩), mul_zero]

private lemma const_mul_le_intervalIntegral_of_Icc {a b c : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : Continuous g) (hpt : ∀ t ∈ Set.Icc a b, c ≤ g t) : c * (b - a) ≤ ∫ t in a..b, g t := by
  have h := intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) hab
    intervalIntegrable_const (hg.intervalIntegrable a b) hpt
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h

private lemma intervalIntegral_le_const_mul_of_Icc {a b c : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : Continuous g) (hpt : ∀ t ∈ Set.Icc a b, g t ≤ c) : ∫ t in a..b, g t ≤ c * (b - a) := by
  have h := intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) hab
    (hg.intervalIntegrable a b) intervalIntegrable_const hpt
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h

private lemma continuous_gradMultFun (r alpha m : ℝ) : Continuous (gradMultFun r alpha m) := by
  rw [show gradMultFun r alpha m = fun t ↦ -r * (4 * Real.pi * r * alpha) ^ 2 * (t - m * r) /
      (1 + (4 * Real.pi * r * alpha * (t - m * r)) ^ 2) ^ 2 from
    funext (gradMultFun_def r alpha m)]
  have hlin : Continuous fun t : ℝ ↦ t - m * r := continuous_id.sub continuous_const
  exact (continuous_const.mul hlin).div
    ((continuous_const.add ((continuous_const.mul hlin).pow 2)).pow 2) fun _ ↦ by positivity

private lemma integral_gradMultFun_symm_eq_zero (r alpha m delta : ℝ) :
    ∫ t in (m * r - delta)..(m * r + delta), gradMultFun r alpha m t = 0 := by
  let f : ℝ → ℝ := fun u ↦ gradMultFun r alpha m (u + m * r)
  have hshift := intervalIntegral.integral_comp_add_right (gradMultFun r alpha m) (m * r)
    (a := -delta) (b := delta)
  have hodd : ∀ u : ℝ, f (-u) = -f u := fun u ↦ by
    dsimp only [f]; rw [gradMultFun_def, gradMultFun_def]; ring
  have hneg := intervalIntegral.integral_comp_neg f (a := -delta) (b := delta)
  simp only [neg_neg] at hneg; simp_rw [hodd, intervalIntegral.integral_neg] at hneg
  simpa only [f, neg_add_eq_sub, add_comm delta (m * r)] using
    hshift.symm.trans (by linarith : ∫ u in (-delta)..delta, f u = 0)

private lemma inner_gradMultOp_of_ae_indicator_sq {tMin tMax r alpha m a₁ b₁ a₂ b₂ k₁ k₂ : ℝ}
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)))
    (hsub₁ : Set.Icc a₁ b₁ ⊆ Set.Icc tMin tMax) (hab₁ : a₁ ≤ b₁)
    (hsub₂ : Set.Icc a₂ b₂ ⊆ Set.Icc tMin tMax) (hab₂ : a₂ ≤ b₂)
    (hd : ∀ᵐ t ∂volume.restrict (Set.Icc tMin tMax),
      (d : ℝ → ℝ) t ^ 2 =
        (Set.Icc a₁ b₁).indicator (fun _ ↦ k₁) t + (Set.Icc a₂ b₂).indicator (fun _ ↦ k₂) t) :
    ⟪d, gradMultOp tMin tMax r alpha m d⟫_ℝ =
      k₁ * (∫ t in a₁..b₁, gradMultFun r alpha m t) +
        k₂ * (∫ t in a₂..b₂, gradMultFun r alpha m t) := by
  rw [inner_gradMultOp_self, ← integral_indicator measurableSet_Icc]
  let f₁ : ℝ → ℝ := (Set.Icc a₁ b₁).indicator (fun t ↦ k₁ * gradMultFun r alpha m t)
  let f₂ : ℝ → ℝ := (Set.Icc a₂ b₂).indicator (fun t ↦ k₂ * gradMultFun r alpha m t)
  have hae : (Set.Icc tMin tMax).indicator
      (fun t ↦ gradMultFun r alpha m t * (d : ℝ → ℝ) t ^ 2) =ᵐ[volume] fun t ↦ f₁ t + f₂ t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hd] with t ht
    by_cases htm : t ∈ Set.Icc tMin tMax
    · rw [Set.indicator_of_mem htm, ht htm]; dsimp only [f₁, f₂]
      by_cases h1 : t ∈ Set.Icc a₁ b₁ <;> by_cases h2 : t ∈ Set.Icc a₂ b₂ <;>
        simp [h1, h2] <;> ring
    · have h1 : t ∉ Set.Icc a₁ b₁ := fun h ↦ htm (hsub₁ h)
      have h2 : t ∉ Set.Icc a₂ b₂ := fun h ↦ htm (hsub₂ h)
      simp [htm, f₁, f₂, h1, h2]
  have hint_fn : ∀ k a b : ℝ,
      Integrable ((Set.Icc a b).indicator (fun t ↦ k * gradMultFun r alpha m t)) volume :=
    fun k _ _ ↦ (continuous_const.mul
      (continuous_gradMultFun r alpha m)).integrableOn_Icc.integrable_indicator measurableSet_Icc
  rw [integral_congr_ae hae, integral_add (hint_fn k₁ a₁ b₁) (hint_fn k₂ a₂ b₂),
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab₁, ← intervalIntegral.integral_of_le hab₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma ae_sq_disjoint_combo {tMin tMax a₁ b₁ a₂ b₂ : ℝ} {μ₀ : Measure ℝ}
    (hμ : μ₀ = (volume : Measure ℝ).restrict (Set.Icc tMin tMax))
    (hdisj : Disjoint (Set.Icc a₁ b₁) (Set.Icc a₂ b₂))
    {d u₁ u₂ : Lp ℝ 2 μ₀} {c₁ c₂ k₁ k₂ : ℝ} (hd : d = k₁ • u₁ + k₂ • u₂)
    (hu₁ : (u₁ : ℝ → ℝ) =ᵐ[μ₀] (Set.Icc a₁ b₁).indicator (fun _ ↦ c₁))
    (hu₂ : (u₂ : ℝ → ℝ) =ᵐ[μ₀] (Set.Icc a₂ b₂).indicator (fun _ ↦ c₂)) :
    ∀ᵐ t ∂μ₀, (d : ℝ → ℝ) t ^ 2 =
      (Set.Icc a₁ b₁).indicator (fun _ ↦ (k₁ * c₁) ^ 2) t +
        (Set.Icc a₂ b₂).indicator (fun _ ↦ (k₂ * c₂) ^ 2) t := by
  subst hμ; subst hd
  filter_upwards [Lp.coeFn_add (k₁ • u₁) (k₂ • u₂), Lp.coeFn_smul k₁ u₁,
    Lp.coeFn_smul k₂ u₂, hu₁, hu₂] with t hadd hs1 hs2 h1 h2
  rw [hadd, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, h1, h2]
  by_cases hmem1 : t ∈ Set.Icc a₁ b₁
  · simp [hmem1, Set.disjoint_left.1 hdisj hmem1]
  · by_cases hmem2 : t ∈ Set.Icc a₂ b₂ <;> simp [hmem1, hmem2]

/-! ### 1. Slowness Resolution Theorem and Disproof -/

/-- Uniform slowness-domain resolution bound for `\label{thm:mnoiseres}`: if `δ ≥ 0` and
`α > 0` satisfy `2 η ≤ (16 / (3√3)) · 4πrα δ μ / (1 + (4πrα ((mMax - mMin) r + μ))²)²`
with `‖n‖ < ‖d_*‖` and `w_* ≠ 0`, then any stationary point `m ∈ [mMin, mMax]` of
`\tilde{J}_α[·; d_* + n]` satisfies `|m - m_*| ≤ (1 + δ) μ / r`. -/
theorem abs_sub_le_mnoiseres_of_domain_bound
    {tMin tMax r mMin mMax lamMax mu mStar m alpha delta : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {dStar n d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Icc mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule mu)
    (hwStar_ne : wStar ≠ 0) (hdStar : dStar = forwardOp tMin tMax r mStar wStar)
    (hη : ‖n‖ < ‖dStar‖) (hd : d = dStar + n) (hdelta : 0 ≤ delta) (halpha : 0 < alpha)
    (hstat : deriv (fun m' ↦ vpmObj tMin tMax r
      (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d) m = 0)
    (hbnd : 2 * (‖n‖ / ‖dStar‖) ≤ (16 / (3 * Real.sqrt 3)) *
      (4 * Real.pi * r * alpha * delta * mu) /
        (1 + (4 * Real.pi * r * alpha * ((mMax - mMin) * r + mu)) ^ 2) ^ 2) :
    |m - mStar| ≤ (1 + delta) * mu / r := by
  have hlam : mu ≤ (1 + delta) * mu :=
    le_mul_of_one_le_left hmu.1.le (le_add_of_nonneg_right hdelta)
  have hbnd' : 2 * (‖n‖ / ‖dStar‖) ≤ (16 / (3 * Real.sqrt 3)) *
      (4 * Real.pi * r * alpha * ((1 + delta) * mu - mu) /
        (1 + (4 * Real.pi * r * alpha * ((mMax - mMin) * r + mu)) ^ 2) ^ 2) := by
    refine hbnd.trans_eq ?_
    rw [show (1 + delta) * mu - mu = delta * mu by ring]
    ring
  exact abs_sub_le_of_deriv_vpmObj_ramp_eq_zero_noisy_mem_Icc hrec hr hmu hlam hmStar hm hwStar
    hwStar_ne hdStar hη hd halpha hstat hbnd'

/-- Existence of a domain-optimal penalty weight `α > 0` (`4πrα ((mMax - mMin) r + μ) = 1 / √3`)
establishing noisy slowness localization `|m - m_*| ≤ (1 + 2 η D / μ) (μ / r)` across the entire
domain `[mMin, mMax]` whenever `‖n‖ < ‖d_*‖` and `w_* ≠ 0`. -/
theorem exists_alpha_abs_sub_le_mnoiseres
    {tMin tMax r mMin mMax lamMax mu mStar : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {dStar n d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hwStar : wStar ∈ waveletSuppSubmodule mu) (hwStar_ne : wStar ≠ 0)
    (hdStar : dStar = forwardOp tMin tMax r mStar wStar)
    (hη : ‖n‖ < ‖dStar‖) (hd : d = dStar + n) :
    ∃ alpha : ℝ, 0 < alpha ∧
      ∀ m ∈ Set.Icc mMin mMax,
        deriv (fun m' ↦ vpmObj tMin tMax r
          (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d) m = 0 →
        |m - mStar| ≤
          (1 + 2 * (‖n‖ / ‖dStar‖) * ((mMax - mMin) * r + mu) / mu) * (mu / r) := by
  let D : ℝ := (mMax - mMin) * r + mu
  have hD_pos : 0 < D := by
    have hm_lt : mMin < mMax := hmStar.1.trans hmStar.2
    dsimp only [D]; linarith [mul_pos (sub_pos.mpr hm_lt) hr, hmu.1]
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let alpha : ℝ := (1 / Real.sqrt 3) / (4 * Real.pi * r * D)
  have halpha_pos : 0 < alpha := by dsimp only [alpha]; positivity
  let delta : ℝ := 2 * (‖n‖ / ‖dStar‖) * D / mu
  have hdelta_nn : 0 ≤ delta := by
    have hmu0 : 0 ≤ mu := hmu.1.le
    dsimp only [delta]; positivity
  have hz : 4 * Real.pi * r * alpha * D = 1 / Real.sqrt 3 := by
    dsimp only [alpha]; field_simp [Real.pi_ne_zero, hr.ne', hD_pos.ne']
  have hpeak : (1 / Real.sqrt 3) / (1 + (1 / Real.sqrt 3) ^ 2) ^ 2 = 3 * Real.sqrt 3 / 16 := by
    simpa only [abs_of_pos (one_div_pos.mpr hsqrt)] using abs_div_one_add_sq_sq_optimal
  have hbnd : 2 * (‖n‖ / ‖dStar‖) ≤ (16 / (3 * Real.sqrt 3)) *
      (4 * Real.pi * r * alpha * delta * mu) / (1 + (4 * Real.pi * r * alpha * D) ^ 2) ^ 2 := by
    have h1 : 2 * (‖n‖ / ‖dStar‖) =
        (16 / (3 * Real.sqrt 3)) * (delta * mu / D) * (3 * Real.sqrt 3 / 16) := by
      dsimp only [delta]; field_simp [hsqrt.ne', hD_pos.ne', hmu.1.ne']
    have h2 : (16 / (3 * Real.sqrt 3)) * (delta * mu / D) *
          ((4 * Real.pi * r * alpha * D) / (1 + (4 * Real.pi * r * alpha * D) ^ 2) ^ 2) =
        (16 / (3 * Real.sqrt 3)) * (4 * Real.pi * r * alpha * delta * mu) /
          (1 + (4 * Real.pi * r * alpha * D) ^ 2) ^ 2 := by
      field_simp [hD_pos.ne']
    rw [h1, ← hpeak, ← hz, h2]
  refine ⟨alpha, halpha_pos, fun m hm hstat ↦ ?_⟩
  have hres := abs_sub_le_mnoiseres_of_domain_bound hrec hr hmu hmStar hm hwStar hwStar_ne hdStar
    hη hd hdelta_nn halpha_pos hstat hbnd
  exact hres.trans_eq (by dsimp only [delta, D]; ring)

/-- Repaired small-`α` form of `\label{thm:mnoiseres}`: under `4πrα ((mMax - mMin) r + μ) ≤ 1 / √3`
and `2 η ≤ (16 / (3√3)) · 4πrα δ μ / (1 + (4πrα (2 + δ) μ)²)²` for any `δ ≥ 0`, every stationary
point `m ∈ [mMin, mMax]` satisfies `|m - m_*| ≤ (1 + δ) (μ / r)`. Unlike the general domain bound,
the denominator depends only on `(2 + δ) μ` and coexists with wide domains
`(1 + δ) μ < (mMax - mMin) r` whenever `n ≠ 0` and `δ > 4 η / (1 - 2 η)`. -/
theorem abs_sub_le_mnoiseres_small_alpha
    {tMin tMax r mMin mMax lamMax mu mStar m alpha delta : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {dStar n d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Icc mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule mu)
    (hwStar_ne : wStar ≠ 0) (hdStar : dStar = forwardOp tMin tMax r mStar wStar)
    (hη : ‖n‖ < ‖dStar‖) (hd : d = dStar + n) (hdelta : 0 ≤ delta) (halpha : 0 < alpha)
    (hstat : deriv (fun m' ↦ vpmObj tMin tMax r
      (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d) m = 0)
    (hsmall : 4 * Real.pi * r * alpha * ((mMax - mMin) * r + mu) ≤ 1 / Real.sqrt 3)
    (hbnd : 2 * (‖n‖ / ‖dStar‖) ≤ (16 / (3 * Real.sqrt 3)) *
      (4 * Real.pi * r * alpha * delta * mu) /
        (1 + (4 * Real.pi * r * alpha * (2 + delta) * mu) ^ 2) ^ 2) :
    |m - mStar| ≤ (1 + delta) * (mu / r) := by
  let lam : ℝ := (1 + delta) * mu
  have hlam : mu ≤ lam := le_mul_of_one_le_left hmu.1.le (le_add_of_nonneg_right hdelta)
  have hbnd' : 2 * (‖n‖ / ‖dStar‖) ≤ (16 / (3 * Real.sqrt 3)) *
      (4 * Real.pi * r * alpha * (lam - mu) /
        (1 + (4 * Real.pi * r * alpha * (lam + mu)) ^ 2) ^ 2) := by
    refine hbnd.trans_eq ?_
    dsimp only [lam]
    rw [show (1 + delta) * mu - mu = delta * mu by ring,
      show (1 + delta) * mu + mu = (2 + delta) * mu by ring,
      ← mul_assoc (4 * Real.pi * r * alpha), ← mul_assoc (4 * Real.pi * r * alpha),
      mul_div_assoc]
  simpa only [lam, mul_div_assoc] using
    abs_sub_le_of_deriv_vpmObj_ramp_eq_zero_noisy_small_alpha_Icc hrec hr hmu hlam hmStar hm
      hwStar hwStar_ne hdStar hη hd halpha hstat hsmall hbnd'

private lemma exists_wide_domain_stationary_of
    {tMax mMax mFlat mu alpha B_lo B_hi : ℝ}
    (htMax : tMax = mFlat + 5) (hmMax : mMax = mFlat + 2)
    (hmFlat : (1000 : ℝ) ≤ mFlat) (hmu : 0 < mu) (hmu_le : mu ≤ 1 / 4) (halpha : 0 < alpha)
    (hBlo_ge : 1 ≤ B_lo) (hBhi_nn : 0 ≤ B_hi)
    (hc_lo : B_lo ≤ 4 * Real.pi * alpha * (mFlat - 4))
    (hc_hi : 4 * Real.pi * alpha * (1 + mu) ≤ B_hi)
    (hcmp : mFlat / B_lo ^ 4 < (1 / 100) * (3 / 4) / (1 + B_hi ^ 2) ^ 2) :
    ∃ (m : ℝ) (wStar : Lp ℝ 2 (volume : Measure ℝ))
      (dStar n : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (-5 : ℝ) tMax))),
      FullRecordCondition (-5) tMax 1 1 mMax 2 ∧
      m ∈ Set.Icc (mFlat - 1) mFlat ∧ wStar ∈ waveletSuppSubmodule mu ∧ wStar ≠ 0 ∧
      dStar = forwardOp (-5) tMax 1 2 wStar ∧ ‖n‖ = (1 / 10) * ‖dStar‖ ∧
      ‖n‖ < ‖dStar‖ ∧
      (dStar : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (-5 : ℝ) tMax)]
        (Set.Icc (2 - mu) (2 + mu)).indicator (fun _ ↦ (4 * Real.pi)⁻¹) ∧
      (n : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (-5 : ℝ) tMax)]
        (Set.Icc (mFlat - mu) (mFlat + mu)).indicator
          (fun _ ↦ (1 / 10 : ℝ) * (4 * Real.pi)⁻¹) ∧
      deriv (fun m' ↦
        vpmObj (-5) tMax 1
          (multOp (rampLInfty (tauCutoff (-5) tMax 1 1 mMax)))
          alpha m' (dStar + n)) m = 0 := by
  subst htMax; subst hmMax
  have hμw : (volume : Measure ℝ) (Set.Icc (-mu) mu) ≠ ∞ := by simp [Real.volume_Icc]
  let wStar : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμw (1 : ℝ)
  obtain ⟨_, hw_ne, hw_mem⟩ := indicatorConstLp_symm_props
    (mu := mu) (c := 1) hmu one_ne_zero hμw
  have hrec : FullRecordCondition (-5) (mFlat + 5) 1 1 (mFlat + 2) 2 := by
    rw [fullRecordCondition_iff_le (by linarith)]; constructor <;> linarith
  let dStar := forwardOp (-5) (mFlat + 5) 1 2 wStar
  let dFar := forwardOp (-5) (mFlat + 5) 1 mFlat wStar
  let n : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (-5 : ℝ) (mFlat + 5))) :=
    (1 / 10 : ℝ) • dFar
  have hmu_ioc : mu ∈ Set.Ioc (0 : ℝ) 2 := ⟨hmu, by linarith⟩
  have hnorm_eq : ∀ m₀ ∈ Set.Ioo (1 : ℝ) (mFlat + 2),
      ‖forwardOp (-5) (mFlat + 5) 1 m₀ wStar‖ = (4 * Real.pi * 1)⁻¹ * ‖wStar‖ := fun _ hm₀ ↦
    norm_forwardOp_eq_of_fullRecordCondition hrec one_pos hmu_ioc hm₀ hw_mem
  have hdStar_norm := hnorm_eq 2 ⟨by norm_num, by linarith⟩
  have hn_norm : ‖n‖ = (1 / 10) * ‖dStar‖ := by
    dsimp only [n]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
      hnorm_eq mFlat ⟨by linarith, by linarith⟩, hdStar_norm]
  have hn_lt : ‖n‖ < ‖dStar‖ := by
    have : 0 < ‖dStar‖ :=
      hdStar_norm.symm ▸ mul_pos (inv_pos.mpr (by positivity)) (norm_pos_iff.mpr hw_ne)
    rw [hn_norm]; linarith
  have hd_ne : dStar + n ≠ 0 := fun h0 ↦ by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg] at hn_lt; exact lt_irrefl _ hn_lt
  have hsub₁ : Set.Icc (2 - mu) (2 + mu) ⊆ Set.Icc (-5) (mFlat + 5) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hsub₂ : Set.Icc (mFlat - mu) (mFlat + mu) ⊆ Set.Icc (-5) (mFlat + 5) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hdisj : Disjoint (Set.Icc (2 - mu) (2 + mu)) (Set.Icc (mFlat - mu) (mFlat + mu)) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hshift_ae : ∀ (m₀ : ℝ),
      (forwardOp (-5) (mFlat + 5) 1 m₀ wStar : ℝ → ℝ) =ᵐ[
          volume.restrict (Set.Icc (-5 : ℝ) (mFlat + 5))]
        (Set.Icc (m₀ - mu) (m₀ + mu)).indicator (fun _ ↦ (4 * Real.pi)⁻¹) := fun m₀ ↦
    (coeFn_forwardOp_indicatorConstLp_symm hμw).mono fun t ht ↦ by
      rw [ht, mul_one, mul_one, mul_one]
  have hd_ae : (dStar : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (-5 : ℝ) (mFlat + 5))]
      (Set.Icc (2 - mu) (2 + mu)).indicator (fun _ ↦ (4 * Real.pi)⁻¹) := hshift_ae 2
  have hf_ae : (dFar : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (-5 : ℝ) (mFlat + 5))]
      (Set.Icc (mFlat - mu) (mFlat + mu)).indicator (fun _ ↦ (4 * Real.pi)⁻¹) := hshift_ae mFlat
  have hn_ae : (n : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (-5 : ℝ) (mFlat + 5))]
      (Set.Icc (mFlat - mu) (mFlat + mu)).indicator
        (fun _ ↦ (1 / 10 : ℝ) * (4 * Real.pi)⁻¹) := by
    filter_upwards [Lp.coeFn_smul (1 / 10 : ℝ) dFar, hf_ae] with t hs hf
    rw [hs, Pi.smul_apply, smul_eq_mul, hf]
    by_cases hmem : t ∈ Set.Icc (mFlat - mu) (mFlat + mu)
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]
  have h_ray_eq : ∀ m : ℝ,
      ⟪dStar + n, gradMultOp (-5) (mFlat + 5) 1 alpha m (dStar + n)⟫_ℝ =
        (4 * Real.pi)⁻¹ ^ 2 * (∫ t in (2 - mu)..(2 + mu), gradMultFun 1 alpha m t) +
          ((1 / 10) * (4 * Real.pi)⁻¹) ^ 2 *
            (∫ t in (mFlat - mu)..(mFlat + mu), gradMultFun 1 alpha m t) := fun m ↦ by
    have hae := ae_sq_disjoint_combo (tMin := -5) (tMax := mFlat + 5) rfl hdisj
      (show dStar + n = (1 : ℝ) • dStar + (1 / 10 : ℝ) • dFar by simp [n]) hd_ae hf_ae
    rw [inner_gradMultOp_of_ae_indicator_sq (r := 1) (alpha := alpha) (m := m) (dStar + n)
      hsub₁ (by linarith) hsub₂ (by linarith) hae]; ring
  let g : ℝ → ℝ := fun m' ↦ deriv (fun m'' ↦
    vpmObj (-5) (mFlat + 5) 1
      (multOp (rampLInfty (tauCutoff (-5) (mFlat + 5) 1 1 (mFlat + 2)))) alpha m'' (dStar + n)) m'
  let c : ℝ := 4 * Real.pi * 1 * alpha
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hg_mFlat : 0 < g mFlat := by
    have hfar0 : ∫ t in (mFlat - mu)..(mFlat + mu), gradMultFun 1 alpha mFlat t = 0 := by
      simpa only [mul_one] using integral_gradMultFun_symm_eq_zero 1 alpha mFlat mu
    have hnear_pos : 0 < ∫ t in (2 - mu)..(2 + mu), gradMultFun 1 alpha mFlat t := by
      have hlo_pos : 0 < (c ^ 2 * (mFlat - 3)) / (1 + (c * mFlat) ^ 2) ^ 2 *
          ((2 + mu) - (2 - mu)) :=
        mul_pos (div_pos (mul_pos (sq_pos_of_pos hc_pos) (by linarith)) (by positivity))
          (by linarith)
      refine lt_of_lt_of_le hlo_pos
        (const_mul_le_intervalIntegral_of_Icc (by linarith : 2 - mu ≤ 2 + mu)
          (continuous_gradMultFun 1 alpha mFlat) fun t ht ↦ ?_)
      have hden_le : (1 + (c * (mFlat - t)) ^ 2) ^ 2 ≤ (1 + (c * mFlat) ^ 2) ^ 2 := by
        have h1 : 1 + (c * (mFlat - t)) ^ 2 ≤ 1 + (c * mFlat) ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left (by linarith [ht.1] : mFlat - t ≤ mFlat) hc_pos.le,
            mul_nonneg hc_pos.le (by linarith [ht.2] : 0 ≤ mFlat - t)]
        nlinarith [show 0 ≤ 1 + (c * (mFlat - t)) ^ 2 by positivity]
      rw [show gradMultFun 1 alpha mFlat t =
          (c ^ 2 * (mFlat - t)) / (1 + (c * (mFlat - t)) ^ 2) ^ 2 by
        rw [gradMultFun_def]; dsimp only [c]; ring]
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith [ht.2]) (sq_nonneg c)) (by positivity)).trans
        (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg c) (by linarith [ht.2]))
          (by positivity) hden_le)
    dsimp only [g]
    rw [deriv_vpmObj_ramp_eq_rayleigh one_pos ⟨by linarith, by linarith⟩ hd_ne,
      h_ray_eq mFlat, hfar0, mul_zero, add_zero]
    exact div_pos (mul_pos (sq_pos_of_pos (by positivity)) hnear_pos)
      (sq_pos_of_pos (norm_pos_iff.mpr hd_ne))
  have hg_prev : g (mFlat - 1) < 0 := by
    have hprev : ∀ t, gradMultFun 1 alpha (mFlat - 1) t =
        -(c ^ 2 * (t - (mFlat - 1))) / (1 + (c * (t - (mFlat - 1))) ^ 2) ^ 2 := fun t ↦ by
      rw [gradMultFun_def]; dsimp only [c]; ring
    have hnear_ub : ∫ t in (2 - mu)..(2 + mu), gradMultFun 1 alpha (mFlat - 1) t ≤
        (2 * mu) * (c ^ 2 * mFlat / B_lo ^ 4) := by
      refine (intervalIntegral_le_const_mul_of_Icc (by linarith : 2 - mu ≤ 2 + mu)
        (continuous_gradMultFun 1 alpha (mFlat - 1))
        (c := c ^ 2 * mFlat / B_lo ^ 4) fun t ht ↦ ?_).trans_eq (by ring)
      have hc_eq : c = 4 * Real.pi * alpha := by dsimp only [c]; ring
      have hc_ge : B_lo ≤ c * (mFlat - 1 - t) := by
        have h1 : mFlat - 4 ≤ mFlat - 1 - t := by linarith [ht.2]
        exact hc_lo.trans (by rw [← hc_eq]; exact mul_le_mul_of_nonneg_left h1 hc_pos.le)
      have hden_ge : B_lo ^ 4 ≤ (1 + (c * (t - (mFlat - 1))) ^ 2) ^ 2 := by
        have hsq : B_lo ^ 2 ≤ (c * (t - (mFlat - 1))) ^ 2 := by
          have : B_lo ^ 2 ≤ (c * (mFlat - 1 - t)) ^ 2 :=
            sq_le_sq₀ (by linarith) (by linarith) |>.2 hc_ge
          linarith [show (c * (t - (mFlat - 1))) ^ 2 = (c * (mFlat - 1 - t)) ^ 2 by ring]
        have h1 : B_lo ^ 2 ≤ 1 + (c * (t - (mFlat - 1))) ^ 2 := by linarith
        nlinarith [show 0 ≤ B_lo ^ 2 by positivity]
      rw [hprev, show -(c ^ 2 * (t - (mFlat - 1))) / (1 + (c * (t - (mFlat - 1))) ^ 2) ^ 2 =
          (c ^ 2 * (mFlat - 1 - t)) / (1 + (c * (t - (mFlat - 1))) ^ 2) ^ 2 by ring]
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith [ht.1] : mFlat - 1 - t ≤ mFlat) (sq_nonneg c))
        (by positivity)).trans
        (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg c) (by linarith))
          (by positivity) hden_ge)
    have hfar_ub : ∫ t in (mFlat - mu)..(mFlat + mu), gradMultFun 1 alpha (mFlat - 1) t ≤
        (2 * mu) * (-(c ^ 2 * (3 / 4) / (1 + B_hi ^ 2) ^ 2)) := by
      refine (intervalIntegral_le_const_mul_of_Icc (by linarith : mFlat - mu ≤ mFlat + mu)
        (continuous_gradMultFun 1 alpha (mFlat - 1))
        (c := -(c ^ 2 * (3 / 4) / (1 + B_hi ^ 2) ^ 2)) fun t ht ↦ ?_).trans_eq (by ring)
      have hc_eq : c = 4 * Real.pi * alpha := by dsimp only [c]; ring
      have harg_le : c * (t - (mFlat - 1)) ≤ B_hi := by
        have h1 : t - (mFlat - 1) ≤ 1 + mu := by linarith [ht.2]
        exact (mul_le_mul_of_nonneg_left h1 hc_pos.le).trans (hc_eq ▸ hc_hi)
      have harg_nn : 0 ≤ c * (t - (mFlat - 1)) :=
        mul_nonneg hc_pos.le (by linarith [ht.1])
      have hden_le : (1 + (c * (t - (mFlat - 1))) ^ 2) ^ 2 ≤ (1 + B_hi ^ 2) ^ 2 := by
        have hsq : (c * (t - (mFlat - 1))) ^ 2 ≤ B_hi ^ 2 :=
          (sq_le_sq₀ harg_nn hBhi_nn).2 harg_le
        have h1 : 1 + (c * (t - (mFlat - 1))) ^ 2 ≤ 1 + B_hi ^ 2 := by linarith
        nlinarith [show 0 ≤ 1 + (c * (t - (mFlat - 1))) ^ 2 by positivity]
      have hneg_ge : c ^ 2 * (3 / 4) / (1 + B_hi ^ 2) ^ 2 ≤
          (c ^ 2 * (t - (mFlat - 1))) / (1 + (c * (t - (mFlat - 1))) ^ 2) ^ 2 :=
        (div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg c) (by norm_num))
          (by positivity) hden_le).trans
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith [ht.1] : 3 / 4 ≤ t - (mFlat - 1))
              (sq_nonneg c))
            (by positivity))
      rw [hprev, neg_div]; linarith
    have hnum_neg :
        ⟪dStar + n, gradMultOp (-5) (mFlat + 5) 1 alpha (mFlat - 1) (dStar + n)⟫_ℝ < 0 := by
      rw [h_ray_eq (mFlat - 1)]
      have hcomb : (4 * Real.pi)⁻¹ ^ 2 * ((2 * mu) * (c ^ 2 * mFlat / B_lo ^ 4)) +
          ((1 / 10) * (4 * Real.pi)⁻¹) ^ 2 *
            ((2 * mu) * (-(c ^ 2 * (3 / 4) / (1 + B_hi ^ 2) ^ 2))) < 0 := by
        rw [show (4 * Real.pi)⁻¹ ^ 2 * ((2 * mu) * (c ^ 2 * mFlat / B_lo ^ 4)) +
            ((1 / 10) * (4 * Real.pi)⁻¹) ^ 2 *
              ((2 * mu) * (-(c ^ 2 * (3 / 4) / (1 + B_hi ^ 2) ^ 2))) =
            ((4 * Real.pi)⁻¹ ^ 2 * (2 * mu) * c ^ 2) *
              (mFlat / B_lo ^ 4 - (1 / 100) * (3 / 4) / (1 + B_hi ^ 2) ^ 2) by ring]
        exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hcmp)
      linarith [mul_le_mul_of_nonneg_left hnear_ub (sq_nonneg (4 * Real.pi)⁻¹),
        mul_le_mul_of_nonneg_left hfar_ub (sq_nonneg ((1 / 10) * (4 * Real.pi)⁻¹))]
    dsimp only [g]
    rw [deriv_vpmObj_ramp_eq_rayleigh one_pos ⟨by linarith, by linarith⟩ hd_ne]
    exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos (norm_pos_iff.mpr hd_ne))
  obtain ⟨m, hm_icc, hm_zero⟩ := intermediate_value_Icc (a := mFlat - 1) (b := mFlat)
    (by linarith) (continuous_deriv_vpmObj one_pos (memW1InftyLoc_rampLInfty _) alpha
      hd_ne).continuousOn ⟨hg_prev.le, hg_mFlat.le⟩
  exact ⟨m, wStar, dStar, n, hrec, hm_icc, hw_mem, hw_ne, rfl, hn_norm, hn_lt, hd_ae, hn_ae,
    hm_zero⟩

/-- Compiling erratum disproof for Symes's unguarded Theorem `\label{thm:mnoiseres}`: both the
literal `η < (√5 - 1) / 2` version with
`(1 + 2η(1 + η) / (1 - η(1 + η))) (μ / r)` and the repaired-threshold `2 η < 1` version with
`(1 + 4η / (1 - 2η)) (μ / r)` fail on wide domains at `α = 1`, `m_* = 2`, `m_\flat = 1000`,
`w_* = 1_{[-1/25, 1/25]}`, and `n = (1/10) F[1000] w_*`. -/
theorem mnoiseres_symes_false :
    (¬ ∀ (tMin tMax r mMin mMax lamMax mu mStar m alpha : ℝ)
        (wStar : Lp ℝ 2 (volume : Measure ℝ))
        (dStar n : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))),
        FullRecordCondition tMin tMax r mMin mMax lamMax →
        0 < r → 0 < mMin → mStar ∈ Set.Ioo mMin mMax → m ∈ Set.Ioo mMin mMax →
        mu ∈ Set.Ioc 0 lamMax → wStar ∈ waveletSuppSubmodule mu → wStar ≠ 0 →
        dStar = forwardOp tMin tMax r mStar wStar →
        ‖n‖ / ‖dStar‖ < (Real.sqrt 5 - 1) / 2 → 0 < alpha →
        deriv (fun m' ↦ vpmObj tMin tMax r
          (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' (dStar + n)) m = 0 →
        |m - mStar| ≤ (1 + 2 * (‖n‖ / ‖dStar‖) * (1 + ‖n‖ / ‖dStar‖) /
          (1 - (‖n‖ / ‖dStar‖) * (1 + ‖n‖ / ‖dStar‖))) * (mu / r)) ∧
    (¬ ∀ (tMin tMax r mMin mMax lamMax mu mStar m alpha : ℝ)
        (wStar : Lp ℝ 2 (volume : Measure ℝ))
        (dStar n : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))),
        FullRecordCondition tMin tMax r mMin mMax lamMax →
        0 < r → 0 < mMin → mStar ∈ Set.Ioo mMin mMax → m ∈ Set.Ioo mMin mMax →
        mu ∈ Set.Ioc 0 lamMax → wStar ∈ waveletSuppSubmodule mu → wStar ≠ 0 →
        dStar = forwardOp tMin tMax r mStar wStar →
        2 * (‖n‖ / ‖dStar‖) < 1 → 0 < alpha →
        deriv (fun m' ↦ vpmObj tMin tMax r
          (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' (dStar + n)) m = 0 →
        |m - mStar| ≤ (1 + 4 * (‖n‖ / ‖dStar‖) / (1 - 2 * (‖n‖ / ‖dStar‖))) * (mu / r)) := by
  obtain ⟨m, wStar, dStar, n, hrec, hm_icc, hw_mem, hw_ne, hdStar, hn_norm, hn_lt, _, _,
    hstat⟩ :=
    exists_wide_domain_stationary_of (tMax := 1005) (mMax := 1002) (mFlat := 1000)
      (mu := 1 / 25) (alpha := 1) (B_lo := 10000) (B_hi := 17)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three])
      (by linarith [Real.pi_lt_four]) (by norm_num)
  have hd_pos : 0 < ‖dStar‖ :=
    norm_pos_iff.mpr fun h0 ↦ by rw [h0, norm_zero] at hn_lt; linarith [norm_nonneg n]
  have hη_eq : ‖n‖ / ‖dStar‖ = 1 / 10 := by rw [hn_norm, mul_div_cancel_right₀ _ hd_pos.ne']
  have hη_symes : ‖n‖ / ‖dStar‖ < (Real.sqrt 5 - 1) / 2 := by
    rw [hη_eq]
    have h5 : (6 / 5 : ℝ) < Real.sqrt 5 :=
      (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    linarith
  have hm_ioo : m ∈ Set.Ioo (1 : ℝ) 1002 := ⟨by linarith [hm_icc.1], by linarith [hm_icc.2]⟩
  have hm_dist : (997 : ℝ) ≤ |m - 2| := by
    rw [abs_of_pos (by linarith [hm_icc.1])]; linarith [hm_icc.1]
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have h_wrong := h1 (-5) 1005 1 1 1002 2 (1 / 25) 2 m 1 wStar dStar n hrec one_pos one_pos
      ⟨by norm_num, by norm_num⟩ hm_ioo ⟨by norm_num, by norm_num⟩ hw_mem hw_ne hdStar
      hη_symes one_pos hstat
    rw [hη_eq] at h_wrong; norm_num at h_wrong; linarith
  · have h_wrong := h2 (-5) 1005 1 1 1002 2 (1 / 25) 2 m 1 wStar dStar n hrec one_pos one_pos
      ⟨by norm_num, by norm_num⟩ hm_ioo ⟨by norm_num, by norm_num⟩ hw_mem hw_ne hdStar
      (by rw [hη_eq]; norm_num) one_pos hstat
    rw [hη_eq] at h_wrong; norm_num at h_wrong; linarith

/-! ### 2. Noisy Inverse-Problem Sufficiency and Disproof -/

private lemma norm_cutoff_sub_sq_eq_add {tMin tMax a b : ℝ}
    (u v : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    let P := dataIntervalCutoffL tMin tMax a b
    ‖P u - v‖ ^ 2 = ‖P u - P v‖ ^ 2 + ‖v - P v‖ ^ 2 := by
  intro P
  have horth : ⟪P u - P v, v - P v⟫_ℝ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_sub (P u) (P v), Lp.coeFn_sub v (P v),
      coeFn_dataIntervalCutoffL tMin tMax a b u,
      coeFn_dataIntervalCutoffL tMin tMax a b v] with t h1 h2 hPu hPv
    simp only [RCLike.inner_apply, conj_trivial, Pi.zero_apply]
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, hPu, hPv]
    by_cases hmem : t ∈ Set.Icc a b <;> simp [hmem]
  have hneg_orth : ⟪P u - P v, -(v - P v)⟫_ℝ = 0 := by rw [inner_neg_right, horth, neg_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hneg_orth
  rw [show P u - P v + -(v - P v) = P u - v by abel, norm_neg, ← sq, ← sq, ← sq] at hpyth
  exact hpyth

private lemma dataIntervalCutoffL_forwardOp_eq_self
    {tMin tMax r mu lam mStar m : ℝ} {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {dStar : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hr : 0 < r) (hwStar : wStar ∈ waveletSuppSubmodule mu)
    (hdStar : dStar = forwardOp tMin tMax r mStar wStar)
    (hloc : |m - mStar| * r ≤ lam - mu) :
    dataIntervalCutoffL tMin tMax (-lam + m * r) (lam + m * r) dStar = dStar := by
  refine Lp.ext ?_
  rw [mem_waveletSuppSubmodule_iff] at hwStar
  have hw_shift : ∀ᵐ t ∂volume,
      t - mStar * r ∉ Set.Icc (-mu) mu → wStar (t - mStar * r) = 0 := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ)
        (-(mStar * r))).quasiMeasurePreserving.tendsto_ae.eventually hwStar
  filter_upwards [coeFn_dataIntervalCutoffL tMin tMax (-lam + m * r) (lam + m * r) dStar,
    hdStar ▸ coeFn_forwardOp tMin tMax r mStar wStar, ae_restrict_of_ae hw_shift]
    with t hcut hd hw
  rw [hcut]
  by_cases hmem : t ∈ Set.Icc (-lam + m * r) (lam + m * r)
  · exact Set.indicator_of_mem hmem _
  · have hnot : t - mStar * r ∉ Set.Icc (-mu) mu := by
      intro hmu_mem
      have h1 : |t - mStar * r| ≤ mu := abs_le.2 hmu_mem
      have h2 : |t - m * r| ≤ lam := by
        calc |t - m * r| = |(t - mStar * r) - (m - mStar) * r| := by ring_nf
          _ ≤ |t - mStar * r| + |(m - mStar) * r| := abs_sub _ _
          _ = |t - mStar * r| + |m - mStar| * r := by rw [abs_mul, abs_of_pos hr]
          _ ≤ mu + (lam - mu) := add_le_add h1 hloc
          _ = lam := by ring
      exact hmem ⟨by linarith [(abs_le.1 h2).1], by linarith [(abs_le.1 h2).2]⟩
    rw [Set.indicator_of_notMem hmem, hd, hw hnot, mul_zero]

/-- Structural unconditional noisy residual bound for `\label{thm:ipnoisesuf}`: whenever
`|m - m_*| r ≤ λ - μ` and `p + η ≤ 1` with `p = (4πrαλ)² / (1 + (4πrαλ)²)` and
`η = ‖n‖ / ‖d_*‖`, `‖F[m](E_λ w_α[m; d]) - d‖ ≤ (p + η) ‖d‖` holds unconditionally (without
assuming `d ≠ 0`, `λ ≤ λ_max`, or the factor-of-2 slack in `8πrαλ`). -/
theorem norm_forwardOp_cutoff_normalSol_sub_le_of_abs_sub_le
    {tMin tMax r mMin mMax lamMax mu lam mStar m alpha : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {dStar n d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Icc mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule mu)
    (hwStar_ne : wStar ≠ 0) (hdStar : dStar = forwardOp tMin tMax r mStar wStar)
    (hd : d = dStar + n) (halpha : 0 ≤ alpha) (hloc : |m - mStar| * r ≤ lam - mu)
    (hpη : (4 * Real.pi * r * alpha * lam) ^ 2 / (1 + (4 * Real.pi * r * alpha * lam) ^ 2) +
      ‖n‖ / ‖dStar‖ ≤ 1) :
    ‖forwardOp tMin tMax r m (waveletCutoffL lam
        (normalSol tMin tMax r (rampLInfty (tauCutoff tMin tMax r mMin mMax)) alpha m d)) - d‖ ≤
      ((4 * Real.pi * r * alpha * lam) ^ 2 / (1 + (4 * Real.pi * r * alpha * lam) ^ 2) +
        ‖n‖ / ‖dStar‖) * ‖d‖ := by
  have hdStar_pos : 0 < ‖dStar‖ := norm_dStar_pos hrec hr hmu hmStar hwStar hwStar_ne hdStar
  let tau : ℝ := tauCutoff tMin tMax r mMin mMax
  let w : Lp ℝ 2 (volume : Measure ℝ) := normalSol tMin tMax r (rampLInfty tau) alpha m d
  let u : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)) := forwardOp tMin tMax r m w
  let P := dataIntervalCutoffL tMin tMax (-lam + m * r) (lam + m * r)
  let p : ℝ := (4 * Real.pi * r * alpha * lam) ^ 2 / (1 + (4 * Real.pi * r * alpha * lam) ^ 2)
  let η : ℝ := ‖n‖ / ‖dStar‖
  have hp0 : 0 ≤ p := by dsimp only [p]; positivity
  have hη0 : 0 ≤ η := div_nonneg (norm_nonneg n) hdStar_pos.le
  have hPu_sub_Pd : ‖P u - P d‖ ≤ p * ‖P d‖ := by
    have hnorm_smul : ‖p • P d‖ = p * ‖P d‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hp0]
    rw [← hnorm_smul]
    refine Lp.norm_le_norm_of_ae_le ?_
    have ha_shift : ∀ᵐ t ∂volume,
        (rampLInfty tau : ℝ → ℝ) (t - m * r) = rampFun tau (t - m * r) := by
      simpa only [sub_eq_add_neg] using
        (measurePreserving_add_right (volume : Measure ℝ)
          (-(m * r))).quasiMeasurePreserving.tendsto_ae.eventually (coeFn_rampLInfty tau)
    filter_upwards [Lp.coeFn_sub (P u) (P d), Lp.coeFn_smul p (P d),
      coeFn_dataIntervalCutoffL tMin tMax (-lam + m * r) (lam + m * r) u,
      coeFn_dataIntervalCutoffL tMin tMax (-lam + m * r) (lam + m * r) d,
      coeFn_forwardOp_normalSol hr (rampLInfty tau) alpha m d,
      ae_restrict_of_ae ha_shift, ae_restrict_mem measurableSet_Icc]
      with t hsub hsmul hPu hPd hu ha ht_icc
    rw [hsub, hsmul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hPu, hPd,
      Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hmem : t ∈ Set.Icc (-lam + m * r) (lam + m * r)
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hu, ha]
      have htau : |t - m * r| ≤ tau := abs_le.2
        (Icc_shift_subset_neg_tauCutoff_tauCutoff hm
          ⟨by linarith [ht_icc.1], by linarith [ht_icc.2]⟩)
      rw [rampFun_eq_abs_of_abs_le htau]
      let y : ℝ := 4 * Real.pi * r * alpha * |t - m * r|
      let ymax : ℝ := 4 * Real.pi * r * alpha * lam
      have hy_le : y ≤ ymax := by
        have ht_le : |t - m * r| ≤ lam := abs_le.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        dsimp only [y, ymax]; exact mul_le_mul_of_nonneg_left ht_le (by positivity)
      have hy0 : 0 ≤ y := by dsimp only [y]; positivity
      have hy_sq : y ^ 2 ≤ ymax ^ 2 := by nlinarith
      have hrat : y ^ 2 / (1 + y ^ 2) ≤ p := by
        dsimp only [p]; change y ^ 2 / (1 + y ^ 2) ≤ ymax ^ 2 / (1 + ymax ^ 2)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hid : (1 + y ^ 2)⁻¹ * d t - d t = -(y ^ 2 / (1 + y ^ 2)) * d t := by
        have hden : 1 + y ^ 2 ≠ 0 := by positivity
        field_simp [hden]; ring
      rw [show (1 + (4 * Real.pi * r * alpha * |t - m * r|) ^ 2)⁻¹ * d t - d t =
          (1 + y ^ 2)⁻¹ * d t - d t from rfl, hid, abs_mul, abs_neg,
        abs_of_nonneg (by positivity : 0 ≤ y ^ 2 / (1 + y ^ 2)), abs_mul, abs_of_nonneg hp0]
      exact mul_le_mul_of_nonneg_right hrat (abs_nonneg _)
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]; simp
  have hPdStar : P dStar = dStar := dataIntervalCutoffL_forwardOp_eq_self hr hwStar hdStar hloc
  have hPd_eq : P d = dStar + P n := by rw [hd, map_add, hPdStar]
  have hd_sub_Pd : d - P d = n - P n := by rw [hPd_eq, hd]; abel
  let a : ℝ := ‖P d‖ / ‖dStar‖
  let b : ℝ := ‖n - P n‖ / ‖dStar‖
  let x : ℝ := ‖P n‖ / ‖dStar‖
  have hxb : x ^ 2 + b ^ 2 = η ^ 2 := by
    have hpyth := norm_sq_data_eq_norm_cutoff_sq_add tMin tMax (-lam + m * r) (lam + m * r) n
    dsimp only [x, b, η, P]
    rw [div_pow, div_pow, ← add_div, ← hpyth, div_pow]
  have hax : 1 - x ≤ a := by
    have htri : ‖dStar‖ - ‖P n‖ ≤ ‖P d‖ := by
      have := norm_sub_norm_le dStar (-P n)
      rwa [norm_neg, sub_neg_eq_add, ← hPd_eq] at this
    dsimp only [a, x]
    rw [one_sub_div hdStar_pos.ne']
    exact div_le_div_of_nonneg_right htri hdStar_pos.le
  have hquad := sq_weighted_sum_le_add_mul_sum_sq hp0 hη0 hpη
    (div_nonneg (norm_nonneg _) hdStar_pos.le) (div_nonneg (norm_nonneg _) hdStar_pos.le)
    (div_nonneg (norm_nonneg _) hdStar_pos.le) hxb hax
  have hmul := mul_le_mul_of_nonneg_right hquad (sq_nonneg ‖dStar‖)
  have hd_pyth := norm_sq_data_eq_norm_cutoff_sq_add tMin tMax (-lam + m * r) (lam + m * r) d
  have hLHS_sq : ‖forwardOp tMin tMax r m (waveletCutoffL lam w) - d‖ ^ 2 ≤
      ((p + η) * ‖d‖) ^ 2 := by
    rw [forwardOp_waveletCutoffL, norm_cutoff_sub_sq_eq_add u d]
    have h1 : ‖P u - P d‖ ^ 2 ≤ p ^ 2 * ‖P d‖ ^ 2 := by
      calc ‖P u - P d‖ ^ 2 ≤ (p * ‖P d‖) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hp0 (norm_nonneg _))).2 hPu_sub_Pd
        _ = p ^ 2 * ‖P d‖ ^ 2 := by ring
    have h2 : p ^ 2 * ‖P d‖ ^ 2 + ‖d - P d‖ ^ 2 = (p ^ 2 * a ^ 2 + b ^ 2) * ‖dStar‖ ^ 2 := by
      dsimp only [a, b]; rw [hd_sub_Pd]; field_simp [hdStar_pos.ne']
    have h3 : (p + η) ^ 2 * (a ^ 2 + b ^ 2) * ‖dStar‖ ^ 2 = ((p + η) * ‖d‖) ^ 2 := by
      dsimp only [a, b]; rw [← hd_sub_Pd]; field_simp [hdStar_pos.ne']
      rw [← hd_pyth]
    linarith [hmul]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (add_nonneg hp0 hη0) (norm_nonneg d))).1 hLHS_sq

/-- Inverse-problem sufficiency once `|m - m_*| r ≤ λ - μ` and
`(4πrαλ)² / (1 + (4πrαλ)²) + η ≤ ε ≤ 1`. -/
theorem isInverseProblemSolution_of_abs_sub_le
    {tMin tMax r mMin mMax lamMax mu lam mStar m alpha eps : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {dStar n d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Ioo mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule mu)
    (hwStar_ne : wStar ≠ 0) (hdStar : dStar = forwardOp tMin tMax r mStar wStar)
    (hd : d = dStar + n) (halpha : 0 ≤ alpha) (hloc : |m - mStar| * r ≤ lam - mu)
    (heps : (4 * Real.pi * r * alpha * lam) ^ 2 / (1 + (4 * Real.pi * r * alpha * lam) ^ 2) +
      ‖n‖ / ‖dStar‖ ≤ eps)
    (heps1 : eps ≤ 1) :
    IsInverseProblemSolution tMin tMax r mMin mMax d eps lam m (waveletCutoffL lam
      (normalSol tMin tMax r (rampLInfty (tauCutoff tMin tMax r mMin mMax)) alpha m d)) := by
  have hnorm := norm_forwardOp_cutoff_normalSol_sub_le_of_abs_sub_le hrec hr hmu hmStar
    (Set.Ioo_subset_Icc_self hm) hwStar hwStar_ne hdStar hd halpha hloc (heps.trans heps1)
  rw [isInverseProblemSolution_iff]
  refine ⟨hm, waveletCutoffL_mem_waveletSuppSubmodule lam _,
    hnorm.trans (mul_le_mul_of_nonneg_right heps (norm_nonneg d))⟩

/-- Corollary of `isInverseProblemSolution_of_abs_sub_le` under Symes's looser
`(8πrαλ)² / (1 + (8πrαλ)²) + η ≤ ε` threshold `\label{eqn:ipnoiseeps}`. -/
theorem isInverseProblemSolution_of_abs_sub_le_symes_eps
    {tMin tMax r mMin mMax lamMax mu lam mStar m alpha eps : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {dStar n d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Ioo mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule mu)
    (hwStar_ne : wStar ≠ 0) (hdStar : dStar = forwardOp tMin tMax r mStar wStar)
    (hd : d = dStar + n) (halpha : 0 ≤ alpha) (hloc : |m - mStar| * r ≤ lam - mu)
    (heps : (8 * Real.pi * r * alpha * lam) ^ 2 / (1 + (8 * Real.pi * r * alpha * lam) ^ 2) +
      ‖n‖ / ‖dStar‖ ≤ eps)
    (heps1 : eps ≤ 1) :
    IsInverseProblemSolution tMin tMax r mMin mMax d eps lam m (waveletCutoffL lam
      (normalSol tMin tMax r (rampLInfty (tauCutoff tMin tMax r mMin mMax)) alpha m d)) := by
  have hmono : (4 * Real.pi * r * alpha * lam) ^ 2 / (1 + (4 * Real.pi * r * alpha * lam) ^ 2) ≤
      (8 * Real.pi * r * alpha * lam) ^ 2 / (1 + (8 * Real.pi * r * alpha * lam) ^ 2) := by
    have h4_le : (4 * Real.pi * r * alpha * lam) ^ 2 ≤ (8 * Real.pi * r * alpha * lam) ^ 2 := by
      have : (8 * Real.pi * r * alpha * lam) ^ 2 = 4 * (4 * Real.pi * r * alpha * lam) ^ 2 := by
        ring
      linarith [sq_nonneg (4 * Real.pi * r * alpha * lam)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  exact isInverseProblemSolution_of_abs_sub_le hrec hr hmu hmStar hm hwStar hwStar_ne hdStar hd
    halpha hloc (by linarith) heps1

/-- Domain-uniform repaired Theorem `\label{thm:ipnoisesuf}`: at any stationary point
`m ∈ (mMin, mMax)` of `\tilde{J}_α[·; d]` satisfying `abs_sub_le_mnoiseres_of_domain_bound`
with `(2 + δ) μ ≤ λ` and `(4πrαλ)² / (1 + (4πrαλ)²) + η ≤ ε ≤ 1`,
`(m, E_λ w_α[m; d])` solves the inverse problem `\label{eqn:probstat0}`. -/
theorem isInverseProblemSolution_of_stationary_vpmObj_ramp_noisy
    {tMin tMax r mMin mMax lamMax mu lam mStar m alpha delta eps : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {dStar n d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Ioo mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule mu)
    (hwStar_ne : wStar ≠ 0) (hdStar : dStar = forwardOp tMin tMax r mStar wStar)
    (hη : ‖n‖ < ‖dStar‖) (hd : d = dStar + n) (hdelta : 0 ≤ delta) (halpha : 0 < alpha)
    (hstat : deriv (fun m' ↦ vpmObj tMin tMax r
      (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d) m = 0)
    (hbnd : 2 * (‖n‖ / ‖dStar‖) ≤ (16 / (3 * Real.sqrt 3)) *
      (4 * Real.pi * r * alpha * delta * mu) /
        (1 + (4 * Real.pi * r * alpha * ((mMax - mMin) * r + mu)) ^ 2) ^ 2)
    (hlam : (2 + delta) * mu ≤ lam)
    (heps : (4 * Real.pi * r * alpha * lam) ^ 2 / (1 + (4 * Real.pi * r * alpha * lam) ^ 2) +
      ‖n‖ / ‖dStar‖ ≤ eps)
    (heps1 : eps ≤ 1) :
    IsInverseProblemSolution tMin tMax r mMin mMax d eps lam m (waveletCutoffL lam
      (normalSol tMin tMax r (rampLInfty (tauCutoff tMin tMax r mMin mMax)) alpha m d)) := by
  have hm_dist := abs_sub_le_mnoiseres_of_domain_bound hrec hr hmu hmStar
    (Set.Ioo_subset_Icc_self hm) hwStar hwStar_ne hdStar hη hd hdelta halpha hstat hbnd
  have hloc : |m - mStar| * r ≤ lam - mu := by
    calc |m - mStar| * r ≤ (1 + delta) * mu := (le_div_iff₀ hr).mp hm_dist
      _ ≤ lam - mu := by linarith
  exact isInverseProblemSolution_of_abs_sub_le hrec hr hmu hmStar hm hwStar hwStar_ne hdStar hd
    halpha.le hloc heps heps1

/-- Repaired small-`α` form of Theorem `\label{thm:ipnoisesuf}`: for any `δ ≥ 0`, under
`4πrα ((mMax - mMin) r + μ) ≤ 1 / √3`, the small-`α` peak-matching inequality with `(2 + δ) μ`
denominator, `(2 + δ) μ ≤ λ`, and `(4πrαλ)² / (1 + (4πrαλ)²) + η ≤ ε ≤ 1`, any stationary point
`m ∈ (mMin, mMax)` yields an inverse problem solution `(m, E_λ w_α[m; d])`. -/
theorem isInverseProblemSolution_of_stationary_vpmObj_ramp_noisy_small_alpha
    {tMin tMax r mMin mMax lamMax mu lam mStar m alpha delta eps : ℝ}
    {wStar : Lp ℝ 2 (volume : Measure ℝ)}
    {dStar n d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hmu : mu ∈ Set.Ioc 0 lamMax) (hmStar : mStar ∈ Set.Ioo mMin mMax)
    (hm : m ∈ Set.Ioo mMin mMax) (hwStar : wStar ∈ waveletSuppSubmodule mu)
    (hwStar_ne : wStar ≠ 0) (hdStar : dStar = forwardOp tMin tMax r mStar wStar)
    (hη : ‖n‖ < ‖dStar‖) (hd : d = dStar + n) (hdelta : 0 ≤ delta) (halpha : 0 < alpha)
    (hstat : deriv (fun m' ↦ vpmObj tMin tMax r
      (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' d) m = 0)
    (hsmall : 4 * Real.pi * r * alpha * ((mMax - mMin) * r + mu) ≤ 1 / Real.sqrt 3)
    (hbnd : 2 * (‖n‖ / ‖dStar‖) ≤ (16 / (3 * Real.sqrt 3)) *
      (4 * Real.pi * r * alpha * delta * mu) /
        (1 + (4 * Real.pi * r * alpha * (2 + delta) * mu) ^ 2) ^ 2)
    (hlam : (2 + delta) * mu ≤ lam)
    (heps : (4 * Real.pi * r * alpha * lam) ^ 2 / (1 + (4 * Real.pi * r * alpha * lam) ^ 2) +
      ‖n‖ / ‖dStar‖ ≤ eps)
    (heps1 : eps ≤ 1) :
    IsInverseProblemSolution tMin tMax r mMin mMax d eps lam m (waveletCutoffL lam
      (normalSol tMin tMax r (rampLInfty (tauCutoff tMin tMax r mMin mMax)) alpha m d)) := by
  have hm_dist := abs_sub_le_mnoiseres_small_alpha hrec hr hmu hmStar (Set.Ioo_subset_Icc_self hm)
    hwStar hwStar_ne hdStar hη hd hdelta halpha hstat hsmall hbnd
  have hloc : |m - mStar| * r ≤ lam - mu := by
    rw [← mul_div_assoc] at hm_dist
    calc |m - mStar| * r ≤ (1 + delta) * mu := (le_div_iff₀ hr).mp hm_dist
      _ ≤ lam - mu := by linarith
  exact isInverseProblemSolution_of_abs_sub_le hrec hr hmu hmStar hm hwStar hwStar_ne hdStar hd
    halpha.le hloc heps heps1

/-- Compiling erratum disproof for Symes's unguarded Theorem `\label{thm:ipnoisesuf}`: on a
wide slowness domain at `α = 1/1000`, `m_* = 2`, `m_\flat = 10^5`, `μ = 1/4`, `λ = 1`, and
`ε = 1/2`, both the literal `\label{eqn:mnoisecond}` / `\label{eqn:ipnoiselam}` /
`\label{eqn:ipnoiseeps}` statement and the `2 η < 1` threshold version produce a stationary
point `m ∈ [99999, 100000]` where `‖F[m](E_λ w_α[m; d]) - d‖ ≥ ‖d_*‖ > (1/2) ‖d‖`, refuting
`IsInverseProblemSolution`. -/
theorem ipnoisesuf_symes_false :
    (¬ ∀ (tMin tMax r mMin mMax lamMax lam mu mStar m alpha eps : ℝ)
        (wStar : Lp ℝ 2 (volume : Measure ℝ))
        (dStar n : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))),
        FullRecordCondition tMin tMax r mMin mMax lamMax →
        0 < r → 0 < mMin → mStar ∈ Set.Ioo mMin mMax → m ∈ Set.Ioo mMin mMax →
        mu ∈ Set.Ioc 0 lamMax → lam ≤ lamMax →
        wStar ∈ waveletSuppSubmodule mu → wStar ≠ 0 →
        dStar = forwardOp tMin tMax r mStar wStar →
        ‖n‖ / ‖dStar‖ < (Real.sqrt 5 - 1) / 2 → 0 < alpha → 0 < eps → eps < 1 →
        deriv (fun m' ↦ vpmObj tMin tMax r
          (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' (dStar + n)) m = 0 →
        (2 + 2 * (‖n‖ / ‖dStar‖) * (1 + ‖n‖ / ‖dStar‖) /
          (1 - (‖n‖ / ‖dStar‖) * (1 + ‖n‖ / ‖dStar‖))) * mu ≤ lam →
        (8 * Real.pi * r * alpha * lam) ^ 2 / (1 + (8 * Real.pi * r * alpha * lam) ^ 2) +
          ‖n‖ / ‖dStar‖ ≤ eps →
        IsInverseProblemSolution tMin tMax r mMin mMax (dStar + n) eps lam m (waveletCutoffL lam
          (normalSol tMin tMax r (rampLInfty (tauCutoff tMin tMax r mMin mMax))
            alpha m (dStar + n)))) ∧
    (¬ ∀ (tMin tMax r mMin mMax lamMax lam mu mStar m alpha eps : ℝ)
        (wStar : Lp ℝ 2 (volume : Measure ℝ))
        (dStar n : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))),
        FullRecordCondition tMin tMax r mMin mMax lamMax →
        0 < r → 0 < mMin → mStar ∈ Set.Ioo mMin mMax → m ∈ Set.Ioo mMin mMax →
        mu ∈ Set.Ioc 0 lamMax → lam ≤ lamMax →
        wStar ∈ waveletSuppSubmodule mu → wStar ≠ 0 →
        dStar = forwardOp tMin tMax r mStar wStar →
        2 * (‖n‖ / ‖dStar‖) < 1 → 0 < alpha → 0 < eps → eps < 1 →
        deriv (fun m' ↦ vpmObj tMin tMax r
          (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' (dStar + n)) m = 0 →
        (2 + 4 * (‖n‖ / ‖dStar‖) / (1 - 2 * (‖n‖ / ‖dStar‖))) * mu ≤ lam →
        (4 * Real.pi * r * alpha * lam) ^ 2 / (1 + (4 * Real.pi * r * alpha * lam) ^ 2) +
          ‖n‖ / ‖dStar‖ ≤ eps →
        IsInverseProblemSolution tMin tMax r mMin mMax (dStar + n) eps lam m (waveletCutoffL lam
          (normalSol tMin tMax r (rampLInfty (tauCutoff tMin tMax r mMin mMax))
            alpha m (dStar + n)))) := by
  obtain ⟨m, wStar, dStar, n, hrec, hm_icc, hw_mem, hw_ne, hdStar, hn_norm, hn_lt, hd_ae, hn_ae,
    hstat⟩ :=
    exists_wide_domain_stationary_of (tMax := 100005) (mMax := 100002) (mFlat := 100000)
      (mu := 1 / 4) (alpha := 1 / 1000) (B_lo := 1000) (B_hi := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three])
      (by linarith [Real.pi_lt_four]) (by norm_num)
  have hd_pos : 0 < ‖dStar‖ :=
    norm_pos_iff.mpr fun h0 ↦ by rw [h0, norm_zero] at hn_lt; linarith [norm_nonneg n]
  have hη_eq : ‖n‖ / ‖dStar‖ = 1 / 10 := by rw [hn_norm, mul_div_cancel_right₀ _ hd_pos.ne']
  have hη_symes : ‖n‖ / ‖dStar‖ < (Real.sqrt 5 - 1) / 2 := by
    rw [hη_eq]
    have h5 : (6 / 5 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    linarith
  have hm_ioo : m ∈ Set.Ioo (1 : ℝ) 100002 := ⟨by linarith [hm_icc.1], by linarith [hm_icc.2]⟩
  let w_cut := waveletCutoffL 1 (normalSol (-5) 100005 1
    (rampLInfty (tauCutoff (-5) 100005 1 1 100002)) (1 / 1000) m (dStar + n))
  have hnot_sol : ¬ IsInverseProblemSolution (-5) 100005 1 1 100002 (dStar + n) (1 / 2) 1 m
      w_cut := by
    intro hsol
    rw [isInverseProblemSolution_iff] at hsol
    let P_star := dataIntervalCutoffL (-5) 100005 (7 / 4) (9 / 4)
    have hproj : P_star (forwardOp (-5) 100005 1 m w_cut - (dStar + n)) = -dStar := by
      refine Lp.ext ?_
      have hcut_ae :
          (fun t ↦ (w_cut : ℝ → ℝ) (t - m * 1)) =ᵐ[volume]
            fun t ↦ (Set.Icc (-1 : ℝ) 1).indicator
              (normalSol (-5) 100005 1 (rampLInfty (tauCutoff (-5) 100005 1 1 100002))
                (1 / 1000) m (dStar + n)) (t - m * 1) := by
        simpa only [sub_eq_add_neg, Function.comp_def] using
          (measurePreserving_add_right (volume : Measure ℝ)
            (-(m * 1))).quasiMeasurePreserving.ae_eq_comp
            (coeFn_waveletCutoffL 1 _)
      filter_upwards [coeFn_dataIntervalCutoffL (-5) 100005 (7 / 4) (9 / 4) _,
        Lp.coeFn_sub (forwardOp (-5) 100005 1 m w_cut) (dStar + n),
        Lp.coeFn_add dStar n, Lp.coeFn_neg dStar,
        coeFn_forwardOp (-5) 100005 1 m w_cut, ae_restrict_of_ae hcut_ae,
        hd_ae, hn_ae] with t hP hsub hadd hneg hF hw hd_t hn_t
      rw [hP, hneg]
      by_cases hmem : t ∈ Set.Icc (7 / 4 : ℝ) (9 / 4)
      · have hnot1 : t - m * 1 ∉ Set.Icc (-1 : ℝ) 1 := fun h ↦ by linarith [hmem.2, h.1, hm_icc.1]
        have hnot2 : t ∉ Set.Icc (100000 - (1 / 4 : ℝ)) (100000 + 1 / 4) :=
          fun h ↦ by linarith [hmem.2, h.1]
        rw [Set.indicator_of_mem hmem, hsub, Pi.sub_apply, hF, hw, Set.indicator_of_notMem hnot1,
          mul_zero, zero_sub, hadd, Pi.add_apply, hn_t, Set.indicator_of_notMem hnot2, add_zero,
          Pi.neg_apply]
      · have hnotd : t ∉ Set.Icc (2 - (1 / 4 : ℝ)) (2 + 1 / 4) :=
          fun h ↦ hmem ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem hmem, Pi.neg_apply, hd_t, Set.indicator_of_notMem hnotd,
          neg_zero]
    have hd_le_res : ‖dStar‖ ≤ ‖forwardOp (-5) 100005 1 m w_cut - (dStar + n)‖ := by
      have h1 := norm_dataIntervalCutoffL_apply_le (-5) 100005 (7 / 4) (9 / 4)
        (forwardOp (-5) 100005 1 m w_cut - (dStar + n))
      change ‖P_star (forwardOp (-5) 100005 1 m w_cut - (dStar + n))‖ ≤ _ at h1
      rwa [hproj, norm_neg] at h1
    have htri : ‖dStar + n‖ ≤ (11 / 10 : ℝ) * ‖dStar‖ := by
      calc ‖dStar + n‖ ≤ ‖dStar‖ + ‖n‖ := norm_add_le _ _
        _ = (11 / 10 : ℝ) * ‖dStar‖ := by rw [hn_norm]; ring
    linarith [hsol.2.2]
  have heps8 : (8 * Real.pi * 1 * (1 / 1000) * 1) ^ 2 /
      (1 + (8 * Real.pi * 1 * (1 / 1000) * 1) ^ 2) + ‖n‖ / ‖dStar‖ ≤ 1 / 2 := by
    rw [hη_eq]
    have hx : 8 * Real.pi * 1 * (1 / 1000) * 1 ≤ 1 / 10 := by linarith [Real.pi_lt_four]
    have hx_nn : 0 ≤ 8 * Real.pi * 1 * (1 / 1000) * 1 := by positivity
    have hx_sq : (8 * Real.pi * 1 * (1 / 1000) * 1) ^ 2 ≤ 1 / 100 := by nlinarith
    have hden : 1 ≤ 1 + (8 * Real.pi * 1 * (1 / 1000) * 1) ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    linarith [div_le_self (sq_nonneg (8 * Real.pi * 1 * (1 / 1000) * 1)) hden]
  have heps4 : (4 * Real.pi * 1 * (1 / 1000) * 1) ^ 2 /
      (1 + (4 * Real.pi * 1 * (1 / 1000) * 1) ^ 2) + ‖n‖ / ‖dStar‖ ≤ 1 / 2 := by
    have h4_le : (4 * Real.pi * 1 * (1 / 1000) * 1) ^ 2 /
        (1 + (4 * Real.pi * 1 * (1 / 1000) * 1) ^ 2) ≤
        (8 * Real.pi * 1 * (1 / 1000) * 1) ^ 2 /
        (1 + (8 * Real.pi * 1 * (1 / 1000) * 1) ^ 2) := by
      have hsq : (4 * Real.pi * 1 * (1 / 1000) * 1) ^ 2 ≤
          (8 * Real.pi * 1 * (1 / 1000) * 1) ^ 2 := by
        rw [show (8 * Real.pi * 1 * (1 / 1000) * 1) ^ 2 =
          4 * (4 * Real.pi * 1 * (1 / 1000) * 1) ^ 2 by ring]
        linarith [sq_nonneg (4 * Real.pi * 1 * (1 / 1000) * 1)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  refine ⟨fun h1 ↦ hnot_sol ?_, fun h2 ↦ hnot_sol ?_⟩
  · exact h1 (-5) 100005 1 1 100002 2 1 (1 / 4) 2 m (1 / 1000) (1 / 2) wStar dStar n hrec
      one_pos one_pos ⟨by norm_num, by norm_num⟩ hm_ioo ⟨by norm_num, by norm_num⟩
      (by norm_num) hw_mem hw_ne hdStar hη_symes (by norm_num) (by norm_num) (by norm_num) hstat
      (by rw [hη_eq]; norm_num) heps8
  · exact h2 (-5) 100005 1 1 100002 2 1 (1 / 4) 2 m (1 / 1000) (1 / 2) wStar dStar n hrec
      one_pos one_pos ⟨by norm_num, by norm_num⟩ hm_ioo ⟨by norm_num, by norm_num⟩
      (by norm_num) hw_mem hw_ne hdStar (by rw [hη_eq]; norm_num) (by norm_num) (by norm_num)
      (by norm_num) hstat (by rw [hη_eq]; norm_num) heps4

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness -/

private lemma noisy_intendedWitness_bounds {η : ℝ} (hη_eq : η = 1 / 100) :
    2 * η ≤ (16 / (3 * Real.sqrt 3)) *
      (4 * Real.pi * 1 * (1 / 200) * 1 * (1 / 2)) /
        (1 + (4 * Real.pi * 1 * (1 / 200) * ((5 - 1) * 1 + 1 / 2)) ^ 2) ^ 2 ∧
    2 * η ≤ (16 / (3 * Real.sqrt 3)) *
      (4 * Real.pi * 1 * (1 / 200) * 1 * (1 / 2)) /
        (1 + (4 * Real.pi * 1 * (1 / 200) * (2 + 1) * (1 / 2)) ^ 2) ^ 2 ∧
    4 * Real.pi * 1 * (1 / 200) * ((5 - 1) * 1 + 1 / 2) ≤ 1 / Real.sqrt 3 ∧
    1 / 2 + η * (3 * Real.sqrt 3 / (32 * Real.pi * 1 * (1 / 200))) *
      (1 + (8 * Real.pi * 1 * (1 / 200) * 2) ^ 2) ^ 2 ≤ 2 ∧
    (8 * Real.pi * 1 * (1 / 200) * (3 / 2)) ^ 2 /
      (1 + (8 * Real.pi * 1 * (1 / 200) * (3 / 2)) ^ 2) + η ≤ 1 / 2 ∧
    (4 * Real.pi * 1 * (1 / 200) * (3 / 2)) ^ 2 /
      (1 + (4 * Real.pi * 1 * (1 / 200) * (3 / 2)) ^ 2) + η ≤ 1 / 2 := by
  subst hη_eq
  have hsqrt_le : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have hsqrt_lt : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hbnd : 2 * (1 / 100 : ℝ) ≤ (16 / (3 * Real.sqrt 3)) *
      (4 * Real.pi * 1 * (1 / 200) * 1 * (1 / 2)) /
        (1 + (4 * Real.pi * 1 * (1 / 200) * ((5 - 1) * 1 + 1 / 2)) ^ 2) ^ 2 := by
    have hfac1 : (8 / 3 : ℝ) ≤ 16 / (3 * Real.sqrt 3) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    have hnum_gt : (3 / 100 : ℝ) ≤ 4 * Real.pi * 1 * (1 / 200) * 1 * (1 / 2) := by
      linarith [Real.pi_gt_three]
    have hden_lt : (1 + (4 * Real.pi * 1 * (1 / 200) * ((5 - 1) * 1 + 1 / 2)) ^ 2) ^ 2 ≤ 2 := by
      have ha : 4 * Real.pi * 1 * (1 / 200) * ((5 - 1) * 1 + 1 / 2) ≤ 9 / 25 := by
        linarith [Real.pi_lt_four]
      have hb : 1 + (4 * Real.pi * 1 * (1 / 200) * ((5 - 1) * 1 + 1 / 2)) ^ 2 ≤ 6 / 5 := by
        nlinarith [Real.pi_pos]
      nlinarith [sq_nonneg (4 * Real.pi * 1 * (1 / 200) * ((5 - 1) * 1 + 1 / 2))]
    have hfrac_gt : (3 / 200 : ℝ) ≤
        (4 * Real.pi * 1 * (1 / 200) * 1 * (1 / 2)) /
          (1 + (4 * Real.pi * 1 * (1 / 200) * ((5 - 1) * 1 + 1 / 2)) ^ 2) ^ 2 :=
      (div_le_div_of_nonneg_right hnum_gt (by positivity)).trans'
        ((div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_lt).trans_eq'
          (by norm_num))
    calc 2 * (1 / 100 : ℝ) = (8 / 3) * (3 / 200) / 2 := by norm_num
      _ ≤ (8 / 3) * (3 / 200) := by norm_num
      _ ≤ (16 / (3 * Real.sqrt 3)) *
            ((4 * Real.pi * 1 * (1 / 200) * 1 * (1 / 2)) /
              (1 + (4 * Real.pi * 1 * (1 / 200) * ((5 - 1) * 1 + 1 / 2)) ^ 2) ^ 2) :=
          mul_le_mul hfac1 hfrac_gt (by norm_num) (by positivity)
      _ = (16 / (3 * Real.sqrt 3)) * (4 * Real.pi * 1 * (1 / 200) * 1 * (1 / 2)) /
            (1 + (4 * Real.pi * 1 * (1 / 200) * ((5 - 1) * 1 + 1 / 2)) ^ 2) ^ 2 := by ring
  have hbnd_small : 2 * (1 / 100 : ℝ) ≤ (16 / (3 * Real.sqrt 3)) *
      (4 * Real.pi * 1 * (1 / 200) * 1 * (1 / 2)) /
        (1 + (4 * Real.pi * 1 * (1 / 200) * (2 + 1) * (1 / 2)) ^ 2) ^ 2 := by
    have hnn : 0 ≤ 4 * Real.pi * 1 * (1 / 200) * (2 + 1) * (1 / 2) := by positivity
    have harg : 4 * Real.pi * 1 * (1 / 200) * (2 + 1) * (1 / 2) ≤
        4 * Real.pi * 1 * (1 / 200) * ((5 - 1) * 1 + 1 / 2) := by linarith [Real.pi_pos]
    have hsq : (4 * Real.pi * 1 * (1 / 200) * (2 + 1) * (1 / 2)) ^ 2 ≤
        (4 * Real.pi * 1 * (1 / 200) * ((5 - 1) * 1 + 1 / 2)) ^ 2 := by nlinarith
    exact hbnd.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) 2))
  have hsmall : 4 * Real.pi * 1 * (1 / 200) * ((5 - 1) * 1 + 1 / 2) ≤ 1 / Real.sqrt 3 :=
    (by linarith [Real.pi_lt_four] : _ ≤ (1 / 2 : ℝ)).trans
      (one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by norm_num)) hsqrt_lt).le
  have hnoise : 1 / 2 + (1 / 100 : ℝ) * (3 * Real.sqrt 3 / (32 * Real.pi * 1 * (1 / 200))) *
      (1 + (8 * Real.pi * 1 * (1 / 200) * 2) ^ 2) ^ 2 ≤ 2 := by
    have hfac1 : 3 * Real.sqrt 3 / (32 * Real.pi * 1 * (1 / 200)) ≤ 25 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.pi_gt_three]
    have hfac2 : (1 + (8 * Real.pi * 1 * (1 / 200) * 2) ^ 2) ^ 2 ≤ 2 := by
      have ha : 8 * Real.pi * 1 * (1 / 200) * 2 ≤ 8 / 25 := by linarith [Real.pi_lt_four]
      have hb : 1 + (8 * Real.pi * 1 * (1 / 200) * 2) ^ 2 ≤ 6 / 5 := by nlinarith [Real.pi_pos]
      nlinarith [sq_nonneg (8 * Real.pi * 1 * (1 / 200) * 2)]
    linarith [mul_le_mul hfac1 hfac2 (by positivity) (by norm_num)]
  have heps : (8 * Real.pi * 1 * (1 / 200) * (3 / 2)) ^ 2 /
      (1 + (8 * Real.pi * 1 * (1 / 200) * (3 / 2)) ^ 2) + 1 / 100 ≤ 1 / 2 := by
    have hx : 8 * Real.pi * 1 * (1 / 200) * (3 / 2) ≤ 1 / 4 := by linarith [Real.pi_lt_four]
    have hx_nn : 0 ≤ 8 * Real.pi * 1 * (1 / 200) * (3 / 2) := by positivity
    have hx_sq : (8 * Real.pi * 1 * (1 / 200) * (3 / 2)) ^ 2 ≤ 1 / 16 := by nlinarith
    have hden : 1 ≤ 1 + (8 * Real.pi * 1 * (1 / 200) * (3 / 2)) ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    linarith [div_le_self (sq_nonneg (8 * Real.pi * 1 * (1 / 200) * (3 / 2))) hden]
  have heps4 : (4 * Real.pi * 1 * (1 / 200) * (3 / 2)) ^ 2 /
      (1 + (4 * Real.pi * 1 * (1 / 200) * (3 / 2)) ^ 2) + 1 / 100 ≤ 1 / 2 := by
    have h4_le : (4 * Real.pi * 1 * (1 / 200) * (3 / 2)) ^ 2 /
        (1 + (4 * Real.pi * 1 * (1 / 200) * (3 / 2)) ^ 2) ≤
        (8 * Real.pi * 1 * (1 / 200) * (3 / 2)) ^ 2 /
        (1 + (8 * Real.pi * 1 * (1 / 200) * (3 / 2)) ^ 2) := by
      have hsq : (4 * Real.pi * 1 * (1 / 200) * (3 / 2)) ^ 2 ≤
          (8 * Real.pi * 1 * (1 / 200) * (3 / 2)) ^ 2 := by
        rw [show (8 * Real.pi * 1 * (1 / 200) * (3 / 2)) ^ 2 =
          4 * (4 * Real.pi * 1 * (1 / 200) * (3 / 2)) ^ 2 by ring]
        linarith [sq_nonneg (4 * Real.pi * 1 * (1 / 200) * (3 / 2))]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  exact ⟨hbnd, hbnd_small, hsmall, hnoise, heps, heps4⟩

/-- Joint intended-domain non-vacuity witness on `tMin = -5`, `tMax = 10`, `r = 1`, `mMin = 1`,
`mMax = 5`, `λ_max = 2`, `μ = 1/2`, `λ = 3/2`, `m_* = 2`, `m = 2`, `α = 1/200`, `ε = 1/2`,
`w_* = 1_{[-1/2, 1/2]}`, and non-proportional asymmetric-support noise
`n = ((1/200) (4π)⁻¹) 1_{[0, 4]}`: simultaneously satisfies `FullRecordCondition`, wide-domain
non-triviality `(1 + δ) μ / r < mMax - mMin`, stationarity, genuine support overflow
`w_α[2; d] ∉ W_λ` (making `E_λ w_α[2; d] ≠ w_α[2; d]`), the hypotheses and conclusions of
`abs_sub_le_mnoisecor`, `abs_sub_le_mnoisecor_small_alpha`, `abs_sub_le_mnoiseres_of_domain_bound`,
`abs_sub_le_mnoiseres_small_alpha`, `isInverseProblemSolution_of_stationary_vpmObj_ramp_noisy`,
and `isInverseProblemSolution_of_stationary_vpmObj_ramp_noisy_small_alpha`. -/
theorem noisy_intendedWitness :
    ∃ (tMin tMax r mMin mMax lamMax lam mu mStar m alpha delta eps : ℝ)
      (wStar : Lp ℝ 2 (volume : Measure ℝ))
      (dStar n : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))),
      FullRecordCondition tMin tMax r mMin mMax lamMax ∧
      0 < r ∧ 0 < mMin ∧ mStar ∈ Set.Ioo mMin mMax ∧ m ∈ Set.Ioo mMin mMax ∧
      mu ∈ Set.Ioc 0 lamMax ∧ lam ∈ Set.Ioc 0 lamMax ∧ mu ≤ lam ∧
      (1 + delta) * mu / r < mMax - mMin ∧
      wStar ∈ waveletSuppSubmodule mu ∧ wStar ≠ 0 ∧
      dStar = forwardOp tMin tMax r mStar wStar ∧
      n ≠ 0 ∧ ‖n‖ < ‖dStar‖ ∧ 2 * (‖n‖ / ‖dStar‖) < 1 ∧
      ‖n‖ / ‖dStar‖ < (Real.sqrt 5 - 1) / 2 ∧
      0 ≤ delta ∧ 0 < alpha ∧ 0 < eps ∧ eps < 1 ∧
      deriv (fun m' ↦ vpmObj tMin tMax r
        (multOp (rampLInfty (tauCutoff tMin tMax r mMin mMax))) alpha m' (dStar + n)) m = 0 ∧
      normalSol tMin tMax r (rampLInfty (tauCutoff tMin tMax r mMin mMax)) alpha m (dStar + n) ∉
        waveletSuppSubmodule lam ∧
      2 * (‖n‖ / ‖dStar‖) ≤ (16 / (3 * Real.sqrt 3)) *
        (4 * Real.pi * r * alpha * delta * mu) /
          (1 + (4 * Real.pi * r * alpha * ((mMax - mMin) * r + mu)) ^ 2) ^ 2 ∧
      2 * (‖n‖ / ‖dStar‖) ≤ (16 / (3 * Real.sqrt 3)) *
        (4 * Real.pi * r * alpha * delta * mu) /
          (1 + (4 * Real.pi * r * alpha * (2 + delta) * mu) ^ 2) ^ 2 ∧
      (2 + delta) * mu ≤ lam ∧
      4 * Real.pi * r * alpha * ((mMax - mMin) * r + mu) ≤ 1 / Real.sqrt 3 ∧
      mu + (‖n‖ / ‖dStar‖) * (3 * Real.sqrt 3 / (32 * Real.pi * r * alpha)) *
        (1 + (8 * Real.pi * r * alpha * lamMax) ^ 2) ^ 2 ≤ lamMax ∧
      (8 * Real.pi * r * alpha * lam) ^ 2 / (1 + (8 * Real.pi * r * alpha * lam) ^ 2) +
        ‖n‖ / ‖dStar‖ ≤ eps ∧
      |m - mStar| ≤ (1 + delta) * mu / r ∧
      |m - mStar| ≤ mu / r + ((‖n‖ / ‖dStar‖) / alpha) *
        ((3 * Real.sqrt 3 / (32 * Real.pi * r ^ 2)) *
          (1 + (4 * Real.pi * r * alpha * ((mMax - mMin) * r + mu)) ^ 2) ^ 2) ∧
      |m - mStar| ≤ mu / r + ((‖n‖ / ‖dStar‖) / alpha) *
        ((3 * Real.sqrt 3 / (32 * Real.pi * r ^ 2)) *
          (1 + (8 * Real.pi * r * alpha * lamMax) ^ 2) ^ 2) ∧
      IsInverseProblemSolution tMin tMax r mMin mMax (dStar + n) eps lam m (waveletCutoffL lam
        (normalSol tMin tMax r (rampLInfty (tauCutoff tMin tMax r mMin mMax))
          alpha m (dStar + n))) := by
  have hμw : (volume : Measure ℝ) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) ≠ ∞ := by
    simp [Real.volume_Icc]
  let wStar : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμw (1 : ℝ)
  obtain ⟨hw_norm, hw_ne, hw_mem⟩ := indicatorConstLp_symm_props
    (mu := 1 / 2) (c := 1) (by norm_num) one_ne_zero hμw
  have hw_norm_one : ‖wStar‖ = 1 := by
    rw [show wStar = indicatorConstLp 2 measurableSet_Icc hμw (1 : ℝ) from rfl, hw_norm]; norm_num
  have hrec : FullRecordCondition (-5) 10 1 1 5 2 := by
    rw [fullRecordCondition_iff_le (by norm_num)]; norm_num
  let dStar := forwardOp (-5) 10 1 2 wStar
  have hdStar_norm : ‖dStar‖ = (4 * Real.pi)⁻¹ := by
    dsimp only [dStar]
    rw [norm_forwardOp_eq_of_fullRecordCondition hrec one_pos ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ hw_mem, hw_norm_one, mul_one, mul_one]
  have hdStar_pos : 0 < ‖dStar‖ := by rw [hdStar_norm]; positivity
  let μ_res : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (-5 : ℝ) 10)
  have hμn : μ_res (Set.Icc (0 : ℝ) 4) ≠ ∞ := by
    dsimp only [μ_res]; rw [Measure.restrict_apply measurableSet_Icc]
    exact ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono Set.inter_subset_left)
  let c_n : ℝ := (1 / 200 : ℝ) * (4 * Real.pi)⁻¹
  have hcn_pos : 0 < c_n := by dsimp only [c_n]; positivity
  let n : Lp ℝ 2 μ_res := indicatorConstLp 2 measurableSet_Icc hμn c_n
  have hsub_n : Set.Icc (0 : ℝ) 4 ⊆ Set.Icc (-5) 10 :=
    Set.Icc_subset_Icc (by norm_num) (by norm_num)
  have hn_sq : ‖n‖ ^ 2 = ((1 / 100 : ℝ) * (4 * Real.pi)⁻¹) ^ 2 := by
    dsimp only [n]
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, Real.norm_eq_abs,
      ENNReal.toReal_ofNat, measureReal_def, Measure.restrict_apply measurableSet_Icc,
      Set.inter_eq_left.mpr hsub_n, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num),
      mul_pow, sq_abs, show ((4 - 0 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = 4 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
    dsimp only [c_n]; ring
  have hn_norm : ‖n‖ = (1 / 100 : ℝ) * ‖dStar‖ := by
    rw [hdStar_norm]
    exact (sq_eq_sq₀ (norm_nonneg n) (by positivity)).1 hn_sq
  have hη_eq : ‖n‖ / ‖dStar‖ = 1 / 100 := by
    rw [hn_norm, mul_div_cancel_right₀ _ hdStar_pos.ne']
  have hn_lt : ‖n‖ < ‖dStar‖ := by rw [hn_norm]; linarith
  have hn_ne : n ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hn_norm; linarith
  have hd_ne : dStar + n ≠ 0 := fun h0 ↦ by
    rw [eq_neg_of_add_eq_zero_left h0, norm_neg] at hn_lt; exact lt_irrefl _ hn_lt
  have hη_symes : ‖n‖ / ‖dStar‖ < (Real.sqrt 5 - 1) / 2 := by
    rw [hη_eq]
    have h5 : (6 / 5 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    linarith
  have hd_ae : (dStar : ℝ → ℝ) =ᵐ[μ_res]
      (Set.Icc (3 / 2 : ℝ) (5 / 2)).indicator (fun _ ↦ (4 * Real.pi)⁻¹) := by
    have h := coeFn_forwardOp_indicatorConstLp_symm (tMin := -5) (tMax := 10) (r := 1)
      (mu := 1 / 2) (m₀ := 2) (c := 1) hμw
    convert h using 3 <;> norm_num
  have hn_ae : (n : ℝ → ℝ) =ᵐ[μ_res] (Set.Icc (0 : ℝ) 4).indicator (fun _ ↦ c_n) :=
    indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Icc) (hμs := hμn) (c := c_n)
  have hstat : deriv (fun m' ↦ vpmObj (-5) 10 1
      (multOp (rampLInfty (tauCutoff (-5) 10 1 1 5))) (1 / 200) m' (dStar + n)) 2 = 0 := by
    rw [deriv_vpmObj_ramp_eq_rayleigh one_pos ⟨by norm_num, by norm_num⟩ hd_ne, div_eq_zero_iff]
    left
    have hae_sq : ∀ᵐ t ∂μ_res,
        ((dStar + n : Lp ℝ 2 μ_res) : ℝ → ℝ) t ^ 2 =
          (Set.Icc (0 : ℝ) 4).indicator (fun _ ↦ c_n ^ 2) t +
          (Set.Icc (3 / 2 : ℝ) (5 / 2)).indicator
            (fun _ ↦ ((4 * Real.pi)⁻¹ + c_n) ^ 2 - c_n ^ 2) t := by
      filter_upwards [Lp.coeFn_add dStar n, hd_ae, hn_ae] with t hadd hdt hnt
      rw [hadd, Pi.add_apply, hdt, hnt]
      by_cases h1 : t ∈ Set.Icc (3 / 2 : ℝ) (5 / 2)
      · have h0 : t ∈ Set.Icc (0 : ℝ) 4 := ⟨by linarith [h1.1], by linarith [h1.2]⟩
        simp [h0, h1]
      · by_cases h0 : t ∈ Set.Icc (0 : ℝ) 4 <;> simp [h0, h1]
    have h1 : ∫ t in (0 : ℝ)..4, gradMultFun 1 (1 / 200) 2 t = 0 := by
      simpa only [mul_one, show (2 : ℝ) - 2 = 0 by norm_num, show (2 : ℝ) + 2 = 4 by norm_num]
        using integral_gradMultFun_symm_eq_zero 1 (1 / 200) 2 2
    have h2 : ∫ t in (3 / 2 : ℝ)..(5 / 2), gradMultFun 1 (1 / 200) 2 t = 0 := by
      simpa only [mul_one, show (2 : ℝ) - 1 / 2 = 3 / 2 by norm_num,
          show (2 : ℝ) + 1 / 2 = 5 / 2 by norm_num]
        using integral_gradMultFun_symm_eq_zero 1 (1 / 200) 2 (1 / 2)
    rw [inner_gradMultOp_of_ae_indicator_sq (dStar + n) hsub_n (by norm_num)
      (Set.Icc_subset_Icc (by norm_num) (by norm_num)) (by norm_num) hae_sq, h1, h2]; ring
  have hnot_mem : normalSol (-5) 10 1 (rampLInfty (tauCutoff (-5) 10 1 1 5)) (1 / 200) 2
      (dStar + n) ∉ waveletSuppSubmodule (3 / 2) := by
    intro hmem; rw [mem_waveletSuppSubmodule_iff] at hmem
    let tau := tauCutoff (-5) 10 1 1 5
    have hd_shift : ∀ᵐ t ∂volume, t + 2 ∈ Set.Icc (-5 : ℝ) 10 →
        ((dStar + n : Lp ℝ 2 μ_res) : ℝ → ℝ) (t + 2) =
          (Set.Icc (3 / 2 : ℝ) (5 / 2)).indicator (fun _ ↦ (4 * Real.pi)⁻¹) (t + 2) +
          (Set.Icc (0 : ℝ) 4).indicator (fun _ ↦ c_n) (t + 2) := by
      have hae_dn : ∀ᵐ u ∂volume, u ∈ Set.Icc (-5 : ℝ) 10 →
          ((dStar + n : Lp ℝ 2 μ_res) : ℝ → ℝ) u =
            (Set.Icc (3 / 2 : ℝ) (5 / 2)).indicator (fun _ ↦ (4 * Real.pi)⁻¹) u +
            (Set.Icc (0 : ℝ) 4).indicator (fun _ ↦ c_n) u := by
        rw [← ae_restrict_iff' measurableSet_Icc]
        filter_upwards [Lp.coeFn_add dStar n, hd_ae, hn_ae] with u hadd hdt hnt
        rw [hadd, Pi.add_apply, hdt, hnt]
      exact (measurePreserving_add_right (volume : Measure ℝ)
        (2 : ℝ)).quasiMeasurePreserving.tendsto_ae.eventually hae_dn
    have hfalse : ∀ᵐ t ∂volume.restrict (Set.Icc (8 / 5 : ℝ) 2), False := by
      filter_upwards [ae_restrict_of_ae (coeFn_normalSol (tMin := -5) (tMax := 10) (r := (1 : ℝ))
          (by norm_num) (rampLInfty tau) (1 / 200) 2 (dStar + n)),
        ae_restrict_of_ae hd_shift, ae_restrict_of_ae hmem,
        ae_restrict_mem measurableSet_Icc] with t hsol hdn hm0 ht
      have ht_rec : t ∈ Set.Icc (-5 - 2 * 1 : ℝ) (10 - 2 * 1) :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have ht2_rec : t + 2 ∈ Set.Icc (-5 : ℝ) 10 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hdn_val : ((dStar + n : Lp ℝ 2 μ_res) : ℝ → ℝ) (t + 2) = c_n := by
        rw [hdn ht2_rec, Set.indicator_of_notMem (fun h ↦ by linarith [ht.1, h.2]),
          Set.indicator_of_mem (show t + 2 ∈ Set.Icc (0 : ℝ) 4 from
            ⟨by linarith [ht.1], by linarith [ht.2]⟩), zero_add]
      have hsol_pos : 0 < (normalSol (-5) 10 1 (rampLInfty tau) (1 / 200) 2 (dStar + n) :
          ℝ → ℝ) t := by
        rw [hsol, ite_eq_left_iff.mpr (fun hnot ↦ absurd ht_rec hnot), mul_one,
          show t + 2 * 1 = t + 2 by ring, hdn_val]
        have hden : 0 < (4 * Real.pi * 1)⁻¹ ^ 2 + (1 / 200) ^ 2 * (rampLInfty tau t) ^ 2 :=
          add_pos_of_pos_of_nonneg (by positivity) (by positivity)
        positivity
      exact hsol_pos.ne' (hm0 fun hlam ↦ by linarith [ht.1, hlam.2])
    have hvol0 : (volume : Measure ℝ) (Set.Icc (8 / 5 : ℝ) 2) = 0 := by
      rw [← Measure.restrict_apply_univ]
      exact measure_mono_null (fun _ _ ↦ not_false) (ae_iff.mp hfalse)
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hvol0; linarith
  obtain ⟨hbnd, hbnd_small, hsmall, hnoise, heps, heps4⟩ := noisy_intendedWitness_bounds hη_eq
  have hm_icc : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 5 := ⟨by norm_num, by norm_num⟩
  have hm_ioo : (2 : ℝ) ∈ Set.Ioo (1 : ℝ) 5 := ⟨by norm_num, by norm_num⟩
  have hmu_ioc : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hloc_small : |(2 : ℝ) - 2| ≤ (1 + 1) * (1 / 2) / 1 :=
    (abs_sub_le_mnoiseres_small_alpha hrec one_pos hmu_ioc hm_ioo hm_icc hw_mem hw_ne rfl
      hn_lt rfl zero_le_one (by norm_num) hstat hsmall hbnd_small).trans_eq
      (mul_div_assoc _ _ _).symm
  have hcor1 := abs_sub_le_mnoisecor hrec one_pos hmu_ioc hm_ioo hm_icc hw_mem hw_ne rfl hn_lt rfl
    (by norm_num) hstat
  have hcor2 := abs_sub_le_mnoisecor_small_alpha hrec one_pos hmu_ioc hm_ioo hm_icc hw_mem hw_ne
    rfl hn_lt rfl (by norm_num) hstat hsmall hnoise
  have hsol_small := isInverseProblemSolution_of_stationary_vpmObj_ramp_noisy_small_alpha hrec
    one_pos hmu_ioc hm_ioo hm_ioo hw_mem hw_ne rfl hn_lt rfl zero_le_one (by norm_num) hstat
    hsmall hbnd_small (by norm_num) heps4 (by norm_num)
  exact ⟨-5, 10, 1, 1, 5, 2, 3 / 2, 1 / 2, 2, 2, 1 / 200, 1, 1 / 2, wStar, dStar, n,
    hrec, one_pos, one_pos, hm_ioo, hm_ioo, hmu_ioc, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, hw_mem, hw_ne, rfl, hn_ne, hn_lt, by rw [hη_eq]; norm_num, hη_symes,
    zero_le_one, by norm_num, by norm_num, by norm_num, hstat, hnot_mem, hbnd, hbnd_small,
    by norm_num, hsmall, hnoise, heps, hloc_small, hcor1, hcor2, hsol_small⟩

end Papers.arxiv_2110_15494

end
