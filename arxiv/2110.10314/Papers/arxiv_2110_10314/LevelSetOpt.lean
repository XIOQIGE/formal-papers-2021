module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar and Hailiang Liu,
"Global dynamics of the Euler-alignment system with weakly singular kernel",
arXiv:2110.10314 (v1), https://arxiv.org/abs/2110.10314.
Original paper copyright (c) 2021 Manas Bhatnagar and Hailiang Liu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.PDE.EulerAlignment.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Superlevel-Set Optimization Bounds and Threshold Counterexamples

Initial effective-flux-to-density ratio bounds, periodic strict-subcriticality consequences, a
smooth whole-line bounded-velocity obstruction
(`not_exists_pos_lb_lineEffectiveFlux_gaussian_arctan`, showing that on `X = ℝ` smooth
`ψ, ρ₀ ∈ L¹(ℝ)` and bounded `u₀` cannot satisfy `⨅ x, G(0, x) > 0` even when `G(0, x) > 0`
everywhere), superlevel-set density quotients and asymptotic thresholds, reusable Haar ball
integrals on `UnitAddCircle`, and a plateau-kernel counterexample clarifying the superlevel
cut-height domain (`arXiv:2110.10314v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_10314.initialRatioInf`,
  `Papers.arxiv_2110_10314.exists_pos_lb_of_ciInf_pos_periodic`,
  `Papers.arxiv_2110_10314.exists_pos_density_and_initialRatioInf_pos_of_flux_pos`
* `Papers.arxiv_2110_10314.gaussianLineProfile`, `Papers.arxiv_2110_10314.arctanLineVelocity`,
  `Papers.arxiv_2110_10314.not_exists_pos_lb_lineEffectiveFlux_gaussian_arctan`
* `Papers.arxiv_2110_10314.densityBoundQuotient`, `Papers.arxiv_2110_10314.densityBetaInf`,
  `Papers.arxiv_2110_10314.densityBetaInf_eq_sInf_unrestricted`,
  `Papers.arxiv_2110_10314.densityBeta`, `Papers.arxiv_2110_10314.fluxGamma`
* `Papers.arxiv_2110_10314.setIntegral_norm_rpow_neg_unitAddCircle`,
  `Papers.arxiv_2110_10314.not_memLp_top_of_norm_rpow_neg_le_unitAddCircle`
* `Papers.arxiv_2110_10314.plateauSingularKernel`,
  `Papers.arxiv_2110_10314.superlevelThreshold_plateauSingularKernel_two`,
  `Papers.arxiv_2110_10314.plateauCounterexampleDensity`,
  `Papers.arxiv_2110_10314.plateauCounterexampleVelocity`,
  `Papers.arxiv_2110_10314.initialRatioInf_plateauCounterexample`

## Source correspondence

* `main.tex` (`arXiv:2110.10314v1`): ``,
  ``, ``, ``, ``, ``,
  ``, ``, ``, ``.

## Formalization Notes

* In Section 3, Step 3 (`arXiv:2110.10314v1`, lines 515–518), `k₀ := sup {k : C₀ = ∫_{A_k} ψ}` is
  empty for `plateauSingularKernel` at `C₀ = 2` while `g < 0` on `(0, 4]`;
  `MeasureTheory.superlevelThreshold` (`= 4`) yields the exact positive domain `(4, ∞)`.
-/

public section

namespace Papers.arxiv_2110_10314

open Filter Function MeasureTheory PDE.EulerAlignment Set
open scoped ContDiff ENNReal Topology

/-! ### Part 1. Initial ratio `C₀`, periodic positivity, and whole-line counterexample -/

section InitialRatio

/-- Initial effective-flux-to-density infimum ratio over `{x : X | 0 < ρ₀ x}`. -/
noncomputable def initialRatioInf {X : Type*} (G₀ ρ₀ : X → ℝ) : ℝ :=
  sInf ((fun x ↦ G₀ x / ρ₀ x) '' {x : X | 0 < ρ₀ x})

theorem initialRatioInf_def {X : Type*} (G₀ ρ₀ : X → ℝ) :
    initialRatioInf G₀ ρ₀ = sInf ((fun x ↦ G₀ x / ρ₀ x) '' {x : X | 0 < ρ₀ x}) := by rfl

/-- When `ρ₀ > 0` everywhere, `initialRatioInf G₀ ρ₀` equals `⨅ x, G₀ x / ρ₀ x`. -/
theorem initialRatioInf_eq_ciInf_of_pos {X : Type*} {G₀ ρ₀ : X → ℝ} (hρ₀ : ∀ x, 0 < ρ₀ x) :
    initialRatioInf G₀ ρ₀ = ⨅ x, G₀ x / ρ₀ x := by
  have huniv : {x : X | 0 < ρ₀ x} = univ := eq_univ_of_forall hρ₀
  rw [initialRatioInf_def, huniv, image_univ, sInf_range]

/-- Nonnegativity of `initialRatioInf G₀ ρ₀` when `G₀ ≥ 0` on `{x | 0 < ρ₀ x}`. -/
theorem initialRatioInf_nonneg {X : Type*} {G₀ ρ₀ : X → ℝ}
    (hG₀ : ∀ x, 0 < ρ₀ x → 0 ≤ G₀ x) : 0 ≤ initialRatioInf G₀ ρ₀ := by
  rw [initialRatioInf_def]
  exact Real.sInf_nonneg fun _ ⟨x, hx, heq⟩ ↦ heq ▸ div_nonneg (hG₀ x hx) hx.le

/-- Lower bound `δ / R ≤ initialRatioInf G₀ ρ₀` when `ρ₀ ≤ R`, `δ ≤ G₀`, and `∃ x, 0 < ρ₀ x`. -/
theorem div_le_initialRatioInf {X : Type*} {G₀ ρ₀ : X → ℝ} {R δ : ℝ}
    (hρ_pos : ∃ x, 0 < ρ₀ x) (hR : ∀ x, ρ₀ x ≤ R) (hδ_nn : 0 ≤ δ) (hδ : ∀ x, δ ≤ G₀ x) :
    δ / R ≤ initialRatioInf G₀ ρ₀ := by
  obtain ⟨x₀, hx₀⟩ := hρ_pos; rw [initialRatioInf_def]
  refine le_csInf ⟨G₀ x₀ / ρ₀ x₀, ⟨x₀, hx₀, rfl⟩⟩ fun _ ⟨x, hx, heq⟩ ↦ heq ▸ ?_
  exact (div_le_div_of_nonneg_left hδ_nn hx (hR x)).trans (div_le_div_of_nonneg_right (hδ x) hx.le)

/-- Strict positivity of `initialRatioInf G₀ ρ₀` under bounded `ρ₀` and uniformly positive `G₀`. -/
theorem initialRatioInf_pos {X : Type*} {G₀ ρ₀ : X → ℝ} (hρ_pos : ∃ x, 0 < ρ₀ x)
    (hρ_bdd : ∃ R > 0, ∀ x, ρ₀ x ≤ R) (hG_pos : ∃ δ > 0, ∀ x, δ ≤ G₀ x) :
    0 < initialRatioInf G₀ ρ₀ := by
  obtain ⟨R, hR_pos, hR⟩ := hρ_bdd; obtain ⟨δ, hδ_pos, hδ⟩ := hG_pos
  exact (div_pos hδ_pos hR_pos).trans_le (div_le_initialRatioInf hρ_pos hR hδ_pos.le hδ)

/-- Pointwise upper bound `initialRatioInf G₀ ρ₀ ≤ G₀ x / ρ₀ x` whenever `0 < ρ₀ x`. -/
theorem initialRatioInf_le_div {X : Type*} {G₀ ρ₀ : X → ℝ} {x : X}
    (hx : 0 < ρ₀ x) (hG₀ : ∀ y, 0 < ρ₀ y → 0 ≤ G₀ y) :
    initialRatioInf G₀ ρ₀ ≤ G₀ x / ρ₀ x := by
  rw [initialRatioInf_def]
  exact csInf_le ⟨0, fun _ ⟨y, hy, heq⟩ ↦ heq ▸ div_nonneg (hG₀ y hy) hy.le⟩ ⟨x, hx, rfl⟩

/-- Pointwise linear comparison `initialRatioInf G₀ ρ₀ * ρ₀ x ≤ G₀ x` for `ρ₀ ≥ 0` and `G₀ ≥ 0`. -/
theorem mul_le_of_initialRatioInf {X : Type*} {G₀ ρ₀ : X → ℝ}
    (hρ₀ : ∀ y, 0 ≤ ρ₀ y) (hG₀ : ∀ y, 0 ≤ G₀ y) (x : X) :
    initialRatioInf G₀ ρ₀ * ρ₀ x ≤ G₀ x := by
  rcases (hρ₀ x).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact hG₀ x
  · exact (le_div_iff₀ hpos).mp (initialRatioInf_le_div hpos fun y _ ↦ hG₀ y)

private lemma period_integral_pos_of_exists_pos {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Periodic f 1) (hf_nn : ∀ x, 0 ≤ f x) (hf_pos : ∃ x₀, 0 < f x₀) :
    0 < ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), f x := by
  obtain ⟨x₀, hx₀⟩ := hf_pos
  let y₀ := toIcoMod zero_lt_one (-1 / 2) x₀
  have hy₀_mem : y₀ ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    have hmem := toIcoMod_mem_Ico zero_lt_one (-1 / 2) x₀
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hmem; exact Ico_subset_Icc_self hmem
  have hy₀_pos : 0 < f y₀ := by
    rwa [show y₀ = _ from (self_sub_toIcoDiv_zsmul zero_lt_one (-1 / 2) x₀).symm,
      hf_per.sub_zsmul_eq]
  exact intervalIntegral.integral_pos (by norm_num) hf_cont.continuousOn
    (fun x _ ↦ hf_nn x) ⟨y₀, hy₀_mem, hy₀_pos⟩

private lemma period_integral_deriv_eq_zero {u₀ : ℝ → ℝ} (hu_diff : ContDiff ℝ 1 u₀)
    (hu_per : Periodic u₀ 1) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), deriv u₀ x) = 0 := by
  have hdu_int := hu_diff.continuous_deriv_one.intervalIntegrable (μ := volume) (-1 / 2) (1 / 2)
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun x _ ↦ (hu_diff.differentiable one_ne_zero) x) hdu_int]
  have hper := hu_per (-1 / 2)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hper; linarith

/-- Periodicity of `u₀` forces `initialRatioInf (torusEffectiveFlux ψ ρ₀ u₀) ρ₀ ≤ ‖ψ‖_{L¹(𝕋)}`. -/
theorem initialRatioInf_le_lpNorm_one_torus {ψ : UnitAddCircle → ℝ} {ρ₀ u₀ : ℝ → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hρ_cont : Continuous ρ₀) (hρ_per : Periodic ρ₀ 1) (hρ_nn : ∀ x, 0 ≤ ρ₀ x)
    (hρ_pos : ∃ x₀, 0 < ρ₀ x₀) (hu_diff : ContDiff ℝ 1 u₀) (hu_per : Periodic u₀ 1)
    (hG_nn : ∀ x, 0 ≤ torusEffectiveFlux ψ ρ₀ u₀ x) :
    initialRatioInf (torusEffectiveFlux ψ ρ₀ u₀) ρ₀ ≤
      lpNorm ψ 1 (volume : Measure UnitAddCircle) := by
  let G₀ := torusEffectiveFlux ψ ρ₀ u₀
  let M := ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ x
  have hM_pos : 0 < M := period_integral_pos_of_exists_pos hρ_cont hρ_per hρ_nn hρ_pos
  have hdu_int := hu_diff.continuous_deriv_one.intervalIntegrable (μ := volume) (-1 / 2) (1 / 2)
  have hconv_int :=
    (continuous_torusConv hψ_int hρ_cont hρ_per).intervalIntegrable (μ := volume) (-1 / 2) (1 / 2)
  have hG_ii : IntervalIntegrable G₀ volume (-1 / 2) (1 / 2) := by
    rw [show G₀ = _ from torusEffectiveFlux_def ψ ρ₀ u₀]
    exact hdu_int.add hconv_int
  have hG_int_eq : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G₀ x) =
      lpNorm ψ 1 (volume : Measure UnitAddCircle) * M := by
    rw [show G₀ = _ from torusEffectiveFlux_def ψ ρ₀ u₀,
      intervalIntegral.integral_add hdu_int hconv_int,
      period_integral_deriv_eq_zero hu_diff hu_per, zero_add,
      integral_torusConv hψ_int hρ_cont hρ_per,
      MeasureTheory.lpNorm_one_eq_integral_of_ae_nonneg hψ_int hψ_nn]
  have hmono : initialRatioInf G₀ ρ₀ * M ≤ ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G₀ x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono (by norm_num)
      ((hρ_cont.intervalIntegrable (-1 / 2) (1 / 2)).const_mul _) hG_ii
      (mul_le_of_initialRatioInf hρ_nn hG_nn)
  exact le_of_mul_le_mul_right (hmono.trans_eq hG_int_eq) hM_pos

/-- For continuous `1`-periodic `g : ℝ → ℝ`, `0 < ⨅ x, g x ↔ ∃ δ > 0, ∀ x, δ ≤ g x`. -/
theorem exists_pos_lb_of_ciInf_pos_periodic {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_per : Periodic g 1) :
    0 < (⨅ x : ℝ, g x) ↔ ∃ δ > 0, ∀ x : ℝ, δ ≤ g x :=
  ⟨fun h ↦ ⟨⨅ x, g x, h, ciInf_le (bddBelow_range_of_continuous_periodic hg_cont hg_per)⟩,
    fun h ↦ h.choose_spec.1.trans_le (le_ciInf h.choose_spec.2)⟩

/-- Compactness of `[-1/2, 1/2]` gives `0 < ⨅ x, g x ↔ ∀ x, 0 < g x` for continuous `1`-periodic
`g`. -/
theorem ciInf_pos_iff_forall_pos_of_periodic {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_per : Periodic g 1) :
    0 < (⨅ x : ℝ, g x) ↔ ∀ x : ℝ, 0 < g x := by
  rw [exists_pos_lb_of_ciInf_pos_periodic hg_cont hg_per]
  refine ⟨fun h x ↦ h.choose_spec.1.trans_le (h.choose_spec.2 x), fun hpos ↦ ?_⟩
  obtain ⟨x₀, _, hx₀_min⟩ :=
    (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)).exists_isMinOn ⟨0, by norm_num⟩
      hg_cont.continuousOn
  refine ⟨g x₀, hpos x₀, fun x ↦ ?_⟩
  let y := toIcoMod zero_lt_one (-1 / 2) x
  have hy_mem : y ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    have hmem := toIcoMod_mem_Ico zero_lt_one (-1 / 2) x
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hmem; exact Ico_subset_Icc_self hmem
  have hy_eq : g y = g x := by
    rw [show y = _ from (self_sub_toIcoDiv_zsmul zero_lt_one (-1 / 2) x).symm, hg_per.sub_zsmul_eq]
  exact hy_eq ▸ hx₀_min hy_mem

/-- On `UnitAddCircle`, `0 < ⨅ x, torusEffectiveFlux ψ ρ₀ u₀ x` automatically implies
`∃ x₀, 0 < ρ₀ x₀`, `0 < ∫_{-1/2}^{1/2} ρ₀`, and `0 < initialRatioInf G₀ ρ₀ ≤ ‖ψ‖_{L¹(𝕋)}`. -/
theorem exists_pos_density_and_initialRatioInf_pos_of_flux_pos
    {ψ : UnitAddCircle → ℝ} {ρ₀ u₀ : ℝ → ℝ}
    (hψ_int : Integrable ψ (volume : Measure UnitAddCircle)) (hψ_nn : 0 ≤ᵐ[volume] ψ)
    (hρ_cont : Continuous ρ₀) (hρ_per : Periodic ρ₀ 1) (hρ_nn : ∀ x, 0 ≤ ρ₀ x)
    (hu_diff : ContDiff ℝ 1 u₀) (hu_per : Periodic u₀ 1)
    (hG_pos : 0 < ⨅ x : ℝ, torusEffectiveFlux ψ ρ₀ u₀ x) :
    (∃ x₀ : ℝ, 0 < ρ₀ x₀) ∧ 0 < (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ρ₀ x) ∧
      0 < initialRatioInf (torusEffectiveFlux ψ ρ₀ u₀) ρ₀ ∧
      initialRatioInf (torusEffectiveFlux ψ ρ₀ u₀) ρ₀ ≤
        lpNorm ψ 1 (volume : Measure UnitAddCircle) := by
  let G₀ := torusEffectiveFlux ψ ρ₀ u₀
  have hG_cont : Continuous G₀ := by
    rw [show G₀ = _ from torusEffectiveFlux_def ψ ρ₀ u₀]
    exact hu_diff.continuous_deriv_one.add (continuous_torusConv hψ_int hρ_cont hρ_per)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    (exists_pos_lb_of_ciInf_pos_periodic hG_cont (periodic_torusEffectiveFlux ψ hρ_per hu_per)).mp
      hG_pos
  have hρ_pos : ∃ x₀ : ℝ, 0 < ρ₀ x₀ := by
    by_contra hno; push Not at hno
    have hρ_zero : ρ₀ = 0 := funext fun x ↦ le_antisymm (hno x) (hρ_nn x)
    have hG_eq : G₀ = deriv u₀ := by ext x; simp [G₀, hρ_zero]
    have hint_zero : (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G₀ x) = 0 :=
      hG_eq ▸ period_integral_deriv_eq_zero hu_diff hu_per
    have hconst : (∫ _x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), δ) = δ := by
      simp [intervalIntegral.integral_const]; ring
    have hle : δ ≤ ∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), G₀ x := hconst ▸
      intervalIntegral.integral_mono (by norm_num) intervalIntegrable_const
        (hG_cont.intervalIntegrable (-1 / 2) (1 / 2)) hδ
    linarith
  obtain ⟨B, hB⟩ := bddAbove_range_of_continuous_periodic hρ_cont hρ_per
  exact ⟨hρ_pos, period_integral_pos_of_exists_pos hρ_cont hρ_per hρ_nn hρ_pos,
    initialRatioInf_pos hρ_pos ⟨max B 1, by positivity,
      fun x ↦ (hB ⟨x, rfl⟩).trans (le_max_left B 1)⟩ ⟨δ, hδ_pos, hδ⟩,
    initialRatioInf_le_lpNorm_one_torus hψ_int hψ_nn hρ_cont hρ_per hρ_nn hρ_pos
      hu_diff hu_per fun x ↦ hδ_pos.le.trans (hδ x)⟩

/-- Smooth strictly positive Gaussian profile `gaussianLineProfile x = exp (-x ^ 2)` on `ℝ`. -/
noncomputable def gaussianLineProfile (x : ℝ) : ℝ := Real.exp (-x ^ 2)

theorem gaussianLineProfile_def : gaussianLineProfile = fun x : ℝ ↦ Real.exp (-x ^ 2) := by rfl

@[simp, grind =]
theorem gaussianLineProfile_apply (x : ℝ) : gaussianLineProfile x = Real.exp (-x ^ 2) := by rfl

/-- Smooth bounded velocity profile `arctanLineVelocity x = arctan x` on `ℝ`. -/
noncomputable def arctanLineVelocity (x : ℝ) : ℝ := Real.arctan x

theorem arctanLineVelocity_def : arctanLineVelocity = Real.arctan := by rfl

@[simp, grind =]
theorem arctanLineVelocity_apply (x : ℝ) : arctanLineVelocity x = Real.arctan x := by rfl

/-- Smoothness, strict positivity, and `L¹(ℝ)` integrability of `gaussianLineProfile`, paired with
smoothness and uniform boundedness `|arctanLineVelocity x| ≤ π / 2` on `ℝ`. -/
theorem gaussian_arctan_line_regularity :
    ContDiff ℝ ∞ gaussianLineProfile ∧ (∀ x : ℝ, 0 < gaussianLineProfile x) ∧
      Integrable gaussianLineProfile (volume : Measure ℝ) ∧
      ContDiff ℝ ∞ arctanLineVelocity ∧ ∀ x : ℝ, |arctanLineVelocity x| ≤ Real.pi / 2 := by
  refine ⟨by rw [gaussianLineProfile_def]; fun_prop, fun _ ↦ Real.exp_pos _, ?_,
    by rw [arctanLineVelocity_def]; exact Real.contDiff_arctan, fun x ↦ ?_⟩
  · simpa [gaussianLineProfile_def, neg_one_mul] using integrable_exp_neg_mul_sq zero_lt_one
  · rw [arctanLineVelocity_apply, abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩

/-- Pointwise strict positivity of `lineEffectiveFlux` for the Gaussian-arctan whole-line data. -/
theorem lineEffectiveFlux_gaussian_arctan_pos (x : ℝ) :
    0 < lineEffectiveFlux gaussianLineProfile gaussianLineProfile arctanLineVelocity x := by
  rw [lineEffectiveFlux_apply, arctanLineVelocity_def, (Real.hasDerivAt_arctan x).deriv]
  have hdu_pos : 0 < 1 / (1 + x ^ 2) := by positivity
  have hconv_nn := MeasureTheory.scalarConv_nonneg_of_nonneg_right (μ := (volume : Measure ℝ))
    (ψ := gaussianLineProfile) (f := gaussianLineProfile)
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le) x
  linarith

/-- Smooth whole-line bounded-velocity counterexample: no `δ > 0` bounds `lineEffectiveFlux` below
on `ℝ` for `(gaussianLineProfile, gaussianLineProfile, arctanLineVelocity)`. -/
theorem not_exists_pos_lb_lineEffectiveFlux_gaussian_arctan :
    ¬ ∃ δ > 0, ∀ x : ℝ,
      δ ≤ lineEffectiveFlux gaussianLineProfile gaussianLineProfile arctanLineVelocity x := by
  obtain ⟨_, hpos, hint, hu_smooth, hu_bdd⟩ := gaussian_arctan_line_regularity
  have hnn : 0 ≤ᵐ[volume] gaussianLineProfile := Eventually.of_forall fun x ↦ (hpos x).le
  exact inf_lineEffectiveFlux_nonpos_of_bdd hint hnn hint hnn
    (hu_smooth.of_le (by simp)) ⟨Real.pi / 2, hu_bdd⟩

/-- The global infimum of `lineEffectiveFlux` for the Gaussian-arctan data equals `0`. -/
theorem ciInf_lineEffectiveFlux_gaussian_arctan :
    (⨅ x : ℝ, lineEffectiveFlux gaussianLineProfile gaussianLineProfile arctanLineVelocity x) =
      0 := by
  let G₀ := lineEffectiveFlux gaussianLineProfile gaussianLineProfile arctanLineVelocity
  refine le_antisymm ?_ (Real.iInf_nonneg fun x ↦ (lineEffectiveFlux_gaussian_arctan_pos x).le)
  by_contra hlt
  have hbdd : BddBelow (range G₀) :=
    ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ (lineEffectiveFlux_gaussian_arctan_pos x).le⟩
  exact not_exists_pos_lb_lineEffectiveFlux_gaussian_arctan
    ⟨⨅ x, G₀ x, lt_of_not_ge hlt, ciInf_le hbdd⟩

end InitialRatio

/-! ### Part 2. Superlevel-set density quotient `g(k)` and asymptotic thresholds `β`, `γ` -/

section LevelSetOptimization

variable {X : Type*} [MeasurableSpace X]

/-- Superlevel-set density bound quotient `M * k / (C₀ - ∫ x in superlevelSet ψ k, ψ x ∂μ)`. -/
noncomputable def densityBoundQuotient (μ : Measure X) (ψ : X → ℝ) (M C₀ k : ℝ) : ℝ :=
  M * k / (C₀ - ∫ x in MeasureTheory.superlevelSet ψ k, ψ x ∂μ)

theorem densityBoundQuotient_def (μ : Measure X) (ψ : X → ℝ) (M C₀ : ℝ) :
    densityBoundQuotient μ ψ M C₀ =
      fun k ↦ M * k / (C₀ - ∫ x in MeasureTheory.superlevelSet ψ k, ψ x ∂μ) := by rfl

@[simp, grind =]
theorem densityBoundQuotient_apply (μ : Measure X) (ψ : X → ℝ) (M C₀ k : ℝ) :
    densityBoundQuotient μ ψ M C₀ k =
      M * k / (C₀ - ∫ x in MeasureTheory.superlevelSet ψ k, ψ x ∂μ) := by rfl

/-- Infimum of `densityBoundQuotient μ ψ M C₀ k` over admissible `k ≥ 0` with `∫_{ψ ≥ k} ψ < C₀`. -/
noncomputable def densityBetaInf (μ : Measure X) (ψ : X → ℝ) (M C₀ : ℝ) : ℝ :=
  sInf (densityBoundQuotient μ ψ M C₀ ''
    {k : ℝ | 0 ≤ k ∧ (∫ x in MeasureTheory.superlevelSet ψ k, ψ x ∂μ) < C₀})

theorem densityBetaInf_def (μ : Measure X) (ψ : X → ℝ) (M C₀ : ℝ) :
    densityBetaInf μ ψ M C₀ = sInf (densityBoundQuotient μ ψ M C₀ ''
      {k : ℝ | 0 ≤ k ∧ (∫ x in MeasureTheory.superlevelSet ψ k, ψ x ∂μ) < C₀}) := by rfl

/-- When `ψ ∈ L¹(μ)` is a.e. nonnegative and `¬ lpNorm ψ 1 μ < C₀`, `densityBetaInf` agrees with
the unrestricted infimum over `{k : ℝ | (∫ x in superlevelSet ψ k, ψ x ∂μ) < C₀}`. -/
theorem densityBetaInf_eq_sInf_unrestricted {μ : Measure X} {ψ : X → ℝ}
    (hψ : Integrable ψ μ) (hψ_nn : 0 ≤ᵐ[μ] ψ) {C₀ : ℝ} (hC₀ : ¬ lpNorm ψ 1 μ < C₀) (M : ℝ) :
    densityBetaInf μ ψ M C₀ =
      sInf (densityBoundQuotient μ ψ M C₀ ''
        {k : ℝ | (∫ x in MeasureTheory.superlevelSet ψ k, ψ x ∂μ) < C₀}) := by
  have hset : {k : ℝ | 0 ≤ k ∧ (∫ x in MeasureTheory.superlevelSet ψ k, ψ x ∂μ) < C₀} =
      {k : ℝ | (∫ x in MeasureTheory.superlevelSet ψ k, ψ x ∂μ) < C₀} :=
    Set.ext fun k ↦ (MeasureTheory.setIntegral_superlevelSet_lt_iff_nonneg_and_lt hψ hψ_nn hC₀).symm
  rw [densityBetaInf_def, hset]

/-- Three-regime asymptotic density threshold `β` associated with `(ψ, M, C₀)`. -/
noncomputable def densityBeta (μ : Measure X) (ψ : X → ℝ) (M C₀ : ℝ) : ℝ := by
  classical
  exact if lpNorm ψ 1 μ < C₀ then 0
    else if MemLp ψ ∞ μ then M * lpNorm ψ ∞ μ / C₀ else densityBetaInf μ ψ M C₀

theorem densityBeta_def (μ : Measure X) (ψ : X → ℝ) (M C₀ : ℝ) :
    densityBeta μ ψ M C₀ =
      @ite ℝ (lpNorm ψ 1 μ < C₀) (Classical.propDecidable _) 0
        (@ite ℝ (MemLp ψ ∞ μ) (Classical.propDecidable _) (M * lpNorm ψ ∞ μ / C₀)
          (densityBetaInf μ ψ M C₀)) := by rfl

/-- In the subcritical-mass regime `lpNorm ψ 1 μ < C₀`, `densityBeta μ ψ M C₀ = 0`. -/
theorem densityBeta_of_lt {μ : Measure X} {ψ : X → ℝ} {M C₀ : ℝ} (h : lpNorm ψ 1 μ < C₀) :
    densityBeta μ ψ M C₀ = 0 := by classical simp only [densityBeta_def, h, ↓reduceIte]

/-- When `¬ lpNorm ψ 1 μ < C₀` and `ψ ∈ L^∞(μ)`, `densityBeta μ ψ M C₀ = M * lpNorm ψ ∞ μ / C₀`. -/
theorem densityBeta_of_memLp_top {μ : Measure X} {ψ : X → ℝ} {M C₀ : ℝ}
    (hC₀ : ¬ lpNorm ψ 1 μ < C₀) (hψ : MemLp ψ ∞ μ) :
    densityBeta μ ψ M C₀ = M * lpNorm ψ ∞ μ / C₀ := by
  classical simp only [densityBeta_def, hC₀, hψ, ↓reduceIte]

/-- For `ψ ∈ L^∞(μ)`, `0 ≤ M`, and `0 ≤ C₀`, `densityBeta μ ψ M C₀ ≤ M * lpNorm ψ ∞ μ / C₀`. -/
theorem densityBeta_le_div_of_memLp_top {μ : Measure X} {ψ : X → ℝ} {M C₀ : ℝ}
    (hM : 0 ≤ M) (hC₀ : 0 ≤ C₀) (hψ : MemLp ψ ∞ μ) :
    densityBeta μ ψ M C₀ ≤ M * lpNorm ψ ∞ μ / C₀ := by
  by_cases hlt : lpNorm ψ 1 μ < C₀
  · rw [densityBeta_of_lt hlt]; exact div_nonneg (mul_nonneg hM lpNorm_nonneg) hC₀
  · rw [densityBeta_of_memLp_top hlt hψ]

/-- In the unbounded large-mass regime, `densityBeta μ ψ M C₀ = densityBetaInf μ ψ M C₀`. -/
theorem densityBeta_of_not_lt_of_not_memLp_top {μ : Measure X} {ψ : X → ℝ} {M C₀ : ℝ}
    (hC₀ : ¬ lpNorm ψ 1 μ < C₀) (hψ : ¬ MemLp ψ ∞ μ) :
    densityBeta μ ψ M C₀ = densityBetaInf μ ψ M C₀ := by
  classical simp only [densityBeta_def, hC₀, hψ, ↓reduceIte]

/-- Asymptotic effective-flux threshold `γ` associated with `(ψ, M, ρ₀Norm, β)`. -/
noncomputable def fluxGamma (μ : Measure X) (ψ : X → ℝ) (M ρ₀Norm β : ℝ) : ℝ := by
  classical
  exact if MemLp ψ ∞ μ then M * lpNorm ψ ∞ μ else lpNorm ψ 1 μ * max ρ₀Norm β

theorem fluxGamma_def (μ : Measure X) (ψ : X → ℝ) (M ρ₀Norm β : ℝ) :
    fluxGamma μ ψ M ρ₀Norm β =
      @ite ℝ (MemLp ψ ∞ μ) (Classical.propDecidable _) (M * lpNorm ψ ∞ μ)
        (lpNorm ψ 1 μ * max ρ₀Norm β) := by rfl

/-- When `ψ ∈ L^∞(μ)`, `fluxGamma μ ψ M ρ₀Norm β = M * lpNorm ψ ∞ μ`. -/
theorem fluxGamma_of_memLp_top {μ : Measure X} {ψ : X → ℝ} {M ρ₀Norm β : ℝ} (hψ : MemLp ψ ∞ μ) :
    fluxGamma μ ψ M ρ₀Norm β = M * lpNorm ψ ∞ μ := by
  classical simp only [fluxGamma_def, hψ, ↓reduceIte]

/-- When `ψ ∉ L^∞(μ)`, `fluxGamma μ ψ M ρ₀Norm β = lpNorm ψ 1 μ * max ρ₀Norm β`. -/
theorem fluxGamma_of_not_memLp_top {μ : Measure X} {ψ : X → ℝ} {M ρ₀Norm β : ℝ}
    (hψ : ¬ MemLp ψ ∞ μ) : fluxGamma μ ψ M ρ₀Norm β = lpNorm ψ 1 μ * max ρ₀Norm β := by
  classical simp only [fluxGamma_def, hψ, ↓reduceIte]

/-- Nonnegativity of `densityBoundQuotient μ ψ M C₀ k` for `M ≥ 0`, `k ≥ 0`, and admissible `k`. -/
theorem densityBoundQuotient_nonneg {μ : Measure X} {ψ : X → ℝ} {M C₀ k : ℝ}
    (hM : 0 ≤ M) (hk : 0 ≤ k) (hadm : (∫ x in MeasureTheory.superlevelSet ψ k, ψ x ∂μ) < C₀) :
    0 ≤ densityBoundQuotient μ ψ M C₀ k :=
  div_nonneg (mul_nonneg hM hk) (sub_pos.mpr hadm).le

/-- Strict positivity of `densityBoundQuotient μ ψ M C₀ k` for `M, k > 0` and admissible `k`. -/
theorem densityBoundQuotient_pos {μ : Measure X} {ψ : X → ℝ} {M C₀ k : ℝ}
    (hM : 0 < M) (hk : 0 < k) (hadm : (∫ x in MeasureTheory.superlevelSet ψ k, ψ x ∂μ) < C₀) :
    0 < densityBoundQuotient μ ψ M C₀ k :=
  div_pos (mul_pos hM hk) (sub_pos.mpr hadm)

/-- Nonnegativity of `densityBetaInf μ ψ M C₀` whenever `0 ≤ M`. -/
theorem densityBetaInf_nonneg {μ : Measure X} {ψ : X → ℝ} {M C₀ : ℝ} (hM : 0 ≤ M) :
    0 ≤ densityBetaInf μ ψ M C₀ := by
  rw [densityBetaInf_def]
  exact Real.sInf_nonneg fun _ ⟨_, ⟨hk, hadm⟩, heq⟩ ↦ heq ▸ densityBoundQuotient_nonneg hM hk hadm

/-- Nonnegativity of `densityBeta μ ψ M C₀` whenever `0 ≤ M` and `0 ≤ C₀`. -/
theorem densityBeta_nonneg {μ : Measure X} {ψ : X → ℝ} {M C₀ : ℝ} (hM : 0 ≤ M) (hC₀ : 0 ≤ C₀) :
    0 ≤ densityBeta μ ψ M C₀ := by
  by_cases hlt : lpNorm ψ 1 μ < C₀
  · rw [densityBeta_of_lt hlt]
  · by_cases htop : MemLp ψ ∞ μ
    · rw [densityBeta_of_memLp_top hlt htop]; exact div_nonneg (mul_nonneg hM lpNorm_nonneg) hC₀
    · rw [densityBeta_of_not_lt_of_not_memLp_top hlt htop]; exact densityBetaInf_nonneg hM

/-- Nonnegativity of `fluxGamma μ ψ M ρ₀Norm β` whenever `0 ≤ M` and `0 ≤ β`. -/
theorem fluxGamma_nonneg {μ : Measure X} {ψ : X → ℝ} {M ρ₀Norm β : ℝ}
    (hM : 0 ≤ M) (hβ : 0 ≤ β) : 0 ≤ fluxGamma μ ψ M ρ₀Norm β := by
  by_cases htop : MemLp ψ ∞ μ
  · rw [fluxGamma_of_memLp_top htop]; exact mul_nonneg hM lpNorm_nonneg
  · rw [fluxGamma_of_not_memLp_top htop]; exact mul_nonneg lpNorm_nonneg (le_max_of_le_right hβ)

/-- Upper bound `densityBetaInf μ ψ M C₀ ≤ densityBoundQuotient μ ψ M C₀ k` at admissible
`k ≥ 0`. -/
theorem densityBetaInf_le_densityBoundQuotient {μ : Measure X} {ψ : X → ℝ} {M C₀ k : ℝ}
    (hM : 0 ≤ M) (hk : 0 ≤ k) (hadm : (∫ x in MeasureTheory.superlevelSet ψ k, ψ x ∂μ) < C₀) :
    densityBetaInf μ ψ M C₀ ≤ densityBoundQuotient μ ψ M C₀ k := by
  rw [densityBetaInf_def]
  exact csInf_le ⟨0, fun _ ⟨_, ⟨hk', hadm'⟩, heq⟩ ↦ heq ▸ densityBoundQuotient_nonneg hM hk' hadm'⟩
    ⟨k, ⟨hk, hadm⟩, rfl⟩

/-- When `lpNorm ψ 1 μ < C₀` for a.e. nonnegative `ψ ∈ L¹(μ)` and `0 ≤ M`, `densityBetaInf = 0`. -/
theorem densityBetaInf_eq_zero_of_lt {μ : Measure X} {ψ : X → ℝ} {M C₀ : ℝ}
    (hψ : Integrable ψ μ) (hψ_nn : 0 ≤ᵐ[μ] ψ) (hM : 0 ≤ M) (hC₀ : lpNorm ψ 1 μ < C₀) :
    densityBetaInf μ ψ M C₀ = 0 := by
  refine le_antisymm ?_ (densityBetaInf_nonneg hM)
  have hadm0 : (∫ x in MeasureTheory.superlevelSet ψ 0, ψ x ∂μ) < C₀ := by
    rwa [setIntegral_congr_set (MeasureTheory.superlevelSet_ae_eq_univ_of_nonneg hψ_nn le_rfl),
      setIntegral_univ, ← MeasureTheory.lpNorm_one_eq_integral_of_ae_nonneg hψ hψ_nn]
  simpa using densityBetaInf_le_densityBoundQuotient hM le_rfl hadm0

/-- When `ψ ∈ L^∞(μ)`, `0 ≤ M`, and `0 < C₀`, `densityBetaInf μ ψ M C₀ ≤ M * lpNorm ψ ∞ μ / C₀`. -/
theorem densityBetaInf_le_div_of_memLp_top {μ : Measure X} {ψ : X → ℝ} {M C₀ : ℝ}
    (hψ_top : MemLp ψ ∞ μ) (hM : 0 ≤ M) (hC₀ : 0 < C₀) :
    densityBetaInf μ ψ M C₀ ≤ M * lpNorm ψ ∞ μ / C₀ := by
  have h_eps : ∀ ε > (0 : ℝ), densityBetaInf μ ψ M C₀ ≤ M * (lpNorm ψ ∞ μ + ε) / C₀ := fun ε hε ↦ by
    let k := lpNorm ψ ∞ μ + ε
    have hint_zero : (∫ x in MeasureTheory.superlevelSet ψ k, ψ x ∂μ) = 0 :=
      setIntegral_measure_zero ψ (MeasureTheory.measure_superlevelSet_eq_zero_of_gt_lpNorm_top
        hψ_top (lt_add_of_pos_right _ hε))
    have hle := densityBetaInf_le_densityBoundQuotient hM (add_nonneg lpNorm_nonneg hε.le)
      (hint_zero.trans_lt hC₀)
    rwa [densityBoundQuotient_apply, hint_zero, sub_zero] at hle
  have htend : Tendsto (fun ε : ℝ ↦ M * (lpNorm ψ ∞ μ + ε) / C₀) (𝓝[>] 0)
      (𝓝 (M * (lpNorm ψ ∞ μ + 0) / C₀)) :=
    (((tendsto_const_nhds.add tendsto_id).const_mul M).div_const C₀).mono_left nhdsWithin_le_nhds
  rw [add_zero] at htend
  exact ge_of_tendsto htend (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall h_eps))

/-- Across all three regimes, `densityBetaInf μ ψ M C₀ ≤ densityBeta μ ψ M C₀`. -/
theorem densityBetaInf_le_densityBeta {μ : Measure X} {ψ : X → ℝ} {M C₀ : ℝ}
    (hψ : Integrable ψ μ) (hψ_nn : 0 ≤ᵐ[μ] ψ) (hM : 0 ≤ M) (hC₀ : 0 < C₀) :
    densityBetaInf μ ψ M C₀ ≤ densityBeta μ ψ M C₀ := by
  by_cases hlt : lpNorm ψ 1 μ < C₀
  · rw [densityBeta_of_lt hlt, densityBetaInf_eq_zero_of_lt hψ hψ_nn hM hlt]
  · by_cases htop : MemLp ψ ∞ μ
    · rw [densityBeta_of_memLp_top hlt htop]; exact densityBetaInf_le_div_of_memLp_top htop hM hC₀
    · rw [densityBeta_of_not_lt_of_not_memLp_top hlt htop]

/-- Coercivity `densityBoundQuotient μ ψ M C₀ k → +∞` as `k → +∞` for `ψ ∈ L¹(μ)`, `M, C₀ > 0`. -/
theorem tendsto_densityBoundQuotient_atTop {μ : Measure X} {ψ : X → ℝ} {M C₀ : ℝ}
    (hψ : Integrable ψ μ) (hM : 0 < M) (hC₀ : 0 < C₀) :
    Tendsto (densityBoundQuotient μ ψ M C₀) atTop atTop := by
  have hsub : Tendsto (fun k : ℝ ↦ C₀ - ∫ x in MeasureTheory.superlevelSet ψ k, ψ x ∂μ)
      atTop (𝓝 C₀) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (MeasureTheory.tendsto_setIntegral_superlevelSet_atTop hψ)
  simpa only [densityBoundQuotient_def, div_eq_mul_inv, id_eq] using
    (Tendsto.const_mul_atTop hM tendsto_id).atTop_mul_pos (inv_pos.mpr hC₀) (hsub.inv₀ hC₀.ne')

/-- Minimizing-sequence transfer from all admissible `k ≥ 0` to `densityBetaInf`. -/
theorem le_max_densityBetaInf_of_forall_admissible {μ : Measure X} {ψ : X → ℝ} {M C₀ r r₀ : ℝ}
    (hψ : Integrable ψ μ) (hC₀ : 0 < C₀)
    (h : ∀ k ≥ 0, (∫ x in MeasureTheory.superlevelSet ψ k, ψ x ∂μ) < C₀ →
      r ≤ max r₀ (densityBoundQuotient μ ψ M C₀ k)) :
    r ≤ max r₀ (densityBetaInf μ ψ M C₀) := by
  rcases le_or_gt r r₀ with hr | hr
  · exact le_max_of_le_left hr
  · refine le_max_of_le_right ?_
    obtain ⟨K, hK_nn, hK⟩ := MeasureTheory.exists_setIntegral_superlevelSet_lt hψ hC₀
    rw [densityBetaInf_def]
    refine le_csInf ⟨densityBoundQuotient μ ψ M C₀ K, ⟨K, ⟨hK_nn, hK K le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨k, ⟨hk, hadm⟩, rfl⟩
    exact (le_max_iff.mp (h k hk hadm)).resolve_left hr.not_ge

/-- Minimizing-sequence transfer from all admissible `k ≥ 0` to `densityBeta`. -/
theorem le_max_densityBeta_of_forall_admissible {μ : Measure X} {ψ : X → ℝ} {M C₀ r r₀ : ℝ}
    (hψ : Integrable ψ μ) (hψ_nn : 0 ≤ᵐ[μ] ψ) (hM : 0 ≤ M) (hC₀ : 0 < C₀)
    (h : ∀ k ≥ 0, (∫ x in MeasureTheory.superlevelSet ψ k, ψ x ∂μ) < C₀ →
      r ≤ max r₀ (densityBoundQuotient μ ψ M C₀ k)) :
    r ≤ max r₀ (densityBeta μ ψ M C₀) :=
  (le_max_densityBetaInf_of_forall_admissible hψ hC₀ h).trans
    (max_le_max_left r₀ (densityBetaInf_le_densityBeta hψ hψ_nn hM hC₀))

/-- Strict improvement of `densityBoundQuotient` over `2 * M * k / C₀` when
`4 * ∫_{ψ ≥ k} ψ < C₀`. -/
theorem densityBoundQuotient_lt_two_mul_div {μ : Measure X} {ψ : X → ℝ} {M C₀ k : ℝ}
    (hM : 0 < M) (hk : 0 < k) (hI_nn : 0 ≤ ∫ x in MeasureTheory.superlevelSet ψ k, ψ x ∂μ)
    (h4I : 4 * (∫ x in MeasureTheory.superlevelSet ψ k, ψ x ∂μ) < C₀) :
    densityBoundQuotient μ ψ M C₀ k < 2 * M * k / C₀ := by
  rw [densityBoundQuotient_apply, show 2 * M * k / C₀ = M * k / (C₀ / 2) by ring]
  exact div_lt_div_of_pos_left (mul_pos hM hk) (half_pos (by linarith)) (by linarith)

end LevelSetOptimization

/-! ### Part 3. Reusable Haar norm-ball and singular-cusp lemmas on `UnitAddCircle` -/

section UnitAddCircleBalls

/-- Identification of `{z : UnitAddCircle | ‖z‖ ≤ r}` with `Metric.closedBall 0 r`. -/
theorem norm_le_eq_closedBall_unitAddCircle (r : ℝ) :
    {z : UnitAddCircle | ‖z‖ ≤ r} = Metric.closedBall (0 : UnitAddCircle) r := by
  ext z; simp [dist_zero_right]

/-- Measurability of `{z : UnitAddCircle | ‖z‖ ≤ r}`. -/
theorem measurableSet_norm_le_unitAddCircle (r : ℝ) :
    MeasurableSet {z : UnitAddCircle | ‖z‖ ≤ r} :=
  norm_le_eq_closedBall_unitAddCircle r ▸ measurableSet_closedBall

/-- Singleton `{0}` has Haar measure zero on `UnitAddCircle`. -/
theorem measure_singleton_zero_unitAddCircle :
    (volume : Measure UnitAddCircle) {(0 : UnitAddCircle)} = 0 := by
  rw [← Metric.closedBall_zero (x := (0 : UnitAddCircle))]
  rw [AddCircle.volume_closedBall]
  simp

/-- Almost every point of `UnitAddCircle` is nonzero. -/
private lemma ae_ne_zero_unitAddCircle : ∀ᵐ z : UnitAddCircle ∂volume, z ≠ 0 := by
  rw [ae_iff]; simp

/-- Every point of `UnitAddCircle` has quotient norm at most `1 / 2`. -/
theorem norm_le_half_eq_univ_unitAddCircle :
    {z : UnitAddCircle | ‖z‖ ≤ (1 / 2 : ℝ)} = univ :=
  eq_univ_of_forall fun z ↦ by
    simpa using AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := z) one_ne_zero

/-- Exact integrability and Haar ball integral `2 * r ^ (1 - s) / (1 - s)` of `z ↦ ‖z‖ ^ (-s)` over
`{z : UnitAddCircle | ‖z‖ ≤ r}` for `s < 1` and `0 ≤ r ≤ 1 / 2`. -/
theorem setIntegral_norm_rpow_neg_unitAddCircle {s r : ℝ} (hs : s < 1)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1 / 2) :
    IntegrableOn (fun z : UnitAddCircle ↦ ‖z‖ ^ (-s)) {z | ‖z‖ ≤ r} volume ∧
      (∫ z in {z : UnitAddCircle | ‖z‖ ≤ r}, ‖z‖ ^ (-s)) = 2 * r ^ (1 - s) / (1 - s) := by
  have hns : -1 < -s := by linarith
  have h1s : 0 < 1 - s := by linarith
  have h0r : IntervalIntegrable (fun y : ℝ ↦ |y| ^ (-s)) volume 0 r :=
    (intervalIntegral.intervalIntegrable_rpow' hns).congr fun y hy ↦ by
      rw [uIoc_of_le hr₀] at hy; simp [abs_of_pos hy.1]
  have hr0 : IntervalIntegrable (fun y : ℝ ↦ |y| ^ (-s)) volume (-r) 0 := by
    simpa [abs_neg, neg_zero] using ((IntervalIntegrable.iff_comp_neg (by simp)).mp h0r).symm
  have h0r_val : (∫ y in (0 : ℝ)..r, |y| ^ (-s)) = r ^ (1 - s) / (1 - s) := by
    have hcongr : (∫ y in (0 : ℝ)..r, |y| ^ (-s)) = ∫ y in (0 : ℝ)..r, y ^ (-s) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [uIcc_of_le hr₀] at hy; rw [abs_of_nonneg hy.1]
    rw [hcongr, integral_rpow (Or.inl hns), show -s + 1 = 1 - s by ring, Real.zero_rpow h1s.ne',
      sub_zero]
  have hrr_val : (∫ y in (-r)..r, |y| ^ (-s)) = 2 * r ^ (1 - s) / (1 - s) := by
    have hneg : (∫ y in (-r)..0, |y| ^ (-s)) = r ^ (1 - s) / (1 - s) := by
      rw [show (∫ y in (-r)..0, |y| ^ (-s)) = ∫ y in (-r)..0, |-y| ^ (-s) by simp [abs_neg],
        intervalIntegral.integral_comp_neg (fun y : ℝ ↦ |y| ^ (-s)), neg_neg, neg_zero, h0r_val]
    rw [← intervalIntegral.integral_add_adjacent_intervals hr0 h0r, hneg, h0r_val]; ring
  let B : Set UnitAddCircle := {z : UnitAddCircle | ‖z‖ ≤ r}
  let g : UnitAddCircle → ℝ := B.indicator (fun z ↦ ‖z‖ ^ (-s))
  let φ : ℝ → ℝ := (Icc (-r) r).indicator (fun y ↦ |y| ^ (-s))
  have hB_meas : MeasurableSet B := measurableSet_norm_le_unitAddCircle r
  have hφ_int : Integrable φ volume := (integrable_indicator_iff measurableSet_Icc).mpr
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith) (by simp)).mp (hr0.trans h0r))
  have hcoe_eq : ∀ y ∈ Icc (-1 / 2 : ℝ) (1 / 2), g (y : UnitAddCircle) = φ y := fun y hy ↦ by
    have hnorm : ‖(y : UnitAddCircle)‖ = |y| :=
      (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr
        (by rw [abs_one, abs_le]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    have hmem : (y : UnitAddCircle) ∈ B ↔ y ∈ Icc (-r) r := by simp [B, hnorm, abs_le]
    by_cases hyr : y ∈ Icc (-r) r
    · simp only [g, φ, indicator_of_mem (hmem.mpr hyr), indicator_of_mem hyr, hnorm]
    · simp only [g, φ, indicator_of_notMem (mt hmem.mp hyr), indicator_of_notMem hyr]
  have hend : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  have hg_int : Integrable g volume := by
    refine ⟨((continuous_norm.measurable.pow_const (-s)).indicator hB_meas).aestronglyMeasurable,
      ?_⟩
    rw [hasFiniteIntegral_def, ← UnitAddCircle.lintegral_preimage (-1 / 2) (fun z ↦ ‖g z‖ₑ), hend]
    exact (hφ_int.integrableOn.congr_fun (fun y hy ↦ (hcoe_eq y (Ioc_subset_Icc_self hy)).symm)
      measurableSet_Ioc).hasFiniteIntegral
  refine ⟨(integrable_indicator_iff hB_meas).mp hg_int, ?_⟩
  rw [← integral_indicator hB_meas, ← UnitAddCircle.intervalIntegral_preimage (-1 / 2) g, hend,
    intervalIntegral.integral_of_le (by norm_num),
    setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ hcoe_eq y (Ioc_subset_Icc_self hy),
    ← integral_Icc_eq_integral_Ioc, setIntegral_indicator measurableSet_Icc,
    inter_eq_self_of_subset_right (Icc_subset_Icc (by linarith) (by linarith)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), hrr_val]

/-- Any kernel `ψ : UnitAddCircle → ℝ` minorized near `0` by `c * ‖z‖ ^ (-s)` (`c, s, r₀ > 0`)
fails to lie in `L^∞(UnitAddCircle)`. -/
theorem not_memLp_top_of_norm_rpow_neg_le_unitAddCircle {ψ : UnitAddCircle → ℝ} {c s r₀ : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hr₀ : 0 < r₀)
    (hle : ∀ z : UnitAddCircle, z ≠ 0 → ‖z‖ ≤ r₀ → c * ‖z‖ ^ (-s) ≤ ψ z) :
    ¬ MemLp ψ ∞ (volume : Measure UnitAddCircle) := by
  intro hmem
  let r₁ : ℝ := min r₀ (1 / 4)
  have hr₁_pos : 0 < r₁ := lt_min hr₀ (by norm_num)
  let k : ℝ := max (lpNorm ψ ∞ (volume : Measure UnitAddCircle)) (c * r₁ ^ (-s)) + 1
  have hk_gt_lp : lpNorm ψ ∞ (volume : Measure UnitAddCircle) < k :=
    (le_max_left _ _).trans_lt (lt_add_one _)
  have hk_gt_cr : c * r₁ ^ (-s) < k := (le_max_right _ _).trans_lt (lt_add_one _)
  have hk_div_pos : 0 < k / c :=
    div_pos ((mul_pos hc (Real.rpow_pos_of_pos hr₁_pos _)).trans hk_gt_cr) hc
  let r : ℝ := (k / c) ^ (-1 / s)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hk_div_pos _
  have hr_lt_r₁ : r < r₁ := by
    have hr₁_eq : (r₁ ^ (-s)) ^ (-1 / s) = r₁ := by
      rw [← Real.rpow_mul hr₁_pos.le, show (-s) * (-1 / s) = 1 by field_simp [hs.ne'],
        Real.rpow_one]
    exact hr₁_eq ▸ Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hr₁_pos _)
      ((lt_div_iff₀' hc).mpr hk_gt_cr) (div_neg_of_neg_of_pos (by norm_num) hs)
  have hcr_eq : c * r ^ (-s) = k := by
    dsimp only [r]
    rw [← Real.rpow_mul hk_div_pos.le, show (-1 / s) * (-s) = 1 by field_simp [hs.ne'],
      Real.rpow_one, mul_div_cancel₀ _ hc.ne']
  let S : Set UnitAddCircle := Metric.closedBall (0 : UnitAddCircle) r \ {(0 : UnitAddCircle)}
  have hS_sub : S ⊆ MeasureTheory.superlevelSet ψ k := fun z ⟨hz_ball, hz_ne⟩ ↦ by
    rw [mem_singleton_iff] at hz_ne; rw [Metric.mem_closedBall, dist_zero_right] at hz_ball
    rw [MeasureTheory.mem_superlevelSet_iff, ← hcr_eq]
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz_ne) hz_ball (neg_nonpos.mpr hs.le))
      hc.le).trans (hle z hz_ne (hz_ball.trans (hr_lt_r₁.le.trans (min_le_left _ _))))
  have hnull := MeasureTheory.measure_superlevelSet_eq_zero_of_gt_lpNorm_top hmem hk_gt_lp
  have hS_null : (volume : Measure UnitAddCircle) S = 0 := measure_mono_null hS_sub hnull
  have hr_le_quarter : r ≤ 1 / 4 := hr_lt_r₁.le.trans (min_le_right _ _)
  have hS_vol : (volume : Measure UnitAddCircle) S = ENNReal.ofReal (2 * r) := by
    dsimp only [S]
    rw [measure_sdiff_null measure_singleton_zero_unitAddCircle,
      AddCircle.volume_closedBall (1 : ℝ) r, min_eq_right (by linarith)]
  rw [hS_vol, ENNReal.ofReal_eq_zero] at hS_null; linarith

end UnitAddCircleBalls

/-! ### Part 4. Plateau-kernel counterexample and sharp `superlevelThreshold` domain -/

section PlateauCounterexample

/-- Weakly singular kernel on `UnitAddCircle` combining a `‖z‖ ^ (-1/2)` cusp on `{0 < ‖z‖ ≤ 1/16}`
with a constant plateau of height `4` on `{‖z‖ > 1/16}`. -/
noncomputable def plateauSingularKernel (z : UnitAddCircle) : ℝ :=
  if z = 0 then 0 else if ‖z‖ ≤ 1 / 16 then ‖z‖ ^ (-1 / 2 : ℝ) else 4

theorem plateauSingularKernel_def : plateauSingularKernel =
    fun z : UnitAddCircle ↦
      if z = 0 then 0 else if ‖z‖ ≤ 1 / 16 then ‖z‖ ^ (-1 / 2 : ℝ) else 4 := by rfl

@[simp, grind =]
theorem plateauSingularKernel_apply (z : UnitAddCircle) :
    plateauSingularKernel z =
      if z = 0 then 0 else if ‖z‖ ≤ 1 / 16 then ‖z‖ ^ (-1 / 2 : ℝ) else 4 := by rfl

/-- Pointwise nonnegativity of `plateauSingularKernel` on `UnitAddCircle`. -/
theorem plateauSingularKernel_nonneg (z : UnitAddCircle) : 0 ≤ plateauSingularKernel z := by
  rw [plateauSingularKernel_apply]; split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg (norm_nonneg z) _
  · norm_num

private lemma setIntegral_norm_inv_sqrt_unitAddCircle {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1 / 2) :
    IntegrableOn (fun z : UnitAddCircle ↦ ‖z‖ ^ (-1 / 2 : ℝ)) {z | ‖z‖ ≤ r} volume ∧
      (∫ z in {z : UnitAddCircle | ‖z‖ ≤ r}, ‖z‖ ^ (-1 / 2 : ℝ)) = 4 * r ^ (1 / 2 : ℝ) := by
  obtain ⟨hint, hval⟩ :=
    setIntegral_norm_rpow_neg_unitAddCircle (s := 1 / 2) (r := r) (by norm_num) hr₀ hr₁
  simp only [show -(1 / 2 : ℝ) = -1 / 2 by ring, show 1 - (1 / 2 : ℝ) = 1 / 2 by ring] at hint hval
  exact ⟨hint, hval.trans (by ring)⟩

private lemma one_div_sq_rpow_neg_half {k : ℝ} (hk : 0 < k) :
    (1 / k ^ 2 : ℝ) ^ (-1 / 2 : ℝ) = k := by
  rw [show (1 / k ^ 2 : ℝ) = (k⁻¹) ^ (2 : ℝ) by rw [Real.rpow_two, inv_pow, one_div],
    ← Real.rpow_mul (inv_nonneg.mpr hk.le), show (2 : ℝ) * (-1 / 2) = -1 by ring,
    Real.rpow_neg_one, inv_inv]

private lemma plateauSingularKernel_ae_eq :
    plateauSingularKernel =ᵐ[volume] fun z : UnitAddCircle ↦
      (4 : ℝ) + ({w : UnitAddCircle | ‖w‖ ≤ 1 / 16}).indicator
        (fun w ↦ ‖w‖ ^ (-1 / 2 : ℝ) - 4) z := by
  filter_upwards [ae_ne_zero_unitAddCircle] with z hz
  simp only [plateauSingularKernel_apply, hz, ↓reduceIte]
  by_cases h16 : ‖z‖ ≤ 1 / 16
  · have hmem : z ∈ {w : UnitAddCircle | ‖w‖ ≤ 1 / 16} := h16
    simp only [h16, ↓reduceIte, indicator_of_mem hmem]; ring
  · have hnot : z ∉ {w : UnitAddCircle | ‖w‖ ≤ 1 / 16} := h16
    simp only [h16, ↓reduceIte, indicator_of_notMem hnot, add_zero]

/-- Integrability of `plateauSingularKernel` on `UnitAddCircle`. -/
theorem integrable_plateauSingularKernel :
    Integrable plateauSingularKernel (volume : Measure UnitAddCircle) := by
  have hB_meas := measurableSet_norm_le_unitAddCircle (1 / 16)
  obtain ⟨h_cusp, _⟩ :=
    setIntegral_norm_inv_sqrt_unitAddCircle (r := 1 / 16) (by norm_num) (by norm_num)
  exact ((integrable_const (4 : ℝ)).add
    ((integrable_indicator_iff hB_meas).mpr (h_cusp.sub (integrableOn_const)))).congr
      plateauSingularKernel_ae_eq.symm

/-- Exact Haar total mass `(∫ z : UnitAddCircle, plateauSingularKernel z) = 9 / 2`. -/
theorem integral_plateauSingularKernel :
    (∫ z : UnitAddCircle, plateauSingularKernel z) = 9 / 2 := by
  let B : Set UnitAddCircle := {w : UnitAddCircle | ‖w‖ ≤ 1 / 16}
  have hB_meas : MeasurableSet B := measurableSet_norm_le_unitAddCircle (1 / 16)
  obtain ⟨h_cusp_int, h_cusp_val⟩ :=
    setIntegral_norm_inv_sqrt_unitAddCircle (r := 1 / 16) (by norm_num) (by norm_num)
  have h_sqrt : (1 / 16 : ℝ) ^ (1 / 2 : ℝ) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4), show (2 : ℝ) * (1 / 2) = 1 by ring,
      Real.rpow_one]
  have hB_real : (volume : Measure UnitAddCircle).real B = 1 / 8 := by
    dsimp only [B]
    rw [Measure.real, norm_le_eq_closedBall_unitAddCircle, AddCircle.volume_closedBall (1 : ℝ),
      min_eq_right (by norm_num), ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have h_univ : (volume : Measure UnitAddCircle).real univ = 1 := by
    simp [Measure.real]
  rw [integral_congr_ae plateauSingularKernel_ae_eq]
  change (∫ z : UnitAddCircle,
    ((4 : ℝ) + B.indicator (fun w : UnitAddCircle ↦ ‖w‖ ^ (-1 / 2 : ℝ) - 4) z)) = 9 / 2
  have hsub_int : (∫ z in B, (‖z‖ ^ (-1 / 2 : ℝ) - 4)) =
      (∫ z in B, ‖z‖ ^ (-1 / 2 : ℝ)) - ∫ _ in B, (4 : ℝ) :=
    integral_sub h_cusp_int integrableOn_const
  have hind_int : Integrable (B.indicator fun w : UnitAddCircle ↦ ‖w‖ ^ (-1 / 2 : ℝ) - 4) volume :=
    (integrable_indicator_iff hB_meas).mpr (h_cusp_int.sub integrableOn_const)
  rw [integral_add (integrable_const (4 : ℝ)) hind_int,
    integral_const, smul_eq_mul, h_univ, integral_indicator hB_meas, hsub_int,
    setIntegral_const, smul_eq_mul, hB_real]
  change 1 * 4 + ((∫ z in {z : UnitAddCircle | ‖z‖ ≤ 1 / 16}, ‖z‖ ^ (-1 / 2 : ℝ)) - 1 / 8 * 4) =
    9 / 2
  rw [h_cusp_val, h_sqrt]; norm_num

/-- `L¹` norm of `plateauSingularKernel` on `UnitAddCircle` equals `9 / 2`. -/
theorem lpNorm_one_plateauSingularKernel :
    lpNorm plateauSingularKernel 1 (volume : Measure UnitAddCircle) = 9 / 2 := by
  rw [MeasureTheory.lpNorm_one_eq_integral_of_ae_nonneg integrable_plateauSingularKernel
    (Filter.Eventually.of_forall plateauSingularKernel_nonneg), integral_plateauSingularKernel]

/-- `plateauSingularKernel` does not belong to `L^∞(UnitAddCircle)`. -/
theorem not_memLp_top_plateauSingularKernel :
    ¬ MemLp plateauSingularKernel ∞ (volume : Measure UnitAddCircle) :=
  not_memLp_top_of_norm_rpow_neg_le_unitAddCircle (c := 1) (s := 1 / 2) (r₀ := 1 / 16)
    zero_lt_one (by norm_num) (by norm_num) fun z hz h16 ↦ by
      simp only [plateauSingularKernel_apply, hz, ↓reduceIte, h16, one_mul,
        show -(1 / 2 : ℝ) = -1 / 2 by ring, le_refl]

/-- Superlevel tail integral of `plateauSingularKernel`: `9 / 2` for `k ≤ 4` and `4 / k` for
`4 < k`. -/
theorem setIntegral_superlevelSet_plateauSingularKernel (k : ℝ) :
    (k ≤ 4 →
      (∫ z in MeasureTheory.superlevelSet plateauSingularKernel k, plateauSingularKernel z) =
        9 / 2) ∧
    (4 < k →
      (∫ z in MeasureTheory.superlevelSet plateauSingularKernel k, plateauSingularKernel z) =
        4 / k) := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · have hae_univ : MeasureTheory.superlevelSet plateauSingularKernel k =ᵐ[volume]
        (univ : Set UnitAddCircle) := by
      rw [ae_eq_univ]; filter_upwards [ae_ne_zero_unitAddCircle] with z hz
      rw [MeasureTheory.mem_superlevelSet_iff]
      simp only [plateauSingularKernel_apply, hz, ↓reduceIte]
      split_ifs with h16
      · have h4 : (1 / 16 : ℝ) ^ (-1 / 2 : ℝ) = 4 := by
          rw [show (1 / 16 : ℝ) = 1 / 4 ^ 2 by norm_num]
          exact one_div_sq_rpow_neg_half (by norm_num)
        exact hk.trans (h4 ▸ Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz) h16 (by norm_num))
      · exact hk
    rw [setIntegral_congr_set hae_univ, setIntegral_univ, integral_plateauSingularKernel]
  · have hk_pos : 0 < k := by linarith
    let r : ℝ := 1 / k ^ 2
    have hr_pos : 0 < r := div_pos one_pos (sq_pos_of_pos hk_pos)
    have hr_lt_16 : r < 1 / 16 := one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)
    have hr_neg : r ^ (-1 / 2 : ℝ) = k := one_div_sq_rpow_neg_half hk_pos
    have hr_pos_pow : r ^ (1 / 2 : ℝ) = 1 / k := by
      rw [show r = (1 / k) ^ (2 : ℝ) by dsimp only [r]; rw [Real.rpow_two]; ring,
        ← Real.rpow_mul (div_nonneg zero_le_one hk_pos.le), show (2 : ℝ) * (1 / 2) = 1 by ring,
        Real.rpow_one]
    let B : Set UnitAddCircle := {z : UnitAddCircle | ‖z‖ ≤ r}
    obtain ⟨_, hB_val⟩ :=
      setIntegral_norm_inv_sqrt_unitAddCircle hr_pos.le (hr_lt_16.le.trans (by norm_num))
    have hae_set : MeasureTheory.superlevelSet plateauSingularKernel k =ᵐ[volume] B := by
      filter_upwards [ae_ne_zero_unitAddCircle] with z hz
      refine ⟨fun hmem ↦ ?_, fun hzB ↦ ?_⟩
      · rw [MeasureTheory.mem_superlevelSet_iff] at hmem
        simp only [plateauSingularKernel_apply, hz, ↓reduceIte] at hmem
        split_ifs at hmem with h16
        · by_contra hnot
          exact not_lt_of_ge hmem
            (hr_neg ▸ Real.rpow_lt_rpow_of_neg hr_pos (not_le.mp hnot) (by norm_num))
        · linarith
      · rw [MeasureTheory.mem_superlevelSet_iff]
        have hz16 : ‖z‖ ≤ 1 / 16 := hzB.trans hr_lt_16.le
        simp only [plateauSingularKernel_apply, hz, ↓reduceIte, hz16]
        rw [← hr_neg]
        exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz) hzB (by norm_num)
    rw [setIntegral_congr_set hae_set, setIntegral_congr_ae (measurableSet_norm_le_unitAddCircle r)
      (g := fun z : UnitAddCircle ↦ ‖z‖ ^ (-1 / 2 : ℝ))
      (by filter_upwards [ae_ne_zero_unitAddCircle] with z hz hzB
          have hz16 : ‖z‖ ≤ 1 / 16 := hzB.trans hr_lt_16.le
          simp only [plateauSingularKernel_apply, hz, ↓reduceIte, hz16])]
    change (∫ z in {z : UnitAddCircle | ‖z‖ ≤ r}, ‖z‖ ^ (-1 / 2 : ℝ)) = 4 / k
    rw [hB_val, hr_pos_pow]; ring

/-- No cut height `k : ℝ` achieves superlevel integral equality with `C₀ = 2` for
`plateauSingularKernel`. -/
theorem admissibleEqSet_plateauSingularKernel_two_empty :
    {k : ℝ |
      (∫ z in MeasureTheory.superlevelSet plateauSingularKernel k, plateauSingularKernel z) = 2} =
      ∅ := by
  ext k; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rcases le_or_gt k 4 with hk | hk
  · rw [(setIntegral_superlevelSet_plateauSingularKernel k).1 hk]; norm_num
  · rw [(setIntegral_superlevelSet_plateauSingularKernel k).2 hk]
    linarith [(div_lt_one (by linarith : (0 : ℝ) < k)).mpr hk]

/-- Admissible cut-height set `(4, +∞)`, threshold `superlevelThreshold = 4`, negativity of `g` on
`(0, 4]`, and strict positivity of `g` on `(4, +∞)` for `plateauSingularKernel` at `C₀ = 2`. -/
theorem superlevelThreshold_plateauSingularKernel_two :
    {k : ℝ | 0 ≤ k ∧
      (∫ z in MeasureTheory.superlevelSet plateauSingularKernel k, plateauSingularKernel z) < 2} =
        Ioi 4 ∧
      MeasureTheory.superlevelThreshold (volume : Measure UnitAddCircle)
        plateauSingularKernel 2 = 4 ∧
      (∀ k ∈ Ioc (0 : ℝ) 4,
        densityBoundQuotient (volume : Measure UnitAddCircle) plateauSingularKernel 1 2 k < 0) ∧
      (∀ k ∈ Ioi (4 : ℝ),
        0 < densityBoundQuotient (volume : Measure UnitAddCircle) plateauSingularKernel 1 2 k) := by
  have hadm_eq : {k : ℝ | 0 ≤ k ∧
      (∫ z in MeasureTheory.superlevelSet plateauSingularKernel k, plateauSingularKernel z) < 2} =
      Ioi 4 := by
    ext k; simp only [Set.mem_ofPred_eq, mem_Ioi]
    rcases le_or_gt k 4 with hk | hk
    · rw [(setIntegral_superlevelSet_plateauSingularKernel k).1 hk]
      exact ⟨fun ⟨_, hlt⟩ ↦ by norm_num at hlt, fun hgt ↦ absurd hgt (not_lt_of_ge hk)⟩
    · rw [(setIntegral_superlevelSet_plateauSingularKernel k).2 hk]
      have hlt2 : 4 / k < 2 := by linarith [(div_lt_one (by linarith : (0 : ℝ) < k)).mpr hk]
      exact ⟨fun _ ↦ hk, fun _ ↦ ⟨by linarith, hlt2⟩⟩
  refine ⟨hadm_eq, by rw [MeasureTheory.superlevelThreshold_def, hadm_eq, csInf_Ioi],
    fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [densityBoundQuotient_apply, (setIntegral_superlevelSet_plateauSingularKernel k).1 hk.2]
    have hk_pos : 0 < k := hk.1
    linarith [show 1 * k / (2 - (9 / 2 : ℝ)) = -2 / 5 * k by ring]
  · have hk_gt : 4 < k := hk
    exact densityBoundQuotient_pos zero_lt_one (by linarith)
      ((Set.ext_iff.mp hadm_eq k).mpr hk).2

/-- Smooth strictly positive `1`-periodic initial density `1 + (1 / 2) * cos (2 * π * x)`. -/
noncomputable def plateauCounterexampleDensity (x : ℝ) : ℝ :=
  1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x)

theorem plateauCounterexampleDensity_def :
    plateauCounterexampleDensity =
      fun x : ℝ ↦ 1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x) := by rfl

@[simp, grind =]
theorem plateauCounterexampleDensity_apply (x : ℝ) :
    plateauCounterexampleDensity x = 1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x) := by rfl

/-- Smooth `1`-periodic initial velocity `u₀` realizing `C₀ = 2` against `plateauSingularKernel`. -/
noncomputable def plateauCounterexampleVelocity (x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..x, ((9 / 2 : ℝ) - (3 / 2 : ℝ) * Real.cos (2 * Real.pi * y) -
    torusConv plateauSingularKernel plateauCounterexampleDensity y)

theorem plateauCounterexampleVelocity_def :
    plateauCounterexampleVelocity = fun x : ℝ ↦ ∫ y in (0 : ℝ)..x,
      ((9 / 2 : ℝ) - (3 / 2 : ℝ) * Real.cos (2 * Real.pi * y) -
        torusConv plateauSingularKernel plateauCounterexampleDensity y) := by rfl

@[simp, grind =]
theorem plateauCounterexampleVelocity_apply (x : ℝ) :
    plateauCounterexampleVelocity x = ∫ y in (0 : ℝ)..x,
      ((9 / 2 : ℝ) - (3 / 2 : ℝ) * Real.cos (2 * Real.pi * y) -
        torusConv plateauSingularKernel plateauCounterexampleDensity y) := by rfl

/-- `C^∞` smoothness of `plateauCounterexampleDensity` on `ℝ`. -/
theorem contDiff_plateauCounterexampleDensity : ContDiff ℝ ∞ plateauCounterexampleDensity := by
  rw [plateauCounterexampleDensity_def]; fun_prop

/-- `1`-periodicity of `plateauCounterexampleDensity`. -/
theorem periodic_plateauCounterexampleDensity : Periodic plateauCounterexampleDensity 1 := by
  intro x; simp only [plateauCounterexampleDensity_apply]
  rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]

/-- Uniform strict positivity `1 / 2 ≤ plateauCounterexampleDensity x` for all `x : ℝ`. -/
theorem half_le_plateauCounterexampleDensity (x : ℝ) :
    1 / 2 ≤ plateauCounterexampleDensity x := by
  rw [plateauCounterexampleDensity_apply]; linarith [Real.neg_one_le_cos (2 * Real.pi * x)]

private lemma integral_cos_two_pi_period :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), Real.cos (2 * Real.pi * x)) = 0 := by
  have hcos_int : IntervalIntegrable (fun x : ℝ ↦ Real.cos (2 * Real.pi * x))
      volume (-1 / 2) (1 / 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hderiv : ∀ x ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun y : ℝ ↦ Real.sin (2 * Real.pi * y) / (2 * Real.pi))
        (Real.cos (2 * Real.pi * x)) x := fun x _ ↦ by
    simpa [mul_div_cancel_right₀ _ Real.two_pi_pos.ne'] using
      ((hasDerivAt_id x).const_mul (2 * Real.pi)).sin.div_const (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcos_int,
    show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
    show 2 * Real.pi * (-1 / 2 : ℝ) = -Real.pi by ring, Real.sin_pi, Real.sin_neg, Real.sin_pi]
  ring

/-- Unit total mass `(∫ x in (-1/2)..(1/2), plateauCounterexampleDensity x) = 1`. -/
theorem integral_plateauCounterexampleDensity :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2 : ℝ), plateauCounterexampleDensity x) = 1 := by
  have hcos_int : IntervalIntegrable (fun x : ℝ ↦ Real.cos (2 * Real.pi * x))
      volume (-1 / 2) (1 / 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [plateauCounterexampleDensity_def,
    intervalIntegral.integral_add intervalIntegrable_const (hcos_int.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_cos_two_pi_period, smul_eq_mul]; norm_num

/-- Smoothness, `1`-periodicity, uniform flux subcriticality `3 ≤ G₀`, and exact ratio
`initialRatioInf G₀ ρ₀ = 2` for `(plateauCounterexampleDensity, plateauCounterexampleVelocity)`. -/
theorem initialRatioInf_plateauCounterexample :
    ContDiff ℝ ∞ plateauCounterexampleVelocity ∧
      Periodic plateauCounterexampleVelocity 1 ∧
      (∀ x : ℝ, 3 ≤ torusEffectiveFlux plateauSingularKernel plateauCounterexampleDensity
        plateauCounterexampleVelocity x) ∧
      initialRatioInf
        (torusEffectiveFlux plateauSingularKernel plateauCounterexampleDensity
          plateauCounterexampleVelocity)
        plateauCounterexampleDensity = 2 := by
  let h : ℝ → ℝ := fun y ↦ (9 / 2 : ℝ) - (3 / 2 : ℝ) * Real.cos (2 * Real.pi * y) -
    torusConv plateauSingularKernel plateauCounterexampleDensity y
  have hh_smooth : ContDiff ℝ ∞ h := by
    have htrig :
        ContDiff ℝ ∞ (fun y : ℝ ↦ (9 / 2 : ℝ) - (3 / 2 : ℝ) * Real.cos (2 * Real.pi * y)) := by
      fun_prop
    exact htrig.sub (contDiff_torusConv integrable_plateauSingularKernel
      contDiff_plateauCounterexampleDensity periodic_plateauCounterexampleDensity)
  have hh_cont : Continuous h := hh_smooth.continuous
  have hderiv : ∀ x : ℝ, HasDerivAt plateauCounterexampleVelocity (h x) x := fun x ↦ by
    rw [plateauCounterexampleVelocity_def]
    exact intervalIntegral.integral_hasDerivAt_right (hh_cont.intervalIntegrable 0 x)
      hh_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hh_cont.continuousAt
  have hdiff : Differentiable ℝ plateauCounterexampleVelocity :=
    fun x ↦ (hderiv x).differentiableAt
  have hu_smooth : ContDiff ℝ ∞ plateauCounterexampleVelocity := by
    have hderiv_eq : deriv plateauCounterexampleVelocity = h := funext fun x ↦ (hderiv x).deriv
    refine contDiff_infty.mpr fun n ↦ ?_
    cases n with
    | zero => exact contDiff_zero.mpr hdiff.continuous
    | succ m =>
      push_cast; rw [contDiff_succ_iff_deriv]
      exact ⟨hdiff, by simp, hderiv_eq ▸ hh_smooth.of_le (by simp)⟩
  have hh_per : Periodic h 1 := fun y ↦ by
    dsimp only [h]
    rw [show 2 * Real.pi * (y + 1) = 2 * Real.pi * y + 2 * Real.pi by ring, Real.cos_add_two_pi,
      periodic_torusConv plateauSingularKernel periodic_plateauCounterexampleDensity y]
  have hcos_int : IntervalIntegrable (fun x : ℝ ↦ Real.cos (2 * Real.pi * x))
      volume (-1 / 2) (1 / 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hconv_int := (continuous_torusConv integrable_plateauSingularKernel
    contDiff_plateauCounterexampleDensity.continuous
    periodic_plateauCounterexampleDensity).intervalIntegrable (μ := volume) (-1 / 2) (1 / 2)
  have havg_zero : (∫ y in (-1 / 2 : ℝ)..(1 / 2 : ℝ), h y) = 0 := by
    dsimp only [h]
    rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub (hcos_int.const_mul _))
        hconv_int,
      intervalIntegral.integral_sub intervalIntegrable_const (hcos_int.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_cos_two_pi_period, smul_eq_mul,
      integral_torusConv integrable_plateauSingularKernel
        contDiff_plateauCounterexampleDensity.continuous periodic_plateauCounterexampleDensity,
      integral_plateauSingularKernel, integral_plateauCounterexampleDensity]; norm_num
  have hu_per : Periodic plateauCounterexampleVelocity 1 := fun x ↦ by
    change (∫ y in (0 : ℝ)..(x + 1), h y) = ∫ y in (0 : ℝ)..x, h y
    rw [← intervalIntegral.integral_add_adjacent_intervals (hh_cont.intervalIntegrable 0 x)
      (hh_cont.intervalIntegrable x (x + 1))]
    have hshift := hh_per.intervalIntegral_add_eq x (-1 / 2)
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, havg_zero] at hshift; rw [hshift, add_zero]
  let G₀ := torusEffectiveFlux plateauSingularKernel plateauCounterexampleDensity
    plateauCounterexampleVelocity
  have hG_val : ∀ x : ℝ, G₀ x = (9 / 2 : ℝ) - (3 / 2 : ℝ) * Real.cos (2 * Real.pi * x) := fun x ↦ by
    dsimp only [G₀]; rw [torusEffectiveFlux_apply, (hderiv x).deriv]; dsimp only [h]; ring
  have hG_ge : ∀ x : ℝ, 3 ≤ G₀ x := fun x ↦ by
    rw [hG_val x]; linarith [Real.cos_le_one (2 * Real.pi * x)]
  have hρ0_pos : 0 < plateauCounterexampleDensity 0 := by
    linarith [half_le_plateauCounterexampleDensity 0]
  refine ⟨hu_smooth, hu_per, hG_ge, le_antisymm ?_ ?_⟩
  · refine (initialRatioInf_le_div hρ0_pos fun y _ ↦ by linarith [hG_ge y]).trans_eq ?_
    change G₀ 0 / plateauCounterexampleDensity 0 = 2
    rw [hG_val 0, plateauCounterexampleDensity_apply, mul_zero, Real.cos_zero]; norm_num
  · rw [initialRatioInf_def]
    refine le_csInf ⟨G₀ 0 / plateauCounterexampleDensity 0, ⟨0, hρ0_pos, rfl⟩⟩ ?_
    rintro _ ⟨x, hx_pos, rfl⟩
    change 2 ≤ G₀ x / plateauCounterexampleDensity x
    rw [le_div_iff₀ hx_pos, hG_val x, plateauCounterexampleDensity_apply]
    linarith [Real.cos_le_one (2 * Real.pi * x)]

end PlateauCounterexample

end Papers.arxiv_2110_10314
