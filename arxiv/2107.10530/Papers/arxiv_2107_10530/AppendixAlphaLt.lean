module

/-
Source paper attribution (adapted work):
Diego Berti, Andrea Corli, and Luisa Malaguti, "Diffusion-convection reaction equations with
sign-changing diffusivity and bistable reaction term", arXiv:2107.10530 (v1),
https://arxiv.org/abs/2107.10530. Copyright © 2021 Diego Berti, Andrea Corli, and Luisa
Malaguti. Adapted under Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; there is no
endorsement by the original authors.
-/

public import Papers.arxiv_2107_10530.AppendixSlopes

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Profile Regularity at `α` When `α < γ` and Characteristic-Root Erratum

Formalizes the characteristic-root formula erratum (`L1885`) and the repaired classification of
one-sided profile slopes at `α` when `α < γ` (Proposition A.1 `(c)`, ``,
`L1930–1949`) in Diego Berti, Andrea Corli, and Luisa Malaguti, *Diffusion-convection reaction
equations with sign-changing diffusivity and bistable reaction term* (`arXiv:2107.10530v1`),
verified under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2107_10530`)

* **Characteristic root erratum (`L1885`)**: `printedCharRootAlphaPlus`,
  `printedCharRootAlpha_erratum`.
* **Proposition A.1 `(c)` (`α < γ`, `L1930–1949`)**: `wavefront_right_slope_alpha_lt`,
  `wavefront_left_slope_alpha_lt`, `prop_reg_alpha_lt`.

## Formalization Notes

See `Papers/arxiv_2107_10530/Appendix.lean` for explicit counterexamples refuting the printed
orientation swap and the omitted `z(γ) = β₁(c)` branch, and `README.md#formalization-notes`
for full documentation.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2107_10530

/-! ### 1. Characteristic Root Formula Erratum (`L1885`) -/

section PrintedRootErratum

/-- Literal transcription of the `+` branch in `L1885`:
`((h(α) + c) - √((h(α) - c)^2 - 4 D'(α) g(α))) / 2`. -/
def printedCharRootAlphaPlus (f D g : ℝ → ℝ) (α c : ℝ) : ℝ :=
  ((derivWithin f (Icc 0 1) α + c) -
    Real.sqrt ((derivWithin f (Icc 0 1) α - c) ^ 2 - 4 * deriv D α * g α)) / 2

@[simp, grind =]
theorem printedCharRootAlphaPlus_apply (f D g : ℝ → ℝ) (α c : ℝ) :
    printedCharRootAlphaPlus f D g α c =
      ((derivWithin f (Icc 0 1) α + c) -
        Real.sqrt ((derivWithin f (Icc 0 1) α - c) ^ 2 - 4 * deriv D α * g α)) / 2 := by rfl

/-- Counterexample to the printed `L1885` formula: on a concrete polynomial system with
`α = 1/2`, `γ = 1/4`, and `c = -2`, `printedCharRootAlphaPlus` fails the characteristic equation
`s^2 - (h(α) - c) s + D'(α) g(α) = 0`, whereas `charRootAlphaPlus` and `charRootAlphaMinus` satisfy
it. -/
theorem printedCharRootAlpha_erratum :
    let f : ℝ → ℝ := fun _ ↦ 0
    let D : ℝ → ℝ := fun φ ↦ 1 / 2 - φ
    let g : ℝ → ℝ := fun φ ↦ φ * (1 - φ) * (φ - 1 / 4)
    let α : ℝ := 1 / 2
    let γ : ℝ := 1 / 4
    let c : ℝ := -2
    IsSignChangingBistableSystem f D g α γ ∧
      4 * deriv D α * g α ≤ (derivWithin f (Icc 0 1) α - c) ^ 2 ∧
      charRootAlphaPlus f D g α c ^ 2 -
        (derivWithin f (Icc 0 1) α - c) * charRootAlphaPlus f D g α c +
        deriv D α * g α = 0 ∧
      charRootAlphaMinus f D g α c ^ 2 -
        (derivWithin f (Icc 0 1) α - c) * charRootAlphaMinus f D g α c +
        deriv D α * g α = 0 ∧
      printedCharRootAlphaPlus f D g α c ^ 2 -
        (derivWithin f (Icc 0 1) α - c) * printedCharRootAlphaPlus f D g α c +
        deriv D α * g α ≠ 0 := by
  intro f D g α γ c
  have hs : IsSignChangingBistableSystem f D g α γ :=
    ⟨isConvectionFlux_iff.mpr ⟨contDiffOn_const, rfl⟩,
      isSignChangingDiffusivity_iff.mpr ⟨⟨by norm_num, by norm_num⟩,
        (contDiff_const.sub contDiff_id).contDiffOn,
        fun _ h ↦ by dsimp [D, α] at *; linarith [h.2],
        fun _ h ↦ by dsimp [D, α] at *; linarith [h.1]⟩,
      isBistableReaction_iff.mpr ⟨⟨by norm_num, by norm_num⟩,
        ((continuous_id.mul (continuous_const.sub continuous_id)).mul
          (continuous_id.sub continuous_const)).continuousOn,
        fun _ h ↦ mul_neg_of_pos_of_neg
          (mul_pos h.1 (by dsimp [γ] at h; linarith [h.2])) (by dsimp [γ] at h; linarith [h.2]),
        fun _ h ↦ mul_pos
          (mul_pos (by dsimp [γ] at h; linarith [h.1]) (by linarith [h.2]))
          (by dsimp [γ] at h; linarith [h.1]),
        by dsimp [g]; ring, by dsimp [g, γ]; ring, by dsimp [g]; ring⟩⟩
  have hdf : derivWithin f (Icc 0 1) α = 0 := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds (by norm_num : (0 : ℝ) < α)
      (by norm_num : α < 1))]; simp [f]
  have hdD : deriv D α = -1 :=
    (((hasDerivAt_const α (1 / 2 : ℝ)).sub (hasDerivAt_id α)).congr_deriv (by ring)).deriv
  have hgα : g α = 1 / 16 := by dsimp [g, α]; norm_num
  have hdisc : 4 * deriv D α * g α ≤ (derivWithin f (Icc 0 1) α - c) ^ 2 := by
    rw [hdf, hdD, hgα]; dsimp [c]; norm_num
  have hsum := charRootAlphaPlus_add_charRootAlphaMinus f D g α c
  have hprod := charRootAlphaPlus_mul_charRootAlphaMinus hdisc
  refine ⟨hs, hdisc, by nlinarith, by nlinarith, ?_⟩
  rw [printedCharRootAlphaPlus_apply, hdf, hdD, hgα]
  dsimp [c]
  intro heq
  have hrad_pos : 0 < Real.sqrt (17 / 4 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt (17 / 4 : ℝ) ^ 2 = 17 / 4 := Real.sq_sqrt (by norm_num)
  have hlin : Real.sqrt (17 / 4 : ℝ) = -2 := by nlinarith
  linarith

end PrintedRootErratum

/-! ### 2. Asymptotics and Proposition A.1 `(c)` (``, `α < γ`) -/

section CaseAlphaLtGamma

private lemma four_mul_lt_sq_of_shootingThreshold_lt {q h : ℝ → ℝ} {σ₁ σ₂ a c : ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hq : ContinuousOn q (Icc σ₁ σ₂))
    (hq_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < q φ) (hq0 : q σ₁ = 0)
    (hq_deriv : HasDerivWithinAt q a (Ici σ₁) σ₁)
    (hc : ODE.shootingThreshold q h σ₁ σ₂ < (c : EReal)) :
    4 * a < (c - h σ₁) ^ 2 := by
  have ha_nn : 0 ≤ a := by
    have hlim : Tendsto (fun φ ↦ q φ / (φ - σ₁)) (𝓝[>] σ₁) (𝓝 a) := by
      refine ((hasDerivWithinAt_iff_tendsto_slope.mp hq_deriv).mono_left
        (nhdsWithin_mono _ fun _ h ↦ ⟨(mem_Ioi.mp h).le, (mem_Ioi.mp h).ne'⟩)).congr' ?_
      exact eventually_mem_nhdsWithin.mono fun _ _ ↦ by simp [slope_def_field, hq0]
    exact ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT hσ) fun φ hφ ↦
      (div_pos (hq_pos φ hφ) (sub_pos.mpr hφ.1)).le)
  have hlt := EReal.coe_lt_coe_iff.mp
    ((ODE.hasDerivWithinAt_lower_bound_le_shootingThreshold hσ hh hq hq_pos hq0
      hq_deriv).trans_lt hc)
  have hsq : (2 * Real.sqrt a) ^ 2 < (c - h σ₁) ^ 2 := by nlinarith [Real.sqrt_nonneg a]
  rwa [mul_pow, Real.sq_sqrt ha_nn, show (2 : ℝ) ^ 2 * a = 4 * a by ring] at hsq

private lemma degen_sub_div_pos_of_lt {gα Δ L₁ : ℝ} (hg : gα < 0) (hΔ : 0 < Δ)
    (hL₁ : L₁ < gα / Δ) : 0 < Δ - gα / L₁ := by
  have hm₀_neg : gα / Δ < 0 := div_neg_of_neg_of_pos hg hΔ
  have h1 : (-gα) / (-L₁) < (-gα) / (-(gα / Δ)) :=
    div_lt_div_of_pos_left (neg_pos.mpr hg) (neg_pos.mpr hm₀_neg) (neg_lt_neg hL₁)
  have h2 : (-gα) / (-(gα / Δ)) = Δ := by rw [neg_div_neg_eq]; field_simp [hg.ne, hΔ.ne']
  rw [neg_div_neg_eq, h2] at h1; linarith

private lemma degen_sub_div_neg_of_gt {gα Δ L₂ : ℝ} (hg : gα < 0) (hΔ : 0 < Δ)
    (hL₂_gt : gα / Δ < L₂) (hL₂_neg : L₂ < 0) : Δ - gα / L₂ < 0 := by
  have h1 : (-gα) / (-(gα / Δ)) < (-gα) / (-L₂) :=
    div_lt_div_of_pos_left (neg_pos.mpr hg) (neg_pos.mpr hL₂_neg) (neg_lt_neg hL₂_gt)
  have h2 : (-gα) / (-(gα / Δ)) = Δ := by rw [neg_div_neg_eq]; field_simp [hg.ne, hΔ.ne']
  rw [h2, neg_div_neg_eq] at h1; linarith

private lemma degen_barrier_ball_exists {f D g : ℝ → ℝ} {α γ c L₂ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) (hd0 : deriv D α = 0)
    (hneg_α : (derivWithin f (Icc 0 1) α - c) - g α / L₂ < 0) :
    ∃ η > 0, ∃ δ > 0, ∀ ρ ∈ Metric.ball α δ,
      ((derivWithin f (Icc 0 1) ρ - c - g ρ / L₂ - L₂ * deriv D ρ < -η ∧
        derivWithin f (Icc 0 1) ρ - c - g ρ / L₂ < -η) ∧ g ρ < 0) := by
  let η := -((derivWithin f (Icc 0 1) α - c) - g α / L₂) / 2
  have hη : 0 < η := half_pos (neg_pos.mpr hneg_α)
  have hgα_neg : g α < 0 := hs.reaction.neg_left ⟨hs.diffusivity.alpha_pos, hαγ⟩
  have hm_nhds := Icc_mem_nhds hs.diffusivity.alpha_pos hs.diffusivity.alpha_lt_one
  have hh_at := hs.convection.continuousOn_derivWithin.continuousAt hm_nhds
  have hg_at := hs.reaction.continuousOn.continuousAt hm_nhds
  have hD'_at := continuousAt_deriv_D_alpha hs.diffusivity
  have hF_at : ContinuousAt (fun ρ ↦ (derivWithin f (Icc 0 1) ρ - c) - g ρ / L₂) α :=
    (hh_at.sub continuousAt_const).sub (hg_at.div_const L₂)
  have hG_at : ContinuousAt
      (fun ρ ↦ (derivWithin f (Icc 0 1) ρ - c) - g ρ / L₂ - L₂ * deriv D ρ) α :=
    hF_at.sub (continuousAt_const.mul hD'_at)
  have hG_α : (derivWithin f (Icc 0 1) α - c) - g α / L₂ - L₂ * deriv D α < -η := by
    rw [hd0, mul_zero, sub_zero]; dsimp [η]; linarith
  have hF_α : (derivWithin f (Icc 0 1) α - c) - g α / L₂ < -η := by dsimp [η]; linarith
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
    (((hG_at.eventually (Iio_mem_nhds hG_α)).and
      (hF_at.eventually (Iio_mem_nhds hF_α))).and (hg_at.eventually (Iio_mem_nhds hgα_neg)))
  exact ⟨η, hη, δ, hδ, fun ρ hρ ↦ hδ_sub hρ⟩

private lemma left_div_ge_of_gt {Dρ gρ zρ L : ℝ} (hD : 0 < Dρ) (hg : gρ < 0) (hz : zρ < 0)
    (hL : L < 0) (hu : 0 < zρ - L * Dρ) : gρ / L ≤ Dρ * gρ / zρ := by
  have h1 : Dρ * (-gρ) / (-(L * Dρ)) ≤ Dρ * (-gρ) / (-zρ) :=
    div_le_div_of_nonneg_left (mul_pos hD (neg_pos.mpr hg)).le (neg_pos.mpr hz) (by linarith)
  have h2 : Dρ * (-gρ) / (-(L * Dρ)) = gρ / L := by field_simp [hD.ne', hL.ne]
  have h3 : Dρ * (-gρ) / (-zρ) = Dρ * gρ / zρ := by rw [mul_neg, neg_div_neg_eq]
  linarith

private lemma mid_div_ge_of_gt {Dρ gρ zρ L : ℝ} (hD : Dρ < 0) (hg : gρ < 0) (hz : 0 < zρ)
    (hL : L < 0) (hv : 0 < L * Dρ - zρ) : gρ / L ≤ Dρ * gρ / zρ := by
  have h1 : (-Dρ) * (-gρ) / (L * Dρ) ≤ (-Dρ) * (-gρ) / zρ :=
    div_le_div_of_nonneg_left (mul_pos (neg_pos.mpr hD) (neg_pos.mpr hg)).le hz (by linarith)
  have h2 : (-Dρ) * (-gρ) / (L * Dρ) = gρ / L := by field_simp [hD.ne, hL.ne]
  have h3 : (-Dρ) * (-gρ) / zρ = Dρ * gρ / zρ := by ring
  linarith

private lemma degen_leftBranch_eventually_le {f D g z : ℝ → ℝ} {α γ c L₂ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) (hd0 : deriv D α = 0)
    (hz : LeftBranchSol f D g α c z) (hL₂_neg : L₂ < 0)
    (hneg_α : (derivWithin f (Icc 0 1) α - c) - g α / L₂ < 0) :
    ∀ᶠ ρ in 𝓝[<] α, z ρ / D ρ ≤ L₂ := by
  obtain ⟨η, hη, δ, hδ, hδ_sub⟩ := degen_barrier_ball_exists hs hαγ hd0 hneg_α
  let ρ₀ := max (α / 2) (α - δ / 2)
  have hρ₀_pos : 0 < ρ₀ := lt_of_lt_of_le (half_pos hs.diffusivity.alpha_pos) (le_max_left _ _)
  have hρ₀_lt : ρ₀ < α := max_lt (half_lt_self hs.diffusivity.alpha_pos) (by linarith)
  have hball : ∀ ρ ∈ Ioo ρ₀ α, ρ ∈ Metric.ball α δ := fun ρ hρ ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hρ.2)]
    linarith [hρ.1, le_max_right (α / 2) (α - δ / 2)]
  let u₂ : ℝ → ℝ := fun ρ ↦ z ρ - L₂ * D ρ
  have hu₂_cont : ContinuousOn u₂ (Icc ρ₀ α) :=
    (hz.1.mono (Icc_subset_Icc_left hρ₀_pos.le)).sub
      (continuousOn_const.mul (hs.diffusivity.continuousOn.mono
        (Icc_subset_Icc hρ₀_pos.le hs.diffusivity.alpha_lt_one.le)))
  by_cases hex : ∃ t₁ ∈ Ioo ρ₀ α, u₂ t₁ ≤ 0
  · obtain ⟨t₁, ht₁, hut₁⟩ := hex
    have hle := nonpos_on_Ioo_of_left_nonpos (hu₂_cont.mono (Icc_subset_Icc_left ht₁.1.le))
      hut₁ fun ρ hρ hupos ↦ by
        have hρ0 : ρ ∈ Ioo ρ₀ α := ⟨ht₁.1.trans hρ.1, hρ.2⟩
        have hρ0α : ρ ∈ Ioo (0 : ℝ) α := ⟨hρ₀_pos.trans hρ0.1, hρ0.2⟩
        have hd_u : HasDerivAt u₂
            (derivWithin f (Icc 0 1) ρ - c - D ρ * g ρ / z ρ - L₂ * deriv D ρ) ρ :=
          (hz.2.2.2.2 ρ hρ0α).sub ((hasDerivAt_D_on_Ioo hs.diffusivity
            ⟨hρ0α.1, hρ0α.2.trans hs.diffusivity.alpha_lt_one⟩).const_mul L₂)
        obtain ⟨⟨hG_ρ, _⟩, hg_ρ⟩ := hδ_sub _ (hball ρ hρ0)
        have hge := left_div_ge_of_gt (hs.diffusivity.pos_left hρ0α) hg_ρ (hz.2.1 ρ hρ0α)
          hL₂_neg hupos
        exact ⟨hd_u.differentiableAt, hd_u.deriv.symm ▸ by linarith⟩
    filter_upwards [Ioo_mem_nhdsLT ht₁.2] with ρ hρ
    have hD_pos := hs.diffusivity.pos_left ⟨hρ₀_pos.trans (ht₁.1.trans hρ.1), hρ.2⟩
    exact (div_le_iff₀ hD_pos).mpr (by dsimp [u₂] at hle; linarith [hle ρ hρ])
  · push Not at hex
    exfalso
    let ρ₁ := (ρ₀ + α) / 2
    have hρ₁ : ρ₁ ∈ Ioo ρ₀ α := ⟨by dsimp [ρ₁]; linarith, by dsimp [ρ₁]; linarith⟩
    obtain ⟨θ, hθ, hsl⟩ := exists_deriv_eq_slope z hρ₁.2
      (hz.1.mono (Icc_subset_Icc_left (hρ₀_pos.trans hρ₁.1).le)) fun ρ hρ ↦
        (hz.2.2.2.2 ρ ⟨hρ₀_pos.trans (hρ₁.1.trans hρ.1), hρ.2⟩).differentiableAt
          |>.differentiableWithinAt
    have hθ0 : θ ∈ Ioo ρ₀ α := ⟨hρ₁.1.trans hθ.1, hθ.2⟩
    rw [hz.2.2.2.1, zero_sub,
      (hz.2.2.2.2 θ ⟨hρ₀_pos.trans hθ0.1, hθ0.2⟩).deriv] at hsl
    obtain ⟨⟨_, hF_θ⟩, hg_θ⟩ := hδ_sub _ (hball θ hθ0)
    have hge := left_div_ge_of_gt (hs.diffusivity.pos_left ⟨hρ₀_pos.trans hθ0.1, hθ0.2⟩) hg_θ
      (hz.2.1 θ ⟨hρ₀_pos.trans hθ0.1, hθ0.2⟩) hL₂_neg (hex θ hθ0)
    have hpos_sl : 0 < -z ρ₁ / (α - ρ₁) :=
      div_pos (neg_pos.mpr (hz.2.1 ρ₁ ⟨hρ₀_pos.trans hρ₁.1, hρ₁.2⟩)) (sub_pos.mpr hρ₁.2)
    linarith

private lemma degen_midBranch_eventually_le {f D g z : ℝ → ℝ} {α γ c L₂ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) (hd0 : deriv D α = 0)
    (hz : IsProblem6LeftSol f D g α γ c z) (hL₂_neg : L₂ < 0)
    (hneg_α : (derivWithin f (Icc 0 1) α - c) - g α / L₂ < 0) :
    ∀ᶠ ρ in 𝓝[>] α, z ρ / D ρ ≤ L₂ := by
  rw [isProblem6LeftSol_iff] at hz
  obtain ⟨η, hη, δ, hδ, hδ_sub⟩ := degen_barrier_ball_exists hs hαγ hd0 hneg_α
  let ρ₁ := min ((α + γ) / 2) (α + δ / 2)
  have hρ₁_gt : α < ρ₁ := lt_min (by linarith) (by linarith)
  have hρ₁_lt : ρ₁ < γ := (min_le_left _ _).trans_lt (by linarith)
  have hball : ∀ ρ ∈ Ioc α ρ₁, ρ ∈ Metric.ball α δ := fun ρ hρ ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hρ.1)]
    linarith [hρ.2, min_le_right ((α + γ) / 2) (α + δ / 2)]
  let ρ_mid := (α + ρ₁) / 2
  have hmid_gt : α < ρ_mid := by dsimp [ρ_mid]; linarith
  have hmid_lt : ρ_mid < ρ₁ := by dsimp [ρ_mid]; linarith
  have hm_nhds := Icc_mem_nhds hs.diffusivity.alpha_pos hs.diffusivity.alpha_lt_one
  have hD_at : ContinuousAt (fun ρ ↦ L₂ * D ρ) α :=
    continuousAt_const.mul (hs.diffusivity.continuousOn.continuousAt hm_nhds)
  have hD_lim : L₂ * D α < η * (ρ₁ - ρ_mid) := by
    rw [hs.diffusivity.apply_alpha, mul_zero]; exact mul_pos hη (sub_pos.mpr hmid_lt)
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.mem_nhds_iff.mp (hD_at.eventually (Iio_mem_nhds hD_lim))
  let ρ₂ := min ρ_mid (α + δ₁ / 2)
  have hρ₂_gt : α < ρ₂ := lt_min hmid_gt (by linarith)
  let v₂ : ℝ → ℝ := fun ρ ↦ L₂ * D ρ - z ρ
  have hv₂_cont : ContinuousOn v₂ (Icc α ρ₁) :=
    (continuousOn_const.mul (hs.diffusivity.continuousOn.mono
      (Icc_subset_Icc hs.diffusivity.alpha_pos.le
        (hρ₁_lt.le.trans hs.reaction.gamma_lt_one.le)))).sub
      (hz.1.mono (Icc_subset_Icc_right hρ₁_lt.le))
  filter_upwards [Ioo_mem_nhdsGT hρ₂_gt] with ρ₀ hρ₀
  have hρ₀_le_mid : ρ₀ ≤ ρ_mid := hρ₀.2.le.trans (min_le_left _ _)
  have hρ₀_lt_1 : ρ₀ < ρ₁ := hρ₀_le_mid.trans_lt hmid_lt
  have hv₂_le0 : v₂ ρ₀ ≤ 0 := by
    by_contra hvpos; push Not at hvpos
    have hall_pos : ∀ t ∈ Icc ρ₀ ρ₁, 0 < v₂ t := by
      intro t ht; by_contra hle; push Not at hle
      let S := Icc ρ₀ ρ₁ ∩ v₂ ⁻¹' Iic 0
      have hS_closed : IsClosed S :=
        (hv₂_cont.mono (Icc_subset_Icc_left hρ₀.1.le)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic
      have hS_bdd : BddBelow S := ⟨ρ₀, fun _ hx ↦ hx.1.1⟩
      let tstar := sInf S
      have ht_mem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ht, hle⟩ hS_bdd
      have ht_gt : ρ₀ < tstar := lt_of_le_of_ne ht_mem.1.1 fun e ↦ hvpos.not_ge (e ▸ ht_mem.2)
      have hpos_before : ∀ s ∈ Ico ρ₀ tstar, 0 < v₂ s := fun s hsm ↦ by
        by_contra hnp; push Not at hnp
        exact hsm.2.not_ge (csInf_le hS_bdd ⟨⟨hsm.1, hsm.2.le.trans ht_mem.1.2⟩, hnp⟩)
      have : (𝓝[Ico ρ₀ tstar] tstar).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT ht_gt]; infer_instance
      have ht_eq0 : v₂ tstar = 0 := le_antisymm ht_mem.2
        (ge_of_tendsto ((hv₂_cont tstar ⟨hρ₀.1.le.trans ht_mem.1.1, ht_mem.1.2⟩).mono_left
          (nhdsWithin_mono tstar (s := Ico ρ₀ tstar) (fun _ hx ↦
            ⟨hρ₀.1.le.trans hx.1, hx.2.le.trans ht_mem.1.2⟩)))
          (eventually_mem_nhdsWithin.mono fun s hsm ↦ (hpos_before s hsm).le))
      have ht_oc : tstar ∈ Ioc α ρ₁ := ⟨hρ₀.1.trans ht_gt, ht_mem.1.2⟩
      have ht_γ : tstar ∈ Ioo α γ := ⟨ht_oc.1, ht_oc.2.trans_lt hρ₁_lt⟩
      have hzt_eq : z tstar = L₂ * D tstar := by dsimp [v₂] at ht_eq0; linarith
      have hd_v : HasDerivAt v₂
          (L₂ * deriv D tstar -
            (derivWithin f (Icc 0 1) tstar - c - D tstar * g tstar / z tstar)) tstar :=
        ((hasDerivAt_D_on_Ioo hs.diffusivity ⟨hs.diffusivity.alpha_pos.trans ht_γ.1,
          ht_γ.2.trans hs.reaction.gamma_lt_one⟩).const_mul L₂).sub (hz.2.2.2 tstar ht_γ)
      obtain ⟨⟨hG_t, _⟩, _⟩ := hδ_sub _ (hball tstar ht_oc)
      have hD_neg := hs.diffusivity.neg_right ⟨ht_γ.1, ht_γ.2.trans hs.reaction.gamma_lt_one⟩
      have hderiv_pos : η < L₂ * deriv D tstar -
          (derivWithin f (Icc 0 1) tstar - c - D tstar * g tstar / z tstar) := by
        rw [hzt_eq, show D tstar * g tstar / (L₂ * D tstar) = g tstar / L₂ by
          field_simp [hD_neg.ne, hL₂_neg.ne]]
        linarith
      obtain ⟨s, hs_sl, hs_m⟩ := (((hasDerivAt_iff_tendsto_slope.mp hd_v).mono_left
        (nhdsWithin_mono tstar fun _ (hsm : _ ∈ Ico ρ₀ tstar) ↦ hsm.2.ne)).eventually
        (Ioi_mem_nhds hderiv_pos) |>.and self_mem_nhdsWithin).exists
      rw [slope_def_field, ht_eq0, sub_zero, lt_div_iff_of_neg (sub_neg.mpr hs_m.2)] at hs_sl
      have : η * (s - tstar) < 0 := mul_neg_of_pos_of_neg hη (sub_neg.mpr hs_m.2)
      linarith [hpos_before s hs_m]
    obtain ⟨θ, hθ, hsl⟩ := exists_deriv_eq_slope z hρ₀_lt_1
      (hz.1.mono (Icc_subset_Icc hρ₀.1.le hρ₁_lt.le)) fun ρ hρ ↦
        (hz.2.2.2 ρ ⟨hρ₀.1.trans hρ.1, hρ.2.trans hρ₁_lt⟩).differentiableAt
          |>.differentiableWithinAt
    have hθ_oc : θ ∈ Ioc α ρ₁ := ⟨hρ₀.1.trans hθ.1, hθ.2.le⟩
    have hθ_γ : θ ∈ Ioo α γ := ⟨hθ_oc.1, hθ.2.trans hρ₁_lt⟩
    rw [(hz.2.2.2 θ hθ_γ).deriv] at hsl
    obtain ⟨⟨_, hF_θ⟩, hg_θ⟩ := hδ_sub _ (hball θ hθ_oc)
    have hge := mid_div_ge_of_gt
      (hs.diffusivity.neg_right ⟨hθ_γ.1, hθ_γ.2.trans hs.reaction.gamma_lt_one⟩) hg_θ
      (hz.2.1 θ hθ_γ) hL₂_neg (hall_pos θ (Ioo_subset_Icc_self hθ))
    have hdiff_lt := (div_lt_iff₀ (sub_pos.mpr hρ₀_lt_1)).mp (by linarith :
      (z ρ₁ - z ρ₀) / (ρ₁ - ρ₀) < -η)
    have hD_ρ₀ : L₂ * D ρ₀ < η * (ρ₁ - ρ_mid) := hδ₁_sub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hρ₀.1)]
      linarith [hρ₀.2, min_le_right ρ_mid (α + δ₁ / 2)])
    have hz_ρ₀_lt : z ρ₀ < L₂ * D ρ₀ := by dsimp [v₂] at hvpos; linarith
    have hz_ρ₁_pos : 0 < z ρ₁ := hz.2.1 ρ₁ ⟨hρ₁_gt, hρ₁_lt⟩
    have hgap : η * (ρ₁ - ρ_mid) ≤ η * (ρ₁ - ρ₀) :=
      mul_le_mul_of_nonneg_left (by linarith) hη.le
    linarith
  have hD_neg := hs.diffusivity.neg_right
    ⟨hρ₀.1, (hρ₀_lt_1.trans hρ₁_lt).trans hs.reaction.gamma_lt_one⟩
  exact (div_le_iff_of_neg hD_neg).mpr (by dsimp [v₂] at hv₂_le0; linarith)

private lemma degen_leftBranch_flux_div_D_alpha_lt {f D g z : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) (hd0 : deriv D α = 0)
    (hc_lt : c < derivWithin f (Icc 0 1) α) (hz : LeftBranchSol f D g α c z)
    (hz_sub : Tendsto (fun ρ ↦ z ρ / (ρ - α)) (𝓝[<] α) (𝓝 0)) :
    Tendsto (fun ρ ↦ z ρ / D ρ) (𝓝[<] α)
      (𝓝 (g α / (derivWithin f (Icc 0 1) α - c))) := by
  let m₀ := g α / (derivWithin f (Icc 0 1) α - c)
  have hgα_neg : g α < 0 := hs.reaction.neg_left ⟨hs.diffusivity.alpha_pos, hαγ⟩
  have hΔ_pos : 0 < derivWithin f (Icc 0 1) α - c := sub_pos.mpr hc_lt
  have hm₀_neg : m₀ < 0 := div_neg_of_neg_of_pos hgα_neg hΔ_pos
  have hm_nhds := Icc_mem_nhds hs.diffusivity.alpha_pos hs.diffusivity.alpha_lt_one
  have hh_at := hs.convection.continuousOn_derivWithin.continuousAt hm_nhds
  have hg_at := hs.reaction.continuousOn.continuousAt hm_nhds
  have hD'_at := continuousAt_deriv_D_alpha hs.diffusivity
  have hD_sub : Tendsto (fun ρ ↦ D ρ / (ρ - α)) (𝓝[<] α) (𝓝 0) := by
    simpa [hd0] using (tendsto_D_div_sub_punctured hs.diffusivity).mono_left
      (nhdsWithin_mono α fun _ h ↦ (mem_Iio.mp h).ne)
  refine tendsto_order.2 ⟨fun l hl ↦ ?_, fun r hr ↦ ?_⟩
  · let L₁ := (l + m₀) / 2
    have hL₁_gt : l < L₁ := by dsimp [L₁]; linarith
    have hL₁_lt : L₁ < m₀ := by dsimp [L₁]; linarith
    have hL₁_neg : L₁ < 0 := hL₁_lt.trans hm₀_neg
    have hpos_α := degen_sub_div_pos_of_lt hgα_neg hΔ_pos hL₁_lt
    let η := ((derivWithin f (Icc 0 1) α - c) - g α / L₁) / 2
    have hη : 0 < η := half_pos hpos_α
    have hG_at : ContinuousAt
        (fun ρ ↦ (derivWithin f (Icc 0 1) ρ - c) - g ρ / L₁ - L₁ * deriv D ρ) α :=
      ((hh_at.sub continuousAt_const).sub (hg_at.div_const L₁)).sub
        (continuousAt_const.mul hD'_at)
    have hG_α : η < (derivWithin f (Icc 0 1) α - c) - g α / L₁ - L₁ * deriv D α := by
      rw [hd0, mul_zero, sub_zero]; dsimp [η]; linarith
    have hu_sub : Tendsto (fun ρ ↦ (z ρ - L₁ * D ρ) / (ρ - α)) (𝓝[<] α) (𝓝 0) := by
      have heq : (fun ρ ↦ (z ρ - L₁ * D ρ) / (ρ - α)) =
          fun ρ ↦ z ρ / (ρ - α) - L₁ * (D ρ / (ρ - α)) := by ext ρ; ring
      rw [heq]; simpa using hz_sub.sub (hD_sub.const_mul L₁)
    have hev := (((hG_at.eventually (Ioi_mem_nhds hG_α)).and
      (hg_at.eventually (Iio_mem_nhds hgα_neg))).filter_mono nhdsWithin_le_nhds).and
      (hu_sub.eventually (Iio_mem_nhds hη))
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
    let ρ₁ := max (α / 2) (α - δ / 2)
    have hρ₁_pos : 0 < ρ₁ := lt_of_lt_of_le (half_pos hs.diffusivity.alpha_pos) (le_max_left _ _)
    have hρ₁_lt : ρ₁ < α := max_lt (half_lt_self hs.diffusivity.alpha_pos) (by linarith)
    have hmem_ball : ∀ ρ ∈ Ico ρ₁ α, ρ ∈ Metric.ball α δ ∩ Iio α := fun ρ hρ ↦ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hρ.2)]
      linarith [hρ.1, le_max_right (α / 2) (α - δ / 2)], hρ.2⟩
    let u : ℝ → ℝ := fun ρ ↦ z ρ - L₁ * D ρ
    have hu_cont : ContinuousOn u (Icc ρ₁ α) :=
      (hz.1.mono (Icc_subset_Icc_left hρ₁_pos.le)).sub
        (continuousOn_const.mul (hs.diffusivity.continuousOn.mono
          (Icc_subset_Icc hρ₁_pos.le hs.diffusivity.alpha_lt_one.le)))
    have hu_deriv_pos : ∀ ρ ∈ Ioo ρ₁ α, u ρ < 0 → DifferentiableAt ℝ u ρ ∧ η < deriv u ρ := by
      intro ρ hρ huneg
      have hρ0α : ρ ∈ Ioo (0 : ℝ) α := ⟨hρ₁_pos.trans hρ.1, hρ.2⟩
      have hd_u : HasDerivAt u
          (derivWithin f (Icc 0 1) ρ - c - D ρ * g ρ / z ρ - L₁ * deriv D ρ) ρ :=
        (hz.2.2.2.2 ρ hρ0α).sub ((hasDerivAt_D_on_Ioo hs.diffusivity
          ⟨hρ0α.1, hρ0α.2.trans hs.diffusivity.alpha_lt_one⟩).const_mul L₁)
      refine ⟨hd_u.differentiableAt, hd_u.deriv.symm ▸ ?_⟩
      obtain ⟨⟨hG_ρ, hg_ρ⟩, _⟩ := hδ_sub (hmem_ball ρ (Ioo_subset_Ico_self hρ))
      have hD_pos := hs.diffusivity.pos_left hρ0α
      have h1 : D ρ * (-g ρ) / (-z ρ) ≤ D ρ * (-g ρ) / (-(L₁ * D ρ)) :=
        div_le_div_of_nonneg_left (mul_pos hD_pos (neg_pos.mpr hg_ρ)).le
          (neg_pos.mpr (mul_neg_of_neg_of_pos hL₁_neg hD_pos)) (by dsimp [u] at huneg; linarith)
      have h2 : D ρ * (-g ρ) / (-(L₁ * D ρ)) = g ρ / L₁ := by
        field_simp [hD_pos.ne', hL₁_neg.ne]
      have h3 : D ρ * (-g ρ) / (-z ρ) = D ρ * g ρ / z ρ := by rw [mul_neg, neg_div_neg_eq]
      linarith
    by_cases hex : ∃ t₂ ∈ Ioo ρ₁ α, 0 ≤ u t₂
    · obtain ⟨t₂, ht₂, hut₂⟩ := hex
      have hge := nonneg_on_Ioo_of_left_nonneg (hu_cont.mono (Icc_subset_Icc_left ht₂.1.le))
        hut₂ fun ρ hρ huneg ↦
          let hd := hu_deriv_pos ρ ⟨ht₂.1.trans hρ.1, hρ.2⟩ huneg
          ⟨hd.1, hη.trans hd.2⟩
      filter_upwards [Ioo_mem_nhdsLT ht₂.2] with ρ hρ
      have hD_pos := hs.diffusivity.pos_left ⟨hρ₁_pos.trans (ht₂.1.trans hρ.1), hρ.2⟩
      exact hL₁_gt.trans_le ((le_div_iff₀ hD_pos).mpr (by dsimp [u] at hge; linarith [hge ρ hρ]))
    · push Not at hex
      exfalso
      let ρ_mid := (ρ₁ + α) / 2
      have hmid : ρ_mid ∈ Ioo ρ₁ α := ⟨by dsimp [ρ_mid]; linarith, by dsimp [ρ_mid]; linarith⟩
      obtain ⟨θ, hθ, hsl⟩ := exists_deriv_eq_slope u hmid.2
        (hu_cont.mono (Icc_subset_Icc_left hmid.1.le)) fun ρ hρ ↦
          (hu_deriv_pos ρ ⟨hmid.1.trans hρ.1, hρ.2⟩
            (hex ρ ⟨hmid.1.trans hρ.1, hρ.2⟩)).1.differentiableWithinAt
      have huα : u α = 0 := by simp [u, hz.2.2.2.1, hs.diffusivity.apply_alpha]
      rw [huα, zero_sub, show α - ρ_mid = -(ρ_mid - α) by ring, neg_div_neg_eq] at hsl
      have hlt_η := (hδ_sub (hmem_ball ρ_mid (Ioo_subset_Ico_self hmid))).2
      have hgt_η := (hu_deriv_pos θ ⟨hmid.1.trans hθ.1, hθ.2⟩
        (hex θ ⟨hmid.1.trans hθ.1, hθ.2⟩)).2
      dsimp [u] at hsl; linarith
  · rcases le_or_gt 0 r with hr0 | hr_neg
    · filter_upwards [Ioo_mem_nhdsLT hs.diffusivity.alpha_pos] with ρ hρ
      exact (div_neg_of_neg_of_pos (hz.2.1 ρ hρ) (hs.diffusivity.pos_left hρ)).trans_le hr0
    · let L₂ := (m₀ + r) / 2
      have hL₂_gt : m₀ < L₂ := by dsimp [L₂]; linarith
      have hL₂_lt : L₂ < r := by dsimp [L₂]; linarith
      have hL₂_neg : L₂ < 0 := hL₂_lt.trans hr_neg
      exact (degen_leftBranch_eventually_le hs hαγ hd0 hz hL₂_neg
        (degen_sub_div_neg_of_gt hgα_neg hΔ_pos hL₂_gt hL₂_neg)).mono fun _ h ↦ h.trans_lt hL₂_lt

private lemma degen_leftBranch_atBot_of_eq_h_alpha {f D g z : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) (hd0 : deriv D α = 0)
    (hc_eq : c = derivWithin f (Icc 0 1) α) (hz : LeftBranchSol f D g α c z) :
    Tendsto (fun ρ ↦ ((z ρ / D ρ : ℝ) : EReal)) (𝓝[<] α) (𝓝 (⊥ : EReal)) := by
  rw [tendsto_coe_ereal_iff_atBot]
  refine tendsto_atBot.2 fun B ↦ ?_
  let L₂ := min B (-1)
  have hL₂_neg : L₂ < 0 := (min_le_right B (-1)).trans_lt (by norm_num)
  have hneg_α : (derivWithin f (Icc 0 1) α - c) - g α / L₂ < 0 := by
    rw [hc_eq, sub_self, zero_sub, Left.neg_neg_iff]
    exact div_pos_of_neg_of_neg (hs.reaction.neg_left ⟨hs.diffusivity.alpha_pos, hαγ⟩) hL₂_neg
  exact (degen_leftBranch_eventually_le hs hαγ hd0 hz hL₂_neg hneg_α).mono
    fun _ h ↦ h.trans (min_le_left _ _)

private lemma degen_midBranch_flux_div_D_alpha_lt {f D g z : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) (hd0 : deriv D α = 0)
    (hc_lt : c < derivWithin f (Icc 0 1) α) (hz_sol : IsProblem6LeftSol f D g α γ c z)
    (hz_sub : Tendsto (fun ρ ↦ z ρ / (ρ - α)) (𝓝[>] α) (𝓝 0)) :
    Tendsto (fun ρ ↦ z ρ / D ρ) (𝓝[>] α)
      (𝓝 (g α / (derivWithin f (Icc 0 1) α - c))) := by
  have hz := (isProblem6LeftSol_iff.mp hz_sol)
  let m₀ := g α / (derivWithin f (Icc 0 1) α - c)
  have hgα_neg : g α < 0 := hs.reaction.neg_left ⟨hs.diffusivity.alpha_pos, hαγ⟩
  have hΔ_pos : 0 < derivWithin f (Icc 0 1) α - c := sub_pos.mpr hc_lt
  have hm₀_neg : m₀ < 0 := div_neg_of_neg_of_pos hgα_neg hΔ_pos
  have hm_nhds := Icc_mem_nhds hs.diffusivity.alpha_pos hs.diffusivity.alpha_lt_one
  have hh_at := hs.convection.continuousOn_derivWithin.continuousAt hm_nhds
  have hg_at := hs.reaction.continuousOn.continuousAt hm_nhds
  have hD'_at := continuousAt_deriv_D_alpha hs.diffusivity
  have hD_sub : Tendsto (fun ρ ↦ D ρ / (ρ - α)) (𝓝[>] α) (𝓝 0) := by
    simpa [hd0] using (tendsto_D_div_sub_punctured hs.diffusivity).mono_left
      (nhdsWithin_mono α fun _ h ↦ (mem_Ioi.mp h).ne')
  refine tendsto_order.2 ⟨fun l hl ↦ ?_, fun r hr ↦ ?_⟩
  · let L₁ := (l + m₀) / 2
    have hL₁_gt : l < L₁ := by dsimp [L₁]; linarith
    have hL₁_lt : L₁ < m₀ := by dsimp [L₁]; linarith
    have hL₁_neg : L₁ < 0 := hL₁_lt.trans hm₀_neg
    have hpos_α := degen_sub_div_pos_of_lt hgα_neg hΔ_pos hL₁_lt
    let η := ((derivWithin f (Icc 0 1) α - c) - g α / L₁) / 2
    have hη : 0 < η := half_pos hpos_α
    have hG_at : ContinuousAt
        (fun ρ ↦ (derivWithin f (Icc 0 1) ρ - c) - g ρ / L₁ - L₁ * deriv D ρ) α :=
      ((hh_at.sub continuousAt_const).sub (hg_at.div_const L₁)).sub
        (continuousAt_const.mul hD'_at)
    have hG_α : η < (derivWithin f (Icc 0 1) α - c) - g α / L₁ - L₁ * deriv D α := by
      rw [hd0, mul_zero, sub_zero]; dsimp [η]; linarith
    have hv_sub : Tendsto (fun ρ ↦ (L₁ * D ρ - z ρ) / (ρ - α)) (𝓝[>] α) (𝓝 0) := by
      have heq : (fun ρ ↦ (L₁ * D ρ - z ρ) / (ρ - α)) =
          fun ρ ↦ L₁ * (D ρ / (ρ - α)) - z ρ / (ρ - α) := by ext ρ; ring
      rw [heq]; simpa using (hD_sub.const_mul L₁).sub hz_sub
    have hev := (((hG_at.eventually (Ioi_mem_nhds hG_α)).and
      (hg_at.eventually (Iio_mem_nhds hgα_neg))).filter_mono nhdsWithin_le_nhds).and
      (hv_sub.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hη)))
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev
    let ρ₁ := min ((α + γ) / 2) (α + δ / 2)
    have hρ₁_gt : α < ρ₁ := lt_min (by linarith) (by linarith)
    have hρ₁_lt : ρ₁ < γ := (min_le_left _ _).trans_lt (by linarith)
    have hmem_ball : ∀ ρ ∈ Ioc α ρ₁, ρ ∈ Metric.ball α δ ∩ Ioi α := fun ρ hρ ↦ ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hρ.1)]
      linarith [hρ.2, min_le_right ((α + γ) / 2) (α + δ / 2)], hρ.1⟩
    let v₁ : ℝ → ℝ := fun ρ ↦ L₁ * D ρ - z ρ
    have hv₁_cont : ContinuousOn v₁ (Icc α ρ₁) :=
      (continuousOn_const.mul (hs.diffusivity.continuousOn.mono
        (Icc_subset_Icc hs.diffusivity.alpha_pos.le
          (hρ₁_lt.le.trans hs.reaction.gamma_lt_one.le)))).sub
        (hz.1.mono (Icc_subset_Icc_right hρ₁_lt.le))
    have hv₁_deriv_neg : ∀ ρ ∈ Ioo α ρ₁, v₁ ρ < 0 →
        DifferentiableAt ℝ v₁ ρ ∧ deriv v₁ ρ < -η := fun ρ hρ hvneg ↦ by
      have hργ : ρ ∈ Ioo α γ := ⟨hρ.1, hρ.2.trans hρ₁_lt⟩
      have hd_v : HasDerivAt v₁
          (L₁ * deriv D ρ - (derivWithin f (Icc 0 1) ρ - c - D ρ * g ρ / z ρ)) ρ :=
        ((hasDerivAt_D_on_Ioo hs.diffusivity ⟨hs.diffusivity.alpha_pos.trans hργ.1,
          hργ.2.trans hs.reaction.gamma_lt_one⟩).const_mul L₁).sub (hz.2.2.2 ρ hργ)
      refine ⟨hd_v.differentiableAt, hd_v.deriv.symm ▸ ?_⟩
      obtain ⟨⟨hG_ρ, hg_ρ⟩, _⟩ := hδ_sub (hmem_ball ρ (Ioo_subset_Ioc_self hρ))
      have hD_neg := hs.diffusivity.neg_right ⟨hργ.1, hργ.2.trans hs.reaction.gamma_lt_one⟩
      have h1 : (-D ρ) * (-g ρ) / z ρ ≤ (-D ρ) * (-g ρ) / (L₁ * D ρ) :=
        div_le_div_of_nonneg_left (mul_pos (neg_pos.mpr hD_neg) (neg_pos.mpr hg_ρ)).le
          (mul_pos_of_neg_of_neg hL₁_neg hD_neg) (by dsimp [v₁] at hvneg; linarith)
      have h2 : (-D ρ) * (-g ρ) / (L₁ * D ρ) = g ρ / L₁ := by
        field_simp [hD_neg.ne, hL₁_neg.ne]
      have h3 : (-D ρ) * (-g ρ) / z ρ = D ρ * g ρ / z ρ := by ring
      linarith
    by_cases hex : ∃ b ∈ Ioo α ρ₁, 0 ≤ v₁ b
    · obtain ⟨b, hb, hvb⟩ := hex
      have hge := nonneg_on_Ioo_of_right_nonneg (hv₁_cont.mono (Icc_subset_Icc_right hb.2.le))
        hvb fun ρ hρ hvneg ↦
          let hd := hv₁_deriv_neg ρ ⟨hρ.1, hρ.2.trans hb.2⟩ hvneg
          ⟨hd.1, hd.2.trans (neg_lt_zero.mpr hη)⟩
      filter_upwards [Ioo_mem_nhdsGT hb.1] with ρ hρ
      have hD_neg := hs.diffusivity.neg_right
        ⟨hρ.1, (hρ.2.trans hb.2).trans (hρ₁_lt.trans hs.reaction.gamma_lt_one)⟩
      exact hL₁_gt.trans_le
        ((le_div_iff_of_neg hD_neg).mpr (by dsimp [v₁] at hge; linarith [hge ρ hρ]))
    · push Not at hex
      exfalso
      let ρ_mid := (α + ρ₁) / 2
      have hmid : ρ_mid ∈ Ioo α ρ₁ := ⟨by dsimp [ρ_mid]; linarith, by dsimp [ρ_mid]; linarith⟩
      obtain ⟨θ, hθ, hsl⟩ := exists_deriv_eq_slope v₁ hmid.1
        (hv₁_cont.mono (Icc_subset_Icc_right hmid.2.le)) fun ρ hρ ↦
          (hv₁_deriv_neg ρ ⟨hρ.1, hρ.2.trans hmid.2⟩
            (hex ρ ⟨hρ.1, hρ.2.trans hmid.2⟩)).1.differentiableWithinAt
      have hvα : v₁ α = 0 := by simp [v₁, hz.2.2.1, hs.diffusivity.apply_alpha]
      rw [hvα, sub_zero] at hsl
      have hgt_neg := (hδ_sub (hmem_ball ρ_mid (Ioo_subset_Ioc_self hmid))).2
      have hlt_neg := (hv₁_deriv_neg θ ⟨hθ.1, hθ.2.trans hmid.2⟩
        (hex θ ⟨hθ.1, hθ.2.trans hmid.2⟩)).2
      dsimp [v₁] at hsl; linarith
  · rcases le_or_gt 0 r with hr0 | hr_neg
    · filter_upwards [Ioo_mem_nhdsGT hαγ] with ρ hρ
      exact (div_neg_of_pos_of_neg (hz.2.1 ρ hρ)
        (hs.diffusivity.neg_right ⟨hρ.1, hρ.2.trans hs.reaction.gamma_lt_one⟩)).trans_le hr0
    · let L₂ := (m₀ + r) / 2
      have hL₂_gt : m₀ < L₂ := by dsimp [L₂]; linarith
      have hL₂_lt : L₂ < r := by dsimp [L₂]; linarith
      have hL₂_neg : L₂ < 0 := hL₂_lt.trans hr_neg
      exact (degen_midBranch_eventually_le hs hαγ hd0 hz_sol hL₂_neg
        (degen_sub_div_neg_of_gt hgα_neg hΔ_pos hL₂_gt hL₂_neg)).mono fun _ h ↦ h.trans_lt hL₂_lt

private lemma degen_midBranch_atBot_of_eq_h_alpha {f D g z : ℝ → ℝ} {α γ c : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ) (hd0 : deriv D α = 0)
    (hc_eq : c = derivWithin f (Icc 0 1) α) (hz : IsProblem6LeftSol f D g α γ c z) :
    Tendsto (fun ρ ↦ ((z ρ / D ρ : ℝ) : EReal)) (𝓝[>] α) (𝓝 (⊥ : EReal)) := by
  rw [tendsto_coe_ereal_iff_atBot]
  refine tendsto_atBot.2 fun B ↦ ?_
  let L₂ := min B (-1)
  have hL₂_neg : L₂ < 0 := (min_le_right B (-1)).trans_lt (by norm_num)
  have hneg_α : (derivWithin f (Icc 0 1) α - c) - g α / L₂ < 0 := by
    rw [hc_eq, sub_self, zero_sub, Left.neg_neg_iff]
    exact div_pos_of_neg_of_neg (hs.reaction.neg_left ⟨hs.diffusivity.alpha_pos, hαγ⟩) hL₂_neg
  exact (degen_midBranch_eventually_le hs hαγ hd0 hz hL₂_neg hneg_α).mono
    fun _ h ↦ h.trans (min_le_left _ _)

private lemma midBranch_eventually_div_sub_lt_charRootAlphaPlus {f D g z : ℝ → ℝ} {α γ c r : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hdisc : 4 * deriv D α * g α ≤ (derivWithin f (Icc 0 1) α - c) ^ 2)
    (hz : IsProblem6LeftSol f D g α γ c z) (hr : charRootAlphaPlus f D g α c < r) :
    ∀ᶠ ρ in 𝓝[>] α, z ρ / (ρ - α) < r := by
  rw [isProblem6LeftSol_iff] at hz
  have hsub_cc : Icc α γ ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc hs.diffusivity.alpha_pos.le hs.reaction.gamma_lt_one.le
  obtain ⟨H₀, hH₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hs.convection.continuousOn_derivWithin.mono hsub_cc)
  let H := max H₀ 0 + |c| + 1
  let u : ℝ → ℝ := fun ρ ↦ z ρ / (ρ - α)
  have hu_le_H : ∀ ρ ∈ Ioo α γ, u ρ ≤ H := fun ρ hρ ↦ by
    obtain ⟨θ, hθ, hsl⟩ := exists_deriv_eq_slope z hρ.1
      (hz.1.mono (Icc_subset_Icc_right hρ.2.le)) fun t ht ↦
        (hz.2.2.2 t ⟨ht.1, ht.2.trans hρ.2⟩).differentiableAt.differentiableWithinAt
    have hθγ : θ ∈ Ioo α γ := ⟨hθ.1, hθ.2.trans hρ.2⟩
    rw [hz.2.2.1, sub_zero, (hz.2.2.2 θ hθγ).deriv] at hsl
    have hDg_pos := Dg_pos_mid_lt hs θ hθγ
    have hq_pos : 0 < D θ * g θ / z θ := div_pos hDg_pos (hz.2.1 θ hθγ)
    have hh_bd : derivWithin f (Icc 0 1) θ ≤ max H₀ 0 :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hH₀ θ (Ioo_subset_Icc_self hθγ)).trans
        (le_max_left _ _))
    dsimp [u, H]; linarith [neg_le_abs c]
  let L₂ := charRootAlphaPlus f D g α c
  let L₁ := charRootAlphaMinus f D g α c
  let K := (L₂ + r) / 2
  have hK_gt : L₂ < K := by dsimp [K]; linarith
  have hK_lt : K < r := by dsimp [K]; linarith
  let η := (K - L₂) ^ 2 / 4
  have hη : 0 < η := by positivity
  have hm_nhds := Icc_mem_nhds hs.diffusivity.alpha_pos hs.diffusivity.alpha_lt_one
  have hh_at := hs.convection.continuousOn_derivWithin.continuousAt hm_nhds
  have hq_lim : Tendsto (fun ρ ↦ D ρ * g ρ / (ρ - α)) (𝓝[>] α) (𝓝 (deriv D α * g α)) :=
    ((hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_Dg_alpha hs)).mono_left
      (nhdsWithin_mono α fun _ h ↦ (mem_Ioi.mp h).ne')).congr'
      (eventually_mem_nhdsWithin.mono fun _ _ ↦ by
        simp [slope_def_field, hs.diffusivity.apply_alpha])
  have hev_err : ∀ᶠ ρ in 𝓝[>] α,
      |derivWithin f (Icc 0 1) ρ - derivWithin f (Icc 0 1) α| * H +
        |D ρ * g ρ / (ρ - α) - deriv D α * g α| < η := by
    have h1 : Tendsto (fun ρ ↦ |derivWithin f (Icc 0 1) ρ - derivWithin f (Icc 0 1) α| * H)
        (𝓝[>] α) (𝓝 0) := by
      simpa using (((hh_at.tendsto.mono_left nhdsWithin_le_nhds).sub
        (tendsto_const_nhds (x := derivWithin f (Icc 0 1) α))).abs.mul_const H)
    have h2 : Tendsto (fun ρ ↦ |D ρ * g ρ / (ρ - α) - deriv D α * g α|) (𝓝[>] α) (𝓝 0) := by
      simpa using (hq_lim.sub (tendsto_const_nhds (x := deriv D α * g α))).abs
    exact ((h1.add h2).eventually (Iio_mem_nhds (by linarith : (0 : ℝ) + 0 < η)))
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev_err
  let b := min ((α + γ) / 2) (α + δ / 2)
  have hb_gt : α < b := lt_min (by linarith) (by linarith)
  have hb_lt : b < γ := (min_le_left _ _).trans_lt (by linarith)
  have hu_deriv : ∀ ρ ∈ Ioo α b,
      HasDerivAt u ((z ρ * (derivWithin f (Icc 0 1) ρ - c - u ρ) - D ρ * g ρ) /
        ((ρ - α) * z ρ)) ρ := fun ρ hρ ↦ by
    have hργ : ρ ∈ Ioo α γ := ⟨hρ.1, hρ.2.trans hb_lt⟩
    have hs_ne : ρ - α ≠ 0 := (sub_pos.mpr hρ.1).ne'
    have hz_ne : z ρ ≠ 0 := (hz.2.1 ρ hργ).ne'
    refine ((hz.2.2.2 ρ hργ).div ((hasDerivAt_id' ρ).sub_const α) hs_ne).congr_deriv ?_
    dsimp [u]; field_simp [hs_ne, hz_ne]; ring
  have hu_trap : ∀ ρ ∈ Ioo α b, K ≤ u ρ →
      (ρ - α) * (u ρ * ((z ρ * (derivWithin f (Icc 0 1) ρ - c - u ρ) - D ρ * g ρ) /
        ((ρ - α) * z ρ))) ≤ -η ∧
      (z ρ * (derivWithin f (Icc 0 1) ρ - c - u ρ) - D ρ * g ρ) / ((ρ - α) * z ρ) < 0 := by
    intro ρ hρ huK
    have hργ : ρ ∈ Ioo α γ := ⟨hρ.1, hρ.2.trans hb_lt⟩
    have hs_pos := sub_pos.mpr hρ.1
    have hz_pos := hz.2.1 ρ hργ
    have hu_pos : 0 < u ρ := div_pos hz_pos hs_pos
    have hquad_id : u ρ ^ 2 - (derivWithin f (Icc 0 1) α - c) * u ρ + deriv D α * g α =
        (u ρ - L₁) * (u ρ - L₂) := by
      rw [show (u ρ - L₁) * (u ρ - L₂) = u ρ ^ 2 - (L₂ + L₁) * u ρ + L₂ * L₁ by ring]
      dsimp [L₁, L₂]
      rw [charRootAlphaPlus_add_charRootAlphaMinus, charRootAlphaPlus_mul_charRootAlphaMinus hdisc]
    have hL₁_le : L₁ ≤ L₂ := charRootAlphaMinus_le_charRootAlphaPlus f D g α c
    have hquad_ge : 4 * η ≤ u ρ ^ 2 - (derivWithin f (Icc 0 1) α - c) * u ρ + deriv D α * g α := by
      rw [hquad_id]
      have hm := mul_le_mul (show K - L₂ ≤ u ρ - L₁ by linarith)
        (show K - L₂ ≤ u ρ - L₂ by linarith) (by linarith) (by linarith)
      dsimp [η]; linarith
    have herr := hδ_sub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos hs_pos]
      linarith [hρ.2, min_le_right ((α + γ) / 2) (α + δ / 2)], hρ.1⟩
    have hh_err : (derivWithin f (Icc 0 1) ρ - derivWithin f (Icc 0 1) α) * u ρ ≤
        |derivWithin f (Icc 0 1) ρ - derivWithin f (Icc 0 1) α| * H :=
      (le_trans (le_abs_self _) (by rw [abs_mul, abs_of_pos hu_pos])).trans
        (mul_le_mul_of_nonneg_left (hu_le_H ρ hργ) (abs_nonneg _))
    have hq_err : deriv D α * g α - D ρ * g ρ / (ρ - α) ≤
        |D ρ * g ρ / (ρ - α) - deriv D α * g α| :=
      (abs_sub_comm (D ρ * g ρ / (ρ - α)) (deriv D α * g α)) ▸ le_abs_self _
    have hprod_eq : (ρ - α) * (u ρ * ((z ρ * (derivWithin f (Icc 0 1) ρ - c - u ρ) - D ρ * g ρ) /
        ((ρ - α) * z ρ))) =
        -(u ρ ^ 2 - (derivWithin f (Icc 0 1) ρ - c) * u ρ + D ρ * g ρ / (ρ - α)) := by
      dsimp [u]; field_simp [hs_pos.ne', hz_pos.ne']; ring
    have hlin_id : (derivWithin f (Icc 0 1) ρ - c) * u ρ -
        (derivWithin f (Icc 0 1) α - c) * u ρ =
        (derivWithin f (Icc 0 1) ρ - derivWithin f (Icc 0 1) α) * u ρ := by ring
    have hineq : (ρ - α) * (u ρ * ((z ρ * (derivWithin f (Icc 0 1) ρ - c - u ρ) - D ρ * g ρ) /
        ((ρ - α) * z ρ))) ≤ -η := by
      dsimp at herr; rw [hprod_eq]; linarith
    have hdiv_neg : u ρ * ((z ρ * (derivWithin f (Icc 0 1) ρ - c - u ρ) - D ρ * g ρ) /
        ((ρ - α) * z ρ)) < 0 := by
      have h1 := (le_div_iff₀' hs_pos).mpr hineq
      have h2 : -η / (ρ - α) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hη) hs_pos
      linarith
    exact ⟨hineq, neg_of_mul_neg_right hdiv_neg hu_pos.le⟩
  by_contra hnot
  have hfreq : ∃ᶠ ρ in 𝓝[>] α, r ≤ u ρ := by simpa only [not_eventually, not_lt] using hnot
  obtain ⟨ρ₀, hρ₀_ge, hρ₀_oo⟩ := (hfreq.and_eventually (Ioo_mem_nhdsGT hb_gt)).exists
  have hu_cont : ContinuousOn u (Ioo α b) :=
    (hz.1.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hb_lt.le))).div
      (continuousOn_id.sub continuousOn_const) fun _ h ↦ (sub_pos.mpr h.1).ne'
  have hge_K : ∀ ρ ∈ Ioo α ρ₀, K ≤ u ρ := fun ρ hρ ↦ by
    by_contra hlt; push Not at hlt
    have hle_on := nonpos_on_Ioo_of_left_nonpos (a := ρ) (b := ρ₀) (u := fun t ↦ u t - K)
      ((hu_cont.mono (Icc_subset_Ioo hρ.1 hρ₀_oo.2)).sub continuousOn_const)
      (by linarith) fun t ht hpos ↦ by
        have htb : t ∈ Ioo α b := ⟨hρ.1.trans ht.1, ht.2.trans hρ₀_oo.2⟩
        have hd := ((hu_deriv t htb).sub (hasDerivAt_const t K)).congr_deriv (sub_zero _)
        exact ⟨hd.differentiableAt, hd.deriv.symm ▸ (hu_trap t htb (by linarith)).2⟩
    have hu_ρ₀ : u ρ₀ ≤ K := by
      have : (𝓝[Ioo ρ ρ₀] ρ₀).NeBot := right_nhdsWithin_Ioo_neBot hρ.2
      have hlim := ((hu_cont.continuousAt (isOpen_Ioo.mem_nhds hρ₀_oo)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioo ρ ρ₀)))
      exact le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun t ht ↦ by linarith [hle_on t ht])
    linarith
  let w : ℝ → ℝ := fun t ↦ u t ^ 2 / 2 + η * Real.log (t - α)
  have hw_anti : ∀ ρ ∈ Ioo α ρ₀, w ρ₀ ≤ w ρ := fun ρ hρ ↦
    antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t ↦ u t * ((z t * (derivWithin f (Icc 0 1) t - c - u t) - D t * g t) /
        ((t - α) * z t)) + η / (t - α))
      (convex_Icc ρ ρ₀)
      ((((hu_cont.mono (Icc_subset_Ioo hρ.1 hρ₀_oo.2)).pow 2).div_const 2).add
        (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).log
          fun t ht ↦ (sub_pos.mpr (hρ.1.trans_le ht.1)).ne')))
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have htb : t ∈ Ioo α b := ⟨hρ.1.trans ht.1, (ht.2.trans hρ₀_oo.2)⟩
        exact (((((hu_deriv t htb).pow 2).div_const 2)).add
          ((((hasDerivAt_id' t).sub_const α).log (sub_pos.mpr htb.1).ne').const_mul η)).congr_deriv
            (by ring) |>.hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have htb : t ∈ Ioo α b := ⟨hρ.1.trans ht.1, ht.2.trans hρ₀_oo.2⟩
        have htr := (hu_trap t htb (hge_K t ⟨hρ.1.trans ht.1, ht.2⟩)).1
        have h1 := (le_div_iff₀' (sub_pos.mpr htb.1)).mpr htr
        rw [neg_div] at h1; linarith)
      (left_mem_Icc.mpr hρ.2.le) (right_mem_Icc.mpr hρ.2.le) hρ.2.le
  let M_target := (|w ρ₀| + H ^ 2 / 2 + 1) / η
  let δ_sm := min ((ρ₀ - α) / 2) (Real.exp (-M_target))
  have hδ_sm_pos : 0 < δ_sm := lt_min (half_pos (sub_pos.mpr hρ₀_oo.1)) (Real.exp_pos _)
  let ρ_sm := α + δ_sm
  have hρ_sm_oo : ρ_sm ∈ Ioo α ρ₀ := ⟨by dsimp [ρ_sm]; linarith,
    by dsimp [ρ_sm, δ_sm]; linarith [min_le_left ((ρ₀ - α) / 2) (Real.exp (-M_target))]⟩
  have hw_ineq := hw_anti ρ_sm hρ_sm_oo
  have hlog_le : Real.log (ρ_sm - α) ≤ -M_target := by
    rw [show ρ_sm - α = δ_sm by dsimp [ρ_sm]; ring]
    exact (Real.log_le_log hδ_sm_pos (min_le_right _ _)).trans_eq (Real.log_exp _)
  have hmul_log := mul_le_mul_of_nonneg_left hlog_le hη.le
  rw [show η * -M_target = -(|w ρ₀| + H ^ 2 / 2 + 1) by
    dsimp [M_target]; field_simp [hη.ne']] at hmul_log
  have hu_bd := hu_le_H ρ_sm ⟨hρ_sm_oo.1, hρ_sm_oo.2.trans (hρ₀_oo.2.trans hb_lt)⟩
  have hu_pos : 0 ≤ u ρ_sm :=
    (div_pos (hz.2.1 ρ_sm ⟨hρ_sm_oo.1, hρ_sm_oo.2.trans (hρ₀_oo.2.trans hb_lt)⟩)
      (sub_pos.mpr hρ_sm_oo.1)).le
  have hsq_bd : u ρ_sm ^ 2 ≤ H ^ 2 := by nlinarith
  change w ρ₀ ≤ u ρ_sm ^ 2 / 2 + η * Real.log (ρ_sm - α) at hw_ineq
  linarith [neg_le_abs (w ρ₀)]

/-- Right-hand profile slope `φ'(ξ_α^+)` at the unique `α`-crossing `ξ_α` when `α < γ`:
controlled solely by comparing `c` with `critSpeedC11 f D g α γ`. -/
theorem wavefront_right_slope_alpha_lt {f D g : ℝ → ℝ} {α γ c ξ_α : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hwf : IsWavefront f D g c φ) (hξ_α : φ ξ_α = α) :
    ((c : EReal) < critSpeedC11 f D g α γ →
      HasDerivWithinAt φ (g α / charRootAlphaPlus f D g α c) (Ici ξ_α) ξ_α ∧
        Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[>] ξ_α)
          (𝓝 ((g α / charRootAlphaPlus f D g α c : ℝ) : EReal))) ∧
    ((c : EReal) = critSpeedC11 f D g α γ →
      Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[>] ξ_α)
        (𝓝 (degenSlopeVal D α (g α / charRootAlphaMinus f D g α c)))) := by
  obtain ⟨_, _, huniq⟩ := existsUnique_eq_alpha_of_wavefront hs hαγ.ne hwf
  have hstrict_lt : ∀ ξ > ξ_α, φ ξ < α := fun ξ hξ ↦
    lt_of_le_of_ne (hξ_α ▸ hwf.antitone hξ.le) fun h ↦
      hξ.ne' ((huniq ξ h).trans (huniq ξ_α hξ_α).symm)
  obtain ⟨z, hz, hflux, _⟩ := exists_firstOrderRedSolPrime_of_wavefront_lt hs hαγ hwf
  have hz_left : LeftBranchSol f D g α c z :=
    ⟨hz.1.mono (Icc_subset_Icc_right hs.diffusivity.alpha_lt_one.le), hz.2.1,
      hz.2.2.2.1, hz.2.2.2.2.1, fun φ hφ ↦ hz.2.2.2.2.2.2 φ
        ⟨⟨hφ.1, hφ.2.trans hs.diffusivity.alpha_lt_one⟩,
          fun h ↦ h.elim hφ.2.ne (hφ.2.trans hαγ).ne⟩⟩
  have hgα_neg : g α < 0 := hs.reaction.neg_left ⟨hs.diffusivity.alpha_pos, hαγ⟩
  obtain ⟨h1α, hhL, hqL, hqLp⟩ := leftBranchData hs hαγ.le
  have hq0 : negReflFun (fun φ ↦ D φ * g φ) (1 - α) = 0 := by
    simp [negReflFun_apply, hs.diffusivity.apply_alpha]
  have hq_deriv : HasDerivWithinAt (negReflFun fun φ ↦ D φ * g φ)
      (deriv D α * g α) (Ici (1 - α)) (1 - α) :=
    (((hasDerivAt_Dg_alpha hs).comp_of_eq (1 - α) ((hasDerivAt_id' (1 - α)).const_sub 1)
      (sub_sub_cancel 1 α).symm).neg.congr_deriv (by ring)).hasDerivWithinAt.congr
      (fun _ _ ↦ by simp [negReflFun_apply]) (by simp [negReflFun_apply])
  have hc_le_hα := (nec_bounds hs hαγ.le hwf).2.2.2
  constructor
  · intro hlt
    have hth_lt : ODE.shootingThreshold (negReflFun fun φ ↦ D φ * g φ)
        (negReflFun (derivWithin f (Icc 0 1))) (1 - α) 1 < ((-c : ℝ) : EReal) := by
      rw [critSpeedC11_apply, max_reflPt_of_le hαγ.le,
        show (c : EReal) = -((-c : ℝ) : EReal) by simp, EReal.neg_lt_neg_iff] at hlt
      exact hlt
    have hc_lt_hα : c < derivWithin f (Icc 0 1) α := by
      have hle := (ODE.coe_apply_left_le_shootingThreshold h1α hhL hqL hqLp).trans_lt hth_lt
      rw [negReflFun_apply, sub_sub_cancel, EReal.coe_lt_coe_iff] at hle; linarith
    have hz_sub := (leftBranch_tendsto_div_sub_of_le hs hαγ.le hz_left).1 hlt
    have hlim : Tendsto (fun ρ ↦ ((z ρ / D ρ : ℝ) : EReal)) (𝓝[<] α)
        (𝓝 ((g α / charRootAlphaPlus f D g α c : ℝ) : EReal)) := by
      rcases lt_or_eq_of_le hs.diffusivity.deriv_alpha_nonpos with hd_lt | hd_eq
      · have h2 := ODE.two_mul_sqrt_le_sub_of_shootingThreshold_le h1α hhL hqL hqLp hq0 hq_deriv
          hth_lt.le
        rw [negReflFun_apply, sub_sub_cancel] at h2
        obtain ⟨hm_pos, _, _, hdiv⟩ :=
          charRootAlpha_nodal_pos_and_div (f := f) (c := c) hd_lt hgα_neg (by linarith)
        have h1 := (tendsto_flux_div_D_degenSlopeVal_of_pos hs.diffusivity hm_pos).1 hz_sub
        rwa [degenSlopeVal_of_lt hd_lt, hdiv] at h1
      · have hp_eq : charRootAlphaPlus f D g α c = derivWithin f (Icc 0 1) α - c := by
          rw [charRootAlphaPlus_apply, hd_eq, mul_zero, zero_mul, sub_zero,
            Real.sqrt_sq_eq_abs, abs_of_pos (sub_pos.mpr hc_lt_hα)]; ring
        have hm_eq : charRootAlphaMinus f D g α c = 0 := by
          rw [charRootAlphaMinus_apply, hd_eq, mul_zero, zero_mul, sub_zero,
            Real.sqrt_sq_eq_abs, abs_of_pos (sub_pos.mpr hc_lt_hα)]; ring
        rw [hm_eq] at hz_sub
        rw [hp_eq, tendsto_coe_ereal_iff_nhds]
        exact degen_leftBranch_flux_div_D_alpha_lt hs hαγ hd_eq hc_lt_hα hz_left hz_sub
    have hsl := wavefront_right_slope_of_flux_ratio hs hwf hflux hξ_α hstrict_lt hlim
    exact ⟨tendsto_ereal_slope_nhdsGT_coe_iff.mp hsl, hsl⟩
  · intro heq_c
    have hth_eq : ODE.shootingThreshold (negReflFun fun φ ↦ D φ * g φ)
        (negReflFun (derivWithin f (Icc 0 1))) (1 - α) 1 = ((-c : ℝ) : EReal) := by
      have hneg := congrArg Neg.neg heq_c
      rw [critSpeedC11_apply, max_reflPt_of_le hαγ.le, neg_neg, ← EReal.coe_neg] at hneg
      exact hneg.symm
    rcases eq_or_lt_of_le hc_le_hα with hc_eq | hc_lt
    · have h2 := ODE.two_mul_sqrt_le_sub_of_shootingThreshold_le h1α hhL hqL hqLp hq0 hq_deriv
        hth_eq.le
      rw [negReflFun_apply, sub_sub_cancel, hc_eq] at h2
      have hsq0 : Real.sqrt (deriv D α * g α) = 0 :=
        le_antisymm (by linarith) (Real.sqrt_nonneg _)
      have hd0 : deriv D α = 0 := by
        by_contra hne
        have hd_lt := lt_of_le_of_ne hs.diffusivity.deriv_alpha_nonpos hne
        exact (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg hd_lt hgα_neg)).ne' hsq0
      rw [degenSlopeVal_of_eq_zero hd0]
      exact wavefront_right_slope_of_flux_ratio hs hwf hflux hξ_α hstrict_lt
        (degen_leftBranch_atBot_of_eq_h_alpha hs hαγ hd0 hc_eq hz_left)
    · have hz_sub := (leftBranch_tendsto_div_sub_of_le hs hαγ.le hz_left).2 heq_c
      have hp_pos : 0 < charRootAlphaPlus f D g α c := by
        rw [charRootAlphaPlus_apply]
        linarith [Real.sqrt_nonneg ((derivWithin f (Icc 0 1) α - c) ^ 2 - 4 * deriv D α * g α)]
      have hlim := (tendsto_flux_div_D_degenSlopeVal_of_pos (z := z) hs.diffusivity hp_pos).1 hz_sub
      have hval_eq : degenSlopeVal D α (charRootAlphaPlus f D g α c / deriv D α) =
          degenSlopeVal D α (g α / charRootAlphaMinus f D g α c) := by
        rcases lt_or_eq_of_le hs.diffusivity.deriv_alpha_nonpos with hd_lt | hd_eq
        · have h2 := ODE.two_mul_sqrt_le_sub_of_shootingThreshold_le h1α hhL hqL hqLp hq0 hq_deriv
            hth_eq.le
          rw [negReflFun_apply, sub_sub_cancel] at h2
          obtain ⟨_, _, hdiv, _⟩ :=
            charRootAlpha_nodal_pos_and_div (f := f) (c := c) hd_lt hgα_neg (by linarith)
          rw [degenSlopeVal_of_lt hd_lt, degenSlopeVal_of_lt hd_lt, hdiv]
        · rw [degenSlopeVal_of_eq_zero hd_eq, degenSlopeVal_of_eq_zero hd_eq]
      rw [hval_eq] at hlim
      exact wavefront_right_slope_of_flux_ratio hs hwf hflux hξ_α hstrict_lt hlim

/-- Left-hand profile slope `φ'(ξ_α^-)` at the unique `α`-crossing `ξ_α` when `α < γ`:
controlled by comparing `c` with `critSpeedC31 f D g α γ` and `z γ` with `betaLeft f D g α γ c`. -/
theorem wavefront_left_slope_alpha_lt {f D g z : ℝ → ℝ} {α γ c ξ_α : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hwf : IsWavefront f D g c φ) (hξ_α : φ ξ_α = α)
    (hz : IsFirstOrderRedSolPrime f D g α γ c z)
    (hflux : ∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ) :
    ((c : EReal) < critSpeedC31 f D g α γ → z γ < betaLeft f D g α γ c →
      HasDerivWithinAt φ (g α / charRootAlphaPlus f D g α c) (Iic ξ_α) ξ_α ∧
        Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[<] ξ_α)
          (𝓝 ((g α / charRootAlphaPlus f D g α c : ℝ) : EReal))) ∧
    (((c : EReal) = critSpeedC31 f D g α γ ∨
        ((c : EReal) < critSpeedC31 f D g α γ ∧ z γ = betaLeft f D g α γ c)) →
      Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[<] ξ_α)
        (𝓝 (degenSlopeVal D α (g α / charRootAlphaMinus f D g α c)))) := by
  obtain ⟨_, _, huniq⟩ := existsUnique_eq_alpha_of_wavefront hs hαγ.ne hwf
  have hstrict_gt : ∀ ξ < ξ_α, α < φ ξ := fun ξ hξ ↦
    lt_of_le_of_ne (hξ_α ▸ hwf.antitone hξ.le) fun h ↦
      hξ.ne ((huniq ξ h.symm).trans (huniq ξ_α hξ_α).symm)
  have hsub_mid := Icc_subset_Icc hs.diffusivity.alpha_pos.le hs.reaction.gamma_lt_one.le
  have hh₁ : ContinuousOn (-derivWithin f (Icc 0 1)) (Icc α γ) :=
    (hs.convection.continuousOn_derivWithin.mono hsub_mid).neg
  have hq₁ : ContinuousOn (fun φ ↦ D φ * g φ) (Icc α γ) :=
    (continuousOn_mul_Dg hs).mono hsub_mid
  have hq₁p := Dg_pos_mid_lt hs
  have hq0 : (fun φ ↦ D φ * g φ) α = 0 := by simp [hs.diffusivity.apply_alpha]
  have hq_deriv : HasDerivWithinAt (fun φ ↦ D φ * g φ) (deriv D α * g α) (Ici α) α :=
    (hasDerivAt_Dg_alpha hs).hasDerivWithinAt
  have hz_mid : IsProblem6LeftSol f D g α γ c z := isProblem6LeftSol_iff.mpr
    ⟨hz.1.mono hsub_mid, fun _ h ↦ hz.2.2.1 _ (Or.inl h), hz.2.2.2.2.1,
      fun φ hφ ↦ hz.2.2.2.2.2.2 φ ⟨⟨hs.diffusivity.alpha_pos.trans hφ.1,
        hφ.2.trans hs.reaction.gamma_lt_one⟩, fun h ↦ h.elim hφ.1.ne' hφ.2.ne⟩⟩
  have hw_negSol : ODE.IsSingularFirstOrderNegSol (fun φ ↦ D φ * g φ)
      (-derivWithin f (Icc 0 1)) α γ (-c) (fun φ ↦ -z φ) :=
    (neg_negSol_iff hαγ).mpr ⟨(isProblem6LeftSol_iff.mp hz_mid).1,
      (isProblem6LeftSol_iff.mp hz_mid).2.1, (isProblem6LeftSol_iff.mp hz_mid).2.2.2⟩
  have hzγ_nn : 0 ≤ z γ := by
    have := right_nhdsWithin_Ioo_neBot hαγ
    exact ge_of_tendsto ((hz.1.continuousAt
      (Icc_mem_nhds hs.reaction.gamma_pos hs.reaction.gamma_lt_one)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioo α γ)))
      (eventually_of_mem self_mem_nhdsWithin fun _ hφ ↦ (hz.2.2.1 _ (Or.inl hφ)).le)
  have hgα_neg : g α < 0 := hs.reaction.neg_left ⟨hs.diffusivity.alpha_pos, hαγ⟩
  have hc_le_hα := (nec_bounds hs hαγ.le hwf).2.2.2
  constructor
  · intro hlt hzγ_lt
    have hth_lt : ODE.shootingThreshold (fun φ ↦ D φ * g φ) (-derivWithin f (Icc 0 1)) α γ <
        ((-c : ℝ) : EReal) := (coe_lt_critSpeedC31_iff f D g α γ c).mp hlt
    have hc_lt_hα : c < derivWithin f (Icc 0 1) α := by
      have hle := (ODE.coe_apply_left_le_shootingThreshold hαγ hh₁ hq₁ hq₁p).trans_lt hth_lt
      rw [Pi.neg_apply, EReal.coe_lt_coe_iff] at hle; linarith
    have hz_sub : Tendsto (fun ρ ↦ z ρ / (ρ - α)) (𝓝[>] α)
        (𝓝 (charRootAlphaMinus f D g α c)) := by
      rcases eq_or_lt_of_le hzγ_nn with hzγ_0 | hzγ_pos
      · have heq := ODE.eqOn_rightZeroSol_of_right_zero hh₁ hq₁ hq₁p hw_negSol
          (by simp [← hzγ_0])
        have hlim := (ODE.tendsto_rightZeroSol_div_sub_of_shootingThreshold_lt hαγ hh₁ hq₁ hq₁p
          hq0 hq_deriv hth_lt).neg
        rw [Pi.neg_apply, neg_neg, ← charRootAlphaMinus_eq_charSlopeMinus] at hlim
        refine hlim.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hαγ] with ρ hρ
        have hpt := heq (Ioo_subset_Icc_self hρ)
        dsimp at hpt; rw [← hpt, neg_div, neg_neg]
      · have hs_oo : -z γ ∈ Ioo (ODE.lowerRightNegThreshold (fun φ ↦ D φ * g φ)
            (-derivWithin f (Icc 0 1)) α γ (-c)) 0 :=
          ⟨by rw [betaLeft_apply] at hzγ_lt; linarith, neg_lt_zero.mpr hzγ_pos⟩
        have heq := ODE.eqOn_rightNegSol_of_right_eq hh₁ hq₁ hq₁p hs_oo.2 hw_negSol rfl
        have hlim := (ODE.tendsto_rightNegSol_div_sub_of_gt_lowerRightNegThreshold hαγ hh₁ hq₁
          hq₁p hq0 hq_deriv hth_lt hs_oo).neg
        rw [Pi.neg_apply, neg_neg, ← charRootAlphaMinus_eq_charSlopeMinus] at hlim
        refine hlim.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hαγ] with ρ hρ
        have hpt := heq (Ioo_subset_Icc_self hρ)
        dsimp at hpt; rw [← hpt, neg_div, neg_neg]
    have hlim : Tendsto (fun ρ ↦ ((z ρ / D ρ : ℝ) : EReal)) (𝓝[>] α)
        (𝓝 ((g α / charRootAlphaPlus f D g α c : ℝ) : EReal)) := by
      rcases lt_or_eq_of_le hs.diffusivity.deriv_alpha_nonpos with hd_lt | hd_eq
      · have h2 := ODE.two_mul_sqrt_le_sub_of_shootingThreshold_le hαγ hh₁ hq₁ hq₁p hq0 hq_deriv
          hth_lt.le
        rw [Pi.neg_apply] at h2
        obtain ⟨hm_pos, _, _, hdiv⟩ :=
          charRootAlpha_nodal_pos_and_div (f := f) (c := c) hd_lt hgα_neg (by linarith)
        have h1 := (tendsto_flux_div_D_degenSlopeVal_of_pos hs.diffusivity hm_pos).2 hz_sub
        rwa [degenSlopeVal_of_lt hd_lt, hdiv] at h1
      · have hp_eq : charRootAlphaPlus f D g α c = derivWithin f (Icc 0 1) α - c := by
          rw [charRootAlphaPlus_apply, hd_eq, mul_zero, zero_mul, sub_zero,
            Real.sqrt_sq_eq_abs, abs_of_pos (sub_pos.mpr hc_lt_hα)]; ring
        have hm_eq : charRootAlphaMinus f D g α c = 0 := by
          rw [charRootAlphaMinus_apply, hd_eq, mul_zero, zero_mul, sub_zero,
            Real.sqrt_sq_eq_abs, abs_of_pos (sub_pos.mpr hc_lt_hα)]; ring
        rw [hm_eq] at hz_sub
        rw [hp_eq, tendsto_coe_ereal_iff_nhds]
        exact degen_midBranch_flux_div_D_alpha_lt hs hαγ hd_eq hc_lt_hα hz_mid hz_sub
    have hsl := wavefront_left_slope_of_flux_ratio hs hwf hflux hξ_α hstrict_gt hlim
    exact ⟨tendsto_ereal_slope_nhdsLT_coe_iff.mp hsl, hsl⟩
  · intro hcase
    have hth_le : ODE.shootingThreshold (fun φ ↦ D φ * g φ) (-derivWithin f (Icc 0 1)) α γ ≤
        ((-c : ℝ) : EReal) := by
      rcases hcase with heq | ⟨hlt, _⟩
      · exact (coe_le_critSpeedC31_iff f D g α γ c).mp heq.le
      · exact ((coe_lt_critSpeedC31_iff f D g α γ c).mp hlt).le
    have h2 := ODE.two_mul_sqrt_le_sub_of_shootingThreshold_le hαγ hh₁ hq₁ hq₁p hq0 hq_deriv
      hth_le
    rw [Pi.neg_apply] at h2
    have hdisc := ODE.four_mul_le_sq_sub_of_shootingThreshold_le hαγ hh₁ hq₁ hq₁p hq0 hq_deriv
      hth_le
    rw [Pi.neg_apply, show -c - -derivWithin f (Icc 0 1) α =
      derivWithin f (Icc 0 1) α - c by ring] at hdisc
    rcases eq_or_lt_of_le hc_le_hα with hc_eq | hc_lt
    · have hsq0 : Real.sqrt (deriv D α * g α) = 0 :=
        le_antisymm (by linarith) (Real.sqrt_nonneg _)
      have hd0 : deriv D α = 0 := by
        by_contra hne
        have hd_lt := lt_of_le_of_ne hs.diffusivity.deriv_alpha_nonpos hne
        exact (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg hd_lt hgα_neg)).ne' hsq0
      rw [degenSlopeVal_of_eq_zero hd0]
      exact wavefront_left_slope_of_flux_ratio hs hwf hflux hξ_α hstrict_gt
        (degen_midBranch_atBot_of_eq_h_alpha hs hαγ hd0 hc_eq hz_mid)
    · have hp_pos : 0 < charRootAlphaPlus f D g α c := by
        rw [charRootAlphaPlus_apply]
        linarith [Real.sqrt_nonneg ((derivWithin f (Icc 0 1) α - c) ^ 2 - 4 * deriv D α * g α)]
      have hz_sub : Tendsto (fun ρ ↦ z ρ / (ρ - α)) (𝓝[>] α)
          (𝓝 (charRootAlphaPlus f D g α c)) := by
        rcases hcase with heq_c | ⟨hlt, hzγ_eq⟩
        · have hth_eq : ((-c : ℝ) : EReal) =
              ODE.shootingThreshold (fun φ ↦ D φ * g φ) (-derivWithin f (Icc 0 1)) α γ := by
            have hneg := congrArg Neg.neg heq_c
            rw [critSpeedC31_apply, neg_neg, ← EReal.coe_neg] at hneg
            exact hneg
          have hζ_lim := (ODE.tendsto_rightZeroSol_div_sub_of_eq_shootingThreshold hαγ hh₁ hq₁ hq₁p
            hq0 hq_deriv hth_eq).neg
          rw [Pi.neg_apply, neg_neg, ← charRootAlphaPlus_eq_charSlopePlus] at hζ_lim
          have hw_le_ζ : ∀ ρ ∈ Icc α γ, -z ρ ≤
              ODE.rightZeroSol (fun φ ↦ D φ * g φ) (-derivWithin f (Icc 0 1)) α γ (-c) ρ :=
            ODE.le_on_Icc_of_right_le hw_negSol
              (ODE.isSingularFirstOrderNegSol_rightZeroSol hαγ hh₁ hq₁ hq₁p (-c))
              le_rfl (fun _ h ↦ (hq₁p _ h).le) (by simp [hzγ_nn])
          refine tendsto_order.2 ⟨fun l hl ↦ ?_,
            fun r hr ↦ midBranch_eventually_div_sub_lt_charRootAlphaPlus hs hαγ
              (by linarith) hz_mid hr⟩
          filter_upwards [hζ_lim.eventually (Ioi_mem_nhds hl), Ioo_mem_nhdsGT hαγ] with ρ hgt hρ
          have hle_ρ := div_le_div_of_nonneg_right
            (neg_le_neg (hw_le_ζ ρ (Ioo_subset_Icc_self hρ))) (sub_pos.mpr hρ.1).le
          rw [neg_neg, neg_div] at hle_ρ
          exact hgt.trans_le hle_ρ
        · have hth_lt : ODE.shootingThreshold (fun φ ↦ D φ * g φ)
              (-derivWithin f (Icc 0 1)) α γ < ((-c : ℝ) : EReal) :=
            (coe_lt_critSpeedC31_iff f D g α γ c).mp hlt
          have hβ_neg := ODE.lowerRightNegThreshold_neg hαγ hh₁ hq₁ hq₁p hth_lt
          have heq := ODE.eqOn_rightNegSol_of_right_eq hh₁ hq₁ hq₁p hβ_neg hw_negSol
            (by simp [hzγ_eq, betaLeft_apply])
          have hlim := (ODE.tendsto_rightNegSol_div_sub_at_lowerRightNegThreshold hαγ hh₁ hq₁ hq₁p
            hq0 hq_deriv hth_lt).neg
          rw [Pi.neg_apply, neg_neg, ← charRootAlphaPlus_eq_charSlopePlus] at hlim
          refine hlim.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hαγ] with ρ hρ
          have hpt := heq (Ioo_subset_Icc_self hρ)
          dsimp at hpt; rw [← hpt, neg_div, neg_neg]
      have hlim := (tendsto_flux_div_D_degenSlopeVal_of_pos (z := z) hs.diffusivity hp_pos).2 hz_sub
      have hval_eq : degenSlopeVal D α (charRootAlphaPlus f D g α c / deriv D α) =
          degenSlopeVal D α (g α / charRootAlphaMinus f D g α c) := by
        rcases lt_or_eq_of_le hs.diffusivity.deriv_alpha_nonpos with hd_lt | hd_eq
        · obtain ⟨_, _, hdiv, _⟩ :=
            charRootAlpha_nodal_pos_and_div (f := f) (c := c) hd_lt hgα_neg (by linarith)
          rw [degenSlopeVal_of_lt hd_lt, degenSlopeVal_of_lt hd_lt, hdiv]
        · rw [degenSlopeVal_of_eq_zero hd_eq, degenSlopeVal_of_eq_zero hd_eq]
      rw [hval_eq] at hlim
      exact wavefront_left_slope_of_flux_ratio hs hwf hflux hξ_α hstrict_gt hlim

/-- **Proposition A.1 `(c)` (repaired, ``, `L1930–1949`)**:
full classification of one-sided slopes at the unique `α`-crossing `ξ_α` of a wavefront `φ` when
`α < γ`, accounting for both the right/left branch orientation (`ξ → ξ_α^+` corresponds to
`φ → α^-` controlled by `critSpeedC11`; `ξ → ξ_α^-` corresponds to `φ → α^+` controlled by
`critSpeedC31`) and the extremal branch `z γ = betaLeft f D g α γ c` when `c < critSpeedC31`. -/
theorem prop_reg_alpha_lt {f D g z : ℝ → ℝ} {α γ c : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α < γ)
    (hwf : IsWavefront f D g c φ) (hz : IsFirstOrderRedSolPrime f D g α γ c z)
    (hflux : ∀ ξ : ℝ, D (φ ξ) ≠ 0 → z (φ ξ) = D (φ ξ) * deriv φ ξ) :
    (∃! ξ_α : ℝ, φ ξ_α = α) ∧
      ∀ ξ_α : ℝ, φ ξ_α = α →
        ((c : EReal) < min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ) →
          (z γ < betaLeft f D g α γ c →
            HasDerivAt φ (g α / charRootAlphaPlus f D g α c) ξ_α) ∧
          (z γ = betaLeft f D g α γ c →
            Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[>] ξ_α)
              (𝓝 ((g α / charRootAlphaPlus f D g α c : ℝ) : EReal)) ∧
            Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[<] ξ_α)
              (𝓝 (degenSlopeVal D α (g α / charRootAlphaMinus f D g α c))) ∧
            degenSlopeVal D α (g α / charRootAlphaMinus f D g α c) <
              ((g α / charRootAlphaPlus f D g α c : ℝ) : EReal) ∧
            IsSharpTWAt f D g {ξ : ℝ | φ ξ ∈ Ioo (0 : ℝ) 1} c φ α)) ∧
        ((c : EReal) = critSpeedC11 f D g α γ ∧ (c : EReal) = critSpeedC31 f D g α γ →
          Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[>] ξ_α)
            (𝓝 (degenSlopeVal D α (g α / charRootAlphaMinus f D g α c))) ∧
          Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[<] ξ_α)
            (𝓝 (degenSlopeVal D α (g α / charRootAlphaMinus f D g α c)))) ∧
        ((c : EReal) = critSpeedC11 f D g α γ ∧
          critSpeedC11 f D g α γ < critSpeedC31 f D g α γ →
          (z γ < betaLeft f D g α γ c →
            Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[<] ξ_α)
              (𝓝 ((g α / charRootAlphaPlus f D g α c : ℝ) : EReal)) ∧
            Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[>] ξ_α)
              (𝓝 (degenSlopeVal D α (g α / charRootAlphaMinus f D g α c))) ∧
            degenSlopeVal D α (g α / charRootAlphaMinus f D g α c) <
              ((g α / charRootAlphaPlus f D g α c : ℝ) : EReal) ∧
            IsSharpTWAt f D g {ξ : ℝ | φ ξ ∈ Ioo (0 : ℝ) 1} c φ α) ∧
          (z γ = betaLeft f D g α γ c →
            Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[>] ξ_α)
              (𝓝 (degenSlopeVal D α (g α / charRootAlphaMinus f D g α c))) ∧
            Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[<] ξ_α)
              (𝓝 (degenSlopeVal D α (g α / charRootAlphaMinus f D g α c))))) ∧
        ((c : EReal) = critSpeedC31 f D g α γ ∧
          critSpeedC31 f D g α γ < critSpeedC11 f D g α γ →
          Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[>] ξ_α)
            (𝓝 ((g α / charRootAlphaPlus f D g α c : ℝ) : EReal)) ∧
          Tendsto (fun ξ ↦ (((φ ξ - φ ξ_α) / (ξ - ξ_α) : ℝ) : EReal)) (𝓝[<] ξ_α)
            (𝓝 (degenSlopeVal D α (g α / charRootAlphaMinus f D g α c))) ∧
          degenSlopeVal D α (g α / charRootAlphaMinus f D g α c) <
            ((g α / charRootAlphaPlus f D g α c : ℝ) : EReal) ∧
          IsSharpTWAt f D g {ξ : ℝ | φ ξ ∈ Ioo (0 : ℝ) 1} c φ α) := by
  refine ⟨existsUnique_eq_alpha_of_wavefront hs hαγ.ne hwf, fun ξ_α hξ_α ↦ ?_⟩
  obtain ⟨hR_lt, hR_eq⟩ := wavefront_right_slope_alpha_lt hs hαγ hwf hξ_α
  obtain ⟨hL_lt, hL_eq⟩ := wavefront_left_slope_alpha_lt hs hαγ hwf hξ_α hz hflux
  have hgα_neg : g α < 0 := hs.reaction.neg_left ⟨hs.diffusivity.alpha_pos, hαγ⟩
  have hc_le_hα := (nec_bounds hs hαγ.le hwf).2.2.2
  have hdisc_of_lt31 : (c : EReal) < critSpeedC31 f D g α γ →
      4 * deriv D α * g α < (derivWithin f (Icc 0 1) α - c) ^ 2 := fun hlt ↦ by
    have hsub_mid := Icc_subset_Icc hs.diffusivity.alpha_pos.le hs.reaction.gamma_lt_one.le
    have h := four_mul_lt_sq_of_shootingThreshold_lt hαγ
      (hs.convection.continuousOn_derivWithin.mono hsub_mid).neg
      ((continuousOn_mul_Dg hs).mono hsub_mid) (Dg_pos_mid_lt hs)
      (by simp [hs.diffusivity.apply_alpha]) (hasDerivAt_Dg_alpha hs).hasDerivWithinAt
      ((coe_lt_critSpeedC31_iff f D g α γ c).mp hlt)
    rw [Pi.neg_apply, show -c - -derivWithin f (Icc 0 1) α =
      derivWithin f (Icc 0 1) α - c by ring] at h
    linarith
  have hdisc_of_lt11 : (c : EReal) < critSpeedC11 f D g α γ →
      4 * deriv D α * g α < (derivWithin f (Icc 0 1) α - c) ^ 2 := fun hlt ↦ by
    obtain ⟨h1α, hhL, hqL, hqLp⟩ := leftBranchData hs hαγ.le
    have hth_lt : ODE.shootingThreshold (negReflFun fun φ ↦ D φ * g φ)
        (negReflFun (derivWithin f (Icc 0 1))) (1 - α) 1 < ((-c : ℝ) : EReal) := by
      rw [critSpeedC11_apply, max_reflPt_of_le hαγ.le,
        show (c : EReal) = -((-c : ℝ) : EReal) by simp, EReal.neg_lt_neg_iff] at hlt
      exact hlt
    have hq_deriv : HasDerivWithinAt (negReflFun fun φ ↦ D φ * g φ)
        (deriv D α * g α) (Ici (1 - α)) (1 - α) :=
      (((hasDerivAt_Dg_alpha hs).comp_of_eq (1 - α) ((hasDerivAt_id' (1 - α)).const_sub 1)
        (sub_sub_cancel 1 α).symm).neg.congr_deriv (by ring)).hasDerivWithinAt.congr
        (fun _ _ ↦ by simp [negReflFun_apply]) (by simp [negReflFun_apply])
    have h := four_mul_lt_sq_of_shootingThreshold_lt h1α hhL hqL hqLp
      (by simp [negReflFun_apply, hs.diffusivity.apply_alpha]) hq_deriv hth_lt
    rw [negReflFun_apply, sub_sub_cancel, show -c - -derivWithin f (Icc 0 1) α =
      derivWithin f (Icc 0 1) α - c by ring] at h
    linarith
  refine ⟨fun hlt_min ↦ ?_, fun ⟨he1, he2⟩ ↦ ⟨hR_eq he1, hL_eq (Or.inl he2)⟩,
    fun ⟨he1, hlt31⟩ ↦ ?_, fun ⟨he2, hlt11⟩ ↦ ?_⟩
  · have hc11 := hlt_min.trans_le (min_le_left _ _)
    have hc31 := hlt_min.trans_le (min_le_right _ _)
    refine ⟨fun hz_lt ↦ tendsto_ereal_slopes_coe_iff_hasDerivAt.mp
      ⟨(hR_lt hc11).2, (hL_lt hc31 hz_lt).2⟩, fun hz_eq ↦ ?_⟩
    have hR := (hR_lt hc11).2
    have hL := hL_eq (Or.inr ⟨hc31, hz_eq⟩)
    have hsep := degenSlopeVal_lt_coe_div_charRootAlphaPlus hs.diffusivity.deriv_alpha_nonpos
      hgα_neg (sub_nonneg.mpr hc_le_hα) (hdisc_of_lt31 hc31)
    exact ⟨hR, hL, hsep, (isSharpTWAt_of_not_differentiableAt_alpha hs hαγ.ne hwf hξ_α
      (not_differentiableAt_of_ereal_slopes_ne hR hL hsep.ne')).1⟩
  · have hc31 : (c : EReal) < critSpeedC31 f D g α γ := he1 ▸ hlt31
    refine ⟨fun hz_lt ↦ ?_, fun hz_eq ↦ ⟨hR_eq he1, hL_eq (Or.inr ⟨hc31, hz_eq⟩)⟩⟩
    have hR := hR_eq he1
    have hL := (hL_lt hc31 hz_lt).2
    have hsep := degenSlopeVal_lt_coe_div_charRootAlphaPlus hs.diffusivity.deriv_alpha_nonpos
      hgα_neg (sub_nonneg.mpr hc_le_hα) (hdisc_of_lt31 hc31)
    exact ⟨hL, hR, hsep, (isSharpTWAt_of_not_differentiableAt_alpha hs hαγ.ne hwf hξ_α
      (not_differentiableAt_of_ereal_slopes_ne hR hL hsep.ne)).1⟩
  · have hc11 : (c : EReal) < critSpeedC11 f D g α γ := he2 ▸ hlt11
    have hR := (hR_lt hc11).2
    have hL := hL_eq (Or.inl he2)
    have hsep := degenSlopeVal_lt_coe_div_charRootAlphaPlus hs.diffusivity.deriv_alpha_nonpos
      hgα_neg (sub_nonneg.mpr hc_le_hα) (hdisc_of_lt11 hc11)
    exact ⟨hR, hL, hsep, (isSharpTWAt_of_not_differentiableAt_alpha hs hαγ.ne hwf hξ_α
      (not_differentiableAt_of_ereal_slopes_ne hR hL hsep.ne')).1⟩

end CaseAlphaLtGamma

end Papers.arxiv_2107_10530

end
