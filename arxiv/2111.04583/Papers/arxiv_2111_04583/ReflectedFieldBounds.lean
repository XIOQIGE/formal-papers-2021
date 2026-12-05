module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Woo Jang, Robert M. Strain, Tak Kwong
   Wong, "Magnetic confinement for the 2D axisymmetric relativistic Vlasov-Maxwell system in an
   annulus", arXiv:2111.04583, https://arxiv.org/abs/2111.04583, DOI:
   https://doi.org/10.3934/krm.2021039. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04583.ReflectedEnergyBounds
public import TauCeti.Analysis.ODE.Gronwall.Interior

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz

/-!
# A Priori $L^\infty$ Field Estimates via Grönwall's Inequality

This module formalizes Proposition 2.7 (`\label{aprioriestimatesEB}`), the pre-Grönwall integral
inequality (`\eqref{Bestimate}`), and the combined Euclidean electric-magnetic field amplitude
estimate from Section 2.2 of Jang, Strain, and Wong (`arXiv:2111.04583`) under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2111.04583».supNormIcc_B_le_integral_bound`:
  key pre-Grönwall integral inequality (`\eqref{Bestimate}`) for
  $\|B(s)\|_{L^\infty([r_1, r_2])}$ and $\|E_\theta(s)\|_{L^\infty([r_1, r_2])}$ on
  $0 \le s \le t \le T$.
- `Papers.«arxiv-2111.04583».abs_Eθ_and_B_le`:
  Proposition 2.7 (`\label{aprioriestimatesEB}`), exponential Grönwall $L^\infty$ a priori
  estimates for $|B(s, r)|$ and $|E_\theta(s, r)|$.
- `Papers.«arxiv-2111.04583».norm_electric_and_mag_le_totalFieldAmp`:
  combined a priori $L^\infty$ bound for $\sqrt{E_r(s, r)^2 + E_\theta(s, r)^2}$ and
  $|B(s, r)|$ in terms of `totalFieldAmp` and `fieldGrowthRate`.

## Source correspondence

- Source file: `mainNoColors.tex` (`arXiv:2111.04583`).
- `\eqref{Bestimate}`: `supNormIcc_B_le_integral_bound`.
- `\label{aprioriestimatesEB}`: `abs_Eθ_and_B_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_04583

open Filter Function MeasureTheory Metric Real Set Topology
open scoped BigOperators ContDiff

/-! ### 1. Factored remainder and characteristic-sum helpers -/

private theorem remainder_single_bound {r₁ r₂ T s u : ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hvlasov : IsVlasovSolutionOn r₁ r₂ T Bext f Er Eθ B)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hnonneg : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p)
    (hsupp : ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    (hbdry : ∀ t ∈ Icc 0 T, ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0)
    (hbdry_Eθ : ∀ t ∈ Icc 0 T, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂)
    (hs : s ∈ Icc 0 T) (he_cont0 : ContinuousOn (fun r' ↦ r' * localEnergyDensity f Er Eθ B 0 r')
      (Icc r₁ r₂))
    (hEb1_s : ContinuousOn (fun τ ↦ Eb τ r₁) (Icc 0 s))
    (hEb2_s : ContinuousOn (fun τ ↦ Eb τ r₂) (Icc 0 s))
    (hB1 : ContinuousOn (fun τ ↦ B τ r₁) (Icc 0 T))
    (hB2 : ContinuousOn (fun τ ↦ B τ r₂) (Icc 0 T))
    (hg_f : ContinuousOn (fun τ ↦ |Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|) (Icc 0 s))
    (hu_nn : 0 ≤ u) (hu_s : u ≤ s) (hu_L : u ≤ r₂ - r₁) :
    let E₀_int := ∫ r' in r₁..r₂, r' * localEnergyDensity f Er Eθ B 0 r'
    let Fb := ∫ τ in (0 : ℝ)..s, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|)
    let U := E₀_int + 2 * r₂ * Fb
    (∫ τ in (0 : ℝ)..u, (r₁ + u - τ) * |angularCurrent f τ (r₁ + u - τ)|) ≤ U ∧
    (∫ τ in (0 : ℝ)..u, (r₂ - u + τ) * |angularCurrent f τ (r₂ - u + τ)|) ≤ U := by
  dsimp only
  set E₀_int := ∫ r' in r₁..r₂, r' * localEnergyDensity f Er Eθ B 0 r'
  set Fb := ∫ τ in (0 : ℝ)..s, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|)
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hFb_nn : 0 ≤ Fb := intervalIntegral.integral_nonneg hs.1 fun τ _ ↦ by positivity
  obtain ⟨hL_tri, hR_tri⟩ := remainder_triangle_bounds hr₁ hr hT hvlasov hmaxwell hnonneg
    hsupp hbdry hbdry_Eθ hs hu_nn hu_s hu_L
  have he1 : (∫ r' in r₁..(r₁ + u), r' * localEnergyDensity f Er Eθ B 0 r') ≤ E₀_int := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (a := r₁) (b := r₁ + u) (c := r₂)
      ((he_cont0.mono (Icc_subset_Icc le_rfl (by linarith only [hu_L]))).intervalIntegrable_of_Icc
        (μ := volume) (by linarith only [hu_nn]))
      ((he_cont0.mono
        (Icc_subset_Icc (by linarith only [hu_nn]) le_rfl)).intervalIntegrable_of_Icc
        (μ := volume) (by linarith only [hu_L]))
    have hnn : (0 : ℝ) ≤ ∫ r' in (r₁ + u)..r₂, r' * localEnergyDensity f Er Eθ B 0 r' :=
      intervalIntegral.integral_nonneg (μ := volume) (by linarith only [hu_L])
        fun r' (hr' : r' ∈ Icc (r₁ + u) r₂) ↦
          mul_nonneg (by linarith only [hr₁, hr'.1, hu_nn])
            (localEnergyDensity_nonneg (Er := Er) (Eθ := Eθ) (B := B)
              (hnonneg 0 ⟨le_rfl, hT.le⟩ r' ⟨by linarith only [hr'.1, hu_nn], hr'.2⟩))
    dsimp only [E₀_int]; linarith only [hadj, hnn]
  have he2 : (∫ r' in (r₂ - u)..r₂, r' * localEnergyDensity f Er Eθ B 0 r') ≤ E₀_int := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (a := r₁) (b := r₂ - u) (c := r₂)
      ((he_cont0.mono
        (Icc_subset_Icc le_rfl (by linarith only [hu_nn]))).intervalIntegrable_of_Icc
        (μ := volume) (by linarith only [hu_L]))
      ((he_cont0.mono (Icc_subset_Icc (by linarith only [hu_L]) le_rfl)).intervalIntegrable_of_Icc
        (μ := volume) (by linarith only [hu_nn]))
    have hnn : (0 : ℝ) ≤ ∫ r' in r₁..(r₂ - u), r' * localEnergyDensity f Er Eθ B 0 r' :=
      intervalIntegral.integral_nonneg (μ := volume) (by linarith only [hu_L])
        fun r' (hr' : r' ∈ Icc r₁ (r₂ - u)) ↦
          mul_nonneg (hr₁.le.trans hr'.1)
            (localEnergyDensity_nonneg (Er := Er) (Eθ := Eθ) (B := B)
              (hnonneg 0 ⟨le_rfl, hT.le⟩ r' ⟨hr'.1, by linarith only [hr'.2, hu_nn]⟩))
    dsimp only [E₀_int]; linarith only [hadj, hnn]
  have hf_u : (∫ τ in (0 : ℝ)..u, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|)) ≤ Fb := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hg_f.mono (Icc_subset_Icc le_rfl hu_s)).intervalIntegrable_of_Icc (μ := volume) hu_nn)
      ((hg_f.mono (Icc_subset_Icc hu_nn le_rfl)).intervalIntegrable_of_Icc (μ := volume) hu_s)
    have hnn : (0 : ℝ) ≤ ∫ τ in u..s, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|) :=
      intervalIntegral.integral_nonneg (μ := volume) hu_s fun τ (_ : τ ∈ Icc u s) ↦
        show 0 ≤ |Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂| by positivity
    dsimp only [Fb]; linarith only [hadj, hnn]
  have hf1 : (∫ τ in (0 : ℝ)..u, |Eb τ r₁| * |B τ r₁|) ≤ Fb :=
    (intervalIntegral.integral_mono_on hu_nn
      (((hEb1_s.abs.fun_mul (hB1.mono (Icc_subset_Icc le_rfl hs.2)).abs).mono
        (Icc_subset_Icc le_rfl hu_s)).intervalIntegrable_of_Icc (μ := volume) hu_nn)
      ((hg_f.mono (Icc_subset_Icc le_rfl hu_s)).intervalIntegrable_of_Icc (μ := volume) hu_nn)
      fun τ _ ↦ by linarith [mul_nonneg (abs_nonneg (Eb τ r₂)) (abs_nonneg (B τ r₂))]).trans hf_u
  have hf2 : (∫ τ in (0 : ℝ)..u, |Eb τ r₂| * |B τ r₂|) ≤ Fb :=
    (intervalIntegral.integral_mono_on hu_nn
      (((hEb2_s.abs.fun_mul (hB2.mono (Icc_subset_Icc le_rfl hs.2)).abs).mono
        (Icc_subset_Icc le_rfl hu_s)).intervalIntegrable_of_Icc (μ := volume) hu_nn)
      ((hg_f.mono (Icc_subset_Icc le_rfl hu_s)).intervalIntegrable_of_Icc (μ := volume) hu_nn)
      fun τ _ ↦ by linarith [mul_nonneg (abs_nonneg (Eb τ r₁)) (abs_nonneg (B τ r₁))]).trans hf_u
  have hrf1 := mul_le_mul_of_nonneg_left hf1 hr₂.le
  have hrf2 := mul_le_mul_of_nonneg_left hf2 hr₂.le
  have hrFb : 0 ≤ r₂ * Fb := mul_nonneg hr₂.le hFb_nn
  exact ⟨by linarith only [hL_tri, he1, hrf1, hrFb], by linarith only [hR_tri, he2, hrf2, hrFb]⟩

private theorem remainder_pair_bound {r₁ r₂ T s u₁ u₂ : ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hvlasov : IsVlasovSolutionOn r₁ r₂ T Bext f Er Eθ B)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hnonneg : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p)
    (hsupp : ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    (hbdry : ∀ t ∈ Icc 0 T, ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0)
    (hbdry_Eθ : ∀ t ∈ Icc 0 T, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂)
    (hs : s ∈ Icc 0 T) (he_cont0 : ContinuousOn (fun r' ↦ r' * localEnergyDensity f Er Eθ B 0 r')
      (Icc r₁ r₂))
    (hEb1_s : ContinuousOn (fun τ ↦ Eb τ r₁) (Icc 0 s))
    (hEb2_s : ContinuousOn (fun τ ↦ Eb τ r₂) (Icc 0 s))
    (hB1 : ContinuousOn (fun τ ↦ B τ r₁) (Icc 0 T))
    (hB2 : ContinuousOn (fun τ ↦ B τ r₂) (Icc 0 T))
    (hu₁_nn : 0 ≤ u₁) (hu₁_s : u₁ ≤ s) (hu₂_nn : 0 ≤ u₂) (hu₂_s : u₂ ≤ s)
    (hu_sum : u₁ + u₂ ≤ r₂ - r₁) :
    let E₀_int := ∫ r' in r₁..r₂, r' * localEnergyDensity f Er Eθ B 0 r'
    let Fb := ∫ τ in (0 : ℝ)..s, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|)
    let U := E₀_int + 2 * r₂ * Fb
    (∫ τ in (0 : ℝ)..u₁, (r₁ + u₁ - τ) * |angularCurrent f τ (r₁ + u₁ - τ)|) +
      (∫ τ in (0 : ℝ)..u₂, (r₂ - u₂ + τ) * |angularCurrent f τ (r₂ - u₂ + τ)|) ≤ U := by
  dsimp only
  set E₀_int := ∫ r' in r₁..r₂, r' * localEnergyDensity f Er Eθ B 0 r'
  set Fb := ∫ τ in (0 : ℝ)..s, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|)
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hFb_nn : 0 ≤ Fb := intervalIntegral.integral_nonneg hs.1 fun τ _ ↦ by positivity
  set f1u := ∫ τ in (0 : ℝ)..u₁, |Eb τ r₁| * |B τ r₁|
  set f2u := ∫ τ in (0 : ℝ)..u₂, |Eb τ r₂| * |B τ r₂|
  set f1s := ∫ τ in (0 : ℝ)..s, |Eb τ r₁| * |B τ r₁|
  set f2s := ∫ τ in (0 : ℝ)..s, |Eb τ r₂| * |B τ r₂|
  have hb1 := (remainder_triangle_bounds hr₁ hr hT hvlasov hmaxwell hnonneg hsupp hbdry
    hbdry_Eθ hs hu₁_nn hu₁_s (by linarith only [hu₂_nn, hu_sum])).1
  have hb2 := (remainder_triangle_bounds hr₁ hr hT hvlasov hmaxwell hnonneg hsupp hbdry
    hbdry_Eθ hs hu₂_nn hu₂_s (by linarith only [hu₁_nn, hu_sum])).2
  have he_sum : (∫ r' in r₁..(r₁ + u₁), r' * localEnergyDensity f Er Eθ B 0 r') +
      (∫ r' in (r₂ - u₂)..r₂, r' * localEnergyDensity f Er Eθ B 0 r') ≤ E₀_int := by
    have ha1 := intervalIntegral.integral_add_adjacent_intervals
      ((he_cont0.mono
        (Icc_subset_Icc le_rfl (by linarith only [hu₂_nn, hu_sum]))).intervalIntegrable_of_Icc
        (μ := volume) (by linarith only [hu₁_nn]))
      ((he_cont0.mono (Icc_subset_Icc (by linarith only [hu₁_nn])
        (by linarith only [hu₂_nn]))).intervalIntegrable_of_Icc
        (μ := volume) (by linarith only [hu_sum] : r₁ + u₁ ≤ r₂ - u₂))
    have ha2 := intervalIntegral.integral_add_adjacent_intervals
      ((he_cont0.mono
        (Icc_subset_Icc le_rfl (by linarith only [hu₂_nn]))).intervalIntegrable_of_Icc
        (μ := volume) (by linarith only [hu₁_nn, hu_sum] : r₁ ≤ r₂ - u₂))
      ((he_cont0.mono
        (Icc_subset_Icc (by linarith only [hu₁_nn, hu_sum]) le_rfl)).intervalIntegrable_of_Icc
        (μ := volume) (by linarith only [hu₂_nn]))
    have hmid : (0 : ℝ) ≤ ∫ r' in (r₁ + u₁)..(r₂ - u₂), r' * localEnergyDensity f Er Eθ B 0 r' :=
      intervalIntegral.integral_nonneg (μ := volume) (by linarith only [hu_sum])
        fun r' (hr' : r' ∈ Icc (r₁ + u₁) (r₂ - u₂)) ↦
          mul_nonneg (by linarith only [hr₁, hr'.1, hu₁_nn])
            (localEnergyDensity_nonneg (Er := Er) (Eθ := Eθ) (B := B)
              (hnonneg 0 ⟨le_rfl, hT.le⟩ r'
                ⟨by linarith only [hr'.1, hu₁_nn], by linarith only [hr'.2, hu₂_nn]⟩))
    dsimp only [E₀_int]; linarith only [ha1, ha2, hmid]
  have hf1 : f1u ≤ f1s := by
    have hc1 := hEb1_s.abs.fun_mul (hB1.mono (Icc_subset_Icc le_rfl hs.2)).abs
    have ha := intervalIntegral.integral_add_adjacent_intervals
      ((hc1.mono (Icc_subset_Icc le_rfl hu₁_s)).intervalIntegrable_of_Icc (μ := volume) hu₁_nn)
      ((hc1.mono (Icc_subset_Icc hu₁_nn le_rfl)).intervalIntegrable_of_Icc (μ := volume) hu₁_s)
    have hnn : (0 : ℝ) ≤ ∫ τ in u₁..s, |Eb τ r₁| * |B τ r₁| :=
      intervalIntegral.integral_nonneg (μ := volume) hu₁_s fun τ _ ↦
        mul_nonneg (abs_nonneg (Eb τ r₁)) (abs_nonneg (B τ r₁))
    dsimp only [f1u, f1s]; linarith only [ha, hnn]
  have hf2 : f2u ≤ f2s := by
    have hc2 := hEb2_s.abs.fun_mul (hB2.mono (Icc_subset_Icc le_rfl hs.2)).abs
    have ha := intervalIntegral.integral_add_adjacent_intervals
      ((hc2.mono (Icc_subset_Icc le_rfl hu₂_s)).intervalIntegrable_of_Icc (μ := volume) hu₂_nn)
      ((hc2.mono (Icc_subset_Icc hu₂_nn le_rfl)).intervalIntegrable_of_Icc (μ := volume) hu₂_s)
    have hnn : (0 : ℝ) ≤ ∫ τ in u₂..s, |Eb τ r₂| * |B τ r₂| :=
      intervalIntegral.integral_nonneg (μ := volume) hu₂_s fun τ _ ↦
        mul_nonneg (abs_nonneg (Eb τ r₂)) (abs_nonneg (B τ r₂))
    dsimp only [f2u, f2s]; linarith only [ha, hnn]
  have hf_add : f1s + f2s = Fb :=
    (intervalIntegral.integral_add
      ((hEb1_s.abs.fun_mul (hB1.mono (Icc_subset_Icc le_rfl hs.2)).abs).intervalIntegrable_of_Icc
        (μ := volume) hs.1)
      ((hEb2_s.abs.fun_mul (hB2.mono (Icc_subset_Icc le_rfl hs.2)).abs).intervalIntegrable_of_Icc
        (μ := volume) hs.1)).symm
  have hrf : r₂ * (f1u + f2u) ≤ r₂ * Fb :=
    mul_le_mul_of_nonneg_left (by linarith only [hf1, hf2, hf_add]) hr₂.le
  have hrFb : 0 ≤ r₂ * Fb := mul_nonneg hr₂.le hFb_nn
  linarith only [hb1, hb2, he_sum, hrf, hrFb]

private theorem abs_charPlus_apex_sum_le {r₁ r₂ T s r : ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hvlasov : IsVlasovSolutionOn r₁ r₂ T Bext f Er Eθ B)
    (hmaxwell : IsMaxwellSolutionOn r₁ r₂ T f Er Eθ B)
    (hEθ₀ : ∀ r ∈ Icc r₁ r₂, Eθ 0 r = Eθ₀ r) (hB₀ : ∀ r ∈ Icc r₁ r₂, B 0 r = B₀ r)
    (hbdry_Eθ : ∀ t ∈ Icc 0 T, Eθ t r₁ = Eb t r₁ ∧ Eθ t r₂ = Eb t r₂)
    (hnonneg : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p)
    (hsupp : ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    (hbdry : ∀ t ∈ Icc 0 T, ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0)
    (hs : s ∈ Icc 0 T) (hr_m : r ∈ Icc r₁ r₂)
    (hEθ₀_cont : ContinuousOn Eθ₀ (Icc r₁ r₂)) (hB₀_cont : ContinuousOn B₀ (Icc r₁ r₂))
    (he_cont0 : ContinuousOn (fun r' ↦ r' * localEnergyDensity f Er Eθ B 0 r') (Icc r₁ r₂))
    (hEb1_s : ContinuousOn (fun τ ↦ Eb τ r₁) (Icc 0 s))
    (hEb2_s : ContinuousOn (fun τ ↦ Eb τ r₂) (Icc 0 s))
    (hB1 : ContinuousOn (fun τ ↦ B τ r₁) (Icc 0 T))
    (hB2 : ContinuousOn (fun τ ↦ B τ r₂) (Icc 0 T))
    (hg_f : ContinuousOn (fun τ ↦ |Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|) (Icc 0 s))
    (hN_pos : 1 ≤ ⌈s / (r₂ - r₁)⌉₊) (hs_le_NL : s ≤ (⌈s / (r₂ - r₁)⌉₊ : ℝ) * (r₂ - r₁)) :
    let t₁ := charHitTimeLeft r₁ s r
    let t₂ := charHitTimeRight r₂ s r
    let N : ℕ := ⌈s / (r₂ - r₁)⌉₊
    let U := (∫ r' in r₁..r₂, r' * localEnergyDensity f Er Eθ B 0 r') +
      2 * r₂ * ∫ τ in (0 : ℝ)..s, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|)
    |charPlus Eθ B t₁ (r - s + t₁)| + |charPlus Eθ B t₂ (r + s - t₂)| ≤
      2 * r₂ * (supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂) +
        (8 * (N : ℝ) + 2) * r₂ * boundarySupNorm r₁ r₂ Eb s +
        (2 * (N : ℝ) - 1) * U +
        (∫ τ in (0 : ℝ)..t₁, supNormIcc (fun r' ↦ B τ r') r₁ r₂) +
        ∫ τ in (0 : ℝ)..t₂, supNormIcc (fun r' ↦ B τ r') r₁ r₂ := by
  dsimp only
  set t₁ : ℝ := charHitTimeLeft r₁ s r
  set t₂ : ℝ := charHitTimeRight r₂ s r
  set N : ℕ := ⌈s / (r₂ - r₁)⌉₊
  set E₀_int := ∫ r' in r₁..r₂, r' * localEnergyDensity f Er Eθ B 0 r'
  set Fb := ∫ τ in (0 : ℝ)..s, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|)
  set U := E₀_int + 2 * r₂ * Fb
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hL : 0 < r₂ - r₁ := sub_pos.mpr hr
  have hbn_nn := boundarySupNorm_nonneg r₁ r₂ Eb hs.1
  have hE₀_nn : 0 ≤ E₀_int := intervalIntegral.integral_nonneg hr.le fun r' hr' ↦
    mul_nonneg (hr₁.le.trans hr'.1) (localEnergyDensity_nonneg (hnonneg 0 ⟨le_rfl, hT.le⟩ r' hr'))
  have hFb_nn : 0 ≤ Fb := intervalIntegral.integral_nonneg hs.1 fun τ _ ↦ by positivity
  have hU_nn : 0 ≤ U := by dsimp only [U]; positivity
  have ht₁_m : t₁ ∈ Icc 0 s := charHitTimeLeft_mem_Icc hs.1 hr_m.1
  have ht₂_m : t₂ ∈ Icc 0 s := charHitTimeRight_mem_Icc hs.1 hr_m.2
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
  have hsingle1 : |charPlus Eθ B t₁ (r - s + t₁)| ≤
      r₂ * (supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂) +
        2 * r₂ * ((N : ℝ) + 1) * boundarySupNorm r₁ r₂ Eb s +
        (N : ℝ) * U + ∫ τ in (0 : ℝ)..t₁, supNormIcc (fun r' ↦ B τ r') r₁ r₂ := by
    rcases eq_or_lt_of_le ht₁_m.1 with ht₁0 | ht₁_pos
    · have hm1 : r - s + 0 ∈ Icc r₁ r₂ := by
        rw [ht₁0]; exact radius_along_left_mem_Icc hr_m ⟨le_rfl, ht₁_m.2⟩
      have h0 := (abs_char_initial_le hr₁ hEθ₀ hB₀ hEθ₀_cont hB₀_cont hm1).1
      have h0' : |charPlus Eθ B t₁ (r - s + t₁)| ≤
          r₂ * (supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂) := by
        simpa only [← ht₁0] using h0
      have hint0 : (∫ τ in (0 : ℝ)..t₁, supNormIcc (fun r' ↦ B τ r') r₁ r₂) = 0 := by
        rw [← ht₁0, intervalIntegral.integral_same]
      have h1 : 0 ≤ 2 * r₂ * ((N : ℝ) + 1) * boundarySupNorm r₁ r₂ Eb s := by positivity
      have h2 : 0 ≤ (N : ℝ) * U := mul_nonneg (by positivity) hU_nn
      linarith only [h0', hint0, h1, h2]
    · have hr1_eq : r - s + t₁ = r₁ := by
        have hm : t₁ = s - r + r₁ := by
          dsimp only [t₁] at ht₁_pos ⊢; rw [charHitTimeLeft_apply, max_eq_right_iff]
          by_contra hle; push Not at hle
          rw [charHitTimeLeft_apply, max_eq_left hle.le] at ht₁_pos; exact lt_irrefl 0 ht₁_pos
        linarith
      rw [hr1_eq]
      have hb := (abs_char_boundary_le hr₁ hr hT hvlasov hmaxwell hEθ₀ hB₀ hbdry_Eθ
        hnonneg hsupp hbdry hs ht₁_m).1
      set M₁ : ℕ := reflectionCount r₁ r₂ t₁
      have hM₁_le : (M₁ : ℝ) * (r₂ - r₁) ≤ t₁ := reflectionCount_mul_le hr ht₁_m.1
      have hM₁_lt : t₁ < ((M₁ + 1 : ℕ) : ℝ) * (r₂ - r₁) :=
        lt_succ_reflectionCount_mul hr ht₁_m.1
      have hM₁_N : M₁ ≤ N := by
        by_contra hgt; push Not at hgt
        have : ((N + 1 : ℕ) : ℝ) * (r₂ - r₁) ≤ (M₁ : ℝ) * (r₂ - r₁) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hL.le
        push_cast at this; linarith [ht₁_m.2]
      set P1 := |charPlus Eθ B t₁ r₁|
      set S0 := supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂
      set Bs := boundarySupNorm r₁ r₂ Eb s
      set IB1 := ∫ τ in (0 : ℝ)..t₁, supNormIcc (fun r' ↦ B τ r') r₁ r₂
      set Irem1 := if Even M₁ then
          ∫ τ in (0 : ℝ)..(t₁ - (M₁ : ℝ) * (r₂ - r₁)),
            (r₁ + (t₁ - (M₁ : ℝ) * (r₂ - r₁)) - τ) *
              |angularCurrent f τ (r₁ + (t₁ - (M₁ : ℝ) * (r₂ - r₁)) - τ)|
        else
          ∫ τ in (0 : ℝ)..(t₁ - (M₁ : ℝ) * (r₂ - r₁)),
            (r₂ - (t₁ - (M₁ : ℝ) * (r₂ - r₁)) + τ) *
              |angularCurrent f τ (r₂ - (t₁ - (M₁ : ℝ) * (r₂ - r₁)) + τ)|
      have hb' : P1 ≤ r₂ * S0 + 2 * r₂ * ((M₁ : ℝ) + 1) * Bs + (M₁ : ℝ) * U + Irem1 + IB1 := hb
      rcases eq_or_lt_of_le hM₁_N with hM_eq | hM_lt_N
      · have ht₁_eq : t₁ = (N : ℝ) * (r₂ - r₁) := by rw [hM_eq] at hM₁_le; linarith [ht₁_m.2]
        have hrem0 : t₁ - (M₁ : ℝ) * (r₂ - r₁) = 0 := by rw [hM_eq, ht₁_eq]; ring
        have hI0 : Irem1 = 0 := by
          dsimp only [Irem1]; rw [hrem0]; simp only [intervalIntegral.integral_same, ite_self]
        have hM_r : (M₁ : ℝ) = (N : ℝ) := by exact_mod_cast hM_eq
        rw [hI0, hM_r] at hb'; linarith only [hb']
      · have hM_r : (M₁ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hM_lt_N
        have hM₁_nn : 0 ≤ (M₁ : ℝ) * (r₂ - r₁) := by positivity
        obtain ⟨hrL, hrR⟩ := remainder_single_bound hr₁ hr hT hvlasov hmaxwell hnonneg hsupp hbdry
          hbdry_Eθ hs he_cont0 hEb1_s hEb2_s hB1 hB2 hg_f
          (u := t₁ - (M₁ : ℝ) * (r₂ - r₁)) (sub_nonneg.mpr hM₁_le)
          (by linarith only [ht₁_m.2, hM₁_nn]) (by push_cast at hM₁_lt; linarith only [hM₁_lt])
        have hite : Irem1 ≤ U := by dsimp only [Irem1]; split_ifs <;> assumption
        have hBs_le : 2 * r₂ * ((M₁ : ℝ) + 1) * Bs ≤ 2 * r₂ * ((N : ℝ) + 1) * Bs :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith only [hM_r]) (by positivity)) hbn_nn
        have hMU_le : (M₁ : ℝ) * U + Irem1 ≤ (N : ℝ) * U := by
          have h1 := mul_le_mul_of_nonneg_right hM_r hU_nn
          linarith only [h1, hite]
        linarith only [hb', hBs_le, hMU_le]
  have hsingle2 : |charPlus Eθ B t₂ (r + s - t₂)| ≤
      r₂ * (supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂) +
        2 * r₂ * (N : ℝ) * boundarySupNorm r₁ r₂ Eb s +
        (N : ℝ) * U + ∫ τ in (0 : ℝ)..t₂, supNormIcc (fun r' ↦ B τ r') r₁ r₂ := by
    rcases eq_or_lt_of_le ht₂_m.1 with ht₂0 | ht₂_pos
    · have hm2 : r + s - 0 ∈ Icc r₁ r₂ := by
        rw [ht₂0]; exact radius_along_right_mem_Icc hr_m ⟨le_rfl, ht₂_m.2⟩
      have h0 := (abs_char_initial_le hr₁ hEθ₀ hB₀ hEθ₀_cont hB₀_cont hm2).1
      have h0' : |charPlus Eθ B t₂ (r + s - t₂)| ≤
          r₂ * (supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂) := by
        simpa only [← ht₂0] using h0
      have hint0 : (∫ τ in (0 : ℝ)..t₂, supNormIcc (fun r' ↦ B τ r') r₁ r₂) = 0 := by
        rw [← ht₂0, intervalIntegral.integral_same]
      have h1 : 0 ≤ 2 * r₂ * (N : ℝ) * boundarySupNorm r₁ r₂ Eb s := by positivity
      have h2 : 0 ≤ (N : ℝ) * U := mul_nonneg (by positivity) hU_nn
      linarith only [h0', hint0, h1, h2]
    · have hr2_eq : r + s - t₂ = r₂ := by
        have hm : t₂ = s - r₂ + r := by
          dsimp only [t₂] at ht₂_pos ⊢; rw [charHitTimeRight_apply, max_eq_right_iff]
          by_contra hle; push Not at hle
          rw [charHitTimeRight_apply, max_eq_left hle.le] at ht₂_pos; exact lt_irrefl 0 ht₂_pos
        linarith
      rw [hr2_eq]
      have hb := (abs_char_boundary_le hr₁ hr hT hvlasov hmaxwell hEθ₀ hB₀ hbdry_Eθ
        hnonneg hsupp hbdry hs ht₂_m).2
      set M₂ : ℕ := reflectionCount r₁ r₂ t₂
      have hM₂_le : (M₂ : ℝ) * (r₂ - r₁) ≤ t₂ := reflectionCount_mul_le hr ht₂_m.1
      have hM₂_lt : t₂ < ((M₂ + 1 : ℕ) : ℝ) * (r₂ - r₁) :=
        lt_succ_reflectionCount_mul hr ht₂_m.1
      have hM₂_N : M₂ ≤ N := by
        by_contra hgt; push Not at hgt
        have : ((N + 1 : ℕ) : ℝ) * (r₂ - r₁) ≤ (M₂ : ℝ) * (r₂ - r₁) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hL.le
        push_cast at this; linarith [ht₂_m.2]
      set P2 := |charPlus Eθ B t₂ r₂|
      set S0 := supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂
      set Bs := boundarySupNorm r₁ r₂ Eb s
      set IB2 := ∫ τ in (0 : ℝ)..t₂, supNormIcc (fun r' ↦ B τ r') r₁ r₂
      set Irem2 := if Even M₂ then
          ∫ τ in (0 : ℝ)..(t₂ - (M₂ : ℝ) * (r₂ - r₁)),
            (r₂ - (t₂ - (M₂ : ℝ) * (r₂ - r₁)) + τ) *
              |angularCurrent f τ (r₂ - (t₂ - (M₂ : ℝ) * (r₂ - r₁)) + τ)|
        else
          ∫ τ in (0 : ℝ)..(t₂ - (M₂ : ℝ) * (r₂ - r₁)),
            (r₁ + (t₂ - (M₂ : ℝ) * (r₂ - r₁)) - τ) *
              |angularCurrent f τ (r₁ + (t₂ - (M₂ : ℝ) * (r₂ - r₁)) - τ)|
      have hb' : P2 ≤ r₂ * S0 + 2 * r₂ * (M₂ : ℝ) * Bs + (M₂ : ℝ) * U + Irem2 + IB2 := hb
      rcases eq_or_lt_of_le hM₂_N with hM_eq | hM_lt_N
      · have ht₂_eq : t₂ = (N : ℝ) * (r₂ - r₁) := by rw [hM_eq] at hM₂_le; linarith [ht₂_m.2]
        have hrem0 : t₂ - (M₂ : ℝ) * (r₂ - r₁) = 0 := by rw [hM_eq, ht₂_eq]; ring
        have hI0 : Irem2 = 0 := by
          dsimp only [Irem2]; rw [hrem0]; simp only [intervalIntegral.integral_same, ite_self]
        have hM_r : (M₂ : ℝ) = (N : ℝ) := by exact_mod_cast hM_eq
        rw [hI0, hM_r] at hb'; linarith only [hb']
      · have hM_r : (M₂ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hM_lt_N
        have hM₂_nn : 0 ≤ (M₂ : ℝ) * (r₂ - r₁) := by positivity
        obtain ⟨hrL, hrR⟩ := remainder_single_bound hr₁ hr hT hvlasov hmaxwell hnonneg hsupp hbdry
          hbdry_Eθ hs he_cont0 hEb1_s hEb2_s hB1 hB2 hg_f
          (u := t₂ - (M₂ : ℝ) * (r₂ - r₁)) (sub_nonneg.mpr hM₂_le)
          (by linarith only [ht₂_m.2, hM₂_nn]) (by push_cast at hM₂_lt; linarith only [hM₂_lt])
        have hite : Irem2 ≤ U := by dsimp only [Irem2]; split_ifs <;> assumption
        have hBs_le : 2 * r₂ * (M₂ : ℝ) * Bs ≤ 2 * r₂ * (N : ℝ) * Bs :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith only [hM_r]) (by positivity)) hbn_nn
        have hMU_le : (M₂ : ℝ) * U + Irem2 ≤ (N : ℝ) * U := by
          have h1 := mul_le_mul_of_nonneg_right hM_r hU_nn
          linarith only [h1, hite]
        linarith only [hb', hBs_le, hMU_le]
  rcases eq_or_lt_of_le ht₁_m.1 with ht₁0 | ht₁_pos
  · have hm1 : r - s + 0 ∈ Icc r₁ r₂ := by
      rw [ht₁0]; exact radius_along_left_mem_Icc hr_m ⟨le_rfl, ht₁_m.2⟩
    have h0 := (abs_char_initial_le hr₁ hEθ₀ hB₀ hEθ₀_cont hB₀_cont hm1).1
    have h0' : |charPlus Eθ B t₁ (r - s + t₁)| ≤
        r₂ * (supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂) := by
      simpa only [← ht₁0] using h0
    have hint0 : (∫ τ in (0 : ℝ)..t₁, supNormIcc (fun r' ↦ B τ r') r₁ r₂) = 0 := by
      rw [← ht₁0, intervalIntegral.integral_same]
    have hBs_le : 2 * r₂ * (N : ℝ) * boundarySupNorm r₁ r₂ Eb s ≤
        (8 * (N : ℝ) + 2) * r₂ * boundarySupNorm r₁ r₂ Eb s :=
      mul_le_mul_of_nonneg_right (by nlinarith [hN1_r, hr₂]) hbn_nn
    have hNU_le : (N : ℝ) * U ≤ (2 * (N : ℝ) - 1) * U :=
      mul_le_mul_of_nonneg_right (by linarith only [hN1_r]) hU_nn
    linarith only [h0', hint0, hsingle2, hBs_le, hNU_le]
  · rcases eq_or_lt_of_le ht₂_m.1 with ht₂0 | ht₂_pos
    · have hm2 : r + s - 0 ∈ Icc r₁ r₂ := by
        rw [ht₂0]; exact radius_along_right_mem_Icc hr_m ⟨le_rfl, ht₂_m.2⟩
      have h0 := (abs_char_initial_le hr₁ hEθ₀ hB₀ hEθ₀_cont hB₀_cont hm2).1
      have h0' : |charPlus Eθ B t₂ (r + s - t₂)| ≤
          r₂ * (supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂) := by
        simpa only [← ht₂0] using h0
      have hint0 : (∫ τ in (0 : ℝ)..t₂, supNormIcc (fun r' ↦ B τ r') r₁ r₂) = 0 := by
        rw [← ht₂0, intervalIntegral.integral_same]
      have hBs_le : 2 * r₂ * ((N : ℝ) + 1) * boundarySupNorm r₁ r₂ Eb s ≤
          (8 * (N : ℝ) + 2) * r₂ * boundarySupNorm r₁ r₂ Eb s :=
        mul_le_mul_of_nonneg_right (by nlinarith [hN1_r, hr₂]) hbn_nn
      have hNU_le : (N : ℝ) * U ≤ (2 * (N : ℝ) - 1) * U :=
        mul_le_mul_of_nonneg_right (by linarith only [hN1_r]) hU_nn
      linarith only [h0', hint0, hsingle1, hBs_le, hNU_le]
    · have ht1_eq : t₁ = s - r + r₁ := by
        dsimp only [t₁] at ht₁_pos ⊢; rw [charHitTimeLeft_apply, max_eq_right_iff]
        by_contra hle; push Not at hle
        rw [charHitTimeLeft_apply, max_eq_left hle.le] at ht₁_pos; exact lt_irrefl 0 ht₁_pos
      have ht2_eq : t₂ = s - r₂ + r := by
        dsimp only [t₂] at ht₂_pos ⊢; rw [charHitTimeRight_apply, max_eq_right_iff]
        by_contra hle; push Not at hle
        rw [charHitTimeRight_apply, max_eq_left hle.le] at ht₂_pos; exact lt_irrefl 0 ht₂_pos
      have hr1_eq : r - s + t₁ = r₁ := by linarith
      have hr2_eq : r + s - t₂ = r₂ := by linarith
      rw [hr1_eq, hr2_eq]
      have hb1 := (abs_char_boundary_le hr₁ hr hT hvlasov hmaxwell hEθ₀ hB₀ hbdry_Eθ
        hnonneg hsupp hbdry hs ht₁_m).1
      have hb2 := (abs_char_boundary_le hr₁ hr hT hvlasov hmaxwell hEθ₀ hB₀ hbdry_Eθ
        hnonneg hsupp hbdry hs ht₂_m).2
      set M₁ : ℕ := reflectionCount r₁ r₂ t₁
      set M₂ : ℕ := reflectionCount r₁ r₂ t₂
      have hM₁_le := reflectionCount_mul_le hr ht₁_m.1
      have hM₁_lt := lt_succ_reflectionCount_mul hr ht₁_m.1
      have hM₂_le := reflectionCount_mul_le hr ht₂_m.1
      have hM₂_lt := lt_succ_reflectionCount_mul hr ht₂_m.1
      have hsum_t : t₁ + t₂ ≤ (2 * (N : ℝ) - 1) * (r₂ - r₁) := by
        have h1 : t₁ + t₂ = 2 * s - (r₂ - r₁) := by linarith only [ht1_eq, ht2_eq]
        have h2 : 2 * s ≤ 2 * ((N : ℝ) * (r₂ - r₁)) := by linarith only [hs_le_NL]
        linarith only [h1, h2]
      have hM_sum_le : M₁ + M₂ ≤ 2 * N - 1 := by
        by_contra hgt; push Not at hgt
        have hge : 2 * N ≤ M₁ + M₂ := by omega
        have h1 : ((2 * N : ℕ) : ℝ) * (r₂ - r₁) ≤ ((M₁ + M₂ : ℕ) : ℝ) * (r₂ - r₁) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hge) hL.le
        push_cast at h1
        have h2 : ((M₁ : ℝ) + (M₂ : ℝ)) * (r₂ - r₁) ≤ t₁ + t₂ := by linarith only [hM₁_le, hM₂_le]
        linarith only [h1, h2, hsum_t, hL]
      have hEb_cnt : 2 * r₂ * ((M₁ : ℝ) + 1) * boundarySupNorm r₁ r₂ Eb s +
          2 * r₂ * (M₂ : ℝ) * boundarySupNorm r₁ r₂ Eb s ≤
          (8 * (N : ℝ) + 2) * r₂ * boundarySupNorm r₁ r₂ Eb s := by
        have hm_r : (M₁ : ℝ) + (M₂ : ℝ) ≤ 2 * (N : ℝ) - 1 := by
          have h1 : ((M₁ + M₂ : ℕ) : ℝ) ≤ ((2 * N - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hM_sum_le
          have hsub : ((2 * N - 1 : ℕ) : ℝ) = 2 * (N : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          push_cast at h1; linarith only [h1, hsub]
        have hcoeff : 2 * r₂ * ((M₁ : ℝ) + 1) + 2 * r₂ * (M₂ : ℝ) ≤ (8 * (N : ℝ) + 2) * r₂ := by
          have h1 : 2 * ((M₁ : ℝ) + 1) + 2 * (M₂ : ℝ) ≤ 8 * (N : ℝ) + 2 := by
            linarith only [hm_r, hN1_r]
          have h2 := mul_le_mul_of_nonneg_right h1 hr₂.le
          linarith only [h2]
        calc 2 * r₂ * ((M₁ : ℝ) + 1) * boundarySupNorm r₁ r₂ Eb s +
              2 * r₂ * (M₂ : ℝ) * boundarySupNorm r₁ r₂ Eb s
            = (2 * r₂ * ((M₁ : ℝ) + 1) + 2 * r₂ * (M₂ : ℝ)) *
                boundarySupNorm r₁ r₂ Eb s := by ring
          _ ≤ ((8 * (N : ℝ) + 2) * r₂) * boundarySupNorm r₁ r₂ Eb s :=
              mul_le_mul_of_nonneg_right hcoeff hbn_nn
      set rem₁ : ℝ := t₁ - (M₁ : ℝ) * (r₂ - r₁)
      set rem₂ : ℝ := t₂ - (M₂ : ℝ) * (r₂ - r₁)
      have hrem1_nn : 0 ≤ rem₁ := sub_nonneg.mpr hM₁_le
      have hrem2_nn : 0 ≤ rem₂ := sub_nonneg.mpr hM₂_le
      set Irem1 := if Even M₁ then
          ∫ τ in (0 : ℝ)..rem₁, (r₁ + rem₁ - τ) * |angularCurrent f τ (r₁ + rem₁ - τ)|
        else
          ∫ τ in (0 : ℝ)..rem₁, (r₂ - rem₁ + τ) * |angularCurrent f τ (r₂ - rem₁ + τ)|
      set Irem2 := if Even M₂ then
          ∫ τ in (0 : ℝ)..rem₂, (r₂ - rem₂ + τ) * |angularCurrent f τ (r₂ - rem₂ + τ)|
        else
          ∫ τ in (0 : ℝ)..rem₂, (r₁ + rem₂ - τ) * |angularCurrent f τ (r₁ + rem₂ - τ)|
      set P1 := |charPlus Eθ B t₁ r₁|
      set P2 := |charPlus Eθ B t₂ r₂|
      set S0 := supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂
      set Bs := boundarySupNorm r₁ r₂ Eb s
      set IB1 := ∫ τ in (0 : ℝ)..t₁, supNormIcc (fun r' ↦ B τ r') r₁ r₂
      set IB2 := ∫ τ in (0 : ℝ)..t₂, supNormIcc (fun r' ↦ B τ r') r₁ r₂
      have hb1' : P1 ≤ r₂ * S0 + 2 * r₂ * ((M₁ : ℝ) + 1) * Bs + (M₁ : ℝ) * U + Irem1 + IB1 := hb1
      have hb2' : P2 ≤ r₂ * S0 + 2 * r₂ * (M₂ : ℝ) * Bs + (M₂ : ℝ) * U + Irem2 + IB2 := hb2
      have hrem_U : (M₁ : ℝ) * U + (M₂ : ℝ) * U + Irem1 + Irem2 ≤ (2 * (N : ℝ) - 1) * U := by
        by_cases hcase1 : M₁ + M₂ = 2 * N - 1
        · have hm_r : (M₁ : ℝ) + (M₂ : ℝ) = 2 * (N : ℝ) - 1 := by
            have h1 : ((M₁ + M₂ : ℕ) : ℝ) = ((2 * N - 1 : ℕ) : ℝ) := by rw [hcase1]
            rw [Nat.cast_sub (by omega)] at h1; push_cast at h1; linarith only [h1]
          have hr_sum_0 : rem₁ + rem₂ ≤ 0 := by
            have h1 : ((M₁ : ℝ) + (M₂ : ℝ)) * (r₂ - r₁) = (2 * (N : ℝ) - 1) * (r₂ - r₁) := by
              rw [hm_r]
            dsimp only [rem₁, rem₂]; linarith only [h1, hsum_t]
          have hr1_0 : rem₁ = 0 := by linarith only [hrem1_nn, hrem2_nn, hr_sum_0]
          have hr2_0 : rem₂ = 0 := by linarith only [hrem1_nn, hrem2_nn, hr_sum_0]
          have hI1 : Irem1 = 0 := by
            dsimp only [Irem1]; rw [hr1_0]; simp only [intervalIntegral.integral_same, ite_self]
          have hI2 : Irem2 = 0 := by
            dsimp only [Irem2]; rw [hr2_0]; simp only [intervalIntegral.integral_same, ite_self]
          exact le_of_eq (by rw [hI1, hI2, ← hm_r]; ring)
        · by_cases hcase2 : M₁ + M₂ = 2 * N - 2
          · have hm_r : (M₁ : ℝ) + (M₂ : ℝ) = 2 * (N : ℝ) - 2 := by
              have h1 : ((M₁ + M₂ : ℕ) : ℝ) = ((2 * N - 2 : ℕ) : ℝ) := by rw [hcase2]
              rw [Nat.cast_sub (by omega)] at h1; push_cast at h1; linarith only [h1]
            have hrem_sum : rem₁ + rem₂ ≤ r₂ - r₁ := by
              have h1 : ((M₁ : ℝ) + (M₂ : ℝ)) * (r₂ - r₁) = (2 * (N : ℝ) - 2) * (r₂ - r₁) := by
                rw [hm_r]
              dsimp only [rem₁, rem₂]; linarith only [h1, hsum_t]
            have heven_iff : Even M₁ ↔ Even M₂ := by
              constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨N - 1 - k, ?_⟩ <;> omega
            have hpair : Irem1 + Irem2 ≤ U := by
              by_cases hE1 : Even M₁
              · have hE2 : Even M₂ := heven_iff.mp hE1
                dsimp only [Irem1, Irem2]; simp only [hE1, hE2, ↓reduceIte]
                exact remainder_pair_bound hr₁ hr hT hvlasov hmaxwell hnonneg hsupp hbdry
                  hbdry_Eθ hs he_cont0 hEb1_s hEb2_s hB1 hB2 hrem1_nn
                  (by have : 0 ≤ (M₁ : ℝ) * (r₂ - r₁) := by positivity
                      dsimp only [rem₁]; linarith [ht₁_m.2])
                  hrem2_nn
                  (by have : 0 ≤ (M₂ : ℝ) * (r₂ - r₁) := by positivity
                      dsimp only [rem₂]; linarith [ht₂_m.2])
                  hrem_sum
              · have hnE2 : ¬Even M₂ := fun hE2 ↦ hE1 (heven_iff.mpr hE2)
                dsimp only [Irem1, Irem2]; simp only [hE1, hnE2, ↓reduceIte]
                have hp := remainder_pair_bound hr₁ hr hT hvlasov hmaxwell hnonneg hsupp hbdry
                  hbdry_Eθ hs he_cont0 hEb1_s hEb2_s hB1 hB2 hrem2_nn
                  (by have : 0 ≤ (M₂ : ℝ) * (r₂ - r₁) := by positivity
                      dsimp only [rem₂]; linarith [ht₂_m.2])
                  hrem1_nn
                  (by have : 0 ≤ (M₁ : ℝ) * (r₂ - r₁) := by positivity
                      dsimp only [rem₁]; linarith [ht₁_m.2])
                  (by linarith only [hrem_sum])
                linarith only [hp]
            calc (M₁ : ℝ) * U + (M₂ : ℝ) * U + Irem1 + Irem2
                = ((M₁ : ℝ) + (M₂ : ℝ)) * U + (Irem1 + Irem2) := by ring
              _ ≤ (2 * (N : ℝ) - 2) * U + U := by rw [hm_r]; linarith only [hpair]
              _ = (2 * (N : ℝ) - 1) * U := by ring
          · have hle3 : M₁ + M₂ + 3 ≤ 2 * N := by omega
            have hm_r : (M₁ : ℝ) + (M₂ : ℝ) + 3 ≤ 2 * (N : ℝ) := by exact_mod_cast hle3
            obtain ⟨h1L, h1R⟩ := remainder_single_bound hr₁ hr hT hvlasov hmaxwell hnonneg hsupp
              hbdry hbdry_Eθ hs he_cont0 hEb1_s hEb2_s hB1 hB2 hg_f (u := rem₁) hrem1_nn
              (by have : 0 ≤ (M₁ : ℝ) * (r₂ - r₁) := by positivity
                  dsimp only [rem₁]; linarith [ht₁_m.2])
              (by dsimp only [rem₁]; push_cast at hM₁_lt; linarith)
            obtain ⟨h2L, h2R⟩ := remainder_single_bound hr₁ hr hT hvlasov hmaxwell hnonneg hsupp
              hbdry hbdry_Eθ hs he_cont0 hEb1_s hEb2_s hB1 hB2 hg_f (u := rem₂) hrem2_nn
              (by have : 0 ≤ (M₂ : ℝ) * (r₂ - r₁) := by positivity
                  dsimp only [rem₂]; linarith [ht₂_m.2])
              (by dsimp only [rem₂]; push_cast at hM₂_lt; linarith)
            have hi1 : Irem1 ≤ U := by dsimp only [Irem1]; split_ifs <;> assumption
            have hi2 : Irem2 ≤ U := by dsimp only [Irem2]; split_ifs <;> assumption
            have hmul_U : ((M₁ : ℝ) + (M₂ : ℝ) + 3) * U ≤ (2 * (N : ℝ)) * U :=
              mul_le_mul_of_nonneg_right hm_r hU_nn
            calc (M₁ : ℝ) * U + (M₂ : ℝ) * U + Irem1 + Irem2
                ≤ ((M₁ : ℝ) + (M₂ : ℝ) + 3) * U - U := by
                  have : Irem1 + Irem2 ≤ 2 * U := by linarith only [hi1, hi2]
                  linarith only [this]
              _ ≤ (2 * (N : ℝ)) * U - U := by linarith only [hmul_U]
              _ = (2 * (N : ℝ) - 1) * U := by ring
      dsimp only [Bs] at hEb_cnt
      linarith only [hb1', hb2', hEb_cnt, hrem_U]

private theorem supNormIcc_B_and_Eθ_le_integral_bound_at {r₁ r₂ T lam : ℝ}
    {f₀ : ℝ → Vec2 → ℝ} {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B)
    (hnonneg : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p)
    (hsupp : ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    (hbdry : ∀ t ∈ Icc 0 T, ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0)
    {s : ℝ} (hs : s ∈ Icc 0 T) :
    supNormIcc (fun r ↦ B s r) r₁ r₂ ≤
      fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s +
        fieldGrowthRate r₁ r₂ Eb s * (∫ τ in (0 : ℝ)..s, supNormIcc (fun r ↦ B τ r) r₁ r₂) ∧
    supNormIcc (fun r ↦ Eθ s r) r₁ r₂ ≤
      fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s +
        fieldGrowthRate r₁ r₂ Eb s * ∫ τ in (0 : ℝ)..s, supNormIcc (fun r ↦ B τ r) r₁ r₂ := by
  have hib := hibvp; rw [isVlasovMaxwellIBVPOn_iff] at hib
  obtain ⟨hvlasov, hmaxwell, _, hEθ₀, hB₀, _, hbdry_Eθ, _⟩ := hib
  have hmw := hmaxwell; rw [isMaxwellSolutionOn_def] at hmw
  obtain ⟨_, _, hB_c1, _, _, _, _⟩ := hmw
  obtain ⟨hEθ₀_cont, hB₀_cont, hjθ_cont, hbnd_all⟩ :=
    maxwell_initial_and_boundary_bounds hr hT hmaxwell hEθ₀ hB₀ hbdry_Eθ
  obtain ⟨hEb1_s, hEb2_s, hbnd_le⟩ := hbnd_all s hs
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hL : 0 < r₂ - r₁ := sub_pos.mpr hr
  have hsupB_cont : ContinuousOn (fun τ ↦ supNormIcc (fun r' ↦ B τ r') r₁ r₂) (Icc 0 T) :=
    supNormIcc_slice_continuousOn hT.le hr.le hB_c1.continuousOn
  have hbn_nn := boundarySupNorm_nonneg r₁ r₂ Eb hs.1
  have hE0_nn := supNormIcc_nonneg (g := Eθ₀) hr.le
  have hB0_nn := supNormIcc_nonneg (g := B₀) hr.le
  have hEinit := initial_energy_integral_le hr₁ hr hT hibvp hnonneg hsupp hbdry
  set K_init : ℝ := (1 / 2) * (r₂ ^ 2 *
    (radialFieldBound r₁ r₂ lam f₀ ^ 2 + supNormIcc Eθ₀ r₁ r₂ ^ 2 + supNormIcc B₀ r₁ r₂ ^ 2)) +
    radialEnergyL1 r₁ r₂ f₀
  have hK_nn : 0 ≤ K_init :=
    (intervalIntegral.integral_nonneg hr.le fun r' hr' ↦ mul_nonneg (hr₁.le.trans hr'.1)
      (localEnergyDensity_nonneg (hnonneg 0 ⟨le_rfl, hT.le⟩ r' hr'))).trans hEinit
  suffices hpt : ∀ r ∈ Icc r₁ r₂,
      |B s r| ≤ fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s +
        fieldGrowthRate r₁ r₂ Eb s * (∫ τ in (0 : ℝ)..s, supNormIcc (fun r' ↦ B τ r') r₁ r₂) ∧
      |Eθ s r| ≤ fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s +
        fieldGrowthRate r₁ r₂ Eb s * ∫ τ in (0 : ℝ)..s, supNormIcc (fun r' ↦ B τ r') r₁ r₂ by
    constructor
    · refine csSup_le ⟨|B s r₁|, ⟨r₁, ⟨le_rfl, hr.le⟩, rfl⟩⟩ ?_
      rintro _ ⟨r, hr_m, rfl⟩; exact (hpt r hr_m).1
    · refine csSup_le ⟨|Eθ s r₁|, ⟨r₁, ⟨le_rfl, hr.le⟩, rfl⟩⟩ ?_
      rintro _ ⟨r, hr_m, rfl⟩; exact (hpt r hr_m).2
  intro r hr_m
  rcases eq_or_lt_of_le hs.1 with hs0 | hs_pos
  · rw [← hs0, intervalIntegral.integral_same, mul_zero, add_zero, hB₀ r hr_m, hEθ₀ r hr_m,
      fieldGrowthAmp_apply]
    simp only [zero_div, Nat.ceil_zero, Nat.cast_zero, mul_zero, zero_add]
    have h1 := le_supNormIcc_of_continuousOn hB₀_cont hr_m
    have h2 := le_supNormIcc_of_continuousOn hEθ₀_cont hr_m
    have hbn0 := boundarySupNorm_nonneg r₁ r₂ Eb (le_refl (0 : ℝ))
    have hr_div : 1 ≤ r₂ / r₁ := (one_le_div hr₁).mpr hr.le
    exact ⟨by nlinarith, by nlinarith⟩
  · set N : ℕ := ⌈s / (r₂ - r₁)⌉₊
    have hN_pos : 1 ≤ N := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (div_pos hs_pos hL))
    have hs_le_NL : s ≤ (N : ℝ) * (r₂ - r₁) :=
      (div_le_iff₀ hL).mp (Nat.le_ceil (s / (r₂ - r₁)))
    set t₁ : ℝ := charHitTimeLeft r₁ s r
    set t₂ : ℝ := charHitTimeRight r₂ s r
    have ht₁_m : t₁ ∈ Icc 0 s := charHitTimeLeft_mem_Icc hs.1 hr_m.1
    have ht₂_m : t₂ ∈ Icc 0 s := charHitTimeRight_mem_Icc hs.1 hr_m.2
    have ht₁_T : t₁ ∈ Icc 0 T := ⟨ht₁_m.1, ht₁_m.2.trans hs.2⟩
    have ht₂_T : t₂ ∈ Icc 0 T := ⟨ht₂_m.1, ht₂_m.2.trans hs.2⟩
    obtain ⟨hB1, hB2⟩ := maxwell_boundary_mag_continuousOn hr hB_c1.continuousOn
    have he_cont0 : ContinuousOn
        (fun r' ↦ r' * localEnergyDensity f Er Eθ B 0 r') (Icc r₁ r₂) := by
      obtain ⟨Rp, hRp, hRp_supp⟩ := hsupp
      have hvl := hvlasov; rw [isVlasovSolutionOn_def] at hvl; obtain ⟨hf_c1, _⟩ := hvl
      have hmw2 := hmaxwell; rw [isMaxwellSolutionOn_def] at hmw2
      obtain ⟨hEr_c1, hEθ_c1, _, _, _, _, _⟩ := hmw2
      have hkin := (continuousOn_integral_vec2_param
        (H := fun t r' p ↦ MeasureTheory.lorentzFactor p * f t r' p)
        ((contDiff_lorentzFactor_vec2.continuous.comp
          continuous_snd.snd).continuousOn.fun_mul hf_c1.continuousOn) hRp
        fun t ht r' hr' p hp ↦ by rw [hRp_supp t ht r' hr' p hp, mul_zero]).comp
        ((continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id)
        fun r' hr' ↦ ⟨⟨le_rfl, hT.le⟩, hr'⟩
      exact continuousOn_id.fun_mul ((((continuousOn_const (c := (1 / 2 : ℝ))).fun_mul
        ((((hEr_c1.continuousOn.pow 2).add (hEθ_c1.continuousOn.pow 2)).add
          (hB_c1.continuousOn.pow 2)).comp
          ((continuousOn_const (c := (0 : ℝ))).prodMk continuousOn_id)
          fun r' hr' ↦ ⟨⟨le_rfl, hT.le⟩, hr'⟩)).add hkin).congr
        fun r' _ ↦ (localEnergyDensity_apply f Er Eθ B 0 r').symm)
    have hg_f : ContinuousOn (fun τ ↦ |Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|) (Icc 0 s) :=
      (hEb1_s.abs.fun_mul (hB1.mono (Icc_subset_Icc_right hs.2)).abs).add
        (hEb2_s.abs.fun_mul (hB2.mono (Icc_subset_Icc_right hs.2)).abs)
    set Fb : ℝ := ∫ τ in (0 : ℝ)..s, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|)
    set IB : ℝ := ∫ τ in (0 : ℝ)..s, supNormIcc (fun r' ↦ B τ r') r₁ r₂
    set E₀_int : ℝ := ∫ r' in r₁..r₂, r' * localEnergyDensity f Er Eθ B 0 r'
    set U : ℝ := E₀_int + 2 * r₂ * Fb
    have hFb_le : Fb ≤ 2 * boundarySupNorm r₁ r₂ Eb s * IB := by
      have hg2 : ContinuousOn
          (fun τ ↦ 2 * boundarySupNorm r₁ r₂ Eb s * supNormIcc (fun r' ↦ B τ r') r₁ r₂)
          (Icc 0 s) :=
        (continuousOn_const (c := 2 * boundarySupNorm r₁ r₂ Eb s)).fun_mul
          (hsupB_cont.mono (Icc_subset_Icc_right hs.2))
      have hm := intervalIntegral.integral_mono_on hs.1
        (hg_f.intervalIntegrable_of_Icc (μ := volume) hs.1)
        (hg2.intervalIntegrable_of_Icc (μ := volume) hs.1) fun τ hτ ↦ by
          have hbB1 : |B τ r₁| ≤ supNormIcc (fun r' ↦ B τ r') r₁ r₂ :=
            le_supNormIcc_of_continuousOn
              (hB_c1.continuousOn.comp ((continuousOn_const (c := τ)).prodMk continuousOn_id)
                fun r' hr' ↦ ⟨⟨hτ.1, hτ.2.trans hs.2⟩, hr'⟩) ⟨le_rfl, hr.le⟩
          have hbB2 : |B τ r₂| ≤ supNormIcc (fun r' ↦ B τ r') r₁ r₂ :=
            le_supNormIcc_of_continuousOn
              (hB_c1.continuousOn.comp ((continuousOn_const (c := τ)).prodMk continuousOn_id)
                fun r' hr' ↦ ⟨⟨hτ.1, hτ.2.trans hs.2⟩, hr'⟩) ⟨hr.le, le_rfl⟩
          have hp1 := mul_le_mul (hbnd_le τ hτ).1 hbB1 (abs_nonneg _) hbn_nn
          have hp2 := mul_le_mul (hbnd_le τ hτ).2 hbB2 (abs_nonneg _) hbn_nn
          linarith only [hp1, hp2]
      rw [intervalIntegral.integral_const_mul] at hm; exact hm
    have hEθ_t₂ : 2 * r₂ * |Eθ t₂ (r + s - t₂)| ≤
        2 * r₂ * supNormIcc Eθ₀ r₁ r₂ + 2 * r₂ * boundarySupNorm r₁ r₂ Eb s := by
      rcases eq_or_lt_of_le ht₂_m.1 with ht₂0 | ht₂_pos
      · have hs2 : r + s - t₂ ∈ Icc r₁ r₂ := radius_along_right_mem_Icc hr_m ⟨le_rfl, ht₂_m.2⟩
        rw [← ht₂0] at hs2 ⊢
        rw [hEθ₀ _ hs2]
        have h := le_supNormIcc_of_continuousOn hEθ₀_cont hs2
        have h1 : 2 * r₂ * |Eθ₀ (r + s - 0)| ≤ 2 * r₂ * supNormIcc Eθ₀ r₁ r₂ :=
          mul_le_mul_of_nonneg_left h (by positivity)
        have h2 : 0 ≤ 2 * r₂ * boundarySupNorm r₁ r₂ Eb s := by positivity
        linarith only [h1, h2]
      · have hr2_eq : r + s - t₂ = r₂ := by
          have hm : t₂ = s - r₂ + r := by
            dsimp only [t₂] at ht₂_pos ⊢; rw [charHitTimeRight_apply, max_eq_right_iff]
            by_contra hle; push Not at hle
            rw [charHitTimeRight_apply, max_eq_left hle.le] at ht₂_pos; exact lt_irrefl 0 ht₂_pos
          linarith
        rw [hr2_eq, (hbdry_Eθ t₂ ht₂_T).2]
        have h1 : 2 * r₂ * |Eb t₂ r₂| ≤ 2 * r₂ * boundarySupNorm r₁ r₂ Eb s :=
          mul_le_mul_of_nonneg_left (hbnd_le t₂ ht₂_m).2 (by positivity)
        have h2 : 0 ≤ 2 * r₂ * supNormIcc Eθ₀ r₁ r₂ := by positivity
        linarith only [h1, h2]
    have htop_split1 : (∫ τ in t₁..s,
        (|B τ (r - s + τ)| + (r - s + τ) * |angularCurrent f τ (r - s + τ)|)) ≤
        (∫ τ in t₁..s, supNormIcc (fun r' ↦ B τ r') r₁ r₂) +
          ∫ τ in t₁..s, (r - s + τ) * |angularCurrent f τ (r - s + τ)| := by
      have hcB : ContinuousOn (fun τ ↦ |B τ (r - s + τ)|) (Icc t₁ s) :=
        (hB_c1.continuousOn.comp
          (continuousOn_id.prodMk ((continuousOn_const (c := r - s)).add continuousOn_id))
          fun τ (hτ : τ ∈ Icc t₁ s) ↦ ⟨⟨ht₁_m.1.trans hτ.1, hτ.2.trans hs.2⟩,
            radius_along_left_mem_Icc hr_m hτ⟩).abs
      have hcj : ContinuousOn (fun τ ↦ (r - s + τ) * |angularCurrent f τ (r - s + τ)|)
          (Icc t₁ s) :=
        ((continuousOn_const (c := r - s)).add continuousOn_id).fun_mul
          ((hjθ_cont.comp
            (continuousOn_id.prodMk ((continuousOn_const (c := r - s)).add continuousOn_id))
            fun τ (hτ : τ ∈ Icc t₁ s) ↦ ⟨⟨ht₁_m.1.trans hτ.1, hτ.2.trans hs.2⟩,
              radius_along_left_mem_Icc hr_m hτ⟩).abs)
      rw [intervalIntegral.integral_add (hcB.intervalIntegrable_of_Icc (μ := volume) ht₁_m.2)
        (hcj.intervalIntegrable_of_Icc (μ := volume) ht₁_m.2)]
      refine add_le_add (intervalIntegral.integral_mono_on ht₁_m.2
        (hcB.intervalIntegrable_of_Icc (μ := volume) ht₁_m.2)
        ((hsupB_cont.mono (Icc_subset_Icc ht₁_m.1 hs.2)).intervalIntegrable_of_Icc
          (μ := volume) ht₁_m.2) fun τ hτ ↦ le_supNormIcc_of_continuousOn
          (hB_c1.continuousOn.comp ((continuousOn_const (c := τ)).prodMk continuousOn_id)
            fun r' hr' ↦ ⟨⟨ht₁_m.1.trans hτ.1, hτ.2.trans hs.2⟩, hr'⟩)
          (radius_along_left_mem_Icc hr_m hτ)) le_rfl
    have htop_split2 : (∫ τ in t₂..s,
        (|B τ (r + s - τ)| + (r + s - τ) * |angularCurrent f τ (r + s - τ)|)) ≤
        (∫ τ in t₂..s, supNormIcc (fun r' ↦ B τ r') r₁ r₂) +
          ∫ τ in t₂..s, (r + s - τ) * |angularCurrent f τ (r + s - τ)| := by
      have hcB : ContinuousOn (fun τ ↦ |B τ (r + s - τ)|) (Icc t₂ s) :=
        (hB_c1.continuousOn.comp
          (continuousOn_id.prodMk ((continuousOn_const (c := r + s)).sub continuousOn_id))
          fun τ (hτ : τ ∈ Icc t₂ s) ↦ ⟨⟨ht₂_m.1.trans hτ.1, hτ.2.trans hs.2⟩,
            radius_along_right_mem_Icc hr_m hτ⟩).abs
      have hcj : ContinuousOn (fun τ ↦ (r + s - τ) * |angularCurrent f τ (r + s - τ)|)
          (Icc t₂ s) :=
        ((continuousOn_const (c := r + s)).sub continuousOn_id).fun_mul
          ((hjθ_cont.comp
            (continuousOn_id.prodMk ((continuousOn_const (c := r + s)).sub continuousOn_id))
            fun τ (hτ : τ ∈ Icc t₂ s) ↦ ⟨⟨ht₂_m.1.trans hτ.1, hτ.2.trans hs.2⟩,
              radius_along_right_mem_Icc hr_m hτ⟩).abs)
      rw [intervalIntegral.integral_add (hcB.intervalIntegrable_of_Icc (μ := volume) ht₂_m.2)
        (hcj.intervalIntegrable_of_Icc (μ := volume) ht₂_m.2)]
      refine add_le_add (intervalIntegral.integral_mono_on ht₂_m.2
        (hcB.intervalIntegrable_of_Icc (μ := volume) ht₂_m.2)
        ((hsupB_cont.mono (Icc_subset_Icc ht₂_m.1 hs.2)).intervalIntegrable_of_Icc
          (μ := volume) ht₂_m.2) fun τ hτ ↦ le_supNormIcc_of_continuousOn
          (hB_c1.continuousOn.comp ((continuousOn_const (c := τ)).prodMk continuousOn_id)
            fun r' hr' ↦ ⟨⟨ht₂_m.1.trans hτ.1, hτ.2.trans hs.2⟩, hr'⟩)
          (radius_along_right_mem_Icc hr_m hτ)) le_rfl
    have htop_j : (∫ τ in t₁..s, (r - s + τ) * |angularCurrent f τ (r - s + τ)|) +
        (∫ τ in t₂..s, (r + s - τ) * |angularCurrent f τ (r + s - τ)|) ≤ U := by
      rcases le_or_gt r (medianRadius r₁ r₂) with hrm | hrm
      · have hc := angularCurrent_cone_bound_le hr₁ hr hT hvlasov hmaxwell hnonneg hsupp hbdry
          hbdry_Eθ s hs r hr_m hrm
        have he := energy_slice_le_init_add_flux hr₁ hr hT hvlasov hmaxwell hsupp hbdry hbdry_Eθ
          hs ht₂_m
        have ht₂₁ : t₂ ≤ t₁ := charHitTimeRight_le_charHitTimeLeft hrm
        have hfl : (∫ τ in t₂..t₁, r₁ * (Eb τ r₁ * B τ r₁)) ≤ r₂ * Fb := by
          have h1 := (le_abs_self _).trans
            ((intervalIntegral.abs_integral_le_integral_abs ht₂₁).trans
            (intervalIntegral.integral_mono_on ht₂₁
              ((((continuousOn_const (c := r₁)).fun_mul (hEb1_s.fun_mul
                (hB1.mono (Icc_subset_Icc le_rfl hs.2)))).mono
                (Icc_subset_Icc ht₂_m.1 ht₁_m.2)).abs.intervalIntegrable_of_Icc
                (μ := volume) ht₂₁)
              (((continuousOn_const (c := r₂)).fun_mul
                (hg_f.mono (Icc_subset_Icc ht₂_m.1 ht₁_m.2))).intervalIntegrable_of_Icc
                (μ := volume) ht₂₁) fun τ _ ↦ by
                rw [abs_mul, abs_mul, abs_of_nonneg hr₁.le]
                exact mul_le_mul hr.le
                  (by linarith [mul_nonneg (abs_nonneg (Eb τ r₂)) (abs_nonneg (B τ r₂))])
                  (by positivity) hr₂.le))
          have hc_mul : (∫ τ in t₂..t₁, r₂ * (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|)) =
              r₂ * ∫ τ in t₂..t₁, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|) :=
            intervalIntegral.integral_const_mul r₂ _
          rw [hc_mul] at h1
          have hadj1 := intervalIntegral.integral_add_adjacent_intervals
            ((hg_f.mono (Icc_subset_Icc le_rfl ht₂_m.2)).intervalIntegrable_of_Icc
              (μ := volume) ht₂_m.1)
            ((hg_f.mono (Icc_subset_Icc ht₂_m.1 ht₁_m.2)).intervalIntegrable_of_Icc
              (μ := volume) ht₂₁)
          have hadj2 := intervalIntegral.integral_add_adjacent_intervals
            ((hg_f.mono (Icc_subset_Icc le_rfl ht₁_m.2)).intervalIntegrable_of_Icc
              (μ := volume) ht₁_m.1)
            ((hg_f.mono (Icc_subset_Icc ht₁_m.1 le_rfl)).intervalIntegrable_of_Icc
              (μ := volume) ht₁_m.2)
          have hn1 := intervalIntegral.integral_nonneg (μ := volume) ht₂_m.1
            fun τ (_ : τ ∈ Icc 0 t₂) ↦
            show 0 ≤ |Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂| by positivity
          have hn2 := intervalIntegral.integral_nonneg (μ := volume) ht₁_m.2
            fun τ (_ : τ ∈ Icc t₁ s) ↦
            show 0 ≤ |Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂| by positivity
          exact h1.trans (mul_le_mul_of_nonneg_left (by dsimp only [Fb]; linarith) hr₂.le)
        dsimp only [U, E₀_int, Fb] at he hfl ⊢; linarith only [hc, he, hfl]
      · have hc := angularCurrent_cone_bound_ge hr₁ hr hT hvlasov hmaxwell hnonneg hsupp hbdry
          hbdry_Eθ s hs r hr_m hrm.le
        have he := energy_slice_le_init_add_flux hr₁ hr hT hvlasov hmaxwell hsupp hbdry hbdry_Eθ
          hs ht₁_m
        have ht₁₂ : t₁ ≤ t₂ := charHitTimeLeft_le_charHitTimeRight hrm.le
        rw [intervalIntegral.integral_symm t₁ t₂] at hc
        have hfl : -(∫ τ in t₁..t₂, r₂ * (Eb τ r₂ * B τ r₂)) ≤ r₂ * Fb := by
          have h1 := (neg_le_abs _).trans
            ((intervalIntegral.abs_integral_le_integral_abs ht₁₂).trans
            (intervalIntegral.integral_mono_on ht₁₂
              ((((continuousOn_const (c := r₂)).fun_mul (hEb2_s.fun_mul
                (hB2.mono (Icc_subset_Icc le_rfl hs.2)))).mono
                (Icc_subset_Icc ht₁_m.1 ht₂_m.2)).abs.intervalIntegrable_of_Icc
                (μ := volume) ht₁₂)
              (((continuousOn_const (c := r₂)).fun_mul
                (hg_f.mono (Icc_subset_Icc ht₁_m.1 ht₂_m.2))).intervalIntegrable_of_Icc
                (μ := volume) ht₁₂) fun τ _ ↦ by
                rw [abs_mul, abs_mul, abs_of_nonneg hr₂.le]
                exact mul_le_mul_of_nonneg_left
                  (by linarith [mul_nonneg (abs_nonneg (Eb τ r₁)) (abs_nonneg (B τ r₁))]) hr₂.le))
          have hc_mul : (∫ τ in t₁..t₂, r₂ * (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|)) =
              r₂ * ∫ τ in t₁..t₂, (|Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂|) :=
            intervalIntegral.integral_const_mul r₂ _
          rw [hc_mul] at h1
          have hadj1 := intervalIntegral.integral_add_adjacent_intervals
            ((hg_f.mono (Icc_subset_Icc le_rfl ht₁_m.2)).intervalIntegrable_of_Icc
              (μ := volume) ht₁_m.1)
            ((hg_f.mono (Icc_subset_Icc ht₁_m.1 ht₂_m.2)).intervalIntegrable_of_Icc
              (μ := volume) ht₁₂)
          have hadj2 := intervalIntegral.integral_add_adjacent_intervals
            ((hg_f.mono (Icc_subset_Icc le_rfl ht₂_m.2)).intervalIntegrable_of_Icc
              (μ := volume) ht₂_m.1)
            ((hg_f.mono (Icc_subset_Icc ht₂_m.1 le_rfl)).intervalIntegrable_of_Icc
              (μ := volume) ht₂_m.2)
          have hn1 := intervalIntegral.integral_nonneg (μ := volume) ht₁_m.1
            fun τ (_ : τ ∈ Icc 0 t₁) ↦
            show 0 ≤ |Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂| by positivity
          have hn2 := intervalIntegral.integral_nonneg (μ := volume) ht₂_m.2
            fun τ (_ : τ ∈ Icc t₂ s) ↦
            show 0 ≤ |Eb τ r₁| * |B τ r₁| + |Eb τ r₂| * |B τ r₂| by positivity
          exact h1.trans (mul_le_mul_of_nonneg_left (by dsimp only [Fb]; linarith) hr₂.le)
        dsimp only [U, E₀_int, Fb] at he hfl ⊢
        change _ ≤ _ + -(∫ τ in t₁..t₂, r₂ * (Eb τ r₂ * B τ r₂)) at hc
        linarith only [hc, he, hfl]
    have hadj_B1 := intervalIntegral.integral_add_adjacent_intervals
      ((hsupB_cont.mono (Icc_subset_Icc le_rfl ht₁_T.2)).intervalIntegrable_of_Icc
        (μ := volume) ht₁_m.1)
      ((hsupB_cont.mono (Icc_subset_Icc ht₁_m.1 hs.2)).intervalIntegrable_of_Icc
        (μ := volume) ht₁_m.2)
    have hadj_B2 := intervalIntegral.integral_add_adjacent_intervals
      ((hsupB_cont.mono (Icc_subset_Icc le_rfl ht₂_T.2)).intervalIntegrable_of_Icc
        (μ := volume) ht₂_m.1)
      ((hsupB_cont.mono (Icc_subset_Icc ht₂_m.1 hs.2)).intervalIntegrable_of_Icc
        (μ := volume) ht₂_m.2)
    have hP_sum := abs_charPlus_apex_sum_le hr₁ hr hT hvlasov hmaxwell hEθ₀ hB₀ hbdry_Eθ
      hnonneg hsupp hbdry hs hr_m hEθ₀_cont hB₀_cont he_cont0 hEb1_s hEb2_s hB1 hB2 hg_f
      hN_pos hs_le_NL
    have hB_est := abs_B_le_charPlus_sum hr₁ hr hT hmaxwell hs hr_m
    have hE_est := abs_Eθ_le_charPlus_diff hr₁ hr hT hmaxwell hs hr_m
    set RHS_num : ℝ := |charPlus Eθ B t₁ (r - s + t₁)| + |charPlus Eθ B t₂ (r + s - t₂)| +
      2 * r₂ * |Eθ t₂ (r + s - t₂)| +
      (∫ τ in t₁..s, (|B τ (r - s + τ)| + (r - s + τ) * |angularCurrent f τ (r - s + τ)|)) +
      ∫ τ in t₂..s, (|B τ (r + s - τ)| + (r + s - τ) * |angularCurrent f τ (r + s - τ)|)
    have hnum_le : RHS_num ≤ 2 * r₁ * (fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s +
        fieldGrowthRate r₁ r₂ Eb s * IB) := by
      have h1 : RHS_num ≤
          2 * r₂ * (2 * supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂ +
            (4 * (N : ℝ) + 2) * boundarySupNorm r₁ r₂ Eb s) +
            2 * (N : ℝ) * U + 2 * IB := by
        dsimp only [RHS_num, IB] at *
        linarith only [hP_sum, hEθ_t₂, htop_split1, htop_split2, htop_j, hadj_B1, hadj_B2]
      have hNU : 2 * (N : ℝ) * U ≤
          2 * (N : ℝ) * K_init + 8 * r₂ * (N : ℝ) * boundarySupNorm r₁ r₂ Eb s * IB := by
        have hU_le : U ≤ K_init + 4 * r₂ * boundarySupNorm r₁ r₂ Eb s * IB := by
          dsimp only [U]
          have h2Fb : 2 * r₂ * Fb ≤ 4 * r₂ * boundarySupNorm r₁ r₂ Eb s * IB := by
            calc 2 * r₂ * Fb ≤ 2 * r₂ * (2 * boundarySupNorm r₁ r₂ Eb s * IB) :=
                  mul_le_mul_of_nonneg_left hFb_le (by positivity)
              _ = 4 * r₂ * boundarySupNorm r₁ r₂ Eb s * IB := by ring
          linarith only [hEinit, h2Fb]
        have hN_nn : (0 : ℝ) ≤ 2 * (N : ℝ) := by positivity
        calc 2 * (N : ℝ) * U ≤
              2 * (N : ℝ) * (K_init + 4 * r₂ * boundarySupNorm r₁ r₂ Eb s * IB) :=
              mul_le_mul_of_nonneg_left hU_le hN_nn
          _ = 2 * (N : ℝ) * K_init + 8 * r₂ * (N : ℝ) * boundarySupNorm r₁ r₂ Eb s * IB := by ring
      have hident : 2 * r₂ * (2 * supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂ +
            (4 * (N : ℝ) + 2) * boundarySupNorm r₁ r₂ Eb s) +
          (N : ℝ) * (2 * K_init) + 2 * IB +
          8 * r₂ * (N : ℝ) * boundarySupNorm r₁ r₂ Eb s * IB ≤
          2 * r₁ * (fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s +
            fieldGrowthRate r₁ r₂ Eb s * IB) := by
        rw [fieldGrowthAmp_apply, fieldGrowthRate_apply]
        dsimp only [N, K_init]
        have hM_nn : 0 ≤ r₂ ^ 2 * (N : ℝ) *
            (radialFieldBound r₁ r₂ lam f₀ ^ 2 + supNormIcc Eθ₀ r₁ r₂ ^ 2 +
              supNormIcc B₀ r₁ r₂ ^ 2) := by positivity
        have hr_eq : 2 * r₁ * ((r₂ / r₁) * (2 * supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂ +
            (4 * (⌈s / (r₂ - r₁)⌉₊ : ℝ) + 2) * boundarySupNorm r₁ r₂ Eb s) +
            (1 / (2 * r₁)) * (2 * r₂ ^ 2 * (⌈s / (r₂ - r₁)⌉₊ : ℝ) *
              (radialFieldBound r₁ r₂ lam f₀ ^ 2 + supNormIcc Eθ₀ r₁ r₂ ^ 2 +
                supNormIcc B₀ r₁ r₂ ^ 2) +
              2 * (⌈s / (r₂ - r₁)⌉₊ : ℝ) * radialEnergyL1 r₁ r₂ f₀) +
            (1 / r₁) * (1 + 4 * r₂ * (⌈s / (r₂ - r₁)⌉₊ : ℝ) * boundarySupNorm r₁ r₂ Eb s) * IB) =
            2 * r₂ * (2 * supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂ +
              (4 * (⌈s / (r₂ - r₁)⌉₊ : ℝ) + 2) * boundarySupNorm r₁ r₂ Eb s) +
              (2 * r₂ ^ 2 * (⌈s / (r₂ - r₁)⌉₊ : ℝ) *
                (radialFieldBound r₁ r₂ lam f₀ ^ 2 + supNormIcc Eθ₀ r₁ r₂ ^ 2 +
                  supNormIcc B₀ r₁ r₂ ^ 2) +
              2 * (⌈s / (r₂ - r₁)⌉₊ : ℝ) * radialEnergyL1 r₁ r₂ f₀) +
              2 * (1 + 4 * r₂ * (⌈s / (r₂ - r₁)⌉₊ : ℝ) * boundarySupNorm r₁ r₂ Eb s) * IB := by
          field_simp [hr₁.ne']
        rw [hr_eq]
        have hlhs : (⌈s / (r₂ - r₁)⌉₊ : ℝ) * (2 * ((1 / 2) * (r₂ ^ 2 *
            (radialFieldBound r₁ r₂ lam f₀ ^ 2 + supNormIcc Eθ₀ r₁ r₂ ^ 2 +
              supNormIcc B₀ r₁ r₂ ^ 2)) + radialEnergyL1 r₁ r₂ f₀)) =
            r₂ ^ 2 * (⌈s / (r₂ - r₁)⌉₊ : ℝ) *
              (radialFieldBound r₁ r₂ lam f₀ ^ 2 + supNormIcc Eθ₀ r₁ r₂ ^ 2 +
                supNormIcc B₀ r₁ r₂ ^ 2) +
            2 * (⌈s / (r₂ - r₁)⌉₊ : ℝ) * radialEnergyL1 r₁ r₂ f₀ := by ring
        have hrhs : 2 * (1 + 4 * r₂ * (⌈s / (r₂ - r₁)⌉₊ : ℝ) * boundarySupNorm r₁ r₂ Eb s) * IB =
            2 * IB + 8 * r₂ * (⌈s / (r₂ - r₁)⌉₊ : ℝ) * boundarySupNorm r₁ r₂ Eb s * IB := by ring
        linarith only [hM_nn, hlhs, hrhs]
      linarith only [h1, hNU, hident]
    have hdiv : (1 / (2 * r₁)) * RHS_num ≤
        fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s + fieldGrowthRate r₁ r₂ Eb s * IB :=
      (mul_le_mul_of_nonneg_left hnum_le (by positivity : 0 ≤ 1 / (2 * r₁))).trans_eq
        (by field_simp [hr₁.ne'])
    exact ⟨hB_est.trans hdiv, hE_est.trans hdiv⟩

private theorem fieldGrowth_mono {r₁ r₂ T lam : ℝ} {f₀ : ℝ → Vec2 → ℝ}
    {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ} {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B)
    (hnonneg : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p)
    (hsupp : ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    (hbdry : ∀ t ∈ Icc 0 T, ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 t) :
    0 ≤ fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s ∧
    fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s ≤ fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t ∧
    fieldGrowthRate r₁ r₂ Eb s ≤ fieldGrowthRate r₁ r₂ Eb t := by
  have hs_T : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have hib := hibvp; rw [isVlasovMaxwellIBVPOn_iff] at hib
  obtain ⟨_, hmaxwell, _, _, _, _, hbdry_Eθ, _⟩ := hib
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hL : 0 < r₂ - r₁ := sub_pos.mpr hr
  have hbn_mono := boundarySupNorm_mono_of_maxwell hr hT hmaxwell hbdry_Eθ hs.1 hs.2 ht.2
  have hceil_mono : (⌈s / (r₂ - r₁)⌉₊ : ℝ) ≤ (⌈t / (r₂ - r₁)⌉₊ : ℝ) := by
    exact_mod_cast Nat.ceil_mono ((div_le_div_iff_of_pos_right hL).mpr hs.2)
  have hbn_nn := boundarySupNorm_nonneg r₁ r₂ Eb hs.1
  have hEr_nn : 0 ≤ radialFieldBound r₁ r₂ lam f₀ :=
    (abs_nonneg _).trans (abs_radialElectricField_le hr₁ hr hT hibvp hnonneg hsupp hbdry s hs_T
      r₁ ⟨le_rfl, hr.le⟩)
  have hkin_nn : 0 ≤ radialEnergyL1 r₁ r₂ f₀ := by
    rw [radialEnergyL1_apply]
    exact intervalIntegral.integral_nonneg hr.le fun r' hr' ↦
      MeasureTheory.integral_nonneg fun p ↦
        mul_nonneg (mul_nonneg (hr₁.le.trans hr'.1) (MeasureTheory.lorentzFactor_pos p).le)
          (abs_nonneg (f₀ r' p))
  have hM_nn : 0 ≤ radialFieldBound r₁ r₂ lam f₀ ^ 2 +
      supNormIcc Eθ₀ r₁ r₂ ^ 2 + supNormIcc B₀ r₁ r₂ ^ 2 := by positivity
  have hE0_nn : 0 ≤ supNormIcc Eθ₀ r₁ r₂ := supNormIcc_nonneg hr.le
  have hB0_nn : 0 ≤ supNormIcc B₀ r₁ r₂ := supNormIcc_nonneg hr.le
  refine ⟨?_, ?_, ?_⟩
  · rw [fieldGrowthAmp_apply]
    have h1 : 0 ≤ (r₂ / r₁) * (2 * supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂ +
        (4 * (⌈s / (r₂ - r₁)⌉₊ : ℝ) + 2) * boundarySupNorm r₁ r₂ Eb s) := by positivity
    have h2 : 0 ≤ (1 / (2 * r₁)) * (2 * r₂ ^ 2 * (⌈s / (r₂ - r₁)⌉₊ : ℝ) *
        (radialFieldBound r₁ r₂ lam f₀ ^ 2 + supNormIcc Eθ₀ r₁ r₂ ^ 2 +
          supNormIcc B₀ r₁ r₂ ^ 2) + 2 * (⌈s / (r₂ - r₁)⌉₊ : ℝ) * radialEnergyL1 r₁ r₂ f₀) := by
      positivity
    linarith only [h1, h2]
  · rw [fieldGrowthAmp_apply, fieldGrowthAmp_apply]
    have hprod1 : (4 * (⌈s / (r₂ - r₁)⌉₊ : ℝ) + 2) * boundarySupNorm r₁ r₂ Eb s ≤
        (4 * (⌈t / (r₂ - r₁)⌉₊ : ℝ) + 2) * boundarySupNorm r₁ r₂ Eb t :=
      mul_le_mul (by linarith) hbn_mono hbn_nn (by positivity)
    have h1 : (r₂ / r₁) * (2 * supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂ +
          (4 * (⌈s / (r₂ - r₁)⌉₊ : ℝ) + 2) * boundarySupNorm r₁ r₂ Eb s) ≤
        (r₂ / r₁) * (2 * supNormIcc Eθ₀ r₁ r₂ + supNormIcc B₀ r₁ r₂ +
          (4 * (⌈t / (r₂ - r₁)⌉₊ : ℝ) + 2) * boundarySupNorm r₁ r₂ Eb t) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (1 / (2 * r₁)) * (2 * r₂ ^ 2 * (⌈s / (r₂ - r₁)⌉₊ : ℝ) *
            (radialFieldBound r₁ r₂ lam f₀ ^ 2 + supNormIcc Eθ₀ r₁ r₂ ^ 2 +
              supNormIcc B₀ r₁ r₂ ^ 2) +
          2 * (⌈s / (r₂ - r₁)⌉₊ : ℝ) * radialEnergyL1 r₁ r₂ f₀) ≤
        (1 / (2 * r₁)) * (2 * r₂ ^ 2 * (⌈t / (r₂ - r₁)⌉₊ : ℝ) *
            (radialFieldBound r₁ r₂ lam f₀ ^ 2 + supNormIcc Eθ₀ r₁ r₂ ^ 2 +
              supNormIcc B₀ r₁ r₂ ^ 2) +
          2 * (⌈t / (r₂ - r₁)⌉₊ : ℝ) * radialEnergyL1 r₁ r₂ f₀) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hceil_mono (by positivity)) hM_nn)
        (mul_le_mul_of_nonneg_right (by linarith) hkin_nn)) (by positivity)
    linarith only [h1, h2]
  · rw [fieldGrowthRate_apply, fieldGrowthRate_apply]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hp := mul_le_mul (mul_le_mul_of_nonneg_left hceil_mono (by positivity : 0 ≤ 4 * r₂))
      hbn_mono hbn_nn (by positivity)
    linarith only [hp]

/-! ### 2. Pre-Grönwall integral bound and Proposition 2.7 -/

/-- Key pre-Grönwall integral inequality for $\|B(s)\|_{L^\infty([r_1, r_2])}$ and
$\|E_\theta(s)\|_{L^\infty([r_1, r_2])}$ on $0 \le s \le t \le T$. -/
theorem supNormIcc_B_le_integral_bound {r₁ r₂ T lam : ℝ} {f₀ : ℝ → Vec2 → ℝ}
    {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B)
    (hnonneg : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p)
    (hsupp : ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    (hbdry : ∀ t ∈ Icc 0 T, ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0)
    {t s : ℝ} (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 t) :
    supNormIcc (fun r ↦ B s r) r₁ r₂ ≤
      fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t +
        fieldGrowthRate r₁ r₂ Eb t * (∫ τ in (0 : ℝ)..s, supNormIcc (fun r ↦ B τ r) r₁ r₂) ∧
    supNormIcc (fun r ↦ Eθ s r) r₁ r₂ ≤
      fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t +
        fieldGrowthRate r₁ r₂ Eb t * ∫ τ in (0 : ℝ)..s, supNormIcc (fun r ↦ B τ r) r₁ r₂ := by
  have hs_T : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  obtain ⟨hB_at, hE_at⟩ := supNormIcc_B_and_Eθ_le_integral_bound_at hr₁ hr hT hibvp hnonneg
    hsupp hbdry hs_T
  obtain ⟨_, hamp_mono, hrate_mono⟩ := fieldGrowth_mono hr₁ hr hT hibvp hnonneg hsupp hbdry ht hs
  have hIB_nn : 0 ≤ ∫ τ in (0 : ℝ)..s, supNormIcc (fun r ↦ B τ r) r₁ r₂ :=
    intervalIntegral.integral_nonneg hs.1 fun τ _ ↦ supNormIcc_nonneg hr.le
  have hmul_IB := mul_le_mul_of_nonneg_right hrate_mono hIB_nn
  exact ⟨by linarith only [hB_at, hamp_mono, hmul_IB],
    by linarith only [hE_at, hamp_mono, hmul_IB]⟩

/-- A priori $L^\infty$ bounds on $E_\theta$ and $B$ on $[0, t] \times [r_1, r_2]$ via Grönwall's
inequality. -/
theorem abs_Eθ_and_B_le {r₁ r₂ T lam : ℝ} {f₀ : ℝ → Vec2 → ℝ}
    {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B)
    (hnonneg : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p)
    (hsupp : ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    (hbdry : ∀ t ∈ Icc 0 T, ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0) :
    ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 t, ∀ r ∈ Icc r₁ r₂,
      |B s r| ≤ fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t *
        Real.exp (fieldGrowthRate r₁ r₂ Eb t * t) ∧
      |Eθ s r| ≤ fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t *
        Real.exp (fieldGrowthRate r₁ r₂ Eb t * t) := by
  have hib := hibvp; rw [isVlasovMaxwellIBVPOn_iff] at hib
  obtain ⟨_, hmaxwell, _, _, _, _, _, _⟩ := hib
  have hmw := hmaxwell; rw [isMaxwellSolutionOn_def] at hmw
  obtain ⟨_, hEθ_c1, hB_c1, _, _, _, _⟩ := hmw
  set g : ℝ → ℝ := fun τ ↦ supNormIcc (fun r' ↦ B τ r') r₁ r₂
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    supNormIcc_slice_continuousOn hT.le hr.le hB_c1.continuousOn
  set G : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, g τ
  intro t ht s hs r hr_m
  have hs_T : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  set Ctilde : ℝ := fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t
  set C : ℝ := fieldGrowthRate r₁ r₂ Eb t
  have hC_pos : 0 < C := fieldGrowthRate_pos hr₁ hr Eb ht.1
  have hG_cont : ContinuousOn G (Icc 0 t) :=
    intervalIntegral.continuousOn_integral_upper_of_continuousOn (F := fun τ _ ↦ g τ)
      (hg_cont.comp continuousOn_fst fun q hq ↦ hq.1)
      ⟨le_rfl, hT.le⟩ continuousOn_id fun τ hτ ↦ ⟨hτ.1, hτ.2.trans ht.2⟩
  have hG_deriv : ∀ u ∈ Ioo 0 t, HasDerivAt G (g u) u := fun u hu ↦ by
    have hu_T : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le.trans ht.2⟩
    exact intervalIntegral.integral_hasDerivAt_right
      ((hg_cont.mono (Icc_subset_Icc le_rfl hu_T.2)).intervalIntegrable_of_Icc
        (μ := volume) hu_T.1)
      ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u
        ⟨hu.1, hu.2.trans_le ht.2⟩)
      ((hg_cont u hu_T).continuousAt (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2)))
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (a := 0) (b := t) (t₀ := 0)
    (δ := 0) (K := C) (ε := Ctilde) ⟨le_rfl, ht.1⟩ hG_cont hG_deriv
    (by simp [G]) (fun u hu ↦ by
      have hu_m : u ∈ Icc 0 t := ⟨hu.1.le, hu.2.le⟩
      have hb := (supNormIcc_B_le_integral_bound hr₁ hr hT hibvp hnonneg hsupp hbdry ht hu_m).1
      have hg_nn : 0 ≤ g u := supNormIcc_nonneg hr.le
      have hG_nn : 0 ≤ G u := intervalIntegral.integral_nonneg hu.1.le fun _ _ ↦
        supNormIcc_nonneg hr.le
      rw [Real.norm_of_nonneg hg_nn, Real.norm_of_nonneg hG_nn]
      dsimp only [g, G, Ctilde, C] at hb ⊢; linarith only [hb]) s hs
  have hG_nn : 0 ≤ G s := intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ supNormIcc_nonneg hr.le
  rw [Real.norm_of_nonneg hG_nn, sub_zero, abs_of_nonneg hs.1,
    gronwallBound_of_K_ne_0 hC_pos.ne'] at hgron
  simp only [zero_mul, zero_add] at hgron
  have hCG : C * G s ≤ Ctilde * (Real.exp (C * s) - 1) := by
    have hm := mul_le_mul_of_nonneg_left hgron hC_pos.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hC_pos.ne'] at hm
  obtain ⟨hb_B, hb_E⟩ := supNormIcc_B_le_integral_bound hr₁ hr hT hibvp hnonneg hsupp hbdry ht hs
  have hCtilde_nn : 0 ≤ Ctilde :=
    (fieldGrowth_mono hr₁ hr hT hibvp hnonneg hsupp hbdry ht ⟨le_rfl, ht.1⟩).1.trans
      (fieldGrowth_mono hr₁ hr hT hibvp hnonneg hsupp hbdry ht ⟨le_rfl, ht.1⟩).2.1
  have hexp_mono : Real.exp (C * s) ≤ Real.exp (C * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hC_pos.le)
  have hsup_B : supNormIcc (fun r' ↦ B s r') r₁ r₂ ≤ Ctilde * Real.exp (C * t) := by
    calc supNormIcc (fun r' ↦ B s r') r₁ r₂ ≤ Ctilde + C * G s := hb_B
      _ ≤ Ctilde + Ctilde * (Real.exp (C * s) - 1) := by linarith only [hCG]
      _ = Ctilde * Real.exp (C * s) := by ring
      _ ≤ Ctilde * Real.exp (C * t) := mul_le_mul_of_nonneg_left hexp_mono hCtilde_nn
  have hsup_E : supNormIcc (fun r' ↦ Eθ s r') r₁ r₂ ≤ Ctilde * Real.exp (C * t) := by
    calc supNormIcc (fun r' ↦ Eθ s r') r₁ r₂ ≤ Ctilde + C * G s := hb_E
      _ ≤ Ctilde + Ctilde * (Real.exp (C * s) - 1) := by linarith only [hCG]
      _ = Ctilde * Real.exp (C * s) := by ring
      _ ≤ Ctilde * Real.exp (C * t) := mul_le_mul_of_nonneg_left hexp_mono hCtilde_nn
  have hpt_B := le_supNormIcc_of_continuousOn
    (hB_c1.continuousOn.comp ((continuousOn_const (c := s)).prodMk continuousOn_id)
      fun r' hr' ↦ ⟨hs_T, hr'⟩) hr_m
  have hpt_E := le_supNormIcc_of_continuousOn
    (hEθ_c1.continuousOn.comp ((continuousOn_const (c := s)).prodMk continuousOn_id)
      fun r' hr' ↦ ⟨hs_T, hr'⟩) hr_m
  exact ⟨hpt_B.trans hsup_B, hpt_E.trans hsup_E⟩

/-- Combined a priori $L^\infty$ bound on the electric field $\sqrt{E_r^2 + E_\theta^2}$ and
magnetic field $|B|$ in terms of `totalFieldAmp` and `fieldGrowthRate`. -/
theorem norm_electric_and_mag_le_totalFieldAmp {r₁ r₂ T lam : ℝ} {f₀ : ℝ → Vec2 → ℝ}
    {Eθ₀ B₀ : ℝ → ℝ} {Eb Bext : ℝ → ℝ → ℝ}
    {f : ℝ → ℝ → Vec2 → ℝ} {Er Eθ B : ℝ → ℝ → ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hT : 0 < T)
    (hibvp : IsVlasovMaxwellIBVPOn r₁ r₂ T lam f₀ Eθ₀ B₀ Eb Bext f Er Eθ B)
    (hnonneg : ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, 0 ≤ f t r p)
    (hsupp : ∃ Rp ≥ 0, ∀ t ∈ Icc 0 T, ∀ r ∈ Icc r₁ r₂, ∀ p : Vec2, Rp < ‖p‖ → f t r p = 0)
    (hbdry : ∀ t ∈ Icc 0 T, ∀ p : Vec2, f t r₁ p = 0 ∧ f t r₂ p = 0) :
    ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 t, ∀ r ∈ Icc r₁ r₂,
      Real.sqrt (Er s r ^ 2 + Eθ s r ^ 2) ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t * Real.exp (fieldGrowthRate r₁ r₂ Eb t * s) ∧
      |B s r| ≤
        totalFieldAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t * Real.exp (fieldGrowthRate r₁ r₂ Eb t * s) := by
  intro t ht s hs r hr_m
  have hs_T : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  obtain ⟨hB_s, hEθ_s⟩ := abs_Eθ_and_B_le hr₁ hr hT hibvp hnonneg hsupp hbdry s hs_T s
    ⟨hs.1, le_rfl⟩ r hr_m
  have hEr_s := abs_radialElectricField_le hr₁ hr hT hibvp hnonneg hsupp hbdry s hs_T r hr_m
  have hEr_nn : 0 ≤ radialFieldBound r₁ r₂ lam f₀ := (abs_nonneg _).trans hEr_s
  obtain ⟨hamp_s_nn, hamp_mono, hrate_mono⟩ :=
    fieldGrowth_mono hr₁ hr hT hibvp hnonneg hsupp hbdry ht hs
  have hexp_ge1 : 1 ≤ Real.exp (fieldGrowthRate r₁ r₂ Eb t * s) :=
    Real.one_le_exp (mul_nonneg (fieldGrowthRate_pos hr₁ hr Eb ht.1).le hs.1)
  have hexp_mono : Real.exp (fieldGrowthRate r₁ r₂ Eb s * s) ≤
      Real.exp (fieldGrowthRate r₁ r₂ Eb t * s) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hrate_mono hs.1)
  have hprod_le : fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb s *
      Real.exp (fieldGrowthRate r₁ r₂ Eb s * s) ≤
      fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t * Real.exp (fieldGrowthRate r₁ r₂ Eb t * s) :=
    mul_le_mul hamp_mono hexp_mono (Real.exp_pos _).le (hamp_s_nn.trans hamp_mono)
  have hsqrt_le : Real.sqrt (Er s r ^ 2 + Eθ s r ^ 2) ≤ |Er s r| + |Eθ s r| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : 0 ≤ 2 * (|Er s r| * |Eθ s r|) := by positivity
    nlinarith [sq_abs (Er s r), sq_abs (Eθ s r)]
  rw [totalFieldAmp_apply]
  constructor
  · calc Real.sqrt (Er s r ^ 2 + Eθ s r ^ 2)
        ≤ |Er s r| + |Eθ s r| := hsqrt_le
      _ ≤ radialFieldBound r₁ r₂ lam f₀ * 1 +
            fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t *
              Real.exp (fieldGrowthRate r₁ r₂ Eb t * s) := by
          linarith only [hEr_s, hEθ_s, hprod_le]
      _ ≤ radialFieldBound r₁ r₂ lam f₀ * Real.exp (fieldGrowthRate r₁ r₂ Eb t * s) +
            fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t *
              Real.exp (fieldGrowthRate r₁ r₂ Eb t * s) :=
          add_le_add_left (mul_le_mul_of_nonneg_left hexp_ge1 hEr_nn) _
      _ = (radialFieldBound r₁ r₂ lam f₀ + fieldGrowthAmp r₁ r₂ lam f₀ Eθ₀ B₀ Eb t) *
            Real.exp (fieldGrowthRate r₁ r₂ Eb t * s) := by ring
  · have hEr_exp : 0 ≤ radialFieldBound r₁ r₂ lam f₀ *
        Real.exp (fieldGrowthRate r₁ r₂ Eb t * s) := mul_nonneg hEr_nn (Real.exp_pos _).le
    nlinarith only [hB_s, hprod_le, hEr_exp]

end Papers.arxiv_2111_04583
