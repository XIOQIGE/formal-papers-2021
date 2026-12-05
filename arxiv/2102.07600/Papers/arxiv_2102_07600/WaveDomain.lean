module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Casey Rodriguez, "Longitudinal shock waves
   in a class of semi-infinite stretch-limited elastic strings", arXiv:2102.07600,
   https://arxiv.org/abs/2102.07600. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07600.ShockData
public import Papers.arxiv_2102_07600.WaveExtension

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Moving-Boundary d'Alembert Representation on the Extensible Region

Identification of classical shock solutions `(χ, N)` on `extensibleRegion σ (Icc 0 T)` (and on
half-open intervals `[0, T)`) with the global d'Alembert extension `barChi χ₀ χ₁ σ₀` via finite
speed of propagation along characteristic lines, together with derivative identifications and
verification of the `L^∞` velocity erratum in Definition 3.2 when `ζ > 0`.

## Main declarations

- `Papers.«arxiv-2102.07600».IsShockSolutionOn.eqOn_barChi`: finite-speed-of-propagation
  identification `χ = barChi χ₀ χ₁ σ₀` on `extensibleRegion σ (Icc 0 T)`.
- `Papers.«arxiv-2102.07600».IsShockSolutionOn.partialS_eq_barChi`,
  `Papers.«arxiv-2102.07600».IsShockSolutionOn.partialT_eq_barChi`,
  `Papers.«arxiv-2102.07600».IsShockSolutionOn.partialSS_eq_barChi`,
  `Papers.«arxiv-2102.07600».IsShockSolutionOn.partialST_eq_barChi`,
  `Papers.«arxiv-2102.07600».IsShockSolutionOn.partialTS_eq_barChi`: agreement of first and
  second partial derivatives with `barChi` on `extensibleRegion σ (Icc 0 T)`.
- `Papers.«arxiv-2102.07600».IsShockSolutionOnIco.exists_restrict`,
  `Papers.«arxiv-2102.07600».IsShockSolutionOnIco.eq_barChi`,
  `Papers.«arxiv-2102.07600».IsShockSolutionOnIco.partialS_eq_barChi`,
  `Papers.«arxiv-2102.07600».IsShockSolutionOnIco.partialT_eq_barChi`,
  `Papers.«arxiv-2102.07600».IsShockSolutionOnIco.mem_charDomain`: characteristic domain
  inclusion and `barChi` representation on half-open intervals `[0, T)`.
- `Papers.«arxiv-2102.07600».IsShockSolutionOn.not_memLp_top_partialT`: verification that
  `∂_t χ ∉ L^∞([0, ∞) × [0, T])` whenever `ζ > 0`.

## Source correspondence

- Finite-speed-of-propagation identification and characteristic representation:
  `LongMotionSLStrings2.tex`, Section 3.2 (proof of Theorem
  `\label{p:wellposedness}` and Proposition `\label{p:cont_criterion}`) and Section 4.2
  (`\label{eq:finite_speed}`).

## Formalization Notes

- In Definition 3.2 (`\label{d:diss_solution}`), `∂_t χ ∈ L^∞([0, ∞) × [0, T])` cannot hold when
  `ζ > 0` (`IsShockSolutionOn.not_memLp_top_partialT`), because `χ_t` grows linearly in `s` as
  `s → ∞`.
-/

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2102_07600

public section

private theorem eqOn_barChi_interior_and_gt {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hsol : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ)
    {s t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) (hs : σ t < s) :
    χ (s, t) = barChi χ₀ χ₁ σ₀ (s, t) := by
  have hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀) := hsol.contDiffOn_χ₀
  have hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀) := hsol.contDiffOn_χ₁
  let E : Set (ℝ × ℝ) := extensibleRegion σ (Set.Icc 0 T)
  let Ω : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < T ∧ σ q.2 < q.1}
  have hΩ_open : IsOpen Ω := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨x, r⟩ ⟨hr0, hrT, hrx⟩
    have hσ_cont : ContinuousAt σ r :=
      (hsol.hσ_smooth.continuousOn.continuousAt (Icc_mem_nhds hr0 hrT))
    have hsub_mem : {q : ℝ × ℝ | 0 < q.1 - σ q.2} ∈ 𝓝 (x, r) :=
      (continuousAt_fst.sub (hσ_cont.comp continuousAt_snd)).preimage_mem_nhds
        (Ioi_mem_nhds (sub_pos.mpr hrx))
    have hr_mem : {q : ℝ × ℝ | q.2 ∈ Set.Ioo 0 T} ∈ 𝓝 (x, r) :=
      continuousAt_snd.preimage_mem_nhds (Ioo_mem_nhds hr0 hrT)
    exact Filter.mem_of_superset (Filter.inter_mem hr_mem hsub_mem) fun q ⟨hq1, hq2⟩ ↦
      ⟨hq1.1, hq1.2, sub_pos.mp hq2⟩
  have hΩ_sub : Ω ⊆ E := fun q hq ↦ by
    change q ∈ extensibleRegion σ (Set.Icc 0 T)
    rw [mem_extensibleRegion]
    exact ⟨⟨hq.1.le, hq.2.1.le⟩, hq.2.2.le⟩
  have hE_uniq : UniqueDiffOn ℝ E := hsol.uniqueDiffOn_extensible
  have hfd_c1 : ContDiffOn ℝ 1 (fderivWithin ℝ χ E) E := by
    have h2 : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := by norm_num
    have hχ_s := hsol.hχ_smooth
    rw [h2] at hχ_s
    exact hχ_s.fderivWithin hE_uniq (by norm_num)
  have hσ_sub_mono : MonotoneOn (fun r ↦ σ r - r) (Set.Icc 0 T) := by
    have hσ_c1 : ContDiffOn ℝ 1 σ (Set.Icc 0 T) := hsol.hσ_smooth.of_le (by norm_num)
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 T) (hσ_c1.continuousOn.sub continuousOn_id)
    · intro r hr
      rw [interior_Icc] at hr
      have hnhds : Set.Icc 0 T ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
      have hdiff_at : DifferentiableAt ℝ σ r :=
        (hσ_c1.differentiableOn one_ne_zero r (Set.Ioo_subset_Icc_self hr)).differentiableAt hnhds
      exact (hdiff_at.sub differentiableAt_id).differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hnhds : Set.Icc 0 T ∈ 𝓝 r := Icc_mem_nhds hr.1 hr.2
      have hdiff_at : DifferentiableAt ℝ σ r :=
        (hσ_c1.differentiableOn one_ne_zero r (Set.Ioo_subset_Icc_self hr)).differentiableAt hnhds
      have h1 := hsol.hσ_deriv_gt_one r (Set.Ioo_subset_Icc_self hr)
      rw [derivWithin_of_mem_nhds hnhds] at h1
      have hd : deriv (σ - id) r = deriv σ r - 1 :=
        (hdiff_at.hasDerivAt.sub (hasDerivAt_id r)).deriv
      rw [hd]
      linarith
  have hfd_eq_on_Ω : ∀ q ∈ Ω, fderivWithin ℝ χ E q = fderiv ℝ χ q := fun q hq ↦
    fderivWithin_of_mem_nhds (Filter.mem_of_superset (hΩ_open.mem_nhds hq) hΩ_sub)
  have hfd_Ω_c1 : ContDiffOn ℝ 1 (fderiv ℝ χ) Ω :=
    (hfd_c1.mono hΩ_sub).congr fun q hq ↦ (hfd_eq_on_Ω q hq).symm
  have hχ_wave_Ω : ∀ q ∈ Ω,
      fderiv ℝ (fderiv ℝ χ) q ((0 : ℝ), (1 : ℝ)) ((0 : ℝ), (1 : ℝ)) =
        fderiv ℝ (fderiv ℝ χ) q ((1 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) ∧
      IsSymmSndFDerivAt ℝ χ q := by
    intro q hq
    have hq_nhds : Ω ∈ 𝓝 q := hΩ_open.mem_nhds hq
    have hχ_at : ContDiffAt ℝ 2 χ q := (hsol.hχ_smooth.mono hΩ_sub).contDiffAt hq_nhds
    have hsymm : IsSymmSndFDerivAt ℝ χ q := hχ_at.isSymmSndFDerivAt (by simp)
    have hfd_at : DifferentiableAt ℝ (fderiv ℝ χ) q :=
      (hfd_Ω_c1.differentiableOn one_ne_zero q hq).differentiableAt hq_nhds
    have hT_ev : partialT E χ =ᶠ[𝓝 q] fun p ↦ fderiv ℝ χ p (0, 1) := by
      filter_upwards [hq_nhds] with p hp
      rw [partialT_def, hfd_eq_on_Ω p hp]
    have hS_ev : partialS E χ =ᶠ[𝓝 q] fun p ↦ fderiv ℝ χ p (1, 0) := by
      filter_upwards [hq_nhds] with p hp
      rw [partialS_def, hfd_eq_on_Ω p hp]
    have hTT_eq : partialT E (partialT E χ) q = fderiv ℝ (fderiv ℝ χ) q (0, 1) (0, 1) := by
      rw [partialT_def, fderivWithin_of_mem_nhds (Filter.mem_of_superset hq_nhds hΩ_sub),
        hT_ev.fderiv_eq]
      have hc := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp q
        hfd_at.hasFDerivAt
      simpa [Function.comp_def] using congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (0, 1)) hc.fderiv
    have hSS_eq : partialS E (partialS E χ) q = fderiv ℝ (fderiv ℝ χ) q (1, 0) (1, 0) := by
      rw [partialS_def, fderivWithin_of_mem_nhds (Filter.mem_of_superset hq_nhds hΩ_sub),
        hS_ev.fderiv_eq]
      have hc := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp q
        hfd_at.hasFDerivAt
      simpa [Function.comp_def] using congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L (1, 0)) hc.fderiv
    have hw := hsol.hwave q (hΩ_sub hq)
    rw [hTT_eq, hSS_eq] at hw
    exact ⟨hw, hsymm⟩
  have hchar_val : ∀ τ ∈ Set.Ioo 0 t,
      fderiv ℝ χ (s - t + τ, τ) (1, 1) =
        derivWithin χ₀ (Set.Ici σ₀) (s - t + 2 * τ) + χ₁ (s - t + 2 * τ) := by
    intro τ hτ
    set z : ℝ := s - t + 2 * τ
    let g : ℝ → ℝ := fun r ↦ fderivWithin ℝ χ E (z - r, r) (1, 1)
    have hmem_E : ∀ r ∈ Set.Icc 0 τ, (z - r, r) ∈ E := by
      intro r hr
      change (z - r, r) ∈ extensibleRegion σ (Set.Icc 0 T)
      rw [mem_extensibleRegion]
      refine ⟨⟨hr.1, le_trans hr.2 (le_trans hτ.2.le htT)⟩, ?_⟩
      have hmono := hσ_sub_mono ⟨hr.1, le_trans hr.2 (le_trans hτ.2.le htT)⟩
        ⟨ht0.le, htT⟩ (le_trans hr.2 hτ.2.le)
      dsimp only at hmono ⊢
      dsimp only [z]
      linarith [hr.2]
    have hmem_Ω : ∀ r ∈ Set.Ioo 0 τ, (z - r, r) ∈ Ω := by
      intro r hr
      refine ⟨hr.1, lt_of_lt_of_le hr.2 (le_trans hτ.2.le htT), ?_⟩
      have hmono := hσ_sub_mono ⟨hr.1.le, le_trans hr.2.le (le_trans hτ.2.le htT)⟩
        ⟨ht0.le, htT⟩ (le_trans hr.2.le hτ.2.le)
      dsimp only at hmono
      dsimp only [z]
      linarith [hr.2]
    have hg_cont : ContinuousOn g (Set.Icc 0 τ) := by
      have hfd_eval : ContinuousOn (fun q ↦ fderivWithin ℝ χ E q ((1 : ℝ), (1 : ℝ))) E :=
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (1 : ℝ))).continuous.comp_continuousOn
          hfd_c1.continuousOn
      exact hfd_eval.comp (continuousOn_const.sub continuousOn_id |>.prodMk continuousOn_id)
        hmem_E
    have hg_deriv : ∀ r ∈ Set.Ioo 0 τ, HasDerivAt g 0 r := by
      intro r hr
      have hqr : (z - r, r) ∈ Ω := hmem_Ω r hr
      have hfd_at : DifferentiableAt ℝ (fderiv ℝ χ) (z - r, r) :=
        (hfd_Ω_c1.differentiableOn one_ne_zero (z - r, r) hqr).differentiableAt
          (hΩ_open.mem_nhds hqr)
      have hline : HasDerivAt (fun y : ℝ ↦ (z - y, y)) ((-1 : ℝ), (1 : ℝ)) r :=
        ((hasDerivAt_id r).const_sub z).prodMk (hasDerivAt_id r)
      have hcomp_base := HasFDerivAt.comp_hasDerivAt (f := fun y : ℝ ↦ (z - y, y)) r
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (1 : ℝ))).hasFDerivAt.comp
          (z - r, r) hfd_at.hasFDerivAt) hline
      have hcomp : HasDerivAt (fun y ↦ fderiv ℝ χ (z - y, y) (1, 1))
          (fderiv ℝ (fderiv ℝ χ) (z - r, r) (-1, 1) (1, 1)) r := by
        simpa [Function.comp_def] using hcomp_base
      have hzero : fderiv ℝ (fderiv ℝ χ) (z - r, r) (-1, 1) (1, 1) = 0 := by
        obtain ⟨hw, hsymm⟩ := hχ_wave_Ω (z - r, r) hqr
        have he1 : ((-1 : ℝ), (1 : ℝ)) = (0, 1) - (1, 0) := by ext <;> simp
        have he2 : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> simp
        rw [he1, he2, map_sub]
        simp only [sub_apply, map_add]
        rw [hw, hsymm.eq (1, 0) (0, 1)]
        ring
      have hev_eq : g =ᶠ[𝓝 r] fun y ↦ fderiv ℝ χ (z - y, y) (1, 1) := by
        have hopen : {y : ℝ | (z - y, y) ∈ Ω} ∈ 𝓝 r :=
          ((continuousAt_const.sub continuousAt_id).prodMk continuousAt_id).preimage_mem_nhds
            (hΩ_open.mem_nhds hqr)
        filter_upwards [hopen] with y hy
        change fderivWithin ℝ χ E (z - y, y) (1, 1) = fderiv ℝ χ (z - y, y) (1, 1)
        rw [hfd_eq_on_Ω (z - y, y) hy]
      rw [hzero] at hcomp
      exact hcomp.congr_of_eventuallyEq hev_eq
    have hg_eq : g τ = g 0 := by
      by_contra hne
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hτ.1 hg_cont
        hg_deriv
      have h0 : (g τ - g 0) / (τ - 0) = 0 := hslope.symm
      rw [sub_zero, div_eq_zero_iff] at h0
      rcases h0 with hsub | hτ0
      · exact hne (sub_eq_zero.mp hsub)
      · exact hτ.1.ne' hτ0
    have hτ_pt : (s - t + τ, τ) ∈ Ω := by
      refine ⟨hτ.1, lt_of_lt_of_le hτ.2 htT, ?_⟩
      have hmono := hσ_sub_mono ⟨hτ.1.le, le_trans hτ.2.le htT⟩ ⟨ht0.le, htT⟩ hτ.2.le
      dsimp only at hmono
      linarith
    have hg_lhs : g τ = fderiv ℝ χ (s - t + τ, τ) (1, 1) := by
      dsimp only [g]
      have hz_eq : z - τ = s - t + τ := by dsimp only [z]; ring
      rw [hz_eq, hfd_eq_on_Ω (s - t + τ, τ) hτ_pt]
    have hz_ge : σ₀ ≤ z := by
      have h0 := hsol.σ_sub_t_ge ⟨ht0.le, htT⟩
      dsimp only [z]
      linarith [hτ.1]
    have hz_E : (z, (0 : ℝ)) ∈ E := by
      change (z, (0 : ℝ)) ∈ extensibleRegion σ (Set.Icc 0 T)
      rw [mem_extensibleRegion]
      exact ⟨⟨le_rfl, hsol.hT_pos.le⟩, by simpa [hsol.hσ_zero] using hz_ge⟩
    have hg_rhs : g 0 = derivWithin χ₀ (Set.Ici σ₀) z + χ₁ z := by
      dsimp only [g]
      rw [sub_zero]
      have he : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> simp
      rw [he, map_add]
      have hS : fderivWithin ℝ χ E (z, 0) (1, 0) = derivWithin χ₀ (Set.Ici σ₀) z := by
        rw [← partialS_def, partialS_eq_derivWithin_Ici hz_E
          (hsol.hχ_smooth.differentiableOn two_ne_zero (z, 0) hz_E)]
        rw [hsol.hσ_zero]
        exact derivWithin_congr (fun x hx ↦ hsol.hinit_χ x hx) (hsol.hinit_χ z hz_ge)
      have hT : fderivWithin ℝ χ E (z, 0) (0, 1) = χ₁ z := by
        rw [← partialT_def]
        exact hsol.hinit_χt z hz_ge
      rw [hS, hT]
    linarith
  let ψ : ℝ → ℝ := fun τ ↦ χ (s - t + τ, τ) - barChi χ₀ χ₁ σ₀ (s - t + τ, τ)
  have hmem_char : ∀ τ ∈ Set.Icc 0 t, (s - t + τ, τ) ∈ E := by
    intro τ hτ
    change (s - t + τ, τ) ∈ extensibleRegion σ (Set.Icc 0 T)
    rw [mem_extensibleRegion]
    refine ⟨⟨hτ.1, le_trans hτ.2 htT⟩, ?_⟩
    have hmono := hσ_sub_mono ⟨hτ.1, le_trans hτ.2 htT⟩ ⟨ht0.le, htT⟩ hτ.2
    dsimp only at hmono ⊢
    linarith
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 t) := by
    have hcurve : Continuous (fun τ : ℝ ↦ (s - t + τ, τ)) :=
      (continuous_const.add continuous_id).prodMk continuous_id
    have h1 : ContinuousOn (fun τ ↦ χ (s - t + τ, τ)) (Set.Icc 0 t) :=
      hsol.hχ_smooth.continuousOn.comp hcurve.continuousOn hmem_char
    have h2 : ContinuousOn (fun τ ↦ barChi χ₀ χ₁ σ₀ (s - t + τ, τ)) (Set.Icc 0 t) :=
      ((contDiff_barChi hχ₀ hχ₁).continuous.comp hcurve).continuousOn
    exact h1.sub h2
  have hψ_deriv : ∀ τ ∈ Set.Ioo 0 t, HasDerivAt ψ 0 τ := by
    intro τ hτ
    have hτ_pt : (s - t + τ, τ) ∈ Ω := by
      refine ⟨hτ.1, lt_of_lt_of_le hτ.2 htT, ?_⟩
      have hmono := hσ_sub_mono ⟨hτ.1.le, le_trans hτ.2.le htT⟩ ⟨ht0.le, htT⟩ hτ.2.le
      dsimp only at hmono
      linarith
    have hχ_at : DifferentiableAt ℝ χ (s - t + τ, τ) :=
      ((hsol.hχ_smooth.mono hΩ_sub).contDiffAt (hΩ_open.mem_nhds hτ_pt)).differentiableAt
        two_ne_zero
    have hbar_at : DifferentiableAt ℝ (barChi χ₀ χ₁ σ₀) (s - t + τ, τ) :=
      (contDiff_barChi hχ₀ hχ₁).differentiable two_ne_zero _
    have hline : HasDerivAt (fun r : ℝ ↦ (s - t + r, r)) ((1 : ℝ), (1 : ℝ)) τ :=
      ((hasDerivAt_id τ).const_add (s - t)).prodMk (hasDerivAt_id τ)
    have h1 : HasDerivAt (fun r ↦ χ (s - t + r, r)) (fderiv ℝ χ (s - t + τ, τ) (1, 1)) τ := by
      simpa [Function.comp_def] using
        HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ ↦ (s - t + r, r)) τ hχ_at.hasFDerivAt hline
    have h2 : HasDerivAt (fun r ↦ barChi χ₀ χ₁ σ₀ (s - t + r, r))
        (fderiv ℝ (barChi χ₀ χ₁ σ₀) (s - t + τ, τ) (1, 1)) τ := by
      simpa [Function.comp_def] using
        HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ ↦ (s - t + r, r)) τ hbar_at.hasFDerivAt hline
    have heq_1 : fderiv ℝ χ (s - t + τ, τ) (1, 1) =
        derivWithin χ₀ (Set.Ici σ₀) (s - t + 2 * τ) + χ₁ (s - t + 2 * τ) := hchar_val τ hτ
    have hst_ge : σ₀ ≤ (s - t + τ) - τ := by
      have h0 := hsol.σ_sub_t_ge ⟨ht0.le, htT⟩
      linarith
    have heq_2 : fderiv ℝ (barChi χ₀ χ₁ σ₀) (s - t + τ, τ) (1, 1) =
        derivWithin χ₀ (Set.Ici σ₀) (s - t + 2 * τ) + χ₁ (s - t + 2 * τ) := by
      have he : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> simp
      rw [he, map_add, fderiv_barChi_one_zero hχ₀ hχ₁ hτ.1.le hst_ge,
        fderiv_barChi_zero_one hχ₀ hχ₁ hτ.1.le hst_ge]
      have hz_eq : (s - t + τ) + τ = s - t + 2 * τ := by ring
      rw [hz_eq]
      ring
    have hsub := h1.fun_sub h2
    rw [heq_1, heq_2, sub_self] at hsub
    exact hsub
  have hψ_end : ψ t = ψ 0 := by
    by_contra hne
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ (fun _ ↦ 0) ht0 hψ_cont hψ_deriv
    have h0 : (ψ t - ψ 0) / (t - 0) = 0 := hslope.symm
    rw [sub_zero, div_eq_zero_iff] at h0
    rcases h0 with hsub | ht0_eq
    · exact hne (sub_eq_zero.mp hsub)
    · exact ht0.ne' ht0_eq
  have hψ_zero : ψ 0 = 0 := by
    have hst_ge : σ₀ ≤ s - t := by linarith [hsol.σ_sub_t_ge ⟨ht0.le, htT⟩]
    dsimp only [ψ]
    rw [add_zero, hsol.hinit_χ (s - t) hst_ge, barChi_at_zero χ₀ χ₁ hst_ge, sub_self]
  dsimp only [ψ] at hψ_end
  rw [show s - t + t = s by ring] at hψ_end
  exact sub_eq_zero.mp (hψ_end.trans hψ_zero)

namespace IsShockSolutionOn

/-- For any classical shock solution `(χ, N, σ)` on `[0, T]`, `χ` agrees with `barChi χ₀ χ₁ σ₀`
everywhere on `extensibleRegion σ (Set.Icc 0 T)`. -/
theorem eqOn_barChi {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hsol : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ) :
    Set.EqOn χ (barChi χ₀ χ₁ σ₀) (extensibleRegion σ (Set.Icc 0 T)) := by
  have hχ₀ : ContDiffOn ℝ 2 χ₀ (Set.Ici σ₀) := hsol.contDiffOn_χ₀
  have hχ₁ : ContDiffOn ℝ 1 χ₁ (Set.Ici σ₀) := hsol.contDiffOn_χ₁
  rintro ⟨s, t⟩ hq
  rw [mem_extensibleRegion] at hq
  rcases hq with ⟨ht, hs⟩
  dsimp only at ht hs
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · have hge : σ₀ ≤ s := by simpa [hsol.hσ_zero] using hs
    rw [hsol.hinit_χ s hge, barChi_at_zero χ₀ χ₁ hge]
  · rcases eq_or_lt_of_le hs with rfl | hs_gt
    · have h1 : ContinuousWithinAt (fun x ↦ χ (x, t)) (Set.Ioi (σ t)) (σ t) := by
        have hcont : ContinuousOn (fun x ↦ χ (x, t)) (Set.Ici (σ t)) :=
          hsol.hχ_smooth.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
            fun x hx ↦ by rw [mem_extensibleRegion]; exact ⟨ht, hx⟩
        exact (hcont (σ t) Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self
      have h2 : ContinuousWithinAt (fun x ↦ barChi χ₀ χ₁ σ₀ (x, t)) (Set.Ioi (σ t)) (σ t) :=
        ((contDiff_barChi hχ₀ hχ₁).continuous.comp
          (continuous_id.prodMk continuous_const)).continuousWithinAt
      have hev : (fun x ↦ χ (x, t)) =ᶠ[𝓝[>] (σ t)] fun x ↦ barChi χ₀ χ₁ σ₀ (x, t) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact eqOn_barChi_interior_and_gt hsol ht0 ht.2 hx
      exact tendsto_nhds_unique (h1.tendsto.congr' hev) h2.tendsto
    · exact eqOn_barChi_interior_and_gt hsol ht0 ht.2 hs_gt

/-- On `extensibleRegion σ (Set.Icc 0 T)`, `partialS` of `χ` equals
`fderiv ℝ (barChi ...) q (1, 0)`. -/
theorem partialS_eq_barChi {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hsol : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ)
    {q : ℝ × ℝ} (hq : q ∈ extensibleRegion σ (Set.Icc 0 T)) :
    partialS (extensibleRegion σ (Set.Icc 0 T)) χ q = fderiv ℝ (barChi χ₀ χ₁ σ₀) q (1, 0) := by
  have heq := hsol.eqOn_barChi
  rw [partialS_congrOn heq hq, partialS_def]
  have hbar_diff : Differentiable ℝ (barChi χ₀ χ₁ σ₀) :=
    (contDiff_barChi hsol.contDiffOn_χ₀ hsol.contDiffOn_χ₁).differentiable two_ne_zero
  rw [fderivWithin_subset (Set.subset_univ _) (hsol.uniqueDiffOn_extensible q hq)
    (hbar_diff q).differentiableWithinAt, fderivWithin_univ]

/-- On `extensibleRegion σ (Set.Icc 0 T)`, `partialT` of `χ` equals
`fderiv ℝ (barChi ...) q (0, 1)`. -/
theorem partialT_eq_barChi {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hsol : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ)
    {q : ℝ × ℝ} (hq : q ∈ extensibleRegion σ (Set.Icc 0 T)) :
    partialT (extensibleRegion σ (Set.Icc 0 T)) χ q = fderiv ℝ (barChi χ₀ χ₁ σ₀) q (0, 1) := by
  have heq := hsol.eqOn_barChi
  rw [partialT_congrOn heq hq, partialT_def]
  have hbar_diff : Differentiable ℝ (barChi χ₀ χ₁ σ₀) :=
    (contDiff_barChi hsol.contDiffOn_χ₀ hsol.contDiffOn_χ₁).differentiable two_ne_zero
  rw [fderivWithin_subset (Set.subset_univ _) (hsol.uniqueDiffOn_extensible q hq)
    (hbar_diff q).differentiableWithinAt, fderivWithin_univ]

/-- On `extensibleRegion σ (Set.Icc 0 T)`, `∂_{ss} χ` equals `∂_{ss} barChi`. -/
theorem partialSS_eq_barChi {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hsol : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ)
    {q : ℝ × ℝ} (hq : q ∈ extensibleRegion σ (Set.Icc 0 T)) :
    partialS (extensibleRegion σ (Set.Icc 0 T))
      (partialS (extensibleRegion σ (Set.Icc 0 T)) χ) q =
      fderiv ℝ (fun r ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) r (1, 0)) q (1, 0) := by
  have heq : Set.EqOn (partialS (extensibleRegion σ (Set.Icc 0 T)) χ)
      (fun r ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) r (1, 0)) (extensibleRegion σ (Set.Icc 0 T)) :=
    fun r hr ↦ hsol.partialS_eq_barChi hr
  rw [partialS_congrOn heq hq, partialS_def]
  have hbar2 := contDiff_barChi hsol.contDiffOn_χ₀ hsol.contDiffOn_χ₁
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ (barChi χ₀ χ₁ σ₀)) :=
    hbar2.fderiv_right (m := 1) one_add_one_eq_two.le
  have hdiff : Differentiable ℝ (fun r ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) r (1, 0)) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hfd_c1).differentiable
      one_ne_zero
  rw [fderivWithin_subset (Set.subset_univ _) (hsol.uniqueDiffOn_extensible q hq)
    (hdiff q).differentiableWithinAt, fderivWithin_univ]

/-- On `extensibleRegion σ (Set.Icc 0 T)`, `∂_s ∂_t χ` equals `∂_s ∂_t barChi`. -/
theorem partialST_eq_barChi {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hsol : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ)
    {q : ℝ × ℝ} (hq : q ∈ extensibleRegion σ (Set.Icc 0 T)) :
    partialS (extensibleRegion σ (Set.Icc 0 T))
      (partialT (extensibleRegion σ (Set.Icc 0 T)) χ) q =
      fderiv ℝ (fun r ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) r (0, 1)) q (1, 0) := by
  have heq : Set.EqOn (partialT (extensibleRegion σ (Set.Icc 0 T)) χ)
      (fun r ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) r (0, 1)) (extensibleRegion σ (Set.Icc 0 T)) :=
    fun r hr ↦ hsol.partialT_eq_barChi hr
  rw [partialS_congrOn heq hq, partialS_def]
  have hbar2 := contDiff_barChi hsol.contDiffOn_χ₀ hsol.contDiffOn_χ₁
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ (barChi χ₀ χ₁ σ₀)) :=
    hbar2.fderiv_right (m := 1) one_add_one_eq_two.le
  have hdiff : Differentiable ℝ (fun r ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) r (0, 1)) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hfd_c1).differentiable
      one_ne_zero
  rw [fderivWithin_subset (Set.subset_univ _) (hsol.uniqueDiffOn_extensible q hq)
    (hdiff q).differentiableWithinAt, fderivWithin_univ]

/-- On `extensibleRegion σ (Set.Icc 0 T)`, `∂_t ∂_s χ` equals `∂_t ∂_s barChi`. -/
theorem partialTS_eq_barChi {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hsol : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ)
    {q : ℝ × ℝ} (hq : q ∈ extensibleRegion σ (Set.Icc 0 T)) :
    partialT (extensibleRegion σ (Set.Icc 0 T))
      (partialS (extensibleRegion σ (Set.Icc 0 T)) χ) q =
      fderiv ℝ (fun r ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) r (1, 0)) q (0, 1) := by
  have heq : Set.EqOn (partialS (extensibleRegion σ (Set.Icc 0 T)) χ)
      (fun r ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) r (1, 0)) (extensibleRegion σ (Set.Icc 0 T)) :=
    fun r hr ↦ hsol.partialS_eq_barChi hr
  rw [partialT_congrOn heq hq, partialT_def]
  have hbar2 := contDiff_barChi hsol.contDiffOn_χ₀ hsol.contDiffOn_χ₁
  have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ (barChi χ₀ χ₁ σ₀)) :=
    hbar2.fderiv_right (m := 1) one_add_one_eq_two.le
  have hdiff : Differentiable ℝ (fun r ↦ fderiv ℝ (barChi χ₀ χ₁ σ₀) r (1, 0)) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hfd_c1).differentiable
      one_ne_zero
  rw [fderivWithin_subset (Set.subset_univ _) (hsol.uniqueDiffOn_extensible q hq)
    (hdiff q).differentiableWithinAt, fderivWithin_univ]

/-- When `ζ > 0`, the velocity `∂_t χ` cannot belong to `L^∞([0, ∞) × [0, T])` for any classical
shock solution on `[0, T]`, since `∂_t χ` grows linearly in `s` as `s → ∞`. -/
theorem not_memLp_top_partialT {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hσ₀ : 0 < σ₀) (hζ : 0 < p.ζ)
    (hχ₁'_lim : Filter.Tendsto (derivWithin χ₁ (Set.Ici σ₀)) Filter.atTop (nhds p.ζ))
    (hsol : IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T χ N σ) :
    ¬ MeasureTheory.MemLp (partialT (extensibleRegion σ (Set.Icc 0 T)) χ) ⊤
        (MeasureTheory.volume.restrict (Set.Ici (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) T)) := by
  intro hmem
  have hlt_top : MeasureTheory.eLpNormEssSup
      (partialT (extensibleRegion σ (Set.Icc 0 T)) χ)
      (MeasureTheory.volume.restrict (Set.Ici (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) T)) < ⊤ := by
    have h := hmem.eLpNorm_lt_top
    rwa [MeasureTheory.eLpNorm_exponent_top hmem.aestronglyMeasurable] at h
  rw [MeasureTheory.eLpNormEssSup_lt_top_iff_isBoundedUnder] at hlt_top
  rcases hlt_top with ⟨C, hC⟩
  have hC_ae : ∀ᵐ q ∂(MeasureTheory.volume.restrict (Set.Ici (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) T)),
      ‖partialT (extensibleRegion σ (Set.Icc 0 T)) χ q‖ ≤ (C : ℝ) := by
    filter_upwards [hC] with q hq
    exact_mod_cast hq
  have hev : ∀ᶠ s in Filter.atTop, p.ζ / 2 < derivWithin χ₁ (Set.Ici σ₀) s :=
    hχ₁'_lim.eventually (Ioi_mem_nhds (half_lt_self hζ))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  set R : ℝ := max σ₀ R₀
  have hR_ge_σ₀ : σ₀ ≤ R := le_max_left σ₀ R₀
  have hR_ge_R₀ : R₀ ≤ R := le_max_right σ₀ R₀
  have hχ₁_smooth := hsol.contDiffOn_χ₁
  have hχ₀_smooth := hsol.contDiffOn_χ₀
  have hlin : ∀ s ≥ R, χ₁ R + (p.ζ / 2) * (s - R) ≤ χ₁ s := by
    intro s hs
    have hsub : Set.Icc R s ⊆ Set.Ici σ₀ := fun x hx ↦ le_trans hR_ge_σ₀ hx.1
    have hcont : ContinuousOn (fun x ↦ χ₁ x - (p.ζ / 2) * x) (Set.Icc R s) :=
      (hχ₁_smooth.continuousOn.mono hsub).sub (continuousOn_const.mul continuousOn_id)
    have hmono : MonotoneOn (fun x ↦ χ₁ x - (p.ζ / 2) * x) (Set.Icc R s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc R s) hcont
      · intro x hx
        rw [interior_Icc] at hx
        have hx_nhds : Set.Ici σ₀ ∈ 𝓝 x := Ici_mem_nhds (lt_of_le_of_lt hR_ge_σ₀ hx.1)
        have hdiff_at : DifferentiableAt ℝ χ₁ x :=
          (hχ₁_smooth.differentiableOn one_ne_zero x
            (hsub (Set.Ioo_subset_Icc_self hx))).differentiableAt hx_nhds
        exact (hdiff_at.sub (differentiableAt_id.const_mul (p.ζ / 2))).differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx_nhds : Set.Ici σ₀ ∈ 𝓝 x := Ici_mem_nhds (lt_of_le_of_lt hR_ge_σ₀ hx.1)
        have hdiff_at : DifferentiableAt ℝ χ₁ x :=
          (hχ₁_smooth.differentiableOn one_ne_zero x
            (hsub (Set.Ioo_subset_Icc_self hx))).differentiableAt hx_nhds
        have hd_eq : derivWithin χ₁ (Set.Ici σ₀) x = deriv χ₁ x :=
          derivWithin_of_mem_nhds hx_nhds
        have hd_sub : deriv (fun y ↦ χ₁ y - (p.ζ / 2) * y) x = deriv χ₁ x - p.ζ / 2 := by
          have h1 : HasDerivAt (fun y ↦ (p.ζ / 2) * y) (p.ζ / 2) x := by
            simpa using (hasDerivAt_id x).const_mul (p.ζ / 2)
          exact (hdiff_at.hasDerivAt.sub h1).deriv
        rw [hd_sub, ← hd_eq]
        have := hR₀ x (le_trans hR_ge_R₀ hx.1.le)
        linarith
    have hle := hmono (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs) hs
    linarith
  have hχ₀_bounds : ∀ y ∈ Set.Ici σ₀, p.η < derivWithin χ₀ (Set.Ici σ₀) y ∧
      derivWithin χ₀ (Set.Ici σ₀) y < p.N₁ := by
    intro y hy
    have hqE : (y, (0 : ℝ)) ∈ extensibleRegion σ (Set.Icc 0 T) := by
      rw [mem_extensibleRegion]
      exact ⟨⟨le_rfl, hsol.hT_pos.le⟩, by simpa [hsol.hσ_zero] using hy⟩
    have hd_eq : partialS (extensibleRegion σ (Set.Icc 0 T)) χ (y, 0) =
        derivWithin χ₀ (Set.Ici σ₀) y := by
      rw [partialS_eq_derivWithin_Ici hqE
        (hsol.hχ_smooth.differentiableOn two_ne_zero (y, 0) hqE), hsol.hσ_zero]
      exact derivWithin_congr (fun x hx ↦ hsol.hinit_χ x hx) (hsol.hinit_χ y hy)
    rw [← hd_eq, ← hsol.hN_eq (y, 0) hqE]
    exact hsol.hN_bounds (y, 0) hqE
  set S_min : ℝ := max (σ T + T) (R + T)
  set M : ℝ := max S_min (R + T + (2 / p.ζ) * ((C : ℝ) + 1 + p.N₁ - χ₁ R))
  have hM_ge_S : S_min ≤ M := le_max_left _ _
  have hM_ge_σT : σ T + T ≤ M := le_trans (le_max_left _ _) hM_ge_S
  have hM_ge_R : R + T ≤ M := le_trans (le_max_right _ _) hM_ge_S
  have hM_nonneg : 0 ≤ M := by
    have : 0 ≤ σ 0 := hσ₀.le.trans (by rw [hsol.hσ_zero])
    have hmono := hsol.σ_strictMonoOn.monotoneOn ⟨le_rfl, hsol.hT_pos.le⟩
      ⟨hsol.hT_pos.le, le_rfl⟩ hsol.hT_pos.le
    linarith [hsol.hT_pos]
  let box : Set (ℝ × ℝ) := Set.Ioo M (M + 1) ×ˢ Set.Icc 0 T
  have hbox_sub : box ⊆ Set.Ici (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) T :=
    Set.prod_mono (fun x hx ↦ le_trans hM_nonneg hx.1.le) Subset.rfl
  have hbox_meas : MeasurableSet box := measurableSet_Ioo.prod measurableSet_Icc
  have hpos_meas :
      0 < (MeasureTheory.volume.restrict (Set.Ici (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) T)) box := by
    rw [MeasureTheory.Measure.restrict_apply hbox_meas, Set.inter_eq_left.mpr hbox_sub,
      MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod,
      Real.volume_Ioo, Real.volume_Icc]
    have h1 : (0 : ENNReal) < ENNReal.ofReal (M + 1 - M) := by
      simp
    have h2 : (0 : ENNReal) < ENNReal.ofReal (T - 0) := by
      simpa using ENNReal.ofReal_pos.mpr hsol.hT_pos
    exact ENNReal.mul_pos h1.ne' h2.ne'
  have hne_empty : ({q | q ∈ box ∧
      ‖partialT (extensibleRegion σ (Set.Icc 0 T)) χ q‖ ≤ (C : ℝ)} : Set (ℝ × ℝ)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub_compl : box ⊆
        {q | ¬ ‖partialT (extensibleRegion σ (Set.Icc 0 T)) χ q‖ ≤ (C : ℝ)} := by
      intro q hq hle
      have : q ∈ ({q | q ∈ box ∧
          ‖partialT (extensibleRegion σ (Set.Icc 0 T)) χ q‖ ≤ (C : ℝ)} : Set (ℝ × ℝ)) := ⟨hq, hle⟩
      rw [hemp] at this
      exact this
    have hzero : (MeasureTheory.volume.restrict
        (Set.Ici (0 : ℝ) ×ˢ Set.Icc (0 : ℝ) T)) box = 0 :=
      MeasureTheory.measure_mono_null hsub_compl hC_ae
    exact hpos_meas.ne' hzero
  rcases hne_empty with ⟨⟨s, t⟩, ⟨hs, ht⟩, hbound⟩
  dsimp only at hs ht
  have hσ_le : σ t ≤ σ T :=
    hsol.σ_strictMonoOn.monotoneOn ht ⟨hsol.hT_pos.le, le_rfl⟩ ht.2
  have hs_ge_σt : σ t ≤ s := by linarith [hs.1, ht.1, ht.2]
  have hst_ge_R : R ≤ s - t := by linarith [hs.1, ht.2]
  have hst_ge_σ₀ : σ₀ ≤ s - t := le_trans hR_ge_σ₀ hst_ge_R
  have hsp_ge_R : R ≤ s + t := by linarith [ht.1]
  have hsp_ge_σ₀ : σ₀ ≤ s + t := le_trans hR_ge_σ₀ hsp_ge_R
  have hqE : (s, t) ∈ extensibleRegion σ (Set.Icc 0 T) := by
    rw [mem_extensibleRegion]
    exact ⟨ht, hs_ge_σt⟩
  have hT_eq : partialT (extensibleRegion σ (Set.Icc 0 T)) χ (s, t) =
      fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1) :=
    hsol.partialT_eq_barChi hqE
  have hderiv_eq := fderiv_barChi_zero_one hχ₀_smooth hχ₁_smooth ht.1 hst_ge_σ₀
  have hlin_plus := hlin (s + t) hsp_ge_R
  have hlin_minus := hlin (s - t) hst_ge_R
  have hN_plus := hχ₀_bounds (s + t) hsp_ge_σ₀
  have hN_minus := hχ₀_bounds (s - t) hst_ge_σ₀
  have hχ₀_diff_lb : -p.N₁ <
      derivWithin χ₀ (Set.Ici σ₀) (s + t) - derivWithin χ₀ (Set.Ici σ₀) (s - t) := by
    linarith [p.hη_pos, hN_plus.1, hN_minus.2]
  have hs_gt_M : R + T + (2 / p.ζ) * ((C : ℝ) + 1 + p.N₁ - χ₁ R) < s :=
    lt_of_le_of_lt (le_max_right _ _) hs.1
  have hζs : (C : ℝ) + 1 + p.N₁ - χ₁ R < (p.ζ / 2) * (s - R) := by
    have hsub : (2 / p.ζ) * ((C : ℝ) + 1 + p.N₁ - χ₁ R) < s - R := by
      linarith [hsol.hT_pos]
    have hmul : (p.ζ / 2) * ((2 / p.ζ) * ((C : ℝ) + 1 + p.N₁ - χ₁ R)) <
        (p.ζ / 2) * (s - R) :=
      mul_lt_mul_of_pos_left hsub (half_pos hζ)
    have hcancel : (p.ζ / 2) * ((2 / p.ζ) * ((C : ℝ) + 1 + p.N₁ - χ₁ R)) =
        (C : ℝ) + 1 + p.N₁ - χ₁ R := by
      field_simp [hζ.ne']
    linarith
  have hχ₁_sum_lb : (C : ℝ) + 1 + p.N₁ <
      (1 / 2 : ℝ) * (χ₁ (s + t) + χ₁ (s - t)) := by
    have hsum : 2 * χ₁ R + p.ζ * (s - R) ≤ χ₁ (s + t) + χ₁ (s - t) := by
      linarith
    linarith
  have hval_gt : (C : ℝ) + 1 < partialT (extensibleRegion σ (Set.Icc 0 T)) χ (s, t) := by
    rw [hT_eq, hderiv_eq]
    linarith [p.hN₁_gt_one]
  have hle_norm : partialT (extensibleRegion σ (Set.Icc 0 T)) χ (s, t) ≤
      ‖partialT (extensibleRegion σ (Set.Icc 0 T)) χ (s, t)‖ := le_abs_self _
  linarith

end IsShockSolutionOn

namespace IsShockSolutionOnIco

/-- Any time `t ∈ [0, T)` for a solution on `[0, T)` lies in `[0, T']` for some real
`0 < T' < T`. -/
theorem exists_restrict {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (h : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T χ N σ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : (t : WithTop ℝ) < T) :
    ∃ T' : ℝ, 0 < T' ∧ t ≤ T' ∧ (T' : WithTop ℝ) < T ∧
      IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T' χ N σ := by
  cases T with
  | top =>
    refine ⟨t + 1, by linarith, by linarith, WithTop.coe_lt_top _, h.on_Icc (by linarith)
      (WithTop.coe_lt_top _)⟩
  | coe T_real =>
    have ht_lt : t < T_real := WithTop.coe_lt_coe.mp ht
    set mid : ℝ := (t + T_real) / 2
    have hmid_pos : 0 < mid := by dsimp only [mid]; linarith
    have ht_mid : t ≤ mid := by dsimp only [mid]; linarith
    have hmid_lt : (mid : WithTop ℝ) < (T_real : WithTop ℝ) := by
      apply WithTop.coe_lt_coe.mpr
      dsimp only [mid]
      linarith
    exact ⟨mid, hmid_pos, ht_mid, hmid_lt, h.on_Icc hmid_pos hmid_lt⟩

/-- For a classical shock solution on `[0, T)`, `(s, t)` with `0 ≤ t < T` and `σ t ≤ s` lies in
`charDomain σ₀ (Ici 0)`. -/
theorem mem_charDomain {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (h : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T χ N σ)
    {s t : ℝ} (ht0 : 0 ≤ t) (ht : (t : WithTop ℝ) < T) (hs : σ t ≤ s) :
    (s, t) ∈ charDomain σ₀ (Set.Ici 0) := by
  obtain ⟨T', _, htT', _, hsol⟩ := h.exists_restrict ht0 ht
  have hsub := hsol.extensibleRegion_subset_charDomain
  have hmem : (s, t) ∈ extensibleRegion σ (Set.Icc 0 T') := by
    rw [Papers.arxiv_2102_07600.mem_extensibleRegion]
    exact ⟨⟨ht0, htT'⟩, hs⟩
  have hc := hsub hmem
  rw [Papers.arxiv_2102_07600.mem_charDomain] at hc ⊢
  exact ⟨hc.1.1, hc.2⟩

/-- For a classical shock solution on `[0, T)`, `χ` agrees with `barChi χ₀ χ₁ σ₀` on the
extensible region `extensibleRegion σ {t | 0 ≤ t ∧ (t : WithTop ℝ) < T}`. -/
theorem eq_barChi {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (h : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T χ N σ)
    {s t : ℝ} (ht0 : 0 ≤ t) (ht : (t : WithTop ℝ) < T) (hs : σ t ≤ s) :
    χ (s, t) = barChi χ₀ χ₁ σ₀ (s, t) := by
  obtain ⟨T', _, htT', _, hsol⟩ := h.exists_restrict ht0 ht
  exact hsol.eqOn_barChi (by rw [mem_extensibleRegion]; exact ⟨⟨ht0, htT'⟩, hs⟩)

/-- For a classical shock solution on `[0, T)`, `partialS` of `χ` on any subinterval `[0, T']`
equals `fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0)`. -/
theorem partialS_eq_barChi {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (h : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T χ N σ)
    {T' s t : ℝ} (hT'0 : 0 < T') (hT' : (T' : WithTop ℝ) < T)
    (ht : t ∈ Set.Icc 0 T') (hs : σ t ≤ s) :
    partialS (extensibleRegion σ (Set.Icc 0 T')) χ (s, t) =
      fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) :=
  (h.on_Icc hT'0 hT').partialS_eq_barChi (by rw [mem_extensibleRegion]; exact ⟨ht, hs⟩)

/-- For a classical shock solution on `[0, T)`, `partialT` of `χ` on any subinterval `[0, T']`
equals `fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1)`. -/
theorem partialT_eq_barChi {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (h : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T χ N σ)
    {T' s t : ℝ} (hT'0 : 0 < T') (hT' : (T' : WithTop ℝ) < T)
    (ht : t ∈ Set.Icc 0 T') (hs : σ t ≤ s) :
    partialT (extensibleRegion σ (Set.Icc 0 T')) χ (s, t) =
      fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1) :=
  (h.on_Icc hT'0 hT').partialT_eq_barChi (by rw [mem_extensibleRegion]; exact ⟨ht, hs⟩)

end IsShockSolutionOnIco

end

end Papers.arxiv_2102_07600
