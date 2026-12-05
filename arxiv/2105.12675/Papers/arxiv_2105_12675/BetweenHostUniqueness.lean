module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Beryl Musundi, "An Immuno-epidemiological Model Linking Between-host and Within-host Dynamics of
Cholera", arXiv:2105.12675 (2021-05-26), https://arxiv.org/abs/2105.12675. Original paper
copyright (c) 2021 Beryl Musundi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 /
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2105_12675.BetweenHostPDE

import PaperLib.MeasureTheory.Integral.MovingBoundaryWedge
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Uniqueness of Mild and Classical Solutions for the Between-Host Cholera System

This module establishes global uniqueness of mild and classical solutions for the size-structured
between-host cholera model from Section 3.1 of Beryl Musundi's immuno-epidemiological cholera paper
(`arXiv:2105.12675v1`):

1. **Uniqueness of mild solutions**: Any two mild solutions with identical admissible parameters
   and initial data coincide on `[0, ∞)` and `[0, ∞) × [0, q.ω₀]`
   (`Cholera.betweenHostMildSol_eqOn`), proved via change of variables to transit age
   $\tau = G(\omega)$ and the integral Grönwall inequality.
2. **Classical-to-mild bridge and uniqueness**: Every classical solution with continuous partial
   derivatives is a mild solution (`Cholera.IsBetweenHostClassicalSol.isBetweenHostMildSol`) and
   hence unique (`Cholera.betweenHostClassicalSol_eqOn`).

## Main declarations

- `Cholera.betweenHostMildSol_eqOn`
- `Cholera.IsBetweenHostClassicalSol.isBetweenHostMildSol`
- `Cholera.betweenHostClassicalSol_eqOn`

## Source correspondence

- Source paper: Beryl Musundi, *An Immuno-epidemiological Model Linking Between-host and
  Within-host Dynamics of Cholera*, `arXiv:2105.12675v1`, Section 3.1.
- Mild and classical solution uniqueness: `Cholera.betweenHostMildSol_eqOn`,
  `Cholera.IsBetweenHostClassicalSol.isBetweenHostMildSol`, `Cholera.betweenHostClassicalSol_eqOn`.

## Formalization Notes

- None.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped NNReal Topology

namespace Papers.arxiv_2105_12675.Cholera

noncomputable section

private lemma continuousOn_Ici_of_Icc {f : ℝ → ℝ}
    (h : ∀ T ≥ (0 : ℝ), ContinuousOn f (Icc 0 T)) : ContinuousOn f (Ici 0) := by
  intro t (ht : (0 : ℝ) ≤ t)
  have hmem : Icc 0 (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
    mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (lt_add_one t)))
      fun _ hx ↦ ⟨hx.1, hx.2.le⟩
  exact (h (t + 1) (by linarith) t ⟨ht, (lt_add_one t).le⟩).mono_of_mem_nhdsWithin hmem

/-! ## 3. Uniqueness of Mild and Classical Solutions -/

private lemma integral_Icc_sub_charDensity_le {q : BetweenHostParams} (hq : q.IsAdmissible)
    {φ H₁ H₂ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 q.ω₀))
    (hH₁ : ContinuousOn H₁ (Ici 0)) (hH₂ : ContinuousOn H₂ (Ici 0))
    (hc₁ : q.g 0 * φ 0 = H₁ 0) (hc₂ : q.g 0 * φ 0 = H₂ 0)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 q.ω₀)) (hw_nn : ∀ ω ∈ Icc 0 q.ω₀, 0 ≤ w ω)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω in (0 : ℝ)..q.ω₀, w ω * |charDensity q φ H₁ t ω - charDensity q φ H₂ t ω| ≤
      (⨆ ω : Icc 0 q.ω₀, w ω) * (⨆ ω : Icc 0 q.ω₀, q.g ω * survivalKernel q ω) *
        ∫ s in (0 : ℝ)..t, |H₁ s - H₂ s| := by
  have hgpi_cont : ContinuousOn (fun ω ↦ q.g ω * survivalKernel q ω) (Icc 0 q.ω₀) :=
    hq.g_cont.mul (continuousOn_survivalKernel hq)
  have hgpi_bdd : BddAbove (Set.range fun y : Icc 0 q.ω₀ ↦ q.g y.1 * survivalKernel q y.1) :=
    ((isCompact_Icc.image_of_continuousOn hgpi_cont).bddAbove).mono (by
      rintro y ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩)
  have hw_bdd : BddAbove (Set.range fun y : Icc 0 q.ω₀ ↦ w y.1) :=
    ((isCompact_Icc.image_of_continuousOn hw).bddAbove).mono (by
      rintro y ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩)
  let W : ℝ := ⨆ ω : Icc 0 q.ω₀, w ω
  let K_gπ : ℝ := ⨆ ω : Icc 0 q.ω₀, q.g ω * survivalKernel q ω
  have hW_ge : ∀ ω ∈ Icc 0 q.ω₀, w ω ≤ W := fun ω hω ↦ le_ciSup hw_bdd ⟨ω, hω⟩
  have hK_ge : ∀ ω ∈ Icc 0 q.ω₀, q.g ω * survivalKernel q ω ≤ K_gπ :=
    fun ω hω ↦ le_ciSup hgpi_bdd ⟨ω, hω⟩
  have hW_nn : 0 ≤ W := (hw_nn 0 ⟨le_rfl, hq.ω₀_pos.le⟩).trans (hW_ge 0 ⟨le_rfl, hq.ω₀_pos.le⟩)
  have hK_nn : 0 ≤ K_gπ :=
    (mul_pos (hq.g_pos ⟨le_rfl, hq.ω₀_pos.le⟩)
      (survivalKernel_pos hq ⟨le_rfl, hq.ω₀_pos.le⟩)).le.trans
      (hK_ge 0 ⟨le_rfl, hq.ω₀_pos.le⟩)
  have hc1 := continuousOn_charDensity_of_compatible hq hφ hH₁ hc₁
  have hc2 := continuousOn_charDensity_of_compatible hq hφ hH₂ hc₂
  have hI_cont : ContinuousOn
      (fun ω ↦ w ω * |charDensity q φ H₁ t ω - charDensity q φ H₂ t ω|) (Icc 0 q.ω₀) := by
    have h1 : ContinuousOn (fun ω ↦ charDensity q φ H₁ t ω) (Icc 0 q.ω₀) :=
      hc1.comp ((continuousOn_const (c := t)).prodMk continuousOn_id) fun _ hω ↦ ⟨ht, hω⟩
    have h2 : ContinuousOn (fun ω ↦ charDensity q φ H₂ t ω) (Icc 0 q.ω₀) :=
      hc2.comp ((continuousOn_const (c := t)).prodMk continuousOn_id) fun _ hω ↦ ⟨ht, hω⟩
    exact hw.mul (h1.sub h2).abs
  let ω_c : ℝ := if t ≤ maxTransitAge q then charAgeInv q t else q.ω₀
  have hω_c_mem : ω_c ∈ Icc 0 q.ω₀ := by
    dsimp only [ω_c]; split_ifs with htm
    · exact charAgeInv_mem_Icc hq ⟨ht, htm⟩
    · exact ⟨hq.ω₀_pos.le, le_rfl⟩
  have hGω_c : charAge q ω_c = min t (maxTransitAge q) := by
    dsimp only [ω_c]; split_ifs with htm
    · rw [charAge_charAgeInv hq ⟨ht, htm⟩, min_eq_left htm]
    · rw [← maxTransitAge_def, min_eq_right (not_le.mp htm).le]
  have hle_ωc : ∀ ω ∈ Icc 0 ω_c, charAge q ω ≤ t := fun ω hω ↦ by
    have hω0 : ω ∈ Icc 0 q.ω₀ := ⟨hω.1, hω.2.trans hω_c_mem.2⟩
    have hG := (strictMonoOn_charAge hq).monotoneOn hω0 hω_c_mem hω.2
    rw [hGω_c] at hG
    exact hG.trans (min_le_left _ _)
  have hgt_ωc : ∀ ω ∈ Ioc ω_c q.ω₀, t < charAge q ω := fun ω hω ↦ by
    have hω0 : ω ∈ Icc 0 q.ω₀ := ⟨hω_c_mem.1.trans hω.1.le, hω.2⟩
    have hG := strictMonoOn_charAge hq hω_c_mem hω0 hω.1
    rw [hGω_c] at hG
    dsimp only [ω_c] at hω
    split_ifs at hω with htm
    · rwa [min_eq_left htm] at hG
    · exact absurd hω.1 (not_lt_of_ge hω.2)
  have hi_left : IntervalIntegrable
      (fun ω ↦ w ω * |charDensity q φ H₁ t ω - charDensity q φ H₂ t ω|) volume 0 ω_c :=
    (hI_cont.mono (Icc_subset_Icc_right hω_c_mem.2)).intervalIntegrable_of_Icc hω_c_mem.1
  have hi_right : IntervalIntegrable
      (fun ω ↦ w ω * |charDensity q φ H₁ t ω - charDensity q φ H₂ t ω|) volume ω_c q.ω₀ :=
    (hI_cont.mono (Icc_subset_Icc_left hω_c_mem.1)).intervalIntegrable_of_Icc hω_c_mem.2
  have hsplit : ∫ ω in (0 : ℝ)..q.ω₀, w ω * |charDensity q φ H₁ t ω - charDensity q φ H₂ t ω| =
      ∫ ω in (0 : ℝ)..ω_c, w ω * |charDensity q φ H₁ t ω - charDensity q φ H₂ t ω| := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_left hi_right]
    have hzero : ∫ ω in ω_c..q.ω₀, w ω * |charDensity q φ H₁ t ω - charDensity q φ H₂ t ω| = 0 := by
      rw [intervalIntegral.integral_of_le hω_c_mem.2]
      refine setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ ?_
      have hlt := hgt_ωc ω hω
      rw [charDensity_of_lt hlt, charDensity_of_lt hlt, sub_self, abs_zero, mul_zero]
    rw [hzero, add_zero]
  have hH_cont : ContinuousOn (fun s ↦ |H₁ s - H₂ s|) (Ici 0) := (hH₁.sub hH₂).abs
  have hg_cont : ContinuousOn (fun ω ↦ q.g ω) (Icc 0 ω_c) :=
    hq.g_cont.mono (Icc_subset_Icc_right hω_c_mem.2)
  have h_comp_cont : ContinuousOn (fun ω ↦ |H₁ (t - charAge q ω) - H₂ (t - charAge q ω)|)
      (Icc 0 ω_c) :=
    hH_cont.comp ((continuousOn_const (c := t)).sub
      ((continuousOn_charAge hq).mono (Icc_subset_Icc_right hω_c_mem.2)))
      fun ω hω ↦ sub_nonneg.mpr (hle_ωc ω hω)
  have h_mul_cont : ContinuousOn
      (fun ω ↦ (q.g ω)⁻¹ * |H₁ (t - charAge q ω) - H₂ (t - charAge q ω)|) (Icc 0 ω_c) :=
    (hg_cont.inv₀ fun ω hω ↦ (hq.g_pos ⟨hω.1, hω.2.trans hω_c_mem.2⟩).ne').mul h_comp_cont
  have h_bound_left :
      ∫ ω in (0 : ℝ)..ω_c, w ω * |charDensity q φ H₁ t ω - charDensity q φ H₂ t ω| ≤
        (W * K_gπ) * ∫ ω in (0 : ℝ)..ω_c,
          (q.g ω)⁻¹ * |H₁ (t - charAge q ω) - H₂ (t - charAge q ω)| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hω_c_mem.1 hi_left
      ((h_mul_cont.const_mul (W * K_gπ)).intervalIntegrable_of_Icc hω_c_mem.1) fun ω hω ↦ ?_
    have hω0 : ω ∈ Icc 0 q.ω₀ := ⟨hω.1, hω.2.trans hω_c_mem.2⟩
    have hle := hle_ωc ω hω
    rw [charDensity_of_le hle, charDensity_of_le hle, ← sub_mul, abs_mul,
      abs_of_nonneg (survivalKernel_pos hq hω0).le]
    have hg_pos : 0 < q.g ω := hq.g_pos hω0
    have hw_le : w ω ≤ W := hW_ge ω hω0
    have hK_le : q.g ω * survivalKernel q ω ≤ K_gπ := hK_ge ω hω0
    have hH_nn : 0 ≤ |H₁ (t - charAge q ω) - H₂ (t - charAge q ω)| := abs_nonneg _
    have hg_inv_nn : 0 ≤ (q.g ω)⁻¹ := inv_nonneg.mpr hg_pos.le
    have hpi_nn : 0 ≤ survivalKernel q ω := (survivalKernel_pos hq hω0).le
    have hw_n : 0 ≤ w ω := hw_nn ω hω0
    calc w ω * (|H₁ (t - charAge q ω) - H₂ (t - charAge q ω)| * survivalKernel q ω)
        = w ω * (q.g ω * survivalKernel q ω) *
            ((q.g ω)⁻¹ * |H₁ (t - charAge q ω) - H₂ (t - charAge q ω)|) := by
            field_simp [hg_pos.ne']
      _ ≤ (W * K_gπ) * ((q.g ω)⁻¹ * |H₁ (t - charAge q ω) - H₂ (t - charAge q ω)|) := by gcongr
  have hcov :
      ∫ ω in (0 : ℝ)..ω_c, (q.g ω)⁻¹ * |H₁ (t - charAge q ω) - H₂ (t - charAge q ω)| =
        ∫ s in (t - charAge q ω_c)..t, |H₁ s - H₂ s| := by
    let u : ℝ → ℝ := fun ω ↦ t - charAge q ω
    let u' : ℝ → ℝ := fun ω ↦ -(q.g ω)⁻¹
    have hu_cont : ContinuousOn u (uIcc 0 ω_c) := by
      rw [uIcc_of_le hω_c_mem.1]
      exact (continuousOn_const (c := t)).sub
        ((continuousOn_charAge hq).mono (Icc_subset_Icc_right hω_c_mem.2))
    have hu'_cont : ContinuousOn u' (uIcc 0 ω_c) := by
      rw [uIcc_of_le hω_c_mem.1]
      exact (hg_cont.inv₀ fun ω hω ↦ (hq.g_pos ⟨hω.1, hω.2.trans hω_c_mem.2⟩).ne').neg
    have hu_d : ∀ ω ∈ Ioo (min 0 ω_c) (max 0 ω_c),
        HasDerivWithinAt u (u' ω) (Ioi ω) ω := fun ω hω ↦ by
      rw [min_eq_left hω_c_mem.1, max_eq_right hω_c_mem.1] at hω
      have hω0 : ω ∈ Icc 0 q.ω₀ := ⟨hω.1.le, hω.2.le.trans hω_c_mem.2⟩
      have hd := (hasDerivWithinAt_charAge hq hω0).mono (Icc_subset_Icc_right hω_c_mem.2)
      exact (hd.hasDerivAt (Icc_mem_nhds hω.1 hω.2)).const_sub t |>.hasDerivWithinAt
    have himg : u '' uIcc 0 ω_c ⊆ Ici 0 := fun s hs ↦ by
      rcases hs with ⟨ω, hω, rfl⟩
      rw [uIcc_of_le hω_c_mem.1] at hω
      exact sub_nonneg.mpr (hle_ωc ω hω)
    have hsub := intervalIntegral.integral_comp_mul_deriv'' hu_cont hu_d hu'_cont
      (hH_cont.mono himg)
    have h_neg : (∫ ω in (0 : ℝ)..ω_c, ((fun s ↦ |H₁ s - H₂ s|) ∘ u) ω * u' ω) =
        -(∫ ω in (0 : ℝ)..ω_c, (q.g ω)⁻¹ * |H₁ (t - charAge q ω) - H₂ (t - charAge q ω)|) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun ω _ ↦ ?_
      dsimp only [Function.comp_apply, u', u]; ring
    rw [h_neg, neg_eq_iff_eq_neg, ← intervalIntegral.integral_symm] at hsub
    simpa only [u, charAge_zero, sub_zero] using hsub
  have hsub_le :
      ∫ s in (t - charAge q ω_c)..t, |H₁ s - H₂ s| ≤ ∫ s in (0 : ℝ)..t, |H₁ s - H₂ s| := by
    have h0_le : 0 ≤ t - charAge q ω_c := sub_nonneg.mpr (hle_ωc ω_c ⟨hω_c_mem.1, le_rfl⟩)
    have h_le_t : t - charAge q ω_c ≤ t := by
      have hG_nn : 0 ≤ charAge q ω_c := (mapsTo_charAge hq hω_c_mem).1
      linarith
    have hi0 : IntervalIntegrable (fun s ↦ |H₁ s - H₂ s|) volume 0 (t - charAge q ω_c) :=
      ((hH_cont.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc h0_le
    have hit : IntervalIntegrable (fun s ↦ |H₁ s - H₂ s|) volume (t - charAge q ω_c) t :=
      (hH_cont.mono <| Icc_subset_Ici_self.trans <|
        Ici_subset_Ici.mpr h0_le).intervalIntegrable_of_Icc h_le_t
    rw [← intervalIntegral.integral_add_adjacent_intervals hi0 hit]
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..(t - charAge q ω_c), |H₁ s - H₂ s| :=
      intervalIntegral.integral_nonneg h0_le fun _ _ ↦ abs_nonneg _
    linarith
  calc ∫ ω in (0 : ℝ)..q.ω₀, w ω * |charDensity q φ H₁ t ω - charDensity q φ H₂ t ω|
      = ∫ ω in (0 : ℝ)..ω_c, w ω * |charDensity q φ H₁ t ω - charDensity q φ H₂ t ω| := hsplit
    _ ≤ (W * K_gπ) * ∫ ω in (0 : ℝ)..ω_c,
          (q.g ω)⁻¹ * |H₁ (t - charAge q ω) - H₂ (t - charAge q ω)| := h_bound_left
    _ = (W * K_gπ) * ∫ s in (t - charAge q ω_c)..t, |H₁ s - H₂ s| := by rw [hcov]
    _ ≤ (W * K_gπ) * ∫ s in (0 : ℝ)..t, |H₁ s - H₂ s| :=
        mul_le_mul_of_nonneg_left hsub_le (mul_nonneg hW_nn hK_nn)

private lemma ciSup_Icc_nonneg {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ContinuousOn f (Icc 0 b)) (h0 : 0 ≤ f 0) :
    0 ≤ ⨆ ω : Icc 0 b, f ω := by
  have hbdd : BddAbove (Set.range fun y : Icc 0 b ↦ f y.1) :=
    ((isCompact_Icc.image_of_continuousOn hf).bddAbove).mono (by
      rintro y ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩)
  exact h0.trans (le_ciSup hbdd ⟨0, ⟨le_rfl, hb⟩⟩)

/-- **Uniqueness of mild solutions on `[0, ∞)` and `[0, ∞) × [0, q.ω₀]`**: any two mild
solutions `(S₁, I₁, V₁, B₁)` and `(S₂, I₂, V₂, B₂)` of `Cholera.IsBetweenHostMildSol` with
identical admissible parameters `q` and initial data `(S₀, φ, V₀, B₀)` coincide identically on
`[0, ∞)` and `[0, ∞) × [0, q.ω₀]`. -/
theorem betweenHostMildSol_eqOn {q : BetweenHostParams} (hq : q.IsAdmissible)
    {S₀ : ℝ} {φ : ℝ → ℝ} {V₀ B₀ : ℝ}
    {S₁ : ℝ → ℝ} {I₁ : ℝ → ℝ → ℝ} {V₁ B₁ : ℝ → ℝ}
    {S₂ : ℝ → ℝ} {I₂ : ℝ → ℝ → ℝ} {V₂ B₂ : ℝ → ℝ}
    (h₁ : IsBetweenHostMildSol q S₀ φ V₀ B₀ S₁ I₁ V₁ B₁)
    (h₂ : IsBetweenHostMildSol q S₀ φ V₀ B₀ S₂ I₂ V₂ B₂) :
    Set.EqOn S₁ S₂ (Ici 0) ∧ Set.EqOn V₁ V₂ (Ici 0) ∧ Set.EqOn B₁ B₂ (Ici 0) ∧
      ∀ t ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀, I₁ t ω = I₂ t ω := by
  have hφ_cont : ContinuousOn φ (Icc 0 q.ω₀) := h₁.phi_cont
  have hcompat : q.g 0 * φ 0 = S₀ * betweenHostForce q φ B₀ := h₁.compat hq
  let H₁ : ℝ → ℝ := fun t ↦ S₁ t * betweenHostForce q (I₁ t) (B₁ t)
  let H₂ : ℝ → ℝ := fun t ↦ S₂ t * betweenHostForce q (I₂ t) (B₂ t)
  have hF₁_cont := h₁.continuousOn_betweenHostForce hq
  have hF₂_cont := h₂.continuousOn_betweenHostForce hq
  have hH₁_cont : ContinuousOn H₁ (Ici 0) := h₁.S_cont.mul hF₁_cont
  have hH₂_cont : ContinuousOn H₂ (Ici 0) := h₂.S_cont.mul hF₂_cont
  have hI₁_eq : ∀ t ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀, I₁ t ω = charDensity q φ H₁ t ω :=
    fun _ ht _ hω ↦ h₁.I_eq_charDensity ht hω
  have hI₂_eq : ∀ t ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀, I₂ t ω = charDensity q φ H₂ t ω :=
    fun _ ht _ hω ↦ h₂.I_eq_charDensity ht hω
  have hc₁ : q.g 0 * φ 0 = H₁ 0 := by
    rw [← h₁.S_zero, ← h₁.B_zero] at hcompat
    have hint : ∫ ω in (0 : ℝ)..q.ω₀, q.P ω * I₁ 0 ω = ∫ ω in (0 : ℝ)..q.ω₀, q.P ω * φ ω :=
      intervalIntegral.integral_congr fun ω hω ↦ by
        rw [uIcc_of_le hq.ω₀_pos.le] at hω; rw [h₁.I_zero hω]
    dsimp only [H₁]; rw [betweenHostForce_def, hint]; exact hcompat
  have hc₂ : q.g 0 * φ 0 = H₂ 0 := by
    rw [← h₂.S_zero, ← h₂.B_zero] at hcompat
    have hint : ∫ ω in (0 : ℝ)..q.ω₀, q.P ω * I₂ 0 ω = ∫ ω in (0 : ℝ)..q.ω₀, q.P ω * φ ω :=
      intervalIntegral.integral_congr fun ω hω ↦ by
        rw [uIcc_of_le hq.ω₀_pos.le] at hω; rw [h₂.I_zero hω]
    dsimp only [H₂]; rw [betweenHostForce_def, hint]; exact hcompat
  have h_on_T : ∀ T ≥ (0 : ℝ),
      EqOn S₁ S₂ (Icc 0 T) ∧ EqOn V₁ V₂ (Icc 0 T) ∧ EqOn B₁ B₂ (Icc 0 T) ∧
        EqOn H₁ H₂ (Icc 0 T) := fun T hT ↦ by
    obtain ⟨M_S, hM_S⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (h₁.S_cont.mono Icc_subset_Ici_self)
    obtain ⟨M_F, hM_F⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hF₂_cont.mono Icc_subset_Ici_self)
    have hM_S_nn : 0 ≤ M_S := (norm_nonneg (S₁ 0)).trans (hM_S 0 ⟨le_rfl, hT⟩)
    have hM_F_nn : 0 ≤ M_F := (norm_nonneg (betweenHostForce q (I₂ 0) (B₂ 0))).trans
      (hM_F 0 ⟨le_rfl, hT⟩)
    let C_P : ℝ := ⨆ ω : Icc 0 q.ω₀, q.P ω
    let C_ξP : ℝ := ⨆ ω : Icc 0 q.ω₀, q.ξ ω * q.P ω
    let K_gπ : ℝ := ⨆ ω : Icc 0 q.ω₀, q.g ω * survivalKernel q ω
    have hC_P_nn : 0 ≤ C_P := ciSup_Icc_nonneg hq.ω₀_pos.le hq.P_cont
      (hq.P_nonneg ⟨le_rfl, hq.ω₀_pos.le⟩)
    have hC_ξP_nn : 0 ≤ C_ξP := ciSup_Icc_nonneg hq.ω₀_pos.le (hq.ξ_cont.mul hq.P_cont)
      (mul_nonneg (hq.ξ_nonneg ⟨le_rfl, hq.ω₀_pos.le⟩) (hq.P_nonneg ⟨le_rfl, hq.ω₀_pos.le⟩))
    have hK_gπ_nn : 0 ≤ K_gπ := ciSup_Icc_nonneg hq.ω₀_pos.le
      (hq.g_cont.mul (continuousOn_survivalKernel hq))
      (mul_pos (hq.g_pos ⟨le_rfl, hq.ω₀_pos.le⟩)
        (survivalKernel_pos hq ⟨le_rfl, hq.ω₀_pos.le⟩)).le
    have h_int_w : ∀ {w : ℝ → ℝ}, ContinuousOn w (Icc 0 q.ω₀) →
        (∀ ω ∈ Icc 0 q.ω₀, 0 ≤ w ω) → ∀ s ∈ Icc 0 T,
        |∫ ω in (0 : ℝ)..q.ω₀, w ω * (I₁ s ω - I₂ s ω)| ≤
          (⨆ ω : Icc 0 q.ω₀, w ω) * K_gπ * ∫ r in (0 : ℝ)..s, |H₁ r - H₂ r| := by
      intro w hw hw_nn s hs
      have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hq.ω₀_pos.le
        (f := fun ω ↦ w ω * (I₁ s ω - I₂ s ω))
      have hcongr : ∫ ω in (0 : ℝ)..q.ω₀, ‖w ω * (I₁ s ω - I₂ s ω)‖ =
          ∫ ω in (0 : ℝ)..q.ω₀, w ω * |charDensity q φ H₁ s ω - charDensity q φ H₂ s ω| :=
        intervalIntegral.integral_congr fun ω hω ↦ by
          rw [uIcc_of_le hq.ω₀_pos.le] at hω
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn ω hω),
            hI₁_eq s hs.1 ω hω, hI₂_eq s hs.1 ω hω]
      rw [Real.norm_eq_abs, hcongr] at hnorm
      exact hnorm.trans (integral_Icc_sub_charDensity_le hq hφ_cont hH₁_cont hH₂_cont hc₁ hc₂
        hw hw_nn hs.1)
    let J : ℝ → ℝ := fun t ↦ ∫ r in (0 : ℝ)..t, |H₁ r - H₂ r|
    let φg : ℝ → ℝ := fun t ↦
      |S₁ t - S₂ t| + |V₁ t - V₂ t| + |B₁ t - B₂ t| + |H₁ t - H₂ t| + J t
    have hJ_cont : ContinuousOn J (Icc 0 T) := by
      have hI : IntegrableOn (fun r ↦ |H₁ r - H₂ r|) (uIcc 0 T) := by
        rw [uIcc_of_le hT]
        exact ((hH₁_cont.sub hH₂_cont).abs.mono Icc_subset_Ici_self).integrableOn_Icc
      have h1 := continuousOn_primitive_interval hI
      rwa [uIcc_of_le hT] at h1
    have hφg_cont : ContinuousOn φg (Icc 0 T) :=
      ((((((h₁.S_cont.sub h₂.S_cont).abs.add (h₁.V_cont.sub h₂.V_cont).abs).add
        (h₁.B_cont.sub h₂.B_cont).abs).add (hH₁_cont.sub hH₂_cont).abs).mono
        Icc_subset_Ici_self).add hJ_cont)
    have hi_φg : ∀ t ∈ Icc 0 T, IntervalIntegrable φg volume 0 t := fun t ht ↦
      (hφg_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hφg_nn : ∀ s ∈ Icc 0 T, 0 ≤ φg s := fun s hs ↦ by
      have hJ_nn : 0 ≤ J s := intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ abs_nonneg _
      dsimp only [φg]; positivity
    have hS_bd : ∀ t ∈ Icc 0 T,
        |S₁ t - S₂ t| ≤ (max q.μ₁ (max q.ρ 1)) * ∫ s in (0 : ℝ)..t, φg s := fun t ht ↦ by
      have hc1 : ContinuousOn (fun s ↦ q.r - q.μ₁ * S₁ s - H₁ s + q.ρ * V₁ s) (Icc 0 t) :=
        (((continuousOn_const.sub (continuousOn_const.mul h₁.S_cont)).sub hH₁_cont).add
          (continuousOn_const.mul h₁.V_cont)).mono Icc_subset_Ici_self
      have hc2 : ContinuousOn (fun s ↦ q.r - q.μ₁ * S₂ s - H₂ s + q.ρ * V₂ s) (Icc 0 t) :=
        (((continuousOn_const.sub (continuousOn_const.mul h₂.S_cont)).sub hH₂_cont).add
          (continuousOn_const.mul h₂.V_cont)).mono Icc_subset_Ici_self
      have hi1 := hc1.intervalIntegrable_of_Icc (μ := volume) ht.1
      have hi2 := hc2.intervalIntegrable_of_Icc (μ := volume) ht.1
      have hsub : S₁ t - S₂ t = ∫ s in (0 : ℝ)..t,
          ((q.r - q.μ₁ * S₁ s - H₁ s + q.ρ * V₁ s) -
            (q.r - q.μ₁ * S₂ s - H₂ s + q.ρ * V₂ s)) := by
        rw [intervalIntegral.integral_sub hi1 hi2]
        have hs1 := h₁.S_eq_integral ht.1; have hs2 := h₂.S_eq_integral ht.1
        dsimp only [H₁, H₂]; linarith
      let cS : ℝ := max q.μ₁ (max q.ρ 1)
      have hcS_μ : q.μ₁ ≤ cS := le_max_left _ _
      have hcS_ρ : q.ρ ≤ cS := (le_max_left _ _).trans (le_max_right _ _)
      have hcS_1 : 1 ≤ cS := (le_max_right _ _).trans (le_max_right _ _)
      have hcS_nn : 0 ≤ cS := zero_le_one.trans hcS_1
      have hnorm_s := intervalIntegral.norm_integral_le_integral_norm (μ := volume) ht.1
        (f := fun s ↦ (q.r - q.μ₁ * S₁ s - H₁ s + q.ρ * V₁ s) -
          (q.r - q.μ₁ * S₂ s - H₂ s + q.ρ * V₂ s))
      rw [Real.norm_eq_abs, ← hsub] at hnorm_s
      refine hnorm_s.trans ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht.1 (hi1.sub hi2).norm ((hi_φg t ht).const_mul cS)
        fun s hs ↦ ?_
      have hJ_nn : 0 ≤ J s := intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ abs_nonneg _
      rw [Real.norm_eq_abs, show (q.r - q.μ₁ * S₁ s - H₁ s + q.ρ * V₁ s) -
          (q.r - q.μ₁ * S₂ s - H₂ s + q.ρ * V₂ s) =
          (-q.μ₁ * (S₁ s - S₂ s) + -(H₁ s - H₂ s)) + q.ρ * (V₁ s - V₂ s) by ring]
      have htri : |(-q.μ₁ * (S₁ s - S₂ s) + -(H₁ s - H₂ s)) + q.ρ * (V₁ s - V₂ s)| ≤
          q.μ₁ * |S₁ s - S₂ s| + |H₁ s - H₂ s| + q.ρ * |V₁ s - V₂ s| := by
        calc |(-q.μ₁ * (S₁ s - S₂ s) + -(H₁ s - H₂ s)) + q.ρ * (V₁ s - V₂ s)|
            ≤ |-q.μ₁ * (S₁ s - S₂ s) + -(H₁ s - H₂ s)| + |q.ρ * (V₁ s - V₂ s)| := abs_add_le _ _
          _ ≤ (|-q.μ₁ * (S₁ s - S₂ s)| + |-(H₁ s - H₂ s)|) + |q.ρ * (V₁ s - V₂ s)| := by
              gcongr; exact abs_add_le _ _
          _ = q.μ₁ * |S₁ s - S₂ s| + |H₁ s - H₂ s| + q.ρ * |V₁ s - V₂ s| := by
              rw [abs_mul, abs_neg, abs_of_nonneg hq.μ₁_pos.le, abs_neg, abs_mul,
                abs_of_nonneg hq.ρ_nonneg]
      dsimp only [φg]
      nlinarith [mul_le_mul_of_nonneg_right hcS_μ (abs_nonneg (S₁ s - S₂ s)),
        mul_le_mul_of_nonneg_right hcS_ρ (abs_nonneg (V₁ s - V₂ s)),
        mul_le_mul_of_nonneg_right hcS_1 (abs_nonneg (H₁ s - H₂ s)),
        mul_nonneg hcS_nn (abs_nonneg (B₁ s - B₂ s)), mul_nonneg hcS_nn hJ_nn]
    have hV_bd : ∀ t ∈ Icc 0 T,
        |V₁ t - V₂ t| ≤ max (q.g q.ω₀ * survivalKernel q q.ω₀) (q.ρ + q.μ₃) *
          ∫ s in (0 : ℝ)..t, φg s := fun t ht ↦ by
      have hI₁_end : ContinuousOn (fun s ↦ I₁ s q.ω₀) (Ici 0) :=
        h₁.I_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hs ↦ ⟨hs, hq.ω₀_pos.le, le_rfl⟩
      have hI₂_end : ContinuousOn (fun s ↦ I₂ s q.ω₀) (Ici 0) :=
        h₂.I_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hs ↦ ⟨hs, hq.ω₀_pos.le, le_rfl⟩
      have hc1 : ContinuousOn (fun s ↦ q.g q.ω₀ * I₁ s q.ω₀ - (q.ρ + q.μ₃) * V₁ s) (Icc 0 t) :=
        ((continuousOn_const.mul hI₁_end).sub (continuousOn_const.mul h₁.V_cont)).mono
          Icc_subset_Ici_self
      have hc2 : ContinuousOn (fun s ↦ q.g q.ω₀ * I₂ s q.ω₀ - (q.ρ + q.μ₃) * V₂ s) (Icc 0 t) :=
        ((continuousOn_const.mul hI₂_end).sub (continuousOn_const.mul h₂.V_cont)).mono
          Icc_subset_Ici_self
      have hi1 := hc1.intervalIntegrable_of_Icc (μ := volume) ht.1
      have hi2 := hc2.intervalIntegrable_of_Icc (μ := volume) ht.1
      have hsub : V₁ t - V₂ t = ∫ s in (0 : ℝ)..t,
          ((q.g q.ω₀ * I₁ s q.ω₀ - (q.ρ + q.μ₃) * V₁ s) -
            (q.g q.ω₀ * I₂ s q.ω₀ - (q.ρ + q.μ₃) * V₂ s)) := by
        rw [intervalIntegral.integral_sub hi1 hi2]
        linarith [h₁.V_eq_integral ht.1, h₂.V_eq_integral ht.1]
      have hgω₀ : 0 ≤ q.g q.ω₀ := (hq.g_pos ⟨hq.ω₀_pos.le, le_rfl⟩).le
      have hπ₀ : 0 ≤ survivalKernel q q.ω₀ := (survivalKernel_pos hq ⟨hq.ω₀_pos.le, le_rfl⟩).le
      have hi_a : IntervalIntegrable (fun s ↦ q.g q.ω₀ * |I₁ s q.ω₀ - I₂ s q.ω₀|) volume 0 t :=
        ((continuousOn_const.mul (hI₁_end.sub hI₂_end).abs).mono
          Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1
      have hi_b : IntervalIntegrable (fun s ↦ (q.ρ + q.μ₃) * |V₁ s - V₂ s|) volume 0 t :=
        ((continuousOn_const.mul (h₁.V_cont.sub h₂.V_cont).abs).mono
          Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1
      have hi_c : IntervalIntegrable
          (fun s ↦ q.g q.ω₀ * survivalKernel q q.ω₀ * |H₁ s - H₂ s|) volume 0 t :=
        ((continuousOn_const.mul (hH₁_cont.sub hH₂_cont).abs).mono
          Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1
      have hbd1 : ∫ s in (0 : ℝ)..t,
            ‖(q.g q.ω₀ * I₁ s q.ω₀ - (q.ρ + q.μ₃) * V₁ s) -
              (q.g q.ω₀ * I₂ s q.ω₀ - (q.ρ + q.μ₃) * V₂ s)‖ ≤
          (∫ s in (0 : ℝ)..t, q.g q.ω₀ * |I₁ s q.ω₀ - I₂ s q.ω₀|) +
            ∫ s in (0 : ℝ)..t, (q.ρ + q.μ₃) * |V₁ s - V₂ s| := by
        rw [← intervalIntegral.integral_add hi_a hi_b]
        refine intervalIntegral.integral_mono_on ht.1 (hi1.sub hi2).norm (hi_a.add hi_b)
          fun s _ ↦ ?_
        rw [Real.norm_eq_abs, show (q.g q.ω₀ * I₁ s q.ω₀ - (q.ρ + q.μ₃) * V₁ s) -
            (q.g q.ω₀ * I₂ s q.ω₀ - (q.ρ + q.μ₃) * V₂ s) =
            q.g q.ω₀ * (I₁ s q.ω₀ - I₂ s q.ω₀) + -(q.ρ + q.μ₃) * (V₁ s - V₂ s) by ring]
        calc |q.g q.ω₀ * (I₁ s q.ω₀ - I₂ s q.ω₀) + -(q.ρ + q.μ₃) * (V₁ s - V₂ s)|
            ≤ |q.g q.ω₀ * (I₁ s q.ω₀ - I₂ s q.ω₀)| + |-(q.ρ + q.μ₃) * (V₁ s - V₂ s)| :=
              abs_add_le _ _
          _ = q.g q.ω₀ * |I₁ s q.ω₀ - I₂ s q.ω₀| + (q.ρ + q.μ₃) * |V₁ s - V₂ s| := by
              rw [abs_mul, abs_of_nonneg hgω₀, abs_mul, abs_neg,
                abs_of_nonneg (add_nonneg hq.ρ_nonneg hq.μ₃_pos.le)]
      have h_eq_on_le : ∀ {s : ℝ}, 0 ≤ s → s ≤ maxTransitAge q →
          |I₁ s q.ω₀ - I₂ s q.ω₀| = 0 := by
        intro s hs0 hsle
        rw [hI₁_eq s hs0 q.ω₀ ⟨hq.ω₀_pos.le, le_rfl⟩,
          hI₂_eq s hs0 q.ω₀ ⟨hq.ω₀_pos.le, le_rfl⟩]
        rcases eq_or_lt_of_le hsle with rfl | hslt
        · have hle' : charAge q q.ω₀ ≤ maxTransitAge q := by rw [← maxTransitAge_def]
          rw [charDensity_of_le hle', charDensity_of_le hle', maxTransitAge_def, sub_self,
            ← hc₁, ← hc₂, sub_self, abs_zero]
        · have hlt : s < charAge q q.ω₀ := by rw [← maxTransitAge_def]; exact hslt
          rw [charDensity_of_lt hlt, charDensity_of_lt hlt, sub_self, abs_zero]
      have hshift : ∫ s in (0 : ℝ)..t, |I₁ s q.ω₀ - I₂ s q.ω₀| ≤
          survivalKernel q q.ω₀ * J t := by
        by_cases htm : t ≤ maxTransitAge q
        · have hzero : ∫ s in (0 : ℝ)..t, |I₁ s q.ω₀ - I₂ s q.ω₀| = 0 := by
            rw [intervalIntegral.integral_of_le ht.1]
            exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
              h_eq_on_le hs.1.le (hs.2.trans htm)
          rw [hzero]
          exact mul_nonneg hπ₀ (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ abs_nonneg _)
        · have hmt : maxTransitAge q < t := not_le.mp htm
          have hm_nn : 0 ≤ maxTransitAge q := (maxTransitAge_pos hq).le
          have hi_a' : IntervalIntegrable (fun s ↦ |I₁ s q.ω₀ - I₂ s q.ω₀|)
              volume 0 (maxTransitAge q) :=
            ((hI₁_end.sub hI₂_end).abs.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hm_nn
          have hi_b' : IntervalIntegrable (fun s ↦ |I₁ s q.ω₀ - I₂ s q.ω₀|)
              volume (maxTransitAge q) t :=
            ((hI₁_end.sub hI₂_end).abs.mono
              (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hm_nn))).intervalIntegrable_of_Icc
                hmt.le
          have h0 : ∫ s in (0 : ℝ)..(maxTransitAge q), |I₁ s q.ω₀ - I₂ s q.ω₀| = 0 := by
            rw [intervalIntegral.integral_of_le hm_nn]
            exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ h_eq_on_le hs.1.le hs.2
          rw [← intervalIntegral.integral_add_adjacent_intervals hi_a' hi_b', h0, zero_add]
          have hc_eq : ∫ s in (maxTransitAge q)..t, |I₁ s q.ω₀ - I₂ s q.ω₀| =
              ∫ s in (maxTransitAge q)..t,
                survivalKernel q q.ω₀ *
                  |H₁ (s - maxTransitAge q) - H₂ (s - maxTransitAge q)| :=
            intervalIntegral.integral_congr fun s hs ↦ by
              rw [uIcc_of_le hmt.le] at hs
              have hle' : charAge q q.ω₀ ≤ s := by rw [← maxTransitAge_def]; exact hs.1
              rw [hI₁_eq s (hm_nn.trans hs.1) q.ω₀ ⟨hq.ω₀_pos.le, le_rfl⟩,
                hI₂_eq s (hm_nn.trans hs.1) q.ω₀ ⟨hq.ω₀_pos.le, le_rfl⟩,
                charDensity_of_le hle', charDensity_of_le hle', ← maxTransitAge_def,
                ← sub_mul, abs_mul, abs_of_nonneg hπ₀, mul_comm]
          rw [hc_eq, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_sub_right (fun r ↦ |H₁ r - H₂ r|) (maxTransitAge q),
            sub_self]
          refine mul_le_mul_of_nonneg_left ?_ hπ₀
          have hsub_nn : 0 ≤ t - maxTransitAge q := sub_nonneg.mpr hmt.le
          have hsub1 : IntervalIntegrable (fun r ↦ |H₁ r - H₂ r|) volume 0 (t - maxTransitAge q) :=
            ((hH₁_cont.sub hH₂_cont).abs.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
              hsub_nn
          have hsub2 : IntervalIntegrable (fun r ↦ |H₁ r - H₂ r|) volume (t - maxTransitAge q) t :=
            ((hH₁_cont.sub hH₂_cont).abs.mono
              (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hsub_nn))).intervalIntegrable_of_Icc
                (by linarith)
          dsimp only [J]
          rw [← intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2]
          have hnn : 0 ≤ ∫ r in (t - maxTransitAge q)..t, |H₁ r - H₂ r| :=
            intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ abs_nonneg _
          linarith
      have hbd2 : ∫ s in (0 : ℝ)..t, q.g q.ω₀ * |I₁ s q.ω₀ - I₂ s q.ω₀| ≤
          ∫ s in (0 : ℝ)..t, q.g q.ω₀ * survivalKernel q q.ω₀ * |H₁ s - H₂ s| := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left hshift hgω₀
      let cV : ℝ := max (q.g q.ω₀ * survivalKernel q q.ω₀) (q.ρ + q.μ₃)
      have hcV_1 : q.g q.ω₀ * survivalKernel q q.ω₀ ≤ cV := le_max_left _ _
      have hcV_2 : q.ρ + q.μ₃ ≤ cV := le_max_right _ _
      have hcV_nn : 0 ≤ cV := (add_nonneg hq.ρ_nonneg hq.μ₃_pos.le).trans hcV_2
      have h_int : ∫ s in (0 : ℝ)..t,
            (q.g q.ω₀ * survivalKernel q q.ω₀ * |H₁ s - H₂ s| + (q.ρ + q.μ₃) * |V₁ s - V₂ s|) ≤
          cV * ∫ s in (0 : ℝ)..t, φg s := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on ht.1 (hi_c.add hi_b) ((hi_φg t ht).const_mul cV)
          fun s hs ↦ ?_
        have hJ_nn : 0 ≤ J s := intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ abs_nonneg _
        dsimp only [φg]
        nlinarith [mul_le_mul_of_nonneg_right hcV_1 (abs_nonneg (H₁ s - H₂ s)),
          mul_le_mul_of_nonneg_right hcV_2 (abs_nonneg (V₁ s - V₂ s)),
          mul_nonneg hcV_nn (abs_nonneg (S₁ s - S₂ s)),
          mul_nonneg hcV_nn (abs_nonneg (B₁ s - B₂ s)), mul_nonneg hcV_nn hJ_nn]
      have hnorm_v := intervalIntegral.norm_integral_le_integral_norm (μ := volume) ht.1
        (f := fun s ↦ (q.g q.ω₀ * I₁ s q.ω₀ - (q.ρ + q.μ₃) * V₁ s) -
          (q.g q.ω₀ * I₂ s q.ω₀ - (q.ρ + q.μ₃) * V₂ s))
      rw [Real.norm_eq_abs, ← hsub] at hnorm_v
      calc |V₁ t - V₂ t|
          ≤ ∫ s in (0 : ℝ)..t, ‖(q.g q.ω₀ * I₁ s q.ω₀ - (q.ρ + q.μ₃) * V₁ s) -
              (q.g q.ω₀ * I₂ s q.ω₀ - (q.ρ + q.μ₃) * V₂ s)‖ := hnorm_v
        _ ≤ (∫ s in (0 : ℝ)..t, q.g q.ω₀ * |I₁ s q.ω₀ - I₂ s q.ω₀|) +
              ∫ s in (0 : ℝ)..t, (q.ρ + q.μ₃) * |V₁ s - V₂ s| := hbd1
        _ ≤ (∫ s in (0 : ℝ)..t, q.g q.ω₀ * survivalKernel q q.ω₀ * |H₁ s - H₂ s|) +
              ∫ s in (0 : ℝ)..t, (q.ρ + q.μ₃) * |V₁ s - V₂ s| := by linarith
        _ = ∫ s in (0 : ℝ)..t, (q.g q.ω₀ * survivalKernel q q.ω₀ * |H₁ s - H₂ s| +
              (q.ρ + q.μ₃) * |V₁ s - V₂ s|) := (intervalIntegral.integral_add hi_c hi_b).symm
        _ ≤ cV * ∫ s in (0 : ℝ)..t, φg s := h_int
    have hB_bd : ∀ t ∈ Icc 0 T,
        |B₁ t - B₂ t| ≤ max (C_ξP * K_gπ) q.σ * ∫ s in (0 : ℝ)..t, φg s := fun t ht ↦ by
      have hξ_cont : ∀ {I : ℝ → ℝ → ℝ},
          ContinuousOn (Function.uncurry I) (Ici 0 ×ˢ Icc 0 q.ω₀) →
          ContinuousOn (fun s ↦ ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I s ω) (Icc 0 t) := by
        intro I hI
        have hF : ContinuousOn (Function.uncurry fun ω s ↦ q.ξ ω * q.P ω * I s ω)
            (Icc 0 q.ω₀ ×ˢ Icc 0 t) :=
          ((hq.ξ_cont.comp (continuous_fst.continuousOn (s := Icc 0 q.ω₀ ×ˢ Icc 0 t))
              fun _ hp ↦ hp.1).mul
            (hq.P_cont.comp (continuous_fst.continuousOn (s := Icc 0 q.ω₀ ×ˢ Icc 0 t))
              fun _ hp ↦ hp.1)).mul
            (hI.comp ((continuous_snd.prodMk continuous_fst).continuousOn
              (s := Icc 0 q.ω₀ ×ˢ Icc 0 t)) fun _ hp ↦ ⟨hp.2.1, hp.1⟩)
        exact intervalIntegral.continuousOn_integral_upper_of_continuousOn hF
          ⟨le_rfl, hq.ω₀_pos.le⟩ continuousOn_const fun _ _ ↦ ⟨hq.ω₀_pos.le, le_rfl⟩
      have hb1 : ContinuousOn (fun s ↦ (∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I₁ s ω) - q.σ * B₁ s)
          (Icc 0 t) :=
        (hξ_cont h₁.I_cont).sub ((continuousOn_const.mul h₁.B_cont).mono Icc_subset_Ici_self)
      have hb2 : ContinuousOn (fun s ↦ (∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I₂ s ω) - q.σ * B₂ s)
          (Icc 0 t) :=
        (hξ_cont h₂.I_cont).sub ((continuousOn_const.mul h₂.B_cont).mono Icc_subset_Ici_self)
      have hi1 := hb1.intervalIntegrable_of_Icc (μ := volume) ht.1
      have hi2 := hb2.intervalIntegrable_of_Icc (μ := volume) ht.1
      have hsub : B₁ t - B₂ t = ∫ s in (0 : ℝ)..t,
          (((∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I₁ s ω) - q.σ * B₁ s) -
            ((∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I₂ s ω) - q.σ * B₂ s)) := by
        rw [intervalIntegral.integral_sub hi1 hi2]
        linarith [h₁.B_eq_integral ht.1, h₂.B_eq_integral ht.1]
      let cB : ℝ := max (C_ξP * K_gπ) q.σ
      have hcB_1 : C_ξP * K_gπ ≤ cB := le_max_left _ _
      have hcB_2 : q.σ ≤ cB := le_max_right _ _
      have hcB_nn : 0 ≤ cB := hq.σ_pos.le.trans hcB_2
      have hnorm_b := intervalIntegral.norm_integral_le_integral_norm (μ := volume) ht.1
        (f := fun s ↦ ((∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I₁ s ω) - q.σ * B₁ s) -
          ((∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I₂ s ω) - q.σ * B₂ s))
      rw [Real.norm_eq_abs, ← hsub] at hnorm_b
      refine hnorm_b.trans ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht.1 (hi1.sub hi2).norm ((hi_φg t ht).const_mul cB)
        fun s hs ↦ ?_
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hξ₁_s : IntervalIntegrable (fun ω ↦ q.ξ ω * q.P ω * I₁ s ω) volume 0 q.ω₀ :=
        ((hq.ξ_cont.mul hq.P_cont).mul
          (h₁.I_cont.comp ((continuousOn_const (c := s)).prodMk continuousOn_id)
            fun _ hω ↦ ⟨hs.1, hω⟩)).intervalIntegrable_of_Icc hq.ω₀_pos.le
      have hξ₂_s : IntervalIntegrable (fun ω ↦ q.ξ ω * q.P ω * I₂ s ω) volume 0 q.ω₀ :=
        ((hq.ξ_cont.mul hq.P_cont).mul
          (h₂.I_cont.comp ((continuousOn_const (c := s)).prodMk continuousOn_id)
            fun _ hω ↦ ⟨hs.1, hω⟩)).intervalIntegrable_of_Icc hq.ω₀_pos.le
      have hsub_int :
          (∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I₁ s ω) -
              (∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I₂ s ω) =
            ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * (I₁ s ω - I₂ s ω) := by
        rw [← intervalIntegral.integral_sub hξ₁_s hξ₂_s]
        refine intervalIntegral.integral_congr fun ω _ ↦ ?_; ring
      rw [Real.norm_eq_abs, show ((∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I₁ s ω) - q.σ * B₁ s) -
          ((∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I₂ s ω) - q.σ * B₂ s) =
          (∫ ω in (0 : ℝ)..q.ω₀, (q.ξ ω * q.P ω) * (I₁ s ω - I₂ s ω)) +
            (-q.σ * (B₁ s - B₂ s)) by
        rw [← hsub_int]; simp only [mul_assoc]; ring]
      have htri : |(∫ ω in (0 : ℝ)..q.ω₀, (q.ξ ω * q.P ω) * (I₁ s ω - I₂ s ω)) +
            (-q.σ * (B₁ s - B₂ s))| ≤
          C_ξP * K_gπ * J s + q.σ * |B₁ s - B₂ s| := by
        calc |(∫ ω in (0 : ℝ)..q.ω₀, (q.ξ ω * q.P ω) * (I₁ s ω - I₂ s ω)) +
                (-q.σ * (B₁ s - B₂ s))|
            ≤ |∫ ω in (0 : ℝ)..q.ω₀, (q.ξ ω * q.P ω) * (I₁ s ω - I₂ s ω)| +
                |-q.σ * (B₁ s - B₂ s)| := abs_add_le _ _
          _ ≤ C_ξP * K_gπ * J s + q.σ * |B₁ s - B₂ s| := by
              rw [abs_mul, abs_neg, abs_of_nonneg hq.σ_pos.le]
              have hbw := h_int_w (w := fun ω ↦ q.ξ ω * q.P ω) (hq.ξ_cont.mul hq.P_cont)
                (fun ω hω ↦ mul_nonneg (hq.ξ_nonneg hω) (hq.P_nonneg hω)) s hsT
              dsimp only [C_ξP, J] at hbw ⊢
              linarith
      have hJ_nn : 0 ≤ J s := intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ abs_nonneg _
      dsimp only [φg]
      nlinarith [mul_le_mul_of_nonneg_right hcB_1 hJ_nn,
        mul_le_mul_of_nonneg_right hcB_2 (abs_nonneg (B₁ s - B₂ s)),
        mul_nonneg hcB_nn (abs_nonneg (S₁ s - S₂ s)),
        mul_nonneg hcB_nn (abs_nonneg (V₁ s - V₂ s)),
        mul_nonneg hcB_nn (abs_nonneg (H₁ s - H₂ s))]
    have hJ_bd : ∀ t ∈ Icc 0 T, J t ≤ 1 * ∫ s in (0 : ℝ)..t, φg s := fun t ht ↦ by
      rw [one_mul]
      have hi_l : IntervalIntegrable (fun s ↦ |H₁ s - H₂ s|) volume 0 t :=
        ((hH₁_cont.sub hH₂_cont).abs.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1
      refine intervalIntegral.integral_mono_on ht.1 hi_l (hi_φg t ht) fun s hs ↦ ?_
      have hJ_nn : 0 ≤ J s := intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ abs_nonneg _
      dsimp only [φg]
      linarith [abs_nonneg (S₁ s - S₂ s), abs_nonneg (V₁ s - V₂ s), abs_nonneg (B₁ s - B₂ s)]
    let cS : ℝ := max q.μ₁ (max q.ρ 1)
    let cV : ℝ := max (q.g q.ω₀ * survivalKernel q q.ω₀) (q.ρ + q.μ₃)
    let cB : ℝ := max (C_ξP * K_gπ) q.σ
    let cH : ℝ := M_F * cS + M_S * q.βe * cB + M_S * q.βh * C_P * K_gπ
    let K_tot : ℝ := cS + cV + cB + cH + 1
    have hK_tot_nn : 0 ≤ K_tot := by
      have hcS_nn : 0 ≤ cS := zero_le_one.trans ((le_max_right _ _).trans (le_max_right _ _))
      have hcV_nn : 0 ≤ cV := (add_nonneg hq.ρ_nonneg hq.μ₃_pos.le).trans (le_max_right _ _)
      have hcB_nn : 0 ≤ cB := hq.σ_pos.le.trans (le_max_right _ _)
      have hcH_nn : 0 ≤ cH := by
        dsimp only [cH]; have hβe := hq.βe_nonneg; have hβh := hq.βh_nonneg; positivity
      dsimp only [K_tot]; linarith
    have hH_bd : ∀ t ∈ Icc 0 T, |H₁ t - H₂ t| ≤ cH * ∫ s in (0 : ℝ)..t, φg s := fun t ht ↦ by
      have hPI₁ : IntervalIntegrable (fun ω ↦ q.P ω * I₁ t ω) volume 0 q.ω₀ :=
        (hq.P_cont.mul (h₁.I_cont.comp ((continuousOn_const (c := t)).prodMk continuousOn_id)
          fun _ hω ↦ ⟨ht.1, hω⟩)).intervalIntegrable_of_Icc hq.ω₀_pos.le
      have hPI₂ : IntervalIntegrable (fun ω ↦ q.P ω * I₂ t ω) volume 0 q.ω₀ :=
        (hq.P_cont.mul (h₂.I_cont.comp ((continuousOn_const (c := t)).prodMk continuousOn_id)
          fun _ hω ↦ ⟨ht.1, hω⟩)).intervalIntegrable_of_Icc hq.ω₀_pos.le
      have hF_diff :
          |betweenHostForce q (I₁ t) (B₁ t) - betweenHostForce q (I₂ t) (B₂ t)| ≤
            q.βe * |B₁ t - B₂ t| + q.βh * C_P * K_gπ * J t := by
        rw [betweenHostForce_def, betweenHostForce_def]
        have hsub_int :
            (∫ ω in (0 : ℝ)..q.ω₀, q.P ω * I₁ t ω) - (∫ ω in (0 : ℝ)..q.ω₀, q.P ω * I₂ t ω) =
              ∫ ω in (0 : ℝ)..q.ω₀, q.P ω * (I₁ t ω - I₂ t ω) := by
          rw [← intervalIntegral.integral_sub hPI₁ hPI₂]
          refine intervalIntegral.integral_congr fun ω _ ↦ ?_; ring
        have hsplit : (q.βh * ∫ ω in (0 : ℝ)..q.ω₀, q.P ω * I₁ t ω) + q.βe * B₁ t -
              ((q.βh * ∫ ω in (0 : ℝ)..q.ω₀, q.P ω * I₂ t ω) + q.βe * B₂ t) =
            q.βh * (∫ ω in (0 : ℝ)..q.ω₀, q.P ω * (I₁ t ω - I₂ t ω)) +
              q.βe * (B₁ t - B₂ t) := by rw [← hsub_int]; ring
        rw [hsplit]
        have htri := abs_add_le (q.βh * ∫ ω in (0 : ℝ)..q.ω₀, q.P ω * (I₁ t ω - I₂ t ω))
          (q.βe * (B₁ t - B₂ t))
        rw [abs_mul, abs_mul, abs_of_nonneg hq.βh_nonneg, abs_of_nonneg hq.βe_nonneg] at htri
        have h1 := h_int_w hq.P_cont (fun ω hω ↦ hq.P_nonneg hω) t ht
        nlinarith [hq.βh_nonneg, htri, h1]
      have hS_norm : |S₁ t| ≤ M_S := by simpa only [Real.norm_eq_abs] using hM_S t ht
      have hF_norm : |betweenHostForce q (I₂ t) (B₂ t)| ≤ M_F := by
        simpa only [Real.norm_eq_abs] using hM_F t ht
      have hsplit : H₁ t - H₂ t =
          S₁ t * (betweenHostForce q (I₁ t) (B₁ t) - betweenHostForce q (I₂ t) (B₂ t)) +
            (S₁ t - S₂ t) * betweenHostForce q (I₂ t) (B₂ t) := by
        dsimp only [H₁, H₂]; ring
      have hH_le : |H₁ t - H₂ t| ≤ M_F * |S₁ t - S₂ t| + M_S * q.βe * |B₁ t - B₂ t| +
          M_S * q.βh * C_P * K_gπ * J t := by
        rw [hsplit]
        calc |S₁ t * (betweenHostForce q (I₁ t) (B₁ t) - betweenHostForce q (I₂ t) (B₂ t)) +
                (S₁ t - S₂ t) * betweenHostForce q (I₂ t) (B₂ t)|
            ≤ |S₁ t * (betweenHostForce q (I₁ t) (B₁ t) - betweenHostForce q (I₂ t) (B₂ t))| +
                |(S₁ t - S₂ t) * betweenHostForce q (I₂ t) (B₂ t)| := abs_add_le _ _
          _ = |S₁ t| * |betweenHostForce q (I₁ t) (B₁ t) - betweenHostForce q (I₂ t) (B₂ t)| +
                |S₁ t - S₂ t| * |betweenHostForce q (I₂ t) (B₂ t)| := by rw [abs_mul, abs_mul]
          _ ≤ M_S * (q.βe * |B₁ t - B₂ t| + q.βh * C_P * K_gπ * J t) +
                |S₁ t - S₂ t| * M_F := by gcongr
          _ = M_F * |S₁ t - S₂ t| + M_S * q.βe * |B₁ t - B₂ t| +
                M_S * q.βh * C_P * K_gπ * J t := by ring
      have hJ_le := hJ_bd t ht; rw [one_mul] at hJ_le
      have h2 := hS_bd t ht; have h3 := hB_bd t ht
      have hS_nonneg : 0 ≤ M_S * q.βe := mul_nonneg hM_S_nn hq.βe_nonneg
      have hP_nonneg : 0 ≤ M_S * q.βh * C_P * K_gπ := by
        have := hq.βh_nonneg; positivity
      dsimp only [cH]
      calc |H₁ t - H₂ t|
          ≤ M_F * |S₁ t - S₂ t| + M_S * q.βe * |B₁ t - B₂ t| +
              M_S * q.βh * C_P * K_gπ * J t := hH_le
        _ ≤ M_F * (cS * ∫ s in (0 : ℝ)..t, φg s) + M_S * q.βe * (cB * ∫ s in (0 : ℝ)..t, φg s) +
              M_S * q.βh * C_P * K_gπ * ∫ s in (0 : ℝ)..t, φg s := by gcongr
        _ = (M_F * cS + M_S * q.βe * cB + M_S * q.βh * C_P * K_gπ) *
              ∫ s in (0 : ℝ)..t, φg s := by ring
    have hφg_le : ∀ t ∈ Icc 0 T, φg t ≤ 0 + K_tot * ∫ s in (0 : ℝ)..t, φg s := fun t ht ↦ by
      have h1 := hS_bd t ht; have h2 := hV_bd t ht
      have h3 := hB_bd t ht; have h4 := hH_bd t ht; have h5 := hJ_bd t ht
      dsimp only [φg, K_tot, cS, cV, cB] at h1 h2 h3 h4 h5 ⊢
      linarith
    have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral hφg_cont hK_tot_nn hφg_le
    have hkill : ∀ t ∈ Icc 0 T,
        |S₁ t - S₂ t| = 0 ∧ |V₁ t - V₂ t| = 0 ∧ |B₁ t - B₂ t| = 0 ∧ |H₁ t - H₂ t| = 0 := by
      intro t ht
      have hle := hgron t ht; rw [zero_mul] at hle
      have hz := le_antisymm hle (hφg_nn t ht)
      have hJ_nn : 0 ≤ J t := intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ abs_nonneg _
      have ha1 := abs_nonneg (S₁ t - S₂ t); have ha2 := abs_nonneg (V₁ t - V₂ t)
      have ha3 := abs_nonneg (B₁ t - B₂ t); have ha4 := abs_nonneg (H₁ t - H₂ t)
      dsimp only [φg] at hz
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact ⟨fun t ht ↦ sub_eq_zero.mp (abs_eq_zero.mp (hkill t ht).1),
      fun t ht ↦ sub_eq_zero.mp (abs_eq_zero.mp (hkill t ht).2.1),
      fun t ht ↦ sub_eq_zero.mp (abs_eq_zero.mp (hkill t ht).2.2.1),
      fun t ht ↦ sub_eq_zero.mp (abs_eq_zero.mp (hkill t ht).2.2.2)⟩
  refine ⟨fun t ht ↦ (h_on_T t ht).1 ⟨ht, le_rfl⟩,
    fun t ht ↦ (h_on_T t ht).2.1 ⟨ht, le_rfl⟩,
    fun t ht ↦ (h_on_T t ht).2.2.1 ⟨ht, le_rfl⟩, fun t ht ω hω ↦ ?_⟩
  rw [hI₁_eq t ht ω hω, hI₂_eq t ht ω hω]
  by_cases hlt : t < charAge q ω
  · rw [charDensity_of_lt hlt, charDensity_of_lt hlt]
  · have hle : charAge q ω ≤ t := le_of_not_gt hlt
    rw [charDensity_of_le hle, charDensity_of_le hle,
      (h_on_T (t - charAge q ω) (sub_nonneg.mpr hle)).2.2.2 ⟨sub_nonneg.mpr hle, le_rfl⟩]

/-- **Classical solutions are mild solutions**: every classical solution
`Cholera.IsBetweenHostClassicalSol` whose time and flux partial derivatives `It` and `gIω` are
jointly continuous on `[0, ∞) × [0, q.ω₀]` satisfies `Cholera.IsBetweenHostMildSol`. -/
theorem IsBetweenHostClassicalSol.isBetweenHostMildSol {q : BetweenHostParams}
    (hq : q.IsAdmissible) {S₀ : ℝ} {φ : ℝ → ℝ} {V₀ B₀ : ℝ}
    {S : ℝ → ℝ} {I : ℝ → ℝ → ℝ} {V B : ℝ → ℝ}
    (h : IsBetweenHostClassicalSol q S₀ φ V₀ B₀ S I V B)
    (h_c1 : ∃ It gIω : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry It) (Ici 0 ×ˢ Icc 0 q.ω₀) ∧
      ContinuousOn (Function.uncurry gIω) (Ici 0 ×ˢ Icc 0 q.ω₀) ∧
      ∀ t ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀,
        HasDerivWithinAt (fun s ↦ I s ω) (It t ω) (Ici 0) t ∧
        HasDerivWithinAt (fun y ↦ q.g y * I t y) (gIω t ω) (Icc 0 q.ω₀) ω ∧
        It t ω + gIω t ω = -q.μ₂ ω * I t ω) :
    IsBetweenHostMildSol q S₀ φ V₀ B₀ S I V B := by
  rcases (isBetweenHostClassicalSol_iff.mp h) with
    ⟨hS_cont, hV_cont, hB_cont, hI_cont, hS0, hV0, hB0, hI0, hbdy, hdS, hdV, hdB, _⟩
  rcases h_c1 with ⟨It, gIω, hIt_cont, hgIω_cont, hpde⟩
  have hI_char : ∀ t ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀,
      I t ω = charDensity q φ (fun s ↦ S s * betweenHostForce q (I s) (B s)) t ω :=
    fun t ht ω hω ↦ eq_charDensity_of_transport_pde hq hIt_cont hgIω_cont
      (fun s hs y hy ↦ (hpde s hs y hy).1) (fun s hs y hy ↦ (hpde s hs y hy).2.1)
      (fun s hs y hy ↦ (hpde s hs y hy).2.2) hI0 hbdy ht hω
  have hF_cont : ContinuousOn (fun t ↦ betweenHostForce q (I t) (B t)) (Ici 0) := by
    have hPI_cont : ContinuousOn (fun t ↦ ∫ ω in (0 : ℝ)..q.ω₀, q.P ω * I t ω) (Ici 0) := by
      refine continuousOn_Ici_of_Icc fun T hT ↦ ?_
      have hF : ContinuousOn (Function.uncurry fun ω t ↦ q.P ω * I t ω)
          (Icc 0 q.ω₀ ×ˢ Icc 0 T) :=
        (hq.P_cont.comp (continuous_fst.continuousOn (s := Icc 0 q.ω₀ ×ˢ Icc 0 T))
            fun _ hp ↦ hp.1).mul
          (hI_cont.comp ((continuous_snd.prodMk continuous_fst).continuousOn
            (s := Icc 0 q.ω₀ ×ˢ Icc 0 T)) fun _ hp ↦ ⟨hp.2.1, hp.1⟩)
      exact intervalIntegral.continuousOn_integral_upper_of_continuousOn hF
        ⟨le_rfl, hq.ω₀_pos.le⟩ continuousOn_const fun _ _ ↦ ⟨hq.ω₀_pos.le, le_rfl⟩
    exact ((continuousOn_const.mul hPI_cont).add (continuousOn_const.mul hB_cont)).congr
      fun t _ ↦ betweenHostForce_def q (I t) (B t)
  have hint_deriv : ∀ {f f' : ℝ → ℝ}, ContinuousOn f' (Ici 0) →
      (∀ t ∈ Ici 0, HasDerivWithinAt f (f' t) (Ici 0) t) → ∀ t ∈ Ici 0,
      f t = f 0 + ∫ s in (0 : ℝ)..t, f' s := by
    intro f f' hf' hdf t ht
    have h_diff : ∀ s ∈ Icc 0 t, HasDerivWithinAt f (f' s) (Icc 0 t) s := fun s hs ↦
      (hdf s hs.1).mono Icc_subset_Ici_self
    have hint : IntervalIntegrable f' volume 0 t :=
      (hf'.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (fun s hs ↦ (h_diff s hs).continuousWithinAt)
      (fun s hs ↦ (h_diff s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) hint
    linarith
  refine isBetweenHostMildSol_iff.mpr
    ⟨hS_cont, hV_cont, hB_cont, hI_cont, hS0, hV0, hB0, hI0, hI_char, ?_, ?_, ?_⟩
  · intro t ht
    have hf' : ContinuousOn
        (fun s ↦ q.r - q.μ₁ * S s - S s * betweenHostForce q (I s) (B s) + q.ρ * V s) (Ici 0) :=
      (((continuousOn_const.sub (continuousOn_const.mul hS_cont)).sub (hS_cont.mul hF_cont)).add
        (continuousOn_const.mul hV_cont))
    rw [← hS0]; exact hint_deriv hf' hdS t ht
  · intro t ht
    have hI_end : ContinuousOn (fun s ↦ I s q.ω₀) (Ici 0) :=
      hI_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hs ↦ ⟨hs, hq.ω₀_pos.le, le_rfl⟩
    rw [← hV0]
    exact hint_deriv ((continuousOn_const.mul hI_end).sub (continuousOn_const.mul hV_cont)) hdV t ht
  · intro t ht
    have hξPI_cont : ContinuousOn (fun s ↦ ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I s ω)
        (Ici 0) := continuousOn_Ici_of_Icc fun T hT ↦ by
      have hF : ContinuousOn (Function.uncurry fun ω s ↦ q.ξ ω * q.P ω * I s ω)
          (Icc 0 q.ω₀ ×ˢ Icc 0 T) :=
        ((hq.ξ_cont.comp (continuous_fst.continuousOn (s := Icc 0 q.ω₀ ×ˢ Icc 0 T))
            fun _ hp ↦ hp.1).mul
          (hq.P_cont.comp (continuous_fst.continuousOn (s := Icc 0 q.ω₀ ×ˢ Icc 0 T))
            fun _ hp ↦ hp.1)).mul
          (hI_cont.comp ((continuous_snd.prodMk continuous_fst).continuousOn
            (s := Icc 0 q.ω₀ ×ˢ Icc 0 T)) fun _ hp ↦ ⟨hp.2.1, hp.1⟩)
      exact intervalIntegral.continuousOn_integral_upper_of_continuousOn hF
        ⟨le_rfl, hq.ω₀_pos.le⟩ continuousOn_const fun _ _ ↦ ⟨hq.ω₀_pos.le, le_rfl⟩
    rw [← hB0]; exact hint_deriv (hξPI_cont.sub (continuousOn_const.mul hB_cont)) hdB t ht

/-- **Uniqueness of classical solutions with continuous partial derivatives**: any two classical
solutions `(S₁, I₁, V₁, B₁)` and `(S₂, I₂, V₂, B₂)` with identical admissible parameters `q`,
initial data `(S₀, φ, V₀, B₀)`, and jointly continuous partial derivatives coincide on `[0, ∞)` and
`[0, ∞) × [0, q.ω₀]`. -/
theorem betweenHostClassicalSol_eqOn {q : BetweenHostParams} (hq : q.IsAdmissible)
    {S₀ : ℝ} {φ : ℝ → ℝ} {V₀ B₀ : ℝ}
    {S₁ : ℝ → ℝ} {I₁ : ℝ → ℝ → ℝ} {V₁ B₁ : ℝ → ℝ}
    {S₂ : ℝ → ℝ} {I₂ : ℝ → ℝ → ℝ} {V₂ B₂ : ℝ → ℝ}
    (h₁ : IsBetweenHostClassicalSol q S₀ φ V₀ B₀ S₁ I₁ V₁ B₁)
    (h₂ : IsBetweenHostClassicalSol q S₀ φ V₀ B₀ S₂ I₂ V₂ B₂)
    (hc₁ : ∃ It₁ gIω₁ : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry It₁) (Ici 0 ×ˢ Icc 0 q.ω₀) ∧
      ContinuousOn (Function.uncurry gIω₁) (Ici 0 ×ˢ Icc 0 q.ω₀) ∧
      ∀ t ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀,
        HasDerivWithinAt (fun s ↦ I₁ s ω) (It₁ t ω) (Ici 0) t ∧
        HasDerivWithinAt (fun y ↦ q.g y * I₁ t y) (gIω₁ t ω) (Icc 0 q.ω₀) ω ∧
        It₁ t ω + gIω₁ t ω = -q.μ₂ ω * I₁ t ω)
    (hc₂ : ∃ It₂ gIω₂ : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry It₂) (Ici 0 ×ˢ Icc 0 q.ω₀) ∧
      ContinuousOn (Function.uncurry gIω₂) (Ici 0 ×ˢ Icc 0 q.ω₀) ∧
      ∀ t ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀,
        HasDerivWithinAt (fun s ↦ I₂ s ω) (It₂ t ω) (Ici 0) t ∧
        HasDerivWithinAt (fun y ↦ q.g y * I₂ t y) (gIω₂ t ω) (Icc 0 q.ω₀) ω ∧
        It₂ t ω + gIω₂ t ω = -q.μ₂ ω * I₂ t ω) :
    Set.EqOn S₁ S₂ (Ici 0) ∧ Set.EqOn V₁ V₂ (Ici 0) ∧ Set.EqOn B₁ B₂ (Ici 0) ∧
      ∀ t ∈ Ici 0, ∀ ω ∈ Icc 0 q.ω₀, I₁ t ω = I₂ t ω :=
  betweenHostMildSol_eqOn hq (h₁.isBetweenHostMildSol hq hc₁) (h₂.isBetweenHostMildSol hq hc₂)

end

end Papers.arxiv_2105_12675.Cholera

end
