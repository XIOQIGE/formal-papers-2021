module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakir Aharonov, Jussi Behrndt, Fabrizio
   Colombo, Peter Schlosser, "A unified approach to Schr\"odinger evolution of superoscillations
   and supershifts", arXiv:2102.11795, https://arxiv.org/abs/2102.11795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11795.GreensAC12
public import Papers.arxiv_2102_11795.GreensInitial
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Unconditional Schrödinger Solution Theorem (Theorem 3.4) and Slice-Integrability Counterexample

This module completes the proof of Theorem 3.4 (`satz_Greensfunction`, `main.tex:484-499, 565-575`)
by combining $\mathrm{AC}_{1,2}$ regularity (`GreensAC12`), initial-value convergence
(`GreensInitial`), and the almost-everywhere Schrödinger PDE identity into
`greensFunction_isSchrodingerSolution`.

It also proves `freeParticle_perturbedA1_not_slice_locallyIntegrableOn` (Source discrepancy 1,
`main.tex:454, 554-569`), demonstrating on the free particle that 2D local integrability
$A_1 \in L^1_{\mathrm{loc}}((0, T) \times \mathbb{R})$ alone does not imply 1D slice local
integrability $t \mapsto A_1(t, x) \in L^1_{\mathrm{loc}}((0, T))$ for every $x \in \mathbb{R}$.
-/

public section

namespace Papers.arxiv_2102_11795

open Complex Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped Interval

private lemma measurable_uncurry_iff {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {g : α → β → γ} :
    Measurable (Function.uncurry g) ↔ Measurable (fun p : α × β => g p.1 p.2) := by
  have heq : Function.uncurry g = fun p : α × β => g p.1 p.2 := by
    ext ⟨a, b⟩; rfl
  rw [heq]

private lemma measurable_uncurry_swap {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (f : α → β → γ) (hf : Measurable (fun p : α × β => f p.1 p.2)) :
    Measurable (Function.uncurry fun b a => f a b) := by
  have heq : (Function.uncurry fun b a => f a b) =
      (fun p : α × β => f p.1 p.2) ∘ Prod.swap := by
    ext ⟨b, a⟩; rfl
  rw [heq]
  exact hf.comp measurable_swap

private lemma waveFunction_ae_deriv_t {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F hG.Ω)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ hG.Ω, ‖F z‖ ≤ A * Real.exp (B * ‖z‖))
    (hac : InAC12 T (waveFunction G (fun y : ℝ => F y))) :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict (timeInterval T ×ˢ univ),
      deriv (fun s => waveFunction G (fun y : ℝ => F y) s p.2) p.1 =
        waveDensityT hG F p.1 p.2 := by
  classical
  let Ψ : ℝ → ℝ → ℂ := waveFunction G (fun y : ℝ => F y)
  have hF_cont := continuous_on_rotatedRay hG hf
  let Ψ_ext : ℝ × ℝ → ℂ := (timeInterval T ×ˢ (univ : Set ℝ)).indicator fun p =>
    Complex.exp (Complex.I * (hG.α : ℂ)) *
      ∫ y : ℝ, greenExt T G hG.α (p.1, (p.2, y)) *
        F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))
  have hΨ_ext_eq :
      ((timeInterval T ×ˢ (univ : Set ℝ)).indicator fun p : ℝ × ℝ => Ψ p.1 p.2) = Ψ_ext := by
    ext ⟨t, x⟩
    by_cases ht : t ∈ timeInterval T
    · simp only [Ψ_ext, Ψ, mem_prod, mem_univ, and_true, ht, indicator_of_mem]
      rw [waveFunction_eq_rotatedIntegral hG hf hA hB hbound ht x]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [greenExt_def]
      simp [ht]
    · simp [Ψ_ext, ht]
  have hΨ_meas :
      Measurable ((timeInterval T ×ˢ (univ : Set ℝ)).indicator fun p : ℝ × ℝ => Ψ p.1 p.2) := by
    rw [hΨ_ext_eq]
    have hint_sm : StronglyMeasurable (fun p : ℝ × ℝ =>
        ∫ y : ℝ, greenExt T G hG.α (p.1, (p.2, y)) *
          F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) := by
      have hm : Measurable (fun q : (ℝ × ℝ) × ℝ =>
          greenExt T G hG.α (q.1.1, (q.1.2, q.2)) *
            F ((q.2 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) :=
        ((measurable_greenExt hG).comp
          ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
          (hF_cont.measurable.comp measurable_snd)
      exact hm.stronglyMeasurable.integral_prod_right'
    exact (measurable_const.mul hint_sm.measurable).indicator
      ((isOpen_timeInterval T).measurableSet.prod MeasurableSet.univ)
  have hgT_meas : Measurable (fun p : ℝ × ℝ => waveDensityT hG F p.1 p.2) := by
    have hint_sm : StronglyMeasurable (fun p : ℝ × ℝ =>
        ∫ y : ℝ, greenDt T G hG.α (p.1, (p.2, y)) *
          F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) := by
      have hm : Measurable (fun q : (ℝ × ℝ) × ℝ =>
          greenDt T G hG.α (q.1.1, (q.1.2, q.2)) *
            F ((q.2 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) :=
        (((stronglyMeasurable_greenDt hG).measurable).comp
          ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
          (hF_cont.measurable.comp measurable_snd)
      exact hm.stronglyMeasurable.integral_prod_right'
    have heq : (fun p : ℝ × ℝ => waveDensityT hG F p.1 p.2) =
        (timeInterval T ×ˢ (univ : Set ℝ)).indicator fun p : ℝ × ℝ =>
          Complex.exp (Complex.I * (hG.α : ℂ)) *
            ∫ y : ℝ, greenDt T G hG.α (p.1, (p.2, y)) *
              F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) := by
      ext ⟨t, x⟩; rw [waveDensityT_def]; by_cases ht : t ∈ timeInterval T <;> simp [ht]
    rw [heq]
    exact (measurable_const.mul hint_sm.measurable).indicator
      ((isOpen_timeInterval T).measurableSet.prod MeasurableSet.univ)
  have hS_t := measurableSet_hasDerivAt_fst (isOpen_timeInterval T)
    (fun x => (hac.1 x).continuousOn (convex_timeInterval T)) hΨ_meas
    (measurable_uncurry_iff.mpr hgT_meas)
  let E_t : Set (ℝ × ℝ) :=
    Prod.swap ⁻¹' {p : ℝ × ℝ | p.1 ∈ timeInterval T ∧
      HasDerivAt (fun s => Ψ s p.2) (waveDensityT hG F p.1 p.2) p.1}
  have hE_t : MeasurableSet E_t := hS_t.preimage measurable_swap
  have hswap : ∀ᵐ q : ℝ × ℝ ∂volume.prod (volume.restrict (timeInterval T)), q ∈ E_t := by
    refine (ae_prod_iff_ae_ae hE_t).mpr ?_
    refine Filter.Eventually.of_forall fun x => ?_
    obtain ⟨hloc_t, hftc_t⟩ := waveFunction_time_ac_and_density hG hf hA hB hbound x
    have hcov_ae : ∀ᵐ τ ∂volume.restrict (timeInterval T),
        HasDerivAt (fun s => Ψ s x) (waveDensityT hG F τ x) τ := by
      let Q : Type := {q : ℚ × ℚ // Icc (q.1 : ℝ) (q.2 : ℝ) ⊆ timeInterval T}
      have hcov : timeInterval T = ⋃ q : Q, Ioo (q.1.1 : ℝ) (q.1.2 : ℝ) := by
        ext τ
        simp only [mem_iUnion, mem_Ioo]
        constructor
        · intro hτ
          obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_timeInterval T) τ hτ
          obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show τ - r < τ by linarith)
          obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show τ < τ + r by linarith)
          have hsub : Icc (q₁ : ℝ) (q₂ : ℝ) ⊆ timeInterval T := by
            intro s hs; apply hr_sub
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
          exact ⟨⟨(q₁, q₂), hsub⟩, hq₁_hi, hq₂_lo⟩
        · rintro ⟨q, h1, h2⟩; exact q.2 ⟨h1.le, h2.le⟩
      rw [hcov, ae_restrict_iUnion_iff]
      intro q
      by_cases hle : (q.1.1 : ℝ) ≤ (q.1.2 : ℝ)
      · have ha_mem : (q.1.1 : ℝ) ∈ timeInterval T := q.2 (left_mem_Icc.mpr hle)
        have hint : IntervalIntegrable (fun s => waveDensityT hG F s x) volume
            (q.1.1 : ℝ) (q.1.2 : ℝ) := by
          have hi := (hloc_t.mono_set q.2).integrableOn_isCompact isCompact_Icc
          rw [← uIcc_of_le hle] at hi
          exact hi.intervalIntegrable
        have hae_i := hint.ae_hasDerivAt_integral
        rw [uIcc_of_le hle] at hae_i
        rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [hae_i] with τ hτ hτ_mem
        have hd := (hτ ⟨hτ_mem.1.le, hτ_mem.2.le⟩ (q.1.1 : ℝ) ⟨le_rfl, hle⟩).const_add
          (Ψ (q.1.1 : ℝ) x)
        have hev : (fun s => Ψ (q.1.1 : ℝ) x +
            ∫ u in (q.1.1 : ℝ)..s, waveDensityT hG F u x) =ᶠ[𝓝 τ] fun s => Ψ s x := by
          filter_upwards [(isOpen_timeInterval T).mem_nhds
            (q.2 ⟨hτ_mem.1.le, hτ_mem.2.le⟩)] with s hs
          rw [← hftc_t (q.1.1 : ℝ) ha_mem s hs]; ring
        exact hd.congr_of_eventuallyEq hev.symm
      · rw [Ioo_eq_empty (by linarith)]; simp
    filter_upwards [ae_restrict_mem (isOpen_timeInterval T).measurableSet, hcov_ae] with τ hτ hd
    exact ⟨hτ, hd⟩
  have hprod_ae := (measurePreserving_swap (μ := volume.restrict (timeInterval T))
    (ν := volume)).quasiMeasurePreserving.ae hswap
  have hmeas_eq : ((volume : Measure ℝ).restrict (timeInterval T)).prod (volume : Measure ℝ) =
      (volume : Measure (ℝ × ℝ)).restrict (timeInterval T ×ˢ univ) := by
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  rw [← hmeas_eq]
  filter_upwards [hprod_ae] with ⟨t, x⟩ hp
  have hd : HasDerivAt (fun s => Ψ s x) (waveDensityT hG F t x) t := hp.2
  exact hd.deriv

private lemma waveFunction_ae_deriv_xx {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F hG.Ω)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ hG.Ω, ‖F z‖ ≤ A * Real.exp (B * ‖z‖)) :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict (timeInterval T ×ˢ univ),
      deriv (deriv (fun w => waveFunction G (fun y : ℝ => F y) p.1 w)) p.2 =
        waveDensityXX hG F p.1 p.2 := by
  classical
  let Ψ : ℝ → ℝ → ℂ := waveFunction G (fun y : ℝ => F y)
  have hF_cont := continuous_on_rotatedRay hG hf
  have hgX_meas : Measurable (fun p : ℝ × ℝ => waveDensityX hG F p.1 p.2) := by
    have hint_sm : StronglyMeasurable (fun p : ℝ × ℝ =>
        ∫ y : ℝ, greenDx T G hG.α (p.1, (p.2, y)) *
          F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) := by
      have hm : Measurable (fun q : (ℝ × ℝ) × ℝ =>
          greenDx T G hG.α (q.1.1, (q.1.2, q.2)) *
            F ((q.2 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) :=
        (((stronglyMeasurable_greenDx hG).measurable).comp
          ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
          (hF_cont.measurable.comp measurable_snd)
      exact hm.stronglyMeasurable.integral_prod_right'
    have heq : (fun p : ℝ × ℝ => waveDensityX hG F p.1 p.2) =
        (timeInterval T ×ˢ (univ : Set ℝ)).indicator fun p : ℝ × ℝ =>
          Complex.exp (Complex.I * (hG.α : ℂ)) *
            ∫ y : ℝ, greenDx T G hG.α (p.1, (p.2, y)) *
              F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) := by
      ext ⟨t, x⟩; rw [waveDensityX_def]; by_cases ht : t ∈ timeInterval T <;> simp [ht]
    rw [heq]
    exact (measurable_const.mul hint_sm.measurable).indicator
      ((isOpen_timeInterval T).measurableSet.prod MeasurableSet.univ)
  have hgXX_meas : Measurable (fun p : ℝ × ℝ => waveDensityXX hG F p.1 p.2) := by
    have hint_sm : StronglyMeasurable (fun p : ℝ × ℝ =>
        ∫ y : ℝ, greenDxx T G hG.α (p.1, (p.2, y)) *
          F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) := by
      have hm : Measurable (fun q : (ℝ × ℝ) × ℝ =>
          greenDxx T G hG.α (q.1.1, (q.1.2, q.2)) *
            F ((q.2 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) :=
        (((stronglyMeasurable_greenDxx hG).measurable).comp
          ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
          (hF_cont.measurable.comp measurable_snd)
      exact hm.stronglyMeasurable.integral_prod_right'
    have heq : (fun p : ℝ × ℝ => waveDensityXX hG F p.1 p.2) =
        (timeInterval T ×ˢ (univ : Set ℝ)).indicator fun p : ℝ × ℝ =>
          Complex.exp (Complex.I * (hG.α : ℂ)) *
            ∫ y : ℝ, greenDxx T G hG.α (p.1, (p.2, y)) *
              F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) := by
      ext ⟨t, x⟩; rw [waveDensityXX_def]; by_cases ht : t ∈ timeInterval T <;> simp [ht]
    rw [heq]
    exact (measurable_const.mul hint_sm.measurable).indicator
      ((isOpen_timeInterval T).measurableSet.prod MeasurableSet.univ)
  have hS_x := measurableSet_hasDerivAt_fst (I := univ) isOpen_univ
    (φ := fun w t => waveDensityX hG F t w) (g := fun w t => waveDensityXX hG F t w)
    (fun t => by
      by_cases ht : t ∈ timeInterval T
      · obtain ⟨_, hloc_xx, _, hftc_xx, _⟩ :=
          waveFunction_space_ac_and_densities hG hf hA hB hbound ht
        exact IsAbsContOn.continuousOn convex_univ
          ⟨fun w => waveDensityXX hG F t w, hloc_xx, fun x₁ _ x₂ _ => hftc_xx x₁ x₂⟩
      · have heq : (fun w => waveDensityX hG F t w) = fun _ => 0 := by
          ext w; rw [waveDensityX_def]; simp [ht]
        rw [heq]; exact continuousOn_const)
    (by
      have heq : (((univ : Set ℝ) ×ˢ (univ : Set ℝ)).indicator
          fun p : ℝ × ℝ => waveDensityX hG F p.2 p.1) =
          (fun p : ℝ × ℝ => waveDensityX hG F p.1 p.2) ∘ Prod.swap := by
        ext ⟨w, t⟩; simp
      rw [heq]
      exact hgX_meas.comp measurable_swap)
    (measurable_uncurry_swap (waveDensityXX hG F) hgXX_meas)
  let E_x : Set (ℝ × ℝ) :=
    (Prod.fst ⁻¹' timeInterval T) ∩
      (Prod.swap ⁻¹' {p : ℝ × ℝ | p.1 ∈ (univ : Set ℝ) ∧
        HasDerivAt (fun s => waveDensityX hG F p.2 s) (waveDensityXX hG F p.2 p.1) p.1})
  have hE_x : MeasurableSet E_x :=
    ((isOpen_timeInterval T).measurableSet.preimage measurable_fst).inter
      (hS_x.preimage measurable_swap)
  have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (timeInterval T)).prod volume, p ∈ E_x := by
    refine (ae_prod_iff_ae_ae hE_x).mpr ?_
    filter_upwards [ae_restrict_mem (isOpen_timeInterval T).measurableSet] with t ht
    obtain ⟨_, hloc_xx, _, hftc_xx, _⟩ :=
      waveFunction_space_ac_and_densities hG hf hA hB hbound ht
    have hcov_ae : ∀ᵐ x : ℝ ∂volume,
        HasDerivAt (fun w => waveDensityX hG F t w) (waveDensityXX hG F t x) x := by
      let Q : Type := ℚ × ℚ
      have hcov : (univ : Set ℝ) = ⋃ q : Q, Ioo (q.1 : ℝ) (q.2 : ℝ) := by
        ext x
        simp only [mem_univ, mem_iUnion, mem_Ioo, true_iff]
        obtain ⟨q₁, hq₁⟩ := exists_rat_lt x
        obtain ⟨q₂, hq₂⟩ := exists_rat_gt x
        exact ⟨(q₁, q₂), hq₁, hq₂⟩
      rw [← Measure.restrict_univ (μ := volume), hcov, ae_restrict_iUnion_iff]
      intro q
      by_cases hle : (q.1 : ℝ) ≤ (q.2 : ℝ)
      · have hint : IntervalIntegrable (fun w => waveDensityXX hG F t w) volume
            (q.1 : ℝ) (q.2 : ℝ) := by
          have hi := (hloc_xx.mono_set
            (subset_univ (Icc (q.1 : ℝ) (q.2 : ℝ)))).integrableOn_isCompact isCompact_Icc
          rw [← uIcc_of_le hle] at hi
          exact hi.intervalIntegrable
        have hae_i := hint.ae_hasDerivAt_integral
        rw [uIcc_of_le hle] at hae_i
        rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [hae_i] with x hx hx_mem
        have hd := (hx ⟨hx_mem.1.le, hx_mem.2.le⟩ (q.1 : ℝ) ⟨le_rfl, hle⟩).const_add
          (waveDensityX hG F t (q.1 : ℝ))
        have hev : (fun w => waveDensityX hG F t (q.1 : ℝ) +
            ∫ u in (q.1 : ℝ)..w, waveDensityXX hG F t u) =ᶠ[𝓝 x]
            fun w => waveDensityX hG F t w :=
          Filter.Eventually.of_forall fun w => by dsimp only; rw [← hftc_xx (q.1 : ℝ) w]; ring
        exact hd.congr_of_eventuallyEq hev.symm
      · rw [Ioo_eq_empty (by linarith)]; simp
    filter_upwards [hcov_ae] with x hd using ⟨ht, mem_univ x, hd⟩
  have hmeas_eq : ((volume : Measure ℝ).restrict (timeInterval T)).prod (volume : Measure ℝ) =
      (volume : Measure (ℝ × ℝ)).restrict (timeInterval T ×ˢ univ) := by
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  rw [← hmeas_eq]
  filter_upwards [hprod_ae] with ⟨t, x⟩ ⟨ht, _, hd⟩
  dsimp only at ht hd ⊢
  obtain ⟨_, _, _, _, hdx⟩ := waveFunction_space_ac_and_densities hG hf hA hB hbound ht
  have heq : deriv (fun w => Ψ t w) = fun w => waveDensityX hG F t w :=
    funext fun w => (hdx w).2
  rw [heq]
  exact hd.deriv

private lemma exists_measurable_surrogate_potential {T : EReal} {V : ℝ → ℝ → ℂ}
    {G : ℝ → ℝ → ℂ → ℂ} (hG : GreensFunctionAssumptions T V G) :
    ∃ V_meas : ℝ × ℝ → ℂ, Measurable V_meas ∧
      (∀ᵐ p : ℝ × ℝ ∂volume.restrict (timeInterval T ×ˢ univ),
        ∀ y : ℝ, V_meas p * G p.1 p.2 ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) =
          V p.1 p.2 * G p.1 p.2 ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) ∧
      (∀ᵐ p : ℝ × ℝ ∂volume.restrict (timeInterval T ×ˢ univ),
        ∀ᵐ y : ℝ ∂volume,
          Complex.I * greenDt T G hG.α (p.1, (p.2, y)) =
            -greenDxx T G hG.α (p.1, (p.2, y)) +
              V_meas p * G p.1 p.2 ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) := by
  classical
  obtain ⟨enc, henc⟩ := exists_surjective_nat ℚ
  let v_cand : ℕ → ℝ × ℝ → ℂ := fun k p =>
    (Complex.I * greenDt T G hG.α (p.1, (p.2, (enc k : ℝ))) +
      greenDxx T G hG.α (p.1, (p.2, (enc k : ℝ)))) /
      greenExt T G hG.α (p.1, (p.2, (enc k : ℝ)))
  let pick : ℕ → ℝ × ℝ → ℂ := fun N =>
    Nat.recOn N
      (fun p => if greenExt T G hG.α (p.1, (p.2, (enc 0 : ℝ))) ≠ 0 then v_cand 0 p else 0)
      (fun n prev p =>
        if ∃ j ≤ n, greenExt T G hG.α (p.1, (p.2, (enc j : ℝ))) ≠ 0 then prev p
        else if greenExt T G hG.α (p.1, (p.2, (enc (n + 1) : ℝ))) ≠ 0 then v_cand (n + 1) p
        else 0)
  have hpick_sm : ∀ N : ℕ, StronglyMeasurable (pick N) := by
    have hv_m : ∀ k : ℕ, Measurable (v_cand k) := by
      intro k
      have hm_dt := (stronglyMeasurable_greenDt hG).measurable.comp
        (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := (enc k : ℝ)))))
      have hm_dxx := (stronglyMeasurable_greenDxx hG).measurable.comp
        (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := (enc k : ℝ)))))
      have hm_g := (measurable_greenExt hG).comp
        (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := (enc k : ℝ)))))
      exact ((measurable_const.mul hm_dt).add hm_dxx).div hm_g
    have hnz_m : ∀ k : ℕ, MeasurableSet
        {p : ℝ × ℝ | greenExt T G hG.α (p.1, (p.2, (enc k : ℝ))) ≠ 0} := by
      intro k
      have hm_g := (measurable_greenExt hG).comp
        (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := (enc k : ℝ)))))
      exact (hm_g (measurableSet_singleton 0)).compl
    intro N
    induction N with
    | zero =>
      exact (Measurable.ite (hnz_m 0) (hv_m 0) measurable_const).stronglyMeasurable
    | succ n ih =>
      have hex_m : MeasurableSet
          {p : ℝ × ℝ | ∃ j ≤ n, greenExt T G hG.α (p.1, (p.2, (enc j : ℝ))) ≠ 0} := by
        have heq : {p : ℝ × ℝ | ∃ j ≤ n, greenExt T G hG.α (p.1, (p.2, (enc j : ℝ))) ≠ 0} =
            ⋃ j ∈ Finset.range (n + 1),
              {p : ℝ × ℝ | greenExt T G hG.α (p.1, (p.2, (enc j : ℝ))) ≠ 0} := by
          ext p
          simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, exists_prop]
        rw [heq]
        exact Finset.measurableSet_biUnion _ fun j _ => hnz_m j
      exact (Measurable.ite hex_m ih.measurable
        (Measurable.ite (hnz_m (n + 1)) (hv_m (n + 1)) measurable_const)).stronglyMeasurable
  let V_meas : ℝ × ℝ → ℂ := fun p => limUnder atTop (fun N : ℕ => pick N p)
  have hV_meas : Measurable V_meas := (StronglyMeasurable.limUnder (l := atTop) hpick_sm).measurable
  have hae_G_for_y : ∀ y : ℝ, ∀ᵐ p : ℝ × ℝ ∂volume.restrict (timeInterval T ×ˢ univ),
      deriv (fun s => G s p.2 ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) p.1 =
        greenDt T G hG.α (p.1, (p.2, y)) ∧
      deriv (deriv (fun w => G p.1 w ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))) p.2 =
        greenDxx T G hG.α (p.1, (p.2, y)) ∧
      Complex.I * greenDt T G hG.α (p.1, (p.2, y)) =
        -greenDxx T G hG.α (p.1, (p.2, y)) +
          V p.1 p.2 * G p.1 p.2 ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) := by
    intro y
    have hzS := ray_mem_doubleSector hG.hα₀ hG.hαπ y
    have hpde_y := hG.hpde _ hzS
    have hS_t := measurableSet_hasDerivAt_fst (isOpen_timeInterval T)
      (φ := fun s x => G s x ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))
      (g := fun s x => greenDt T G hG.α (s, (x, y)))
      (fun x => (hpde_y.1.1 x).continuousOn (convex_timeInterval T))
      (by
        have hm := (measurable_greenExt hG).comp
          (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := y))))
        have heq : ((timeInterval T ×ˢ (univ : Set ℝ)).indicator fun p : ℝ × ℝ =>
            G p.1 p.2 ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) =
            fun p : ℝ × ℝ => greenExt T G hG.α (p.1, (p.2, y)) := by
          ext ⟨t, x⟩; rw [greenExt_def]; by_cases ht : t ∈ timeInterval T <;> simp [ht]
        rwa [heq])
      (measurable_uncurry_iff.mpr ((stronglyMeasurable_greenDt hG).measurable.comp
        (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := y))))))
    let E_Gt : Set (ℝ × ℝ) :=
      Prod.swap ⁻¹' {p : ℝ × ℝ | p.1 ∈ timeInterval T ∧
        HasDerivAt (fun s => G s p.2 ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))
          (greenDt T G hG.α (p.1, (p.2, y))) p.1}
    have hE_Gt : MeasurableSet E_Gt := hS_t.preimage measurable_swap
    have hswap_t : ∀ᵐ q : ℝ × ℝ ∂volume.prod (volume.restrict (timeInterval T)), q ∈ E_Gt := by
      refine (ae_prod_iff_ae_ae hE_Gt).mpr ?_
      refine Filter.Eventually.of_forall fun x => ?_
      obtain ⟨g_G, _, _, hg_G_ae⟩ :=
        (hpde_y.1.1 x).exists_density_ae_hasDerivAt (isOpen_timeInterval T) (convex_timeInterval T)
      filter_upwards [ae_restrict_mem (isOpen_timeInterval T).measurableSet, hg_G_ae]
        with t ht hd
      change t ∈ timeInterval T ∧
        HasDerivAt (fun s => G s x ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))
          (greenDt T G hG.α (t, (x, y))) t
      rw [greenDt_eq_of_hasDerivAt ht hd]
      exact ⟨ht, hd⟩
    have hmeas_eq : ((volume : Measure ℝ).restrict (timeInterval T)).prod (volume : Measure ℝ) =
        (volume : Measure (ℝ × ℝ)).restrict (timeInterval T ×ˢ univ) := by
      rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
    have hae_t : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (timeInterval T ×ˢ univ),
        deriv (fun s => G s p.2 ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) p.1 =
          greenDt T G hG.α (p.1, (p.2, y)) := by
      rw [← hmeas_eq]
      filter_upwards [(measurePreserving_swap (μ := volume.restrict (timeInterval T))
        (ν := volume)).quasiMeasurePreserving.ae hswap_t] with ⟨t, x⟩ hp
      have hd : HasDerivAt (fun s => G s x ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))
          (greenDt T G hG.α (t, (x, y))) t := hp.2
      exact hd.deriv
    have hS_x := measurableSet_hasDerivAt_fst (I := univ) isOpen_univ
      (φ := fun w t => greenDx T G hG.α (t, (w, y)))
      (g := fun w t => greenDxx T G hG.α (t, (w, y)))
      (fun t => by
        by_cases ht : t ∈ timeInterval T
        · have heq : (fun w => greenDx T G hG.α (t, (w, y))) =
              deriv (fun u => G t u ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) :=
            funext fun w => (greenDx_eq_deriv hG ht w y).2
          rw [heq]
          exact (hpde_y.1.2.2 t ht).continuousOn convex_univ
        · have heq : (fun w => greenDx T G hG.α (t, (w, y))) = fun _ => 0 := by
            ext w
            exact greenDx_of_notMem G hG.α ht w y
          rw [heq]; exact continuousOn_const)
      (by
        simp only [univ_prod_univ, indicator_univ]
        exact (stronglyMeasurable_greenDx hG).measurable.comp
          (measurable_snd.prodMk (measurable_fst.prodMk (measurable_const (a := y)))))
      (measurable_uncurry_iff.mpr ((stronglyMeasurable_greenDxx hG).measurable.comp
        (measurable_snd.prodMk (measurable_fst.prodMk (measurable_const (a := y))))))
    let E_Gx : Set (ℝ × ℝ) :=
      (Prod.fst ⁻¹' timeInterval T) ∩
        (Prod.swap ⁻¹' {p : ℝ × ℝ | p.1 ∈ (univ : Set ℝ) ∧
          HasDerivAt (fun s => greenDx T G hG.α (p.2, (s, y)))
            (greenDxx T G hG.α (p.2, (p.1, y))) p.1})
    have hE_Gx : MeasurableSet E_Gx :=
      ((isOpen_timeInterval T).measurableSet.preimage measurable_fst).inter
        (hS_x.preimage measurable_swap)
    have hprod_x : ∀ᵐ p : ℝ × ℝ ∂(volume.restrict (timeInterval T)).prod volume, p ∈ E_Gx := by
      refine (ae_prod_iff_ae_ae hE_Gx).mpr ?_
      filter_upwards [ae_restrict_mem (isOpen_timeInterval T).measurableSet] with t ht
      obtain ⟨g_Gxx, _, _, hg_Gxx_ae⟩ :=
        (hpde_y.1.2.2 t ht).exists_density_ae_hasDerivAt isOpen_univ convex_univ
      rw [Measure.restrict_univ] at hg_Gxx_ae
      filter_upwards [hg_Gxx_ae] with x hd
      refine ⟨ht, mem_univ x, ?_⟩
      change HasDerivAt (fun w => greenDx T G hG.α (t, (w, y)))
        (greenDxx T G hG.α (t, (x, y))) x
      rw [greenDxx_eq_of_hasDerivAt hG ht hd]
      have heq : (fun w => greenDx T G hG.α (t, (w, y))) =
          deriv (fun u => G t u ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) :=
        funext fun w => (greenDx_eq_deriv hG ht w y).2
      rwa [heq]
    have hae_xx : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (timeInterval T ×ˢ univ),
        deriv (deriv (fun w => G p.1 w ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))) p.2 =
          greenDxx T G hG.α (p.1, (p.2, y)) := by
      rw [← hmeas_eq]
      filter_upwards [hprod_x] with ⟨t, x⟩ ⟨ht, _, hd⟩
      dsimp only at ht hd ⊢
      have heq : deriv (fun u => G t u ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) =
          fun w => greenDx T G hG.α (t, (w, y)) :=
        funext fun w => ((greenDx_eq_deriv hG ht w y).2).symm
      rw [heq]
      exact hd.deriv
    filter_upwards [hae_t, hae_xx, hpde_y.2] with p hdt hdxx hpde_p
    refine ⟨hdt, hdxx, ?_⟩
    rw [← hdt, ← hdxx]
    exact hpde_p
  have hae_V_eq : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (timeInterval T ×ˢ univ),
      ∀ y : ℝ, V_meas p * G p.1 p.2 ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) =
        V p.1 p.2 * G p.1 p.2 ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) := by
    have hae_rat := ae_all_iff.mpr fun k : ℕ => hae_G_for_y (enc k : ℝ)
    filter_upwards [ae_restrict_mem ((isOpen_timeInterval T).prod isOpen_univ).measurableSet,
      hae_rat] with ⟨t, x⟩ ⟨ht, _⟩ hrat
    by_cases hex : ∃ k : ℕ, greenExt T G hG.α (t, (x, (enc k : ℝ))) ≠ 0
    · let k₀ : ℕ := Nat.find hex
      have hk₀_nz : greenExt T G hG.α (t, (x, (enc k₀ : ℝ))) ≠ 0 := Nat.find_spec hex
      have hpick_const : ∀ N ≥ k₀, pick N (t, x) = v_cand k₀ (t, x) := by
        intro N hN
        induction N, hN using Nat.le_induction with
        | base =>
          cases hk₀ : k₀ with
          | zero =>
            have h0_nz : greenExt T G hG.α (t, (x, (enc 0 : ℝ))) ≠ 0 := hk₀ ▸ hk₀_nz
            change (if greenExt T G hG.α (t, (x, (enc 0 : ℝ))) ≠ 0 then v_cand 0 (t, x)
              else 0) = v_cand 0 (t, x)
            simp only [h0_nz, ne_eq, not_false_eq_true, ↓reduceIte]
          | succ m =>
            have hno : ¬ ∃ j ≤ m, greenExt T G hG.α (t, (x, (enc j : ℝ))) ≠ 0 := by
              rintro ⟨j, hj, hnz⟩
              have hlt : j < Nat.find hex := by
                change j < k₀
                rw [hk₀]
                exact Nat.lt_succ_of_le hj
              exact Nat.find_min hex hlt hnz
            have hm_nz : greenExt T G hG.α (t, (x, (enc (m + 1) : ℝ))) ≠ 0 := hk₀ ▸ hk₀_nz
            change (if ∃ j ≤ m, greenExt T G hG.α (t, (x, (enc j : ℝ))) ≠ 0 then pick m (t, x)
              else if greenExt T G hG.α (t, (x, (enc (m + 1) : ℝ))) ≠ 0 then v_cand (m + 1) (t, x)
              else 0) = v_cand (m + 1) (t, x)
            simp only [hno, hm_nz, ne_eq, not_false_eq_true, ↓reduceIte]
        | succ n hn ih =>
          have hex_n : ∃ j ≤ n, greenExt T G hG.α (t, (x, (enc j : ℝ))) ≠ 0 :=
            ⟨k₀, hn, hk₀_nz⟩
          change (if ∃ j ≤ n, greenExt T G hG.α (t, (x, (enc j : ℝ))) ≠ 0 then pick n (t, x)
            else if greenExt T G hG.α (t, (x, (enc (n + 1) : ℝ))) ≠ 0 then v_cand (n + 1) (t, x)
            else 0) = v_cand k₀ (t, x)
          simp only [hex_n, ↓reduceIte, ih]
      have hV_eq : V_meas (t, x) = V t x := by
        have hlim : Tendsto (fun N : ℕ => pick N (t, x)) atTop (𝓝 (v_cand k₀ (t, x))) :=
          tendsto_const_nhds.congr' (by
            filter_upwards [Filter.eventually_ge_atTop k₀] with N hN using (hpick_const N hN).symm)
        rw [show V_meas (t, x) = v_cand k₀ (t, x) from hlim.limUnder_eq]
        dsimp only [v_cand]
        have hg_eq : greenExt T G hG.α (t, (x, (enc k₀ : ℝ))) =
            G t x (((enc k₀ : ℚ) : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) := by
          rw [greenExt_def]
          simp [ht]
        have hG_nz : G t x (((enc k₀ : ℚ) : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) ≠ 0 := by
          rwa [← hg_eq]
        have hpde_k0 := (hrat k₀).2.2
        have hsum : Complex.I * greenDt T G hG.α (t, (x, (enc k₀ : ℝ))) +
            greenDxx T G hG.α (t, (x, (enc k₀ : ℝ))) =
            V t x * G t x (((enc k₀ : ℚ) : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) := by
          dsimp only at hpde_k0
          push_cast at hpde_k0 ⊢
          linear_combination hpde_k0
        rw [hg_eq, hsum, mul_div_cancel_right₀ _ hG_nz]
      intro y
      rw [hV_eq]
    · push Not at hex
      intro y
      have hG_zero : G t x ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) = 0 := by
        have hcont_G : Continuous (fun w : ℝ =>
            G t x ((w : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) :=
          (hG.hholo t ht x).continuousOn.comp_continuous
            (by fun_prop : Continuous fun w : ℝ =>
              (w : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) fun w =>
            hG.hS (ray_mem_doubleSector hG.hα₀ hG.hαπ w)
        by_contra hne
        have hpos : 0 < ‖G t x ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖ :=
          norm_pos_iff.mpr hne
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
          (hcont_G.norm.continuousAt.tendsto (Ioi_mem_nhds hpos))
        obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show y - δ < y + δ by linarith)
        obtain ⟨k, hk⟩ := henc q
        have hdist : dist (q : ℝ) y < δ := by
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith, by linarith⟩
        have hpos_q : 0 < ‖G t x (((q : ℝ) : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖ :=
          hδ hdist
        have hz_k := hex k
        rw [hk, greenExt_def] at hz_k
        simp only [mem_prod, mem_univ, and_true, ht, indicator_of_mem] at hz_k
        rw [hz_k, norm_zero] at hpos_q
        exact lt_irrefl 0 hpos_q
      simp [hG_zero]
  have hae_pde_y : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (timeInterval T ×ˢ univ),
      ∀ᵐ y : ℝ ∂volume,
        Complex.I * greenDt T G hG.α (p.1, (p.2, y)) =
          -greenDxx T G hG.α (p.1, (p.2, y)) +
            V_meas p * G p.1 p.2 ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) := by
    let S_pde : Set (ℝ × (ℝ × ℝ)) := {q |
      Complex.I * greenDt T G hG.α (q.2.1, (q.2.2, q.1)) =
        -greenDxx T G hG.α (q.2.1, (q.2.2, q.1)) +
          V_meas q.2 * greenExt T G hG.α (q.2.1, (q.2.2, q.1))}
    have hS_meas : MeasurableSet S_pde := by
      have hm1 : Measurable (fun q : ℝ × (ℝ × ℝ) =>
          Complex.I * greenDt T G hG.α (q.2.1, (q.2.2, q.1))) :=
        measurable_const.mul ((stronglyMeasurable_greenDt hG).measurable.comp
          ((measurable_fst.comp measurable_snd).prodMk
            ((measurable_snd.comp measurable_snd).prodMk measurable_fst)))
      have hm2 : Measurable (fun q : ℝ × (ℝ × ℝ) =>
          -greenDxx T G hG.α (q.2.1, (q.2.2, q.1)) +
            V_meas q.2 * greenExt T G hG.α (q.2.1, (q.2.2, q.1))) :=
        (((stronglyMeasurable_greenDxx hG).measurable.comp
          ((measurable_fst.comp measurable_snd).prodMk
            ((measurable_snd.comp measurable_snd).prodMk measurable_fst))).neg).add
          ((hV_meas.comp measurable_snd).mul ((measurable_greenExt hG).comp
            ((measurable_fst.comp measurable_snd).prodMk
              ((measurable_snd.comp measurable_snd).prodMk measurable_fst))))
      exact measurableSet_eq_fun hm1 hm2
    have hswap : ∀ᵐ q : ℝ × (ℝ × ℝ) ∂volume.prod (volume.restrict (timeInterval T ×ˢ univ)),
        q ∈ S_pde := by
      refine (ae_prod_iff_ae_ae hS_meas).mpr ?_
      refine Filter.Eventually.of_forall fun y => ?_
      filter_upwards [ae_restrict_mem ((isOpen_timeInterval T).prod isOpen_univ).measurableSet,
        hae_G_for_y y, hae_V_eq] with p hp hpde_p hV_p
      rw [greenExt_def]
      simp only [mem_prod, mem_univ, and_true, hp.1, indicator_of_mem]
      rw [hV_p y]
      exact hpde_p.2.2
    have hprod_ae := (measurePreserving_swap
      (μ := volume.restrict (timeInterval T ×ˢ univ))
      (ν := volume)).quasiMeasurePreserving.ae hswap
    filter_upwards [ae_restrict_mem ((isOpen_timeInterval T).prod isOpen_univ).measurableSet,
      ae_ae_of_ae_prod hprod_ae] with p hp hy
    filter_upwards [hy] with y hy_eq
    have hy_eq' : Complex.I * greenDt T G hG.α (p.1, (p.2, y)) =
        -greenDxx T G hG.α (p.1, (p.2, y)) +
          V_meas p * greenExt T G hG.α (p.1, (p.2, y)) := hy_eq
    rw [greenExt_def] at hy_eq'
    simpa only [mem_prod, mem_univ, and_true, hp.1, indicator_of_mem] using hy_eq'
  exact ⟨V_meas, hV_meas, hae_V_eq, hae_pde_y⟩

private lemma waveFunction_ae_kernel_integrable {T : EReal} {V : ℝ → ℝ → ℂ}
    {G : ℝ → ℝ → ℂ → ℂ} (hG : GreensFunctionAssumptions T V G) {F : ℂ → ℂ}
    (hf : DifferentiableOn ℂ F hG.Ω) {A B : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ z ∈ hG.Ω, ‖F z‖ ≤ A * Real.exp (B * ‖z‖)) :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict (timeInterval T ×ˢ univ),
      Integrable (fun y : ℝ =>
        greenDt T G hG.α (p.1, (p.2, y)) *
          F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) volume ∧
      Integrable (fun y : ℝ =>
        greenDxx T G hG.α (p.1, (p.2, y)) *
          F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) volume := by
  classical
  have hF_cont := continuous_on_rotatedRay hG hf
  let Box : Type := {b : (ℚ × ℚ) × (ℚ × ℚ) //
    (b.1.1 : ℝ) ≤ (b.1.2 : ℝ) ∧ (b.2.1 : ℝ) ≤ (b.2.2 : ℝ) ∧
      Icc (b.1.1 : ℝ) (b.1.2 : ℝ) ⊆ timeInterval T}
  have hcov : timeInterval T ×ˢ (univ : Set ℝ) =
      ⋃ b : Box, Ioo (b.1.1.1 : ℝ) (b.1.1.2 : ℝ) ×ˢ Ioo (b.1.2.1 : ℝ) (b.1.2.2 : ℝ) := by
    ext ⟨t, x⟩
    simp only [mem_prod, mem_univ, and_true, mem_iUnion, mem_Ioo]
    constructor
    · intro ht
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_timeInterval T) t ht
      obtain ⟨qt₁, hqt₁_lo, hqt₁_hi⟩ := exists_rat_btwn (show t - r < t by linarith)
      obtain ⟨qt₂, hqt₂_lo, hqt₂_hi⟩ := exists_rat_btwn (show t < t + r by linarith)
      obtain ⟨qx₁, hqx₁⟩ := exists_rat_lt x
      obtain ⟨qx₂, hqx₂⟩ := exists_rat_gt x
      have hsub : Icc (qt₁ : ℝ) (qt₂ : ℝ) ⊆ timeInterval T := by
        intro s hs; apply hr_sub
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact ⟨⟨((qt₁, qt₂), (qx₁, qx₂)), (hqt₁_hi.trans hqt₂_lo).le,
        (hqx₁.trans hqx₂).le, hsub⟩, ⟨hqt₁_hi, hqt₂_lo⟩, ⟨hqx₁, hqx₂⟩⟩
    · rintro ⟨b, ⟨ht1, ht2⟩, _⟩
      exact b.2.2.2 ⟨ht1.le, ht2.le⟩
  rw [hcov, ae_restrict_iUnion_iff]
  intro b
  let K : Set (ℝ × ℝ) := Icc (b.1.1.1 : ℝ) (b.1.1.2 : ℝ) ×ˢ Icc (b.1.2.1 : ℝ) (b.1.2.2 : ℝ)
  obtain ⟨a_min, a_max, M_A₀, M_B₀, M_B₁, ha_min_pos, _, hM_A₀, _, _, hbox⟩ :=
    compact_box_bounds hG b.2.1 b.2.2.1 b.2.2.2
  let X_max : ℝ := max |(b.1.2.1 : ℝ)| |(b.1.2.2 : ℝ)|
  have hX_le : ∀ w ∈ Icc (b.1.2.1 : ℝ) (b.1.2.2 : ℝ), |w| ≤ X_max := by
    intro w hw
    rw [abs_le]
    exact ⟨by linarith [le_abs_self (-(b.1.2.1 : ℝ)), abs_neg (b.1.2.1 : ℝ),
      le_max_left |(b.1.2.1 : ℝ)| |(b.1.2.2 : ℝ)|, hw.1],
      by linarith [le_abs_self (b.1.2.2 : ℝ),
        le_max_right |(b.1.2.1 : ℝ)| |(b.1.2.2 : ℝ)|, hw.2]⟩
  obtain ⟨g_a, hg_a_loc, _, hg_a_ae⟩ :=
    hG.ha_ac.exists_density_ae_hasDerivAt (isOpen_timeInterval T) (convex_timeInterval T)
  have hg_a_int : IntegrableOn g_a (Icc (b.1.1.1 : ℝ) (b.1.1.2 : ℝ)) volume :=
    (hg_a_loc.mono_set b.2.2.2).integrableOn_isCompact isCompact_Icc
  have hA₁_box_int : IntegrableOn (fun p : ℝ × ℝ => hG.A₁ p.1 p.2) K volume :=
    (hG.hA₁_loc.mono_set (fun (p : ℝ × ℝ) (hp : p ∈ K) =>
      ⟨b.2.2.2 hp.1, mem_univ _⟩)).integrableOn_isCompact (isCompact_Icc.prod isCompact_Icc)
  let g_a_mk : ℝ → ℂ := hg_a_int.aestronglyMeasurable.mk g_a
  let A₁_mk : ℝ × ℝ → ℝ := hA₁_box_int.aestronglyMeasurable.mk (fun p : ℝ × ℝ => hG.A₁ p.1 p.2)
  have hg_a_eq : g_a =ᵐ[volume.restrict (Icc (b.1.1.1 : ℝ) (b.1.1.2 : ℝ))] g_a_mk :=
    hg_a_int.aestronglyMeasurable.ae_eq_mk
  have hA₁_eq : (fun p : ℝ × ℝ => hG.A₁ p.1 p.2) =ᵐ[volume.restrict K] A₁_mk :=
    hA₁_box_int.aestronglyMeasurable.ae_eq_mk
  have hsin2α_pos : 0 < Real.sin (2 * hG.α) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hG.hα₀]) (by linarith [hG.hαπ])
  have hsinα_nn : 0 ≤ Real.sin hG.α :=
    (Real.sin_pos_of_pos_of_lt_pi hG.hα₀ (by linarith [hG.hαπ, Real.pi_pos])).le
  let p_exp : ℝ := a_min * Real.sin (2 * hG.α)
  let q_exp : ℝ := 2 * a_max * X_max * Real.sin hG.α + M_B₀ + M_B₁ + B + 1
  let H_box : ℝ × ℝ → ℝ := fun p =>
    A * ((2 * a_max + 8 * a_max ^ 2 * (X_max + 1) ^ 2) * M_A₀ +
      2 * (X_max + 1) ^ 2 * M_A₀ * ‖g_a_mk p.1‖ +
      (8 * a_max * (X_max + 1) + 1) * |A₁_mk p|)
  let w_y : ℝ → ℝ := fun y => Real.exp (-p_exp * y ^ 2 + q_exp * |y|)
  have hH_int : Integrable H_box (volume.restrict K) := by
    have hmeas_K : volume.restrict K =
        (volume.restrict (Icc (b.1.1.1 : ℝ) (b.1.1.2 : ℝ))).prod
          (volume.restrict (Icc (b.1.2.1 : ℝ) (b.1.2.2 : ℝ))) := by
      rw [Measure.prod_restrict, Measure.volume_eq_prod]
    have hc_int : Integrable (fun _ : ℝ × ℝ =>
        (2 * a_max + 8 * a_max ^ 2 * (X_max + 1) ^ 2) * M_A₀) (volume.restrict K) := by
      rw [hmeas_K]; exact integrable_const _
    have hga_int_K : Integrable (fun p : ℝ × ℝ => ‖g_a_mk p.1‖) (volume.restrict K) := by
      rw [hmeas_K]
      exact ((hg_a_int.congr_fun_ae hg_a_eq).norm).comp_fst _
    have hA1_int_K : Integrable (fun p : ℝ × ℝ => |A₁_mk p|) (volume.restrict K) := by
      simpa [Real.norm_eq_abs] using (hA₁_box_int.congr_fun_ae hA₁_eq).norm
    exact ((hc_int.add (hga_int_K.const_mul _)).add (hA1_int_K.const_mul _)).const_mul A
  have hdom_K : Integrable (fun q : (ℝ × ℝ) × ℝ => H_box q.1 * w_y q.2)
      ((volume.restrict K).prod volume) :=
    hH_int.mul_prod (integrable_exp_quad_lin_abs (mul_pos ha_min_pos hsin2α_pos) q_exp)
  have hm_dt : Measurable (fun q : (ℝ × ℝ) × ℝ =>
      greenDt T G hG.α (q.1.1, (q.1.2, q.2)) *
        F ((q.2 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) :=
    (((stronglyMeasurable_greenDt hG).measurable).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
      (hF_cont.measurable.comp measurable_snd)
  have hm_dxx : Measurable (fun q : (ℝ × ℝ) × ℝ =>
      greenDxx T G hG.α (q.1.1, (q.1.2, q.2)) *
        F ((q.2 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) :=
    (((stronglyMeasurable_greenDxx hG).measurable).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
      (hF_cont.measurable.comp measurable_snd)
  have hHm : Measurable H_box := by
    have hg_m := hg_a_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hA_m := hA₁_box_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    exact measurable_const.mul
      ((measurable_const.add (measurable_const.mul ((hg_m.comp measurable_fst).norm))).add
        (measurable_const.mul (continuous_abs.measurable.comp hA_m)))
  have hwm : Measurable w_y := by dsimp only [w_y]; fun_prop
  have hint_dt_K : Integrable (fun q : (ℝ × ℝ) × ℝ =>
      greenDt T G hG.α (q.1.1, (q.1.2, q.2)) *
        F ((q.2 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))
      ((volume.restrict K).prod volume) := by
    refine hdom_K.mono' hm_dt.aestronglyMeasurable ?_
    have hS_m : MeasurableSet {q : ℝ × (ℝ × ℝ) |
        ‖greenDt T G hG.α (q.2.1, (q.2.2, q.1)) *
          F ((q.1 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖ ≤ H_box q.2 * w_y q.1} :=
      measurableSet_le (hm_dt.comp measurable_swap).norm
        ((hHm.comp measurable_snd).mul (hwm.comp measurable_fst))
    have hswap : ∀ᵐ q : ℝ × (ℝ × ℝ) ∂volume.prod (volume.restrict K),
        ‖greenDt T G hG.α (q.2.1, (q.2.2, q.1)) *
          F ((q.1 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖ ≤ H_box q.2 * w_y q.1 := by
      rw [ae_prod_iff_ae_ae hS_m]
      refine Filter.Eventually.of_forall fun y => ?_
      have hmeas_K : volume.restrict K =
          (volume.restrict (Icc (b.1.1.1 : ℝ) (b.1.1.2 : ℝ))).prod
            (volume.restrict (Icc (b.1.2.1 : ℝ) (b.1.2.2 : ℝ))) := by
        rw [Measure.prod_restrict, Measure.volume_eq_prod]
      have ha_K : ∀ᵐ p : ℝ × ℝ ∂volume.restrict K,
          HasDerivAt (fun s => (hG.a s : ℂ)) (g_a p.1) p.1 ∧ g_a p.1 = g_a_mk p.1 := by
        rw [hmeas_K]
        exact quasiMeasurePreserving_fst.ae
          ((ae_restrict_of_ae_restrict_of_subset b.2.2.2 hg_a_ae).and hg_a_eq)
      have hzS := ray_mem_doubleSector hG.hα₀ hG.hαπ y
      have hF_bd : ‖F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖ ≤
          A * Real.exp (B * |y|) := by
        simpa [norm_ray_eq_abs] using hbound _ (hG.hS hzS)
      have hG_K : ∀ᵐ p : ℝ × ℝ ∂volume.restrict K,
          deriv (fun s => G s p.2 ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) p.1 =
            greenDt T G hG.α (p.1, (p.2, y)) ∧
          HasDerivAt (fun s => G s p.2 ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))
            (greenDt T G hG.α (p.1, (p.2, y))) p.1 := by
        have hS_t := measurableSet_hasDerivAt_fst (isOpen_timeInterval T)
          (φ := fun s x => G s x ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))
          (g := fun s x => greenDt T G hG.α (s, (x, y)))
          (fun x => ((hG.hpde _ hzS).1.1 x).continuousOn (convex_timeInterval T))
          (by
            have hm := (measurable_greenExt hG).comp
              (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := y))))
            have heq : ((timeInterval T ×ˢ (univ : Set ℝ)).indicator fun p : ℝ × ℝ =>
                G p.1 p.2 ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) =
                fun p : ℝ × ℝ => greenExt T G hG.α (p.1, (p.2, y)) := by
              ext ⟨t, x⟩; rw [greenExt_def]; by_cases ht : t ∈ timeInterval T <;> simp [ht]
            rwa [heq])
          (measurable_uncurry_iff.mpr ((stronglyMeasurable_greenDt hG).measurable.comp
            (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a := y))))))
        rw [hmeas_K]
        let E_Kt : Set (ℝ × ℝ) :=
          Prod.swap ⁻¹' {p : ℝ × ℝ | p.1 ∈ timeInterval T ∧
            HasDerivAt (fun s => G s p.2 ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))
              (greenDt T G hG.α (p.1, (p.2, y))) p.1}
        have hE_Kt : MeasurableSet E_Kt := hS_t.preimage measurable_swap
        have hsw : ∀ᵐ q : ℝ × ℝ ∂
            (volume.restrict (Icc (b.1.2.1 : ℝ) (b.1.2.2 : ℝ))).prod
              (volume.restrict (Icc (b.1.1.1 : ℝ) (b.1.1.2 : ℝ))), q ∈ E_Kt := by
          refine (ae_prod_iff_ae_ae hE_Kt).mpr ?_
          refine Filter.Eventually.of_forall fun x => ?_
          obtain ⟨g_G, _, _, hg_G_ae⟩ :=
            ((hG.hpde _ hzS).1.1 x).exists_density_ae_hasDerivAt
              (isOpen_timeInterval T) (convex_timeInterval T)
          filter_upwards [ae_restrict_mem measurableSet_Icc,
            ae_restrict_of_ae_restrict_of_subset b.2.2.2 hg_G_ae] with t ht hd
          change t ∈ timeInterval T ∧
            HasDerivAt (fun s => G s x ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))
              (greenDt T G hG.α (t, (x, y))) t
          rw [greenDt_eq_of_hasDerivAt (b.2.2.2 ht) hd]
          exact ⟨b.2.2.2 ht, hd⟩
        filter_upwards [(measurePreserving_swap
          (μ := volume.restrict (Icc (b.1.1.1 : ℝ) (b.1.1.2 : ℝ)))
          (ν := volume.restrict (Icc (b.1.2.1 : ℝ) (b.1.2.2 : ℝ)))).quasiMeasurePreserving.ae
          hsw] with ⟨t, x⟩ hp
        have hd : HasDerivAt (fun s => G s x ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))
            (greenDt T G hG.α (t, (x, y))) t := hp.2
        exact ⟨hd.deriv, hd⟩
      filter_upwards [ae_restrict_mem (isCompact_Icc.prod isCompact_Icc).measurableSet,
        ha_K, hA₁_eq, hG_K] with ⟨t, x⟩ ⟨ht, hx⟩ ⟨ha_d, hga_eq⟩ hA1_mk ⟨_, hG_d⟩
      obtain ⟨ha_lo, ha_hi, hA₀_hi, hB₀_hi, hB₁_hi⟩ := hbox t ht x hx
      have htT : t ∈ timeInterval T := b.2.2.2 ht
      have hx_X := hX_le x hx
      have ha_nn : 0 ≤ hG.a t := (hG.ha_pos t htT).le
      have ham_nn : 0 ≤ a_max := ha_nn.trans ha_hi
      have hX_nn : 0 ≤ X_max := (abs_nonneg x).trans hx_X
      have hbd := norm_greenDt_le_of_hasDerivAt hG htT ha_d hG_d
      have hpref_le : 2 * (|x| + 1) ^ 2 * hG.A₀ t x * ‖g_a t‖ + hG.A₁ t x ≤
          (2 * a_max + 8 * a_max ^ 2 * (X_max + 1) ^ 2) * M_A₀ +
            2 * (X_max + 1) ^ 2 * M_A₀ * ‖g_a_mk t‖ +
            (8 * a_max * (X_max + 1) + 1) * |A₁_mk (t, x)| := by
        rw [hga_eq, ← hA1_mk, abs_of_nonneg (hG.hA₁_nn t htT x)]
        have hw2 : (|x| + 1) ^ 2 ≤ (X_max + 1) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg x, hX_nn]) (by linarith)
        have h1 : 2 * (|x| + 1) ^ 2 * hG.A₀ t x * ‖g_a_mk t‖ ≤
            2 * (X_max + 1) ^ 2 * M_A₀ * ‖g_a_mk t‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith) hA₀_hi (hG.hA₀_nn t htT x) (by positivity))
            (norm_nonneg _)
        have h2 : (0 : ℝ) ≤ (2 * a_max + 8 * a_max ^ 2 * (X_max + 1) ^ 2) * M_A₀ := by positivity
        have h3 : hG.A₁ t x ≤ (8 * a_max * (X_max + 1) + 1) * hG.A₁ t x :=
          le_mul_of_one_le_left (hG.hA₁_nn t htT x)
            (le_add_of_nonneg_left (by positivity))
        linarith
      have hexp_le : Real.exp (-hG.a t * Real.sin (2 * hG.α) * y ^ 2 +
            (2 * hG.a t * |x| * Real.sin hG.α + hG.B₀ t x + hG.B₁ t x + 1) * |y|) *
          Real.exp (B * |y|) ≤ w_y y := by
        rw [← Real.exp_add]
        dsimp only [w_y, p_exp, q_exp]
        refine Real.exp_le_exp.mpr ?_
        have hq1 : a_min * Real.sin (2 * hG.α) * y ^ 2 ≤ hG.a t * Real.sin (2 * hG.α) * y ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ha_lo hsin2α_pos.le) (sq_nonneg y)
        have hq2 : 2 * hG.a t * |x| * Real.sin hG.α ≤ 2 * a_max * X_max * Real.sin hG.α := by
          have := mul_le_mul ha_hi hx_X (abs_nonneg x) ham_nn
          exact mul_le_mul_of_nonneg_right (by linarith) hsinα_nn
        nlinarith [abs_nonneg y]
      rw [norm_mul]
      calc
        ‖greenDt T G hG.α (t, (x, y))‖ *
            ‖F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖
          ≤ ((2 * (|x| + 1) ^ 2 * hG.A₀ t x * ‖g_a t‖ + hG.A₁ t x) *
              Real.exp (-hG.a t * Real.sin (2 * hG.α) * y ^ 2 +
                (2 * hG.a t * |x| * Real.sin hG.α + hG.B₀ t x + hG.B₁ t x + 1) * |y|)) *
            (A * Real.exp (B * |y|)) :=
            mul_le_mul hbd hF_bd (norm_nonneg _)
              (by have := hG.hA₀_nn t htT x; have := hG.hA₁_nn t htT x; positivity)
        _ = A * (2 * (|x| + 1) ^ 2 * hG.A₀ t x * ‖g_a t‖ + hG.A₁ t x) *
              (Real.exp (-hG.a t * Real.sin (2 * hG.α) * y ^ 2 +
                (2 * hG.a t * |x| * Real.sin hG.α + hG.B₀ t x + hG.B₁ t x + 1) * |y|) *
              Real.exp (B * |y|)) := by ring
        _ ≤ H_box (t, x) * w_y y := by
            dsimp only [H_box]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hpref_le hA) hexp_le
              (by positivity) (by positivity)
    exact (measurePreserving_swap (μ := volume.restrict K)
      (ν := volume)).quasiMeasurePreserving.ae hswap
  have hint_dxx_K : Integrable (fun q : (ℝ × ℝ) × ℝ =>
      greenDxx T G hG.α (q.1.1, (q.1.2, q.2)) *
        F ((q.2 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))
      ((volume.restrict K).prod volume) := by
    refine hdom_K.mono' hm_dxx.aestronglyMeasurable ?_
    have hS_m : MeasurableSet {q : ℝ × (ℝ × ℝ) |
        ‖greenDxx T G hG.α (q.2.1, (q.2.2, q.1)) *
          F ((q.1 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖ ≤ H_box q.2 * w_y q.1} :=
      measurableSet_le (hm_dxx.comp measurable_swap).norm
        ((hHm.comp measurable_snd).mul (hwm.comp measurable_fst))
    have hswap : ∀ᵐ q : ℝ × (ℝ × ℝ) ∂volume.prod (volume.restrict K),
        ‖greenDxx T G hG.α (q.2.1, (q.2.2, q.1)) *
          F ((q.1 : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖ ≤ H_box q.2 * w_y q.1 := by
      rw [ae_prod_iff_ae_ae hS_m]
      refine Filter.Eventually.of_forall fun y => ?_
      have hmeas_K : volume.restrict K =
          (volume.restrict (Icc (b.1.1.1 : ℝ) (b.1.1.2 : ℝ))).prod
            (volume.restrict (Icc (b.1.2.1 : ℝ) (b.1.2.2 : ℝ))) := by
        rw [Measure.prod_restrict, Measure.volume_eq_prod]
      have hzS := ray_mem_doubleSector hG.hα₀ hG.hαπ y
      have hF_bd : ‖F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖ ≤
          A * Real.exp (B * |y|) := by
        simpa [norm_ray_eq_abs] using hbound _ (hG.hS hzS)
      have hGxx_K : ∀ᵐ p : ℝ × ℝ ∂volume.restrict K,
          HasDerivAt
            (fun w => deriv (fun u => G p.1 u ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) w)
            (greenDxx T G hG.α (p.1, (p.2, y))) p.2 := by
        have hpde_y := hG.hpde _ hzS
        have hS_x := measurableSet_hasDerivAt_fst (I := univ) isOpen_univ
          (φ := fun w t => greenDx T G hG.α (t, (w, y)))
          (g := fun w t => greenDxx T G hG.α (t, (w, y)))
          (fun t => by
            by_cases ht : t ∈ timeInterval T
            · have heq : (fun w => greenDx T G hG.α (t, (w, y))) =
                  deriv (fun u => G t u ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) :=
                funext fun w => (greenDx_eq_deriv hG ht w y).2
              rw [heq]; exact (hpde_y.1.2.2 t ht).continuousOn convex_univ
            · have heq : (fun w => greenDx T G hG.α (t, (w, y))) = fun _ => 0 := by
                ext w
                exact greenDx_of_notMem G hG.α ht w y
              rw [heq]; exact continuousOn_const)
          (by
            simp only [univ_prod_univ, indicator_univ]
            exact (stronglyMeasurable_greenDx hG).measurable.comp
              (measurable_snd.prodMk (measurable_fst.prodMk (measurable_const (a := y)))))
          (measurable_uncurry_iff.mpr ((stronglyMeasurable_greenDxx hG).measurable.comp
            (measurable_snd.prodMk (measurable_fst.prodMk (measurable_const (a := y))))))
        rw [hmeas_K]
        let E_Kx : Set (ℝ × ℝ) :=
          (Prod.fst ⁻¹' timeInterval T) ∩
            (Prod.swap ⁻¹' {p : ℝ × ℝ | p.1 ∈ (univ : Set ℝ) ∧
              HasDerivAt (fun s => greenDx T G hG.α (p.2, (s, y)))
                (greenDxx T G hG.α (p.2, (p.1, y))) p.1})
        have hE_Kx : MeasurableSet E_Kx :=
          ((isOpen_timeInterval T).measurableSet.preimage measurable_fst).inter
            (hS_x.preimage measurable_swap)
        have hpr : ∀ᵐ p : ℝ × ℝ ∂
            (volume.restrict (Icc (b.1.1.1 : ℝ) (b.1.1.2 : ℝ))).prod
              (volume.restrict (Icc (b.1.2.1 : ℝ) (b.1.2.2 : ℝ))), p ∈ E_Kx := by
          refine (ae_prod_iff_ae_ae hE_Kx).mpr ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          have htT := b.2.2.2 ht
          obtain ⟨g_Gxx, _, _, hg_Gxx_ae⟩ :=
            (hpde_y.1.2.2 t htT).exists_density_ae_hasDerivAt isOpen_univ convex_univ
          rw [Measure.restrict_univ] at hg_Gxx_ae
          filter_upwards [ae_restrict_of_ae hg_Gxx_ae] with x hd
          refine ⟨htT, mem_univ x, ?_⟩
          change HasDerivAt (fun w => greenDx T G hG.α (t, (w, y)))
            (greenDxx T G hG.α (t, (x, y))) x
          rw [greenDxx_eq_of_hasDerivAt hG htT hd]
          have heq : (fun w => greenDx T G hG.α (t, (w, y))) =
              deriv (fun u => G t u ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) :=
            funext fun w => (greenDx_eq_deriv hG htT w y).2
          rwa [heq]
        filter_upwards [hpr] with ⟨t, x⟩ ⟨htT, _, hd⟩
        dsimp only at htT hd ⊢
        have heq : deriv (fun u => G t u ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) =
            fun w => greenDx T G hG.α (t, (w, y)) :=
          funext fun w => ((greenDx_eq_deriv hG htT w y).2).symm
        rwa [heq]
      filter_upwards [ae_restrict_mem (isCompact_Icc.prod isCompact_Icc).measurableSet,
        hA₁_eq, hGxx_K] with ⟨t, x⟩ ⟨ht, hx⟩ hA1_mk hGxx_d
      obtain ⟨ha_lo, ha_hi, hA₀_hi, hB₀_hi, hB₁_hi⟩ := hbox t ht x hx
      have htT : t ∈ timeInterval T := b.2.2.2 ht
      have hx_X := hX_le x hx
      have ha_nn : 0 ≤ hG.a t := (hG.ha_pos t htT).le
      have ham_nn : 0 ≤ a_max := ha_nn.trans ha_hi
      have hX_nn : 0 ≤ X_max := (abs_nonneg x).trans hx_X
      have hbd := (norm_greenDx_and_Dxx_le hG htT x y).2 hGxx_d
      have hpref_le :
          (2 * hG.a t + 8 * hG.a t ^ 2 * (|x| + 1) ^ 2) * hG.A₀ t x +
            (8 * hG.a t * (|x| + 1) + 1) * hG.A₁ t x ≤
          (2 * a_max + 8 * a_max ^ 2 * (X_max + 1) ^ 2) * M_A₀ +
            2 * (X_max + 1) ^ 2 * M_A₀ * ‖g_a_mk t‖ +
            (8 * a_max * (X_max + 1) + 1) * |A₁_mk (t, x)| := by
        rw [← hA1_mk, abs_of_nonneg (hG.hA₁_nn t htT x)]
        have ha2 : hG.a t ^ 2 ≤ a_max ^ 2 := sq_le_sq' (by linarith) ha_hi
        have hw2 : (|x| + 1) ^ 2 ≤ (X_max + 1) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg x, hX_nn]) (by linarith)
        have h1 : 2 * hG.a t + 8 * hG.a t ^ 2 * (|x| + 1) ^ 2 ≤
            2 * a_max + 8 * a_max ^ 2 * (X_max + 1) ^ 2 := by
          have := mul_le_mul ha2 hw2 (sq_nonneg _) (sq_nonneg _)
          linarith
        have h2 := mul_le_mul h1 hA₀_hi (hG.hA₀_nn t htT x) (by positivity)
        have h3 : (8 * hG.a t * (|x| + 1) + 1) * hG.A₁ t x ≤
            (8 * a_max * (X_max + 1) + 1) * hG.A₁ t x := by
          refine mul_le_mul_of_nonneg_right ?_ (hG.hA₁_nn t htT x)
          have := mul_le_mul ha_hi (show |x| + 1 ≤ X_max + 1 by linarith)
            (by positivity) ham_nn
          linarith
        have h4 : 0 ≤ 2 * (X_max + 1) ^ 2 * M_A₀ * ‖g_a_mk t‖ := by positivity
        linarith
      have hexp_le : Real.exp (-hG.a t * Real.sin (2 * hG.α) * y ^ 2 +
            (2 * hG.a t * |x| * Real.sin hG.α + hG.B₀ t x + hG.B₁ t x + 1) * |y|) *
          Real.exp (B * |y|) ≤ w_y y := by
        rw [← Real.exp_add]
        dsimp only [w_y, p_exp, q_exp]
        refine Real.exp_le_exp.mpr ?_
        have hq1 : a_min * Real.sin (2 * hG.α) * y ^ 2 ≤ hG.a t * Real.sin (2 * hG.α) * y ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ha_lo hsin2α_pos.le) (sq_nonneg y)
        have hq2 : 2 * hG.a t * |x| * Real.sin hG.α ≤ 2 * a_max * X_max * Real.sin hG.α := by
          have := mul_le_mul ha_hi hx_X (abs_nonneg x) ham_nn
          exact mul_le_mul_of_nonneg_right (by linarith) hsinα_nn
        nlinarith [abs_nonneg y]
      rw [norm_mul]
      calc
        ‖greenDxx T G hG.α (t, (x, y))‖ *
            ‖F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))‖
          ≤ (((2 * hG.a t + 8 * hG.a t ^ 2 * (|x| + 1) ^ 2) * hG.A₀ t x +
              (8 * hG.a t * (|x| + 1) + 1) * hG.A₁ t x) *
              Real.exp (-hG.a t * Real.sin (2 * hG.α) * y ^ 2 +
                (2 * hG.a t * |x| * Real.sin hG.α + hG.B₀ t x + hG.B₁ t x + 1) * |y|)) *
            (A * Real.exp (B * |y|)) :=
            mul_le_mul hbd hF_bd (norm_nonneg _)
              (by have := hG.hA₀_nn t htT x; have := hG.hA₁_nn t htT x; positivity)
        _ = A * ((2 * hG.a t + 8 * hG.a t ^ 2 * (|x| + 1) ^ 2) * hG.A₀ t x +
              (8 * hG.a t * (|x| + 1) + 1) * hG.A₁ t x) *
              (Real.exp (-hG.a t * Real.sin (2 * hG.α) * y ^ 2 +
                (2 * hG.a t * |x| * Real.sin hG.α + hG.B₀ t x + hG.B₁ t x + 1) * |y|) *
              Real.exp (B * |y|)) := by ring
        _ ≤ H_box (t, x) * w_y y := by
            dsimp only [H_box]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hpref_le hA) hexp_le
              (by positivity) (by positivity)
    exact (measurePreserving_swap (μ := volume.restrict K)
      (ν := volume)).quasiMeasurePreserving.ae hswap
  have hsub_K : Ioo (b.1.1.1 : ℝ) (b.1.1.2 : ℝ) ×ˢ Ioo (b.1.2.1 : ℝ) (b.1.2.2 : ℝ) ⊆ K :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  exact ae_restrict_of_ae_restrict_of_subset hsub_K
    (hint_dt_K.prod_right_ae.and hint_dxx_K.prod_right_ae)

/-- **Theorem 3.4** (`satz_Greensfunction`, `main.tex:484-499`):
Let $G$ be a Green's function associated to $V$ satisfying `GreensFunctionAssumptions` (`Assumption
3.1`), and let $F : \Omega \to \mathbb{C}$ be holomorphic with $|F(z)| \le A e^{B|z|}$ for all
$z \in \Omega$. Then the Gaussian-regularized Fresnel wave function $\Psi(t, x; F)$ is a solution of
the time-dependent Schrödinger Cauchy problem (`IsSchrodingerSolution`):
1. $\Psi \in \mathrm{AC}_{1,2}((0, T) \times \mathbb{R})$;
2. $i \partial_t \Psi(t, x) = (-\partial_x^2 + V(t, x))\Psi(t, x)$ for almost every
   $(t, x) \in (0, T) \times \mathbb{R}$;
3. $\lim_{t \to 0^+} \Psi(t, x; F) = F(x)$ for every $x \in \mathbb{R}$. -/
theorem greensFunction_isSchrodingerSolution {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F hG.Ω)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ z ∈ hG.Ω, ‖F z‖ ≤ A * Real.exp (B * ‖z‖)) :
    IsSchrodingerSolution T V (fun x : ℝ => F x) (waveFunction G (fun y : ℝ => F y)) := by
  classical
  have hac : InAC12 T (waveFunction G (fun y : ℝ => F y)) :=
    waveFunction_inAC12 hG hf hA hB hbound
  refine ⟨⟨hac, ?_⟩, waveFunction_tendsto_initial hG hf hA hB hbound⟩
  have hae_dt_Ψ := waveFunction_ae_deriv_t hG hf hA hB hbound hac
  have hae_dxx_Ψ := waveFunction_ae_deriv_xx hG hf hA hB hbound
  obtain ⟨V_meas, _, hae_V_eq, hae_pde_y⟩ := exists_measurable_surrogate_potential hG
  have hae_int_y := waveFunction_ae_kernel_integrable hG hf hA hbound
  filter_upwards [ae_restrict_mem ((isOpen_timeInterval T).prod isOpen_univ).measurableSet,
    hae_dt_Ψ, hae_dxx_Ψ, hae_V_eq, hae_pde_y, hae_int_y]
    with ⟨t, x⟩ ⟨ht, _⟩ hdt_eq hdxx_eq hV_eq hpde_y ⟨hint_dt, hint_dxx⟩
  dsimp only at ht hdt_eq hdxx_eq hV_eq hpde_y hint_dt hint_dxx ⊢
  have hint_G := (waveFunction_tendsto_rotatedIntegral hG hf hA hB hbound ht x).2.1
  have hint_eq :
      Complex.I * (∫ y : ℝ, greenDt T G hG.α (t, (x, y)) *
          F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) =
        -(∫ y : ℝ, greenDxx T G hG.α (t, (x, y)) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) +
          V t x * (∫ y : ℝ, G t x ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) := by
    have hsub1 : -(∫ y : ℝ, greenDxx T G hG.α (t, (x, y)) *
          F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) =
        ∫ y : ℝ, -(greenDxx T G hG.α (t, (x, y)) *
          F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) :=
      (integral_neg _).symm
    have hint_dxx_neg : Integrable (fun y : ℝ =>
        -(greenDxx T G hG.α (t, (x, y)) *
          F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))) volume := hint_dxx.neg
    have hint_VG : Integrable (fun y : ℝ =>
        V t x * (G t x ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) *
          F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))) volume :=
      hint_G.const_mul (V t x)
    rw [← integral_const_mul, hsub1, ← integral_const_mul,
      ← integral_add hint_dxx_neg hint_VG]
    refine integral_congr_ae ?_
    filter_upwards [hpde_y] with y hy
    rw [hV_eq y] at hy
    calc
      Complex.I * (greenDt T G hG.α (t, (x, y)) *
          F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))))
        = (Complex.I * greenDt T G hG.α (t, (x, y))) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) := by ring
      _ = (-greenDxx T G hG.α (t, (x, y)) +
            V t x * G t x ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) *
            F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))) := by rw [hy]
      _ = _ := by ring
  rw [hdt_eq, hdxx_eq, waveDensityT_def, waveDensityXX_def]
  simp only [ht, indicator_of_mem]
  change Complex.I * (Complex.exp (Complex.I * (hG.α : ℂ)) *
      ∫ y : ℝ, greenDt T G hG.α (t, (x, y)) *
        F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) =
    -(Complex.exp (Complex.I * (hG.α : ℂ)) *
        ∫ y : ℝ, greenDxx T G hG.α (t, (x, y)) *
          F ((y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ)))) +
      V t x * waveFunction G (fun y : ℝ => F y) t x
  rw [waveFunction_eq_rotatedIntegral hG hf hA hB hbound ht x]
  linear_combination Complex.exp (Complex.I * (hG.α : ℂ)) * hint_eq

/-! ### Source discrepancy 1 Counterexample (`main.tex:454, 554-569`) -/

/-- Perturbed free-particle derivative prefactor
$\widetilde{A}_1(t, x) \coloneqq A_1^{\mathrm{free}}(t, x) + \mathbf{1}_{\{x = 0\}} |t - 1|^{-1}$
used in `freeParticle_perturbedA1_not_slice_locallyIntegrableOn`. -/
noncomputable def freeParticlePerturbedA1 (t x : ℝ) : ℝ :=
  freeParticle_greensFunctionAssumptions.A₁ t x +
    ({(0 : ℝ)} : Set ℝ).indicator (fun _ => |t - 1|⁻¹) x

/-- **Counterexample for Source discrepancy 1** (`main.tex:454, 554-569`):
For the free-particle Green's function (`T = ⊤`, `V = 0`, `G = freeParticleGreen`), the perturbed
bound `freeParticlePerturbedA1` satisfies all hypotheses literally written in Assumption 3.1 (iv)
(`main.tex:454`) — nonnegativity, 2D local integrability
$\widetilde{A}_1 \in L^1_{\mathrm{loc}}((0, \infty) \times \mathbb{R})$, and all three derivative
estimates on $S_{\pi/4}$ — yet its vertical slice $t \mapsto \widetilde{A}_1(t, 0)$ is **not**
locally integrable on $(0, \infty)$, refuting the unguarded 1D slice integral
$\int_{t_0}^t A_1(\tau, x)\,d\tau$ in `main.tex:554` without `hA₁_slice_t`. -/
theorem freeParticle_perturbedA1_not_slice_locallyIntegrableOn :
    let hG₀ := freeParticle_greensFunctionAssumptions
    (∀ t ∈ timeInterval ⊤, ∀ x : ℝ, 0 ≤ freeParticlePerturbedA1 t x) ∧
    LocallyIntegrableOn (fun p : ℝ × ℝ => freeParticlePerturbedA1 p.1 p.2)
      (timeInterval ⊤ ×ˢ univ) ∧
    (∀ t ∈ timeInterval ⊤, ∀ x : ℝ, ∀ z ∈ doubleSector hG₀.α,
      ‖deriv (fun y => hG₀.Gtilde t y z) x‖ ≤
        freeParticlePerturbedA1 t x * Real.exp (hG₀.B₁ t x * ‖z‖)) ∧
    (∀ t ∈ timeInterval ⊤, ∀ x : ℝ, ∀ z ∈ doubleSector hG₀.α,
      ‖deriv (deriv (fun y => hG₀.Gtilde t y z)) x‖ ≤
        freeParticlePerturbedA1 t x * Real.exp (hG₀.B₁ t x * ‖z‖)) ∧
    (∀ t ∈ timeInterval ⊤, ∀ x : ℝ, ∀ z ∈ doubleSector hG₀.α,
      ‖deriv (fun s => hG₀.Gtilde s x z) t‖ ≤
        freeParticlePerturbedA1 t x * Real.exp (hG₀.B₁ t x * ‖z‖)) ∧
    ¬ LocallyIntegrableOn (fun t => freeParticlePerturbedA1 t 0) (timeInterval ⊤) := by
  classical
  dsimp only
  let hG₀ := freeParticle_greensFunctionAssumptions
  have hle_pert : ∀ t x : ℝ, hG₀.A₁ t x ≤ freeParticlePerturbedA1 t x := by
    intro t x
    by_cases hx : x = 0 <;> simp [freeParticlePerturbedA1, hG₀, hx]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    exact (hG₀.hA₁_nn t ht x).trans (hle_pert t x)
  · refine hG₀.hA₁_loc.congr ?_
    have hnull : (volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.2 = 0} = 0 := by
      have heq : {p : ℝ × ℝ | p.2 = 0} = (univ : Set ℝ) ×ˢ ({(0 : ℝ)} : Set ℝ) := by
        ext ⟨t, x⟩; simp
      rw [heq, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
    have hae_vol : (fun p : ℝ × ℝ => hG₀.A₁ p.1 p.2) =ᵐ[volume]
        fun p : ℝ × ℝ => freeParticlePerturbedA1 p.1 p.2 := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun p hp => ?_) hnull
      dsimp only [mem_ofPred_eq, freeParticlePerturbedA1] at hp ⊢
      by_contra hne
      exact hp (by simp [hne, hG₀])
    exact ae_restrict_of_ae hae_vol
  · intro t ht x z hz
    exact (hG₀.hbound_dx t ht x z hz).trans
      (mul_le_mul_of_nonneg_right (hle_pert t x) (Real.exp_nonneg _))
  · intro t ht x z hz
    exact (hG₀.hbound_dxx t ht x z hz).trans
      (mul_le_mul_of_nonneg_right (hle_pert t x) (Real.exp_nonneg _))
  · intro t ht x z hz
    exact (hG₀.hbound_dt t ht x z hz).trans
      (mul_le_mul_of_nonneg_right (hle_pert t x) (Real.exp_nonneg _))
  · intro hloc
    have hsub : Icc (1 : ℝ) 2 ⊆ timeInterval ⊤ := by
      rw [timeInterval_eq_Ioi]
      intro t ht
      rw [mem_Ioi]
      linarith [ht.1]
    have hint_pert : IntegrableOn (fun t => freeParticlePerturbedA1 t 0) (Icc 1 2) volume :=
      (hloc.mono_set hsub).integrableOn_isCompact isCompact_Icc
    have hint_base : IntegrableOn (fun t => hG₀.A₁ t 0) (Icc 1 2) volume :=
      ((hG₀.hA₁_slice_t 0).mono_set hsub).integrableOn_isCompact isCompact_Icc
    have hint_diff : IntegrableOn (fun t : ℝ => |t - 1|⁻¹) (Icc 1 2) volume := by
      refine IntegrableOn.congr_fun (hint_pert.sub hint_base) (fun t _ => ?_) measurableSet_Icc
      dsimp only [Pi.sub_apply, freeParticlePerturbedA1, hG₀]
      simp
    have hint_ivl : IntervalIntegrable (fun t : ℝ => (t - 1)⁻¹) volume 1 2 := by
      have hi1 : IntervalIntegrable (fun t : ℝ => |t - 1|⁻¹) volume 1 2 := by
        rw [← uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hint_diff
        exact hint_diff.intervalIntegrable
      refine hi1.congr ?_
      rw [uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      intro t ht
      dsimp only
      rw [abs_of_pos (by linarith [ht.1])]
    rw [intervalIntegrable_sub_inv_iff, uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hint_ivl
    rcases hint_ivl with heq | hnotmem
    · norm_num at heq
    · exact hnotmem ⟨le_rfl, by norm_num⟩

end Papers.arxiv_2102_11795
