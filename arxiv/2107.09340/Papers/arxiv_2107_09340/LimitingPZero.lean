module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Mehlitz, Gerd Wachsmuth,
   "Subdifferentiation of Nonconvex Sparsity-Promoting Functionals on Lebesgue Spaces",
   arXiv:2107.09340v1, https://arxiv.org/abs/2107.09340, DOI: https://doi.org/10.1137/21m1435173.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09340.FrechetPZero
public import Papers.arxiv_2107_09340.LipschitzBridge

import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Limiting and Singular Subdifferentials and Nowhere-Lipschitzness of $q_{s,0}$

Formalization of §3.2 ("The case $p = 0$: Limiting subdifferential") of Patrick Mehlitz and Gerd
Wachsmuth, *Subdifferentiation of nonconvex sparsity-promoting functionals on Lebesgue spaces*
(`SubdifferentialsSparsity.tex`, `arXiv:2107.09340v1`,
lines 1275–1414), for $s \in (1, \infty)$.

## Main declarations

- `lpLimitingSubdiff_sparsityFunctional_zero`,
  `lpLimitingSubdiff_eq_lpFrechetSubdiff_of_isSlowlyDecreasing`,
  `lpLimitingSubdiff_sparsityFunctional_zero_eq_lpFrechetSubdiff_iff`,
  `mem_mordukhovichSubdiffReal_sparsityFunctional_zero_iff`.
- `lpSingularSubdiff_sparsityFunctional_zero`,
  `lpSingularSubdiff_sparsityFunctional_zero_eq_lpLimitingSubdiff`,
  `mem_singularSubdiffReal_sparsityFunctional_zero_iff`.
- `lpSingularSubdiff_sparsityFunctional_zero_eq_singleton_zero_iff`,
  `not_isLpSNECAt_sparsityFunctional_zero_of_ne_zero`,
  `not_isLpSNECAt_sparsityFunctional_zero`,
  `not_isLocallyLipschitzAt_sparsityFunctional_zero`.
- `isLocallyLipschitzAt_sparsityFunctional_zero_dirac_of_ne_zero`,
  `isLocallyLipschitzAt_sparsityFunctional_zero_zero_measure`.

## Source correspondence

- Section 3.2, Theorem 3.7:
  `lpLimitingSubdiff_sparsityFunctional_zero`,
  `lpLimitingSubdiff_eq_lpFrechetSubdiff_of_isSlowlyDecreasing`,
  `lpLimitingSubdiff_sparsityFunctional_zero_eq_lpFrechetSubdiff_iff`,
  `mem_mordukhovichSubdiffReal_sparsityFunctional_zero_iff`.
- Theorem 3.8:
  `lpSingularSubdiff_sparsityFunctional_zero`,
  `lpSingularSubdiff_sparsityFunctional_zero_eq_lpLimitingSubdiff`,
  `mem_singularSubdiffReal_sparsityFunctional_zero_iff`.
- Corollary 3.9:
  `lpSingularSubdiff_sparsityFunctional_zero_eq_singleton_zero_iff`,
  `not_isLpSNECAt_sparsityFunctional_zero_of_ne_zero`,
  `not_isLpSNECAt_sparsityFunctional_zero`,
  `not_isLocallyLipschitzAt_sparsityFunctional_zero`,
  `isLocallyLipschitzAt_sparsityFunctional_zero_dirac_of_ne_zero`,
  `isLocallyLipschitzAt_sparsityFunctional_zero_zero_measure`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_09340

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma ae_eq_zero_of_tendsto_lp_and_weak_frechetSubdiff {μ : Measure Ω} [IsFiniteMeasure μ]
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞) [Fact (1 ≤ r)]
    [r.HolderConjugate s] {uBar : Lp ℝ s μ} {η : Lp ℝ r μ}
    {uSeq : ℕ → Lp ℝ s μ} {c : ℕ → ℝ} {ηSeq : ℕ → Lp ℝ r μ}
    (hu : Tendsto uSeq atTop (𝓝 uBar))
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (c k • ηSeq k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ r μ) η)))
    (hmem : ∀ k, ηSeq k ∈ lpFrechetSubdiff μ r (sparsityFunctional μ 0) (uSeq k)) :
    ∀ᵐ x ∂μ, uBar x ≠ 0 → η x = 0 := by
  obtain ⟨φ, hφ, hae_u⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  let f := (Lp.aestronglyMeasurable uBar).mk uBar
  have hf_ae : uBar =ᵐ[μ] f := (Lp.aestronglyMeasurable uBar).ae_eq_mk
  let A : Set Ω := {x | f x ≠ 0}
  have hA : MeasurableSet A := (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
    (measurableSet_singleton 0).compl
  have hzero_seq : ∀ k, ∀ᵐ x ∂μ, uSeq (φ k) x ≠ 0 → (c (φ k) • ηSeq (φ k)) x = 0 := fun k ↦ by
    filter_upwards [ae_eq_zero_of_mem_lpFrechetSubdiff_zero hs_top (hmem (φ k)),
      Lp.coeFn_smul (c (φ k)) (ηSeq (φ k))] with x hx hsmul hne
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hx hne, mul_zero]
  have hpt_zero : ∀ᵐ x ∂μ, x ∈ A → Tendsto (fun k ↦ (c (φ k) • ηSeq (φ k)) x) atTop (𝓝 0) := by
    filter_upwards [hae_u, hf_ae, ae_all_iff.2 hzero_seq] with x hlim hfx hall hxA
    have hubar_ne : uBar x ≠ 0 := by rw [hfx]; exact hxA
    have hev : ∀ᶠ k in atTop, (c (φ k) • ηSeq (φ k)) x = 0 :=
      (hlim.eventually (isOpen_compl_singleton.mem_nhds hubar_ne)).mono fun k hk ↦ hall k hk
    exact tendsto_const_nhds.congr' (hev.mono fun _ hk ↦ hk.symm)
  have hae_A := ae_eq_zero_of_tendsto_toWeakSpace_of_ae_tendsto_zero hs hs_top hA
    (hweak.comp hφ.tendsto_atTop) hpt_zero
  filter_upwards [hae_A, hf_ae] with x hx hfx hne
  exact hx (by change f x ≠ 0; rwa [← hfx])

private lemma exists_truncation_seq_sparsityFunctional_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞) [r.HolderConjugate s]
    {uBar : Lp ℝ s μ} {u : Ω → ℝ} (hu_ae : uBar =ᵐ[μ] u)
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k))
    (hbdd : ∀ k, ∃ δ > 0, ∀ x ∈ E k, δ ≤ |u x|)
    (hdiff : Tendsto (fun k ↦ μ ({x | uBar x ≠ 0} \ E k)) atTop (𝓝 0)) :
    ∃ uSeq : ℕ → Lp ℝ s μ,
      Tendsto uSeq atTop (𝓝 uBar) ∧
      Tendsto (fun k ↦ sparsityFunctional μ 0 (uSeq k)) atTop
        (𝓝 (sparsityFunctional μ 0 uBar)) ∧
      (∀ k, IsSlowlyDecreasing μ (uSeq k)) ∧
      ∀ k (ζ : Lp ℝ r μ), (∀ᵐ x ∂μ, x ∈ E k → ζ x = 0) →
        ζ ∈ lpFrechetSubdiff μ r (sparsityFunctional μ 0) (uSeq k) := by
  have hmem_ind : ∀ k, MemLp ((E k).indicator uBar) s μ :=
    fun k ↦ (Lp.memLp uBar).indicator (hE k).nullMeasurableSet
  let uSeq : ℕ → Lp ℝ s μ := fun k ↦ (hmem_ind k).toLp ((E k).indicator uBar)
  have huSeq_ae : ∀ k, uSeq k =ᵐ[μ] (E k).indicator uBar := fun k ↦ MemLp.coeFn_toLp (hmem_ind k)
  have hu_lim : Tendsto uSeq atTop (𝓝 uBar) :=
    tendsto_lp_of_ae_indicator_of_measure_diff_tendsto_zero hs_top hE huSeq_ae hdiff
  have hE_sub : ∀ k, E k ⊆ {x | u x ≠ 0} := fun k x hx ↦ by
    obtain ⟨δ, hδ, hle⟩ := hbdd k
    exact abs_pos.1 (hδ.trans_le (hle x hx))
  have hsupp_ae : ∀ k, ({x | uSeq k x ≠ 0} : Set Ω) =ᵐ[μ] E k := fun k ↦ by
    filter_upwards [huSeq_ae k, hu_ae] with x hx hux
    refine ⟨fun hne ↦ by_contra fun hxE ↦ hne ?_, fun hxE ↦ ?_⟩
    · rw [hx, Set.indicator_of_notMem hxE]
    · rw [hx, Set.indicator_of_mem hxE, hux]; exact hE_sub k hxE
  let S : Set Ω := {x | u x ≠ 0}
  have hS_ae : ({x | uBar x ≠ 0} : Set Ω) =ᵐ[μ] S :=
    hu_ae.mono fun x hx ↦ by simp [S, hx]
  have hdiff_S : Tendsto (fun k ↦ μ (S \ E k)) atTop (𝓝 0) :=
    hdiff.congr fun k ↦ measure_congr (hS_ae.diff (Eventually.of_forall fun _ ↦ Iff.rfl))
  have hdiff_real : Tendsto (fun k ↦ μ.real (S \ E k)) atTop (𝓝 0) := by
    have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hdiff_S
    rwa [ENNReal.toReal_zero] at hc
  have hq_lim : Tendsto (fun k ↦ sparsityFunctional μ 0 (uSeq k)) atTop
      (𝓝 (sparsityFunctional μ 0 uBar)) := by
    have hq_uBar : sparsityFunctional μ 0 uBar = μ.real S := by
      rw [sparsityFunctional_zero_eq_measureReal, measureReal_congr hS_ae]
    have hq_uSeq : ∀ k, sparsityFunctional μ 0 (uSeq k) = μ.real S - μ.real (S \ E k) := fun k ↦ by
      rw [sparsityFunctional_zero_eq_measureReal, measureReal_congr (hsupp_ae k),
        measureReal_sdiff (hE_sub k) (hE k) (measure_ne_top μ S), sub_sub_cancel]
    rw [hq_uBar]
    simpa only [hq_uSeq, sub_zero] using tendsto_const_nhds.sub hdiff_real
  have hSD : ∀ k, IsSlowlyDecreasing μ (uSeq k) := fun k ↦ by
    obtain ⟨δ, hδ, hle⟩ := hbdd k
    refine isSlowlyDecreasing_of_bounded_away_from_zero hs hs_top ⟨δ, hδ, ?_⟩
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [huSeq_ae k, hu_ae] with x hx hux ⟨hpos, hlt⟩
    rw [hx] at hpos hlt
    by_cases hxE : x ∈ E k
    · rw [Set.indicator_of_mem hxE, hux] at hlt; exact hlt.not_ge (hle x hxE)
    · rw [Set.indicator_of_notMem hxE, abs_zero] at hpos; exact lt_irrefl 0 hpos
  refine ⟨uSeq, hu_lim, hq_lim, hSD, fun k ζ hζ ↦ ?_⟩
  rw [lpFrechetSubdiff_sparsityFunctional_zero hs hs_top (uSeq k), ite_eq_left (hSD k)]
  filter_upwards [hsupp_ae k, hζ] with x hx hζx hne
  exact hζx (by rwa [← hx])

private lemma exists_subset_measureReal_pos_and_measure_tendsto_zero {μ : Measure Ω}
    [IsFiniteMeasure μ] [IsAtomless μ] {S : Set Ω} (hS_m : MeasurableSet S) (hS_pos : 0 < μ S) :
    ∃ A : ℕ → Set Ω, (∀ k, MeasurableSet (A k)) ∧ (∀ k, A k ⊆ S) ∧
      (∀ k, 0 < μ.real (A k)) ∧ Tendsto (fun k ↦ μ (A k)) atTop (𝓝 0) := by
  have hc : 0 < μ.real S := ENNReal.toReal_pos hS_pos.ne' (measure_ne_top μ S)
  have hstep : ∀ k : ℕ, ∃ B, MeasurableSet B ∧ B ⊆ S ∧
      μ B = ENNReal.ofReal (μ.real S * (1 / ((k : ℝ) + 1))) := fun k ↦ by
    refine IsAtomless.exists_subset_measure_eq hS_m ?_
    have hle1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    calc ENNReal.ofReal (μ.real S * (1 / ((k : ℝ) + 1)))
        ≤ ENNReal.ofReal (μ.real S) := ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_right hc.le hle1)
      _ = μ S := by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ S)]
  choose A hA_m hA_sub hA_eq using hstep
  have hA_real : ∀ k, μ.real (A k) = μ.real S * (1 / ((k : ℝ) + 1)) := fun k ↦ by
    rw [measureReal_def, hA_eq k, ENNReal.toReal_ofReal (by positivity)]
  have hlim_real : Tendsto (fun k : ℕ ↦ μ.real S * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := μ.real S)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim_enn : Tendsto (fun k ↦ μ (A k)) atTop (𝓝 0) := by
    have hc_enn := (ENNReal.continuous_ofReal.tendsto 0).comp hlim_real
    rw [ENNReal.ofReal_zero] at hc_enn
    exact hc_enn.congr fun k ↦ (hA_eq k).symm
  refine ⟨A, hA_m, hA_sub, fun k ↦ ?_, hlim_enn⟩
  rw [hA_real k]; positivity

private lemma exists_unit_norm_weak_null_indicator_seq {μ : Measure Ω} [IsFiniteMeasure μ]
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞) [Fact (1 ≤ r)]
    [r.HolderConjugate s] {Ω' : ℕ → Set Ω} (hΩ'_m : ∀ k, MeasurableSet (Ω' k))
    (hΩ'_pos : ∀ k, 0 < μ.real (Ω' k)) (hΩ'_lim : Tendsto (fun k ↦ μ (Ω' k)) atTop (𝓝 0)) :
    ∃ ζ : ℕ → Lp ℝ r μ, (∀ k, ‖ζ k‖ = 1) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (ζ k)) atTop (𝓝 0) ∧
      ∀ k, ∀ᵐ x ∂μ, x ∉ Ω' k → ζ k x = 0 := by
  have hr_lt : r < ∞ := (ENNReal.HolderConjugate.lt_top_iff_one_lt r s).2 hs
  have hr_top : r ≠ ∞ := hr_lt.ne
  have hr0 : r ≠ 0 := ENNReal.HolderConjugate.ne_zero r s
  let ζ : ℕ → Lp ℝ r μ := fun k ↦
    (μ.real (Ω' k)) ^ (-(1 / r.toReal)) •
      indicatorConstLp r (hΩ'_m k) (measure_ne_top μ _) (1 : ℝ)
  have hnorm : ∀ k, ‖ζ k‖ = 1 := fun k ↦ by
    rw [norm_smul, norm_indicatorConstLp hr0 hr_top, norm_one, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (hΩ'_pos k).le _),
      ← Real.rpow_add (hΩ'_pos k), neg_add_cancel, Real.rpow_zero]
  have hnot_mem : ∀ k, ∀ᵐ x ∂μ, x ∉ Ω' k → ζ k x = 0 := fun k ↦ by
    filter_upwards [Lp.coeFn_smul ((μ.real (Ω' k)) ^ (-(1 / r.toReal)))
      (indicatorConstLp r (hΩ'_m k) (measure_ne_top μ _) (1 : ℝ)),
      indicatorConstLp_coeFn_notMem (p := r) (hs := hΩ'_m k)
        (hμs := measure_ne_top μ _) (c := (1 : ℝ))] with x hsmul hnot hx
    rw [hsmul, Pi.smul_apply, hnot hx, smul_zero]
  have hweak : Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (ζ k)) atTop (𝓝 0) := by
    change Tendsto (fun k ↦ toWeakSpace ℝ (Lp ℝ r μ) (ζ k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp ℝ r μ) 0))
    rw [tendsto_toWeakSpace_lp_iff_forall_integral_mul_tendsto hs hs_top]
    intro h
    have hint0 : ∫ x, (0 : Lp ℝ r μ) x * h x ∂μ = 0 := integral_eq_zero_of_ae
      ((Lp.coeFn_zero ℝ r μ).mono fun x hx ↦ by dsimp only; rw [hx, Pi.zero_apply, zero_mul])
    rw [hint0]
    have hbound :
        ∀ k, ‖∫ x, ζ k x * h x ∂μ‖ ≤ (eLpNorm h s (μ.restrict (Ω' k))).toReal := fun k ↦ by
      have hint_eq : ∫ x, ζ k x * h x ∂μ = ∫ x in Ω' k, ζ k x * h x ∂μ := by
        rw [← integral_indicator (hΩ'_m k)]
        refine integral_congr_ae ((hnot_mem k).mono fun x hx ↦ ?_)
        by_cases hxΩ : x ∈ Ω' k <;> simp [hxΩ, hx]
      rw [hint_eq]
      have h_enorm : ‖∫ x in Ω' k, ζ k x * h x ∂μ‖ₑ ≤
          eLpNorm (ζ k) r μ * eLpNorm h s (μ.restrict (Ω' k)) :=
        calc ‖∫ x in Ω' k, ζ k x * h x ∂μ‖ₑ
            ≤ eLpNorm (ζ k) r (μ.restrict (Ω' k)) *
                eLpNorm h s (μ.restrict (Ω' k)) := TauCeti.enorm_integral_mul_le
          _ ≤ eLpNorm (ζ k) r μ * eLpNorm h s (μ.restrict (Ω' k)) := by
              gcongr; exact Measure.restrict_le_self
      have hfin : eLpNorm (ζ k) r μ * eLpNorm h s (μ.restrict (Ω' k)) ≠ ∞ :=
        ENNReal.mul_ne_top (Lp.eLpNorm_ne_top (ζ k))
          ((eLpNorm_mono_measure h Measure.restrict_le_self).trans_lt (Lp.eLpNorm_lt_top h)).ne
      have htr := ENNReal.toReal_mono hfin h_enorm
      rwa [ENNReal.toReal_mul, toReal_eNorm, ← Lp.norm_def, hnorm k, one_mul] at htr
    have hs0 : s ≠ 0 := (zero_lt_one.trans hs).ne'
    have hs_pos : 0 < s.toReal := ENNReal.toReal_pos hs0 hs_top
    have hh_int : Integrable (fun x ↦ |h x| ^ s.toReal) μ := by
      simpa only [Real.norm_eq_abs] using (Lp.memLp h).integrable_norm_rpow hs0 hs_top
    have hint_lim : Tendsto (fun k ↦ ∫ x in Ω' k, |h x| ^ s.toReal ∂μ) atTop (𝓝 0) :=
      hh_int.tendsto_setIntegral_nhds_zero hΩ'_lim
    have hc : ContinuousAt (fun t : ℝ ↦ t ^ (1 / s.toReal)) 0 :=
      (continuous_id.rpow_const fun _ ↦
        Or.inr (by positivity : (0 : ℝ) ≤ 1 / s.toReal)).continuousAt
    have hcomp := hc.tendsto.comp hint_lim
    rw [Real.zero_rpow (one_div_ne_zero hs_pos.ne')] at hcomp
    have hrhs_lim : Tendsto (fun k ↦ (eLpNorm h s (μ.restrict (Ω' k))).toReal) atTop (𝓝 0) :=
      hcomp.congr fun k ↦ by
        dsimp only [Function.comp_def]
        rw [← setLpNorm_def, setLpNorm_toReal_eq_eLpNorm_restrict hs_top]
    exact squeeze_zero_norm hbound hrhs_lim
  exact ⟨ζ, hnorm, hweak, hnot_mem⟩

end Helpers

/-! ### 1. Limiting Subdifferential of $q_{s,0}$ -/

section LimitingSubdiff

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Complete characterization of the limiting subdifferential of `sparsityFunctional μ 0` on
`Lp ℝ s μ` (`1 < s < ∞`, Hölder conjugate `r`) over an arbitrary finite measure space. -/
theorem lpLimitingSubdiff_sparsityFunctional_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞) [Fact (1 ≤ r)]
    [r.HolderConjugate s] (uBar : Lp ℝ s μ) :
    lpLimitingSubdiff μ r (sparsityFunctional μ 0) uBar =
      {η : Lp ℝ r μ | ∀ᵐ x ∂μ, uBar x ≠ 0 → η x = 0} := by
  refine Subset.antisymm (fun η hη ↦ ?_) (fun η hη ↦ ?_)
  · obtain ⟨uSeq, ηSeq, hu, _, hweak, hmem⟩ := mem_lpLimitingSubdiff_iff.1 hη
    exact ae_eq_zero_of_tendsto_lp_and_weak_frechetSubdiff hs hs_top (c := fun _ ↦ (1 : ℝ)) hu
      (by simpa only [one_smul] using hweak) hmem
  · let u := (Lp.aestronglyMeasurable uBar).mk uBar
    have hu_ae : uBar =ᵐ[μ] u := (Lp.aestronglyMeasurable uBar).ae_eq_mk
    have hu_m : Measurable u := (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
    let E : ℕ → Set Ω := fun k ↦ {x | 1 / ((k : ℝ) + 1) ≤ |u x|}
    have hE : ∀ k, MeasurableSet (E k) := fun k ↦
      measurableSet_le measurable_const (continuous_abs.measurable.comp hu_m)
    have hbdd : ∀ k, ∃ δ > 0, ∀ x ∈ E k, δ ≤ |u x| := fun k ↦
      ⟨1 / ((k : ℝ) + 1), by positivity, fun _ hx ↦ hx⟩
    have hdiff : Tendsto (fun k ↦ μ ({x | uBar x ≠ 0} \ E k)) atTop (𝓝 0) := by
      have hraw := tendsto_measure_ne_zero_sdiff_abs_ge uBar
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine hraw.congr fun k ↦ measure_congr ?_
      filter_upwards [hu_ae] with x hx
      simp [E, hx]
    obtain ⟨uSeq, hu_lim, hq_lim, _, hsubdiff⟩ :=
      exists_truncation_seq_sparsityFunctional_zero (r := r) hs hs_top hu_ae hE hbdd hdiff
    refine mem_lpLimitingSubdiff_iff.2 ⟨uSeq, fun _ ↦ η, hu_lim, hq_lim, tendsto_const_nhds,
      fun k ↦ hsubdiff k η ?_⟩
    filter_upwards [hu_ae, hη] with x hux hηx hxE
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact hηx (by rw [hux]; exact abs_pos.1 (hpos.trans_le hxE))

/-- If `uBar : Lp ℝ s μ` (`1 < s < ∞`) is order-`s` slowly decreasing, the limiting and Fréchet
subdifferentials of `sparsityFunctional μ 0` at `uBar` coincide. -/
theorem lpLimitingSubdiff_eq_lpFrechetSubdiff_of_isSlowlyDecreasing
    {μ : Measure Ω} [IsFiniteMeasure μ] {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s)
    (hs_top : s ≠ ∞) [Fact (1 ≤ r)] [r.HolderConjugate s] {uBar : Lp ℝ s μ}
    (hSD : IsSlowlyDecreasing μ uBar) :
    lpLimitingSubdiff μ r (sparsityFunctional μ 0) uBar =
      lpFrechetSubdiff μ r (sparsityFunctional μ 0) uBar := by
  rw [lpLimitingSubdiff_sparsityFunctional_zero hs hs_top uBar,
    lpFrechetSubdiff_sparsityFunctional_zero hs hs_top uBar, ite_eq_left hSD]

/-- On a finite measure space with `1 < s < ∞` and Hölder conjugate `r`, the limiting and Fréchet
subdifferentials of `sparsityFunctional μ 0` at `uBar : Lp ℝ s μ` coincide if and only if `uBar` is
order-`s` slowly decreasing. -/
theorem lpLimitingSubdiff_sparsityFunctional_zero_eq_lpFrechetSubdiff_iff
    {μ : Measure Ω} [IsFiniteMeasure μ] {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s)
    (hs_top : s ≠ ∞) [Fact (1 ≤ r)] [r.HolderConjugate s] (uBar : Lp ℝ s μ) :
    lpLimitingSubdiff μ r (sparsityFunctional μ 0) uBar =
      lpFrechetSubdiff μ r (sparsityFunctional μ 0) uBar ↔
      IsSlowlyDecreasing μ uBar := by
  refine ⟨fun heq ↦ ?_,
    lpLimitingSubdiff_eq_lpFrechetSubdiff_of_isSlowlyDecreasing hs hs_top⟩
  have h0_mem : (0 : Lp ℝ r μ) ∈ lpLimitingSubdiff μ r (sparsityFunctional μ 0) uBar := by
    rw [lpLimitingSubdiff_sparsityFunctional_zero hs hs_top uBar]
    exact (Lp.coeFn_zero ℝ r μ).mono fun _ hx _ ↦ hx
  rw [heq] at h0_mem
  exact isSlowlyDecreasing_of_nonempty_lpFrechetSubdiff_zero hs_top ⟨0, h0_mem⟩

/-- Dual-space characterization of `VariationalAnalysis.mordukhovichSubdiffReal` for
`sparsityFunctional μ 0` on `Lp ℝ s μ` (`1 < s < ∞`, Hölder conjugate `r`). -/
theorem mem_mordukhovichSubdiffReal_sparsityFunctional_zero_iff {μ : Measure Ω}
    [IsFiniteMeasure μ] {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞)
    [Fact (1 ≤ r)] [r.HolderConjugate s] {uBar : Lp ℝ s μ}
    {ξ : StrongDual ℝ (Lp ℝ s μ)} :
    ξ ∈ VariationalAnalysis.mordukhovichSubdiffReal (sparsityFunctional μ 0) uBar ↔
      ∀ᵐ x ∂μ, uBar x ≠ 0 → (lpDualEquiv μ r s hs_top).symm ξ x = 0 := by
  let η : Lp ℝ r μ := (lpDualEquiv μ r s hs_top).symm ξ
  have hξ : Lp.toDual ℝ μ r s η = ξ := toDual_lpDualEquiv_symm μ r s hs_top ξ
  have hlsc : ∀ᶠ u in 𝓝 uBar, LowerSemicontinuousAt (sparsityFunctional μ 0) u :=
    Eventually.of_forall fun u ↦
      lowerSemicontinuous_sparsityFunctional_zero.lowerSemicontinuousAt u
  conv_lhs => rw [← hξ]
  rw [← mem_lpLimitingSubdiff_iff_toDual_mem_mordukhovichSubdiffReal hs hs_top hlsc,
    lpLimitingSubdiff_sparsityFunctional_zero hs hs_top uBar]
  rfl

end LimitingSubdiff

/-! ### 2. Singular Subdifferential of $q_{s,0}$ -/

section SingularSubdiff

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Complete characterization of the singular subdifferential of `sparsityFunctional μ 0` on
`Lp ℝ s μ` (`1 < s < ∞`, Hölder conjugate `r`) over an arbitrary finite measure space. -/
theorem lpSingularSubdiff_sparsityFunctional_zero {μ : Measure Ω} [IsFiniteMeasure μ]
    {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞) [Fact (1 ≤ r)]
    [r.HolderConjugate s] (uBar : Lp ℝ s μ) :
    lpSingularSubdiff μ r (sparsityFunctional μ 0) uBar =
      {η : Lp ℝ r μ | ∀ᵐ x ∂μ, uBar x ≠ 0 → η x = 0} := by
  refine Subset.antisymm (fun η hη ↦ ?_) (fun η hη ↦ ?_)
  · obtain ⟨uSeq, t, ηSeq, _, _, hu, _, hweak, hmem⟩ := mem_lpSingularSubdiff_iff.1 hη
    exact ae_eq_zero_of_tendsto_lp_and_weak_frechetSubdiff hs hs_top hu hweak hmem
  · let u := (Lp.aestronglyMeasurable uBar).mk uBar
    have hu_ae : uBar =ᵐ[μ] u := (Lp.aestronglyMeasurable uBar).ae_eq_mk
    have hu_m : Measurable u := (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
    let E : ℕ → Set Ω := fun k ↦ {x | 1 / ((k : ℝ) + 1) ≤ |u x|}
    have hE : ∀ k, MeasurableSet (E k) := fun k ↦
      measurableSet_le measurable_const (continuous_abs.measurable.comp hu_m)
    have hbdd : ∀ k, ∃ δ > 0, ∀ x ∈ E k, δ ≤ |u x| := fun k ↦
      ⟨1 / ((k : ℝ) + 1), by positivity, fun _ hx ↦ hx⟩
    have hdiff : Tendsto (fun k ↦ μ ({x | uBar x ≠ 0} \ E k)) atTop (𝓝 0) := by
      have hraw := tendsto_measure_ne_zero_sdiff_abs_ge uBar
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine hraw.congr fun k ↦ measure_congr ?_
      filter_upwards [hu_ae] with x hx
      simp [E, hx]
    obtain ⟨uSeq, hu_lim, hq_lim, _, hsubdiff⟩ :=
      exists_truncation_seq_sparsityFunctional_zero (r := r) hs hs_top hu_ae hE hbdd hdiff
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let ηSeq : ℕ → Lp ℝ r μ := fun k ↦ ((k : ℝ) + 1) • η
    have ht_smul : ∀ k, t k • ηSeq k = η := fun k ↦ by
      dsimp only [t, ηSeq]
      rw [smul_smul, one_div_mul_cancel (by positivity : ((k : ℝ) + 1) ≠ 0), one_smul]
    refine mem_lpSingularSubdiff_iff.2 ⟨uSeq, t, ηSeq, fun k ↦ by dsimp [t]; positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ), hu_lim, hq_lim,
      tendsto_const_nhds.congr (fun k ↦ by rw [ht_smul k]), fun k ↦ hsubdiff k (ηSeq k) ?_⟩
    filter_upwards [hu_ae, hη, Lp.coeFn_smul ((k : ℝ) + 1) η] with x hux hηx hsmul hxE
    have hne : uBar x ≠ 0 := by
      rw [hux]; exact abs_pos.1 ((by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)).trans_le hxE)
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hηx hne, mul_zero]

/-- On any finite measure space with `1 < s < ∞` and Hölder conjugate `r`, the singular and
limiting subdifferentials of `sparsityFunctional μ 0` coincide at every point. -/
theorem lpSingularSubdiff_sparsityFunctional_zero_eq_lpLimitingSubdiff {μ : Measure Ω}
    [IsFiniteMeasure μ] {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞)
    [Fact (1 ≤ r)] [r.HolderConjugate s] (uBar : Lp ℝ s μ) :
    lpSingularSubdiff μ r (sparsityFunctional μ 0) uBar =
      lpLimitingSubdiff μ r (sparsityFunctional μ 0) uBar := by
  rw [lpSingularSubdiff_sparsityFunctional_zero hs hs_top uBar,
    lpLimitingSubdiff_sparsityFunctional_zero hs hs_top uBar]

/-- Dual-space characterization of `VariationalAnalysis.singularSubdiffReal` for
`sparsityFunctional μ 0` on `Lp ℝ s μ` (`1 < s < ∞`, Hölder conjugate `r`). -/
theorem mem_singularSubdiffReal_sparsityFunctional_zero_iff {μ : Measure Ω}
    [IsFiniteMeasure μ] {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞)
    [Fact (1 ≤ r)] [r.HolderConjugate s] {uBar : Lp ℝ s μ}
    {ξ : StrongDual ℝ (Lp ℝ s μ)} :
    ξ ∈ VariationalAnalysis.singularSubdiffReal (sparsityFunctional μ 0) uBar ↔
      ∀ᵐ x ∂μ, uBar x ≠ 0 → (lpDualEquiv μ r s hs_top).symm ξ x = 0 := by
  let η : Lp ℝ r μ := (lpDualEquiv μ r s hs_top).symm ξ
  have hξ : Lp.toDual ℝ μ r s η = ξ := toDual_lpDualEquiv_symm μ r s hs_top ξ
  have hlsc : ∀ᶠ u in 𝓝 uBar, LowerSemicontinuousAt (sparsityFunctional μ 0) u :=
    Eventually.of_forall fun u ↦
      lowerSemicontinuous_sparsityFunctional_zero.lowerSemicontinuousAt u
  conv_lhs => rw [← hξ]
  rw [← mem_lpSingularSubdiff_iff_toDual_mem_singularSubdiffReal hs hs_top hlsc,
    lpSingularSubdiff_sparsityFunctional_zero hs hs_top uBar]
  rfl

end SingularSubdiff

/-! ### 3. Nowhere-Lipschitzness of $q_{s,0}$ -/

section Lipschitzness

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On any finite measure space with `1 < s < ∞` and Hölder conjugate `r`, the singular
subdifferential `lpSingularSubdiff μ r (sparsityFunctional μ 0) uBar` reduces to `{0}` if and only
if `μ {x | uBar x = 0} = 0`. -/
theorem lpSingularSubdiff_sparsityFunctional_zero_eq_singleton_zero_iff {μ : Measure Ω}
    [IsFiniteMeasure μ] {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s) (hs_top : s ≠ ∞)
    [Fact (1 ≤ r)] [r.HolderConjugate s] (uBar : Lp ℝ s μ) :
    lpSingularSubdiff μ r (sparsityFunctional μ 0) uBar = {0} ↔
      μ {x | uBar x = 0} = 0 := by
  rw [lpSingularSubdiff_sparsityFunctional_zero hs hs_top uBar]
  refine ⟨fun hsing ↦ by_contra fun hne ↦ ?_, fun hzero ↦ Subset.antisymm (fun η hη ↦ ?_) ?_⟩
  · let f := (Lp.aestronglyMeasurable uBar).mk uBar
    have hf_ae : uBar =ᵐ[μ] f := (Lp.aestronglyMeasurable uBar).ae_eq_mk
    let Z : Set Ω := {x | f x = 0}
    have hZ_m : MeasurableSet Z :=
      (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable (measurableSet_singleton 0)
    have hZ_eq : ({x | uBar x = 0} : Set Ω) =ᵐ[μ] Z :=
      hf_ae.mono fun x hx ↦ by simp [Z, hx]
    have hZ_pos : 0 < μ Z := (pos_iff_ne_zero.2 hne).trans_eq (measure_congr hZ_eq)
    let η : Lp ℝ r μ := indicatorConstLp r hZ_m (measure_ne_top μ Z) (1 : ℝ)
    have hη_mem : η ∈ {ζ : Lp ℝ r μ | ∀ᵐ x ∂μ, uBar x ≠ 0 → ζ x = 0} := by
      filter_upwards [hf_ae, indicatorConstLp_coeFn_notMem (p := r) (hs := hZ_m)
        (hμs := measure_ne_top μ Z) (c := (1 : ℝ))] with x hfx hnot hne_u
      exact hnot (by change f x ≠ 0; rwa [← hfx])
    rw [hsing, mem_singleton_iff] at hη_mem
    have hnull : ∀ᵐ x ∂μ, x ∉ Z := by
      filter_upwards [Lp.coeFn_zero ℝ r μ,
        indicatorConstLp_coeFn_mem (p := r) (hs := hZ_m) (hμs := measure_ne_top μ Z) (c := (1 : ℝ))]
        with x h0 hmem hxZ
      have h1 : η x = 1 := hmem hxZ
      rw [hη_mem, h0, Pi.zero_apply] at h1
      exact one_ne_zero h1.symm
    exact hZ_pos.ne' (measure_eq_zero_iff_ae_notMem.2 hnull)
  · rw [mem_singleton_iff]
    refine Lp.ext ?_
    filter_upwards [hη, measure_eq_zero_iff_ae_notMem.1 hzero, Lp.coeFn_zero ℝ r μ]
      with x hηx hne h0x
    rw [h0x, Pi.zero_apply]
    exact hηx hne
  · intro η hη
    rw [mem_singleton_iff.1 hη]
    exact (Lp.coeFn_zero ℝ r μ).mono fun _ hx _ ↦ hx

/-- On an atomless finite measure space with `1 < s < ∞` and Hölder conjugate `r`,
`sparsityFunctional μ 0` violates sequential normal epi-compactness (`IsLpSNECAt`) at every nonzero
`uBar ≠ 0`. -/
theorem not_isLpSNECAt_sparsityFunctional_zero_of_ne_zero {μ : Measure Ω}
    [IsFiniteMeasure μ] [IsAtomless μ] {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s)
    (hs_top : s ≠ ∞) [Fact (1 ≤ r)] [r.HolderConjugate s] {uBar : Lp ℝ s μ}
    (hu : uBar ≠ 0) :
    ¬ IsLpSNECAt μ r (sparsityFunctional μ 0) uBar := by
  intro hSNEC
  let u := (Lp.aestronglyMeasurable uBar).mk uBar
  have hu_ae : uBar =ᵐ[μ] u := (Lp.aestronglyMeasurable uBar).ae_eq_mk
  have hu_m : Measurable u := (Lp.aestronglyMeasurable uBar).stronglyMeasurable_mk.measurable
  have hu_pos : 0 < μ {x | u x ≠ 0} := by
    refine pos_iff_ne_zero.2 fun hnull ↦ hu (Lp.ext ?_)
    filter_upwards [hu_ae, Lp.coeFn_zero ℝ s μ, measure_eq_zero_iff_ae_notMem.1 hnull]
      with x hux h0x hnot
    rw [h0x, Pi.zero_apply, hux]; by_contra hne; exact hnot hne
  have hcov : {x | u x ≠ 0} ⊆ ⋃ n : ℕ, {x | 1 / ((n : ℝ) + 1) ≤ |u x|} := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) (abs_pos.2 hx)
    exact mem_iUnion.2 ⟨n, hn.le⟩
  have hex_n : ∃ n : ℕ, 0 < μ {x | 1 / ((n : ℝ) + 1) ≤ |u x|} := by
    by_contra hall; push Not at hall
    have hnull : ∀ n : ℕ, μ {x | 1 / ((n : ℝ) + 1) ≤ |u x|} = 0 :=
      fun n ↦ nonpos_iff_eq_zero.1 (hall n)
    exact hu_pos.ne' (measure_mono_null hcov (measure_iUnion_null hnull))
  obtain ⟨n, hn_pos⟩ := hex_n
  let α : ℝ := 1 / ((n : ℝ) + 1)
  have hα : 0 < α := by positivity
  let S₀ : Set Ω := {x | α ≤ |u x|}
  have hS₀_m : MeasurableSet S₀ :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp hu_m)
  obtain ⟨Ω', hΩ'_m, hΩ'_sub_S₀, hΩ'_pos, hΩ'_lim⟩ :=
    exists_subset_measureReal_pos_and_measure_tendsto_zero hS₀_m hn_pos
  let Ωk : ℕ → Set Ω := fun k ↦ {x | α / ((k : ℝ) + 1) ≤ |u x|}
  have hΩk_m : ∀ k, MeasurableSet (Ωk k) := fun k ↦
    measurableSet_le measurable_const (continuous_abs.measurable.comp hu_m)
  let E : ℕ → Set Ω := fun k ↦ Ωk k \ Ω' k
  have hE_m : ∀ k, MeasurableSet (E k) := fun k ↦ (hΩk_m k).diff (hΩ'_m k)
  have hbdd : ∀ k, ∃ δ > 0, ∀ x ∈ E k, δ ≤ |u x| := fun k ↦
    ⟨α / ((k : ℝ) + 1), by positivity, fun _ hx ↦ hx.1⟩
  have hdiff : Tendsto (fun k ↦ μ ({x | uBar x ≠ 0} \ E k)) atTop (𝓝 0) := by
    have hc_mul : Tendsto (fun k : ℕ ↦ α * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := α)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hc_lim : Tendsto (fun k : ℕ ↦ α / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      hc_mul.congr fun k ↦ mul_one_div α _
    have h1_raw := tendsto_measure_ne_zero_sdiff_abs_ge uBar hc_lim
    have h1 : Tendsto (fun k ↦ μ ({x | uBar x ≠ 0} \ Ωk k)) atTop (𝓝 0) := by
      refine h1_raw.congr fun k ↦ measure_congr ?_
      filter_upwards [hu_ae] with x hx
      simp [Ωk, hx]
    have hsum : Tendsto (fun k ↦ μ ({x | uBar x ≠ 0} \ Ωk k) + μ (Ω' k)) atTop (𝓝 0) := by
      simpa only [add_zero] using h1.add hΩ'_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
      fun k ↦ ?_
    have hsub : {x | uBar x ≠ 0} \ E k ⊆ ({x | uBar x ≠ 0} \ Ωk k) ∪ Ω' k := fun x hx ↦ by
      by_cases hx_in : x ∈ Ω' k
      · exact Or.inr hx_in
      · exact Or.inl ⟨hx.1, fun hxΩ ↦ hx.2 ⟨hxΩ, hx_in⟩⟩
    exact (measure_mono hsub).trans (measure_union_le _ _)
  obtain ⟨uSeq, hu_lim, hq_lim, _, hsubdiff⟩ :=
    exists_truncation_seq_sparsityFunctional_zero (r := r) hs hs_top hu_ae hE_m hbdd hdiff
  obtain ⟨ζ, hζ_norm, hζ_weak, hζ_not_mem⟩ :=
    exists_unit_norm_weak_null_indicator_seq (r := r) hs hs_top hΩ'_m hΩ'_pos hΩ'_lim
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let ηSeq : ℕ → Lp ℝ r μ := fun k ↦ ((k : ℝ) + 1) • ζ k
  have ht_smul : ∀ k, t k • ηSeq k = ζ k := fun k ↦ by
    dsimp only [t, ηSeq]
    rw [smul_smul, one_div_mul_cancel (by positivity : ((k : ℝ) + 1) ≠ 0), one_smul]
  have hmem : ∀ k, ηSeq k ∈ lpFrechetSubdiff μ r (sparsityFunctional μ 0) (uSeq k) := fun k ↦ by
    refine hsubdiff k (ηSeq k) ?_
    filter_upwards [hζ_not_mem k, Lp.coeFn_smul ((k : ℝ) + 1) (ζ k)] with x hnot hsmul hxE
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hnot hxE.2, mul_zero]
  have hstrong := isLpSNECAt_iff.1 hSNEC uSeq t ηSeq (fun k ↦ by dsimp [t]; positivity)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) hu_lim hq_lim
    (hζ_weak.congr fun k ↦ (ht_smul k).symm) hmem
  have hnorm0 : Tendsto (fun k ↦ ‖ζ k‖) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.1 hstrong).congr fun k ↦ congrArg norm (ht_smul k)
  have h10 : (1 : ℝ) = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hζ_norm k).symm) hnorm0
  exact one_ne_zero h10

/-- On a nonzero atomless finite measure space with `1 < s < ∞` and Hölder conjugate `r`,
`sparsityFunctional μ 0` violates `IsLpSNECAt` at every `uBar : Lp ℝ s μ`. -/
theorem not_isLpSNECAt_sparsityFunctional_zero {μ : Measure Ω}
    [IsFiniteMeasure μ] [IsAtomless μ] [NeZero μ] {s r : ℝ≥0∞} [Fact (1 ≤ s)] (hs : 1 < s)
    (hs_top : s ≠ ∞) [Fact (1 ≤ r)] [r.HolderConjugate s] (uBar : Lp ℝ s μ) :
    ¬ IsLpSNECAt μ r (sparsityFunctional μ 0) uBar := by
  by_cases hu : uBar = 0
  · subst hu
    intro hSNEC
    have huniv_pos : 0 < μ Set.univ := pos_iff_ne_zero.2 (Measure.measure_univ_ne_zero.2
      (NeZero.ne μ))
    obtain ⟨Ω', hΩ'_m, _, hΩ'_pos, hΩ'_lim⟩ :=
      exists_subset_measureReal_pos_and_measure_tendsto_zero MeasurableSet.univ huniv_pos
    obtain ⟨ζ, hζ_norm, hζ_weak, _⟩ :=
      exists_unit_norm_weak_null_indicator_seq (r := r) hs hs_top hΩ'_m hΩ'_pos hΩ'_lim
    let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    let ηSeq : ℕ → Lp ℝ r μ := fun k ↦ ((k : ℝ) + 1) • ζ k
    have ht_smul : ∀ k, t k • ηSeq k = ζ k := fun k ↦ by
      dsimp only [t, ηSeq]
      rw [smul_smul, one_div_mul_cancel (by positivity : ((k : ℝ) + 1) ≠ 0), one_smul]
    have hmem : ∀ k, ηSeq k ∈ lpFrechetSubdiff μ r (sparsityFunctional μ 0) (0 : Lp ℝ s μ) :=
      fun k ↦ by
        rw [lpFrechetSubdiff_sparsityFunctional_zero hs hs_top (0 : Lp ℝ s μ),
          ite_eq_left isSlowlyDecreasing_zero]
        exact (Lp.coeFn_zero ℝ s μ).mono fun _ h0 hne ↦ False.elim (hne h0)
    have hstrong := isLpSNECAt_iff.1 hSNEC (fun _ ↦ 0) t ηSeq (fun k ↦ by dsimp [t]; positivity)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) tendsto_const_nhds tendsto_const_nhds
      (hζ_weak.congr fun k ↦ (ht_smul k).symm) hmem
    have hnorm0 : Tendsto (fun k ↦ ‖ζ k‖) atTop (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero.1 hstrong).congr fun k ↦ congrArg norm (ht_smul k)
    exact one_ne_zero
      (tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hζ_norm k).symm) hnorm0)
  · exact not_isLpSNECAt_sparsityFunctional_zero_of_ne_zero hs hs_top hu

/-- On a nonzero atomless finite measure space, `sparsityFunctional μ 0` is nowhere locally
Lipschitz on `Lp ℝ s μ` for every `1 < s < ∞`. -/
theorem not_isLocallyLipschitzAt_sparsityFunctional_zero {μ : Measure Ω}
    [IsFiniteMeasure μ] [IsAtomless μ] [NeZero μ] {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (hs : 1 < s) (hs_top : s ≠ ∞) (uBar : Lp ℝ s μ) :
    ¬ VariationalAnalysis.IsLocallyLipschitzAt (sparsityFunctional μ 0) uBar := by
  let r : ℝ≥0∞ := s.conjExponent
  have : r.HolderConjugate s := (ENNReal.HolderConjugate.conjExponent hs.le).symm
  have : Fact (1 ≤ r) := ⟨ENNReal.HolderConjugate.one_le r s⟩
  rw [isLocallyLipschitzAt_sparsityFunctional_iff (r := r) hs hs_top le_rfl zero_lt_one uBar]
  rintro ⟨hsing, hSNEC⟩
  by_cases hzero : μ {x | uBar x = 0} = 0
  · have hu_ne : uBar ≠ 0 := fun hu0 ↦ by
      subst hu0
      have huniv : μ Set.univ = 0 := by
        refine (measure_congr ?_).trans hzero
        exact (Lp.coeFn_zero ℝ s μ).mono fun x hx ↦ ⟨fun _ ↦ hx, fun _ ↦ trivial⟩
      exact NeZero.ne μ (Measure.measure_univ_eq_zero.1 huniv)
    exact not_isLpSNECAt_sparsityFunctional_zero_of_ne_zero hs hs_top hu_ne hSNEC
  · exact hzero ((lpSingularSubdiff_sparsityFunctional_zero_eq_singleton_zero_iff hs hs_top uBar).1
      hsing)

end Lipschitzness

/-! ### 4. Hypothesis-Sharpness Witnesses -/

section SharpnessWitnesses

/-- Sharpness of `[IsAtomless μ]` in `not_isLocallyLipschitzAt_sparsityFunctional_zero`: on the
purely atomic probability measure `Measure.dirac (0 : ℝ)`, `sparsityFunctional` at `p = 0` is
locally constant (`= 1`) and hence locally Lipschitz at every nonzero `uBar : Lp ℝ s μ`. -/
theorem isLocallyLipschitzAt_sparsityFunctional_zero_dirac_of_ne_zero {s : ℝ≥0∞} [Fact (1 ≤ s)]
    {uBar : Lp ℝ s (Measure.dirac (0 : ℝ))} (hu : uBar ≠ 0) :
    VariationalAnalysis.IsLocallyLipschitzAt
      (sparsityFunctional (Measure.dirac (0 : ℝ)) 0) uBar := by
  let μ := Measure.dirac (0 : ℝ)
  have hval : ∀ u : Lp ℝ s μ, u ≠ 0 → sparsityFunctional μ 0 u = 1 := fun u hu_ne ↦ by
    rw [sparsityFunctional_zero_eq_measureReal]
    let f := (Lp.aestronglyMeasurable u).mk u
    have hf_ae : u =ᵐ[μ] f := (Lp.aestronglyMeasurable u).ae_eq_mk
    have hf_m : MeasurableSet {x : ℝ | f x ≠ 0} :=
      (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.measurable (measurableSet_singleton 0).compl
    have hf0 : f 0 ≠ 0 := fun h0 ↦ hu_ne (Lp.ext <| by
      have hae0 : ∀ᵐ x ∂μ, x = (0 : ℝ) := (ae_dirac_iff (measurableSet_singleton (0 : ℝ))).2 rfl
      filter_upwards [hf_ae, Lp.coeFn_zero ℝ s μ, hae0] with x hfx h0x hx0
      rw [h0x, Pi.zero_apply, hfx, hx0, h0])
    have hcongr : ({x : ℝ | u x ≠ 0} : Set ℝ) =ᵐ[μ] {x : ℝ | f x ≠ 0} :=
      hf_ae.mono fun x hx ↦ by simp [hx]
    rw [measureReal_congr hcongr, measureReal_def, Measure.dirac_apply' 0 hf_m,
      Set.indicator_of_mem hf0, Pi.one_apply, ENNReal.toReal_one]
  refine (VariationalAnalysis.IsLocallyLipschitzWithAt.isLocallyLipschitzAt (K := 0) ?_)
  rw [VariationalAnalysis.isLocallyLipschitzWithAt_iff]
  refine ⟨le_rfl, Metric.ball uBar ‖uBar‖, Metric.ball_mem_nhds uBar (norm_pos_iff.2 hu),
    fun y hy z hz ↦ ?_⟩
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    rw [Metric.mem_ball, hy0, dist_zero_left] at hy; exact lt_irrefl _ hy
  have hz_ne : z ≠ 0 := fun hz0 ↦ by
    rw [Metric.mem_ball, hz0, dist_zero_left] at hz; exact lt_irrefl _ hz
  rw [hval y hy_ne, hval z hz_ne, sub_self, abs_zero, zero_mul]

/-- Sharpness of `[NeZero μ]` in `not_isLocallyLipschitzAt_sparsityFunctional_zero`: on the zero
measure `0 : Measure ℝ` (which is finite and atomless), `sparsityFunctional` at `p = 0` is
identically `0` and hence locally Lipschitz everywhere. -/
theorem isLocallyLipschitzAt_sparsityFunctional_zero_zero_measure {s : ℝ≥0∞} [Fact (1 ≤ s)]
    (uBar : Lp ℝ s (0 : Measure ℝ)) :
    VariationalAnalysis.IsLocallyLipschitzAt
      (sparsityFunctional (0 : Measure ℝ) 0) uBar := by
  refine VariationalAnalysis.IsLocallyLipschitzWithAt.isLocallyLipschitzAt (K := 0) ?_
  rw [VariationalAnalysis.isLocallyLipschitzWithAt_iff]
  exact ⟨le_rfl, Set.univ, Filter.univ_mem, fun y _ z _ ↦ by simp⟩

end SharpnessWitnesses

end Papers.arxiv_2107_09340
