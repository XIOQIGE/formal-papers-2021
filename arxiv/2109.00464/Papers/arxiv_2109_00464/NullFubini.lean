

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudio Heinrich-Mertsching, Tobias
   Fissler, "Is the mode elicitable relative to unimodal distributions?", arXiv:2109.00464v2,
   https://arxiv.org/abs/2109.00464v2, DOI: https://doi.org/10.1093/biomet/asab065. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fubini's Theorem for Null Sets on `ℝ × ℝ` and Non-Measurable Counterexamples

Repaired Fubini characterization of Lebesgue null sets on `ℝ × ℝ` via `x`-sections and
`y`-sections under null measurability (and Borel measurability), together with compiling
disproofs under standard Lean axioms of the two defects in the source paper's statement and
section notation.

## Main declarations

- `Papers.arxiv_2109_00464.null_prod_iff_ae_section_null_of_nullMeasurableSet`: repaired Fubini
  null-set equivalence for null measurable subsets of `ℝ × ℝ` using vertical `x`-sections
  `Prod.mk x ⁻¹' A`.
- `Papers.arxiv_2109_00464.null_prod_iff_ae_section_null_of_measurableSet`: Borel/measurable
  specialization.
- `Papers.arxiv_2109_00464.null_prod_iff_ae_ySection_null_of_nullMeasurableSet`,
  `Papers.arxiv_2109_00464.null_prod_iff_ae_ySection_null_of_measurableSet`,
  `Papers.arxiv_2109_00464.ae_ySection_null_of_prod_null`: symmetric horizontal `y`-section
  variants via `Prod.swap`.
- `Papers.arxiv_2109_00464.shadowedSection`,
  `Papers.arxiv_2109_00464.erratum_shadowedSection_counterexample`: disproof of the paper's shadowed
  `x`-section notation `{y | ∃ x, (x, y) ∈ A}` on the diagonal.
- `Papers.arxiv_2109_00464.exists_nonNull_all_xSections_subsingleton`,
  `Papers.arxiv_2109_00464.erratum_fubini_null_false_without_measurability`: construction (under
  standard Lean axioms) of a set `A ⊆ ℝ × ℝ` all of whose `x`-sections are subsingletons (hence
  Lebesgue null) yet `(volume.prod volume) A ≠ 0`, refuting the unmeasurable Fubini null-set
  equivalence under standard Lean axioms.

## Source correspondence

From `paper_arxiv_v2.tex`:

- Line 244 (Note 1a, shadowed `x`-section definition): `Papers.arxiv_2109_00464.shadowedSection`,
  `Papers.arxiv_2109_00464.erratum_shadowedSection_counterexample`.
- Theorem 3, lines 245--252 (Note 1b, missing measurability hypothesis, and repaired Fubini null-set
  theorem used in Lemma 4, lines 285--306):
  `Papers.arxiv_2109_00464.null_prod_iff_ae_section_null_of_nullMeasurableSet`,
  `Papers.arxiv_2109_00464.null_prod_iff_ae_section_null_of_measurableSet`,
  `Papers.arxiv_2109_00464.null_prod_iff_ae_ySection_null_of_nullMeasurableSet`,
  `Papers.arxiv_2109_00464.null_prod_iff_ae_ySection_null_of_measurableSet`,
  `Papers.arxiv_2109_00464.ae_ySection_null_of_prod_null`,
  `Papers.arxiv_2109_00464.erratum_fubini_null_false_without_measurability`.

## Formalization notes

See `README.md#formalization-notes` for full 4-point documentation of Note 1a (line 244 shadowed
`x`-section variable `∃ x`) and Note 1b (Theorem 3, lines 245--252 missing null measurability /
measurability hypothesis on `A`).
-/

public section

open Cardinal ENNReal MeasureTheory Order Set

namespace Papers.arxiv_2109_00464

section RepairedFubini

/-- **Repaired Fubini theorem for null sets (`x`-sections, null-measurable)**: if `A ⊆ ℝ × ℝ` is
null measurable with respect to `volume.prod volume`, then `A` is a product null set if and only if
the vertical `x`-section `{y : ℝ | (x, y) ∈ A}` has Lebesgue measure zero for Lebesgue almost all
`x : ℝ`. -/
theorem null_prod_iff_ae_section_null_of_nullMeasurableSet {A : Set (ℝ × ℝ)}
    (hA : NullMeasurableSet A (volume.prod volume)) :
    (volume.prod volume) A = 0 ↔ ∀ᵐ x ∂volume, volume (Prod.mk x ⁻¹' A) = 0 := by
  constructor
  · intro h
    simpa only [Filter.EventuallyEq, Pi.zero_apply] using Measure.measure_ae_null_of_prod_null h
  · intro h
    obtain ⟨T, hTm, hAT⟩ := hA
    have hT_eq : (volume.prod volume) A = (volume.prod volume) T := measure_congr hAT
    rw [hT_eq, Measure.measure_prod_null hTm]
    have hae : ∀ᵐ x ∂volume, Prod.mk x ⁻¹' A =ᵐ[volume] Prod.mk x ⁻¹' T := by
      have hp : ∀ᵐ z ∂volume.prod volume, z ∈ A ↔ z ∈ T :=
        Filter.eventuallyEqSet_iff.mp hAT
      filter_upwards [Measure.ae_ae_of_ae_prod hp] with x hx
      exact Filter.eventuallyEqSet_iff.mpr hx
    filter_upwards [h, hae] with x hx hsec
    change volume (Prod.mk x ⁻¹' T) = 0
    rw [← measure_congr hsec]
    exact hx

/-- **Repaired Fubini theorem for null sets (`x`-sections, measurable)**: if `A ⊆ ℝ × ℝ` is
measurable, then `A` is a product null set if and only if the vertical `x`-section
`{y : ℝ | (x, y) ∈ A}` has Lebesgue measure zero for Lebesgue almost all `x : ℝ`. -/
theorem null_prod_iff_ae_section_null_of_measurableSet {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    (volume.prod volume) A = 0 ↔ ∀ᵐ x ∂volume, volume (Prod.mk x ⁻¹' A) = 0 :=
  null_prod_iff_ae_section_null_of_nullMeasurableSet hA.nullMeasurableSet

/-- **Repaired Fubini theorem for null sets (`y`-sections, null-measurable)**: if `A ⊆ ℝ × ℝ` is
null measurable with respect to `volume.prod volume`, then `A` is a product null set if and only if
the horizontal `y`-section `{x : ℝ | (x, y) ∈ A}` has Lebesgue measure zero for Lebesgue almost all
`y : ℝ`. -/
theorem null_prod_iff_ae_ySection_null_of_nullMeasurableSet {A : Set (ℝ × ℝ)}
    (hA : NullMeasurableSet A (volume.prod volume)) :
    (volume.prod volume) A = 0 ↔
      ∀ᵐ y ∂volume, volume ((fun x : ℝ ↦ (x, y)) ⁻¹' A) = 0 := by
  let B : Set (ℝ × ℝ) := Prod.swap ⁻¹' A
  have hmp : MeasurePreserving Prod.swap
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) (volume.prod volume) :=
    Measure.measurePreserving_swap
  have hB : NullMeasurableSet B (volume.prod volume) := hA.preimage hmp.quasiMeasurePreserving
  have hvol : (volume.prod volume) B = (volume.prod volume) A := hmp.measure_preimage hA
  rw [← hvol, null_prod_iff_ae_section_null_of_nullMeasurableSet hB]
  rfl

/-- **Repaired Fubini theorem for null sets (`y`-sections, measurable)**: if `A ⊆ ℝ × ℝ` is
measurable, then `A` is a product null set if and only if the horizontal `y`-section
`{x : ℝ | (x, y) ∈ A}` has Lebesgue measure zero for Lebesgue almost all `y : ℝ`. -/
theorem null_prod_iff_ae_ySection_null_of_measurableSet {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    (volume.prod volume) A = 0 ↔
      ∀ᵐ y ∂volume, volume ((fun x : ℝ ↦ (x, y)) ⁻¹' A) = 0 :=
  null_prod_iff_ae_ySection_null_of_nullMeasurableSet hA.nullMeasurableSet

/-- Unconditional forward Fubini implication for `y`-sections: every product-null subset of
`ℝ × ℝ` has Lebesgue null horizontal `y`-sections for almost all `y : ℝ`. -/
theorem ae_ySection_null_of_prod_null {A : Set (ℝ × ℝ)} (hA : (volume.prod volume) A = 0) :
    ∀ᵐ y ∂volume, volume ((fun x : ℝ ↦ (x, y)) ⁻¹' A) = 0 :=
  (null_prod_iff_ae_ySection_null_of_nullMeasurableSet (.of_null hA)).mp hA

end RepairedFubini

section Erratum1a

/-- Literal reading of the shadowed section formula in the source text:
`{y : ℝ | ∃ x : ℝ, (x, y) ∈ A}`, where the parameter `x` is shadowed by an inner existential
quantifier and collapses to `Prod.snd '' A`. -/
@[expose] def shadowedSection (A : Set (ℝ × ℝ)) (_x : ℝ) : Set ℝ :=
  {y : ℝ | ∃ x' : ℝ, (x', y) ∈ A}

theorem shadowedSection_def (A : Set (ℝ × ℝ)) (x : ℝ) :
    shadowedSection A x = {y : ℝ | ∃ x' : ℝ, (x', y) ∈ A} :=
  rfl

@[simp, grind =]
theorem shadowedSection_eq_snd_image (A : Set (ℝ × ℝ)) (x : ℝ) :
    shadowedSection A x = Prod.snd '' A := by
  ext y
  simp [shadowedSection]

/-- **Note 1a disproof**: on the diagonal `A = {(x, y) ∈ ℝ × ℝ | x = y}`, `A` is measurable and
product-null, every genuine vertical fiber `Prod.mk x ⁻¹' A = {x}` is null, yet
`shadowedSection A x = Set.univ` has infinite Lebesgue measure for every `x : ℝ`. -/
theorem erratum_shadowedSection_counterexample :
    let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = p.2}
    MeasurableSet A ∧ (volume.prod volume) A = 0 ∧
      (∀ x : ℝ, shadowedSection A x = Set.univ ∧ volume (shadowedSection A x) ≠ 0) ∧
      (∀ x : ℝ, Prod.mk x ⁻¹' A = {x} ∧ volume (Prod.mk x ⁻¹' A) = 0) := by
  intro A
  have hmeas : MeasurableSet A := measurableSet_eq_fun measurable_fst measurable_snd
  have hfib : ∀ x : ℝ, Prod.mk x ⁻¹' A = {x} ∧ volume (Prod.mk x ⁻¹' A) = 0 := fun x ↦ by
    have hpre : Prod.mk x ⁻¹' A = {x} := by
      ext y
      simp [A, eq_comm]
    exact ⟨hpre, by rw [hpre, Real.volume_singleton]⟩
  have hnull : (volume.prod volume) A = 0 :=
    (null_prod_iff_ae_section_null_of_measurableSet hmeas).mpr
      (ae_of_all _ fun x ↦ (hfib x).2)
  have hshad : ∀ x : ℝ, shadowedSection A x = Set.univ ∧ volume (shadowedSection A x) ≠ 0 := by
    intro x
    have hs : shadowedSection A x = Set.univ := by
      ext y
      simp [shadowedSection, A]
    refine ⟨hs, ?_⟩
    rw [hs, Real.volume_univ]
    exact ENNReal.top_ne_zero
  exact ⟨hmeas, hnull, hshad, hfib⟩

end Erratum1a

section Erratum1b

private structure NullBorelBox where
  val : Set (ℝ × ℝ)
  meas : MeasurableSet val
  null : (volume.prod volume) val = 0

private lemma continuum_le_card_compl_of_measure_zero {S : Set ℝ} (hS : volume S = 0) :
    𝔠 ≤ #↥(Sᶜ) := by
  obtain ⟨M, hSM, hM_meas, hM_null⟩ := exists_measurable_superset_of_null hS
  let T : Set ℝ := Icc 0 1 ∩ Mᶜ
  have hT_meas : MeasurableSet T := measurableSet_Icc.inter hM_meas.compl
  have hT_sub : T ⊆ Sᶜ := fun x hx hxS ↦ hx.2 (hSM hxS)
  have hT_ne_top : volume T ≠ ∞ :=
    ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_left)
  have hT_vol : volume T = 1 := by
    have hsub : Icc (0 : ℝ) 1 ∩ M ⊆ Icc 0 1 := inter_subset_left
    have hnull_m : volume (Icc (0 : ℝ) 1 ∩ M) = 0 :=
      measure_mono_null inter_subset_right hM_null
    have hT_eq : T = Icc 0 1 \ (Icc 0 1 ∩ M) := by
      ext x
      simp [T]
    rw [hT_eq, measure_sdiff hsub (measurableSet_Icc.inter hM_meas).nullMeasurableSet
      (by simp [hnull_m]), hnull_m, tsub_zero, Real.volume_Icc]
    norm_num
  obtain ⟨K, hKT, hK_comp, hK_pos⟩ :=
    hT_meas.exists_lt_isCompact_of_ne_top hT_ne_top (by simp [hT_vol] : (0 : ℝ≥0∞) < volume T)
  have hK_lt_top : volume K ≠ ∞ :=
    ne_top_of_le_ne_top hT_ne_top (measure_mono hKT)
  let g : ℝ → ℝ := K.indicator (fun _ ↦ (1 : ℝ))
  let F : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..t, g x
  have hg_int_global : Integrable g volume :=
    (integrableOn_const (hs := hK_lt_top)).integrable_indicator hK_comp.measurableSet
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b ↦
    hg_int_global.intervalIntegrable
  have hF_cont : ContinuousOn F (Icc 0 1) := by
    simpa [F, uIcc_of_le zero_le_one] using
      intervalIntegral.continuousOn_primitive_interval' (hg_int 0 1) left_mem_uIcc
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hF1 : F 1 = volume.real K := by
    rw [show F 1 = ∫ x in Ioc (0 : ℝ) 1, g x ∂volume from
      intervalIntegral.integral_of_le zero_le_one]
    dsimp [g]
    rw [setIntegral_indicator hK_comp.measurableSet]
    have hae : (Ioc (0 : ℝ) 1 ∩ K : Set ℝ) =ᵐ[volume] K := by
      rw [Filter.eventuallyEqSet_iff]
      have hx0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 :=
        ae_iff.mpr (by simp)
      filter_upwards [hx0] with x hx0
      simp only [mem_inter_iff, mem_Ioc]
      constructor
      · exact fun h ↦ h.2
      · intro hxK
        have hIcc : x ∈ Icc (0 : ℝ) 1 := (hKT hxK).1
        exact ⟨⟨lt_of_le_of_ne hIcc.1 (Ne.symm hx0), hIcc.2⟩, hxK⟩
    rw [setIntegral_congr_set hae, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  have hF1_pos : 0 < F 1 := by
    rw [hF1, measureReal_def]
    exact ENNReal.toReal_pos hK_pos.ne' hK_lt_top
  have hIVT : Icc (0 : ℝ) (F 1) ⊆ F '' Icc 0 1 := by
    simpa [hF0] using intermediate_value_Icc zero_le_one hF_cont
  have hKC_range : F '' Kᶜ ⊆ Set.range (fun q : ℚ ↦ F q) := by
    rintro _ ⟨u, huK, rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hK_comp.isClosed.isOpen_compl u huK
    obtain ⟨q, hqu_lt, hq_lt⟩ := exists_rat_btwn (sub_lt_self u hε)
    have hIoc_ball : Ioc (q : ℝ) u ⊆ Metric.ball u ε := fun x hx ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2)]
      linarith [hx.1]
    have hint_qu : ∫ x in (q : ℝ)..u, g x = 0 := by
      rw [intervalIntegral.integral_of_le hq_lt.le]
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      exact indicator_of_notMem (hball (hIoc_ball hx)) _
    have hsub_eq : F u - F q = ∫ x in (q : ℝ)..u, g x := by
      dsimp [F]
      exact intervalIntegral.integral_interval_sub_left (hg_int 0 u) (hg_int 0 q)
    rw [hint_qu, sub_eq_zero] at hsub_eq
    exact ⟨q, hsub_eq.symm⟩
  have hcover : Icc (0 : ℝ) (F 1) ⊆ F '' K ∪ F '' Kᶜ := by
    intro y hy
    obtain ⟨t, _, rfl⟩ := hIVT hy
    by_cases ht : t ∈ K
    · exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr ⟨t, ht, rfl⟩
  have hle_sum : 𝔠 ≤ #↥K + ℵ₀ := by
    calc
      𝔠 = #↥(Icc (0 : ℝ) (F 1)) := (Cardinal.mk_Icc_real hF1_pos).symm
      _ ≤ #↥(F '' K ∪ F '' Kᶜ) := Cardinal.mk_le_mk_of_subset hcover
      _ ≤ #↥(F '' K) + #↥(F '' Kᶜ) := Cardinal.mk_union_le _ _
      _ ≤ #↥K + #↥(Set.range (fun q : ℚ ↦ F q)) :=
        add_le_add Cardinal.mk_image_le (Cardinal.mk_le_mk_of_subset hKC_range)
      _ ≤ #↥K + ℵ₀ :=
        add_le_add_right ((Cardinal.mk_range_le.trans (by simp : (#ℚ : Cardinal) ≤ ℵ₀))) _
  have hK_continuum : 𝔠 ≤ #↥K := by
    by_contra! hK_lt
    have hlt := Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hK_lt
      Cardinal.aleph0_lt_continuum
    exact hlt.not_ge hle_sum
  exact hK_continuum.trans (Cardinal.mk_le_mk_of_subset (hKT.trans hT_sub))

private lemma cardinal_measurableSet_prod_real_le_continuum :
    #{N : Set (ℝ × ℝ) | MeasurableSet N} ≤ 𝔠 := by
  have hgen : (inferInstance : MeasurableSpace (ℝ × ℝ)) =
      MeasurableSpace.generateFrom (TopologicalSpace.countableBasis (ℝ × ℝ)) :=
    (@BorelSpace.measurable_eq (ℝ × ℝ) _ inferInstance inferInstance).trans
      (borel_eq_generateFrom_of_subbasis (TopologicalSpace.eq_generateFrom_countableBasis (ℝ × ℝ)))
  have hcard : #(TopologicalSpace.countableBasis (ℝ × ℝ)) ≤ 𝔠 :=
    (TopologicalSpace.countable_countableBasis (ℝ × ℝ)).le_aleph0.trans
      Cardinal.aleph0_le_continuum
  have hset := congrArg
    (fun m : MeasurableSpace (ℝ × ℝ) ↦ {N : Set (ℝ × ℝ) | @MeasurableSet (ℝ × ℝ) m N}) hgen
  change #↥{N : Set (ℝ × ℝ) | @MeasurableSet (ℝ × ℝ) inferInstance N} ≤ 𝔠
  rw [hset]
  exact MeasurableSpace.cardinal_measurableSet_le_continuum hcard

private lemma exists_nonNull_all_xSections_subsingleton_aux
    {ι : Type} [LinearOrder ι] [WellFoundedLT ι]
    (hord : Cardinal.ord #ι = Ordinal.type ((· < ·) : ι → ι → Prop))
    (hcard : #ι ≤ 𝔠) (box : ι → Set (ℝ × ℝ))
    (hmeas : ∀ i, MeasurableSet (box i)) (hnull : ∀ i, (volume.prod volume) (box i) = 0)
    (hsurj : ∀ N : Set (ℝ × ℝ), MeasurableSet N → (volume.prod volume) N = 0 → ∃ i, box i = N) :
    ∃ A : Set (ℝ × ℝ), (∀ x : ℝ, (Prod.mk x ⁻¹' A).Subsingleton) ∧
      (volume.prod volume) A ≠ 0 := by
  have hstep_exists : ∀ (α : ι) (g : ∀ β : ι, β < α → ℝ × ℝ),
      ∃ p : ℝ × ℝ,
        p.1 ∉ Set.range (fun β : Iio α ↦ (g β.1 β.2).1) ∧ p ∉ box α := by
    intro α g
    let prevX : Set ℝ := Set.range (fun β : Iio α ↦ (g β.1 β.2).1)
    have hIio : #↥(Iio α) < #ι := Cardinal.mk_Iio_lt α hord
    have hprev_lt : #prevX < 𝔠 :=
      Cardinal.mk_range_le.trans_lt (hIio.trans_le hcard)
    let Bad : Set ℝ := {x : ℝ | volume (Prod.mk x ⁻¹' box α) ≠ 0}
    have hBad_null : volume Bad = 0 := by
      rw [← ae_iff]
      simpa only [Bad, Filter.EventuallyEq, Pi.zero_apply] using
        (Measure.measure_prod_null (hmeas α)).mp (hnull α)
    have hBadC : 𝔠 ≤ #↥(Badᶜ) := continuum_le_card_compl_of_measure_zero hBad_null
    have hdiff_ne : (Badᶜ \ prevX).Nonempty := by
      by_contra h_empty
      rw [not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_empty
      exact hprev_lt.not_ge (hBadC.trans (Cardinal.mk_le_mk_of_subset h_empty))
    obtain ⟨x, hx_badC, hx_prev⟩ := hdiff_ne
    have hx_null : volume (Prod.mk x ⁻¹' box α) = 0 := not_ne_iff.mp hx_badC
    have hy_ne : ((Prod.mk x ⁻¹' box α)ᶜ).Nonempty := by
      by_contra h_empty
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h_empty
      have htop : volume (Prod.mk x ⁻¹' box α) = ⊤ := by rw [h_empty, Real.volume_univ]
      rw [hx_null] at htop
      exact ENNReal.zero_ne_top htop
    obtain ⟨y, hy⟩ := hy_ne
    exact ⟨(x, y), hx_prev, hy⟩
  let step : (α : ι) → (∀ β : ι, β < α → ℝ × ℝ) → ℝ × ℝ :=
    fun α g ↦ Classical.choose (hstep_exists α g)
  let f : ι → ℝ × ℝ := WellFoundedLT.fix step
  have hf_spec : ∀ α : ι,
      (f α).1 ∉ Set.range (fun β : Iio α ↦ (f β.1).1) ∧ f α ∉ box α := fun α ↦ by
    have hfix : f α = step α (fun β _ ↦ f β) := WellFoundedLT.fix_eq step α
    rw [hfix]
    exact Classical.choose_spec (hstep_exists α (fun β _ ↦ f β))
  have hf_fst_inj : ∀ α β : ι, (f α).1 = (f β).1 → α = β := by
    intro α β heq
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · exfalso
      exact (hf_spec β).1 ⟨⟨α, hlt⟩, heq⟩
    · rfl
    · exfalso
      exact (hf_spec α).1 ⟨⟨β, hgt⟩, heq.symm⟩
  let A : Set (ℝ × ℝ) := Set.range f
  refine ⟨A, fun x y₁ hy₁ y₂ hy₂ ↦ ?_, ?_⟩
  · obtain ⟨α₁, hα₁⟩ := hy₁
    obtain ⟨α₂, hα₂⟩ := hy₂
    have hfst : (f α₁).1 = (f α₂).1 := by
      have h1 : (f α₁).1 = x := by simp [hα₁]
      have h2 : (f α₂).1 = x := by simp [hα₂]
      exact h1.trans h2.symm
    obtain rfl := hf_fst_inj α₁ α₂ hfst
    have hy1_eq : (f α₁).2 = y₁ := by simp [hα₁]
    have hy2_eq : (f α₁).2 = y₂ := by simp [hα₂]
    exact hy1_eq.symm.trans hy2_eq
  · intro hA_null
    obtain ⟨N, hAN, hNm, hNn⟩ := exists_measurable_superset_of_null hA_null
    obtain ⟨α, rfl⟩ := hsurj N hNm hNn
    exact (hf_spec α).2 (hAN ⟨α, rfl⟩)

/-- Under standard Lean axioms (without CH or Martin's axiom), there exists a non-null subset
`A ⊆ ℝ × ℝ` all of whose vertical `x`-sections `Prod.mk x ⁻¹' A` are subsingletons (hence
Lebesgue null). -/
theorem exists_nonNull_all_xSections_subsingleton :
    ∃ A : Set (ℝ × ℝ), (∀ x : ℝ, (Prod.mk x ⁻¹' A).Subsingleton) ∧
      (volume.prod volume) A ≠ 0 := by
  have hNull_card : #NullBorelBox ≤ 𝔠 := by
    have hinj : Function.Injective (fun α : NullBorelBox ↦
        (⟨α.val, α.meas⟩ : {N : Set (ℝ × ℝ) // MeasurableSet N})) := by
      rintro ⟨v₁, m₁, n₁⟩ ⟨v₂, m₂, n₂⟩ h
      cases Subtype.mk.inj h
      rfl
    exact (Cardinal.mk_le_of_injective hinj).trans
      cardinal_measurableSet_prod_real_le_continuum
  obtain ⟨lin, wf, hord⟩ := Cardinal.exists_ord_eq_type_lt NullBorelBox
  exact @exists_nonNull_all_xSections_subsingleton_aux NullBorelBox lin wf hord hNull_card
    NullBorelBox.val NullBorelBox.meas NullBorelBox.null fun N hNm hNn ↦ ⟨⟨N, hNm, hNn⟩, rfl⟩

/-- **Note 1b disproof (standard Lean axioms only)**: without assuming null measurability (or
measurability) of `A ⊆ ℝ × ℝ`, the equivalence
`(volume.prod volume) A = 0 ↔ ∀ᵐ x ∂volume, volume (Prod.mk x ⁻¹' A) = 0` is false under standard
Lean axioms. -/
theorem erratum_fubini_null_false_without_measurability :
    ¬ ∀ A : Set (ℝ × ℝ),
      ((volume.prod volume) A = 0 ↔ ∀ᵐ x ∂volume, volume (Prod.mk x ⁻¹' A) = 0) := by
  intro hall
  obtain ⟨A, hsub, hnonnull⟩ := exists_nonNull_all_xSections_subsingleton
  have hsec : ∀ᵐ x ∂volume, volume (Prod.mk x ⁻¹' A) = 0 :=
    ae_of_all _ fun x ↦ (hsub x).measure_zero volume
  exact hnonnull ((hall A).mpr hsec)

end Erratum1b

end Papers.arxiv_2109_00464
