module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: X. Jessie Jeng, "Estimating The Proportion
   of Signal Variables Under Arbitrary Covariance Dependence", arXiv:2102.09053 (v1),
   https://arxiv.org/abs/2102.09053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09053.Defs

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# General-Family Consistency and Lower Bounds Under Arbitrary Dependence

Formalizes Theorem 1 (`thm:general_MR`), Appendix Lemma 1 (`lemma:Z^0(tau)`), the Section 2.3
adaptive lower/upper bounds and MAC threshold comparison, and a 4D Gaussian non-vacuity witness.

## Main declarations

* `Papers.arxiv_2102_09053.generalMR_lower_bound_le`: non-strict coverage `P(π̂_δ ≤ π) ≥ 1 - α`
  without monotonicity on `δ`.
* `Papers.arxiv_2102_09053.generalMR_lower_bound`,
  `Papers.arxiv_2102_09053.generalMR_lower_bound_self`: strict coverage `P(π̂_δ < π) ≥ 1 - α`
  under `AntitoneOn δ (Set.Ioi 0)` (`thm:general_MR` Part 1).
* `Papers.arxiv_2102_09053.null_empirical_dev_tendsto_zero`: normalized null empirical tail
  deviation convergence to `0` under `α_n → 0` (`lemma:Z^0(tau)`).
* `Papers.arxiv_2102_09053.generalMR_upper_bound`,
  `Papers.arxiv_2102_09053.generalMR_upper_bound_of_no_atom`,
  `Papers.arxiv_2102_09053.generalMR_consistent`: repaired asymptotic upper bound and
  two-sided consistency (`thm:general_MR` Part 2).
* `Papers.arxiv_2102_09053.adapPiHat_lower_bound`,
  `Papers.arxiv_2102_09053.adapPiHat_upper_bound_of_half`,
  `Papers.arxiv_2102_09053.adapPiHat_upper_bound_of_one`,
  `Papers.arxiv_2102_09053.stdGaussianSurvInv_half_le_one_iff`,
  `Papers.arxiv_2102_09053.stdGaussianSurvInv_one_lt_half_iff`: adaptive estimator bounds and
  MAC regime threshold comparison (`Section 2.3`).
* `Papers.arxiv_2102_09053.exists_signalMixtureModel_nonvacuous`: 4D Gaussian non-vacuity witness.

## Source correspondence

* `Proportion.tex` (`arXiv:2102.09053v1`):
  - Section 2.1 (`thm:general_MR`, lines 193–208): `generalMR_lower_bound`,
    `generalMR_upper_bound`, `generalMR_consistent`.
  - Section 2.3 (lines 302–315): `adapPiHat_lower_bound`, `adapPiHat_upper_bound_of_half`,
    `adapPiHat_upper_bound_of_one`, `stdGaussianSurvInv_half_le_one_iff`.
  - Appendix (`lemma:Z^0(tau)`, lines 612–699): `null_empirical_dev_tendsto_zero`.

## Formalization Notes

* `Proportion.tex` lines 193–203, 648–664: strict `< π` in Theorem 1 Part 1 requires monotonicity
  of `δ` on `(0, ∞)`; Appendix Lemma 1 and Theorem 1 Part 2 require degenerating `α_p → 0`
  (omitted in those statements) and no negative-tail atom at `-τ_p` for the `G_p(-τ_p) → 1`
  branch. Counterexamples are proved in `GeneralStrictErratum.lean`,
  `GeneralNegAtomErratum.lean`, `ErrataCounterexamples.lean`, and `DiscreteErrata.lean`,
  and logged in `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_09053

/-! ### Internal Measurability, Probability, and Markov Helpers -/

private lemma measurableSet_exists_mem_filter_abs {p : ℕ} (A : Finset (Fin p) → Set ℝ)
    (hA : ∀ s t, t ∈ A s → 0 < t) : MeasurableSet
      {z : Fin p → ℝ | ∃ t > 0, t ∈ A (Finset.univ.filter fun j ↦ t < |z j|)} := by
  rw [show {z : Fin p → ℝ | ∃ t > 0, t ∈ A (Finset.univ.filter fun j ↦ t < |z j|)} =
      ⋃ s : Finset (Fin p), {z : Fin p → ℝ | ∃ t ∈ A s,
        (∀ j ∈ s, t < |z j|) ∧ (∀ j ∉ s, |z j| ≤ t)} from by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; constructor
    · rintro ⟨t, _, htA⟩; exact ⟨_, t, htA, fun j hj ↦ (Finset.mem_filter.mp hj).2,
        fun j hj ↦ not_lt.mp fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)⟩
    · rintro ⟨s, t, htA, hgt, hle⟩
      have hf : Finset.univ.filter (fun j ↦ t < |z j|) = s := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ by_contra fun hn ↦ not_le_of_gt h (hle j hn), fun hj ↦ hgt j hj⟩
      exact ⟨t, hA s t htA, hf ▸ htA⟩]
  refine MeasurableSet.iUnion fun s ↦ ?_
  let lo : (Fin p → ℝ) → ℝ := fun z ↦ if h : sᶜ.Nonempty then sᶜ.sup' h fun j ↦ |z j| else 0
  have hlo_meas : Measurable lo := by
    dsimp [lo]; split_ifs with h
    · exact (Continuous.finset_sup'_apply h fun j _ ↦ (continuous_apply j).abs).measurable
    · exact measurable_const
  have hlo_iff : ∀ z t, t ∈ A s → ((∀ j ∉ s, |z j| ≤ t) ↔ lo z ≤ t) := fun z t htA ↦ by
    dsimp [lo]; split_ifs with h
    · simp only [Finset.sup'_le_iff, Finset.mem_compl]
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [fun j ↦ by_contra fun hn ↦ Finset.notMem_empty j (h ▸ Finset.mem_compl.mpr hn),
        (hA s t htA).le]
  by_cases hs : s.Nonempty
  · let g : ℝ → EReal := fun a ↦ sInf (Real.toEReal '' (A s ∩ Set.Ici a))
    have hg : Measurable g := Monotone.measurable fun _ _ hab ↦ sInf_le_sInf
      (Set.image_mono (Set.inter_subset_inter_right _ (Set.Ici_subset_Ici.mpr hab)))
    rw [show {z : Fin p → ℝ | ∃ t ∈ A s, (∀ j ∈ s, t < |z j|) ∧ (∀ j ∉ s, |z j| ≤ t)} =
        {z : Fin p → ℝ | g (lo z) < ((s.inf' hs fun j ↦ |z j| : ℝ) : EReal)} from by
      ext z; simp only [Set.mem_ofPred_eq]; constructor
      · rintro ⟨t, htA, hgt, hle⟩
        have hm : (t : EReal) ∈ Real.toEReal '' (A s ∩ Set.Ici (lo z)) :=
          ⟨t, ⟨htA, (hlo_iff z t htA).mp hle⟩, rfl⟩
        exact (sInf_le hm).trans_lt (EReal.coe_lt_coe_iff.mpr ((Finset.lt_inf'_iff hs).mpr hgt))
      · intro hlt; obtain ⟨_, ⟨t, ⟨htA, hlo⟩, rfl⟩, hyt⟩ := sInf_lt_iff.mp hlt
        exact ⟨t, htA, (Finset.lt_inf'_iff hs).mp (EReal.coe_lt_coe_iff.mp hyt),
          (hlo_iff z t htA).mpr hlo⟩]
    exact measurableSet_lt (hg.comp hlo_meas) (measurable_coe_real_ereal.comp
      (Continuous.finset_inf'_apply hs fun j _ ↦ (continuous_apply j).abs).measurable)
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
    have hL : Set.OrdConnected {a : ℝ | ∃ t ∈ A ∅, a ≤ t} := by
      rw [Set.ordConnected_def]; rintro _ _ _ ⟨t, htA, hyt⟩ _ hz; exact ⟨t, htA, hz.2.trans hyt⟩
    rw [show {z : Fin p → ℝ | ∃ t ∈ A ∅, (∀ j ∈ (∅ : Finset (Fin p)), t < |z j|) ∧
        (∀ j ∉ (∅ : Finset (Fin p)), |z j| ≤ t)} = lo ⁻¹' {a : ℝ | ∃ t ∈ A ∅, a ≤ t} from by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      exact ⟨fun ⟨t, htA, _, hle⟩ ↦ ⟨t, htA, (hlo_iff z t htA).mp hle⟩,
        fun ⟨t, htA, hlo⟩ ↦ ⟨t, htA, fun _ hj ↦ (Finset.notMem_empty _ hj).elim,
          (hlo_iff z t htA).mpr hlo⟩⟩]
    exact hL.measurableSet.preimage hlo_meas

private lemma empTailProp_eq_card_filter {p : ℕ} (z : Fin p → ℝ) (t : ℝ) :
    empTailProp z t = (p : ℝ)⁻¹ * ((Finset.univ.filter fun j ↦ t < |z j|).card : ℝ) := by
  rw [empTailProp_def, Finset.card_filter]; push_cast; rfl

private lemma measurableSet_nullStat_gt {p : ℕ} (δ : ℝ → ℝ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    MeasurableSet {w : Fin p → ℝ | ENNReal.ofReal c₀ < nullStat w δ} := by
  let A : Finset (Fin p) → Set ℝ := fun s ↦
    {t : ℝ | 0 < t ∧ c₀ < |(p : ℝ)⁻¹ * (s.card : ℝ) - 2 * stdGaussianSurv t| / δ t}
  rw [show {w : Fin p → ℝ | ENNReal.ofReal c₀ < nullStat w δ} =
      {w : Fin p → ℝ | ∃ t > 0, t ∈ A (Finset.univ.filter fun j ↦ t < |w j|)} from by
    ext w; simp only [Set.mem_ofPred_eq, nullStat_def, lt_iSup_iff, Subtype.exists, Set.mem_Ioi,
      A]; constructor
    · rintro ⟨t, ht0, hlt⟩; refine ⟨t, ht0, ht0, ?_⟩; rw [← empTailProp_eq_card_filter]
      exact not_le.mp fun hle ↦ not_le_of_gt hlt (ENNReal.ofReal_le_ofReal hle)
    · rintro ⟨t, ht0, _, hlt⟩; refine ⟨t, ht0, ?_⟩; rw [← empTailProp_eq_card_filter] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff (hc₀.trans_lt hlt)).mpr hlt]
  exact measurableSet_exists_mem_filter_abs A fun _ _ ht ↦ ht.1

private lemma measurable_hatPiDelta {p : ℕ} {δ : ℝ → ℝ} (hδ : ∀ t > 0, 0 < δ t)
    {c : ℝ} (hc : 0 ≤ c) : Measurable (fun z : Fin p → ℝ ↦ hatPiDelta z δ c) := by
  refine measurable_of_Ioi fun M ↦ ?_
  let A : Finset (Fin p) → Set ℝ := fun s ↦ {t : ℝ | 0 < t ∧
    M < ((p : ℝ)⁻¹ * (s.card : ℝ) - 2 * stdGaussianSurv t - c * δ t) /
      (1 - 2 * stdGaussianSurv t)}
  rw [show (fun z : Fin p → ℝ ↦ hatPiDelta z δ c) ⁻¹' Set.Ioi M =
      {z : Fin p → ℝ | ∃ t > 0, t ∈ A (Finset.univ.filter fun j ↦ t < |z j|)} from by
    ext z; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, hatPiDelta_def, A]
    rw [iSup, lt_csSup_iff (hatPiDelta_bddAbove z hδ hc) (Set.range_nonempty _)]
    simp only [Set.mem_range, Subtype.exists, Set.mem_Ioi]
    exact ⟨fun ⟨_, ⟨t, ht0, rfl⟩, hlt⟩ ↦ ⟨t, ht0, ht0, (empTailProp_eq_card_filter z t) ▸ hlt⟩,
      fun ⟨t, ht0, _, hlt⟩ ↦ ⟨_, ⟨t, ht0, rfl⟩, (empTailProp_eq_card_filter z t).symm ▸ hlt⟩⟩]
  exact measurableSet_exists_mem_filter_abs A fun _ _ ht ↦ ht.1

private lemma signalProp_pos {p : ℕ} (hp : 0 < p) {I₁ : Finset (Fin p)} (hI1 : I₁.Nonempty) :
    0 < signalProp p I₁ :=
  signalProp_def p I₁ ▸ div_pos (Nat.cast_pos.mpr hI1.card_pos) (Nat.cast_pos.mpr hp)

private lemma prob_of_model {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    (hp : 0 < p) {Z W : Ω → Fin p → ℝ} {I₁ : Finset (Fin p)} {G : Measure ℝ}
    (hm : IsSignalMixtureModel P Z W I₁ G) : IsProbabilityMeasure P :=
  have hl := ((isSignalMixtureModel_def P Z W I₁ G).mp hm).2.2.1 ⟨0, hp⟩
  ⟨by rw [← Set.preimage_univ (f := fun ω ↦ W ω ⟨0, hp⟩),
    ← Measure.map_apply_of_aemeasurable hl.aemeasurable .univ, hl.map_eq, measure_univ]⟩

private lemma prob_signal_of_model {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z W : Ω → Fin p → ℝ} {I₁ : Finset (Fin p)} (hI1 : I₁.Nonempty) {G : Measure ℝ}
    (hm : IsSignalMixtureModel P Z W I₁ G) : IsProbabilityMeasure G := by
  rcases hI1 with ⟨j, hj⟩; have hl := ((isSignalMixtureModel_def P Z W I₁ G).mp hm).2.2.2.2 j hj
  exact ⟨by rw [← hl.map_eq, Measure.map_apply_of_aemeasurable hl.aemeasurable .univ,
    Set.preimage_univ, (prob_of_model (Fin.pos j) hm).measure_univ]⟩

private lemma prob_mono {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hP : IsProbabilityMeasure P) {s t : Set Ω} (h : s ⊆ t) : P.real s ≤ P.real t :=
  measureReal_mono h (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((measure_mono (Set.subset_univ t)).trans_eq hP.measure_univ))

private lemma prob_compl_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hP : IsProbabilityMeasure P) {s : Set Ω} (hs : MeasurableSet s) :
    P.real sᶜ = 1 - P.real s := @probReal_compl_eq_one_sub _ _ P s hP hs

private lemma prob_le_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hP : IsProbabilityMeasure P) (s : Set Ω) : P.real s ≤ 1 := by
  simpa [measureReal_def, hP.measure_univ] using prob_mono hP (Set.subset_univ s)

private lemma prob_inter_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hP : IsProbabilityMeasure P) {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P.real A + P.real B - 1 ≤ P.real (A ∩ B) := by
  have h : P.real (A ∩ B)ᶜ ≤ P.real Aᶜ + P.real Bᶜ := by
    rw [Set.compl_inter]; exact measureReal_union_le Aᶜ Bᶜ
  rw [prob_compl_eq hP (hA.inter hB), prob_compl_eq hP hA, prob_compl_eq hP hB] at h; linarith

private lemma map_subsetEnum_compl_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℕ}
    {Z W : Ω → Fin p → ℝ} {I₁ : Finset (Fin p)} {G : Measure ℝ}
    (hmodel : IsSignalMixtureModel P Z W I₁ G) :
    P.map (fun ω i ↦ Z ω (subsetEnum (I₁ᶜ) i)) =
      P.map (fun ω i ↦ W ω (subsetEnum (I₁ᶜ) i)) := by
  have hm := (isSignalMixtureModel_def P Z W I₁ G).mp hmodel
  let φ : (↥(I₁ᶜ : Finset (Fin p)) → ℝ) → (Fin (I₁ᶜ : Finset (Fin p)).card → ℝ) :=
    fun v i ↦ v ⟨subsetEnum (I₁ᶜ) i, subsetEnum_mem (I₁ᶜ) i⟩
  have hφ : Measurable φ := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  change P.map (φ ∘ fun ω (j : (I₁ᶜ : Finset (Fin p))) ↦ Z ω j.1) =
    P.map (φ ∘ fun ω (j : (I₁ᶜ : Finset (Fin p))) ↦ W ω j.1)
  rw [← Measure.map_map hφ (Measurable.of_eval fun j ↦ hm.1 j.1),
    ← Measure.map_map hφ (Measurable.of_eval fun j ↦ hm.2.1 j.1), hm.2.2.2.1]

private lemma aemeasurable_of_map_eq_subsetEnum {Ω Ω₀ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₀] {P : Measure Ω} {P₀ : Measure Ω₀} {p : ℕ} (hp : 0 < p)
    {Z W : Ω → Fin p → ℝ} {I₁ : Finset (Fin p)} (hI0 : (I₁ᶜ : Finset (Fin p)).Nonempty)
    {G : Measure ℝ} {W₀ : Ω₀ → Fin (I₁ᶜ : Finset (Fin p)).card → ℝ}
    (hmodel : IsSignalMixtureModel P Z W I₁ G)
    (hmatch : P₀.map W₀ = P.map (fun ω i ↦ Z ω (subsetEnum (I₁ᶜ) i))) :
    AEMeasurable W₀ P₀ := by
  have hP := prob_of_model hp hmodel; have hm := (isSignalMixtureModel_def P Z W I₁ G).mp hmodel
  have hP0_ne : P₀ ≠ 0 := fun h0 ↦ by
    have hu := congrArg (fun m ↦ m Set.univ) hmatch
    simp [h0, Measure.map_apply (Measurable.of_eval fun i ↦ hm.1 _) .univ, hP.measure_univ] at hu
  by_contra hnot; rw [Measure.map_of_not_aemeasurable_of_ne_zero hnot hP0_ne] at hmatch
  let i₀ : Fin (I₁ᶜ : Finset (Fin p)).card := ⟨0, Finset.card_pos.mpr hI0⟩
  let x₀ : Fin (I₁ᶜ : Finset (Fin p)).card → ℝ := Classical.ofNonempty
  have hcoord : (P.map (fun ω i ↦ Z ω (subsetEnum (I₁ᶜ) i))).map (fun v ↦ v i₀) =
      Measure.dirac (x₀ i₀) := by rw [← hmatch, Measure.map_dirac' (measurable_pi_apply i₀)]
  rw [map_subsetEnum_compl_eq hmodel, Measure.map_map (measurable_pi_apply i₀)
    (Measurable.of_eval fun i ↦ hm.2.1 (subsetEnum (I₁ᶜ) i)), Function.comp_def,
    (hm.2.2.1 (subsetEnum (I₁ᶜ) i₀)).map_eq] at hcoord
  have h1 : (gaussianReal 0 1).real {x₀ i₀} = 1 := by
    rw [hcoord, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _)]; simp
  have h0 : (gaussianReal 0 1).real {x₀ i₀} = 0 := by
    simpa using measureReal_gaussianReal_eq_cdf_zero_one (m := 0) one_ne_zero (l := x₀ i₀)
      (r := x₀ i₀) le_rfl (by simp) Set.Subset.rfl
  linarith

private lemma lower_coverage_of_subset {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} {P₀ : Measure Ω₀} {p : ℕ} (hp : 0 < p) {Z W : Ω → Fin p → ℝ}
    {I₁ : Finset (Fin p)} (hI0 : (I₁ᶜ : Finset (Fin p)).Nonempty) {G : Measure ℝ}
    {δ : ℝ → ℝ} {α c₀ : ℝ} (hc₀ : 0 ≤ c₀) {W₀ : Ω₀ → Fin (I₁ᶜ : Finset (Fin p)).card → ℝ}
    (hb₀ : P₀.real {ω | ENNReal.ofReal c₀ < nullStat (W₀ ω) δ} < α)
    (hmodel : IsSignalMixtureModel P Z W I₁ G)
    (hmatch : P₀.map W₀ = P.map (fun ω i ↦ Z ω (subsetEnum (I₁ᶜ) i))) {E : Set Ω}
    (hsub : ∀ ω, nullStat (fun i ↦ Z ω (subsetEnum (I₁ᶜ) i)) δ ≤ ENNReal.ofReal c₀ → ω ∈ E) :
    1 - α ≤ P.real E := by
  have hP := prob_of_model hp hmodel; have hm := (isSignalMixtureModel_def P Z W I₁ G).mp hmodel
  let Z₀ : Ω → Fin (I₁ᶜ : Finset (Fin p)).card → ℝ := fun ω i ↦ Z ω (subsetEnum (I₁ᶜ) i)
  let S : Set (Fin (I₁ᶜ : Finset (Fin p)).card → ℝ) := {w | ENNReal.ofReal c₀ < nullStat w δ}
  have hS : MeasurableSet S := measurableSet_nullStat_gt δ hc₀
  have hZ₀ : Measurable Z₀ := Measurable.of_eval fun i ↦ hm.1 _
  have hreal_eq : P.real (Z₀ ⁻¹' S) = P₀.real (W₀ ⁻¹' S) := by
    rw [← map_measureReal_apply hZ₀ hS, ← hmatch, map_measureReal_apply_of_aemeasurable
      (aemeasurable_of_map_eq_subsetEnum hp hI0 hmodel hmatch) hS]
  have hb' : P.real (Z₀ ⁻¹' S) < α := hreal_eq.symm ▸ (hb₀ : P₀.real (W₀ ⁻¹' S) < α)
  linarith [prob_compl_eq hP (hZ₀ hS),
    prob_mono hP (fun ω hω ↦ hsub ω (not_lt.mp hω) : (Z₀ ⁻¹' S)ᶜ ⊆ E)]

private lemma integral_empTailProp_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hP : IsProbabilityMeasure P) {m : ℕ} (hm : 0 < m) {X : Ω → Fin m → ℝ} {G : Measure ℝ}
    (hX_meas : ∀ i, Measurable (fun ω ↦ X ω i)) (hX : ∀ i, HasLaw (fun ω ↦ X ω i) G P) (t : ℝ) :
    ∫ ω, empTailProp (X ω) t ∂P = G.real {x : ℝ | t < |x|} := by
  have hmx := measurableSet_lt (measurable_const (a := t)) continuous_abs.measurable
  have hmω : ∀ i, MeasurableSet {ω | t < |X ω i|} := fun i ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hX_meas i))
  rw [show (fun ω ↦ empTailProp (X ω) t) = fun ω ↦ (m : ℝ)⁻¹ * ∑ i : Fin m,
      if t < |X ω i| then (1 : ℝ) else 0 by ext ω; exact empTailProp_def (X ω) t,
    integral_const_mul, integral_finsetSum _ fun i _ ↦ Integrable.of_bound
      (Measurable.ite (hmω i) measurable_const measurable_const).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by split_ifs <;> norm_num)]
  have hterm : ∀ i : Fin m, ∫ ω, (if t < |X ω i| then (1 : ℝ) else 0) ∂P =
      G.real {x : ℝ | t < |x|} := fun i ↦ by
    rw [show (fun ω ↦ if t < |X ω i| then (1 : ℝ) else 0) =
        Set.indicator {ω | t < |X ω i|} (fun _ ↦ (1 : ℝ)) by ext ω; simp [Set.indicator],
      integral_indicator (hmω i), setIntegral_const, smul_eq_mul, mul_one,
      show {ω | t < |X ω i|} = (fun ω ↦ X ω i) ⁻¹' {x : ℝ | t < |x|} from rfl,
      ← map_measureReal_apply_of_aemeasurable (hX i).aemeasurable hmx, (hX i).map_eq]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hm.ne']

private lemma empTailProp_markov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (hP : IsProbabilityMeasure P) {m : ℕ} (hm : 0 < m) (X : Ω → Fin m → ℝ) {G : Measure ℝ}
    (hX_meas : ∀ i, Measurable (fun ω ↦ X ω i)) (hX : ∀ i, HasLaw (fun ω ↦ X ω i) G P)
    (t : ℝ) {η : ℝ} (hη : 0 < η) :
    P.real {ω | η < empTailProp (X ω) t} ≤ G.real {x : ℝ | t < |x|} / η ∧
      P.real {ω | η < 1 - empTailProp (X ω) t} ≤ G.real {x : ℝ | t < |x|}ᶜ / η := by
  have hfin : IsFiniteMeasure P := ⟨hP.measure_univ ▸ ENNReal.one_lt_top⟩
  have hint : Integrable (fun ω ↦ empTailProp (X ω) t) P := Integrable.of_bound
    (measurable_empTailProp hX_meas t).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (empTailProp_nonneg _ _)]; exact empTailProp_le_one _ _)
  have h1 := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ empTailProp_nonneg (X ω) t) hint η
  have h2 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦
    sub_nonneg.mpr (empTailProp_le_one (X ω) t)) ((@integrable_const _ _ _ _ _ hfin 1).sub hint) η
  have hG : IsProbabilityMeasure G := ⟨by rw [← (hX ⟨0, hm⟩).map_eq,
    Measure.map_apply_of_aemeasurable (hX ⟨0, hm⟩).aemeasurable .univ, Set.preimage_univ,
    hP.measure_univ]⟩
  rw [integral_empTailProp_eq hP hm hX_meas hX t] at h1
  rw [integral_sub (@integrable_const _ _ _ _ _ hfin 1) hint, integral_const, smul_eq_mul,
    mul_one, show P.real Set.univ = 1 by simp [measureReal_def, hP.measure_univ],
    integral_empTailProp_eq hP hm hX_meas hX t] at h2
  have hmk : ∀ f : Ω → ℝ, P.real {ω | η < f ω} ≤ P.real {ω | η ≤ f ω} := fun f ↦
    prob_mono hP (s := {ω | η < f ω}) (t := {ω | η ≤ f ω}) fun _ (h : η < f _) ↦ le_of_lt h
  refine ⟨(le_div_iff₀ hη).mpr ?_, (le_div_iff₀ hη).mpr ?_⟩ <;>
    linarith [mul_le_mul_of_nonneg_left (hmk (fun ω ↦ empTailProp (X ω) t)) hη.le,
      mul_le_mul_of_nonneg_left (hmk (fun ω ↦ 1 - empTailProp (X ω) t)) hη.le,
      prob_compl_eq hG (s := {x : ℝ | t < |x|})
        (measurableSet_lt measurable_const continuous_abs.measurable)]

private lemma gaussian_abs_gt_eq {t : ℝ} (ht : 0 ≤ t) :
    (gaussianReal 0 1).real {x : ℝ | t < |x|} = 2 * stdGaussianSurv t := by
  have hcc : (gaussianReal 0 1).real (Set.Icc (-t) t) =
      cdf (gaussianReal 0 1) t - cdf (gaussianReal 0 1) (-t) := by
    simpa using measureReal_gaussianReal_eq_cdf_zero_one (m := 0) one_ne_zero (l := -t) (r := t)
      (by linarith) Set.Ioo_subset_Icc_self Subset.rfl
  have hceq := probReal_compl_eq_one_sub (μ := gaussianReal 0 1) (s := {x : ℝ | t < |x|}ᶜ)
    (measurableSet_lt (measurable_const (a := t)) continuous_abs.measurable).compl
  rw [compl_compl, show {x : ℝ | t < |x|}ᶜ = Set.Icc (-t) t from by
    ext x; simp [Set.mem_Icc, not_lt, abs_le], hcc] at hceq
  rw [hceq, show cdf (gaussianReal 0 1) (-t) = 1 - cdf (gaussianReal 0 1) t by
    rw [← stdGaussianSurv_eq_cdf_neg, stdGaussianSurv_def], stdGaussianSurv_def]; ring

private lemma hatPiDelta_num_le_of_nullStat {p : ℕ} (hp : 0 < p) (z : Fin p → ℝ)
    {I₁ : Finset (Fin p)} {δ : ℝ → ℝ} (hδ : ∀ t > 0, 0 < δ t) {c₀ : ℝ} (c : ℝ) {t : ℝ}
    (hc₀ : 0 ≤ c₀) (ht : 0 < t)
    (hleV : nullStat (fun i ↦ z (subsetEnum (I₁ᶜ) i)) δ ≤ ENNReal.ofReal c₀) :
    empTailProp z t - 2 * stdGaussianSurv t - c * δ t ≤
      signalProp p I₁ * (1 - 2 * stdGaussianSurv t) -
        (c - (1 - signalProp p I₁) * c₀) * δ t := by
  have ht_dev : empTailProp (fun i ↦ z (subsetEnum (I₁ᶜ) i)) t - 2 * stdGaussianSurv t ≤
      c₀ * δ t := by
    linarith [le_trans (le_abs_self _) ((div_le_iff₀ (hδ t ht)).mp
      ((nullStat_le_ofReal_iff hc₀).mp hleV t ht))]
  have hsplit := empTailProp_le_null_add_signalProp hp z I₁ t
  nlinarith [mul_le_mul_of_nonneg_left ht_dev (sub_nonneg.mpr (signalProp_le_one p I₁))]

/-! ### Lower-Bound Property (`Theorem 1`, `eq:lower`) -/

/-- Non-strict lower-bound coverage `P(π̂_δ ≤ π) ≥ 1 - α` without monotonicity on `δ`. -/
theorem generalMR_lower_bound_le {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} {P₀ : Measure Ω₀} {p : ℕ} (hp : 0 < p) {Z W : Ω → Fin p → ℝ}
    {I₁ : Finset (Fin p)} (hI0 : (I₁ᶜ : Finset (Fin p)).Nonempty) {G : Measure ℝ}
    {δ : ℝ → ℝ} (hδ : ∀ t > 0, 0 < δ t) {α c₀ c : ℝ} (hc₀ : 0 ≤ c₀)
    (ha : (I₁ᶜ.card : ℝ) * c₀ ≤ (p : ℝ) * c)
    {W₀ : Ω₀ → Fin (I₁ᶜ : Finset (Fin p)).card → ℝ}
    (hb₀ : P₀.real {ω | ENNReal.ofReal c₀ < nullStat (W₀ ω) δ} < α)
    (hmodel : IsSignalMixtureModel P Z W I₁ G)
    (hmatch : P₀.map W₀ = P.map (fun ω i ↦ Z ω (subsetEnum (I₁ᶜ) i))) :
    1 - α ≤ P.real {ω | hatPiDelta (Z ω) δ c ≤ signalProp p I₁} := by
  refine lower_coverage_of_subset hp hI0 hc₀ hb₀ hmodel hmatch fun ω hleV ↦ ?_
  rw [Set.mem_ofPred_eq, hatPiDelta_def]; refine ciSup_le fun ⟨t, ht⟩ ↦ ?_
  rw [div_le_iff₀ (one_sub_two_mul_stdGaussianSurv_pos ht)]
  have hpi_le : 0 ≤ c - (1 - signalProp p I₁) * c₀ := by
    rw [one_sub_signalProp hp I₁, sub_nonneg, div_mul_eq_mul_div,
      div_le_iff₀ (Nat.cast_pos.mpr hp)]; linarith
  linarith [hatPiDelta_num_le_of_nullStat hp (Z ω) hδ c hc₀ ht hleV,
    mul_nonneg hpi_le (hδ t ht).le]

/-- Strict lower-bound coverage `P(π̂_δ < π) ≥ 1 - α` when `δ` is antitone on `(0, ∞)` and
`(I₁ᶜ.card) * c₀ < p * c`. -/
theorem generalMR_lower_bound {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} {P₀ : Measure Ω₀} {p : ℕ} (hp : 0 < p) {Z W : Ω → Fin p → ℝ}
    {I₁ : Finset (Fin p)} (hI1 : I₁.Nonempty) (hI0 : (I₁ᶜ : Finset (Fin p)).Nonempty)
    {G : Measure ℝ} {δ : ℝ → ℝ} (hδ : ∀ t > 0, 0 < δ t) (hδ_anti : AntitoneOn δ (Set.Ioi 0))
    {α c₀ c : ℝ} (hc₀ : 0 ≤ c₀) (ha : (I₁ᶜ.card : ℝ) * c₀ < (p : ℝ) * c)
    {W₀ : Ω₀ → Fin (I₁ᶜ : Finset (Fin p)).card → ℝ}
    (hb₀ : P₀.real {ω | ENNReal.ofReal c₀ < nullStat (W₀ ω) δ} < α)
    (hmodel : IsSignalMixtureModel P Z W I₁ G)
    (hmatch : P₀.map W₀ = P.map (fun ω i ↦ Z ω (subsetEnum (I₁ᶜ) i))) :
    1 - α ≤ P.real {ω | hatPiDelta (Z ω) δ c < signalProp p I₁} := by
  have hπ_pos := signalProp_pos hp hI1
  let η : ℝ := c - (1 - signalProp p I₁) * c₀
  have hη_pos : 0 < η := by
    rw [show η = c - (1 - signalProp p I₁) * c₀ from rfl, one_sub_signalProp hp I₁, sub_pos,
      div_mul_eq_mul_div, div_lt_iff₀ (Nat.cast_pos.mpr hp)]; linarith
  have hc_pos : 0 < c := by linarith [mul_nonneg (sub_nonneg.mpr (signalProp_le_one p I₁)) hc₀]
  refine lower_coverage_of_subset hp hI0 hc₀ hb₀ hmodel hmatch fun ω hleV ↦ ?_
  let T : ℝ := 1 + Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩ fun j ↦ |Z ω j|
  have hT_pos : 0 < T := add_pos_of_pos_of_nonneg zero_lt_one
    ((abs_nonneg (Z ω ⟨0, hp⟩)).trans (Finset.le_sup' (fun j ↦ |Z ω j|) (Finset.mem_univ _)))
  refine hatPiDelta_lt_of_forall (Z ω) c ⟨max 0 (signalProp p I₁ - η * δ T),
    max_lt hπ_pos (sub_lt_self _ (mul_pos hη_pos (hδ T hT_pos))), fun t ht ↦ ?_⟩
  have hden_pos := one_sub_two_mul_stdGaussianSurv_pos ht
  rcases le_or_gt t T with htT | htT
  · have hnum := hatPiDelta_num_le_of_nullStat hp (Z ω) hδ c hc₀ ht hleV
    have hη_le : η * δ T ≤ η * δ t := mul_le_mul_of_nonneg_left (hδ_anti ht hT_pos htT) hη_pos.le
    have h2s : 0 < η * δ T * (2 * stdGaussianSurv t) :=
      mul_pos (mul_pos hη_pos (hδ T hT_pos)) (mul_pos two_pos (stdGaussianSurv_pos t))
    exact ((div_le_iff₀ hden_pos).mpr (by nlinarith)).trans (le_max_right _ _)
  · have hz : ∀ j : Fin p, |Z ω j| ≤ t := fun j ↦ by
      have hle := Finset.le_sup' (fun j ↦ |Z ω j|) (Finset.mem_univ j)
      dsimp [T] at htT; linarith
    have hemp0 : empTailProp (Z ω) t = 0 := by rw [empTailProp_def]; simp [not_lt.mpr (hz _)]
    have hnum_neg : empTailProp (Z ω) t - 2 * stdGaussianSurv t - c * δ t ≤ 0 := by
      rw [hemp0]; linarith [stdGaussianSurv_pos t, mul_pos hc_pos (hδ t ht)]
    exact (div_nonpos_of_nonpos_of_nonneg hnum_neg hden_pos.le).trans (le_max_left _ _)

/-- Self-contained version of `generalMR_lower_bound` using `W` restricted to `I₁ᶜ` under `P`. -/
theorem generalMR_lower_bound_self {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} (hp : 0 < p) {Z W : Ω → Fin p → ℝ} {I₁ : Finset (Fin p)} (hI1 : I₁.Nonempty)
    (hI0 : (I₁ᶜ : Finset (Fin p)).Nonempty) {G : Measure ℝ} {δ : ℝ → ℝ}
    (hδ : ∀ t > 0, 0 < δ t) (hδ_anti : AntitoneOn δ (Set.Ioi 0))
    {α c₀ c : ℝ} (hc₀ : 0 ≤ c₀) (ha : (I₁ᶜ.card : ℝ) * c₀ < (p : ℝ) * c)
    (hb₀ : P.real {ω | ENNReal.ofReal c₀ <
      nullStat (fun i ↦ W ω (subsetEnum (I₁ᶜ) i)) δ} < α)
    (hmodel : IsSignalMixtureModel P Z W I₁ G) :
    1 - α ≤ P.real {ω | hatPiDelta (Z ω) δ c < signalProp p I₁} :=
  generalMR_lower_bound hp hI1 hI0 hδ hδ_anti hc₀ ha hb₀ hmodel
    (map_subsetEnum_compl_eq hmodel).symm

/-! ### Null Empirical Deviation (`Lemma 1`) -/

/-- The normalized null empirical tail deviation on `I₁ᶜ` converges to zero in probability
whenever `α_n → 0`, `τ_n → ∞`, and `c_n δ(τ_n) / π_n → 0`. -/
theorem null_empirical_dev_tendsto_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {p : ℕ → ℕ} {Z W : ∀ n, Ω n → Fin (p n) → ℝ}
    {I₁ : ∀ n, Finset (Fin (p n))} {G : ℕ → Measure ℝ} {δ : ℝ → ℝ} {α c τ : ℕ → ℝ}
    (hmodel : ∀ n, IsSignalMixtureModel (P n) (Z n) (W n) (I₁ n) (G n))
    (hI1 : ∀ n, 0 < (I₁ n).card) (hI0 : ∀ n, 0 < ((I₁ n)ᶜ : Finset (Fin (p n))).card)
    (hα : Tendsto α atTop (𝓝 0))
    (hb : ∀ n, (P n).real {ω | ENNReal.ofReal (c n) < nullStat (W n ω) δ} < α n)
    (hc : ∀ n, 0 ≤ c n) (hδ : ∀ t > 0, 0 < δ t) (hτ : Tendsto τ atTop atTop)
    (hcδ : Tendsto (fun n ↦ c n * δ (τ n) / signalProp (p n) (I₁ n)) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε <
      |empTailProp (fun i ↦ Z n ω (subsetEnum ((I₁ n)ᶜ) i)) (τ n) -
        2 * stdGaussianSurv (τ n)| / signalProp (p n) (I₁ n)}) atTop (𝓝 0) := by
  intro ε hε
  have hp : ∀ n, 0 < p n := fun n ↦ Fin.pos (Finset.card_pos.mp (hI1 n)).choose
  have hP : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ prob_of_model (hp n) (hmodel n)
  let W₀ : ∀ n, Ω n → Fin ((I₁ n)ᶜ : Finset (Fin (p n))).card → ℝ :=
    fun n ω i ↦ W n ω (subsetEnum ((I₁ n)ᶜ) i)
  let W₁ : ∀ n, Ω n → Fin (I₁ n).card → ℝ := fun n ω i ↦ W n ω (subsetEnum (I₁ n) i)
  have hEqLaw : ∀ n, (P n).real {ω | ε < |empTailProp (fun i ↦ Z n ω (subsetEnum ((I₁ n)ᶜ) i))
      (τ n) - 2 * stdGaussianSurv (τ n)| / signalProp (p n) (I₁ n)} = (P n).real {ω | ε <
      |empTailProp (W₀ n ω) (τ n) - 2 * stdGaussianSurv (τ n)| /
        signalProp (p n) (I₁ n)} := fun n ↦ by
    have hm := (isSignalMixtureModel_def (P n) (Z n) (W n) (I₁ n) (G n)).mp (hmodel n)
    let E : Set (Fin ((I₁ n)ᶜ : Finset (Fin (p n))).card → ℝ) :=
      {w | ε < |empTailProp w (τ n) - 2 * stdGaussianSurv (τ n)| / signalProp (p n) (I₁ n)}
    have hE : MeasurableSet E := measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((measurable_empTailProp measurable_pi_apply (τ n)).sub measurable_const) |>.div_const _)
    change (P n).real ((fun ω i ↦ Z n ω (subsetEnum ((I₁ n)ᶜ) i)) ⁻¹' E) = (P n).real (W₀ n ⁻¹' E)
    rw [← map_measureReal_apply (Measurable.of_eval fun i ↦ hm.1 _) hE,
      map_subsetEnum_compl_eq (hmodel n),
      map_measureReal_apply (Measurable.of_eval fun i ↦ hm.2.1 _) hE]
  simp_rw [hEqLaw]
  have hsplit : ∀ n ω, |empTailProp (W₀ n ω) (τ n) - 2 * stdGaussianSurv (τ n)| /
      signalProp (p n) (I₁ n) ≤ |empTailProp (W n ω) (τ n) - 2 * stdGaussianSurv (τ n)| /
        signalProp (p n) (I₁ n) + empTailProp (W₁ n ω) (τ n) + empTailProp (W₀ n ω) (τ n) :=
    fun n ω ↦ by
      have hπ := signalProp_pos (hp n) (Finset.card_pos.mp (hI1 n))
      have hsp := empTailProp_split (hp n) (W n ω) (I₁ n) (τ n)
      have habs : |empTailProp (W₀ n ω) (τ n) - 2 * stdGaussianSurv (τ n)| ≤
          |empTailProp (W n ω) (τ n) - 2 * stdGaussianSurv (τ n)| + signalProp (p n) (I₁ n) *
            (empTailProp (W₁ n ω) (τ n) + empTailProp (W₀ n ω) (τ n)) := by
        rw [show empTailProp (W₀ n ω) (τ n) - 2 * stdGaussianSurv (τ n) =
            (empTailProp (W n ω) (τ n) - 2 * stdGaussianSurv (τ n)) - signalProp (p n) (I₁ n) *
              (empTailProp (W₁ n ω) (τ n) - empTailProp (W₀ n ω) (τ n)) by linarith]
        refine (abs_sub _ _).trans ?_; gcongr; rw [abs_mul, abs_of_pos hπ]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by
          rw [abs_of_nonneg (empTailProp_nonneg _ _), abs_of_nonneg (empTailProp_nonneg _ _)]))
          hπ.le
      rw [div_le_iff₀ hπ]; exact habs.trans_eq (by field_simp [hπ.ne']; ring)
  let B : ℕ → ℝ := fun n ↦ α n + 2 * (2 * stdGaussianSurv (τ n) / (ε / 3))
  have hev_le : ∀ᶠ n in atTop, (P n).real {ω | ε < |empTailProp (W₀ n ω) (τ n) -
      2 * stdGaussianSurv (τ n)| / signalProp (p n) (I₁ n)} ≤ B n := by
    filter_upwards [hτ.eventually (eventually_gt_atTop 0),
      hcδ.eventually (eventually_le_nhds (by linarith : (0 : ℝ) < ε / 3))] with n hnτ hncδ
    let S₁ : Set (Ω n) := {ω | ε / 3 <
      |empTailProp (W n ω) (τ n) - 2 * stdGaussianSurv (τ n)| / signalProp (p n) (I₁ n)}
    let S₂ : Set (Ω n) := {ω | ε / 3 < empTailProp (W₁ n ω) (τ n)}
    let S₃ : Set (Ω n) := {ω | ε / 3 < empTailProp (W₀ n ω) (τ n)}
    have hsub : {ω | ε < |empTailProp (W₀ n ω) (τ n) - 2 * stdGaussianSurv (τ n)| /
        signalProp (p n) (I₁ n)} ⊆ S₁ ∪ S₂ ∪ S₃ := fun ω hω ↦ by
      by_contra hnot
      simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt, S₁, S₂, S₃] at hnot
      exact absurd (hsplit n ω) (not_le.mpr (by dsimp only [Set.mem_ofPred_eq] at hω; linarith))
    have h1 : (P n).real S₁ ≤ α n := (prob_mono (hP n) fun ω hω ↦ by
      have hlt2 := (lt_div_iff₀ (hδ (τ n) hnτ)).mpr ((div_lt_div_iff_of_pos_right
        (signalProp_pos (hp n) (Finset.card_pos.mp (hI1 n)))).mp (hncδ.trans_lt hω))
      rw [Set.mem_ofPred_eq, nullStat_def]
      exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff ((hc n).trans_lt hlt2)).mpr hlt2)
        (le_iSup (fun t : Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal
          (|empTailProp (W n ω) t.1 - 2 * stdGaussianSurv t.1| / δ t.1)) ⟨τ n, hnτ⟩)).trans
      (hb n).le
    have hm := (isSignalMixtureModel_def (P n) (Z n) (W n) (I₁ n) (G n)).mp (hmodel n)
    have h2 : (P n).real S₂ ≤ 2 * stdGaussianSurv (τ n) / (ε / 3) := gaussian_abs_gt_eq hnτ.le ▸
      (empTailProp_markov (hP n) (hI1 n) (W₁ n) (fun i ↦ hm.2.1 _) (fun i ↦ hm.2.2.1 _)
        (τ n) (by linarith : 0 < ε / 3)).1
    have h3 : (P n).real S₃ ≤ 2 * stdGaussianSurv (τ n) / (ε / 3) := gaussian_abs_gt_eq hnτ.le ▸
      (empTailProp_markov (hP n) (hI0 n) (W₀ n) (fun i ↦ hm.2.1 _) (fun i ↦ hm.2.2.1 _)
        (τ n) (by linarith : 0 < ε / 3)).1
    exact (prob_mono (hP n) hsub).trans (((measureReal_union_le (S₁ ∪ S₂) S₃).trans
      (add_le_add (measureReal_union_le S₁ S₂) le_rfl)).trans (by dsimp [B]; linarith))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa [B] using hα.add
        ((((tendsto_stdGaussianSurv_atTop.comp hτ).const_mul 2).div_const (ε / 3)).const_mul 2))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hev_le

/-! ### Upper-Bound Property and Combined Consistency (`Theorem 1`, `eq:upper`) -/

/-- Asymptotic upper-bound coverage `P((1 - ε) π < π̂_δ) → 1` under vanishing `α_n`,
`c_n δ(τ_n) / π_n`, `τ_n → ∞`, and signal concentration in `{|x| > τ_n}`. -/
theorem generalMR_upper_bound {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {p : ℕ → ℕ} {Z W : ∀ n, Ω n → Fin (p n) → ℝ}
    {I₁ : ∀ n, Finset (Fin (p n))} {G : ℕ → Measure ℝ} {δ : ℝ → ℝ} {α c τ : ℕ → ℝ}
    (hmodel : ∀ n, IsSignalMixtureModel (P n) (Z n) (W n) (I₁ n) (G n))
    (hI1 : ∀ n, 0 < (I₁ n).card) (hI0 : ∀ n, 0 < ((I₁ n)ᶜ : Finset (Fin (p n))).card)
    (hα : Tendsto α atTop (𝓝 0))
    (hb : ∀ n, (P n).real {ω | ENNReal.ofReal (c n) < nullStat (W n ω) δ} < α n)
    (hc : ∀ n, 0 ≤ c n) (hδ : ∀ t > 0, 0 < δ t) (hτ : Tendsto τ atTop atTop)
    (hcδ : Tendsto (fun n ↦ c n * δ (τ n) / signalProp (p n) (I₁ n)) atTop (𝓝 0))
    (hG : Tendsto (fun n ↦ (G n).real (Set.Iic (τ n))) atTop (𝓝 0) ∨
      Tendsto (fun n ↦ 1 - (G n).real (Set.Iio (-τ n))) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω |
      (1 - ε) * signalProp (p n) (I₁ n) < hatPiDelta (Z n ω) δ (c n)}) atTop (𝓝 1) := by
  intro ε hε
  have hp : ∀ n, 0 < p n := fun n ↦ Fin.pos (Finset.card_pos.mp (hI1 n)).choose
  have hP : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ prob_of_model (hp n) (hmodel n)
  have hG_prob : ∀ n, IsProbabilityMeasure (G n) := fun n ↦
    prob_signal_of_model ⟨_, (Finset.card_pos.mp (hI1 n)).choose_spec⟩ (hmodel n)
  let Z₀ : ∀ n, Ω n → Fin ((I₁ n)ᶜ : Finset (Fin (p n))).card → ℝ :=
    fun n ω i ↦ Z n ω (subsetEnum ((I₁ n)ᶜ) i)
  let Z₁ : ∀ n, Ω n → Fin (I₁ n).card → ℝ := fun n ω i ↦ Z n ω (subsetEnum (I₁ n) i)
  have hnull_tend := null_empirical_dev_tendsto_zero hmodel hI1 hI0 hα hb hc hδ hτ hcδ
    (ε / 8) (by linarith)
  have hG_Icc : Tendsto (fun n ↦ (G n).real (Set.Icc (-τ n) (τ n))) atTop (𝓝 0) := by
    rcases hG with hG_pos | hG_neg
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG_pos
        (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (Eventually.of_forall fun n ↦ prob_mono (hG_prob n) Set.Icc_subset_Iic_self)
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG_neg
        (Eventually.of_forall fun _ ↦ measureReal_nonneg) (Eventually.of_forall fun n ↦
          (prob_mono (hG_prob n) (s := Set.Icc (-τ n) (τ n)) fun _ hx ↦
            Set.notMem_Iio.mpr hx.1).trans_eq (prob_compl_eq (hG_prob n) measurableSet_Iio))
  have hsig_tend : Tendsto (fun n ↦ (P n).real {ω | ε / 8 < 1 - empTailProp (Z₁ n ω) (τ n)})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hG_Icc.div_const (ε / 8)) (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦ ?_)
    have hm := (isSignalMixtureModel_def (P n) (Z n) (W n) (I₁ n) (G n)).mp (hmodel n)
    have hmk := (empTailProp_markov (hP n) (hI1 n) (Z₁ n) (fun i ↦ hm.1 _)
      (fun i ↦ hm.2.2.2.2 _ (subsetEnum_mem (I₁ n) i)) (τ n) (by linarith : 0 < ε / 8)).2
    rwa [show {x : ℝ | τ n < |x|}ᶜ = Set.Icc (-τ n) (τ n) by
      ext x; simp [Set.mem_Icc, not_lt, abs_le]] at hmk
  have hd_tend : Tendsto (fun n ↦ 1 - 2 * stdGaussianSurv (τ n)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((tendsto_stdGaussianSurv_atTop.comp hτ).const_mul 2)
  let R : ℕ → ℝ := fun n ↦
    (P n).real {ω | ε / 8 < |empTailProp (Z₀ n ω) (τ n) - 2 * stdGaussianSurv (τ n)| /
      signalProp (p n) (I₁ n)} + (P n).real {ω | ε / 8 < 1 - empTailProp (Z₁ n ω) (τ n)}
  have hlower : ∀ᶠ n in atTop, 1 - R n ≤
      (P n).real {ω | (1 - ε) * signalProp (p n) (I₁ n) < hatPiDelta (Z n ω) δ (c n)} := by
    filter_upwards [hτ.eventually (eventually_gt_atTop 0),
      hd_tend.eventually (eventually_ge_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hcδ.eventually (eventually_le_nhds (by linarith : (0 : ℝ) < ε / 8))]
      with n hnτ hnhalf hncδ
    let A : Set (Ω n) := {ω | (1 - ε) * signalProp (p n) (I₁ n) < hatPiDelta (Z n ω) δ (c n)}
    let E₁ : Set (Ω n) := {ω | ε / 8 <
      |empTailProp (Z₀ n ω) (τ n) - 2 * stdGaussianSurv (τ n)| / signalProp (p n) (I₁ n)}
    let E₂ : Set (Ω n) := {ω | ε / 8 < 1 - empTailProp (Z₁ n ω) (τ n)}
    have hsub : Aᶜ ⊆ E₁ ∪ E₂ := fun ω hω ↦ by
      by_contra hnot; simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt, E₁, E₂] at hnot
      have hπ := signalProp_pos (hp n) (Finset.card_pos.mp (hI1 n))
      have hmul1 := mul_le_mul_of_nonneg_left (abs_le.mp ((div_le_iff₀ hπ).mp hnot.1)).1
        (sub_nonneg.mpr (signalProp_le_one (p n) (I₁ n)))
      have hterm1 : -(ε / 8 * signalProp (p n) (I₁ n)) ≤ (1 - signalProp (p n) (I₁ n)) *
          (empTailProp (Z₀ n ω) (τ n) - 2 * stdGaussianSurv (τ n)) := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ ε / 8) hπ.le, signalProp_nonneg (p n) (I₁ n)]
      have hterm2 := mul_le_mul_of_nonneg_left
        (by linarith [hnot.2] : -(ε / 8) ≤ empTailProp (Z₁ n ω) (τ n) - 1) hπ.le
      have hterm3 : c n * δ (τ n) ≤ ε / 8 * signalProp (p n) (I₁ n) := (div_le_iff₀ hπ).mp hncδ
      have hsp' := empTailProp_split (hp n) (Z n ω) (I₁ n) (τ n)
      have hgap := mul_lt_mul_of_pos_right
        (by nlinarith : 3 / 8 * ε < ε * (1 - 2 * stdGaussianSurv (τ n))) hπ
      exact hω (((lt_div_iff₀ (one_sub_two_mul_stdGaussianSurv_pos hnτ)).mpr
        (by nlinarith)).trans_le (le_hatPiDelta (Z n ω) hδ (hc n) hnτ))
    have h1 : 1 ≤ (P n).real A + (P n).real Aᶜ := by simpa [Set.union_compl_self,
      measureReal_def, (hP n).measure_univ] using measureReal_union_le (μ := P n) A Aᶜ
    linarith [(prob_mono (hP n) hsub).trans (measureReal_union_le E₁ E₂)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa [R] using tendsto_const_nhds.sub (hnull_tend.add hsig_tend))
    tendsto_const_nhds hlower (Eventually.of_forall fun n ↦ prob_le_one (hP n) _)

/-- Atom-free corollary of `generalMR_upper_bound` assuming `G_n(Iic (-τ_n)) → 1` and
`(G n).real {-τ_n} = 0`. -/
theorem generalMR_upper_bound_of_no_atom {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {p : ℕ → ℕ} {Z W : ∀ n, Ω n → Fin (p n) → ℝ}
    {I₁ : ∀ n, Finset (Fin (p n))} {G : ℕ → Measure ℝ} {δ : ℝ → ℝ} {α c τ : ℕ → ℝ}
    (hmodel : ∀ n, IsSignalMixtureModel (P n) (Z n) (W n) (I₁ n) (G n))
    (hI1 : ∀ n, 0 < (I₁ n).card) (hI0 : ∀ n, 0 < ((I₁ n)ᶜ : Finset (Fin (p n))).card)
    (hα : Tendsto α atTop (𝓝 0))
    (hb : ∀ n, (P n).real {ω | ENNReal.ofReal (c n) < nullStat (W n ω) δ} < α n)
    (hc : ∀ n, 0 ≤ c n) (hδ : ∀ t > 0, 0 < δ t) (hτ : Tendsto τ atTop atTop)
    (hcδ : Tendsto (fun n ↦ c n * δ (τ n) / signalProp (p n) (I₁ n)) atTop (𝓝 0))
    (hG_neg : Tendsto (fun n ↦ (G n).real (Set.Iic (-(τ n)))) atTop (𝓝 1))
    (hG_atom : ∀ n, (G n).real {-(τ n)} = 0) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω |
      (1 - ε) * signalProp (p n) (I₁ n) < hatPiDelta (Z n ω) δ (c n)}) atTop (𝓝 1) := by
  refine generalMR_upper_bound hmodel hI1 hI0 hα hb hc hδ hτ hcδ (Or.inr ?_)
  have hG_eq : ∀ n, 1 - (G n).real (Set.Iio (-(τ n))) = 1 - (G n).real (Set.Iic (-(τ n))) := by
    intro n
    have hGp := prob_signal_of_model ⟨_, (Finset.card_pos.mp (hI1 n)).choose_spec⟩ (hmodel n)
    have htop : ∀ u : Set ℝ, (G n) u ≠ ⊤ := fun u ↦ ne_top_of_le_ne_top ENNReal.one_ne_top
      ((measure_mono (Set.subset_univ u)).trans_eq hGp.measure_univ)
    rw [← Set.Iio_union_right, measureReal_union (μ := G n) (by simp) (measurableSet_singleton _)
      (htop _) (htop _), hG_atom n, add_zero]
  simp_rw [hG_eq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hG_neg

/-- Two-sided consistency `P((1 - ε) π ≤ π̂_δ < π) → 1` combining the lower and upper bounds
when `δ` is antitone on `(0, ∞)` and `α_n → 0`. -/
theorem generalMR_consistent {Ω Ω₀ : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (Ω₀ n)] {P : ∀ n, Measure (Ω n)} {P₀ : ∀ n, Measure (Ω₀ n)}
    {p : ℕ → ℕ} {Z W : ∀ n, Ω n → Fin (p n) → ℝ}
    {I₁ : ∀ n, Finset (Fin (p n))} {G : ℕ → Measure ℝ} {δ : ℝ → ℝ} {α c₀ c τ : ℕ → ℝ}
    {W₀ : ∀ n, Ω₀ n → Fin ((I₁ n)ᶜ : Finset (Fin (p n))).card → ℝ}
    (hmodel : ∀ n, IsSignalMixtureModel (P n) (Z n) (W n) (I₁ n) (G n))
    (hI1 : ∀ n, 0 < (I₁ n).card) (hI0 : ∀ n, 0 < ((I₁ n)ᶜ : Finset (Fin (p n))).card)
    (hδ : ∀ t > 0, 0 < δ t) (hδ_anti : AntitoneOn δ (Set.Ioi 0)) (hα : Tendsto α atTop (𝓝 0))
    (hc₀ : ∀ n, 0 ≤ c₀ n)
    (ha : ∀ n, (((I₁ n)ᶜ : Finset (Fin (p n))).card : ℝ) * c₀ n < (p n : ℝ) * c n)
    (hb₀ : ∀ n, (P₀ n).real {ω | ENNReal.ofReal (c₀ n) < nullStat (W₀ n ω) δ} < α n)
    (hb : ∀ n, (P n).real {ω | ENNReal.ofReal (c n) < nullStat (W n ω) δ} < α n)
    (hmatch : ∀ n, (P₀ n).map (W₀ n) =
      (P n).map (fun ω i ↦ Z n ω (subsetEnum ((I₁ n)ᶜ) i)))
    (hτ : Tendsto τ atTop atTop)
    (hcδ : Tendsto (fun n ↦ c n * δ (τ n) / signalProp (p n) (I₁ n)) atTop (𝓝 0))
    (hG : Tendsto (fun n ↦ (G n).real (Set.Iic (τ n))) atTop (𝓝 0) ∨
      Tendsto (fun n ↦ 1 - (G n).real (Set.Iio (-τ n))) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω |
      (1 - ε) * signalProp (p n) (I₁ n) ≤ hatPiDelta (Z n ω) δ (c n) ∧
        hatPiDelta (Z n ω) δ (c n) < signalProp (p n) (I₁ n)}) atTop (𝓝 1) := by
  intro ε hε
  have hp : ∀ n, 0 < p n := fun n ↦ Fin.pos (Finset.card_pos.mp (hI1 n)).choose
  have hP : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ prob_of_model (hp n) (hmodel n)
  have hc : ∀ n, 0 ≤ c n := fun n ↦ ((mul_pos_iff_of_pos_left (Nat.cast_pos.mpr (hp n))).mp
    ((mul_nonneg (Nat.cast_nonneg _) (hc₀ n)).trans_lt (ha n))).le
  have hupper := generalMR_upper_bound hmodel hI1 hI0 hα hb hc hδ hτ hcδ hG ε hε
  have hlower_tend : Tendsto (fun n ↦
      (P n).real {ω | hatPiDelta (Z n ω) δ (c n) < signalProp (p n) (I₁ n)}) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hα)
      tendsto_const_nhds (Eventually.of_forall fun n ↦ generalMR_lower_bound (hp n)
        (Finset.card_pos.mp (hI1 n)) (Finset.card_pos.mp (hI0 n)) hδ hδ_anti (hc₀ n) (ha n)
        (hb₀ n) (hmodel n) (hmatch n)) (Eventually.of_forall fun n ↦ prob_le_one (hP n) _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (hupper.add hlower_tend).sub_const 1) tendsto_const_nhds
    (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ prob_le_one (hP n) _)
  have hm := (isSignalMixtureModel_def (P n) (Z n) (W n) (I₁ n) (G n)).mp (hmodel n)
  have hmeas := (measurable_hatPiDelta hδ (hc n)).comp (Measurable.of_eval fun j ↦ hm.1 j)
  exact (prob_inter_ge (hP n) (measurableSet_lt measurable_const hmeas)
    (measurableSet_lt hmeas measurable_const)).trans (prob_mono (hP n) fun _ h ↦ ⟨h.1.le, h.2⟩)

/-! ### Adaptive Estimator Lower Bound (`Section 2.3`) -/

/-- Lower-bound coverage `P(π̂_adap < π) ≥ 1 - 2α` for `adapPiHat (Z ω) cHalf cOne`. -/
theorem adapPiHat_lower_bound {Ω Ω₀ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀]
    {P : Measure Ω} {P₀ : Measure Ω₀} {p : ℕ} (hp : 0 < p)
    {Z W : Ω → Fin p → ℝ} {I₁ : Finset (Fin p)} (hI1 : I₁.Nonempty)
    (hI0 : (I₁ᶜ : Finset (Fin p)).Nonempty) {G : Measure ℝ}
    {α cHalf₀ cHalf cOne₀ cOne : ℝ} (hcHalf₀ : 0 ≤ cHalf₀) (hcOne₀ : 0 ≤ cOne₀)
    (haHalf : (I₁ᶜ.card : ℝ) * cHalf₀ < (p : ℝ) * cHalf)
    (haOne : (I₁ᶜ.card : ℝ) * cOne₀ < (p : ℝ) * cOne)
    {W₀ : Ω₀ → Fin (I₁ᶜ : Finset (Fin p)).card → ℝ}
    (hbHalf₀ : P₀.real {ω | ENNReal.ofReal cHalf₀ <
      nullStat (W₀ ω) (thetaBoundingFun (1 / 2))} < α)
    (hbOne₀ : P₀.real {ω | ENNReal.ofReal cOne₀ <
      nullStat (W₀ ω) (thetaBoundingFun 1)} < α)
    (hmodel : IsSignalMixtureModel P Z W I₁ G)
    (hmatch : P₀.map W₀ = P.map (fun ω i ↦ Z ω (subsetEnum (I₁ᶜ) i))) :
    1 - 2 * α ≤ P.real {ω | adapPiHat (Z ω) cHalf cOne < signalProp p I₁} := by
  have hP := prob_of_model hp hmodel
  have hZ := Measurable.of_eval fun j ↦ ((isSignalMixtureModel_def P Z W I₁ G).mp hmodel).1 j
  have hpos : ∀ θ t, 0 < thetaBoundingFun θ t := thetaBoundingFun_pos
  have hcHalf : 0 ≤ cHalf := ((mul_pos_iff_of_pos_left (Nat.cast_pos.mpr hp)).mp
    ((mul_nonneg (Nat.cast_nonneg _) hcHalf₀).trans_lt haHalf)).le
  have hcOne : 0 ≤ cOne := ((mul_pos_iff_of_pos_left (Nat.cast_pos.mpr hp)).mp
    ((mul_nonneg (Nat.cast_nonneg _) hcOne₀).trans_lt haOne)).le
  have hlbHalf := generalMR_lower_bound hp hI1 hI0 (fun _ _ ↦ hpos _ _)
    ((antitone_thetaBoundingFun (by norm_num)).antitoneOn _) hcHalf₀ haHalf hbHalf₀ hmodel hmatch
  have hlbOne := generalMR_lower_bound hp hI1 hI0 (fun _ _ ↦ hpos _ _)
    ((antitone_thetaBoundingFun zero_le_one).antitoneOn _) hcOne₀ haOne hbOne₀ hmodel hmatch
  let A : Set Ω := {ω | hatPiDelta (Z ω) (thetaBoundingFun (1 / 2)) cHalf < signalProp p I₁}
  let B : Set Ω := {ω | hatPiDelta (Z ω) (thetaBoundingFun 1) cOne < signalProp p I₁}
  have hA : MeasurableSet A := measurableSet_lt
    ((measurable_hatPiDelta (fun t _ ↦ hpos (1 / 2) t) hcHalf).comp hZ) measurable_const
  have hB : MeasurableSet B := measurableSet_lt
    ((measurable_hatPiDelta (fun t _ ↦ hpos 1 t) hcOne).comp hZ) measurable_const
  rw [show {ω | adapPiHat (Z ω) cHalf cOne < signalProp p I₁} = A ∩ B by
    ext ω; simp [A, B, adapPiHat_def, max_lt_iff]]
  linarith [prob_inter_ge hP hA hB]

/-- Adaptive upper-bound inheritance from `π̂_{0.5}` (`Section 2.3`): if `π̂_{0.5}` achieves
asymptotic upper-bound coverage, so does `π̂_adap = max {π̂_{0.5}, π̂_1}`. -/
theorem adapPiHat_upper_bound_of_half {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} (hP : ∀ n, IsProbabilityMeasure (P n)) {p : ℕ → ℕ}
    {Z : ∀ n, Ω n → Fin (p n) → ℝ} {I₁ : ∀ n, Finset (Fin (p n))} {cHalf cOne : ℕ → ℝ}
    {ε : ℝ} (hHalf : Tendsto (fun n ↦ (P n).real {ω | (1 - ε) * signalProp (p n) (I₁ n) <
      hatPiDelta (Z n ω) (thetaBoundingFun (1 / 2)) (cHalf n)}) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (P n).real {ω |
      (1 - ε) * signalProp (p n) (I₁ n) < adapPiHat (Z n ω) (cHalf n) (cOne n)})
      atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hHalf tendsto_const_nhds
    (Eventually.of_forall fun n ↦ prob_mono (hP n) fun ω hω ↦ by
      dsimp only [Set.mem_ofPred_eq] at hω ⊢
      rw [adapPiHat_def]
      exact lt_of_lt_of_le hω (le_max_left _ _))
    (Eventually.of_forall fun n ↦ prob_le_one (hP n) _)

/-- Adaptive upper-bound inheritance from `π̂_1` (`Section 2.3`): if `π̂_1` achieves asymptotic
upper-bound coverage, so does `π̂_adap = max {π̂_{0.5}, π̂_1}`. -/
theorem adapPiHat_upper_bound_of_one {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} (hP : ∀ n, IsProbabilityMeasure (P n)) {p : ℕ → ℕ}
    {Z : ∀ n, Ω n → Fin (p n) → ℝ} {I₁ : ∀ n, Finset (Fin (p n))} {cHalf cOne : ℕ → ℝ}
    {ε : ℝ} (hOne : Tendsto (fun n ↦ (P n).real {ω | (1 - ε) * signalProp (p n) (I₁ n) <
      hatPiDelta (Z n ω) (thetaBoundingFun 1) (cOne n)}) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (P n).real {ω |
      (1 - ε) * signalProp (p n) (I₁ n) < adapPiHat (Z n ω) (cHalf n) (cOne n)})
      atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hOne tendsto_const_nhds
    (Eventually.of_forall fun n ↦ prob_mono (hP n) fun ω hω ↦ by
      dsimp only [Set.mem_ofPred_eq] at hω ⊢
      rw [adapPiHat_def]
      exact lt_of_lt_of_le hω (le_max_right _ _))
    (Eventually.of_forall fun n ↦ prob_le_one (hP n) _)

/-- MAC regime threshold comparison (`Section 2.3`, line 310): when the survival-inverse
arguments `piVal² / (ρ L)` and `piVal / √L` lie in `(0, 1)`, the `θ = 1/2` signal-intensity
threshold is at most the `θ = 1` threshold if and only if `ρ ≤ piVal / √L`. -/
theorem stdGaussianSurvInv_half_le_one_iff {piVal ρ L : ℝ} (hpi : 0 < piVal) (hρ : 0 < ρ)
    (hL : 0 < L) (h1 : piVal ^ 2 / (ρ * L) < 1) (h2 : piVal / Real.sqrt L < 1) :
    stdGaussianSurvInv (piVal ^ 2 / (ρ * L)) ≤ stdGaussianSurvInv (piVal / Real.sqrt L) ↔
      ρ ≤ piVal / Real.sqrt L := by
  have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hu1 : piVal ^ 2 / (ρ * L) ∈ Set.Ioo 0 1 := ⟨by positivity, h1⟩
  have hu2 : piVal / Real.sqrt L ∈ Set.Ioo 0 1 := ⟨by positivity, h2⟩
  rw [strictAntiOn_stdGaussianSurvInv.le_iff_ge hu1 hu2,
    div_le_div_iff₀ hsL (mul_pos hρ hL), le_div_iff₀ hsL]
  have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL.le
  rw [show piVal * (ρ * L) = (piVal * Real.sqrt L) * (ρ * Real.sqrt L) by
      calc piVal * (ρ * L) = piVal * (ρ * (Real.sqrt L * Real.sqrt L)) := by rw [hsq]
        _ = (piVal * Real.sqrt L) * (ρ * Real.sqrt L) := by ring,
    show piVal ^ 2 * Real.sqrt L = (piVal * Real.sqrt L) * piVal by ring]
  exact mul_le_mul_iff_right₀ (mul_pos hpi hsL)

/-- Strict MAC regime threshold comparison (`Section 2.3`, line 310): the `θ = 1` threshold is
strictly smaller than the `θ = 1/2` threshold if and only if `piVal / √L < ρ`. -/
theorem stdGaussianSurvInv_one_lt_half_iff {piVal ρ L : ℝ} (hpi : 0 < piVal) (hρ : 0 < ρ)
    (hL : 0 < L) (h1 : piVal ^ 2 / (ρ * L) < 1) (h2 : piVal / Real.sqrt L < 1) :
    stdGaussianSurvInv (piVal / Real.sqrt L) < stdGaussianSurvInv (piVal ^ 2 / (ρ * L)) ↔
      piVal / Real.sqrt L < ρ := by
  simpa only [not_le] using not_congr (stdGaussianSurvInv_half_le_one_iff hpi hρ hL h1 h2)

/-! ### Non-Vacuity Witness -/

/-- Jointly inhabits the signal-mixture model, `0 < π < 1`, monotonicity and positivity of `δ`,
and strict bounding properties (a) and (b) on a concrete 4-dimensional Gaussian product space. -/
theorem exists_signalMixtureModel_nonvacuous :
    ∃ (P : Measure (Fin 4 → ℝ)) (Z W : (Fin 4 → ℝ) → Fin 4 → ℝ)
      (I₁ : Finset (Fin 4)) (G : Measure ℝ) (δ : ℝ → ℝ) (α c₀ c : ℝ),
      IsProbabilityMeasure P ∧ I₁.Nonempty ∧ (I₁ᶜ : Finset (Fin 4)).Nonempty ∧
      IsSignalMixtureModel P Z W I₁ G ∧ 0 < signalProp 4 I₁ ∧ signalProp 4 I₁ < 1 ∧
      (∀ t > 0, 0 < δ t) ∧ AntitoneOn δ (Set.Ioi 0) ∧ 0 < α ∧ α ≤ 1 ∧ 0 ≤ c₀ ∧
      ((I₁ᶜ : Finset (Fin 4)).card : ℝ) * c₀ < (4 : ℝ) * c ∧
      P.real {ω | ENNReal.ofReal c₀ < nullStat (fun i ↦ W ω (subsetEnum (I₁ᶜ) i)) δ} < α ∧
      P.real {ω | ENNReal.ofReal c < nullStat (W ω) δ} < α := by
  let P : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 ↦ gaussianReal 0 1
  let Z : (Fin 4 → ℝ) → Fin 4 → ℝ := fun ω j ↦ if j = 0 then ω 0 + 4 else ω j
  let I₁ : Finset (Fin 4) := {0}
  let δ : ℝ → ℝ := fun _ ↦ 1
  have hnull : ∀ {m : ℕ} (v : Fin m → ℝ), nullStat v δ ≤ ENNReal.ofReal 1 := fun v ↦ by
    rw [nullStat_le_ofReal_iff zero_le_one]; intro t ht
    rw [show δ t = 1 from rfl, div_one, abs_le]
    constructor <;> linarith [empTailProp_nonneg v t, empTailProp_le_one v t,
      stdGaussianSurv_pos t, one_sub_two_mul_stdGaussianSurv_pos ht]
  refine ⟨P, Z, id, I₁, gaussianReal 4 1, δ, 1 / 2, 1, 1, inferInstance,
    ⟨0, Finset.mem_singleton_self 0⟩, ⟨1, by decide⟩, ?_, ?_, ?_, fun _ _ ↦ zero_lt_one,
    fun _ _ _ _ _ ↦ le_rfl, by norm_num, by norm_num, zero_le_one, ?_, ?_, ?_⟩
  · rw [isSignalMixtureModel_def]
    have hW : ∀ j : Fin 4, HasLaw (fun ω : Fin 4 → ℝ ↦ ω j) (gaussianReal 0 1) P :=
      fun j ↦ ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
    refine ⟨fun j ↦ ?_, fun j ↦ measurable_pi_apply j, hW, ?_, fun j hj ↦ ?_⟩
    · dsimp [Z]; split_ifs
      · exact (measurable_pi_apply 0).add measurable_const
      · exact measurable_pi_apply j
    · exact congrArg P.map (funext fun ω ↦ funext fun ⟨j, hj⟩ ↦ by
        have hj0 : j ≠ 0 := by simpa [I₁] using hj
        simp [Z, hj0])
    · rw [Finset.mem_singleton] at hj; subst hj
      rw [show (fun ω : Fin 4 → ℝ ↦ Z ω 0) = fun ω ↦ ω 0 + 4 by ext ω; simp [Z]]
      simpa using gaussianReal_add_const (hW 0) 4
  · rw [signalProp_def]; simp [I₁]
  · rw [signalProp_def]; norm_num [I₁]
  · rw [show (I₁ᶜ : Finset (Fin 4)).card = 3 by decide]; norm_num
  · rw [show {ω : Fin 4 → ℝ | ENNReal.ofReal 1 < nullStat (fun i ↦ id ω (subsetEnum (I₁ᶜ) i))
      δ} = ∅ by ext ω; simpa using hnull _, measureReal_empty]; norm_num
  · rw [show {ω : Fin 4 → ℝ | ENNReal.ofReal 1 < nullStat (id ω) δ} = ∅ by
      ext ω; simpa using hnull _, measureReal_empty]; norm_num

end Papers.arxiv_2102_09053
