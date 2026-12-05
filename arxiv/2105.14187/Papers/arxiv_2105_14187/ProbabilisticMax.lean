module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mirasierra, Martina Mammarella,
   Fabrizio Dabbene, Teodoro Alamo, "Prediction error quantification through probabilistic
   scaling -- EXTENDED VERSION", arXiv:2105.14187, https://arxiv.org/abs/2105.14187. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2105_14187.GeneralizedMax

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Probabilistic Maximization and Sample Complexity Bounds

Formalization of Section 2 (`Uncertainty quantification using probabilistic maximization`) of
Mirasierra, Mammarella, Dabbene, and Alamo (`arXiv:2105.14187`): right-tail quantile thresholds,
`Property 1` (`property_generalizedMax`, `property_generalizedMax_ge`,
`property_generalizedMax_of_isGeneralizedMax`), Tempo–Bai–Dabbene `r = 1` bounds
(`tempo_bai_dabbene_bound`, `tempo_bai_dabbene_error_bound`), Alamo et al. (2015) and Lemma 1
sample complexity bounds (`binomialCdf_le_of_alamo_bound`, `sub_one_div_lt_of_alamo_bound`,
`lemma_complexity_bound_mitad_epsilon`, `lemma_complexity_bound_mitad_epsilon_sharp`),
`Algorithm 1` / `Corollary 1` (`corollary_A`, `corollary_A_ge`), and the Section 2.1 numerical
example and non-degenerate witness (`exists_nondegenerate_corollary_A_witness`).

## Main declarations

- `Papers.arxiv_2105_14187.tailExceedanceThreshold`,
  `Papers.arxiv_2105_14187.measureReal_Ioi_tailExceedanceThreshold_le`,
  `Papers.arxiv_2105_14187.le_measureReal_Ici_tailExceedanceThreshold`
- `Papers.arxiv_2105_14187.property_generalizedMax`,
  `Papers.arxiv_2105_14187.property_generalizedMax_pi`,
  `Papers.arxiv_2105_14187.nullMeasurableSet_measureReal_Ioi_generalizedMax_le`,
  `Papers.arxiv_2105_14187.property_generalizedMax_ge`,
  `Papers.arxiv_2105_14187.property_generalizedMax_of_isGeneralizedMax`
- `Papers.arxiv_2105_14187.tempo_bai_dabbene_bound`,
  `Papers.arxiv_2105_14187.tempo_bai_dabbene_error_bound`
- `Papers.arxiv_2105_14187.binomialCdf_le_of_alamo_bound`,
  `Papers.arxiv_2105_14187.sub_one_div_lt_of_alamo_bound`
- `Papers.arxiv_2105_14187.sampleComplexityBound`,
  `Papers.arxiv_2105_14187.sharpSampleComplexityBound`, `Papers.arxiv_2105_14187.sampleRank`,
  `Papers.arxiv_2105_14187.lemma_complexity_bound_mitad_epsilon`,
  `Papers.arxiv_2105_14187.lemma_complexity_bound_mitad_epsilon_sharp`
- `Papers.arxiv_2105_14187.fixedSizeProbabilisticBound`, `Papers.arxiv_2105_14187.corollary_A`,
  `Papers.arxiv_2105_14187.corollary_A_of_le_exp`, `Papers.arxiv_2105_14187.corollary_A_ge`,
  `Papers.arxiv_2105_14187.exists_nondegenerate_corollary_A_witness`
- `Papers.arxiv_2105_14187.example1Predictor`, `Papers.arxiv_2105_14187.example1Model`,
  `Papers.arxiv_2105_14187.example1_residual_eq`,
  `Papers.arxiv_2105_14187.example1_sample_params`

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

namespace Papers.arxiv_2105_14187

/-! ### Right-tail quantile threshold -/

section TailThreshold

/-- Right-tail threshold $t^*(\mu, \varepsilon) = \inf \{t \in \mathbb{R} \mid \mu((t, \infty))
\le \varepsilon\}$. -/
noncomputable def tailExceedanceThreshold (μ : Measure ℝ) (ε : ℝ) : ℝ :=
  sInf {t : ℝ | μ.real (Set.Ioi t) ≤ ε}

/-- Definitional unfolding of `tailExceedanceThreshold`. -/
lemma tailExceedanceThreshold_def (μ : Measure ℝ) (ε : ℝ) :
    tailExceedanceThreshold μ ε = sInf {t : ℝ | μ.real (Set.Ioi t) ≤ ε} := rfl

private lemma tailThresholdSet_nonempty {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ε : ℝ} (hε0 : 0 < ε) : {t : ℝ | μ.real (Set.Ioi t) ≤ ε}.Nonempty := by
  have hiInter : (⋂ n : ℕ, Set.Ioi (n : ℝ)) = ∅ := by
    ext x; simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
    obtain ⟨n, hn⟩ := exists_nat_gt x; exact ⟨n, hn.le⟩
  have htend := tendsto_measure_iInter_atTop (fun _ : ℕ ↦ measurableSet_Ioi.nullMeasurableSet)
    (fun _ _ hmn ↦ Set.Ioi_subset_Ioi (Nat.cast_le.mpr hmn)) ⟨0, measure_ne_top μ _⟩
  rw [hiInter, measure_empty] at htend
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend).eventually (Iio_mem_nhds hε0))
  exact ⟨(N : ℝ), (hN N le_rfl).le⟩

private lemma tailThresholdSet_bddBelow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ε : ℝ} (hε1 : ε < 1) : BddBelow {t : ℝ | μ.real (Set.Ioi t) ≤ ε} := by
  have hiUnion : (⋃ n : ℕ, Set.Ioi (-(n : ℝ))) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_Ioi, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (-x); exact ⟨n, by linarith⟩
  have htend := tendsto_measure_iUnion_atTop (μ := μ)
    (fun _ _ hmn ↦ Set.Ioi_subset_Ioi (neg_le_neg (Nat.cast_le.mpr hmn)))
  rw [hiUnion, measure_univ] at htend
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp htend).eventually (Ioi_mem_nhds hε1))
  refine ⟨-(N : ℝ), fun t ht ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hmono_meas := measureReal_mono (μ := μ) (Set.Ioi_subset_Ioi hlt.le)
  have hgt : ε < μ.real (Set.Ioi (-(N : ℝ))) := hN N le_rfl
  linarith [show μ.real (Set.Ioi t) ≤ ε from ht]

private lemma inv_nat_add_one_anti {m n : ℕ} (hmn : m ≤ n) :
    1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)

/-- By right-continuity of upper tail probabilities, `μ.real (Set.Ioi t*) ≤ ε`. -/
theorem measureReal_Ioi_tailExceedanceThreshold_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ε : ℝ} (hε0 : 0 < ε) :
    μ.real (Set.Ioi (tailExceedanceThreshold μ ε)) ≤ ε := by
  set tStar := tailExceedanceThreshold μ ε
  have hne := tailThresholdSet_nonempty (μ := μ) hε0
  have hiUnion : (⋃ n : ℕ, Set.Ioi (tStar + 1 / ((n : ℝ) + 1))) = Set.Ioi tStar := by
    ext x; simp only [mem_iUnion, mem_Ioi]
    refine ⟨fun ⟨n, hn⟩ ↦ by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) from by positivity],
      fun hx ↦ ?_⟩
    have hpos : 0 < x - tStar := sub_pos.mpr hx
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (x - tStar))
    have h1 : 1 < (n : ℝ) * (x - tStar) := (div_lt_iff₀ hpos).mp hn
    have h3 : 1 / ((n : ℝ) + 1) < x - tStar := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    exact ⟨n, by linarith⟩
  have hmono : Monotone (fun n : ℕ ↦ Set.Ioi (tStar + 1 / ((n : ℝ) + 1))) := fun _ _ hmn ↦
    Set.Ioi_subset_Ioi (by linarith [inv_nat_add_one_anti hmn])
  have htend := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hiUnion] at htend
  refine le_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp htend) fun n ↦ ?_
  have hlt : tStar < tStar + 1 / ((n : ℝ) + 1) := by
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) from by positivity]
  obtain ⟨tn, htn_mem, htn_lt⟩ := exists_lt_of_csInf_lt hne hlt
  exact (measureReal_mono (Set.Ioi_subset_Ioi htn_lt.le)).trans htn_mem

/-- Any threshold `t` with `ε < μ.real (Set.Ioi t)` lies strictly below
`tailExceedanceThreshold μ ε`. -/
theorem lt_tailExceedanceThreshold_of_lt_measureReal_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ε t : ℝ} (hε0 : 0 < ε) (ht : ε < μ.real (Set.Ioi t)) :
    t < tailExceedanceThreshold μ ε := by
  by_contra hle; push Not at hle
  have hmono := measureReal_mono (μ := μ) (Set.Ioi_subset_Ioi hle)
  have hbound := measureReal_Ioi_tailExceedanceThreshold_le (μ := μ) hε0
  linarith

/-- By inner intersection of open rays, `[t*, ∞)` has probability at least `ε`. -/
theorem le_measureReal_Ici_tailExceedanceThreshold {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ε : ℝ} (hε1 : ε < 1) :
    ε ≤ μ.real (Set.Ici (tailExceedanceThreshold μ ε)) := by
  set tStar := tailExceedanceThreshold μ ε
  have hbdd := tailThresholdSet_bddBelow (μ := μ) hε1
  have hiInter : (⋂ n : ℕ, Set.Ioi (tStar - 1 / ((n : ℝ) + 1))) = Set.Ici tStar := by
    ext x; simp only [mem_iInter, mem_Ioi, mem_Ici]
    refine ⟨fun hx ↦ ?_,
      fun hx n ↦ by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) from by positivity]⟩
    by_contra hlt; push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (tStar - x))
    have hpos : 0 < tStar - x := sub_pos.mpr hlt
    have h1 : 1 < (n : ℝ) * (tStar - x) := (div_lt_iff₀ hpos).mp hn
    have h3 : 1 / ((n : ℝ) + 1) < tStar - x := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    linarith [hx n]
  have hanti : Antitone (fun n : ℕ ↦ Set.Ioi (tStar - 1 / ((n : ℝ) + 1))) := fun _ _ hmn ↦
    Set.Ioi_subset_Ioi (by linarith [inv_nat_add_one_anti hmn])
  have htend := tendsto_measure_iInter_atTop
    (fun _ : ℕ ↦ measurableSet_Ioi.nullMeasurableSet) hanti ⟨0, measure_ne_top μ _⟩
  rw [hiInter] at htend
  refine ge_of_tendsto' ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp htend) fun n ↦ ?_
  have hlt : tStar - 1 / ((n : ℝ) + 1) < tStar := by
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) from by positivity]
  exact le_of_lt (not_le.mp fun hmem ↦ not_lt_of_ge (csInf_le hbdd hmem) hlt)

end TailThreshold

/-! ### Probabilistic maximization (`Property 1` and Tempo–Bai–Dabbene bound) -/

section ProbabilisticMax

private lemma indicator_hasLaw_bernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : HasLaw X μ P) (tStar : ℝ) :
    let pStar : unitInterval := ⟨μ.real (Set.Ici tStar), measureReal_nonneg, measureReal_le_one⟩
    HasLaw (fun ω ↦ if tStar ≤ X ω then (1 : ℕ) else 0) Ber((1 : ℕ), 0, pStar) P := by
  intro pStar
  let f : ℝ → ℕ := fun x ↦ if tStar ≤ x then 1 else 0
  have hf_meas : Measurable f := Measurable.ite measurableSet_Ici measurable_const measurable_const
  refine ⟨hf_meas.comp_aemeasurable hX.aemeasurable, ?_⟩
  change Measure.map (f ∘ X) P = Ber((1 : ℕ), 0, pStar)
  rw [← AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable hX.aemeasurable, hX.map_eq,
    ← binomial_one_eq_bernoulliMeasure]
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  rw [map_measureReal_apply hf_meas (measurableSet_singleton k)]
  match k with
  | 0 =>
    rw [show f ⁻¹' {0} = (Set.Ici tStar)ᶜ by ext x; simp [f], measureReal_def,
      measure_compl measurableSet_Ici (measure_ne_top μ _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      binomial_real_zero]
    simp [pStar, measureReal_def]
  | 1 => rw [show f ⁻¹' {1} = Set.Ici tStar by ext x; simp [f], binomial_real_self]; simp [pStar]
  | k + 2 =>
    have hpre : f ⁻¹' {k + 2} = ∅ := by
      ext x; simp only [f, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      intro h; split_ifs at h; omega
    rw [hpre, measureReal_empty, binomial_real_singleton, Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- **Property 1 (`Property:Generalized:Max`)**: given `ε ∈ (0, 1)`, `δ ∈ (0, 1)`, and
`1 ≤ r ≤ N` with `binomialCdf (r - 1) N ε ≤ δ`, for `N` i.i.d. scalar samples `Q` with law `μ`,
the bad event `ε < μ.real (Set.Ioi (generalizedMax r fun i ↦ Q i ω))` has probability `≤ δ`. -/
theorem property_generalizedMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {r N : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N)
    (hbin : binomialCdf (r - 1) N ε ≤ δ)
    {Q : Fin N → Ω → ℝ} (hQ_indep : iIndepFun Q P) (hQ_law : ∀ i : Fin N, HasLaw (Q i) μ P) :
    P.real {ω : Ω | ε < μ.real (Set.Ioi (generalizedMax r fun i ↦ Q i ω))} ≤ δ := by
  have hpStar_ge := le_measureReal_Ici_tailExceedanceThreshold (μ := μ) hε1
  generalize htStar_def : tailExceedanceThreshold μ ε = tStar at hpStar_ge ⊢
  let pStar : unitInterval := ⟨μ.real (Set.Ici tStar), measureReal_nonneg, measureReal_le_one⟩
  let f : ℝ → ℕ := fun x ↦ if tStar ≤ x then 1 else 0
  have hf_meas : Measurable f := Measurable.ite measurableSet_Ici measurable_const measurable_const
  let ind : Fin N → Ω → ℕ := fun i ω ↦ f (Q i ω)
  have hsum_law : HasLaw (fun ω ↦ ∑ i : Fin N, ind i ω) Bin(N, pStar) P := by
    have hraw := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
      (hQ_indep.comp (fun _ ↦ f) (fun _ ↦ hf_meas))
      (fun i ↦ indicator_hasLaw_bernoulli (hQ_law i) tStar)
    rwa [Fintype.card_fin N] at hraw
  have hsub : {ω : Ω | ε < μ.real (Set.Ioi (generalizedMax r fun i ↦ Q i ω))} ⊆
      {ω : Ω | ∑ i : Fin N, ind i ω ≤ r - 1} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    have hlt_tStar : generalizedMax r (fun i ↦ Q i ω) < tStar := by
      rw [← htStar_def]; exact lt_tailExceedanceThreshold_of_lt_measureReal_Ioi hε0 hω
    have hcard_le := (generalizedMax_le_iff hr1 (by simpa using hrN) (fun i ↦ Q i ω)
      (generalizedMax r fun i ↦ Q i ω)).mp le_rfl
    rw [show ∑ i : Fin N, ind i ω = (Finset.univ.filter fun i : Fin N ↦ tStar ≤ Q i ω).card by
      rw [Finset.card_filter]]
    refine (Finset.card_le_card fun i hi ↦ ?_).trans hcard_le
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_of_lt_of_le hlt_tStar hi
  have hsum_real :
      P.real {ω : Ω | ∑ i : Fin N, ind i ω ≤ r - 1} = binomialCdf (r - 1) N (pStar : ℝ) := by
    change P.real ((fun ω ↦ ∑ i : Fin N, ind i ω) ⁻¹' Set.Iic (r - 1)) = _
    rw [binomialCdf_eq_binomial_real, measureReal_def, measureReal_def, ← hsum_law.map_eq,
      Measure.map_apply_of_aemeasurable hsum_law.aemeasurable measurableSet_Iic]
  calc P.real {ω : Ω | ε < μ.real (Set.Ioi (generalizedMax r fun i ↦ Q i ω))}
      ≤ P.real {ω : Ω | ∑ i : Fin N, ind i ω ≤ r - 1} := measureReal_mono hsub
    _ = binomialCdf (r - 1) N (pStar : ℝ) := hsum_real
    _ ≤ binomialCdf (r - 1) N ε := binomialCdf_anti_prob (r - 1) N hε0.le hpStar_ge pStar.2.2
    _ ≤ δ := hbin

/-- Product-measure specialization of **Property 1** on `Measure.pi (fun _ : Fin N ↦ μ)`. -/
theorem property_generalizedMax_pi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {r N : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N)
    (hbin : binomialCdf (r - 1) N ε ≤ δ) :
    (Measure.pi fun _ : Fin N ↦ μ).real
        {q : Fin N → ℝ | ε < μ.real (Set.Ioi (generalizedMax r q))} ≤ δ :=
  property_generalizedMax hε0 hε1 hr1 hrN hbin (iIndepFun_pi fun _ ↦ aemeasurable_id)
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩

/-- Null-measurability of `{ω | μ.real (Set.Ioi (generalizedMax r fun i ↦ Q i ω)) ≤ ε}`. -/
theorem nullMeasurableSet_measureReal_Ioi_generalizedMax_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {μ : Measure ℝ} [IsFiniteMeasure μ] {ε : ℝ} {r N : ℕ}
    {Q : Fin N → Ω → ℝ} (hQ_meas : ∀ i : Fin N, AEMeasurable (Q i) P) :
    NullMeasurableSet {ω : Ω | μ.real (Set.Ioi (generalizedMax r fun i ↦ Q i ω)) ≤ ε} P := by
  have hanti : Antitone (fun t : ℝ ↦ μ.real (Set.Ioi t)) :=
    fun _ _ hab ↦ measureReal_mono (Set.Ioi_subset_Ioi hab)
  exact ((hanti.measurable.comp (measurable_generalizedMax N r)).comp_aemeasurable
    (AEMeasurable.of_eval hQ_meas)).nullMeasurable measurableSet_Iic

/-- Positive `1 - δ` confidence form of **Property 1 (`Property:Generalized:Max`)**. -/
theorem property_generalizedMax_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {r N : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N)
    (hbin : binomialCdf (r - 1) N ε ≤ δ)
    {Q : Fin N → Ω → ℝ} (hQ_indep : iIndepFun Q P) (hQ_law : ∀ i : Fin N, HasLaw (Q i) μ P) :
    1 - δ ≤ P.real {ω : Ω | μ.real (Set.Ioi (generalizedMax r fun i ↦ Q i ω)) ≤ ε} := by
  let good : Set Ω := {ω : Ω | μ.real (Set.Ioi (generalizedMax r fun i ↦ Q i ω)) ≤ ε}
  let B : Set Ω := toMeasurable P good
  have hsub_compl : Bᶜ ⊆ {ω : Ω | ε < μ.real (Set.Ioi (generalizedMax r fun i ↦ Q i ω))} :=
    fun ω hω ↦ by simpa [good] using show ω ∉ good from fun hg ↦ hω (subset_toMeasurable P good hg)
  have hB_compl := (measureReal_mono hsub_compl).trans
    (property_generalizedMax hε0 hε1 hr1 hrN hbin hQ_indep hQ_law)
  rw [measureReal_def, measure_compl (measurableSet_toMeasurable P good) (measure_ne_top P B),
    measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one, measure_toMeasurable good] at hB_compl
  linarith [show P.real good = (P good).toReal from rfl]

/-- **Property 1 (`Property:Generalized:Max`)** for any `v ω` realizing `IsGeneralizedMax`. -/
theorem property_generalizedMax_of_isGeneralizedMax {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {r N : ℕ} (hr1 : 1 ≤ r) (hrN : r ≤ N)
    (hbin : binomialCdf (r - 1) N ε ≤ δ)
    {Q : Fin N → Ω → ℝ} (hQ_indep : iIndepFun Q P) (hQ_law : ∀ i : Fin N, HasLaw (Q i) μ P)
    {v : Ω → ℝ} (hv : ∀ ω : Ω, IsGeneralizedMax r (fun i ↦ Q i ω) (v ω)) :
    P.real {ω : Ω | ε < μ.real (Set.Ioi (v ω))} ≤ δ := by
  have hrCard : r ≤ Fintype.card (Fin N) := by simpa using hrN
  have hsub : {ω : Ω | ε < μ.real (Set.Ioi (v ω))} ⊆
      {ω : Ω | ε < μ.real (Set.Ioi (generalizedMax r fun i ↦ Q i ω))} := fun ω hω ↦
    lt_of_lt_of_le hω (measureReal_mono
      (Set.Ioi_subset_Ioi (generalizedMax_le_of_isGeneralizedMax hr1 hrCard (hv ω))))
  exact (measureReal_mono hsub).trans (property_generalizedMax hε0 hε1 hr1 hrN hbin hQ_indep hQ_law)

private lemma binomialCdf_zero_le_of_bound {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    {N : ℕ} (hN : (1 / ε) * Real.log (1 / δ) ≤ (N : ℝ)) :
    binomialCdf 0 N ε ≤ δ := by
  rw [binomialCdf_zero]
  have hpow : (1 - ε) ^ N ≤ Real.exp (-ε * (N : ℝ)) := by
    calc (1 - ε) ^ N ≤ (Real.exp (-ε)) ^ N :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-ε)]) N
      _ = Real.exp (-ε * (N : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hlog_le : Real.log (1 / δ) ≤ ε * (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hN hε0.le
    have hcancel : ε * ((1 / ε) * Real.log (1 / δ)) = Real.log (1 / δ) := by field_simp [hε0.ne']
    linarith
  calc (1 - ε) ^ N ≤ Real.exp (-ε * (N : ℝ)) := hpow
    _ ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith)
    _ = δ := by rw [one_div δ, Real.log_inv, neg_neg, Real.exp_log hδ0]

/-- **Tempo–Bai–Dabbene (1997) bound (`\eqref{eq:bai}`, `r = 1`)**. -/
theorem tempo_bai_dabbene_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    {N : ℕ} (hN1 : 1 ≤ N) (hN : (1 / ε) * Real.log (1 / δ) ≤ (N : ℝ))
    {Q : Fin N → Ω → ℝ} (hQ_indep : iIndepFun Q P) (hQ_law : ∀ i : Fin N, HasLaw (Q i) μ P) :
    P.real {ω : Ω | ε < μ.real (Set.Ioi (generalizedMax 1 fun i ↦ Q i ω))} ≤ δ :=
  property_generalizedMax hε0 hε1 le_rfl hN1
    (binomialCdf_zero_le_of_bound hε0 hε1 hδ0 hN) hQ_indep hQ_law

end ProbabilisticMax

/-! ### Alamo et al. (2015) sample-size bound (`\eqref{ineq:lower:bound:on:N}`) -/

section AlamoBound

private lemma sub_one_sub_log_mono {a b : ℝ} (ha1 : 1 ≤ a) (hab : a ≤ b) :
    a - 1 - Real.log a ≤ b - 1 - Real.log b := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlog_sub : Real.log b - Real.log a = Real.log (b / a) :=
    (Real.log_div hb0.ne' ha0.ne').symm
  have hlog_le : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  have hquot : b / a - 1 = (b - a) / a := by field_simp [ha0.ne']
  have hdiv_le : (b - a) / a ≤ b - a := div_le_self (sub_nonneg.mpr hab) ha1
  linarith

/-- **Alamo et al. (2015) Corollary 1 (`\eqref{ineq:lower:bound:on:N}`)**: if
$\varepsilon N \ge r - 1 + \ln(1 / \delta) + \sqrt{2(r - 1)\ln(1 / \delta)}$ with $r \ge 1$ and
$\varepsilon, \delta \in (0, 1)$, then $\mathbf{B}(r - 1; N, \varepsilon) \le \delta$. -/
theorem binomialCdf_le_of_alamo_bound {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {r N : ℕ} (hr1 : 1 ≤ r)
    (hN : ((r - 1 : ℕ) : ℝ) + Real.log (1 / δ) +
      Real.sqrt (2 * ((r - 1 : ℕ) : ℝ) * Real.log (1 / δ)) ≤ ε * (N : ℝ)) :
    binomialCdf (r - 1) N ε ≤ δ := by
  by_cases hr_eq1 : r = 1
  · subst hr_eq1
    simp only [Nat.sub_self, Nat.cast_zero, zero_add, mul_zero, zero_mul, Real.sqrt_zero,
      add_zero] at hN
    refine binomialCdf_zero_le_of_bound hε0 hε1 hδ0 ?_
    have hmul := mul_le_mul_of_nonneg_left hN (one_div_nonneg.mpr hε0.le)
    have hcancel : (1 / ε) * (ε * (N : ℝ)) = (N : ℝ) := by field_simp [hε0.ne']
    linarith
  · set k : ℝ := ((r - 1 : ℕ) : ℝ)
    have hk0 : 0 < k := Nat.cast_pos.mpr (by omega)
    set L : ℝ := Real.log (1 / δ)
    have hL0 : 0 < L := Real.log_pos (one_lt_one_div hδ0 hδ1)
    set μ : ℝ := ε * (N : ℝ)
    have hkμ : k < μ := by linarith [Real.sqrt_nonneg (2 * k * L)]
    have hμ0 : 0 < μ := lt_trans hk0 hkμ
    set η : ℝ := 1 - k / μ
    have hη0 : 0 < η := sub_pos.mpr ((div_lt_one hμ0).mpr hkμ)
    have hη1 : η < 1 := sub_lt_self 1 (div_pos hk0 hμ0)
    let p : unitInterval := ⟨ε, hε0.le, hε1.le⟩
    rw [show ε = (p : ℝ) from rfl, binomialCdf_eq_binomial_real]
    have hsub : Set.Iic (r - 1) ⊆ {j : ℕ | (j : ℝ) ≤ (1 - η) * ((p : ℝ) * (N : ℝ))} := by
      intro j hj
      have hj_le : (j : ℝ) ≤ k := Nat.cast_le.mpr (Set.mem_Iic.mp hj)
      have hprod_eq : (1 - η) * ((p : ℝ) * (N : ℝ)) = k := by
        change (1 - (1 - k / μ)) * μ = k; field_simp [hμ0.ne']; linarith
      exact hj_le.trans_eq hprod_eq.symm
    have h1m : 1 + -η = k / μ := by simp [η]
    have hrate_eq : μ * bennettRate (-η) = μ - k - k * Real.log (μ / k) := by
      rw [bennettRate_def, h1m, Real.log_div hk0.ne' hμ0.ne', Real.log_div hμ0.ne' hk0.ne']
      dsimp [η]; field_simp [hk0.ne', hμ0.ne']; ring
    set t : ℝ := Real.sqrt (L / (2 * k))
    have ht0 : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have ht_sq : t ^ 2 = L / (2 * k) := Real.sq_sqrt (by positivity)
    have h2kt2 : 2 * k * t ^ 2 = L := by rw [ht_sq]; field_simp [hk0.ne']
    have h2kt : 2 * k * t = Real.sqrt (2 * k * L) := by
      rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      nlinarith [ht_sq]
    set u₀ : ℝ := 1 + 2 * t + 2 * t ^ 2
    have hu₀_le : u₀ ≤ μ / k := by rw [le_div_iff₀ hk0]; nlinarith
    have hexp_bound : u₀ ≤ Real.exp (2 * t) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := 2 * t) (by positivity) 3
      have hrange3 : ∑ i ∈ Finset.range 3, (2 * t) ^ i / i.factorial = u₀ := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial, u₀]
        norm_num; ring
      linarith
    have hlog_u₀ : Real.log u₀ ≤ 2 * t :=
      (Real.log_le_log (by dsimp [u₀]; positivity) hexp_bound).trans_eq (Real.log_exp _)
    have hmono := sub_one_sub_log_mono (by nlinarith : 1 ≤ u₀) hu₀_le
    have h2t2_le : 2 * t ^ 2 ≤ μ / k - 1 - Real.log (μ / k) := by linarith
    have hL_le : L ≤ μ * bennettRate (-η) := by
      rw [hrate_eq]
      have hmul := mul_le_mul_of_nonneg_left h2t2_le hk0.le
      have hdiv_cancel : k * (μ / k - 1 - Real.log (μ / k)) = μ - k - k * Real.log (μ / k) := by
        field_simp [hk0.ne']
      linarith
    calc Bin(N, p).real (Set.Iic (r - 1))
        ≤ Bin(N, p).real {j : ℕ | (j : ℝ) ≤ (1 - η) * ((p : ℝ) * (N : ℝ))} := measureReal_mono hsub
      _ ≤ Real.exp (-((p : ℝ) * (N : ℝ)) * bennettRate (-η)) :=
          binomial_real_le_one_sub_mul_le_exp_bennettRate N p hη0.le hη1
      _ ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by change -μ * bennettRate (-η) ≤ -L; linarith)
      _ = δ := by simp [L, one_div, Real.log_inv, Real.exp_log hδ0]

/-- Violation-rate bound `(r - 1) / N < ε` from `\eqref{ineq:lower:bound:on:N}` (`main.tex:242`). -/
theorem sub_one_div_lt_of_alamo_bound {ε δ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {r N : ℕ}
    (hN : ((r - 1 : ℕ) : ℝ) + Real.log (1 / δ) +
      Real.sqrt (2 * ((r - 1 : ℕ) : ℝ) * Real.log (1 / δ)) ≤ ε * (N : ℝ)) :
    ((r - 1 : ℕ) : ℝ) / (N : ℝ) < ε := by
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hlt_mul : ((r - 1 : ℕ) : ℝ) < ε * (N : ℝ) := by
    linarith [Real.sqrt_nonneg (2 * ((r - 1 : ℕ) : ℝ) * Real.log (1 / δ))]
  have hN_pos : 0 < (N : ℝ) :=
    pos_of_mul_pos_right (lt_of_le_of_lt (Nat.cast_nonneg _) hlt_mul) hε0.le
  exact (div_lt_iff₀ hN_pos).mpr hlt_mul

end AlamoBound

/-! ### Explicit sample complexity bound (`Lemma 1`) -/

section SampleComplexity

/-- Explicit sample-size lower bound $\frac{7.47}{\varepsilon} \ln \frac{1}{\delta}$
(`\eqref{N_alg}`). -/
noncomputable def sampleComplexityBound (ε δ : ℝ) : ℝ := (7.47 / ε) * Real.log (1 / δ)

/-- Definitional unfolding of `sampleComplexityBound`. -/
lemma sampleComplexityBound_def (ε δ : ℝ) :
    sampleComplexityBound ε δ = (7.47 / ε) * Real.log (1 / δ) := rfl

/-- Sharp sample-size lower bound $\frac{(1 + \sqrt{3})^2}{\varepsilon} \ln \frac{1}{\delta}$
(`main.tex:259`). -/
noncomputable def sharpSampleComplexityBound (ε δ : ℝ) : ℝ :=
  ((1 + Real.sqrt 3) ^ 2 / ε) * Real.log (1 / δ)

/-- Definitional unfolding of `sharpSampleComplexityBound`. -/
lemma sharpSampleComplexityBound_def (ε δ : ℝ) :
    sharpSampleComplexityBound ε δ = ((1 + Real.sqrt 3) ^ 2 / ε) * Real.log (1 / δ) := rfl

/-- Canonical rank choice $r = \lfloor \varepsilon N / 2 \rfloor$ (`\eqref{N_alg}`). -/
noncomputable def sampleRank (ε : ℝ) (N : ℕ) : ℕ := ⌊ε * (N : ℝ) / 2⌋₊

/-- Definitional unfolding of `sampleRank`. -/
lemma sampleRank_def (ε : ℝ) (N : ℕ) : sampleRank ε N = ⌊ε * (N : ℝ) / 2⌋₊ := rfl

/-- Numerical constant comparison $(1 + \sqrt{3})^2 < 7.47$ (`main.tex:259`). -/
theorem one_add_sqrt_three_sq_lt : (1 + Real.sqrt 3) ^ 2 < (7.47 : ℝ) := by
  have hsqrt3 : Real.sqrt 3 < 1.7321 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  nlinarith [Real.sqrt_nonneg 3]

private lemma sharpSampleComplexityBound_le_sampleComplexityBound {ε δ : ℝ}
    (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    sharpSampleComplexityBound ε δ ≤ sampleComplexityBound ε δ := by
  rw [sharpSampleComplexityBound_def, sampleComplexityBound_def]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right one_add_sqrt_three_sq_lt.le hε0.le)
    (Real.log_pos (one_lt_one_div hδ0 hδ1)).le

/-- Sharp form of **Lemma 1 (`main.tex:259`)** with constant $(1 + \sqrt{3})^2$. -/
theorem lemma_complexity_bound_mitad_epsilon_sharp {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {N : ℕ}
    (hN : sharpSampleComplexityBound ε δ ≤ (N : ℝ)) :
    binomialCdf (sampleRank ε N - 1) N ε ≤ δ := by
  rw [sharpSampleComplexityBound_def] at hN
  set L : ℝ := Real.log (1 / δ)
  have hL0 : 0 < L := Real.log_pos (one_lt_one_div hδ0 hδ1)
  set μ : ℝ := ε * (N : ℝ)
  have hμ_ge : (1 + Real.sqrt 3) ^ 2 * L ≤ μ := by
    have hmul := mul_le_mul_of_nonneg_left hN hε0.le
    have hcancel : ε * (((1 + Real.sqrt 3) ^ 2 / ε) * L) = (1 + Real.sqrt 3) ^ 2 * L := by
      field_simp [hε0.ne']
    linarith
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ_ge
  by_cases hr0 : sampleRank ε N = 0
  · rw [hr0, Nat.zero_sub]
    refine binomialCdf_zero_le_of_bound hε0 hε1 hδ0 ?_
    have h1_le_sq : (1 : ℝ) ≤ (1 + Real.sqrt 3) ^ 2 := by nlinarith [Real.sqrt_nonneg 3]
    have hmul := mul_le_mul_of_nonneg_left (by nlinarith : L ≤ μ) (one_div_nonneg.mpr hε0.le)
    have hcancel : (1 / ε) * μ = (N : ℝ) := by dsimp [μ]; field_simp [hε0.ne']
    linarith
  · have hr1 : 1 ≤ sampleRank ε N := Nat.one_le_iff_ne_zero.mpr hr0
    refine binomialCdf_le_of_alamo_bound hε0 hε1 hδ0 hδ1 hr1 ?_
    have hk_le : ((sampleRank ε N - 1 : ℕ) : ℝ) ≤ μ / 2 := by
      rw [Nat.cast_sub hr1, Nat.cast_one, sampleRank_def]
      linarith [Nat.floor_le (by positivity : 0 ≤ ε * (N : ℝ) / 2)]
    have hsqrt_le : Real.sqrt (2 * ((sampleRank ε N - 1 : ℕ) : ℝ) * L) ≤ Real.sqrt (μ * L) :=
      Real.sqrt_le_sqrt (by nlinarith)
    set s : ℝ := Real.sqrt L
    set w : ℝ := Real.sqrt μ
    have hs2 : s ^ 2 = L := Real.sq_sqrt hL0.le
    have hw2 : w ^ 2 = μ := Real.sq_sqrt hμ0.le
    have hws_prod : Real.sqrt (μ * L) = w * s := Real.sqrt_mul hμ0.le L
    have hlin : (1 + Real.sqrt 3) * s ≤ w := by
      have hsq : ((1 + Real.sqrt 3) * s) ^ 2 ≤ w ^ 2 := by
        calc ((1 + Real.sqrt 3) * s) ^ 2 = (1 + Real.sqrt 3) ^ 2 * s ^ 2 := by ring
          _ ≤ w ^ 2 := by rw [hs2, hw2]; exact hμ_ge
      have hsub_nn : 0 ≤ (w - (1 + Real.sqrt 3) * s) * (w + (1 + Real.sqrt 3) * s) := by nlinarith
      have hsum_pos : 0 < w + (1 + Real.sqrt 3) * s := by
        have := Real.sqrt_pos.mpr hL0; have := Real.sqrt_pos.mpr hμ0; positivity
      linarith [nonneg_of_mul_nonneg_left hsub_nn hsum_pos]
    have hsqrt3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hdiff : 0 ≤ (w - s - Real.sqrt 3 * s) * (w - s + Real.sqrt 3 * s) :=
      mul_nonneg (by linarith) (by linarith [show 0 ≤ Real.sqrt 3 * s by positivity])
    have hquad : 2 * L + 2 * Real.sqrt (μ * L) ≤ μ := by
      rw [hws_prod, ← hs2, ← hw2]; nlinarith [hdiff, hsqrt3_sq]
    linarith

/-- **Lemma 1 (`lemma:complexity:bound:mitad:epsilon`)**: `N ≥ (7.47 / ε) * Real.log (1 / δ)` and
`r = ⌊ε * N / 2⌋₊` imply `binomialCdf (r - 1) N ε ≤ δ`. -/
theorem lemma_complexity_bound_mitad_epsilon {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) {N : ℕ}
    (hN : sampleComplexityBound ε δ ≤ (N : ℝ)) :
    binomialCdf (sampleRank ε N - 1) N ε ≤ δ :=
  lemma_complexity_bound_mitad_epsilon_sharp hε0 hε1 hδ0 hδ1
    ((sharpSampleComplexityBound_le_sampleComplexityBound hε0 hδ0 hδ1).trans hN)

private lemma one_le_sampleRank_of_const_le_exp {c ε δ : ℝ} (hc : 0 < c) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ_small : δ ≤ Real.exp (-2 / c)) {N : ℕ}
    (hN : (c / ε) * Real.log (1 / δ) ≤ (N : ℝ)) :
    1 ≤ sampleRank ε N ∧ sampleRank ε N ≤ N := by
  have hinv_ge : Real.exp (2 / c) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]
    calc Real.exp (2 / c) * δ ≤ Real.exp (2 / c) * Real.exp (-2 / c) :=
          mul_le_mul_of_nonneg_left hδ_small (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, show 2 / c + -2 / c = 0 by ring, Real.exp_zero]
  have hlog_ge : 2 / c ≤ Real.log (1 / δ) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hinv_ge)
  have hεN : 2 ≤ ε * (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hN hε0.le
    have hcancel : ε * ((c / ε) * Real.log (1 / δ)) = c * Real.log (1 / δ) := by
      field_simp [hε0.ne']
    have hprod : 2 ≤ c * Real.log (1 / δ) := by
      calc (2 : ℝ) = c * (2 / c) := by field_simp [hc.ne']
        _ ≤ c * Real.log (1 / δ) := mul_le_mul_of_nonneg_left hlog_ge hc.le
    linarith
  rw [sampleRank_def]
  exact ⟨Nat.le_floor (by norm_num; linarith), Nat.floor_le_of_le (by nlinarith)⟩

/-- When `δ ≤ Real.exp (-2 / (1 + √3)^2)` and `N ≥ sharpSampleComplexityBound ε δ`,
`1 ≤ sampleRank ε N ∧ sampleRank ε N ≤ N`. -/
theorem one_le_sampleRank_of_sharp_le_exp {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ_small : δ ≤ Real.exp (-2 / (1 + Real.sqrt 3) ^ 2)) {N : ℕ}
    (hN : sharpSampleComplexityBound ε δ ≤ (N : ℝ)) :
    1 ≤ sampleRank ε N ∧ sampleRank ε N ≤ N :=
  one_le_sampleRank_of_const_le_exp (by positivity) hε0 hε1 hδ0 hδ_small hN

/-- When `δ ≤ Real.exp (-2 / 7.47)` and `N ≥ sampleComplexityBound ε δ`,
`1 ≤ sampleRank ε N ∧ sampleRank ε N ≤ N`. -/
theorem one_le_sampleRank_of_le_exp {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ_small : δ ≤ Real.exp (-2 / 7.47)) {N : ℕ}
    (hN : sampleComplexityBound ε δ ≤ (N : ℝ)) :
    1 ≤ sampleRank ε N ∧ sampleRank ε N ≤ N :=
  one_le_sampleRank_of_const_le_exp (by norm_num) hε0 hε1 hδ0 hδ_small hN

end SampleComplexity

/-! ### Algorithm 1 and Corollary 1 (`alg:probabilistic:A`, `corollary:A`) -/

section AlgorithmA

/-- Output $\rho = \mathrm{max}^{(r)}\{|y_i - T(x_i)|\}_{i=1}^N$ of **Algorithm 1**. -/
noncomputable def fixedSizeProbabilisticBound {E : Type*} (T : E → ℝ) (r N : ℕ)
    (samples : Fin N → E × ℝ) : ℝ :=
  generalizedMax r (fun i : Fin N ↦ |(samples i).2 - T (samples i).1|)

/-- Definitional unfolding of `fixedSizeProbabilisticBound`. -/
lemma fixedSizeProbabilisticBound_def {E : Type*} (T : E → ℝ) (r N : ℕ)
    (samples : Fin N → E × ℝ) :
    fixedSizeProbabilisticBound T r N samples =
      generalizedMax r (fun i : Fin N ↦ |(samples i).2 - T (samples i).1|) := rfl

private lemma error_pushforward_isProb {E : Type*} [MeasurableSpace E]
    {P_W : Measure (E × ℝ)} [IsProbabilityMeasure P_W] {T : E → ℝ} (hT : Measurable T) :
    IsProbabilityMeasure (P_W.map fun w : E × ℝ ↦ |w.2 - T w.1|) :=
  ⟨by
    have hm : Measurable (fun w : E × ℝ ↦ |w.2 - T w.1|) :=
      (measurable_snd.sub (hT.comp measurable_fst)).norm
    rw [Measure.map_apply_of_aemeasurable hm.aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

private lemma error_samples_hasLaw {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} {P_W : Measure (E × ℝ)} {T : E → ℝ} (hT : Measurable T)
    {N : ℕ} {W : Fin N → Ω → E × ℝ} (hW_indep : iIndepFun W P)
    (hW_law : ∀ i : Fin N, HasLaw (W i) P_W P) :
    iIndepFun (fun (i : Fin N) (ω : Ω) ↦ |(W i ω).2 - T (W i ω).1|) P ∧
      ∀ i : Fin N, HasLaw (fun ω : Ω ↦ |(W i ω).2 - T (W i ω).1|)
        (P_W.map fun w : E × ℝ ↦ |w.2 - T w.1|) P := by
  let err : E × ℝ → ℝ := fun w ↦ |w.2 - T w.1|
  have hm : Measurable err := (measurable_snd.sub (hT.comp measurable_fst)).norm
  refine ⟨hW_indep.comp (fun _ ↦ err) (fun _ ↦ hm), fun i ↦
    ⟨hm.comp_aemeasurable (hW_law i).aemeasurable, ?_⟩⟩
  change Measure.map (err ∘ W i) P = P_W.map err
  rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (hW_law i).aemeasurable,
    (hW_law i).map_eq]

private lemma error_tail_eq_compl_le {E : Type*} [MeasurableSpace E]
    {P_W : Measure (E × ℝ)} [IsProbabilityMeasure P_W] {T : E → ℝ} (hT : Measurable T) (ρ : ℝ) :
    (P_W.map fun w : E × ℝ ↦ |w.2 - T w.1|).real (Set.Ioi ρ) =
      P_W.real {w : E × ℝ | ρ < |w.2 - T w.1|} ∧
    P_W.real {w : E × ℝ | ρ < |w.2 - T w.1|} =
      1 - P_W.real {w : E × ℝ | |w.2 - T w.1| ≤ ρ} := by
  let err : E × ℝ → ℝ := fun w ↦ |w.2 - T w.1|
  have hm : Measurable err := (measurable_snd.sub (hT.comp measurable_fst)).norm
  refine ⟨by rw [map_measureReal_apply hm measurableSet_Ioi]; rfl, ?_⟩
  have hcompl : {w : E × ℝ | ρ < |w.2 - T w.1|} = (err ⁻¹' Set.Iic ρ)ᶜ := by ext w; simp [err]
  rw [hcompl, measureReal_def, measure_compl (hm measurableSet_Iic) (measure_ne_top P_W _),
    measure_univ, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  rfl

private lemma corollary_A_tail_eq {E Ω : Type*} [MeasurableSpace E]
    {P_W : Measure (E × ℝ)} [IsProbabilityMeasure P_W] {T : E → ℝ} (hT : Measurable T)
    (r N : ℕ) (W : Fin N → Ω → E × ℝ) (ω : Ω) :
    P_W.real {w : E × ℝ | fixedSizeProbabilisticBound T r N (fun i ↦ W i ω) < |w.2 - T w.1|} =
      (P_W.map fun w : E × ℝ ↦ |w.2 - T w.1|).real
        (Set.Ioi (generalizedMax r fun i ↦ |(W i ω).2 - T (W i ω).1|)) :=
  ((error_tail_eq_compl_le (P_W := P_W) hT _).1).symm

/-- Prediction-error form of the **Tempo–Bai–Dabbene (1997) bound** (`main.tex:182–188`). -/
theorem tempo_bai_dabbene_error_bound {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {P_W : Measure (E × ℝ)} [IsProbabilityMeasure P_W]
    {T : E → ℝ} (hT : Measurable T)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {N : ℕ} (hN : (1 / ε) * Real.log (1 / δ) ≤ (N : ℝ))
    {W : Fin N → Ω → E × ℝ} (hW_indep : iIndepFun W P) (hW_law : ∀ i : Fin N, HasLaw (W i) P_W P) :
    1 - δ ≤ P.real {ω : Ω | 1 - ε ≤ P_W.real
      {w : E × ℝ | |w.2 - T w.1| ≤ fixedSizeProbabilisticBound T 1 N (fun i ↦ W i ω)}} := by
  have hlog_pos : 0 < Real.log (1 / δ) := Real.log_pos (one_lt_one_div hδ0 hδ1)
  have hN1 : 1 ≤ N := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hN)
  have : IsProbabilityMeasure (P_W.map fun w : E × ℝ ↦ |w.2 - T w.1|) :=
    error_pushforward_isProb hT
  obtain ⟨hQ_indep, hQ_law⟩ := error_samples_hasLaw hT hW_indep hW_law
  have hprop := property_generalizedMax_ge (μ := P_W.map fun w : E × ℝ ↦ |w.2 - T w.1|)
    hε0 hε1 le_rfl hN1 (binomialCdf_zero_le_of_bound hε0 hε1 hδ0 hN) hQ_indep hQ_law
  have hevent :
      {ω : Ω | (P_W.map fun w : E × ℝ ↦ |w.2 - T w.1|).real
          (Set.Ioi (generalizedMax 1 fun i ↦ |(W i ω).2 - T (W i ω).1|)) ≤ ε} =
        {ω : Ω | 1 - ε ≤ P_W.real
          {w : E × ℝ | |w.2 - T w.1| ≤ fixedSizeProbabilisticBound T 1 N (fun i ↦ W i ω)}} := by
    ext ω; simp only [Set.mem_ofPred_eq, fixedSizeProbabilisticBound_def]
    obtain ⟨h1, h2⟩ := error_tail_eq_compl_le (P_W := P_W) hT
      (generalizedMax 1 fun i ↦ |(W i ω).2 - T (W i ω).1|)
    rw [h1, h2]; constructor <;> intro h <;> linarith
  rw [← hevent]; exact hprop

/-- **Corollary 1 (`corollary:A`)**: output `ρ ω` of Algorithm 1 satisfies
`P_W.real {w | ρ ω < |w.2 - T w.1|} ≤ ε` with probability at least `1 - δ`. -/
theorem corollary_A {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {P_W : Measure (E × ℝ)} [IsProbabilityMeasure P_W]
    {T : E → ℝ} (hT : Measurable T)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {N : ℕ} (hN : sampleComplexityBound ε δ ≤ (N : ℝ)) (hr1 : 1 ≤ sampleRank ε N)
    {W : Fin N → Ω → E × ℝ} (hW_indep : iIndepFun W P) (hW_law : ∀ i : Fin N, HasLaw (W i) P_W P) :
    P.real {ω : Ω | ε < P_W.real
        {w : E × ℝ | fixedSizeProbabilisticBound T (sampleRank ε N) N (fun i ↦ W i ω) <
          |w.2 - T w.1|}} ≤ δ := by
  have : IsProbabilityMeasure (P_W.map fun w : E × ℝ ↦ |w.2 - T w.1|) :=
    error_pushforward_isProb hT
  obtain ⟨hQ_indep, hQ_law⟩ := error_samples_hasLaw hT hW_indep hW_law
  have hrN : sampleRank ε N ≤ N := by rw [sampleRank_def]; exact Nat.floor_le_of_le (by nlinarith)
  simpa only [corollary_A_tail_eq (P_W := P_W) hT] using
    property_generalizedMax (μ := P_W.map fun w : E × ℝ ↦ |w.2 - T w.1|)
      hε0 hε1 hr1 hrN (lemma_complexity_bound_mitad_epsilon hε0 hε1 hδ0 hδ1 hN) hQ_indep hQ_law

/-- Unconditional-rank variant of **Corollary 1** when `δ ≤ Real.exp (-2 / 7.47)`. -/
theorem corollary_A_of_le_exp {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {P_W : Measure (E × ℝ)} [IsProbabilityMeasure P_W]
    {T : E → ℝ} (hT : Measurable T)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ_small : δ ≤ Real.exp (-2 / 7.47))
    {N : ℕ} (hN : sampleComplexityBound ε δ ≤ (N : ℝ))
    {W : Fin N → Ω → E × ℝ} (hW_indep : iIndepFun W P) (hW_law : ∀ i : Fin N, HasLaw (W i) P_W P) :
    P.real {ω : Ω | ε < P_W.real
        {w : E × ℝ | fixedSizeProbabilisticBound T (sampleRank ε N) N (fun i ↦ W i ω) <
          |w.2 - T w.1|}} ≤ δ :=
  corollary_A hT hε0 hε1 hδ0 (lt_of_le_of_lt hδ_small (Real.exp_lt_one_iff.mpr (by norm_num)))
    hN (one_le_sampleRank_of_le_exp hε0 hε1 hδ0 hδ_small hN).1 hW_indep hW_law

/-- Positive `1 - δ` / `1 - ε` confidence form of **Corollary 1 (`corollary:A`)**. -/
theorem corollary_A_ge {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {P_W : Measure (E × ℝ)} [IsProbabilityMeasure P_W]
    {T : E → ℝ} (hT : Measurable T)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {N : ℕ} (hN : sampleComplexityBound ε δ ≤ (N : ℝ)) (hr1 : 1 ≤ sampleRank ε N)
    {W : Fin N → Ω → E × ℝ} (hW_indep : iIndepFun W P) (hW_law : ∀ i : Fin N, HasLaw (W i) P_W P) :
    1 - δ ≤ P.real {ω : Ω | P_W.real
        {w : E × ℝ | fixedSizeProbabilisticBound T (sampleRank ε N) N (fun i ↦ W i ω) <
          |w.2 - T w.1|} ≤ ε} ∧
      1 - δ ≤ P.real {ω : Ω | 1 - ε ≤ P_W.real
        {w : E × ℝ | |w.2 - T w.1| ≤
          fixedSizeProbabilisticBound T (sampleRank ε N) N (fun i ↦ W i ω)}} := by
  have : IsProbabilityMeasure (P_W.map fun w : E × ℝ ↦ |w.2 - T w.1|) :=
    error_pushforward_isProb hT
  obtain ⟨hQ_indep, hQ_law⟩ := error_samples_hasLaw hT hW_indep hW_law
  have hrN : sampleRank ε N ≤ N := by rw [sampleRank_def]; exact Nat.floor_le_of_le (by nlinarith)
  have hprop : 1 - δ ≤ P.real {ω : Ω | P_W.real
      {w : E × ℝ | fixedSizeProbabilisticBound T (sampleRank ε N) N (fun i ↦ W i ω) <
        |w.2 - T w.1|} ≤ ε} := by
    simpa only [corollary_A_tail_eq (P_W := P_W) hT] using
      property_generalizedMax_ge (μ := P_W.map fun w : E × ℝ ↦ |w.2 - T w.1|)
        hε0 hε1 hr1 hrN (lemma_complexity_bound_mitad_epsilon hε0 hε1 hδ0 hδ1 hN) hQ_indep hQ_law
  have hevent2 :
      {ω : Ω | P_W.real
          {w : E × ℝ | fixedSizeProbabilisticBound T (sampleRank ε N) N (fun i ↦ W i ω) <
            |w.2 - T w.1|} ≤ ε} =
        {ω : Ω | 1 - ε ≤ P_W.real
          {w : E × ℝ | |w.2 - T w.1| ≤
            fixedSizeProbabilisticBound T (sampleRank ε N) N (fun i ↦ W i ω)}} := by
    ext ω; simp only [Set.mem_ofPred_eq]; rw [(error_tail_eq_compl_le (P_W := P_W) hT _).2]
    constructor <;> intro h <;> linarith
  exact ⟨hprop, by rwa [← hevent2]⟩

end AlgorithmA

/-! ### Numerical example (`Section 2.1`) and non-vacuity witness -/

section NumericalExample1

/-- Optimal nominal predictor $T(x) = 10x + 10\sin(4x) + 5$ in Section 2.1. -/
noncomputable def example1Predictor (x : ℝ) : ℝ := 10 * x + 10 * Real.sin (4 * x) + 5

/-- Definitional unfolding of `example1Predictor`. -/
lemma example1Predictor_def (x : ℝ) :
    example1Predictor x = 10 * x + 10 * Real.sin (4 * x) + 5 := rfl

/-- Data-generating model $f(x, n_1, n_2) = (10 + n_1)x + 10\sin(4x) + 5 + n_2$ in Section 2.1. -/
noncomputable def example1Model (x n₁ n₂ : ℝ) : ℝ := (10 + n₁) * x + 10 * Real.sin (4 * x) + 5 + n₂

/-- Definitional unfolding of `example1Model`. -/
lemma example1Model_def (x n₁ n₂ : ℝ) :
    example1Model x n₁ n₂ = (10 + n₁) * x + 10 * Real.sin (4 * x) + 5 + n₂ := rfl

/-- Exact prediction error decomposition $f(x, n_1, n_2) - T(x) = n_1 x + n_2$. -/
theorem example1_residual_eq (x n₁ n₂ : ℝ) : example1Model x n₁ n₂ - example1Predictor x =
    n₁ * x + n₂ := by
  rw [example1Model_def, example1Predictor_def]; ring

/-- Exact sample complexity verification for Section 2.1 (`ε = 0.05`, `δ = 10 ^ (-6 : ℝ)`,
`N = 2065`, `r = 51`). -/
theorem example1_sample_params :
    sampleComplexityBound (0.05 : ℝ) ((10 : ℝ) ^ (-6 : ℝ)) ≤ (2065 : ℝ) ∧
      sampleRank (0.05 : ℝ) 2065 = 51 := by
  refine ⟨?_, by rw [sampleRank_def, Nat.floor_eq_iff (by norm_num)]; norm_num⟩
  rw [sampleComplexityBound_def]
  have hlog10_eq : Real.log ((1 : ℝ) / (10 : ℝ) ^ (-6 : ℝ)) = 6 * Real.log 10 := by
    rw [show (1 : ℝ) / (10 : ℝ) ^ (-6 : ℝ) = (10 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hlog5_lt : 195 * Real.log 5 < 450 * Real.log 2 + 2 := by
    have hstep1 : (5 : ℝ) ^ (13 : ℕ) < (2 : ℝ) ^ (30 : ℕ) * (1.1369 : ℝ) := by norm_num
    have hstep2 : (1.1369 : ℝ) ^ (15 : ℕ) < (2.7182818283 : ℝ) ^ (2 : ℕ) := by norm_num
    have hstep3 : (2.7182818283 : ℝ) ^ (2 : ℕ) < Real.exp 2 := by
      calc (2.7182818283 : ℝ) ^ (2 : ℕ) < (Real.exp 1) ^ (2 : ℕ) :=
            pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    have h1 := Real.log_lt_log (by positivity) hstep1
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    have h2 := Real.log_lt_log (by positivity) (hstep2.trans hstep3)
    rw [Real.log_pow, Real.log_exp] at h2; push_cast at h1 h2; linarith
  have hlog10_lt : Real.log 10 < 2.303 := by
    rw [show Real.log 10 = Real.log 2 + Real.log 5 from by
      rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]]
    linarith [Real.log_two_lt_d9]
  rw [hlog10_eq]; linarith

/-- Exact ceiling verification for Section 2.1
(`2064 < sampleComplexityBound 0.05 (10 ^ (-6 : ℝ))`), showing that `N = 2065` is the smallest
integer satisfying `\eqref{N_alg}` for `ε = 0.05`, `δ = 10⁻⁶`. -/
theorem example1_sample_params_ceil :
    (2064 : ℝ) < sampleComplexityBound (0.05 : ℝ) ((10 : ℝ) ^ (-6 : ℝ)) := by
  rw [sampleComplexityBound_def]
  have hlog10_eq : Real.log ((1 : ℝ) / (10 : ℝ) ^ (-6 : ℝ)) = 6 * Real.log 10 := by
    rw [show (1 : ℝ) / (10 : ℝ) ^ (-6 : ℝ) = (10 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow]; norm_num
  have hexp_lt : Real.exp (0.22311 : ℝ) < 5 / 4 := by
    have hb := (abs_sub_le_iff.mp
      (Real.exp_bound (x := (0.22311 : ℝ)) (by norm_num) (n := 4) (by norm_num))).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
    norm_num at hb
    linarith
  have hlog54_gt : (0.22311 : ℝ) < Real.log (5 / 4) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp_lt
  have hlog10_gt : (2.30255 : ℝ) < Real.log 10 := by
    rw [show Real.log 10 = 3 * Real.log 2 + Real.log (5 / 4) from by
      rw [show (10 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (5 / 4) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num]
    linarith [Real.log_two_gt_d9]
  rw [hlog10_eq]; linarith

/-- Unconditional non-degenerate witness inhabiting all hypotheses and both confidence conclusions
of `corollary_A_ge`. -/
theorem exists_nondegenerate_corollary_A_witness :
    ∃ (P_W : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P_W) (T : ℝ → ℝ) (ε δ : ℝ) (N : ℕ)
      (P : Measure (Fin N → ℝ × ℝ)) (_ : IsProbabilityMeasure P)
      (W : Fin N → (Fin N → ℝ × ℝ) → ℝ × ℝ),
      (∀ x : ℝ × ℝ, P_W ≠ Measure.dirac x) ∧ (∃ x₁ x₂ : ℝ, T x₁ ≠ T x₂) ∧ Measurable T ∧
      0 < ε ∧ ε < 1 ∧ 0 < δ ∧ δ < 1 ∧ sampleComplexityBound ε δ ≤ (N : ℝ) ∧
      1 ≤ sampleRank ε N ∧ iIndepFun W P ∧ (∀ i : Fin N, HasLaw (W i) P_W P) ∧
      1 - δ ≤ P.real {ω | P_W.real
          {w : ℝ × ℝ | fixedSizeProbabilisticBound T (sampleRank ε N) N (fun i ↦ W i ω) <
            |w.2 - T w.1|} ≤ ε} ∧
      1 - δ ≤ P.real {ω | 1 - ε ≤ P_W.real
          {w : ℝ × ℝ | |w.2 - T w.1| ≤
            fixedSizeProbabilisticBound T (sampleRank ε N) N (fun i ↦ W i ω)}} := by
  let p₁ : ℝ × ℝ := (0, 1); let p₂ : ℝ × ℝ := (1, -1)
  have hp12 : p₁ ≠ p₂ := by simp [p₁, p₂]
  let P_W : Measure (ℝ × ℝ) :=
    (1 / 2 : ENNReal) • Measure.dirac p₁ + (1 / 2 : ENNReal) • Measure.dirac p₂
  have hP_W_prob : IsProbabilityMeasure P_W := ⟨by
    simp only [P_W, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]; exact ENNReal.add_halves 1⟩
  let P : Measure (Fin 2065 → ℝ × ℝ) := Measure.pi fun _ : Fin 2065 ↦ P_W
  let W : Fin 2065 → (Fin 2065 → ℝ × ℝ) → ℝ × ℝ := fun i ω ↦ ω i
  have hW_indep : iIndepFun W P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hW_law : ∀ i : Fin 2065, HasLaw (W i) P_W P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hT_meas : Measurable example1Predictor := by unfold example1Predictor; fun_prop
  have hparams := example1_sample_params
  have hr1 : 1 ≤ sampleRank (0.05 : ℝ) 2065 := by omega
  have hδ0 : (0 : ℝ) < (10 : ℝ) ^ (-6 : ℝ) := by positivity
  have hδ1 : (10 : ℝ) ^ (-6 : ℝ) < (1 : ℝ) := by norm_num
  have hcor := corollary_A_ge hT_meas (by norm_num) (by norm_num) hδ0 hδ1 hparams.1 hr1
    hW_indep hW_law
  refine ⟨P_W, hP_W_prob, example1Predictor, (0.05 : ℝ), ((10 : ℝ) ^ (-6 : ℝ)), 2065,
    P, inferInstance, W, ?_, ?_, hT_meas, by norm_num, by norm_num, hδ0, hδ1, hparams.1, hr1,
    hW_indep, hW_law, hcor.1, hcor.2⟩
  · intro x h_eq
    have heval := congrArg (fun μ : Measure (ℝ × ℝ) ↦ μ {p₁}) h_eq
    rw [show P_W {p₁} = 1 / 2 by
      simp [P_W, Measure.dirac_apply' _ (measurableSet_singleton p₁), hp12],
      Measure.dirac_apply' _ (measurableSet_singleton p₁)] at heval
    by_cases hxp1 : x = p₁ <;> simp [hxp1] at heval
  · refine ⟨0, Real.pi / 2, ?_⟩
    unfold example1Predictor
    rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring, Real.sin_two_pi]
    simp only [mul_zero, Real.sin_zero, add_zero, zero_add]; linarith [Real.pi_pos]

end NumericalExample1

end Papers.arxiv_2105_14187
