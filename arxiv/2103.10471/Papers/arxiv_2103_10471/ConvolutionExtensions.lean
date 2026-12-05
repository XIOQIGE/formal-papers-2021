module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emad-Eldin AA Aly, Nadjib Bouzar,
   "Stationary underdispersed INAR(1) models based on the backward approach",
   arXiv:2103.10471 (v1), https://arxiv.org/abs/2103.10471. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_10471.BernoulliModel
public import Papers.arxiv_2103_10471.PoissonianBinomialAndHeineModels

import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Extensions via Convolution and Poisson-Convolution Examples (Section 8)

Formalization of Section 8 (`main.tex` lines 1465–1542) of Emad-Eldin A. A. Aly and Nadjib Bouzar,
*Stationary underdispersed INAR(1) models based on the backward approach* (`arXiv:2103.10471v1`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.10471».comp_binomialThinKernel_conv`,
  `Papers.«arxiv-2103.10471».comp_binomialThinKernel_convPrefix`,
  `Papers.«arxiv-2103.10471».backwardStationaryLaw_conv`,
  `Papers.«arxiv-2103.10471».backwardStationaryLaw_convPrefix`,
  `Papers.«arxiv-2103.10471».backwardStationaryLaw_convPrefix_cumulant_additivity`,
  `Papers.«arxiv-2103.10471».backwardStationaryLaw_poissonMeasure`,
  `Papers.«arxiv-2103.10471».backwardStationaryLaw_poissonMeasure_conv_and_underdispersed`,
  `Papers.«arxiv-2103.10471».section8_poisson_convolution_examples`.

## Source correspondence

- `main.tex` (`arXiv:2103.10471v1`, Section 8, lines 1465–1542):
  - `\label{pmf_conv_fri}`, `\label{varphi_k}`, `\label{pmf_varphi_k}`, `\label{pmf_conv}` (lines
    1467–1504): `comp_binomialThinKernel_conv`, `comp_binomialThinKernel_convPrefix`,
    `backwardStationaryLaw_conv`, `backwardStationaryLaw_convPrefix`,
    `backwardStationaryLaw_convPrefix_cumulant_additivity`.
  - Poisson base case and Poisson-convolution examples (lines 1512–1541):
    `backwardStationaryLaw_poissonMeasure`,
    `backwardStationaryLaw_poissonMeasure_conv_and_underdispersed`,
    `section8_poisson_convolution_examples`.
-/

public section

namespace Papers.arxiv_2103_10471

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

section ExtensionsViaConvolution

private lemma abs_one_sub_add_mul_le_one' {α z : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (-1 : ℝ) 1) : |1 - α + α * z| ≤ 1 :=
  abs_le.mpr ⟨by nlinarith [hα.1, hα.2, hz.1, hz.2], by nlinarith [hα.1, hα.2, hz.1, hz.2]⟩

private lemma integrable_pow_of_expSet_univ {μ : Measure ℕ}
    (hExp : integrableExpSet id (μ.map (Nat.cast : ℕ → ℝ)) = Set.univ) (k : ℕ) :
    Integrable (fun n : ℕ ↦ (n : ℝ) ^ k) μ := by
  have hm : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet (fun x : ℝ ↦ x) (μ.map (Nat.cast : ℕ → ℝ))) := by
    change 0 ∈ interior (integrableExpSet id (μ.map (Nat.cast : ℕ → ℝ)))
    rw [hExp, interior_univ]; trivial
  simpa [Function.comp_def] using
    (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ k) _)
      hm.aemeasurable).1 (integrable_pow_of_zero_mem_interior_integrableExpSet h0 k)

/-- Distributivity of binomial thinning over additive convolution on `ℕ`. -/
theorem comp_binomialThinKernel_conv {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (μ₁ μ₂ : Measure ℕ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    (binomialThinKernel α) ∘ₘ (μ₁ ∗ μ₂) =
      ((binomialThinKernel α) ∘ₘ μ₁) ∗ ((binomialThinKernel α) ∘ₘ μ₂) := by
  refine measure_eq_of_pgf_eqOn fun z hz ↦ ?_
  have hz_Icc : z ∈ Set.Icc (-1 : ℝ) 1 := ⟨hz.1.le, hz.2.le⟩
  have hz1 : |z| ≤ 1 := abs_le.mpr hz_Icc
  rw [Measure.pgf_conv_of_abs_le_one _ _ hz1, pgf_comp_binomialThinKernel hα _ hz1,
    pgf_comp_binomialThinKernel hα _ hz1, pgf_comp_binomialThinKernel hα _ hz1,
    Measure.pgf_conv_of_abs_le_one _ _ (abs_one_sub_add_mul_le_one' hα hz_Icc)]

/-- Finite-convolution distributivity for thinned innovations (`\label{pmf_conv_fri}`). -/
theorem comp_binomialThinKernel_convPrefix {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {μ : ℕ → Measure ℕ} {n : ℕ} (hprob : ∀ k < n, IsProbabilityMeasure (μ k)) :
    (binomialThinKernel α) ∘ₘ (convPrefix μ n) =
      convPrefix (fun k ↦ (binomialThinKernel α) ∘ₘ (μ k)) n := by
  induction n with
  | zero =>
    rw [convPrefix_zero, convPrefix_zero]
    refine measure_eq_of_pgf_eqOn fun z hz ↦ ?_
    rw [pgf_comp_binomialThinKernel hα _ (abs_le.mpr ⟨hz.1.le, hz.2.le⟩)]
    simp [pgf_def]
  | succ n ih =>
    have hprob' := fun k hk ↦ hprob k (Nat.lt_succ_of_lt hk)
    have _ := isProbabilityMeasure_convPrefix hprob'
    have _ := hprob n (Nat.lt_succ_self n)
    rw [convPrefix_succ, convPrefix_succ, comp_binomialThinKernel_conv hα, ih hprob']

/-- Multiplicativity of `backwardStationaryLaw` under additive convolution (`\label{pmf_conv}`). -/
theorem backwardStationaryLaw_conv {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ₁ μ₂ : Measure ℕ) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h₁ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ₁) (h₂ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ₂) :
    backwardStationaryLaw α (μ₁ ∗ μ₂) =
      (backwardStationaryLaw α μ₁) ∗ (backwardStationaryLaw α μ₂) := by
  have _ := isProbabilityMeasure_backwardStationaryLaw hα0 hα1 μ₁ h₁
  have _ := isProbabilityMeasure_backwardStationaryLaw hα0 hα1 μ₂ h₂
  symm
  refine eq_backwardStationaryLaw_of_pgf_eq hα0 hα1
    ((backwardStationaryLaw α μ₁) ∗ (backwardStationaryLaw α μ₂)) (μ₁ ∗ μ₂)
    (by simpa [pow_one] using (integrable_pow_natCast_conv (r := 1)
      (by simpa [pow_one] using h₁) (by simpa [pow_one] using h₂))) fun z hz ↦ ?_
  have hz_Icc : z ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hz.1], hz.2⟩
  have hz1 : |z| ≤ 1 := abs_le.mpr hz_Icc
  rw [Measure.pgf_conv_of_abs_le_one _ _ hz1,
    Measure.pgf_conv_of_abs_le_one _ _ (abs_one_sub_add_mul_le_one' ⟨hα0.le, hα1.le⟩ hz_Icc),
    Measure.pgf_conv_of_abs_le_one _ _ hz1,
    (theorem_1_backwardStationaryLaw hα0 hα1 μ₁ h₁).2.2.2 z hz_Icc,
    (theorem_1_backwardStationaryLaw hα0 hα1 μ₂ h₂).2.2.2 z hz_Icc]
  ring

/-- Finite-convolution factorization and PGF product (`\label{varphi_k}`, `\label{pmf_varphi_k}`,
`\label{pmf_conv}`, `main.tex` lines 1479–1498). -/
theorem backwardStationaryLaw_convPrefix {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {μ : ℕ → Measure ℕ} {n : ℕ} (hprob : ∀ k < n, IsProbabilityMeasure (μ k))
    (hμ : ∀ k < n, Integrable (fun x : ℕ ↦ (x : ℝ)) (μ k)) :
    backwardStationaryLaw α (convPrefix μ n) =
      convPrefix (fun k ↦ backwardStationaryLaw α (μ k)) n ∧ ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      pgf id (backwardStationaryLaw α (convPrefix μ n)) z =
        ∏ k ∈ Finset.range n, pgf id (backwardStationaryLaw α (μ k)) z := by
  have hlaw : backwardStationaryLaw α (convPrefix μ n) =
      convPrefix (fun k ↦ backwardStationaryLaw α (μ k)) n := by
    induction n with
    | zero =>
      rw [convPrefix_zero, convPrefix_zero]; symm
      exact eq_backwardStationaryLaw_of_pgf_eq hα0 hα1 _ _ (integrable_dirac (by norm_num))
        fun z _ ↦ by simp [pgf_def]
    | succ n ih =>
      have hprob' := fun k hk ↦ hprob k (Nat.lt_succ_of_lt hk)
      have := isProbabilityMeasure_convPrefix hprob'
      have := hprob n (Nat.lt_succ_self n)
      have h1 : Integrable (fun x : ℕ ↦ (x : ℝ)) (convPrefix μ n) := by
        simpa [pow_one] using integrable_pow_natCast_convPrefix (r := 1) hprob'
          fun k hk ↦ by simpa [pow_one] using hμ k (Nat.lt_succ_of_lt hk)
      rw [convPrefix_succ, convPrefix_succ, backwardStationaryLaw_conv hα0 hα1 _ _ h1
        (hμ n (Nat.lt_succ_self n)), ih hprob' fun k hk ↦ hμ k (Nat.lt_succ_of_lt hk)]
  refine ⟨hlaw, fun z hz ↦ ?_⟩
  rw [hlaw, pgf_convPrefix (fun k hk ↦ by
    have := hprob k hk
    exact isProbabilityMeasure_backwardStationaryLaw hα0 hα1 _ (hμ k hk)) (abs_le.mpr hz)]

/-- Additivity of factorial cumulants, count cumulants, mean, and variance under finite
convolutions (`main.tex` lines 1500–1504). -/
theorem backwardStationaryLaw_convPrefix_cumulant_additivity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {μ : ℕ → Measure ℕ} {n : ℕ} (hprob : ∀ k < n, IsProbabilityMeasure (μ k)) :
    (∀ r : ℕ, 1 ≤ r → (∀ k < n, Integrable (fun x : ℕ ↦ (x : ℝ) ^ r) (μ k)) →
      factorialCumulant (backwardStationaryLaw α (convPrefix μ n)) r =
        ∑ k ∈ Finset.range n, factorialCumulant (backwardStationaryLaw α (μ k)) r) ∧
    (∀ r : ℕ, 1 ≤ r → (∀ k < n, Integrable (fun x : ℕ ↦ (x : ℝ) ^ r) (μ k)) →
      countCumulant (backwardStationaryLaw α (convPrefix μ n)) r =
        ∑ k ∈ Finset.range n, countCumulant (backwardStationaryLaw α (μ k)) r) ∧
    ((∀ k < n, Integrable (fun x : ℕ ↦ (x : ℝ)) (μ k)) →
      countMean (backwardStationaryLaw α (convPrefix μ n)) =
        ∑ k ∈ Finset.range n, countMean (backwardStationaryLaw α (μ k))) ∧
    ((∀ k < n, Integrable (fun x : ℕ ↦ (x : ℝ) ^ 2) (μ k)) →
      countVariance (backwardStationaryLaw α (convPrefix μ n)) =
        ∑ k ∈ Finset.range n, countVariance (backwardStationaryLaw α (μ k))) := by
  have hbase : ∀ {r : ℕ}, 1 ≤ r → (∀ k < n, Integrable (fun x : ℕ ↦ (x : ℝ) ^ r) (μ k)) →
      backwardStationaryLaw α (convPrefix μ n) =
        convPrefix (fun k ↦ backwardStationaryLaw α (μ k)) n ∧
      (∀ k < n, IsProbabilityMeasure (backwardStationaryLaw α (μ k))) ∧
      (∀ k < n, Integrable (fun x : ℕ ↦ (x : ℝ) ^ r) (backwardStationaryLaw α (μ k))) := by
    intro r hr hμ
    have h1 : ∀ k < n, Integrable (fun x : ℕ ↦ (x : ℝ)) (μ k) := fun k hk ↦ by
      have _ := hprob k hk
      simpa [pow_one] using integrable_pow_natCast_of_le (j := 1) hr (hμ k hk)
    exact ⟨(backwardStationaryLaw_convPrefix hα0 hα1 hprob h1).1, fun k hk ↦ have := hprob k hk
        isProbabilityMeasure_backwardStationaryLaw hα0 hα1 _ (h1 k hk),
      fun k hk ↦ have := hprob k hk
        integrable_pow_backwardStationaryLaw hα0 hα1 _ hr (hμ k hk)⟩
  refine ⟨fun r hr hμ ↦ ?_, fun r hr hμ ↦ ?_, fun hμ ↦ ?_, fun hμ ↦ ?_⟩
  · obtain ⟨hl, hp, hm⟩ := hbase hr hμ; rw [hl, factorialCumulant_convPrefix hp hm]
  · obtain ⟨hl, hp, hm⟩ := hbase hr hμ; rw [hl, countCumulant_convPrefix hp hm]
  · obtain ⟨hl, hp, hm⟩ := hbase le_rfl (fun k hk ↦ by simpa [pow_one] using hμ k hk)
    rw [hl, countMean_convPrefix hp (fun k hk ↦ by simpa [pow_one] using hm k hk)]
  · obtain ⟨hl, hp, hm⟩ := hbase (by decide) hμ; rw [hl, countVariance_convPrefix hp hm]

/-- Stationary marginal law of the Poisson INAR(1) process (`main.tex` line 1520). -/
theorem backwardStationaryLaw_poissonMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℝ≥0) :
    backwardStationaryLaw α (poissonMeasure r) =
      poissonMeasure (r / ⟨1 - α, (sub_pos.mpr hα1).le⟩) := by
  let den : ℝ≥0 := ⟨1 - α, (sub_pos.mpr hα1).le⟩
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  symm
  refine eq_backwardStationaryLaw_of_pgf_eq hα0 hα1 (poissonMeasure (r / den))
    (poissonMeasure r) (by simpa [pow_one] using (integrable_pow_of_expSet_univ
      (integrableExpSet_id_map_cast_poissonMeasure r) 1)) fun z _ ↦ ?_
  rw [TauCeti.Probability.pgf_poissonMeasure, TauCeti.Probability.pgf_poissonMeasure,
    TauCeti.Probability.pgf_poissonMeasure, ← Real.exp_add]
  congr 1
  rw [NNReal.coe_div, show (den : ℝ) = 1 - α from rfl]
  field_simp; ring

/-- Factorization and underdispersion preservation for `poissonMeasure r ∗ μ` (`main.tex` lines
1512–1541). -/
theorem backwardStationaryLaw_poissonMeasure_conv_and_underdispersed {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (r : ℝ≥0) (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    backwardStationaryLaw α (poissonMeasure r ∗ μ) =
      poissonMeasure (r / ⟨1 - α, (sub_pos.mpr hα1).le⟩) ∗ backwardStationaryLaw α μ ∧
    (IsUnderdispersed (backwardStationaryLaw α (poissonMeasure r ∗ μ)) ↔ IsUnderdispersed μ) := by
  have hr2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (poissonMeasure r) :=
    integrable_pow_of_expSet_univ (integrableExpSet_id_map_cast_poissonMeasure r) 2
  have hμ1 := integrable_pow_natCast_of_le (j := 1) (by decide) hμ2
  have hr1 := integrable_pow_natCast_of_le (j := 1) (by decide) hr2
  refine ⟨(backwardStationaryLaw_conv hα0 hα1 (poissonMeasure r) μ
      (by simpa [pow_one] using hr1) (by simpa [pow_one] using hμ1)).trans
      (by rw [backwardStationaryLaw_poissonMeasure hα0 hα1 r]), ?_⟩
  obtain ⟨_, _, hund_eq⟩ := remark_3_mean_variance_underdispersed hα0 hα1
    (poissonMeasure r ∗ μ) (integrable_pow_natCast_conv hr2 hμ2)
  rw [hund_eq, isUnderdispersed_def, isUnderdispersed_def,
    countVariance_eq_countCumulant_two (integrable_pow_natCast_conv hr2 hμ2),
    countMean_eq_countCumulant_one (by simpa [pow_one] using integrable_pow_natCast_conv hr1 hμ1),
    countCumulant_conv hr2 hμ2, countCumulant_conv hr1 hμ1,
    ← countVariance_eq_countCumulant_two hr2, ← countVariance_eq_countCumulant_two hμ2,
    ← countMean_eq_countCumulant_one (by simpa [pow_one] using hr1),
    ← countMean_eq_countCumulant_one (by simpa [pow_one] using hμ1),
    isEquidispersed_poissonMeasure r]
  constructor <;> intro h <;> linarith

/-- The four Poisson-convolution stationary INAR(1) examples of Section 8 (`main.tex` lines
1517–1541): `Pois(λ) ∗ Logarithmic(p)`, `PL_1(λ, p)`, `PL_m^*(λ, p)`, and `Pois(λ_1) ∗ Heine(λ,
q)`. -/
theorem section8_poisson_convolution_examples {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (r : ℝ≥0) :
    let d : ℝ≥0 := ⟨1 - α, (sub_pos.mpr hα1).le⟩
    (∀ {p : ℝ}, 0 < p → p < 1 - Real.exp (-1) → let μ := logarithmicSeriesMeasure p
      backwardStationaryLaw α (poissonMeasure r ∗ μ) =
        poissonMeasure (r / d) ∗ backwardStationaryLaw α μ ∧
      IsUnderdispersed (backwardStationaryLaw α (poissonMeasure r ∗ μ))) ∧
    (∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1),
      let β := ProbabilityTheory.binomial 1 ⟨p, ⟨hp0.le, hp1.le⟩⟩
      backwardStationaryLaw α (poissonMeasure r ∗ β) =
        poissonMeasure (r / d) ∗ backwardStationaryLaw α β ∧
      IsUnderdispersed (backwardStationaryLaw α (poissonMeasure r ∗ β))) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∀ {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1),
      let β := ProbabilityTheory.binomial m ⟨p, ⟨hp0.le, hp1.le⟩⟩
      backwardStationaryLaw α (poissonMeasure r ∗ β) =
        poissonMeasure (r / d) ∗ backwardStationaryLaw α β ∧
      IsUnderdispersed (backwardStationaryLaw α (poissonMeasure r ∗ β))) ∧
    (∀ {lam q : ℝ}, 0 < lam → 0 < q → q < 1 → let μ := heineMeasure lam q
      backwardStationaryLaw α (poissonMeasure r ∗ μ) =
        poissonMeasure (r / d) ∗ backwardStationaryLaw α μ ∧
      IsUnderdispersed (backwardStationaryLaw α (poissonMeasure r ∗ μ))) := by
  have hstep : ∀ {μ : Measure ℕ} [IsProbabilityMeasure μ],
      Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ → IsUnderdispersed μ →
      backwardStationaryLaw α (poissonMeasure r ∗ μ) =
        poissonMeasure (r / ⟨1 - α, (sub_pos.mpr hα1).le⟩) ∗ backwardStationaryLaw α μ ∧
      IsUnderdispersed (backwardStationaryLaw α (poissonMeasure r ∗ μ)) := fun {μ} _ h2 hu ↦
    let h := backwardStationaryLaw_poissonMeasure_conv_and_underdispersed hα0 hα1 r μ h2
    ⟨h.1, h.2.mpr hu⟩
  refine ⟨fun {p} hp0 hp_lt ↦ ?_, fun {p} hp0 hp1 ↦ ?_, fun {m} hm {p} hp0 hp1 ↦ ?_,
    fun {lam q} hlam hq0 hq1 ↦ ?_⟩
  · have hp1 : p < 1 := hp_lt.trans (by have := Real.exp_pos (-1 : ℝ); linarith)
    have _ := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
    have hm : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
    exact hstep (by simpa [Function.comp_def] using
        (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _)
          hm.aemeasurable).1 (integrable_pow_of_zero_mem_interior_integrableExpSet
            (zero_mem_interior_integrableExpSet_logarithmicSeriesMeasure hp0 hp1) 2))
      ((variance_lt_integral_logarithmicSeriesMeasure_iff hp0 hp1).mpr hp_lt)
  · exact hstep (integrable_pow_natCast_binomial 1 2 _) (isUnderdispersed_binomial le_rfl hp0 hp1)
  · exact hstep (integrable_pow_natCast_binomial m 2 _) (isUnderdispersed_binomial hm hp0 hp1)
  · have _ := isProbabilityMeasure_heineMeasure hlam hq0 hq1
    exact hstep (integrable_pow_of_expSet_univ
        (integrableExpSet_id_map_cast_heineMeasure hlam hq0 hq1) 2)
      (variance_lt_integral_heineMeasure hlam hq0 hq1)

end ExtensionsViaConvolution

end Papers.arxiv_2103_10471
