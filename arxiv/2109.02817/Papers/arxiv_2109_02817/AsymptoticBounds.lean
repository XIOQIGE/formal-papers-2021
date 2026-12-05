module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ross Maller, Sidney Resnick, Soudabeh Shemehsavar, "Exact and Asymptotic Tests for Sufficient
Followup in Censored Survival Data", arXiv:2109.02817, https://arxiv.org/abs/2109.02817. Original
paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2109_02817.FiniteSample

import TauCeti.Probability.Quantile

/-!
# Shared Asymptotic Bounds and Stieltjes Pushforward Integrals

This module supplies shared finite-sample tail identities and 1D Stieltjes pushforward
integration lemmas for the large-sample theory (`\label{dQ3}`, Theorem 5.1 `\label{thQ2}`) of
Ross Maller, Sidney Resnick, and Soudabeh Shemehsavar, *Exact and Asymptotic Tests for Sufficient
Followup in Censored Survival Data* (`arXiv:2109.02817`).

## Main declarations

- `Papers.«arxiv-2109.02817».measureReal_sampleMaxTime_le`,
  `Papers.«arxiv-2109.02817».measureReal_sampleMaxUncensored_le`,
  `Papers.«arxiv-2109.02817».measureReal_jointMaxLawMeasure_compl_rect_le`: exact finite-sample
  tail identities for $M(n)$, $M_u(n)$, and `jointMaxLawMeasure`.
- `Papers.«arxiv-2109.02817».setIntegral_Ioc_measureReal_Iic_comp`,
  `Papers.«arxiv-2109.02817».integral_Ioc_censoredIncrement_pow_mul`,
  `Papers.«arxiv-2109.02817».integral_Ioc_jFun_comp`: 1D Stieltjes probability-integral-transform
  substitution formulas via `MeasureTheory.Measure.cdf_map_eq_volume_restrict`.

## Source correspondence

- Shared tail and Stieltjes integration machinery supporting `\label{thQ2}` (`\label{q00}`,
  `\label{q01}`, `\label{q02}`) and denominator convergence `denomFn → 1`.

## Formalization notes

None in this helper module.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Finset

namespace Papers.arxiv_2109_02817

/-! ### 1. Exact Tail Formulas for `M(n)`, `M_u(n)`, and `jointMaxLawMeasure` -/

section TailIdentities

/-- `sampleMaxTime ω ≤ x` iff every individual observed time satisfies `sampleTime ω i ≤ x`. -/
theorem sampleMaxTime_le_iff {n : ℕ} [NeZero n] (ω : Fin n → (ℝ × Bool) × ℝ) (x : ℝ) :
    sampleMaxTime ω ≤ x ↔ ∀ i : Fin n, sampleTime ω i ≤ x := by
  rw [sampleMaxTime_eq_sup', Finset.sup'_le_iff]
  simp

/-- Exact finite-sample CDF of `sampleMaxTime`: `P(M(n) ≤ x) = H(x)^n` for `1 ≤ n`. -/
theorem measureReal_sampleMaxTime_le (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (sampleMeasure n μF μG p).real {ω | sampleMaxTime ω ≤ x} = obsCdf μF μG p x ^ n := by
  let _ : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  let _ := isProbabilityMeasure_indivMeasure μF μG hp0 hp1
  let _ := isProbabilityMeasure_obsMeasure μF μG hp0 hp1
  have hset : {ω : Fin n → (ℝ × Bool) × ℝ | sampleMaxTime ω ≤ x} =
      Set.univ.pi fun _ : Fin n ↦ {ω₀ : (ℝ × Bool) × ℝ | (obsPair ω₀).1 ≤ x} := by
    ext ω
    simp [sampleMaxTime_le_iff, sampleTime_def]
  have hsingle : indivMeasure μF μG p {ω₀ : (ℝ × Bool) × ℝ | (obsPair ω₀).1 ≤ x} =
      ENNReal.ofReal (obsCdf μF μG p x) := by
    have hm : Measurable (fun ω₀ : (ℝ × Bool) × ℝ ↦ (obsPair ω₀).1) :=
      measurable_fst.comp measurable_obsPair
    rw [show {ω₀ : (ℝ × Bool) × ℝ | (obsPair ω₀).1 ≤ x} =
          (fun ω₀ ↦ (obsPair ω₀).1) ⁻¹' Set.Iic x from rfl,
      ← Measure.map_apply hm measurableSet_Iic, ← obsMeasure_def,
      ← ofReal_measureReal (μ := obsMeasure μF μG p) (s := Set.Iic x),
      ← cdf_eq_real, cdf_obsMeasure μF μG hp0 hp1 x]
  rw [measureReal_def, hset, sampleMeasure_def, Measure.pi_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  simp_rw [hsingle, ← ENNReal.ofReal_pow (obsCdf_nonneg μF μG hp0 x),
    ENNReal.toReal_ofReal (pow_nonneg (obsCdf_nonneg μF μG hp0 x) n)]

/-- For `t ≥ 0`, `sampleMaxUncensored ω ≤ t` iff every uncensored observation satisfies
`sampleTime ω i ≤ t`. -/
theorem sampleMaxUncensored_le_iff {n : ℕ} (ω : Fin n → (ℝ × Bool) × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    sampleMaxUncensored ω ≤ t ↔
      ∀ i : Fin n, sampleUncensored ω i = true → sampleTime ω i ≤ t := by
  rw [sampleMaxUncensored_def]
  split_ifs with hne
  · simp only [Finset.sup'_le_iff, uncensoredFinset_def, Finset.mem_filter, Finset.mem_univ,
      true_and]
  · simp only [ht, true_iff]
    intro i hi
    exact (hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩).elim

/-- `jFun` lies in `[0, 1]` when `0 ≤ p ≤ 1`. -/
theorem jFun_mem_Icc (μF μG : Measure ℝ) [IsProbabilityMeasure μF]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    jFun μF μG p t ∈ Set.Icc (0 : ℝ) 1 := by
  have hint_nn : 0 ≤ ∫ y in Set.Ioi t, survivalFun μG y ∂μF :=
    setIntegral_nonneg measurableSet_Ioi fun y _ ↦ survivalFun_nonneg μG y
  have hint_le : ∫ y in Set.Ioi t, survivalFun μG y ∂μF ≤ 1 := by
    calc ∫ y in Set.Ioi t, survivalFun μG y ∂μF
        ≤ ∫ _ in Set.Ioi t, (1 : ℝ) ∂μF :=
          setIntegral_mono_on (integrable_survivalFun_measure μF μG).integrableOn
            (integrableOn_const (hs := measure_ne_top μF _)) measurableSet_Ioi
            fun y _ ↦ survivalFun_le_one μG y
      _ = μF.real (Set.Ioi t) := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ ≤ 1 := measureReal_le_one
  rw [jFun_def]
  exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_right hp0 hint_le).trans hp1),
    sub_le_self 1 (mul_nonneg hp0 hint_nn)⟩

/-- Difference identity `jFun b - jFun a = uncensoredIncrement a b` for `a ≤ b`. -/
theorem jFun_sub_jFun_eq (μF μG : Measure ℝ) [IsProbabilityMeasure μF]
    {p a b : ℝ} (hab : a ≤ b) :
    jFun μF μG p b - jFun μF μG p a = uncensoredIncrement μF μG p a b := by
  rw [jFun_def, jFun_def, uncensoredIncrement_def]
  have hpart : Set.Ioc a b ∪ Set.Ioi b = Set.Ioi a := Set.Ioc_union_Ioi_eq_Ioi hab
  have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2
  have hu := setIntegral_union (s := Set.Ioc a b) (t := Set.Ioi b) hdisj measurableSet_Ioi
    (integrable_survivalFun_measure μF μG).integrableOn
    (integrable_survivalFun_measure μF μG).integrableOn
  rw [hpart] at hu
  rw [hu]
  ring

/-- When `rightEndpoint μG = (τG : EReal)` and `τG ≤ t`, `jFun μF μG p t = 1`. -/
theorem jFun_eq_one_of_rightEndpoint_le (μF μG : Measure ℝ)
    (p : ℝ) {τG t : ℝ} (hG : rightEndpoint μG = (τG : EReal)) (ht : τG ≤ t) :
    jFun μF μG p t = 1 := by
  have hcdf : cdf μG τG = 1 := (rightEndpoint_le_coe_iff μG).mp hG.le
  have hcongr : Set.EqOn (survivalFun μG) (fun _ ↦ 0) (Set.Ioi t) := fun y hy ↦ by
    have hyτ : τG ≤ y := ht.trans hy.le
    rw [survivalFun_def, le_antisymm (cdf_le_one μG y) (hcdf ▸ monotone_cdf μG hyτ), sub_self]
  rw [jFun_def, setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const,
    smul_zero, mul_zero, sub_zero]

/-- Exact finite-sample CDF of `sampleMaxUncensored` for `t ≥ 0`:
`P(M_u(n) ≤ t) = jFun(t)^n`. -/
theorem measureReal_sampleMaxUncensored_le (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (sampleMeasure n μF μG p).real {ω | sampleMaxUncensored ω ≤ t} =
      jFun μF μG p t ^ n := by
  let _ := isProbabilityMeasure_indivMeasure μF μG hp0 hp1
  let _ := isProbabilityMeasure_obsPairMeasure μF μG hp0 hp1
  have hset : {ω : Fin n → (ℝ × Bool) × ℝ | sampleMaxUncensored ω ≤ t} =
      Set.univ.pi fun _ : Fin n ↦
        {ω₀ : (ℝ × Bool) × ℝ | (obsPair ω₀).2 = true → (obsPair ω₀).1 ≤ t} := by
    ext ω
    simp [sampleMaxUncensored_le_iff ω ht, sampleUncensored_def, sampleTime_def]
  have hbad : indivMeasure μF μG p
      (obsPair ⁻¹' (Set.Ioi t ×ˢ ({true} : Set Bool))) =
      ENNReal.ofReal (p * ∫ y in Set.Ioi t, survivalFun μG y ∂μF) := by
    rw [← Measure.map_apply measurable_obsPair
        (measurableSet_Ioi.prod (measurableSet_singleton true)),
      ← obsPairMeasure_def, obsPairMeasure_prod_true μF μG hp0 hp1 measurableSet_Ioi]
    have hcongr : ∀ y ∈ Set.Ioi t, μG (Set.Ici y) = ENNReal.ofReal (survivalFun μG y) := by
      intro y _
      rw [← measureReal_Ici_eq_survivalFun μG y, ofReal_measureReal]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
    have hl := ofReal_integral_eq_lintegral_ofReal (μ := μF.restrict (Set.Ioi t))
      (integrable_survivalFun_measure μF μG).integrableOn
      (ae_of_all _ fun y ↦ survivalFun_nonneg μG y)
    rw [← hl, ENNReal.ofReal_mul hp0]
  have hcompl : {ω₀ : (ℝ × Bool) × ℝ | (obsPair ω₀).2 = true → (obsPair ω₀).1 ≤ t} =
      (obsPair ⁻¹' (Set.Ioi t ×ˢ ({true} : Set Bool)))ᶜ := by
    ext ω₀
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_preimage, Set.mem_prod,
      Set.mem_Ioi, Set.mem_singleton_iff, not_and]
    exact ⟨fun h hlt ht1 ↦ hlt.not_ge (h ht1),
      fun h ht1 ↦ not_lt.mp fun hlt ↦ h hlt ht1⟩
  have hsingle : indivMeasure μF μG p
      {ω₀ : (ℝ × Bool) × ℝ | (obsPair ω₀).2 = true → (obsPair ω₀).1 ≤ t} =
      ENNReal.ofReal (jFun μF μG p t) := by
    have hm : MeasurableSet (obsPair ⁻¹' (Set.Ioi t ×ˢ ({true} : Set Bool))) :=
      measurable_obsPair (measurableSet_Ioi.prod (measurableSet_singleton true))
    rw [hcompl, measure_compl hm (measure_ne_top _ _), measure_univ, hbad, jFun_def,
      ENNReal.ofReal_sub _ (mul_nonneg hp0
        (setIntegral_nonneg measurableSet_Ioi fun y _ ↦ survivalFun_nonneg μG y)),
      ENNReal.ofReal_one]
  have hj := jFun_mem_Icc μF μG hp0 hp1 t
  rw [measureReal_def, hset, sampleMeasure_def, Measure.pi_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  simp_rw [hsingle, ← ENNReal.ofReal_pow hj.1, ENNReal.toReal_ofReal (pow_nonneg hj.1 n)]

/-- `1 - c ≤ Real.exp (-c)` and `(1 - c)^n ≤ Real.exp (-n * c)` when `0 ≤ c ≤ 1`. -/
theorem pow_one_sub_le_exp_neg {n : ℕ} {c : ℝ} (_hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (1 - c) ^ n ≤ Real.exp (-(n : ℝ) * c) := by
  have h1 : 1 - c ≤ Real.exp (-c) := by linarith [Real.add_one_le_exp (-c)]
  calc (1 - c) ^ n ≤ (Real.exp (-c)) ^ n := pow_le_pow_left₀ (sub_nonneg.mpr hc1) h1 n
    _ = Real.exp (-(n : ℝ) * c) := by rw [← Real.exp_nat_mul]; ring_nf

/-- Tail bound for `jointMaxLawMeasure` outside a good rectangle `(t₀, ∞) × (x₀, ∞)`:
`(jointMaxLawMeasure n).real ({z | t₀ < z.1 ∧ x₀ < z.2}ᶜ) ≤ jFun(t₀)^n + H(x₀)^n`. -/
theorem measureReal_jointMaxLawMeasure_compl_rect_le (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (hn : 2 ≤ n)
    {t₀ x₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    (jointMaxLawMeasure μF μG p n).real ({z : ℝ × ℝ | t₀ < z.1 ∧ x₀ < z.2}ᶜ) ≤
      jFun μF μG p t₀ ^ n + obsCdf μF μG p x₀ ^ n := by
  let _ := isFiniteMeasure_jointMaxLawMeasure μF μG hp0 hp1 n
  let _ := isProbabilityMeasure_sampleMeasure n μF μG hp0 hp1
  let P_n := jointMaxLawMeasure μF μG p n
  have hcov : ({z : ℝ × ℝ | t₀ < z.1 ∧ x₀ < z.2}ᶜ) ⊆
      {z : ℝ × ℝ | z.1 ≤ t₀} ∪ {z : ℝ × ℝ | z.2 ≤ x₀} := by
    rintro ⟨t, x⟩ hz
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_lt, Set.mem_union] at hz ⊢
    rcases le_or_gt t t₀ with ht | ht
    · exact Or.inl ht
    · exact Or.inr (hz ht)
  have hm1 : P_n.real {z : ℝ × ℝ | z.1 ≤ t₀} ≤ jFun μF μG p t₀ ^ n := by
    have hmap : P_n.real {z : ℝ × ℝ | z.1 ≤ t₀} =
        (sampleMeasure n μF μG p).real
          {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧
            sampleMaxUncensored ω ≤ t₀} := by
      dsimp only [P_n]
      rw [← jointMaxLawMeasure_eq_map_restrict μF μG hp0 hp1 hn,
        map_measureReal_apply (measurable_sampleMaxUncensored.prodMk measurable_sampleMaxTime)
          (measurableSet_le measurable_fst measurable_const),
        measureReal_restrict_apply
          ((measurable_sampleMaxUncensored.prodMk measurable_sampleMaxTime)
            (measurableSet_le measurable_fst measurable_const))]
      congr 1; ext ω; simp [and_comm, and_left_comm]
    rw [hmap, ← measureReal_sampleMaxUncensored_le μF μG hp0 hp1 n ht₀]
    exact measureReal_mono fun _ h ↦ h.2.2
  have hm2 : P_n.real {z : ℝ × ℝ | z.2 ≤ x₀} ≤ obsCdf μF μG p x₀ ^ n := by
    have hmap : P_n.real {z : ℝ × ℝ | z.2 ≤ x₀} =
        (sampleMeasure n μF μG p).real
          {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧
            sampleMaxTime ω ≤ x₀} := by
      dsimp only [P_n]
      rw [← jointMaxLawMeasure_eq_map_restrict μF μG hp0 hp1 hn,
        map_measureReal_apply (measurable_sampleMaxUncensored.prodMk measurable_sampleMaxTime)
          (measurableSet_le measurable_snd measurable_const),
        measureReal_restrict_apply
          ((measurable_sampleMaxUncensored.prodMk measurable_sampleMaxTime)
            (measurableSet_le measurable_snd measurable_const))]
      congr 1; ext ω; simp [and_comm, and_left_comm]
    rw [hmap, ← measureReal_sampleMaxTime_le μF μG hp0 hp1 (by omega : 1 ≤ n) x₀]
    exact measureReal_mono fun _ h ↦ h.2.2
  exact (measureReal_mono hcov).trans ((measureReal_union_le _ _).trans (add_le_add hm1 hm2))

/-- Exact partition of `1 - (censoredIncrement μF μG p t τG + obsCdf μF μG p t) = 1 - jFun t`. -/
theorem censoredIncrement_add_obsCdf_eq_jFun (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {τG t : ℝ}
    (hG : rightEndpoint μG = (τG : EReal)) (ht : t ≤ τG) :
    censoredIncrement μF μG p t τG + obsCdf μF μG p t = jFun μF μG p t := by
  have hcdfG : cdf μG τG = 1 := (rightEndpoint_le_coe_iff μG).mp hG.le
  have hobsτ : obsCdf μF μG p τG = 1 := by
    rw [obsCdf_def, obsSurvival_def, survivalFun_def, hcdfG, sub_self, mul_zero, sub_zero]
  have hdiff := obsCdf_sub_eq_uncensored_add_censored μF μG hp0 hp1 ht
  rw [hobsτ] at hdiff
  have hcongr : Set.EqOn (survivalFun μG) (fun _ ↦ 0) (Set.Ioi τG) := fun y hy ↦ by
    rw [survivalFun_def, le_antisymm (cdf_le_one μG y) (hcdfG ▸ monotone_cdf μG hy.le), sub_self]
  have hpart : ∫ y in Set.Ioi t, survivalFun μG y ∂μF =
      ∫ y in Set.Ioc t τG, survivalFun μG y ∂μF := by
    have hu := setIntegral_union (s := Set.Ioc t τG) (t := Set.Ioi τG)
      (Set.disjoint_left.mpr fun y h1 h2 ↦
        (Set.mem_Ioc.mp h1).2.not_gt (Set.mem_Ioi.mp h2))
      measurableSet_Ioi (integrable_survivalFun_measure μF μG).integrableOn
      (integrable_survivalFun_measure μF μG).integrableOn
    rw [Set.Ioc_union_Ioi_eq_Ioi ht,
      setIntegral_congr_fun measurableSet_Ioi hcongr, MeasureTheory.integral_const,
      smul_zero, add_zero] at hu
    exact hu
  rw [jFun_def, hpart, ← uncensoredIncrement_def]
  linarith

/-- For `t ≤ x`, `censoredIncrement μF μG p t x + obsCdf μF μG p t ≤ 1`. -/
theorem censoredIncrement_add_obsCdf_le_one (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {t x : ℝ} (htx : t ≤ x) :
    censoredIncrement μF μG p t x + obsCdf μF μG p t ≤ 1 := by
  have hdiff := obsCdf_sub_eq_uncensored_add_censored μF μG hp0 hp1 htx
  have hu := uncensoredIncrement_nonneg μF μG hp0 t x
  have hle := obsCdf_le_one μF μG hp1 x
  linarith

/-- Exact deficit identity for `t ≤ τF ≤ x` in Cases 2 and 3:
`1 - (censoredIncrement μF μG p t x + obsCdf μF μG p t) =
  (1 - p) * survivalFun μG x + uncensoredIncrement μF μG p t τF`. -/
theorem one_sub_censoredIncrement_add_obsCdf_eq (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p τF : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hF : rightEndpoint μF = (τF : EReal))
    {t x : ℝ} (htF : t ≤ τF) (hFx : τF ≤ x) :
    1 - (censoredIncrement μF μG p t x + obsCdf μF μG p t) =
      (1 - p) * survivalFun μG x + uncensoredIncrement μF μG p t τF := by
  have hcdfF : cdf μF τF = 1 := (rightEndpoint_le_coe_iff μF).mp hF.le
  have hobsτ : obsCdf μF μG p τF = 1 - (1 - p) * survivalFun μG τF := by
    rw [obsCdf_def, obsSurvival_def, improperSurvival_def, improperCdf_def, hcdfF, mul_one]
  have hpart : censoredIncrement μF μG p t x =
      censoredIncrement μF μG p t τF + censoredIncrement μF μG p τF x := by
    rw [censoredIncrement_def, censoredIncrement_def, censoredIncrement_def,
      ← Set.Ioc_union_Ioc_eq_Ioc htF hFx,
      setIntegral_union
        (Set.disjoint_left.mpr fun _ h1 h2 ↦
          (Set.mem_Ioc.mp h1).2.not_gt (Set.mem_Ioc.mp h2).1)
        measurableSet_Ioc
        (integrable_improperSurvival_measure μF μG hp0 hp1).integrableOn
        (integrable_improperSurvival_measure μF μG hp0 hp1).integrableOn]
  have hc2 : censoredIncrement μF μG p τF x =
      (1 - p) * (survivalFun μG τF - survivalFun μG x) := by
    rw [censoredIncrement_def]
    have hcongr : Set.EqOn (improperSurvival μF p) (fun _ ↦ 1 - p) (Set.Ioc τF x) := fun z hz ↦ by
      rw [improperSurvival_def, improperCdf_def,
        le_antisymm (cdf_le_one μF z) (hcdfF ▸ monotone_cdf μF hz.1.le), mul_one]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, setIntegral_const, smul_eq_mul,
      μG.measureReal_Ioc_eq_cdf_sub hFx, survivalFun_def, survivalFun_def]
    ring
  have hdiff := obsCdf_sub_eq_uncensored_add_censored μF μG hp0 hp1 htF
  linarith

end TailIdentities

/-! ### 2. 1D Stieltjes Pushforward Integration via `cdf_map_eq_volume_restrict` -/

section StieltjesIntegration

/-- Exact 1D Stieltjes change-of-variables for any finite atomless Borel measure `ν`:
`∫ x in Ioc a b, g (ν.real (Iic x)) ∂ν = ∫ u in (ν.real (Iic a))..(ν.real (Iic b)), g u`. -/
theorem setIntegral_Ioc_measureReal_Iic_comp (ν : Measure ℝ)
    [IsFiniteMeasure ν] [NullSingletonClass ν] {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc 0 (ν.real Set.univ))) :
    ∫ x in Set.Ioc a b, g (ν.real (Set.Iic x)) ∂ν =
      ∫ u in (ν.real (Iic a))..(ν.real (Iic b)), g u := by
  let M : ℝ := ν.real Set.univ
  have hM_nn : 0 ≤ M := measureReal_nonneg
  rcases hM_nn.eq_or_lt with hM0 | hMpos
  · have hν_univ : ν Set.univ = 0 := by
      by_contra h
      have hpos : 0 < (ν Set.univ).toReal := ENNReal.toReal_pos h (measure_ne_top ν _)
      change 0 < M at hpos
      linarith
    have hν0 : ν = 0 := Measure.measure_univ_eq_zero.mp hν_univ
    subst hν0
    simp
  · have hMne : M ≠ 0 := hMpos.ne'
    let ν₁ : Measure ℝ := (ENNReal.ofReal M)⁻¹ • ν
    have hprob : IsProbabilityMeasure ν₁ := by
      refine ⟨?_⟩
      rw [smul_apply, smul_eq_mul,
        show ν Set.univ = ENNReal.ofReal M from (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hMpos).ne' ENNReal.ofReal_lt_top.ne]
    have hnull : NullSingletonClass ν₁ :=
      ⟨fun x ↦ by simp [ν₁, measure_singleton x]⟩
    have hcdf (x : ℝ) : ν.real (Set.Iic x) = M * cdf ν₁ x := by
      rw [cdf_eq_real, measureReal_def, measureReal_def]
      change (ν (Set.Iic x)).toReal = M * (((ENNReal.ofReal M)⁻¹ • ν) (Set.Iic x)).toReal
      rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal hM_nn, mul_inv_cancel_left₀ hMne]
    have ha_mem : cdf ν₁ a ∈ Set.Icc (0 : ℝ) 1 := ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
    have hb_mem : cdf ν₁ b ∈ Set.Icc (0 : ℝ) 1 := ⟨cdf_nonneg _ _, cdf_le_one _ _⟩
    have hab_cdf : cdf ν₁ a ≤ cdf ν₁ b := monotone_cdf ν₁ hab
    have hpre_ae : (Set.Ioc a b : Set ℝ) =ᵐ[ν₁]
        (cdf ν₁) ⁻¹' Set.Ioc (cdf ν₁ a) (cdf ν₁ b) := by
      have hnull_a : ν₁ {x : ℝ | cdf ν₁ x = cdf ν₁ a} = 0 := by
        change ν₁ (cdf ν₁ ⁻¹' {cdf ν₁ a}) = 0
        rw [← Measure.map_apply (monotone_cdf ν₁).measurable (measurableSet_singleton _),
          Measure.cdf_map_eq_volume_restrict ν₁,
          Measure.restrict_apply (measurableSet_singleton _)]
        exact measure_mono_null Set.inter_subset_left Real.volume_singleton
      have hnull_b : ν₁ {x : ℝ | cdf ν₁ x = cdf ν₁ b} = 0 := by
        change ν₁ (cdf ν₁ ⁻¹' {cdf ν₁ b}) = 0
        rw [← Measure.map_apply (monotone_cdf ν₁).measurable (measurableSet_singleton _),
          Measure.cdf_map_eq_volume_restrict ν₁,
          Measure.restrict_apply (measurableSet_singleton _)]
        exact measure_mono_null Set.inter_subset_left Real.volume_singleton
      have ha_ae : ∀ᵐ x ∂ν₁, cdf ν₁ x ≠ cdf ν₁ a :=
        ae_iff.mpr (by simpa only [not_not] using hnull_a)
      have hb_ae : ∀ᵐ x ∂ν₁, cdf ν₁ x ≠ cdf ν₁ b :=
        ae_iff.mpr (by simpa only [not_not] using hnull_b)
      filter_upwards [ha_ae, hb_ae] with x hxa hxb
      simp only [Set.mem_Ioc, Set.mem_preimage]
      constructor
      · rintro ⟨hax, hxb_le⟩
        exact ⟨lt_of_le_of_ne (monotone_cdf ν₁ hax.le) (Ne.symm hxa),
          monotone_cdf ν₁ hxb_le⟩
      · rintro ⟨hca, hcb⟩
        refine ⟨?_, ?_⟩
        · by_contra! hle
          exact hca.not_ge (monotone_cdf ν₁ hle)
        · by_contra! hgt
          exact hxb (le_antisymm hcb (monotone_cdf ν₁ hgt.le))
    have hg_comp : ContinuousOn (fun u ↦ g (M * u)) (Set.Icc (0 : ℝ) 1) :=
      hg.comp (continuous_const_mul M).continuousOn fun u hu ↦
        ⟨mul_nonneg hM_nn hu.1, mul_le_of_le_one_right hM_nn hu.2⟩
    have haesm : AEStronglyMeasurable (fun u ↦ g (M * u)) (Measure.map (cdf ν₁) ν₁) := by
      rw [Measure.cdf_map_eq_volume_restrict ν₁]
      exact hg_comp.aestronglyMeasurable measurableSet_Icc
    have hsm : (∫ x in Set.Ioc a b, g (ν.real (Set.Iic x)) ∂ν) =
        M * ∫ x in Set.Ioc a b, g (M * cdf ν₁ x) ∂ν₁ := by
      have hν_eq : ν = ENNReal.ofReal M • ν₁ := by
        rw [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hMpos).ne'
          ENNReal.ofReal_lt_top.ne, one_smul]
      simp_rw [hcdf]
      conv_lhs => rw [hν_eq, Measure.restrict_smul, integral_smul_measure,
        ENNReal.toReal_ofReal hM_nn, smul_eq_mul]
    have hsub : Set.Ioc (cdf ν₁ a) (cdf ν₁ b) ⊆ Set.Icc (0 : ℝ) 1 := fun u hu ↦
      ⟨ha_mem.1.trans hu.1.le, hu.2.trans hb_mem.2⟩
    rw [hsm, setIntegral_congr_set hpre_ae,
      ← setIntegral_map measurableSet_Ioc haesm (monotone_cdf ν₁).measurable.aemeasurable,
      Measure.cdf_map_eq_volume_restrict ν₁, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr hsub, ← intervalIntegral.integral_of_le hab_cdf,
      intervalIntegral.integral_comp_mul_left (f := g) hMne, smul_eq_mul,
      mul_inv_cancel_left₀ hMne, ← hcdf a, ← hcdf b]

/-- Exact Stieltjes power evaluation for the inner `x`-integral in `jointMaxLawMeasure`:
`((n - 1) * ∫ x in Ioc a b, (censoredIncrement p t x + obsCdf p t)^(n - 2) * F̄*(x) ∂μG) =
  (censoredIncrement p t b + obsCdf p t)^(n - 1) -
    (censoredIncrement p t a + obsCdf p t)^(n - 1)` for `2 ≤ n` and `t ≤ a ≤ b`. -/
theorem integral_Ioc_censoredIncrement_pow_mul (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (hn : 2 ≤ n)
    {t a b : ℝ} (hta : t ≤ a) (hab : a ≤ b) :
    ((n : ℝ) - 1) *
        ∫ x in Set.Ioc a b,
          (censoredIncrement μF μG p t x + obsCdf μF μG p t) ^ (n - 2) *
            improperSurvival μF p x ∂μG =
      (censoredIncrement μF μG p t b + obsCdf μF μG p t) ^ (n - 1) -
        (censoredIncrement μF μG p t a + obsCdf μF μG p t) ^ (n - 1) := by
  let ν : Measure ℝ := μG.withDensity (fun z ↦ ENNReal.ofReal (improperSurvival μF p z))
  let _ : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    calc ∫⁻ z, ENNReal.ofReal (improperSurvival μF p z) ∂μG
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μG := lintegral_mono fun z ↦
          ENNReal.ofReal_le_one.mpr (improperSurvival_le_one hp0 z)
      _ = 1 := by simp
      _ < ⊤ := ENNReal.one_lt_top
  let _ : NullSingletonClass ν :=
    ⟨fun x ↦ withDensity_absolutelyContinuous μG _ (measure_singleton x)⟩
  have hwd_meas : Measurable fun z ↦ ENNReal.ofReal (improperSurvival μF p z) :=
    ENNReal.measurable_ofReal.comp (continuous_improperSurvival μF p).measurable
  have hwd_real (s : Set ℝ) (hs : MeasurableSet s) :
      ν.real s = ∫ z in s, improperSurvival μF p z ∂μG := by
    rw [measureReal_def, withDensity_apply _ hs,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_improperSurvival_measure μF μG hp0 hp1).integrableOn
        (ae_of_all _ fun z ↦ improperSurvival_nonneg hp1 z),
      ENNReal.toReal_ofReal (setIntegral_nonneg hs fun z _ ↦ improperSurvival_nonneg hp1 z)]
  have hc_rel {x : ℝ} (htx : t ≤ x) :
      censoredIncrement μF μG p t x + obsCdf μF μG p t =
        (obsCdf μF μG p t - ν.real (Set.Iic t)) + ν.real (Set.Iic x) := by
    have hsplit : Set.Iic t ∪ Set.Ioc t x = Set.Iic x := Set.Iic_union_Ioc_eq_Iic htx
    have hdisj : Disjoint (Set.Iic t) (Set.Ioc t x) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1 : _ ≤ t).not_gt h2.1
    have hm : ν.real (Set.Iic x) = ν.real (Set.Iic t) + ν.real (Set.Ioc t x) := by
      rw [← hsplit, measureReal_union hdisj measurableSet_Ioc]
    rw [hm, hwd_real (Set.Ioc t x) measurableSet_Ioc, ← censoredIncrement_def]
    ring
  let c₀ : ℝ := obsCdf μF μG p t - ν.real (Set.Iic t)
  have hint_wd :
      ∫ x in Set.Ioc a b,
          (censoredIncrement μF μG p t x + obsCdf μF μG p t) ^ (n - 2) *
            improperSurvival μF p x ∂μG =
        ∫ x in Set.Ioc a b, (c₀ + ν.real (Set.Iic x)) ^ (n - 2) ∂ν := by
    have hcongr1 :
        ∫ x in Set.Ioc a b, (c₀ + ν.real (Set.Iic x)) ^ (n - 2) ∂ν =
          ∫ x in Set.Ioc a b,
            improperSurvival μF p x * (c₀ + ν.real (Set.Iic x)) ^ (n - 2) ∂μG := by
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hwd_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      rw [ENNReal.toReal_ofReal (improperSurvival_nonneg hp1 x), smul_eq_mul]
    rw [hcongr1]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [hc_rel (hta.trans hx.1.le), mul_comm]
  have hcomp := setIntegral_Ioc_measureReal_Iic_comp ν hab
    (g := fun u ↦ (c₀ + u) ^ (n - 2))
    (fun u _ ↦ (continuous_const.add continuous_id).pow _ |>.continuousWithinAt)
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hderiv (u : ℝ) (_ : u ∈ Set.uIcc (ν.real (Set.Iic a)) (ν.real (Set.Iic b))) :
      HasDerivAt (fun v : ℝ ↦ (c₀ + v) ^ (n - 1) / ((n : ℝ) - 1))
        ((c₀ + u) ^ (n - 2)) u := by
    have hbase : HasDerivAt (fun v : ℝ ↦ c₀ + v) 1 u := (hasDerivAt_id u).const_add c₀
    have hp := hbase.pow (n - 1)
    rw [show n - 1 - 1 = n - 2 by omega] at hp
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hcast] at hp
    simpa [mul_div_cancel_left₀ _ hn1_ne] using hp.div_const ((n : ℝ) - 1)
  have hint_iv := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.add continuous_id).pow (n - 2)).intervalIntegrable _ _)
  rw [hint_wd, hcomp, hint_iv, mul_sub, mul_div_cancel₀ _ hn1_ne,
    mul_div_cancel₀ _ hn1_ne, ← hc_rel hta, ← hc_rel (hta.trans hab)]

/-- Outer Case 1 Stieltjes pushforward in `t` against `p * Ḡ(t) ∂μF`:
`∫ t in Ioc t₁ t₂, g (1 - jFun t) * (p * Ḡ(t)) ∂μF =
  ∫ u in (1 - jFun t₂)..(1 - jFun t₁), g u` for `t₁ ≤ t₂ ≤ τG` and `g` continuous on `[0, 1]`. -/
theorem integral_Ioc_jFun_comp (μF μG : Measure ℝ) [IsNonnegContinuousProb μF]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {τG t₁ t₂ : ℝ}
    (hG : rightEndpoint μG = (τG : EReal)) (h12 : t₁ ≤ t₂) (ht₂ : t₂ ≤ τG)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    ∫ t in Set.Ioc t₁ t₂, g (1 - jFun μF μG p t) * (p * survivalFun μG t) ∂μF =
      ∫ u in (1 - jFun μF μG p t₂)..(1 - jFun μF μG p t₁), g u := by
  let ν : Measure ℝ :=
    (μF.restrict (Set.Iic τG)).withDensity (fun y ↦ ENNReal.ofReal (p * survivalFun μG y))
  let _ : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    calc ∫⁻ y, ENNReal.ofReal (p * survivalFun μG y) ∂(μF.restrict (Set.Iic τG))
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(μF.restrict (Set.Iic τG)) := lintegral_mono fun y ↦
          ENNReal.ofReal_le_one.mpr
            ((mul_le_of_le_one_right hp0 (survivalFun_le_one μG y)).trans hp1)
      _ = (μF.restrict (Set.Iic τG)) Set.univ := by simp
      _ < ⊤ := measure_lt_top _ _
  let _ : NullSingletonClass ν :=
    ⟨fun x ↦ withDensity_absolutelyContinuous _ _ (by
      rw [Measure.restrict_apply (measurableSet_singleton x)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton x))⟩
  have hwd_meas : Measurable fun y ↦ ENNReal.ofReal (p * survivalFun μG y) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_survivalFun μG))
  have hwd_real (s : Set ℝ) (hs : MeasurableSet s) :
      ν.real s = p * ∫ y in s ∩ Set.Iic τG, survivalFun μG y ∂μF := by
    have hint : Integrable (fun y ↦ p * survivalFun μG y) (μF.restrict (s ∩ Set.Iic τG)) :=
      ((integrable_survivalFun_measure μF μG).const_mul p).integrableOn
    rw [measureReal_def, withDensity_apply _ hs, Measure.restrict_restrict hs,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun y ↦ mul_nonneg hp0 (survivalFun_nonneg μG y)),
      ENNReal.toReal_ofReal (setIntegral_nonneg (hs.inter measurableSet_Iic)
        fun y _ ↦ mul_nonneg hp0 (survivalFun_nonneg μG y)), integral_const_mul]
  let M : ℝ := ν.real Set.univ
  have hM_eq : M = ν.real (Set.Iic τG) := by
    dsimp only [M]
    rw [hwd_real Set.univ MeasurableSet.univ, Set.univ_inter,
      hwd_real (Set.Iic τG) measurableSet_Iic, Set.inter_self]
  have hM_le : M ≤ 1 := by
    dsimp only [M]
    rw [hwd_real Set.univ MeasurableSet.univ, Set.univ_inter]
    calc p * ∫ y in Set.Iic τG, survivalFun μG y ∂μF
        ≤ 1 * ∫ _ in Set.Iic τG, (1 : ℝ) ∂μF := by
          refine mul_le_mul hp1 (setIntegral_mono_on
            (integrable_survivalFun_measure μF μG).integrableOn
            (integrableOn_const (hs := measure_ne_top μF _)) measurableSet_Iic
            fun y _ ↦ survivalFun_le_one μG y)
            (setIntegral_nonneg measurableSet_Iic fun y _ ↦ survivalFun_nonneg μG y) zero_le_one
      _ = μF.real (Set.Iic τG) := by simp
      _ ≤ 1 := measureReal_le_one
  have hj_rel {t : ℝ} (ht : t ≤ τG) :
      1 - jFun μF μG p t = M - ν.real (Set.Iic t) := by
    have hsplit : Set.Iic t ∪ Set.Ioc t τG = Set.Iic τG := Set.Iic_union_Ioc_eq_Iic ht
    have hdisj : Disjoint (Set.Iic t) (Set.Ioc t τG) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1 : _ ≤ t).not_gt h2.1
    have hsub : M - ν.real (Set.Iic t) = ν.real (Set.Ioc t τG) := by
      rw [hM_eq, ← hsplit, measureReal_union hdisj measurableSet_Ioc]; ring
    rw [hsub, hwd_real (Set.Ioc t τG) measurableSet_Ioc,
      Set.inter_eq_left.mpr (fun _ h ↦ (Set.mem_Ioc.mp h).2),
      ← uncensoredIncrement_def, ← jFun_sub_jFun_eq μF μG ht,
      jFun_eq_one_of_rightEndpoint_le μF μG p hG le_rfl]
  have hpush :
      ∫ t in Set.Ioc t₁ t₂, g (1 - jFun μF μG p t) * (p * survivalFun μG t) ∂μF =
        ∫ t in Set.Ioc t₁ t₂, g (M - ν.real (Set.Iic t)) ∂ν := by
    have hsub_t : Set.Ioc t₁ t₂ ⊆ Set.Iic τG := fun _ hy ↦ hy.2.trans ht₂
    rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hwd_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub_t]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg hp0 (survivalFun_nonneg μG t)), smul_eq_mul,
      hj_rel (ht.2.trans ht₂), mul_comm]
  have hg_sub : ContinuousOn (fun v ↦ g (M - v)) (Set.Icc 0 M) :=
    hg.comp (continuous_const.sub continuous_id).continuousOn fun v hv ↦
      ⟨sub_nonneg.mpr hv.2, (sub_le_self M hv.1).trans hM_le⟩
  rw [hpush, setIntegral_Ioc_measureReal_Iic_comp ν h12 hg_sub,
    intervalIntegral.integral_comp_sub_left (f := g) M,
    hj_rel (h12.trans ht₂), hj_rel ht₂]

end StieltjesIntegration

end Papers.arxiv_2109_02817


