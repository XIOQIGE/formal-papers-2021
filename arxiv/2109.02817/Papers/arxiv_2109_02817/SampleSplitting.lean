module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ross Maller, Sidney Resnick, Soudabeh Shemehsavar, "Exact and Asymptotic Tests for Sufficient
Followup in Censored Survival Data", arXiv:2109.02817, https://arxiv.org/abs/2109.02817. Original
paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2109_02817.KernelBounds

import TauCeti.Probability.Distributions.PoissonBinomial.Count

/-!
# Sample Splitting, Joint Law of $(M_u(n), M(n))$, and Lemma 4.1

This module proves the observable-space product disintegration, chamber decomposition around
$(M_u(n), M(n))$, the exact bivariate joint law $P_n(\mathrm{d}t, \mathrm{d}x)$
(Eq. `\label{dtdx}`), and Lemma 4.1 (`\label{lem1}`, Parts (i) and (ii)) directly on the canonical
product probability measure `sampleMeasure n μF μG p` for Ross Maller, Sidney Resnick, and
Soudabeh Shemehsavar, *Exact and Asymptotic Tests for Sufficient Followup in Censored Survival
Data* (`arXiv:2109.02817`).

## Main declarations

- `Papers.arxiv_2109_02817.sampleMeasure_chamber_binom`: conditional binomial
  counting formula over the chamber partition around $(M_u(n), M(n))$.
- `Papers.arxiv_2109_02817.jointMaxLawMeasure_eq_map_restrict`:
  joint bivariate distribution $P_n(\mathrm{d}t, \mathrm{d}x)$ of $(M_u(n), M(n))$ restricted to
  $\{0 < M_u(n) < M(n)\}$.
- `Papers.arxiv_2109_02817.measureReal_numCensoredGt_eq_of_mem`,
  `cond_numCensoredGt_eq_of_mem`: Lemma 4.1 Part (i) (Eq. (4.5)).
- `Papers.arxiv_2109_02817.measureReal_followupCount_eq_of_mem`,
  `cond_followupCount_eq_of_mem`: Lemma 4.1 Part (ii) (Eq. (4.6)).

## Source correspondence

- Eq. (4.7): `jointMaxLawMeasure_eq_map_restrict`, `isFiniteMeasure_jointMaxLawMeasure`,
  `ae_mem_support_jointMaxLawMeasure`, `ae_le_of_rightEndpoint_jointMaxLawMeasure`.
- Lemma 4.1, Eqs. (4.5)–(4.6): `measureReal_numCensoredGt_eq_of_mem`,
  `cond_numCensoredGt_eq_of_mem`, `measureReal_followupCount_eq_of_mem`,
  `cond_followupCount_eq_of_mem`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Finset

namespace Papers.arxiv_2109_02817

/-! ### 1. Observable-Space Product Disintegration and Chamber Partition -/

section ObservableProduct

/-- Maximum observed time on `Fin n → ℝ × Bool`. -/
def pairMaxTime {n : ℕ} (y : Fin n → ℝ × Bool) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then Finset.univ.sup' h (fun i ↦ (y i).1) else 0

/-- Definitional unfolding of `pairMaxTime`. -/
theorem pairMaxTime_def {n : ℕ} (y : Fin n → ℝ × Bool) :
    pairMaxTime y =
      if h : (Finset.univ : Finset (Fin n)).Nonempty then
        Finset.univ.sup' h (fun i ↦ (y i).1) else 0 := rfl

/-- Finset of uncensored indices on `Fin n → ℝ × Bool`. -/
def pairUncensoredFinset {n : ℕ} (y : Fin n → ℝ × Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (y i).2 = true

/-- Definitional unfolding of `pairUncensoredFinset`. -/
theorem pairUncensoredFinset_def {n : ℕ} (y : Fin n → ℝ × Bool) :
    pairUncensoredFinset y = Finset.univ.filter fun i ↦ (y i).2 = true := rfl

/-- Maximum uncensored observed time on `Fin n → ℝ × Bool` (or `0` if all censored). -/
def pairMaxUncensored {n : ℕ} (y : Fin n → ℝ × Bool) : ℝ :=
  if h : (pairUncensoredFinset y).Nonempty then
    (pairUncensoredFinset y).sup' h (fun i ↦ (y i).1) else 0

/-- Definitional unfolding of `pairMaxUncensored`. -/
theorem pairMaxUncensored_def {n : ℕ} (y : Fin n → ℝ × Bool) :
    pairMaxUncensored y =
      if h : (pairUncensoredFinset y).Nonempty then
        (pairUncensoredFinset y).sup' h (fun i ↦ (y i).1) else 0 := rfl

private def pairNumCensoredGt {n : ℕ} (y : Fin n → ℝ × Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ (y i).2 = false ∧ pairMaxUncensored y < (y i).1).card

private def pairFollowupCount {n : ℕ} (y : Fin n → ℝ × Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ (y i).2 = true ∧
    2 * pairMaxUncensored y - pairMaxTime y ≤ (y i).1 ∧ (y i).1 < pairMaxUncensored y).card

@[simp] theorem pairMaxTime_obsPair {n : ℕ} (ω : Fin n → (ℝ × Bool) × ℝ) :
    pairMaxTime (fun i ↦ obsPair (ω i)) = sampleMaxTime ω := rfl

@[simp] theorem pairUncensoredFinset_obsPair {n : ℕ} (ω : Fin n → (ℝ × Bool) × ℝ) :
    pairUncensoredFinset (fun i ↦ obsPair (ω i)) = uncensoredFinset ω := rfl

@[simp] theorem pairMaxUncensored_obsPair {n : ℕ} (ω : Fin n → (ℝ × Bool) × ℝ) :
    pairMaxUncensored (fun i ↦ obsPair (ω i)) = sampleMaxUncensored ω := rfl

private lemma pairNumCensoredGt_obsPair {n : ℕ} (ω : Fin n → (ℝ × Bool) × ℝ) :
    pairNumCensoredGt (fun i ↦ obsPair (ω i)) = numCensoredGt ω := rfl

private lemma pairFollowupCount_obsPair {n : ℕ} (ω : Fin n → (ℝ × Bool) × ℝ) :
    pairFollowupCount (fun i ↦ obsPair (ω i)) = followupCount ω := rfl

private lemma measurable_card_filter_pred {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {P : ι → α → Prop} [∀ i, DecidablePred (P i)]
    (hP : ∀ i, MeasurableSet {a : α | P i a}) :
    Measurable fun a : α ↦ #{i : ι | P i a} := by
  have hsum : (fun a : α ↦ #{i : ι | P i a}) =
      fun a ↦ ∑ i : ι, if P i a then (1 : ℕ) else 0 := by
    ext a; simp only [Finset.card_filter]
  rw [hsum]
  exact Finset.measurable_sum _ fun i _ ↦ Measurable.ite (hP i) measurable_const measurable_const

@[fun_prop] theorem measurable_pairMaxTime {n : ℕ} : Measurable (@pairMaxTime n) := by
  by_cases hn : (Finset.univ : Finset (Fin n)).Nonempty
  · rw [show (@pairMaxTime n) = Finset.univ.sup' hn (fun i y ↦ (y i).1) from
      funext fun y ↦ by rw [pairMaxTime, dite_eq_left hn, Finset.sup'_apply]]
    exact Finset.measurable_sup' hn fun i _ ↦ measurable_fst.comp (measurable_pi_apply i)
  · rw [show (@pairMaxTime n) = fun _ ↦ 0 from funext fun y ↦ by rw [pairMaxTime, dite_eq_right hn]]
    exact measurable_const

@[fun_prop] theorem measurable_pairMaxUncensored {n : ℕ} : Measurable (@pairMaxUncensored n) := by
  classical
  have hset (S : Finset (Fin n)) :
      MeasurableSet {y : Fin n → ℝ × Bool | S = pairUncensoredFinset y} := by
    have heq : {y : Fin n → ℝ × Bool | S = pairUncensoredFinset y} =
        ⋂ i : Fin n, if i ∈ S then {y | (y i).2 = true} else {y | (y i).2 = false} := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff, pairUncensoredFinset,
        Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
      · by_cases hi : i ∈ S
        · simp [hi, (h i).mp hi]
        · simp only [hi, ↓reduceIte, Set.mem_ofPred_eq]
          exact Bool.eq_false_iff.mpr (mt (h i).mpr hi)
      · have hti := h i; by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte, Set.mem_ofPred_eq] at hti; exact ⟨fun _ ↦ hti, fun _ ↦ hi⟩
        · simp only [hi, ↓reduceIte, Set.mem_ofPred_eq] at hti
          exact ⟨fun hm ↦ (hi hm).elim, fun ht ↦ by simp [hti] at ht⟩
    rw [heq]; refine MeasurableSet.iInter fun i ↦ ?_; split_ifs
    · exact (measurable_snd.comp (measurable_pi_apply i)) (measurableSet_singleton true)
    · exact (measurable_snd.comp (measurable_pi_apply i)) (measurableSet_singleton false)
  have hsum : (@pairMaxUncensored n) = fun y ↦ ∑ S : Finset (Fin n),
      if S = pairUncensoredFinset y then
        if hS : S.Nonempty then S.sup' hS (fun i ↦ (y i).1) else 0 else 0 := by
    ext y; rw [Finset.sum_eq_single (pairUncensoredFinset y) (fun _ _ hne ↦ ite_eq_right hne)
      (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left rfl]; rfl
  rw [hsum]
  refine Finset.measurable_sum Finset.univ fun S _ ↦ Measurable.ite (hset S) ?_ measurable_const
  by_cases hS : S.Nonempty
  · rw [show (fun y : Fin n → ℝ × Bool ↦
          if h : S.Nonempty then S.sup' h (fun i ↦ (y i).1) else 0) =
        S.sup' hS (fun i y ↦ (y i).1) from
      funext fun y ↦ by rw [dite_eq_left hS, Finset.sup'_apply]]
    exact Finset.measurable_sup' hS fun i _ ↦ measurable_fst.comp (measurable_pi_apply i)
  · rw [show (fun y : Fin n → ℝ × Bool ↦ if h : S.Nonempty then S.sup' h (fun i ↦ (y i).1) else 0) =
        fun _ ↦ 0 from funext fun y ↦ dite_eq_right hS]
    exact measurable_const

private lemma measurable_pairNumCensoredGt {n : ℕ} : Measurable (@pairNumCensoredGt n) := by
  classical
  refine measurable_card_filter_pred (α := Fin n → ℝ × Bool)
    (P := fun i y ↦ (y i).2 = false ∧ pairMaxUncensored y < (y i).1) fun i ↦ ?_
  have hi : Measurable fun y : Fin n → ℝ × Bool ↦ y i :=
    measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × Bool) i
  have h1 : MeasurableSet {a : Fin n → ℝ × Bool | (a i).2 = false} :=
    (measurable_snd.comp hi) (measurableSet_singleton false)
  have h2 : MeasurableSet {a : Fin n → ℝ × Bool | pairMaxUncensored a < (a i).1} :=
    measurableSet_lt measurable_pairMaxUncensored (measurable_fst.comp hi)
  exact h1.inter h2

private lemma measurable_pairFollowupCount {n : ℕ} : Measurable (@pairFollowupCount n) := by
  classical
  have hdelta : Measurable fun y : Fin n → ℝ × Bool ↦ 2 * pairMaxUncensored y - pairMaxTime y :=
    (measurable_const.mul measurable_pairMaxUncensored).sub measurable_pairMaxTime
  refine measurable_card_filter_pred (α := Fin n → ℝ × Bool)
    (P := fun i y ↦ (y i).2 = true ∧
      2 * pairMaxUncensored y - pairMaxTime y ≤ (y i).1 ∧ (y i).1 < pairMaxUncensored y)
    fun i ↦ ?_
  have hi : Measurable fun y : Fin n → ℝ × Bool ↦ y i :=
    measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × Bool) i
  have h1 : MeasurableSet {a : Fin n → ℝ × Bool | (a i).2 = true} :=
    (measurable_snd.comp hi) (measurableSet_singleton true)
  have h2 : MeasurableSet {a : Fin n → ℝ × Bool |
      2 * pairMaxUncensored a - pairMaxTime a ≤ (a i).1} :=
    measurableSet_le hdelta (measurable_fst.comp hi)
  have h3 : MeasurableSet {a : Fin n → ℝ × Bool | (a i).1 < pairMaxUncensored a} :=
    measurableSet_lt (measurable_fst.comp hi) measurable_pairMaxUncensored
  exact h1.inter (h2.inter h3)

/-- Probability of `{w : ℝ × Bool | w.1 < t}` under `obsPairMeasure`. -/
theorem obsPairMeasure_fst_lt (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    obsPairMeasure μF μG p {w : ℝ × Bool | w.1 < t} = ENNReal.ofReal (obsCdf μF μG p t) := by
  let _ := isNonnegContinuousProb_obsMeasure μF μG hp0 hp1
  have hIio : obsMeasure μF μG p (Set.Iio t) = obsMeasure μF μG p (Set.Iic t) := by
    have hdisj : Disjoint (Set.Iio t) ({t} : Set ℝ) :=
      Set.disjoint_singleton_right.mpr (lt_irrefl t)
    rw [← Set.Iio_union_right, measure_union hdisj (measurableSet_singleton t),
      measure_singleton, add_zero]
  rw [show {w : ℝ × Bool | w.1 < t} = Prod.fst ⁻¹' Set.Iio t from rfl,
    ← Measure.map_apply measurable_fst measurableSet_Iio, map_fst_obsPairMeasure,
    hIio, ← ofReal_measureReal, ← cdf_eq_real, cdf_obsMeasure μF μG hp0 hp1 t]

private lemma obsPairMeasure_Ioo_false (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] [NullSingletonClass μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t x : ℝ) :
    obsPairMeasure μF μG p {w : ℝ × Bool | t < w.1 ∧ w.1 < x ∧ w.2 = false} =
      ENNReal.ofReal (censoredIncrement μF μG p t x) := by
  rw [show {w : ℝ × Bool | t < w.1 ∧ w.1 < x ∧ w.2 = false} = Set.Ioo t x ×ˢ {false} from by
      ext ⟨u, b⟩; simp [and_assoc],
    obsPairMeasure_prod_false μF μG hp0 hp1 measurableSet_Ioo]
  have hcongr : ∫⁻ u in Set.Ioo t x,
        ENNReal.ofReal (1 - p) + ENNReal.ofReal p * μF (Set.Ioi u) ∂μG =
      ∫⁻ u in Set.Ioo t x, ENNReal.ofReal (improperSurvival μF p u) ∂μG :=
    setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
      rw [← ofReal_improperSurvival_eq μF hp0 hp1 u, survivalFun_eq_measureReal_Ioi,
        ofReal_measureReal]
  rw [hcongr, setLIntegral_congr (Ioo_ae_eq_Ioc : Set.Ioo t x =ᵐ[μG] Set.Ioc t x),
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_improperSurvival_measure μF μG hp0 hp1).integrableOn
      (ae_of_all _ fun u ↦ improperSurvival_nonneg hp1 u), censoredIncrement_def]

private lemma obsPairMeasure_R (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t x : ℝ) :
    obsPairMeasure μF μG p {w : ℝ × Bool | w.1 < t ∨ (t < w.1 ∧ w.1 < x ∧ w.2 = false)} =
      ENNReal.ofReal (censoredIncrement μF μG p t x + obsCdf μF μG p t) := by
  have hdisj : Disjoint {w : ℝ × Bool | w.1 < t}
      {w : ℝ × Bool | t < w.1 ∧ w.1 < x ∧ w.2 = false} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.asymm h2.1
  have hm2 : MeasurableSet {w : ℝ × Bool | t < w.1 ∧ w.1 < x ∧ w.2 = false} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        (measurable_snd (measurableSet_singleton false)))
  rw [show {w : ℝ × Bool | w.1 < t ∨ (t < w.1 ∧ w.1 < x ∧ w.2 = false)} =
      {w | w.1 < t} ∪ {w | t < w.1 ∧ w.1 < x ∧ w.2 = false} from rfl,
    measure_union hdisj hm2, obsPairMeasure_fst_lt μF μG hp0 hp1 t,
    obsPairMeasure_Ioo_false μF μG hp0 hp1 t x,
    ← ENNReal.ofReal_add (obsCdf_nonneg μF μG hp0 t) (censoredIncrement_nonneg μF μG hp1 t x),
    add_comm]

private lemma obsPairMeasure_Ico_true (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a t : ℝ) :
    obsPairMeasure μF μG p {w : ℝ × Bool | w.2 = true ∧ a ≤ w.1 ∧ w.1 < t} =
      ENNReal.ofReal (uncensoredIncrement μF μG p a t) := by
  rw [show {w : ℝ × Bool | w.2 = true ∧ a ≤ w.1 ∧ w.1 < t} = Set.Ico a t ×ˢ {true} from by
      ext ⟨u, b⟩; simp [and_comm],
    obsPairMeasure_prod_true μF μG hp0 hp1 measurableSet_Ico]
  have hcongr : ∫⁻ s in Set.Ico a t, μG (Set.Ici s) ∂μF =
      ∫⁻ s in Set.Ico a t, ENNReal.ofReal (survivalFun μG s) ∂μF :=
    setLIntegral_congr_fun measurableSet_Ico fun s _ ↦ by
      rw [← measureReal_Ici_eq_survivalFun μG s, ofReal_measureReal]
  rw [hcongr, setLIntegral_congr (Ico_ae_eq_Ioc : Set.Ico a t =ᵐ[μF] Set.Ioc a t),
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_survivalFun_measure μF μG).integrableOn
      (ae_of_all _ fun s ↦ survivalFun_nonneg μG s), ← ENNReal.ofReal_mul hp0,
    uncensoredIncrement_def]

/-- Lebesgue integral over the uncensored fiber `Set.univ ×ˢ {true}` under `obsPairMeasure`. -/
theorem lintegral_obsPairMeasure_true (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y in Set.univ ×ˢ {true}, g y.1 ∂(obsPairMeasure μF μG p) =
      ∫⁻ t, ENNReal.ofReal (p * survivalFun μG t) * g t ∂μF := by
  have hmap : ((obsPairMeasure μF μG p).restrict (Set.univ ×ˢ {true})).map Prod.fst =
      μF.withDensity fun s ↦ ENNReal.ofReal (p * survivalFun μG s) := by
    ext A hA
    rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA),
      show Prod.fst ⁻¹' A ∩ (Set.univ ×ˢ ({true} : Set Bool)) = A ×ˢ {true} by ext ⟨s, b⟩; simp,
      obsPairMeasure_prod_true μF μG hp0 hp1 hA, withDensity_apply _ hA]
    have hcongr : ∫⁻ s in A, μG (Set.Ici s) ∂μF =
        ∫⁻ s in A, ENNReal.ofReal (survivalFun μG s) ∂μF :=
      setLIntegral_congr_fun hA fun s _ ↦ by
        rw [← measureReal_Ici_eq_survivalFun μG s, ofReal_measureReal]
    have hcm : ENNReal.ofReal p * ∫⁻ s in A, ENNReal.ofReal (survivalFun μG s) ∂μF =
        ∫⁻ s in A, ENNReal.ofReal p * ENNReal.ofReal (survivalFun μG s) ∂μF :=
      (lintegral_const_mul (ENNReal.ofReal p)
        (ENNReal.measurable_ofReal.comp (measurable_survivalFun μG))).symm
    rw [hcongr, hcm]
    exact setLIntegral_congr_fun hA fun s _ ↦ (ENNReal.ofReal_mul hp0).symm
  have hlm : ∫⁻ y in Set.univ ×ˢ {true}, g y.1 ∂(obsPairMeasure μF μG p) =
      ∫⁻ t, g t ∂(((obsPairMeasure μF μG p).restrict (Set.univ ×ˢ {true})).map Prod.fst) :=
    (lintegral_map hg measurable_fst).symm
  rw [hlm, hmap, lintegral_withDensity_eq_lintegral_mul _
    (show Measurable fun s ↦ ENNReal.ofReal (p * survivalFun μG s) from
      ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_survivalFun μG))) hg]
  rfl

/-- Lebesgue integral over the censored fiber `Set.univ ×ˢ {false}` under `obsPairMeasure`. -/
theorem lintegral_obsPairMeasure_false (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y in Set.univ ×ˢ {false}, g y.1 ∂(obsPairMeasure μF μG p) =
      ∫⁻ x, ENNReal.ofReal (improperSurvival μF p x) * g x ∂μG := by
  have hmap : ((obsPairMeasure μF μG p).restrict (Set.univ ×ˢ {false})).map Prod.fst =
      μG.withDensity fun u ↦ ENNReal.ofReal (improperSurvival μF p u) := by
    ext A hA
    rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA),
      show Prod.fst ⁻¹' A ∩ (Set.univ ×ˢ ({false} : Set Bool)) = A ×ˢ {false} by ext ⟨u, b⟩; simp,
      obsPairMeasure_prod_false μF μG hp0 hp1 hA, withDensity_apply _ hA]
    exact setLIntegral_congr_fun hA fun u _ ↦ by
      rw [← ofReal_improperSurvival_eq μF hp0 hp1 u, survivalFun_eq_measureReal_Ioi,
        ofReal_measureReal]
  have hlm : ∫⁻ y in Set.univ ×ˢ {false}, g y.1 ∂(obsPairMeasure μF μG p) =
      ∫⁻ x, g x ∂(((obsPairMeasure μF μG p).restrict (Set.univ ×ˢ {false})).map Prod.fst) :=
    (lintegral_map hg measurable_fst).symm
  rw [hlm, hmap, lintegral_withDensity_eq_lintegral_mul _
    (show Measurable fun u ↦ ENNReal.ofReal (improperSurvival μF p u) from
      ENNReal.measurable_ofReal.comp (antitone_improperSurvival μF hp0).measurable) hg]
  rfl

private lemma lintegral_prod_obsPairMeasure (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {Φ : ℝ → ℝ → ℝ≥0∞}
    (hΦ : Measurable fun z : ℝ × ℝ ↦ Φ z.1 z.2) :
    ∫⁻ y : (ℝ × Bool) × (ℝ × Bool),
        (if y.1.2 = true ∧ y.2.2 = false then Φ y.1.1 y.2.1 else 0)
        ∂((obsPairMeasure μF μG p).prod (obsPairMeasure μF μG p)) =
      ∫⁻ z : ℝ × ℝ,
        ENNReal.ofReal (p * survivalFun μG z.1 * improperSurvival μF p z.2) * Φ z.1 z.2
        ∂(μF.prod μG) := by
  let _ := isProbabilityMeasure_obsPairMeasure μF μG hp0 hp1
  have hm_top : Measurable fun y : (ℝ × Bool) × (ℝ × Bool) ↦
      if y.1.2 = true ∧ y.2.2 = false then Φ y.1.1 y.2.1 else 0 :=
    Measurable.ite (((measurable_snd.comp measurable_fst) (measurableSet_singleton true)).inter
      ((measurable_snd.comp measurable_snd) (measurableSet_singleton false)))
      (hΦ.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))
      measurable_const
  rw [lintegral_prod _ hm_top.aemeasurable]
  have hinner (y₁ : ℝ × Bool) :
      ∫⁻ y₂ : ℝ × Bool, (if y₁.2 = true ∧ y₂.2 = false then Φ y₁.1 y₂.1 else 0)
          ∂(obsPairMeasure μF μG p) =
        if y₁.2 = true then
          ∫⁻ x, ENNReal.ofReal (improperSurvival μF p x) * Φ y₁.1 x ∂μG else 0 := by
    by_cases hy : y₁.2 = true
    · rw [ite_eq_left hy,
        show (fun y₂ : ℝ × Bool ↦ if y₁.2 = true ∧ y₂.2 = false then Φ y₁.1 y₂.1 else 0) =
          (Set.univ ×ˢ ({false} : Set Bool)).indicator (fun y₂ ↦ Φ y₁.1 y₂.1) from by
            ext ⟨x, b⟩; cases b <;> simp [hy],
        lintegral_indicator (MeasurableSet.univ.prod (measurableSet_singleton false))]
      exact lintegral_obsPairMeasure_false μF μG hp0 hp1
        (hΦ.comp (measurable_const.prodMk measurable_id))
    · simp [hy]
  simp_rw [hinner]
  rw [show (fun y₁ : ℝ × Bool ↦ if y₁.2 = true then
        ∫⁻ x, ENNReal.ofReal (improperSurvival μF p x) * Φ y₁.1 x ∂μG else 0) =
      (Set.univ ×ˢ ({true} : Set Bool)).indicator
        (fun y₁ ↦ ∫⁻ x, ENNReal.ofReal (improperSurvival μF p x) * Φ y₁.1 x ∂μG) from by
          ext ⟨t, b⟩; cases b <;> simp,
    lintegral_indicator (MeasurableSet.univ.prod (measurableSet_singleton true))]
  have hΦ_int_meas : Measurable fun t ↦
      ∫⁻ x, ENNReal.ofReal (improperSurvival μF p x) * Φ t x ∂μG :=
    Measurable.lintegral_prod_right'
      (((ENNReal.measurable_ofReal.comp (antitone_improperSurvival μF hp0).measurable).comp
        measurable_snd).mul hΦ)
  have houter := lintegral_obsPairMeasure_true μF μG hp0 hp1 hΦ_int_meas
  have hprod : ∫⁻ z : ℝ × ℝ,
        ENNReal.ofReal (p * survivalFun μG z.1 * improperSurvival μF p z.2) * Φ z.1 z.2
        ∂(μF.prod μG) =
      ∫⁻ t, ∫⁻ x,
        ENNReal.ofReal (p * survivalFun μG t * improperSurvival μF p x) * Φ t x ∂μG ∂μF :=
    lintegral_prod _ ((ENNReal.measurable_ofReal.comp
      ((measurable_const.mul ((measurable_survivalFun μG).comp measurable_fst)).mul
        ((antitone_improperSurvival μF hp0).measurable.comp measurable_snd))).mul hΦ).aemeasurable
  rw [houter, hprod]
  refine lintegral_congr fun t ↦ ?_
  have hcm : ENNReal.ofReal (p * survivalFun μG t) *
        ∫⁻ x, ENNReal.ofReal (improperSurvival μF p x) * Φ t x ∂μG =
      ∫⁻ x, ENNReal.ofReal (p * survivalFun μG t) *
        (ENNReal.ofReal (improperSurvival μF p x) * Φ t x) ∂μG :=
    (lintegral_const_mul _ ((ENNReal.measurable_ofReal.comp
      (antitone_improperSurvival μF hp0).measurable).mul
      (hΦ.comp (measurable_const.prodMk measurable_id)))).symm
  rw [hcm]
  exact lintegral_congr fun x ↦ by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hp0 (survivalFun_nonneg μG t))]

/-! #### Chamber Partition and Coordinate Splitting -/

private def chamberEvent (n : ℕ) (ℓ m : Fin n) : Set (Fin n → ℝ × Bool) :=
  {y | 0 < (y ℓ).1 ∧ (y ℓ).2 = true ∧ (y m).2 = false ∧ (y ℓ).1 < (y m).1 ∧
    ∀ j : Fin n, j ≠ ℓ → j ≠ m →
      (y j).1 < (y ℓ).1 ∨ ((y ℓ).1 < (y j).1 ∧ (y j).1 < (y m).1 ∧ (y j).2 = false)}

private lemma measurableSet_chamberEvent (n : ℕ) (ℓ m : Fin n) :
    MeasurableSet (chamberEvent n ℓ m) := by
  have hi : {y : Fin n → ℝ × Bool | ∀ j : Fin n, j ≠ ℓ → j ≠ m →
        (y j).1 < (y ℓ).1 ∨ ((y ℓ).1 < (y j).1 ∧ (y j).1 < (y m).1 ∧ (y j).2 = false)} =
      ⋂ j : Fin n, {y : Fin n → ℝ × Bool | j ≠ ℓ → j ≠ m →
        (y j).1 < (y ℓ).1 ∨ ((y ℓ).1 < (y j).1 ∧ (y j).1 < (y m).1 ∧ (y j).2 = false)} := by
    ext y; simp
  refine (measurableSet_lt measurable_const
      (measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × Bool) ℓ))).inter
    (((measurable_snd.comp (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × Bool) ℓ))
        (measurableSet_singleton true)).inter
      (((measurable_snd.comp (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × Bool) m))
          (measurableSet_singleton false)).inter
        ((measurableSet_lt
            (measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × Bool) ℓ))
            (measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × Bool) m))).inter
          (hi ▸ MeasurableSet.iInter fun j ↦ ?_))))
  by_cases hjl : j = ℓ
  · simp [hjl]
  · by_cases hjm : j = m
    · simp [hjm]
    · simp only [forall_prop_of_true hjl, forall_prop_of_true hjm]
      exact (measurableSet_lt
          (measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × Bool) j))
          (measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × Bool) ℓ))).union
        ((measurableSet_lt
            (measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × Bool) ℓ))
            (measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × Bool) j))).inter
          ((measurableSet_lt
              (measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × Bool) j))
              (measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × Bool) m))).inter
            ((measurable_snd.comp (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × Bool) j))
              (measurableSet_singleton false))))

private lemma pairwise_disjoint_chamberEvent (n : ℕ) :
    Pairwise (Disjoint on fun p : {p : Fin n × Fin n // p.1 ≠ p.2} ↦
      chamberEvent n p.1.1 p.1.2) := by
  rintro ⟨⟨ℓ₁, m₁⟩, _⟩ ⟨⟨ℓ₂, m₂⟩, _⟩ hne
  refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne ?_
  have hℓ : ℓ₁ = ℓ₂ := by
    by_contra hℓne
    have hℓ₂m₁ : ℓ₂ ≠ m₁ := fun h ↦ by
      have h2 := hy₂.2.1; have h1 := hy₁.2.2.1; subst h
      exact Bool.false_ne_true (h1.symm.trans h2)
    have hℓ₁m₂ : ℓ₁ ≠ m₂ := fun h ↦ by
      have h1 := hy₁.2.1; have h2 := hy₂.2.2.1; subst h
      exact Bool.false_ne_true (h2.symm.trans h1)
    rcases hy₁.2.2.2.2 ℓ₂ (Ne.symm hℓne) hℓ₂m₁ with hlt | ⟨_, _, hf⟩
    · rcases hy₂.2.2.2.2 ℓ₁ hℓne hℓ₁m₂ with hlt' | ⟨_, _, hf'⟩
      · exact hlt.asymm hlt'
      · have h1 := hy₁.2.1; rw [h1] at hf'; contradiction
    · have h2 := hy₂.2.1; rw [h2] at hf; contradiction
  have hm : m₁ = m₂ := by
    by_contra hmne
    have hm₂ℓ₁ : m₂ ≠ ℓ₁ := fun h ↦ by
      have h1 := hy₁.2.1; have h2 := hy₂.2.2.1; subst h
      exact Bool.false_ne_true (h2.symm.trans h1)
    have hm₁ℓ₂ : m₁ ≠ ℓ₂ := fun h ↦ by
      have h2 := hy₂.2.1; have h1 := hy₁.2.2.1; subst h
      exact Bool.false_ne_true (h1.symm.trans h2)
    rcases hy₁.2.2.2.2 m₂ hm₂ℓ₁ (Ne.symm hmne) with hlt | ⟨_, hlt, _⟩
    · rcases hy₂.2.2.2.2 m₁ hm₁ℓ₂ hmne with hlt2 | ⟨_, hlt2, _⟩
      · exact (hlt2.trans hy₂.2.2.2.1).asymm (hlt.trans hy₁.2.2.2.1)
      · exact hlt2.asymm (hlt.trans hy₁.2.2.2.1)
    · rcases hy₂.2.2.2.2 m₁ hm₁ℓ₂ hmne with hlt2 | ⟨_, hlt2, _⟩
      · exact (hlt2.trans hy₂.2.2.2.1).asymm hlt
      · exact hlt.asymm hlt2
  exact Subtype.ext (Prod.ext hℓ hm)

private lemma pairMaxUncensored_eq_of_chamberEvent {n : ℕ} {ℓ m : Fin n} {y : Fin n → ℝ × Bool}
    (hy : y ∈ chamberEvent n ℓ m) : pairMaxUncensored y = (y ℓ).1 := by
  have hℓmem : ℓ ∈ pairUncensoredFinset y := Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, hy.2.1⟩
  rw [pairMaxUncensored, dite_eq_left ⟨ℓ, hℓmem⟩]
  refine le_antisymm (Finset.sup'_le _ _ fun j hj ↦ ?_) (Finset.le_sup' (fun i ↦ (y i).1) hℓmem)
  rw [pairUncensoredFinset, Finset.mem_filter] at hj
  by_cases hjl : j = ℓ
  · rw [hjl]
  · have hjm : j ≠ m := fun h ↦ by rw [h, hy.2.2.1] at hj; exact Bool.false_ne_true hj.2
    rcases hy.2.2.2.2 j hjl hjm with hlt | ⟨_, _, hf⟩
    · exact hlt.le
    · rw [hj.2] at hf; contradiction

private lemma pairMaxTime_eq_of_chamberEvent {n : ℕ} {ℓ m : Fin n} {y : Fin n → ℝ × Bool}
    (hy : y ∈ chamberEvent n ℓ m) : pairMaxTime y = (y m).1 := by
  rw [pairMaxTime, dite_eq_left ⟨m, Finset.mem_univ m⟩]
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_)
    (Finset.le_sup' (fun i ↦ (y i).1) (Finset.mem_univ m))
  by_cases hjl : j = ℓ
  · rw [hjl]; exact hy.2.2.2.1.le
  · by_cases hjm : j = m
    · rw [hjm]
    · rcases hy.2.2.2.2 j hjl hjm with hlt | ⟨_, hlt, _⟩
      · exact (hlt.trans hy.2.2.2.1).le
      · exact hlt.le

private lemma pairNumCensoredGt_eq_of_chamberEvent {n : ℕ} {ℓ m : Fin n}
    {y : Fin n → ℝ × Bool} (hy : y ∈ chamberEvent n ℓ m) :
    pairNumCensoredGt y =
      1 + (Finset.univ.filter fun j : {j : Fin n // j ≠ ℓ ∧ j ≠ m} ↦
        (y ℓ).1 < (y j.1).1 ∧ (y j.1).1 < (y m).1 ∧ (y j.1).2 = false).card := by
  classical
  have hMu := pairMaxUncensored_eq_of_chamberEvent hy
  let S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ (y i).2 = false ∧ (y ℓ).1 < (y i).1
  have hS₀ : pairNumCensoredGt y = S₀.card := by simp [pairNumCensoredGt, hMu, S₀]
  have hm_mem : m ∈ S₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hy.2.2.1, hy.2.2.2.1⟩
  rw [hS₀, ← Finset.card_erase_add_one hm_mem, add_comm]
  congr 1
  refine Finset.card_bij (fun j hj ↦ ⟨j, fun h ↦ ?_, (Finset.mem_erase.mp hj).1⟩) ?_ ?_ ?_
  · rw [Finset.mem_erase, Finset.mem_filter] at hj; rw [h, hy.2.1] at hj
    exact Bool.false_ne_true hj.2.2.1.symm
  · intro j hj; rw [Finset.mem_erase, Finset.mem_filter] at hj
    have hjl : j ≠ ℓ := fun h ↦ by
      rw [h, hy.2.1] at hj; exact Bool.false_ne_true hj.2.2.1.symm
    rcases hy.2.2.2.2 j hjl hj.1 with hlt | ⟨h1, h2, h3⟩
    · exact (hlt.asymm hj.2.2.2).elim
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩
  · intro _ _ _ _ hab; exact Subtype.ext_iff.mp hab
  · intro ⟨j, _, hjm⟩ hj; rw [Finset.mem_filter] at hj
    exact ⟨j, Finset.mem_erase.mpr
      ⟨hjm, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.2.2.2, hj.2.1⟩⟩, rfl⟩

private lemma pairFollowupCount_eq_of_chamberEvent {n : ℕ} {ℓ m : Fin n}
    {y : Fin n → ℝ × Bool} (hy : y ∈ chamberEvent n ℓ m) :
    pairFollowupCount y =
      (Finset.univ.filter fun j : {j : Fin n // j ≠ ℓ ∧ j ≠ m} ↦
        (y j.1).2 = true ∧ 2 * (y ℓ).1 - (y m).1 ≤ (y j.1).1 ∧ (y j.1).1 < (y ℓ).1).card := by
  classical
  have hMu := pairMaxUncensored_eq_of_chamberEvent hy
  have hM := pairMaxTime_eq_of_chamberEvent hy
  rw [pairFollowupCount]
  refine Finset.card_bij (fun j hj ↦ ⟨j, fun hjl ↦ ?_, fun hjm ↦ ?_⟩) ?_ ?_ ?_
  · rw [Finset.mem_filter] at hj; rw [hjl, hMu] at hj; exact (lt_irrefl _ hj.2.2.2).elim
  · rw [Finset.mem_filter] at hj; rw [hjm, hy.2.2.1] at hj; exact Bool.false_ne_true hj.2.1
  · intro j hj; rw [Finset.mem_filter] at hj; rw [hMu, hM] at hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩
  · intro _ _ _ _ hab; exact Subtype.ext_iff.mp hab
  · intro ⟨j, _, _⟩ hj; rw [Finset.mem_filter] at hj
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, rfl⟩
    rw [hMu, hM]; exact hj.2

private lemma exists_chamberEvent_of_pos_lt {n : ℕ} {y : Fin n → ℝ × Bool}
    (hpos : ∀ i : Fin n, 0 < (y i).1) (hdistinct : ∀ i j : Fin n, i ≠ j → (y i).1 ≠ (y j).1)
    (hevent : 0 < pairMaxUncensored y ∧ pairMaxUncensored y < pairMaxTime y) :
    ∃ (ℓ m : Fin n), ℓ ≠ m ∧ y ∈ chamberEvent n ℓ m := by
  have hUne : (pairUncensoredFinset y).Nonempty := by
    by_contra hempty; rw [pairMaxUncensored, dite_eq_right hempty] at hevent
    exact (lt_irrefl 0 hevent.1).elim
  obtain ⟨ℓ, hℓ_mem, hℓ_eq⟩ := Finset.exists_mem_eq_sup' hUne (fun i ↦ (y i).1)
  have hMu : pairMaxUncensored y = (y ℓ).1 := by rw [pairMaxUncensored, dite_eq_left hUne, hℓ_eq]
  have hFne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨ℓ, Finset.mem_univ ℓ⟩
  obtain ⟨m, _, hm_eq⟩ := Finset.exists_mem_eq_sup' hFne (fun i ↦ (y i).1)
  have hM : pairMaxTime y = (y m).1 := by rw [pairMaxTime, dite_eq_left hFne, hm_eq]
  have hlt_lm : (y ℓ).1 < (y m).1 := by rw [← hMu, ← hM]; exact hevent.2
  have hm_false : (y m).2 = false := by
    cases hcm : (y m).2
    · rfl
    · have hm_le : (y m).1 ≤ pairMaxUncensored y := by
        rw [pairMaxUncensored, dite_eq_left hUne]
        exact Finset.le_sup' (fun i ↦ (y i).1) (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hcm⟩)
      linarith [hMu]
  refine ⟨ℓ, m, fun h ↦ by rw [h] at hlt_lm; exact (lt_irrefl _ hlt_lm).elim,
    hpos ℓ, (Finset.mem_filter.mp hℓ_mem).2, hm_false, hlt_lm, fun j hjl hjm ↦ ?_⟩
  have hjm_lt : (y j).1 < (y m).1 := by
    have hle : (y j).1 ≤ pairMaxTime y := by
      rw [pairMaxTime, dite_eq_left hFne]
      exact Finset.le_sup' (fun i ↦ (y i).1) (Finset.mem_univ j)
    exact lt_of_le_of_ne (by rwa [← hM]) (hdistinct j m hjm)
  rcases lt_or_gt_of_ne (hdistinct j ℓ hjl) with hlt | hgt
  · exact Or.inl hlt
  · refine Or.inr ⟨hgt, hjm_lt, ?_⟩
    cases hcj : (y j).2
    · rfl
    · have hj_le : (y j).1 ≤ pairMaxUncensored y := by
        rw [pairMaxUncensored, dite_eq_left hUne]
        exact Finset.le_sup' (fun i ↦ (y i).1) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩)
      linarith [hMu]

/-- Almost surely under `obsPairPiMeasure n μF μG p`, all observed times are strictly positive and
pairwise distinct. -/
theorem ae_obsPairPiMeasure_good (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    ∀ᵐ y ∂(obsPairPiMeasure n μF μG p),
      (∀ i : Fin n, 0 < (y i).1) ∧ (∀ i j : Fin n, i ≠ j → (y i).1 ≠ (y j).1) := by
  let _ := isProbabilityMeasure_indivMeasure μF μG hp0 hp1
  let _ := isNonnegContinuousProb_obsMeasure μF μG hp0 hp1
  rw [← map_obsPairSample_sampleMeasure n μF μG hp0 hp1]
  have hm : Measurable (fun ω : Fin n → (ℝ × Bool) × ℝ ↦ fun i ↦ obsPair (ω i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_obsPair.comp (measurable_pi_apply i)
  have hmset : MeasurableSet
      {y : Fin n → ℝ × Bool |
        (∀ i : Fin n, 0 < (y i).1) ∧ (∀ i j : Fin n, i ≠ j → (y i).1 ≠ (y j).1)} := by
    have hpos : MeasurableSet {y : Fin n → ℝ × Bool | ∀ i : Fin n, 0 < (y i).1} := by
      rw [show {y : Fin n → ℝ × Bool | ∀ i : Fin n, 0 < (y i).1} =
          ⋂ i : Fin n, {y : Fin n → ℝ × Bool | 0 < (y i).1} from by ext; simp]
      exact MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
        (measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × Bool) i))
    have hdist : MeasurableSet
        {y : Fin n → ℝ × Bool | ∀ i j : Fin n, i ≠ j → (y i).1 ≠ (y j).1} := by
      rw [show {y : Fin n → ℝ × Bool | ∀ i j : Fin n, i ≠ j → (y i).1 ≠ (y j).1} =
          ⋂ i : Fin n, ⋂ j : Fin n, {y : Fin n → ℝ × Bool | i ≠ j → (y i).1 ≠ (y j).1} from by
        ext; simp]
      refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ne_eq, not_false_eq_true, forall_true_left]
        exact (measurableSet_eq_fun
          (measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × Bool) i))
          (measurable_fst.comp (measurable_pi_apply (X := fun _ : Fin n ↦ ℝ × Bool) j))).compl
    exact hpos.inter hdist
  refine (ae_map_iff hm.aemeasurable hmset).mpr ?_
  filter_upwards [ae_sampleTime_pos μF μG hp0 hp1 n,
    ae_sampleTime_pairwise_ne μF μG hp0 hp1 n] with ω h1 h2 using ⟨h1, h2⟩

private def twoSubtypeEquiv {n : ℕ} (ℓ m : Fin n) (hne : ℓ ≠ m) :
    Fin 2 ≃ {j : Fin n // j = ℓ ∨ j = m} where
  toFun i := if i = 0 then ⟨ℓ, Or.inl rfl⟩ else ⟨m, Or.inr rfl⟩
  invFun j := if j.1 = ℓ then 0 else 1
  left_inv i := by fin_cases i <;> simp [hne.symm]
  right_inv j := by rcases j with ⟨j, hj | hj⟩ <;> simp [hj, hne.symm]

private def restSubtypeEquiv {n : ℕ} (ℓ m : Fin n) :
    {j : Fin n // j ≠ ℓ ∧ j ≠ m} ≃ {j : Fin n // ¬ (j = ℓ ∨ j = m)} where
  toFun j := ⟨j.1, not_or.mpr j.2⟩
  invFun j := ⟨j.1, not_or.mp j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma card_restSubtype {n : ℕ} (ℓ m : Fin n) (hne : ℓ ≠ m) :
    Fintype.card {j : Fin n // j ≠ ℓ ∧ j ≠ m} = n - 2 := by
  have heq : Finset.univ.filter (fun j : Fin n ↦ j ≠ ℓ ∧ j ≠ m) =
      (Finset.univ.erase ℓ).erase m := by
    ext j; simp [Finset.mem_erase, and_comm]
  rw [Fintype.card_subtype, heq,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ m⟩),
    Finset.card_erase_of_mem (Finset.mem_univ ℓ), Finset.card_univ, Fintype.card_fin]
  omega

private def splitChamberEquiv {n : ℕ} (ℓ m : Fin n) (hne : ℓ ≠ m) :
    (Fin n → ℝ × Bool) ≃ᵐ
      ((ℝ × Bool) × (ℝ × Bool)) × ({j : Fin n // j ≠ ℓ ∧ j ≠ m} → ℝ × Bool) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ × Bool) (fun j ↦ j = ℓ ∨ j = m)).trans
    (((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ × Bool) (twoSubtypeEquiv ℓ m hne).symm).trans
      (MeasurableEquiv.piFinTwo fun _ ↦ ℝ × Bool)).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ × Bool) (restSubtypeEquiv ℓ m).symm))

private lemma splitChamberEquiv_fst_fst {n : ℕ} (ℓ m : Fin n) (hne : ℓ ≠ m)
    (y : Fin n → ℝ × Bool) : (splitChamberEquiv ℓ m hne y).1.1 = y ℓ := by
  change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ × Bool) (twoSubtypeEquiv ℓ m hne).symm
    (fun j : {j : Fin n // j = ℓ ∨ j = m} ↦ y j.1)) 0 = y ℓ
  simpa [twoSubtypeEquiv] using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ × Bool)
    (twoSubtypeEquiv ℓ m hne).symm (fun j : {j : Fin n // j = ℓ ∨ j = m} ↦ y j.1) ⟨ℓ, Or.inl rfl⟩

private lemma splitChamberEquiv_fst_snd {n : ℕ} (ℓ m : Fin n) (hne : ℓ ≠ m)
    (y : Fin n → ℝ × Bool) : (splitChamberEquiv ℓ m hne y).1.2 = y m := by
  change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ × Bool) (twoSubtypeEquiv ℓ m hne).symm
    (fun j : {j : Fin n // j = ℓ ∨ j = m} ↦ y j.1)) 1 = y m
  simpa [twoSubtypeEquiv, hne.symm] using MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ ↦ ℝ × Bool) (twoSubtypeEquiv ℓ m hne).symm
    (fun j : {j : Fin n // j = ℓ ∨ j = m} ↦ y j.1) ⟨m, Or.inr rfl⟩

private lemma splitChamberEquiv_snd {n : ℕ} (ℓ m : Fin n) (hne : ℓ ≠ m)
    (y : Fin n → ℝ × Bool) (j : {j : Fin n // j ≠ ℓ ∧ j ≠ m}) :
    (splitChamberEquiv ℓ m hne y).2 j = y j.1 := by
  change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ × Bool) (restSubtypeEquiv ℓ m).symm
    (fun i : {i : Fin n // ¬ (i = ℓ ∨ i = m)} ↦ y i.1)) j = y j.1
  simpa [restSubtypeEquiv] using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ ↦ ℝ × Bool)
    (restSubtypeEquiv ℓ m).symm (fun i : {i : Fin n // ¬ (i = ℓ ∨ i = m)} ↦ y i.1)
    ⟨j.1, not_or.mpr j.2⟩

private lemma measurePreserving_splitChamberEquiv {n : ℕ} (ℓ m : Fin n) (hne : ℓ ≠ m)
    (ν : Measure (ℝ × Bool)) [IsProbabilityMeasure ν] :
    MeasurePreserving (splitChamberEquiv ℓ m hne) (Measure.pi fun _ : Fin n ↦ ν)
      ((ν.prod ν).prod (Measure.pi fun _ : {j : Fin n // j ≠ ℓ ∧ j ≠ m} ↦ ν)) := by
  have h1 : MeasurePreserving
      ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ × Bool) (twoSubtypeEquiv ℓ m hne).symm).trans
        (MeasurableEquiv.piFinTwo fun _ ↦ ℝ × Bool))
      (Measure.pi fun _ : {j : Fin n // j = ℓ ∨ j = m} ↦ ν) (ν.prod ν) := by
    refine (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ ν)).comp ?_
    simpa [Equiv.symm_symm] using
      measurePreserving_piCongrLeft (fun _ : Fin 2 ↦ ν) (twoSubtypeEquiv ℓ m hne).symm
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ × Bool) (restSubtypeEquiv ℓ m).symm)
      (Measure.pi fun _ : {j : Fin n // ¬ (j = ℓ ∨ j = m)} ↦ ν)
      (Measure.pi fun _ : {j : Fin n // j ≠ ℓ ∧ j ≠ m} ↦ ν) := by
    simpa [Equiv.symm_symm] using
      measurePreserving_piCongrLeft (fun _ : {j : Fin n // j ≠ ℓ ∧ j ≠ m} ↦ ν)
        (restSubtypeEquiv ℓ m).symm
  exact (h1.prod h2).comp
    (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ ν) (fun j ↦ j = ℓ ∨ j = m))

private lemma measure_pi_smul_const {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    Measure.pi (fun _ : ι ↦ c • ν) = c ^ Fintype.card ι • Measure.pi (fun _ : ι ↦ ν) := by
  let _ : SigmaFinite (c • ν) := (ν.smul_finite hc).toSigmaFinite
  refine Measure.pi_eq (μ := fun _ : ι ↦ c • ν)
    (μ' := c ^ Fintype.card ι • Measure.pi fun _ : ι ↦ ν) fun s _ ↦ ?_
  simp only [smul_apply, Measure.pi_pi, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

private lemma measure_pi_restrict_card_filter_mem {ι : Type*} [Fintype ι]
    (ν : Measure (ℝ × Bool)) [IsProbabilityMeasure ν]
    {R A : Set (ℝ × Bool)} [DecidablePred (· ∈ A)]
    (hR : MeasurableSet R) (hA : MeasurableSet A) (hAR : A ⊆ R)
    (q : unitInterval) (hq : ν R ≠ 0 → (q : ℝ) = ν.real A / ν.real R) (k : ℕ) :
    (Measure.pi fun _ : ι ↦ ν)
        ({z : ι → ℝ × Bool | ∀ j : ι, z j ∈ R} ∩
          {z : ι → ℝ × Bool | (Finset.univ.filter fun j : ι ↦ z j ∈ A).card = k}) =
      (ν R) ^ Fintype.card ι * (binomial (Fintype.card ι) q) {k} := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Measure.pi_of_empty, Fintype.card_eq_zero, pow_zero, one_mul, binomial_zero]
    by_cases hk0 : k = 0 <;> simp [Finset.univ_eq_empty, hk0, Ne.symm]
  · have hcard_meas :
        MeasurableSet {z : ι → ℝ × Bool | (Finset.univ.filter fun j : ι ↦ z j ∈ A).card = k} :=
      (measurable_card_filter_pred (α := ι → ℝ × Bool) (P := fun j z ↦ z j ∈ A)
        fun j ↦ hA.preimage (measurable_pi_apply j)) (measurableSet_singleton k)
    rw [Set.inter_comm, ← Measure.restrict_apply hcard_meas,
      show {z : ι → ℝ × Bool | ∀ j : ι, z j ∈ R} = Set.univ.pi fun _ ↦ R from by ext z; simp,
      Measure.restrict_pi_pi]
    by_cases hR0 : ν R = 0
    · have hrest0 : ν.restrict R = 0 := Measure.restrict_eq_zero.mpr hR0
      have hpi0 : Measure.pi (fun _ : ι ↦ ν.restrict R) = 0 := by
        rw [← Measure.measure_univ_eq_zero]
        have : SigmaFinite (ν.restrict R) := by rw [hrest0]; infer_instance
        rw [Measure.pi_univ (μ := fun _ : ι ↦ ν.restrict R), Finset.prod_const, Finset.card_univ,
          hrest0, FunLike.coe_zero, Pi.zero_apply, zero_pow Fintype.card_pos.ne']
      rw [hpi0, FunLike.coe_zero, Pi.zero_apply, hR0, zero_pow Fintype.card_pos.ne', zero_mul]
    · have hRtop : ν R ≠ ⊤ := measure_ne_top ν R
      let νR : Measure (ℝ × Bool) := ν[|R]
      have hprob : IsProbabilityMeasure νR := cond_isProbabilityMeasure hR0
      have hrest : ν.restrict R = ν R • νR := by
        change ν.restrict R = ν R • ((ν R)⁻¹ • ν.restrict R)
        rw [smul_smul, ENNReal.mul_inv_cancel hR0 hRtop, one_smul]
      simp_rw [hrest]; rw [measure_pi_smul_const νR (ν R) hRtop, smul_apply, smul_eq_mul]
      congr 1
      have hlaw := TauCeti.Probability.hasLaw_card_filter_mem_pi (fun _ : ι ↦ νR)
        (s := fun _ ↦ A) (fun _ ↦ hA)
      have hq_eq : (⟨νR.real A, by simp⟩ : unitInterval) = q := by
        ext; change νR.real A = (q : ℝ)
        rw [hq hR0, measureReal_def, cond_apply hR, Set.inter_eq_right.mpr hAR,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def,
          div_eq_inv_mul]
      have hpbm : (TauCeti.Probability.poissonBinomialMeasure fun _ : ι ↦
            (⟨νR.real A, by simp⟩ : unitInterval)) =
          TauCeti.Probability.poissonBinomialMeasure fun _ : ι ↦ q := by
        congr 1; exact funext fun _ ↦ hq_eq
      have hmeas_card : Measurable fun z : ι → ℝ × Bool ↦ #{j | z j ∈ A} :=
        measurable_card_filter_pred (α := ι → ℝ × Bool) (P := fun j z ↦ z j ∈ A)
          fun j ↦ hA.preimage (measurable_pi_apply j)
      change (Measure.pi fun _ : ι ↦ νR)
          ((fun z : ι → ℝ × Bool ↦ #{j | z j ∈ A}) ⁻¹' {k}) = (binomial (Fintype.card ι) q) {k}
      rw [← Measure.map_apply hmeas_card (measurableSet_singleton k), hlaw.map_eq, hpbm,
        TauCeti.Probability.poissonBinomialMeasure_const]

private lemma obsPairPiMeasure_chamber_sum (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (hn : 2 ≤ n)
    (A : ℝ → ℝ → Set (ℝ × Bool)) [∀ t x, DecidablePred (· ∈ A t x)]
    (hA_meas : MeasurableSet {w : (ℝ × ℝ) × (ℝ × Bool) | w.2 ∈ A w.1.1 w.1.2})
    (hA_sub : ∀ t x : ℝ, 0 < t → t < x →
      A t x ⊆ {w : ℝ × Bool | w.1 < t ∨ (t < w.1 ∧ w.1 < x ∧ w.2 = false)})
    (qFun : ℝ → ℝ → unitInterval) (hqFun_meas : Measurable fun z : ℝ × ℝ ↦ qFun z.1 z.2)
    (hqFun_eq : ∀ t x : ℝ, 0 < t → t < x →
      obsPairMeasure μF μG p {w : ℝ × Bool | w.1 < t ∨ (t < w.1 ∧ w.1 < x ∧ w.2 = false)} ≠ 0 →
      (qFun t x : ℝ) = (obsPairMeasure μF μG p).real (A t x) /
        (obsPairMeasure μF μG p).real {w : ℝ × Bool | w.1 < t ∨ (t < w.1 ∧ w.1 < x ∧ w.2 = false)})
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (k : ℕ) :
    (obsPairPiMeasure n μF μG p)
        ({y : Fin n → ℝ × Bool | 0 < pairMaxUncensored y ∧ pairMaxUncensored y < pairMaxTime y ∧
          (pairMaxUncensored y, pairMaxTime y) ∈ S} ∩
          ⋃ (ℓm : {p : Fin n × Fin n // p.1 ≠ p.2}),
            chamberEvent n ℓm.1.1 ℓm.1.2 ∩
              {y | (Finset.univ.filter fun j : {j : Fin n // j ≠ ℓm.1.1 ∧ j ≠ ℓm.1.2} ↦
                y j.1 ∈ A (y ℓm.1.1).1 (y ℓm.1.2).1).card = k}) =
      ∫⁻ z in S, (binomial (n - 2) (qFun z.1 z.2)) {k} ∂(jointMaxLawMeasure μF μG p n) := by
  classical
  let ν := obsPairMeasure μF μG p
  let _ := isProbabilityMeasure_obsPairMeasure μF μG hp0 hp1
  let target : Set (Fin n → ℝ × Bool) :=
    {y | 0 < pairMaxUncensored y ∧ pairMaxUncensored y < pairMaxTime y ∧
      (pairMaxUncensored y, pairMaxTime y) ∈ S}
  have hch_meas (ℓm : {p : Fin n × Fin n // p.1 ≠ p.2}) :
      MeasurableSet (chamberEvent n ℓm.1.1 ℓm.1.2 ∩
        {y | (Finset.univ.filter fun j : {j : Fin n // j ≠ ℓm.1.1 ∧ j ≠ ℓm.1.2} ↦
          y j.1 ∈ A (y ℓm.1.1).1 (y ℓm.1.2).1).card = k}) :=
    (measurableSet_chamberEvent n ℓm.1.1 ℓm.1.2).inter
      ((measurable_card_filter_pred (α := Fin n → ℝ × Bool)
        (P := fun (j : {j : Fin n // j ≠ ℓm.1.1 ∧ j ≠ ℓm.1.2}) y ↦
          y j.1 ∈ A (y ℓm.1.1).1 (y ℓm.1.2).1)
        fun j ↦ hA_meas.preimage
          (((measurable_fst.comp (measurable_pi_apply ℓm.1.1)).prodMk
            (measurable_fst.comp (measurable_pi_apply ℓm.1.2))).prodMk
            (measurable_pi_apply j.1)))
        (measurableSet_singleton k))
  have hdisj : Pairwise (Disjoint on fun ℓm : {p : Fin n × Fin n // p.1 ≠ p.2} ↦
      target ∩ (chamberEvent n ℓm.1.1 ℓm.1.2 ∩
        {y | (Finset.univ.filter fun j : {j : Fin n // j ≠ ℓm.1.1 ∧ j ≠ ℓm.1.2} ↦
          y j.1 ∈ A (y ℓm.1.1).1 (y ℓm.1.2).1).card = k})) := fun _ _ hab ↦
    ((pairwise_disjoint_chamberEvent n hab).mono Set.inter_subset_left
      Set.inter_subset_left).mono Set.inter_subset_right Set.inter_subset_right
  rw [Set.inter_iUnion, measure_iUnion hdisj fun ℓm ↦
    ((measurableSet_lt measurable_const measurable_pairMaxUncensored).inter
      ((measurableSet_lt measurable_pairMaxUncensored measurable_pairMaxTime).inter
        ((measurable_pairMaxUncensored.prodMk measurable_pairMaxTime) hS))).inter (hch_meas ℓm)]
  have hterm (ℓm : {p : Fin n × Fin n // p.1 ≠ p.2}) :
      (obsPairPiMeasure n μF μG p) (target ∩ (chamberEvent n ℓm.1.1 ℓm.1.2 ∩
          {y | (Finset.univ.filter fun j : {j : Fin n // j ≠ ℓm.1.1 ∧ j ≠ ℓm.1.2} ↦
            y j.1 ∈ A (y ℓm.1.1).1 (y ℓm.1.2).1).card = k})) =
        ∫⁻ z in S,
          (if 0 < z.1 ∧ z.1 < z.2 then
            ENNReal.ofReal (p * survivalFun μG z.1 * improperSurvival μF p z.2 *
              (censoredIncrement μF μG p z.1 z.2 + obsCdf μF μG p z.1) ^ (n - 2)) *
              (binomial (n - 2) (qFun z.1 z.2)) {k}
          else 0) ∂(μF.prod μG) := by
    let ℓ := ℓm.1.1; let m := ℓm.1.2; let hne := ℓm.2
    let ι := {j : Fin n // j ≠ ℓ ∧ j ≠ m}
    have hcard : Fintype.card ι = n - 2 := card_restSubtype ℓ m hne
    let e := splitChamberEquiv ℓ m hne
    have hmp := measurePreserving_splitChamberEquiv ℓ m hne ν
    let W : Set (((ℝ × Bool) × (ℝ × Bool)) × (ι → ℝ × Bool)) :=
      {w | 0 < w.1.1.1 ∧ w.1.1.2 = true ∧ w.1.2.2 = false ∧ w.1.1.1 < w.1.2.1 ∧
        (w.1.1.1, w.1.2.1) ∈ S ∧ (∀ j : ι, w.2 j ∈ {v : ℝ × Bool | v.1 < w.1.1.1 ∨
          (w.1.1.1 < v.1 ∧ v.1 < w.1.2.1 ∧ v.2 = false)}) ∧
        (Finset.univ.filter fun j : ι ↦ w.2 j ∈ A w.1.1.1 w.1.2.1).card = k}
    have hpre : target ∩ (chamberEvent n ℓ m ∩
          {y | (Finset.univ.filter fun j : ι ↦ y j.1 ∈ A (y ℓ).1 (y m).1).card = k}) =
        e ⁻¹' W := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, W, target]
      constructor
      · rintro ⟨⟨_, _, hSmem⟩, hy, hcnt⟩
        have hMu := pairMaxUncensored_eq_of_chamberEvent hy
        have hM := pairMaxTime_eq_of_chamberEvent hy; rw [hMu, hM] at hSmem
        refine ⟨?_, ?_, ?_, ?_, ?_, fun j ↦ ?_, ?_⟩
        · simpa [e, splitChamberEquiv_fst_fst] using hy.1
        · simpa [e, splitChamberEquiv_fst_fst] using hy.2.1
        · simpa [e, splitChamberEquiv_fst_snd] using hy.2.2.1
        · simpa [e, splitChamberEquiv_fst_fst, splitChamberEquiv_fst_snd] using hy.2.2.2.1
        · simpa [e, splitChamberEquiv_fst_fst, splitChamberEquiv_fst_snd] using hSmem
        · simpa [e, splitChamberEquiv_fst_fst, splitChamberEquiv_fst_snd,
            splitChamberEquiv_snd] using hy.2.2.2.2 j.1 j.2.1 j.2.2
        · convert hcnt using 2; ext j
          simp [e, splitChamberEquiv_fst_fst, splitChamberEquiv_fst_snd, splitChamberEquiv_snd]
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
        simp only [e, splitChamberEquiv_fst_fst, splitChamberEquiv_fst_snd,
          splitChamberEquiv_snd] at h1 h2 h3 h4 h5 h6 h7
        have hy : y ∈ chamberEvent n ℓ m := ⟨h1, h2, h3, h4, fun j hjl hjm ↦ h6 ⟨j, hjl, hjm⟩⟩
        have hMu := pairMaxUncensored_eq_of_chamberEvent hy
        have hM := pairMaxTime_eq_of_chamberEvent hy
        exact ⟨⟨by linarith [hMu, h1], by linarith [hMu, hM, h4], by rwa [hMu, hM]⟩, hy, h7⟩
    have hW_meas : MeasurableSet W := by
      have hw111 : Measurable fun w : ((ℝ × Bool) × (ℝ × Bool)) × (ι → ℝ × Bool) ↦ w.1.1.1 :=
        measurable_fst.comp (measurable_fst.comp measurable_fst)
      have hw112 : Measurable fun w : ((ℝ × Bool) × (ℝ × Bool)) × (ι → ℝ × Bool) ↦ w.1.1.2 :=
        measurable_snd.comp (measurable_fst.comp measurable_fst)
      have hw121 : Measurable fun w : ((ℝ × Bool) × (ℝ × Bool)) × (ι → ℝ × Bool) ↦ w.1.2.1 :=
        measurable_fst.comp (measurable_snd.comp measurable_fst)
      have hw122 : Measurable fun w : ((ℝ × Bool) × (ℝ × Bool)) × (ι → ℝ × Bool) ↦ w.1.2.2 :=
        measurable_snd.comp (measurable_snd.comp measurable_fst)
      have hw2 (j : ι) : Measurable fun w : ((ℝ × Bool) × (ℝ × Bool)) × (ι → ℝ × Bool) ↦ w.2 j :=
        (measurable_pi_apply (X := fun _ : ι ↦ ℝ × Bool) j).comp measurable_snd
      have hW1 : MeasurableSet {w : ((ℝ × Bool) × (ℝ × Bool)) × (ι → ℝ × Bool) | 0 < w.1.1.1} :=
        measurableSet_lt measurable_const hw111
      have hW2 : MeasurableSet {w : ((ℝ × Bool) × (ℝ × Bool)) × (ι → ℝ × Bool) | w.1.1.2 = true} :=
        hw112 (measurableSet_singleton true)
      have hW3 : MeasurableSet {w : ((ℝ × Bool) × (ℝ × Bool)) × (ι → ℝ × Bool) | w.1.2.2 = false} :=
        hw122 (measurableSet_singleton false)
      have hW4 : MeasurableSet
          {w : ((ℝ × Bool) × (ℝ × Bool)) × (ι → ℝ × Bool) | w.1.1.1 < w.1.2.1} :=
        measurableSet_lt hw111 hw121
      have hW5 : MeasurableSet
          {w : ((ℝ × Bool) × (ℝ × Bool)) × (ι → ℝ × Bool) | (w.1.1.1, w.1.2.1) ∈ S} :=
        (hw111.prodMk hw121) hS
      have hW6 : MeasurableSet
          {w : ((ℝ × Bool) × (ℝ × Bool)) × (ι → ℝ × Bool) | ∀ j : ι,
            w.2 j ∈ {v : ℝ × Bool | v.1 < w.1.1.1 ∨
              (w.1.1.1 < v.1 ∧ v.1 < w.1.2.1 ∧ v.2 = false)}} := by
        rw [show {w : ((ℝ × Bool) × (ℝ × Bool)) × (ι → ℝ × Bool) | ∀ j : ι,
              w.2 j ∈ {v : ℝ × Bool | v.1 < w.1.1.1 ∨
                (w.1.1.1 < v.1 ∧ v.1 < w.1.2.1 ∧ v.2 = false)}} =
            ⋂ j : ι, {w | (w.2 j).1 < w.1.1.1 ∨
              (w.1.1.1 < (w.2 j).1 ∧ (w.2 j).1 < w.1.2.1 ∧ (w.2 j).2 = false)} from by
          ext; simp]
        exact MeasurableSet.iInter fun (j : ι) ↦
          (measurableSet_lt (measurable_fst.comp (hw2 j)) hw111).union
            ((measurableSet_lt hw111 (measurable_fst.comp (hw2 j))).inter
              ((measurableSet_lt (measurable_fst.comp (hw2 j)) hw121).inter
                ((measurable_snd.comp (hw2 j)) (measurableSet_singleton false))))
      have hW7 : MeasurableSet
          {w : ((ℝ × Bool) × (ℝ × Bool)) × (ι → ℝ × Bool) |
            (Finset.univ.filter fun j : ι ↦ w.2 j ∈ A w.1.1.1 w.1.2.1).card = k} :=
        (measurable_card_filter_pred (α := ((ℝ × Bool) × (ℝ × Bool)) × (ι → ℝ × Bool))
          (P := fun j w ↦ w.2 j ∈ A w.1.1.1 w.1.2.1)
          fun j ↦ hA_meas.preimage ((hw111.prodMk hw121).prodMk (hw2 j)))
          (measurableSet_singleton k)
      exact hW1.inter (hW2.inter (hW3.inter (hW4.inter (hW5.inter (hW6.inter hW7)))))
    have hpre_eq : (obsPairPiMeasure n μF μG p) (e ⁻¹' W) =
        ((ν.prod ν).prod (Measure.pi fun _ : ι ↦ ν)) W := by
      change (Measure.pi fun _ : Fin n ↦ ν) (e ⁻¹' W) = _
      dsimp only [e]
      exact hmp.measure_preimage hW_meas.nullMeasurableSet
    rw [hpre, hpre_eq,
      Measure.prod_apply (μ := ν.prod ν) (ν := Measure.pi fun _ : ι ↦ ν) hW_meas]
    have hsec (y₁₂ : (ℝ × Bool) × (ℝ × Bool)) :
        (Measure.pi fun _ : ι ↦ ν) (Prod.mk y₁₂ ⁻¹' W) =
          if y₁₂.1.2 = true ∧ y₁₂.2.2 = false then
            (if (y₁₂.1.1, y₁₂.2.1) ∈ S ∧ 0 < y₁₂.1.1 ∧ y₁₂.1.1 < y₁₂.2.1 then
              (ENNReal.ofReal (censoredIncrement μF μG p y₁₂.1.1 y₁₂.2.1 +
                obsCdf μF μG p y₁₂.1.1)) ^ (n - 2) *
                (binomial (n - 2) (qFun y₁₂.1.1 y₁₂.2.1)) {k}
            else 0)
          else 0 := by
      by_cases hbool : y₁₂.1.2 = true ∧ y₁₂.2.2 = false
      · rw [ite_eq_left hbool]
        by_cases hdom : (y₁₂.1.1, y₁₂.2.1) ∈ S ∧ 0 < y₁₂.1.1 ∧ y₁₂.1.1 < y₁₂.2.1
        · rw [ite_eq_left hdom]
          let R : Set (ℝ × Bool) :=
            {v | v.1 < y₁₂.1.1 ∨ (y₁₂.1.1 < v.1 ∧ v.1 < y₁₂.2.1 ∧ v.2 = false)}
          have hR_meas : MeasurableSet R :=
            (measurableSet_lt measurable_fst measurable_const).union
              ((measurableSet_lt measurable_const measurable_fst).inter
                ((measurableSet_lt measurable_fst measurable_const).inter
                  (measurable_snd (measurableSet_singleton false))))
          have hA_sec : MeasurableSet (A y₁₂.1.1 y₁₂.2.1) := by
            rw [show A y₁₂.1.1 y₁₂.2.1 =
                (fun a : ℝ × Bool ↦ ((y₁₂.1.1, y₁₂.2.1), a)) ⁻¹'
                  {w : (ℝ × ℝ) × (ℝ × Bool) | w.2 ∈ A w.1.1 w.1.2} from rfl]
            exact hA_meas.preimage
              ((measurable_const (a := (y₁₂.1.1, y₁₂.2.1))).prodMk measurable_id)
          rw [show Prod.mk y₁₂ ⁻¹' W = {z : ι → ℝ × Bool | ∀ j : ι, z j ∈ R} ∩
                {z : ι → ℝ × Bool |
                  (Finset.univ.filter fun j : ι ↦ z j ∈ A y₁₂.1.1 y₁₂.2.1).card = k} from by
              ext z; simp [W, R, hbool, hdom],
            measure_pi_restrict_card_filter_mem ν hR_meas hA_sec
              (hA_sub y₁₂.1.1 y₁₂.2.1 hdom.2.1 hdom.2.2) (qFun y₁₂.1.1 y₁₂.2.1)
              (hqFun_eq y₁₂.1.1 y₁₂.2.1 hdom.2.1 hdom.2.2) k, hcard,
            obsPairMeasure_R μF μG hp0 hp1 y₁₂.1.1 y₁₂.2.1]
        · rw [ite_eq_right hdom, show Prod.mk y₁₂ ⁻¹' W = ∅ from by
            ext z; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, W]
            rintro ⟨h1, h2, h3, h4, h5, _⟩; exact hdom ⟨h5, h1, h4⟩,
            measure_empty]
      · rw [ite_eq_right hbool, show Prod.mk y₁₂ ⁻¹' W = ∅ from by
          ext z; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, W]
          rintro ⟨h1, h2, h3, _⟩; exact hbool ⟨h2, h3⟩,
          measure_empty]
    simp_rw [hsec]
    let Φ : ℝ → ℝ → ℝ≥0∞ := fun t x ↦ if (t, x) ∈ S ∧ 0 < t ∧ t < x then
      (ENNReal.ofReal (censoredIncrement μF μG p t x + obsCdf μF μG p t)) ^ (n - 2) *
        (binomial (n - 2) (qFun t x)) {k} else 0
    have hΦ_meas : Measurable fun z : ℝ × ℝ ↦ Φ z.1 z.2 :=
      Measurable.ite (hS.inter ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_snd)))
        (((ENNReal.measurable_ofReal.comp ((measurable_censoredIncrement μF μG hp0 hp1).add
          ((measurable_obsCdf μF μG hp0 hp1).comp measurable_fst))).pow_const (n - 2)).mul
          ((measurable_binomial_singleton (n - 2) k).comp hqFun_meas)) measurable_const
    rw [lintegral_prod_obsPairMeasure μF μG hp0 hp1 hΦ_meas, ← lintegral_indicator hS]
    refine lintegral_congr fun z ↦ ?_
    by_cases hzS : z ∈ S
    · rw [Set.indicator_of_mem hzS]
      by_cases hdom : 0 < z.1 ∧ z.1 < z.2
      · dsimp only [Φ]
        rw [ite_eq_left hdom, ite_eq_left ⟨hzS, hdom⟩, ← mul_assoc, ← ENNReal.ofReal_pow
          (add_nonneg (censoredIncrement_nonneg μF μG hp1 z.1 z.2) (obsCdf_nonneg μF μG hp0 z.1)),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hp0 (survivalFun_nonneg μG z.1))
            (improperSurvival_nonneg hp1 z.2))]
      · dsimp only [Φ]; rw [ite_eq_right hdom, ite_eq_right (fun h ↦ hdom h.2), mul_zero]
    · dsimp only [Φ]; rw [Set.indicator_of_notMem hzS, ite_eq_right (fun h ↦ hzS h.1), mul_zero]
  simp_rw [hterm]; rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_pairs : Fintype.card {p : Fin n × Fin n // p.1 ≠ p.2} = n * (n - 1) := by
    have heq : Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) =
        (Finset.univ : Finset (Fin n)).offDiag := by ext ⟨a, b⟩; simp [Finset.mem_offDiag]
    rw [Fintype.card_subtype, heq, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
      Nat.mul_sub_left_distrib, mul_one]
  have hm_int : Measurable fun z : ℝ × ℝ ↦ if 0 < z.1 ∧ z.1 < z.2 then
      ENNReal.ofReal (p * survivalFun μG z.1 * improperSurvival μF p z.2 *
        (censoredIncrement μF μG p z.1 z.2 + obsCdf μF μG p z.1) ^ (n - 2)) *
        (binomial (n - 2) (qFun z.1 z.2)) {k} else 0 :=
    Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd))
      ((ENNReal.measurable_ofReal.comp
        ((((measurable_const.mul ((measurable_survivalFun μG).comp measurable_fst)).mul
          ((antitone_improperSurvival μF hp0).measurable.comp measurable_snd))).mul
          (((measurable_censoredIncrement μF μG hp0 hp1).add
            ((measurable_obsCdf μF μG hp0 hp1).comp measurable_fst)).pow_const (n - 2)))).mul
        ((measurable_binomial_singleton (n - 2) k).comp hqFun_meas)) measurable_const
  rw [hcard_pairs, ← lintegral_const_mul _ hm_int, jointMaxLawMeasure_def,
    setLIntegral_withDensity_eq_setLIntegral_mul _
      (show Measurable fun z : ℝ × ℝ ↦
          ENNReal.ofReal (jointMaxDensityWeight μF μG p n z.1 z.2) from
        ENNReal.measurable_ofReal.comp (measurable_jointMaxDensityWeight μF μG hp0 hp1 n))
      (show Measurable fun z : ℝ × ℝ ↦ (binomial (n - 2) (qFun z.1 z.2)) {k} from
        (measurable_binomial_singleton (n - 2) k).comp hqFun_meas) hS,
    ← lintegral_indicator hS, ← lintegral_indicator hS]
  have hn_cast : ((n * (n - 1) : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) * ((n : ℝ) - 1)) := by
    rw [← ENNReal.ofReal_natCast, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  refine lintegral_congr fun z ↦ ?_
  by_cases hzS : z ∈ S
  · rw [Set.indicator_of_mem hzS, Set.indicator_of_mem hzS]
    by_cases hdom : 0 < z.1 ∧ z.1 < z.2
    · rw [ite_eq_left hdom]; dsimp only [Pi.mul_apply]
      rw [jointMaxDensityWeight_def, ite_eq_left hdom, hn_cast, ← mul_assoc, ← ENNReal.ofReal_mul]
      · congr 2; ring
      · exact mul_nonneg (Nat.cast_nonneg n)
          (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ n)))
    · rw [ite_eq_right hdom, mul_zero]; dsimp only [Pi.mul_apply]
      rw [jointMaxDensityWeight_def, ite_eq_right hdom, ENNReal.ofReal_zero, zero_mul]
  · simp [hzS]

/-- Pushforward of measurable events on `Fin n → ℝ × Bool` back to `sampleMeasure`. -/
theorem sampleMeasure_event_eq_obsPairPiMeasure (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ)
    (T : Set (Fin n → ℝ × Bool)) (hT : MeasurableSet T) :
    (sampleMeasure n μF μG p) ((fun ω i ↦ obsPair (ω i)) ⁻¹' T) =
      (obsPairPiMeasure n μF μG p) T := by
  have hm : Measurable (fun ω : Fin n → (ℝ × Bool) × ℝ ↦ fun i ↦ obsPair (ω i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_obsPair.comp (measurable_pi_apply i)
  rw [← Measure.map_apply hm hT, map_obsPairSample_sampleMeasure n μF μG hp0 hp1]

private lemma sampleMeasure_chamber_binom (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (hn : 2 ≤ n)
    (A : ℝ → ℝ → Set (ℝ × Bool)) [∀ t x, DecidablePred (· ∈ A t x)]
    (hA_meas : MeasurableSet {w : (ℝ × ℝ) × (ℝ × Bool) | w.2 ∈ A w.1.1 w.1.2})
    (hA_sub : ∀ t x : ℝ, 0 < t → t < x →
      A t x ⊆ {w : ℝ × Bool | w.1 < t ∨ (t < w.1 ∧ w.1 < x ∧ w.2 = false)})
    (qFun : ℝ → ℝ → unitInterval) (hqFun_meas : Measurable fun z : ℝ × ℝ ↦ qFun z.1 z.2)
    (hqFun_eq : ∀ t x : ℝ, 0 < t → t < x →
      obsPairMeasure μF μG p {w : ℝ × Bool | w.1 < t ∨ (t < w.1 ∧ w.1 < x ∧ w.2 = false)} ≠ 0 →
      (qFun t x : ℝ) = (obsPairMeasure μF μG p).real (A t x) /
        (obsPairMeasure μF μG p).real {w : ℝ × Bool | w.1 < t ∨ (t < w.1 ∧ w.1 < x ∧ w.2 = false)})
    (P_pair : (Fin n → ℝ × Bool) → Prop) (hP_meas : MeasurableSet {y | P_pair y}) (k : ℕ)
    (hP_eq : ∀ y : Fin n → ℝ × Bool, ∀ ℓ m : Fin n, ℓ ≠ m → y ∈ chamberEvent n ℓ m →
      (P_pair y ↔
        (Finset.univ.filter fun j : {j : Fin n // j ≠ ℓ ∧ j ≠ m} ↦
          y j.1 ∈ A (y ℓ).1 (y m).1).card = k))
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    (sampleMeasure n μF μG p)
        {ω | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ S ∧
          0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧
          P_pair (fun i ↦ obsPair (ω i))} =
      ∫⁻ z in S, (binomial (n - 2) (qFun z.1 z.2)) {k} ∂(jointMaxLawMeasure μF μG p n) := by
  classical
  let _ := isProbabilityMeasure_indivMeasure μF μG hp0 hp1
  let _ := isProbabilityMeasure_obsPairMeasure μF μG hp0 hp1
  have hT_meas : MeasurableSet {y : Fin n → ℝ × Bool | 0 < pairMaxUncensored y ∧
      pairMaxUncensored y < pairMaxTime y ∧ (pairMaxUncensored y, pairMaxTime y) ∈ S ∧ P_pair y} :=
    (measurableSet_lt measurable_const measurable_pairMaxUncensored).inter
      ((measurableSet_lt measurable_pairMaxUncensored measurable_pairMaxTime).inter
        (((measurable_pairMaxUncensored.prodMk measurable_pairMaxTime) hS).inter hP_meas))
  have hpre : {ω : Fin n → (ℝ × Bool) × ℝ | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ S ∧
        0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧
        P_pair (fun i ↦ obsPair (ω i))} =
      (fun ω i ↦ obsPair (ω i)) ⁻¹' {y : Fin n → ℝ × Bool | 0 < pairMaxUncensored y ∧
        pairMaxUncensored y < pairMaxTime y ∧
        (pairMaxUncensored y, pairMaxTime y) ∈ S ∧ P_pair y} :=
    by ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, pairMaxUncensored_obsPair,
      pairMaxTime_obsPair]; tauto
  have hae_eq :
      {y : Fin n → ℝ × Bool | 0 < pairMaxUncensored y ∧ pairMaxUncensored y < pairMaxTime y ∧
        (pairMaxUncensored y, pairMaxTime y) ∈ S ∧ P_pair y} =ᵐ[obsPairPiMeasure n μF μG p]
      {y : Fin n → ℝ × Bool | 0 < pairMaxUncensored y ∧ pairMaxUncensored y < pairMaxTime y ∧
        (pairMaxUncensored y, pairMaxTime y) ∈ S} ∩
        ⋃ (ℓm : {p : Fin n × Fin n // p.1 ≠ p.2}), chamberEvent n ℓm.1.1 ℓm.1.2 ∩
          {y | (Finset.univ.filter fun j : {j : Fin n // j ≠ ℓm.1.1 ∧ j ≠ ℓm.1.2} ↦
            y j.1 ∈ A (y ℓm.1.1).1 (y ℓm.1.2).1).card = k} := by
    filter_upwards [ae_obsPairPiMeasure_good μF μG hp0 hp1 n] with y ⟨hpos, hdist⟩
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hy
      obtain ⟨ℓ, m, hne, hy_ch⟩ := exists_chamberEvent_of_pos_lt hpos hdist ⟨hy.1, hy.2.1⟩
      exact ⟨⟨hy.1, hy.2.1, hy.2.2.1⟩, ⟨(ℓ, m), hne⟩, hy_ch,
        (hP_eq y ℓ m hne hy_ch).mp hy.2.2.2⟩
    · rintro ⟨hy, ⟨⟨ℓ, m⟩, hne⟩, hy_ch, hcnt⟩
      exact ⟨hy.1, hy.2.1, hy.2.2, (hP_eq y ℓ m hne hy_ch).mpr hcnt⟩
  rw [hpre, sampleMeasure_event_eq_obsPairPiMeasure μF μG hp0 hp1 n _ hT_meas,
    measure_congr hae_eq]
  exact obsPairPiMeasure_chamber_sum μF μG hp0 hp1 hn A hA_meas hA_sub qFun hqFun_meas hqFun_eq hS k

end ObservableProduct

/-! ### 2. Joint Law of $(M_u(n), M(n))$ and Lemma 4.1 -/

section JointLawAndLemma41

/-- Joint bivariate law of $(M_u(n), M(n))$ restricted to $\{0 < M_u(n) < M(n)\}$ equals
`jointMaxLawMeasure μF μG p n` for `2 ≤ n` (Eq. `\label{dtdx}`). -/
theorem jointMaxLawMeasure_eq_map_restrict (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    ((sampleMeasure n μF μG p).restrict
        {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω}).map
        (fun ω ↦ (sampleMaxUncensored ω, sampleMaxTime ω)) =
      jointMaxLawMeasure μF μG p n := by
  classical
  ext S hS
  rw [Measure.map_apply (measurable_sampleMaxUncensored.prodMk measurable_sampleMaxTime) hS,
    Measure.restrict_apply ((measurable_sampleMaxUncensored.prodMk measurable_sampleMaxTime) hS)]
  have hpre : (fun ω : Fin n → (ℝ × Bool) × ℝ ↦ (sampleMaxUncensored ω, sampleMaxTime ω)) ⁻¹' S ∩
        {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω} =
      {ω | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ S ∧
        0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧ True} := by
    ext ω; simp
  have hsum := sampleMeasure_chamber_binom μF μG hp0 hp1 hn (fun _ _ ↦ ∅) (by simp)
    (fun _ _ _ _ ↦ Set.empty_subset _) (fun _ _ ↦ 0) measurable_const (fun _ _ _ _ _ ↦ by simp)
    (fun _ ↦ True) MeasurableSet.univ 0 (fun y ℓ m _ _ ↦ by simp) hS
  have hbin0 : ∀ z : ℝ × ℝ, (binomial (n - 2) 0) {(0 : ℕ)} = 1 := fun _ ↦ by
    rw [binomial_singleton]; simp
  rw [hpre, hsum]
  simpa using setLIntegral_congr_fun hS fun z _ ↦ hbin0 z

/-- `jointMaxLawMeasure μF μG p n` is a finite measure on `ℝ × ℝ` for all `n : ℕ`. -/
theorem isFiniteMeasure_jointMaxLawMeasure (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    IsFiniteMeasure (jointMaxLawMeasure μF μG p n) := by
  by_cases hn : 2 ≤ n
  · rw [← jointMaxLawMeasure_eq_map_restrict μF μG hp0 hp1 hn]
    let _ := isProbabilityMeasure_sampleMeasure n μF μG hp0 hp1; infer_instance
  · have hw (t x : ℝ) : jointMaxDensityWeight μF μG p n t x = 0 := by
      rw [jointMaxDensityWeight_def]; split_ifs
      · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp
      · rfl
    rw [show jointMaxLawMeasure μF μG p n = 0 from by rw [jointMaxLawMeasure_def]; simp [hw]]
    infer_instance

/-- `jointMaxLawMeasure μF μG p n` is concentrated on `{z | 0 < z.1 ∧ z.1 < z.2}`. -/
theorem ae_mem_support_jointMaxLawMeasure (μF μG : Measure ℝ) (p : ℝ) (n : ℕ) :
    ∀ᵐ z ∂(jointMaxLawMeasure μF μG p n), 0 < z.1 ∧ z.1 < z.2 := by
  refine ae_iff.mpr ?_
  have hmeas : MeasurableSet {z : ℝ × ℝ | ¬ (0 < z.1 ∧ z.1 < z.2)} :=
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)).compl
  rw [jointMaxLawMeasure_def, withDensity_apply _ hmeas]
  have hcongr : Set.EqOn
      (fun z : ℝ × ℝ ↦ ENNReal.ofReal (jointMaxDensityWeight μF μG p n z.1 z.2))
      (fun _ ↦ 0) {z : ℝ × ℝ | ¬ (0 < z.1 ∧ z.1 < z.2)} := fun z hz ↦ by
    rw [Set.mem_ofPred_eq] at hz
    dsimp only
    rw [jointMaxDensityWeight_def, ite_eq_right hz, ENNReal.ofReal_zero]
  rw [setLIntegral_congr_fun hmeas hcongr]; simp

/-- When `rightEndpoint (obsMeasure μF μG p) = (τH : EReal)`, `jointMaxLawMeasure μF μG p n` is
concentrated on `{z | 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ τH}`. -/
theorem ae_le_of_rightEndpoint_jointMaxLawMeasure (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {τH : ℝ}
    (hτH : rightEndpoint (obsMeasure μF μG p) = (τH : EReal)) (n : ℕ) :
    ∀ᵐ z ∂(jointMaxLawMeasure μF μG p n), 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ τH := by
  by_cases hn : 2 ≤ n
  · have hle : ∀ᵐ z ∂(jointMaxLawMeasure μF μG p n), z.2 ≤ τH := by
      rw [← jointMaxLawMeasure_eq_map_restrict μF μG hp0 hp1 hn]
      have hm : AEMeasurable (fun ω : Fin n → (ℝ × Bool) × ℝ ↦
          (sampleMaxUncensored ω, sampleMaxTime ω))
          ((sampleMeasure n μF μG p).restrict
            {ω | 0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω}) :=
        (measurable_sampleMaxUncensored.prodMk measurable_sampleMaxTime).aemeasurable
      exact (ae_map_iff hm (measurableSet_le measurable_snd measurable_const)).mpr
        (ae_restrict_of_ae (ae_sampleMaxTime_le_of_rightEndpoint μF μG hp0 hp1 hτH n))
    filter_upwards [ae_mem_support_jointMaxLawMeasure μF μG p n, hle] with z hz1 hz2
    exact ⟨hz1.1, hz1.2, hz2⟩
  · have hw (t x : ℝ) : jointMaxDensityWeight μF μG p n t x = 0 := by
      rw [jointMaxDensityWeight_def]; split_ifs
      · rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> simp
      · rfl
    simp [show jointMaxLawMeasure μF μG p n = 0 from by rw [jointMaxLawMeasure_def]; simp [hw]]

/-- Conditioning helper on any measurable event `S` for `(sampleMaxUncensored, sampleMaxTime)`. -/
theorem cond_event_mem_eq_div (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (hn : 2 ≤ n)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) {T : Set (Fin n → (ℝ × Bool) × ℝ)} :
    ((sampleMeasure n μF μG p)[|
        {ω | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ S ∧
          0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω}]).real T =
      (sampleMeasure n μF μG p).real
          {ω | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ S ∧
            0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧ ω ∈ T} /
        (jointMaxLawMeasure μF μG p n).real S := by
  let _ := isProbabilityMeasure_sampleMeasure n μF μG hp0 hp1
  let E_S : Set (Fin n → (ℝ × Bool) × ℝ) :=
    {ω | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ S ∧
      0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω}
  have hE_S_meas : MeasurableSet E_S :=
    ((measurable_sampleMaxUncensored.prodMk measurable_sampleMaxTime) hS).inter
      ((measurableSet_lt measurable_const measurable_sampleMaxUncensored).inter
        (measurableSet_lt measurable_sampleMaxUncensored measurable_sampleMaxTime))
  have hmass : (sampleMeasure n μF μG p) E_S = jointMaxLawMeasure μF μG p n S := by
    rw [← jointMaxLawMeasure_eq_map_restrict μF μG hp0 hp1 hn,
      Measure.map_apply (measurable_sampleMaxUncensored.prodMk measurable_sampleMaxTime) hS,
      Measure.restrict_apply ((measurable_sampleMaxUncensored.prodMk measurable_sampleMaxTime) hS)]
    congr 1
  have hinter : E_S ∩ T = {ω | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ S ∧
      0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧ ω ∈ T} := by
    ext ω; simp [E_S, and_assoc]
  rw [measureReal_def, cond_apply hE_S_meas, hinter, ENNReal.toReal_mul, ENNReal.toReal_inv,
    hmass, ← measureReal_def, ← measureReal_def, ← div_eq_inv_mul]

/-- Lemma 4.1 Part (i) (`\label{lem1}`, `\label{L1}`): conditional on $(M_u(n), M(n)) = (t, x)$
with $0 < M_u(n) < M(n)$, the count $N_c^>(n)$ of censored observations exceeding $M_u(n)$ has the
shifted binomial distribution $\mathrm{Bin}(n - 2, p_c^>(t, x)) + 1$ (and probability $0$ at
$r = 0$). -/
theorem measureReal_numCensoredGt_eq_of_mem (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n r : ℕ} (hn : 2 < n)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    (sampleMeasure n μF μG p).real
        {ω | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ S ∧
          0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧
          numCensoredGt ω = r} =
      ∫ z in S, (if r = 0 then (0 : ℝ) else
        (binomial (n - 2) (pcGtUnit μF μG p z.1 z.2)).real {r - 1})
        ∂(jointMaxLawMeasure μF μG p n) := by
  classical
  let _ := isProbabilityMeasure_indivMeasure μF μG hp0 hp1
  let _ := isProbabilityMeasure_obsPairMeasure μF μG hp0 hp1
  let _ := isFiniteMeasure_jointMaxLawMeasure μF μG hp0 hp1 n
  by_cases hr0 : r = 0
  · subst hr0; simp only [↓reduceIte, integral_zero]
    have hpre : {ω : Fin n → (ℝ × Bool) × ℝ | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ S ∧
          0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧
          numCensoredGt ω = 0} =
        (fun ω i ↦ obsPair (ω i)) ⁻¹' {y : Fin n → ℝ × Bool | 0 < pairMaxUncensored y ∧
          pairMaxUncensored y < pairMaxTime y ∧ (pairMaxUncensored y, pairMaxTime y) ∈ S ∧
          pairNumCensoredGt y = 0} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, pairMaxUncensored_obsPair,
        pairMaxTime_obsPair, pairNumCensoredGt_obsPair]; tauto
    have hT_meas : MeasurableSet {y : Fin n → ℝ × Bool | 0 < pairMaxUncensored y ∧
        pairMaxUncensored y < pairMaxTime y ∧ (pairMaxUncensored y, pairMaxTime y) ∈ S ∧
        pairNumCensoredGt y = 0} :=
      (measurableSet_lt measurable_const measurable_pairMaxUncensored).inter
        ((measurableSet_lt measurable_pairMaxUncensored measurable_pairMaxTime).inter
          (((measurable_pairMaxUncensored.prodMk measurable_pairMaxTime) hS).inter
            (measurable_pairNumCensoredGt (measurableSet_singleton 0))))
    have hnull : (obsPairPiMeasure n μF μG p) {y : Fin n → ℝ × Bool | 0 < pairMaxUncensored y ∧
          pairMaxUncensored y < pairMaxTime y ∧ (pairMaxUncensored y, pairMaxTime y) ∈ S ∧
          pairNumCensoredGt y = 0} = 0 := by
      refine measure_mono_null (t := {y | (∀ i, 0 < (y i).1) ∧
          (∀ i j, i ≠ j → (y i).1 ≠ (y j).1)}ᶜ) ?_
        (ae_iff.mp (ae_obsPairPiMeasure_good μF μG hp0 hp1 n))
      rintro y hy ⟨hpos, hdist⟩
      obtain ⟨_, _, _, hy_ch⟩ := exists_chamberEvent_of_pos_lt hpos hdist ⟨hy.1, hy.2.1⟩
      have hgt := pairNumCensoredGt_eq_of_chamberEvent hy_ch
      have h0 : pairNumCensoredGt y = 0 := hy.2.2.2
      omega
    rw [measureReal_def, hpre, sampleMeasure_event_eq_obsPairPiMeasure μF μG hp0 hp1 n _ hT_meas,
      hnull, ENNReal.toReal_zero]
  · simp only [hr0, ↓reduceIte]
    let A : ℝ → ℝ → Set (ℝ × Bool) := fun t x ↦ {w : ℝ × Bool | t < w.1 ∧ w.1 < x ∧ w.2 = false}
    have hA_meas : MeasurableSet {w : (ℝ × ℝ) × (ℝ × Bool) | w.2 ∈ A w.1.1 w.1.2} :=
      (measurableSet_lt (measurable_fst.comp measurable_fst)
          (measurable_fst.comp measurable_snd)).inter
        ((measurableSet_lt (measurable_fst.comp measurable_snd)
            (measurable_snd.comp measurable_fst)).inter
          ((measurable_snd.comp measurable_snd) (measurableSet_singleton false)))
    have hqFun_eq (t x : ℝ) (_ : 0 < t) (_ : t < x) (_ :
        obsPairMeasure μF μG p {w : ℝ × Bool | w.1 < t ∨ (t < w.1 ∧ w.1 < x ∧ w.2 = false)} ≠ 0) :
        (pcGtUnit μF μG p t x : ℝ) = (obsPairMeasure μF μG p).real (A t x) /
          (obsPairMeasure μF μG p).real
            {w : ℝ × Bool | w.1 < t ∨ (t < w.1 ∧ w.1 < x ∧ w.2 = false)} := by
      rw [coe_pcGtUnit μF μG hp0 hp1, pcGt_def, measureReal_def, measureReal_def,
        obsPairMeasure_Ioo_false μF μG hp0 hp1, obsPairMeasure_R μF μG hp0 hp1,
        ENNReal.toReal_ofReal (censoredIncrement_nonneg μF μG hp1 t x),
        ENNReal.toReal_ofReal (add_nonneg (censoredIncrement_nonneg μF μG hp1 t x)
          (obsCdf_nonneg μF μG hp0 t))]
    have hpre_eq : {ω : Fin n → (ℝ × Bool) × ℝ | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ S ∧
          0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧
          numCensoredGt ω = r} =
        {ω | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ S ∧ 0 < sampleMaxUncensored ω ∧
          sampleMaxUncensored ω < sampleMaxTime ω ∧
          pairNumCensoredGt (fun i ↦ obsPair (ω i)) = r} := by
      ext ω; simp [pairNumCensoredGt_obsPair]
    have hsum := sampleMeasure_chamber_binom μF μG hp0 hp1 hn.le A hA_meas
      (fun _ _ _ _ _ hw ↦ Or.inr hw) (pcGtUnit μF μG p) (measurable_pcGtUnit μF μG hp0 hp1)
      hqFun_eq (fun y ↦ pairNumCensoredGt y = r)
      (measurable_pairNumCensoredGt (measurableSet_singleton r)) (r - 1)
      (fun y ℓ m _ hy_ch ↦ by
        have hgt := pairNumCensoredGt_eq_of_chamberEvent hy_ch
        rw [hgt]
        convert (⟨fun h ↦ by omega, fun h ↦ by omega⟩ :
          1 + (Finset.univ.filter fun j : {j : Fin n // j ≠ ℓ ∧ j ≠ m} ↦
            (y ℓ).1 < (y j.1).1 ∧ (y j.1).1 < (y m).1 ∧ (y j.1).2 = false).card = r ↔
          (Finset.univ.filter fun j : {j : Fin n // j ≠ ℓ ∧ j ≠ m} ↦
            (y ℓ).1 < (y j.1).1 ∧ (y j.1).1 < (y m).1 ∧ (y j.1).2 = false).card = r - 1)) hS
    rw [measureReal_def, hpre_eq, hsum,
      setLIntegral_congr_fun hS (fun z _ ↦ (ofReal_measureReal).symm),
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z ↦ measureReal_nonneg)
        ((measurable_binomial_real_singleton (n - 2) (r - 1)).comp
          (measurable_pcGtUnit μF μG hp0 hp1)).aestronglyMeasurable]

/-- Conditional-measure form of Lemma 4.1 Part (i) on any measurable event `S` with positive
`jointMaxLawMeasure` mass. -/
theorem cond_numCensoredGt_eq_of_mem (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n r : ℕ} (hn : 2 < n)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (hpos : 0 < jointMaxLawMeasure μF μG p n S) :
    ((sampleMeasure n μF μG p)[|
        {ω | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ S ∧
          0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω}]).real
        {ω | numCensoredGt ω = r} =
      (∫ z in S, (if r = 0 then (0 : ℝ) else
          (binomial (n - 2) (pcGtUnit μF μG p z.1 z.2)).real {r - 1})
          ∂(jointMaxLawMeasure μF μG p n)) /
        (jointMaxLawMeasure μF μG p n).real S := by
  let _ := isFiniteMeasure_jointMaxLawMeasure μF μG hp0 hp1 n
  have hpos_real : 0 < (jointMaxLawMeasure μF μG p n).real S :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hmul :
      ((sampleMeasure n μF μG p)[|
          {ω | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ S ∧
            0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω}]).real
          {ω | numCensoredGt ω = r} * (jointMaxLawMeasure μF μG p n).real S =
        ∫ z in S, (if r = 0 then (0 : ℝ) else
          (binomial (n - 2) (pcGtUnit μF μG p z.1 z.2)).real {r - 1})
          ∂(jointMaxLawMeasure μF μG p n) := by
    rw [cond_event_mem_eq_div μF μG hp0 hp1 hn.le hS, div_mul_cancel₀ _ hpos_real.ne']
    exact measureReal_numCensoredGt_eq_of_mem μF μG hp0 hp1 hn hS
  exact eq_div_of_mul_eq hpos_real.ne' hmul

/-- Lemma 4.1 Part (ii) (`\label{lem1}`, `\label{Qd}`): conditional on $(M_u(n), M(n)) = (t, x)$
with $0 < M_u(n) < M(n)$, the followup count $n Q_n$ has the binomial distribution
$\mathrm{Bin}(n - 2, \rho(t, x))$, where $\rho(t, x) = \rho^A(t, x)$ if $2t \le x$ and
$\rho(t, x) = \rho^B(t, x)$ if $x < 2t$. -/
theorem measureReal_followupCount_eq_of_mem (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n k : ℕ} (hn : 2 < n)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) :
    (sampleMeasure n μF μG p).real
        {ω | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ S ∧
          0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧
          followupCount ω = k} =
      ∫ z in S, (binomial (n - 2) (rhoUnit μF μG p z.1 z.2)).real {k}
        ∂(jointMaxLawMeasure μF μG p n) := by
  classical
  let _ := isFiniteMeasure_jointMaxLawMeasure μF μG hp0 hp1 n
  let A : ℝ → ℝ → Set (ℝ × Bool) :=
    fun t x ↦ {w : ℝ × Bool | w.2 = true ∧ 2 * t - x ≤ w.1 ∧ w.1 < t}
  have hA_meas : MeasurableSet {w : (ℝ × ℝ) × (ℝ × Bool) | w.2 ∈ A w.1.1 w.1.2} :=
    ((measurable_snd.comp measurable_snd) (measurableSet_singleton true)).inter
      ((measurableSet_le ((measurable_const.mul (measurable_fst.comp measurable_fst)).sub
          (measurable_snd.comp measurable_fst)) (measurable_fst.comp measurable_snd)).inter
        (measurableSet_lt (measurable_fst.comp measurable_snd)
          (measurable_fst.comp measurable_fst)))
  have hqFun_eq (t x : ℝ) (ht : 0 < t) (_ : t < x) (_ :
      obsPairMeasure μF μG p {w : ℝ × Bool | w.1 < t ∨ (t < w.1 ∧ w.1 < x ∧ w.2 = false)} ≠ 0) :
      (rhoUnit μF μG p t x : ℝ) = (obsPairMeasure μF μG p).real (A t x) /
        (obsPairMeasure μF μG p).real
          {w : ℝ × Bool | w.1 < t ∨ (t < w.1 ∧ w.1 < x ∧ w.2 = false)} := by
    rw [coe_rhoUnit μF μG hp0 hp1, measureReal_def, measureReal_def,
      obsPairMeasure_Ico_true μF μG hp0 hp1 (2 * t - x) t, obsPairMeasure_R μF μG hp0 hp1 t x,
      ENNReal.toReal_ofReal (uncensoredIncrement_nonneg μF μG hp0 (2 * t - x) t),
      ENNReal.toReal_ofReal (add_nonneg (censoredIncrement_nonneg μF μG hp1 t x)
        (obsCdf_nonneg μF μG hp0 t)), uncensoredIncrement_def, ← rhoB_eq_div μF μG hp0 hp1 ht.le]
    split_ifs with hle
    · exact (rhoB_eq_rhoA_of_le μF μG ht.le hle).symm
    · rfl
  have hpre_eq : {ω : Fin n → (ℝ × Bool) × ℝ | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ S ∧
        0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω ∧
        followupCount ω = k} =
      {ω | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ S ∧ 0 < sampleMaxUncensored ω ∧
        sampleMaxUncensored ω < sampleMaxTime ω ∧
        pairFollowupCount (fun i ↦ obsPair (ω i)) = k} := by
    ext ω; simp [pairFollowupCount_obsPair]
  have hsum := sampleMeasure_chamber_binom μF μG hp0 hp1 hn.le A hA_meas
    (fun _ _ _ _ _ hw ↦ Or.inl hw.2.2) (rhoUnit μF μG p) (measurable_rhoUnit μF μG hp0 hp1)
    hqFun_eq (fun y ↦ pairFollowupCount y = k)
    (measurable_pairFollowupCount (measurableSet_singleton k)) k
    (fun y ℓ m _ hy_ch ↦ by
      have hfc := pairFollowupCount_eq_of_chamberEvent hy_ch
      rw [hfc]; convert Iff.rfl) hS
  rw [measureReal_def, hpre_eq, hsum,
    setLIntegral_congr_fun hS (fun z _ ↦ (ofReal_measureReal).symm),
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z ↦ measureReal_nonneg)
      ((measurable_binomial_real_singleton (n - 2) k).comp
        (measurable_rhoUnit μF μG hp0 hp1)).aestronglyMeasurable]

/-- Conditional-measure form of Lemma 4.1 Part (ii) on any measurable event `S` with positive
`jointMaxLawMeasure` mass. -/
theorem cond_followupCount_eq_of_mem (μF μG : Measure ℝ)
    [IsNonnegContinuousProb μF] [IsNonnegContinuousProb μG]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n k : ℕ} (hn : 2 < n)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (hpos : 0 < jointMaxLawMeasure μF μG p n S) :
    ((sampleMeasure n μF μG p)[|
        {ω | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ S ∧
          0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω}]).real
        {ω | followupCount ω = k} =
      (∫ z in S, (binomial (n - 2) (rhoUnit μF μG p z.1 z.2)).real {k}
          ∂(jointMaxLawMeasure μF μG p n)) /
        (jointMaxLawMeasure μF μG p n).real S := by
  let _ := isFiniteMeasure_jointMaxLawMeasure μF μG hp0 hp1 n
  have hpos_real : 0 < (jointMaxLawMeasure μF μG p n).real S :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hmul :
      ((sampleMeasure n μF μG p)[|
          {ω | (sampleMaxUncensored ω, sampleMaxTime ω) ∈ S ∧
            0 < sampleMaxUncensored ω ∧ sampleMaxUncensored ω < sampleMaxTime ω}]).real
          {ω | followupCount ω = k} * (jointMaxLawMeasure μF μG p n).real S =
        ∫ z in S, (binomial (n - 2) (rhoUnit μF μG p z.1 z.2)).real {k}
          ∂(jointMaxLawMeasure μF μG p n) := by
    rw [cond_event_mem_eq_div μF μG hp0 hp1 hn.le hS, div_mul_cancel₀ _ hpos_real.ne']
    exact measureReal_followupCount_eq_of_mem μF μG hp0 hp1 hn hS
  exact eq_div_of_mul_eq hpos_real.ne' hmul

end JointLawAndLemma41

end Papers.arxiv_2109_02817
