module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Singh, Justin Khim, "Optimal
   Binary Classification Beyond Accuracy", arXiv:2107.01777, https://arxiv.org/abs/2107.01777.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01777.Defs
public import PaperLib.Probability.EmpiricalProcess.Shattering
public import PaperLib.Probability.Concentration.BoundedDifferences

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Empirical Confusion Matrices, Stochastic Growth Functions, and General Estimation Error

Formalization of empirical confusion matrices on i.i.d. labeled samples with auxiliary uniform
randomization, stochastic growth functions via `ProbabilityTheory.growthFunction`, the exact
growth function `n + 1` of regression-thresholding classifiers, a counterexample and sharp
quantile/variance repair of the paper's symmetrization lemma, and the general uniform estimation
error bound from Singh and Khim, *Optimal Binary Classification Beyond Accuracy*
(`arXiv:2107.01777`).

## Main declarations

- `uniformIcc`, `sampleMeasure`, `empiricalPosRate`, `empiricalConfusionMatrix`,
  `empiricalConfusionMatrix_unbiased`, `integral_empiricalPosRate`: empirical confusion matrix and
  unbiasedness under `sampleMeasure PXY n`.
- `stochasticSubgraphClass`, `stochasticGrowthFunction`, `rtcFamily`,
  `stochasticGrowthFunction_rtc_le`, `stochasticGrowthFunction_rtc_eq`: stochastic growth function
  and its exact value `n + 1` on RTC families.
- `symmetrization_counterexample`, `symmetrization_of_quantile`, `symmetrization_of_variance`:
  `Bernoulli(3/4)` counterexample to the unconditional symmetrization claim and Bousquet-style
  quantile and Chebyshev-variance repairs.
- `estimation_error_general`: uniform confusion-matrix estimation bound over any countable
  nonempty family of stochastic classifiers in terms of `stochasticGrowthFunction`.

## Source correspondence

- `empiricalConfusionMatrix`, `empiricalConfusionMatrix_unbiased`: `main.tex`
  (`eq:true_and_empirical_CFs`, `eq:true_and_empirical_TPs`) and `appendix.tex` Section B.
- `stochasticGrowthFunction`: `appendix.tex` Definition 23 (`def:stochastic_growth_function`).
- `stochasticGrowthFunction_rtc_le`, `stochasticGrowthFunction_rtc_eq`: `appendix.tex` Example 24
  (`example:regression_thresholding_stochastic_growth_function`).
- `symmetrization_counterexample`, `symmetrization_of_quantile`: `appendix.tex` Lemma 25
  (`lemma:symmetrization`).
- `estimation_error_general`: `appendix.tex` Lemma 6 (`lemma:estimation_error_app`).

## Formalization Notes

- In `appendix.tex` (`lemma:symmetrization`), the symmetrization inequality
  $\mathbb{P}[\sup_{f \in \mathcal{F}} f(X) - \mathbb{E} f(X) > \epsilon] \le
  2\mathbb{P}[\sup_{f \in \mathcal{F}} f(X) - f(X') > \epsilon/2]$ is stated without a quantile or
  variance condition and fails for a single `Bernoulli(3/4)` indicator with $\epsilon = 1/8$
  (`symmetrization_counterexample`). The sharp repair (`symmetrization_of_quantile`,
  `symmetrization_of_variance`) restores the quantile condition
  $\mathbb{P}[f(X') - \mathbb{E} f(X) \le \epsilon/2] \ge 1/2$ (implied by
  $\mathrm{Var}(f(X)) \le \epsilon^2 / 8$), which holds automatically for empirical averages when
  $n \epsilon^2 \ge 2$.
-/

public section

namespace Papers.arxiv_2107_01777

open MeasureTheory ProbabilityTheory Filter Set Topology Function
open scoped BigOperators ENNReal NNReal

/-! ### Empirical Confusion Matrix and Sample Measure -/

section EmpiricalConfusionMatrix

/-- The uniform probability measure on `[0, 1] ⊆ ℝ` used for auxiliary classifier randomization. -/
noncomputable def uniformIcc : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

theorem uniformIcc_def : uniformIcc = volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

instance instIsProbabilityMeasureUniformIcc : IsProbabilityMeasure uniformIcc where
  measure_univ := by
    rw [uniformIcc_def, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num

theorem uniformIcc_ae_mem_Icc : ∀ᵐ z ∂uniformIcc, z ∈ Set.Icc (0 : ℝ) 1 := by
  rw [uniformIcc_def]
  exact ae_restrict_mem measurableSet_Icc

theorem uniformIcc_ae_mem_Ioo : ∀ᵐ z ∂uniformIcc, z ∈ Set.Ioo (0 : ℝ) 1 := by
  have hpt : ∀ a : ℝ, uniformIcc {a} = 0 := fun a => by
    rw [uniformIcc_def, Measure.restrict_apply (measurableSet_singleton a)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  have h0 : ∀ᵐ z ∂uniformIcc, z ≠ 0 := by rw [ae_iff]; simpa using hpt 0
  have h1 : ∀ᵐ z ∂uniformIcc, z ≠ 1 := by rw [ae_iff]; simpa using hpt 1
  filter_upwards [uniformIcc_ae_mem_Icc, h0, h1] with z hz hz0 hz1
  exact ⟨lt_of_le_of_ne hz.1 (Ne.symm hz0), lt_of_le_of_ne hz.2 hz1⟩

@[simp]
theorem uniformIcc_real_Iio {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    uniformIcc.real (Set.Iio p) = p := by
  rw [uniformIcc_def, measureReal_def, Measure.restrict_apply measurableSet_Iio]
  have hinter : Set.Iio p ∩ Set.Icc (0 : ℝ) 1 = Set.Ico 0 p := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨hlt, h0, _⟩ => ⟨h0, hlt⟩, fun ⟨h0, hlt⟩ => ⟨hlt, h0, hlt.le.trans hp.2⟩⟩
  rw [hinter, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hp.1]

@[simp]
theorem uniformIcc_real_Ici {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    uniformIcc.real (Set.Ici p) = 1 - p := by
  rw [uniformIcc_def, measureReal_def, Measure.restrict_apply measurableSet_Ici]
  have hinter : Set.Ici p ∩ Set.Icc (0 : ℝ) 1 = Set.Icc p 1 := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
    exact ⟨fun ⟨hge, _, h1⟩ => ⟨hge, h1⟩, fun ⟨hge, h1⟩ => ⟨hge, hp.1.trans hge, h1⟩⟩
  rw [hinter, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]

@[simp]
theorem integral_indicator_lt_uniformIcc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ z : ℝ, (if z < p then (1 : ℝ) else 0) ∂uniformIcc = p := by
  have heq : (fun z : ℝ => if z < p then (1 : ℝ) else 0) =
      (Set.Iio p).indicator (1 : ℝ → ℝ) := by
    ext z; by_cases hz : z < p <;> simp [hz]
  rw [heq, integral_indicator_one measurableSet_Iio, uniformIcc_real_Iio hp]

@[simp]
theorem integral_indicator_not_lt_uniformIcc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ z : ℝ, (if z < p then (0 : ℝ) else 1) ∂uniformIcc = 1 - p := by
  have heq : (fun z : ℝ => if z < p then (0 : ℝ) else 1) =
      (Set.Ici p).indicator (1 : ℝ → ℝ) := by
    ext z; by_cases hz : z < p <;> simp [hz, not_lt.mp]
  rw [heq, integral_indicator_one measurableSet_Ici, uniformIcc_real_Ici hp]

/-- Joint product law of `n` i.i.d. labeled samples `((X_i, Y_i), Z_i)` with `Z_i ~ Uniform[0, 1]`
independent of `(X_i, Y_i) ~ PXY`. -/
noncomputable def sampleMeasure {X : Type*} [MeasurableSpace X] (PXY : Measure (X × Bool))
    (n : ℕ) : Measure (Fin n → (X × Bool) × ℝ) :=
  Measure.pi (fun _ : Fin n => PXY.prod uniformIcc)

theorem sampleMeasure_def {X : Type*} [MeasurableSpace X] (PXY : Measure (X × Bool)) (n : ℕ) :
    sampleMeasure PXY n = Measure.pi (fun _ : Fin n => PXY.prod uniformIcc) := by rfl

instance instIsProbabilityMeasureSampleMeasure {X : Type*} [MeasurableSpace X]
    (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY] (n : ℕ) :
    IsProbabilityMeasure (sampleMeasure PXY n) := by
  rw [sampleMeasure_def]; infer_instance

/-- Empirical positive label rate `(1 / n) ∑ i, 1{Y_i = true}` on an `n`-sample. -/
noncomputable def empiricalPosRate {X : Type*} (n : ℕ) (_hn : 0 < n)
    (ω : Fin n → (X × Bool) × ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, if (ω i).1.2 then (1 : ℝ) else 0

theorem empiricalPosRate_def {X : Type*} (n : ℕ) (hn : 0 < n) (ω : Fin n → (X × Bool) × ℝ) :
    empiricalPosRate n hn ω = (n : ℝ)⁻¹ * ∑ i : Fin n, if (ω i).1.2 then (1 : ℝ) else 0 := by rfl

@[fun_prop]
theorem measurable_empiricalPosRate {X : Type*} [MeasurableSpace X] (n : ℕ) (hn : 0 < n) :
    Measurable (empiricalPosRate (X := X) n hn) := by
  have heq : empiricalPosRate (X := X) n hn =
      fun ω => (n : ℝ)⁻¹ * ∑ i : Fin n, if (ω i).1.2 then (1 : ℝ) else 0 := by
    funext ω; exact empiricalPosRate_def n hn ω
  rw [heq]
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ => ?_)
  exact Measurable.ite
    ((measurable_snd.comp (measurable_fst.comp (measurable_pi_apply i)))
      (measurableSet_singleton true)) measurable_const measurable_const

/-- Empirical confusion matrix of a stochastic classifier `s` on `n` labeled samples with auxiliary
uniform draws `Z_i`, using prediction `Z_i < s(X_i)`. -/
noncomputable def empiricalConfusionMatrix {X : Type*} [MeasurableSpace X] (n : ℕ) (hn : 0 < n)
    (s : StochasticClassifier X) (ω : Fin n → (X × Bool) × ℝ) : ConfusionMatrix where
  tn := (n : ℝ)⁻¹ * ∑ i : Fin n, if !(ω i).1.2 ∧ ¬((ω i).2 < s (ω i).1.1) then (1 : ℝ) else 0
  fp := (n : ℝ)⁻¹ * ∑ i : Fin n, if !(ω i).1.2 ∧ (ω i).2 < s (ω i).1.1 then (1 : ℝ) else 0
  fn := (n : ℝ)⁻¹ * ∑ i : Fin n, if (ω i).1.2 ∧ ¬((ω i).2 < s (ω i).1.1) then (1 : ℝ) else 0
  tp := (n : ℝ)⁻¹ * ∑ i : Fin n, if (ω i).1.2 ∧ (ω i).2 < s (ω i).1.1 then (1 : ℝ) else 0
  tn_nonneg := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  fp_nonneg := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  fn_nonneg := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  tp_nonneg := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  sum_eq_one := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← mul_add, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    have hpt : ∀ i : Fin n,
        ((if !(ω i).1.2 ∧ ¬((ω i).2 < s (ω i).1.1) then (1 : ℝ) else 0) +
          (if !(ω i).1.2 ∧ (ω i).2 < s (ω i).1.1 then (1 : ℝ) else 0)) +
          (if (ω i).1.2 ∧ ¬((ω i).2 < s (ω i).1.1) then (1 : ℝ) else 0) +
          (if (ω i).1.2 ∧ (ω i).2 < s (ω i).1.1 then (1 : ℝ) else 0) = 1 := fun i => by
      cases (ω i).1.2 <;> by_cases h2 : (ω i).2 < s (ω i).1.1 <;> simp [h2]
    simp_rw [hpt]
    simp [hn_pos.ne']

section EmpiricalConfusionMatrixAPI

variable {X : Type*} [MeasurableSpace X]

@[simp]
theorem empiricalConfusionMatrix_tn (n : ℕ) (hn : 0 < n) (s : StochasticClassifier X)
    (ω : Fin n → (X × Bool) × ℝ) :
    (empiricalConfusionMatrix n hn s ω).tn =
      (n : ℝ)⁻¹ * ∑ i : Fin n, if !(ω i).1.2 ∧ ¬((ω i).2 < s (ω i).1.1) then (1 : ℝ) else 0 := by
  rfl

@[simp]
theorem empiricalConfusionMatrix_fp (n : ℕ) (hn : 0 < n) (s : StochasticClassifier X)
    (ω : Fin n → (X × Bool) × ℝ) :
    (empiricalConfusionMatrix n hn s ω).fp =
      (n : ℝ)⁻¹ * ∑ i : Fin n, if !(ω i).1.2 ∧ (ω i).2 < s (ω i).1.1 then (1 : ℝ) else 0 := by
  rfl

@[simp]
theorem empiricalConfusionMatrix_fn (n : ℕ) (hn : 0 < n) (s : StochasticClassifier X)
    (ω : Fin n → (X × Bool) × ℝ) :
    (empiricalConfusionMatrix n hn s ω).fn =
      (n : ℝ)⁻¹ * ∑ i : Fin n, if (ω i).1.2 ∧ ¬((ω i).2 < s (ω i).1.1) then (1 : ℝ) else 0 := by
  rfl

@[simp]
theorem empiricalConfusionMatrix_tp (n : ℕ) (hn : 0 < n) (s : StochasticClassifier X)
    (ω : Fin n → (X × Bool) × ℝ) :
    (empiricalConfusionMatrix n hn s ω).tp =
      (n : ℝ)⁻¹ * ∑ i : Fin n, if (ω i).1.2 ∧ (ω i).2 < s (ω i).1.1 then (1 : ℝ) else 0 := by
  rfl

theorem empiricalConfusionMatrix_tp_add_fn (n : ℕ) (hn : 0 < n) (s : StochasticClassifier X)
    (ω : Fin n → (X × Bool) × ℝ) :
    (empiricalConfusionMatrix n hn s ω).tp + (empiricalConfusionMatrix n hn s ω).fn =
      empiricalPosRate n hn ω := by
  rw [empiricalConfusionMatrix_tp, empiricalConfusionMatrix_fn, empiricalPosRate_def, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases (ω i).1.2 <;> by_cases h2 : (ω i).2 < s (ω i).1.1 <;> simp [h2]

theorem empiricalConfusionMatrix_congr_pred (n : ℕ) (hn : 0 < n) {s₁ s₂ : StochasticClassifier X}
    {ω : Fin n → (X × Bool) × ℝ}
    (h : ∀ i : Fin n, ((ω i).2 < s₁ (ω i).1.1) ↔ ((ω i).2 < s₂ (ω i).1.1)) :
    empiricalConfusionMatrix n hn s₁ ω = empiricalConfusionMatrix n hn s₂ ω := by
  ext <;> simp only [empiricalConfusionMatrix_tn, empiricalConfusionMatrix_fp,
    empiricalConfusionMatrix_fn, empiricalConfusionMatrix_tp] <;>
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => by simp [h i]

private noncomputable def coordScore (h : Bool → Bool → ℝ) (s : StochasticClassifier X)
    (q : (X × Bool) × ℝ) : ℝ :=
  if q.1.2 then (if q.2 < s q.1.1 then h true true else h true false)
  else (if q.2 < s q.1.1 then h false true else h false false)

private lemma measurable_coordScore (h : Bool → Bool → ℝ) (s : StochasticClassifier X) :
    Measurable (coordScore h s) := by
  have hlt : MeasurableSet { q : (X × Bool) × ℝ | q.2 < s q.1.1 } :=
    measurableSet_lt measurable_snd (s.measurable.comp (measurable_fst.comp measurable_fst))
  have hy : MeasurableSet { q : (X × Bool) × ℝ | q.1.2 = true } :=
    (measurable_snd.comp measurable_fst) (measurableSet_singleton true)
  exact Measurable.ite hy (Measurable.ite hlt measurable_const measurable_const)
    (Measurable.ite hlt measurable_const measurable_const)

private lemma measurable_empAvg (n : ℕ) (h : Bool → Bool → ℝ) (s : StochasticClassifier X) :
    Measurable (fun ω : Fin n → (X × Bool) × ℝ => (n : ℝ)⁻¹ * ∑ i : Fin n, coordScore h s (ω i)) :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    (measurable_coordScore h s).comp (measurable_pi_apply i))

private lemma measurable_empEntry (n : ℕ) (h : Bool → Bool → ℝ) (s : StochasticClassifier X)
    {f : (Fin n → (X × Bool) × ℝ) → ℝ}
    (hf : ∀ ω, f ω = (n : ℝ)⁻¹ * ∑ i : Fin n, coordScore h s (ω i)) : Measurable f := by
  have heq : f = fun ω => (n : ℝ)⁻¹ * ∑ i : Fin n, coordScore h s (ω i) := funext hf
  rw [heq]; exact measurable_empAvg n h s

private lemma empTN_eq_coordScore (n : ℕ) (hn : 0 < n) (s : StochasticClassifier X)
    (ω : Fin n → (X × Bool) × ℝ) :
    (empiricalConfusionMatrix n hn s ω).tn =
      (n : ℝ)⁻¹ * ∑ i : Fin n, coordScore (fun y p => if !y ∧ !p then 1 else 0) s (ω i) := by
  simp only [empiricalConfusionMatrix_tn]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  cases hy : (ω i).1.2 <;> by_cases h2 : (ω i).2 < s (ω i).1.1 <;> simp [coordScore, hy, h2]

private lemma empFP_eq_coordScore (n : ℕ) (hn : 0 < n) (s : StochasticClassifier X)
    (ω : Fin n → (X × Bool) × ℝ) :
    (empiricalConfusionMatrix n hn s ω).fp =
      (n : ℝ)⁻¹ * ∑ i : Fin n, coordScore (fun y p => if !y ∧ p then 1 else 0) s (ω i) := by
  simp only [empiricalConfusionMatrix_fp]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  cases hy : (ω i).1.2 <;> by_cases h2 : (ω i).2 < s (ω i).1.1 <;> simp [coordScore, hy, h2]

private lemma empFN_eq_coordScore (n : ℕ) (hn : 0 < n) (s : StochasticClassifier X)
    (ω : Fin n → (X × Bool) × ℝ) :
    (empiricalConfusionMatrix n hn s ω).fn =
      (n : ℝ)⁻¹ * ∑ i : Fin n, coordScore (fun y p => if y ∧ !p then 1 else 0) s (ω i) := by
  simp only [empiricalConfusionMatrix_fn]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  cases hy : (ω i).1.2 <;> by_cases h2 : (ω i).2 < s (ω i).1.1 <;> simp [coordScore, hy, h2]

private lemma empTP_eq_coordScore (n : ℕ) (hn : 0 < n) (s : StochasticClassifier X)
    (ω : Fin n → (X × Bool) × ℝ) :
    (empiricalConfusionMatrix n hn s ω).tp =
      (n : ℝ)⁻¹ * ∑ i : Fin n, coordScore (fun y p => if y ∧ p then 1 else 0) s (ω i) := by
  simp only [empiricalConfusionMatrix_tp]; congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  cases hy : (ω i).1.2 <;> by_cases h2 : (ω i).2 < s (ω i).1.1 <;> simp [coordScore, hy, h2]

@[fun_prop]
theorem measurable_empiricalConfusionMatrix_tn (n : ℕ) (hn : 0 < n) (s : StochasticClassifier X) :
    Measurable (fun ω => (empiricalConfusionMatrix n hn s ω).tn) :=
  measurable_empEntry n _ s (empTN_eq_coordScore n hn s)

@[fun_prop]
theorem measurable_empiricalConfusionMatrix_fp (n : ℕ) (hn : 0 < n) (s : StochasticClassifier X) :
    Measurable (fun ω => (empiricalConfusionMatrix n hn s ω).fp) :=
  measurable_empEntry n _ s (empFP_eq_coordScore n hn s)

@[fun_prop]
theorem measurable_empiricalConfusionMatrix_fn (n : ℕ) (hn : 0 < n) (s : StochasticClassifier X) :
    Measurable (fun ω => (empiricalConfusionMatrix n hn s ω).fn) :=
  measurable_empEntry n _ s (empFN_eq_coordScore n hn s)

@[fun_prop]
theorem measurable_empiricalConfusionMatrix_tp (n : ℕ) (hn : 0 < n) (s : StochasticClassifier X) :
    Measurable (fun ω => (empiricalConfusionMatrix n hn s ω).tp) :=
  measurable_empEntry n _ s (empTP_eq_coordScore n hn s)

private lemma integral_empAvg_coordScore (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY]
    (n : ℕ) (hn : 0 < n) (h : Bool → Bool → ℝ) (h01 : ∀ y p, |h y p| ≤ 1)
    (s : StochasticClassifier X) :
    ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n, coordScore h s (ω i) ∂(sampleMeasure PXY n) =
      ∫ p : X × Bool, (h p.2 true * s p.1 + h p.2 false * (1 - s p.1)) ∂PXY := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcb : ∀ q, ‖coordScore h s q‖ ≤ 1 := fun q => by
    rw [Real.norm_eq_abs]; dsimp only [coordScore]
    cases q.1.2 <;> split_ifs <;> exact h01 _ _
  have hi_int : ∀ i : Fin n,
      Integrable (fun ω : Fin n → (X × Bool) × ℝ => coordScore h s (ω i))
        (sampleMeasure PXY n) := fun i =>
    Integrable.of_bound
      ((measurable_coordScore h s).comp (measurable_pi_apply i)).aestronglyMeasurable
      1 (ae_of_all _ fun ω => hcb (ω i))
  have hterm : ∀ i : Fin n,
      ∫ ω, coordScore h s (ω i) ∂(sampleMeasure PXY n) =
        ∫ q, coordScore h s q ∂(PXY.prod uniformIcc) := fun i => by
    have hmp := measurePreserving_eval (fun _ : Fin n => PXY.prod uniformIcc) i
    rw [sampleMeasure_def]
    conv_rhs => rw [← hmp.map_eq]
    rw [integral_map (measurable_pi_apply i).aemeasurable
      (measurable_coordScore h s).aestronglyMeasurable]
  have hg_int : Integrable (coordScore h s) (PXY.prod uniformIcc) :=
    Integrable.of_bound (measurable_coordScore h s).aestronglyMeasurable 1 (ae_of_all _ hcb)
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hi_int i]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hn_pos.ne', integral_prod _ hg_int]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  have hsplit : (fun z : ℝ => coordScore h s (p, z)) =
      fun z => h p.2 true * (if z < s p.1 then (1 : ℝ) else 0) +
        h p.2 false * (if z < s p.1 then (0 : ℝ) else 1) := by
    ext z; dsimp only [coordScore]; cases p.2 <;> by_cases hz : z < s p.1 <;> simp [hz]
  have i1 : Integrable (fun z : ℝ => h p.2 true * (if z < s p.1 then (1 : ℝ) else 0)) uniformIcc :=
    Integrable.of_bound
      (measurable_const.mul (Measurable.ite measurableSet_Iio measurable_const
        measurable_const)).aestronglyMeasurable 1 (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs]; by_cases hz : z < s p.1 <;> simp [hz, h01])
  have i2 : Integrable (fun z : ℝ => h p.2 false * (if z < s p.1 then (0 : ℝ) else 1)) uniformIcc :=
    Integrable.of_bound
      (measurable_const.mul (Measurable.ite measurableSet_Iio measurable_const
        measurable_const)).aestronglyMeasurable 1 (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs]; by_cases hz : z < s p.1 <;> simp [hz, h01])
  rw [hsplit, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_indicator_lt_uniformIcc (s.mem_Icc_apply p.1),
    integral_indicator_not_lt_uniformIcc (s.mem_Icc_apply p.1)]

/-- Unbiasedness of `empiricalConfusionMatrix`: under `sampleMeasure PXY n`, the expectation of
every entry of `empiricalConfusionMatrix n hn s` equals the corresponding entry of
`confusionMatrixOf (PXY.map Prod.fst) η hη hηI s`. -/
theorem empiricalConfusionMatrix_unbiased (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hreg : PXY[(fun p : X × Bool => if p.2 then (1 : ℝ) else 0) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[PXY] fun p : X × Bool => η p.1)
    (n : ℕ) (hn : 0 < n) (s : StochasticClassifier X) :
    let C := confusionMatrixOf (PXY.map Prod.fst) η hη hηI s
    (∫ ω, (empiricalConfusionMatrix n hn s ω).tn ∂(sampleMeasure PXY n)) = C.tn ∧
    (∫ ω, (empiricalConfusionMatrix n hn s ω).fp ∂(sampleMeasure PXY n)) = C.fp ∧
    (∫ ω, (empiricalConfusionMatrix n hn s ω).fn ∂(sampleMeasure PXY n)) = C.fn ∧
    (∫ ω, (empiricalConfusionMatrix n hn s ω).tp ∂(sampleMeasure PXY n)) = C.tp := by
  obtain ⟨htn_j, hfp_j, hfn_j, htp_j⟩ := confusionMatrixOf_eq_joint PXY η hη hηI hreg s
  have hstep : ∀ (h : Bool → Bool → ℝ) (f : (Fin n → (X × Bool) × ℝ) → ℝ)
      (g : X × Bool → ℝ), (∀ y p, |h y p| ≤ 1) →
      (∀ ω, f ω = (n : ℝ)⁻¹ * ∑ i : Fin n, coordScore h s (ω i)) →
      (∀ p : X × Bool, h p.2 true * s p.1 + h p.2 false * (1 - s p.1) = g p) →
      (∫ ω, f ω ∂(sampleMeasure PXY n)) = ∫ p : X × Bool, g p ∂PXY := fun h f g h01 hf hg => by
    rw [show f = fun ω => (n : ℝ)⁻¹ * ∑ i : Fin n, coordScore h s (ω i) from funext hf,
      integral_empAvg_coordScore PXY n hn h h01 s]
    exact integral_congr_ae (ae_of_all _ hg)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [htn_j]
    exact hstep _ _ _ (fun y p => by cases y <;> cases p <;> simp)
      (empTN_eq_coordScore n hn s) (fun ⟨_, y⟩ => by cases y <;> simp)
  · rw [hfp_j]
    exact hstep _ _ _ (fun y p => by cases y <;> cases p <;> simp)
      (empFP_eq_coordScore n hn s) (fun ⟨_, y⟩ => by cases y <;> simp)
  · rw [hfn_j]
    exact hstep _ _ _ (fun y p => by cases y <;> cases p <;> simp)
      (empFN_eq_coordScore n hn s) (fun ⟨_, y⟩ => by cases y <;> simp)
  · rw [htp_j]
    exact hstep _ _ _ (fun y p => by cases y <;> cases p <;> simp)
      (empTP_eq_coordScore n hn s) (fun ⟨_, y⟩ => by cases y <;> simp)

theorem integral_empiricalPosRate (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hreg : PXY[(fun p : X × Bool => if p.2 then (1 : ℝ) else 0) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[PXY] fun p : X × Bool => η p.1)
    (n : ℕ) (hn : 0 < n) :
    ∫ ω, empiricalPosRate n hn ω ∂(sampleMeasure PXY n) =
      ∫ x, η x ∂(PXY.map Prod.fst) := by
  let s₀ : StochasticClassifier X := StochasticClassifier.const 0 ⟨le_rfl, zero_le_one⟩
  have hU := empiricalConfusionMatrix_unbiased PXY η hη hηI hreg n hn s₀
  have htp_i : Integrable (fun ω => (empiricalConfusionMatrix n hn s₀ ω).tp)
      (sampleMeasure PXY n) :=
    Integrable.of_mem_Icc 0 1 (measurable_empiricalConfusionMatrix_tp n hn s₀).aemeasurable
      (ae_of_all _ fun ω => (empiricalConfusionMatrix n hn s₀ ω).tp_mem_Icc)
  have hfn_i : Integrable (fun ω => (empiricalConfusionMatrix n hn s₀ ω).fn)
      (sampleMeasure PXY n) :=
    Integrable.of_mem_Icc 0 1 (measurable_empiricalConfusionMatrix_fn n hn s₀).aemeasurable
      (ae_of_all _ fun ω => (empiricalConfusionMatrix n hn s₀ ω).fn_mem_Icc)
  have hsum : (fun ω => empiricalPosRate n hn ω) =
      fun ω => (empiricalConfusionMatrix n hn s₀ ω).tp +
        (empiricalConfusionMatrix n hn s₀ ω).fn := by
    ext ω; exact (empiricalConfusionMatrix_tp_add_fn n hn s₀ ω).symm
  rw [hsum, integral_add htp_i hfn_i, hU.2.2.2, hU.2.2.1, confusionMatrixOf_tp_add_fn]

end EmpiricalConfusionMatrixAPI

end EmpiricalConfusionMatrix

/-! ### Stochastic Growth Function and RTC Growth Bound -/

section StochasticGrowthFunction

/-- Strict subgraph family `{{ (x, z) ∈ X × [0, 1] | z < f x } | f ∈ ℱ}` associated to a class
`ℱ` of real-valued scoring functions on `X`. -/
def stochasticSubgraphClass {X : Type*} (ℱ : Set (X → ℝ)) :
    Set (Set (X × Set.Icc (0 : ℝ) 1)) :=
  { S | ∃ f ∈ ℱ, S = { p : X × Set.Icc (0 : ℝ) 1 | (p.2 : ℝ) < f p.1 } }

theorem stochasticSubgraphClass_def {X : Type*} (ℱ : Set (X → ℝ)) :
    stochasticSubgraphClass ℱ =
      { S | ∃ f ∈ ℱ, S = { p : X × Set.Icc (0 : ℝ) 1 | (p.2 : ℝ) < f p.1 } } := by rfl

@[simp]
theorem mem_stochasticSubgraphClass_iff {X : Type*} {ℱ : Set (X → ℝ)}
    {S : Set (X × Set.Icc (0 : ℝ) 1)} :
    S ∈ stochasticSubgraphClass ℱ ↔
      ∃ f ∈ ℱ, S = { p : X × Set.Icc (0 : ℝ) 1 | (p.2 : ℝ) < f p.1 } := by rfl

/-- Stochastic growth function `Π_ℱ(n)` (`def:stochastic_growth_function`), defined via the
canonical `ProbabilityTheory.growthFunction` of `stochasticSubgraphClass ℱ`. -/
noncomputable def stochasticGrowthFunction {X : Type*} (ℱ : Set (X → ℝ)) (n : ℕ) : ℕ :=
  ProbabilityTheory.growthFunction (stochasticSubgraphClass ℱ) n

theorem stochasticGrowthFunction_def {X : Type*} (ℱ : Set (X → ℝ)) (n : ℕ) :
    stochasticGrowthFunction ℱ n =
      ProbabilityTheory.growthFunction (stochasticSubgraphClass ℱ) n := by rfl

theorem stochasticGrowthFunction_eq_sSup_prod {X : Type*} (ℱ : Set (X → ℝ)) (n : ℕ) :
    stochasticGrowthFunction ℱ n =
      sSup ((fun p : (Fin n → X) × (Fin n → Set.Icc (0 : ℝ) 1) =>
        (ProbabilityTheory.tupleTrace (stochasticSubgraphClass ℱ) (fun i => (p.1 i, p.2 i))).card)
          '' Set.univ) := by
  rw [stochasticGrowthFunction_def, ProbabilityTheory.growthFunction_def]
  congr 1; ext m; simp only [Set.mem_image, Set.mem_univ, true_and]
  exact ⟨fun ⟨q, h⟩ => ⟨(fun i => (q i).1, fun i => (q i).2), h⟩,
    fun ⟨⟨x, z⟩, h⟩ => ⟨fun i => (x i, z i), h⟩⟩

theorem stochasticGrowthFunction_mono {X : Type*} {ℱ 𝒢 : Set (X → ℝ)} (hsub : ℱ ⊆ 𝒢) (n : ℕ) :
    stochasticGrowthFunction ℱ n ≤ stochasticGrowthFunction 𝒢 n := by
  rw [stochasticGrowthFunction_def, stochasticGrowthFunction_def]
  refine ProbabilityTheory.growthFunction_mono ?_ n
  rintro S ⟨f, hf, rfl⟩; exact ⟨f, hsub hf, rfl⟩

/-- The family of RTC scoring functions `{ rtcScore p t η | p, t ∈ [0, 1] }` for a regressor `η`. -/
def rtcFamily {X : Type*} (η : X → ℝ) : Set (X → ℝ) :=
  { f | ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, f = rtcScore p t η }

theorem rtcFamily_def {X : Type*} (η : X → ℝ) :
    rtcFamily η =
      { f | ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, f = rtcScore p t η } := by rfl

@[simp]
theorem mem_rtcFamily_iff {X : Type*} {η : X → ℝ} {f : X → ℝ} :
    f ∈ rtcFamily η ↔
      ∃ p ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, f = rtcScore p t η := by rfl

/-- Upper bound `Π_{RTC(η)}(n) ≤ n + 1`
(`example:regression_thresholding_stochastic_growth_function` in `appendix.tex`), placing `z = 1`
first and ordering remaining points by `(η(x), -z)`. -/
theorem stochasticGrowthFunction_rtc_le {X : Type*} (η : X → ℝ) (n : ℕ) :
    stochasticGrowthFunction (rtcFamily η) n ≤ n + 1 := by
  rw [stochasticGrowthFunction_def, ProbabilityTheory.growthFunction_le_iff]
  intro q
  let R : Fin n → Fin n → Prop := fun i j =>
    ((q i).2 : ℝ) = 1 ∨
      (((q j).2 : ℝ) < 1 ∧
        (η (q i).1 < η (q j).1 ∨ (η (q i).1 = η (q j).1 ∧ ((q j).2 : ℝ) ≤ ((q i).2 : ℝ))))
  have hR_total : ∀ i j : Fin n, R i j ∨ R j i := fun i j => by
    by_cases hi1 : ((q i).2 : ℝ) = 1
    · exact Or.inl (Or.inl hi1)
    · by_cases hj1 : ((q j).2 : ℝ) = 1
      · exact Or.inr (Or.inl hj1)
      · have hilt : ((q i).2 : ℝ) < 1 := lt_of_le_of_ne (q i).2.2.2 hi1
        have hjlt : ((q j).2 : ℝ) < 1 := lt_of_le_of_ne (q j).2.2.2 hj1
        rcases lt_trichotomy (η (q i).1) (η (q j).1) with hlt | heq | hgt
        · exact Or.inl (Or.inr ⟨hjlt, Or.inl hlt⟩)
        · rcases le_total ((q j).2 : ℝ) ((q i).2 : ℝ) with hle | hle
          · exact Or.inl (Or.inr ⟨hjlt, Or.inr ⟨heq, hle⟩⟩)
          · exact Or.inr (Or.inr ⟨hilt, Or.inr ⟨heq.symm, hle⟩⟩)
        · exact Or.inr (Or.inr ⟨hilt, Or.inl hgt⟩)
  have hR_up : ∀ s ∈ ProbabilityTheory.tupleTrace (stochasticSubgraphClass (rtcFamily η)) q,
      ∀ i j : Fin n, R i j → i ∈ s → j ∈ s := by
    intro s hs i j hR hi
    obtain ⟨S, ⟨f, ⟨p, hp, t, _, rfl⟩, rfl⟩, hS⟩ := ProbabilityTheory.mem_tupleTrace_iff.mp hs
    have hi_lt : ((q i).2 : ℝ) < rtcScore p t η (q i).1 := (hS i).mp hi
    have hi_lt_one : ((q i).2 : ℝ) < 1 := lt_of_lt_of_le hi_lt (rtcScore_mem_Icc hp t η (q i).1).2
    rcases hR with hi1 | ⟨hj_lt_one, hη_lt | ⟨hη_eq, hz_le⟩⟩
    · exact absurd hi1 hi_lt_one.ne
    · have ht_le : t ≤ η (q i).1 := by
        by_contra hlt
        have hzero : rtcScore p t η (q i).1 = 0 := rtcScore_of_lt (lt_of_not_ge hlt)
        linarith [(q i).2.2.1]
      exact (hS j).mpr (by simpa [rtcScore_of_gt (lt_of_le_of_lt ht_le hη_lt)] using hj_lt_one)
    · have hf_eq : rtcScore p t η (q j).1 = rtcScore p t η (q i).1 := by
        simp [rtcScore_def, hη_eq]
      exact (hS j).mpr (lt_of_le_of_lt hz_le (hf_eq ▸ hi_lt))
  have hinj : Set.InjOn Finset.card
      (ProbabilityTheory.tupleTrace (stochasticSubgraphClass (rtcFamily η)) q :
        Set (Finset (Fin n))) := by
    intro s₁ hs₁ s₂ hs₂ hcard
    have hchain : s₁ ⊆ s₂ ∨ s₂ ⊆ s₁ := by
      by_contra hnot; push Not at hnot
      obtain ⟨i, hi1, hi2⟩ := Finset.not_subset.mp hnot.1
      obtain ⟨j, hj2, hj1⟩ := Finset.not_subset.mp hnot.2
      rcases hR_total i j with hR | hR
      · exact hj1 (hR_up s₁ hs₁ i j hR hi1)
      · exact hi2 (hR_up s₂ hs₂ j i hR hj2)
    rcases hchain with hsub | hsub
    · exact Finset.eq_of_subset_of_card_le hsub hcard.ge
    · exact (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
  have hmaps : (ProbabilityTheory.tupleTrace (stochasticSubgraphClass (rtcFamily η)) q).image
      Finset.card ⊆ Finset.range (n + 1) := by
    intro m hm; obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using s.card_le_univ))
  calc
    (ProbabilityTheory.tupleTrace (stochasticSubgraphClass (rtcFamily η)) q).card
        = ((ProbabilityTheory.tupleTrace (stochasticSubgraphClass (rtcFamily η)) q).image
            Finset.card).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (n + 1)).card := Finset.card_le_card hmaps
    _ = n + 1 := Finset.card_range (n + 1)

/-- Exact stochastic growth function `Π_{RTC(η)}(n) = n + 1` for any nonempty covariate space `X`
and `[0, 1]`-valued regressor `η` (`example:regression_thresholding_stochastic_growth_function`). -/
theorem stochasticGrowthFunction_rtc_eq {X : Type*} [Nonempty X] {η : X → ℝ}
    (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    stochasticGrowthFunction (rtcFamily η) n = n + 1 := by
  refine le_antisymm (stochasticGrowthFunction_rtc_le η n) ?_
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hden_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let q : Fin n → X × Set.Icc (0 : ℝ) 1 := fun i =>
    (x₀, ⟨(i.val : ℝ) / ((n : ℝ) + 1), div_nonneg (Nat.cast_nonneg _) hden_pos.le,
      (div_le_one hden_pos).mpr (by
        have hi : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
        linarith)⟩)
  let seg : Fin (n + 1) → Finset (Fin n) := fun k =>
    Finset.univ.filter fun i : Fin n => i.val < k.val
  have hmem : ∀ k : Fin (n + 1),
      seg k ∈ ProbabilityTheory.tupleTrace (stochasticSubgraphClass (rtcFamily η)) q := fun k => by
    let p_k : ℝ := (k.val : ℝ) / ((n : ℝ) + 1)
    have hp_k : p_k ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hden_pos.le,
        (div_le_one hden_pos).mpr (by
          have hk : (k.val : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
          linarith)⟩
    refine ProbabilityTheory.mem_tupleTrace_iff.mpr
      ⟨{ r : X × Set.Icc (0 : ℝ) 1 | (r.2 : ℝ) < rtcScore p_k (η x₀) η r.1 },
        ⟨rtcScore p_k (η x₀) η, ⟨p_k, hp_k, η x₀, hηI x₀, rfl⟩, rfl⟩, fun i => ?_⟩
    simp only [seg, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, q,
      rtcScore_of_eq rfl, p_k]
    rw [div_lt_div_iff_of_pos_right hden_pos]
    exact_mod_cast Iff.rfl
  have hinj : Function.Injective seg := fun k₁ k₂ heq => by
    have hcard : ∀ k : Fin (n + 1), (seg k).card = k.val := fun k => by
      have hmap : seg k = (Finset.range k.val).attach.map
          ⟨fun j => ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) (Nat.lt_succ_iff.mp k.isLt)⟩,
            fun _ _ h => Subtype.ext (Fin.mk.inj h)⟩ := by
        ext i; simp only [seg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach]
        exact ⟨fun hi => ⟨⟨i.val, Finset.mem_range.mpr hi⟩, rfl⟩,
          fun ⟨j, hj⟩ => hj ▸ Finset.mem_range.mp j.2⟩
      rw [hmap, Finset.card_map, Finset.card_attach, Finset.card_range]
    exact Fin.ext (by rw [← hcard k₁, ← hcard k₂, heq])
  have hsub : Finset.univ.map ⟨seg, hinj⟩ ⊆
      ProbabilityTheory.tupleTrace (stochasticSubgraphClass (rtcFamily η)) q := by
    intro s hs; obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hs; exact hmem k
  exact (by simpa using Finset.card_le_card hsub : n + 1 ≤ _).trans
    (ProbabilityTheory.card_tupleTrace_le_growthFunction (stochasticSubgraphClass (rtcFamily η)) q)

end StochasticGrowthFunction

/-! ### Symmetrization Erratum Counterexample and Sharp Repair -/

section Symmetrization

/-- Counterexample to the unconditional symmetrization lemma (`lemma:symmetrization` in
`appendix.tex`): for `X ~ Bernoulli(3/4)`, the singleton class `{f}` with `f(b) = 1{b = true}`,
and `ε = 1/8`, `P[f(X) - E f(X) > 1/8] = 3/4 > 3/8 = 2 * P[f(X) - f(X') > 1/16]`. -/
theorem symmetrization_counterexample :
    let μ : Measure Bool :=
      ProbabilityTheory.bernoulliMeasure (true : Bool) false ⟨3 / 4, by norm_num⟩
    let f : Bool → ℝ := fun b => if b then 1 else 0
    let ε : ℝ := 1 / 8
    IsProbabilityMeasure μ ∧ Measurable f ∧ Integrable f μ ∧ 0 < ε ∧
      2 * (μ.prod μ).real { p : Bool × Bool | ∃ g ∈ ({f} : Set (Bool → ℝ)), ε / 2 < g p.1 - g p.2 }
        < μ.real { x : Bool | ∃ g ∈ ({f} : Set (Bool → ℝ)), ε < g x - ∫ y, g y ∂μ } := by
  let p : unitInterval := ⟨3 / 4, by norm_num⟩
  let μ : Measure Bool := ProbabilityTheory.bernoulliMeasure (true : Bool) false p
  let f : Bool → ℝ := fun b => if b then 1 else 0
  let ε : ℝ := 1 / 8
  have hint : ∫ y, f y ∂μ = 3 / 4 := by
    dsimp only [μ, f]
    rw [ProbabilityTheory.integral_bernoulliMeasure]
    simp [p]
  have htrue : μ.real {true} = 3 / 4 := by
    have h := ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem p
      (measurableSet_singleton true) (by simp : (true : Bool) ∈ ({true} : Set Bool))
      (by simp : (false : Bool) ∉ ({true} : Set Bool))
    exact h
  have hfalse : μ.real {false} = 1 / 4 := by
    have h := ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem p
      (measurableSet_singleton false) (by simp : (true : Bool) ∉ ({false} : Set Bool))
      (by simp : (false : Bool) ∈ ({false} : Set Bool))
    change μ.real {false} = 1 - (3 / 4 : ℝ) at h
    linarith
  have hset1 : { x : Bool | ∃ g ∈ ({f} : Set (Bool → ℝ)), ε < g x - ∫ y, g y ∂μ } = {true} := by
    ext x; cases x <;> simp [f, ε, hint] <;> norm_num
  have hset2 : { q : Bool × Bool | ∃ g ∈ ({f} : Set (Bool → ℝ)), ε / 2 < g q.1 - g q.2 } =
      ({true} : Set Bool) ×ˢ ({false} : Set Bool) := by
    ext ⟨x, y⟩; cases x <;> cases y <;> simp [f, ε] <;> norm_num
  have hprod : (μ.prod μ).real (({true} : Set Bool) ×ˢ ({false} : Set Bool)) = 3 / 16 := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
    change μ.real {true} * μ.real {false} = 3 / 16
    rw [htrue, hfalse]; norm_num
  refine ⟨inferInstance, Measurable.of_discrete, Integrable.of_finite, by norm_num, ?_⟩
  change 2 * (μ.prod μ).real { q : Bool × Bool |
      ∃ g ∈ ({f} : Set (Bool → ℝ)), ε / 2 < g q.1 - g q.2 } <
    μ.real { x : Bool | ∃ g ∈ ({f} : Set (Bool → ℝ)), ε < g x - ∫ y, g y ∂μ }
  rw [hset1, hset2, htrue, hprod]
  norm_num

/-- Sharp quantile-conditioned symmetrization lemma (repair of `lemma:symmetrization` in
`appendix.tex`, matching Bousquet 2003 Lemma 2): for a countable family `ℱ` of measurable functions
on a probability space `(Ω, μ)`, if `μ.real {x' | f x' - ∫ y, f y ∂μ ≤ ε / 2} ≥ 1 / 2` for every
`f ∈ ℱ`, then `μ.real {x | ∃ f ∈ ℱ, ε < f x - ∫ y, f y ∂μ} ≤
2 * (μ.prod μ).real {p | ∃ f ∈ ℱ, ε / 2 < f p.1 - f p.2}`. -/
theorem symmetrization_of_quantile {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ℱ : Set (Ω → ℝ)} (hcount : ℱ.Countable)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {ε : ℝ}
    (hquant : ∀ f ∈ ℱ, (1 / 2 : ℝ) ≤ μ.real { x' | f x' - ∫ y, f y ∂μ ≤ ε / 2 }) :
    μ.real { x | ∃ f ∈ ℱ, ε < f x - ∫ y, f y ∂μ } ≤
      2 * (μ.prod μ).real { p : Ω × Ω | ∃ f ∈ ℱ, ε / 2 < f p.1 - f p.2 } := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨g, hg⟩ := hcount.exists_eq_range hne
  have hg_mem : ∀ k : ℕ, g k ∈ ℱ := fun k => hg ▸ Set.mem_range_self k
  let E : ℕ → Set Ω := fun k => { x | ε < g k x - ∫ y, g k y ∂μ }
  let B : ℕ → Set Ω := fun k => { x' | g k x' - ∫ y, g k y ∂μ ≤ ε / 2 }
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k =>
    ((hmeas _ (hg_mem k)).sub measurable_const) measurableSet_Ioi
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k =>
    ((hmeas _ (hg_mem k)).sub measurable_const) measurableSet_Iic
  have hD_meas : ∀ k, MeasurableSet (disjointed E k) := MeasurableSet.disjointed hE_meas
  have h_union_E : (⋃ k : ℕ, disjointed E k) = { x | ∃ f ∈ ℱ, ε < f x - ∫ y, f y ∂μ } := by
    rw [iUnion_disjointed]; ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E]
    exact ⟨fun ⟨k, hk⟩ => ⟨g k, hg_mem k, hk⟩,
      fun ⟨f, hf, hlt⟩ => by rw [hg] at hf; obtain ⟨k, rfl⟩ := hf; exact ⟨k, hlt⟩⟩
  have h_sub : (⋃ k : ℕ, disjointed E k ×ˢ B k) ⊆
      { p : Ω × Ω | ∃ f ∈ ℱ, ε / 2 < f p.1 - f p.2 } := by
    intro p hp; obtain ⟨k, hpk⟩ := Set.mem_iUnion.mp hp
    have h1 : ε < g k p.1 - ∫ y, g k y ∂μ := disjointed_subset E k hpk.1
    have h2 : g k p.2 - ∫ y, g k y ∂μ ≤ ε / 2 := hpk.2
    exact ⟨g k, hg_mem k, by linarith⟩
  have h_disj : Pairwise (Disjoint on fun k : ℕ => disjointed E k ×ˢ B k) := fun i j hij =>
    Set.disjoint_left.mpr fun _ hi hj =>
      Set.disjoint_left.mp (disjoint_disjointed (f := E) hij) hi.1 hj.1
  have h_half : ∀ k : ℕ, ENNReal.ofReal (1 / 2) ≤ μ (B k) := fun k => by
    have hq := hquant (g k) (hg_mem k); rw [measureReal_def] at hq
    exact (ENNReal.ofReal_le_ofReal hq).trans (ENNReal.ofReal_toReal (measure_ne_top μ _)).le
  have h_enn : ENNReal.ofReal (1 / 2) * μ { x | ∃ f ∈ ℱ, ε < f x - ∫ y, f y ∂μ } ≤
      (μ.prod μ) { p : Ω × Ω | ∃ f ∈ ℱ, ε / 2 < f p.1 - f p.2 } := by
    calc
      ENNReal.ofReal (1 / 2) * μ { x | ∃ f ∈ ℱ, ε < f x - ∫ y, f y ∂μ }
          = ENNReal.ofReal (1 / 2) * ∑' k : ℕ, μ (disjointed E k) := by
            rw [← h_union_E, measure_iUnion (disjoint_disjointed (f := E)) hD_meas]
      _ = ∑' k : ℕ, μ (disjointed E k) * ENNReal.ofReal (1 / 2) := by
            rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ => mul_comm _ _
      _ ≤ ∑' k : ℕ, μ (disjointed E k) * μ (B k) :=
            tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (h_half k) zero_le)
      _ = (μ.prod μ) (⋃ k : ℕ, disjointed E k ×ˢ B k) := by
            rw [measure_iUnion h_disj fun k => (hD_meas k).prod (hB_meas k)]
            exact tsum_congr fun k => (Measure.prod_prod _ _).symm
      _ ≤ (μ.prod μ) { p : Ω × Ω | ∃ f ∈ ℱ, ε / 2 < f p.1 - f p.2 } := measure_mono h_sub
  have h_real := ENNReal.toReal_mono (measure_ne_top (μ.prod μ) _) h_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h_real
  change (1 / 2 : ℝ) * μ.real _ ≤ (μ.prod μ).real _ at h_real
  linarith

/-- Variance-based Chebyshev corollary of `symmetrization_of_quantile`: if every `f ∈ ℱ` has
`MemLp f 2 μ` and `Var[f; μ] ≤ ε ^ 2 / 8` (for `0 < ε`), then symmetrization holds. -/
theorem symmetrization_of_variance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ℱ : Set (Ω → ℝ)} (hcount : ℱ.Countable)
    (hmeas : ∀ f ∈ ℱ, Measurable f) (hlp : ∀ f ∈ ℱ, MemLp f 2 μ) {ε : ℝ} (hε : 0 < ε)
    (hvar : ∀ f ∈ ℱ, Var[f; μ] ≤ ε ^ 2 / 8) :
    μ.real { x | ∃ f ∈ ℱ, ε < f x - ∫ y, f y ∂μ } ≤
      2 * (μ.prod μ).real { p : Ω × Ω | ∃ f ∈ ℱ, ε / 2 < f p.1 - f p.2 } := by
  refine symmetrization_of_quantile μ hcount hmeas fun f hf => ?_
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq (hlp f hf) (half_pos hε)
  have hsub : { x' | ¬ (f x' - ∫ y, f y ∂μ ≤ ε / 2) } ⊆
      { x' | ε / 2 ≤ |f x' - ∫ y, f y ∂μ| } := fun x' hx' => by
    simp only [Set.mem_ofPred_eq, not_le] at hx' ⊢
    exact hx'.le.trans (le_abs_self _)
  have hcompl_meas : MeasurableSet { x' | f x' - ∫ y, f y ∂μ ≤ ε / 2 } :=
    ((hmeas f hf).sub measurable_const) measurableSet_Iic
  have htail_enn : μ { x' | f x' - ∫ y, f y ∂μ ≤ ε / 2 }ᶜ ≤
      ENNReal.ofReal (Var[f; μ] / (ε / 2) ^ 2) :=
    (measure_mono hsub).trans (by simpa [Real.dist_eq] using hcheb)
  have htail : μ.real { x' | f x' - ∫ y, f y ∂μ ≤ ε / 2 }ᶜ ≤ 1 / 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail_enn
    rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg f μ) (sq_nonneg _))] at h1
    have h2 : Var[f; μ] / (ε / 2) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith [hvar f hf]
    exact h1.trans h2
  rw [measureReal_compl hcompl_meas, probReal_univ] at htail
  linarith

end Symmetrization

/-! ### Generalized Estimation Error Bound -/

section GeneralizedEstimationError

private lemma rademacher_mgf_le {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, |d i| ≤ 1) (t : ℝ) :
    (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ *
        ∑ σ : Fin n → ℤˣ, Real.exp (t * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * d i) ≤
      Real.exp ((n : ℝ) * t ^ 2 / 2) := by
  have hcosh :
      (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ *
          ∑ σ : Fin n → ℤˣ, Real.exp (t * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * d i) =
        ∏ i : Fin n, Real.cosh (t * d i) := by
    have hexp : ∀ σ : Fin n → ℤˣ,
        Real.exp (t * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * d i) =
          ∏ i : Fin n, Real.exp (t * (((σ i : ℤ) : ℝ) * d i)) := fun σ => by
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hexp]
    have hsum_prod :
        (∑ σ : Fin n → ℤˣ, ∏ i : Fin n, Real.exp (t * (((σ i : ℤ) : ℝ) * d i))) =
          ∏ i : Fin n, ∑ u : ℤˣ, Real.exp (t * (((u : ℤ) : ℝ) * d i)) := by
      simpa only [Fintype.piFinset_univ] using
        (Finset.prod_univ_sum (t := fun _ : Fin n => (Finset.univ : Finset ℤˣ))
          (f := fun i (u : ℤˣ) => Real.exp (t * (((u : ℤ) : ℝ) * d i)))).symm
    have hcard : (Fintype.card (Fin n → ℤˣ) : ℝ) = ∏ _i : Fin n, (2 : ℝ) := by
      simp [Fintype.card_units_int]
    rw [hsum_prod, hcard, inv_eq_one_div, div_eq_mul_inv, one_mul, mul_comm, ← div_eq_mul_inv,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide),
      Real.cosh_eq]
    simp [neg_mul, mul_neg]
  rw [hcosh]
  have h1 : ∏ i : Fin n, Real.cosh (t * d i) ≤ ∏ _i : Fin n, Real.exp (t ^ 2 / 2) := by
    refine Finset.prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le) fun i _ => ?_
    refine (Real.cosh_le_exp_half_sq (t * d i)).trans (Real.exp_le_exp.mpr ?_)
    have hsq : (d i) ^ 2 ≤ 1 := by
      have hmul := mul_self_le_mul_self (abs_nonneg (d i)) (hd i)
      nlinarith [sq_abs (d i)]
    nlinarith [sq_nonneg t]
  refine h1.trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  congr 1; ring

private lemma rademacher_tail_le {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ) (hd : ∀ i, |d i| ≤ 1)
    {u : ℝ} (hu : 0 ≤ u) :
    (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ *
        ∑ σ : Fin n → ℤˣ,
          (if u < (n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * d i then (1 : ℝ) else 0) ≤
      Real.exp (-(n : ℝ) * u ^ 2 / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpt : ∀ σ : Fin n → ℤˣ,
      (if u < (n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * d i then (1 : ℝ) else 0) ≤
        Real.exp (-u * (n : ℝ) * u) *
          Real.exp (u * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * d i) := fun σ => by
    split_ifs with hlt
    · rw [← Real.exp_add]
      have hsum : (n : ℝ) * u < ∑ i : Fin n, ((σ i : ℤ) : ℝ) * d i := by
        rwa [lt_inv_mul_iff₀ hn_pos] at hlt
      exact Real.one_le_exp (by nlinarith)
    · exact mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  calc
    (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ *
        ∑ σ : Fin n → ℤˣ,
          (if u < (n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * d i then (1 : ℝ) else 0)
        ≤ (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ *
            ∑ σ : Fin n → ℤˣ,
              Real.exp (-u * (n : ℝ) * u) *
                Real.exp (u * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * d i) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hpt σ) (by positivity)
    _ = Real.exp (-u * (n : ℝ) * u) *
          ((Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ *
            ∑ σ : Fin n → ℤˣ, Real.exp (u * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * d i)) := by
          rw [← Finset.mul_sum]; ring
    _ ≤ Real.exp (-u * (n : ℝ) * u) * Real.exp ((n : ℝ) * u ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (rademacher_mgf_le d hd u) (Real.exp_nonneg _)
    _ = Real.exp (-(n : ℝ) * u ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring

private lemma measurePreserving_swapSign {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (n : ℕ) (σ : Fin n → ℤˣ) :
    MeasurePreserving
      (fun p : (Fin n → α) × (Fin n → α) =>
        (fun i => if σ i = 1 then p.1 i else p.2 i,
         fun i => if σ i = 1 then p.2 i else p.1 i))
      ((Measure.pi fun _ : Fin n => ν).prod (Measure.pi fun _ : Fin n => ν))
      ((Measure.pi fun _ : Fin n => ν).prod (Measure.pi fun _ : Fin n => ν)) := by
  let eL : { x : Fin n ⊕ Fin n // x.isLeft } ≃ Fin n :=
    { toFun := fun x => match x with | ⟨Sum.inl i, _⟩ => i
      invFun := fun i => ⟨Sum.inl i, rfl⟩
      left_inv := fun ⟨x, hx⟩ => by cases x with | inl i => rfl | inr i => simp at hx
      right_inv := fun _ => rfl }
  let eR : { x : Fin n ⊕ Fin n // ¬x.isLeft } ≃ Fin n :=
    { toFun := fun x => match x with | ⟨Sum.inr i, _⟩ => i
      invFun := fun i => ⟨Sum.inr i, by simp⟩
      left_inv := fun ⟨x, hx⟩ => by cases x with | inl i => simp at hx | inr i => rfl
      right_inv := fun _ => rfl }
  let Φ : (Fin n ⊕ Fin n → α) ≃ᵐ (Fin n → α) × (Fin n → α) :=
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ⊕ Fin n => α)
      (fun x : Fin n ⊕ Fin n => x.isLeft)).trans
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin n => α) eL).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n => α) eR))
  have hΦ : MeasurePreserving Φ (Measure.pi fun _ : Fin n ⊕ Fin n => ν)
      ((Measure.pi fun _ : Fin n => ν).prod (Measure.pi fun _ : Fin n => ν)) :=
    ((measurePreserving_piCongrLeft (fun _ : Fin n => ν) eL).prod
      (measurePreserving_piCongrLeft (fun _ : Fin n => ν) eR)).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ⊕ Fin n => ν)
        (fun x : Fin n ⊕ Fin n => x.isLeft))
  let perm : (Fin n ⊕ Fin n) ≃ (Fin n ⊕ Fin n) :=
    { toFun := fun x => match x with
        | Sum.inl i => if σ i = 1 then Sum.inl i else Sum.inr i
        | Sum.inr i => if σ i = 1 then Sum.inr i else Sum.inl i
      invFun := fun x => match x with
        | Sum.inl i => if σ i = 1 then Sum.inl i else Sum.inr i
        | Sum.inr i => if σ i = 1 then Sum.inr i else Sum.inl i
      left_inv := fun x => by cases x with
        | inl i => by_cases h : σ i = 1 <;> simp [h]
        | inr i => by_cases h : σ i = 1 <;> simp [h]
      right_inv := fun x => by cases x with
        | inl i => by_cases h : σ i = 1 <;> simp [h]
        | inr i => by_cases h : σ i = 1 <;> simp [h] }
  have hP := measurePreserving_piCongrLeft (fun _ : Fin n ⊕ Fin n => ν) perm
  have hΦ_l : ∀ (f : Fin n ⊕ Fin n → α) (i : Fin n), (Φ f).1 i = f (Sum.inl i) := fun _ _ => rfl
  have hΦ_r : ∀ (f : Fin n ⊕ Fin n → α) (i : Fin n), (Φ f).2 i = f (Sum.inr i) := fun _ _ => rfl
  have hΦs_l : ∀ (p : (Fin n → α) × (Fin n → α)) (i : Fin n),
      Φ.symm p (Sum.inl i) = p.1 i := fun p i => by
    rw [← hΦ_l (Φ.symm p) i, Φ.apply_symm_apply]
  have hΦs_r : ∀ (p : (Fin n → α) × (Fin n → α)) (i : Fin n),
      Φ.symm p (Sum.inr i) = p.2 i := fun p i => by
    rw [← hΦ_r (Φ.symm p) i, Φ.apply_symm_apply]
  have hfn : (Φ ∘ MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n => α) perm ∘ Φ.symm) =
      fun p : (Fin n → α) × (Fin n → α) =>
        (fun i => if σ i = 1 then p.1 i else p.2 i,
         fun i => if σ i = 1 then p.2 i else p.1 i) := by
    funext p; ext i
    · change (Φ (MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n => α) perm (Φ.symm p))).1 i = _
      rw [hΦ_l]
      simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft',
        eq_rec_constant]
      by_cases hσ : σ i = 1 <;> simp [perm, hσ, hΦs_l, hΦs_r]
    · change (Φ (MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin n => α) perm (Φ.symm p))).2 i = _
      rw [hΦ_r]
      simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft',
        eq_rec_constant]
      by_cases hσ : σ i = 1 <;> simp [perm, hσ, hΦs_l, hΦs_r]
  rw [← hfn]
  exact (hΦ.comp hP).comp hΦ.symm

private lemma one_sided_estimation_bound {X : Type*} [MeasurableSpace X]
    (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY]
    {ℱ : Set (StochasticClassifier X)} (hcount : ℱ.Countable)
    (n : ℕ) (hn : 0 < n) (h : Bool → Bool → ℝ)
    (hosc : ∀ a b c d, |h a b - h c d| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) (hnε : 2 ≤ (n : ℝ) * ε ^ 2) :
    let G : StochasticClassifier X → (Fin n → (X × Bool) × ℝ) → ℝ :=
      fun s ω => (n : ℝ)⁻¹ * ∑ i : Fin n, coordScore h s (ω i)
    (sampleMeasure PXY n).real
        { ω | ∃ s ∈ ℱ, ε < G s ω - ∫ ω', G s ω' ∂(sampleMeasure PXY n) } ≤
      2 * (stochasticGrowthFunction ((fun s : StochasticClassifier X => (s : X → ℝ)) '' ℱ)
        (2 * n) : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
  intro G
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let P_n := sampleMeasure PXY n
  have hG_bd : ∀ s : StochasticClassifier X, HasBoundedDifferences (G s) (fun _ : Fin n => 1 / n) :=
    fun s => by
      have hsum_bd : HasBoundedDifferences
          (fun ω : Fin n → (X × Bool) × ℝ => ∑ i : Fin n, coordScore h s (ω i))
          (fun _ : Fin n => (1 : ℝ)) :=
        ProbabilityTheory.hasBoundedDifferences_sum_coord fun _ q q' => by
          dsimp only [coordScore]; cases q.1.2 <;> cases q'.1.2 <;> split_ifs <;> exact hosc _ _ _ _
      simpa only [G, one_div, abs_inv, abs_of_pos hn_pos, mul_one] using
        hsum_bd.const_mul (n : ℝ)⁻¹
  have hsym := symmetrization_of_variance P_n (hcount.image G)
    (by rintro _ ⟨s, _, rfl⟩; exact measurable_empAvg n h s)
    (by rintro _ ⟨s, _, rfl⟩; rw [show P_n = Measure.pi _ from rfl]
        exact (hG_bd s).memLp _ (measurable_empAvg n h s) 2)
    hε (by
      rintro _ ⟨s, _, rfl⟩
      rw [show P_n = Measure.pi _ from rfl]
      refine ((hG_bd s).variance_le _ (measurable_empAvg n h s)).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1 : (1 / 4 : ℝ) * ((n : ℝ) * (1 / (n : ℝ)) ^ 2) = 1 / (4 * (n : ℝ)) := by
        field_simp [hn_pos.ne']
      rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith)
  have hLHS : { ω | ∃ f ∈ G '' ℱ, ε < f ω - ∫ ω', f ω' ∂P_n } =
      { ω | ∃ s ∈ ℱ, ε < G s ω - ∫ ω', G s ω' ∂P_n } := by ext ω; simp
  have hRHS : { p : (Fin n → (X × Bool) × ℝ) × (Fin n → (X × Bool) × ℝ) |
        ∃ f ∈ G '' ℱ, ε / 2 < f p.1 - f p.2 } =
      { p | ∃ s ∈ ℱ, ε / 2 < G s p.1 - G s p.2 } := by ext p; simp
  rw [hLHS, hRHS] at hsym
  refine hsym.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  let E_sign : (Fin n → ℤˣ) → Set ((Fin n → (X × Bool) × ℝ) × (Fin n → (X × Bool) × ℝ)) :=
    fun σ => { p | ∃ s ∈ ℱ, ε / 2 < (n : ℝ)⁻¹ * ∑ i : Fin n,
      ((σ i : ℤ) : ℝ) * (coordScore h s (p.1 i) - coordScore h s (p.2 i)) }
  have hE_meas : ∀ σ, MeasurableSet (E_sign σ) := fun σ => by
    rw [show E_sign σ = ⋃ s ∈ ℱ,
      { p : (Fin n → (X × Bool) × ℝ) × (Fin n → (X × Bool) × ℝ) |
        ε / 2 < (n : ℝ)⁻¹ * ∑ i : Fin n,
          ((σ i : ℤ) : ℝ) * (coordScore h s (p.1 i) - coordScore h s (p.2 i)) } by
      ext p; simp [E_sign]]
    refine MeasurableSet.biUnion hcount fun s _ => ?_
    exact (measurable_const.mul (Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (((measurable_coordScore h s).comp
        ((measurable_pi_apply i).comp measurable_fst)).sub
        ((measurable_coordScore h s).comp
          ((measurable_pi_apply i).comp measurable_snd))))) measurableSet_Ioi
  have hinv : ∀ σ : Fin n → ℤˣ,
      (P_n.prod P_n).real { p | ∃ s ∈ ℱ, ε / 2 < G s p.1 - G s p.2 } =
        (P_n.prod P_n).real (E_sign σ) := fun σ => by
    have hmp := measurePreserving_swapSign (PXY.prod uniformIcc) n σ
    have hpre : (fun p : (Fin n → (X × Bool) × ℝ) × (Fin n → (X × Bool) × ℝ) =>
        (fun i => if σ i = 1 then p.1 i else p.2 i,
         fun i => if σ i = 1 then p.2 i else p.1 i)) ⁻¹'
        { p | ∃ s ∈ ℱ, ε / 2 < G s p.1 - G s p.2 } = E_sign σ := by
      ext ⟨ω, ω'⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E_sign, G]
      refine exists_congr fun s => and_congr_right fun _ => ?_
      have hsum :
          (n : ℝ)⁻¹ * ∑ i : Fin n, coordScore h s (if σ i = 1 then ω i else ω' i) -
            (n : ℝ)⁻¹ * ∑ i : Fin n, coordScore h s (if σ i = 1 then ω' i else ω i) =
          (n : ℝ)⁻¹ * ∑ i : Fin n,
            ((σ i : ℤ) : ℝ) * (coordScore h s (ω i) - coordScore h s (ω' i)) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rcases Int.units_eq_one_or (σ i) with h1 | h1 <;> simp [h1]
      rw [hsum]
    have hmeas0 : MeasurableSet { p : (Fin n → (X × Bool) × ℝ) × (Fin n → (X × Bool) × ℝ) |
        ∃ s ∈ ℱ, ε / 2 < G s p.1 - G s p.2 } := by
      have heq : { p : (Fin n → (X × Bool) × ℝ) × (Fin n → (X × Bool) × ℝ) |
          ∃ s ∈ ℱ, ε / 2 < G s p.1 - G s p.2 } = E_sign (fun _ => 1) := by
        ext ⟨ω, ω'⟩; simp [E_sign, G, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [heq]; exact hE_meas _
    rw [← hpre]
    exact (hmp.measureReal_preimage hmeas0.nullMeasurableSet).symm
  have havg : (P_n.prod P_n).real { p | ∃ s ∈ ℱ, ε / 2 < G s p.1 - G s p.2 } =
      ∫ p, (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ *
          ∑ σ : Fin n → ℤˣ, (E_sign σ).indicator (fun _ => (1 : ℝ)) p
        ∂(P_n.prod P_n) := by
    have h1 : (P_n.prod P_n).real { p | ∃ s ∈ ℱ, ε / 2 < G s p.1 - G s p.2 } =
        (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ *
          ∑ σ : Fin n → ℤˣ, (P_n.prod P_n).real (E_sign σ) := by
      simp_rw [← hinv]; simp
    rw [h1, integral_const_mul, integral_finsetSum]
    · congr 1; exact Finset.sum_congr rfl fun σ _ => (integral_indicator_one (hE_meas σ)).symm
    · exact fun σ _ => (integrable_const (1 : ℝ)).indicator (hE_meas σ)
  rw [havg]
  have hae_Z : ∀ᵐ p ∂(P_n.prod P_n),
      (∀ i : Fin n, (p.1 i).2 ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i : Fin n, (p.2 i).2 ∈ Set.Icc (0 : ℝ) 1) := by
    have hs : ∀ᵐ ω ∂P_n, ∀ i : Fin n, (ω i).2 ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_all_iff]; intro i
      have hmp_e := measurePreserving_eval (fun _ : Fin n => PXY.prod uniformIcc) i
      exact hmp_e.quasiMeasurePreserving.ae
        (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd uniformIcc_ae_mem_Icc)
    exact (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hs).and
      (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hs)
  have hint_lhs : Integrable (fun p => (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ *
      ∑ σ : Fin n → ℤˣ, (E_sign σ).indicator (fun _ => (1 : ℝ)) p) (P_n.prod P_n) :=
    (integrable_finsetSum _ fun σ _ => (integrable_const (1 : ℝ)).indicator (hE_meas σ)).const_mul _
  refine (integral_mono_ae hint_lhs
    (integrable_const ((stochasticGrowthFunction
      ((fun s : StochasticClassifier X => (s : X → ℝ)) '' ℱ) (2 * n) : ℝ) *
        Real.exp (-(n : ℝ) * ε ^ 2 / 8))) ?_).trans_eq (by simp)
  filter_upwards [hae_Z] with ⟨ω, ω'⟩ ⟨hZ1, hZ2⟩
  let q : Fin (2 * n) → X × Set.Icc (0 : ℝ) 1 := fun k =>
    if hk : k.val < n then ((ω ⟨k.val, hk⟩).1.1, ⟨(ω ⟨k.val, hk⟩).2, hZ1 ⟨k.val, hk⟩⟩)
    else ((ω' ⟨k.val - n, by omega⟩).1.1, ⟨(ω' ⟨k.val - n, by omega⟩).2, hZ2 ⟨k.val - n, by omega⟩⟩)
  let 𝒯 := ProbabilityTheory.tupleTrace
    (stochasticSubgraphClass ((fun s : StochasticClassifier X => (s : X → ℝ)) '' ℱ)) q
  let dOf : Finset (Fin (2 * n)) → Fin n → ℝ := fun T i =>
    h (ω i).1.2 (decide (⟨i.val, by omega⟩ ∈ T)) -
      h (ω' i).1.2 (decide (⟨i.val + n, by omega⟩ ∈ T))
  have hcov : ∀ σ : Fin n → ℤˣ,
      (E_sign σ).indicator (fun _ => (1 : ℝ)) (ω, ω') ≤
        ∑ T ∈ 𝒯,
          if ε / 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * dOf T i then (1 : ℝ) else 0 := by
    intro σ
    by_cases hmem : (ω, ω') ∈ E_sign σ
    · rw [Set.indicator_of_mem hmem]
      obtain ⟨s, hs, hlt⟩ := hmem
      let T : Finset (Fin (2 * n)) :=
        let _ := Classical.propDecidable
        Finset.univ.filter fun k : Fin (2 * n) => (q k).2.1 < s (q k).1
      have hT_mem : T ∈ 𝒯 := by
        refine ProbabilityTheory.mem_tupleTrace_iff.mpr
          ⟨{ r : X × Set.Icc (0 : ℝ) 1 | (r.2 : ℝ) < s r.1 },
            ⟨(s : X → ℝ), ⟨s, hs, rfl⟩, rfl⟩, fun k => ?_⟩
        let _ := Classical.propDecidable; simp [T]
      have hd_eq : ∀ i : Fin n,
          coordScore h s (ω i) - coordScore h s (ω' i) = dOf T i := fun i => by
        have h1 : (⟨i.val, by omega⟩ ∈ T) ↔ (ω i).2 < s (ω i).1.1 := by
          let _ := Classical.propDecidable; simp [T, q, i.isLt]
        have hnot : ¬(i.val + n < n) := by omega
        have h2 : (⟨i.val + n, by omega⟩ ∈ T) ↔ (ω' i).2 < s (ω' i).1.1 := by
          let _ := Classical.propDecidable; simp [T, q, hnot]
        dsimp only [coordScore, dOf]
        generalize (ω i).1.2 = y1; generalize (ω' i).1.2 = y2
        cases y1 <;> cases y2 <;>
          by_cases ha : (ω i).2 < s (ω i).1.1 <;> by_cases hb : (ω' i).2 < s (ω' i).1.1 <;>
          simp [ha, hb, h1, h2]
      have hlt' : ε / 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * dOf T i := by
        simpa only [hd_eq] using hlt
      calc
        (1 : ℝ) = if ε / 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * dOf T i then 1 else 0 := by
          simp [hlt']
        _ ≤ ∑ T' ∈ 𝒯,
              if ε / 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * dOf T' i then 1 else 0 :=
          Finset.single_le_sum
            (f := fun T' =>
              if ε / 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * dOf T' i then (1 : ℝ) else 0)
            (fun T' _ => by split_ifs <;> norm_num) hT_mem
    · rw [Set.indicator_of_notMem hmem]
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  calc
    (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ *
        ∑ σ : Fin n → ℤˣ, (E_sign σ).indicator (fun _ => (1 : ℝ)) (ω, ω')
        ≤ (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ *
            ∑ σ : Fin n → ℤˣ, ∑ T ∈ 𝒯,
              if ε / 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * dOf T i then (1 : ℝ) else 0 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hcov σ) (by positivity)
    _ = ∑ T ∈ 𝒯, (Fintype.card (Fin n → ℤˣ) : ℝ)⁻¹ *
          ∑ σ : Fin n → ℤˣ,
            if ε / 2 < (n : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * dOf T i then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ _T ∈ 𝒯, Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
          refine Finset.sum_le_sum fun T _ => ?_
          exact (rademacher_tail_le hn (dOf T) (fun i => hosc _ _ _ _) (half_pos hε).le).trans_eq
            (by congr 1; ring)
    _ = (𝒯.card : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by simp
    _ ≤ (stochasticGrowthFunction ((fun s : StochasticClassifier X => (s : X → ℝ)) '' ℱ)
          (2 * n) : ℝ) * Real.exp (-(n : ℝ) * ε ^ 2 / 8) := by
          gcongr
          exact_mod_cast ProbabilityTheory.card_tupleTrace_le_growthFunction
            (stochasticSubgraphClass ((fun s : StochasticClassifier X => (s : X → ℝ)) '' ℱ)) q

/-- Generalized uniform estimation error bound (`lemma:estimation_error_app` in `appendix.tex`):
for any countable nonempty family `ℱ` of stochastic classifiers, `0 < n`, and `δ ∈ (0, 1]`, with
probability at least `1 - δ` under `sampleMeasure PXY n`, every `s ∈ ℱ` satisfies
`dist (empiricalConfusionMatrix n hn s ω) (confusionMatrixOf (PXY.map Prod.fst) η hη hηI s) ≤
 √(8 / n * log (32 * Π_ℱ(2n) / δ))`. -/
theorem estimation_error_general {X : Type*} [MeasurableSpace X]
    (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hreg : PXY[(fun p : X × Bool => if p.2 then (1 : ℝ) else 0) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[PXY] fun p : X × Bool => η p.1)
    {ℱ : Set (StochasticClassifier X)} (hcount : ℱ.Countable) (hne : ℱ.Nonempty)
    (n : ℕ) (hn : 0 < n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let growth :=
      stochasticGrowthFunction ((fun s : StochasticClassifier X => (s : X → ℝ)) '' ℱ) (2 * n)
    let B := √(8 / (n : ℝ) * Real.log (32 * (growth : ℝ) / δ))
    1 - δ ≤ (sampleMeasure PXY n).real
      { ω | ∀ s ∈ ℱ,
          dist (empiricalConfusionMatrix n hn s ω)
            (confusionMatrixOf (PXY.map Prod.fst) η hη hηI s) ≤ B } := by
  intro growth B
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hgrowth_pos : 1 ≤ growth := by
    obtain ⟨⟨x₀, _⟩⟩ := MeasureTheory.nonempty_of_isProbabilityMeasure PXY
    obtain ⟨s₀, hs₀⟩ := hne
    have h𝒞_ne : (stochasticSubgraphClass
        ((fun s : StochasticClassifier X => (s : X → ℝ)) '' ℱ)).Nonempty :=
      ⟨_, ⟨(s₀ : X → ℝ), ⟨s₀, hs₀, rfl⟩, rfl⟩⟩
    exact (ProbabilityTheory.card_tupleTrace_pos h𝒞_ne
      (fun _ : Fin (2 * n) => (x₀, ⟨0, le_rfl, zero_le_one⟩))).trans_le
      (ProbabilityTheory.card_tupleTrace_le_growthFunction _ _)
  have hgrowth_real : (1 : ℝ) ≤ growth := by exact_mod_cast hgrowth_pos
  have harg_ge : (32 : ℝ) ≤ 32 * (growth : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
  have hlog_ge : (1 / 4 : ℝ) < Real.log (32 * (growth : ℝ) / δ) := by
    have hexp_le : Real.exp (1 / 4 : ℝ) < 32 := by
      have hinv := Real.add_one_le_exp (-(1 / 4 : ℝ))
      rw [Real.exp_neg] at hinv
      have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
      have h1 : (3 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hinv hpos.le
        rw [inv_mul_cancel₀ hpos.ne'] at this
        linarith
      linarith
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (hexp_le.trans_le harg_ge)
  have hB_sq : B ^ 2 = 8 / (n : ℝ) * Real.log (32 * (growth : ℝ) / δ) :=
    Real.sq_sqrt (by positivity)
  have hB_pos : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hnB : 2 ≤ (n : ℝ) * B ^ 2 := by
    rw [hB_sq, show (n : ℝ) * (8 / (n : ℝ) * Real.log (32 * (growth : ℝ) / δ)) =
      8 * Real.log (32 * (growth : ℝ) / δ) by field_simp [hn_pos.ne']]; linarith
  have hexp_val : Real.exp (-(n : ℝ) * B ^ 2 / 8) = δ / (32 * (growth : ℝ)) := by
    rw [hB_sq, show -(n : ℝ) * (8 / (n : ℝ) * Real.log (32 * (growth : ℝ) / δ)) / 8 =
      -Real.log (32 * (growth : ℝ) / δ) by field_simp [hn_pos.ne'],
      Real.exp_neg, Real.exp_log (by positivity), inv_div]
  let bad : (Bool → Bool → ℝ) → Set (Fin n → (X × Bool) × ℝ) := fun h =>
    { ω | ∃ s ∈ ℱ, B < ((n : ℝ)⁻¹ * ∑ i : Fin n, coordScore h s (ω i)) -
      ∫ ω', ((n : ℝ)⁻¹ * ∑ i : Fin n, coordScore h s (ω' i)) ∂(sampleMeasure PXY n) }
  have hbad_le : ∀ h : Bool → Bool → ℝ, (∀ a b c d, |h a b - h c d| ≤ 1) →
      (sampleMeasure PXY n).real (bad h) ≤ δ / 16 := fun h hosc => by
    refine (one_sided_estimation_bound PXY hcount n hn h hosc hB_pos hnB).trans ?_
    rw [hexp_val]
    have hg0 : (growth : ℝ) ≠ 0 := by positivity
    exact (by field_simp [hg0]; ring : 2 * (growth : ℝ) * (δ / (32 * (growth : ℝ))) = δ / 16).le
  let E_good : Set (Fin n → (X × Bool) × ℝ) :=
    { ω | ∀ s ∈ ℱ, dist (empiricalConfusionMatrix n hn s ω)
        (confusionMatrixOf (PXY.map Prod.fst) η hη hηI s) ≤ B }
  have hE_good_meas : MeasurableSet E_good := by
    rw [show E_good = ⋂ s ∈ ℱ,
      ({ ω | |(empiricalConfusionMatrix n hn s ω).tn -
          (confusionMatrixOf (PXY.map Prod.fst) η hη hηI s).tn| ≤ B } ∩
       { ω | |(empiricalConfusionMatrix n hn s ω).fp -
          (confusionMatrixOf (PXY.map Prod.fst) η hη hηI s).fp| ≤ B } ∩
       { ω | |(empiricalConfusionMatrix n hn s ω).fn -
          (confusionMatrixOf (PXY.map Prod.fst) η hη hηI s).fn| ≤ B } ∩
       { ω | |(empiricalConfusionMatrix n hn s ω).tp -
          (confusionMatrixOf (PXY.map Prod.fst) η hη hηI s).tp| ≤ B }) by
      ext ω; simp only [E_good, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
      refine forall₂_congr fun s _ => ?_; rw [ConfusionMatrix.dist_le_iff hB_pos.le]; tauto]
    exact MeasurableSet.biInter hcount fun s _ =>
      ((((continuous_abs.measurable.comp
          ((measurable_empiricalConfusionMatrix_tn n hn s).sub measurable_const))
          measurableSet_Iic).inter
        ((continuous_abs.measurable.comp
          ((measurable_empiricalConfusionMatrix_fp n hn s).sub measurable_const))
          measurableSet_Iic)).inter
        ((continuous_abs.measurable.comp
          ((measurable_empiricalConfusionMatrix_fn n hn s).sub measurable_const))
          measurableSet_Iic)).inter
        ((continuous_abs.measurable.comp
          ((measurable_empiricalConfusionMatrix_tp n hn s).sub measurable_const))
          measurableSet_Iic)
  let hs : Fin 8 → Bool → Bool → ℝ :=
    ![fun y p => if !y ∧ !p then 1 else 0, fun y p => -(if !y ∧ !p then 1 else 0),
      fun y p => if !y ∧ p then 1 else 0,  fun y p => -(if !y ∧ p then 1 else 0),
      fun y p => if y ∧ !p then 1 else 0,  fun y p => -(if y ∧ !p then 1 else 0),
      fun y p => if y ∧ p then 1 else 0,   fun y p => -(if y ∧ p then 1 else 0)]
  have hosc_all : ∀ k : Fin 8, ∀ a b c d, |hs k a b - hs k c d| ≤ 1 := fun k a b c d => by
    fin_cases k <;> cases a <;> cases b <;> cases c <;> cases d <;> norm_num [hs]
  have hcompl_sub : E_goodᶜ ⊆ ⋃ k : Fin 8, bad (hs k) := by
    intro ω hω
    simp only [E_good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    obtain ⟨s, hs_mem, hdist⟩ := hω
    rw [ConfusionMatrix.dist_eq_max] at hdist
    have hU := empiricalConfusionMatrix_unbiased PXY η hη hηI hreg n hn s
    have hmem_pair : ∀ (k₁ k₂ : Fin 8) (val : (Fin n → (X × Bool) × ℝ) → ℝ) (pop : ℝ),
        (∀ y p, hs k₂ y p = -hs k₁ y p) →
        (∀ ω', val ω' = (n : ℝ)⁻¹ * ∑ i : Fin n, coordScore (hs k₁) s (ω' i)) →
        (∫ ω', val ω' ∂(sampleMeasure PXY n)) = pop →
        B < |val ω - pop| → ω ∈ ⋃ k : Fin 8, bad (hs k) := by
      intro k₁ k₂ val pop hneg hval hint hgt
      rcases lt_abs.mp hgt with hpos | hneg_lt
      · refine Set.mem_iUnion.mpr ⟨k₁, s, hs_mem, ?_⟩
        simpa only [← hval, hint] using hpos
      · refine Set.mem_iUnion.mpr ⟨k₂, s, hs_mem, ?_⟩
        have heq : (fun ω' => (n : ℝ)⁻¹ * ∑ i : Fin n, coordScore (hs k₂) s (ω' i)) =
            fun ω' => -val ω' := by
          ext ω'; rw [hval, ← mul_neg, ← Finset.sum_neg_distrib]; congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [coordScore]; cases (ω' i).1.2 <;> split_ifs <;> exact hneg _ _
        change B < (fun ω' => (n : ℝ)⁻¹ * ∑ i : Fin n, coordScore (hs k₂) s (ω' i)) ω -
          ∫ ω', (fun ω' => (n : ℝ)⁻¹ * ∑ i : Fin n, coordScore (hs k₂) s (ω' i)) ω'
            ∂(sampleMeasure PXY n)
        rw [heq, integral_neg, hint]; linarith
    rcases lt_max_iff.mp hdist with h1 | hrest
    · exact hmem_pair 0 1 _ _ (fun _ _ => rfl) (empTN_eq_coordScore n hn s) hU.1 h1
    · rcases lt_max_iff.mp hrest with h2 | hrest2
      · exact hmem_pair 2 3 _ _ (fun _ _ => rfl) (empFP_eq_coordScore n hn s) hU.2.1 h2
      · rcases lt_max_iff.mp hrest2 with h3 | h4
        · exact hmem_pair 4 5 _ _ (fun _ _ => rfl) (empFN_eq_coordScore n hn s) hU.2.2.1 h3
        · exact hmem_pair 6 7 _ _ (fun _ _ => rfl) (empTP_eq_coordScore n hn s) hU.2.2.2 h4
  have hcompl_enn : (sampleMeasure PXY n) E_goodᶜ ≤
      ∑ k : Fin 8, (sampleMeasure PXY n) (bad (hs k)) :=
    (measure_mono hcompl_sub).trans (measure_iUnion_fintype_le _ _)
  have hcompl_le : (sampleMeasure PXY n).real E_goodᶜ ≤ δ / 2 := by
    have h1 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun k _ => measure_ne_top _ _) hcompl_enn
    rw [ENNReal.toReal_sum (fun k _ => measure_ne_top _ _)] at h1
    calc
      (sampleMeasure PXY n).real E_goodᶜ
          ≤ ∑ k : Fin 8, (sampleMeasure PXY n).real (bad (hs k)) := h1
      _ ≤ ∑ _k : Fin 8, (δ / 16) := Finset.sum_le_sum fun k _ => hbad_le (hs k) (hosc_all k)
      _ = δ / 2 := by simp; ring
  have hcompl_eq : (sampleMeasure PXY n).real E_goodᶜ = 1 - (sampleMeasure PXY n).real E_good := by
    rw [measureReal_compl hE_good_meas, probReal_univ]
  change 1 - δ ≤ (sampleMeasure PXY n).real E_good
  linarith

end GeneralizedEstimationError

end Papers.arxiv_2107_01777
