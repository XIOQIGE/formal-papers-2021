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

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Core Definitions for Binary Classification Beyond Accuracy

Core mathematical definitions and API for stochastic binary classifiers, binary confusion
matrices equipped with the $\ell_\infty$ metric, confusion matrix measures (CMMs), population
confusion matrices (with joint-space identification), and regression-thresholding classifiers
(RTCs) from Singh and Khim, *Optimal Binary Classification Beyond Accuracy*
(`arXiv:2107.01777`).

## Main declarations

- `StochasticClassifier`, `StochasticClassifier.bernoulliLaw`, `StochasticClassifier.ofSet`,
  `StochasticClassifier.const`, `StochasticClassifier.comp`,
  `StochasticClassifier.IsDeterministic`: measurable `[0, 1]`-valued stochastic binary
  classifiers and their induced pointwise Bernoulli laws.
- `ConfusionMatrix`, `ConfusionMatrix.toVec`, `ConfusionMatrix.instMetricSpace`,
  `ConfusionMatrix.instCompactSpace`, `ConfusionMatrix.correct`: binary confusion matrices
  under the supremum metric, compactness in $\mathbb{R}^4$, and error-correction operations.
- `IsCMM`, `IsCMM.le_of_marginals`, `IsCMM.accuracy_isCMM`: confusion matrix measures.
- `confusionMatrixOf`, `ae_eq_condExp_of_conditional_prob`, `confusionMatrixOf_eq_joint`:
  population confusion matrix of a stochastic classifier and its identification with joint
  expectations on $X \times \mathrm{Bool}$.
- `rtcScore`, `rtc`, `bayesClassifier`: regression-thresholding classifiers and the classical
  Bayes classifier.

## Source correspondence

- `StochasticClassifier`, `ConfusionMatrix`, `confusionMatrixOf`, `IsCMM`, `rtc`,
  `bayesClassifier`: `main.tex` Section 3 (`sec:Setup`), Section 4.1 (`def:CMM`), and
  Section 4.2 (`eq:bayes_classifier`, `def:regression_thresholding_classifier`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_01777

open MeasureTheory Filter Set Topology
open scoped unitInterval

/-! ### Stochastic Classifiers -/

section StochasticClassifier

/-- A stochastic binary classifier on a measurable space `X`, represented by its measurable
class-1 assignment probability `toFun : X → ℝ` taking values in `[0, 1]`. -/
structure StochasticClassifier (X : Type*) [MeasurableSpace X] where
  /-- Pointwise probability of assigning input `x` to class `1`. -/
  toFun : X → ℝ
  /-- Measurability of the assignment probability. -/
  measurable_toFun : Measurable toFun
  /-- Assignment probabilities lie in `[0, 1]`. -/
  mem_Icc : ∀ x, toFun x ∈ Set.Icc (0 : ℝ) 1

namespace StochasticClassifier

variable {X : Type*} [MeasurableSpace X]

instance : FunLike (StochasticClassifier X) X ℝ where
  coe s := s.toFun
  coe_injective s t h := by cases s; cases t; congr

@[ext]
theorem ext {s t : StochasticClassifier X} (h : ∀ x, s x = t x) : s = t :=
  DFunLike.ext s t h

@[simp]
theorem coe_mk (f : X → ℝ) (hf : Measurable f) (hI : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    ((⟨f, hf, hI⟩ : StochasticClassifier X) : X → ℝ) = f := rfl

@[simp]
theorem toFun_eq_coe (s : StochasticClassifier X) : s.toFun = s := rfl

@[fun_prop]
theorem measurable (s : StochasticClassifier X) : Measurable s := s.measurable_toFun

theorem mem_Icc_apply (s : StochasticClassifier X) (x : X) : s x ∈ Set.Icc (0 : ℝ) 1 :=
  s.mem_Icc x

@[simp]
theorem nonneg (s : StochasticClassifier X) (x : X) : 0 ≤ s x := (s.mem_Icc x).1

@[simp]
theorem le_one (s : StochasticClassifier X) (x : X) : s x ≤ 1 := (s.mem_Icc x).2

theorem integrable (s : StochasticClassifier X) (PX : Measure X) [IsFiniteMeasure PX] :
    Integrable s PX :=
  Integrable.of_mem_Icc 0 1 s.measurable.aemeasurable (ae_of_all _ s.mem_Icc)

/-- The Bernoulli distribution on `ℝ` (supported on `{0, 1}`) induced by a stochastic classifier
`s` at covariate `x : X`. -/
noncomputable def bernoulliLaw (s : StochasticClassifier X) (x : X) : Measure ℝ :=
  ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 ⟨s x, s.mem_Icc x⟩

theorem bernoulliLaw_def (s : StochasticClassifier X) (x : X) :
    s.bernoulliLaw x = ProbabilityTheory.bernoulliMeasure (1 : ℝ) 0 ⟨s x, s.mem_Icc x⟩ := by rfl

instance instIsProbabilityMeasureBernoulliLaw (s : StochasticClassifier X) (x : X) :
    IsProbabilityMeasure (s.bernoulliLaw x) := by
  rw [bernoulliLaw_def]; infer_instance

@[simp]
theorem bernoulliLaw_integral (s : StochasticClassifier X) (x : X) :
    ∫ y, y ∂(s.bernoulliLaw x) = s x := by
  rw [bernoulliLaw_def, ProbabilityTheory.integral_bernoulliMeasure]; simp

@[simp]
theorem bernoulliLaw_real_singleton_one (s : StochasticClassifier X) (x : X) :
    (s.bernoulliLaw x).real {1} = s x :=
  ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem
    ⟨s x, s.mem_Icc x⟩ (measurableSet_singleton 1) (by simp) (by simp)

@[simp]
theorem bernoulliLaw_real_singleton_zero (s : StochasticClassifier X) (x : X) :
    (s.bernoulliLaw x).real {0} = 1 - s x :=
  ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem
    ⟨s x, s.mem_Icc x⟩ (measurableSet_singleton 0) (by simp) (by simp)

/-- Deterministic binary classifier predicting class `1` on a measurable set `A`. -/
noncomputable def ofSet (A : Set X) (hA : MeasurableSet A) : StochasticClassifier X where
  toFun := A.indicator (fun _ => (1 : ℝ))
  measurable_toFun := measurable_const.indicator hA
  mem_Icc x := by classical by_cases hx : x ∈ A <;> simp [hx]

@[simp]
theorem ofSet_apply (A : Set X) (hA : MeasurableSet A) (x : X) :
    ofSet A hA x = A.indicator (fun _ => (1 : ℝ)) x := by rfl

/-- Constant stochastic classifier assigning every point to class `1` with probability `p`. -/
def const (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : StochasticClassifier X where
  toFun := fun _ => p
  measurable_toFun := measurable_const
  mem_Icc _ := hp

@[simp]
theorem const_apply (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (x : X) :
    const (X := X) p hp x = p := by rfl

/-- Stochastic classifier obtained by post-composing a measurable score `η : X → ℝ` with a
measurable `[0, 1]`-valued link `f : ℝ → ℝ`. -/
def comp (η : X → ℝ) (hη : Measurable η) (f : ℝ → ℝ) (hf : Measurable f)
    (hfI : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) : StochasticClassifier X where
  toFun := f ∘ η
  measurable_toFun := hf.comp hη
  mem_Icc x := hfI (η x)

@[simp]
theorem comp_apply (η : X → ℝ) (hη : Measurable η) (f : ℝ → ℝ) (hf : Measurable f)
    (hfI : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) (x : X) :
    comp η hη f hf hfI x = f (η x) := by rfl

/-- A stochastic classifier is deterministic if its assignment probability takes values only in
`{0, 1}`. -/
def IsDeterministic (s : StochasticClassifier X) : Prop :=
  ∀ x, s x = 0 ∨ s x = 1

theorem isDeterministic_def (s : StochasticClassifier X) :
    s.IsDeterministic ↔ ∀ x, s x = 0 ∨ s x = 1 := by rfl

theorem isDeterministic_ofSet (A : Set X) (hA : MeasurableSet A) :
    (ofSet A hA).IsDeterministic := by
  intro x; classical by_cases hx : x ∈ A <;> simp [hx]

theorem exists_set_of_isDeterministic {s : StochasticClassifier X} (hs : s.IsDeterministic) :
    ∃ (A : Set X) (hA : MeasurableSet A), s = ofSet A hA := by
  have hA : MeasurableSet { x | s x = 1 } := s.measurable (measurableSet_singleton 1)
  refine ⟨{ x | s x = 1 }, hA, ?_⟩
  ext x
  rw [ofSet_apply]
  by_cases hx : s x = 1
  · rw [Set.indicator_of_mem hx, hx]
  · rw [Set.indicator_of_notMem hx, (hs x).resolve_right hx]

end StochasticClassifier

end StochasticClassifier

/-! ### Confusion Matrices and Confusion Matrix Measures -/

section ConfusionMatrix

/-- A binary population confusion matrix `(TN, FP, FN, TP)` with nonnegative entries summing to
`1`. -/
@[ext]
structure ConfusionMatrix where
  /-- True negative probability. -/
  tn : ℝ
  /-- False positive probability. -/
  fp : ℝ
  /-- False negative probability. -/
  fn : ℝ
  /-- True positive probability. -/
  tp : ℝ
  /-- True negative probability is nonnegative. -/
  tn_nonneg : 0 ≤ tn
  /-- False positive probability is nonnegative. -/
  fp_nonneg : 0 ≤ fp
  /-- False negative probability is nonnegative. -/
  fn_nonneg : 0 ≤ fn
  /-- True positive probability is nonnegative. -/
  tp_nonneg : 0 ≤ tp
  /-- Total probability mass equals `1`. -/
  sum_eq_one : tn + fp + fn + tp = 1

namespace ConfusionMatrix

@[simp] theorem tn_le_one (C : ConfusionMatrix) : C.tn ≤ 1 := by
  linarith [C.fp_nonneg, C.fn_nonneg, C.tp_nonneg, C.sum_eq_one]

@[simp] theorem fp_le_one (C : ConfusionMatrix) : C.fp ≤ 1 := by
  linarith [C.tn_nonneg, C.fn_nonneg, C.tp_nonneg, C.sum_eq_one]

@[simp] theorem fn_le_one (C : ConfusionMatrix) : C.fn ≤ 1 := by
  linarith [C.tn_nonneg, C.fp_nonneg, C.tp_nonneg, C.sum_eq_one]

@[simp] theorem tp_le_one (C : ConfusionMatrix) : C.tp ≤ 1 := by
  linarith [C.tn_nonneg, C.fp_nonneg, C.fn_nonneg, C.sum_eq_one]

theorem tn_mem_Icc (C : ConfusionMatrix) : C.tn ∈ Set.Icc (0 : ℝ) 1 := ⟨C.tn_nonneg, C.tn_le_one⟩
theorem fp_mem_Icc (C : ConfusionMatrix) : C.fp ∈ Set.Icc (0 : ℝ) 1 := ⟨C.fp_nonneg, C.fp_le_one⟩
theorem fn_mem_Icc (C : ConfusionMatrix) : C.fn ∈ Set.Icc (0 : ℝ) 1 := ⟨C.fn_nonneg, C.fn_le_one⟩
theorem tp_mem_Icc (C : ConfusionMatrix) : C.tp ∈ Set.Icc (0 : ℝ) 1 := ⟨C.tp_nonneg, C.tp_le_one⟩

theorem tp_add_fn_le_one (C : ConfusionMatrix) : C.tp + C.fn ≤ 1 := by
  linarith [C.tn_nonneg, C.fp_nonneg, C.sum_eq_one]

theorem tn_add_fp_le_one (C : ConfusionMatrix) : C.tn + C.fp ≤ 1 := by
  linarith [C.fn_nonneg, C.tp_nonneg, C.sum_eq_one]

/-- Coordinate embedding of a confusion matrix into `Fin 4 → ℝ` equipped with the supremum
(`ℓ_∞`) metric. -/
def toVec (C : ConfusionMatrix) : Fin 4 → ℝ := ![C.tn, C.fp, C.fn, C.tp]

@[simp] theorem toVec_zero (C : ConfusionMatrix) : C.toVec 0 = C.tn := by rfl
@[simp] theorem toVec_one (C : ConfusionMatrix) : C.toVec 1 = C.fp := by rfl
@[simp] theorem toVec_two (C : ConfusionMatrix) : C.toVec 2 = C.fn := by rfl
@[simp] theorem toVec_three (C : ConfusionMatrix) : C.toVec 3 = C.tp := by rfl

theorem toVec_injective : Function.Injective toVec := by
  intro C₁ C₂ h
  ext <;> [exact congrFun h 0; exact congrFun h 1; exact congrFun h 2; exact congrFun h 3]

instance instMetricSpace : MetricSpace ConfusionMatrix :=
  MetricSpace.induced toVec toVec_injective inferInstance

theorem dist_def (C₁ C₂ : ConfusionMatrix) : dist C₁ C₂ = dist C₁.toVec C₂.toVec := by rfl
theorem isometry_toVec : Isometry toVec := by intro _ _; rfl
theorem continuous_toVec : Continuous toVec := isometry_toVec.continuous

@[fun_prop] theorem continuous_tn : Continuous tn := (continuous_apply 0).comp continuous_toVec
@[fun_prop] theorem continuous_fp : Continuous fp := (continuous_apply 1).comp continuous_toVec
@[fun_prop] theorem continuous_fn : Continuous fn := (continuous_apply 2).comp continuous_toVec
@[fun_prop] theorem continuous_tp : Continuous tp := (continuous_apply 3).comp continuous_toVec

theorem continuous_iff_toVec {α : Type*} [TopologicalSpace α] (f : α → ConfusionMatrix) :
    Continuous f ↔ Continuous (toVec ∘ f) :=
  isometry_toVec.isUniformInducing.isInducing.continuous_iff

theorem continuous_mk {α : Type*} [TopologicalSpace α] (tn fp fn tp : α → ℝ)
    (htn : ∀ a, 0 ≤ tn a) (hfp : ∀ a, 0 ≤ fp a) (hfn : ∀ a, 0 ≤ fn a) (htp : ∀ a, 0 ≤ tp a)
    (hsum : ∀ a, tn a + fp a + fn a + tp a = 1)
    (ctn : Continuous tn) (cfp : Continuous fp) (cfn : Continuous fn) (ctp : Continuous tp) :
    Continuous (fun a =>
      (⟨tn a, fp a, fn a, tp a, htn a, hfp a, hfn a, htp a, hsum a⟩ : ConfusionMatrix)) := by
  rw [continuous_iff_toVec]
  refine continuous_pi fun i => ?_
  fin_cases i <;> assumption

theorem dist_le_iff {C₁ C₂ : ConfusionMatrix} {r : ℝ} (hr : 0 ≤ r) :
    dist C₁ C₂ ≤ r ↔
      |C₁.tn - C₂.tn| ≤ r ∧ |C₁.fp - C₂.fp| ≤ r ∧ |C₁.fn - C₂.fn| ≤ r ∧ |C₁.tp - C₂.tp| ≤ r := by
  rw [dist_def, dist_pi_le_iff hr]
  simp only [Real.dist_eq, Fin.forall_fin_succ, Fin.isValue, toVec_zero, Fin.succ_zero_eq_one,
    toVec_one, Fin.succ_one_eq_two, toVec_two, Fin.reduceSucc, toVec_three, IsEmpty.forall_iff,
    and_true]

theorem dist_eq_max (C₁ C₂ : ConfusionMatrix) :
    dist C₁ C₂ =
      max |C₁.tn - C₂.tn| (max |C₁.fp - C₂.fp| (max |C₁.fn - C₂.fn| |C₁.tp - C₂.tp|)) := by
  apply le_antisymm
  · rw [dist_le_iff (le_max_of_le_left (abs_nonneg _))]
    refine ⟨le_max_left _ _, le_max_of_le_right (le_max_left _ _),
      le_max_of_le_right (le_max_of_le_right (le_max_left _ _)),
      le_max_of_le_right (le_max_of_le_right (le_max_of_le_right le_rfl))⟩
  · have h : dist C₁ C₂ ≤ dist C₁ C₂ := le_rfl
    rw [dist_le_iff dist_nonneg] at h
    exact max_le h.1 (max_le h.2.1 (max_le h.2.2.1 h.2.2.2))

theorem isCompact_range_toVec : IsCompact (Set.range toVec) := by
  have hrange : Set.range toVec =
      (⋂ i : Fin 4, (fun v : Fin 4 → ℝ => v i) ⁻¹' Set.Ici (0 : ℝ)) ∩
        { v : Fin 4 → ℝ | v 0 + v 1 + v 2 + v 3 = 1 } := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨C, rfl⟩
      refine ⟨fun i => ?_, C.sum_eq_one⟩
      fin_cases i <;> simp [C.tn_nonneg, C.fp_nonneg, C.fn_nonneg, C.tp_nonneg]
    · rintro ⟨hnn, hsum⟩
      refine ⟨⟨v 0, v 1, v 2, v 3, hnn 0, hnn 1, hnn 2, hnn 3, hsum⟩, ?_⟩
      ext i; fin_cases i <;> rfl
  have hcont_sum : Continuous (fun v : Fin 4 → ℝ => v 0 + v 1 + v 2 + v 3) :=
    (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2)).add
      (continuous_apply 3)
  have hclosed : IsClosed (Set.range toVec) := by
    rw [hrange]
    exact IsClosed.inter
      (isClosed_iInter fun i : Fin 4 => (isClosed_Ici (a := (0 : ℝ))).preimage (continuous_apply i))
      (isClosed_eq hcont_sum (continuous_const (y := (1 : ℝ))))
  have hsub : Set.range toVec ⊆ Set.pi Set.univ (fun _ : Fin 4 => Set.Icc (0 : ℝ) 1) := by
    rintro _ ⟨C, rfl⟩ i _
    fin_cases i <;> simp [C.tn_mem_Icc, C.fp_mem_Icc, C.fn_mem_Icc, C.tp_mem_Icc]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

instance instCompactSpace : CompactSpace ConfusionMatrix := by
  rw [← isCompact_univ_iff, isometry_toVec.isUniformInducing.isInducing.isCompact_iff,
    Set.image_univ]
  exact isCompact_range_toVec

/-- Converting `ε₁` false positives to true negatives and `ε₂` false negatives to true positives
in a confusion matrix `C`. -/
def correct (C : ConfusionMatrix) (ε₁ ε₂ : ℝ) (h₁₀ : 0 ≤ ε₁) (h₁ : ε₁ ≤ C.fp) (h₂₀ : 0 ≤ ε₂)
    (h₂ : ε₂ ≤ C.fn) : ConfusionMatrix where
  tn := C.tn + ε₁
  fp := C.fp - ε₁
  fn := C.fn - ε₂
  tp := C.tp + ε₂
  tn_nonneg := add_nonneg C.tn_nonneg h₁₀
  fp_nonneg := sub_nonneg.mpr h₁
  fn_nonneg := sub_nonneg.mpr h₂
  tp_nonneg := add_nonneg C.tp_nonneg h₂₀
  sum_eq_one := by linarith [C.sum_eq_one]

@[simp] theorem correct_tn (C : ConfusionMatrix) (ε₁ ε₂ : ℝ) (h₁₀ : 0 ≤ ε₁) (h₁ : ε₁ ≤ C.fp)
    (h₂₀ : 0 ≤ ε₂) (h₂ : ε₂ ≤ C.fn) : (C.correct ε₁ ε₂ h₁₀ h₁ h₂₀ h₂).tn = C.tn + ε₁ := by rfl
@[simp] theorem correct_fp (C : ConfusionMatrix) (ε₁ ε₂ : ℝ) (h₁₀ : 0 ≤ ε₁) (h₁ : ε₁ ≤ C.fp)
    (h₂₀ : 0 ≤ ε₂) (h₂ : ε₂ ≤ C.fn) : (C.correct ε₁ ε₂ h₁₀ h₁ h₂₀ h₂).fp = C.fp - ε₁ := by rfl
@[simp] theorem correct_fn (C : ConfusionMatrix) (ε₁ ε₂ : ℝ) (h₁₀ : 0 ≤ ε₁) (h₁ : ε₁ ≤ C.fp)
    (h₂₀ : 0 ≤ ε₂) (h₂ : ε₂ ≤ C.fn) : (C.correct ε₁ ε₂ h₁₀ h₁ h₂₀ h₂).fn = C.fn - ε₂ := by rfl
@[simp] theorem correct_tp (C : ConfusionMatrix) (ε₁ ε₂ : ℝ) (h₁₀ : 0 ≤ ε₁) (h₁ : ε₁ ≤ C.fp)
    (h₂₀ : 0 ≤ ε₂) (h₂ : ε₂ ≤ C.fn) : (C.correct ε₁ ε₂ h₁₀ h₁ h₂₀ h₂).tp = C.tp + ε₂ := by rfl

@[simp]
theorem correct_zero_zero (C : ConfusionMatrix) :
    C.correct 0 0 le_rfl C.fp_nonneg le_rfl C.fn_nonneg = C := by ext <;> simp

end ConfusionMatrix

/-- A confusion matrix measure (CMM) is a real-valued performance metric on confusion matrices that
never decreases when false positives are corrected to true negatives or false negatives are
corrected to true positives. -/
def IsCMM (M : ConfusionMatrix → ℝ) : Prop :=
  ∀ (C : ConfusionMatrix) (ε₁ ε₂ : ℝ) (h₁₀ : 0 ≤ ε₁) (h₁ : ε₁ ≤ C.fp) (h₂₀ : 0 ≤ ε₂)
    (h₂ : ε₂ ≤ C.fn), M C ≤ M (C.correct ε₁ ε₂ h₁₀ h₁ h₂₀ h₂)

theorem isCMM_def (M : ConfusionMatrix → ℝ) :
    IsCMM M ↔
      ∀ (C : ConfusionMatrix) (ε₁ ε₂ : ℝ) (h₁₀ : 0 ≤ ε₁) (h₁ : ε₁ ≤ C.fp) (h₂₀ : 0 ≤ ε₂)
        (h₂ : ε₂ ≤ C.fn), M C ≤ M (C.correct ε₁ ε₂ h₁₀ h₁ h₂₀ h₂) := by rfl

theorem IsCMM.le_of_marginals {M : ConfusionMatrix → ℝ} (hM : IsCMM M)
    {C₁ C₂ : ConfusionMatrix} (hneg : C₁.tn + C₁.fp = C₂.tn + C₂.fp)
    (hpos : C₁.tp + C₁.fn = C₂.tp + C₂.fn) (hfp : C₂.fp ≤ C₁.fp) (htp : C₁.tp ≤ C₂.tp) :
    M C₁ ≤ M C₂ := by
  have h₁₀ : 0 ≤ C₁.fp - C₂.fp := sub_nonneg.mpr hfp
  have h₁ : C₁.fp - C₂.fp ≤ C₁.fp := sub_le_self _ C₂.fp_nonneg
  have h₂₀ : 0 ≤ C₂.tp - C₁.tp := sub_nonneg.mpr htp
  have h₂ : C₂.tp - C₁.tp ≤ C₁.fn := by linarith [C₂.fn_nonneg, hpos]
  have hcorr : C₁.correct (C₁.fp - C₂.fp) (C₂.tp - C₁.tp) h₁₀ h₁ h₂₀ h₂ = C₂ := by
    ext <;> simp <;> linarith
  rw [← hcorr]
  exact hM C₁ (C₁.fp - C₂.fp) (C₂.tp - C₁.tp) h₁₀ h₁ h₂₀ h₂

theorem IsCMM.accuracy_isCMM : IsCMM (fun C => C.tn + C.tp) := by
  intro C ε₁ ε₂ h₁₀ _ h₂₀ _
  simp only [ConfusionMatrix.correct_tn, ConfusionMatrix.correct_tp]
  linarith

private lemma integrable_unit_prod {X : Type*} [MeasurableSpace X] (PX : Measure X)
    [IsFiniteMeasure PX] {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfI : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hgI : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun x => f x * g x) PX := by
  refine Integrable.of_mem_Icc 0 1 (hf.mul hg).aemeasurable ?_
  filter_upwards with x
  exact ⟨mul_nonneg (hfI x).1 (hgI x).1,
    (mul_le_of_le_one_left (hgI x).1 (hfI x).2).trans (hgI x).2⟩

private lemma integrable_unit {X : Type*} [MeasurableSpace X] (PX : Measure X)
    [IsFiniteMeasure PX] {f : X → ℝ} (hf : Measurable f) (hfI : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable f PX :=
  Integrable.of_mem_Icc 0 1 hf.aemeasurable (ae_of_all _ hfI)

/-- Population confusion matrix of a stochastic classifier `s` with respect to covariate law `PX`
and regression function `η : X → [0, 1]`. -/
noncomputable def confusionMatrixOf {X : Type*} [MeasurableSpace X] (PX : Measure X)
    [IsProbabilityMeasure PX] (η : X → ℝ) (hη : Measurable η)
    (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) (s : StochasticClassifier X) : ConfusionMatrix where
  tn := ∫ x, (1 - η x) * (1 - s x) ∂PX
  fp := ∫ x, (1 - η x) * s x ∂PX
  fn := ∫ x, η x * (1 - s x) ∂PX
  tp := ∫ x, η x * s x ∂PX
  tn_nonneg :=
    integral_nonneg fun x => mul_nonneg (sub_nonneg.mpr (hηI x).2) (sub_nonneg.mpr (s.le_one x))
  fp_nonneg := integral_nonneg fun x => mul_nonneg (sub_nonneg.mpr (hηI x).2) (s.nonneg x)
  fn_nonneg := integral_nonneg fun x => mul_nonneg (hηI x).1 (sub_nonneg.mpr (s.le_one x))
  tp_nonneg := integral_nonneg fun x => mul_nonneg (hηI x).1 (s.nonneg x)
  sum_eq_one := by
    have h1η : Measurable (fun x => 1 - η x) := measurable_const.sub hη
    have h1ηI : ∀ x, 1 - η x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
      ⟨sub_nonneg.mpr (hηI x).2, sub_le_self 1 (hηI x).1⟩
    have h1s : Measurable (fun x => 1 - s x) := measurable_const.sub s.measurable
    have h1sI : ∀ x, 1 - s x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
      ⟨sub_nonneg.mpr (s.le_one x), sub_le_self 1 (s.nonneg x)⟩
    have itn := integrable_unit_prod PX h1η h1s h1ηI h1sI
    have ifp := integrable_unit_prod PX h1η s.measurable h1ηI s.mem_Icc
    have ifn := integrable_unit_prod PX hη h1s hηI h1sI
    have itp := integrable_unit_prod PX hη s.measurable hηI s.mem_Icc
    have h12 : Integrable (fun x => (1 - η x) * (1 - s x) + (1 - η x) * s x) PX := itn.add ifp
    have h34 : Integrable (fun x => η x * (1 - s x) + η x * s x) PX := ifn.add itp
    have hsum : (fun x => ((1 - η x) * (1 - s x) + (1 - η x) * s x) +
        (η x * (1 - s x) + η x * s x)) = fun _ => (1 : ℝ) := by ext x; ring
    have h1 : ∫ x, (((1 - η x) * (1 - s x) + (1 - η x) * s x) +
        (η x * (1 - s x) + η x * s x)) ∂PX = 1 := by simp [hsum]
    have h_eq1 := integral_add h12 h34
    have h_eq2 := integral_add itn ifp
    have h_eq3 := integral_add ifn itp
    linarith

section ConfusionMatrixOfAPI

variable {X : Type*} [MeasurableSpace X] (PX : Measure X) [IsProbabilityMeasure PX]
  (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)

@[simp] theorem confusionMatrixOf_tn (s : StochasticClassifier X) :
    (confusionMatrixOf PX η hη hηI s).tn = ∫ x, (1 - η x) * (1 - s x) ∂PX := by rfl
@[simp] theorem confusionMatrixOf_fp (s : StochasticClassifier X) :
    (confusionMatrixOf PX η hη hηI s).fp = ∫ x, (1 - η x) * s x ∂PX := by rfl
@[simp] theorem confusionMatrixOf_fn (s : StochasticClassifier X) :
    (confusionMatrixOf PX η hη hηI s).fn = ∫ x, η x * (1 - s x) ∂PX := by rfl
@[simp] theorem confusionMatrixOf_tp (s : StochasticClassifier X) :
    (confusionMatrixOf PX η hη hηI s).tp = ∫ x, η x * s x ∂PX := by rfl

theorem confusionMatrixOf_tp_add_fn (s : StochasticClassifier X) :
    (confusionMatrixOf PX η hη hηI s).tp + (confusionMatrixOf PX η hη hηI s).fn =
      ∫ x, η x ∂PX := by
  have h1s : Measurable (fun x => 1 - s x) := measurable_const.sub s.measurable
  have h1sI : ∀ x, 1 - s x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨sub_nonneg.mpr (s.le_one x), sub_le_self 1 (s.nonneg x)⟩
  rw [confusionMatrixOf_tp, confusionMatrixOf_fn, ← integral_add
    (integrable_unit_prod PX hη s.measurable hηI s.mem_Icc)
    (integrable_unit_prod PX hη h1s hηI h1sI)]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

theorem confusionMatrixOf_tn_add_fp (s : StochasticClassifier X) :
    (confusionMatrixOf PX η hη hηI s).tn + (confusionMatrixOf PX η hη hηI s).fp =
      ∫ x, (1 - η x) ∂PX := by
  have h1η : Measurable (fun x => 1 - η x) := measurable_const.sub hη
  have h1ηI : ∀ x, 1 - η x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨sub_nonneg.mpr (hηI x).2, sub_le_self 1 (hηI x).1⟩
  have h1s : Measurable (fun x => 1 - s x) := measurable_const.sub s.measurable
  have h1sI : ∀ x, 1 - s x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨sub_nonneg.mpr (s.le_one x), sub_le_self 1 (s.nonneg x)⟩
  rw [confusionMatrixOf_tn, confusionMatrixOf_fp, ← integral_add
    (integrable_unit_prod PX h1η h1s h1ηI h1sI)
    (integrable_unit_prod PX h1η s.measurable h1ηI s.mem_Icc)]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

theorem confusionMatrixOf_congr_ae {s₁ s₂ : StochasticClassifier X} (h : (s₁ : X → ℝ) =ᵐ[PX] s₂) :
    confusionMatrixOf PX η hη hηI s₁ = confusionMatrixOf PX η hη hηI s₂ := by
  ext <;> exact integral_congr_ae (h.mono fun x hx => by simp [hx])

theorem confusionMatrixOf_eq_of_integral_eq {s₁ s₂ : StochasticClassifier X}
    (hs : ∫ x, s₁ x ∂PX = ∫ x, s₂ x ∂PX)
    (hηs : ∫ x, η x * s₁ x ∂PX = ∫ x, η x * s₂ x ∂PX) :
    confusionMatrixOf PX η hη hηI s₁ = confusionMatrixOf PX η hη hηI s₂ := by
  have hfp (s : StochasticClassifier X) :
      ∫ x, (1 - η x) * s x ∂PX = ∫ x, s x ∂PX - ∫ x, η x * s x ∂PX := by
    rw [← integral_sub (integrable_unit PX s.measurable s.mem_Icc)
      (integrable_unit_prod PX hη s.measurable hηI s.mem_Icc)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have hfn (s : StochasticClassifier X) :
      ∫ x, η x * (1 - s x) ∂PX = ∫ x, η x ∂PX - ∫ x, η x * s x ∂PX := by
    rw [← integral_sub (integrable_unit PX hη hηI)
      (integrable_unit_prod PX hη s.measurable hηI s.mem_Icc)]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have htn (s : StochasticClassifier X) :
      ∫ x, (1 - η x) * (1 - s x) ∂PX =
        1 - ∫ x, η x ∂PX - ∫ x, s x ∂PX + ∫ x, η x * s x ∂PX := by
    have i1 := integrable_const (μ := PX) (1 : ℝ)
    have iη := integrable_unit PX hη hηI
    have is_ := integrable_unit PX s.measurable s.mem_Icc
    have iηs := integrable_unit_prod PX hη s.measurable hηI s.mem_Icc
    have h1η : Integrable (fun x => 1 - η x) PX := i1.sub iη
    have hsη : Integrable (fun x => s x - η x * s x) PX := is_.sub iηs
    have hsplit : ∫ x, (1 - η x) * (1 - s x) ∂PX =
        ∫ x, ((1 - η x) - (s x - η x * s x)) ∂PX :=
      integral_congr_ae (ae_of_all _ fun x => by ring)
    have h_sub1 := integral_sub h1η hsη
    have h_sub2 := integral_sub i1 iη
    have h_sub3 := integral_sub is_ iηs
    have h_one : ∫ _ : X, (1 : ℝ) ∂PX = 1 := by simp
    linarith
  ext
  · simp [htn, hs, hηs]
  · simp [hfp, hs, hηs]
  · simp [hfn, hηs]
  · simp [hηs]

end ConfusionMatrixOfAPI

section JointSpaceBridge

variable {X : Type*} [MeasurableSpace X]

private def boolToReal (y : Bool) : ℝ := if y then 1 else 0
private lemma measurable_boolToReal : Measurable boolToReal := Measurable.of_discrete
private lemma boolToReal_mem_Icc (y : Bool) : boolToReal y ∈ Set.Icc (0 : ℝ) 1 := by
  cases y <;> simp [boolToReal]

private lemma condExp_fst_le :
    MeasurableSpace.comap (Prod.fst : X × Bool → X) inferInstance ≤ Prod.instMeasurableSpace :=
  measurable_fst.comap_le

/-- Characterization of a measurable `[0, 1]`-valued regression function `η` on a joint
probability space `(X × Bool, PXY)` via conditional probabilities `PXY(A × {true})`. -/
theorem ae_eq_condExp_of_conditional_prob (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hcond : ∀ (A : Set X), MeasurableSet A →
      PXY.real (A ×ˢ {true}) = ∫ x in A, η x ∂(PXY.map Prod.fst)) :
    (fun p : X × Bool => η p.1) =ᵐ[PXY]
      PXY[(fun p : X × Bool => if p.2 then (1 : ℝ) else 0) |
        MeasurableSpace.comap Prod.fst inferInstance] := by
  have hf_int : Integrable (fun p : X × Bool => if p.2 then (1 : ℝ) else 0) PXY :=
    integrable_unit PXY (measurable_boolToReal.comp measurable_snd)
      (fun p => boolToReal_mem_Icc p.2)
  have hg_meas : Measurable[MeasurableSpace.comap Prod.fst inferInstance]
      (fun p : X × Bool => η p.1) := hη.comp (Measurable.of_comap_le le_rfl)
  refine ae_eq_condExp_of_forall_setIntegral_eq condExp_fst_le hf_int ?_ ?_
    hg_meas.stronglyMeasurable.aestronglyMeasurable
  · intro s _ _
    exact (integrable_unit PXY (hη.comp measurable_fst) (fun p => hηI p.1)).integrableOn
  · intro s hs _
    rcases hs with ⟨A, hA, rfl⟩
    have hleft : ∫ p in Prod.fst ⁻¹' A, η p.1 ∂PXY = ∫ x in A, η x ∂(PXY.map Prod.fst) := by
      rw [← setIntegral_map hA hη.aestronglyMeasurable measurable_fst.aemeasurable]
    have hpre : Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' {true} = A ×ˢ {true} := by
      ext ⟨x, y⟩; simp
    have hright :
        ∫ p in Prod.fst ⁻¹' A, (if p.2 then (1 : ℝ) else 0) ∂PXY = PXY.real (A ×ˢ {true}) := by
      have hind :
          (fun p : X × Bool => if p.2 then (1 : ℝ) else 0) =
            (Prod.snd ⁻¹' {true}).indicator (fun _ => (1 : ℝ)) := by
        ext ⟨x, y⟩; cases y <;> simp
      rw [hind, setIntegral_indicator (measurable_snd (measurableSet_singleton true)),
        setIntegral_const, smul_eq_mul, mul_one, hpre]
    rw [hleft, hright, hcond A hA]

/-- Joint-distribution identification: if `η ∘ Prod.fst` is the conditional expectation of the
binary label `Y ∈ {false, true}` given `X` under `PXY`, then `confusionMatrixOf (PXY.map Prod.fst)`
agrees entrywise with the joint expectations over `PXY`. -/
theorem confusionMatrixOf_eq_joint (PXY : Measure (X × Bool)) [IsProbabilityMeasure PXY]
    (η : X → ℝ) (hη : Measurable η) (hηI : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hreg : PXY[(fun p : X × Bool => if p.2 then (1 : ℝ) else 0) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[PXY] fun p : X × Bool => η p.1)
    (s : StochasticClassifier X) :
    let C := confusionMatrixOf (PXY.map Prod.fst) η hη hηI s
    C.tn = ∫ p : X × Bool, (if p.2 then (0 : ℝ) else 1) * (1 - s p.1) ∂PXY ∧
    C.fp = ∫ p : X × Bool, (if p.2 then (0 : ℝ) else 1) * s p.1 ∂PXY ∧
    C.fn = ∫ p : X × Bool, (if p.2 then (1 : ℝ) else 0) * (1 - s p.1) ∂PXY ∧
    C.tp = ∫ p : X × Bool, (if p.2 then (1 : ℝ) else 0) * s p.1 ∂PXY := by
  let Y : X × Bool → ℝ := fun p => if p.2 then 1 else 0
  have hY_meas : Measurable Y := measurable_boolToReal.comp measurable_snd
  have hY_int : Integrable Y PXY := integrable_unit PXY hY_meas (fun p => boolToReal_mem_Icc p.2)
  have h_pull (g : X → ℝ) (hg : Measurable g) (hgI : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
      ∫ p : X × Bool, Y p * g p.1 ∂PXY = ∫ x, η x * g x ∂(PXY.map Prod.fst) := by
    have hg₁ : StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance]
        (fun p : X × Bool => g p.1) := (hg.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hYg_int : Integrable (fun p : X × Bool => Y p * g p.1) PXY :=
      integrable_unit_prod PXY hY_meas (hg.comp measurable_fst)
        (fun p => boolToReal_mem_Icc p.2) (fun p => hgI p.1)
    have hpull := condExp_mul_of_stronglyMeasurable_right hg₁ hYg_int hY_int
    have hmap : ∫ x, η x * g x ∂(PXY.map Prod.fst) = ∫ p : X × Bool, η p.1 * g p.1 ∂PXY :=
      integral_map measurable_fst.aemeasurable (hη.mul hg).aestronglyMeasurable
    calc
      ∫ p : X × Bool, Y p * g p.1 ∂PXY
          = ∫ p : X × Bool,
              PXY[fun q => Y q * g q.1 | MeasurableSpace.comap Prod.fst inferInstance] p ∂PXY :=
            (integral_condExp condExp_fst_le).symm
      _ = ∫ p : X × Bool,
            PXY[Y | MeasurableSpace.comap Prod.fst inferInstance] p * g p.1 ∂PXY :=
          integral_congr_ae hpull
      _ = ∫ p : X × Bool, η p.1 * g p.1 ∂PXY :=
          integral_congr_ae (hreg.mono fun p hp => by dsimp only [Y]; rw [hp])
      _ = ∫ x, η x * g x ∂(PXY.map Prod.fst) := hmap.symm
  have h_neg_pull (g : X → ℝ) (hg : Measurable g) (hgI : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
      ∫ p : X × Bool, (if p.2 then (0 : ℝ) else 1) * g p.1 ∂PXY =
        ∫ x, (1 - η x) * g x ∂(PXY.map Prod.fst) := by
    have ig : Integrable (fun p : X × Bool => g p.1) PXY :=
      integrable_unit PXY (hg.comp measurable_fst) (fun p => hgI p.1)
    have iYg : Integrable (fun p : X × Bool => Y p * g p.1) PXY :=
      integrable_unit_prod PXY hY_meas (hg.comp measurable_fst)
        (fun p => boolToReal_mem_Icc p.2) (fun p => hgI p.1)
    have ig_map := integrable_unit (PXY.map Prod.fst) hg hgI
    have iηg_map := integrable_unit_prod (PXY.map Prod.fst) hη hg hηI hgI
    have hL : (fun p : X × Bool => (if p.2 then (0 : ℝ) else 1) * g p.1) =
        fun p => g p.1 - Y p * g p.1 := by ext ⟨x, y⟩; cases y <;> simp [Y]
    have hR : (fun x => (1 - η x) * g x) = fun x => g x - η x * g x := by ext x; ring
    have hsub1 := integral_sub ig iYg
    have hsub2 := integral_sub ig_map iηg_map
    have hmap : ∫ x, g x ∂(PXY.map Prod.fst) = ∫ p : X × Bool, g p.1 ∂PXY :=
      integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable
    rw [hL, hR, hsub1, hsub2, hmap, h_pull g hg hgI]
  have h1s_meas : Measurable (fun x => 1 - s x) := measurable_const.sub s.measurable
  have h1s_Icc : ∀ x, 1 - s x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨sub_nonneg.mpr (s.le_one x), sub_le_self 1 (s.nonneg x)⟩
  refine ⟨(h_neg_pull _ h1s_meas h1s_Icc).symm, (h_neg_pull s s.measurable s.mem_Icc).symm,
    (h_pull _ h1s_meas h1s_Icc).symm, (h_pull s s.measurable s.mem_Icc).symm⟩

end JointSpaceBridge

end ConfusionMatrix

/-! ### Regression-Thresholding Classifiers (RTCs) -/

section RTC

/-- Pointwise success probability of the regression-thresholding classifier with tie-breaking
probability `p` and threshold `t` applied to a regression score `η : X → ℝ`. -/
noncomputable def rtcScore {X : Type*} (p t : ℝ) (η : X → ℝ) (x : X) : ℝ :=
  if η x = t then p else if t < η x then 1 else 0

theorem rtcScore_def {X : Type*} (p t : ℝ) (η : X → ℝ) (x : X) :
    rtcScore p t η x = if η x = t then p else if t < η x then 1 else 0 := by rfl

theorem rtcScore_eq_indicator {X : Type*} (p t : ℝ) (η : X → ℝ) (x : X) :
    rtcScore p t η x = p * (if η x = t then 1 else 0) + (if t < η x then 1 else 0) := by
  rw [rtcScore_def]
  split_ifs with heq hlt <;> simp_all

@[simp]
theorem rtcScore_of_eq {X : Type*} {p t : ℝ} {η : X → ℝ} {x : X} (h : η x = t) :
    rtcScore p t η x = p := by simp [rtcScore_def, h]

@[simp]
theorem rtcScore_of_gt {X : Type*} {p t : ℝ} {η : X → ℝ} {x : X} (h : t < η x) :
    rtcScore p t η x = 1 := by simp [rtcScore_def, h, h.ne']

@[simp]
theorem rtcScore_of_lt {X : Type*} {p t : ℝ} {η : X → ℝ} {x : X} (h : η x < t) :
    rtcScore p t η x = 0 := by simp [rtcScore_def, h.ne, h.not_gt]

theorem rtcScore_mem_Icc {X : Type*} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) (η : X → ℝ)
    (x : X) : rtcScore p t η x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [rtcScore_def]
  split_ifs <;> simp [hp, zero_le_one]

@[fun_prop]
theorem measurable_rtcScore {X : Type*} [MeasurableSpace X] (p t : ℝ) {η : X → ℝ}
    (hη : Measurable η) : Measurable (rtcScore p t η) := by
  have heq : rtcScore p t η = fun x => if η x = t then p else if t < η x then 1 else 0 := by
    funext x; exact rtcScore_def p t η x
  rw [heq]
  exact Measurable.ite (hη (measurableSet_singleton t)) measurable_const
    (Measurable.ite (hη measurableSet_Ioi) measurable_const measurable_const)

/-- Regression-thresholding classifier (`RTC`) with tie-breaking probability `p ∈ [0, 1]` and
threshold `t ∈ [0, 1]` applied to a measurable regressor `η : X → ℝ`. -/
noncomputable def rtc {X : Type*} [MeasurableSpace X] (p t : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (_ht : t ∈ Set.Icc (0 : ℝ) 1) (η : X → ℝ) (hη : Measurable η) : StochasticClassifier X where
  toFun := rtcScore p t η
  measurable_toFun := measurable_rtcScore p t hη
  mem_Icc := rtcScore_mem_Icc hp t η

theorem rtc_def {X : Type*} [MeasurableSpace X] (p t : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (η : X → ℝ) (hη : Measurable η) :
    (rtc p t hp ht η hη : X → ℝ) = rtcScore p t η := by rfl

@[simp]
theorem rtc_apply {X : Type*} [MeasurableSpace X] (p t : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (η : X → ℝ) (hη : Measurable η) (x : X) :
    rtc p t hp ht η hη x = rtcScore p t η x := by rfl

/-- Classical Bayes classifier thresholding `η` deterministically at `1 / 2`. -/
noncomputable def bayesClassifier {X : Type*} [MeasurableSpace X] (η : X → ℝ) (hη : Measurable η) :
    StochasticClassifier X :=
  rtc 0 (1 / 2) ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ η hη

@[simp]
theorem bayesClassifier_apply {X : Type*} [MeasurableSpace X] (η : X → ℝ) (hη : Measurable η)
    (x : X) : bayesClassifier η hη x = if 1 / 2 < η x then 1 else 0 := by
  change rtcScore 0 (1 / 2) η x = if 1 / 2 < η x then 1 else 0
  rw [rtcScore_def]
  split_ifs with h1 h2
  · linarith
  · rfl
  · rfl
  · rfl

end RTC

end Papers.arxiv_2107_01777
