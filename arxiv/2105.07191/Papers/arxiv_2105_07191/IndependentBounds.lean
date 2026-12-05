module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit N. Kumar, "Bounds on Negative Binomial
   Approximation to Call Function", arXiv:2105.07191, https://arxiv.org/abs/2105.07191. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07191.SteinNonuniformBounds
public import PaperLib.Probability.Distributions.DiscreteTotalVariation
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Independence.Integration

/-!
# Negative Binomial Approximation Bounds for Sums of Independent Random Variables

This module formalizes Theorem 3.2 (`10:th2`) of Amit N. Kumar, *Bounds on Negative Binomial
Approximation to Call Function*, establishing uniform and non-uniform Stein-operator bounds for
sums `V = ∑_{i ∈ J} ζ_i` of independent `ℕ`-valued random variables under mean matching and under
mean-and-variance matching. Specializations to Bernoulli and geometric summands and the Section 4
CDO pricing application live in `Papers.arxiv_2105_07191.SpecialCasesAndCDO`.

## Main definitions

* `Papers.arxiv_2105_07191.leaveOneSum` and `Papers.arxiv_2105_07191.indepTotalSum`:
  leave-one-out partial sum `V_i = ∑_{j ∈ J \ {i}} ζ_j` and total sum `V = ∑_{j ∈ J} ζ_j`.
* `Papers.arxiv_2105_07191.bpDelta` and `Papers.arxiv_2105_07191.bpDeltaMax`:
  Brown–Phillips smoothness parameters `δ_j = min(1/2, 1 - d_{TV}(ζ_j, ζ_j + 1))` and
  `δ^* = max_{j ∈ J} δ_j`.
* `Papers.arxiv_2105_07191.indepMeanFactor` and `Papers.arxiv_2105_07191.indepMeanVarFactor`:
  first-order and second-order bound factors `U_J^*` from Theorem 3.2.

## Main results

* `Papers.arxiv_2105_07191.uniform_bound_independent_mean`,
  `Papers.arxiv_2105_07191.nonuniform_bound_independent_mean`,
  `Papers.arxiv_2105_07191.uniform_bound_independent_mean_var`, and
  `Papers.arxiv_2105_07191.nonuniform_bound_independent_mean_var`: Theorem 3.2 uniform and
  non-uniform bounds under mean matching and mean-and-variance matching.

## References

* Amit N. Kumar, *Bounds on Negative Binomial Approximation to Call Function*, Section 3
  (Theorem 3.2).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2105_07191

/-! ### Leave-one-out sums, smoothness parameters, and Theorem 3.2 factors -/

/-- Leave-one-out partial sum `V_i(ω) = ∑_{j ∈ J \ {i}} ζ_j(ω)`. -/
def leaveOneSum {ι Ω : Type*} [DecidableEq ι] (J : Finset ι) (ζ : ι → Ω → ℕ)
    (i : ι) (ω : Ω) : ℕ :=
  ∑ j ∈ J.erase i, ζ j ω

/-- Definitional unfolding of `leaveOneSum`. -/
theorem leaveOneSum_def {ι Ω : Type*} [DecidableEq ι] (J : Finset ι) (ζ : ι → Ω → ℕ) (i : ι) :
    leaveOneSum J ζ i = fun ω ↦ ∑ j ∈ J.erase i, ζ j ω := by
  rfl

/-- Evaluation of `leaveOneSum` at a point `ω`. -/
@[simp]
theorem leaveOneSum_apply {ι Ω : Type*} [DecidableEq ι] (J : Finset ι) (ζ : ι → Ω → ℕ)
    (i : ι) (ω : Ω) :
    leaveOneSum J ζ i ω = ∑ j ∈ J.erase i, ζ j ω := by
  rfl

/-- Total sum `V(ω) = ∑_{j ∈ J} ζ_j(ω)` of an independent family indexed by `J`. -/
def indepTotalSum {ι Ω : Type*} (J : Finset ι) (ζ : ι → Ω → ℕ) (ω : Ω) : ℕ :=
  ∑ j ∈ J, ζ j ω

/-- Definitional unfolding of `indepTotalSum`. -/
theorem indepTotalSum_def {ι Ω : Type*} (J : Finset ι) (ζ : ι → Ω → ℕ) :
    indepTotalSum J ζ = fun ω ↦ ∑ j ∈ J, ζ j ω := by
  rfl

/-- Evaluation of `indepTotalSum` at a point `ω`. -/
@[simp]
theorem indepTotalSum_apply {ι Ω : Type*} (J : Finset ι) (ζ : ι → Ω → ℕ) (ω : Ω) :
    indepTotalSum J ζ ω = ∑ j ∈ J, ζ j ω := by
  rfl

/-- Brown–Phillips smoothness parameter `δ_X = min(1/2, 1 - d_{TV}(X, X + 1))`. -/
def bpDelta {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℕ) : ℝ :=
  min (1 / 2 : ℝ) (1 - ProbabilityTheory.unitShiftTvDist (P.map X) / 2)

/-- Definitional unfolding of `bpDelta`. -/
theorem bpDelta_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℕ) :
    bpDelta P X = min (1 / 2 : ℝ) (1 - ProbabilityTheory.unitShiftTvDist (P.map X) / 2) := by
  rfl

/-- Maximum Brown–Phillips smoothness parameter `δ^* = max_{j ∈ J} δ_j` (with `0` for `J = ∅`). -/
def bpDeltaMax {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (J : Finset ι)
    (ζ : ι → Ω → ℕ) : ℝ :=
  J.fold max 0 (fun i ↦ bpDelta P (ζ i))

/-- Definitional unfolding of `bpDeltaMax`. -/
theorem bpDeltaMax_def {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (J : Finset ι)
    (ζ : ι → Ω → ℕ) :
    bpDeltaMax P J ζ = J.fold max 0 (fun i ↦ bpDelta P (ζ i)) := by
  rfl

/-- First-order bound factor `U_J^*` from Theorem 3.2 under mean matching `μ_{N_{r,p}} = μ_V`. -/
def indepMeanFactor {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (J : Finset ι) (ζ : ι → Ω → ℕ) (p : ℝ) : ℝ :=
  ∑ i ∈ J, ∑' k : ℕ,
    ((k + 1 : ℕ) : ℝ) *
      |(p * (∫ ω, (ζ i ω : ℝ) ∂P) + (1 - p) * ((k + 1 : ℕ) : ℝ)) *
          P.real {ω | ζ i ω = k + 1} -
        ((k + 2 : ℕ) : ℝ) * P.real {ω | ζ i ω = k + 2}|

/-- Definitional unfolding of `indepMeanFactor`. -/
theorem indepMeanFactor_def {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (J : Finset ι) (ζ : ι → Ω → ℕ) (p : ℝ) :
    indepMeanFactor P J ζ p =
      ∑ i ∈ J, ∑' k : ℕ,
        ((k + 1 : ℕ) : ℝ) *
          |(p * (∫ ω, (ζ i ω : ℝ) ∂P) + (1 - p) * ((k + 1 : ℕ) : ℝ)) *
              P.real {ω | ζ i ω = k + 1} -
            ((k + 2 : ℕ) : ℝ) * P.real {ω | ζ i ω = k + 2}| := by
  rfl

/-- Second-order bound factor `U_J^*` from Theorem 3.2 under mean and variance matching
`μ_{N_{r,p}} = μ_V` and `σ_{N_{r,p}} = σ_V`. -/
def indepMeanVarFactor {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (J : Finset ι) (ζ : ι → Ω → ℕ) (p : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) *
    Real.rpow (1 / 4 + ∑ j ∈ J, bpDelta P (ζ j) - bpDeltaMax P J ζ) (-(1 / 2 : ℝ)) *
    (∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) ∂P) *
      |p * (∫ ω, (ζ i ω : ℝ) ∂P) ^ 2 + (1 - p) * (∫ ω, (ζ i ω : ℝ) ^ 2 ∂P) -
        ∫ ω, (ζ i ω : ℝ) * ((ζ i ω : ℝ) - 1) ∂P| +
     ∑ i ∈ J, ∑' k : ℕ,
      (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℝ) / 2 *
        |(p * (∫ ω, (ζ i ω : ℝ) ∂P) + (1 - p) * ((k + 2 : ℕ) : ℝ)) *
            P.real {ω | ζ i ω = k + 2} -
          ((k + 3 : ℕ) : ℝ) * P.real {ω | ζ i ω = k + 3}|)

/-- Definitional unfolding of `indepMeanVarFactor`. -/
theorem indepMeanVarFactor_def {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (J : Finset ι) (ζ : ι → Ω → ℕ) (p : ℝ) :
    indepMeanVarFactor P J ζ p =
      Real.sqrt (2 / Real.pi) *
        Real.rpow (1 / 4 + ∑ j ∈ J, bpDelta P (ζ j) - bpDeltaMax P J ζ) (-(1 / 2 : ℝ)) *
        (∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) ∂P) *
          |p * (∫ ω, (ζ i ω : ℝ) ∂P) ^ 2 + (1 - p) * (∫ ω, (ζ i ω : ℝ) ^ 2 ∂P) -
            ∫ ω, (ζ i ω : ℝ) * ((ζ i ω : ℝ) - 1) ∂P| +
         ∑ i ∈ J, ∑' k : ℕ,
          (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℝ) / 2 *
            |(p * (∫ ω, (ζ i ω : ℝ) ∂P) + (1 - p) * ((k + 2 : ℕ) : ℝ)) *
                P.real {ω | ζ i ω = k + 2} -
              ((k + 3 : ℕ) : ℝ) * P.real {ω | ζ i ω = k + 3}|) := by
  rfl

/-! ### Smoothness and non-negativity lemmas -/

private lemma bpDelta_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hXm : Measurable X) :
    0 ≤ bpDelta P X := by
  have : AEMeasurable X P := hXm.aemeasurable
  have hle2 : ProbabilityTheory.unitShiftTvDist (P.map X) ≤ 2 :=
    ProbabilityTheory.unitShiftTvDist_le_two _
  rw [bpDelta_def]; exact le_min (by norm_num) (by linarith)

private lemma bpDelta_le_bpDeltaMax {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {J : Finset ι} (ζ : ι → Ω → ℕ) {i : ι} (hi : i ∈ J) :
    bpDelta P (ζ i) ≤ bpDeltaMax P J ζ := by
  rw [bpDeltaMax_def]; exact (Finset.le_fold_max _).mpr (Or.inr ⟨i, hi, le_rfl⟩)

private lemma bpDeltaMax_eq_zero_or_exists {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (J : Finset ι) (ζ : ι → Ω → ℕ) :
    bpDeltaMax P J ζ = 0 ∨ ∃ i ∈ J, bpDeltaMax P J ζ = bpDelta P (ζ i) := by
  induction J using Finset.cons_induction_on with
  | empty => left; simp [bpDeltaMax_def]
  | @cons a s ha ih =>
    simp only [bpDeltaMax_def, Finset.fold_cons] at ih ⊢
    rcases ih with h0 | ⟨i, hi, hi_eq⟩
    · rw [h0]
      rcases le_total (bpDelta P (ζ a)) 0 with hle | hge
      · left; exact max_eq_right hle
      · right; exact ⟨a, Finset.mem_cons_self a s, max_eq_left hge⟩
    · rcases le_total (bpDelta P (ζ a)) (s.fold max 0 (fun i ↦ bpDelta P (ζ i))) with hle | hge
      · right; exact ⟨i, Finset.mem_cons_of_mem hi, (max_eq_right hle).trans hi_eq⟩
      · right; exact ⟨a, Finset.mem_cons_self a s, max_eq_left hge⟩

private lemma bpDelta_sum_sub_max_nonneg {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Finset ι} {ζ : ι → Ω → ℕ} (h_meas : ∀ i ∈ J, Measurable (ζ i)) :
    0 ≤ ∑ j ∈ J, bpDelta P (ζ j) - bpDeltaMax P J ζ := by
  classical
  rcases bpDeltaMax_eq_zero_or_exists P J ζ with h0 | ⟨i, hi, hi_eq⟩
  · rw [h0, sub_zero]
    exact Finset.sum_nonneg fun j hj ↦ bpDelta_nonneg (h_meas j hj)
  · rw [hi_eq, ← Finset.add_sum_erase J (fun j ↦ bpDelta P (ζ j)) hi]
    have htail : 0 ≤ ∑ j ∈ J.erase i, bpDelta P (ζ j) :=
      Finset.sum_nonneg fun j hj ↦ bpDelta_nonneg (h_meas j (Finset.mem_of_mem_erase hj))
    linarith

/-- Non-negativity of `indepMeanFactor`. -/
theorem indepMeanFactor_nonneg {ι Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (J : Finset ι) (ζ : ι → Ω → ℕ) (p : ℝ) :
    0 ≤ indepMeanFactor P J ζ p := by
  rw [indepMeanFactor_def]
  exact Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
    mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

/-- Non-negativity of `indepMeanVarFactor`. -/
theorem indepMeanVarFactor_nonneg {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι} {ζ : ι → Ω → ℕ}
    (h_meas : ∀ i ∈ J, Measurable (ζ i)) (p : ℝ) :
    0 ≤ indepMeanVarFactor P J ζ p := by
  rw [indepMeanVarFactor_def]
  have hdiff := bpDelta_sum_sub_max_nonneg (P := P) h_meas
  refine mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith) _)) ?_
  exact add_nonneg
    (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) (abs_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (by positivity) (abs_nonneg _))

/-! ### Auxiliary integrability, independence, and series-conditioning lemmas -/

private lemma aestronglyMeasurable_of_discrete {Ω α : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {f : Ω → α} (hf : Measurable f) (φ : α → ℝ) :
    AEStronglyMeasurable (fun ω ↦ φ (f ω)) P :=
  (Measurable.of_discrete.comp hf).aestronglyMeasurable

private lemma measurable_indepTotalSum {ι Ω : Type*} [MeasurableSpace Ω] {J : Finset ι}
    {ζ : ι → Ω → ℕ} (h_meas : ∀ i ∈ J, Measurable (ζ i)) :
    Measurable (indepTotalSum J ζ) :=
  Finset.measurable_sum J h_meas

private lemma measurable_leaveOneSum {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {J : Finset ι} {ζ : ι → Ω → ℕ} (h_meas : ∀ i ∈ J, Measurable (ζ i)) (i : ι) :
    Measurable (leaveOneSum J ζ i) :=
  Finset.measurable_sum (J.erase i) fun j hj ↦ h_meas j (Finset.mem_of_mem_erase hj)

private lemma indepTotalSum_eq_leaveOneSum_add {ι Ω : Type*} [DecidableEq ι] (J : Finset ι)
    (ζ : ι → Ω → ℕ) {i : ι} (hi : i ∈ J) (ω : Ω) :
    indepTotalSum J ζ ω = leaveOneSum J ζ i ω + ζ i ω := by
  simp only [indepTotalSum_apply, leaveOneSum_apply]
  exact (Finset.add_sum_erase J (fun j ↦ ζ j ω) hi).symm.trans (Nat.add_comm _ _)

private lemma indep_ζ_leaveOneSum {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} {J : Finset ι} {ζ : ι → Ω → ℕ}
    (h_indep : ProbabilityTheory.iIndepFun ζ P)
    (h_meas : ∀ i ∈ J, Measurable (ζ i)) {i : ι} (hi : i ∈ J) :
    ProbabilityTheory.IndepFun (ζ i) (leaveOneSum J ζ i) P := by
  have hind := (h_indep.restrict J).indepFun_finsetSum_of_notMem
    (f := fun j : J ↦ ζ j.1) (fun j ↦ h_meas j.1 j.2)
    (s := (J.erase i).subtype (· ∈ J)) (i := ⟨i, hi⟩) (by simp)
  have hsum_eq : (∑ j ∈ (J.erase i).subtype (· ∈ J), ζ j.1) = leaveOneSum J ζ i := by
    funext ω
    simp only [Finset.sum_apply, leaveOneSum_apply]
    rw [Finset.sum_subtype_eq_sum_filter (f := fun j ↦ ζ j ω),
      Finset.filter_eq_self.2 (fun j hj ↦ Finset.erase_subset i J hj)]
  rw [hsum_eq] at hind
  exact hind.symm

private lemma integral_comp_natCast_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} (hXm : Measurable X) {f : ℕ → ℝ}
    (hf : Integrable (fun ω ↦ f (X ω)) P) :
    ∫ ω, f (X ω) ∂P = ∑' k : ℕ, P.real {ω | X ω = k} * f k := by
  have hf_map : Integrable f (P.map X) :=
    (integrable_map_measure (Measurable.aestronglyMeasurable measurable_from_top)
      hXm.aemeasurable).mpr hf
  rw [← integral_map hXm.aemeasurable (Measurable.aestronglyMeasurable measurable_from_top),
    integral_countable hf_map]
  refine tsum_congr fun k ↦ ?_
  have hset : (P.map X).real {k} = P.real {ω | X ω = k} := by
    simp [Measure.real, Measure.map_apply hXm (measurableSet_singleton k), Set.preimage]
  rw [smul_eq_mul, hset]

private lemma indep_integral_mul_natCast {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℕ} (hXY : ProbabilityTheory.IndepFun X Y P)
    (hXm : Measurable X) (hYm : Measurable Y) (f g : ℕ → ℝ) :
    ∫ ω, f (X ω) * g (Y ω) ∂P = (∫ ω, f (X ω) ∂P) * (∫ ω, g (Y ω) ∂P) :=
  (hXY.comp Measurable.of_discrete Measurable.of_discrete).integral_fun_mul_eq_mul_integral
    (aestronglyMeasurable_of_discrete hXm f) (aestronglyMeasurable_of_discrete hYm g)

private lemma integrable_natCast_pow_of_cube {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hXm : Measurable X)
    (hX3 : Integrable (fun ω ↦ (X ω : ℝ) ^ 3) P) (d : ℕ) (hd : d ≤ 3) :
    Integrable (fun ω ↦ (X ω : ℝ) ^ d) P := by
  refine (hX3.add (integrable_const (1 : ℝ))).mono'
    (aestronglyMeasurable_of_discrete hXm fun n ↦ (n : ℝ) ^ d)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) d)]
  have hx : (0 : ℝ) ≤ (X ω : ℝ) := Nat.cast_nonneg _
  dsimp only [Pi.add_apply]
  interval_cases d
  · simp
  · simp only [pow_one]; nlinarith [sq_nonneg ((X ω : ℝ) - 1)]
  · nlinarith [sq_nonneg ((X ω : ℝ) - 1)]
  · linarith

private lemma integrable_natCast_of_cube {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hXm : Measurable X)
    (hX3 : Integrable (fun ω ↦ (X ω : ℝ) ^ 3) P) :
    Integrable (fun ω ↦ (X ω : ℝ)) P := by
  simpa using integrable_natCast_pow_of_cube hXm hX3 1 (by omega)

private lemma integrable_natCast_sq_of_cube {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hXm : Measurable X)
    (hX3 : Integrable (fun ω ↦ (X ω : ℝ) ^ 3) P) :
    Integrable (fun ω ↦ (X ω : ℝ) ^ 2) P :=
  integrable_natCast_pow_of_cube hXm hX3 2 (by omega)

private lemma summable_probReal_mul_natCast_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hXm : Measurable X)
    (hX3 : Integrable (fun ω ↦ (X ω : ℝ) ^ 3) P) (d : ℕ) (hd : d ≤ 3) :
    Summable (fun k : ℕ ↦ P.real {ω | X ω = k} * (k : ℝ) ^ d) := by
  have hf_map : Integrable (fun k : ℕ ↦ (k : ℝ) ^ d) (P.map X) :=
    (integrable_map_measure (Measurable.aestronglyMeasurable measurable_from_top)
      hXm.aemeasurable).mpr (integrable_natCast_pow_of_cube hXm hX3 d hd)
  rw [← Measure.sum_smul_dirac (P.map X)] at hf_map
  refine hf_map.summable_of_dirac.congr fun k ↦ ?_
  have hset : (P.map X).real {k} = P.real {ω | X ω = k} := by
    simp [Measure.real, Measure.map_apply hXm (measurableSet_singleton k), Set.preimage]
  rw [← hset, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg k) d), Measure.real]

private lemma integrable_fwdDiff_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℕ} (hYm : Measurable Y) {g : ℕ → ℝ} {M : ℝ}
    (hfwd : ∀ k ≥ 1, |fwdDiff g k| ≤ M) (m : ℕ) :
    Integrable (fun ω ↦ fwdDiff g (Y ω + m + 1)) P :=
  Integrable.of_bound (aestronglyMeasurable_of_discrete hYm fun v ↦ fwdDiff g (v + m + 1)) M
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hfwd _ (by omega))

private lemma integrable_natCast_mul_fwdDiff_range {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℕ} (hXm : Measurable X) (hYm : Measurable Y) {p_deg : ℕ}
    (hXp : Integrable (fun ω ↦ (X ω : ℝ) ^ p_deg) P) (hp2 : 2 ≤ p_deg)
    {g : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hfwd : ∀ k ≥ 1, |fwdDiff g k| ≤ M)
    (len : ℕ → ℕ) (hlen : ∀ k, len k ≤ k) (shift : Bool) :
    Integrable (fun ω ↦ (X ω : ℝ) * ∑ j ∈ Finset.range (len (X ω)),
      (if shift then fwdDiff g (Y ω + j + 1) - fwdDiff g (Y ω + 1)
       else fwdDiff g (Y ω + j + 1))) P := by
  let c : ℝ := if shift then 2 * M else M
  have hc : 0 ≤ c := by dsimp [c]; split_ifs <;> linarith
  refine (hXp.mul_const c).mono'
    (aestronglyMeasurable_of_discrete (hXm.prodMk hYm) fun t ↦
      (t.1 : ℝ) * ∑ j ∈ Finset.range (len t.1),
        (if shift then fwdDiff g (t.2 + j + 1) - fwdDiff g (t.2 + 1)
         else fwdDiff g (t.2 + j + 1)))
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have hsum_le :
      |∑ j ∈ Finset.range (len (X ω)),
        (if shift then fwdDiff g (Y ω + j + 1) - fwdDiff g (Y ω + 1)
         else fwdDiff g (Y ω + j + 1))| ≤ (X ω : ℝ) * c := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ j ∈ Finset.range (len (X ω)),
          |if shift then fwdDiff g (Y ω + j + 1) - fwdDiff g (Y ω + 1)
           else fwdDiff g (Y ω + j + 1)| ≤
        ∑ _j ∈ Finset.range (len (X ω)), c := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          dsimp [c]; split_ifs
          · have h1 : |fwdDiff g (Y ω + j + 1)| ≤ M := hfwd _ (by omega)
            have h2 : |fwdDiff g (Y ω + 1)| ≤ M := hfwd _ (by omega)
            exact (abs_sub _ _).trans (by linarith)
          · exact hfwd _ (by omega)
      _ = (len (X ω) : ℝ) * c := by simp
      _ ≤ (X ω : ℝ) * c := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hlen _)) hc
  have hpow : (X ω : ℝ) ^ 2 ≤ (X ω : ℝ) ^ p_deg := by
    rcases eq_or_lt_of_le (Nat.zero_le (X ω)) with h0 | hpos
    · rw [← h0, Nat.cast_zero, zero_pow (by norm_num), zero_pow (by omega)]
    · exact pow_le_pow_right₀ (by exact_mod_cast hpos) hp2
  calc
    (X ω : ℝ) * |∑ j ∈ Finset.range (len (X ω)), _| ≤ (X ω : ℝ) * ((X ω : ℝ) * c) :=
      mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
    _ = (X ω : ℝ) ^ 2 * c := by ring
    _ ≤ (X ω : ℝ) ^ p_deg * c := mul_le_mul_of_nonneg_right hpow hc

private lemma integral_mul_indep_kernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℕ} (hXY : ProbabilityTheory.IndepFun X Y P)
    (hXm : Measurable X) (hYm : Measurable Y)
    {f : ℕ → ℝ} {φ : ℕ → ℕ → ℝ} {S : ℕ → ℝ}
    (hS : ∀ k : ℕ, (∫ ω, φ k (Y ω) ∂P) = S k)
    (hL_int : Integrable (fun ω ↦ f (X ω) * φ (X ω) (Y ω)) P)
    (hR_int : Integrable (fun ω ↦ f (X ω) * S (X ω)) P) :
    (∫ ω, f (X ω) * φ (X ω) (Y ω) ∂P) = ∫ ω, f (X ω) * S (X ω) ∂P := by
  have hpart : (⋃ k : ℕ, {ω | X ω = k}) = Set.univ := by ext ω; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ ↦ {ω | X ω = k}) := by
    intro a b hab; rw [Function.onFun, Set.disjoint_left]
    intro ω ha hb; exact hab (ha.symm.trans hb)
  have hmeas_sets : ∀ k : ℕ, MeasurableSet {ω | X ω = k} :=
    fun k ↦ hXm (measurableSet_singleton k)
  have hhas := MeasureTheory.hasSum_integral_iUnion hmeas_sets hdisj
    (by rw [hpart]; exact hL_int.integrableOn)
  rw [hpart, setIntegral_univ] at hhas
  have hR' : (∫ ω, f (X ω) * S (X ω) ∂P) = ∑' k : ℕ, P.real {ω | X ω = k} * (f k * S k) :=
    integral_comp_natCast_eq_tsum hXm (f := fun n ↦ f n * S n) hR_int
  rw [← hhas.tsum_eq, hR']
  refine tsum_congr fun k ↦ ?_
  have h_inner :
      (∫ ω, (if X ω = k then (1 : ℝ) else 0) * (f k * φ k (Y ω)) ∂P) =
        P.real {ω | X ω = k} * (f k * S k) := by
    rw [indep_integral_mul_natCast hXY hXm hYm (fun n ↦ if n = k then (1 : ℝ) else 0)
      (fun v ↦ f k * φ k v)]
    have h_ind : (∫ ω, (if X ω = k then (1 : ℝ) else 0) ∂P) = P.real {ω | X ω = k} := by
      have hfun : (fun ω ↦ if X ω = k then (1 : ℝ) else 0) = {ω | X ω = k}.indicator 1 := by
        funext ω; simp [Set.indicator]
      rw [hfun, integral_indicator_one (hmeas_sets k)]
    rw [h_ind, integral_const_mul, hS k]
  rw [← h_inner, ← integral_indicator (hmeas_sets k)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  by_cases hω : X ω = k <;> simp [hω]

/-! ### Unified series-regrouping and conditioning proofs for Theorem 3.2 -/

private lemma series_regroup_order {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hXm : Measurable X)
    (hX3 : Integrable (fun ω ↦ (X ω : ℝ) ^ 3) P) (p : ℝ) {S : ℕ → ℝ} {w : ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (s d : ℕ) (hs : 1 ≤ s) (hd : d ≤ 2)
    (hS_vanish : ∀ k < s, S k = 0)
    (hw_nonneg : ∀ k : ℕ, 0 ≤ w k)
    (hw_le : ∀ k : ℕ, w k ≤ (k : ℝ) ^ d)
    (hS_bound : ∀ k : ℕ, |S k| ≤ w k * B) :
    |p * (∫ ω, (X ω : ℝ) ∂P) * (∫ ω, S (X ω) ∂P) +
        (1 - p) * (∫ ω, (X ω : ℝ) * S (X ω) ∂P) -
        ∫ ω, (X ω : ℝ) * S (X ω - 1) ∂P| ≤
      B * ∑' k : ℕ, w (k + s) *
        |(p * (∫ ω, (X ω : ℝ) ∂P) + (1 - p) * ((k + s : ℕ) : ℝ)) * P.real {ω | X ω = k + s} -
          ((k + s + 1 : ℕ) : ℝ) * P.real {ω | X ω = k + s + 1}| := by
  let μ : ℝ := ∫ ω, (X ω : ℝ) ∂P
  let γ : ℕ → ℝ := fun k ↦ P.real {ω | X ω = k}
  have hS_pow (k : ℕ) : |S k| ≤ B * (k : ℝ) ^ d :=
    (hS_bound k).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hw_le k) hB)
  have hXd := integrable_natCast_pow_of_cube hXm hX3 d (by omega)
  have hXd1 := integrable_natCast_pow_of_cube hXm hX3 (d + 1) (by omega)
  have hSX_int : Integrable (fun ω ↦ S (X ω)) P :=
    (hXd.mul_const B).mono' (aestronglyMeasurable_of_discrete hXm S)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (hS_pow _).trans_eq (mul_comm _ _))
  have hXSX_int : Integrable (fun ω ↦ (X ω : ℝ) * S (X ω)) P := by
    refine (hXd1.mul_const B).mono' (aestronglyMeasurable_of_discrete hXm fun k ↦ (k : ℝ) * S k)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), pow_succ']
    exact (mul_le_mul_of_nonneg_left (hS_pow _) (Nat.cast_nonneg _)).trans_eq (by ring)
  have hXSX1_int : Integrable (fun ω ↦ (X ω : ℝ) * S (X ω - 1)) P := by
    refine (hXd1.mul_const B).mono'
      (aestronglyMeasurable_of_discrete hXm fun k ↦ (k : ℝ) * S (k - 1))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), pow_succ']
    have hsub_le : ((X ω - 1 : ℕ) : ℝ) ^ d ≤ (X ω : ℝ) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le (X ω) 1) d
    exact (mul_le_mul_of_nonneg_left ((hS_pow _).trans (mul_le_mul_of_nonneg_left hsub_le hB))
      (Nat.cast_nonneg _)).trans_eq (by ring)
  have hsum_d := summable_probReal_mul_natCast_pow hXm hX3 d (by omega)
  have hsum_d1 := summable_probReal_mul_natCast_pow hXm hX3 (d + 1) (by omega)
  have hs1 : Summable (fun k : ℕ ↦ γ k * S k) :=
    (hsum_d.mul_left B).of_norm_bounded fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
      exact (mul_le_mul_of_nonneg_left (hS_pow k) measureReal_nonneg).trans_eq (by ring)
  have hs2 : Summable (fun k : ℕ ↦ γ k * ((k : ℝ) * S k)) :=
    (hsum_d1.mul_left B).of_norm_bounded fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg k), pow_succ']
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hS_pow k) (Nat.cast_nonneg k))
        measureReal_nonneg).trans_eq (by ring)
  have hs3 : Summable (fun k : ℕ ↦ γ k * ((k : ℝ) * S (k - 1))) :=
    (hsum_d1.mul_left B).of_norm_bounded fun k ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg k), pow_succ']
      have hsub_le : ((k - 1 : ℕ) : ℝ) ^ d ≤ (k : ℝ) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le k 1) d
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((hS_pow (k - 1)).trans (mul_le_mul_of_nonneg_left hsub_le hB)) (Nat.cast_nonneg k))
        measureReal_nonneg).trans_eq (by ring)
  have heq1 : (∫ ω, S (X ω) ∂P) = ∑' k : ℕ, γ (k + s) * S (k + s) := by
    rw [integral_comp_natCast_eq_tsum hXm hSX_int, ← hs1.sum_add_tsum_nat_add s]
    have hfin0 : ∑ k ∈ Finset.range s, γ k * S k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [hS_vanish k (Finset.mem_range.mp hk)]
    rw [hfin0, zero_add]
  have heq2 :
      (∫ ω, (X ω : ℝ) * S (X ω) ∂P) = ∑' k : ℕ, γ (k + s) * (((k + s : ℕ) : ℝ) * S (k + s)) := by
    rw [integral_comp_natCast_eq_tsum hXm (f := fun k : ℕ ↦ (k : ℝ) * S k) hXSX_int,
      ← hs2.sum_add_tsum_nat_add s]
    have hfin0 : ∑ k ∈ Finset.range s, γ k * ((k : ℝ) * S k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [hS_vanish k (Finset.mem_range.mp hk)]
    rw [hfin0, zero_add]
  have heq3 :
      (∫ ω, (X ω : ℝ) * S (X ω - 1) ∂P) =
        ∑' k : ℕ, γ (k + s + 1) * (((k + s + 1 : ℕ) : ℝ) * S (k + s)) := by
    rw [integral_comp_natCast_eq_tsum hXm (f := fun k : ℕ ↦ (k : ℝ) * S (k - 1)) hXSX1_int,
      ← hs3.sum_add_tsum_nat_add (s + 1)]
    have hfin0 : ∑ k ∈ Finset.range (s + 1), γ k * ((k : ℝ) * S (k - 1)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hk_lt : k < s + 1 := Finset.mem_range.mp hk
        rcases eq_or_ne k 0 with rfl | hk0
        · simp
        · simp [hS_vanish (k - 1) (by omega)]
    rw [hfin0, zero_add]
    exact tsum_congr fun k ↦ by
      have h1 : k + (s + 1) = k + s + 1 := by omega
      have h2 : k + s + 1 - 1 = k + s := by omega
      rw [h1, h2]
  have hs1_shift : Summable (fun k : ℕ ↦ γ (k + s) * S (k + s)) :=
    ((summable_nat_add_iff s).mpr hs1).congr fun k ↦ by rw [Nat.add_comm]
  have hs2_shift : Summable (fun k : ℕ ↦ γ (k + s) * (((k + s : ℕ) : ℝ) * S (k + s))) :=
    ((summable_nat_add_iff s).mpr hs2).congr fun k ↦ by rw [Nat.add_comm]
  have hs3_shift : Summable (fun k : ℕ ↦ γ (k + s + 1) * (((k + s + 1 : ℕ) : ℝ) * S (k + s))) :=
    ((summable_nat_add_iff (s + 1)).mpr hs3).congr fun k ↦ by
      have h1 : k + (s + 1) = k + s + 1 := by omega
      have h2 : k + s + 1 - 1 = k + s := by omega
      rw [h1, h2]
  have hcomb :
      p * μ * (∫ ω, S (X ω) ∂P) + (1 - p) * (∫ ω, (X ω : ℝ) * S (X ω) ∂P) -
        (∫ ω, (X ω : ℝ) * S (X ω - 1) ∂P) =
      ∑' k : ℕ,
        ((p * μ + (1 - p) * ((k + s : ℕ) : ℝ)) * γ (k + s) -
          ((k + s + 1 : ℕ) : ℝ) * γ (k + s + 1)) * S (k + s) := by
    rw [heq1, heq2, heq3, ← tsum_mul_left, ← tsum_mul_left,
      ← (hs1_shift.mul_left (p * μ)).tsum_add (hs2_shift.mul_left (1 - p)),
      ← ((hs1_shift.mul_left (p * μ)).add (hs2_shift.mul_left (1 - p))).tsum_sub hs3_shift]
    exact tsum_congr fun k ↦ by ring
  rw [hcomb]
  have hdom :
      Summable (fun k : ℕ ↦
        B * (w (k + s) *
          |(p * μ + (1 - p) * ((k + s : ℕ) : ℝ)) * γ (k + s) -
            ((k + s + 1 : ℕ) : ℝ) * γ (k + s + 1)|)) := by
    have h_a : Summable (fun k : ℕ ↦ γ (k + s) * ((k + s : ℕ) : ℝ) ^ d) :=
      ((summable_nat_add_iff s).mpr hsum_d).congr fun k ↦ by rw [Nat.add_comm]
    have h_b : Summable (fun k : ℕ ↦ γ (k + s) * ((k + s : ℕ) : ℝ) ^ (d + 1)) :=
      ((summable_nat_add_iff s).mpr hsum_d1).congr fun k ↦ by rw [Nat.add_comm]
    have h_c : Summable (fun k : ℕ ↦ γ (k + s + 1) * ((k + s + 1 : ℕ) : ℝ) ^ (d + 1)) :=
      ((summable_nat_add_iff (s + 1)).mpr hsum_d1).congr fun k ↦ by
        have h1 : k + (s + 1) = k + s + 1 := by omega
        rw [h1]
    have hsum_all :=
      ((h_a.mul_left (B * |p * μ|)).add (h_b.mul_left (B * |1 - p|))).add (h_c.mul_left B)
    refine hsum_all.of_nonneg_of_le
      (fun k ↦ mul_nonneg hB (mul_nonneg (hw_nonneg _) (abs_nonneg _))) fun k ↦ ?_
    have hk_le : ((k + s : ℕ) : ℝ) ≤ ((k + s + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hpow_le : ((k + s : ℕ) : ℝ) ^ d ≤ ((k + s + 1 : ℕ) : ℝ) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le d
    have hterm_abs :
        |(p * μ + (1 - p) * ((k + s : ℕ) : ℝ)) * γ (k + s) -
            ((k + s + 1 : ℕ) : ℝ) * γ (k + s + 1)| ≤
          (|p * μ| + |1 - p| * ((k + s : ℕ) : ℝ)) * γ (k + s) +
            ((k + s + 1 : ℕ) : ℝ) * γ (k + s + 1) := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg measureReal_nonneg]
        refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) measureReal_nonneg
        have hcast : |((k + s : ℕ) : ℝ)| = ((k + s : ℕ) : ℝ) :=
          abs_of_nonneg (Nat.cast_nonneg _)
        rw [abs_mul (1 - p), hcast]
      · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg measureReal_nonneg]
    have hprod_le :
        w (k + s) *
            |(p * μ + (1 - p) * ((k + s : ℕ) : ℝ)) * γ (k + s) -
              ((k + s + 1 : ℕ) : ℝ) * γ (k + s + 1)| ≤
          |p * μ| * (γ (k + s) * ((k + s : ℕ) : ℝ) ^ d) +
            |1 - p| * (γ (k + s) * ((k + s : ℕ) : ℝ) ^ (d + 1)) +
            γ (k + s + 1) * ((k + s + 1 : ℕ) : ℝ) ^ (d + 1) := by
      have h1 :
          ((k + s : ℕ) : ℝ) ^ d * (((k + s + 1 : ℕ) : ℝ) * γ (k + s + 1)) ≤
            γ (k + s + 1) * ((k + s + 1 : ℕ) : ℝ) ^ (d + 1) := by
        calc
          ((k + s : ℕ) : ℝ) ^ d * (((k + s + 1 : ℕ) : ℝ) * γ (k + s + 1)) ≤
            ((k + s + 1 : ℕ) : ℝ) ^ d * (((k + s + 1 : ℕ) : ℝ) * γ (k + s + 1)) :=
              mul_le_mul_of_nonneg_right hpow_le (by positivity)
          _ = γ (k + s + 1) * ((k + s + 1 : ℕ) : ℝ) ^ (d + 1) := by rw [pow_succ']; ring
      have h2 := mul_le_mul (hw_le (k + s)) hterm_abs (abs_nonneg _) (by positivity)
      have h3 :
          ((k + s : ℕ) : ℝ) ^ d *
              ((|p * μ| + |1 - p| * ((k + s : ℕ) : ℝ)) * γ (k + s) +
                ((k + s + 1 : ℕ) : ℝ) * γ (k + s + 1)) =
            |p * μ| * (γ (k + s) * ((k + s : ℕ) : ℝ) ^ d) +
              |1 - p| * (γ (k + s) * ((k + s : ℕ) : ℝ) ^ (d + 1)) +
              ((k + s : ℕ) : ℝ) ^ d * (((k + s + 1 : ℕ) : ℝ) * γ (k + s + 1)) := by
        rw [pow_succ']; ring
      linarith
    have hmulB := mul_le_mul_of_nonneg_left hprod_le hB
    linarith
  have hnorm_sum :
      Summable (fun k : ℕ ↦
        ‖((p * μ + (1 - p) * ((k + s : ℕ) : ℝ)) * γ (k + s) -
            ((k + s + 1 : ℕ) : ℝ) * γ (k + s + 1)) * S (k + s)‖) := by
    refine hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hS_bound (k + s)) (abs_nonneg _)).trans_eq (by ring)
  rw [← Real.norm_eq_abs, ← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_mono hdom fun k ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hS_bound (k + s)) (abs_nonneg _)).trans_eq (by ring)

private lemma abs_cond_range_regroup_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℕ} (hXY : ProbabilityTheory.IndepFun X Y P)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hX3 : Integrable (fun ω ↦ (X ω : ℝ) ^ 3) P) (p : ℝ)
    {g : ℕ → ℝ} {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hfwd : ∀ k ≥ 1, |fwdDiff g k| ≤ M)
    (shift : Bool) (s d : ℕ) (hs : 1 ≤ s) (hd : d ≤ 2)
    (S : ℕ → ℝ) (w : ℕ → ℝ)
    (hS_eq : ∀ k : ℕ,
      (∫ ω, ∑ j ∈ Finset.range k,
        (if shift then fwdDiff g (Y ω + j + 1) - fwdDiff g (Y ω + 1)
         else fwdDiff g (Y ω + j + 1)) ∂P) = S k)
    (hS_vanish : ∀ k < s, S k = 0)
    (hw_nonneg : ∀ k : ℕ, 0 ≤ w k) (hw_le : ∀ k : ℕ, w k ≤ (k : ℝ) ^ d)
    (hS_bound : ∀ k : ℕ, |S k| ≤ w k * B) :
    |p * (∫ ω, (X ω : ℝ) ∂P) *
        (∫ ω, ∑ j ∈ Finset.range (X ω),
          (if shift then fwdDiff g (Y ω + j + 1) - fwdDiff g (Y ω + 1)
           else fwdDiff g (Y ω + j + 1)) ∂P) +
      (1 - p) *
        (∫ ω, (X ω : ℝ) * ∑ j ∈ Finset.range (X ω),
          (if shift then fwdDiff g (Y ω + j + 1) - fwdDiff g (Y ω + 1)
           else fwdDiff g (Y ω + j + 1)) ∂P) -
      (∫ ω, (X ω : ℝ) * ∑ j ∈ Finset.range (X ω - 1),
        (if shift then fwdDiff g (Y ω + j + 1) - fwdDiff g (Y ω + 1)
         else fwdDiff g (Y ω + j + 1)) ∂P)| ≤
      B * ∑' k : ℕ, w (k + s) *
        |(p * (∫ ω, (X ω : ℝ) ∂P) + (1 - p) * ((k + s : ℕ) : ℝ)) * P.real {ω | X ω = k + s} -
          ((k + s + 1 : ℕ) : ℝ) * P.real {ω | X ω = k + s + 1}| := by
  let φ : ℕ → ℕ → ℝ := fun k v ↦ ∑ j ∈ Finset.range k,
    (if shift then fwdDiff g (v + j + 1) - fwdDiff g (v + 1) else fwdDiff g (v + j + 1))
  have hXd := integrable_natCast_pow_of_cube hXm hX3 d (by omega)
  have hXd1 := integrable_natCast_pow_of_cube hXm hX3 (d + 1) (by omega)
  have h1_int : Integrable (fun ω ↦ (1 : ℝ) * φ (X ω) (Y ω)) P := by
    let c : ℝ := if shift then 2 * M else M
    have hc : 0 ≤ c := by dsimp [c]; split_ifs <;> linarith
    refine ((integrable_natCast_of_cube hXm hX3).mul_const c).mono'
      (aestronglyMeasurable_of_discrete (hXm.prodMk hYm) fun t ↦ (1 : ℝ) * φ t.1 t.2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, one_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ j ∈ Finset.range (X ω),
          |if shift then fwdDiff g (Y ω + j + 1) - fwdDiff g (Y ω + 1)
           else fwdDiff g (Y ω + j + 1)| ≤
        ∑ _j ∈ Finset.range (X ω), c := Finset.sum_le_sum fun j _ ↦ by
          dsimp [c]; split_ifs
          · have h1 : |fwdDiff g (Y ω + j + 1)| ≤ M := hfwd _ (by omega)
            have h2 : |fwdDiff g (Y ω + 1)| ≤ M := hfwd _ (by omega)
            exact (abs_sub _ _).trans (by linarith)
          · exact hfwd _ (by omega)
      _ = (X ω : ℝ) * c := by simp
  have h1_rhs_int : Integrable (fun ω ↦ (1 : ℝ) * S (X ω)) P :=
    (hXd.mul_const B).mono' (aestronglyMeasurable_of_discrete hXm fun k ↦ (1 : ℝ) * S k)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, one_mul]
        exact (hS_bound _).trans (mul_le_mul_of_nonneg_right (hw_le _) hB))
  have h1_cond : (∫ ω, φ (X ω) (Y ω) ∂P) = ∫ ω, S (X ω) ∂P := by
    simpa only [one_mul] using integral_mul_indep_kernel hXY hXm hYm (f := fun _ ↦ (1 : ℝ))
      hS_eq h1_int h1_rhs_int
  have h2_int := integrable_natCast_mul_fwdDiff_range hXm hYm hX3 (by omega) hM hfwd id
    (fun _ ↦ le_rfl) shift
  have h2_rhs_int : Integrable (fun ω ↦ (X ω : ℝ) * S (X ω)) P := by
    refine (hXd1.mul_const B).mono' (aestronglyMeasurable_of_discrete hXm fun k ↦ (k : ℝ) * S k)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), pow_succ']
    have hB_le : |S (X ω)| ≤ B * (X ω : ℝ) ^ d :=
      (hS_bound _).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hw_le _) hB)
    exact (mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg _)).trans_eq (by ring)
  have h2_cond : (∫ ω, (X ω : ℝ) * φ (X ω) (Y ω) ∂P) = ∫ ω, (X ω : ℝ) * S (X ω) ∂P :=
    integral_mul_indep_kernel hXY hXm hYm (f := Nat.cast) hS_eq h2_int h2_rhs_int
  have h3_int := integrable_natCast_mul_fwdDiff_range hXm hYm hX3 (by omega) hM hfwd
    (fun k ↦ k - 1) Nat.pred_le shift
  have h3_rhs_int : Integrable (fun ω ↦ (X ω : ℝ) * S (X ω - 1)) P := by
    refine (hXd1.mul_const B).mono'
      (aestronglyMeasurable_of_discrete hXm fun k ↦ (k : ℝ) * S (k - 1))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), pow_succ']
    have hsub_le : ((X ω - 1 : ℕ) : ℝ) ^ d ≤ (X ω : ℝ) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le (X ω) 1) d
    have hB_le : |S (X ω - 1)| ≤ B * (X ω : ℝ) ^ d :=
      (hS_bound _).trans
        ((mul_le_mul_of_nonneg_right ((hw_le _).trans hsub_le) hB).trans_eq (mul_comm _ _))
    exact (mul_le_mul_of_nonneg_left hB_le (Nat.cast_nonneg _)).trans_eq (by ring)
  have h3_cond :
      (∫ ω, (X ω : ℝ) * φ (X ω - 1) (Y ω) ∂P) = ∫ ω, (X ω : ℝ) * S (X ω - 1) ∂P :=
    integral_mul_indep_kernel hXY hXm hYm (f := Nat.cast) (φ := fun k v ↦ φ (k - 1) v)
      (fun k ↦ hS_eq (k - 1)) h3_int h3_rhs_int
  change |p * (∫ ω, (X ω : ℝ) ∂P) * (∫ ω, φ (X ω) (Y ω) ∂P) +
      (1 - p) * (∫ ω, (X ω : ℝ) * φ (X ω) (Y ω) ∂P) -
      ∫ ω, (X ω : ℝ) * φ (X ω - 1) (Y ω) ∂P| ≤ _
  rw [h1_cond, h2_cond, h3_cond]
  exact series_regroup_order hXm hX3 p hB s d hs hd hS_vanish hw_nonneg hw_le hS_bound

private lemma integral_nbSteinOp_indep_split {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι} {ζ : ι → Ω → ℕ} {r p z : ℝ}
    (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1) (hz : 0 ≤ z)
    (h_indep : ProbabilityTheory.iIndepFun ζ P)
    (h_meas : ∀ i ∈ J, Measurable (ζ i))
    (h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P)
    (h_mean : r * (1 - p) / p = ∫ ω, (indepTotalSum J ζ ω : ℝ) ∂P) :
    ∫ ω, nbSteinOp r p (nbSteinSol r p z) (indepTotalSum J ζ ω) ∂P =
      ∑ i ∈ J,
        (p * (∫ ω, (ζ i ω : ℝ) ∂P) *
            (∫ ω, ∑ j ∈ Finset.range (ζ i ω),
              fwdDiff (nbSteinSol r p z) (leaveOneSum J ζ i ω + j + 1) ∂P) +
          (1 - p) *
            (∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (ζ i ω),
              fwdDiff (nbSteinSol r p z) (leaveOneSum J ζ i ω + j + 1) ∂P) -
          (∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (ζ i ω - 1),
            fwdDiff (nbSteinSol r p z) (leaveOneSum J ζ i ω + j + 1) ∂P)) := by
  let g := nbSteinSol r p z
  let C : ℝ := Real.rpow p (-(r + 1))
  have hg_bound : ∀ k, |g k| ≤ C := abs_nbSteinSol_le hr hp0 hp1 hz
  have hV_meas : Measurable (indepTotalSum J ζ) := measurable_indepTotalSum h_meas
  have hg_V1_int : Integrable (fun ω ↦ g (indepTotalSum J ζ ω + 1)) P :=
    Integrable.of_bound (aestronglyMeasurable_of_discrete hV_meas fun n ↦ g (n + 1))
      C (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_bound _)
  have hζ_int (i : ι) (hi : i ∈ J) : Integrable (fun ω ↦ (ζ i ω : ℝ)) P :=
    integrable_natCast_of_cube (h_meas i hi) (h_int3 i hi)
  have hζ_gV_int (i : ι) (hi : i ∈ J) (s : ℕ) :
      Integrable (fun ω ↦ (ζ i ω : ℝ) * g (indepTotalSum J ζ ω + s)) P := by
    refine ((hζ_int i hi).mul_const C).mono'
      (aestronglyMeasurable_of_discrete ((h_meas i hi).prodMk hV_meas)
        fun t ↦ (t.1 : ℝ) * g (t.2 + s))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hg_bound _) (Nat.cast_nonneg _)
  have h_op_split :
      (fun ω ↦ nbSteinOp r p g (indepTotalSum J ζ ω)) =
        (fun ω ↦ r * (1 - p) * g (indepTotalSum J ζ ω + 1) +
          (1 - p) * ∑ i ∈ J, (ζ i ω : ℝ) * g (indepTotalSum J ζ ω + 1) -
          ∑ i ∈ J, (ζ i ω : ℝ) * g (indepTotalSum J ζ ω)) := by
    funext ω; rw [nbSteinOp_def]
    have hV_sum : (indepTotalSum J ζ ω : ℝ) = ∑ i ∈ J, (ζ i ω : ℝ) := by simp
    rw [hV_sum]
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
    exact congrArg₂ (· - ·)
      (congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring))
      (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hrq_eq : r * (1 - p) = p * ∑ i ∈ J, ∫ ω, (ζ i ω : ℝ) ∂P := by
    have hp_ne : p ≠ 0 := hp0.ne'
    have hmean_sum : (∫ ω, (indepTotalSum J ζ ω : ℝ) ∂P) = ∑ i ∈ J, ∫ ω, (ζ i ω : ℝ) ∂P := by
      have hfun : (fun ω ↦ (indepTotalSum J ζ ω : ℝ)) = fun ω ↦ ∑ i ∈ J, (ζ i ω : ℝ) := by
        funext ω; simp
      rw [hfun, MeasureTheory.integral_finsetSum J hζ_int]
    calc
      r * (1 - p) = p * (r * (1 - p) / p) := by field_simp
      _ = p * ∑ i ∈ J, ∫ ω, (ζ i ω : ℝ) ∂P := by rw [h_mean, hmean_sum]
  have hm0 :
      ∫ ω, nbSteinOp r p g (indepTotalSum J ζ ω) ∂P =
        p * ∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) ∂P) * (∫ ω, g (indepTotalSum J ζ ω + 1) ∂P) +
        (1 - p) * ∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) * g (indepTotalSum J ζ ω + 1) ∂P) -
        ∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) * g (indepTotalSum J ζ ω) ∂P) := by
    rw [h_op_split]
    have hint_sum1 := integrable_finsetSum J fun i hi ↦ hζ_gV_int i hi 1
    have hint_sum0 := integrable_finsetSum J fun i hi ↦ by simpa using hζ_gV_int i hi 0
    have hsub :
        (∫ ω, r * (1 - p) * g (indepTotalSum J ζ ω + 1) +
            (1 - p) * ∑ i ∈ J, (ζ i ω : ℝ) * g (indepTotalSum J ζ ω + 1) -
            ∑ i ∈ J, (ζ i ω : ℝ) * g (indepTotalSum J ζ ω) ∂P) =
          (∫ ω, r * (1 - p) * g (indepTotalSum J ζ ω + 1) +
              (1 - p) * ∑ i ∈ J, (ζ i ω : ℝ) * g (indepTotalSum J ζ ω + 1) ∂P) -
            ∫ ω, ∑ i ∈ J, (ζ i ω : ℝ) * g (indepTotalSum J ζ ω) ∂P :=
      integral_sub ((hg_V1_int.const_mul _).add (hint_sum1.const_mul _)) hint_sum0
    have hadd :
        (∫ ω, r * (1 - p) * g (indepTotalSum J ζ ω + 1) +
            (1 - p) * ∑ i ∈ J, (ζ i ω : ℝ) * g (indepTotalSum J ζ ω + 1) ∂P) =
          (∫ ω, r * (1 - p) * g (indepTotalSum J ζ ω + 1) ∂P) +
            ∫ ω, (1 - p) * ∑ i ∈ J, (ζ i ω : ℝ) * g (indepTotalSum J ζ ω + 1) ∂P :=
      integral_add (hg_V1_int.const_mul _) (hint_sum1.const_mul _)
    rw [hsub, hadd, integral_const_mul, integral_const_mul,
      MeasureTheory.integral_finsetSum J fun i hi ↦ hζ_gV_int i hi 1,
      MeasureTheory.integral_finsetSum J fun i hi ↦ by simpa using hζ_gV_int i hi 0,
      hrq_eq, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  have hm1 (i : ι) (hi : i ∈ J) :
      p * (∫ ω, (ζ i ω : ℝ) ∂P) * (∫ ω, g (leaveOneSum J ζ i ω + 1) ∂P) +
      (1 - p) * (∫ ω, (ζ i ω : ℝ) * g (leaveOneSum J ζ i ω + 1) ∂P) -
      (∫ ω, (ζ i ω : ℝ) * g (leaveOneSum J ζ i ω + 1) ∂P) = 0 := by
    rw [indep_integral_mul_natCast (indep_ζ_leaveOneSum h_indep h_meas hi)
      (h_meas i hi) (measurable_leaveOneSum h_meas i) (fun k ↦ (k : ℝ)) (fun k ↦ g (k + 1))]
    ring
  rw [hm0]
  have hsum0 :
      ∑ i ∈ J,
        (p * (∫ ω, (ζ i ω : ℝ) ∂P) * (∫ ω, g (leaveOneSum J ζ i ω + 1) ∂P) +
          (1 - p) * (∫ ω, (ζ i ω : ℝ) * g (leaveOneSum J ζ i ω + 1) ∂P) -
          (∫ ω, (ζ i ω : ℝ) * g (leaveOneSum J ζ i ω + 1) ∂P)) = 0 :=
    Finset.sum_eq_zero hm1
  have hsub_zero :
      (p * ∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) ∂P) * (∫ ω, g (indepTotalSum J ζ ω + 1) ∂P) +
        (1 - p) * ∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) * g (indepTotalSum J ζ ω + 1) ∂P) -
        ∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) * g (indepTotalSum J ζ ω) ∂P)) =
      ∑ i ∈ J,
        (p * (∫ ω, (ζ i ω : ℝ) ∂P) *
            ((∫ ω, g (indepTotalSum J ζ ω + 1) ∂P) - (∫ ω, g (leaveOneSum J ζ i ω + 1) ∂P)) +
          (1 - p) *
            ((∫ ω, (ζ i ω : ℝ) * g (indepTotalSum J ζ ω + 1) ∂P) -
              (∫ ω, (ζ i ω : ℝ) * g (leaveOneSum J ζ i ω + 1) ∂P)) -
          ((∫ ω, (ζ i ω : ℝ) * g (indepTotalSum J ζ ω) ∂P) -
            (∫ ω, (ζ i ω : ℝ) * g (leaveOneSum J ζ i ω + 1) ∂P))) := by
    rw [← sub_zero (_ + _ - _), ← hsum0, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsub_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hVim : Measurable (leaveOneSum J ζ i) := measurable_leaveOneSum h_meas i
  have hg_Vi1_int : Integrable (fun ω ↦ g (leaveOneSum J ζ i ω + 1)) P :=
    Integrable.of_bound (aestronglyMeasurable_of_discrete hVim fun n ↦ g (n + 1))
      C (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_bound _)
  have hζ_gVi1_int : Integrable (fun ω ↦ (ζ i ω : ℝ) * g (leaveOneSum J ζ i ω + 1)) P := by
    refine ((hζ_int i hi).mul_const C).mono'
      (aestronglyMeasurable_of_discrete ((h_meas i hi).prodMk hVim)
        fun t ↦ (t.1 : ℝ) * g (t.2 + 1))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hg_bound _) (Nat.cast_nonneg _)
  have htel1 :
      (fun ω ↦ g (indepTotalSum J ζ ω + 1) - g (leaveOneSum J ζ i ω + 1)) =
        fun ω ↦ ∑ j ∈ Finset.range (ζ i ω), fwdDiff g (leaveOneSum J ζ i ω + j + 1) := by
    funext ω; rw [indepTotalSum_eq_leaveOneSum_add J ζ hi ω]
    have hsum := Finset.sum_range_sub (fun j ↦ g (leaveOneSum J ζ i ω + j + 1)) (ζ i ω)
    rw [← hsum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [fwdDiff_def]; congr 1
  have htel2 :
      (fun ω ↦ (ζ i ω : ℝ) * g (indepTotalSum J ζ ω) -
          (ζ i ω : ℝ) * g (leaveOneSum J ζ i ω + 1)) =
        fun ω ↦ (ζ i ω : ℝ) * ∑ j ∈ Finset.range (ζ i ω - 1),
          fwdDiff g (leaveOneSum J ζ i ω + j + 1) := by
    funext ω; rw [indepTotalSum_eq_leaveOneSum_add J ζ hi ω]
    rcases eq_or_lt_of_le (Nat.zero_le (ζ i ω)) with hx0 | hx_pos
    · simp [← hx0]
    · rw [← mul_sub]; congr 1
      have hsum := Finset.sum_range_sub (fun j ↦ g (leaveOneSum J ζ i ω + j + 1)) (ζ i ω - 1)
      have hidx : leaveOneSum J ζ i ω + ζ i ω = leaveOneSum J ζ i ω + (ζ i ω - 1) + 1 := by omega
      rw [hidx, ← hsum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [fwdDiff_def]; congr 1
  have hmul_sub :
      (fun ω ↦ (ζ i ω : ℝ) * g (indepTotalSum J ζ ω + 1) -
          (ζ i ω : ℝ) * g (leaveOneSum J ζ i ω + 1)) =
        fun ω ↦ (ζ i ω : ℝ) * ∑ j ∈ Finset.range (ζ i ω),
          fwdDiff g (leaveOneSum J ζ i ω + j + 1) := by
    funext ω; rw [← mul_sub, congrFun htel1 ω]
  rw [← integral_sub hg_V1_int hg_Vi1_int, htel1,
    ← integral_sub (hζ_gV_int i hi 1) hζ_gVi1_int, hmul_sub,
    ← integral_sub (by simpa using hζ_gV_int i hi 0) hζ_gVi1_int, htel2]

private lemma abs_integral_nbSteinOp_indep_mean_le_of_fwdDiff {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι} {ζ : ι → Ω → ℕ} {r p z M : ℝ}
    (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1) (hz : 0 ≤ z) (hM : 0 ≤ M)
    (hfwd : ∀ k ≥ 1, |fwdDiff (nbSteinSol r p z) k| ≤ M)
    (h_indep : ProbabilityTheory.iIndepFun ζ P)
    (h_meas : ∀ i ∈ J, Measurable (ζ i))
    (h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P)
    (h_mean : r * (1 - p) / p = ∫ ω, (indepTotalSum J ζ ω : ℝ) ∂P) :
    |∫ ω, nbSteinOp r p (nbSteinSol r p z) (indepTotalSum J ζ ω) ∂P| ≤
      M * indepMeanFactor P J ζ p := by
  classical
  let g := nbSteinSol r p z
  rw [integral_nbSteinOp_indep_split hr hp0 hp1 hz h_indep h_meas h_int3 h_mean,
    indepMeanFactor_def, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hVim := measurable_leaveOneSum h_meas i
  have hVi_ind := indep_ζ_leaveOneSum h_indep h_meas hi
  let S : ℕ → ℝ := fun k ↦ ∫ ω, ∑ j ∈ Finset.range k, fwdDiff g (leaveOneSum J ζ i ω + j + 1) ∂P
  have hS_bound (k : ℕ) : |S k| ≤ (k : ℝ) * M := by
    have hint : Integrable (fun ω ↦ ∑ j ∈ Finset.range k,
        fwdDiff g (leaveOneSum J ζ i ω + j + 1)) P :=
      integrable_finsetSum _ fun j _ ↦ integrable_fwdDiff_bound hVim hfwd j
    refine abs_integral_le_integral_abs.trans ?_
    calc
      ∫ ω, |∑ j ∈ Finset.range k, fwdDiff g (leaveOneSum J ζ i ω + j + 1)| ∂P ≤
        ∫ _ω, (k : ℝ) * M ∂P := by
          refine integral_mono hint.abs (integrable_const _) fun ω ↦ ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc
            ∑ j ∈ Finset.range k, |fwdDiff g (leaveOneSum J ζ i ω + j + 1)| ≤
              ∑ _j ∈ Finset.range k, M := Finset.sum_le_sum fun j _ ↦ hfwd _ (by omega)
            _ = (k : ℝ) * M := by simp
      _ = (k : ℝ) * M := by simp
  have hS0 : ∀ k < 1, S k = 0 := fun k hk ↦ by
    have hk0 : k = 0 := by omega
    subst hk0; simp [S]
  have hres := abs_cond_range_regroup_le hVi_ind (h_meas i hi) hVim (h_int3 i hi) p hM hM hfwd
    false 1 1 le_rfl (by omega) S (fun k ↦ (k : ℝ)) (fun _ ↦ rfl) hS0
    (fun k ↦ Nat.cast_nonneg k) (fun k ↦ by simp) hS_bound
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    hres.trans_eq (congrArg (M * ·) (tsum_congr fun k ↦ by
      have hid : k + 1 + 1 = k + 2 := by omega
      simp [hid]))

private lemma sum_indepCovCoeff_eq_zero {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Finset ι} {ζ : ι → Ω → ℕ} {r p : ℝ} (hp0 : 0 < p)
    (h_indep : ProbabilityTheory.iIndepFun ζ P)
    (h_meas : ∀ i ∈ J, Measurable (ζ i))
    (h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P)
    (h_mean : r * (1 - p) / p = ∫ ω, (indepTotalSum J ζ ω : ℝ) ∂P)
    (h_var : r * (1 - p) / p ^ 2 =
      ProbabilityTheory.variance (fun ω ↦ (indepTotalSum J ζ ω : ℝ)) P) :
    ∑ i ∈ J,
      (p * (∫ ω, (ζ i ω : ℝ) ∂P) ^ 2 + (1 - p) * (∫ ω, (ζ i ω : ℝ) ^ 2 ∂P) -
        ∫ ω, (ζ i ω : ℝ) * ((ζ i ω : ℝ) - 1) ∂P) = 0 := by
  classical
  have hζ_int (i : ι) (hi : i ∈ J) := integrable_natCast_of_cube (h_meas i hi) (h_int3 i hi)
  have hζ2_int (i : ι) (hi : i ∈ J) := integrable_natCast_sq_of_cube (h_meas i hi) (h_int3 i hi)
  have h_mean_sum : (∫ ω, (indepTotalSum J ζ ω : ℝ) ∂P) = ∑ i ∈ J, ∫ ω, (ζ i ω : ℝ) ∂P := by
    have hfun : (fun ω ↦ (indepTotalSum J ζ ω : ℝ)) = fun ω ↦ ∑ i ∈ J, (ζ i ω : ℝ) := by
      funext ω; simp
    rw [hfun, MeasureTheory.integral_finsetSum J hζ_int]
  have hterm (i : ι) (hi : i ∈ J) :
      p * (∫ ω, (ζ i ω : ℝ) ∂P) ^ 2 + (1 - p) * (∫ ω, (ζ i ω : ℝ) ^ 2 ∂P) -
        (∫ ω, (ζ i ω : ℝ) * ((ζ i ω : ℝ) - 1) ∂P) =
      (∫ ω, (ζ i ω : ℝ) ∂P) -
        p * ((∫ ω, (ζ i ω : ℝ) ^ 2 ∂P) - (∫ ω, (ζ i ω : ℝ) ∂P) ^ 2) := by
    have hsub : (∫ ω, (ζ i ω : ℝ) * ((ζ i ω : ℝ) - 1) ∂P) =
        (∫ ω, (ζ i ω : ℝ) ^ 2 ∂P) - (∫ ω, (ζ i ω : ℝ) ∂P) := by
      have hfun : (fun ω ↦ (ζ i ω : ℝ) * ((ζ i ω : ℝ) - 1)) =
          fun ω ↦ (ζ i ω : ℝ) ^ 2 - (ζ i ω : ℝ) := by funext ω; ring
      rw [hfun, integral_sub (hζ2_int i hi) (hζ_int i hi)]
    rw [hsub]; ring
  have hvar_sum :
      ProbabilityTheory.variance (fun ω ↦ (indepTotalSum J ζ ω : ℝ)) P =
        ∑ i ∈ J, ((∫ ω, (ζ i ω : ℝ) ^ 2 ∂P) - (∫ ω, (ζ i ω : ℝ) ∂P) ^ 2) := by
    have hfun : (fun ω ↦ (indepTotalSum J ζ ω : ℝ)) = ∑ i ∈ J, fun ω ↦ (ζ i ω : ℝ) := by
      funext ω; simp
    have hmLp (i : ι) (hi : i ∈ J) : MemLp (fun ω ↦ (ζ i ω : ℝ)) 2 P :=
      (memLp_two_iff_integrable_sq (aestronglyMeasurable_of_discrete (h_meas i hi) Nat.cast)).2
        (hζ2_int i hi)
    have hpair : Set.Pairwise (J : Set ι) fun i j ↦
        (fun ω ↦ (ζ i ω : ℝ)) ⟂ᵢ[P] (fun ω ↦ (ζ j ω : ℝ)) := fun i _ j _ hij ↦
      (h_indep.indepFun hij).comp Measurable.of_discrete Measurable.of_discrete
    rw [hfun, ProbabilityTheory.IndepFun.variance_sum hmLp hpair]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [ProbabilityTheory.variance_eq_sub (hmLp i hi)]; rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← h_mean_sum,
    ← hvar_sum, ← h_mean, ← h_var]
  have hp_ne : p ≠ 0 := hp0.ne'
  field_simp; ring

private lemma indep_shift_diff_step_le {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι} {ζ : ι → Ω → ℕ}
    (h_indep : ProbabilityTheory.iIndepFun ζ P) (h_meas : ∀ i ∈ J, Measurable (ζ i))
    {g : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hfwd : ∀ k ≥ 1, |fwdDiff g k| ≤ M)
    (hg_nonpos : ∀ k ≥ 1, fwdDiff g k ≤ 0)
    {i : ι} (hi : i ∈ J) (l : ℕ) :
    |∫ ω, (fwdDiff g (leaveOneSum J ζ i ω + l + 1) -
        fwdDiff g (leaveOneSum J ζ i ω + 1)) ∂P| ≤
      (l : ℝ) * (M *
        (Real.sqrt (2 / Real.pi) *
          Real.rpow (1 / 4 + ∑ j ∈ J, bpDelta P (ζ j) - bpDeltaMax P J ζ) (-(1 / 2 : ℝ)))) := by
  let δ_pref : ℝ := Real.sqrt (2 / Real.pi) *
    Real.rpow (1 / 4 + ∑ j ∈ J, bpDelta P (ζ j) - bpDeltaMax P J ζ) (-(1 / 2 : ℝ))
  have h_bp_diff := bpDelta_sum_sub_max_nonneg (P := P) h_meas
  have htv_bound :
      ProbabilityTheory.unitShiftTvDist (P.map (leaveOneSum J ζ i)) ≤ 2 * δ_pref := by
    have hbp := ProbabilityTheory.unitShiftTvDist_map_sum_le (J.erase i) h_indep
      fun j hj ↦ h_meas j (Finset.mem_of_mem_erase hj)
    dsimp only at hbp
    rw [mul_assoc] at hbp
    refine hbp.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) (by norm_num))
    have h_erase :
        1 / 4 + ∑ j ∈ J, bpDelta P (ζ j) - bpDeltaMax P J ζ ≤
          1 / 4 + ∑ j ∈ J.erase i, bpDelta P (ζ j) := by
      have hadd := Finset.add_sum_erase J (fun j ↦ bpDelta P (ζ j)) hi
      have hle := bpDelta_le_bpDeltaMax P ζ hi
      linarith
    exact Real.rpow_le_rpow_of_nonpos (by linarith) h_erase (by norm_num)
  have hVim := measurable_leaveOneSum h_meas i
  have htel :
      (fun ω ↦ fwdDiff g (leaveOneSum J ζ i ω + l + 1) -
          fwdDiff g (leaveOneSum J ζ i ω + 1)) =
        fun ω ↦ ∑ m ∈ Finset.range l,
          (fwdDiff g (leaveOneSum J ζ i ω + (m + 1) + 1) -
            fwdDiff g (leaveOneSum J ζ i ω + m + 1)) := by
    funext ω
    have hs := Finset.sum_range_sub (fun m ↦ fwdDiff g (leaveOneSum J ζ i ω + m + 1)) l
    rw [← hs]
  have hint_m (m : ℕ) :
      Integrable (fun ω ↦
        fwdDiff g (leaveOneSum J ζ i ω + (m + 1) + 1) -
          fwdDiff g (leaveOneSum J ζ i ω + m + 1)) P :=
    (integrable_fwdDiff_bound hVim hfwd (m + 1)).sub (integrable_fwdDiff_bound hVim hfwd m)
  rw [htel, MeasureTheory.integral_finsetSum (Finset.range l) fun m _ ↦ hint_m m]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ m ∈ Finset.range l,
        |∫ ω, (fwdDiff g (leaveOneSum J ζ i ω + (m + 1) + 1) -
          fwdDiff g (leaveOneSum J ζ i ω + m + 1)) ∂P| ≤
      ∑ _m ∈ Finset.range l, M * δ_pref := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hmap_int1 :
            (∫ ω, fwdDiff g (leaveOneSum J ζ i ω + (m + 1) + 1) ∂P) =
              ∫ v, fwdDiff g (v + 1 + m + 1) ∂(P.map (leaveOneSum J ζ i)) := by
          rw [← integral_map hVim.aemeasurable
            (Measurable.aestronglyMeasurable measurable_from_top)
            (f := fun v ↦ fwdDiff g (v + (m + 1) + 1))]
          exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦
            congrArg (fwdDiff g) (by omega))
        have hmap_int2 :
            (∫ ω, fwdDiff g (leaveOneSum J ζ i ω + m + 1) ∂P) =
              ∫ v, fwdDiff g (v + m + 1) ∂(P.map (leaveOneSum J ζ i)) :=
          (integral_map hVim.aemeasurable
            (Measurable.aestronglyMeasurable measurable_from_top)
            (f := fun v ↦ fwdDiff g (v + m + 1))).symm
        rw [integral_sub (integrable_fwdDiff_bound hVim hfwd (m + 1))
          (integrable_fwdDiff_bound hVim hfwd m), hmap_int1, hmap_int2]
        have hstep := ProbabilityTheory.abs_integral_sub_succ_le_half_unitShiftTvDist
          (P.map (leaveOneSum J ζ i)) (f := fun v ↦ fwdDiff g (v + m + 1))
          (a := -M) (b := 0) (neg_nonpos.mpr hM) fun v ↦
            ⟨(abs_le.mp (hfwd (v + m + 1) (by omega))).1, hg_nonpos (v + m + 1) (by omega)⟩
        calc
          |∫ v, fwdDiff g (v + 1 + m + 1) ∂(P.map (leaveOneSum J ζ i)) -
              ∫ v, fwdDiff g (v + m + 1) ∂(P.map (leaveOneSum J ζ i))| ≤
            ((0 - (-M)) / 2) *
              ProbabilityTheory.unitShiftTvDist (P.map (leaveOneSum J ζ i)) := hstep
          _ ≤ ((0 - (-M)) / 2) * (2 * δ_pref) :=
              mul_le_mul_of_nonneg_left htv_bound (by linarith)
          _ = M * δ_pref := by ring
    _ = (l : ℝ) * (M * δ_pref) := by simp

private lemma indep_fwdDiff_center_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℕ} (hXY : ProbabilityTheory.IndepFun X Y P)
    (hXm : Measurable X) (hYm : Measurable Y)
    (hX3 : Integrable (fun ω ↦ (X ω : ℝ) ^ 3) P) (p : ℝ)
    {g : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hfwd : ∀ k ≥ 1, |fwdDiff g k| ≤ M) :
    p * (∫ ω, (X ω : ℝ) ∂P) * (∫ ω, ∑ j ∈ Finset.range (X ω), fwdDiff g (Y ω + j + 1) ∂P) +
      (1 - p) * (∫ ω, (X ω : ℝ) * ∑ j ∈ Finset.range (X ω), fwdDiff g (Y ω + j + 1) ∂P) -
      (∫ ω, (X ω : ℝ) * ∑ j ∈ Finset.range (X ω - 1), fwdDiff g (Y ω + j + 1) ∂P) =
    (p * (∫ ω, (X ω : ℝ) ∂P) *
        (∫ ω, ∑ j ∈ Finset.range (X ω), (fwdDiff g (Y ω + j + 1) - fwdDiff g (Y ω + 1)) ∂P) +
      (1 - p) *
        (∫ ω, (X ω : ℝ) *
          ∑ j ∈ Finset.range (X ω), (fwdDiff g (Y ω + j + 1) - fwdDiff g (Y ω + 1)) ∂P) -
      (∫ ω, (X ω : ℝ) *
        ∑ j ∈ Finset.range (X ω - 1), (fwdDiff g (Y ω + j + 1) - fwdDiff g (Y ω + 1)) ∂P)) +
    (p * (∫ ω, (X ω : ℝ) ∂P) ^ 2 + (1 - p) * (∫ ω, (X ω : ℝ) ^ 2 ∂P) -
      ∫ ω, (X ω : ℝ) * ((X ω : ℝ) - 1) ∂P) * (∫ ω, fwdDiff g (Y ω + 1) ∂P) := by
  have hX1 := integrable_natCast_of_cube hXm hX3
  have hX2 := integrable_natCast_sq_of_cube hXm hX3
  have h_rem (f : ℕ → ℝ) :
      (∫ ω, f (X ω) * fwdDiff g (Y ω + 1) ∂P) =
        (∫ ω, f (X ω) ∂P) * (∫ ω, fwdDiff g (Y ω + 1) ∂P) :=
    indep_integral_mul_natCast hXY hXm hYm f (fun v ↦ fwdDiff g (v + 1))
  have hf1 :
      (∫ ω, ∑ j ∈ Finset.range (X ω), fwdDiff g (Y ω + j + 1) ∂P) =
        (∫ ω, ∑ j ∈ Finset.range (X ω), (fwdDiff g (Y ω + j + 1) - fwdDiff g (Y ω + 1)) ∂P) +
        (∫ ω, (X ω : ℝ) * fwdDiff g (Y ω + 1) ∂P) := by
    have hi1 : Integrable (fun ω ↦ ∑ j ∈ Finset.range (X ω),
        (fwdDiff g (Y ω + j + 1) - fwdDiff g (Y ω + 1))) P := by
      refine (hX1.mul_const (2 * M)).mono'
        (aestronglyMeasurable_of_discrete (hXm.prodMk hYm)
          fun t ↦ ∑ j ∈ Finset.range t.1, (fwdDiff g (t.2 + j + 1) - fwdDiff g (t.2 + 1)))
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ j ∈ Finset.range (X ω), |fwdDiff g (Y ω + j + 1) - fwdDiff g (Y ω + 1)| ≤
          ∑ _j ∈ Finset.range (X ω), (2 * M) := Finset.sum_le_sum fun j _ ↦ by
            have h1 : |fwdDiff g (Y ω + j + 1)| ≤ M := hfwd _ (by omega)
            have h2 : |fwdDiff g (Y ω + 1)| ≤ M := hfwd _ (by omega)
            exact (abs_sub _ _).trans (by linarith)
        _ = (X ω : ℝ) * (2 * M) := by simp
    have hi2 : Integrable (fun ω ↦ (X ω : ℝ) * fwdDiff g (Y ω + 1)) P := by
      refine (hX1.mul_const M).mono'
        (aestronglyMeasurable_of_discrete (hXm.prodMk hYm)
          fun t ↦ (t.1 : ℝ) * fwdDiff g (t.2 + 1))
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hfwd _ (by omega)) (Nat.cast_nonneg _)
    rw [← integral_add hi1 hi2]
    congr 1; funext ω
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hf2 :
      (∫ ω, (X ω : ℝ) * ∑ j ∈ Finset.range (X ω), fwdDiff g (Y ω + j + 1) ∂P) =
        (∫ ω, (X ω : ℝ) *
          ∑ j ∈ Finset.range (X ω), (fwdDiff g (Y ω + j + 1) - fwdDiff g (Y ω + 1)) ∂P) +
        (∫ ω, (X ω : ℝ) ^ 2 * fwdDiff g (Y ω + 1) ∂P) := by
    have hi1 := integrable_natCast_mul_fwdDiff_range hXm hYm hX2 le_rfl hM hfwd id
      (fun _ ↦ le_rfl) true
    have hi2 : Integrable (fun ω ↦ (X ω : ℝ) ^ 2 * fwdDiff g (Y ω + 1)) P := by
      refine (hX2.mul_const M).mono'
        (aestronglyMeasurable_of_discrete (hXm.prodMk hYm)
          fun t ↦ (t.1 : ℝ) ^ 2 * fwdDiff g (t.2 + 1))
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hfwd _ (by omega)) (sq_nonneg _)
    rw [← integral_add (by simpa only [id_eq, ↓reduceIte] using hi1) hi2]
    congr 1; funext ω
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hf3 :
      (∫ ω, (X ω : ℝ) * ∑ j ∈ Finset.range (X ω - 1), fwdDiff g (Y ω + j + 1) ∂P) =
        (∫ ω, (X ω : ℝ) *
          ∑ j ∈ Finset.range (X ω - 1), (fwdDiff g (Y ω + j + 1) - fwdDiff g (Y ω + 1)) ∂P) +
        (∫ ω, (X ω : ℝ) * ((X ω : ℝ) - 1) * fwdDiff g (Y ω + 1) ∂P) := by
    have hi1 := integrable_natCast_mul_fwdDiff_range hXm hYm hX2 le_rfl hM hfwd
      (fun k ↦ k - 1) Nat.pred_le true
    have hi2 : Integrable (fun ω ↦ (X ω : ℝ) * ((X ω : ℝ) - 1) * fwdDiff g (Y ω + 1)) P := by
      refine (hX2.mul_const M).mono'
        (aestronglyMeasurable_of_discrete (hXm.prodMk hYm)
          fun t ↦ (t.1 : ℝ) * ((t.1 : ℝ) - 1) * fwdDiff g (t.2 + 1))
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hle : |(X ω : ℝ) * ((X ω : ℝ) - 1)| ≤ (X ω : ℝ) ^ 2 := by
        cases hX : X ω with
        | zero => simp
        | succ n =>
          simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          rw [abs_of_nonneg (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact mul_le_mul hle (hfwd _ (by omega)) (abs_nonneg _) (sq_nonneg _)
    rw [← integral_add (by simpa only [↓reduceIte] using hi1) hi2]
    congr 1; funext ω
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    cases hX : X ω with
    | zero => simp
    | succ n => push_cast; ring
  rw [hf1, hf2, hf3, h_rem Nat.cast, h_rem (fun k ↦ (k : ℝ) ^ 2),
    h_rem (fun k ↦ (k : ℝ) * ((k : ℝ) - 1))]
  ring

private lemma abs_integral_nbSteinOp_indep_mean_var_le_of_fwdDiff {ι Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι}
    {ζ : ι → Ω → ℕ} {r p z M : ℝ}
    (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1) (hz : 0 ≤ z) (hM : 0 ≤ M)
    (hfwd : ∀ k ≥ 1, |fwdDiff (nbSteinSol r p z) k| ≤ M)
    (hg_nonpos : ∀ k ≥ 1, fwdDiff (nbSteinSol r p z) k ≤ 0)
    (h_indep : ProbabilityTheory.iIndepFun ζ P)
    (h_meas : ∀ i ∈ J, Measurable (ζ i))
    (h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P)
    (h_mean : r * (1 - p) / p = ∫ ω, (indepTotalSum J ζ ω : ℝ) ∂P)
    (h_var : r * (1 - p) / p ^ 2 =
      ProbabilityTheory.variance (fun ω ↦ (indepTotalSum J ζ ω : ℝ)) P) :
    |∫ ω, nbSteinOp r p (nbSteinSol r p z) (indepTotalSum J ζ ω) ∂P| ≤
      M * indepMeanVarFactor P J ζ p := by
  classical
  let g := nbSteinSol r p z
  let δ_pref : ℝ := Real.sqrt (2 / Real.pi) *
    Real.rpow (1 / 4 + ∑ j ∈ J, bpDelta P (ζ j) - bpDeltaMax P J ζ) (-(1 / 2 : ℝ))
  have h_bp_diff := bpDelta_sum_sub_max_nonneg (P := P) h_meas
  have hδ_pref_nonneg : 0 ≤ δ_pref :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by linarith) _)
  let c : ι → ℝ := fun i ↦
    p * (∫ ω, (ζ i ω : ℝ) ∂P) ^ 2 + (1 - p) * (∫ ω, (ζ i ω : ℝ) ^ 2 ∂P) -
      ∫ ω, (ζ i ω : ℝ) * ((ζ i ω : ℝ) - 1) ∂P
  have hsum_c : ∑ i ∈ J, c i = 0 :=
    sum_indepCovCoeff_eq_zero hp0 h_indep h_meas h_int3 h_mean h_var
  have hV_meas := measurable_indepTotalSum h_meas
  have h_zero_sub :
      (∑ i ∈ J, c i * (∫ ω, fwdDiff g (leaveOneSum J ζ i ω + 1) ∂P)) =
        ∑ i ∈ J, c i *
          (∫ ω, (fwdDiff g (leaveOneSum J ζ i ω + 1) -
            fwdDiff g (indepTotalSum J ζ ω + 1)) ∂P) := by
    have hconst : (∑ i ∈ J, c i * (∫ ω, fwdDiff g (indepTotalSum J ζ ω + 1) ∂P)) = 0 := by
      rw [← Finset.sum_mul, hsum_c, zero_mul]
    rw [← sub_zero (∑ i ∈ J, c i * _), ← hconst, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← mul_sub,
      integral_sub (integrable_fwdDiff_bound (measurable_leaveOneSum h_meas i) hfwd 0)
        (integrable_fwdDiff_bound hV_meas hfwd 0)]
  rw [integral_nbSteinOp_indep_split hr hp0 hp1 hz h_indep h_meas h_int3 h_mean]
  have hdecomp :
      (∑ i ∈ J,
        (p * (∫ ω, (ζ i ω : ℝ) ∂P) *
            (∫ ω, ∑ j ∈ Finset.range (ζ i ω), fwdDiff g (leaveOneSum J ζ i ω + j + 1) ∂P) +
          (1 - p) *
            (∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (ζ i ω),
              fwdDiff g (leaveOneSum J ζ i ω + j + 1) ∂P) -
          (∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (ζ i ω - 1),
            fwdDiff g (leaveOneSum J ζ i ω + j + 1) ∂P))) =
      ∑ i ∈ J,
        (p * (∫ ω, (ζ i ω : ℝ) ∂P) *
            (∫ ω, ∑ j ∈ Finset.range (ζ i ω),
              (fwdDiff g (leaveOneSum J ζ i ω + j + 1) -
                fwdDiff g (leaveOneSum J ζ i ω + 1)) ∂P) +
          (1 - p) *
            (∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (ζ i ω),
              (fwdDiff g (leaveOneSum J ζ i ω + j + 1) -
                fwdDiff g (leaveOneSum J ζ i ω + 1)) ∂P) -
          (∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (ζ i ω - 1),
            (fwdDiff g (leaveOneSum J ζ i ω + j + 1) -
              fwdDiff g (leaveOneSum J ζ i ω + 1)) ∂P)) +
        ∑ i ∈ J, c i *
          (∫ ω, (fwdDiff g (leaveOneSum J ζ i ω + 1) -
            fwdDiff g (indepTotalSum J ζ ω + 1)) ∂P) := by
    have hstep (i : ι) (hi : i ∈ J) :=
      indep_fwdDiff_center_split (indep_ζ_leaveOneSum h_indep h_meas hi) (h_meas i hi)
        (measurable_leaveOneSum h_meas i) (h_int3 i hi) p hM hfwd
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, h_zero_sub]
  rw [hdecomp, indepMeanVarFactor_def]
  have hS_main :
      |∑ i ∈ J,
        (p * (∫ ω, (ζ i ω : ℝ) ∂P) *
            (∫ ω, ∑ j ∈ Finset.range (ζ i ω),
              (fwdDiff g (leaveOneSum J ζ i ω + j + 1) -
                fwdDiff g (leaveOneSum J ζ i ω + 1)) ∂P) +
          (1 - p) *
            (∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (ζ i ω),
              (fwdDiff g (leaveOneSum J ζ i ω + j + 1) -
                fwdDiff g (leaveOneSum J ζ i ω + 1)) ∂P) -
          (∫ ω, (ζ i ω : ℝ) * ∑ j ∈ Finset.range (ζ i ω - 1),
            (fwdDiff g (leaveOneSum J ζ i ω + j + 1) -
              fwdDiff g (leaveOneSum J ζ i ω + 1)) ∂P))| ≤
      M * δ_pref *
        ∑ i ∈ J, ∑' k : ℕ,
          (((k + 2 : ℕ) * (k + 1 : ℕ) : ℕ) : ℝ) / 2 *
            |(p * (∫ ω, (ζ i ω : ℝ) ∂P) + (1 - p) * ((k + 2 : ℕ) : ℝ)) *
                P.real {ω | ζ i ω = k + 2} -
              ((k + 3 : ℕ) : ℝ) * P.real {ω | ζ i ω = k + 3}| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hVim := measurable_leaveOneSum h_meas i
    have hVi_ind := indep_ζ_leaveOneSum h_indep h_meas hi
    let S2 : ℕ → ℝ := fun k ↦ ∫ ω, ∑ j ∈ Finset.range k,
      (fwdDiff g (leaveOneSum J ζ i ω + j + 1) - fwdDiff g (leaveOneSum J ζ i ω + 1)) ∂P
    have hS2_vanish : ∀ k < 2, S2 k = 0 := fun k hk ↦ by interval_cases k <;> simp [S2]
    let w2 : ℕ → ℝ := fun k ↦ ((k * (k - 1) : ℕ) : ℝ) / 2
    have hw2_nonneg (k : ℕ) : 0 ≤ w2 k := by dsimp [w2]; positivity
    have hw2_le (k : ℕ) : w2 k ≤ (k : ℝ) ^ 2 := by
      dsimp [w2]
      have h1 : ((k * (k - 1) : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
        calc
          ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (k : ℝ) * (k : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le k 1)) (Nat.cast_nonneg _)
          _ = (k : ℝ) ^ 2 := (sq _).symm
      linarith [sq_nonneg (k : ℝ)]
    have hS2_bound (k : ℕ) : |S2 k| ≤ w2 k * (M * δ_pref) := by
      dsimp [S2]
      have hint_j (j : ℕ) : Integrable (fun ω ↦
          fwdDiff g (leaveOneSum J ζ i ω + j + 1) - fwdDiff g (leaveOneSum J ζ i ω + 1)) P :=
        (integrable_fwdDiff_bound hVim hfwd j).sub (integrable_fwdDiff_bound hVim hfwd 0)
      rw [MeasureTheory.integral_finsetSum (Finset.range k) fun j _ ↦ hint_j j]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ j ∈ Finset.range k,
            |∫ ω, (fwdDiff g (leaveOneSum J ζ i ω + j + 1) -
              fwdDiff g (leaveOneSum J ζ i ω + 1)) ∂P| ≤
          ∑ j ∈ Finset.range k, (j : ℝ) * (M * δ_pref) :=
            Finset.sum_le_sum fun j _ ↦
              indep_shift_diff_step_le h_indep h_meas hM hfwd hg_nonpos hi j
        _ = (∑ j ∈ Finset.range k, (j : ℝ)) * (M * δ_pref) := by rw [Finset.sum_mul]
        _ = w2 k * (M * δ_pref) := by
            congr 1
            have hsum_nat : 2 * (∑ j ∈ Finset.range k, j) = k * (k - 1) := by
              rw [mul_comm]; exact Finset.sum_range_id_mul_two k
            have hsum_real : (2 : ℝ) * (∑ j ∈ Finset.range k, (j : ℝ)) =
                ((k * (k - 1) : ℕ) : ℝ) := by
              have h := congrArg (Nat.cast : ℕ → ℝ) hsum_nat
              conv_lhs at h => rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
              exact h
            dsimp [w2]; linarith
    have hres := abs_cond_range_regroup_le hVi_ind (h_meas i hi) hVim (h_int3 i hi) p hM
      (mul_nonneg hM hδ_pref_nonneg) hfwd true 2 2 (by omega) le_rfl S2 w2
      (fun _ ↦ rfl) hS2_vanish hw2_nonneg hw2_le hS2_bound
    simpa only [↓reduceIte] using hres.trans_eq (congrArg ((M * δ_pref) * ·)
      (tsum_congr fun k ↦ by
        have hid : k + 2 - 1 = k + 1 := by omega
        simp only [w2, hid, mul_comm (k + 2) (k + 1)]))
  have hS_cov :
      |∑ i ∈ J, c i *
          (∫ ω, (fwdDiff g (leaveOneSum J ζ i ω + 1) -
            fwdDiff g (indepTotalSum J ζ ω + 1)) ∂P)| ≤
      M * δ_pref * ∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) ∂P) * |c i| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hVim := measurable_leaveOneSum h_meas i
    have hVi_ind := indep_ζ_leaveOneSum h_indep h_meas hi
    have hζ_int := integrable_natCast_of_cube (h_meas i hi) (h_int3 i hi)
    let T : ℕ → ℝ := fun k ↦
      ∫ ω, (fwdDiff g (leaveOneSum J ζ i ω + 1) - fwdDiff g (leaveOneSum J ζ i ω + k + 1)) ∂P
    have hT_bound (k : ℕ) : |T k| ≤ (k : ℝ) * (M * δ_pref) := by
      dsimp [T]
      have hneg := indep_shift_diff_step_le h_indep h_meas hM hfwd hg_nonpos hi k
      have hi1 := integrable_fwdDiff_bound (P := P) hVim hfwd 0
      have hi2 := integrable_fwdDiff_bound (P := P) hVim hfwd k
      have hneg_eq :
          (∫ ω, (fwdDiff g (leaveOneSum J ζ i ω + 1) -
              fwdDiff g (leaveOneSum J ζ i ω + k + 1)) ∂P) =
            -(∫ ω, (fwdDiff g (leaveOneSum J ζ i ω + k + 1) -
              fwdDiff g (leaveOneSum J ζ i ω + 1)) ∂P) := by
        rw [integral_sub (by simpa using hi1) hi2, integral_sub hi2 (by simpa using hi1)]; ring
      rw [hneg_eq, abs_neg]; exact hneg
    have hL_int : Integrable (fun ω ↦ (1 : ℝ) * (fwdDiff g (leaveOneSum J ζ i ω + 1) -
        fwdDiff g (leaveOneSum J ζ i ω + ζ i ω + 1))) P := by
      refine Integrable.of_bound
        (aestronglyMeasurable_of_discrete ((h_meas i hi).prodMk hVim)
          fun t ↦ 1 * (fwdDiff g (t.2 + 1) - fwdDiff g (t.2 + t.1 + 1)))
        (2 * M) (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, one_mul]
      have h1 : |fwdDiff g (leaveOneSum J ζ i ω + 1)| ≤ M := hfwd _ (by omega)
      have h2 : |fwdDiff g (leaveOneSum J ζ i ω + ζ i ω + 1)| ≤ M := hfwd _ (by omega)
      exact (abs_sub _ _).trans (by linarith)
    have hR_int : Integrable (fun ω ↦ (1 : ℝ) * T (ζ i ω)) P :=
      (hζ_int.mul_const (M * δ_pref)).mono'
        (aestronglyMeasurable_of_discrete (h_meas i hi) fun k ↦ (1 : ℝ) * T k)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, one_mul]; exact hT_bound _)
    have hcond :
        (∫ ω, (fwdDiff g (leaveOneSum J ζ i ω + 1) - fwdDiff g (indepTotalSum J ζ ω + 1)) ∂P) =
          ∫ ω, T (ζ i ω) ∂P := by
      have h_rew :
          (fun ω ↦ fwdDiff g (leaveOneSum J ζ i ω + 1) - fwdDiff g (indepTotalSum J ζ ω + 1)) =
            fun ω ↦ 1 * (fwdDiff g (leaveOneSum J ζ i ω + 1) -
              fwdDiff g (leaveOneSum J ζ i ω + ζ i ω + 1)) := by
        funext ω; rw [indepTotalSum_eq_leaveOneSum_add J ζ hi ω, one_mul]
      rw [h_rew]
      simpa only [one_mul] using integral_mul_indep_kernel hVi_ind (h_meas i hi) hVim
        (f := fun _ ↦ (1 : ℝ)) (φ := fun k v ↦ fwdDiff g (v + 1) - fwdDiff g (v + k + 1))
        (fun _ ↦ rfl) hL_int hR_int
    rw [abs_mul, hcond]
    calc
      |c i| * |∫ ω, T (ζ i ω) ∂P| ≤ |c i| * ∫ ω, |T (ζ i ω)| ∂P :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (abs_nonneg _)
      _ ≤ |c i| * ∫ ω, (ζ i ω : ℝ) * (M * δ_pref) ∂P := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine integral_mono (Integrable.abs (by simpa only [one_mul] using hR_int))
          (hζ_int.mul_const (M * δ_pref)) fun ω ↦ ?_
        simpa using hT_bound (ζ i ω)
      _ = M * δ_pref * ((∫ ω, (ζ i ω : ℝ) ∂P) * |c i|) := by rw [integral_mul_const]; ring
  calc
    |(∑ i ∈ J, _) + ∑ i ∈ J, c i * _| ≤
      |∑ i ∈ J, _| + |∑ i ∈ J, c i * _| := abs_add_le _ _
    _ ≤ M * δ_pref * (∑ i ∈ J, ∑' k : ℕ, _) +
        M * δ_pref * ∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) ∂P) * |c i| := add_le_add hS_main hS_cov
    _ = M * (δ_pref * (∑ i ∈ J, (∫ ω, (ζ i ω : ℝ) ∂P) * |c i| + ∑ i ∈ J, ∑' k : ℕ, _)) := by
      ring

/-! ### Theorem 3.2: Uniform and non-uniform bounds for independent sums -/

/-- **Theorem 3.2 (1), mean-matching case (`10:th2`)**: Uniform upper bound on `|𝔼[𝒜 g_z(V)]|`
for all `z ≥ 0` when `V = ∑_{i ∈ J} ζ_i` is a sum of independent `ℕ`-valued random variables
with `𝔼[N_{r,p}] = 𝔼[V]`. -/
theorem uniform_bound_independent_mean {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι} {ζ : ι → Ω → ℕ} {r p : ℝ}
    (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (h_indep : ProbabilityTheory.iIndepFun ζ P)
    (h_meas : ∀ i ∈ J, Measurable (ζ i))
    (h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P)
    (h_mean : r * (1 - p) / p = ∫ ω, (indepTotalSum J ζ ω : ℝ) ∂P)
    (z : ℝ) (hz : 0 ≤ z) :
    |∫ ω, nbSteinOp r p (nbSteinSol r p z) (indepTotalSum J ζ ω) ∂P| ≤
      (2 * Real.rpow p (-(r + 1)) - p⁻¹) * indepMeanFactor P J ζ p := by
  have hM : 0 ≤ 2 * Real.rpow p (-(r + 1)) - p⁻¹ :=
    (abs_nonneg _).trans (abs_fwdDiff_nbSteinSol_le hr hp0 hp1 hz 0)
  exact abs_integral_nbSteinOp_indep_mean_le_of_fwdDiff hr hp0 hp1 hz hM
    (fun k _ ↦ abs_fwdDiff_nbSteinSol_le hr hp0 hp1 hz k) h_indep h_meas h_int3 h_mean

/-- **Theorem 3.2 (2), mean-matching case (`10:th2`)**: Non-uniform upper bound on
`|𝔼[𝒜 g_z(V)]|` for all `z > 1` when `V = ∑_{i ∈ J} ζ_i` is a sum of independent `ℕ`-valued
random variables with `𝔼[N_{r,p}] = 𝔼[V]`. -/
theorem nonuniform_bound_independent_mean {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι} {ζ : ι → Ω → ℕ} {r p : ℝ}
    (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (h_indep : ProbabilityTheory.iIndepFun ζ P)
    (h_meas : ∀ i ∈ J, Measurable (ζ i))
    (h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P)
    (h_mean : r * (1 - p) / p = ∫ ω, (indepTotalSum J ζ ω : ℝ) ∂P)
    (z : ℝ) (hz : 1 < z) :
    |∫ ω, nbSteinOp r p (nbSteinSol r p z) (indepTotalSum J ζ ω) ∂P| ≤
      nbNonuniformFactor r p z * indepMeanFactor P J ζ p := by
  have hz0 : 0 ≤ z := by linarith
  have hM : 0 ≤ nbNonuniformFactor r p z :=
    (abs_nonneg _).trans (abs_fwdDiff_nbSteinSol_le_nonuniformFactor hr hp0 hp1 hz le_rfl)
  exact abs_integral_nbSteinOp_indep_mean_le_of_fwdDiff hr hp0 hp1 hz0 hM
    (fun k hk ↦ abs_fwdDiff_nbSteinSol_le_nonuniformFactor hr hp0 hp1 hz hk)
    h_indep h_meas h_int3 h_mean

/-- **Theorem 3.2 (1), mean-and-variance-matching case (`10:th2`)**: Uniform upper bound on
`|𝔼[𝒜 g_z(V)]|` for all `z ≥ 0` when `𝔼[N_{r,p}] = 𝔼[V]` and `Var(N_{r,p}) = Var(V)`. -/
theorem uniform_bound_independent_mean_var {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι} {ζ : ι → Ω → ℕ} {r p : ℝ}
    (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (h_indep : ProbabilityTheory.iIndepFun ζ P)
    (h_meas : ∀ i ∈ J, Measurable (ζ i))
    (h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P)
    (h_mean : r * (1 - p) / p = ∫ ω, (indepTotalSum J ζ ω : ℝ) ∂P)
    (h_var : r * (1 - p) / p ^ 2 =
      ProbabilityTheory.variance (fun ω ↦ (indepTotalSum J ζ ω : ℝ)) P)
    (z : ℝ) (hz : 0 ≤ z) :
    |∫ ω, nbSteinOp r p (nbSteinSol r p z) (indepTotalSum J ζ ω) ∂P| ≤
      (2 * Real.rpow p (-(r + 1)) - p⁻¹) * indepMeanVarFactor P J ζ p := by
  have hM : 0 ≤ 2 * Real.rpow p (-(r + 1)) - p⁻¹ :=
    (abs_nonneg _).trans (abs_fwdDiff_nbSteinSol_le hr hp0 hp1 hz 0)
  exact abs_integral_nbSteinOp_indep_mean_var_le_of_fwdDiff hr hp0 hp1 hz hM
    (fun k _ ↦ abs_fwdDiff_nbSteinSol_le hr hp0 hp1 hz k)
    (fun k _ ↦ fwdDiff_nbSteinSol_nonpos hr hp0 hp1 hz k) h_indep h_meas h_int3 h_mean h_var

/-- **Theorem 3.2 (2), mean-and-variance-matching case (`10:th2`)**: Non-uniform upper bound on
`|𝔼[𝒜 g_z(V)]|` for all `z > 1` when `𝔼[N_{r,p}] = 𝔼[V]` and `Var(N_{r,p}) = Var(V)`. -/
theorem nonuniform_bound_independent_mean_var {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : Finset ι} {ζ : ι → Ω → ℕ} {r p : ℝ}
    (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (h_indep : ProbabilityTheory.iIndepFun ζ P)
    (h_meas : ∀ i ∈ J, Measurable (ζ i))
    (h_int3 : ∀ i ∈ J, Integrable (fun ω ↦ (ζ i ω : ℝ) ^ 3) P)
    (h_mean : r * (1 - p) / p = ∫ ω, (indepTotalSum J ζ ω : ℝ) ∂P)
    (h_var : r * (1 - p) / p ^ 2 =
      ProbabilityTheory.variance (fun ω ↦ (indepTotalSum J ζ ω : ℝ)) P)
    (z : ℝ) (hz : 1 < z) :
    |∫ ω, nbSteinOp r p (nbSteinSol r p z) (indepTotalSum J ζ ω) ∂P| ≤
      nbNonuniformFactor r p z * indepMeanVarFactor P J ζ p := by
  have hz0 : 0 ≤ z := by linarith
  have hM : 0 ≤ nbNonuniformFactor r p z :=
    (abs_nonneg _).trans (abs_fwdDiff_nbSteinSol_le_nonuniformFactor hr hp0 hp1 hz le_rfl)
  exact abs_integral_nbSteinOp_indep_mean_var_le_of_fwdDiff hr hp0 hp1 hz0 hM
    (fun k hk ↦ abs_fwdDiff_nbSteinSol_le_nonuniformFactor hr hp0 hp1 hz hk)
    (fun k _ ↦ fwdDiff_nbSteinSol_nonpos hr hp0 hp1 hz0 k) h_indep h_meas h_int3 h_mean h_var

end Papers.arxiv_2105_07191
end
