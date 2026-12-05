module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Basarik, Jana Borzová, Lenka
   Halčinová, "Survival functions versus conditional aggregation-based survival functions
   on discrete space", arXiv:2103.05627v2, https://arxiv.org/abs/2103.05627v2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2103_05627.Characterization

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Section 4 Concrete Benchmarks and Counterexamples

This module formalizes the concrete `Fin 3` benchmark examples accompanying the characterization
theorems in Section 4 of Basarik, Borzová, and Halčinová (`arXiv:2103.05627v2`) under standard Lean
axioms:

- measure sensitivity at fixed input vector `example34Vec = ![1, 2, 1]` and conditional-sum FCA
  (`example41MeasureMu`, `example41MeasureNu`, `\label{ex:main}`);
- a non-maximum weighted-maximum FCA (`example44Family`) achieving survival-function coincidence
  for all monotone set measures at `example44Vec = ![2, 3, 4]` while failing at
  `example44FailVec = ![2, 5, 4]` (`\label{pr_vektor_y}` and follow-up vector).

## Main declarations

- `Papers.«arxiv-2103.05627».example41MeasureMu`, `Papers.«arxiv-2103.05627».example41MeasureNu`,
  `Papers.«arxiv-2103.05627».isNormalized_example41MeasureMu`,
  `Papers.«arxiv-2103.05627».isNormalized_example41MeasureNu`,
  `Papers.«arxiv-2103.05627».example41_mu_coincide`,
  `Papers.«arxiv-2103.05627».example41_nu_survivalFun`,
  `Papers.«arxiv-2103.05627».example41_nu_genSurvivalFun`,
  `Papers.«arxiv-2103.05627».example41_nu_not_coincide`
- `Papers.«arxiv-2103.05627».example44WeightsW`, `Papers.«arxiv-2103.05627».example44WeightsZ`,
  `Papers.«arxiv-2103.05627».example44Family`, `Papers.«arxiv-2103.05627».example44Vec`,
  `Papers.«arxiv-2103.05627».example44FailVec`,
  `Papers.«arxiv-2103.05627».example44_op_values`,
  `Papers.«arxiv-2103.05627».isMaxOnJumpChain_example44`,
  `Papers.«arxiv-2103.05627».example44_coincide`, `Papers.«arxiv-2103.05627».example44_ne_max`,
  `Papers.«arxiv-2103.05627».example44_fail_vec_survivalFun`,
  `Papers.«arxiv-2103.05627».example44_fail_vec_genSurvivalFun`,
  `Papers.«arxiv-2103.05627».example44_fail_vec_ne`,
  `Papers.«arxiv-2103.05627».example44_fail_vec_not_forall_coincide`

## Source correspondence

Compiled source `main_rev_clear.tex` (Section 4):
- `\label{ex:main}`: `example41MeasureMu`, `example41MeasureNu`, `isNormalized_example41MeasureMu`,
  `isNormalized_example41MeasureNu`, `example41_mu_coincide`, `example41_nu_survivalFun`,
  `example41_nu_genSurvivalFun`, `example41_nu_not_coincide`.
- `\label{pr_vektor_y}` & follow-up vector `y = (2, 5, 4)`: `example44WeightsW`,
  `example44WeightsZ`, `example44Family`, `example44Vec`, `example44FailVec`,
  `example44_op_values`, `isMaxOnJumpChain_example44`, `example44_coincide`, `example44_ne_max`,
  `example44_fail_vec_survivalFun`, `example44_fail_vec_genSurvivalFun`, `example44_fail_vec_ne`,
  `example44_fail_vec_not_forall_coincide`.
-/

@[expose] public section

namespace Papers.arxiv_2103_05627

open PaperLib.MeasureTheory Set
open scoped NNReal

/-! ### 1. Measure Sensitivity for a Fixed Vector and FCA -/

section Example41

/-- Normalized monotone set measure `μ` on `Fin 3` assigning `0` to `∅, {0}, {1}, {2}, {0, 1}`,
`1 / 2` to `{0, 2}` and `{1, 2}`, and `1` to `Set.univ`. -/
noncomputable def example41MeasureMu : MonotoneMeasure (Fin 3) where
  toFun S := by
    classical
    exact if (2 : Fin 3) ∈ S then
      if (0 : Fin 3) ∈ S then if (1 : Fin 3) ∈ S then 1 else 1 / 2
      else if (1 : Fin 3) ∈ S then 1 / 2 else 0
    else 0
  empty' := by simp
  mono' E F hEF := by
    classical
    dsimp only; split_ifs with h2E h0E h1E h2F h0F h1F
    all_goals try exact False.elim (by tauto)
    all_goals try exact le_rfl
    all_goals try exact zero_le
    all_goals rw [← NNReal.coe_le_coe]; push_cast; norm_num

/-- Pointwise evaluation formula for `example41MeasureMu`. -/
lemma example41MeasureMu_apply (S : Set (Fin 3)) [DecidablePred (· ∈ S)] :
    example41MeasureMu S =
      if (2 : Fin 3) ∈ S then
        if (0 : Fin 3) ∈ S then if (1 : Fin 3) ∈ S then 1 else 1 / 2
        else if (1 : Fin 3) ∈ S then 1 / 2 else 0
      else 0 := by
  change @ite ℝ≥0 ((2 : Fin 3) ∈ S) (Classical.propDecidable _) _ 0 = _
  refine ite_congr rfl (fun _ ↦ ?_) (fun _ ↦ rfl)
  exact ite_congr rfl
    (fun _ ↦ ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl))
    (fun _ ↦ ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl))

@[simp] lemma example41MeasureMu_univ : example41MeasureMu Set.univ = 1 := by
  classical rw [example41MeasureMu_apply]; simp

/-- `example41MeasureMu` is normalized (`example41MeasureMu Set.univ = 1`). -/
theorem isNormalized_example41MeasureMu : example41MeasureMu.IsNormalized := by
  rw [MonotoneMeasure.isNormalized_iff, example41MeasureMu_univ]

@[simp] lemma example41MeasureMu_singleton_one : example41MeasureMu {1} = 0 := by
  classical rw [example41MeasureMu_apply]; simp

@[simp] lemma example41MeasureMu_pair_zero_one : example41MeasureMu {0, 1} = 0 := by
  classical rw [example41MeasureMu_apply]; simp

/-- Normalized monotone set measure `ν` on `Fin 3` assigning `0` to `∅, {0}, {1}, {2}`,
`1 / 2` to every two-element subset `{0, 1}, {0, 2}, {1, 2}`, and `1` to `Set.univ`. -/
noncomputable def example41MeasureNu : MonotoneMeasure (Fin 3) where
  toFun S := by
    classical
    exact if S.ncard ≤ 1 then 0 else if S.ncard = 2 then 1 / 2 else 1
  empty' := by simp
  mono' E F hEF := by
    classical
    dsimp only
    have hle : E.ncard ≤ F.ncard := Set.ncard_le_ncard hEF F.toFinite
    split_ifs <;> first
      | omega | exact le_rfl | exact zero_le
      | exact (div_le_one (by norm_num)).mpr (by norm_num)

/-- Pointwise evaluation formula for `example41MeasureNu`. -/
lemma example41MeasureNu_apply (S : Set (Fin 3)) :
    example41MeasureNu S = if S.ncard ≤ 1 then 0 else if S.ncard = 2 then 1 / 2 else 1 := rfl

@[simp] lemma example41MeasureNu_univ : example41MeasureNu Set.univ = 1 := by
  rw [example41MeasureNu_apply, show (Set.univ : Set (Fin 3)).ncard = 3 by simp]; norm_num

/-- `example41MeasureNu` is normalized (`example41MeasureNu Set.univ = 1`). -/
theorem isNormalized_example41MeasureNu : example41MeasureNu.IsNormalized := by
  rw [MonotoneMeasure.isNormalized_iff, example41MeasureNu_univ]

@[simp] lemma example41MeasureNu_singleton_one : example41MeasureNu {1} = 0 := by
  rw [example41MeasureNu_apply]; simp

private lemma survivalFun_example34Vec_eq_Ico_zero_one {μ : MonotoneMeasure (Fin 3)}
    (huniv : μ Set.univ = 1) (h1 : μ {1} = 0) (α : ℝ≥0) :
    μ.survivalFun example34Vec α = (Set.Ico (0 : ℝ≥0) 1).indicator 1 α := by
  rw [MonotoneMeasure.survivalFun_apply]
  rcases lt_or_ge α 1 with hα1 | h1α
  · have hα2 : α < 2 := hα1.trans (by norm_num)
    have hmem : α ∈ Set.Ico (0 : ℝ≥0) 1 := ⟨zero_le, hα1⟩
    rw [show {i : Fin 3 | α < example34Vec i} = Set.univ by
      ext i; fin_cases i <;> simp [hα1, hα2], huniv, indicator_of_mem hmem, Pi.one_apply]
  · have hnot : α ∉ Set.Ico (0 : ℝ≥0) 1 := fun h ↦ not_lt_of_ge h1α h.2
    rw [indicator_of_notMem hnot]
    rcases lt_or_ge α 2 with hα2 | h2α
    · rw [show {i : Fin 3 | α < example34Vec i} = {1} by
        ext i; fin_cases i <;> simp [not_lt.mpr h1α, hα2], h1]
    · rw [show {i : Fin 3 | α < example34Vec i} = ∅ by
        ext i; fin_cases i <;>
          simp [not_lt.mpr ((show (1 : ℝ≥0) ≤ 2 by norm_num).trans h2α), not_lt.mpr h2α],
        MonotoneMeasure.apply_empty]

/-- Under `example41MeasureMu` and `example34Vec = ![1, 2, 1]`, both the standard and sum-based
generalized survival functions equal `(Set.Ico 0 1).indicator 1`. -/
theorem example41_mu_coincide (α : ℝ≥0) :
    (CondAggregationFamily.sum (Fin 3)).genSurvivalFun example41MeasureMu example34Vec α =
        (Set.Ico 0 1).indicator 1 α ∧
      example41MeasureMu.survivalFun example34Vec α = (Set.Ico 0 1).indicator 1 α := by
  have hsurv : example41MeasureMu.survivalFun example34Vec α = (Set.Ico 0 1).indicator 1 α :=
    survivalFun_example34Vec_eq_Ico_zero_one example41MeasureMu_univ
      example41MeasureMu_singleton_one α
  refine ⟨?_, hsurv⟩
  rw [← hsurv]
  refine le_antisymm ?_ ?_
  · rw [hsurv]
    rcases lt_or_ge α 1 with hα1 | h1α
    · have hmem : α ∈ Set.Ico (0 : ℝ≥0) 1 := ⟨zero_le, hα1⟩
      rw [indicator_of_mem hmem, Pi.one_apply]
      exact (CondAggregationFamily.genSurvivalFun_le_univ _ _ _ _).trans_eq example41MeasureMu_univ
    · have hnot : α ∉ Set.Ico (0 : ℝ≥0) 1 := fun h ↦ not_lt_of_ge h1α h.2
      rw [indicator_of_notMem hnot]
      have hc2 : ({(2 : Fin 3)} : Set (Fin 3))ᶜ = {0, 1} := by ext i; fin_cases i <;> decide
      have hop : (CondAggregationFamily.sum (Fin 3)).op {2} example34Vec ≤ α := by
        rw [CondAggregationFamily.sum_op_singleton, example34Vec_two]; exact h1α
      exact ((CondAggregationFamily.sum (Fin 3)).genSurvivalFun_le_of_op_le example41MeasureMu
        (mem_univ _) hop).trans_eq (by rw [hc2, example41MeasureMu_pair_zero_one])
  · refine CondAggregationFamily.le_genSurvivalFun_iff.mpr fun E _ hop ↦ ?_
    exact example41MeasureMu.survivalFun_le_apply_compl_of_setMax_le
      ((CondAggregationFamily.setMax_le_sum_op E example34Vec).trans hop)

/-- Standard survival function of `example34Vec = ![1, 2, 1]` under `example41MeasureNu`:
`example41MeasureNu.survivalFun example34Vec α = (Set.Ico 0 1).indicator 1 α`. -/
theorem example41_nu_survivalFun (α : ℝ≥0) :
    example41MeasureNu.survivalFun example34Vec α = (Set.Ico 0 1).indicator 1 α :=
  survivalFun_example34Vec_eq_Ico_zero_one example41MeasureNu_univ
    example41MeasureNu_singleton_one α

/-- Sum-based generalized survival function of `example34Vec = ![1, 2, 1]` under
`example41MeasureNu`: equals `(Set.Ico 0 1).indicator 1 α + (1 / 2) * (Set.Ico 1 2).indicator 1 α`.
-/
theorem example41_nu_genSurvivalFun (α : ℝ≥0) :
    (CondAggregationFamily.sum (Fin 3)).genSurvivalFun example41MeasureNu example34Vec α =
      (Set.Ico 0 1).indicator 1 α + (1 / 2 : ℝ≥0) * (Set.Ico 1 2).indicator 1 α := by
  rcases lt_or_ge α 1 with hα1 | h1α
  · have hmem0 : α ∈ Set.Ico (0 : ℝ≥0) 1 := ⟨zero_le, hα1⟩
    have hnot1 : α ∉ Set.Ico (1 : ℝ≥0) 2 := fun h ↦ not_lt_of_ge h.1 hα1
    rw [indicator_of_mem hmem0, indicator_of_notMem hnot1]
    simp only [Pi.one_apply, mul_zero, add_zero]
    refine le_antisymm
      ((CondAggregationFamily.genSurvivalFun_le_univ _ _ _ _).trans_eq example41MeasureNu_univ)
      (CondAggregationFamily.le_genSurvivalFun_iff.mpr fun E _ hop ↦ ?_)
    rcases E.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · have h1le : (1 : ℝ≥0) ≤ example34Vec i := by fin_cases i <;> norm_num
      have hle : (1 : ℝ≥0) ≤ α :=
        (h1le.trans (le_setMax hi)).trans ((CondAggregationFamily.setMax_le_sum_op E _).trans hop)
      exact absurd hα1 (not_lt.mpr hle)
  · rcases lt_or_ge α 2 with hα2 | h2α
    · have hnot0 : α ∉ Set.Ico (0 : ℝ≥0) 1 := fun h ↦ not_lt_of_ge h1α h.2
      have hmem1 : α ∈ Set.Ico (1 : ℝ≥0) 2 := ⟨h1α, hα2⟩
      rw [indicator_of_notMem hnot0, indicator_of_mem hmem1]
      simp only [Pi.one_apply, zero_add, mul_one]
      refine le_antisymm ?_ (CondAggregationFamily.le_genSurvivalFun_iff.mpr fun E _ hop ↦ ?_)
      · have hop0 : (CondAggregationFamily.sum (Fin 3)).op {0} example34Vec ≤ α := by
          rw [CondAggregationFamily.sum_op_singleton, example34Vec_zero]; exact h1α
        have hc0 : ({(0 : Fin 3)} : Set (Fin 3))ᶜ.ncard = 2 := by
          have heq : ({(0 : Fin 3)} : Set (Fin 3))ᶜ = {1, 2} := by ext i; fin_cases i <;> decide
          rw [heq]; exact Set.ncard_pair (by decide)
        exact ((CondAggregationFamily.sum (Fin 3)).genSurvivalFun_le_of_op_le example41MeasureNu
          (mem_univ _) hop0).trans_eq (by rw [example41MeasureNu_apply, hc0]; norm_num)
      · have hcard : E.ncard ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ E.ncard := by omega
          have hge2 : (2 : ℝ≥0) ≤ (CondAggregationFamily.sum (Fin 3)).op E example34Vec := by
            classical
            rw [CondAggregationFamily.sum_op]
            have hsum_ge : ∑ i : Fin 3, E.indicator (fun _ ↦ (1 : ℝ≥0)) i ≤
                ∑ i : Fin 3, E.indicator example34Vec i :=
              Finset.sum_le_sum fun i _ ↦ indicator_le_indicator (by fin_cases i <;> norm_num)
            have h1 : ∑ i : Fin 3, E.indicator (fun _ ↦ (1 : ℝ≥0)) i = (E.ncard : ℝ≥0) := by
              have hf : ∑ i : Fin 3, E.indicator (fun _ ↦ (1 : ℝ≥0)) i =
                  ∑ _i ∈ E.toFinset, (1 : ℝ≥0) := by
                rw [← Finset.sum_subset (Finset.subset_univ E.toFinset)]
                · exact Finset.sum_congr rfl fun i hi ↦ indicator_of_mem (Set.mem_toFinset.mp hi) _
                · exact fun i _ hi ↦ indicator_of_notMem (fun h ↦ hi (Set.mem_toFinset.mpr h)) _
              rw [hf, Finset.sum_const, nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card']
            exact ((Nat.cast_le (α := ℝ≥0)).mpr h2).trans (h1.symm.trans_le hsum_ge)
          exact not_le_of_gt hα2 (hge2.trans hop)
        have htot := Set.ncard_add_ncard_compl E
        rw [Nat.card_fin] at htot
        rw [example41MeasureNu_apply]
        split_ifs with hle1 h2
        · omega
        · exact le_rfl
        · exact (div_le_one (by norm_num)).mpr (by norm_num)
    · have hnot0 : α ∉ Set.Ico (0 : ℝ≥0) 1 := fun h ↦ not_lt_of_ge h1α h.2
      have hnot1 : α ∉ Set.Ico (1 : ℝ≥0) 2 := fun h ↦ not_lt_of_ge h2α h.2
      rw [indicator_of_notMem hnot0, indicator_of_notMem hnot1]
      simp only [mul_zero, add_zero]
      refine le_antisymm ?_ zero_le
      have hop : (CondAggregationFamily.sum (Fin 3)).op {0, 2} example34Vec ≤ α := by
        rw [CondAggregationFamily.sum_op, Fin.sum_univ_three]
        have hsum : ({(0 : Fin 3), 2} : Set (Fin 3)).indicator example34Vec 0 +
            ({(0 : Fin 3), 2} : Set (Fin 3)).indicator example34Vec 1 +
            ({(0 : Fin 3), 2} : Set (Fin 3)).indicator example34Vec 2 = 2 := by
          norm_num [indicator_of_mem, indicator_of_notMem]
        exact hsum.le.trans h2α
      have hc : ({(0 : Fin 3), 2} : Set (Fin 3))ᶜ = {1} := by ext i; fin_cases i <;> decide
      exact ((CondAggregationFamily.sum (Fin 3)).genSurvivalFun_le_of_op_le example41MeasureNu
        (mem_univ _) hop).trans_eq (by rw [hc, example41MeasureNu_singleton_one])

/-- Changing the monotone measure from `example41MeasureMu` to `example41MeasureNu` breaks
survival-function coincidence at `α = 1`. -/
theorem example41_nu_not_coincide :
    (CondAggregationFamily.sum (Fin 3)).genSurvivalFun example41MeasureNu example34Vec 1 ≠
      example41MeasureNu.survivalFun example34Vec 1 := by
  rw [example41_nu_genSurvivalFun, example41_nu_survivalFun]
  have h0 : (1 : ℝ≥0) ∉ Set.Ico (0 : ℝ≥0) 1 := fun h ↦ lt_irrefl _ h.2
  have h1 : (1 : ℝ≥0) ∈ Set.Ico (1 : ℝ≥0) 2 := ⟨le_rfl, by norm_num⟩
  rw [indicator_of_notMem h0, indicator_of_mem h1]
  simp

end Example41

/-! ### 2. Weighted-Maximum Example Achieving Equality for One Vector Only -/

section Example44

/-- Weight vector `w = (1 / 2, 1 / 2, 1)` on `Fin 3`. -/
noncomputable def example44WeightsW : Fin 3 → ℝ≥0 := ![1 / 2, 1 / 2, 1]

/-- Denominator weight vector `z = (1 / 2, 1 / 4, 1)` on `Fin 3`. -/
noncomputable def example44WeightsZ : Fin 3 → ℝ≥0 := ![1 / 2, 1 / 4, 1]

lemma example44WeightsZ_pos (i : Fin 3) : 0 < example44WeightsZ i := by
  fin_cases i <;> norm_num [example44WeightsZ]

/-- Weighted-maximum FCA on `Fin 3` with weights `w = (1 / 2, 1 / 2, 1)` and
`z = (1 / 2, 1 / 4, 1)`. -/
noncomputable def example44Family : CondAggregationFamily (Fin 3) :=
  CondAggregationFamily.weightedMax example44WeightsW example44WeightsZ example44WeightsZ_pos

/-- Input vector `x = ![2, 3, 4]` for `example44Family`. -/
def example44Vec : Fin 3 → ℝ≥0 := ![2, 3, 4]

/-- Second input vector `y = ![2, 5, 4]` on which `example44Family` breaks survival-function
coincidence. -/
def example44FailVec : Fin 3 → ℝ≥0 := ![2, 5, 4]

lemma example44Vec_def : example44Vec = ![2, 3, 4] := rfl
@[simp, grind =] lemma example44Vec_zero : example44Vec 0 = 2 := rfl
@[simp, grind =] lemma example44Vec_one : example44Vec 1 = 3 := rfl
@[simp, grind =] lemma example44Vec_two : example44Vec 2 = 4 := rfl

lemma example44FailVec_def : example44FailVec = ![2, 5, 4] := rfl
@[simp, grind =] lemma example44FailVec_zero : example44FailVec 0 = 2 := rfl
@[simp, grind =] lemma example44FailVec_one : example44FailVec 1 = 5 := rfl
@[simp, grind =] lemma example44FailVec_two : example44FailVec 2 = 4 := rfl

private lemma setMax_eq_of_fin3_vals (E : Set (Fin 3)) (f : Fin 3 → ℝ≥0) [DecidablePred (· ∈ E)] :
    setMax E f =
      max (if (0 : Fin 3) ∈ E then f 0 else 0)
        (max (if (1 : Fin 3) ∈ E then f 1 else 0) (if (2 : Fin 3) ∈ E then f 2 else 0)) := by
  refine le_antisymm (setMax_le_iff.mpr fun i hi ↦ ?_) (max_le ?_ (max_le ?_ ?_))
  · fin_cases i
    · have h0 : (0 : Fin 3) ∈ E := hi
      simp [h0]
    · have h1 : (1 : Fin 3) ∈ E := hi
      simp [h1]
    · have h2 : (2 : Fin 3) ∈ E := hi
      simp [h2]
  · split_ifs with h0
    · exact le_setMax h0
    · exact zero_le
  · split_ifs with h1
    · exact le_setMax h1
    · exact zero_le
  · split_ifs with h2
    · exact le_setMax h2
    · exact zero_le

private lemma example44Family_op_eq (E : Set (Fin 3)) (v : Fin 3 → ℝ≥0) [DecidablePred (· ∈ E)] :
    example44Family.op E v =
      max (if (0 : Fin 3) ∈ E then v 0 * (1 / 2) else 0)
        (max (if (1 : Fin 3) ∈ E then v 1 * (1 / 2) else 0)
          (if (2 : Fin 3) ∈ E then v 2 * 1 else 0)) /
      max (if (0 : Fin 3) ∈ E then (1 / 2 : ℝ≥0) else 0)
        (max (if (1 : Fin 3) ∈ E then (1 / 4 : ℝ≥0) else 0)
          (if (2 : Fin 3) ∈ E then (1 : ℝ≥0) else 0)) := by
  rw [example44Family, CondAggregationFamily.weightedMax_op, setMax_eq_of_fin3_vals,
    setMax_eq_of_fin3_vals]
  rfl

/-- Explicit values of `example44Family.op E example44Vec` on all eight subsets of `Fin 3`,
showing agreement with `setMax E example44Vec` on every subset except `{1}` (where it equals `6`
versus `3`). -/
theorem example44_op_values :
    example44Family.op {(1 : Fin 3)} example44Vec = 6 ∧
      setMax {(1 : Fin 3)} example44Vec = 3 ∧
      ∀ E : Set (Fin 3), E ≠ {(1 : Fin 3)} →
        example44Family.op E example44Vec = setMax E example44Vec := by
  classical
  refine ⟨?_, by simp, fun E hE ↦ ?_⟩
  · rw [example44Family_op_eq, ← NNReal.coe_inj]; push_cast
    simp only [mem_singleton_iff, Fin.isValue, Fin.reduceEq, ↓reduceIte, example44Vec_one]
    norm_num
  · rw [example44Family_op_eq, setMax_eq_of_fin3_vals]
    by_cases h0 : (0 : Fin 3) ∈ E <;> by_cases h1 : (1 : Fin 3) ∈ E <;>
      by_cases h2 : (2 : Fin 3) ∈ E
    · rw [← NNReal.coe_inj]; push_cast; simp [h0, h1, h2]; norm_num
    · rw [← NNReal.coe_inj]; push_cast; simp [h0, h1, h2]; norm_num
    · rw [← NNReal.coe_inj]; push_cast; simp [h0, h1, h2]; norm_num
    · rw [← NNReal.coe_inj]; push_cast; simp [h0, h1, h2]
    · rw [← NNReal.coe_inj]; push_cast; simp [h0, h1, h2]; norm_num
    · exfalso; apply hE; ext i; fin_cases i <;> simp [h0, h1, h2]
    · rw [← NNReal.coe_inj]; push_cast; simp [h0, h1, h2]
    · rw [← NNReal.coe_inj]; push_cast; simp [h0, h1, h2]

/-- `example44Family` satisfies `IsMaxOnJumpChain` at `example44Vec = ![2, 3, 4]`. -/
theorem isMaxOnJumpChain_example44 : IsMaxOnJumpChain example44Family example44Vec := by
  rcases example44_op_values with ⟨h6, h3, hother⟩
  refine isMaxOnJumpChain_iff.mpr ⟨subset_univ _, fun k hk ↦ ?_, fun E _ ↦ ?_⟩
  · apply hother
    intro heq
    have hcard : ({(1 : Fin 3)} : Set (Fin 3)).ncard = k := by
      rw [← heq, ncard_compl_upperTailSet_succ example44Vec (le_of_mem_psiSet hk)]
    rw [Set.ncard_singleton] at hcard
    subst hcard
    have hu2 : (upperTailSet example44Vec 2)ᶜ = {(0 : Fin 3)} := by
      have hmono : Monotone (example44Vec ∘ Equiv.refl (Fin 3)) := monotone_example38Vec
      rw [← permUpperSet_succ_eq_upperTailSet_of_mem_psiSet hmono hk]
      ext i; fin_cases i <;> simp
    rw [hu2] at heq
    have h0 : (0 : Fin 3) ∈ ({(1 : Fin 3)} : Set (Fin 3)) := heq ▸ mem_singleton 0
    simp at h0
  · by_cases hE : E = {1}
    · subst hE; rw [h6, h3]; norm_num
    · rw [hother E hE]

/-- For `example44Vec = ![2, 3, 4]` and every monotone set measure `μ`, the generalized survival
function of `example44Family` coincides with `μ.survivalFun example44Vec` and expands explicitly
on `[0, 2)`, `[2, 3)`, `[3, 4)`. -/
theorem example44_coincide (μ : MonotoneMeasure (Fin 3)) (α : ℝ≥0) :
    example44Family.genSurvivalFun μ example44Vec α = μ.survivalFun example44Vec α ∧
      μ.survivalFun example44Vec α =
        μ Set.univ * (Set.Ico 0 2).indicator 1 α +
          μ {1, 2} * (Set.Ico 2 3).indicator 1 α +
          μ {2} * (Set.Ico 3 4).indicator 1 α := by
  have hcoinc : example44Family.genSurvivalFun μ example44Vec α = μ.survivalFun example44Vec α :=
    (forall_all_measures_genSurvivalFun_eq_survivalFun_iff example44Family example44Vec).mpr
      isMaxOnJumpChain_example44 μ α
  refine ⟨hcoinc, ?_⟩
  rw [MonotoneMeasure.survivalFun_apply]
  rcases lt_or_ge α 2 with hα2 | h2α
  · have hα3 : α < 3 := hα2.trans (by norm_num)
    have hα4 : α < 4 := hα2.trans (by norm_num)
    have hm0 : α ∈ Set.Ico (0 : ℝ≥0) 2 := ⟨zero_le, hα2⟩
    have hn1 : α ∉ Set.Ico (2 : ℝ≥0) 3 := fun h ↦ not_lt_of_ge h.1 hα2
    have hn2 : α ∉ Set.Ico (3 : ℝ≥0) 4 := fun h ↦ not_lt_of_ge h.1 hα3
    rw [show {i : Fin 3 | α < example44Vec i} = Set.univ by
        ext i; fin_cases i <;> simp [hα2, hα3, hα4],
      indicator_of_mem hm0, indicator_of_notMem hn1, indicator_of_notMem hn2]
    simp
  · rcases lt_or_ge α 3 with hα3 | h3α
    · have hα4 : α < 4 := hα3.trans (by norm_num)
      have hn0 : α ∉ Set.Ico (0 : ℝ≥0) 2 := fun h ↦ not_lt_of_ge h2α h.2
      have hm1 : α ∈ Set.Ico (2 : ℝ≥0) 3 := ⟨h2α, hα3⟩
      have hn2 : α ∉ Set.Ico (3 : ℝ≥0) 4 := fun h ↦ not_lt_of_ge h.1 hα3
      rw [show {i : Fin 3 | α < example44Vec i} = {1, 2} by
          ext i; fin_cases i <;> simp [not_lt.mpr h2α, hα3, hα4],
        indicator_of_notMem hn0, indicator_of_mem hm1, indicator_of_notMem hn2]
      simp
    · rcases lt_or_ge α 4 with hα4 | h4α
      · have hn0 : α ∉ Set.Ico (0 : ℝ≥0) 2 := fun h ↦ not_lt_of_ge h2α h.2
        have hn1 : α ∉ Set.Ico (2 : ℝ≥0) 3 := fun h ↦ not_lt_of_ge h3α h.2
        have hm2 : α ∈ Set.Ico (3 : ℝ≥0) 4 := ⟨h3α, hα4⟩
        rw [show {i : Fin 3 | α < example44Vec i} = {2} by
            ext i; fin_cases i <;> simp [not_lt.mpr h2α, not_lt.mpr h3α, hα4],
          indicator_of_notMem hn0, indicator_of_notMem hn1, indicator_of_mem hm2]
        simp
      · have hn0 : α ∉ Set.Ico (0 : ℝ≥0) 2 := fun h ↦ not_lt_of_ge h2α h.2
        have hn1 : α ∉ Set.Ico (2 : ℝ≥0) 3 := fun h ↦ not_lt_of_ge h3α h.2
        have hn2 : α ∉ Set.Ico (3 : ℝ≥0) 4 := fun h ↦ not_lt_of_ge h4α h.2
        rw [show {i : Fin 3 | α < example44Vec i} = ∅ by
            ext i; fin_cases i <;> simp [not_lt.mpr h2α, not_lt.mpr h3α, not_lt.mpr h4α],
          MonotoneMeasure.apply_empty,
          indicator_of_notMem hn0, indicator_of_notMem hn1, indicator_of_notMem hn2]
        simp

/-- `example44Family ≠ CondAggregationFamily.max (Fin 3)`, witnessing that fixed-vector coincidence
across all monotone measures does not force `𝒜 = CondAggregationFamily.max (Fin 3)`. -/
theorem example44_ne_max : example44Family ≠ CondAggregationFamily.max (Fin 3) := by
  intro heq
  have hop := congrFun (congrFun (congrArg CondAggregationFamily.op heq) {1}) example44Vec
  rw [example44_op_values.1, CondAggregationFamily.max_op, example44_op_values.2.1] at hop
  norm_num at hop

/-- Standard survival function of `example44FailVec = ![2, 5, 4]` for any monotone measure `μ`. -/
theorem example44_fail_vec_survivalFun (μ : MonotoneMeasure (Fin 3)) (α : ℝ≥0) :
    μ.survivalFun example44FailVec α =
      μ Set.univ * (Set.Ico 0 2).indicator 1 α +
        μ {1, 2} * (Set.Ico 2 4).indicator 1 α +
        μ {1} * (Set.Ico 4 5).indicator 1 α := by
  rw [MonotoneMeasure.survivalFun_apply]
  rcases lt_or_ge α 2 with hα2 | h2α
  · have hα4 : α < 4 := hα2.trans (by norm_num)
    have hα5 : α < 5 := hα2.trans (by norm_num)
    have hm0 : α ∈ Set.Ico (0 : ℝ≥0) 2 := ⟨zero_le, hα2⟩
    have hn1 : α ∉ Set.Ico (2 : ℝ≥0) 4 := fun h ↦ not_lt_of_ge h.1 hα2
    have hn2 : α ∉ Set.Ico (4 : ℝ≥0) 5 := fun h ↦ not_lt_of_ge h.1 hα4
    rw [show {i : Fin 3 | α < example44FailVec i} = Set.univ by
        ext i; fin_cases i <;> simp [hα2, hα4, hα5],
      indicator_of_mem hm0, indicator_of_notMem hn1, indicator_of_notMem hn2]
    simp
  · rcases lt_or_ge α 4 with hα4 | h4α
    · have hα5 : α < 5 := hα4.trans (by norm_num)
      have hn0 : α ∉ Set.Ico (0 : ℝ≥0) 2 := fun h ↦ not_lt_of_ge h2α h.2
      have hm1 : α ∈ Set.Ico (2 : ℝ≥0) 4 := ⟨h2α, hα4⟩
      have hn2 : α ∉ Set.Ico (4 : ℝ≥0) 5 := fun h ↦ not_lt_of_ge h.1 hα4
      rw [show {i : Fin 3 | α < example44FailVec i} = {1, 2} by
          ext i; fin_cases i <;> simp [not_lt.mpr h2α, hα4, hα5],
        indicator_of_notMem hn0, indicator_of_mem hm1, indicator_of_notMem hn2]
      simp
    · rcases lt_or_ge α 5 with hα5 | h5α
      · have hn0 : α ∉ Set.Ico (0 : ℝ≥0) 2 := fun h ↦ not_lt_of_ge h2α h.2
        have hn1 : α ∉ Set.Ico (2 : ℝ≥0) 4 := fun h ↦ not_lt_of_ge h4α h.2
        have hm2 : α ∈ Set.Ico (4 : ℝ≥0) 5 := ⟨h4α, hα5⟩
        rw [show {i : Fin 3 | α < example44FailVec i} = {1} by
            ext i; fin_cases i <;> simp [not_lt.mpr h2α, not_lt.mpr h4α, hα5],
          indicator_of_notMem hn0, indicator_of_notMem hn1, indicator_of_mem hm2]
        simp
      · have hn0 : α ∉ Set.Ico (0 : ℝ≥0) 2 := fun h ↦ not_lt_of_ge h2α h.2
        have hn1 : α ∉ Set.Ico (2 : ℝ≥0) 4 := fun h ↦ not_lt_of_ge h4α h.2
        have hn2 : α ∉ Set.Ico (4 : ℝ≥0) 5 := fun h ↦ not_lt_of_ge h5α h.2
        rw [show {i : Fin 3 | α < example44FailVec i} = ∅ by
            ext i; fin_cases i <;> simp [not_lt.mpr h2α, not_lt.mpr h4α, not_lt.mpr h5α],
          MonotoneMeasure.apply_empty,
          indicator_of_notMem hn0, indicator_of_notMem hn1, indicator_of_notMem hn2]
        simp

/-- Generalized survival function of `example44FailVec = ![2, 5, 4]` under `example44Family` for
any monotone set measure `μ`: equals
`μ Set.univ * (Set.Ico 0 2).indicator 1 α + μ {1, 2} * (Set.Ico 2 4).indicator 1 α`. -/
theorem example44_fail_vec_genSurvivalFun (μ : MonotoneMeasure (Fin 3)) (α : ℝ≥0) :
    example44Family.genSurvivalFun μ example44FailVec α =
      μ Set.univ * (Set.Ico 0 2).indicator 1 α +
        μ {1, 2} * (Set.Ico 2 4).indicator 1 α := by
  classical
  have hge_of_nonempty : ∀ E : Set (Fin 3), E.Nonempty →
      (2 : ℝ≥0) ≤ example44Family.op E example44FailVec := by
    intro E hne
    rw [example44Family_op_eq]
    by_cases h0 : (0 : Fin 3) ∈ E <;> by_cases h1 : (1 : Fin 3) ∈ E <;>
      by_cases h2 : (2 : Fin 3) ∈ E
    · rw [← NNReal.coe_le_coe]; push_cast; simp [h0, h1, h2]; norm_num
    · rw [← NNReal.coe_le_coe]; push_cast; simp [h0, h1, h2]; norm_num
    · rw [← NNReal.coe_le_coe]; push_cast; simp [h0, h1, h2]; norm_num
    · rw [← NNReal.coe_le_coe]; push_cast; simp [h0, h1, h2]
    · rw [← NNReal.coe_le_coe]; push_cast; simp [h0, h1, h2]; norm_num
    · rw [← NNReal.coe_le_coe]; push_cast; simp [h0, h1, h2]; norm_num
    · rw [← NNReal.coe_le_coe]; push_cast; simp [h0, h1, h2]; norm_num
    · exfalso; rcases hne with ⟨i, hi⟩; fin_cases i <;> contradiction
  have hge4_of_mem : ∀ E : Set (Fin 3), ((1 : Fin 3) ∈ E ∨ (2 : Fin 3) ∈ E) →
      (4 : ℝ≥0) ≤ example44Family.op E example44FailVec := by
    intro E hmem
    rw [example44Family_op_eq]
    by_cases h0 : (0 : Fin 3) ∈ E <;> by_cases h1 : (1 : Fin 3) ∈ E <;>
      by_cases h2 : (2 : Fin 3) ∈ E
    · rw [← NNReal.coe_le_coe]; push_cast; simp [h0, h1, h2]; norm_num
    · rw [← NNReal.coe_le_coe]; push_cast; simp [h0, h1, h2]; norm_num
    · rw [← NNReal.coe_le_coe]; push_cast; simp [h0, h1, h2]; norm_num
    · exfalso; rcases hmem with h | h <;> contradiction
    · rw [← NNReal.coe_le_coe]; push_cast; simp [h0, h1, h2]; norm_num
    · rw [← NNReal.coe_le_coe]; push_cast; simp [h0, h1, h2]; norm_num
    · rw [← NNReal.coe_le_coe]; push_cast; simp [h0, h1, h2]
    · exfalso; rcases hmem with h | h <;> contradiction
  have hop_zero : example44Family.op {0} example44FailVec = 2 := by
    rw [example44Family_op_eq, ← NNReal.coe_inj]; push_cast
    simp only [mem_singleton_iff, Fin.isValue, Fin.reduceEq, ↓reduceIte, example44FailVec_zero]
    norm_num
  have hop_univ : example44Family.op Set.univ example44FailVec = 4 := by
    rw [example44Family_op_eq, ← NNReal.coe_inj]; push_cast
    simp only [mem_univ, ↓reduceIte, example44FailVec_zero, example44FailVec_one,
      example44FailVec_two]
    norm_num
  rcases lt_or_ge α 2 with hα2 | h2α
  · have hm0 : α ∈ Set.Ico (0 : ℝ≥0) 2 := ⟨zero_le, hα2⟩
    have hn1 : α ∉ Set.Ico (2 : ℝ≥0) 4 := fun h ↦ not_lt_of_ge h.1 hα2
    rw [indicator_of_mem hm0, indicator_of_notMem hn1]
    simp only [Pi.one_apply, mul_one, mul_zero, add_zero]
    refine le_antisymm (CondAggregationFamily.genSurvivalFun_le_univ _ _ _ _)
      (CondAggregationFamily.le_genSurvivalFun_iff.mpr fun E _ hop ↦ ?_)
    rcases E.eq_empty_or_nonempty with rfl | hne
    · simp
    · exact absurd hα2 (not_lt.mpr ((hge_of_nonempty E hne).trans hop))
  · rcases lt_or_ge α 4 with hα4 | h4α
    · have hn0 : α ∉ Set.Ico (0 : ℝ≥0) 2 := fun h ↦ not_lt_of_ge h2α h.2
      have hm1 : α ∈ Set.Ico (2 : ℝ≥0) 4 := ⟨h2α, hα4⟩
      rw [indicator_of_notMem hn0, indicator_of_mem hm1]
      simp only [Pi.one_apply, mul_zero, zero_add, mul_one]
      refine le_antisymm ?_ (CondAggregationFamily.le_genSurvivalFun_iff.mpr fun E _ hop ↦ ?_)
      · have hc0 : ({(0 : Fin 3)} : Set (Fin 3))ᶜ = {1, 2} := by ext i; fin_cases i <;> decide
        exact (example44Family.genSurvivalFun_le_of_op_le μ (mem_univ {0})
          (hop_zero.le.trans h2α)).trans_eq (by rw [hc0])
      · refine μ.apply_mono fun i hi hiE ↦ ?_
        have hor : (1 : Fin 3) ∈ E ∨ (2 : Fin 3) ∈ E := by
          rcases hi with rfl | rfl
          · exact Or.inl hiE
          · exact Or.inr hiE
        exact not_lt_of_ge ((hge4_of_mem E hor).trans hop) hα4
    · have hn0 : α ∉ Set.Ico (0 : ℝ≥0) 2 := fun h ↦ not_lt_of_ge h2α h.2
      have hn1 : α ∉ Set.Ico (2 : ℝ≥0) 4 := fun h ↦ not_lt_of_ge h4α h.2
      rw [indicator_of_notMem hn0, indicator_of_notMem hn1]
      simp only [mul_zero, add_zero]
      refine le_antisymm ?_ zero_le
      exact (example44Family.genSurvivalFun_le_of_op_le μ (mem_univ Set.univ)
        (hop_univ.le.trans h4α)).trans_eq (by simp)

/-- On `example44FailVec = ![2, 5, 4]`, for any monotone measure `μ` with `0 < μ {1}` (in
particular `MonotoneMeasure.counting (Fin 3)`), `example44Family.genSurvivalFun μ` differs from
`μ.survivalFun` at `α = 4`. -/
theorem example44_fail_vec_ne {μ : MonotoneMeasure (Fin 3)} (hμ : 0 < μ {1}) :
    example44Family.genSurvivalFun μ example44FailVec 4 ≠ μ.survivalFun example44FailVec 4 := by
  rw [example44_fail_vec_genSurvivalFun, example44_fail_vec_survivalFun]
  have h0 : (4 : ℝ≥0) ∉ Set.Ico (0 : ℝ≥0) 2 := fun h ↦ not_lt_of_ge (by norm_num) h.2
  have h1 : (4 : ℝ≥0) ∉ Set.Ico (2 : ℝ≥0) 4 := fun h ↦ lt_irrefl _ h.2
  have h2 : (4 : ℝ≥0) ∈ Set.Ico (4 : ℝ≥0) 5 := ⟨le_rfl, by norm_num⟩
  rw [indicator_of_notMem h0, indicator_of_notMem h1, indicator_of_mem h2]
  simpa using hμ.ne

/-- On `example44FailVec = ![2, 5, 4]`, survival-function coincidence fails to hold universally
across all positive monotone set measures on `Fin 3`, witnessed by
`MonotoneMeasure.counting (Fin 3)`. -/
theorem example44_fail_vec_not_forall_coincide :
    ¬ ∀ μ : MonotoneMeasure (Fin 3), μ.IsPositive →
        ∀ α, example44Family.genSurvivalFun μ example44FailVec α =
          μ.survivalFun example44FailVec α := by
  intro h
  have h1 : (0 : ℝ≥0) < MonotoneMeasure.counting (Fin 3) {1} := by
    rw [MonotoneMeasure.counting_apply, Set.ncard_singleton]
    norm_num
  exact example44_fail_vec_ne h1
    (h (MonotoneMeasure.counting (Fin 3)) (MonotoneMeasure.isPositive_counting (Fin 3)) 4)

end Example44

end Papers.arxiv_2103_05627
